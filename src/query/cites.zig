//! `2b4m query cites <target> [dir]` — the REVERSE citation query: who cites this?
//!
//! `query uses` answers "what does X depend on"; this answers the other direction, which
//! `grep` botches for the same reasons — a `[by …]` justification wraps across lines, and a
//! `fact` alias hides the real target behind a local name.
//!
//! THREE TARGET FORMS, nesting from most to least specific:
//!
//!   cites <file>:<theorem> [dir]   one fact: a flat list of its citers
//!   cites <file> [dir]             every `intheory` entry of that file, grouped
//!   cites <dir>                    every file's exports, grouped, headers qualified
//!
//! ONLY AN `intheory` ENTRY MAY BE A TARGET. A `lemma` is citable within its own file only and
//! an `exercise` by nothing at all, so neither has a cross-file citer set worth asking about —
//! naming one is refused with the reason. That also makes the file form's target set exactly
//! the manifest, which is what a reader means by "this file's exports".
//!
//! A CITER IS REPORTED AT ITS STEP, not merely its file: `file:line kind name:@step` says
//! which proof and which step, so the answer is navigable rather than a file list. Two kinds of
//! citer are not steps and report their own way:
//!
//!   `file:line model Name overloadName`   a `model` discharging an obligation
//!   `file:line definition f:@existence`   a definition block naming an obligation theorem
//!
//! THE DEFINITION FORM MATTERS FOR HYGIENE. An implicit `oper`'s `existence:`/`uniqueness:`
//! theorems — and the `consistency:`/`termination:`/`totality:` theorems of an arm-wise block —
//! are cited by the DECLARATION, never by a proof step. Counting only steps reported 37 of
//! std's load-bearing facts as uncited, which is precisely the demotion that then fails the
//! `--library` gate.
//!
//! Pure over the AST: never elaborates, never checks. So it sees SPELLINGS, which is the
//! documented limit — a citation that reaches the target through an alias chain is attributed
//! to the alias, and a name shared by two theories cannot be told apart. For "which fact did
//! this step actually resolve to" the answer is `check --trace-facts`, which runs the prover.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
const parser = @import("../parser.zig");
const diagnostics = @import("../diagnostics.zig");

/// The same `{path, source}` pair `query search` runs over, reused rather than redeclared so
/// `collectSearchFiles` feeds both without a conversion.
pub const File = @import("search.zig").File;

pub const Result = struct {
    text: []const u8,
    ok: bool,
};

/// One citation of the target: where it happens, and what is doing the citing.
const Citer = struct {
    path: []const u8,
    line: usize,
    /// "theorem" / "lemma" / "exercise" / "model"
    kind: []const u8,
    /// the citing declaration's name
    owner: []const u8,
    /// the step label, for a proof; the mapped source name, for a model
    detail: []const u8,

    fn lessThan(_: void, a: Citer, b: Citer) bool {
        const c = std.mem.order(u8, a.path, b.path);
        if (c != .eq) return c == .lt;
        return a.line < b.line;
    }
};

/// A fact's identity for bucketing: the file that DECLARES it plus its name. Two files may
/// export the same name (a theory and a shim that re-proves it through a model), and they are
/// different facts with different citers.
const FactKey = struct {
    path: []const u8,
    name: []const u8,

    const Ctx = struct {
        pub fn hash(_: Ctx, k: FactKey) u64 {
            var h = std.hash.Wyhash.init(0);
            h.update(k.path);
            h.update(&[_]u8{0});
            h.update(k.name);
            return h.final();
        }
        pub fn eql(_: Ctx, a: FactKey, b: FactKey) bool {
            return std.mem.eql(u8, a.path, b.path) and std.mem.eql(u8, a.name, b.name);
        }
    };
};

/// Everything a citation walk needs about the file it is reading: the source, the file's own
/// import aliases (to resolve a qualified ref to the file it names), and the target list (to
/// resolve a BARE ref, which must mean a target in this same file).
const Site = struct {
    file: File,
    imports: std.StringHashMapUnmanaged([]const u8),
    groups: []const Group,
};

/// A target export plus everything that cites it.
const Group = struct {
    /// owning file, for the directory form's qualified header
    path: []const u8,
    name: []const u8,
    citers: []const Citer,
};

pub fn cites(
    arena: Allocator,
    files: []const File,
    /// null = every file's exports (the directory form)
    target_file: ?[]const u8,
    /// null = every export of `target_file`
    target_theorem: ?[]const u8,
    /// For the DIRECTORY form, the directory whose files are the targets — null means every
    /// file in `files` is one.
    ///
    /// TARGETS AND CITERS ARE INDEPENDENT. "which of std's exports does nothing cite" has to
    /// search `aata/` and `examples/` for citers while asking only about `std/`'s exports, and
    /// without this the wider citer scope widened the TARGET set along with it — reporting
    /// `tests/` fixtures and `drafts/` as hygiene findings.
    target_dir: ?[]const u8,
) Allocator.Error!Result {
    var out: std.ArrayList(u8) = .empty;

    // 1. the TARGETS: `intheory` entries, filtered by whichever form was asked for.
    var groups: std.ArrayList(Group) = .empty;
    for (files) |f| {
        if (target_file) |tf| if (!std.mem.eql(u8, tf, f.path)) continue;
        if (target_dir) |td| if (!underDirectory(f.path, td)) continue;
        const decls = parseOrSkip(arena, f) orelse continue;
        for (decls) |decl| {
            if (decl != .forward) continue;
            const name = tokText(f.source, decl.forward.name);
            if (target_theorem) |tt| if (!std.mem.eql(u8, tt, name)) continue;
            try groups.append(arena, .{ .path = f.path, .name = name, .citers = &.{} });
        }
    }

    // A named target that is not an export: say WHY rather than reporting zero citers, since
    // "(uncited)" would read as a hygiene finding when the real answer is "not askable".
    if (target_theorem) |tt| {
        if (groups.items.len == 0) {
            // look in the TARGET file, not files[0] — the scope walk's order is arbitrary, and
            // naming an unrelated file in the refusal is worse than no answer.
            const f = for (files) |cand| {
                if (std.mem.eql(u8, cand.path, target_file.?)) break cand;
            } else files[0];
            if (parseOrSkip(arena, f)) |decls| {
                for (decls) |decl| {
                    if (decl != .theorem or decl.theorem != .local) continue;
                    const l = decl.theorem.local;
                    if (!std.mem.eql(u8, tokText(f.source, l.fact.name), tt)) continue;
                    try out.print(arena, "'{s}' is {s} `{s}`, not an export: {s}\n", .{
                        tt,
                        // "an exercise", "a lemma" — the report reads as prose
                        if (l.fact.visibility == .exercise) "an" else "a",
                        @tagName(l.fact.visibility),
                        whyNotAskable(l.fact.visibility),
                    });
                    return .{ .text = out.items, .ok = false };
                }
            }
            try out.print(arena, "no export '{s}' in {s}\n", .{ tt, f.path });
            return .{ .text = out.items, .ok = false };
        }
    }

    // 2. INVERT: walk every file's citations once, bucketing by the cited FACT.
    //
    // KEYED BY (owning file, name), NOT BY NAME. 259 of std's 1972 export names are declared in
    // two or more files — a theory and the shims that re-prove it through a model, most often —
    // so a name-keyed bucket credits every one of them with every other's citers. Keying on the
    // pair keeps `std/real/metric.b4m`'s `aSequenceWithALimitConverges` (cited by both sequence
    // layers) distinct from the two shims of the same name (cited by nothing).
    var by_fact: std.HashMapUnmanaged(FactKey, std.ArrayList(Citer), FactKey.Ctx, 80) = .empty;
    for (groups.items) |g| try by_fact.put(arena, .{ .path = g.path, .name = g.name }, .empty);
    for (files) |f| {
        const decls = parseOrSkip(arena, f) orelse continue;
        // the file's own `theory alias <<< "path"` lines, so a qualified ref can be resolved to
        // the file it actually names
        var imports: std.StringHashMapUnmanaged([]const u8) = .empty;
        for (decls) |decl| if (decl == .import) {
            const raw = tokText(f.source, decl.import.path);
            // the token includes its quotes
            const path = if (raw.len >= 2 and raw[0] == '"') raw[1 .. raw.len - 1] else raw;
            try imports.put(arena, tokText(f.source, decl.import.ns), path);
        };
        const site: Site = .{ .file = f, .imports = imports, .groups = groups.items };
        for (decls) |decl| try collectCiters(arena, &by_fact, site, decl);
    }

    // 3. RENDER, in the shape the caller asked for.
    const qualify = target_file == null;
    for (groups.items, 0..) |g, gi| {
        const list = by_fact.get(.{ .path = g.path, .name = g.name }).?;
        std.mem.sort(Citer, list.items, {}, Citer.lessThan);
        const header = if (qualify)
            try std.fmt.allocPrint(arena, "{s}:{s}", .{ g.path, g.name })
        else
            g.name;
        if (list.items.len == 0) {
            try out.print(arena, "{s}: (uncited)\n", .{header});
        } else {
            try out.print(arena, "{s}:\n", .{header});
            for (list.items) |c| {
                if (std.mem.eql(u8, c.kind, "model")) {
                    try out.print(arena, "  {s}:{d} model {s} {s}\n", .{ c.path, c.line, c.owner, c.detail });
                } else {
                    try out.print(arena, "  {s}:{d} {s} {s}:@{s}\n", .{ c.path, c.line, c.kind, c.owner, c.detail });
                }
            }
        }
        // a blank line AFTER each listicle, so the groups read as blocks
        if (gi + 1 < groups.items.len) try out.append(arena, '\n');
    }
    if (groups.items.len == 0) try out.print(arena, "no exports found\n", .{});
    return .{ .text = out.items, .ok = true };
}

/// Is `path` inside directory `dir`? Compared on the path text, since both come from the same
/// walk and carry the same spelling — `./std/x.b4m` from a `.` walk, `std/x.b4m` from a `std`
/// one, so a leading `./` is stripped before the prefix test.
fn underDirectory(path: []const u8, dir: []const u8) bool {
    const p = if (std.mem.startsWith(u8, path, "./")) path[2..] else path;
    const d = if (std.mem.startsWith(u8, dir, "./")) dir[2..] else dir;
    if (std.mem.eql(u8, d, ".")) return true;
    if (!std.mem.startsWith(u8, p, d)) return false;
    // a prefix match must land on a path SEPARATOR, or `std` would also match `standard/`
    return p.len == d.len or p[d.len] == '/' or d[d.len - 1] == '/';
}

fn whyNotAskable(v: ast.Visibility) []const u8 {
    return switch (v) {
        .lemma => "a lemma is citable within its own file only, so it has no cross-file citers. `query uses` reports what it depends on.",
        .exercise => "an exercise is citable by nothing, which is the point of the keyword.",
        .theorem => "it is missing its `intheory` manifest entry.",
    };
}

/// Which target fact does a reference name? THE HALF THAT MAKES THE ANSWER TRUSTWORTHY.
///
/// A reference is one token, in one of two spellings, and they resolve differently:
///
///   `ns.thm`  QUALIFIED — resolve `ns` through the citing file's own `theory ns <<< "path"`
///             lines, and the fact is `path`'s export of that name. This is how nearly all
///             cross-file citation reads (`by cite ns.thm`, `using model(M) ns.thm`).
///   `thm`     BARE — a fact in the CITING FILE itself. A bare name cannot reach another
///             file's export: `lemma` is own-file-only by rule, and an export is reached
///             either qualified or through `import(I)`/`model(M)`, which name the file.
///
/// RESOLVING THE NAMESPACE IS NOT OPTIONAL. 259 of std's 1972 export names are declared in two
/// or more files — a theory plus the shims that re-prove it through a model — so dropping the
/// qualifier credits each of them with all the others' citers. Measured on
/// `aSequenceWithALimitConverges`, declared in `real/metric.b4m` and re-proved in both the real
/// and complex sequence layers: both citations say `metric.…`, so metric's copy is cited and
/// the two shims are not, and a namespace-blind match called all three cited.
///
/// An unresolvable qualifier (a namespace this file never imports) yields null rather than a
/// guess — the walk then attributes nothing, which is the honest outcome for a citation this
/// non-elaborating query cannot place.
fn resolveRef(site: Site, ref: lexer.Token, rule_ns: ?[]const u8) ?FactKey {
    const spelling = tokText(site.file.source, ref);
    // `[using import(I) thm]` / `[using model(M) thm]` name the namespace on the RULE, so the
    // ref itself is bare. That is the corpus's main cross-file citation idiom, so the rule's
    // namespace is consulted before the bare arm.
    if (std.mem.lastIndexOfScalar(u8, spelling, '.')) |dot| {
        return inNamespace(site, spelling[0..dot], spelling[dot + 1 ..]);
    }
    if (rule_ns) |ns| {
        if (inNamespace(site, ns, spelling)) |k| return k;
    }
    // BARE: a target in this same file
    for (site.groups) |g| {
        if (std.mem.eql(u8, g.name, spelling) and std.mem.eql(u8, g.path, site.file.path)) {
            return .{ .path = g.path, .name = g.name };
        }
    }
    return null;
}

/// The target named `name` in the file bound to import alias `ns` by the citing file.
fn inNamespace(site: Site, ns: []const u8, name: []const u8) ?FactKey {
    const raw = site.imports.get(ns) orelse return null;
    for (site.groups) |g| {
        if (!std.mem.eql(u8, g.name, name)) continue;
        if (samePath(site.file.path, raw, g.path)) return .{ .path = g.path, .name = g.name };
    }
    return null;
}

/// Does import path `raw`, written inside `from`, name the same file as target path `target`?
///
/// An import path is written either corpus-relative (`std/real/metric.b4m`, the std idiom) or
/// RELATIVE TO THE CITING FILE (`../base.b4m`), while a target path is relative to the walk
/// root. So the comparison resolves `raw` against `from`'s directory as well as taking it
/// literally, and accepts either match.
fn samePath(from: []const u8, raw: []const u8, target: []const u8) bool {
    const t = trimDotSlash(target);
    if (std.mem.eql(u8, trimDotSlash(raw), t)) return true;
    // resolve `raw` against the citing file's directory, consuming `../` segments
    const dir = std.fs.path.dirname(trimDotSlash(from)) orelse "";
    var base = dir;
    var rest = raw;
    while (std.mem.startsWith(u8, rest, "../")) {
        rest = rest[3..];
        base = std.fs.path.dirname(base) orelse "";
    }
    if (std.mem.startsWith(u8, rest, "./")) rest = rest[2..];
    if (base.len == 0) return std.mem.eql(u8, rest, t);
    if (!std.mem.startsWith(u8, t, base)) return false;
    return t.len > base.len and t[base.len] == '/' and std.mem.eql(u8, t[base.len + 1 ..], rest);
}

fn trimDotSlash(p: []const u8) []const u8 {
    return if (std.mem.startsWith(u8, p, "./")) p[2..] else p;
}

/// A LOCAL fact name — one the citing file declares or nominates, never a qualified reference.
/// `<-` discharges, `:` map nominations and definition obligations all name a local theorem.
fn resolveLocal(site: Site, ref: lexer.Token) ?FactKey {
    const name = tokText(site.file.source, ref);
    for (site.groups) |g| {
        if (std.mem.eql(u8, g.name, name) and std.mem.eql(u8, g.path, site.file.path)) {
            return .{ .path = g.path, .name = g.name };
        }
    }
    return null;
}

const Buckets = std.HashMapUnmanaged(FactKey, std.ArrayList(Citer), FactKey.Ctx, 80);

/// Bucket every citation `decl` makes whose target we are tracking.
fn collectCiters(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    decl: ast.Decl,
) Allocator.Error!void {
    const f = site.file;
    switch (decl) {
        .theorem => |t| switch (t) {
            .local => |l| try collectInSteps(arena, buckets, site, @tagName(l.fact.visibility), tokText(f.source, l.fact.name), l.steps),
            .alias => {},
        },
        // A `model` cites in THREE places, not one. The obvious one is an axiom discharge
        // (`src.ax <- localFact`), where the local name on the right is the citation. A GUARDED
        // model cites twice more, on the `:` map: a const's membership facts
        // (`src.C: TGT(baseFact…)`) and an operation's closure facts (`src.op: F -| closure…`).
        // Those nominate a local theorem exactly as `<-` does — the model does not type-check
        // without them — so missing them reported 12 load-bearing std facts as uncited.
        .model => |m| {
            for (m.obligations) |o| {
                const key = resolveLocal(site, o.target) orelse continue;
                const entry = buckets.getPtr(key) orelse continue;
                try entry.append(arena, .{
                    .path = f.path,
                    .line = lineOf(f.source, o.target.start),
                    .kind = "model",
                    .owner = tokText(f.source, m.name),
                    .detail = tokText(f.source, o.source),
                });
            }
            for (m.identifiers) |im| switch (im) {
                .basic => {},
                .refined_sort => |r| for (r.dischargers) |d| {
                    try noteModelNomination(arena, buckets, site, tokText(f.source, m.name), r.mapping, d);
                },
                .closed_operation => |c| for (c.closure_facts) |cf| {
                    try noteModelNomination(arena, buckets, site, tokText(f.source, m.name), c.mapping, cf);
                },
            };
        },
        // A DEFINITION BLOCK CITES ITS OWN OBLIGATION THEOREMS. `existence:`/`uniqueness:` earn
        // an implicit `oper` the right to be a definition, and `consistency:`/`termination:`/
        // `totality:` do the same for the arm-wise cases — so the named theorem is load-bearing
        // exactly as a proof step's citation is. Missing these made the report call a fact
        // nothing-cites when removing it would break the definition that rests on it.
        .func => |fu| switch (fu) {
            .local => |l| try collectInDefinition(arena, buckets, site, tokText(f.source, l.name), l.consistency, l.determinacy, l.termination, l.totality),
            .alias => {},
        },
        .pred => |pr| switch (pr) {
            .local => |l| try collectInDefinition(arena, buckets, site, tokText(f.source, l.name), l.consistency, null, null, l.totality),
            .alias => {},
        },
        else => {},
    }
}

/// A guarded model's membership/closure nomination, reported like an axiom discharge but
/// naming the SOURCE SYMBOL being guarded rather than a source axiom.
fn noteModelNomination(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    owner: []const u8,
    mapping: ast.Mapping,
    ref: lexer.Token,
) Allocator.Error!void {
    const key = resolveLocal(site, ref) orelse return;
    const entry = buckets.getPtr(key) orelse return;
    try entry.append(arena, .{
        .path = site.file.path,
        .line = lineOf(site.file.source, ref.start),
        .kind = "model",
        .owner = owner,
        .detail = tokText(site.file.source, mapping.source),
    });
}

/// The obligation theorems a definition block names, reported as `file:line definition f:@kind`
/// so the reader sees WHICH obligation rests on the fact rather than just that one does.
fn collectInDefinition(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    owner: []const u8,
    consistency: ?ast.Consistency,
    determinacy: ?ast.Determinacy,
    termination: ?ast.Termination,
    totality: ?ast.Totality,
) Allocator.Error!void {
    if (determinacy) |d| {
        try noteDefinition(arena, buckets, site, owner, "existence", d.existence);
        try noteDefinition(arena, buckets, site, owner, "uniqueness", d.uniqueness);
    }
    // a `_` entry is discharged by the checker itself, so only a NAMED one is a citation
    if (consistency) |c| for (c.entries) |maybe| {
        if (maybe) |t| try noteDefinition(arena, buckets, site, owner, "consistency", t);
    };
    if (termination) |t| for (t.entries) |maybe| {
        if (maybe) |pair| try noteDefinition(arena, buckets, site, owner, "termination", pair.theorem);
    };
    if (totality) |t| try noteDefinition(arena, buckets, site, owner, "totality", t.theorem);
}

fn noteDefinition(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    owner: []const u8,
    which: []const u8,
    ref: lexer.Token,
) Allocator.Error!void {
    const key = resolveLocal(site, ref) orelse return;
    const entry = buckets.getPtr(key) orelse return;
    try entry.append(arena, .{
        .path = site.file.path,
        .line = lineOf(site.file.source, ref.start),
        .kind = "definition",
        .owner = owner,
        .detail = which,
    });
}

fn collectInSteps(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    kind: []const u8,
    owner: []const u8,
    steps: []const ast.Step,
) Allocator.Error!void {
    for (steps) |step| {
        const label = tokText(site.file.source, step.label);
        switch (step.body) {
            .claim => |c| {
                // `import(I)`/`model(M)`/`arithmetic(I)` put a NAMESPACE in `schema`, which
                // then qualifies the bare refs beside it; `instantiation NAME(...)` puts a
                // schema name there instead, which is itself a citable fact. Try the slot as a
                // namespace for the refs, and also as a ref in its own right.
                const ns: ?[]const u8 = if (c.schema) |sc| blk: {
                    const text = tokText(site.file.source, sc);
                    break :blk if (site.imports.contains(text)) text else null;
                } else null;
                for (c.refs) |r| try note(arena, buckets, site, kind, owner, label, r, ns);
                if (c.schema) |sc| try note(arena, buckets, site, kind, owner, label, sc, null);
                if (c.fallback) |fb| try note(arena, buckets, site, kind, owner, label, fb, ns);
            },
            .assume => |b| try collectInSteps(arena, buckets, site, kind, owner, b.steps),
            .fix => |b| try collectInSteps(arena, buckets, site, kind, owner, b.steps),
            .unpack => |b| {
                try note(arena, buckets, site, kind, owner, label, b.from, null);
                try collectInSteps(arena, buckets, site, kind, owner, b.steps);
            },
            .case => |b| {
                try note(arena, buckets, site, kind, owner, label, b.disj, null);
                for (b.arms) |arm| try collectInSteps(arena, buckets, site, kind, owner, arm.steps);
            },
        }
    }
}

fn note(
    arena: Allocator,
    buckets: *Buckets,
    site: Site,
    kind: []const u8,
    owner: []const u8,
    label: []const u8,
    ref: lexer.Token,
    rule_ns: ?[]const u8,
) Allocator.Error!void {
    const key = resolveRef(site, ref, rule_ns) orelse return;
    const entry = buckets.getPtr(key) orelse return;
    try entry.append(arena, .{
        .path = site.file.path,
        .line = lineOf(site.file.source, ref.start),
        .kind = kind,
        .owner = owner,
        .detail = label,
    });
}
/// over a whole corpus, so one unparseable file must not sink the report.
fn parseOrSkip(arena: Allocator, f: File) ?[]const ast.Decl {
    const sink = arena.create(diagnostics.Sink) catch return null;
    sink.* = .init(arena);
    var p: parser.Parser = .init(arena, f.source, sink);
    const file = p.parseFile() catch return null;
    return file.decls;
}

fn tokText(source: []const u8, t: lexer.Token) []const u8 {
    return source[t.start..t.end];
}

/// 1-based line of a byte offset, matching diagnostic coordinates.
fn lineOf(source: []const u8, at: u32) usize {
    var line: usize = 1;
    var i: usize = 0;
    while (i < at and i < source.len) : (i += 1) {
        if (source[i] == '\n') line += 1;
    }
    return line;
}
