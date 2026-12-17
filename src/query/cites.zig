//! `2b4m query cites <target> [scope]` — the REVERSE citation query: who cites this fact?
//!
//! `query uses` answers "what does X depend on"; this answers the other direction, which
//! `grep` botches for the same reasons — a `[by …]` justification wraps across lines, a `fact`
//! alias hides the real target behind a local name, and two theories reuse one spelling.
//!
//! TWO PHASES, WITH AN INDEX BETWEEN THEM.
//!
//!   1. INDEX every file in scope once, from the engine's AST of it (`Corpus`, which the
//!      CLI runs). Each file yields three things:
//!        - its IMPORT TABLE: each `theory ns <<< "path"` resolved to a file key the way the
//!          engine resolves it (Engine/ParseTask.zig);
//!        - its FACT LIST: one entry per `theorem`, `axiom`, `hole` and `fact` alias;
//!        - its CITATION INDEX: every position of the grammar where a fact name can stand, read
//!          off the AST and RESOLVED through this file's own import table to a `(file, name)`
//!          pair. Never by spelling alone: a name is declared in several files at once all over
//!          the corpus — a per-sort family gives every carrier the fact under one name, and a
//!          model shim re-proves it again — so a name-keyed match credits each copy with all
//!          the others' citers.
//!   2. For each file F asked about, the files that can cite its facts are F itself and every
//!      file whose import table names F. Their citation indices are scanned for entries that
//!      resolve into F's fact list. No AST is touched twice.
//!
//! WHAT IS ASKABLE. A `theorem`, an `axiom`, a `hole`, or a `fact` alias. A `lemma` is citable
//! within its own file only and an `exercise` by nothing, so neither has a citer set worth
//! asking about — naming one is refused with the reason.
//!
//! A `fact` ALIAS IS A CITATION AND A TARGET. `fact Y = A.thm` in B cites `A.thm`, and the chase
//! STOPS there: whoever cites `Y` is a citer of `B:Y`, not of `A:thm`. Each node answers for
//! itself, so a dangling chain peels one `(uncited)` at a time from the tip back to the root,
//! which then reports exactly as any other fact would.
//!
//! WHERE A FACT NAME CAN STAND — the positions the index reads, from ast.zig and parser.zig:
//!
//!   inside a proof step (`Step.Claim`)
//!     refs[]                 `[by cite X]`, every accelerant's inputs; bare or `ns.X`
//!     schema                 `instantiation NAME` (a schema), `specialize HEAD` (fact or label)
//!     fallback               `arithmetic … fallback(thm)`
//!     args[] (.name nodes)   `assoc(L)` and `assoc_quantified(L)`'s lemma — rule-keyed, because the
//!                            parens of `apply_at(t)` / `witness(t)` / `HEAD(t)` hold TERMS
//!   outside any proof
//!     fact Y = ns.thm        the alias itself
//!     model  src.ax <- thm   BOTH sides: the source axiom or theorem discharged (left), the
//!                            discharging theorem (right)
//!     model  src.C: T(f…)    a guarded const's membership witnesses
//!     model  src.op: F -| f… a guarded operation's closure facts
//!     definition sections    existence:, uniqueness:, a named consistency: entry,
//!                            termination:'s theorem, totality:'s theorem
//!
//! A bare ref under `theory(I)` / `model(M)` / `arithmetic(I)` and the other theory rules
//! resolves in the namespace the rule names; otherwise a bare ref is this file's own fact —
//! unless it spells a STEP LABEL of the enclosing proof, in which case it is the step.
//!
//! NOT CITATIONS, and deliberately not read: `unpack … from X` and `case X` (step-only slots —
//! the checker refuses a fact there), `theory(I) definition(N) f` (a definition CLAUSE, not a
//! fact), `hole X cites "…"` (a string), a model's `:` symbol sides, every binder, formula
//! name, step label and theory selector, and anything inside a comment.
//!
//! TWO BLIND SPOTS. This reads SOURCE TOKENS and never elaborates, so a citation no token
//! spells is invisible:
//!
//!   1. AN ACCELERANT'S GENERATED PROOF CITES BY WELL-KNOWN NAME. `polynomial`, `arithmetic`
//!      and `assoc_commut` reach for `addIsCommutative`, `mulLeftSwap`, `negNeg`,
//!      `induction` and some forty more by NAME in the citing file's scope (the literals in
//!      `src/Accelerants/`). `assoc_commut` may find them further down its operator's alias
//!      chain, and a transfer's `arithmetic(A <- B)` entry sends them to B's file.
//!      Nothing in the source spells them, so an alias or theorem whose only consumer is a
//!      generated certificate reads as `(uncited)`. The tell is a file that
//!      runs `[using polynomial(T)]` or `[using arithmetic(T)]` and carries a block of
//!      ring-axiom aliases. STRICT `check <file>` is what settles one — the generated cite must
//!      resolve for the certificate to build, where `--fast` admits the verdict without it.
//!   2. A fact reached through a model's SOURCE namespace without importing the source
//!      directly.
//!
//! `check --trace-facts` is the authority for both: it reports what each citation resolved to,
//! after elaboration.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
const parser = @import("../parser.zig");
const diagnostics = @import("../diagnostics.zig");

/// The same `{path, source}` pair `query search` runs over.
pub const File = @import("../query.zig").File;

pub const Result = struct {
    text: []const u8,
    ok: bool,
};

/// What kind of declaration a fact-list entry is.
const Kind = enum { theorem, axiom, hole, fact };

/// One citation of a fact: where it happens, and what is doing the citing.
const Citer = struct {
    path: []const u8,
    line: usize,
    /// "theorem" / "lemma" / "exercise" / "model" / "definition" / "fact"
    kind: []const u8,
    /// the citing declaration's name
    owner: []const u8,
    /// the step label for a proof, the source spelling for a model, the section for a
    /// definition, empty for an alias
    detail: []const u8,

    fn lessThan(_: void, a: Citer, b: Citer) bool {
        const c = std.mem.order(u8, a.path, b.path);
        if (c != .eq) return c == .lt;
        return a.line < b.line;
    }
};

/// A reference resolved to the fact it names: which file, which name.
const Ref = struct { file: []const u8, name: []const u8 };

/// One entry of a file's citation index: what it cites, and the citing site.
const Citation = struct { ref: Ref, citer: Citer };

/// One entry of a file's fact list, with the citers phase 2 finds for it.
const Fact = struct {
    name: []const u8,
    line: usize,
    kind: Kind,
    citers: std.ArrayList(Citer) = .empty,
};

/// A file after phase 1.
const Parsed = struct {
    file: File,
    /// the normalized path every cross-file comparison uses; `file.path` keeps the caller's
    /// spelling for display
    key: []const u8,
    decls: []const ast.Decl,
    /// import alias → file key
    imports: std.StringHashMapUnmanaged([]const u8) = .empty,
    facts: std.ArrayList(Fact) = .empty,
    citations: std.ArrayList(Citation) = .empty,

    fn factIndex(self: *const Parsed, name: []const u8) ?usize {
        for (self.facts.items, 0..) |f, i| if (std.mem.eql(u8, f.name, name)) return i;
        return null;
    }
};

pub fn cites(
    arena: Allocator,
    files: []const File,
    /// null = every file's facts (the directory form)
    target_file: ?[]const u8,
    /// null = every fact of `target_file`
    target_theorem: ?[]const u8,
    /// for the directory form, the directory whose files are the targets — independent of the
    /// citer scope. It DEFAULTS to the target's own directory, which is the export-hygiene
    /// question — `cites std` counts only std's own citations of std's facts. NEVER pass `.`:
    /// it credits `tests/` fixtures, scratch directories, a stale `zig-out/` copy and GUIDE's
    /// worked examples. Name the directory meant — `aata`, `examples`.
    target_dir: ?[]const u8,
    /// where a `std/…` import path resolves, as the engine resolves it
    std_root: []const u8,
) Allocator.Error!Result {
    var out: std.ArrayList(u8) = .empty;

    // PHASE 1: index every parsed file once; build each file's import table, fact list and citation
    // index, and the reverse map of who imports whom.
    var parsed: std.ArrayList(Parsed) = .empty;
    // ONE ENTRY PER FILE, KEYED ON THE NORMALIZED PATH. A caller may hand the same file twice
    // under two spellings — the scope walk finds `./std/x.b4m` while the target was named
    // `std/x.b4m`, and the CLI re-adds the target to guarantee it is in the set. Indexing it
    // twice renders its facts twice and doubles every citation they carry.
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (files) |f| {
        const p = try indexOne(arena, f, std_root);
        const gop = try seen.getOrPut(arena, p.key);
        if (gop.found_existing) continue;
        try parsed.append(arena, p);
    }
    var importers: std.StringHashMapUnmanaged(std.ArrayList(usize)) = .empty;
    for (parsed.items, 0..) |p, i| {
        var it = p.imports.valueIterator();
        while (it.next()) |imported| {
            const gop = try importers.getOrPut(arena, imported.*);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            // a file importing one path under TWO aliases is one importer, not two — or its
            // index would be scanned twice and every citation reported twice
            if (gop.value_ptr.items.len > 0 and gop.value_ptr.items[gop.value_ptr.items.len - 1] == i) continue;
            try gop.value_ptr.append(arena, i);
        }
    }

    // WHICH FILES ARE ASKED ABOUT, and which of their facts.
    const want_file: ?[]const u8 = if (target_file) |tf| try normalize(arena, tf) else null;
    const want_dir: ?[]const u8 = if (target_dir) |td| try normalize(arena, td) else null;
    var target_ix: std.ArrayList(usize) = .empty;
    for (parsed.items, 0..) |*p, i| {
        if (want_file) |wf| if (!std.mem.eql(u8, wf, p.key)) continue;
        if (want_dir) |wd| if (!underDirectory(p.key, wd)) continue;
        if (target_theorem) |tt| {
            var kept: std.ArrayList(Fact) = .empty;
            for (p.facts.items) |fct| if (std.mem.eql(u8, fct.name, tt)) try kept.append(arena, fct);
            p.facts = kept;
        }
        try target_ix.append(arena, i);
    }

    // A named target that is not askable: say WHY rather than reporting zero citers, since
    // "(uncited)" would read as a hygiene finding when the real answer is "not askable".
    if (target_theorem) |tt| {
        var any = false;
        for (target_ix.items) |i| if (parsed.items[i].facts.items.len > 0) {
            any = true;
        };
        if (!any) {
            for (target_ix.items) |i| {
                const p = parsed.items[i];
                for (p.decls) |decl| {
                    if (decl != .theorem or decl.theorem != .local) continue;
                    const l = decl.theorem.local;
                    if (!std.mem.eql(u8, tokText(p.file.source, l.fact.name), tt)) continue;
                    try out.print(arena, "'{s}' is {s} `{s}`, not askable: {s}\n", .{
                        tt,
                        if (l.fact.visibility == .exercise) "an" else "a",
                        @tagName(l.fact.visibility),
                        whyNotAskable(l.fact.visibility),
                    });
                    return .{ .text = out.items, .ok = false };
                }
            }
            try out.print(arena, "no fact '{s}' in {s}\n", .{ tt, target_file orelse "the scope" });
            return .{ .text = out.items, .ok = false };
        }
    }

    // PHASE 2: for each asked-about file, scan its own index and its importers' indices.
    for (target_ix.items) |fi| {
        const target = &parsed.items[fi];
        if (target.facts.items.len == 0) continue;
        try credit(arena, target, target);
        if (importers.get(target.key)) |list| for (list.items) |ci| {
            if (ci == fi) continue;
            try credit(arena, &parsed.items[ci], target);
        };
    }

    // RENDER: files in path order, facts in declaration order, citers in (path, line) order.
    std.mem.sort(usize, target_ix.items, parsed.items, struct {
        fn lessThan(ps: []const Parsed, a: usize, b: usize) bool {
            return std.mem.order(u8, ps[a].key, ps[b].key) == .lt;
        }
    }.lessThan);
    const qualify = target_file == null;
    var groups: usize = 0;
    for (target_ix.items) |fi| {
        const p = parsed.items[fi];
        for (p.facts.items) |fct| {
            if (groups > 0) try out.append(arena, '\n');
            groups += 1;
            if (qualify) try out.print(arena, "{s}:", .{p.file.path});
            try out.appendSlice(arena, fct.name);
            if (fct.kind == .fact) try out.appendSlice(arena, " (fact)");
            if (fct.citers.items.len == 0) {
                try out.appendSlice(arena, ": (uncited)\n");
                continue;
            }
            try out.appendSlice(arena, ":\n");
            std.mem.sort(Citer, fct.citers.items, {}, Citer.lessThan);
            for (fct.citers.items) |c| {
                if (std.mem.eql(u8, c.kind, "model")) {
                    try out.print(arena, "  {s}:{d} model {s} {s}\n", .{ c.path, c.line, c.owner, c.detail });
                } else if (std.mem.eql(u8, c.kind, "fact")) {
                    try out.print(arena, "  {s}:{d} fact {s}\n", .{ c.path, c.line, c.owner });
                } else {
                    try out.print(arena, "  {s}:{d} {s} {s}:@{s}\n", .{ c.path, c.line, c.kind, c.owner, c.detail });
                }
            }
        }
    }
    if (groups == 0) try out.appendSlice(arena, "no facts found\n");
    return .{ .text = out.items, .ok = true };
}

/// Phase 2's one step: every entry of `c`'s citation index that resolves into `target`'s fact
/// list is credited to that fact.
fn credit(arena: Allocator, c: *const Parsed, target: *Parsed) Allocator.Error!void {
    for (c.citations.items) |cit| {
        if (!std.mem.eql(u8, cit.ref.file, target.key)) continue;
        const ix = target.factIndex(cit.ref.name) orelse continue;
        try target.facts.items[ix].citers.append(arena, cit.citer);
    }
}

fn whyNotAskable(v: ast.Visibility) []const u8 {
    return switch (v) {
        .lemma => "a lemma is citable within its own file only, so it has no cross-file citers. `query uses` reports what it depends on.",
        .exercise => "an exercise is citable by nothing, which is the point of the keyword.",
        .theorem => unreachable, // a theorem is always askable
    };
}

// -- phase 1: index each parsed file ------------------------------------------------------------

/// Build one file's three tables from the engine's AST of it (`Corpus`).
fn indexOne(arena: Allocator, f: File, std_root: []const u8) Allocator.Error!Parsed {
    var out: Parsed = .{ .file = f, .key = try normalize(arena, f.path), .decls = f.decls };

    // the import table first — every resolution below reads it
    for (f.decls) |decl| if (decl == .import) {
        const raw = tokText(f.source, decl.import.path);
        // the token carries its quotes
        const path = if (raw.len >= 2 and raw[0] == '"') raw[1 .. raw.len - 1] else raw;
        try out.imports.put(arena, tokText(f.source, decl.import.ns), try resolveImport(arena, f.path, path, std_root));
    };

    // A DEFINITION BLOCK'S CLAUSES ARRIVE AS AXIOMS. The parser desugars `oper f(…): c1; c2.`
    // into the `oper` (or `pred`, `const`) plus one staged `axiom` per clause, and the staged axiom's name token is
    // the SYMBOL's own token with a mangled identity — so by spelling it reads as `f`. Those are
    // clauses, cited through `by definition(N) f`, not facts; they are recognized by the token
    // offset they share with the symbol and left off the list.
    var symbol_starts: std.AutoHashMapUnmanaged(u32, void) = .empty;
    for (f.decls) |decl| switch (decl) {
        .oper => |fu| if (fu == .local) try symbol_starts.put(arena, fu.local.name.start, {}),
        .pred => |pr| if (pr == .local) try symbol_starts.put(arena, pr.local.name.start, {}),
        .constant => |co| if (co == .local) try symbol_starts.put(arena, co.local.name.start, {}),
        else => {},
    };

    for (f.decls) |decl| switch (decl) {
        .theorem => |t| switch (t) {
            // a definition block's SYNTHESIZED obligation (consistency, totality, …) is staged
            // as a theorem on the symbol's own token: the block, not an author, states it
            .local => |l| if (!symbol_starts.contains(l.fact.name.start)) {
                // a lemma or exercise is not askable, so it is not listed — but it CITES
                if (l.fact.visibility == .theorem) try out.facts.append(arena, .{ .name = tokText(f.source, l.fact.name), .line = lineOf(f.source, l.fact.name.start), .kind = .theorem });
                var labels: std.StringHashMapUnmanaged(void) = .empty;
                try collectLabels(arena, f.source, l.steps, &labels);
                try indexSteps(arena, &out, @tagName(l.fact.visibility), tokText(f.source, l.fact.name), l.steps, &labels);
            },
            .alias => {},
        },
        .axiom => |a| switch (a) {
            .local => |l| if (!symbol_starts.contains(l.name.start)) {
                try out.facts.append(arena, .{ .name = tokText(f.source, l.name), .line = lineOf(f.source, l.name.start), .kind = .axiom });
            },
            .alias => {},
        },
        .hole => |h| switch (h) {
            .local => |l| try out.facts.append(arena, .{ .name = tokText(f.source, l.name), .line = lineOf(f.source, l.name.start), .kind = .hole }),
            .alias => {},
        },
        // `fact Y = ns.thm` is a fact of this file AND a citation of its target. The chase stops
        // here: `Y`'s own citers belong to `Y`.
        .fact => |al| {
            try out.facts.append(arena, .{ .name = tokText(f.source, al.name), .line = lineOf(f.source, al.name.start), .kind = .fact });
            try note(arena, &out, al.target, null, null, .{ .path = f.path, .line = 0, .kind = "fact", .owner = tokText(f.source, al.name), .detail = "" });
        },
        // A model cites on BOTH sides of `<-` — the source axiom or theorem being discharged,
        // and the local theorem discharging it — and twice more on a guarded `:` map, where a
        // const nominates its membership witnesses and an operation its closure facts.
        .model => |m| {
            const owner = tokText(f.source, m.name);
            for (m.obligations) |o| {
                const head = if (o.through.len == 0) o.source else o.through[0];
                const detail = f.source[head.start..o.source.end];
                // a `Model@axiom` is spelled in that model's file, whose own block is the citation.
                if (o.through.len == 0) try note(arena, &out, o.source, null, null, .{ .path = f.path, .line = 0, .kind = "model", .owner = owner, .detail = detail });
                try note(arena, &out, o.target, null, null, .{ .path = f.path, .line = 0, .kind = "model", .owner = owner, .detail = detail });
            }
            for (m.identifiers) |im| switch (im) {
                .basic => {},
                .refined_sort => |r| for (r.dischargers) |d| {
                    try note(arena, &out, d, null, null, .{ .path = f.path, .line = 0, .kind = "model", .owner = owner, .detail = tokText(f.source, r.mapping.source) });
                },
                .closed_operation => |co| for (co.closure_facts) |cf| {
                    try note(arena, &out, cf, null, null, .{ .path = f.path, .line = 0, .kind = "model", .owner = owner, .detail = tokText(f.source, co.mapping.source) });
                },
            };
        },
        // A definition block cites the theorems that earn it the right to be a definition.
        .constant => |co| switch (co) {
            .local => |l| try indexDefinition(arena, &out, tokText(f.source, l.name), l.consistency, l.determinacy, null, l.totality),
            .alias => {},
        },
        .oper => |fu| switch (fu) {
            .local => |l| try indexDefinition(arena, &out, tokText(f.source, l.name), l.consistency, l.determinacy, l.termination, l.totality),
            .alias => {},
        },
        .pred => |pr| switch (pr) {
            .local => |l| try indexDefinition(arena, &out, tokText(f.source, l.name), l.consistency, null, null, l.totality),
            .alias => {},
        },
        else => {},
    };
    return out;
}

/// Where `theory ns <<< "raw"` written in file `from` points, as the engine resolves it (see
/// Engine/ParseTask.zig): a `std/…` path is anchored at `std_root`, anything else at the
/// importing file's own directory. Normalized so it compares equal to a scope-walk path.
fn resolveImport(arena: Allocator, from: []const u8, raw: []const u8, std_root: []const u8) Allocator.Error![]const u8 {
    if (std.mem.startsWith(u8, raw, "std/")) {
        return std.fs.path.resolve(arena, &.{ std_root, raw["std/".len..] });
    }
    return std.fs.path.resolve(arena, &.{ std.fs.path.dirname(from) orelse ".", raw });
}

/// One spelling for a path however the caller wrote it: `./std/x.b4m`, `std/x.b4m` and
/// `std//x.b4m` all become `std/x.b4m`.
fn normalize(arena: Allocator, path: []const u8) Allocator.Error![]const u8 {
    return std.fs.path.resolve(arena, &.{path});
}

/// Is `key` inside directory `dir`? Both already normalized.
fn underDirectory(key: []const u8, dir: []const u8) bool {
    if (std.mem.eql(u8, dir, ".")) return true;
    if (!std.mem.startsWith(u8, key, dir)) return false;
    // a prefix match must land on a separator, or `std` would also match `standard/`
    return key.len > dir.len and key[dir.len] == '/';
}

fn indexDefinition(
    arena: Allocator,
    p: *Parsed,
    owner: []const u8,
    consistency: ?ast.Consistency,
    determinacy: ?ast.Determinacy,
    termination: ?ast.Termination,
    totality: ?ast.Totality,
) Allocator.Error!void {
    if (determinacy) |d| {
        try noteDefinition(arena, p, owner, "existence", d.existence);
        try noteDefinition(arena, p, owner, "uniqueness", d.uniqueness);
    }
    // a `_` entry is discharged by the checker itself; only a NAMED one cites
    if (consistency) |cs| for (cs.entries) |maybe| {
        if (maybe) |t| try noteDefinition(arena, p, owner, "consistency", t);
    };
    // the generated predicate beside the theorem is not a fact
    if (termination) |tm| for (tm.entries) |maybe| {
        if (maybe) |pair| try noteDefinition(arena, p, owner, "termination", pair.theorem);
    };
    if (totality) |tt| try noteDefinition(arena, p, owner, "totality", tt.theorem);
}

fn noteDefinition(arena: Allocator, p: *Parsed, owner: []const u8, which: []const u8, tok: lexer.Token) Allocator.Error!void {
    try note(arena, p, tok, null, null, .{ .path = p.file.path, .line = 0, .kind = "definition", .owner = owner, .detail = which });
}

/// Every label in a proof, at any depth — including the `case` arms' own labels.
fn collectLabels(arena: Allocator, src: []const u8, steps: []const ast.Step, into: *std.StringHashMapUnmanaged(void)) Allocator.Error!void {
    for (steps) |step| {
        try into.put(arena, tokText(src, step.label), {});
        switch (step.body) {
            .claim => {},
            .assume => |b| try collectLabels(arena, src, b.steps, into),
            .fix => |b| try collectLabels(arena, src, b.steps, into),
            .unpack => |b| try collectLabels(arena, src, b.steps, into),
            .case => |b| for (b.arms) |arm| {
                try into.put(arena, tokText(src, arm.label), {});
                try collectLabels(arena, src, arm.steps, into);
            },
        }
    }
}

/// The theory rules: `(ns)` after the rule word names a NAMESPACE the bare refs resolve in.
fn isTheoryRule(rule: []const u8) bool {
    const words = [_][]const u8{ "theory", "model", "arithmetic", "polynomial", "polynomial_quantified", "extensionality", "extensionality_quantified", "definition_consistency" };
    for (words) |w| if (std.mem.eql(u8, rule, w)) return true;
    return false;
}

/// The rules whose PAREN arguments are lemma names rather than terms.
fn isAssocRule(rule: []const u8) bool {
    const words = [_][]const u8{ "assoc", "assoc_quantified" };
    for (words) |w| if (std.mem.eql(u8, rule, w)) return true;
    return false;
}

/// The namespace a claim's rule names in its parens, if it names one this file imports.
fn ruleNamespace(p: *const Parsed, cl: ast.Step.Claim) ?[]const u8 {
    const sc = cl.schema orelse return null;
    if (!isTheoryRule(tokText(p.file.source, cl.rule))) return null;
    const text = tokText(p.file.source, sc);
    return if (p.imports.contains(text)) text else null;
}

fn indexSteps(
    arena: Allocator,
    p: *Parsed,
    kind: []const u8,
    owner: []const u8,
    steps: []const ast.Step,
    labels: *const std.StringHashMapUnmanaged(void),
) Allocator.Error!void {
    const src = p.file.source;
    for (steps) |step| {
        const label = tokText(src, step.label);
        switch (step.body) {
            .claim => |cl| {
                const rule = tokText(src, cl.rule);
                const ns = ruleNamespace(p, cl);
                const base: Citer = .{ .path = p.file.path, .line = 0, .kind = kind, .owner = owner, .detail = label };
                // `[by definition(N) f]` and `[using theory(I) definition(N) f]` name a SYMBOL
                // whose clause N is cited — not a fact, so not a citation this index records
                const cites_a_clause = std.mem.eql(u8, rule, "definition") or cl.definition_arm != null;
                // an `theory(I)` ref names a fact in I's namespace, never a step label — the
                // other theory rules (`arithmetic(I) a b`) DO take labels as refs
                const ref_labels = if (std.mem.eql(u8, rule, "theory")) null else labels;
                if (!cites_a_clause) for (cl.refs) |r| try note(arena, p, r, ns, ref_labels, base);
                // a HEAD (`instantiation NAME`, `specialize HEAD`) names a fact; a parenthesized
                // selector names a namespace or a clause number
                if (cl.schema) |sc| if (cl.schema_form == .head) try note(arena, p, sc, null, labels, base);
                if (cl.fallback) |fb| try note(arena, p, fb, ns, labels, base);
                if (isAssocRule(rule)) for (cl.args) |a| if (a.* == .name) try note(arena, p, a.name, ns, labels, base);
            },
            .assume => |b| try indexSteps(arena, p, kind, owner, b.steps, labels),
            .fix => |b| try indexSteps(arena, p, kind, owner, b.steps, labels),
            // `from` is a step-only slot; only the body is read
            .unpack => |b| try indexSteps(arena, p, kind, owner, b.steps, labels),
            // `disj` likewise
            .case => |b| for (b.arms) |arm| try indexSteps(arena, p, kind, owner, arm.steps, labels),
        }
    }
}

/// Resolve `tok` as written in file `p` to the fact it names, or null: a label of the enclosing
/// proof, or a qualifier `p` never imports.
fn resolveRef(p: *const Parsed, tok: lexer.Token, rule_ns: ?[]const u8, labels: ?*const std.StringHashMapUnmanaged(void)) ?Ref {
    const spelling = tokText(p.file.source, tok);
    // QUALIFIED: `ns.X` is one token; `ns` is an import alias of the citing file
    if (std.mem.lastIndexOfScalar(u8, spelling, '.')) |dot| {
        const path = p.imports.get(spelling[0..dot]) orelse return null;
        return .{ .file = path, .name = spelling[dot + 1 ..] };
    }
    // a step label of the enclosing proof is the step
    if (labels) |ls| if (ls.contains(spelling)) return null;
    // BARE under `theory(I)` and the other theory rules: the fact lives in I
    if (rule_ns) |ns| if (p.imports.get(ns)) |path| return .{ .file = path, .name = spelling };
    // BARE otherwise: this file's own fact
    return .{ .file = p.key, .name = spelling };
}

/// Add one citation to `p`'s index. A `citer.line` of 0 means "the token's own line" — the
/// proof walk passes one template per step and lets each token place itself.
fn note(
    arena: Allocator,
    p: *Parsed,
    tok: lexer.Token,
    rule_ns: ?[]const u8,
    labels: ?*const std.StringHashMapUnmanaged(void),
    citer: Citer,
) Allocator.Error!void {
    const ref = resolveRef(p, tok, rule_ns, labels) orelse return;
    var placed = citer;
    if (placed.line == 0) placed.line = lineOf(p.file.source, tok.start);
    try p.citations.append(arena, .{ .ref = ref, .citer = placed });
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

// -- unit tests --------------------------------------------------------------------------------

const testing = std.testing;

test "resolveImport: std/ paths anchor at std_root, others at the importing file's directory" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    try testing.expectEqualStrings("std/peano.b4m", try resolveImport(arena, "tests/x/y.b4m", "std/peano.b4m", "std"));
    try testing.expectEqualStrings("tests/x/sib.b4m", try resolveImport(arena, "tests/x/y.b4m", "sib.b4m", "std"));
    try testing.expectEqualStrings("tests/base.b4m", try resolveImport(arena, "tests/x/y.b4m", "../base.b4m", "std"));
    // a `./` scope walk and a `std` scope walk spell the same file; both normalize alike
    try testing.expectEqualStrings("std/real.b4m", try normalize(arena, "./std/real.b4m"));
    try testing.expectEqualStrings("std/real.b4m", try normalize(arena, "std//real.b4m"));
}

test "underDirectory: a prefix must land on a separator" {
    try testing.expect(underDirectory("std/real/pi.b4m", "std"));
    try testing.expect(underDirectory("std/real/pi.b4m", "std/real"));
    try testing.expect(!underDirectory("standard/pi.b4m", "std"));
    try testing.expect(!underDirectory("tests/x.b4m", "std"));
    try testing.expect(underDirectory("anything/at/all.b4m", "."));
}

test "slot classification: theory rules name a namespace, `assoc` a lemma arg" {
    try testing.expect(isTheoryRule("theory"));
    try testing.expect(isTheoryRule("model"));
    try testing.expect(isTheoryRule("arithmetic"));
    try testing.expect(!isTheoryRule("instantiation"));
    try testing.expect(!isTheoryRule("specialize"));
    try testing.expect(!isTheoryRule("definition"));
    try testing.expect(isAssocRule("assoc"));
    try testing.expect(isAssocRule("assoc_quantified"));
    // `assoc_commut` names no laws: it cites those named after its operator
    try testing.expect(!isAssocRule("assoc_commut"));
    // `apply_at(t)` / `witness(t)` / `HEAD(t)` carry TERMS in their parens
    try testing.expect(!isAssocRule("apply_at"));
    try testing.expect(!isAssocRule("witness"));
    try testing.expect(!isAssocRule("specialize"));
}

const provider_src =
    \\sort T
    \\const Z: T
    \\pred good(a: T)
    \\axiom zGood: good(Z)
    \\intheory viaRef
    \\intheory viaAlias
    \\intheory never
    \\theorem viaRef: good(Z)
    \\proof
    \\  @conclusion |
    \\    good(Z)
    \\    [by cite zGood]
    \\qed
    \\theorem viaAlias: good(Z)
    \\proof
    \\  @conclusion |
    \\    good(Z)
    \\    [by cite zGood]
    \\qed
    \\theorem never: good(Z)
    \\proof
    \\  @conclusion |
    \\    good(Z)
    \\    [by cite zGood]
    \\qed
    \\
;

// `again` imports the SAME file under a second alias: the consumer must still be scanned once,
// or every citation below would be reported twice.
const consumer_src =
    \\theory prov <<< "provider.b4m"
    \\theory again <<< "provider.b4m"
    \\const Z = prov.Z
    \\pred good = prov.good
    \\fact aliased = prov.viaAlias
    \\intheory usesRef
    \\intheory usesAlias
    \\theorem usesRef: good(Z)
    \\proof
    \\  @viaRef |
    \\    good(Z)
    \\    [using theory(prov) viaRef]
    \\  @conclusion |
    \\    good(Z)
    \\    [by cite viaRef]
    \\qed
    \\theorem usesAlias: good(Z)
    \\proof
    \\  @conclusion |
    \\    good(Z)
    \\    [by cite aliased]
    \\qed
    \\
;

/// A test's in-memory file, parsed as the engine would hand it over.
fn testFile(arena: Allocator, path: []const u8, source: []const u8) !File {
    const sink = try arena.create(diagnostics.Sink);
    sink.* = .init(arena);
    var p: parser.Parser = .init(arena, source, sink);
    return .{ .path = path, .source = source, .decls = (try p.parseFile()).decls };
}

test "indexOne: the fact list holds theorems, axioms and aliases; the import table is resolved" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const p = try indexOne(arena, try testFile(arena, "dir/consumer.b4m", consumer_src), "std");
    try testing.expectEqualStrings("dir/consumer.b4m", p.key);
    try testing.expectEqualStrings("dir/provider.b4m", p.imports.get("prov").?);
    try testing.expectEqual(@as(usize, 3), p.facts.items.len);
    try testing.expectEqualStrings("aliased", p.facts.items[0].name);
    try testing.expectEqual(Kind.fact, p.facts.items[0].kind);
    try testing.expectEqualStrings("usesRef", p.facts.items[1].name);
    try testing.expectEqual(Kind.theorem, p.facts.items[1].kind);
    const q = try indexOne(arena, try testFile(arena, "dir/provider.b4m", provider_src), "std");
    try testing.expectEqual(@as(usize, 4), q.facts.items.len); // the axiom and three theorems
    try testing.expectEqual(Kind.axiom, q.facts.items[0].kind);
}

test "the citation index: a qualified ref resolves through the import table, a label is the step, bare is this file" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const c = try indexOne(arena, try testFile(arena, "dir/consumer.b4m", consumer_src), "std");
    // the alias, `theory(prov) viaRef` in usesRef's first step, `aliased` in usesAlias — and NOT the
    // bare `viaRef` in usesRef's second step, which spells that proof's own first label
    try testing.expectEqual(@as(usize, 3), c.citations.items.len);
    try testing.expectEqualStrings("dir/provider.b4m", c.citations.items[0].ref.file);
    try testing.expectEqualStrings("viaAlias", c.citations.items[0].ref.name);
    try testing.expectEqualStrings("fact", c.citations.items[0].citer.kind);
    try testing.expectEqualStrings("dir/provider.b4m", c.citations.items[1].ref.file);
    try testing.expectEqualStrings("viaRef", c.citations.items[1].ref.name);
    try testing.expectEqualStrings("viaRef", c.citations.items[1].citer.detail); // the step label
    try testing.expectEqualStrings("dir/consumer.b4m", c.citations.items[2].ref.file);
    try testing.expectEqualStrings("aliased", c.citations.items[2].ref.name);
    // the resolver's three arms, directly
    // two imports, const, pred, fact, two intheory lines — then usesRef
    const l = c.decls[7].theorem.local;
    var labels: std.StringHashMapUnmanaged(void) = .empty;
    try collectLabels(arena, c.file.source, l.steps, &labels);
    const bare = l.steps[1].body.claim.refs[0];
    try testing.expect(resolveRef(&c, bare, null, &labels) == null);
    try testing.expectEqualStrings("dir/consumer.b4m", resolveRef(&c, bare, null, null).?.file);
    try testing.expectEqualStrings("dir/provider.b4m", resolveRef(&c, bare, "prov", null).?.file);
    try testing.expect(resolveRef(&c, bare, "nope", null).?.file.ptr == c.key.ptr);
}

test "cites: a const's definition block lists no fact under the const's name" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const src =
        \\sort Thing
        \\
        \\const BASE: Thing
        \\
        \\oper next(x: Thing) => Thing
        \\
        \\const NEXT_BASE: Thing:
        \\  NEXT_BASE = next(BASE).
        \\
    ;
    const p = try indexOne(arena, try testFile(arena, "dir/const.b4m", src), "std");
    for (p.facts.items) |f| try testing.expect(!std.mem.eql(u8, f.name, "NEXT_BASE"));
}

test "cites: a file handed in twice under two spellings is parsed once" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    // what the CLI produces when the scope walk spells the target `./dir/x.b4m` and the caller
    // named it `dir/x.b4m`: the same file, twice. Each fact must still report once.
    const files = [_]File{
        try testFile(arena, "dir/provider.b4m", provider_src),
        try testFile(arena, "./dir/provider.b4m", provider_src),
    };
    const r = try cites(arena, &files, null, "never", null, "std");
    try testing.expect(r.ok);
    try testing.expectEqualStrings("dir/provider.b4m:never: (uncited)\n", r.text);
}

test "cites: the alias is a citation of its target and a target of its own; the chase stops at it" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const files = [_]File{
        try testFile(arena, "dir/provider.b4m", provider_src),
        try testFile(arena, "dir/consumer.b4m", consumer_src),
    };
    const r = try cites(arena, &files, null, null, "dir", "std");
    try testing.expect(r.ok);
    try testing.expectEqualStrings(
        \\dir/consumer.b4m:aliased (fact):
        \\  dir/consumer.b4m:21 theorem usesAlias:@conclusion
        \\
        \\dir/consumer.b4m:usesRef: (uncited)
        \\
        \\dir/consumer.b4m:usesAlias: (uncited)
        \\
        \\dir/provider.b4m:zGood:
        \\  dir/provider.b4m:12 theorem viaRef:@conclusion
        \\  dir/provider.b4m:18 theorem viaAlias:@conclusion
        \\  dir/provider.b4m:24 theorem never:@conclusion
        \\
        \\dir/provider.b4m:viaRef:
        \\  dir/consumer.b4m:12 theorem usesRef:@viaRef
        \\
        \\dir/provider.b4m:viaAlias:
        \\  dir/consumer.b4m:5 fact aliased
        \\
        \\dir/provider.b4m:never: (uncited)
        \\
    , r.text);
}
