//! ModelTask — produces a MODEL (`.model` Item), the fourth demand-produced entity kind:
//!   ModelTask : model  ::  FetchTask : identifier  ::  ProveTask : fact.
//! Racked when `[by model(M) …]` (or any model reference) hits an un-interned model M.
//!
//! A `model M { src: tgt, … }` decl is an INTERPRETATION: an overlay mapping each source
//! entity Index → the local target Index that plays it. `[by model(M) src.thm]` then proves
//! `src.thm` in the namespace `(M, src_file)`, where resolving a source name consults M's
//! overlay (Step 13b/c) — so the remapping falls out of WHICH NAMESPACE you resolve in, no
//! bespoke formula rewrite. This task just BUILDS the overlay + mints the `.model`.
//!
//! Each mapping line references entities that may not be interned yet, so ModelTask is a
//! RESUMABLE, SUSPENDING task (like FetchTask sub-demanding sorts): it racks a Fetch/Prove
//! for each mapping's src + tgt, suspends on any absent one, and re-runs (idempotently) on
//! each wake until the whole closure is resolved — then assembles the overlay and publishes.
//!   - `.symbol`   (`cite.op: combine`)         — src + tgt are IDENTIFIERS (FetchTask).
//!   - `.obligation` (`cite.ax <- localThm`)    — src + tgt are FACTS (ProveTask/FactKV).
//! Both become one overlay entry `src Index → tgt Index`; the model publishes into IdentKV
//! under M's name (a model is a named entity in its declaring file's namespace).

const std = @import("std");
const ast = @import("../ast.zig");
const InternPool = @import("../InternPool.zig");
const StrId = InternPool.StrId;
const Engine = @import("../Engine.zig");
const Context = @import("../Context.zig");
const IdentKV = @import("../IdentKV.zig");
const FactKV = @import("../FactKV.zig");
const FetchTask = @import("FetchTask.zig");
const ProveTask = @import("ProveTask.zig");
const Token = @import("../lexer.zig").Token;

const ModelTask = @This();

/// the `.file` Index the `model M {…}` decl lives in (the LOCAL/declaring file — sources
/// are `cite.`-qualified into imports of THIS file; targets are bare names in THIS file).
file: InternPool.Index,
name: StrId,
/// the demanding reference's offset + file (for diagnostics), like FetchTask.
loc: u32,
loc_file: ?InternPool.Index = null,

pub fn new(arena: std.mem.Allocator, payload: ModelTask) std.mem.Allocator.Error!Engine.Task {
    const p = try arena.create(ModelTask);
    p.* = payload;
    return .{ .payload = p, .run = &runErased };
}

fn runErased(self: *Context, payload: *anyopaque, h: *Engine.Handle) std.mem.Allocator.Error!void {
    const task: *ModelTask = @ptrCast(@alignCast(payload));
    return run(self, task.*, h);
}

pub fn run(self: *Context, task: ModelTask, h: *Engine.Handle) std.mem.Allocator.Error!void {
    if (self.verify.trace_facts) {
        const line = std.fmt.allocPrint(self.arena, "[model] task#{d} = model {s} in file#{d}\n", .{ @intFromEnum(h.self_index), self.interner.stringBytes(task.name), @intFromEnum(task.file) }) catch "";
        self.traceLine(line);
    }
    const ns = try self.interner.namespace(.universe, task.file);
    const key = IdentKV.Key{ .namespace = ns, .name = task.name };
    switch (try self.idents.claimOrLookup(self.io, key, h.self_index)) {
        .done => return,
        .in_flight => |owner| {
            if (owner != h.self_index) {
                h.suspendOn(owner);
                return;
            }
            // ours — resumed mid-production; fall through and re-run the resolve pass.
        },
        .claimed => {},
    }
    // the declaring file must be parsed to read the model decl (lazy parsing).
    switch (try self.demandParse(h, task.file)) {
        .parsed => {},
        .parsing => |t| return h.suspendOn(t),
        .unparsed => {},
    }
    try produce(self, task, h, key);
}

/// Find the `model M` decl, resolve every mapping's src+tgt (racking sub-demands and
/// suspending on any absent), and — once the whole closure is resolved — assemble the
/// overlay + publish the `.model`. Idempotent across resumes.
fn produce(self: *Context, task: ModelTask, h: *Engine.Handle, key: IdentKV.Key) std.mem.Allocator.Error!void {
    const fid = self.fileOf(task.file) orelse {
        self.sink.add(self.diagFile(task.file), task.loc, "internal: model into an undiscovered file", .{}) catch return error.OutOfMemory;
        return;
    };
    const source = self.files.get(@intFromEnum(fid)).source;

    // resolve the model decl by name (registry); require it actually be a `model`.
    const found = self.declOf(fid, task.name);
    if (found == null or found.?.* != .model) {
        try demandDiag(self, task, "reference not found: model '{s}'", .{self.interner.stringBytes(task.name)});
        return;
    }
    const m = found.?.model;

    // resolve all mapping src+tgt; collect the mappings. Rack + suspend on the FIRST
    // unresolved (re-run resolves one more each wake; the ones already done are cheap). The
    // `:` identifier maps and the `<-` obligation discharges are two syntactic lists but ONE
    // table: every mapping is recorded at the `(namespace, name)` its SOURCE was written at
    // (`addMapping`) — a model maps spellings, so mapping one of two aliases of a single origin
    // moves that name alone, not its sibling or the root. A `:` map may also carry
    // GUARD-DISCHARGER witnesses (`tgt(f…)` for a const→refined sort, `tgt -| f` for a
    // oper→refined result) — validated here (const-vs-oper kind check) since the target's
    // KIND is resolved at this point.
    var dischargers: std.ArrayList(InternPool.Key.Mapping) = .empty; // (target-symbol, establishing-fact)
    var lexical: std.ArrayList(InternPool.Key.Lexical) = .empty;
    // `src: D` with D a MACRO (a macro, no Index): not an overlay entry — recorded on the
    // Context at publish so the expansion pass substitutes D's body for `src` in a transfer.
    var define_targets: std.ArrayList(Context.ModelMacroTarget) = .empty;
    var blocker: ?Engine.TaskIndex = null;
    for (m.identifiers) |im| {
        const mapping = identMapping(im);
        // the SHAPE of a `:` map, read off the source's own declaration before any demand
        // resolves it (the demand tables would only say "names a fact, not a symbol", twice).
        var src_file = task.file; // the file the mapping's source NAME was written in
        if (try mappingDecl(self, h, task.file, mapping.source, &blocker)) |sd| {
            src_file = sd.file;
            const t = try tokText(self, mapping.source);
            switch (sd.decl.*) {
                .macro => return diagAt(self, task, mapping.source.start, "'{s}' is a transparent `macro` symbol — it rides along on the primitives in its body and cannot be a model mapping source; map those primitives instead", .{t}),
                .axiom => return diagAt(self, task, mapping.source.start, "'{s}' is an axiom obligation, not a sort/symbol — discharge it with `<-` (`{s} <- <local fact>`), not `:`", .{ t, t }),
                .theorem => return diagAt(self, task, mapping.source.start, "model maps only axioms; '{s}' is a theorem — it materializes through the mapped axioms, so drop this mapping", .{t}),
                else => {},
            }
        } else if (blocker) |b| return h.suspendOn(b);
        const src_ns = try self.interner.namespace(.universe, src_file);
        const src = try resolveEntity(self, h, task.file, source, mapping.source, .ident, &blocker);
        if (try defineTargetOf(self, h, task.file, mapping.target, &blocker)) |def| {
            if (im != .basic) {
                try demandDiag(self, task, "'{s}' is a macro; a macro target takes no guard-witness clause", .{self.interner.stringBytes(mapping.target.name)});
                return;
            }
            if (src) |s| try define_targets.append(self.arena, .{ .ns = src_ns, .name = mapping.source.name, .src = s, .def = def });
            continue;
        }
        const tgt = try resolveEntity(self, h, task.file, source, mapping.target, .ident, &blocker);
        if (src) |s| if (tgt) |t| {
            const ts = try targetSpelling(self, h, task, mapping.target, &blocker);
            try lexical.append(self.arena, mappingEntry(self, src_ns, mapping.source.name, s, t, ts, .ident));
            // witness clauses: kind-check against the resolved TARGET, resolve each discharger
            // fact, and record `(target-symbol, fact)` into the model's discharger table (keyed
            // by the target symbol so the transfer's discharge walk finds it in target space).
            if (try checkWitnesses(self, h, task, source, im, t, &dischargers, &blocker)) return; // diagnosed
        };
    }
    for (m.obligations) |mapping| {
        if (mapping.through.len != 0) {
            const owed = (try obligationThrough(self, h, task, task.file, mapping.through, mapping.source, &blocker)) orelse {
                if (blocker) |b| return h.suspendOn(b);
                return; // diagnosed
            };
            const tgt = (try resolveEntity(self, h, task.file, source, mapping.target, .fact, &blocker)) orelse continue;
            if (self.interner.keyOf(owed.src) == .schema and self.interner.keyOf(tgt) != .schema)
                return diagAt(self, task, mapping.target.start, "'{s}' discharges a schema, so it must itself be a schema (with a matching predicate parameter)", .{try tokText(self, mapping.target)});
            const ts = try targetSpelling(self, h, task, mapping.target, &blocker);
            // `.alias`: the entry answers for this obligation alone, never for the axiom's own
            // declaration, which this model may not touch (`InternPool.applyModel`).
            try lexical.append(self.arena, .{ .ns = owed.ns, .name = owed.name, .src = owed.src, .tgt = tgt, .tgt_ns = ts.ns, .tgt_name = ts.name, .src_root = .alias });
            try self.recordModelDischarged(tgt);
            continue;
        }
        // the SHAPE of a `<-` discharge, likewise read off the declarations.
        // Non-zero once the SOURCE is known to be a definition block's symbol (set by the shape
        // check below, which already has the declaration in hand). Left zero for every other
        // source kind, so a model that uses no definitional discharge probes nothing — the probe
        // reads a file's declarations, and demanding that parse early perturbs the engine's
        // schedule corpus-wide.
        var src_arms: usize = 0;
        var src_file = task.file; // the file the mapping's source NAME was written in
        if (try mappingDecl(self, h, task.file, mapping.source, &blocker)) |sd| {
            src_file = sd.file;
            const t = try tokText(self, mapping.source);
            switch (sd.decl.*) {
                // A DEFINITION BLOCK's symbol IS a legal `<-` source: its clauses are axioms
                // (published under mangled names), so the symbol names a whole obligation SET.
                // `base.f <- tgt.f` pairs them arm-for-arm — see `pairDefinitionClauses`. A
                // symbol with NO clauses is the old error: nothing to discharge.
                .oper, .pred, .constant => {
                    // an ALIAS of a definition symbol carries the origin's clauses under its own
                    // spelling (`ProveTask.factAlias`), so count the arms where they are declared.
                    const origin = (try definitionOrigin(self, h, sd.file, mapping.source.name, &blocker)) orelse {
                        if (blocker) |b| return h.suspendOn(b);
                        return diagAt(self, task, mapping.source.start, "reference not found: '{s}'", .{t});
                    };
                    src_arms = try definitionArmCount(self, origin.file, origin.name);
                    if (src_arms == 0)
                        return diagAt(self, task, mapping.source.start, "'{s}' is a symbol with no definition clauses, so there is nothing to discharge — map it with `:` (`{s}: <target>`), not `<-`", .{ t, t });
                },
                .sort => return diagAt(self, task, mapping.source.start, "'{s}' is a sort or symbol, not an axiom — map it with `:` (`{s}: <target>`), not `<-`", .{ t, t }),
                .macro => return diagAt(self, task, mapping.source.start, "'{s}' is a transparent `macro` symbol — it rides along on the primitives in its body and cannot be a model mapping source; map those primitives instead", .{t}),
                // A plain THEOREM needs no mapping — it materializes through the mapped axioms.
                // A theorem SCHEMA does not: an instantiation is per-instance proof, so there is
                // nothing for the transfer to materialize from, and the carrier must supply its
                // own schema for the citer to instantiate. So a schema is discharged with `<-`
                // whether the source is an axiom or proven; only a NON-schema theorem is refused.
                .theorem => if (ast.factOf(sd.decl)) |tfct| {
                    if (tfct.params == null)
                        return diagAt(self, task, mapping.source.start, "model maps only axioms; '{s}' is a theorem — it materializes through the mapped axioms, so drop this mapping", .{t});
                    if (try mappingDecl(self, h, task.file, mapping.target, &blocker)) |td| {
                        const tf = ast.factOf(td.decl);
                        if (tf == null or tf.?.params == null)
                            return diagAt(self, task, mapping.target.start, "'{s}' discharges a schema, so it must itself be a schema (with a matching predicate parameter)", .{try tokText(self, mapping.target)});
                    } else if (blocker) |b| return h.suspendOn(b);
                },
                // a SCHEMA obligation is discharged by a schema (a matching predicate parameter).
                .axiom => if (ast.factOf(sd.decl)) |sf| if (sf.params != null) {
                    if (try mappingDecl(self, h, task.file, mapping.target, &blocker)) |td| {
                        const tf = ast.factOf(td.decl);
                        if (tf == null or tf.?.params == null)
                            return diagAt(self, task, mapping.target.start, "'{s}' discharges a schema, so it must itself be a schema (with a matching predicate parameter)", .{try tokText(self, mapping.target)});
                    } else if (blocker) |b| return h.suspendOn(b);
                },
                else => {},
            }
        } else if (blocker) |b| return h.suspendOn(b);
        const src_ns = try self.interner.namespace(.universe, src_file);
        // A definition symbol has no fact of its OWN name, so resolving one would rack a doomed
        // ProveTask — skip it; the per-arm resolution below supplies the sources instead.
        const src = if (src_arms != 0) null else try resolveEntity(self, h, task.file, source, mapping.source, .fact, &blocker);
        // DEFINITIONAL DISCHARGE — `base.f <- tgt.f`, both sides a definition block's SYMBOL.
        // A definition's clauses are nameless to the author (published mangled), so the symbol
        // names the whole obligation set and the discharge pairs them ARM FOR ARM: clause 0
        // against clause 0, and so on. Deliberately NOT checked for shape here — a mismatched
        // pair is caught at the first citation, where the diagnostic can show both formulas
        // ("step claims X but the axiom derives Y"); re-deriving that check at the model would
        // duplicate it and say less. A definitional axiom is overloadable ONLY by a definition,
        // which is what makes the arm-for-arm correspondence meaningful.
        if (src_arms != 0) {
            const tgt_md = (try mappingDecl(self, h, task.file, mapping.target, &blocker)) orelse {
                if (blocker) |b| return h.suspendOn(b);
                return diagAt(self, task, mapping.target.start, "reference not found: '{s}'", .{try tokText(self, mapping.target)});
            };
            const tgt_origin = (try definitionOrigin(self, h, tgt_md.file, mapping.target.name, &blocker)) orelse {
                if (blocker) |b| return h.suspendOn(b);
                return diagAt(self, task, mapping.target.start, "reference not found: '{s}'", .{try tokText(self, mapping.target)});
            };
            const tgt_arms = try definitionArmCount(self, tgt_origin.file, tgt_origin.name);
            if (tgt_arms == 0)
                return diagAt(self, task, mapping.target.start, "'{s}' discharges the definition '{s}', so it must itself be a definition block (a definitional axiom is overloadable only by a definition)", .{ try tokText(self, mapping.target), try tokText(self, mapping.source) });
            if (tgt_arms != src_arms)
                return diagAt(self, task, mapping.target.start, "'{s}' has {d} definition clause(s) but '{s}' has {d} — a definitional discharge pairs them arm for arm", .{ try tokText(self, mapping.target), tgt_arms, try tokText(self, mapping.source), src_arms });
            const src_sym = self.interner.stringBytes(mapping.source.name);
            const tgt_sym = self.interner.stringBytes(mapping.target.name);
            // THE SYMBOL PAIR COMES FREE. `base.f <- tgt.f` already names both symbols, so the
            // interpretation `base.f := tgt.f` is written down here — requiring a separate
            // `base.f: tgt.f` line to restate it is pure redundancy. Pairing the clauses without
            // mapping the symbol would also be incoherent: the clause bodies MENTION the symbol,
            // so a transferred clause that did not remap it would still speak of the source.
            //
            // The converse does NOT hold, which is why `:` stays a form of its own: a source
            // definition block may be interpreted by a target that is a bare `oper`/`pred` with
            // no clauses to pair (an abstract theory's `sub`, say, against a carrier whose `sub`
            // IS definitional). That is `:` alone, and it is correct.
            if (try resolveEntity(self, h, task.file, source, mapping.source, .ident, &blocker)) |ssym|
                if (try resolveEntity(self, h, task.file, source, mapping.target, .ident, &blocker)) |tsym|
                    try lexical.append(self.arena, mappingEntry(self, src_ns, mapping.source.name, ssym, tsym, .{ .ns = try self.interner.namespace(.universe, tgt_md.file), .name = mapping.target.name }, .ident));
            for (0..src_arms) |arm| {
                var s_tok = mapping.source;
                s_tok.name = try self.interner.definitionClauseName(self.arena, src_sym, arm);
                var t_tok = mapping.target;
                t_tok.name = try self.interner.definitionClauseName(self.arena, tgt_sym, arm);
                const s = try resolveEntity(self, h, task.file, source, s_tok, .fact, &blocker);
                const t = try resolveEntity(self, h, task.file, source, t_tok, .fact, &blocker);
                if (s) |sx| if (t) |tx| {
                    try lexical.append(self.arena, mappingEntry(self, src_ns, s_tok.name, sx, tx, .{ .ns = try self.interner.namespace(.universe, tgt_md.file), .name = t_tok.name }, .fact));
                    try self.recordModelDischarged(tx);
                };
            }
            continue;
        }
        const tgt = try resolveEntity(self, h, task.file, source, mapping.target, .fact, &blocker);
        if (src) |s| if (tgt) |t| {
            const ts = try targetSpelling(self, h, task, mapping.target, &blocker);
            try lexical.append(self.arena, mappingEntry(self, src_ns, mapping.source.name, s, t, ts, .fact));
            try self.recordModelDischarged(t); // the local fact is USED
        };
    }
    if (blocker) |b| return h.suspendOn(b);

    // everything resolved — build the model (deduped via get, under the write lock) and
    // publish its Index into IdentKV under M's name; then record its macro targets.
    const model_ix = try self.idents.publish(self.io, key, .{ .model = .{ .parent = .universe, .dischargers = try dischargers.toOwnedSlice(self.arena), .home = task.file, .lexical = try lexical.toOwnedSlice(self.arena) } });
    try self.recordModelMacroTargets(model_ix, define_targets.items);
}

/// The obligation a `Model@axiom` path names: the axiom, and the namespace it has as seen from
/// the file the path starts in (`InternPool.namespaceThrough`).
const Obligation = struct { ns: InternPool.Index, name: StrId, src: InternPool.Index };

/// Resolve a path: `models[0]` is spelled in `file`, and everything after its `@` is spelled as
/// that model's own block spells it, so it resolves in the model's file. Each model along the way
/// must itself discharge the rest of the path. Null = blocked (see `blocker`) or diagnosed.
fn obligationThrough(self: *Context, h: *Engine.Handle, task: ModelTask, file: InternPool.Index, models: []const Token, axiom: Token, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?Obligation {
    const spelled = models[0];
    const decl = (try declaredAt(self, h, task, file, spelled, blocker)) orelse return null;
    if (decl.decl.* != .model) {
        try diagAt(self, task, spelled.start, "'{s}' is not a model, so it owes no obligation", .{try tokText(self, spelled)});
        return null;
    }
    const published = self.idents.lookup(self.io, .{ .namespace = try self.interner.namespace(.universe, decl.file), .name = spelled.name }) orelse {
        blocker.* = try h.rackIndexed(try ModelTask.new(self.arena, .{ .file = decl.file, .name = spelled.name, .loc = spelled.start, .loc_file = task.file }));
        return null;
    };
    const model = switch (published) {
        .done => |d| d.index,
        .in_flight => |owner| {
            if (owner == h.self_index) {
                try diagAt(self, task, spelled.start, "the model '{s}' cannot name its own obligations", .{try tokText(self, spelled)});
            } else blocker.* = owner;
            return null;
        },
    };

    var ns: InternPool.Index = undefined;
    const rest = if (models.len > 1) models[1] else axiom;
    if (models.len > 1) {
        ns = ((try obligationThrough(self, h, task, decl.file, models[1..], axiom, blocker)) orelse return null).ns;
    } else {
        const ad = (try declaredAt(self, h, task, decl.file, axiom, blocker)) orelse return null;
        ns = try self.interner.namespace(.universe, ad.file);
    }
    for (self.interner.keyOf(model).model.lexical) |e| {
        if (e.ns != ns or e.name != axiom.name) continue;
        switch (self.interner.keyOf(e.src)) {
            .fact, .schema => return .{ .ns = try self.interner.namespaceThrough(model, ns), .name = e.name, .src = e.src },
            else => {},
        }
    }
    try diagAt(self, task, rest.start, "the model '{s}' discharges no '{s}' — after the '@', write an obligation as the left side of a `<-` in that model's block spells it", .{
        try tokText(self, spelled), self.files.get(@intFromEnum(self.fileOf(task.file).?)).source[rest.start..axiom.end],
    });
    return null;
}

/// `mappingDecl`, with a missing import or name diagnosed at the token (which is always in the
/// task's own file, even when it resolves in another one).
fn declaredAt(self: *Context, h: *Engine.Handle, task: ModelTask, file: InternPool.Index, tok: Token, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?MappingDecl {
    if (tok.qualifier != InternPool.Index.none) {
        const fid = self.fileOf(file) orelse return null;
        const imported = self.declOf(fid, tok.qualifier);
        if (imported == null or imported.?.* != .import) {
            try diagAt(self, task, tok.start, "'{s}' is not a theory imported by {s}", .{ self.interner.stringBytes(tok.qualifier), self.files.get(@intFromEnum(fid)).path });
            return null;
        }
    }
    if (try mappingDecl(self, h, file, tok, blocker)) |d| return d;
    if (blocker.* == null) try diagAt(self, task, tok.start, "reference not found: '{s}'", .{try tokText(self, tok)});
    return null;
}

/// How many definition clauses the symbol `name` declares in `file` — found by probing the
/// mangled clause names `definition{sym}{0}`, `{1}`, … in that file's registry until one is
/// absent. The parser stages clauses contiguously from arm 0, so the first gap is the count.
/// Zero means the symbol carries no definition block (a bare `oper`/`pred`).
///
/// Takes the symbol's ALREADY-RESOLVED file, deliberately: resolving it here would demand the
/// declaring file's parse, and doing that for every `<-` source — definitional or not — pulls
/// other files' parses earlier and perturbs the engine's schedule corpus-wide (measured: it
/// moved the `--chaos` replay fixture's citation count by 20). Callers pass the file they
/// already have from `mappingDecl`, so this is a pure registry read that racks nothing.
fn definitionArmCount(self: *Context, file: InternPool.Index, name: InternPool.StrId) std.mem.Allocator.Error!usize {
    const fid = self.fileOf(file) orelse return 0;
    const symbol = self.interner.stringBytes(name);
    var arm: usize = 0;
    while (true) {
        const clause = try self.interner.definitionClauseName(self.arena, symbol, arm);
        if (self.declOf(fid, clause) == null) return arm;
        arm += 1;
    }
}

/// Where a symbol's DEFINITION CLAUSES are declared: the symbol itself when it is a definition
/// block (or any non-alias), else the end of its alias chain. `oper sub = real.sub` has its
/// clauses in `std/real.b4m` under `sub`. Null = unresolved (blocked) or undeclared.
const DefinitionOrigin = struct { file: InternPool.Index, name: InternPool.StrId };
fn definitionOrigin(self: *Context, h: *Engine.Handle, file: InternPool.Index, name: InternPool.StrId, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?DefinitionOrigin {
    var cur_file = file;
    var cur_name = name;
    var hops: usize = 0;
    while (hops < 64) : (hops += 1) {
        const fid = self.fileOf(cur_file) orelse return null;
        const decl = self.declOf(fid, cur_name) orelse return null;
        const target: Token = switch (decl.*) {
            .oper => |f| switch (f) {
                .alias => |x| x.target,
                .local => return .{ .file = cur_file, .name = cur_name },
            },
            .pred => |p| switch (p) {
                .alias => |x| x.target,
                .local => return .{ .file = cur_file, .name = cur_name },
            },
            .constant => |c| switch (c) {
                .alias => |x| x.target,
                .local => return .{ .file = cur_file, .name = cur_name },
            },
            else => return .{ .file = cur_file, .name = cur_name },
        };
        const md = (try mappingDecl(self, h, cur_file, target, blocker)) orelse return null;
        cur_file = md.file;
        cur_name = target.name;
    }
    return null;
}

/// Is a `:` mapping's TARGET token a macro (in the model's file, or an imported file)? A
/// macro never enters IdentKV, so it is answered from the by-name AST registry — demanding
/// the import + the target file's parse as needed (blocker recorded).
fn defineTargetOf(self: *Context, h: *Engine.Handle, file: InternPool.Index, tok: Token, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?Context.MacroKey {
    const md = (try mappingDecl(self, h, file, tok, blocker)) orelse return null;
    if (md.decl.* == .macro) return .{ .file = md.file, .name = tok.name };
    // an alias of a macro (`pred subset = set.subset`) names that macro: follow it to its end.
    const origin = (try definitionOrigin(self, h, md.file, tok.name, blocker)) orelse return null;
    const fid = self.fileOf(origin.file) orelse return null;
    const decl = self.declOf(fid, origin.name) orelse return null;
    if (decl.* != .macro) return null;
    return .{ .file = origin.file, .name = origin.name };
}

/// The declaration a mapping token names — in the model's file for a bare token, in the
/// import's file for a qualified one (demanding the import + that file's parse as needed;
/// blocker recorded). Answered from the by-name AST registry, so it reads a macro (which never
/// enters IdentKV) and a fact alike. Null = unresolved (blocked) or undeclared.
const MappingDecl = struct { decl: *const ast.Decl, file: InternPool.Index };
fn mappingDecl(self: *Context, h: *Engine.Handle, file: InternPool.Index, tok: Token, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?MappingDecl {
    var target_file = file;
    if (tok.qualifier != InternPool.Index.none) {
        const ns = try self.interner.namespace(.universe, file);
        const st = self.idents.lookup(self.io, .{ .namespace = ns, .name = tok.qualifier }) orelse {
            blocker.* = try h.rackIndexed(try FetchTask.new(self.arena, .{ .file = file, .name = tok.qualifier, .loc = tok.start, .loc_file = file }));
            return null;
        };
        switch (st) {
            .in_flight => |owner| {
                if (owner != h.self_index) blocker.* = owner;
                return null;
            },
            .done => |d| switch (self.interner.keyOf(d.index)) {
                .import => |imp| target_file = self.interner.keyOf(imp.namespace).namespace.file,
                else => return null,
            },
        }
        switch (try self.demandParse(h, target_file)) {
            .parsed => {},
            .parsing => |t| {
                blocker.* = t;
                return null;
            },
            .unparsed => return null,
        }
    }
    const fid = self.fileOf(target_file) orelse return null;
    const decl = self.declOf(fid, tok.name) orelse return null;
    return .{ .decl = decl, .file = target_file };
}

/// A mapping token as the writer spelled it (`ns.name` or `name`).
fn tokText(self: *Context, tok: Token) std.mem.Allocator.Error![]const u8 {
    const name = self.interner.stringBytes(tok.name);
    if (tok.qualifier == InternPool.Index.none) return name;
    return std.fmt.allocPrint(self.arena, "{s}.{s}", .{ self.interner.stringBytes(tok.qualifier), name });
}

/// A diagnostic at a token of the model's OWN declaration (not the citing site).
fn diagAt(self: *Context, task: ModelTask, loc: u32, comptime fmt: []const u8, args: anytype) std.mem.Allocator.Error!void {
    self.sink.add(self.diagFile(task.file), loc, fmt, args) catch return error.OutOfMemory;
}

/// A spelling: the `(namespace, name)` a token was written at. `.none` = no spelling.
const Spelling = struct { ns: InternPool.Index = .none, name: InternPool.StrId = .none };

/// The spelling of a mapping's TARGET token: its name, in the namespace of the file its
/// declaration (alias or root) lives in. `.none` when the declaration is not in the registry.
fn targetSpelling(self: *Context, h: *Engine.Handle, task: ModelTask, tok: Token, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!Spelling {
    const td = (try mappingDecl(self, h, task.file, tok, blocker)) orelse return .{};
    return .{ .ns = try self.interner.namespace(.universe, td.file), .name = tok.name };
}

/// One mapping: keyed by the spelling of its SOURCE, remembering the spelling of its TARGET
/// (so `Context.composeModel` can ask an outer model about the target by name), and marked
/// with whether the source spelling is the entity's own declaration or an alias of it — the
/// Index form of the model (`InternPool.applyModel`) honours root spellings only.
fn mappingEntry(self: *Context, src_ns: InternPool.Index, src_name: InternPool.StrId, src: InternPool.Index, tgt: InternPool.Index, target: Spelling, comptime kind: enum { ident, fact }) InternPool.Key.Lexical {
    const is_alias = switch (kind) {
        .ident => if (self.idents.lookup(self.io, .{ .namespace = src_ns, .name = src_name })) |st| switch (st) {
            .done => |d| d.via != null,
            .in_flight => false,
        } else false,
        .fact => self.facts.isAlias(self.io, .{ .namespace = src_ns, .name = src_name }),
    };
    return .{ .ns = src_ns, .name = src_name, .src = src, .tgt = tgt, .tgt_ns = target.ns, .tgt_name = target.name, .src_root = if (is_alias) .alias else .root };
}

/// Which demand table a mapping token resolves against.
const Table = enum { ident, fact };

/// The `Mapping` inside an `IdentMapping`, regardless of variant.
fn identMapping(im: ast.IdentMapping) ast.Mapping {
    return switch (im) {
        .basic => |b| b,
        .refined_sort => |r| r.mapping,
        .closed_operation => |c| c.mapping,
    };
}

/// Validate + resolve a `:` symbol map's guard-discharger witness clause. Returns `true` if a
/// diagnostic was recorded (the caller aborts). The KIND rule: the PARENS form `tgt(f…)` is
/// legal ONLY for a CONST target whose sort is refined; the `-|` form `tgt -| f` ONLY for a
/// OPER target whose result is refined. Wrong pairing = a hard error. Each resolved discharger
/// fact is appended to `dischargers` as `(tgt-symbol, fact)` (only once fully resolved; a
/// not-yet-resolved fact racks a blocker and is picked up on the resume re-run, which rebuilds
/// the list from scratch — no cross-resume duplication).
fn checkWitnesses(self: *Context, h: *Engine.Handle, task: ModelTask, source: []const u8, im: ast.IdentMapping, tgt: InternPool.Index, dischargers: *std.ArrayList(InternPool.Key.Mapping), blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!bool {
    const tgt_key = self.interner.keyOf(tgt);
    switch (im) {
        .basic => return false, // no witness clause
        .refined_sort => |r| {
            // PARENS: base facts for a CONST witness. The refinement is contributed by the MODEL
            // (the const's SOURCE sort maps to a refined target); the const's OWN declared sort is
            // typically the unrefined carrier — so we only check it is a const, not that its sort
            // is refined. Whether the facts are NEEDED is decided at discharge time.
            if (tgt_key != .constant) {
                try demandDiag(self, task, "the `(…)` guard-witness form is only valid mapping to a CONST; '{s}' is not a constant", .{self.interner.stringBytes(self.interner.nameOf(tgt))});
                return true;
            }
            for (r.dischargers) |d| {
                if (try resolveEntity(self, h, task.file, source, d, .fact, blocker)) |fact| {
                    try dischargers.append(self.arena, .{ .src = tgt, .tgt = fact });
                    try self.recordModelDischarged(fact);
                }
            }
            return false;
        },
        .closed_operation => |c| {
            // `-|`: a closure fact for an OPER witness. (As above, refinement is model-contributed,
            // so only the oper-kind is checked here.)
            if (tgt_key != .oper) {
                try demandDiag(self, task, "the `-|` closure-witness form is only valid mapping to an OPER; '{s}' is not an operation", .{self.interner.stringBytes(self.interner.nameOf(tgt))});
                return true;
            }
            for (c.closure_facts) |cf| {
                if (try resolveEntity(self, h, task.file, source, cf, .fact, blocker)) |fact| {
                    try dischargers.append(self.arena, .{ .src = tgt, .tgt = fact });
                    try self.recordModelDischarged(fact);
                }
            }
            return false;
        },
    }
}

/// Resolve one mapping token to its entity Index. `.ident` → IdentKV (a FetchTask);
/// `.fact` → FactKV (a ProveTask). Handles a `cite.`-qualified SOURCE (import-walk),
/// or a bare LOCAL target. Returns the Index if `done`/`proven`; else racks the producer,
/// sets `blocker`, returns null (the caller suspends after the whole pass).
fn resolveEntity(self: *Context, h: *Engine.Handle, file: InternPool.Index, source: []const u8, tok: @import("../lexer.zig").Token, kind: Table, blocker: *?Engine.TaskIndex) std.mem.Allocator.Error!?InternPool.Index {
    _ = source;
    var target_file = file;
    var target_ns = try self.interner.namespace(.universe, file);
    if (tok.qualifier != InternPool.Index.none) {
        const st = self.idents.lookup(self.io, .{ .namespace = target_ns, .name = tok.qualifier }) orelse {
            blocker.* = try h.rackIndexed(try FetchTask.new(self.arena, .{ .file = file, .name = tok.qualifier, .loc = tok.start, .loc_file = file }));
            return null;
        };
        switch (st) {
            .in_flight => |owner| {
                if (owner != h.self_index) blocker.* = owner;
                return null;
            },
            .done => |d| switch (self.interner.keyOf(d.index)) {
                .import => |imp| {
                    target_ns = imp.namespace;
                    target_file = self.interner.keyOf(imp.namespace).namespace.file;
                },
                else => return null, // not a namespace — leave unresolved (diagnosed elsewhere)
            },
        }
    }
    const name = tok.name;
    switch (kind) {
        .ident => {
            const st = self.idents.lookup(self.io, .{ .namespace = target_ns, .name = name }) orelse {
                blocker.* = try h.rackIndexed(try FetchTask.new(self.arena, .{ .file = target_file, .name = name, .loc = tok.start, .loc_file = file }));
                return null;
            };
            return switch (st) {
                .done => |d| d.index,
                .in_flight => |owner| blk: {
                    if (owner != h.self_index) blocker.* = owner;
                    break :blk null;
                },
            };
        },
        .fact => {
            // ABSENT, or PENDING — a `lemma` of the model's own file that nothing has demanded
            // yet. A model block may name one on the right of `<-`, `-|` or `(…)`: the block is
            // in the lemma's file, so the lemma is in scope. Either way, demand its proof and wait.
            const st = self.facts.lookup(self.io, .{ .namespace = target_ns, .name = name });
            if (st == null or st.? == .pending) {
                blocker.* = try h.rackIndexed(try ProveTask.new(self.arena, .{ .file = target_file, .name = name, .loc = tok.start, .loc_file = file }));
                return null;
            }
            return switch (st.?) {
                .proven => |ix| ix,
                .in_flight => |owner| blk: {
                    if (owner != h.self_index) blocker.* = owner;
                    break :blk null;
                },
                .pending => unreachable,
            };
        },
    }
}

fn demandDiag(self: *Context, task: ModelTask, comptime fmt: []const u8, args: anytype) std.mem.Allocator.Error!void {
    const loc_file = task.loc_file orelse task.file;
    const fid = self.fileOf(loc_file) orelse return; // undiscovered: nowhere to anchor
    self.sink.add(@intFromEnum(fid), task.loc, fmt, args) catch return error.OutOfMemory;
}

// --- tests ----------------------------------------------------------------------------

const testing = std.testing;
const parser = @import("../parser.zig");
const diagnostics = @import("../diagnostics.zig");

fn readNothing(_: ?*anyopaque, _: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
    return error.FileNotFound;
}

fn fixtureCtx(arena: std.mem.Allocator, io: std.Io, path: []const u8, src: []const u8) !*Context {
    const sink = try arena.create(diagnostics.Sink);
    sink.* = .init(arena);
    const interner = try arena.create(InternPool);
    interner.* = try .init(arena);
    const ctx = try arena.create(Context);
    ctx.* = .{
        .arena = arena,
        .gpa = arena, // test fixture: arena doubles as the scratch GPA
        .task_backing = arena,
        .io = io,
        .sink = sink,
        .interner = interner,
        .facts = FactKV.init(interner),
        .idents = IdentKV.init(interner),
        .read_ctx = null,
        .read_fn = &readNothing,
        .verify = .{},
        .std_root = "",
    };
    const fid = try ctx.preload(path, src);
    var p: parser.Parser = .initInterning(arena, src, sink, interner);
    ctx.parsed.set(@intFromEnum(fid), try p.parseFile());
    for (ctx.parsed.get(@intFromEnum(fid)).decls) |*decl| _ = try ctx.registerDecl(fid, decl);
    ctx.parse_state.set(@intFromEnum(fid), .parsed);
    try testing.expectEqual(@as(usize, 0), sink.list.items.len);
    return ctx;
}

test "model: overlay populated from same-file symbol + obligation mappings; deduped publish" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const io = threaded.io();

    // a self-contained model: a `.symbol` map (oper srcF -> tgtF) and an `.obligation`
    // (axiom srcAx <- tgtAx). All same-file so no import qualifier is needed.
    const ctx = try fixtureCtx(arena, io, "/t/m.b4m",
        \\sort T
        \\oper srcF(a: T) => T
        \\oper tgtF(a: T) => T
        \\axiom srcAx: forall a: T; srcF(a) = a
        \\axiom tgtAx: forall a: T; tgtF(a) = a
        \\model M {
        \\  srcF: tgtF
        \\  srcAx <- tgtAx
        \\  }
    );
    const f = try ctx.fileIndex("/t/m.b4m");
    const mname = try ctx.interner.internString("M");

    var eng = Engine.init(arena, ctx, ctx.io);
    defer eng.deinit();
    _ = try eng.rack(try new(arena, .{ .file = f, .name = mname, .loc = 0 }));
    try eng.run();
    try testing.expectEqual(eng.racked, eng.completed); // quiescent, no wedge
    try testing.expectEqual(@as(usize, 0), ctx.sink.list.items.len);

    const ns = try ctx.interner.namespace(.universe, f);
    const outcome = try ctx.idents.claimOrLookup(io, .{ .namespace = ns, .name = mname }, @enumFromInt(99));
    try testing.expect(outcome == .done);
    const model = ctx.interner.keyOf(outcome.done);
    try testing.expect(model == .model);
    try testing.expectEqual(InternPool.Index.universe, model.model.parent);
    try testing.expectEqual(@as(usize, 2), model.model.lexical.len);

    // resolve the four entities independently to check the mappings send src->tgt correctly.
    const srcF = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("srcF") }).?).done.index;
    const tgtF = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("tgtF") }).?).done.index;
    const srcAx = (ctx.facts.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("srcAx") }).?).proven;
    const tgtAx = (ctx.facts.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("tgtAx") }).?).proven;

    var saw_sym = false;
    var saw_obl = false;
    for (model.model.lexical) |e| {
        if (e.src == srcF) {
            try testing.expectEqual(tgtF, e.tgt);
            saw_sym = true;
        } else if (e.src == srcAx) {
            try testing.expectEqual(tgtAx, e.tgt);
            saw_obl = true;
        }
    }
    try testing.expect(saw_sym and saw_obl);
}

test "model: a sort-alias mapping is LEXICAL — siblings of the alias target are untouched" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const io = threaded.io();

    // USER SPEC 2026-12-08. A `model` mapping an ALIAS binds the NAME it is given; it does NOT
    // re-interpret the alias's TARGET. So mapping `MySort1` must leave `MySort2` (a SIBLING
    // alias of the same root) alone, while `MySort3` (which aliases `MySort1`) INHERITS the
    // remapping. The root itself is never overloaded.
    //
    //   MySort1 -> NewSort    (mapped directly)
    //   MySort2 -> BaseSort   (reaches the root independently — untouched)
    //   MySort3 -> NewSort    (aliases MySort1, so it follows)
    //   BaseSort -> BaseSort  (the root is never overloaded)
    //
    // Alias-collapse (`Mint.existing`) gives all three aliases BaseSort's Index, so the
    // Index-keyed overlay alone has ONE key for four names. Two things make the spec hold:
    // the model's LEXICAL run (a mapping is a `(namespace, name)` pair) and `Done.via` (the
    // one-hop alias edge, so MySort3 can ask whether MySort1 is mapped).
    const ctx = try fixtureCtx(arena, io, "/t/lex.b4m",
        \\sort BaseSort
        \\sort MySort1 = BaseSort
        \\sort MySort2 = BaseSort
        \\sort MySort3 = MySort1
        \\sort NewSort
        \\const useOne: MySort1
        \\const useTwo: MySort2
        \\const useThree: MySort3
        \\model SubstituteSorts {
        \\  MySort1: NewSort
        \\  }
    );
    const f = try ctx.fileIndex("/t/lex.b4m");
    const mname = try ctx.interner.internString("SubstituteSorts");

    var eng = Engine.init(arena, ctx, ctx.io);
    defer eng.deinit();
    _ = try eng.rack(try new(arena, .{ .file = f, .name = mname, .loc = 0 }));
    // resolution is DEMAND-DRIVEN: racking the model alone demands only the names its block
    // mentions, so the sibling alias and the chained one must be demanded explicitly.
    for ([_][]const u8{ "BaseSort", "MySort1", "MySort2", "MySort3", "NewSort" }) |n| {
        _ = try eng.rack(try FetchTask.new(arena, .{ .file = f, .name = try ctx.interner.internString(n), .loc = 0 }));
    }
    try eng.run();
    try testing.expectEqual(eng.racked, eng.completed);
    try testing.expectEqual(@as(usize, 0), ctx.sink.list.items.len);

    const ns = try ctx.interner.namespace(.universe, f);
    const model_ix = (ctx.idents.lookup(io, .{ .namespace = ns, .name = mname }).?).done.index;

    const base = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("BaseSort") }).?).done.index;
    const new_sort = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("NewSort") }).?).done.index;
    const s1 = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("MySort1") }).?).done.index;
    const s2 = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("MySort2") }).?).done.index;
    const s3 = (ctx.idents.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("MySort3") }).?).done.index;

    // DIAGNOSTIC DUMP while this is red: print what each name resolves to, so a reader sees
    // the collapse rather than inferring it from one failed assertion.
    // resolution goes through `IdentKV.modelImage`: `applyModel` alone keys on the Index,
    // which alias-collapse has made identical for all four spellings.
    const image = struct {
        fn of(c: *Context, m: InternPool.Index, n: InternPool.Index, nm: []const u8) !InternPool.Index {
            const k: IdentKV.Key = .{ .namespace = n, .name = try c.interner.internString(nm) };
            return c.idents.modelImage(c.io, m, k, c.idents.lookup(c.io, k).?.done);
        }
    };
    _ = .{ s1, s2, s3 }; // demanded above so every name is resolved; the images are read by name

    // the MAPPED name moves
    try testing.expectEqual(new_sort, try image.of(ctx, model_ix, ns, "MySort1"));
    // the name that ALIASES the mapped one FOLLOWS it — one hop up `Done.via`
    try testing.expectEqual(new_sort, try image.of(ctx, model_ix, ns, "MySort3"));
    // the SIBLING alias does NOT move — it reaches the root independently
    try testing.expectEqual(base, try image.of(ctx, model_ix, ns, "MySort2"));
    // nor does the ROOT itself
    try testing.expectEqual(base, try image.of(ctx, model_ix, ns, "BaseSort"));
}
