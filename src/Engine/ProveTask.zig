//! The prove task — produces a FACT (axiom or theorem) on demand. Racked by the parse
//! scan for each requested (root-file) theorem, and by a read pass for each CITED fact
//! that is absent from FactKV. See memory `provetask-step-walk-design`.
//!
//! ENTRY PROTOCOL (FactKV.claimOrLookup):
//!   - proven               -> someone already produced it; complete.
//!   - in_flight (another)  -> SUSPEND blocked on that task.
//!   - in_flight (SELF)     -> we own it and were RESUMED mid-proof — continue.
//!   - claimed              -> we own it; produce.
//!
//! PRODUCTION: find the declaration by name in the file's parsed AST.
//!   - AXIOM: a leaf — read-pass its formula (rack fetches, suspend), elaborate, reify,
//!     publish. No proof.
//!   - THEOREM: the real one — goal phase (read-pass + elaborate the stated formula),
//!     then the WALK phase: `Walk.drive` with the `Prove` driver steps through the proof
//!     (each step read-passes, suspending at the step on any missing global; resume
//!     re-drives from the reified cursor); on done, `Prove.finish` kernel-checks the
//!     whole lowering and the goal reifies + publishes.
//!   - hole / schema: not yet supported (diagnosed; red until the Phase-5 rebuilds).
//!
//! A FAILED proof publishes NOTHING: the FactKV entry stays in_flight-ours, so demanders
//! of this fact stay parked (a wedge — the engine still terminates; the root-cause
//! diagnostic is in the sink; wedge REPORTING is deferred).
//!
//! The payload is MUTABLE task state (run takes `*ProveTask`): the goal TermId, the Walk
//! (whose frame stack IS the resumable cursor), and the Prove driver all live across
//! suspends, arena-resident.

const std = @import("std");
const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
const InternPool = @import("../InternPool.zig");
const IdentKV = @import("../IdentKV.zig");
const FetchTask = @import("FetchTask.zig");
const StrId = InternPool.StrId;
const term = @import("../term.zig");
const print = @import("../print.zig");
const Engine = @import("../Engine.zig");
const Context = @import("../Context.zig");
const FactKV = @import("../FactKV.zig");
const Walk = @import("ProveTask/Walk.zig");
const RefScan = @import("ProveTask/RefScan.zig");
const Elab = @import("ProveTask/Elab.zig");
const Prove = @import("ProveTask/Prove.zig");
const Schema = @import("ProveTask/Schema.zig");
const Accelerants = @import("../Accelerants.zig");
const Demand = @import("ProveTask/Demand.zig");
const Expand = @import("Expand.zig");
const perf = @import("../perf.zig");
const Delaborate = @import("ProveTask/Delaborate.zig");

const ProveTask = @This();

/// the `.file` entity Index of the fact's home file (not the dense FileId — the pool
/// identity, which the namespace is built from). For a schema INSTANCE, this is the
/// SCHEMA's file (its body/steps resolve there; the fact is minted in its namespace).
file: InternPool.Index,
name: InternPool.StrId,
/// the DEMANDING reference's source offset — where "reference not found" / "not a fact"
/// points. Relative to `loc_file` (the citing file), NOT `file` (a cross-file citation
/// demands into an imported `file`). 0 for the root scan (the decl is its own site).
loc: u32 = 0,
/// the file `loc` indexes into; `null` = relative to `file` (a same-file / root demand).
loc_file: ?InternPool.Index = null,
/// the file the PROOF's own offsets index, when it is not `file`: a generated proof declared beside
/// the laws a substitution sent it to, whose offsets are the citing step's
step_file: ?InternPool.Index = null,
/// the MODEL this fact is proved THROUGH (Step 13): `.universe` (default) = an ordinary
/// proof; a model M = a TRANSFER, where `[by model(M) src.thm]` racks a ProveTask keyed on
/// `(M, file)` that re-proves `src.thm`'s proof with every global remapped via M's overlay.
/// The fact is minted in the namespace `(model, file)`, so two models of one source give
/// distinct transferred facts.
model: InternPool.Index = .universe,
/// THE PROOF TREE's parent edge: the `(namespace, name)` of the proof that DEMANDED this
/// one, or null for a root (a theorem the run was asked to check). Recorded against the
/// published fact by `recordProofParent`, so the chain can be walked back from any fact to
/// the root that wanted it. See `Context.proof_parent`.
///
/// A KEY rather than a fact Index because the demander's Index does not exist yet — a
/// fact interns its FORMULA, so it only exists once elaborated, while the demander knows
/// its own `(namespace, name)` from the start.
///
/// Set by whoever racks the task; the three root sites (ParseTask's root scan, twice, and
/// `Context.loadRoots`) leave it null.
parent: ?FactKV.Key = null,
/// a SCHEMA INSTANCE payload (Step 12): present iff this task proves a monomorphized
/// schema instance rather than a named decl. Carries the schema decl locator + the bound
/// args (durable TermOffs — copied into the task's own scratchpad on the first run). When
/// set, `run` builds State from it directly, bypassing the name-scan `locate`.
instance: ?Instance = null,
/// THE INSTANCE CHAIN: the schema-instance proofs above this one, innermost first, each naming its
/// task and schema. Set only on an instance task, by the proof that instantiated it. A schema's
/// proof is the same at every instance, so an instance already in progress up the chain is a
/// cycle, and a schema repeated along it is a regress that never ends; both are refused at the
/// instantiation (`Prove.checkChain`). Null for a root, or a proof no instance demanded.
chain: ?*const ChainLink = null,
/// resumable production state; created on the first owning entry.
st: ?*State = null,
/// Proof expansions in progress across a suspension (`Expand.Resumable`): [0] the proof as
/// checked, [1] a transfer's source-space twin.
expansions: [2]?*Expand.Resumable = .{ null, null },
/// `locate`'s Prove, kept while its expansion is suspended (the expansion lives on its arena).
parked_prove: ?*Prove = null,
/// Is this task checking an accelerant's generated proof (an instance of a synthetic schema)?
/// Decided on the first entry and cached; `--perf` counts the task's work as synthetic.
synthetic: ?bool = null,

/// One schema-instance proof in a chain: its task, its schema, and the instance above it.
pub const ChainLink = struct {
    task: Engine.TaskIndex,
    schema_file: InternPool.Index,
    schema_name: StrId,
    up: ?*const ChainLink,
};

/// A schema-instance production request. `args` are DURABLE (reify'd by the citer into
/// `extra`) so they survive the payload and cross into the instance's own scratchpad.
pub const Instance = struct {
    schema_name: StrId, // the schema decl's name — resolved via the by-name AST registry
    params: []const StrId, // param names, in order (for schema_args keys + read-pass skip)
    args: []const DurableArg, // one per param, in order
    /// SOURCE-space twins of `args` (same slice outside a model transfer): bound with the model
    /// OFF, so a source-space pass inside the instance (accelerant producers' inputs — see
    /// Prove.source_formulas) substitutes source terms for the params, never target ones.
    args_source: []const DurableArg,
};

/// A schema argument as durable pool data (mirrors `Schema.SchemaArg` with TermOffs).
/// `copyIn`'d into the instance task's scratchpad to rebuild the live `Schema.SchemaArg`.
pub const DurableArg = union(enum) {
    value: struct { off: InternPool.TermOff, sort: term.SortId },
    lambda: struct {
        off: InternPool.TermOff,
        params: []const StrId,
        arg_sorts: []const term.SortId,
        result_sort: term.SortId,
    },
};

const State = struct {
    source: []const u8,
    /// The dense FileId `source` belongs to — every diagnostic this proof records indexes
    /// it. Carried on the state rather than read from the sink so a diagnostic's file is a
    /// value, not ambient (see diagnostics.zig).
    file: u32,
    ns: InternPool.Index,
    decl: Decl,
    walk: *Walk,
    prove: *Prove,
    /// the elaborated stated formula (axiom assertion / theorem goal / schema-instance body);
    /// null until the goal phase completes.
    goal: ?term.TermId = null,
    goal_loc: u32,

    const Decl = union(enum) {
        /// `admitted`: a THEOREM taken at its statement (`Verify.within_roots`). It is a leaf like
        /// an axiom but publishes as a theorem, so a model transfer that cites it still re-proves
        /// it under the model rather than demanding the model discharge it.
        axiom: struct { formula: *const ast.Expr, admitted: bool = false, generated: bool = false },
        theorem: struct { formula: *const ast.Expr, steps: []const ast.Step },
        /// a schema INSTANCE: the schema's body is the goal, its steps are the proof, both
        /// elaborated with `prove.schema_args` (already installed) resolving the params.
        instance: struct { formula: *const ast.Expr, steps: ?[]const ast.Step },
        /// a `hole`: axiom-shaped (its assertion IS the fact, a leaf), but tracked as a hole —
        /// published like an axiom AND registered in `ctx.hole_taint` under its own name, so
        /// dependents inherit the taint. Default mode rejects a hole-resting result; --draft
        /// allows. `name` is the hole's own StrId (its taint seed).
        hole: struct { formula: *const ast.Expr, name: InternPool.StrId, cites: InternPool.StrId = .none },
    };
};

/// Package a payload into a rack-ready `Engine.Task` (arena-allocated payload + typed
/// erased run), mirroring `ParseTask.new` / `FetchTask.new`.
pub fn new(arena: std.mem.Allocator, payload: ProveTask) std.mem.Allocator.Error!Engine.Task {
    const p = try arena.create(ProveTask);
    p.* = payload;
    return .{ .payload = p, .run = &runErased, .on_done = &releaseErased };
}

/// `Task.on_done`: the engine calls this once when the task concludes. Frees the Prove
/// driver's `task_arena` (its scratch pool). Guarded on `st`: the early-return paths
/// (`.proven` already, a fact alias, a schema locator, a diagnosed `locate`) conclude
/// without ever building a State, so there is no Prove and nothing to free.
fn releaseErased(payload: *anyopaque) void {
    const task: *ProveTask = @ptrCast(@alignCast(payload));
    if (task.st) |st| st.prove.deinit();
}

/// One `  <param> := <argument>` line per schema parameter, for `--trace-facts`.
///
/// The args are DURABLE (`TermOff` into the InternPool) while the renderer wants a `TermId` in
/// a live pool, so each is copied into a scratch pool first. A lambda argument prints its
/// parameter list, since that is what distinguishes `induction(fun k => P(k))` from
/// `induction(fun k => Q(k))` — the whole point of expanding the hash.
///
/// Best-effort: a line that cannot be rendered is skipped rather than failing the run. This is
/// a diagnostic, and a trace that drops a row is better than a check that dies.
fn traceInstance(self: *Context, inst: Instance) void {
    var scratch: term.Pool = .init(self.arena, self.gpa);
    for (inst.params, inst.args) |pname, arg| {
        const rendered = renderArg(self, &scratch, arg) orelse continue;
        const line = std.fmt.allocPrint(self.arena, "          {s} := {s}\n", .{ self.interner.stringBytes(pname), rendered }) catch continue;
        self.traceLine(line);
    }
}

/// One schema argument as display text, or null if it cannot be rendered.
///
/// The args are DURABLE (`TermOff` into the InternPool) while the renderer wants a `TermId` in
/// a live pool, so each is copied into `scratch` first. A lambda prints its parameter list,
/// since that is what distinguishes `induction(fun k => P(k))` from `induction(fun k => Q(k))`
/// — the whole point of expanding a hash.
fn renderArg(self: *Context, scratch: *term.Pool, arg: DurableArg) ?[]const u8 {
    return switch (arg) {
        .value => |v| blk: {
            const id = scratch.copyIn(self.interner, v.off) catch break :blk null;
            break :blk print.render(self.arena, scratch, self.interner, id) catch null;
        },
        .lambda => |l| blk: {
            const id = scratch.copyIn(self.interner, l.off) catch break :blk null;
            const body = print.render(self.arena, scratch, self.interner, id) catch break :blk null;
            var buf: std.ArrayList(u8) = .empty;
            buf.appendSlice(self.arena, "fun ") catch break :blk null;
            for (l.params, 0..) |lp, i| {
                if (i != 0) buf.appendSlice(self.arena, ", ") catch break :blk null;
                // TRIM AT `#`, as `print.displayName` does: the prover disambiguates
                // same-named eigenvariables of sibling `fix` blocks by appending `#<n>`,
                // and `#` cannot occur in a userland identifier, so trimming recovers what
                // the author wrote. Without this the trace leaks `k#45` for a plain `k`.
                const raw = self.interner.stringBytes(lp);
                const shown = if (std.mem.indexOfScalar(u8, raw, '#')) |at| raw[0..at] else raw;
                buf.appendSlice(self.arena, shown) catch break :blk null;
            }
            buf.appendSlice(self.arena, " => ") catch break :blk null;
            buf.appendSlice(self.arena, body) catch break :blk null;
            break :blk buf.items;
        },
    };
}

/// `query instance`: if THIS task is the instance whose hash was asked about, record the
/// decoded preimage. Called from the same site `--trace-facts` expands at, because that is
/// where the payload is still in hand.
///
/// MATCHES ON THE NAME, never on a recomputed hash. `task.name` is already
/// `<schema>{<hash>}` — the engine minted it from `Schema.instanceHash` — so comparing against
/// the queried hash is exact, and the six per-accelerant hash recipes, the model-transfer
/// parameter extension and the reserved-slot rule are all somebody else's problem by then.
///
/// The author may paste either spelling, so a bare hash matches the `{…}` suffix and a full
/// `induction{…}` matches the whole name.
fn decodeInstance(self: *Context, task: *const ProveTask, inst: Instance, ns: InternPool.Index) void {
    const wanted = self.verify.decode_instance orelse return;
    const name = self.interner.stringBytes(task.name);
    const matches = std.mem.eql(u8, name, wanted) or blk: {
        // bare-hash form: the name's LAST `{…}` group equals what was asked. The last, because
        // an accelerant's synthetic schema is itself named `specialize{A}`, so its instance is
        // `specialize{A}{B}` and only the outer `{B}` is the instance hash.
        if (!std.mem.endsWith(u8, name, "}")) break :blk false;
        const open = std.mem.lastIndexOfScalar(u8, name[0 .. name.len - 1], '{') orelse break :blk false;
        break :blk std.mem.eql(u8, name[open + 1 .. name.len - 1], wanted);
    };
    if (!matches) return;

    var buf: std.ArrayList(u8) = .empty;
    const add = struct {
        fn f(a: std.mem.Allocator, b: *std.ArrayList(u8), comptime fmt: []const u8, args: anytype) void {
            const s = std.fmt.allocPrint(a, fmt, args) catch return;
            b.appendSlice(a, s) catch {};
        }
    }.f;

    add(self.arena, &buf, "{s}\n", .{name});
    add(self.arena, &buf, "  schema: {s}\n", .{self.interner.stringBytes(inst.schema_name)});
    if (task.model != .universe) {
        add(self.arena, &buf, "  model:  model#{d}\n", .{@intFromEnum(task.model)});
    }
    add(self.arena, &buf, "  in:     ns#{d}\n", .{@intFromEnum(ns)});

    var scratch: term.Pool = .init(self.arena, self.gpa);
    for (inst.params, inst.args) |pname, arg| {
        const rendered = renderArg(self, &scratch, arg) orelse continue;
        add(self.arena, &buf, "  {s} := {s}\n", .{ self.interner.stringBytes(pname), rendered });
    }
    // A MODEL TRANSFER keeps source-space twins of the args, and the hash is over `args` — so
    // reporting only one side would mislead about what the instance actually is. Shown only
    // when they differ, which outside a transfer they do not (same slice).
    if (inst.args_source.ptr != inst.args.ptr) {
        add(self.arena, &buf, "  (source-space arguments, before the model mapping)\n", .{});
        for (inst.params, inst.args_source) |pname, arg| {
            const rendered = renderArg(self, &scratch, arg) orelse continue;
            add(self.arena, &buf, "  {s} := {s}\n", .{ self.interner.stringBytes(pname), rendered });
        }
    }
    self.noteDecodedInstance(buf.items);
}

fn runErased(self: *Context, payload: *anyopaque, h: *Engine.Handle) std.mem.Allocator.Error!void {
    const task: *ProveTask = @ptrCast(@alignCast(payload));
    return run(self, task, h);
}

pub fn run(self: *Context, task: *ProveTask, h: *Engine.Handle) std.mem.Allocator.Error!void {
    perf.bump(.prove_runs);
    const synthetic = task.synthetic orelse blk: {
        const is = if (task.instance) |inst| self.isSyntheticName(inst.schema_name) else false;
        task.synthetic = is;
        break :blk is;
    };
    if (synthetic) perf.beginSynthetic();
    defer if (synthetic) perf.endSynthetic();
    // the fact's identity namespace is `(model, file)` — `.universe` for an ordinary proof,
    // model M for a transfer (so `(M,file) src.thm` is a distinct fact from the source).
    const ns = try self.interner.namespace(task.model, task.file);
    const key = FactKV.Key{ .namespace = ns, .name = task.name };
    if (self.verify.trace_facts) {
        const line = std.fmt.allocPrint(self.arena, "[prove] task#{d} = {s} in ns#{d} (model#{d})\n", .{ @intFromEnum(h.self_index), self.interner.stringBytes(task.name), @intFromEnum(ns), @intFromEnum(task.model) }) catch "";
        self.traceLine(line);
        // A SCHEMA INSTANCE's name is a HASH of its arguments, so the line above says only
        // *which* instance in the sense that two identical instantiations collide. Expand the
        // preimage right here, where it is still in hand: `task.instance` carries
        // `(schema_name, params, args)` reified durably at the naming site, so each parameter
        // can be shown bound to the argument it was instantiated at.
        //
        // This is the cheap half of decoding `Schema{hash}`: the
        // expensive half is re-deriving a preimage from a hash AFTER the run, which needs a
        // candidate enumeration and knowledge of which accelerant minted the name. Printing it
        // at the moment it is minted removes most of the need for that.
        if (task.instance) |inst| traceInstance(self, inst);
    }
    // `query instance` is independent of tracing: it wants ONE instance's preimage, not the
    // whole run's narration, so it must not require `--trace-facts` to be on.
    if (self.verify.decode_instance != null) {
        if (task.instance) |inst| decodeInstance(self, task, inst, ns);
    }
    switch (try self.facts.claimOrLookup(self.io, key, h.self_index)) {
        .proven => return,
        .in_flight => |owner| {
            if (owner != h.self_index) {
                h.suspendOn(owner);
                return;
            }
            // ours — resumed mid-proof; fall through and continue.
        },
        .claimed => {},
    }

    // the fact's file must be PARSED before `locate` can scan its decls (lazy parsing,
    // Step 11): demand its parse and suspend if it isn't ready. Runs before `locate` on
    // the first entry; on a resume `st` is already built so we skip straight past.
    if (task.st == null) switch (try self.demandParse(h, task.file)) {
        .parsed => {},
        .parsing => |t| return h.suspendOn(t),
        .unparsed => {}, // undiscovered — locate reports the internal wiring error
    };

    // FACT ALIAS (`theorem foo = bar.baz` / `axiom foo = bar.baz`): bind `foo` to the origin
    // fact's Index — no goal/steps to walk, no State. Handled here (before `locate`, which
    // builds the normal proof State) since it's a distinct, State-less flow. Idempotent across
    // resumes: an alias never sets `task.st`, so each resume re-peeks and re-resolves.
    if (task.st == null and task.instance == null) {
        switch (try factAlias(self, task, h, key)) {
            .handled => return,
            .not_alias => {},
        }
        // A SCHEMA (a params-carrying axiom/theorem/hole) is a fact with no ground formula:
        // publish its LOCATOR into FactKV and stop (no goal/steps to walk). The instantiation
        // path reads it back + re-reads params/body from the AST. State-less, like factAlias.
        switch (try schemaLocator(self, task, h, key)) {
            .handled => return,
            .not_alias => {},
        }
    }

    const st = task.st orelse blk: {
        const st = if (task.instance) |inst|
            (try buildInstanceState(self, task, h, ns, inst)) orelse return // diagnosed
        else
            (try locate(self, task, h, ns)) orelse return; // diagnosed; no publish
        task.st = st;
        break :blk st;
    };
    st.prove.h = h; // each (re)entry gets a fresh handle; racking goes through it

    // GOAL PHASE: the stated formula's own read pass + elaboration ("step -1"). Extracted
    // into `elaborateGoalInto` so the trusted `--fast` shape-check reuses the SAME
    // relativization logic (see `Prove.elaborateFactStatement`). A `.suspended` blocked on a
    // missing ref (already `suspendOn`'d); a `.done` with `st.goal` still null = a diagnosed
    // Recover (no publish) — return exactly as the inline code did.
    if (st.goal == null) switch (try elaborateGoalInto(self, task, h, st)) {
        .suspended => return,
        .done => if (st.goal == null) return, // diagnosed Recover — no publish
    };

    switch (st.decl) {
        .axiom => |a| {
            // an axiom is a LEAF: its assertion IS the fact. It SEEDS the axiom taint (it rests
            // on itself), and its declaring file is recorded so `--axioms` can cite file:line.
            const off = try st.prove.pool.reify(st.goal.?, self.interner);
            // mint, record, THEN commit: the fact must not be visible before its taint is.
            const fact = try self.facts.mint(key, if (a.admitted) .theorem else .axiom, off, st.goal_loc);
            try self.recordAxiomTaint(fact, try self.arena.dupe(InternPool.Index, &.{fact}));
            try self.recordAxiomOrigin(fact, .{ .name = task.name, .file = task.file, .loc = st.goal_loc });
            try self.facts.commit(self.io, key, fact);
        },
        .theorem => |t| return proveSteps(self, task, h, st, key, t.steps),
        .instance => |i| {
            // a schema instance: re-check the schema's proof at this instance (comptime
            // semantics — the proof may hold for some args and fail for others). A
            // non-proof-carrying schema (an axiom-schema, no steps) → trust the
            // monomorphization and publish a leaf fact. (Trust of the CITING accelerant/
            // instantiation word is applied at the CITING STEP — a trusted citation never
            // racks this task at all — so there is no per-instance trust bit here.)
            if (i.steps) |steps| return proveSteps(self, task, h, st, key, steps);
            const off = try st.prove.pool.reify(st.goal.?, self.interner);
            const fact = try self.facts.mint(key, .theorem, off, st.goal_loc);
            try self.recordProofParent(fact, task.parent); // proof tree: an instance is a node
            // an AXIOM-schema's instance is a trusted monomorphization: it rests on the schema
            // itself. Seed the axiom taint with the schema's LOCATOR (what `--axioms` reports
            // and `--library` counts as used), plus whatever the statement's read pass cited.
            var axs: std.ArrayList(InternPool.Index) = .empty;
            const sns = try self.interner.namespace(.universe, task.file);
            if (self.facts.lookup(self.io, .{ .namespace = sns, .name = task.instance.?.schema_name })) |sst| if (sst == .proven) {
                try axs.append(self.arena, sst.proven);
            };
            try axs.appendSlice(self.arena, st.prove.axioms_used.items);
            if (axs.items.len > 0) try self.recordAxiomTaint(fact, axs.items);
            // a HOLE-schema's instance rests on a hole: disclose it exactly as a ground hole is
            // (reached at the schema's declaration, so strict rejects it unless it cites a
            // source and `--axioms` marks it), and seed the hole taint for its dependents.
            if (holeSchemaAt(self, task.file, task.instance.?.schema_name)) |hd| {
                try self.recordHoleReached(hd);
                try self.recordHoleTaint(fact, try self.arena.dupe(InternPool.StrId, &.{hd.name}));
            }
            try self.facts.commit(self.io, key, fact);
        },
        .hole => |hh| {
            // a hole is treated as an AXIOM everywhere except HERE: publish the leaf (its
            // assertion IS the fact) so its dependents can proceed AND record the reached hole
            // (name + location) so the summary can DISCLOSE EVERY hole site. The default-mode
            // REJECT (a hole-reaching result isn't complete) and the --draft ALLOW happen at the
            // summary — publishing here lets us reach + report all hole sites, not just the
            // first. See [[hole-mechanism]].
            const off = try st.prove.pool.reify(st.goal.?, self.interner);
            const fact = try self.facts.mint(key, .axiom, off, st.goal_loc);
            try self.recordHoleReached(.{ .name = hh.name, .file = task.file, .loc = st.goal_loc, .cites = hh.cites });
            // a hole is an axiom to the kernel, so it seeds the axiom taint like one; the
            // `--axioms` report tells the two apart by consulting `holes_reached`.
            try self.recordAxiomTaint(fact, try self.arena.dupe(InternPool.Index, &.{fact}));
            try self.recordAxiomOrigin(fact, .{ .name = hh.name, .file = task.file, .loc = st.goal_loc });
            // the hole rests on ITSELF (the taint seed) — so any dependent inheriting this fact's
            // taint records this hole in its blast-radius.
            try self.recordHoleTaint(fact, try self.arena.dupe(InternPool.StrId, &.{hh.name}));
            try self.facts.commit(self.io, key, fact);
        },
    }
}

/// The stated formula's read pass + elaboration into `st.prove.pool` (the goal phase).
/// Returns `.suspended` (a ref wasn't ready — `h.suspendOn` was called; `run` returns) or
/// `.done`. On a diagnosed Recover it leaves `st.goal` null and returns `.done` (the caller
/// treats null-goal as a no-publish return). Behaviour is IDENTICAL to the former inline
/// block; it is a function so `Prove.elaborateFactStatement` shares the relativization.
fn elaborateGoalInto(self: *Context, task: *ProveTask, h: *Engine.Handle, st: *State) std.mem.Allocator.Error!enum { done, suspended } {
    const formula = switch (st.decl) {
        inline else => |d| d.formula,
    };
    // The scan's references are consumed by `resolveRefs` here and never kept: task scratch.
    var scanner = RefScan.init(st.prove.taskArena(), self.interner, st.source, st.walk);
    scanner.schema_params = st.prove.schema_params;
    scanner.ctx = self;
    scanner.file = task.file;
    scanner.loc_file = st.prove.step_file;
    const refs = try scanner.scanFormula(formula);
    // resolve in the RESOLUTION ns (st.prove.ns = universe-of-file), not the identity
    // ns — a model transfer's source names resolve there + get overlay-redirected.
    if (try Demand.resolveRefs(self, h, task.file, st.prove.ns, st.prove.model, st.prove.self_key, refs)) |blocker| {
        h.suspendOn(blocker);
        return .suspended;
    }
    // the goal elaborates into the PROOF's scratchpad (st.prove.pool) — the same pool
    // its steps and the kernel check use, and that it reifies back from at publish.
    var e = Elab.init(self.arena, self.io, self, self.interner, &self.idents, st.prove.pool, self.sink, st.source, st.walk, st.prove.ns, &st.prove.fresh_counter);
    e.schema_args = st.prove.schema_args; // resolve schema params (null in ordinary proofs)
    e.model = st.prove.model; // remap source globals for a model transfer (identity else)
    // a guarded application in the STATEMENT owes its obligation just as one in a step does —
    // it is looked up in the statement's own knowledge (a binder / antecedent teaches: a
    // self-relativized `forall d; d != ZERO -> …` discharges; a bare `div(ONE, ZERO)` does not).
    st.prove.known.missed = false;
    e.known = &st.prove.known;
    e.known_block = @enumFromInt(0);
    e.in_statement = true; // suppress refined-sort arg obligations in the statement (guard-oper only)
    // A DEFINITION CLAUSE is not a claim with a proof behind it: nothing else will ever owe the
    // guards of the applications in its body, so the clause owes them itself (see `Elab.defining`).
    // Read in its own file only: a model transfer restates the clause over the target's guards.
    if (st.decl == .axiom and !st.decl.axiom.generated and (st.prove.model == InternPool.Index.none or st.prove.model == .universe)) {
        if (InternPool.definitionClauseParts(self.interner.stringBytes(task.name))) |parts| {
            e.in_statement = false;
            e.defining = try self.interner.internString(parts.symbol);
        }
    }
    const typed = e.requireProp(e.elaborateExpr(formula) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .done, // diagnosed; no publish (st.goal stays null)
    }, formula) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .done,
    };
    if (st.prove.known.missed) { // a statement carries no obligation; a miss here is diagnosed as one anyway
        for (st.prove.known.misses.items) |m| {
            const text = e.renderProp(m.prop) catch return error.OutOfMemory;
            if (e.defining) |symbol| {
                self.sink.add(st.file, m.loc, "the definition of '{s}' owes '{s}', which its clause does not state; state it as a `when` condition on the clause (or a `requires` on '{s}', which every caller then owes)", .{ self.interner.stringBytes(symbol), text, self.interner.stringBytes(symbol) }) catch return error.OutOfMemory;
            } else {
                self.sink.add(st.file, m.loc, "unproved obligation: '{s}'", .{text}) catch return error.OutOfMemory;
            }
        }
        return .done;
    }
    st.goal = typed.id;
    return .done;
}

/// Drive the Walk over `steps` proving `st.goal`; on success reify + publish the fact.
/// Shared by ordinary theorems and proof-carrying schema instances.
fn proveSteps(self: *Context, task: *ProveTask, h: *Engine.Handle, st: *State, key: FactKV.Key, steps: []const ast.Step) std.mem.Allocator.Error!void {
    switch (try st.walk.drive(steps, st.prove)) {
        .blocked => |blocker| {
            h.suspendOn(blocker);
            return;
        },
        .failed => return, // diagnosed; no publish
        .done => {
            if (!try st.prove.finish(st.goal.?, st.goal_loc)) return; // no publish
            const off = try st.prove.pool.reify(st.goal.?, self.interner);
            // mint, record, THEN commit: the fact must not be visible before its taint is.
            const fact = try self.facts.mint(key, .theorem, off, st.goal_loc);
            try self.recordProofParent(fact, task.parent); // proof tree: a proved theorem is a node
            // record the HOLES this proof transitively rests on (blast-radius report only).
            if (st.prove.holes_used.items.len > 0)
                try self.recordHoleTaint(fact, st.prove.holes_used.items);
            // record the AXIOMS this proof transitively rests on (the `--axioms` report only).
            if (st.prove.axioms_used.items.len > 0)
                try self.recordAxiomTaint(fact, st.prove.axioms_used.items);
            // and the model transfers its own steps cite (the same report)
            if (st.prove.transfers_used.items.len > 0)
                try self.recordTransfers(fact, st.prove.transfers_used.items);
            try self.facts.commit(self.io, key, fact);
        },
    }
}

/// Record a demand-site diagnostic against the file `task.loc` is relative to — the
/// DEMANDER (`loc_file`), or `file` for a same-file / root demand — so the offset renders
/// against the right source.
fn demandDiag(self: *Context, task: *ProveTask, comptime fmt: []const u8, args: anytype) std.mem.Allocator.Error!void {
    const loc_file = task.loc_file orelse task.file;
    const fid = self.fileOf(loc_file) orelse return; // undiscovered: nowhere to anchor
    self.sink.add(@intFromEnum(fid), task.loc, fmt, args) catch return error.OutOfMemory;
}

/// Find the fact's declaration in its file's parsed AST and build the production state.
/// Null = diagnosed (missing / not-a-fact / unsupported kind); the task completes
/// without publishing.
const AliasOutcome = enum { handled, not_alias };

/// FACT ALIAS resolution (`axiom/theorem LOCAL = TARGET`). `handled` = published (bound
/// LOCAL to the origin fact), SUSPENDED (blocked on the origin's ProveTask; resume re-runs),
/// or DIAGNOSED (no publish). `not_alias` = the decl is not a fact alias (fall through to the
/// normal locate/prove path). Mirrors resolveRefs' `.fact` path: qualifier → import → target
/// file/ns, then FactKV demand.
fn factAlias(self: *Context, task: *ProveTask, h: *Engine.Handle, key: FactKV.Key) std.mem.Allocator.Error!AliasOutcome {
    const fid = self.fileOf(task.file) orelse return .not_alias; // locate reports it
    const decl = self.declOf(fid, task.name) orelse {
        // A DEFINITION CLAUSE OF AN ALIASED SYMBOL. `oper sub = real.sub` carries real.sub's
        // clauses under THIS file's spelling: `definition{sub}{k}` here — the name `polynomial`
        // emits and `[by definition(k) sub]` writes — is an alias of the origin's clause k. A
        // two-role file leans on this to speak of ℝ's `sub` in its own spelling, which a model
        // can then discharge arm for arm (`ModelTask.definitionOrigin`).
        const parts = InternPool.definitionClauseParts(self.interner.stringBytes(task.name)) orelse return .not_alias;
        const sym_id = self.interner.internString(parts.symbol) catch return error.OutOfMemory;
        const sym_decl = self.declOf(fid, sym_id) orelse return .not_alias;
        const sym_alias: ast.Alias = switch (sym_decl.*) {
            .oper => |f| switch (f) {
                .alias => |x| x,
                .local => return .not_alias,
            },
            .pred => |p| switch (p) {
                .alias => |x| x,
                .local => return .not_alias,
            },
            .constant => |c| switch (c) {
                .alias => |x| x,
                .local => return .not_alias,
            },
            else => return .not_alias,
        };
        const arm = std.fmt.parseInt(usize, parts.arm, 10) catch return .not_alias;
        var clause_tok = sym_alias.target;
        clause_tok.name = try self.interner.definitionClauseName(self.arena, self.interner.stringBytes(sym_alias.target.name), arm);
        return bindAlias(self, task, h, key, clause_tok);
    };
    const alias: ast.Alias = switch (decl.*) {
        // `fact X = ns.y` — the kind-agnostic re-export, alias-only by construction.
        .fact => |x| x,
        .axiom => |a| switch (a) {
            .alias => |x| x,
            .local => return .not_alias,
        },
        .theorem => |t| switch (t) {
            .alias => |x| x,
            .local => return .not_alias,
        },
        else => return .not_alias,
    };
    return bindAlias(self, task, h, key, alias.target);
}

/// Bind the alias `key` to the fact its `target` token names (resolved in `task.file`): the
/// shared tail of a written fact alias and of an aliased definition symbol's clause.
fn bindAlias(self: *Context, task: *ProveTask, h: *Engine.Handle, key: FactKV.Key, target_tok: lexer.Token) std.mem.Allocator.Error!AliasOutcome {
    const fid = self.fileOf(task.file) orelse return .not_alias;
    const alias_target = target_tok;
    const target = (try demandFactTarget(self, task, h, alias_target)) orelse return .handled; // suspended/diagnosed
    // A `fact` alias is a RE-EXPORT, so it is the other way a lemma could leave its file: the
    // citation that reads the alias is local and passes `Site.requireExported`, while the
    // alias itself crosses the boundary. Checked here, where the ORIGIN file and name are
    // known. (Same file = local vocabulary; `.b4m` has no sub-file scope.)
    if (target.file != task.file) {
        if (self.fileOf(target.file)) |ofid| {
            if (self.declOf(ofid, target.name)) |od| {
                if (od.* == .theorem and od.theorem == .local and od.theorem.local.fact.visibility != .theorem) {
                    const what: []const u8 = if (od.theorem.local.fact.visibility == .lemma)
                        "a `lemma`: it is not exported, so another file cannot re-export it either"
                    else
                        "an `exercise`: nothing may cite or re-export it, from any file";
                    try self.sink.add(@intFromEnum(fid), alias_target.start, "'{s}' is {s}. Make it a `theorem` where it is declared (and add its `intheory` entry).", .{ self.interner.stringBytes(target.name), what });
                    return .handled;
                }
            }
        }
    }
    var origin = target.index;
    // the hop is recorded with the collapse: a model maps NAMES, so resolving this alias
    // under one must be able to ask whether its immediate target is mapped (`FactKV.modelImage`).
    const via = FactKV.Key{ .namespace = try self.interner.namespace(.universe, target.file), .name = target.name };
    // A MODEL THAT NAMES THIS ALIAS DISCHARGES IT. A `<-` written at the alias (or at a name up
    // its chain) makes the alias denote the discharging local fact, whatever its origin's kind —
    // this is how a two-role source file states its interface: `fact theMagnitudeOfAProduct =
    // real_abs.absOfAProduct` is ℝ's theorem at home and ℂ's `absMul` under ℂ's model. Asked by
    // name, exactly as a citation is. The transfer below is for a theorem the model leaves to
    // materialize through its mapped axioms.
    if (task.model != InternPool.Index.none and task.model != .universe) {
        const uns = try self.interner.namespace(.universe, task.file);
        const image = self.interner.lexicalImageOf(task.model, uns, task.name, origin) orelse self.facts.modelImage(self.io, task.model, via, origin);
        if (image != origin) {
            try self.facts.publishExisting(self.io, key, image, via);
            return .handled;
        }
    }
    // UNDER A MODEL TRANSFER, an aliased THEOREM binds to its TRANSFERRED copy, keyed on the
    // ORIGIN file `(model, origin_file).origin_name` — re-proved under the model there. A
    // model is an overlay over the whole universe, not scoped to one file: the borrowed
    // theorem's symbols are under the mapping (aliases collapse to the same entities), so its
    // citation in a transferred proof must be remapped exactly like a same-file one. Binding
    // to the universe origin here would hand the transferred proof the UNTRANSFERRED statement
    // (source sort against a target-sort claim). An aliased AXIOM stays on the overlay path:
    // `applyModel` maps its origin Index to the local discharging fact at the citation.
    if (task.model != InternPool.Index.none and task.model != .universe and
        self.interner.keyOf(origin) == .fact and self.interner.keyOf(origin).fact.kind == .theorem)
    {
        const tns = try self.interner.namespace(task.model, target.file);
        const tkey = FactKV.Key{ .namespace = tns, .name = target.name };
        // a transfer under substitutions records the hop: `Context.reportUnusedSubstitutions`
        if (self.interner.hasSubstitutions(task.model)) try self.citeUnderSubstitution(key, tkey);
        if (self.facts.lookup(self.io, tkey)) |state| switch (state) {
            .proven => |ix| origin = ix,
            // `pending` has no prover to wait on — fall through to the rack below.
            .pending => {},
            .in_flight => |owner| {
                if (owner != h.self_index) h.suspendOn(owner);
                return .handled;
            },
        } else {
            h.suspendOn(try h.rackIndexed(try ProveTask.new(self.arena, .{ .file = target.file, .name = target.name, .loc = alias_target.start, .loc_file = task.file, .model = task.model, .parent = task.parent })));
            return .handled;
        }
    }
    try self.facts.publishExisting(self.io, key, origin, via);
    return .handled;
}

/// SCHEMA LOCATOR: a params-carrying axiom/theorem/hole is a fact whose "content at rest" is
/// a LOCATOR back to its AST decl (name/file/loc) — not a ground formula. Publish that locator
/// into FactKV (State-less, like a fact alias) so the name resolves through the fact table; the
/// instantiation path reads the locator + re-reads params/body/steps from the by-name registry.
/// `not_alias` = the decl is not a schema (fall through to the normal locate/prove path).
fn schemaLocator(self: *Context, task: *ProveTask, h: *Engine.Handle, key: FactKV.Key) std.mem.Allocator.Error!AliasOutcome {
    _ = h;
    const fid = self.fileOf(task.file) orelse return .not_alias; // locate reports it
    const decl = self.declOf(fid, task.name) orelse return .not_alias; // locate reports "not found"
    const fact = ast.factOf(decl) orelse return .not_alias; // an alias / non-fact → not us
    if (fact.params == null) return .not_alias; // a plain (ground) fact → normal prove path
    const name_tok = ast.declName(decl);
    _ = try self.facts.publishSchema(self.io, key, .{ .name = task.name, .file = task.file, .loc = name_tok.start });
    return .handled;
}

/// A resolved fact-reference target: the proven origin Index plus WHERE it lives (the
/// origin file and its name there), which a model transfer needs to key the transferred copy.
const FactTarget = struct { index: InternPool.Index, file: InternPool.Index, name: InternPool.StrId };

/// Resolve a fact-reference token (possibly `ns.name`-qualified) to its PROVEN fact Index,
/// demanding the import and/or the origin fact's ProveTask. Returns null if it SUSPENDED (a
/// blocker was set) or DIAGNOSED. Diagnostics point at the alias's target token in
/// `task.file`.
fn demandFactTarget(self: *Context, task: *ProveTask, h: *Engine.Handle, tok: lexer.Token) std.mem.Allocator.Error!?FactTarget {
    var target_file = task.file;
    var target_ns = try self.interner.namespace(.universe, task.file);
    if (tok.qualifier != InternPool.Index.none) {
        const self_ns = try self.interner.namespace(.universe, task.file);
        const state = self.idents.lookup(self.io, .{ .namespace = self_ns, .name = tok.qualifier }) orelse {
            h.suspendOn(try h.rackIndexed(try FetchTask.new(self.arena, .{ .file = task.file, .name = tok.qualifier, .loc = tok.start })));
            return null;
        };
        switch (state) {
            .in_flight => |owner| {
                if (owner != h.self_index) h.suspendOn(owner);
                return null;
            },
            .done => |d| switch (self.interner.keyOf(d.index)) {
                .import => |m| {
                    target_ns = m.namespace;
                    target_file = self.interner.keyOf(m.namespace).namespace.file;
                },
                else => {
                    const qfid = self.fileOf(task.file) orelse return null;
                    self.sink.add(@intFromEnum(qfid), tok.start, "'{s}' is not a namespace", .{self.interner.stringBytes(tok.qualifier)}) catch return error.OutOfMemory;
                    return null;
                },
            },
        }
    }
    // PLAIN lookup (not claimOrLookup): we are NOT proving the origin — we bind to it once
    // its own ProveTask proves it. Absent → rack that prover + suspend.
    const origin_key = FactKV.Key{ .namespace = target_ns, .name = tok.name };
    if (self.facts.lookup(self.io, origin_key)) |state| switch (state) {
        .proven => |ix| return .{ .index = ix, .file = target_file, .name = tok.name },
        // `pending` means nothing is proving it yet — take the same path as absent.
        .pending => {},
        .in_flight => |owner| {
            h.suspendOn(owner); // the origin's own prover is running — wait for it
            return null;
        },
    };
    h.suspendOn(try h.rackIndexed(try ProveTask.new(self.arena, .{ .file = target_file, .name = tok.name, .loc = tok.start, .loc_file = task.file })));
    return null;
}

/// A proof expansion, memoized by the SOURCE FORMULA pointer + `(file, model)`. A decl's
/// body is expanded by every instance/importer that proves it, identically (expansion is
/// independent of a schema instance's args), so the same body was re-expanded ~2.6x. The
/// expanded `Proof` is pure `ast` on `ctx.arena` with no pool-local references, so sharing it
/// across tasks is safe. Only a `.ready` result is cached; a `.suspended` one continues through
/// `slot` on the task's next run. The `formula` pointer is the stable identity of the source decl.
fn expandProofCached(
    self: *Context,
    h: *Engine.Handle,
    file: InternPool.Index,
    model: InternPool.Index,
    formula: *const ast.Expr,
    steps: []const ast.Step,
    opts: Expand.Options,
    slot: *?*Expand.Resumable,
) std.mem.Allocator.Error!Expand.Outcome(Expand.Proof) {
    const key = @intFromPtr(formula);
    if (self.expandCached(file, key, model)) |boxed| {
        const p: *const Expand.Proof = @ptrCast(@alignCast(boxed));
        return .{ .ready = p.* };
    }
    const out = try Expand.expandProofResumable(slot, self, h, file, formula, steps, opts);
    if (out == .ready) {
        const box = self.arena.create(Expand.Proof) catch return error.OutOfMemory;
        box.* = out.ready;
        try self.putExpandCache(file, key, model, box);
    }
    return out;
}

fn locate(self: *Context, task: *ProveTask, h: *Engine.Handle, ns: InternPool.Index) std.mem.Allocator.Error!?*State {
    const fid = self.fileOf(task.file) orelse {
        try demandDiag(self, task, "internal: prove into an undiscovered file", .{});
        return null;
    };
    const source = self.files.get(@intFromEnum(fid)).source;

    // resolve the fact's decl by name (O(1) registry lookup); a miss is "reference not found".
    const decl = self.declOf(fid, task.name) orelse {
        const name = self.interner.stringBytes(task.name);
        // a demand anchored at a step that registered a SYNTHETIC proof comes from that
        // generated proof (its tokens carry the step's rule offset): the accelerant cited a
        // well-known lemma by name and the citing file has no such name in scope.
        const loc_file = task.loc_file orelse task.file;
        if (self.fileOf(loc_file)) |lfid| if (self.syntheticAtAnySpace(lfid, task.loc)) {
            if (task.file != loc_file) {
                // the step took its laws from ANOTHER theory (a `(theory)` selector, or a
                // citation's `word(A <- B)` substitution): that theory is what lacks the law
                const laws = self.files.get(@intFromEnum(fid)).path;
                try demandDiag(self, task, "the generated proof of this step cites '{s}', but '{s}', the theory this step takes its laws from, does not state it; that theory must state every law the tactic cites (`fact {s} = <module>.{s}`)", .{ name, laws, name, name });
                return null;
            }
            try demandDiag(self, task, "the generated proof of this step cites '{s}', which is not in scope here; alias it from the theory that states it (`fact {s} = <module>.{s}`)", .{ name, name, name });
            return null;
        };
        // a MANGLED definition-clause name never appeared in source, so echoing it would name
        // a spelling the author cannot have written: report the symbol and arm they did write.
        if (InternPool.definitionClauseParts(name)) |d| {
            try demandDiag(self, task, "'{s}' has no definition clause {s} (a definition block publishes one clause per arm, numbered from 0)", .{ d.symbol, d.arm });
            return null;
        }
        try demandDiag(self, task, "reference not found: '{s}'", .{name});
        return null;
    };
    const name_tok = ast.declName(decl);
    const raw: State.Decl = switch (decl.*) {
        .axiom => |a| switch (a) {
            .local => |f| blk: {
                // a bare axiom is a leaf; a SCHEMA (params != null) cited as a fact is misuse.
                if (f.params != null) {
                    try demandDiag(self, task, "'{s}' is a schema; use `[using instantiation {s}(...)]`, not a fact citation", .{ self.interner.stringBytes(task.name), self.interner.stringBytes(task.name) });
                    return null;
                }
                break :blk .{ .axiom = .{ .formula = f.formula, .generated = f.generated } };
            },
            .alias => {
                try demandDiag(self, task, "fact aliases are not yet supported by the demand prover", .{});
                return null;
            },
        },
        .theorem => |t| switch (t) {
            .local => |l| blk: {
                if (l.fact.params != null) {
                    try demandDiag(self, task, "'{s}' is a schema; use `[using instantiation {s}(...)]`, not a fact citation", .{ self.interner.stringBytes(task.name), self.interner.stringBytes(task.name) });
                    return null;
                }
                // WITHIN-ROOTS: a theorem outside the root files is admitted at its statement —
                // a leaf, exactly like an axiom — unless it is being transferred under a model.
                if (self.verify.within_roots and
                    (task.model == InternPool.Index.none or task.model == .universe) and
                    !self.isRootFile(fid))
                    break :blk .{ .axiom = .{ .formula = l.fact.formula, .admitted = true } };
                break :blk .{ .theorem = .{ .formula = l.fact.formula, .steps = l.steps } };
            },
            .alias => {
                try demandDiag(self, task, "fact aliases are not yet supported by the demand prover", .{});
                return null;
            },
        },
        .hole => |a| switch (a) {
            .local => |f| blk: {
                // a hole is axiom-shaped — a LEAF whose assertion IS the fact (its own name is
                // the taint seed). A params-carrying hole (a hole-SCHEMA) is misuse here.
                if (f.params != null) {
                    try demandDiag(self, task, "'{s}' is a schema; use `[using instantiation {s}(...)]`, not a fact citation", .{ self.interner.stringBytes(task.name), self.interner.stringBytes(task.name) });
                    return null;
                }
                // the CITED-HOLE locator rides along as an interned StrId (the parser stamped
                // the string token's contents); `.none` for a bare hole.
                break :blk .{ .hole = .{ .formula = f.formula, .name = task.name, .cites = if (f.cites) |c| c.name else .none } };
            },
            .alias => {
                try demandDiag(self, task, "fact aliases are not yet supported by the demand prover", .{});
                return null;
            },
        },
        else => {
            try demandDiag(self, task, "'{s}' names a symbol, not an axiom or theorem; a term argument goes inside the parentheses after the cited name, as in `specialize law({s})`", .{ self.interner.stringBytes(task.name), self.interner.stringBytes(task.name) });
            return null;
        },
    };
    // Build the Prove (and its task arena) FIRST, so macro-expansion can allocate the expanded
    // proof onto the TASK arena — it is only walked by this task and dies at conclusion, so it
    // must not accumulate on the never-reset `ctx.arena`. On a suspend during expansion we drop
    // the half-built Prove (its arena freed) and re-locate on resume (idempotent).
    // RESOLUTION ns is the UNIVERSE ns of the file — the proof's source names resolve there, then
    // `applyModel(prove.model)` redirects for a transfer. (The fact's IDENTITY ns `(model, file)`
    // = `ns`, used only for the FactKV key/publish.)
    const resolve_ns = try self.interner.namespace(.universe, task.file);
    const prove = if (task.parked_prove) |parked| blk: {
        task.parked_prove = null;
        parked.h = h;
        break :blk parked;
    } else try Prove.init(self, h, source, task.file, resolve_ns);
    const ta = prove.taskArena();
    // MACRO EXPANSION (the lifecycle's first step — see Engine/Expand): the decl's AST is made
    // macro-free BEFORE its read pass or elaboration ever sees it. Expanded onto the task arena.
    // A suspended PROOF expansion parks `prove` on the task (the partial expansion lives on its
    // arena) and the resume re-locates and continues it; an axiom's or hole's single formula is
    // expanded again.
    const d: State.Decl = switch (raw) {
        .axiom => |a| switch (try Expand.expandFormula(self, h, task.file, a.formula, .{ .model = task.model, .out_arena = ta })) {
            .ready => |f| .{ .axiom = .{ .formula = f, .admitted = a.admitted, .generated = a.generated } },
            .suspended, .failed => {
                prove.deinit();
                return null;
            },
        },
        .hole => |hh| switch (try Expand.expandFormula(self, h, task.file, hh.formula, .{ .model = task.model, .out_arena = ta })) {
            .ready => |f| .{ .hole = .{ .formula = f, .name = hh.name, .cites = hh.cites } },
            .suspended, .failed => {
                prove.deinit();
                return null;
            },
        },
        .theorem => |t| switch (try Expand.expandProofResumable(&task.expansions[0], self, h, task.file, t.formula, t.steps, .{ .model = task.model, .out_arena = ta })) {
            .ready => |pr| .{ .theorem = .{ .formula = pr.formula, .steps = pr.steps } },
            .suspended => {
                task.parked_prove = prove; // the partial expansion lives on its arena
                return null;
            },
            .failed => {
                task.expansions = .{ null, null };
                prove.deinit();
                return null;
            },
        },
        .instance => unreachable, // built by buildInstanceState
    };
    // a TRANSFER also keeps the SOURCE-space AST (expanded with the model off) paired per step,
    // for the accelerant producers' source twins (see Prove.source_ast).
    const source_ast: ?*const std.AutoHashMapUnmanaged(*const ast.Expr, *const ast.Expr) = if (task.model != .universe and task.model != InternPool.Index.none and d == .theorem)
        switch (try Expand.expandProofResumable(&task.expansions[1], self, h, task.file, raw.theorem.formula, raw.theorem.steps, .{ .out_arena = ta })) {
            .ready => |src| try Expand.pairSource(ta, .{ .formula = d.theorem.formula, .steps = d.theorem.steps }, src),
            .suspended => {
                task.parked_prove = prove;
                return null;
            },
            .failed => {
                task.expansions = .{ null, null };
                prove.deinit();
                return null;
            },
        }
    else
        null;
    // State + Walk are task-local (nothing outside this task's run reads them) and die at
    // conclusion, so they go on the task arena, freed with it — NOT `ctx.arena`, where Walk's
    // never-truncated cursor stacks accumulated for the whole run across every proof.
    const st = try ta.create(State);
    const walk = try ta.create(Walk);
    walk.* = Walk.init(ta, self.interner, source, self.sink);
    prove.model = task.model;
    // PROOF TREE: everything this proof demands records THIS fact as its parent.
    prove.self_key = .{ .namespace = ns, .name = task.name };
    prove.source_ast = source_ast;
    st.* = .{
        .source = source,
        .file = @intFromEnum(fid),
        .ns = ns,
        .decl = d,
        .walk = walk,
        .prove = prove,
        .goal_loc = name_tok.start,
    };
    return st;
}

/// Build the production State for a schema INSTANCE from its payload: copyIn the durable
/// args into the task's fresh scratchpad, install them as `schema_args` on the Prove, and
/// read the schema's body+steps from its decl AST. `task.file` is the SCHEMA's file, so
/// `ns` is the schema namespace and the body/steps resolve there. Never diagnoses (the
/// citer validated arity/binding); returns the ready State.
/// The hole a schema instance rests on, when the schema named `schema` in `file` is a `hole`
/// with a parameter list; null for an axiom schema (a trusted monomorphization) or a theorem
/// schema (proved at the instance).
fn holeSchemaAt(self: *Context, file: InternPool.Index, schema: InternPool.StrId) ?Context.HoleDecl {
    const fid = self.fileOf(file) orelse return null;
    const decl = self.declOf(fid, schema) orelse return null;
    if (decl.* != .hole) return null;
    const f = ast.factOf(decl) orelse return null;
    return .{ .name = schema, .file = file, .loc = f.name.start, .cites = if (f.cites) |c| c.name else .none };
}

fn buildInstanceState(self: *Context, task: *ProveTask, h: *Engine.Handle, ns: InternPool.Index, inst: Instance) std.mem.Allocator.Error!?*State {
    // `ns` (the identity ns (model, file)) is stored as st.ns for the FactKV publish key;
    // resolution uses the schema file's universe ns + prove.model (below).
    const fid = self.fileOf(task.file).?; // demandParse ensured it's parsed
    const source = self.files.get(@intFromEnum(fid)).source;
    // the schema decl (parsed or synthetic) from the by-name registry: an axiom/theorem/hole
    // WITH params. Its formula is the schema body; a proof-carrying schema (a theorem) also
    // has steps (re-checked at this instance); an axiom-schema has none (trusted monomorph).
    const schema_decl = self.declOf(fid, inst.schema_name).?;
    const schema_fact = ast.factOf(schema_decl).?;
    // MACRO EXPANSION of the schema's body + steps in the SCHEMA's file (its params shadow).
    const schema_formula: *const ast.Expr, const schema_steps: ?[]const ast.Step = if (schema_decl.* == .theorem)
        switch (try expandProofCached(self, h, task.file, task.model, schema_fact.formula, schema_decl.theorem.local.steps, .{ .scope = inst.params, .model = task.model }, &task.expansions[0])) {
            .ready => |pr| .{ pr.formula, pr.steps },
            .suspended, .failed => return null,
        }
    else switch (blk: {
        break :blk try Expand.expandFormula(self, h, task.file, schema_fact.formula, .{ .scope = inst.params, .model = task.model });
    }) {
        .ready => |f| .{ f, null },
        .suspended, .failed => return null,
    };
    // a proof-carrying schema under a TRANSFER keeps its source-space AST twin (Prove.source_ast).
    const inst_source_proof: ?Expand.Proof = if (task.model != .universe and task.model != InternPool.Index.none and schema_steps != null)
        switch (try expandProofCached(self, h, task.file, .universe, schema_fact.formula, schema_decl.theorem.local.steps, .{ .scope = inst.params }, &task.expansions[1])) {
            .ready => |src| src,
            .suspended, .failed => return null,
        }
    else
        null;

    // RESOLUTION ns is the schema file's UNIVERSE ns; a model instance remaps source syms
    // via prove.model + applyModel (so the monomorphized body is in target terms).
    const resolve_ns = try self.interner.namespace(.universe, task.file);
    const prove = try Prove.init(self, h, source, task.file, resolve_ns);
    prove.step_file = task.step_file orelse task.file;
    // From here on everything built is THIS task's: the live args, the guard-relativized
    // instance proof, the State and the Walk. On the task arena, freed at conclusion — not on
    // the never-reset `ctx.arena`, where `locate`'s equivalents already were not.
    const ta = prove.taskArena();
    prove.model = task.model;
    // PROOF TREE: everything this proof demands records THIS fact as its parent.
    prove.self_key = .{ .namespace = ns, .name = task.name };
    prove.chain = task.chain;
    prove.own_schema = .{ .file = task.file, .name = inst.schema_name };
    prove.source_ast = if (inst_source_proof) |src| try Expand.pairSource(ta, .{ .formula = schema_formula, .steps = schema_steps.? }, src) else null;

    // rebuild the live SchemaArgs by copying each durable arg into the task's scratchpad.
    const args = try ta.create(Schema.SchemaArgs);
    args.* = .empty;
    for (inst.params, inst.args) |pname, darg| {
        const live: Schema.SchemaArg = switch (darg) {
            .value => |v| .{ .value = .{ .id = try prove.pool.copyIn(self.interner, v.off), .sort = v.sort } },
            .lambda => |l| .{ .lambda = .{
                .body = try prove.pool.copyIn(self.interner, l.off),
                .params = l.params,
                .arg_sorts = l.arg_sorts,
                .result_sort = l.result_sort,
            } },
        };
        try args.put(ta, pname, live);
    }
    prove.schema_args = args;
    // the SOURCE-space twins (the same map when they are the same slice — no model transfer).
    if (inst.args_source.ptr == inst.args.ptr) {
        prove.schema_args_source = args;
    } else {
        const args_source = try ta.create(Schema.SchemaArgs);
        args_source.* = .empty;
        for (inst.params, inst.args_source) |pname, darg| {
            const live: Schema.SchemaArg = switch (darg) {
                .value => |v| .{ .value = .{ .id = try prove.pool.copyIn(self.interner, v.off), .sort = v.sort } },
                .lambda => |l| .{ .lambda = .{
                    .body = try prove.pool.copyIn(self.interner, l.off),
                    .params = l.params,
                    .arg_sorts = l.arg_sorts,
                    .result_sort = l.result_sort,
                } },
            };
            try args_source.put(ta, pname, live);
        }
        prove.schema_args_source = args_source;
    }
    prove.schema_params = inst.params;

    // VALUE-PARAM GUARDS — the model's business, not the schema's. Under a model transfer a
    // value param whose image sort is REFINED (`p: Src` with `Src → Tgt where good`) is
    // relativized exactly like a `∀p` binder: the instance's stated formula leads with
    // `good(p) ->`, its proof ASSUMES it (so the guard is in scope for the body's own
    // discharges), and the CALL SITE discharges it (Prove.withGuardPremises). The guard
    // predicate is the refined sort's declared qualifier: the r-values of a model live in its
    // PARENT space, so this is the parent's `good`, never re-interpreted through the model (a
    // model that also remaps a symbol named `good` remaps the SOURCE's `good`, not the target
    // sort's refinement). The schema itself (parsed or a source-space synthetic) says nothing
    // about guards. Nothing is injected outside a model transfer.
    var inst_formula: *const ast.Expr = schema_formula;
    var inst_steps: ?[]const ast.Step = schema_steps;
    if (task.model != InternPool.Index.none and task.model != .universe) {
        var b: Accelerants.Builder = .{ .arena = ta, .interner = self.interner, .pool = prove.pool, .loc = schema_fact.name.start };
        // a schema-scoped, model-aware Elab to resolve each param's sort token to its image.
        var sort_walk = Walk.init(ta, self.interner, source, self.sink);
        var se = Elab.init(ta, self.io, self, self.interner, &self.idents, prove.pool, self.sink, source, &sort_walk, resolve_ns, &prove.fresh_counter);
        se.model = task.model;
        var guards: std.ArrayList(*const ast.Expr) = .empty; // in param order (outermost first)
        // the guarded params: each schema value param at its sort token's image, then the EXTRA
        // params `Prove.freeFvarParams` appended — the args' free variables, whose source sort is
        // the durable source arg's (their guard is the image's qualifier, like any value param).
        const Guarded = struct { name: InternPool.Index, image: InternPool.Index };
        var guarded: std.ArrayList(Guarded) = .empty;
        for (schema_fact.params.?) |p| {
            if (p.argSorts().len != 0) continue; // a generator param has no element to guard
            // only VALUE params reach here (generators `continue`d above), so the result token
            // is always present — a pred/oper param has already been skipped.
            const image = se.resolveSortTok(p.resultSort().?) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => break, // diagnosed into the sink; the instance proof reports it
            };
            try guarded.append(ta, .{ .name = p.name.name, .image = @enumFromInt(@intFromEnum(image)) });
        }
        const nschema = schema_fact.params.?.len;
        if (inst.params.len > nschema) {
            for (inst.params[nschema..], inst.args_source[nschema..]) |pname, darg| {
                const src_sort: InternPool.Index = @enumFromInt(@intFromEnum(darg.value.sort));
                try guarded.append(ta, .{ .name = pname, .image = self.interner.applyModel(task.model, src_sort) });
            }
        }
        for (guarded.items) |gp| {
            const image_ix = gp.image;
            if (!self.interner.isRefined(image_ix)) continue;
            const quals = try self.interner.qualifiersOf(ta, image_ix);
            for (quals) |q| switch (self.interner.keyOf(q)) {
                // a macro'd guard TERM: substitute the param (as an fvar named after it, which
                // delaborates to the param's name and re-resolves as the schema arg) for `#g0`.
                .guard => |g| {
                    const t = try prove.pool.copyIn(self.interner, g.term);
                    const pv = try prove.pool.add(.{ .fvar = .{ .name = gp.name, .sort = @enumFromInt(@intFromEnum(g.carrier)) } });
                    const g0 = self.interner.internString("#g0") catch return error.OutOfMemory;
                    const at_p = try prove.pool.substFvar(t, g0, pv);
                    try guards.append(ta, try Delaborate.runExact(ta, prove.pool, self.interner, at_p, schema_fact.name.start));
                },
                else => {
                    const arg1 = try ta.alloc(*const ast.Expr, 1);
                    arg1[0] = try b.nameExpr(gp.name);
                    const call = try ast.createExpr(ta, .prove);
                    call.* = .{ .call = .{ .callee = b.symTok(q), .args = arg1 } };
                    try guards.append(ta, call);
                },
            };
        }
        if (guards.items.len > 0) {
            // stated formula: g1 -> g2 -> … -> body.
            var f = inst_formula;
            var i = guards.items.len;
            while (i > 0) {
                i -= 1;
                f = try b.implies(guards.items[i], f);
            }
            inst_formula = f;
            // proof (a proof-carrying schema): nest `assume g_i { … }` innermost-last, exporting
            // `g_i -> …` by discharge; the outermost export is the instance's conclusion.
            if (inst_steps) |steps| {
                var body = steps;
                var j = guards.items.len;
                while (j > 0) {
                    j -= 1;
                    const blk_label = prove.freshNamed("guard-assume") catch return error.OutOfMemory;
                    var lvl: std.ArrayList(ast.Step) = .empty;
                    try lvl.append(ta, try b.assumeStep(blk_label, guards.items[j], body));
                    var exported = schema_formula;
                    var k = guards.items.len;
                    while (k > j) {
                        k -= 1;
                        exported = try b.implies(guards.items[k], exported);
                    }
                    const refs = try ta.alloc(lexer.Token, 1);
                    refs[0] = b.tok(blk_label);
                    try lvl.append(ta, try b.claimStep(
                        if (j == 0) try b.intern("conclusion") else prove.freshNamed("guard-export") catch return error.OutOfMemory,
                        exported,
                        .by,
                        try b.intern("discharge"),
                        &.{},
                        refs,
                    ));
                    body = try lvl.toOwnedSlice(ta);
                }
                inst_steps = body;
                prove.guard_wrappers = @intCast(guards.items.len);
            }
        }
    }

    const st = try ta.create(State);
    const walk = try ta.create(Walk);
    walk.* = Walk.init(ta, self.interner, source, self.sink);
    st.* = .{
        .source = source,
        .file = self.diagFile(prove.step_file),
        .ns = ns,
        .decl = .{ .instance = .{ .formula = inst_formula, .steps = inst_steps } },
        .walk = walk,
        .prove = prove,
        .goal_loc = schema_fact.name.start,
    };
    return st;
}

const testing = std.testing;

test "proof tree: a cited theorem records its CITER as parent; a root records none" {
    // The tree's whole purpose is answering "why was this proved". `outer` cites `inner`,
    // so `inner`'s node must name `outer`; `outer` itself was asked for, so it has no parent.
    // An AXIOM is a LEAF and gets no node at all — its assertion IS the fact.
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const io = threaded.io();

    const ctx = try FetchTask.fixtureCtx(arena, io, "/t/p.b4m",
        \\sort T
        \\pred p(a: T)
        \\axiom base: forall a: T; p(a)
        \\theorem inner: forall a: T; p(a)
        \\proof
        \\  @conclusion |
        \\    forall a: T; p(a)
        \\    [by cite base]
        \\qed
        \\theorem outer: forall a: T; p(a)
        \\proof
        \\  @conclusion |
        \\    forall a: T; p(a)
        \\    [by cite inner]
        \\qed
    );
    const f = try ctx.fileIndex("/t/p.b4m");
    const ns = try ctx.interner.namespace(.universe, f);

    var eng = Engine.init(arena, ctx, ctx.io);
    defer eng.deinit();
    // ONLY `outer` is asked for — `inner` is reached by demand, which is the edge under test.
    _ = try eng.rack(try new(arena, .{ .file = f, .name = try ctx.interner.internString("outer") }));
    try eng.run();
    try testing.expectEqual(eng.racked, eng.completed); // quiescent, no wedge
    try testing.expectEqual(@as(usize, 0), ctx.sink.list.items.len);

    const outer_key: FactKV.Key = .{ .namespace = ns, .name = try ctx.interner.internString("outer") };
    const inner_key: FactKV.Key = .{ .namespace = ns, .name = try ctx.interner.internString("inner") };
    const outer = (ctx.facts.lookup(io, outer_key).?).proven;
    const inner = (ctx.facts.lookup(io, inner_key).?).proven;

    // `outer` is a ROOT: nothing demanded it.
    try testing.expect(ctx.proof_parent.get(outer).? == null);

    // `inner` was demanded BY `outer` — the edge the tree exists to record.
    const inner_parent = ctx.proof_parent.get(inner).?.?;
    try testing.expectEqual(outer_key.namespace, inner_parent.namespace);
    try testing.expectEqual(outer_key.name, inner_parent.name);

    // and the chain walks from `inner` back to its root.
    const chain = try ctx.proofChain(arena, inner);
    try testing.expectEqual(@as(usize, 1), chain.len);
    try testing.expectEqual(outer_key.name, chain[0].name);

    // an AXIOM is a leaf: no node.
    const base = (ctx.facts.lookup(io, .{ .namespace = ns, .name = try ctx.interner.internString("base") }).?).proven;
    try testing.expect(ctx.proof_parent.get(base) == null);
}
