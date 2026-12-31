//! Prove — the DEMAND WALK DRIVER (Step 8, W5): the semantic half of a ProveTask's
//! step-walk. It plugs into `Walk`'s driver seam (readPass / process / caseConclude /
//! exitBlock) and accumulates the kernel-checkable lowering (steps + blocks) as the walk
//! advances; `finish` runs the kernel over the whole proof and the use-all-facts pass.
//!
//! Every kernel justification arm is lowered here; every name resolves LOCAL (Walk's
//! LocalStepKV/LocalIdentKV) then GLOBAL (IdentKV/FactKV, populated by the read pass) —
//! never through an eager environment.
//!
//! `USING` STEPS AND THE SCAFFOLDING RULE. A `using` step is an engine word (`model`,
//! `theory`, `instantiation`) or an ACCELERATED TACTIC. Every tactic lives in its own file
//! under `src/Accelerants/` as one variant of `Accelerants.Tactic`, and passes through three
//! phases the scaffolding drives in order: READ (demand what later phases will read — the
//! only phase that may park), DECIDE (accept or reject; `--fast` stops here and admits), and
//! CERTIFY (build the synthetic schema the kernel checks; strict only). The scaffolding —
//! the read passes, `admit`, `demandUsing`/`lowerUsing`, `accelerantPremises`, root seeding —
//! contains NO TACTIC-SPECIFIC LOGIC: it dispatches through the union once
//! (`switch (tactic) { inline else => |a| … }`) and reads each tactic's declared
//! `schema_slot`/`premise_shape`/`lemma_args` off its type. No rule-name comparison, no word
//! list, no `switch (word)` arm naming a tactic belongs anywhere else in this file or in
//! `RefScan`; a behaviour that must vary per tactic becomes a const or a phase hook on the
//! tactic. The converse holds too: a tactic file holds no scaffolding — it supplies the three
//! phase functions and nothing about how or when they are called.
//!
//! ORDINAL ALIGNMENT: Walk assigns StepOrdinals/BlockOrdinals in walk order; this driver
//! appends exactly ONE main kernel step per walked leaf step (synthetics — multi-arg
//! apply_at intermediates — carry no ordinal) and one kernel block per entered block,
//! so `ordinal_step`/`ordinal_block` map Walk ordinals -> kernel ids by index (asserted).
//!
//! FAILED CITATIONS WEDGE: a cited theorem whose ProveTask failed leaves its FactKV entry
//! in_flight-forever; the citing task re-suspends on the (completed) owner and parks for
//! good. The root-cause diagnostic is already in the sink; wedge REPORTING is deferred.

const std = @import("std");
const scratch_arenas = @import("../../scratch.zig");
const Allocator = std.mem.Allocator;
const ast = @import("../../ast.zig");
const perf = @import("../../perf.zig");
const perfmem = @import("../../perfmem.zig");
const lexer = @import("../../lexer.zig");
const InternPool = @import("../../InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("../../term.zig");
const TermId = term.TermId;
const SortId = term.SortId;
const kernel = @import("../../kernel.zig");
const Engine = @import("../../Engine.zig");
const Context = @import("../../Context.zig");
const Walk = @import("Walk.zig");
const RefScan = @import("RefScan.zig");

// Each task's `task_arena` draws its chunks from `ctx.task_backing` (see `init`). To audit an
// arena lifetime, run with `--audit-task-arenas`: the backing becomes the page allocator, so a
// stale read into a concluded task's scratch faults at the access.
const Elab = @import("Elab.zig");
const Schema = @import("Schema.zig");
const Accelerants = @import("../../Accelerants.zig");
const Site = @import("../../Accelerants/Site.zig");
const carrier = @import("../../Accelerants/carrier.zig");
const rootSort = @import("../../Accelerants/symbols.zig").rootSort;
const Demand = @import("Demand.zig");
const Tactic = Accelerants.Tactic;
const wordOfRule = Accelerants.wordOfRule;

/// A cached accelerant synthesis (see `Prove.synth_cert`): the full result of driving one
/// accelerant step, so a later drive of the SAME step in the SAME task replays it instead of
/// rebuilding the synthetic AST. `syn` is the producer output; `syn_name` is its (possibly
/// model-mangled) schema name, already registered + published the first drive. Per-task +
/// keyed by step loc, so `syn.seen`'s pool-local TermIds and the per-task-stable obligation
/// scope both stay valid. Boxed on the task arena.
const SynthCert = struct { syn: Accelerants.Synthetic, syn_name: StrId, laws: Site.Laws };
const Verify = @import("../../Verify.zig");
const FactKV = @import("../../FactKV.zig");
const FetchTask = @import("../../Engine/FetchTask.zig");
const ModelTask = @import("../../Engine/ModelTask.zig");
const ProveTask = @import("../ProveTask.zig");
const testrig = @import("../../Accelerants/testrig.zig");

const Prove = @This();

pub const Error = Site.Error;
pub const tokName = lexer.tokName;

ctx: *Context,
/// the engine handle of the CURRENT run — refreshed by the ProveTask on every (re)entry
/// (a resume gets a fresh handle; racking/suspension go through it).
h: *Engine.Handle,
/// this proof's OWN term scratchpad (Step 10): the substitution calculus is per-proof
/// construction workspace, so each ProveTask builds its terms here, not in one shared
/// pool. Cited durable terms `copyIn` from `extra`; the goal `reify`s back at publish.
///
/// Backed by `task_arena` — this task's OWN arena, NOT `ctx.arena` — so the scratch
/// terms (the dominant per-proof allocation; a deep citation closure re-copies the
/// whole order/axiom tower here, gigabytes across the corpus) are RECLAIMED when the
/// task concludes. The published fact does not point into this pool: the goal `reify`s
/// back into `ctx.interner` at publish, so the pool is genuinely task-local and safe to
/// free. `deinit` runs from the engine's done-path (see `ProveTask.new`'s `on_done`),
/// once, never on a park — the pool survives suspends.
pool: *term.Pool,
/// This task's OWN arena, for ALL transient per-task scratch (the pool today; more call
/// sites migrate here as the audit proceeds). Anything allocated here must be dead once
/// the task concludes — `deinit` frees it then. Heap-boxed because an `ArenaAllocator`
/// holds a self-referential pointer and this `Prove` is arena-created and assigned by
/// value in `init`; the box gives the arena a stable address.
///
/// Drawn from `ctx.gpa` in production. The audit note on `init` explains the temporary
/// page-allocator backing that poisons freed scratch, for catching a misclassified site.
task_arena: *std.heap.ArenaAllocator,
/// The allocator this task's code uses: `task_arena`'s, or under `--perf-memory` that same
/// arena behind a `task` counter. Everything that dies at conclusion goes through this.
task_alloc: std.mem.Allocator,
/// SYNTHESIS CERTIFICATE CACHE, keyed by the accelerant step's `loc` (the rule-token offset).
/// This task RE-DRIVES its whole walk on every resume (~29x), re-running each accelerant's
/// producer — which delaborates the entire synthetic proof into `ast.Expr` nodes (the measured
/// 174M allocations / ~16 GB). The producer's output is deterministic per step, so cache it the
/// first drive and replay it on every later one.
///
/// PER-TASK, not global: `Synthetic.seen` holds `TermId`s into THIS task's `pool`, meaningful
/// only here — a cross-task cache handed those to a different pool and segfaulted. One task's
/// pool is stable across its own resumes, which is exactly the re-drive axis, so a per-task
/// cache is both safe and sufficient. Lives on `task_arena`, freed with the task. Keyed by the STEP (its
/// claim's formula node), not its location: a generated certificate's steps all carry the location
/// of the step that generated it, and two of them must not share a synthesis.
synth_cert: std.AutoHashMapUnmanaged(usize, *const SynthCert) = .empty,
/// the proving file's source (step tokens index into it)
source: []const u8,
/// the proving file's pool `.file` Index and universe namespace
file: InternPool.Index,
/// the file this proof's offsets index: `file`, except for an accelerant's generated proof that
/// a substitution declared beside the laws it cites, whose offsets are the citing step's
step_file: InternPool.Index,
ns: InternPool.Index,

// -- the accumulated kernel lowering (survives suspends; arena-resident) ---------------
low_steps: std.ArrayList(kernel.Step) = .empty,
/// Per lowered step (index-aligned with `low_steps`): the step's formula in SOURCE space —
/// elaborated with the model OFF. In an ordinary proof this is the lowered formula itself; in a
/// MODEL TRANSFER the lowered formula is relativized to the target and this is the un-remapped
/// original (same hygienic fvars, source global symbols). Accelerant PRODUCERS read premises
/// from here (`producerPremiseFormula`): they build their synthetic in source space, and the
/// instance ProveTask adopts the model. See `demandUsing`.
source_formulas: std.ArrayList(TermId) = .empty,
/// SOURCE-SPACE AST (a model transfer only): the decl expanded WITHOUT the model, paired per
/// step formula / arg / goal with the model-expanded AST the Walk drives (`sourceExpr`). The
/// source twin of a step is elaborated from THIS — the source proof's own text — not from the
/// model AST with the model switched off: a source symbol the model maps ONTO A MACRO was
/// already substituted by its parent-space body there, which is not source space at all.
source_ast: ?*const std.AutoHashMapUnmanaged(*const ast.Expr, *const ast.Expr) = null,
low_blocks: std.ArrayList(kernel.Block) = .empty,
/// Walk StepOrdinal -> kernel StepId (main steps only; synthetics skip)
ordinal_step: std.ArrayList(kernel.StepId) = .empty,
/// Walk BlockOrdinal -> kernel BlockId (index 0 = root)
ordinal_block: std.ArrayList(kernel.BlockId) = .empty,
/// open `case` contexts, innermost last (pushed at case-process, popped at conclude)
case_stack: std.ArrayList(CaseCtx) = .empty,
/// hygienic fresh-name counter (shared with Elab via pointer)
fresh_counter: u32 = 0,
/// HOLE NAMES this proof transitively rests on — a cited hole, or a cited fact that itself rests
/// on holes (inherited in `resolveFactRef` from `ctx.hole_taint`). Deduped. Recorded against the
/// published fact for the summary's blast-radius report ONLY (never a proof verdict). [[hole-mechanism]]
holes_used: std.ArrayList(InternPool.StrId) = .empty,
/// AXIOM fact Indexes this proof transitively rests on — a cited axiom, or a cited theorem that
/// itself rests on axioms (inherited in `resolveFactRef` from `ctx.axiom_taint`). Deduped.
/// Recorded against the published fact for the `--axioms` report ONLY. [[axiom-tracking-plan]]
axioms_used: std.ArrayList(InternPool.Index) = .empty,
/// MODEL TRANSFERS this proof's OWN steps cite, one per (model, source file) — direct, never
/// inherited. Recorded against the published fact for the `--axioms` report ONLY.
transfers_used: std.ArrayList(Context.Transfer) = .empty,
/// KNOWN PROPOSITIONS (see Elab.Known): what binders, hypotheses and proved steps have TAUGHT,
/// looked up by identity at every guarded application. `blocks` points at `low_blocks`.
known: Elab.Known = undefined,
/// the kernel block of the step being PROCESSED — the block a use's lookup is made from. Only
/// the process pass checks obligations (the read pass re-elaborates without checking).
current_block: ?kernel.BlockId = null,
/// SCHEMA CONTEXT (set only when this Prove drives a schema INSTANCE): the bound args
/// (installed on every Elab it builds) + the param names (skipped by the read pass). Null/
/// empty for an ordinary proof. See [[schema-reification-blocker]] rebuild (Step 12).
schema_args: ?*const Schema.SchemaArgs = null,
/// SOURCE-space twins of `schema_args` (the same map outside a model transfer) — what a
/// source-space Elab substitutes for the params. See `source_formulas` / `sourceElab`.
schema_args_source: ?*const Schema.SchemaArgs = null,
schema_params: []const StrId = &.{},
/// MODEL this proof runs THROUGH (Step 13): when non-`.universe`, this Prove is
/// re-proving a source theorem in a model namespace — every global (sym via Elab, fact
/// via resolveFactRef) is filtered `applyModel(model, source)`, so source names remap to
/// their targets. `.universe` = an ordinary (identity) proof.
model: InternPool.Index = .universe,
/// TRUE while an accelerant's synthetic is produced in the PAINTED (target) namespace.
painted_production: bool = false,
/// THE PROOF TREE: this proof's own `(namespace, name)`. Every ProveTask this proof demands
/// inherits it as `parent`, so the chain records "X was proved because Y's proof needed it".
/// Null only for a context with no owning fact (the statement-elaboration helper). See
/// `Context.proof_parent`.
self_key: ?FactKV.Key = null,
/// When this proof is a SCHEMA INSTANCE: the instances above it (`ProveTask.chain`) and its own
/// schema. An instance it demands extends the chain with this one (`checkChain`).
chain: ?*const ProveTask.ChainLink = null,
own_schema: ?struct { file: InternPool.Index, name: StrId } = null,
/// VALUE-PARAM GUARD WRAPPERS around a model-transferred schema instance's proof (injected by
/// the instance ProveTask): the outermost `guard_wrappers` block levels are `assume good(p)`
/// blocks whose export claims (`good(p) -> …`) are TARGET-space steps with no source-space
/// twin (a source proof never states its model's guard) — the source twin is skipped there.
/// Zero for every other proof.
guard_wrappers: u32 = 0,
/// The LOCAL premise refs the last produced accelerant synthetic actually kept as antecedents
/// (`Synthetic.premises`) — a producer DROPS a cited rule its certificate never fired, so the
/// call site must discharge exactly these, not every local ref the author wrote. Set by
/// `demandUsing` per step; read by `lowerUsing` (`accelerantPremises`). Null = not produced
/// this pass (an admitted/trusted step, or a non-accelerant word).
producer_premise_refs: ?[]const lexer.Token = null,

/// `goal_source` = the case goal in SOURCE space (== `goal` unless under a model transfer); the
/// concluding step records it alongside its lowered (target-space) formula — see `source_formulas`.
const CaseCtx = struct { goal: TermId, goal_source: TermId, disj: kernel.SRef, loc: u32 };

pub fn init(ctx: *Context, h: *Engine.Handle, source: []const u8, file: InternPool.Index, ns: InternPool.Index) Allocator.Error!*Prove {
    // This task's OWN arena for its transient scratch (the pool + per-task bookkeeping), so it
    // is reclaimed at conclusion rather than accumulating in `ctx.arena` for the whole run (the
    // OOM: peak RSS was the SUM of every proof's scratch terms). Boxed on the GPA for a stable
    // address; the arena draws from `ctx.gpa` (see the audit note above for the page-allocator
    // poisoning trick). The Prove and its Pool live ON that arena too — they are the task's,
    // and nothing holds them past conclusion (`deinit` copies what it needs out first).
    const task_arena = try ctx.gpa.create(std.heap.ArenaAllocator);
    task_arena.* = .init(ctx.task_backing);
    // under `--perf-memory`, what this task's code asks of its arena is counted as `task`.
    const task_alloc = if (perfmem.on) try perfmem.wrap(task_arena.allocator(), task_arena.allocator(), .task) else task_arena.allocator();
    const p = try task_alloc.create(Prove);
    const pool = try task_alloc.create(term.Pool);
    pool.* = .init(task_alloc, ctx.gpa); // scratch nodes on the task arena; work-stacks on the GPA
    p.* = .{ .ctx = ctx, .h = h, .pool = pool, .task_arena = task_arena, .task_alloc = task_alloc, .source = source, .file = file, .step_file = file, .ns = ns };
    p.known = .{ .blocks = &p.low_blocks };
    // kernel block 0 = the root proof body; sealed in finish().
    try p.low_blocks.append(task_alloc, .{
        .parent = null,
        .label = try ctx.interner.internString("proof"),
        .kind = .root,
        .first_step = 0,
        .last_step = 0,
    });
    try p.ordinal_block.append(task_alloc, @enumFromInt(0));
    return p;
}

/// This task's transient-scratch allocator — everything that dies at conclusion goes here
/// (`task_arena`), NOT `ctx.arena`. Migrating the per-task bookkeeping (the kernel lowering,
/// the KB, the local scratch) onto this is what drains the run arena's permanent growth.
fn ta(self: *Prove) std.mem.Allocator {
    return self.task_alloc;
}

/// Public view of this task's transient-scratch allocator, for the ProveTask wrapper to put
/// the State/Walk (also task-local, also dead at conclusion) on it rather than `ctx.arena`.
pub fn taskArena(self: *Prove) std.mem.Allocator {
    return self.task_alloc;
}

/// Release this task's scratch. Called ONCE, from the engine's done-path (`Task.on_done`),
/// after the task has concluded and never runs again — so everything on `task_arena` (the
/// term pool and the per-task bookkeeping) is reclaimed. Safe because the published fact
/// reified into `ctx.interner` and points at nothing in the task arena, and nothing outside
/// this task's own run reads its lowering/pool (audited: `low_*`/`source_formulas`/`known`
/// are touched only in Prove.zig + ProveTask.zig, never a post-conclusion path). MUST NOT
/// run on a park: the arena survives suspends, and a resume would touch freed memory.
pub fn deinit(self: *Prove) void {
    // `self` lives ON this arena: read what the teardown needs before freeing it.
    const arena = self.task_arena;
    const gpa = self.ctx.gpa;
    arena.deinit();
    gpa.destroy(arena);
}

pub fn elab(self: *Prove, w: *const Walk) Elab {
    var e = Elab.init(self.ta(), self.ctx.io, self.ctx, self.ctx.interner, &self.ctx.idents, self.pool, self.ctx.sink, self.source, w, self.ns, &self.fresh_counter);
    e.schema_args = self.schema_args; // null in an ordinary proof; set for a schema instance
    e.model = self.model; // .universe (identity) in an ordinary proof; M for a model transfer
    e.step_file = self.step_file;
    // obligations are checked in the PROCESS pass only (a read-pass elaboration is redone there).
    if (self.current_block) |kb| {
        e.known = &self.known;
        e.known_block = kb;
    }
    return e;
}

/// An Elab in SOURCE space: the model OFF (global symbols resolve un-remapped) and the
/// obligation sinks detached (a source-space pass records no TCCs — the target-space pass
/// already did). Used to build the accelerant producers' inputs under a model transfer
/// (`demandUsing`) and to record `source_formulas` at lowering. Only meaningful when
/// `self.model` is a real model; callers use the ordinary term otherwise.
/// The source-space AST for a model-AST expression (itself when unchanged / not a transfer).
fn sourceExpr(self: *const Prove, e: *const ast.Expr) *const ast.Expr {
    const m = self.source_ast orelse return e;
    return m.get(e) orelse e;
}

fn sourceElab(self: *Prove, w: *const Walk) Elab {
    var e = self.elab(w);
    e.model = .universe;
    e.source_space = true; // locals resolve at their SOURCE sort (see Elab.source_space)
    e.schema_args = self.schema_args_source orelse self.schema_args; // params at source terms
    e.known = null;
    return e;
}

/// True when this proof runs under a model transfer (its lowered formulas are relativized).
fn underModel(self: *const Prove) bool {
    return self.model != InternPool.Index.none and self.model != .universe;
}

/// ACCELERANTS BUILD IN SOURCE SPACE AND THE INSTANCE ADOPTS THE MODEL. Under any model
/// transfer a synthetic is a plain source theorem, relativized by its instance ProveTask
/// through the (possibly composed) model into exactly the claim's space; every producer input
/// carries a source-space twin (goal, `source_formulas`, binder `source_sort`,
/// `schema_args_source`, raw cited facts). A GUARDED model (a sort mapped onto a refined
/// target) needs nothing from the producer: the guard is the ambient model's business — the
/// instance injects `guard(p) ->` for each value param whose image sort is refined (ProveTask's
/// instance setup; the r-values of a model live in its PARENT space, so the guard predicate is
/// the parent's, never re-interpreted through the model) and the call site discharges it
/// (`withGuardPremises`), exactly as a `∀` binder's guard is injected and discharged.
fn sourceSpaceAccelerants(self: *const Prove) bool {
    return self.underModel();
}

/// Give `st` the step's goal in source space, for a tactic that reads it, under a transfer.
fn provideSourceGoal(self: *Prove, w: *const Walk, st: *Site, c: ast.Step.Claim) Error!void {
    if (!self.underModel()) return;
    const tactic = self.tacticOf(c) orelse return;
    if (!tactic.readsSourceGoal()) return;
    var se = self.sourceElab(w);
    const written = self.sourceExpr(c.formula);
    st.source_goal = (try se.requireProp(try se.elaborateExpr(written), written)).id;
}

/// WHERE AN ACCELERANT STEP'S LAWS COME FROM. Ordinarily the proving file. Under a transfer whose
/// substitution covers the step, `st` is pointed at the substituted laws and the claim drops its
/// `(theory)` selector, which named the source's. The step is covered when the tactic is the one
/// named and the sort the step is about, in SOURCE space, is the one named.
fn applyLaws(self: *Prove, w: *const Walk, st: *Site, c: ast.Step.Claim) Error!ast.Step.Claim {
    const interner = self.ctx.interner;
    if (!self.underModel() or !interner.hasSubstitutions(self.model)) return c;
    const tactic = self.tacticOf(c) orelse return c;
    const name = tactic.substituteName() orelse return c;
    var se = self.sourceElab(w);
    const written = self.sourceExpr(c.formula);
    const goal = try se.requireProp(try se.elaborateExpr(written), written);
    const sort = carrier.ofFormula(interner, self.pool, goal.id) orelse for (c.refs) |r| {
        // a goal with no relation in it takes its sort from a premise, as the tactic does
        if (r.qualifier != InternPool.Index.none or w.findStep(tokName(r)) == null) continue;
        const ref = try self.resolveStepRef(w, r);
        if (carrier.ofFormula(interner, self.pool, self.source_formulas.items[@intFromEnum(ref.id)])) |s| break s;
    } else return c;
    const root: InternPool.Index = @enumFromInt(@intFromEnum(rootSort(interner, sort)));
    const found = interner.substitutionFor(self.model, self.ctx.interner.internString(name) catch return error.OutOfMemory, root) orelse return c;
    if (self.self_key) |fact| try self.ctx.useSubstitution(found.at, fact);
    for (c.refs) |r| if (r.qualifier != InternPool.Index.none or w.findStep(tokName(r)) == null)
        return self.fail(r.start, "a substituted `{s}` step takes its premises from steps, not facts: the fact '{s}' is the source theory's. Cite it in a step of its own first", .{ name, self.text(r) });
    st.substituted = true;
    st.laws = .{
        .file = found.laws.file,
        .ns = try interner.namespace(.universe, found.laws.file),
        .model = found.laws.model,
    };
    var under = c;
    under.schema = null;
    return under;
}

// -- the tactics' view of this proof ---------------------------------------------------

/// The `Site` an accelerated tactic is handed: a VIEW over this proof's state, built fresh
/// per hook call (nothing a hook can reach mutates the driver, so the copy is never stale)
/// and read back for its result channel. The small utilities below forward to it, so one
/// implementation serves both sides.
pub fn site(self: *Prove) Site {
    return .{
        .ctx = self.ctx,
        .h = self.h,
        .pool = self.pool,
        .source = self.source,
        .file = self.file,
        .ns = self.ns,
        .model = self.model,
        .laws = .{ .file = self.file, .ns = self.ns, .model = self.model },
        .step_file = self.step_file,
        .self_key = self.self_key,
        .fresh_counter = &self.fresh_counter,
        .ordinal_step = &self.ordinal_step,
        .low_steps = &self.low_steps,
        .source_formulas = &self.source_formulas,
        .holes_used = &self.holes_used,
        .axioms_used = &self.axioms_used,
    };
}

pub fn fail(self: *Prove, offset: u32, comptime fmt: []const u8, args: anytype) Error {
    const s = self.site();
    return s.fail(offset, fmt, args);
}
pub fn text(self: *const Prove, tok: lexer.Token) []const u8 {
    // a SYNTHETIC token (zero-width) has no source text; its name is the text.
    if (tok.start == tok.end and tok.name != InternPool.Index.none) return self.ctx.interner.stringBytes(tok.name);
    return self.source[tok.start..tok.end];
}
pub fn freshNamed(self: *Prove, prefix: []const u8) Error!StrId {
    const s = self.site();
    return s.freshNamed(prefix);
}
pub fn renderTerm(self: *Prove, id: TermId) Error![]const u8 {
    const s = self.site();
    return s.renderTerm(id);
}
pub fn internStr(self: *Prove, comptime str: []const u8) Error!StrId {
    const s = self.site();
    return s.internStr(str);
}
fn localName(self: *Prove, tok: lexer.Token) Error!StrId {
    const s = self.site();
    return s.localName(tok);
}
pub fn resolveStepRef(self: *Prove, w: *const Walk, tok: lexer.Token) Error!kernel.SRef {
    const s = self.site();
    return s.resolveStepRef(w, tok);
}
pub fn resolveFactRef(self: *Prove, tok: lexer.Token) Error!InternPool.Index {
    const s = self.site();
    return s.resolveFactRef(tok);
}
fn resolveFactIn(self: *Prove, tok: lexer.Token, ns: InternPool.Index) Error!InternPool.Index {
    const s = self.site();
    return s.resolveFactIn(tok, ns);
}
pub fn resolveQualifier(self: *Prove, tok: lexer.Token) Error!InternPool.Index {
    const s = self.site();
    return s.resolveQualifier(tok);
}
fn inheritHoles(self: *Prove, ix: InternPool.Index) void {
    const s = self.site();
    s.inheritHoles(ix);
}
fn inheritAxioms(self: *Prove, ix: InternPool.Index) void {
    const s = self.site();
    s.inheritAxioms(ix);
}
fn traceFact(self: *Prove, tok: lexer.Token, ix: InternPool.Index, why: []const u8) void {
    const s = self.site();
    s.traceFact(tok, ix, why);
}
fn siteOf(self: *Prove, file: InternPool.Index, off: u32) []const u8 {
    const s = self.site();
    return s.siteOf(file, off);
}
pub fn citedFactFile(self: *Prove, t: lexer.Token) ?InternPool.Index {
    const s = self.site();
    return s.citedFactFile(t);
}
pub fn citationDeclared(self: *Prove, t: lexer.Token) bool {
    const s = self.site();
    return s.citationDeclared(t);
}
pub fn collectFreeFvars(self: *Prove, id: TermId, out: *std.ArrayList(term.Node.Fvar)) Error!void {
    const s = self.site();
    return s.collectFreeFvars(id, out);
}
pub fn isBiconditionalShape(self: *Prove, id: TermId) bool {
    const s = self.site();
    return s.isBiconditionalShape(id);
}

// -- small utilities -------------------------------------------------------------------

/// The file this proof's offsets index — its own `file`, as a dense FileId. Derived rather
/// than tracked on the sink so a diagnostic's file is a value (see diagnostics.zig).
fn diagFile(self: *const Prove) u32 {
    const fid = self.ctx.fileOf(self.step_file) orelse return 0;
    return @intFromEnum(fid);
}

/// A fresh name whose suffix is a SOURCE LOCATION rather than the mint counter — for a
/// PROOF BINDER, whose identity the source fixes. See `bindProofVar`'s note: the counter made
/// a binder's name depend on how much of the proof preceded it, and that name reaches
/// `Schema.instanceHash`. Two binders cannot share a start offset, so this disambiguates as
/// well as the counter did while being stable under edits elsewhere in the proof.
pub fn freshNamedAt(self: *Prove, prefix: []const u8, loc: u32) Error!StrId {
    const s = std.fmt.allocPrint(self.ta(), "{s}#{d}", .{ prefix, loc }) catch return error.OutOfMemory;
    return self.ctx.interner.internString(s) catch error.OutOfMemory;
}

fn sortName(self: *const Prove, sort: SortId) []const u8 {
    if (sort == Elab.prop_sort) return "Prop";
    return self.ctx.interner.sortName(@enumFromInt(@intFromEnum(sort)));
}

/// `sort`, quoted, for a mismatch against `other`; see `Context.sortLabel`.
fn sortLabel(self: *Prove, sort: SortId, other: SortId) Error![]const u8 {
    if (sort == Elab.prop_sort or other == Elab.prop_sort) return std.fmt.allocPrint(self.taskArena(), "'{s}'", .{self.sortName(sort)});
    return self.ctx.sortLabel(self.taskArena(), @enumFromInt(@intFromEnum(sort)), @enumFromInt(@intFromEnum(other)));
}

/// A SCHEMA ARGUMENT AT THE WRONG SORT, outside a transfer: fail with the mismatch plus how to
/// cite the schema at the argument's sort, which is through a model mapping the parameter's
/// sort onto it. A model declared in the citing file that does so is named. Inside a transfer
/// the caller's own diagnostics apply instead.
fn failSchemaArgSort(self: *Prove, loc: u32, want: SortId, got: SortId) Error {
    const want_name = self.sortName(want);
    const got_name = self.sortName(got);
    if ((self.model != InternPool.Index.none and self.model != .universe) or
        want == Elab.prop_sort or got == Elab.prop_sort)
    {
        return self.fail(loc, "expected sort {s}, got {s}", .{ try self.sortLabel(want, got), try self.sortLabel(got, want) });
    }
    // Read off each model block's own `Source: Target` lines rather than its resolved
    // overlay: a model nothing cites is never resolved, and the hint is wanted exactly when
    // the citation does not go through it yet.
    const interner = self.ctx.interner;
    const model_name: ?[]const u8 = find: {
        const fid = self.ctx.fileOf(self.file) orelse break :find null;
        for (self.ctx.parsed.get(@intFromEnum(fid)).decls) |d| {
            if (d != .model) continue;
            for (d.model.identifiers) |im| {
                const m = switch (im) {
                    .basic => |b| b,
                    inline else => |x| x.mapping,
                };
                if (std.mem.eql(u8, interner.stringBytes(tokName(m.source)), want_name) and
                    std.mem.eql(u8, interner.stringBytes(tokName(m.target)), got_name))
                    break :find self.text(d.model.name);
            }
        }
        break :find null;
    };
    if (model_name) |m| {
        return self.fail(loc, "expected sort '{s}', got '{s}': the schema is stated over '{s}'; to use it at '{s}', cite it through the model that maps one onto the other, `[using model({s}) src.sch(args)]`", .{ want_name, got_name, want_name, got_name, m });
    }
    return self.fail(loc, "expected sort '{s}', got '{s}': the schema is stated over '{s}'; to use it at '{s}', cite it through a model that maps '{s}' onto '{s}'", .{ want_name, got_name, want_name, got_name, want_name, got_name });
}

// -- global demand resolution (shared with ProveTask's formula pass) -------------------

// -- the Walk driver seam --------------------------------------------------------------

pub fn readPass(self: *Prove, w: *Walk, step: *const ast.Step, block: Walk.BlockOrdinal) Allocator.Error!?Engine.TaskIndex {
    _ = block;
    // A TRUSTED `using` step (`--fast <word>`) is NOT proved: no synthetic schema, no transfer/
    // instance ProveTask, no cited-fact proof demands — racking any of those would pay for the
    // whole transitive proof subtree that `--fast` exists to skip. Its read pass only makes the
    // AST it must SHAPE-CHECK available (parse the source file; resolve a model's overlay), then
    // `process` α-matches the statement + emits `.accelerated`. Nothing is published, so a later
    // EXPLICIT (strict) demand of the same fact still does the full check (redone work is fine).
    if (step.body == .claim and self.trusted(step.body.claim)) {
        // a transferred SCHEMA is an instantiation in disguise — strict even when trusted.
        const schema_transfer = if (self.trustWord(step.body.claim)) |wd| wd == .model and switch (try self.transfersSchema(step.body.claim)) {
            .yes => true,
            .no => false,
            .blocked => |t| return t,
        } else false;
        if (!schema_transfer) return self.trustedReadPass(w, step);
    }
    var scanner = RefScan.init(self.ta(), self.ctx.interner, self.source, w);
    scanner.schema_params = self.schema_params; // skip param names when driving a schema instance
    scanner.ctx = self.ctx;
    scanner.file = self.file;
    scanner.loc_file = self.step_file;
    const refs = try scanner.scanStep(step);
    if (try Demand.resolveRefs(self.ctx, self.h, self.file, self.ns, self.model, self.self_key, refs)) |blocker| return blocker;

    // an `instantiate` step additionally DEMANDS the monomorphized instance FACT (its own
    // ProveTask) — the schema name + args are now resolved, so build the instance and
    // suspend until it's proved. `process`/`lowerInstantiate` then just looks it up.
    if (step.body == .claim) {
        const c = step.body.claim;
        if (c.rule.name == InternPool.RuleStr.instantiation.id()) {
            var e = self.elab(w);
            switch (try self.demandInstance(&e, null, c, null)) {
                .proven => return null, // ready — process can run lowerInstantiate
                .blocked => |t| return t,
                .failed => return null, // diagnosed; process will re-hit .failed and reject
            }
        }
        // a `[by model(M) src.thm]` step DEMANDS the transferred fact (its own ProveTask in
        // (M, src_file)); the model name resolved above, so demand the transfer + suspend.
        if (c.rule.name == InternPool.RuleStr.model.id()) {
            switch (try self.demandTransfer(w, c)) {
                // a transferred SCHEMA is cited as the discharging schema's instance at this
                // proof's own arguments — demand that instance too.
                .proven => |ix| if (self.ctx.interner.keyOf(ix) == .schema) switch (try self.demandSchemaTransfer(w, c, ix)) {
                    .proven => return null,
                    .blocked => |t| return t,
                    .failed => return null,
                } else return null,
                .blocked => |t| return t,
                .failed => return null,
            }
        }
        // an ACCELERANT step (`using <accel> …`) DEMANDS its generated synthetic-schema
        // instance; the shared `demandUsing` builds+registers the schema (idempotent) and
        // racks the instance ProveTask. RE-ENTRANT: first pass racks + suspends.
        if (c.kind == .using and isAccelerant(c.rule.name)) {
            // PHASE 1, the tactic's own hook: whatever its producer needs resolved beyond the
            // cited facts (well-known operator symbols, an induction schema, a selector's
            // vocabulary). Which tactic is the union's business, not a word test here.
            if (self.tacticOf(c)) |tactic| {
                var st = self.site();
                const under = self.applyLaws(w, &st, c) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.Recover => return null, // diagnosed; process re-hits + rejects
                };
                perf.beginSynthetic();
                const extra: Allocator.Error!?Engine.TaskIndex = switch (tactic) {
                    inline else => |a| a.read(&st, w, under),
                };
                perf.endSynthetic();
                if (try extra) |blocker| return blocker;
            }
            var e = self.elab(w);
            const goal_typed = elaborateGoal(&e, c.formula) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.Recover => return null, // diagnosed; process re-hits + rejects
            };
            switch (try self.demandUsing(w, &e, goal_typed, c)) {
                .proven => return null,
                .blocked => |t| return t,
                .failed => return null,
            }
        }
    }
    return null;
}

/// `demandParse` the file of every QUALIFIED citation in a trusted step — the head, when the
/// tactic's schema slot holds one, and each ref. Returns a blocker to suspend on, as the rest of
/// the read pass does. Only the FILE is demanded: no fact's proof, so no cascade.
///
/// The namespace resolution is deliberately silent on failure. An unresolvable qualifier is a
/// real error, but the process pass diagnoses it with position and context; failing here would
/// report it from the read pass instead, and a read-pass diagnostic is not unwritten if the
/// process pass later succeeds.
fn demandQualifiedCiteFiles(self: *Prove, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    const tactic = self.tacticOf(c) orelse return null; // model/theory: `trustSourceFile` below
    var toks: std.ArrayList(lexer.Token) = .empty;
    if (c.schema) |t| switch (tactic.schemaSlot()) {
        .head, .lemma => try toks.append(self.ta(), t),
        .theory_selector, .none => {},
    };
    for (c.refs) |r| try toks.append(self.ta(), r);
    for (toks.items) |tok| {
        if (tok.qualifier == InternPool.Index.none) continue;
        const state = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = tok.qualifier }) orelse continue;
        const ix = switch (state) {
            .done => |d| d.index,
            .in_flight => continue,
        };
        const nsix = switch (self.ctx.interner.keyOf(ix)) {
            .import => |m| m.namespace,
            else => continue,
        };
        const nsfile = switch (self.ctx.interner.keyOf(nsix)) {
            .namespace => |m| m.file,
            else => continue,
        };
        switch (try self.ctx.demandParse(self.h, nsfile)) {
            .parsed => {},
            .parsing => |t| return t,
            .unparsed => {}, // undiscovered — the process pass diagnoses
        }
    }
    return null;
}

/// Demand the STATEMENT of every fact an accelerated-tactic step cites — head, lemma args,
/// refs — so a trusted decision never parks reading one. Which slots hold citations is read off
/// the tactic's type. A local step is not a fact and is skipped; an unresolvable qualifier is
/// skipped too (the process pass diagnoses it with position and context).
fn demandCitedStatements(self: *Prove, w: *const Walk, tactic: Tactic, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    var toks: std.ArrayList(lexer.Token) = .empty;
    if (c.schema) |t| switch (tactic.schemaSlot()) {
        .head, .lemma => try toks.append(self.ta(), t),
        .theory_selector, .none => {},
    };
    if (tactic.lemmaArgs()) for (c.args) |a| {
        if (a.* == .name) try toks.append(self.ta(), a.name);
    };
    try toks.appendSlice(self.ta(), c.refs);
    for (toks.items) |t| {
        if (w.findStep(tokName(t)) != null) continue; // a local step, not a fact
        // A name its file does not declare is a TYPO. Leave it to the process pass, which
        // diagnoses it with position and context (`seedAndCheckLocalRoot`) — elaborating it
        // here would add a second, worse-located diagnostic, and `--fast` must report exactly
        // what strict does.
        const file = self.citedFactFile(t) orelse continue;
        if (!self.citationDeclared(t)) continue;
        switch (try Demand.elaborateFactStatement(self.ctx, self.h, file, tokName(t), self.model, self.pool)) {
            .ready, .failed => {},
            .suspended => return self.h.blocked_on,
        }
    }
    return null;
}

/// The read pass for a TRUSTED `using` step: make the AST that `process` will SHAPE-CHECK
/// available WITHOUT demanding any fact's PROOF. It resolves only IDENT-domain refs (sorts,
/// opers, preds, and the model/theory NAME — cheap FetchTask/ModelTask, no proof cascade) and
/// `demandParse`s the source file(s) whose decl AST the α-match reads. It NEVER racks a
/// ProveTask, registers a synthetic schema, or touches FactKV. Returns a blocker to suspend on.
fn trustedReadPass(self: *Prove, w: *Walk, step: *const ast.Step) Allocator.Error!?Engine.TaskIndex {
    const c = step.body.claim;
    // resolve the IDENT-domain refs only (skip fact/schema — those are the proof demands we
    // are here to AVOID). Model/import NAMES are ident-domain, so they resolve here.
    var scanner = RefScan.init(self.ta(), self.ctx.interner, self.source, w);
    scanner.schema_params = self.schema_params;
    scanner.ctx = self.ctx;
    scanner.file = self.file;
    scanner.loc_file = self.step_file;
    const refs = try scanner.scanStep(step);
    const tactic_here = self.tacticOf(c);
    const well_known: []const []const u8 = if (tactic_here) |t|
        (if (c.schema == null and c.substitutions.len == 0) t.wellKnownFacts() else &.{})
    else
        &.{};
    const idents = try self.ta().alloc(RefScan.Ref, refs.len + well_known.len);
    var n: usize = 0;
    for (refs) |r| switch (r.domain) {
        .ident, .model => { // an import NAME scans as `.ident` (resolved via IdentKV)
            idents[n] = r;
            n += 1;
        },
        // A PROOF demand, skipped under trust — except a THEOREM OF THIS FILE that an
        // accelerant takes as an input. A lemma is proved only when something demands it, so
        // a lemma reached only through an admitted accelerant would never be proved at all,
        // and `--fast` would pass a broken one that strict rejects. Demand it as a kernel
        // `by cite` does. Another file's fact stays out: a directory sweep proves it as a root
        // of its own file, and skipping that cascade is what `--fast` is for.
        .fact => if (tactic_here != null and r.ns == null and self.declaresProvedFact(r.name)) {
            idents[n] = r;
            n += 1;
        },
        .schema => {},
    };
    // The same for the laws a tactic's certificate cites BY NAME from this file when no
    // theory selector sends it elsewhere (`arithmetic`, `polynomial`). This can fail `--fast`
    // where a strict check of one theorem that never reaches the broken law passes; a file or
    // `--library` check proves every theorem, so they agree there. A law whose proof is
    // already IN FLIGHT is skipped: a file proving its own laws with these tactics would
    // otherwise make each law's proof wait on the others (strict's certificate cites only the
    // laws it uses, so it has no such cycle). Skipping costs nothing — the law is being proved
    // by whoever started it.
    for (well_known) |name| {
        const id = try self.ctx.interner.internString(name);
        if (!self.declaresProvedFact(id)) continue;
        if (self.ctx.facts.lookup(self.ctx.io, .{ .namespace = self.ns, .name = id })) |st| if (st == .in_flight) continue;
        idents[n] = .{ .ns = null, .name = id, .domain = .fact, .loc = c.rule.start, .loc_file = self.step_file };
        n += 1;
    }
    if (try Demand.resolveRefs(self.ctx, self.h, self.file, self.ns, self.model, self.self_key, idents[0..n])) |blocker| return blocker;

    // a transfer`s `arithmetic(A <- B)` is checked whether or not the transfer is admitted
    if (c.substitutions.len != 0) if (try self.citedModel(c)) |cited| {
        const effective = try self.underAmbient(cited);
        switch (try self.substituted(c, effective, null)) {
            .blocked => |t| return t,
            .model, .failed => {}, // diagnosed
        }
    };

    // An ACCELERANT admits from the local goal — its producer matches THIS proof's goal AST —
    // so it needs no source file for the α-match. But a citation inside it still has to RESOLVE,
    // and a QUALIFIED one names another file: `[using specialize peano.addZeroLeft]`. Parse that
    // file here so `seedAndCheckLocalRoot` can check the name in the process pass. Without it
    // `Context.fileOf` returns null there and a typo'd qualified head went unchecked — `--fast`
    // passed where strict reported "reference not found".
    if (try self.demandQualifiedCiteFiles(c)) |blocker| return blocker;

    // An accelerated tactic's DECISION may read the STATEMENTS of what the step cites — its
    // head, its lemma args, its refs — and reading a statement can park (the declaring file
    // must be parsed; a re-export's alias chain resolved). Demand them here, where parking is
    // free: `elaborateFactStatement` racks no ProveTask, so this is a parse plus an ident
    // fetch, never a proof cascade. WHICH tokens are citations is the tactic's own declaration
    // (`schema_slot`, `lemma_args`), not a word list. A `.failed` is left for the producer to
    // report. Then the tactic's own phase-1 hook, for whatever else its decision needs.
    if (self.tacticOf(c)) |tactic| {
        if (try self.demandCitedStatements(w, tactic, c)) |blocker| return blocker;
        var st = self.site();
        const under = self.applyLaws(w, &st, c) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return null, // diagnosed; process re-hits + rejects
        };
        perf.beginSynthetic();
        const extra: Allocator.Error!?Engine.TaskIndex = switch (tactic) {
            inline else => |a| a.read(&st, w, under),
        };
        perf.endSynthetic();
        if (try extra) |blocker| return blocker;
    }

    // parse the source file whose decl AST the α-match reads (model: src.thm's file; import:
    // I's file; instantiation: the schema's file).
    const src_file = self.trustSourceFile(c) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return null, // diagnosed; process re-hits + rejects
    };
    if (src_file) |sf| switch (try self.ctx.demandParse(self.h, sf)) {
        .parsed => {},
        .parsing => |t| return t,
        .unparsed => {}, // undiscovered — process's resolve diagnoses cleanly
    };
    // DRIVE THE WHOLE ADMISSION HERE. `process`'s α-match may not suspend (its `.suspended`
    // arm is a read-pass bug), and elaborating the cited statement can demand more than one
    // parse: a re-export ALIAS sends it to the ORIGIN's file, whose own formula then needs its
    // refs resolved. Running `elaborateFactStatement` now — into a throwaway pool, the result
    // discarded — settles every one of those demands while suspending is still legal. `process`
    // then re-runs it against the real pool and finds everything resolved.
    if (src_file) |sf| if (self.trustedCiteName(c)) |cited| if (try self.trustedCiteModel(c)) |model| {
        var scratch: term.Pool = .init(self.ta(), self.ta());
        switch (try Demand.elaborateFactStatement(self.ctx, self.h, sf, cited, model, &scratch)) {
            .ready, .failed => {}, // `process` re-runs it and reports any failure there
            // elaborateFactStatement already called suspendOn; hand back that blocker.
            .suspended => return self.h.blocked_on,
        }
    };
    return null;
}

/// Seed `tok` as a use-all-facts root if it names a LOCAL STEP. A `ns.`-qualified token names a
/// global fact and is skipped without touching `localName` (which would diagnose it). Used by
/// the admit path: an admitted accelerant builds no certificate, so nothing else carries the
/// citation edges its refs would have had.
///
/// A name that resolves to nothing is SILENTLY skipped here, because `c.schema` — the other
/// caller — is overloaded: for `specialize` it is a lemma-or-step head, but for
/// `polynomial(peano)` / `arithmetic(integer)` it is a THEORY MODULE, which is neither a step
/// nor a fact. `seedAndCheckLocalRoot` is the validating form, for the `refs` list.
fn seedLocalRoot(self: *Prove, w: *const Walk, tok: lexer.Token) Error!void {
    if (tok.qualifier != InternPool.Index.none) return;
    const target = w.resolveStep(tokName(tok)) orelse return;
    if (target == .step) try self.known.reachable.append(self.ta(), @intFromEnum(self.ordinal_step.items[@intFromEnum(target.step)]));
}

/// As `seedLocalRoot`, but also DIAGNOSES a ref that names nothing at all. An admitted
/// accelerant is not checked here, so a typo'd ref would otherwise pass `--fast` and fail only
/// under strict — the one direction the fast/strict invariant does not allow (`--fast` must
/// never accept what strict rejects, just as it must never reject what strict accepts).
/// Resolving to a local step or block is fine, and so is naming a global fact; naming neither
/// is a typo. For `c.refs` (always logical inputs) and for `specialize`'s head — the only
/// rule word whose `c.schema` must resolve (see `seedLocalRoot` on that slot's overloading).
fn seedAndCheckLocalRoot(self: *Prove, w: *const Walk, tok: lexer.Token) Error!void {
    // A `ns.`-QUALIFIED token names a global fact, never a local step, so it seeds no root —
    // but it must still RESOLVE. Returning here unconditionally is what let `--fast` admit a
    // typo'd qualified head: `[using specialize peano.noSuchLemma]` named nothing, nothing
    // checked it, and the step was admitted while strict reported
    // "reference not found". `--fast` and strict must agree in BOTH directions.
    if (tok.qualifier != InternPool.Index.none) {
        const ns = try self.resolveQualifier(tok); // diagnoses an unknown namespace
        switch (self.qualifiedFactStatus(ns, tokName(tok))) {
            .names_a_fact => {},
            // The target FILE is not loaded. `demandQualifiedCiteFiles` parses it in the read
            // pass, so reaching here means the qualifier did not resolve to an import at all —
            // which the process pass diagnoses with better position and context than a
            // "not found" from here would carry.
            .file_not_loaded => {},
            .no_such_fact => return self.fail(tok.start, "unknown reference '{s}'", .{self.text(tok)}),
        }
        return;
    }
    const name = tokName(tok);
    const target = w.resolveStep(name) orelse {
        if (self.namesAFact(name)) return;
        return self.fail(tok.start, "unknown reference '{s}'", .{self.text(tok)});
    };
    if (target == .step) try self.known.reachable.append(self.ta(), @intFromEnum(self.ordinal_step.items[@intFromEnum(target.step)]));
}

/// Does `name` name a global fact — one already demanded (FactKV), or declared in this file's
/// AST and not yet demanded? Mirrors `resolveStepRef`'s two-sided test, but counts an ALIAS to
/// a fact too (`theorem addSuccLeft = peano.addSuccLeft`): `ast.factOf` returns null for an
/// alias, and a re-exported lemma is the ordinary way a file names another theory's fact, so
/// testing only for a local fact decl would reject every aliased rewrite lemma.
/// Whether a QUALIFIED citation (`peano.addSuccLeft`) names a fact in `ns` — with
/// `file_not_loaded` kept DISTINCT from `no_such_fact`, because they warrant opposite
/// responses. Existence only: under `--fast` the cited fact may not be proven yet, so this
/// must NOT demand `.proven` the way `resolveFactIn` does.
const QualifiedFactStatus = enum { names_a_fact, file_not_loaded, no_such_fact };
fn qualifiedFactStatus(self: *Prove, ns: InternPool.Index, name: StrId) QualifiedFactStatus {
    if (self.ctx.facts.lookup(self.ctx.io, .{ .namespace = ns, .name = name }) != null) return .names_a_fact;
    const nsfile = switch (self.ctx.interner.keyOf(ns)) {
        .namespace => |m| m.file,
        else => return .file_not_loaded,
    };
    // not parsed in this run — no information, so no verdict
    const fid = self.ctx.fileOf(nsfile) orelse return .file_not_loaded;
    const d = self.ctx.declOf(fid, name) orelse {
        // A definition clause of an ALIASED symbol (`pred p = lib.p`) is declared under no
        // name here: it is the origin's clause, bound by `ProveTask.factAlias`.
        const parts = InternPool.definitionClauseParts(self.ctx.interner.stringBytes(name)) orelse return .no_such_fact;
        const sym = self.ctx.interner.internString(parts.symbol) catch return .no_such_fact;
        const sd = self.ctx.declOf(fid, sym) orelse return .no_such_fact;
        return switch (sd.*) {
            .oper, .pred, .constant => if (ast.aliasOf(sd) != null) .names_a_fact else .no_such_fact,
            else => .no_such_fact,
        };
    };
    return switch (d.*) {
        // `.fact` is the ALIAS form (`fact X = ns.y`), which is how a file names another
        // theory's lemma; omitting it rejected every aliased rewrite lemma under `--fast`
        // while strict accepted it.
        .axiom, .hole, .theorem, .fact => .names_a_fact,
        else => .no_such_fact,
    };
}

/// `qualifiedFactStatus` at this proof's own namespace, for an UNQUALIFIED name — where a
/// not-loaded file cannot arise (it is this file).
fn namesAFact(self: *Prove, name: StrId) bool {
    return self.qualifiedFactStatus(self.ns, name) == .names_a_fact;
}

/// Does THIS file declare `name` as a theorem or lemma with a proof of its own? Not an alias
/// (its proof is another file's), not a schema (checked at its instances), and not an axiom
/// or hole (nothing to prove).
fn declaresProvedFact(self: *Prove, name: StrId) bool {
    const fid = self.ctx.fileOf(self.file) orelse return false;
    const decl = self.ctx.declOf(fid, name) orelse return false;
    if (decl.* != .theorem or decl.theorem != .local) return false;
    return decl.theorem.local.fact.params == null;
}

/// The NAME of the fact a trusted engine-word citation reads, paired with `trustSourceFile`'s
/// file. `model` cites `src.thm` in `refs[0]`; `theory` cites `thm` there too (the theory name
/// itself is in `schema`). Null for an accelerant, which admits from the local goal.
fn trustedCiteName(self: *Prove, c: ast.Step.Claim) ?StrId {
    const word = self.trustWord(c) orelse return null;
    return switch (word) {
        .model, .theory => blk: {
            if (c.refs.len != 1) break :blk null;
            // `definition(N)` cites a definition CLAUSE, published under the mangled name
            // `definition{f}{N}` — the bare symbol names a pred/oper, whose decl states no
            // formula. Mangled here AND in `admitImport`, matching the strict path.
            const arm = c.definition_arm orelse break :blk tokName(c.refs[0]);
            break :blk self.ctx.interner.definitionClauseName(self.ta(), self.ctx.interner.stringBytes(tokName(c.refs[0])), arm) catch null;
        },
        else => null,
    };
}

/// The source FILE whose decl AST a trusted engine-word citation is admitted against, or null
/// for an accelerant (which admits from the local goal alone). Resolves the model/theory/
/// schema NAME (already ident-resolved in `trustedReadPass`) to its defining file.
fn trustSourceFile(self: *Prove, c: ast.Step.Claim) Error!?InternPool.Index {
    const word = self.trustWord(c) orelse return null;
    return switch (word) {
        // model: `src.thm` — qualified names the source file via its import; unqualified is
        // same-file (the citing file).
        .model => blk: {
            if (c.refs.len != 1) break :blk null;
            const rtok = c.refs[0];
            if (rtok.qualifier == InternPool.Index.none) break :blk self.file;
            break :blk try self.qualifierFile(rtok);
        },
        // import: `I.thm` lives in I's file.
        .theory => blk: {
            const itok = c.schema orelse break :blk null;
            break :blk try self.importFile(itok);
        },
        else => null, // an accelerant — no remote decl to parse
    };
}

/// The file a qualified token `ns.name`'s `ns` import points at (its imported namespace's file).
fn qualifierFile(self: *Prove, tok: lexer.Token) Error!?InternPool.Index {
    const ns = try self.resolveQualifier(tok);
    return self.ctx.interner.keyOf(ns).namespace.file;
}

/// The file the import `I` (a local `.import` ident) points at.
fn importFile(self: *Prove, itok: lexer.Token) Error!?InternPool.Index {
    const st = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = tokName(itok) }) orelse return null;
    const ix = switch (st) {
        .done => |d| d.index,
        .in_flight => return null,
    };
    return switch (self.ctx.interner.keyOf(ix)) {
        .import => |m| self.ctx.interner.keyOf(m.namespace).namespace.file,
        else => null,
    };
}

pub fn process(self: *Prove, w: *Walk, step: *const ast.Step, block: Walk.BlockOrdinal) Allocator.Error!bool {
    self.processInner(w, step, block) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return false,
    };
    return true;
}

fn processInner(self: *Prove, w: *Walk, step: *const ast.Step, block: Walk.BlockOrdinal) Error!void {
    const kb = self.kernelBlock(block);
    const label = try self.localName(step.label);
    self.current_block = kb;
    defer self.current_block = null;
    self.known.missed = false;
    self.known.misses.clearRetainingCapacity();
    switch (step.body) {
        .claim => |c| {
            var e = self.elab(w);
            // a `discharge`/`generalize` restates its block's conclusion, whose guards were
            // met where it stood (`Known.closing`)
            self.known.met.clearRetainingCapacity();
            self.known.closing = null;
            defer self.known.closing = null;
            if (c.kind == .by and c.refs.len == 1) if (InternPool.RuleStr.of(c.rule.name)) |rule| switch (rule) {
                .discharge, .generalize => self.known.closing = self.known.block_last.get((try self.resolveBlockRef(w, c.refs[0])).id),
                else => {},
            };
            const f = try e.requireProp(try e.elaborateExpr(c.formula), c.formula);
            const just = try self.lowerJustification(w, &e, kb, f.id, c);
            try self.settleMisses(&e, kb);
            // under a model transfer, also keep the claim in SOURCE space (an accelerant citing
            // this step as a premise builds in source space — see `source_formulas`).
            const f_source: ?TermId = if (self.sourceSpaceAccelerants() and !self.inGuardWrapper(kb)) blk: {
                var se = self.sourceElab(w);
                const src_f = self.sourceExpr(c.formula);
                break :blk (try se.requireProp(try se.elaborateExpr(src_f), src_f)).id;
            } else null;
            try self.appendMainStep(w, .{
                .formula = f.id,
                .just = just,
                .block = kb,
                .label = label,
                .loc = step.label.start,
            }, f_source);
            // a PROVED step TEACHES its formula (and every conjunct of it) to the rest of its
            // block (appended first, so a step never discharges its own obligation).
            const index: u32 = @intCast(self.low_steps.items.len - 1);
            try self.teachAll(&e, f.id, kb, index);
            try self.known.block_last.put(self.ta(), kb, index);
            if (self.known.met.items.len > 0) try self.known.step_met.put(self.ta(), index, try self.ta().dupe(TermId, self.known.met.items));
        },
        .assume => |blk| {
            var e = self.elab(w);
            const f = try e.requireProp(try e.elaborateExpr(blk.formula), blk.formula);
            try self.settleMisses(&e, kb);
            try self.newBlock(w, label, kb, .{ .assume = f.id });
            // the hypothesis (and every conjunct of it) is KNOWN inside the block it opens.
            try self.teachAll(&e, f.id, self.lastBlock(), null);
        },
        .fix => |blk| {
            const b = try self.bindProofVar(w, .{ .name = blk.name, .sort = blk.sort });
            try self.newBlock(w, label, kb, .{ .fix = .{ .v = b.v, .guard = b.guard } });
            try self.teachBinder(b);
        },
        .unpack => |blk| {
            const source_ref = try self.resolveStepRef(w, blk.from);
            const b = try self.bindProofVar(w, .{ .name = blk.name, .sort = blk.sort });
            try self.newBlock(w, label, kb, .{ .unpack = .{ .v = b.v, .source = source_ref } });
            try self.teachBinder(b);
        },
        .case => |c| {
            var e = self.elab(w);
            const goal = try e.requireProp(try e.elaborateExpr(c.goal), c.goal);
            try self.settleMisses(&e, kb);
            const disj = try self.resolveStepRef(w, c.disj);
            const disj_formula = self.low_steps.items[@intFromEnum(disj.id)].formula;
            const node = self.pool.get(disj_formula);
            if (node != .bin or node.bin.op != .or_op) {
                return self.fail(step.label.start, "case: 'on' step is '{s}', not a disjunction", .{try self.renderTerm(disj_formula)});
            }
            if (c.arms.len < 2) {
                return self.fail(step.label.start, "case over a disjunction needs at least two arms", .{});
            }
            // the arm blocks walk as siblings (assume-shaped); caseConclude assembles the
            // (possibly nested, for N>2) common_conclusion tree over the disjunction structure.
            // under a model transfer, also keep the goal in SOURCE space (see `source_formulas`).
            const goal_source: TermId = if (self.sourceSpaceAccelerants()) blk: {
                var se = self.sourceElab(w);
                const src_g = self.sourceExpr(c.goal);
                break :blk (try se.requireProp(try se.elaborateExpr(src_g), src_g)).id;
            } else goal.id;
            try self.case_stack.append(self.ta(), .{ .goal = goal.id, .goal_source = goal_source, .disj = disj, .loc = step.label.start });
        },
    }
}

/// The `case` step's conclusion, after both arm blocks walked: emit the common_conclusion step.
pub fn caseConclude(self: *Prove, w: *Walk, step: *const ast.Step, block: Walk.BlockOrdinal) Allocator.Error!bool {
    self.caseConcludeInner(w, step, block) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return false,
    };
    return true;
}

fn caseConcludeInner(self: *Prove, w: *Walk, step: *const ast.Step, block: Walk.BlockOrdinal) Error!void {
    const c = step.body.case;
    const cc = self.case_stack.pop().?;
    const kb = self.kernelBlock(block);
    self.current_block = kb;
    defer self.current_block = null;
    // resolve each arm's walked assume-block (each assumes its disjunct + concludes goal).
    const arm_blocks = try self.ta().alloc(kernel.BRef, c.arms.len);
    for (c.arms, arm_blocks) |arm, *out| out.* = try self.resolveBlockRef(w, arm.label);

    const disj_formula = self.low_steps.items[@intFromEnum(cc.disj.id)].formula;
    const just = try self.emitCaseTree(kb, cc.loc, cc.disj, disj_formula, arm_blocks, cc.goal);
    try self.appendMainStep(w, .{
        .formula = cc.goal,
        .just = just,
        .block = kb,
        .label = try self.localName(step.label),
        .loc = cc.loc,
    }, cc.goal_source);
    try self.known.teach(self.ta(), cc.goal, kb, @intCast(self.low_steps.items.len - 1));
}

/// SETTLE the step's failed obligation lookups. Under a MODEL TRANSFER the model's NOMINATED
/// dischargers may derive one — a base fact for a constant (`src.C: TGT(fact)`), a closure fact
/// instantiated for a compound (`src.op: F -| closure`), deterministically from the nomination
/// (`dischargeGoal` → `setupClosure`; no search) — and the derivation's step then TEACHES it.
/// Whatever remains is diagnosed here as `unproved obligation`, and the step is rejected.
fn settleMisses(self: *Prove, e: *Elab, kb: kernel.BlockId) Error!void {
    if (self.known.misses.items.len == 0) return;
    const misses = try self.ta().dupe(Elab.Known.Miss, self.known.misses.items);
    self.known.misses.clearRetainingCapacity();
    var unresolved = false;
    for (misses) |m| {
        // RE-LOOK-UP FIRST. A miss is recorded while a term is elaborated, but an
        // ACCELERANT's generated intermediate terms are elaborated during
        // `lowerJustification` — by which point `known` may already teach the guard from a
        // step in scope. The original code only ever SETTLED a miss under a model transfer
        // and otherwise went straight to the diagnostic, so a guard proved two steps above
        // was reported as unproved: a `simplify` owed `less_or_equal(j, i)` that an earlier
        // step had proved.
        //
        // This is a pure RE-CHECK against the same visibility rule `requireKnown` uses
        // (`Known.lookup`'s ancestor-or-self test), so it discharges nothing that was not
        // already proved and visible — it just stops asking before the answer exists.
        if (self.known.guardLookup(m.prop, kb)) |t| {
            if (t.step) |st| self.known.reachable.append(self.ta(), st) catch return error.OutOfMemory;
            try self.known.met.append(self.ta(), m.prop);
            continue;
        }
        if (self.model != InternPool.Index.none and self.model != .universe) {
            if (try self.dischargeGoal(kb, m.loc, m.prop)) |sref| {
                try self.known.teach(self.ta(), m.prop, kb, @intFromEnum(sref.id));
                continue;
            }
        }
        self.ctx.sink.add(self.diagFile(), m.loc, "unproved obligation: '{s}'", .{try e.renderProp(m.prop)}) catch return error.OutOfMemory;
        unresolved = true;
    }
    if (unresolved) return error.Recover;
}

/// Teach `prop` and every member of its `and`-tree (and-elimination is structural: a
/// hypothesis `A and (B and C)` makes A, B and C known — the same standing as an antecedent
/// teaching its consequent). The teaching step/block is the same for each member; `refForKnown`
/// extracts a conjunct from a block hypothesis with `emitConjunctExtract`.
fn teachAll(self: *Prove, e: *Elab, prop: TermId, block: kernel.BlockId, step: ?u32) Error!void {
    var members: std.ArrayList(TermId) = .empty;
    try e.conjuncts(prop, &members);
    for (members.items) |m| {
        try self.known.teach(self.ta(), m, block, step);
        // a fact whose negation (or whose positive form) is already known makes the block
        // contradictory: `Known.contradictory`
        const node = self.pool.get(m);
        const partner = if (node == .not) node.not else try self.pool.add(.{ .not = m });
        if (self.known.visible(partner, block)) try self.known.contradictory.put(self.ta(), block, {});
    }
}

/// The kernel block most recently created by `newBlock` (the block a fix/assume/unpack opened).
fn lastBlock(self: *const Prove) kernel.BlockId {
    return @enumFromInt(self.low_blocks.items.len - 1);
}

/// A refined binder TEACHES its guard inside the block it opens: each qualifier's atom (what a
/// guarded use of the variable requires) and the conjoined guard (what the kernel's guarded
/// generalize / a `requires` over the conjunction states).
fn teachBinder(self: *Prove, b: BoundVar) Error!void {
    const blk = self.lastBlock();
    for (b.quals) |q| try self.known.teach(self.ta(), q, blk, null);
    if (b.guard) |g| if (b.quals.len != 1) try self.known.teach(self.ta(), g, blk, null);
}

/// Build the (possibly nested) common_conclusion justification for a `case` over a LEFT-NESTED
/// disjunction. `disj_ref`/`disj_formula` are the disjunction step + its term; `arms` are
/// the walked arm assume-blocks, one per disjunct, in left-to-right disjunct order.
///   - 2 arms: one `common_conclusion{disj, arms[0], arms[1]}`.
///   - N>2: the disjunction is `LHS or arms[N-1]` where LHS is the (N-1)-way nested
///     disjunction; build a SYNTHETIC block that assumes LHS, re-derives it as a
///     hypothesis, recurses over `arms[0..N-1]` inside it, concludes the goal, and the
///     top common_conclusion uses that synthetic block as its left, `arms[N-1]` as its right.
/// (Ported from the eager Prover's emitCaseTree, retargeted to synthetic blocks.)
fn emitCaseTree(self: *Prove, parent: kernel.BlockId, loc: u32, disj_ref: kernel.SRef, disj_formula: TermId, arms: []const kernel.BRef, goal: TermId) Error!kernel.Justification {
    {
        const node = self.pool.get(disj_formula);
        if (node != .bin or node.bin.op != .or_op) {
            return self.fail(loc, "case: 'on' step is '{s}', not a disjunction", .{try self.renderTerm(disj_formula)});
        }
    }
    std.debug.assert(arms.len >= 2);
    // ITERATIVE (was linear recursion peeling one arm off the right per level, nesting a synthetic
    // block each time). DESCEND: at each level >2 create the block + emit its hypothesis, recording
    // the level; the disjunction's LHS (the first N-1 arms) is the next level. Stop at the 2-arm
    // base. UNWIND: build the innermost common_conclusion, then for each recorded level emit `goal` via the
    // inner justification, close the block, and wrap in the outer common_conclusion. Depth = arm count.
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    const Level = struct { block: kernel.BlockId, disj_ref: kernel.SRef, right_arm: kernel.BRef };
    var levels: std.ArrayList(Level) = .empty;

    var cur_disj_ref = disj_ref;
    var cur_disj_formula = disj_formula;
    var cur_arms = arms;
    while (cur_arms.len > 2) {
        const node = self.pool.get(cur_disj_formula); // an or-tree by construction
        const lhs = node.bin.lhs; // the (N-1)-way disjunction
        const lb = try self.newSyntheticBlock(try self.freshNamed("case"), parent, .{ .assume = lhs });
        const hyp = try self.emitSynthetic(lb, loc, lhs, .{ .hypothesis = .{ .id = lb, .loc = loc } });
        try levels.append(wa, .{ .block = lb, .disj_ref = cur_disj_ref, .right_arm = cur_arms[cur_arms.len - 1] });
        // descend into the block: the LHS disjunction over the first N-1 arms.
        cur_disj_ref = hyp;
        cur_disj_formula = lhs;
        cur_arms = cur_arms[0 .. cur_arms.len - 1];
    }
    // base: a 2-arm common_conclusion over the current (possibly innermost-block) disjunction.
    var just: kernel.Justification = .{ .common_conclusion = .{ .disj = cur_disj_ref, .left = cur_arms[0], .right = cur_arms[1] } };
    // unwind: innermost level last-recorded → pop; emit `goal` in its block via `just`, close, wrap.
    var i = levels.items.len;
    while (i > 0) {
        i -= 1;
        const lv = levels.items[i];
        _ = try self.emitSynthetic(lv.block, loc, goal, just);
        self.closeSyntheticBlock(lv.block);
        just = .{ .common_conclusion = .{ .disj = lv.disj_ref, .left = .{ .id = lv.block, .loc = loc }, .right = lv.right_arm } };
    }
    return just;
}

/// A block descoped: seal its kernel step range (same closing the eager path did).
/// Is `kb` one of the injected value-param guard-wrapper levels (see `guard_wrappers`)? The
/// wrappers are the outermost levels, so this is a block-depth test.
fn inGuardWrapper(self: *const Prove, kb: kernel.BlockId) bool {
    if (self.guard_wrappers == 0) return false;
    var depth: u32 = 0;
    var b = kb;
    while (self.low_blocks.items[@intFromEnum(b)].parent) |p| {
        depth += 1;
        b = p;
    }
    return depth < self.guard_wrappers;
}

pub fn exitBlock(self: *Prove, w: *Walk, block: Walk.BlockOrdinal) Allocator.Error!void {
    _ = w;
    const kb = self.kernelBlock(block);
    const blk = &self.low_blocks.items[@intFromEnum(kb)];
    blk.last_step = @intCast(self.low_steps.items.len);
    if (std.debug.runtime_safety) {
        // every step in the range must belong to this block's subtree
        const self_idx = @intFromEnum(kb);
        var i: usize = blk.first_step;
        while (i < blk.last_step) : (i += 1) {
            var bi = @intFromEnum(self.low_steps.items[i].block);
            while (bi > self_idx) {
                bi = @intFromEnum(self.low_blocks.items[bi].parent.?);
            }
            std.debug.assert(bi == self_idx);
        }
    }
}

// -- lowering pieces -------------------------------------------------------------------

fn kernelBlock(self: *const Prove, ord: Walk.BlockOrdinal) kernel.BlockId {
    return self.ordinal_block.items[@intFromEnum(ord)];
}

/// Append the walked step's MAIN kernel step and record its ordinal (Walk assigns the
/// matching StepOrdinal in bindStepLabel right after process returns — asserted aligned).
/// `source_formula` = the step's formula in SOURCE space when it differs from the lowered one
/// (a model transfer); null = same as `step.formula`. Kept index-aligned in `source_formulas`.
fn appendMainStep(self: *Prove, w: *const Walk, step: kernel.Step, source_formula: ?TermId) Error!void {
    std.debug.assert(w.next_step == self.ordinal_step.items.len);
    const id: kernel.StepId = @enumFromInt(self.low_steps.items.len);
    try self.low_steps.append(self.ta(), step);
    try self.source_formulas.append(self.ta(), source_formula orelse step.formula);
    try self.ordinal_step.append(self.ta(), id);
}

/// Append a SYNTHETIC kernel step (multi-arg apply_at intermediate) — no ordinal.
pub fn emitSynthetic(self: *Prove, kb: kernel.BlockId, loc: u32, formula: TermId, just: kernel.Justification) Error!kernel.SRef {
    const id: kernel.StepId = @enumFromInt(self.low_steps.items.len);
    try self.low_steps.append(self.ta(), .{
        .formula = formula,
        .just = just,
        .block = kb,
        .label = try self.freshNamed("simplify"),
        .loc = loc,
    });
    // a synthetic intermediate is never an accelerant premise; keep `source_formulas` aligned.
    try self.source_formulas.append(self.ta(), formula);
    return .{ .id = id, .loc = loc };
}

/// Create the kernel block for a walked block step and record its ordinal (Walk assigns
/// the matching BlockOrdinal in enterBlock right after process returns — asserted).
fn newBlock(self: *Prove, w: *const Walk, label: StrId, parent: kernel.BlockId, kind: kernel.Block.Kind) Error!void {
    std.debug.assert(w.next_block == self.ordinal_block.items.len);
    const id: kernel.BlockId = @enumFromInt(self.low_blocks.items.len);
    try self.low_blocks.append(self.ta(), .{
        .parent = parent,
        .label = label,
        .kind = kind,
        .first_step = @intCast(self.low_steps.items.len),
        .last_step = 0,
    });
    try self.ordinal_block.append(self.ta(), id);
}

/// Create a SYNTHETIC kernel block (no Walk counterpart, so no ordinal record) and return
/// its id — for the nested common_conclusion spine of an N-arm `case`. `first_step` opens at the
/// current step count; seal with `closeSyntheticBlock`.
fn newSyntheticBlock(self: *Prove, label: StrId, parent: kernel.BlockId, kind: kernel.Block.Kind) Error!kernel.BlockId {
    const id: kernel.BlockId = @enumFromInt(self.low_blocks.items.len);
    try self.low_blocks.append(self.ta(), .{
        .parent = parent,
        .label = label,
        .kind = kind,
        .first_step = @intCast(self.low_steps.items.len),
        .last_step = 0,
    });
    return id;
}

/// Seal a synthetic block's step range (its `last_step`). Call after emitting its steps.
fn closeSyntheticBlock(self: *Prove, id: kernel.BlockId) void {
    self.low_blocks.items[@intFromEnum(id)].last_step = @intCast(self.low_steps.items.len);
}

const BoundVar = struct { v: term.Node.Fvar, guard: ?TermId, quals: []const TermId = &.{} };

/// A fix/unpack binder: resolve its (possibly refined/inline-`where`) sort, mint the
/// hygienic fvar at the CARRIER, and — for a refined sort — build its guard `inH(v)`
/// (conjoined over multiple qualifiers). The fvar (carrier sort) goes to the Walk via
/// pending_binder; the guard is returned for the block's `fix.guard` slot ([by predicate]
/// surfaces it; generalize makes it the antecedent).
fn bindProofVar(self: *Prove, w: *Walk, b: ast.Binder) Error!BoundVar {
    const name = try self.localName(b.name);
    if (w.findIdent(name) != null) {
        return self.fail(b.name.start, "'{s}' shadows an enclosing variable; choose a fresh name", .{self.text(b.name)});
    }
    var e = self.elab(w);
    const refined = try e.resolveBinderSort(b); // handles inline `S where inH`
    const sort: SortId = @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(refined)))));
    const quals = self.ctx.interner.qualifiersOf(self.ta(), @enumFromInt(@intFromEnum(refined))) catch return error.OutOfMemory;
    // THE BINDER'S IDENTITY IS ITS SOURCE SITE, not a counter. `freshNamed` would spell this
    // `<name>#<fresh_counter>`, and that counter counts every fresh name minted EARLIER IN THIS
    // PROOF — so adding an unrelated step above a `fix` renamed its variable, which changed the
    // hash of any schema instance taking that variable as an argument (`Schema.instanceHash`
    // folds a non-lambda-param fvar's NAME BYTES). One written instantiation then minted two
    // instances and the prover proved it twice.
    //
    // `<name>#<loc>` is fixed by the source instead. It still disambiguates every binder — two
    // binders cannot share a start offset — so distinct binders stay distinct, which is load
    // bearing: an instance keyed on an eigenvar mentions THAT variable in its statement, so two
    // proofs binding different variables genuinely need two instances. Collapsing them by
    // position breaks std/group/subgroup.b4m.
    //
    // Same reasoning as `Schema.hashEntity`, which hashes `(name, loc)` for exactly this reason.
    //
    // A SYNTHETIC binder keeps the counter. An accelerant's generated `fix` (ArithCert.fixStep,
    // the Cooper/arith certs, the guard projection) reaches here with a token built by
    // `Accelerants.Builder.tok`, which stamps `start = end = loc` — ONE location for the whole
    // generated proof — so a loc-keyed name would collide every synthetic binder in one
    // producer's output. `start == end` is the established synthetic-token test (see Elab.text).
    // Synthetics need no source-stable identity anyway: they are regenerated deterministically
    // from the same goal, so the counter is already reproducible for them.
    const stem = self.ctx.interner.stringBytes(name);
    const fvar = if (b.name.start == b.name.end)
        try self.freshNamed(stem)
    else
        try self.freshNamedAt(stem, b.name.start);
    // under a model transfer `sort` is the model's IMAGE of the written sort; also record the
    // written (SOURCE) sort, so a source-space pass (accelerant producer inputs) sees this
    // binder in its own space. Identical outside a transfer.
    const source_sort: SortId = if (self.sourceSpaceAccelerants()) blk: {
        var se = self.sourceElab(w);
        const src_refined = try se.resolveBinderSort(b);
        break :blk @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(src_refined)))));
    } else sort;
    // record the REFINED sort too: `sort` is its carrier, and an accelerant that abstracts this
    // binder into a schema param needs the refinement to re-emit its guard (see `paramGuards`).
    const refined_ix: InternPool.Index = @enumFromInt(@intFromEnum(refined));
    w.pending_binder = .{
        .sort = sort,
        .source_sort = source_sort,
        .fvar = fvar,
        .refined = if (self.ctx.interner.isRefined(refined_ix)) refined_ix else InternPool.Index.none,
    };
    // build the guard over the fresh fvar (conjunction if multiple qualifiers), keeping each
    // qualifier's atom (what the binder TEACHES, see `teachBinder`).
    var guard: ?TermId = null;
    const atoms = try self.ta().alloc(TermId, quals.len);
    for (quals, atoms) |qual, *atom| {
        const fv = try self.pool.add(.{ .fvar = .{ .name = fvar, .sort = sort } });
        const app = try e.qualifierApp(qual, fv); // an opaque pred applies; a macro'd guard term substitutes
        atom.* = app;
        guard = if (guard) |prev| try self.pool.add(.{ .bin = .{ .op = .and_op, .lhs = prev, .rhs = app } }) else app;
    }
    return .{ .v = .{ .name = fvar, .sort = sort }, .guard = guard, .quals = atoms };
}

/// Produce a PROVEN step whose formula is the guard `g` (`good(t)`), and return its SRef —
/// for auto-discharging a refined-sort `apply_at`'s leaked guard. Sources, in order:
///   (1) a prior in-scope step already asserting `g` → cite it directly (no new step);
///   (2) an enclosing fix-block whose guard is `g` → emit a `[by predicate]` (hypothesis);
///   (3) a MODEL-NOMINATED discharger (13e): the model named a fact establishing the guard of
///       `t`'s head symbol. BASE (`t` a const): the fact's formula IS `g` → cite it directly
///       (the kernel re-checks fact.formula == g, so the nomination is verified, not trusted).
///       COMPOSITE (`t = op(a…)`): the fact is a CLOSURE `∀…; (⋀ guard(argᵢ)) -> guard(op(…))`;
///       apply_at it at the args, RECURSIVELY discharge each guarded-arg premise, both
///       the results, modus_ponens. (Recursion re-enters `emitDischargeStep` per premise.)
/// Returns null if `g` isn't dischargeable any of these ways (the caller falls back to the
/// plain, guard-leaking elim). Emits ordinary kernel steps into `low_steps`; the final proof is
/// kernel-checked once at the end (no mid-synthesis kernel call).
fn emitDischargeStep(self: *Prove, kb: kernel.BlockId, loc: u32, g: TermId) Error!?kernel.SRef {
    return self.dischargeGoal(kb, loc, g);
}

/// If `g` is a CONJUNCT of the and-tree `whole` (a multi-qualifier block guard/assumption),
/// restate `whole` (`[by hypothesis]` on block `blk`) and and_elim down to `g`; else null.
pub fn emitConjunctExtract(self: *Prove, kb: kernel.BlockId, loc: u32, whole: TermId, g: TermId, blk: kernel.BlockId) Error!?kernel.SRef {
    var path: std.ArrayList(bool) = .empty;
    if (!try self.conjunctPath(whole, g, &path)) return null;
    if (path.items.len == 0) return null; // whole == g — the caller's direct case
    const base = try self.emitSynthetic(kb, loc, whole, .{ .hypothesis = .{ .id = blk, .loc = loc } });
    return try self.emitConjunctExtractFrom(kb, loc, whole, g, base);
}

/// and_elim down from an EXISTING step `base` proving the and-tree `whole` to its conjunct `g`
/// (`base` itself when `g` is `whole`); null if `g` is not a conjunct.
pub fn emitConjunctExtractFrom(self: *Prove, kb: kernel.BlockId, loc: u32, whole: TermId, g: TermId, base: kernel.SRef) Error!?kernel.SRef {
    var path: std.ArrayList(bool) = .empty;
    if (!try self.conjunctPath(whole, g, &path)) return null;
    var step = base;
    var cur_t = whole;
    for (path.items) |left| {
        const n = self.pool.get(cur_t);
        cur_t = if (left) n.bin.lhs else n.bin.rhs;
        step = try self.emitSynthetic(kb, loc, cur_t, if (left) .{ .and_lhs = step } else .{ .and_rhs = step });
    }
    return step;
}

/// The left/right path from and-tree `tree` down to the LEFTMOST conjunct α-equal to `g` (true =
/// left turn), appended to `path`; returns whether found. Iterative DFS (was native recursion) —
/// depth-safe over a deep conjunction. Each frame carries `(node, path-to-it)`; children pushed
/// RIGHT-then-LEFT so the LEFT subtree is explored first (matches the recursion's leftmost find).
/// The path snapshots live in a GPA-backed arena, freed on return; the found path is copied into
/// `path` (on the caller's arena).
pub fn conjunctPath(self: *Prove, tree: TermId, g: TermId, path: *std.ArrayList(bool)) Error!bool {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const a = scratch.allocator();
    const Frame = struct { node: TermId, prefix: []const bool };
    var stack: std.ArrayList(Frame) = .empty;
    try stack.append(a, .{ .node = tree, .prefix = &.{} });
    while (stack.pop()) |f| {
        if (self.pool.alphaEq(f.node, g)) {
            try path.appendSlice(self.ta(), f.prefix);
            return true;
        }
        const n = self.pool.get(f.node);
        if (n != .bin or n.bin.op != .and_op) continue; // dead end
        // push RIGHT first so LEFT pops first (leftmost-match order).
        const right = try std.mem.concat(a, bool, &.{ f.prefix, &.{false} });
        const left = try std.mem.concat(a, bool, &.{ f.prefix, &.{true} });
        try stack.append(a, .{ .node = n.bin.rhs, .prefix = right });
        try stack.append(a, .{ .node = n.bin.lhs, .prefix = left });
    }
    return false;
}

/// One-way match of `pattern` against `t`: an fvar named in `metas` is a wildcard, bound
/// consistently into `bound`; everything else must agree node for node. A wildcard never binds a
/// term with a loose bound variable (it would escape its binder). Sorts are not compared: the
/// kernel's `apply_at` checks each argument against its binder.
fn matchInstance(self: *Prove, metas: []const StrId, bound: []?TermId, pattern: TermId, t: TermId) Error!bool {
    var stack: std.ArrayList([2]TermId) = .empty;
    try stack.append(self.ta(), .{ pattern, t });
    while (stack.pop()) |pair| {
        const tn = self.pool.get(pair[1]);
        switch (self.pool.get(pair[0])) {
            .fvar => |v| {
                if (std.mem.indexOfScalar(StrId, metas, v.name)) |i| {
                    if (bound[i]) |prev| {
                        if (!self.pool.alphaEq(prev, pair[1])) return false;
                        continue;
                    }
                    switch (tn) {
                        .fvar, .app, .bvar => {},
                        else => return false, // a formula is no argument
                    }
                    if (!self.pool.isLocallyClosed(pair[1])) return false;
                    bound[i] = pair[1];
                    continue;
                }
                if (!(tn == .fvar and tn.fvar.name == v.name)) return false;
            },
            .bvar => |i| if (!(tn == .bvar and tn.bvar == i)) return false,
            .quant => |q| {
                if (!(tn == .quant and tn.quant.q == q.q and tn.quant.sort == q.sort)) return false;
                try stack.append(self.ta(), .{ q.body, tn.quant.body });
            },
            .app => |a| {
                if (tn != .app or tn.app.sym != a.sym or tn.app.args.len != a.args.len) return false;
                for (self.pool.args(a), self.pool.args(tn.app)) |pa, ta_| try stack.append(self.ta(), .{ pa, ta_ });
            },
            .pred => |a| {
                if (tn != .pred or tn.pred.sym != a.sym or tn.pred.args.len != a.args.len) return false;
                for (self.pool.args(a), self.pool.args(tn.pred)) |pa, ta_| try stack.append(self.ta(), .{ pa, ta_ });
            },
            .eq => |p| {
                if (tn != .eq) return false;
                try stack.append(self.ta(), .{ p.lhs, tn.eq.lhs });
                try stack.append(self.ta(), .{ p.rhs, tn.eq.rhs });
            },
            .not => |inner| {
                if (tn != .not) return false;
                try stack.append(self.ta(), .{ inner, tn.not });
            },
            .bin => |b| {
                if (!(tn == .bin and tn.bin.op == b.op)) return false;
                try stack.append(self.ta(), .{ b.lhs, tn.bin.lhs });
                try stack.append(self.ta(), .{ b.rhs, tn.bin.rhs });
            },
        }
    }
    return true;
}

/// `[by definition X]` on a claim that is the clause AT ARGUMENTS: the clause is
/// `∀x…; guard… -> body`, the step claims `body` (or a guarded suffix of the clause) with terms in
/// place of the parameters. The arguments are read off the claim by matching, and the step lowers
/// to what `[by apply_at(args…)]` on the cited clause lowers to: an `apply_at` per parameter and a
/// `modus_ponens` per guard the claim does not restate, each guard discharged from scope. Returns
/// null when the clause is not a quantified fact (nothing to instantiate); FAILS, naming the form
/// to write, when the claim is no instance or a guard is not in scope.
fn citeDefinitionInstance(self: *Prove, kb: kernel.BlockId, rtok: lexer.Token, arm: usize, stmt: InternPool.Index, fact_f: TermId, goal: TermId) Error!?kernel.Justification {
    const loc = rtok.start;
    const top = self.pool.get(fact_f);
    if (top != .quant or top.quant.q != .forall) return null;

    // PEEL the clause, a wildcard per `∀` and a strip per `->`, until what is left matches.
    const Peel = enum { open, strip };
    var peels: std.ArrayList(Peel) = .empty;
    var metas: std.ArrayList(StrId) = .empty;
    var bound: []?TermId = &.{};
    var cur = fact_f;
    const matched = while (true) {
        const n = self.pool.get(cur);
        if (n == .quant and n.quant.q == .forall) {
            const name = try self.freshNamed("definition-argument");
            try metas.append(self.ta(), name);
            try peels.append(self.ta(), .open);
            cur = try self.pool.open(n.quant.body, try self.pool.add(.{ .fvar = .{ .name = name, .sort = @enumFromInt(@intFromEnum(n.quant.sort)) } }));
        } else if (n == .bin and n.bin.op == .implies) {
            try peels.append(self.ta(), .strip);
            cur = n.bin.rhs;
        } else break false;
        bound = try self.ta().alloc(?TermId, metas.items.len);
        @memset(bound, null);
        if (!try self.matchInstance(metas.items, bound, cur, goal)) continue;
        if (std.mem.indexOfScalar(?TermId, bound, null) == null) break true;
    };
    if (!matched) return self.fail(loc, "step claims '{s}', which is neither clause {d} of '{s}' nor that clause at arguments; the clause is '{s}' (write it as stated, or with a term in place of each parameter)", .{
        try self.renderTerm(goal), arm, self.text(rtok), try self.renderTerm(fact_f),
    });

    // REPLAY the peel with the arguments in hand. Every op but the last is a synthetic step; the
    // last is the claim's own justification.
    var step = try self.emitSynthetic(kb, loc, fact_f, .{ .cite_ref = .{ .stmt = stmt, .loc = loc } });
    var cur_f = fact_f;
    var next_arg: usize = 0;
    for (peels.items, 0..) |peel, i| {
        const n = self.pool.get(cur_f);
        const result: TermId, const just: kernel.Justification = switch (peel) {
            .open => blk: {
                const arg = bound[next_arg].?;
                next_arg += 1;
                break :blk .{ try self.pool.open(n.quant.body, arg), .{ .apply_at = .{ .step = step, .with = arg, .with_loc = loc } } };
            },
            .strip => blk: {
                const guard = (try self.emitDischargeStep(kb, loc, n.bin.lhs)) orelse
                    return self.fail(loc, "clause {d} of '{s}' at these arguments holds under '{s}', which no step in scope states; state it before this step, or claim '{s}'", .{
                        arm, self.text(rtok), try self.renderTerm(n.bin.lhs), try self.renderTerm(cur_f),
                    });
                break :blk .{ n.bin.rhs, .{ .modus_ponens = .{ .implication = step, .antecedent = guard } } };
            },
        };
        if (i == peels.items.len - 1) return just;
        step = try self.emitSynthetic(kb, loc, result, just);
        cur_f = result;
    }
    unreachable;
}

/// Cite `stmt` for `goal`, weakening it when a model transfer relativized the claim: a fact holding
/// UNCONDITIONALLY on the carrier derives the bare `∀v; …` where the step claims `∀v; guard(v) -> …`.
/// Axioms, theorems and definition clauses all come through here: a clause paired under a guarded
/// model is such a fact too.
fn citeOrWeaken(self: *Prove, kb: kernel.BlockId, loc: u32, stmt: InternPool.Index, goal: TermId) Error!kernel.Justification {
    if (self.model != InternPool.Index.none and self.model != .universe) {
        const fact_f = try self.pool.copyIn(self.ctx.interner, self.ctx.interner.keyOf(stmt).fact.formula);
        if (!self.pool.alphaEq(fact_f, goal)) {
            if (try self.emitWeakening(kb, loc, stmt, fact_f, goal)) |just| return just;
        }
    }
    return .{ .cite_ref = .{ .stmt = stmt, .loc = loc } };
}

/// AUTO-WEAKENING: prove a RELATIVIZED `goal = ∀v1; g11(v1) -> g12(v1) -> ∀v2; g21(v2) -> …
/// -> Core` from a cited fact whose formula `fact_f = ∀v1; ∀v2; … -> Core` holds
/// UNCONDITIONALLY (mapped to itself under a guarded model). Since `∀v;P ⊢ ∀v; guard(v)->P`,
/// synthesize: per binder an UNGUARDED `fix` with one nested `assume` PER GUARD (a
/// multi-qualifier sort injects several, in claim order); innermost cite the fact +
/// multi-arg apply_at to Core; unwind with discharge per assume + generalize per
/// fix — deriving exactly the claim's guard CHAIN. Returns the OUTERMOST generalize
/// justification, or null if `goal` isn't a guarded relativization of `fact_f`.
fn emitWeakening(self: *Prove, kb: kernel.BlockId, loc: u32, stmt: InternPool.Index, fact_f: TermId, goal: TermId) Error!?kernel.Justification {
    // Walk goal + fact in PARALLEL, classifying each leading `->` on the goal by DIFF against the
    // source: an injected relativization GUARD appears on the goal but NOT at the corresponding
    // position of the source (source has a `∀` or the core there) → strip it, associating it with
    // the MOST RECENTLY peeled binder (guards are injected right after their binder opens; a
    // multi-qualifier sort injects several). A GENUINE antecedent appears in BOTH (matching) →
    // part of the Core, left in place. Stop at a non-`∀`/`->` head or a genuine antecedent.
    var eigen: std.ArrayList(term.Node.Fvar) = .empty;
    var guards_per: std.ArrayList(std.ArrayList(TermId)) = .empty;
    // Source antecedents the goal's guard chain SUBSUMES (see the `.implies` arm): each is
    // discharged at the innermost step by projecting `antecedent` out of `guard`.
    // `binder` is the index of the binder the antecedent follows in the source, so the innermost
    // step discharges it right after applying that binder: a source over a refined sort
    // interleaves its premises with its binders (`∀u; g(u) -> ∀v; g(v) -> …`).
    const Subsumed = struct { guard: TermId, antecedent: TermId, binder: usize };
    var subsumed: std.ArrayList(Subsumed) = .empty;
    var g = goal;
    var f = fact_f;
    while (true) {
        const gn = self.pool.get(g);
        if (gn == .quant and gn.quant.q == .forall) {
            const fn_ = self.pool.get(f);
            if (fn_ != .quant or fn_.quant.q != .forall) return null; // fact has fewer binders
            const fv = try self.freshNamed("w");
            const sort: SortId = @enumFromInt(@intFromEnum(gn.quant.sort));
            const fvar: term.Node.Fvar = .{ .name = fv, .sort = sort };
            const fvt = try self.pool.add(.{ .fvar = fvar });
            try eigen.append(self.ta(), fvar);
            try guards_per.append(self.ta(), .empty);
            g = try self.pool.open(gn.quant.body, fvt);
            f = try self.pool.open(fn_.quant.body, fvt);
            continue;
        }
        if (gn == .bin and gn.bin.op == .implies) {
            const fn_ = self.pool.get(f);
            // GENUINE antecedent: the source ALSO has a leading `->` with the SAME antecedent →
            // it's part of the Core, not a guard. Stop peeling (the rest, incl. this `->`, is Core).
            if (fn_ == .bin and fn_.bin.op == .implies and self.pool.alphaEq(gn.bin.lhs, fn_.bin.lhs)) break;
            // SUBSUMED antecedent: the source's leading `->` antecedent is a CONJUNCT of the
            // goal's injected guard. This is the multi-qualifier case — the ambient sort refines
            // a base whose own guard is what the source states as a premise (`Perm = Fn where
            // invertible` under `SymPerm = Perm where hasFiniteSupport`, against a source axiom
            // reading `invertible(f) -> …`). The guard chain already carries the premise, so
            // consume BOTH: strip the goal's conjunction as a guard and the source's antecedent
            // as discharged by it. `subsumed` records which guard discharges which antecedent so
            // the innermost step can project it back out.
            if (fn_ == .bin and fn_.bin.op == .implies and eigen.items.len > 0) {
                var probe: std.ArrayList(bool) = .empty;
                if (try self.conjunctPath(gn.bin.lhs, fn_.bin.lhs, &probe) and probe.items.len > 0) {
                    try guards_per.items[guards_per.items.len - 1].append(self.ta(), gn.bin.lhs);
                    try subsumed.append(self.ta(), .{ .guard = gn.bin.lhs, .antecedent = fn_.bin.lhs, .binder = eigen.items.len - 1 });
                    g = gn.bin.rhs;
                    f = fn_.bin.rhs;
                    continue;
                }
            }
            // else INJECTED guard (absent from the source here) → strip, associate with the binder.
            if (eigen.items.len == 0) return null; // a guard before any binder — not relativization
            try guards_per.items[guards_per.items.len - 1].append(self.ta(), gn.bin.lhs);
            g = gn.bin.rhs;
            continue;
        }
        break;
    }
    if (eigen.items.len == 0) return null; // nothing to weaken
    if (!self.pool.alphaEq(g, f)) return null; // cores differ — not a plain weakening

    // Build the block spine outer→inner: per binder an UNGUARDED fix, then one assume per
    // guard (claim order = nesting order).
    const nblocks = eigen.items.len;
    const fix_blk = try self.ta().alloc(kernel.BlockId, nblocks);
    const asm_blk = try self.ta().alloc([]kernel.BlockId, nblocks);
    var parent = kb;
    for (eigen.items, 0..) |ev, i| {
        fix_blk[i] = try self.newSyntheticBlock(try self.freshNamed("weaken"), parent, .{ .fix = .{ .v = ev, .guard = null } });
        parent = fix_blk[i];
        const gs = guards_per.items[i].items;
        const abs_ = try self.ta().alloc(kernel.BlockId, gs.len);
        for (gs, abs_) |gg, *ab| {
            ab.* = try self.newSyntheticBlock(try self.freshNamed("weaken-assume"), parent, .{ .assume = gg });
            parent = ab.*;
        }
        asm_blk[i] = abs_;
    }
    // innermost: cite the fact, then apply_at at each eigenvar in turn, discharging after each
    // binder the SUBSUMED antecedents that follow it in the source: the guard chain carries each
    // as a conjunct, so project it out (and_elim down the enclosing `assume`'s conjunction) and
    // modus_ponens. `subsumed` is in walk order, so one cursor runs through it.
    const inner = parent;
    var cur = try self.emitSynthetic(inner, loc, fact_f, .{ .cite_ref = .{ .stmt = stmt, .loc = loc } });
    var cur_f = fact_f;
    var next_subsumed: usize = 0;
    for (eigen.items, 0..) |ev, binder| {
        const fvt = try self.pool.add(.{ .fvar = ev });
        const quantified = self.pool.get(cur_f);
        if (quantified != .quant) return null;
        const opened = try self.pool.open(quantified.quant.body, fvt);
        cur = try self.emitSynthetic(inner, loc, opened, .{ .apply_at = .{ .step = cur, .with = fvt, .with_loc = loc } });
        cur_f = opened;
        while (next_subsumed < subsumed.items.len and subsumed.items[next_subsumed].binder == binder) : (next_subsumed += 1) {
            const sb = subsumed.items[next_subsumed];
            const node = self.pool.get(cur_f);
            if (node != .bin or node.bin.op != .implies) return null;
            // find the `assume` block whose hypothesis IS `sb.guard`, and project the antecedent
            // out of it. The blocks were built above, so look them up by formula rather than
            // through `known` (which is not populated for synthetic blocks).
            var src: ?kernel.SRef = null;
            for (asm_blk[binder], 0..) |ab, gi| {
                if (self.pool.alphaEq(guards_per.items[binder].items[gi], sb.guard)) {
                    const whole = try self.emitSynthetic(inner, loc, sb.guard, .{ .hypothesis = .{ .id = ab, .loc = loc } });
                    src = try self.emitConjunctExtractFrom(inner, loc, sb.guard, sb.antecedent, whole);
                    break;
                }
            }
            const ant = src orelse return null;
            cur = try self.emitSynthetic(inner, loc, node.bin.rhs, .{ .modus_ponens = .{ .implication = cur, .antecedent = ant } });
            cur_f = node.bin.rhs;
        }
    }
    // unwind inner→outer: discharge per assume (rebuilding the guard chain), generalize
    // per fix. Every export but the OUTERMOST is an emitted synthetic in its enclosing block;
    // the outermost is returned as the claim's justification.
    var conc = g; // Core (== fact core)
    var just: kernel.Justification = undefined;
    var i: usize = nblocks;
    while (i > 0) {
        i -= 1;
        const gs = guards_per.items[i].items;
        var j: usize = gs.len;
        while (j > 0) {
            j -= 1;
            self.closeSyntheticBlock(asm_blk[i][j]);
            just = .{ .discharge = .{ .id = asm_blk[i][j], .loc = loc } };
            conc = try self.pool.add(.{ .bin = .{ .op = .implies, .lhs = gs[j], .rhs = conc } });
            const encl = if (j > 0) asm_blk[i][j - 1] else fix_blk[i];
            _ = try self.emitSynthetic(encl, loc, conc, just);
        }
        self.closeSyntheticBlock(fix_blk[i]);
        just = .{ .generalize = .{ .id = fix_blk[i], .loc = loc } };
        const ev = eigen.items[i];
        const closed = try self.pool.close(conc, ev.name);
        conc = try self.pool.add(.{ .quant = .{ .q = .forall, .sort = ev.sort, .hint = ev.name, .body = closed } });
        if (i > 0) {
            const encl = if (asm_blk[i - 1].len > 0) asm_blk[i - 1][asm_blk[i - 1].len - 1] else fix_blk[i - 1];
            _ = try self.emitSynthetic(encl, loc, conc, just);
        }
    }
    _ = &cur;
    return just;
}

/// ITERATIVE guard-discharge driver — replaces the former mutual recursion
/// emitDischargeStep↔emitModelDischarge↔emitClosureDischarge↔emitConjDischarge (Zig will disallow
/// recursion; the depth was composite-witness op-nesting). Produce a PROVEN step whose formula is
/// `g0`, returning its SRef, or null if `g0` isn't dischargeable.
///
/// The recursion is a tree over the WITNESS structure: discharging `g = guard(op(a,b))` via a
/// closure needs the SRefs of discharging `guard(a)` / `guard(b)` first, then emits its own
/// elim/both/modus_ponens. Modeled as a worklist of `Op` frames + a `results` SRef stack,
/// two-color (a compound op is pushed, its sub-goals solved, then it COMBINES from their results).
///
/// `Op` variants:
///   - `.solve` a single guard goal: dischargeLocal → SRef; else a model CLOSURE applies → cite +
///     apply_at NOW (no children), then push `.mp_chain` + a `.conj` per `->` premise; else a
///     top-level conjunction → push `.conj`; else FAIL.
///   - `.conj` discharge a conjunction TREE: `and` → push `.and_fold` + `.conj`(lhs)+`.conj`(rhs);
///     leaf → `.solve` it.
///   - `.and_fold` / `.mp_chain` COMBINE: pop child SRefs, emit both / the modus_ponens chain.
///   - `.or_intro` COMBINE: pop the one side proved, introduce the disjunction.
/// A failed sub-goal sets `failed`: the driver resumes at the latest untried side of a disjunction,
/// and with none left abandons the driver (any steps already emitted are orphaned — exactly as the recursion left them).
/// A closure applied to a composite witness: cite `fact`, then walk `steps` — an `elim` applies
/// the next binder at an argument, a `premise` strips the next `->` with the next premise SRef.
/// A closure stated over a refined sort interleaves the two (`∀v; g(v) -> ∀w; g(w) -> …`).
const MpChain = struct {
    fact: InternPool.Index,
    formula: TermId,
    g: TermId,
    steps: []const Step,
    nprem: usize,
    const Step = union(enum) { elim: TermId, premise };
};

fn dischargeGoal(self: *Prove, kb: kernel.BlockId, loc: u32, g0: TermId) Error!?kernel.SRef {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const a = scratch.allocator();

    const Op = union(enum) {
        solve: TermId, // discharge a single guard goal g
        conj: TermId, // discharge a conjunction tree f (fold of leaf solves)
        and_fold: TermId, // pop 2 child SRefs → both(f) → push
        or_intro: struct { g: TermId, left: bool }, // pop the chosen side's SRef → either_lhs/either_rhs → push
        mp_chain: MpChain, // pop nprem premise SRefs → cite the closure, apply/mp it down to g
    };
    var work: std.ArrayList(Op) = .empty;
    var results: std.ArrayList(kernel.SRef) = .empty;
    // A disjunction needs ONE side. The left is tried first; this records the state to resume from
    // with the right, should anything the left needs fail.
    const Alternative = struct { work: []const Op, results: []const kernel.SRef, g: TermId };
    var alternatives: std.ArrayList(Alternative) = .empty;
    var failed = false;
    try work.append(a, .{ .solve = g0 });

    while (true) {
        if (failed) {
            const alt = alternatives.pop() orelse break;
            failed = false;
            work.clearRetainingCapacity();
            try work.appendSlice(a, alt.work);
            results.clearRetainingCapacity();
            try results.appendSlice(a, alt.results);
            try work.append(a, .{ .or_intro = .{ .g = alt.g, .left = false } });
            try work.append(a, .{ .solve = self.pool.get(alt.g).bin.rhs });
        }
        const op = work.pop() orelse break;
        switch (op) {
            .solve => |g| {
                // what the proof KNOWS, by identity — the only local source.
                if (try self.refForKnown(kb, loc, g)) |sref| {
                    try results.append(a, sref);
                    continue;
                }
                // model closure? — g = pred(t), t = op(args); cite+elim, then the `->` premises.
                if (self.model != InternPool.Index.none and self.model != .universe) {
                    switch (try self.setupClosure(kb, loc, g, a, &work)) {
                        .base => |sref| {
                            try results.append(a, sref);
                            continue;
                        },
                        .setup => continue, // closure frames pushed
                        .none => {},
                    }
                }
                // top-level conjunction (source 4).
                const n = self.pool.get(g);
                if (n == .bin and n.bin.op == .and_op) {
                    try work.append(a, .{ .conj = g });
                    continue;
                }
                // A disjunction the transfer injected: `nonzero(a) or nonneg(n)` on F*, where the
                // sort's own guard is one side. Only under a model: a written proof states its guards.
                if (self.model != InternPool.Index.none and self.model != .universe and n == .bin and n.bin.op == .or_op) {
                    try alternatives.append(a, .{
                        .work = try a.dupe(Op, work.items),
                        .results = try a.dupe(kernel.SRef, results.items),
                        .g = g,
                    });
                    try work.append(a, .{ .or_intro = .{ .g = g, .left = true } });
                    try work.append(a, .{ .solve = n.bin.lhs });
                    continue;
                }
                failed = true; // undischargeable
            },
            .conj => |f| {
                const n = self.pool.get(f);
                if (n == .bin and n.bin.op == .and_op) {
                    // push FOLD then children (right, left) → left folds first (results order).
                    try work.append(a, .{ .and_fold = f });
                    try work.append(a, .{ .conj = n.bin.rhs });
                    try work.append(a, .{ .conj = n.bin.lhs });
                } else {
                    try work.append(a, .{ .solve = f }); // a leaf guard
                }
            },
            .and_fold => |f| {
                const r = results.pop().?;
                const l = results.pop().?;
                try results.append(a, try self.emitSynthetic(kb, loc, f, .{ .both = .{ .left = l, .right = r } }));
            },
            .or_intro => |o| {
                const side = results.pop().?;
                try results.append(a, try self.emitSynthetic(kb, loc, o.g, if (o.left) .{ .either_lhs = side } else .{ .either_rhs = side }));
            },
            .mp_chain => |mc| {
                // the nprem premise SRefs are the top of `results`, in premise order (premise 0
                // pushed first = deeper). Cite the closure and walk its binders and `->` chain.
                const prems = results.items[results.items.len - mc.nprem ..];
                var cur = try self.emitSynthetic(kb, loc, mc.formula, .{ .cite_ref = .{ .stmt = mc.fact, .loc = loc } });
                var cur_formula = mc.formula;
                var next_premise: usize = 0;
                for (mc.steps) |step| {
                    const node = self.pool.get(cur_formula);
                    switch (step) {
                        .elim => |arg| {
                            const opened = try self.pool.open(node.quant.body, arg);
                            cur = try self.emitSynthetic(kb, loc, opened, .{ .apply_at = .{ .step = cur, .with = arg, .with_loc = loc } });
                            cur_formula = opened;
                        },
                        .premise => {
                            // cur_formula is `Pi -> rest`; mp off Pi.
                            cur = try self.emitSynthetic(kb, loc, node.bin.rhs, .{ .modus_ponens = .{ .implication = cur, .antecedent = prems[next_premise] } });
                            cur_formula = node.bin.rhs;
                            next_premise += 1;
                        },
                    }
                }
                results.items.len -= mc.nprem;
                std.debug.assert(self.pool.alphaEq(cur_formula, mc.g)); // reached the conclusion == g
                try results.append(a, cur);
            },
        }
    }
    if (failed or results.items.len == 0) return null;
    return results.items[0];
}

/// Try to SET UP a model-closure discharge of `g = pred(t)` (t = op(args)) onto `work`: find the
/// first nominated fact that either IS `g` (base — cite, push its SRef, done) or applies as a
/// CLOSURE (cite + apply_at the args NOW — those steps need no children — then push an
/// `.mp_chain` combiner + a `.conj` sub-goal per `->` premise). Returns true if a discharge was set
/// up (base pushed a result, or closure pushed frames), false if no fact applied (caller continues).
fn setupClosure(self: *Prove, kb: kernel.BlockId, loc: u32, g: TermId, a: std.mem.Allocator, work: anytype) Error!union(enum) { base: kernel.SRef, setup, none } {
    const gnode = self.pool.get(g);
    if (gnode != .pred) return .none;
    const gargs = self.pool.args(gnode.pred);
    if (gargs.len != 1) return .none;
    const t = gargs[0];
    const tnode = self.pool.get(t);
    const head: InternPool.Index = switch (tnode) {
        .app => |ap| @enumFromInt(@intFromEnum(ap.sym)),
        else => return .none,
    };
    var facts: std.ArrayList(InternPool.Index) = .empty;
    try self.ctx.interner.modelDischargers(self.model, head, &facts, self.ta());
    for (facts.items) |fact| {
        const formula = try self.pool.copyIn(self.ctx.interner, self.ctx.interner.keyOf(fact).fact.formula);
        const cite_just: kernel.Justification = .{ .cite_ref = .{ .stmt = fact, .loc = loc } };
        // BASE: the fact IS the guard → cite; the kernel re-checks formula == g. The driver pushes
        // the returned SRef onto its results stack.
        if (self.pool.alphaEq(formula, g)) {
            return .{ .base = try self.emitSynthetic(kb, loc, g, cite_just) };
        }
        // CLOSURE: plan the walk down the fact at the args — a binder per argument, with the
        // `->` premises wherever they stand (between binders when the fact is stated over a
        // refined sort, after them otherwise) — then push mp_chain + the premises. Nothing is
        // emitted until the premises are solved.
        if (tnode != .app) continue;
        const args = self.pool.args(tnode.app);
        var steps: std.ArrayList(MpChain.Step) = .empty;
        var premises: std.ArrayList(TermId) = .empty;
        var f = formula;
        var ok = true;
        for (args) |arg| {
            var node = self.pool.get(f);
            while (node == .bin and node.bin.op == .implies) {
                try premises.append(a, node.bin.lhs);
                try steps.append(a, .premise);
                f = node.bin.rhs;
                node = self.pool.get(f);
            }
            if (node != .quant or node.quant.q != .forall) {
                ok = false;
                break;
            }
            try steps.append(a, .{ .elim = arg });
            f = try self.pool.open(node.quant.body, arg);
        }
        if (!ok) continue;
        while (!self.pool.alphaEq(f, g)) {
            const node = self.pool.get(f);
            if (node != .bin or node.bin.op != .implies) {
                ok = false;
                break;
            }
            try premises.append(a, node.bin.lhs);
            try steps.append(a, .premise);
            f = node.bin.rhs;
        }
        if (!ok) continue;
        // push the mp-chain combiner, then a `.conj` per premise (premise 0 pushed FIRST = its
        // result deepest, matching `.mp_chain`'s premise-order read).
        try work.append(a, .{ .mp_chain = .{ .fact = fact, .formula = formula, .g = g, .steps = steps.items, .nprem = premises.items.len } });
        var i = premises.items.len;
        while (i > 0) {
            i -= 1;
            try work.append(a, .{ .conj = premises.items[i] });
        }
        return .setup;
    }
    return .none;
}

/// Under a GUARDED model, a transferred `apply_at` at a mapped constant or operation owes the
/// target sort's guard of it, which only a nomination in the model block can supply
/// (`src.C: TGT(fact)`, `src.op: f -| fact`). When `guard` is such a guard and the block
/// nominates nothing for its symbol, report that at the block's mapping line, in the file that
/// declares the model, and fail the step. Otherwise return, leaving the step to the kernel.
fn unmetModelGuard(self: *Prove, guard: TermId) Error!void {
    if (self.model == InternPool.Index.none or self.model == .universe) return;
    const interner = self.ctx.interner;
    const gnode = self.pool.get(guard);
    if (gnode != .pred) return;
    const gargs = self.pool.args(gnode.pred);
    if (gargs.len != 1) return;
    const tnode = self.pool.get(gargs[0]);
    if (tnode != .app) return;
    const head: InternPool.Index = @enumFromInt(@intFromEnum(tnode.app.sym));
    var nominated: std.ArrayList(InternPool.Index) = .empty;
    try interner.modelDischargers(self.model, head, &nominated, self.ta());
    if (nominated.items.len > 0) return;
    // the source spelling the block maps onto `head`
    const source_name: StrId = find: {
        var cur = self.model;
        while (true) {
            const m = interner.keyOf(cur).model;
            for (m.lexical) |e| if (e.tgt == head) break :find e.name;
            if (cur == m.parent) return;
            cur = m.parent;
        }
    };
    // the block's own mapping line, when the model has a name in its home file
    const home = interner.keyOf(self.model).model.home;
    if (home == InternPool.Index.none) return;
    const home_ns = interner.namespace(.universe, home) catch return error.OutOfMemory;
    const model_name = self.ctx.idents.nameOf(self.ctx.io, home_ns, self.model) orelse return;
    const fid = self.ctx.fileOf(home) orelse return;
    const decl = self.ctx.declOf(fid, model_name) orelse return;
    if (decl.* != .model) return;
    const written: lexer.Token = for (decl.model.identifiers) |im| {
        const mp = switch (im) {
            .basic => |b| b,
            else => continue,
        };
        if (mp.source.name == source_name) break mp.source;
    } else return;
    const qual = if (written.qualifier == InternPool.Index.none) "" else interner.stringBytes(written.qualifier);
    const dot = if (qual.len == 0) "" else ".";
    const src_text = interner.stringBytes(source_name);
    const tgt_text = interner.stringBytes(interner.nameOf(head));
    const rendered = try self.renderTerm(guard);
    const args = .{ interner.stringBytes(model_name), qual, dot, src_text, tgt_text, rendered, self.transferLabel(), qual, dot, src_text, tgt_text };
    if (tnode.app.args.len == 0) {
        self.ctx.sink.add(self.ctx.diagFile(home), written.start, "model '{s}' maps `{s}{s}{s}` onto '{s}', a value of a refined sort, but nominates no fact proving its guard '{s}', which the transfer {s} needs. Name the fact on the mapping: `{s}{s}{s}: {s}(<fact>)`", args) catch return error.OutOfMemory;
    } else {
        self.ctx.sink.add(self.ctx.diagFile(home), written.start, "model '{s}' maps `{s}{s}{s}` onto '{s}', into a refined sort, but nominates no closure fact proving its guard '{s}', which the transfer {s} needs. Name the fact on the mapping: `{s}{s}{s}: {s} -| <fact>`", args) catch return error.OutOfMemory;
    }
    return error.Recover;
}

fn lowAncestorOrSelf(blocks: []const kernel.Block, a: kernel.BlockId, b: kernel.BlockId) bool {
    var cur: ?kernel.BlockId = b;
    while (cur) |c| {
        if (c == a) return true;
        cur = blocks[@intFromEnum(c)].parent;
    }
    return false;
}

// -- reference resolution --------------------------------------------------------------

fn resolveBlockRef(self: *Prove, w: *const Walk, tok: lexer.Token) Error!kernel.BRef {
    const name = try self.localName(tok);
    const target = w.resolveStep(name) orelse {
        return self.fail(tok.start, "unknown reference '{s}'", .{self.text(tok)});
    };
    return switch (target) {
        .block => |ord| .{ .id = self.kernelBlock(ord), .loc = tok.start },
        .step => self.fail(tok.start, "'{s}' names a step; a subproof reference is required", .{self.text(tok)}),
    };
}

// -- schema instantiation --------------------------------------------------------------

/// A resolved schema reference: the schema's file/namespace + its AST decl. Reachable only
/// after the read pass resolved the `.schema` locator to `done`.
const ResolvedSchema = struct {
    /// the schema's `.schema` locator Index in the fact table
    index: InternPool.Index,
    file: InternPool.Index,
    /// the schema's ORIGIN namespace (universe-of-`file`) — where its parameter sort tokens
    /// resolve. NOT the citing qualifier's namespace: a fact-alias resolves to the same schema
    /// from a different namespace, and its param sorts still live in the declaring file.
    ns: InternPool.Index,
    name: StrId, // the schema's name (keys the AST registry + the instance payload)
    /// the schema's Fact (params + formula) — a schema is an axiom/theorem/hole whose
    /// `Fact.params != null` (extracted via `ast.factOf`, decl-kind-agnostic).
    fact: ast.Fact,
    source: []const u8,
};

/// Resolve a schema name token (optionally `ns.`-qualified) to its file/ns + AST decl.
/// A schema resolves through the FACT table — its ProveTask published a `.schema` locator
/// (the read pass guarantees it `proven`); the decl itself comes from the by-name AST
/// registry (so a synthetic schema, and a fact-alias-to-a-schema, resolve too).
fn resolveSchemaRef(self: *Prove, tok: lexer.Token) Error!ResolvedSchema {
    return self.schemaIn(try self.resolveQualifier(tok), tok);
}

/// The schema `tok` names in namespace `ns`.
fn schemaIn(self: *Prove, ns: InternPool.Index, tok: lexer.Token) Error!ResolvedSchema {
    const st = self.ctx.facts.lookup(self.ctx.io, .{ .namespace = ns, .name = tokName(tok) }) orelse
        return self.fail(tok.start, "unknown schema '{s}'", .{self.text(tok)});
    const ix = switch (st) {
        .proven => |x| x,
        // neither is a usable schema: `pending` is an undemanded LEMMA, and a lemma can
        // never be a schema (a schema carries params and is cited by name across files).
        .in_flight, .pending => return self.fail(tok.start, "unknown schema '{s}'", .{self.text(tok)}),
    };
    return self.schemaAt(ix, tok);
}

/// The `ResolvedSchema` of a `.schema` locator Index (diagnostics anchored at `tok`).
fn schemaAt(self: *Prove, ix: InternPool.Index, tok: lexer.Token) Error!ResolvedSchema {
    const loc = switch (self.ctx.interner.keyOf(ix)) {
        .schema => |s| s,
        else => return self.fail(tok.start, "'{s}' is not a schema", .{self.text(tok)}),
    };
    const fid = self.ctx.fileOf(loc.file).?;
    const decl = self.ctx.declOf(fid, loc.name) orelse
        return self.fail(tok.start, "internal: schema '{s}' locator has no decl", .{self.text(tok)});
    // a schema is an axiom/theorem/hole with params; extract its Fact decl-kind-agnostically.
    const fact = ast.factOf(decl) orelse
        return self.fail(tok.start, "'{s}' is not a schema", .{self.text(tok)});
    const origin_ns = self.ctx.interner.namespace(.universe, loc.file) catch return error.OutOfMemory;
    return .{
        .index = ix,
        .file = loc.file,
        .ns = origin_ns,
        .name = loc.name,
        .fact = fact,
        .source = self.ctx.files.get(@intFromEnum(fid)).source,
    };
}

/// Elaborate the instantiation args in the CALLER's Elab `e` (caller scope + ns, so args
/// may reference caller-local binders), binding each schema param to a `Schema.SchemaArg`.
/// A value param → the elaborated arg term; an N-ary param → a lambda arg (or a bare
/// symbol eta-expanded). Sort tokens resolve in the SCHEMA's ns via a schema-scoped Elab.
/// `source_space`: bind the args in SOURCE space (the param sorts resolve un-remapped and `e`
/// is a source-space Elab) — the twins a source-space pass inside the instance substitutes.
fn bindSchemaArgs(self: *Prove, e: *Elab, rs: ResolvedSchema, c: ast.Step.Claim, source_space: bool) Error!*Schema.SchemaArgs {
    return self.bindSchemaArgsUnder(e, rs, c, source_space, null);
}

/// As `bindSchemaArgs`, but resolving the schema's parameter SORTS under an explicit model
/// rather than the citing proof's ambient one. Needed when a cite names a model that the
/// current proof is not itself running under: `[using model(M) src.sch(arg)]` with no discharge
/// instantiates the SOURCE schema, so `src.sch`'s parameter sorts must remap through M (the
/// container's `Item` becoming the carrier's `Grp`) while the arg is read in the citer's space.
fn bindSchemaArgsUnder(self: *Prove, e: *Elab, rs: ResolvedSchema, c: ast.Step.Claim, source_space: bool, model_override: ?InternPool.Index) Error!*Schema.SchemaArgs {
    const params = rs.fact.params.?;
    if (c.args.len != params.len) {
        return self.fail(c.schema.?.start, "schema '{s}' expects {d} argument(s), got {d}", .{
            self.text(c.schema.?), params.len, c.args.len,
        });
    }
    // a schema-scoped Elab to resolve param SORT tokens in the schema's ns. Under a model
    // TRANSFER it is model-aware, so a param sort `Elem` remaps to its target (`Num`) —
    // matching the caller's already-remapped lambda args.
    var empty_walk = Walk.init(self.ta(), self.ctx.interner, rs.source, self.ctx.sink);
    var se = Elab.init(self.ta(), self.ctx.io, self.ctx, self.ctx.interner, &self.ctx.idents, self.pool, self.ctx.sink, rs.source, &empty_walk, rs.ns, &self.fresh_counter);
    se.model = if (source_space) .universe else (model_override orelse self.model);

    const args = try self.ctx.arena.create(Schema.SchemaArgs);
    args.* = .empty;
    for (params, c.args) |p, arg_raw| {
        // in source space an arg is read from the source AST (see `source_ast`).
        const arg_expr = if (source_space) self.sourceExpr(arg_raw) else arg_raw;
        const pname = tokName(p.name);
        // Switch on the KIND, not the arity. These used to coincide ("no args" ⇒ "is a value"),
        // but a nullary PRED `q()` has zero args and is still predicate-shaped — it binds a whole
        // proposition, so it takes the generator path with an empty argument list, not the value
        // path (which would ask for a result sort a pred does not have).
        if (p.kind == .value) {
            // VALUE param: elaborate the arg at the use site; sort-check vs the param sort.
            const want = try se.resolveSortTok(p.resultSort().?); // a VALUE param: token present
            const typed = try e.elaborateExpr(arg_expr);
            // a value param declared `Prop` has no carrier either (see the generator case below).
            const want_carrier: InternPool.Index = if (want == Elab.prop_sort) @enumFromInt(@intFromEnum(want)) else self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(want)));
            const got_carrier = if (typed.sort == Elab.prop_sort) @intFromEnum(typed.sort) else @intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(typed.sort))));
            if (@intFromEnum(want_carrier) != got_carrier) {
                // UNDISCHARGED MODEL OBLIGATION, named rather than left as a type error.
                // A transfer re-proves the source body under the overlay, and an
                // un-overloaded entity maps to ITSELF — so a citation of an axiom the model
                // never discharged arrives in SOURCE space while its args are already in
                // TARGET space. Sound (design/model-design.md, "Why you can't cite an
                // un-overloaded axiom over an abstract sort"), but it surfaces inside the
                // SOURCE theory's file, which the author never wrote.
                //
                // THE TEST: this proof is a transfer, and the model maps the sort we WANTED
                // onto the one we GOT. That pair can only be related this way by the overlay
                // itself, so the mismatch IS the undischarged citation.
                if (self.model != InternPool.Index.none and self.model != .universe) {
                    const want_ix: InternPool.Index = @enumFromInt(@intFromEnum(want));
                    if (@intFromEnum(self.ctx.interner.applyModel(self.model, want_ix)) == got_carrier) {
                        return self.fail(Elab.exprLoc(arg_expr), "this step cites a fact the model does not discharge: it arrives over '{s}', the model's SOURCE sort, while the proof is in '{s}'. Add that fact's `<-` obligation to the model block — a transferred theorem may only cite source axioms the model discharges. If it is a THEOREM that another model `N` discharges an axiom with, the obligation is `N@<that axiom> <- <local fact>`.", .{
                            self.ctx.interner.sortName(@enumFromInt(@intFromEnum(want))), self.sortName(typed.sort),
                        });
                    }
                }
                return self.failSchemaArgSort(Elab.exprLoc(arg_expr), want, typed.sort);
            }
            // store the CARRIER: terms are carrier-level (fvars mint at carriers; sigs check
            // carriers), so a refined `want` (a param sort remapped to `H` under a model) must
            // not leak into the instance's expressions — refinement rides as guards, not sorts.
            const want_stored: SortId = if (typed.sort == Elab.prop_sort) want else @enumFromInt(@intFromEnum(want_carrier));
            try args.put(self.ctx.arena, pname, .{ .value = .{ .id = typed.id, .sort = want_stored } });
        } else {
            // N-ary GENERATOR param: a lambda arg (or a bare symbol → eta-expand). Sorts are
            // stored at their CARRIERS (a refined resolution leaks guards-as-sorts otherwise).
            const arg_sorts = try self.ctx.arena.alloc(SortId, p.argSorts().len);
            for (p.argSorts(), arg_sorts) |st, *out| {
                const rs_sort = try se.resolveSortTok(st);
                out.* = @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(rs_sort)))));
            }
            const rr = if (p.resultSort()) |rt| try se.resolveSortTok(rt) else Elab.prop_sort;
            // A `=> Prop` generator param yields a PROPOSITION, which has no sort and therefore
            // no carrier to lower to — `carrierOf` would index the absent marker. The common
            // case (`prop: Nat -> Prop`) takes this branch.
            const result_sort: SortId = if (rr == Elab.prop_sort) rr else @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(rr)))));
            const lam = try self.bindLambdaArg(e, arg_expr, arg_sorts, result_sort);
            try args.put(self.ctx.arena, pname, lam);
        }
    }
    return args;
}

/// Bind an N-ary generator param's argument: a `fun x.. => body` lambda (binders bound as
/// fresh KEPT-FREE fvars, body elaborated with them in `e.scope`), or a bare symbol of the
/// signature (eta-expanded to `fun x.. => sym(x..)`). Terms build in `self.pool`.
fn bindLambdaArg(self: *Prove, e: *Elab, arg_expr: *const ast.Expr, arg_sorts: []const SortId, result_sort: SortId) Error!Schema.SchemaArg {
    switch (arg_expr.*) {
        .lambda => |l| {
            if (l.binders.len != arg_sorts.len) {
                return self.fail(l.tok.start, "schema parameter expects a {d}-argument lambda, got {d}", .{ arg_sorts.len, l.binders.len });
            }
            const fresh = try self.ctx.arena.alloc(StrId, l.binders.len);
            const scope_mark = e.scopeMark();
            for (l.binders, arg_sorts, fresh) |b, asort, *fr| {
                const bsort = try e.resolveSortTok(b.sort);
                if (@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(bsort)))) != @intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(asort))))) {
                    return self.failSchemaArgSort(b.sort.start, asort, bsort);
                }
                fr.* = try self.freshNamed(self.ctx.interner.stringBytes(tokName(b.name)));
                try e.pushBinder(tokName(b.name), asort, fr.*);
            }
            const body = try e.elaborateExpr(l.body);
            e.scopeTruncate(scope_mark);
            if (@intFromEnum(body.sort) != @intFromEnum(result_sort)) {
                return self.fail(Elab.exprLoc(l.body), "expected sort {s}, got {s}", .{ try self.sortLabel(result_sort, body.sort), try self.sortLabel(body.sort, result_sort) });
            }
            return .{ .lambda = .{ .body = body.id, .params = fresh, .arg_sorts = arg_sorts, .result_sort = result_sort } };
        },
        // A NULLARY pred argument is written `q()` — a zero-argument call, the same spelling
        // its declaration and its uses carry. There is nothing to eta-expand, and the callee
        // need not be a global: commonly it is the CALLER's own nullary-pred parameter being
        // passed along (`s1(q())` inside `a(q())`). Elaborate it in the caller's scope, which
        // resolves a schema param, a local binder, or a global alike.
        .call => |c| {
            if (arg_sorts.len != 0 or c.args.len != 0) {
                return self.fail(Elab.exprLoc(arg_expr), "schema parameter expects a {d}-argument lambda or a bare symbol, got an application", .{arg_sorts.len});
            }
            const prop = try e.elaborateExpr(arg_expr);
            return .{ .lambda = .{ .body = prop.id, .params = &.{}, .arg_sorts = &.{}, .result_sort = result_sort } };
        },
        .name => |tok| {
            if (arg_sorts.len == 0) {
                const prop = try e.elaborateExpr(arg_expr);
                return .{ .lambda = .{ .body = prop.id, .params = &.{}, .arg_sorts = &.{}, .result_sort = result_sort } };
            }
            // eta-sugar: a bare symbol `p` of the signature → `fun x.. => p(x..)`.
            const fresh = try self.ctx.arena.alloc(StrId, arg_sorts.len);
            const fvars = try self.ctx.arena.alloc(TermId, arg_sorts.len);
            for (arg_sorts, fresh, fvars) |asort, *fr, *fv| {
                fr.* = try self.freshNamed("eta");
                fv.* = try self.pool.add(.{ .fvar = .{ .name = fr.*, .sort = asort } });
            }
            const applied = try self.etaApply(e, tok, fvars, result_sort);
            return .{ .lambda = .{ .body = applied, .params = fresh, .arg_sorts = arg_sorts, .result_sort = result_sort } };
        },
        else => return self.fail(Elab.exprLoc(arg_expr), "schema parameter requires a lambda or a bare symbol", .{}),
    }
}

/// Build `sym(fvars…)` for eta-expansion, resolving `sym` in the caller ns and checking it
/// is a oper/pred of the right result sort.
fn etaApply(self: *Prove, e: *Elab, tok: lexer.Token, fvars: []const TermId, result_sort: SortId) Error!TermId {
    _ = result_sort;
    // reuse the caller Elab's call machinery by synthesizing a call expr is awkward; apply
    // directly via IdentKV lookup. (A qualified bare symbol was never supported here —
    // matching only its base name could falsely hit a local, so reject.)
    const sym = e.resolveSymbolTok(tok) orelse e.lookupIdentPub(self.ns, try self.localName(tok)) orelse
        return self.fail(tok.start, "unknown identifier '{s}'", .{self.text(tok)});
    const kind: term.AppKind = switch (self.ctx.interner.keyOf(sym)) {
        .pred => .pred,
        .oper, .constant => .app,
        else => return self.fail(tok.start, "'{s}' is not a symbol", .{self.text(tok)}),
    };
    return self.pool.addApp(kind, @enumFromInt(@intFromEnum(sym)), fvars);
}

/// Demand the monomorphized instance FACT for `[by instantiate schema(args)]`. Returns:
///   - `.proven`  → the instance fact Index (its formula copyIn's into the citing proof).
///   - `.blocked` → a TaskIndex to suspend on (the instance's ProveTask, just racked or
///                  already in flight). Called from the READ PASS.
/// Builds the payload idempotently (re-run on each wake); the hash keys FactKV dedup.
const InstanceOutcome = union(enum) { proven: InternPool.Index, blocked: Engine.TaskIndex, failed };

/// Reify a bound arg map durably (one `DurableArg` per param, in `pnames` order).
fn reifyArgs(self: *Prove, pnames: []const StrId, args: *const Schema.SchemaArgs) Allocator.Error![]const ProveTask.DurableArg {
    const durable = try self.ctx.arena.alloc(ProveTask.DurableArg, pnames.len);
    for (pnames, durable) |pname, *out| {
        const arg = args.get(pname).?;
        out.* = switch (arg) {
            .value => |v| .{ .value = .{ .off = try self.pool.reify(v.id, self.ctx.interner), .sort = v.sort } },
            .lambda => |l| .{ .lambda = .{ .off = try self.pool.reify(l.body, self.ctx.interner), .params = l.params, .arg_sorts = l.arg_sorts, .result_sort = l.result_sort } },
        };
    }
    return durable;
}

/// `se`: a SOURCE-space Elab for binding the args' source twins under a model transfer (the
/// accelerant plumbing passes one with the producer's fvar binds in scope); null → one is
/// derived from `e`'s walk. Unused outside a transfer.
/// `laws`: for an accelerant's generated schema, where it was declared; null for a written cite.
fn demandInstance(self: *Prove, e: *Elab, se: ?*Elab, c: ast.Step.Claim, laws: ?Site.Laws) Allocator.Error!InstanceOutcome {
    const written = (if (laws) |l| self.schemaIn(l.ns, c.schema.?) else self.resolveSchemaRef(c.schema.?)) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .failed,
    };
    // UNDER A MODEL, a schema the model names — a `<-` at the cited spelling or at one it
    // aliases — is DISCHARGED: the citer instantiates the discharging schema, as an ordinary
    // instance in the universe over ITS file. Its parameters already speak the target's sorts,
    // so the args — elaborated under the model, in the target's spelling — bind with no model on
    // the schema side and need no source-space twin; the body is the discharger's own. A schema
    // the model leaves alone is monomorphized under the model, as before.
    const cite_ns = if (laws) |l| l.ns else self.resolveQualifier(c.schema.?) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .failed,
    };
    const cite_model = if (laws) |l| l.model else self.model;
    const image = self.ctx.facts.modelImage(self.ctx.io, cite_model, .{ .namespace = cite_ns, .name = tokName(c.schema.?) }, written.index);
    const discharged = image != written.index;
    const rs = if (discharged) (self.schemaAt(image, c.schema.?) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .failed,
    }) else written;
    const inst_model: InternPool.Index = if (discharged) .universe else cite_model;
    // the schema's PARAM SORT tokens are ITS file's names: demand them in its namespace before
    // binding the args. A schema is checked only at an instantiation, so nothing has fetched
    // them yet — a QUALIFIED cite from another file (`a.tauto`) found `Fn` absent from a's
    // namespace and failed "unknown sort" at the declaration; an aliased cite only worked when
    // the citing file happened to declare the same sort name.
    if (try self.demandSchemaParamSorts(rs, inst_model)) |blocker| return .{ .blocked = blocker };
    const args = self.bindSchemaArgsUnder(e, rs, c, false, inst_model) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Recover => return .failed,
    };
    // SOURCE-space twins of the args (see `source_formulas`): bound with the model off, so a
    // source-space pass inside the instance substitutes source terms for the params. The same
    // map outside a model transfer, and for a discharged schema (whose body is target-space).
    const args_source: *Schema.SchemaArgs = if (!discharged and self.sourceSpaceAccelerants() and !self.painted_production) blk: {
        var derived = self.sourceElab(e.walk);
        const sp: *Elab = se orelse &derived;
        break :blk self.bindSchemaArgs(sp, rs, c, true) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
    } else args;
    const params = rs.fact.params.?;
    const schema_name = tokName(c.schema.?);
    // stable ordered param-name list for the hash + payload: the schema's params, then — under
    // a model transfer — the args' FREE VARIABLES of refined image sort (`freeFvarParams`).
    var pnames_list: std.ArrayList(StrId) = .empty;
    for (params) |p| try pnames_list.append(self.ctx.arena, tokName(p.name));
    if (inst_model != InternPool.Index.none and inst_model != .universe) {
        const base = try self.ctx.arena.dupe(StrId, pnames_list.items);
        self.freeFvarParams(e.walk, rs, inst_model, base, &pnames_list, args, args_source) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
    }
    const pnames = pnames_list.items;

    const hash = Schema.instanceHash(self.ctx.interner, self.pool, schema_name, pnames, args);
    const inst_name_bytes = std.fmt.allocPrint(self.ctx.arena, "{s}{{{x}}}", .{ self.ctx.interner.stringBytes(schema_name), hash }) catch return error.OutOfMemory;
    const inst_name = self.ctx.interner.internString(inst_name_bytes) catch return error.OutOfMemory;
    // the instance is minted in the CURRENT model's namespace over the schema's file: an
    // instantiate inside a model TRANSFER monomorphizes UNDER that model (so the schema
    // body's source syms overlay-remap, matching the caller's remapped args). `.universe`
    // (an ordinary proof, or a DISCHARGED schema) → the plain (universe, src_file) instance.
    const inst_ns = self.ctx.interner.namespace(inst_model, rs.file) catch return error.OutOfMemory;
    const key = FactKV.Key{ .namespace = inst_ns, .name = inst_name };
    try self.citeUnderSubstitution(key);
    try self.ctx.recordSchemaInstantiated(.{ .file = rs.file, .name = rs.name });

    if (self.ctx.facts.lookup(self.ctx.io, key)) |state| switch (state) {
        .proven => |ix| return .{ .proven = ix },
        .in_flight => |owner| {
            if (self.ownsUpChain(owner)) {
                // demanding an instance THIS task, or an instance above it, is proving — a cycle.
                self.ctx.sink.add(self.diagFile(), c.schema.?.start, "cyclic schema instantiation of '{s}'", .{self.text(c.schema.?)}) catch return error.OutOfMemory;
                return .failed;
            }
            return .{ .blocked = owner };
        },
        // `pending` is an undemanded LEMMA; a lemma is never a schema, a model
        // target, or an alias origin, so this is unreachable in practice —
        // treated as not-yet-available rather than asserted away.
        .pending => {},
    };
    // ABSENT: reify the args (and their source twins) durably + rack the instance ProveTask.
    const chain = switch (try self.childChain(rs.file, rs.name, c.schema.?.start)) {
        .chain => |l| l,
        .repeated => return .failed,
    };
    const durable = try self.reifyArgs(pnames, args);
    const durable_source = if (args_source == args) durable else try self.reifyArgs(pnames, args_source);
    const blocker = try self.h.rackIndexed(try ProveTask.new(self.ctx.arena, .{
        .file = rs.file,
        .name = inst_name,
        .loc = c.schema.?.start,
        .loc_file = self.step_file,
        .step_file = if (laws != null) self.step_file else null,
        .model = inst_model, // monomorphize the schema body UNDER the transfer's model (none for a discharged schema)
        .parent = self.self_key, // proof tree: this instance exists because THIS proof cited it
        .instance = .{ .schema_name = rs.name, .params = pnames, .args = durable, .args_source = durable_source },
        .chain = chain,
    }));
    return .{ .blocked = blocker };
}

/// Is task `owner` this proof, or a schema instance above it in the chain? An instance in progress
/// there is a CYCLE: it is waiting, directly or through the chain, on this proof.
fn ownsUpChain(self: *const Prove, owner: Engine.TaskIndex) bool {
    if (owner == self.h.self_index) return true;
    var link = self.chain;
    while (link) |l| : (link = l.up) if (l.task == owner) return true;
    return false;
}

/// The chain an instance of schema `(file, name)` demanded by this proof starts with: this proof's
/// link over its own chain when it is itself an instance, else empty. `.repeated` when the schema
/// would then appear more than `Verify.schema_repeats` times, diagnosed at `loc`: a schema's proof
/// is the same at every instance, so a chain that repeats one never ends.
fn childChain(self: *Prove, file: InternPool.Index, name: StrId, loc: u32) Allocator.Error!union(enum) { chain: ?*const ProveTask.ChainLink, repeated } {
    const own = self.own_schema orelse return .{ .chain = null };
    const link = try self.ctx.arena.create(ProveTask.ChainLink);
    link.* = .{ .task = self.h.self_index, .schema_file = own.file, .schema_name = own.name, .up = self.chain };
    var count: u32 = 1; // the instance being demanded
    var walk: ?*const ProveTask.ChainLink = link;
    while (walk) |l| : (walk = l.up) {
        if (l.schema_file == file and l.schema_name == name) count += 1;
    }
    const limit = self.ctx.verify.schema_repeats;
    if (count > limit) {
        self.ctx.sink.add(self.diagFile(), loc, "schema '{s}' would appear {d} times in one chain of instances, past the limit of {d} (`--schema-repeats`); a schema's proof is the same at every instance, so a schema that instantiates itself never finishes", .{ self.ctx.interner.stringBytes(name), count, limit }) catch return error.OutOfMemory;
        return .repeated;
    }
    return .{ .chain = link };
}

/// Demand (fetch) every sort token of `rs`'s parameter list in the schema's own namespace —
/// `T` in `x: T` and `T -> Prop`. `Prop` and already-resolved `.symbol` tokens need nothing.
/// Returns a blocker to suspend on, or null when all are done.
fn demandSchemaParamSorts(self: *Prove, rs: ResolvedSchema, model: InternPool.Index) Allocator.Error!?Engine.TaskIndex {
    var refs: std.ArrayList(RefScan.Ref) = .empty;
    for (rs.fact.params.?) |p| {
        for (p.argSorts()) |t| try appendSortRef(self.ctx.arena, &refs, t);
        // a PRED param has no result token to demand (its result is `Prop`, which is reserved).
        if (p.resultSort()) |rt| try appendSortRef(self.ctx.arena, &refs, rt);
    }
    if (refs.items.len == 0) return null;
    return Demand.resolveRefs(self.ctx, self.h, rs.file, rs.ns, model, self.self_key, refs.items);
}

fn appendSortRef(arena: Allocator, refs: *std.ArrayList(RefScan.Ref), tok: lexer.Token) Allocator.Error!void {
    if (tok.tag == .symbol) return;
    if (tok.qualifier == InternPool.Index.none and tok.name == InternPool.Index.prop_name) return;
    try refs.append(arena, .{
        .ns = if (tok.qualifier == InternPool.Index.none) null else tok.qualifier,
        .name = tokName(tok),
        .domain = .ident,
        .loc = tok.start,
    });
}

/// FREE VARIABLES of a schema instance's args — a caller-local `fix`/`unpack` variable riding
/// into the instance inside a lambda body or a compound value arg — whose SOURCE sort's image
/// under the transfer model is REFINED become EXTRA value params of the instance, named after
/// themselves and bound to themselves (in both spaces). `buildInstanceState` then wraps the
/// instance's proof in `assume guard(v)` exactly as for a refined schema value param, so a
/// discharge INSIDE the instance body (a nested accelerant whose own instance leads with
/// `guard(v) ->`) finds the guard it needs, and the call site discharges `guard(v)` from its
/// enclosing block (`withGuardPremises`): the guard travels with the variable. Before this, an
/// integer-induction proof transferred through a guarded model (std/group/power.b4m's powerAdd
/// onto Perm) failed at the induction body's inner `specialize` with "cannot discharge the
/// guard premise 'invertible(g)'". A variable that would shadow a schema param or a global of
/// the schema's namespace is left alone (the body may name that global).
///
/// A variable BOUND AT A REFINED SORT counts too, whatever the model does to its sort. Inside
/// a proof that is itself transferred through a guarded model, `fix g: Group` binds `g` at the
/// carrier `Fn` of the image `Perm`, with `invertible(g)` taught to its block; the carrier's
/// image under a nested citation's model is `Fn` again, unrefined, so the guard would be lost
/// at the second transfer. The binder's recorded refinement (`BinderInfo.refined`, as
/// `refinedImageOf` reads it for an accelerant) keeps it.
fn freeFvarParams(self: *Prove, w: *const Walk, rs: ResolvedSchema, model: InternPool.Index, base: []const StrId, out: *std.ArrayList(StrId), args: *Schema.SchemaArgs, args_source: *Schema.SchemaArgs) Error!void {
    var seen_source: std.ArrayList(term.Node.Fvar) = .empty;
    var seen_target: std.ArrayList(term.Node.Fvar) = .empty;
    for (base) |pname| {
        if (args_source.get(pname)) |arg| try self.collectArgFvars(arg, &seen_source);
        if (args.get(pname)) |arg| try self.collectArgFvars(arg, &seen_target);
    }
    for (seen_source.items) |fv| {
        var clash = false;
        for (base) |pname| {
            if (pname == fv.name) clash = true;
        }
        if (clash) continue;
        if (self.ctx.idents.lookup(self.ctx.io, .{ .namespace = rs.ns, .name = fv.name }) != null) continue;
        const recorded: InternPool.Index = if (w.findIdentByFvar(fv.name)) |ident| ident.info.refined else .none;
        const src_sort: InternPool.Index = if (recorded != InternPool.Index.none) recorded else @enumFromInt(@intFromEnum(fv.sort));
        const image = if (recorded != InternPool.Index.none) recorded else self.ctx.interner.applyModel(model, src_sort);
        if (!self.ctx.interner.isRefined(image)) continue;
        // the target-space twin: the same variable at the image's carrier (as the target args hold it).
        var tsort: SortId = @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(image)));
        for (seen_target.items) |tv| {
            if (tv.name == fv.name) tsort = tv.sort;
        }
        const sv = try self.pool.add(.{ .fvar = .{ .name = fv.name, .sort = fv.sort } });
        const tv = try self.pool.add(.{ .fvar = .{ .name = fv.name, .sort = tsort } });
        // the durable sort is the refined one when the binder recorded it, so the instance's
        // guard injection (`applyModel(model, sort)`) still finds the refinement
        try args_source.put(self.ctx.arena, fv.name, .{ .value = .{ .id = sv, .sort = @enumFromInt(@intFromEnum(src_sort)) } });
        try args.put(self.ctx.arena, fv.name, .{ .value = .{ .id = tv, .sort = tsort } });
        try out.append(self.ctx.arena, fv.name);
    }
}

/// The free variables of one schema arg: a compound value arg's, or a lambda body's minus the
/// lambda's own (kept-free) params. A BARE variable value arg contributes nothing — its param
/// already carries the guard.
fn collectArgFvars(self: *Prove, arg: Schema.SchemaArg, out: *std.ArrayList(term.Node.Fvar)) Error!void {
    switch (arg) {
        .value => |v| {
            if (self.pool.get(v.id) == .fvar) return;
            try self.collectFreeFvars(v.id, out);
        },
        .lambda => |l| {
            var all: std.ArrayList(term.Node.Fvar) = .empty;
            try self.collectFreeFvars(l.body, &all);
            outer: for (all.items) |fv| {
                for (l.params) |p| {
                    if (p == fv.name) continue :outer;
                }
                for (out.items) |e| {
                    if (e.name == fv.name) continue :outer;
                }
                try out.append(self.ctx.arena, fv);
            }
        },
    }
}

/// The `instantiate` justification (in `process`, after the read pass demanded + proved the
/// instance fact): look it up, copyIn its formula, and emit `schema_instance` with the
/// caller's premise step-refs. The kernel peels the instance's `->` antecedents against the
/// premises and requires the final consequent == the citing claim.
fn lowerInstantiate(self: *Prove, w: *const Walk, e: *Elab, kb: kernel.BlockId, goal: TermId, c: ast.Step.Claim) Error!kernel.Justification {
    if (c.schema == null) return self.fail(c.rule.start, "instantiate requires a schema name", .{});
    const outcome = try self.demandInstance(e, null, c, null);
    const fact = switch (outcome) {
        .proven => |ix| blk: {
            self.inheritHoles(ix);
            self.inheritAxioms(ix);
            break :blk ix;
        },
        .failed => return error.Recover,
        .blocked => return self.fail(c.rule.start, "internal: instantiate not resolved before process (read-pass bug)", .{}),
    };
    const formula_off = self.ctx.interner.keyOf(fact).fact.formula;
    const instance = try self.pool.copyIn(self.ctx.interner, formula_off);
    const premises = try self.ta().alloc(kernel.SRef, c.refs.len);
    for (c.refs, premises) |r, *out| out.* = try self.resolveStepRef(w, r);
    // under a model transfer the instance may lead with injected guard premises (see
    // `withGuardPremises`) — discharge them here like the accelerant site does.
    return self.withGuardPremises(kb, c.rule.start, instance, goal, premises);
}

// -- model transfer --------------------------------------------------------------------

/// Demand the TRANSFERRED FACT for `[by model(M) src.thm]`: resolve M's `.model` Index
/// (read pass racked its ModelTask), split `src.thm` into (source file, name), and demand
/// that fact in namespace `(M, src_file)` — a ProveTask carrying `model = M` re-proves the
/// source theorem's proof with every global overlay-remapped. Returns the transferred fact
/// Index, or a blocker to suspend on. Called from the READ PASS (and re-checked in process).
fn demandTransfer(self: *Prove, w: *const Walk, c: ast.Step.Claim) Allocator.Error!InstanceOutcome {
    if (c.schema == null) {
        self.ctx.sink.add(self.diagFile(), c.rule.start, "model citation requires a model name: `[using model(M) src.thm]`", .{}) catch return error.OutOfMemory;
        return .failed;
    }
    if (c.refs.len != 1) {
        self.ctx.sink.add(self.diagFile(), c.rule.start, "`[using model(M) …]` cites exactly one transferred theorem", .{}) catch return error.OutOfMemory;
        return .failed;
    }
    // resolve M (a `.model` Index). A BARE name resolves in the citing file's namespace; a
    // QUALIFIED one (`I.M`) resolves the qualifier to an import and then M in THAT file's
    // namespace — the same two-step every qualified reference takes. A model interprets an
    // abstract theory with concrete symbols, and that interpretation is as reusable as any
    // theorem it proves, so a consumer may name its importer's model rather than re-declaring
    // the same mapping.
    const mtok = c.schema.?;
    var model_ns = self.ns;
    if (mtok.qualifier != InternPool.Index.none) {
        const qst = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = mtok.qualifier }) orelse
            return .{ .blocked = try self.h.rackIndexed(try FetchTask.new(self.ctx.arena, .{ .file = self.file, .name = mtok.qualifier, .loc = mtok.start, .loc_file = self.file })) };
        switch (qst) {
            .in_flight => |owner| return .{ .blocked = owner },
            .done => |d| switch (self.ctx.interner.keyOf(d.index)) {
                .import => |imp| model_ns = imp.namespace,
                else => {
                    self.ctx.sink.add(self.diagFile(), mtok.start, "'{s}' does not name an import, so '{s}' cannot be a model in it", .{ self.ctx.interner.stringBytes(mtok.qualifier), self.text(mtok) }) catch return error.OutOfMemory;
                    return .failed;
                },
            },
        }
    }
    const mstate = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = model_ns, .name = tokName(mtok) }) orelse {
        // not yet resolved in the owning file: demand it there (a cross-file model needs its
        // declaring file walked), then re-enter.
        if (model_ns != self.ns) {
            const owner_file = self.ctx.interner.keyOf(model_ns).namespace.file;
            return .{ .blocked = try self.h.rackIndexed(try FetchTask.new(self.ctx.arena, .{ .file = owner_file, .name = tokName(mtok), .loc = mtok.start, .loc_file = self.file })) };
        }
        self.ctx.sink.add(self.diagFile(), mtok.start, "unknown model '{s}'", .{self.text(mtok)}) catch return error.OutOfMemory;
        return .failed;
    };
    const model_ix = switch (mstate) {
        .done => |d| d.index,
        .in_flight => |owner| return .{ .blocked = owner },
    };
    if (self.ctx.interner.keyOf(model_ix) != .model) {
        self.ctx.sink.add(self.diagFile(), mtok.start, "'{s}' is not a model", .{self.text(mtok)}) catch return error.OutOfMemory;
        return .failed;
    }
    // the source theorem: QUALIFIED `src.thm` names the source file via its import; an
    // UNQUALIFIED `thm` is a SAME-FILE source theorem (the source theory + model + citation
    // all live in one file — the natural shape for e.g. a subgroup on its group's sort), so
    // the source file IS the citing file. The transferred fact's identity ns is (M, src_file),
    // DISTINCT from the citing proof's own (universe, self.file) fact, so no collision.
    const rtok = c.refs[0];
    // `definition(N) src.f` cites the clause axiom the source's definition block published
    // under a mangled name — re-derived here, so from this point the transfer machinery sees
    // an ordinary fact name and needs no further special case.
    const base = if (c.definition_arm) |arm|
        self.ctx.interner.definitionClauseName(self.ta(), self.ctx.interner.stringBytes(tokName(rtok)), arm) catch return error.OutOfMemory
    else
        tokName(rtok);
    const src_file = if (rtok.qualifier == InternPool.Index.none) self.file else blk: {
        const qtext = self.ctx.interner.stringBytes(rtok.qualifier);
        // the qualifier is an IMPORT of the citing file; like every other qualified
        // reference (resolveRefs), an unfetched one is DEMANDED — racked and suspended on —
        // never diagnosed as unknown. (Before: a passive lookup, so a source theory none of
        // whose OWN symbols the file had touched — an alias-only re-export like
        // std/group/listing.b4m — read as "unknown namespace".)
        const imp_state = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = rtok.qualifier }) orelse {
            return .{ .blocked = try self.h.rackIndexed(try FetchTask.new(self.ctx.arena, .{ .file = self.file, .name = rtok.qualifier, .loc = rtok.start, .loc_file = self.file })) };
        };
        break :blk switch (imp_state) {
            .done => |d| switch (self.ctx.interner.keyOf(d.index)) {
                .import => |imp| self.ctx.interner.keyOf(imp.namespace).namespace.file,
                else => {
                    self.ctx.sink.add(self.diagFile(), rtok.start, "'{s}' is not a namespace", .{qtext}) catch return error.OutOfMemory;
                    return .failed;
                },
            },
            .in_flight => |owner| return .{ .blocked = owner },
        };
    };
    // COMPOSE with the AMBIENT model, if any. When this proof is itself a model transfer
    // (`self.model != universe` — e.g. proving `ring.thm` under IntegerRing), a nested
    // `[using model(M) src.thm]` step must transfer `src.thm` down BOTH models: `model_ix`
    // (source → THIS proof's target space) then the ambient `self.model` (that space → the
    // outer target). `composeModel` bakes the second hop into a fresh interned model whose
    // parent is the ambient one, so unmapped sources fall through. When self.model IS the
    // universe (the common case — a standalone proof, or a top-level transfer), the effective
    // model is `model_ix` unchanged (behavior-neutral).
    const effective_model = try self.underAmbient(model_ix);
    // demand the transferred fact in namespace (effective_model, src_file). A distinct ambient
    // model composes to a distinct model → a distinct namespace → a distinct fact (each is its
    // own relativization); the in_flight/proven dedup below keys on that namespace, so it holds.
    const cited_model = switch (try self.substituted(c, effective_model, .{ .file = src_file, .name = base })) {
        .model => |m| m,
        .blocked => |t| return .{ .blocked = t },
        .failed => return .failed,
    };
    const tns = self.ctx.interner.namespace(cited_model, src_file) catch return error.OutOfMemory;
    try self.citeUnderSubstitution(.{ .namespace = tns, .name = base });
    // the `--axioms` report's transfer line: the model as WRITTEN at the cite, for a proof in
    // the universe (a proof already under a model is itself a transfer, never a reported root).
    // Both passes reach here, so dedupe.
    if (self.model == .universe or self.model == InternPool.Index.none) {
        const t: Context.Transfer = .{ .model = model_ix, .source_file = src_file };
        for (self.transfers_used.items) |u| {
            if (u.model == t.model and u.source_file == t.source_file) break;
        } else try self.transfers_used.append(self.ctx.arena, t);
    }
    if (self.ctx.facts.lookup(self.ctx.io, .{ .namespace = tns, .name = base })) |st| switch (st) {
        .proven => |ix| {
            // a SCHEMA source has no transferred proof of its own: it is the model's obligation
            // `src.sch <- local`, and what the citer gets is the DISCHARGING schema.
            if (self.ctx.interner.keyOf(ix) == .schema) {
                // the obligation was recorded against the schema's UNIVERSE locator (what
                // ModelTask resolved), not this transfer namespace's.
                //
                // RACK OR BLOCK — never fall back. A schema is not racked as a root, so whether
                // its universe copy is present HERE depends on whether some other task has
                // already demanded it. This once fell back to the transfer-namespace copy when
                // the universe one was absent, and `modelImage` then walked a key with no entry
                // and returned a partial image — so `mapped == universe_ix` came out differently
                // from one run to the next, and the transfer branched with it. Measured: five
                // `check std --library -j1` sweeps proved `addLeftSwap` in 59, 97, 105, 59, 59
                // model namespaces. The read pass is where waiting is legitimate, so wait.
                const uns = self.ctx.interner.namespace(.universe, src_file) catch return error.OutOfMemory;
                const universe_ix = if (self.ctx.facts.lookup(self.ctx.io, .{ .namespace = uns, .name = base })) |ust| switch (ust) {
                    .proven => |u| u,
                    .in_flight => |owner| {
                        if (owner == self.h.self_index) {
                            self.ctx.sink.add(self.diagFile(), rtok.start, "model transfer of '{s}' depends on itself", .{self.text(rtok)}) catch return error.OutOfMemory;
                            return .failed;
                        }
                        return .{ .blocked = owner };
                    },
                    // `pending` is an undemanded lemma, which a schema never is; treat exactly
                    // as absent — demand it.
                    .pending => return .{ .blocked = try self.h.rackIndexed(try ProveTask.new(self.ctx.arena, .{ .file = src_file, .name = base, .loc = rtok.start, .loc_file = self.file, .parent = self.self_key })) },
                } else return .{ .blocked = try self.h.rackIndexed(try ProveTask.new(self.ctx.arena, .{ .file = src_file, .name = base, .loc = rtok.start, .loc_file = self.file, .parent = self.self_key })) };
                const mapped = self.ctx.facts.modelImage(self.ctx.io, cited_model, .{ .namespace = uns, .name = base }, universe_ix);
                if (mapped == universe_ix) {
                    // NO DISCHARGE. With EXPLICIT args that is not an error: instantiate the
                    // SOURCE schema directly, under the model's interpretation. The args are
                    // read in the CITER's space while the schema's parameter sorts remap
                    // through the model (`bindSchemaArgs` with source_space=false already does
                    // exactly that), so a container lemma over `Item` instantiates at a `Grp`
                    // map. Nothing is substituted FOR the source, so no discharge is wanted —
                    // the instance is the source's own proof re-checked under the model, which
                    // is what an ordinary transfer does for a plain theorem.
                    //
                    // Without args there is nothing to instantiate at, so a discharge (or an
                    // enclosing schema body, handled in demandSchemaTransfer) is the only
                    // meaning available — keep the diagnostic.
                    if (c.args.len != 0) return try self.demandSchemaTransferUnder(w, c, universe_ix, cited_model);
                    self.ctx.sink.add(self.diagFile(), rtok.start, "'{s}' is a schema obligation the model does not discharge (`{s} <- <local schema>`)", .{ self.text(rtok), self.text(rtok) }) catch return error.OutOfMemory;
                    return .failed;
                }
                return .{ .proven = mapped };
            }
            return .{ .proven = ix };
        },
        .in_flight => |owner| {
            if (owner == self.h.self_index) {
                self.ctx.sink.add(self.diagFile(), rtok.start, "model transfer of '{s}' depends on itself", .{self.text(rtok)}) catch return error.OutOfMemory;
                return .failed;
            }
            return .{ .blocked = owner };
        },
        // `pending` is an undemanded LEMMA; a lemma is never a schema, a model
        // target, or an alias origin, so this is unreachable in practice —
        // treated as not-yet-available rather than asserted away.
        .pending => {},
    };
    const blocker = try self.h.rackIndexed(try ProveTask.new(self.ctx.arena, .{
        .file = src_file,
        .name = base,
        .loc = rtok.start,
        .loc_file = self.file,
        .model = cited_model,
        .parent = self.self_key, // proof tree: the TRANSFER's parent is the citing proof
    }));
    return .{ .blocked = blocker };
}

/// `cited` composed with the model this proof itself runs under, if it is a transfer.
fn underAmbient(self: *Prove, cited: InternPool.Index) Allocator.Error!InternPool.Index {
    if (self.model == InternPool.Index.universe) return cited;
    const composed = try self.ctx.composeModel(self.model, cited);
    try self.ctx.copyModelMacroTargets(composed, self.model, cited); // macro targets ride along
    return composed;
}

/// The model a trusted `model`/`theory` citation's statement is read under, the one strict proves
/// the cited fact under. Null when the model does not resolve (`process` diagnoses it).
fn trustedCiteModel(self: *Prove, c: ast.Step.Claim) Allocator.Error!?InternPool.Index {
    if (self.trustWord(c) != .model) return self.model;
    return try self.underAmbient((try self.citedModel(c)) orelse return null);
}

/// The `.model` a `[using model(M) …]` step names, once resolved.
fn citedModel(self: *Prove, c: ast.Step.Claim) Allocator.Error!?InternPool.Index {
    const tok = c.schema orelse return null;
    var ns = self.ns;
    if (tok.qualifier != InternPool.Index.none) {
        const owner = (self.qualifierFile(tok) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return null,
        }) orelse return null;
        ns = try self.ctx.interner.namespace(.universe, owner);
    }
    const state = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = ns, .name = tokName(tok) }) orelse return null;
    if (state != .done or self.ctx.interner.keyOf(state.done.index) != .model) return null;
    return state.done.index;
}

const Substituted = union(enum) { model: InternPool.Index, blocked: Engine.TaskIndex, failed };

/// The model a transfer runs under once its substitutions are applied: `model` itself when there
/// is none, else `model` carrying the substitutions, an interpretation with an identity of its own.
/// Every lemma the transfer re-proves runs under the same model, so it inherits them.
fn substituted(self: *Prove, c: ast.Step.Claim, model: InternPool.Index, cited: ?Cited) Allocator.Error!Substituted {
    if (c.substitutions.len == 0) return .{ .model = model };
    const ctx = self.ctx;
    const entries = try ctx.arena.alloc(InternPool.Key.Substitution, c.substitutions.len);
    for (c.substitutions, entries, 0..) |s, *entry, i| {
        const source = switch (try self.substitutionSide(s.source)) {
            .blocked => |t| return .{ .blocked = t },
            .failed => return .failed,
            .theory => |file| file,
            .model => {
                ctx.sink.add(self.diagFile(), s.source.start, "'{s}' is a model; the left of `<-` names the theory whose steps are redirected", .{self.text(s.source)}) catch return error.OutOfMemory;
                return .failed;
            },
        };
        // a model on the right supplies the SOURCE theory's own laws, read through it
        var laws_file = source;
        var laws_model = self.model;
        switch (try self.substitutionSide(s.target)) {
            .blocked => |t| return .{ .blocked = t },
            .failed => return .failed,
            .theory => |file| laws_file = file,
            .model => |m| laws_model = if (self.model == .universe) m else blk: {
                const composed = try ctx.composeModel(self.model, m);
                try ctx.copyModelMacroTargets(composed, self.model, m);
                break :blk composed;
            },
        }
        const source_ns = try ctx.interner.namespace(.universe, source);
        const laws_ns = try ctx.interner.namespace(.universe, laws_file);
        if (try carrier.demandTheory(ctx, self.h, source, model, self.self_key, s.source.start, self.step_file)) |t| return .{ .blocked = t };
        if (try carrier.demandTheory(ctx, self.h, laws_file, laws_model, self.self_key, s.target.start, self.step_file)) |t| return .{ .blocked = t };
        const from = carrier.ofTheory(ctx, source_ns, .universe) orelse return self.noCarrier(s.source);
        const sent = carrier.ofTheory(ctx, source_ns, model) orelse return self.noCarrier(s.source);
        const supplied = carrier.ofTheory(ctx, laws_ns, laws_model) orelse return self.noCarrier(s.target);
        if (rootSort(ctx.interner, sent) != rootSort(ctx.interner, supplied)) {
            ctx.sink.add(self.diagFile(), s.target.start, "the model sends '{s}' to '{s}', but '{s}' is about '{s}'", .{ self.sortName(from), self.sortName(sent), self.text(s.target), self.sortName(supplied) }) catch return error.OutOfMemory;
            return .failed;
        }
        entry.* = .{
            .tactic = s.tactic.name,
            .sort = @enumFromInt(@intFromEnum(rootSort(ctx.interner, from))),
            .file = laws_file,
            .model = laws_model,
        };
        for (entries[0..i]) |have| if (have.tactic == entry.tactic and have.sort == entry.sort) {
            ctx.sink.add(self.diagFile(), s.source.start, "`{s}` steps about '{s}' are already substituted in this citation", .{ self.text(s.tactic), self.sortName(from) }) catch return error.OutOfMemory;
            return .failed;
        };
    }
    const under = try ctx.interner.withSubstitutions(model, entries);
    const cited_key: ?FactKV.Key = if (cited) |t| .{ .namespace = try ctx.interner.namespace(under, t.file), .name = t.name } else null;
    for (c.substitutions, 0..) |s, i| try ctx.writeSubstitution(.{
        .id = .{ .model = under, .position = @intCast(i) },
        .cited = cited_key,
        .file = self.diagFile(),
        .loc = s.tactic.start,
        .tactic = self.text(s.tactic),
        .source = self.text(s.source),
    });
    return .{ .model = under };
}

fn noCarrier(self: *Prove, tok: lexer.Token) Allocator.Error!Substituted {
    self.ctx.sink.add(self.diagFile(), tok.start, "'{s}' declares no `add`, `succ` or `lessThan`, so `substitute` cannot tell which sort it is about", .{self.text(tok)}) catch return error.OutOfMemory;
    return .failed;
}

/// The theorem a model citation names, before the substitutions fix its namespace.
const Cited = struct { file: InternPool.Index, name: InternPool.StrId };

/// A transfer under substitutions records what its proof cites, so a citation's unused entry is
/// judged by its own theorem's proof (`Context.reportUnusedSubstitutions`).
fn citeUnderSubstitution(self: *Prove, to: FactKV.Key) Allocator.Error!void {
    if (!self.underModel() or !self.ctx.interner.hasSubstitutions(self.model)) return;
    if (self.self_key) |from| try self.ctx.citeUnderSubstitution(from, to);
}

const SubstitutionSide = union(enum) { theory: InternPool.Index, model: InternPool.Index, blocked: Engine.TaskIndex, failed };

/// What one side of `A <- B` names: a theory (its file) or a model, demanded if unfetched.
fn substitutionSide(self: *Prove, tok: lexer.Token) Allocator.Error!SubstitutionSide {
    const ctx = self.ctx;
    var ns = self.ns;
    var file = self.file;
    if (tok.qualifier != InternPool.Index.none) {
        const imported = self.importFile(.{ .tag = .identifier, .start = tok.start, .end = tok.end, .name = tok.qualifier }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
        if (imported == null) {
            const ref: RefScan.Ref = .{ .ns = null, .name = tok.qualifier, .domain = .ident, .loc = tok.start, .loc_file = self.step_file };
            if (try Demand.resolveRefs(ctx, self.h, self.file, self.ns, .universe, self.self_key, &.{ref})) |t| return .{ .blocked = t };
            ctx.sink.add(self.diagFile(), tok.start, "unknown namespace '{s}'", .{ctx.interner.stringBytes(tok.qualifier)}) catch return error.OutOfMemory;
            return .failed;
        }
        file = imported.?;
        ns = try ctx.interner.namespace(.universe, file);
        switch (try ctx.demandParse(self.h, file)) {
            .parsing => |t| return .{ .blocked = t },
            .parsed, .unparsed => {},
        }
    }
    const decl = if (ctx.fileOf(file)) |fid| ctx.declOf(fid, tokName(tok)) else null;
    if (decl == null) {
        ctx.sink.add(self.diagFile(), tok.start, "'{s}' names no theory or model of this file; import the theory with `theory {s} <<< \"…\"`", .{ self.text(tok), self.text(tok) }) catch return error.OutOfMemory;
        return .failed;
    }
    const is_model = decl.?.* == .model;
    const ref: RefScan.Ref = .{ .ns = null, .name = tokName(tok), .domain = if (is_model) .model else .ident, .loc = tok.start, .loc_file = self.step_file };
    if (try Demand.resolveRefs(ctx, self.h, file, ns, .universe, self.self_key, &.{ref})) |t| return .{ .blocked = t };
    const state = ctx.idents.lookup(ctx.io, .{ .namespace = ns, .name = tokName(tok) });
    if (state) |st| switch (st) {
        .in_flight => |owner| return .{ .blocked = owner },
        .done => |d| switch (ctx.interner.keyOf(d.index)) {
            .import => |m| return .{ .theory = ctx.interner.keyOf(m.namespace).namespace.file },
            .model => return .{ .model = d.index },
            else => {},
        },
    };
    ctx.sink.add(self.diagFile(), tok.start, "'{s}' is neither a theory nor a model", .{self.text(tok)}) catch return error.OutOfMemory;
    return .failed;
}

/// Does `[using model(M) src.thm]` cite a SCHEMA source? Such a citation is the discharging
/// schema's instantiation (see `demandSchemaTransfer`), and `instantiation` is never trustable
/// (#93) — so it stays strict even under `--fast model`. Answered off the source declaration;
/// `.blocked` while the import or its parse is pending (the read pass suspends).
fn transfersSchema(self: *Prove, c: ast.Step.Claim) Allocator.Error!union(enum) { yes, no, blocked: Engine.TaskIndex } {
    if (c.refs.len != 1) return .no;
    if (c.definition_arm != null) return .no; // a definition clause is a ground fact
    const rtok = c.refs[0];
    var src_file = self.file;
    if (rtok.qualifier != InternPool.Index.none) {
        const st = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = rtok.qualifier }) orelse
            return .{ .blocked = try self.h.rackIndexed(try FetchTask.new(self.ctx.arena, .{ .file = self.file, .name = rtok.qualifier, .loc = rtok.start, .loc_file = self.file })) };
        switch (st) {
            .in_flight => |owner| return if (owner != self.h.self_index) .{ .blocked = owner } else .no,
            .done => |d| switch (self.ctx.interner.keyOf(d.index)) {
                .import => |imp| src_file = self.ctx.interner.keyOf(imp.namespace).namespace.file,
                else => return .no,
            },
        }
    }
    switch (try self.ctx.demandParse(self.h, src_file)) {
        .parsed => {},
        .parsing => |t| return .{ .blocked = t },
        .unparsed => return .no,
    }
    // a re-export (`fact t = ns.t`) has no parameters of its own: ask its ORIGIN
    var name = tokName(rtok);
    switch (try Demand.factOrigin(self.ctx, self.h, .universe, &src_file, &name)) {
        .ready, .discharged => {},
        .suspended => return .{ .blocked = self.h.blocked_on.? },
    }
    const fid = self.ctx.fileOf(src_file) orelse return .no;
    const decl = self.ctx.declOf(fid, name) orelse return .no;
    const fact = ast.factOf(decl) orelse return .no;
    return if (fact.params != null) .yes else .no;
}

/// The `[by model(M) src.thm]` justification (in process, after the read pass proved the
/// transferred fact): copyIn its formula and cite it as a proven theorem. (The transferred
/// fact's formula is already in TARGET terms — proved under M's overlay.)
fn lowerModel(self: *Prove, w: *const Walk, kb: kernel.BlockId, goal: TermId, c: ast.Step.Claim) Error!kernel.Justification {
    const outcome = try self.demandTransfer(w, c);
    const fact = switch (outcome) {
        .proven => |ix| blk: {
            self.inheritHoles(ix);
            self.inheritAxioms(ix);
            break :blk ix;
        },
        .failed => return error.Recover,
        .blocked => return self.fail(c.rule.start, "internal: model transfer not resolved before process (read-pass bug)", .{}),
    };
    // a transferred SCHEMA: the step is the discharging schema's instance at this proof's
    // arguments (demanded in the read pass) — a schema_instance, like `instantiation`.
    if (self.ctx.interner.keyOf(fact) == .schema) {
        const inst = switch (try self.demandSchemaTransfer(w, c, fact)) {
            .proven => |ix| blk: {
                self.inheritHoles(ix);
                self.inheritAxioms(ix);
                break :blk ix;
            },
            .failed => return error.Recover,
            .blocked => return self.fail(c.rule.start, "internal: transferred schema instance not resolved before process (read-pass bug)", .{}),
        };
        const instance = try self.pool.copyIn(self.ctx.interner, self.ctx.interner.keyOf(inst).fact.formula);
        return self.withGuardPremises(kb, c.rule.start, instance, goal, try self.ta().alloc(kernel.SRef, 0));
    }
    // EXPLICIT args on a schema the model leaves alone: `fact` is the source schema's instance
    // under the model, whose statement leads with the guards of the variables its args capture
    // (`demandSchemaTransferUnder`); this step discharges them as `instantiation` does.
    if (c.args.len != 0) {
        const instance = try self.pool.copyIn(self.ctx.interner, self.ctx.interner.keyOf(fact).fact.formula);
        return self.withGuardPremises(kb, c.rule.start, instance, goal, try self.ta().alloc(kernel.SRef, 0));
    }
    const loc = c.refs[0].start;
    return .{ .cite_ref = .{ .stmt = fact, .loc = loc } };
}

/// The instance a transferred SCHEMA citation stands for. `[using model(M) src.sch]` where
/// `src.sch` is a parameterized axiom discharged by a local schema (`src.sch <- local`) has no
/// ground fact to cite: the citing proof must itself be a schema instance whose parameters
/// stand in for the source schema's, and the step IS the discharging schema instantiated at
/// those same arguments — positionally, since ModelTask required a schema with a matching
/// parameter list. Demands that instance exactly like `demandInstance` (read pass racks +
/// suspends; process finds it proven).
fn demandSchemaTransfer(self: *Prove, w: *const Walk, c: ast.Step.Claim, schema_ix: InternPool.Index) Allocator.Error!InstanceOutcome {
    return self.demandSchemaTransferUnder(w, c, schema_ix, null);
}

/// As `demandSchemaTransfer`, with `cite_model` the model named at the cite when the schema is
/// the SOURCE (no discharge) rather than a discharge — its parameter sorts then remap through
/// that model instead of the proof's ambient one.
fn demandSchemaTransferUnder(self: *Prove, w: *const Walk, c: ast.Step.Claim, schema_ix: InternPool.Index, cite_model: ?InternPool.Index) Allocator.Error!InstanceOutcome {
    const rtok = c.refs[0];
    const sk = self.ctx.interner.keyOf(schema_ix).schema;
    // A schema cite comes in TWO shapes, and the arguments say which:
    //
    //   `[using model(M) src.sch(myPred)]` — EXPLICIT args. The cite names what to instantiate
    //      the discharging schema at, so it works anywhere a step does (the common case: a
    //      consumer wanting a generic source lemma at a predicate of its own).
    //   `[using model(M) src.sch]`         — NO args. Only meaningful inside a SCHEMA BODY,
    //      where the citing schema's own parameters stand in for the source's; `self.schema_args`
    //      carries them. Outside one there is nothing to instantiate at, which is an authoring
    //      error, so it is diagnosed rather than silently doing nothing.
    const explicit_args = c.args.len != 0;
    const args_in = if (explicit_args) null else self.schema_args orelse {
        self.ctx.sink.add(self.diagFile(), rtok.start, "'{s}' transfers as a SCHEMA, so it must be instantiated: either name the arguments at the cite (`[using model(M) {s}(<arg>…)]`) or cite it from inside a schema body whose own parameters stand in for its", .{ self.text(rtok), self.text(rtok) }) catch return error.OutOfMemory;
        return .failed;
    };
    const citing_params = self.schema_params;
    // the discharging schema's own parameter names, off its declaration.
    const tfid = self.ctx.fileOf(sk.file) orelse {
        self.ctx.sink.add(self.diagFile(), rtok.start, "internal: the discharging schema's file is undiscovered", .{}) catch return error.OutOfMemory;
        return .failed;
    };
    const decl = self.ctx.declOf(tfid, sk.name) orelse {
        self.ctx.sink.add(self.diagFile(), rtok.start, "reference not found: '{s}'", .{self.ctx.interner.stringBytes(sk.name)}) catch return error.OutOfMemory;
        return .failed;
    };
    const params = (if (ast.factOf(decl)) |f| f.params else null) orelse {
        self.ctx.sink.add(self.diagFile(), rtok.start, "'{s}' discharges the schema '{s}' but is not a schema", .{ self.ctx.interner.stringBytes(sk.name), self.text(rtok) }) catch return error.OutOfMemory;
        return .failed;
    };
    if (!explicit_args and params.len != citing_params.len) {
        self.ctx.sink.add(self.diagFile(), rtok.start, "'{s}' (discharging '{s}') takes {d} parameter(s); this schema takes {d}", .{ self.ctx.interner.stringBytes(sk.name), self.text(rtok), params.len, citing_params.len }) catch return error.OutOfMemory;
        return .failed;
    }
    var pnames_list: std.ArrayList(StrId) = .empty;
    for (params) |p| try pnames_list.append(self.ctx.arena, tokName(p.name));
    const base_pnames = try self.ctx.arena.dupe(StrId, pnames_list.items);
    const pnames = base_pnames;
    const explicit_rs = ResolvedSchema{
        .index = schema_ix,
        .file = sk.file,
        .ns = self.ctx.interner.namespace(.universe, sk.file) catch return error.OutOfMemory,
        .name = sk.name,
        .fact = ast.factOf(decl).?,
        .source = self.ctx.files.get(@intFromEnum(tfid)).source,
    };
    // EXPLICIT args: bind them against the DISCHARGING schema directly, exactly as
    // `instantiation` does — so `model(M) src.sch(pred)` and `instantiation local(pred)` take
    // the same path from here, and the arity/sort diagnostics are the shared ones.
    // AMBIENT args: re-key the citing schema's arguments by the discharging schema's param names.
    const args, const args_source = if (explicit_args) blk: {
        const rs = explicit_rs;
        // the CITING PROOF's walk, so a predicate argument may mention the proof's own
        // `fix`/`unpack` binders. A fresh empty walk here made every such argument die as
        // `unknown identifier`, since Elab resolves locals through the walk before globals.
        // the schema's PARAM SORT tokens are ITS file's names, and nothing has fetched them
        // (see `demandInstance`).
        if (try self.demandSchemaParamSorts(rs, cite_model orelse self.model)) |blocker| return .{ .blocked = blocker };
        var e = self.elab(w);
        const bound = self.bindSchemaArgsUnder(&e, rs, c, false, cite_model) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed, // diagnosed by bindSchemaArgs
        };
        // SOURCE-SPACE TWIN. The instance runs passes in BOTH spaces: the statement in target
        // terms, a source-space pass over the body. The source pass elaborates the schema's own
        // binders UN-remapped (`Elem`, not `Thing`), so the args it substitutes must record
        // SOURCE sorts too — otherwise a generator param's `arg_sorts` say `Thing` while the
        // body's binder says `Elem`, and `applyGeneratorParam` rejects the application inside
        // the SOURCE file ("expected sort 'Thing', got 'Elem'").
        //
        // Re-bind with `source_space = true`, which resolves the schema's param sorts without
        // the model. NOTE this is NOT gated on `sourceSpaceAccelerants()` (= "is the CITING
        // PROOF under a model"): here the model is named at the CITE, so that question is the
        // wrong one and answers false.
        const src_bound: *Schema.SchemaArgs = if (cite_model != null) blk2: {
            // The author wrote the lambda ONCE, in target terms — there is no source-space AST
            // twin to re-read (`source_ast` is populated only for a proof that is itself a
            // transfer). So reuse the BOUND body and restate only the recorded SORTS on the
            // source side: the body term is identical either way (its binders are fresh fvars,
            // and the arg carries no captures to re-resolve), while `arg_sorts`/`result_sort`
            // are what the source-space pass compares against the schema's un-remapped binders.
            // a schema-scoped Elab with NO model: resolves the schema's own param sorts at
            // their source values (`Elem`, not `Thing`).
            var src_walk = Walk.init(self.ta(), self.ctx.interner, rs.source, self.ctx.sink);
            var src_se = Elab.init(self.ta(), self.ctx.io, self.ctx, self.ctx.interner, &self.ctx.idents, self.pool, self.ctx.sink, rs.source, &src_walk, rs.ns, &self.fresh_counter);
            src_se.model = .universe;
            const twin = try self.ctx.arena.create(Schema.SchemaArgs);
            twin.* = .empty;
            for (params, pnames) |p2, pname| {
                const a = bound.get(pname) orelse continue;
                switch (a) {
                    .value => try twin.put(self.ctx.arena, pname, a),
                    .lambda => |l| {
                        const src_args = try self.ctx.arena.alloc(SortId, p2.argSorts().len);
                        for (p2.argSorts(), src_args) |st, *out| {
                            const rsrt = src_se.resolveSortTok(st) catch return .failed;
                            out.* = if (rsrt == Elab.prop_sort) rsrt else @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(rsrt)))));
                        }
                        const rrr = if (p2.resultSort()) |rt| (src_se.resolveSortTok(rt) catch return .failed) else Elab.prop_sort;
                        // `=> Prop` has no sort and so no carrier (see bindSchemaArgsUnder).
                        const rrr_carrier: SortId = if (rrr == Elab.prop_sort) rrr else @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(@enumFromInt(@intFromEnum(rrr)))));
                        try twin.put(self.ctx.arena, pname, .{ .lambda = .{
                            .body = l.body,
                            .params = l.params,
                            .arg_sorts = src_args,
                            .result_sort = rrr_carrier,
                        } });
                    },
                }
            }
            break :blk2 twin;
        } else bound;
        break :blk .{ bound, src_bound };
    } else blk: {
        const rekeyed = try self.rekeyArgs(citing_params, pnames, args_in.?, rtok) orelse return .failed;
        const src_in = self.schema_args_source orelse args_in.?;
        const src: *Schema.SchemaArgs = if (src_in == args_in.?) rekeyed else (try self.rekeyArgs(citing_params, pnames, src_in, rtok) orelse return .failed);
        break :blk .{ rekeyed, src };
    };

    // CAPTURED VARIABLES. An explicit arg may mention the citing proof's own `fix`/`unpack`
    // variables (`fun a: Group => op(g, a)`); under a guarded model the instance must assume
    // their guards, as `demandInstance` arranges for an `instantiation` (`freeFvarParams`).
    const inst_model = cite_model orelse self.model;
    if (explicit_args and inst_model != InternPool.Index.none and inst_model != .universe) {
        self.freeFvarParams(w, explicit_rs, inst_model, base_pnames, &pnames_list, args, args_source) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
    }
    const all_pnames = pnames_list.items;
    const hash = Schema.instanceHash(self.ctx.interner, self.pool, sk.name, all_pnames, args);
    const inst_name_bytes = std.fmt.allocPrint(self.ctx.arena, "{s}{{{x}}}", .{ self.ctx.interner.stringBytes(sk.name), hash }) catch return error.OutOfMemory;
    const inst_name = self.ctx.interner.internString(inst_name_bytes) catch return error.OutOfMemory;
    // The instance is proved under `cite_model orelse self.model` (see the rack below), so its
    // IDENTITY namespace must be the same — publishing in one namespace while proving in
    // another makes the fact unfindable and re-racks it forever.
    const inst_ns = self.ctx.interner.namespace(cite_model orelse self.model, sk.file) catch return error.OutOfMemory;
    const key = FactKV.Key{ .namespace = inst_ns, .name = inst_name };
    try self.ctx.recordSchemaInstantiated(.{ .file = sk.file, .name = sk.name });
    if (self.ctx.facts.lookup(self.ctx.io, key)) |state| switch (state) {
        .proven => |ix| return .{ .proven = ix },
        .in_flight => |owner| {
            if (self.ownsUpChain(owner)) {
                self.ctx.sink.add(self.diagFile(), rtok.start, "cyclic schema instantiation of '{s}'", .{self.ctx.interner.stringBytes(sk.name)}) catch return error.OutOfMemory;
                return .failed;
            }
            return .{ .blocked = owner };
        },
        // `pending` is an undemanded LEMMA; a lemma is never a schema, a model
        // target, or an alias origin, so this is unreachable in practice —
        // treated as not-yet-available rather than asserted away.
        .pending => {},
    };
    const chain = switch (try self.childChain(sk.file, sk.name, rtok.start)) {
        .chain => |l| l,
        .repeated => return .failed,
    };
    const durable = try self.reifyArgs(all_pnames, args);
    const durable_source = if (args_source == args) durable else try self.reifyArgs(all_pnames, args_source);
    const blocker = try self.h.rackIndexed(try ProveTask.new(self.ctx.arena, .{
        .file = sk.file,
        .name = inst_name,
        .loc = rtok.start,
        .loc_file = self.file,
        // the schema BODY is proved under the cite's model when the schema is the SOURCE (so
        // its own sorts/symbols remap to the carrier's); under the ambient model otherwise.
        .model = cite_model orelse self.model,
        .parent = self.self_key, // proof tree: a transferred schema's instance
        .instance = .{ .schema_name = sk.name, .params = all_pnames, .args = durable, .args_source = durable_source },
        .chain = chain,
    }));
    return .{ .blocked = blocker };
}

/// `args` (keyed by `from` names) re-keyed positionally by `to` names. Null = diagnosed.
fn rekeyArgs(self: *Prove, from: []const StrId, to: []const StrId, args: *const Schema.SchemaArgs, loc_tok: lexer.Token) Allocator.Error!?*Schema.SchemaArgs {
    const out = try self.ctx.arena.create(Schema.SchemaArgs);
    out.* = .empty;
    for (from, to) |f, t| {
        const a = args.get(f) orelse {
            self.ctx.sink.add(self.diagFile(), loc_tok.start, "internal: schema parameter '{s}' has no bound argument", .{self.ctx.interner.stringBytes(f)}) catch return error.OutOfMemory;
            return null;
        };
        try out.put(self.ctx.arena, t, a);
    }
    return out;
}

/// The `[using theory(I) thm]` justification: cite theorem `thm` from import `I`'s file across
/// the file boundary — the explicit accelerant seam, and the only cross-file citation (a
/// qualified `[by cite I.thm]` is a parse error); the accelerant is the trust boundary
/// `--fast` scopes to. The read pass resolved `I` (ident) + demanded `thm` in I's
/// namespace, so both are ready; look up the fact and cite it. Acceptance is SHAPE-only — the
/// kernel re-matches `thm`'s formula against the claim (as every `cite_ref` does).
fn lowerImport(self: *Prove, c: ast.Step.Claim) Error!kernel.Justification {
    const itok = c.schema orelse return self.fail(c.rule.start, "a theory citation requires a theory name: `[using theory(T) thm]`", .{});
    if (c.refs.len != 1) return self.fail(c.rule.start, "`[using theory(I) …]` cites exactly one imported theorem", .{});
    const rtok = c.refs[0];
    // resolve import I (a local ident that must be an `.import`) → the imported namespace.
    const istate = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = self.ns, .name = tokName(itok) }) orelse
        return self.fail(itok.start, "unknown import '{s}'", .{self.text(itok)});
    const imp_ix = switch (istate) {
        .done => |d| d.index,
        .in_flight => return self.fail(itok.start, "unknown import '{s}'", .{self.text(itok)}),
    };
    const imp_ns = switch (self.ctx.interner.keyOf(imp_ix)) {
        .import => |m| m.namespace,
        else => return self.fail(itok.start, "'{s}' is not an import", .{self.text(itok)}),
    };
    // `definition(N)` cites a definition CLAUSE across the import: the parser published it
    // under the mangled name `definition{f}{N}`, so re-mangle before resolving (the bare
    // symbol names a pred/oper). Deterministic in (symbol, arm), mirroring RefScan's read
    // pass and the `[by definition(N) f]` same-file path.
    var ftok = rtok;
    if (c.definition_arm) |arm| {
        // `tokName`, not `self.text`: a qualified token keeps the qualifier in its own field,
        // so the SOURCE SPAN is `lib.p` while the name is the bare `p` the clause was mangled
        // from. Using the span would build `definition{lib.p}{0}`, which matches nothing.
        ftok.name = self.ctx.interner.definitionClauseName(self.ta(), self.ctx.interner.stringBytes(tokName(rtok)), arm) catch return error.OutOfMemory;
    }
    // the cited fact, resolved in I's namespace exactly as a qualified reference resolves — the
    // TRANSFER redirect under a model (the read pass demanded the transferred copy in
    // `(model, I's file)`), the axiom overlay, the schema rejection, and the holes/axioms
    // bookkeeping (an axiom reached only through `theory(I)` must still show in `--axioms`).
    const fact = try self.resolveFactIn(ftok, imp_ns);
    // kind-agnostic like `by cite`: the kernel arm follows the RESOLVED fact's kind (an
    // imported axiom is as citable as an imported theorem).
    return .{ .cite_ref = .{ .stmt = fact, .loc = rtok.start } };
}

// -- the `using` accelerant framework --------------------------------------------------
// An accelerant (`using specialize …`, later `using tautology …`, …) is sugar for a
// GENERATED synthetic schema that the ordinary demand pipeline proves + the kernel
// re-checks. The re-entry-safe demand PLUMBING lives here ONCE (`demandUsing` / `lowerUsing`);
// each accelerant supplies only a PRODUCER (`produce*`) that builds the synthetic schema +
// the args/premises. See memory `accelerants-emit-ast`.

/// True for a `using` rule word that is an ACCELERANT (not the `instantiation`/`model`
/// engine words, which have their own handlers). Any non-RuleStr word reaching a `using`
/// step is an accelerant; `instantiation`/`model` are RuleStr but dispatched separately.
fn isAccelerant(rule: StrId) bool {
    return InternPool.RuleStr.of(rule) == null;
}

/// The `Verify.Word` a `using` claim's rule names — its `--fast` trust unit — or null if the
/// claim is not a `using` step (a `by` primitive is never trustable). The three ENGINE words
/// (`instantiation`/`model`/`theory`) are RuleStr; an ACCELERANT is any other `using` word,
/// matched by interned name (no strcmp past this seam: the rule id is already an interned StrId;
/// this interns each candidate word once for the comparison).
fn trustWord(self: *Prove, c: ast.Step.Claim) ?Verify.Word {
    if (c.kind != .using) return null;
    if (InternPool.RuleStr.of(c.rule.name)) |kind| return switch (kind) {
        // `instantiation` is NOT trustable — `admit` is shape-only, but an instantiation's content
        // is the body's proof at the args (the only soundness gate). It always strict-proves (#93).
        .model => .model,
        .theory => .theory,
        else => null, // `instantiation` + any other RuleStr in a `using` step → not trustable
    };
    return wordOfRule(self.ctx.interner, c.rule.name);
}

/// Is this `using` step TRUSTED under the current `--fast` set? (Its word is in `verify.trusted`.)
fn trusted(self: *Prove, c: ast.Step.Claim) bool {
    const word = self.trustWord(c) orelse return false;
    return self.ctx.verify.trusts(word);
}

// -- THE ACCELERATED TACTICS -----------------------------------------------------------------
//
// One variant per trustable `using` word; the payload is the tactic's own type (its file in
// `Accelerants/`), carrying what phase 1 extracted for this step. The scaffolding dispatches
// through this union ONCE — `switch (tactic) { inline else => |a| a.decide(…) }` — and reads
// each tactic's `schema_slot` / `premise_shape` / `lemma_args` off its type at comptime.
//
// THE RULE: scaffolding code has NO tactic-specific logic. No `c.rule.name == "…"`
// comparisons, no `switch (word)` arms naming individual tactics, no word lists — anywhere in
// the read pass, `admit`, `demandUsing`/`lowerUsing`, `accelerantPremises` or root seeding. A
// new tactic is one new file and one new variant here; a scaffolding behaviour that must vary
// per tactic becomes a `pub const` or a phase hook on the tactic, never a branch at the use
// site. (`model` and `theory` are ENGINE words — they transfer or cite an existing fact and
// produce nothing — so they are not variants and are dispatched beside the union.)

/// The accelerated tactic of a `using` claim, or null (a `by` step, or an engine word).
fn tacticOf(self: *Prove, c: ast.Step.Claim) ?Tactic {
    return Tactic.of(self.trustWord(c) orelse return null);
}

/// Elaborate an accelerant step's claim to its prop TermId (read-pass goal for the producer).
fn elaborateGoal(e: *Elab, formula: *const ast.Expr) Error!TermId {
    const f = try e.requireProp(try e.elaborateExpr(formula), formula);
    return f.id;
}

/// Demand the synthetic-schema INSTANCE fact for an accelerant step (read pass). Runs the
/// accelerant's producer, registers the synthetic schema (idempotently — falls through on
/// re-entry), and demands its instance via the schema path. Returns proven/blocked/failed
/// exactly like `demandInstance`. RE-ENTRANT: racks + suspends the first pass; on resume the
/// front gates (IdentKV for the schema, FactKV for the instance) skip the already-done work.
fn demandUsing(self: *Prove, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Allocator.Error!InstanceOutcome {
    // ACCELERANTS PRODUCE IN THE AMBIENT NAMESPACE. The producer sees `goal` exactly as the
    // claim's proof does — under a model transfer, already interpreted into the target space —
    // and its synthetic is built from those terms, so its symbols are stamped FINAL (see
    // `Accelerants.Builder.symTok`): the instance ProveTask runs under the same model and must
    // not interpret them a second time. `painted_production` tells `demandInstance` that no
    // source-space twin of the args exists (there is no source-space pass to feed).
    const prev_painted = self.painted_production;
    self.painted_production = true;
    defer self.painted_production = prev_painted;
    // SYNTHESIS CERTIFICATE — cache ONLY the PRODUCER's output (`produceAccelerant`). That is
    // the expensive, deterministic-per-`(file,loc,model)` part: it runs each accelerant's
    // `certify`, which delaborates the whole synthetic proof into `ast.Expr` nodes (the 174M
    // allocations / ~16 GB measured — the walk RE-DRIVES ~29x per proof and rebuilt it every
    // time). The WHOLE synthesis — producer + obligation wrap + name mangle — is cached:
    // within ONE task a given step `loc` is re-driven in the SAME scope every resume (the walk
    // rebuilds its frames identically), so the obligations `syntheticObligations` reads off the
    // live walk are identical across this task's drives. (Caching ACROSS tasks is unsafe —
    // `syn.seen` holds pool-local TermIds and a nested step's scope can differ by caller — which
    // is why this map is per-task and keyed by step, not a global `(file,loc,model)` cache.)
    var syn: Accelerants.Synthetic = undefined;
    var syn_name: StrId = undefined;
    // the generated proof cites its laws by name, so it is declared, and proved, where they are.
    var laws: Site.Laws = undefined;
    if (self.synth_cert.get(@intFromPtr(c.formula))) |cached| {
        syn = cached.syn;
        syn_name = cached.syn_name;
        laws = cached.laws;
        self.producer_premise_refs = cached.syn.premises;
    } else {
        var st = self.site();
        const under = self.applyLaws(w, &st, c) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
        self.provideSourceGoal(w, &st, c) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
        const produced = self.produceAccelerant(&st, w, e, goal, under) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            // A `Recover` WITH `producer_blocker` set is a PARK, not a diagnosis: the producer
            // racked a demand and suspended. Report it blocked so the step re-runs.
            error.Recover => {
                if (st.producer_blocker) |blocker| {
                    st.producer_blocker = null;
                    return .{ .blocked = blocker };
                }
                return .failed;
            },
        };
        syn = produced orelse {
            // a null WITHOUT a diagnostic = the producer racked a demand it needs first.
            if (st.producer_blocker) |blocker| {
                st.producer_blocker = null;
                return .{ .blocked = blocker };
            }
            return .failed; // producer diagnosed
        };
        self.producer_premise_refs = syn.premises;
        // read after producing: a tactic may place its laws itself
        laws = st.laws;
        const fid = self.ctx.fileOf(laws.file).?;
        // MODEL-MANGLE the synthetic's name (13e): the same source step produces DIFFERENT
        // synthetics standalone vs under a transfer (the transfer's terms are remapped +
        // relativized). The registry/FactKV keys carry no model, so an unmangled name would
        // collide keep-first with the standalone synthetic — the transferred instance would
        // resolve the UNRELATIVIZED schema. `{m<N>}` uses non-lexable braces (collision-free).
        syn_name = syn.name;
        const decl_ptr = self.ctx.arena.create(ast.Decl) catch return error.OutOfMemory;
        // the generated theorem STATES the preconditions of the terms it restates (see
        // `wrapObligations`); deterministic per step, so the keep-first registration is stable.
        var wb: Accelerants.Builder = .{ .arena = self.ctx.arena, .interner = self.ctx.interner, .pool = self.pool, .loc = c.rule.start };
        const obligations = self.syntheticObligations(w, syn) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
        decl_ptr.* = self.wrapObligations(&wb, syn.decl, obligations) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Recover => return .failed,
        };
        if (self.model != InternPool.Index.none and self.model != .universe) {
            const bytes = std.fmt.allocPrint(self.ctx.arena, "{s}{{m{d}}}", .{ self.ctx.interner.stringBytes(syn.name), @intFromEnum(self.model) }) catch return error.OutOfMemory;
            syn_name = self.ctx.interner.internString(bytes) catch return error.OutOfMemory;
            setSyntheticName(decl_ptr, syn_name);
        }
        // register the synthetic decl + publish its `.schema` locator into the FACT table ONCE
        // (both idempotent). A schema is a fact-with-params, so it lives in FactKV like any fact.
        _ = self.ctx.registerDecl(fid, decl_ptr) catch return error.OutOfMemory; // keep-first
        self.ctx.registerSynthetic(self.ctx.fileOf(self.step_file).?, c.rule.start, self.model, .{ .file = fid, .name = syn_name }) catch return error.OutOfMemory; // by step AND space, for the debug reprint
        const schema_key = FactKV.Key{ .namespace = laws.ns, .name = syn_name };
        if (self.ctx.facts.lookup(self.ctx.io, schema_key) == null) {
            _ = self.ctx.facts.publishSchema(self.ctx.io, schema_key, .{
                .name = syn_name,
                .file = laws.file,
                .loc = c.rule.start,
            }) catch return error.OutOfMemory;
        }
        // Cache the full synthesis on the task arena, keyed by step loc, so this task's later
        // drives replay it whole instead of re-running the producer AND the obligation wrap.
        const box = self.ta().create(SynthCert) catch return error.OutOfMemory;
        box.* = .{ .syn = syn, .syn_name = syn_name, .laws = laws };
        self.synth_cert.put(self.ta(), @intFromPtr(c.formula), box) catch return error.OutOfMemory;
    }
    // demand the instance via the ordinary schema path, using a synthesized claim that names
    // the synthetic schema + carries the accelerant's args (premises ride c.refs separately).
    var b: Accelerants.Builder = .{ .arena = self.ctx.arena, .interner = self.ctx.interner, .pool = self.pool, .loc = c.rule.start };
    const inst_c: ast.Step.Claim = .{
        .formula = c.formula,
        .kind = .using,
        .rule = c.rule,
        .schema = b.tok(syn_name),
        .schema_form = .head,
        .args = syn.args,
        .refs = syn.premises,
    };
    // Install the producer's caller-scope fvar bindings (display-name → the abstracted free
    // eigenvar) so each call-site arg elaborates back to its very fvar — needed when a free
    // fvar was INHERITED from a schema-instance monomorphization (no source binder resolves it;
    // see `Synthetic.fvar_binds`). A no-op for the common `fix`-bound case. Truncated after.
    // The binds were collected in SOURCE space (the fvar's source sort); the caller Elab `e` is
    // TARGET space, so map the sort through the ambient model (identity in the universe).
    // `se` is the SOURCE-space twin of `e` (binds at their recorded source sort): under a model
    // transfer the instance's arg twins are bound through it (demandInstance).
    const scope_mark = e.scopeMark();
    for (syn.fvar_binds) |bind| {
        // an fvar lives at a CARRIER (bindProofVar lowers a refined binder's sort): the model's
        // image of the source sort may be a REFINED target (`Src: GoodTgt`) — bind at its carrier,
        // so the arg elaborates to the very fvar the walk bound (sort is part of its identity).
        // PAINTED production: `bind.sort` was read off a TARGET-space term, so it is already the
        // image — the model does not apply to it (see `Elab.resolveSymbolTok`).
        const sort_ix: InternPool.Index = @enumFromInt(@intFromEnum(bind.sort));
        const target_sort: SortId = @enumFromInt(@intFromEnum(self.ctx.interner.carrierOf(sort_ix)));
        e.pushBinder(bind.name, target_sort, bind.fvar) catch return error.OutOfMemory;
    }
    defer e.scopeTruncate(scope_mark);
    return self.demandInstance(e, null, inst_c, laws);
}

/// Rewrite a synthetic fact decl's NAME token identity (the `{m<N>}` model-mangle). Only the
/// token's interned `name` changes; its start/end (display span) stay.
fn setSyntheticName(decl: *ast.Decl, name: StrId) void {
    switch (decl.*) {
        .axiom, .hole => |*a| switch (a.*) {
            .local => |*f| f.name.name = name,
            .alias => {},
        },
        .theorem => |*t| switch (t.*) {
            .local => |*l| l.fact.name.name = name,
            .alias => {},
        },
        else => {},
    }
}

/// The `using <accelerant>` justification (process): the instance fact is proven (read pass);
/// emit `schema_instance` citing the accelerant's premise refs — the kernel peels the
/// instance's `->` antecedents against them and requires the final consequent == the claim.
fn lowerUsing(self: *Prove, w: *const Walk, e: *Elab, kb: kernel.BlockId, goal: TermId, c: ast.Step.Claim) Error!kernel.Justification {
    const outcome = try self.demandUsing(w, e, goal, c);
    const fact = switch (outcome) {
        .proven => |ix| blk: {
            // the generated proof's own dependencies are this proof's (the `--axioms` report and
            // the hole blast-radius both follow the certificate, not the surface).
            self.inheritHoles(ix);
            self.inheritAxioms(ix);
            break :blk ix;
        },
        .failed => return error.Recover,
        .blocked => return self.fail(c.rule.start, "internal: accelerant instance not resolved before process (read-pass bug)", .{}),
    };
    const formula_off = self.ctx.interner.keyOf(fact).fact.formula;
    const instance = try self.pool.copyIn(self.ctx.interner, formula_off);
    // premises = the accelerant's own refs (the producer's premise order): the head-cite (if
    // the head is local) then the hyps, matching the synthetic body's antecedent order.
    const prems = try self.accelerantPremises(w, c);
    return self.withGuardPremises(kb, c.rule.start, instance, goal, prems);
}

/// The `schema_instance` justification for a proven instance, discharging its GUARD PREMISES.
/// Under a model transfer an instance's stated formula leads with `guard(arg) ->` for each
/// value param whose image sort is refined (injected by the instance ProveTask — the r-values
/// of a model live in its parent space, so these are the parent's guard predicates) — leading
/// antecedents with no caller ref. Count them (peel the `->` chain until the remainder
/// α-matches the goal; guards = total − the ref premises) and SYNTHESIZE a discharge step for
/// each in the CALLER's context: the enclosing fix-block guard, or closure recursion for a
/// composite (`emitDischargeStep`). Shared by the accelerant (`lowerUsing`) and the user
/// `[using instantiation …]` (`lowerInstantiate`) sites.
fn withGuardPremises(self: *Prove, kb: kernel.BlockId, loc: u32, instance: TermId, goal: TermId, prems: []const kernel.SRef) Error!kernel.Justification {
    var total: usize = 0;
    var walk_f = instance;
    while (!self.pool.alphaEq(walk_f, goal)) {
        const n = self.pool.get(walk_f);
        if (n != .bin or n.bin.op != .implies) break;
        total += 1;
        walk_f = n.bin.rhs;
    }
    if (total > prems.len) {
        // more antecedents than refs, and the remainder never reached the claim: the claim
        // is not this instance's conclusion at all (say so, rather than failing to discharge
        // an antecedent that was never a guard).
        if (!self.pool.alphaEq(walk_f, goal))
            return self.fail(loc, "the claim does not match the instance's conclusion:\n  claim:      {s}\n  instance:   {s}", .{ try self.renderTerm(goal), try self.renderTerm(instance) });
        const k = total - prems.len;
        const all = try self.ta().alloc(kernel.SRef, total);
        // MATCH BY POSITION, NOT BY PREFIX. The guards are not always a leading run: an
        // instance's param guards are injected in PARAM order, and `freeFvarParams` APPENDS
        // the args' free variables after the schema's own params — so for a LOCAL-head
        // `specialize` under a guarded model the chain is
        //   head -> guard(freevar) -> hyp -> goal
        // with the guard in position 1. Walking the first k antecedents as guards then tries
        // to discharge the HEAD and fails ("cannot discharge the guard premise", or a premise
        // mismatch downstream). Instead, walk the whole chain and at each antecedent take the
        // next caller ref when it MATCHES, else synthesize a discharge.
        var gf = instance;
        var pi: usize = 0;
        for (0..total) |i| {
            const n = self.pool.get(gf);
            const ant = n.bin.lhs;
            if (pi < prems.len and
                self.pool.alphaEq(self.low_steps.items[@intFromEnum(prems[pi].id)].formula, ant))
            {
                all[i] = prems[pi];
                pi += 1;
            } else {
                all[i] = (try self.emitDischargeStep(kb, loc, ant)) orelse
                    return self.fail(loc, "cannot discharge the guard premise '{s}' at this call site", .{try self.renderTerm(ant)});
            }
            gf = n.bin.rhs;
        }
        if (pi != prems.len) {
            return self.fail(loc, "instantiate: {d} of {d} cited premise(s) matched no antecedent of '{s}'", .{ prems.len - pi, prems.len, try self.renderTerm(instance) });
        }
        _ = k;
        return .{ .schema_instance = .{ .instance = instance, .premises = all } };
    }
    // A CITED REF THAT IS ONE CONJUNCT OF ITS ANTECEDENT. A source proof written against a
    // single-qualifier sort cites that one guard (`[using specialize law(x) x-is-good]`). Under
    // a model onto a sort with SEVERAL qualifiers (a refinement of a refinement, or a conjoined
    // refinement) the instance's antecedent is the conjunction of all of them, and the cited
    // ref proves one conjunct. The ref stays consumed; the whole antecedent is discharged in
    // the caller's context, as any guard premise is.
    if (total == prems.len and total > 0) {
        const all = try self.ta().alloc(kernel.SRef, total);
        var gf = instance;
        var widened = false;
        for (0..total) |i| {
            const n = self.pool.get(gf);
            const ant = n.bin.lhs;
            gf = n.bin.rhs;
            all[i] = prems[i];
            const cited = self.low_steps.items[@intFromEnum(prems[i].id)].formula;
            if (self.pool.alphaEq(cited, ant)) continue;
            var path: std.ArrayList(bool) = .empty;
            if (!try self.conjunctPath(ant, cited, &path)) continue;
            const whole = (try self.emitDischargeStep(kb, loc, ant)) orelse continue;
            try self.known.reachable.append(self.ta(), @intFromEnum(prems[i].id));
            all[i] = whole;
            widened = true;
        }
        if (widened) return .{ .schema_instance = .{ .instance = instance, .premises = all } };
    }
    return .{ .schema_instance = .{ .instance = instance, .premises = prems } };
}

/// Dispatch to the accelerant's producer by rule name. Returns null if the producer
/// diagnosed (a Recover is mapped to null by the caller). Add new accelerants here.
fn produceAccelerant(self: *Prove, st: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    const tactic = self.tacticOf(c) orelse
        return self.fail(c.rule.start, "unsupported by the demand prover: '{s}'", .{self.text(c.rule)});
    perf.beginSynthetic();
    defer perf.endSynthetic();
    return switch (tactic) {
        inline else => |a| a.certify(st, w, e, goal, c),
    };
}

/// The premise refs an accelerant's `schema_instance` discharges, in the synthetic body's
/// antecedent order. Each accelerant's body has a matching antecedent order:
///   - every word but specialize: only the LOCAL cited refs (a global fact is cited INSIDE the
///     synthetic proof, not discharged here) — matching each producer's antecedents.
///   - specialize: the head-cite step (only when the head is LOCAL — a global head is cited
///     inside the synthetic proof, not discharged here) followed by the hyps.
fn accelerantPremises(self: *Prove, w: *const Walk, c: ast.Step.Claim) Error![]const kernel.SRef {
    const tactic = self.tacticOf(c) orelse return self.fail(c.rule.start, "internal: premises of a non-accelerant step", .{});
    switch (tactic.premiseShape()) {
        // the LOCAL equation refs are the antecedents (globals — a lemma arg, an AC triple,
        // distribute pre-rules, well-known ring lemmas — are cited inside the cert) — except
        // any the producer DROPPED (a cited rule its cert never fired): it recorded the
        // surviving refs, and the instance's antecedents match those exactly.
        .local_refs_kept => {
            if (self.producer_premise_refs) |kept| return self.localRefsToSteps(w, kept);
            return self.localRefsToSteps(w, c.refs);
        },
        // head in `c.schema`, hyps in `c.refs`. A LOCAL head becomes the FIRST premise (its
        // formula is the synthetic schema's first antecedent); a GLOBAL head is not a premise.
        .head_then_refs => {
            const head = c.schema orelse return self.fail(c.rule.start, "internal: head-shaped premises without a head", .{});
            const head_local = w.findStep(tokName(head)) != null;
            const n = c.refs.len + @intFromBool(head_local);
            const out = try self.ta().alloc(kernel.SRef, n);
            var i: usize = 0;
            if (head_local) {
                out[i] = try self.resolveStepRef(w, head);
                i += 1;
            }
            for (c.refs) |r| {
                out[i] = try self.resolveStepRef(w, r);
                i += 1;
            }
            return out;
        },
    }
}

// -- scaffolding helpers the tactics call (the producers live in Accelerants/) ---------

/// `ants[0] -> ants[1] -> … -> consequent` as an AST expr (right-assoc `->`).
/// The OBLIGATIONS a synthetic's terms owe: for every term the producer delaborated (`seen`),
/// each guarded application's required proposition (a refined param's qualifier at the arg, a
/// `requires` guard at the args) — deduplicated by identity, in first-seen order. Only locally
/// closed subterms count (a proposition over a bound variable is a statement's business).
fn syntheticObligations(self: *Prove, w: *const Walk, syn: Accelerants.Synthetic) Error![]const TermId {
    var e = self.elab(w);
    e.known = null;
    var all: std.ArrayList(TermId) = .empty;
    for (syn.seen) |t| try e.collectObligations(t, &all, true);
    // A proof does not owe what it ASSUMES. Each `assumeTerm` hypothesis teaches its whole
    // and-tree inside the synthetic (`teachAll`), so an obligation among those members is the
    // synthetic's own business — the caller may not even be able to name it.
    //
    // ONLY the assumed set is subtracted. Testing against every DELABORATED term instead
    // (`Builder.seen`) silently dropped a real obligation whenever it coincided with some
    // intermediate step's formula: `specialize invIsOk(s)` delaborates `ok(s)` as a step of
    // its own certificate, so the `ok(s)` that `inv(s)` REQUIRES matched it and never became
    // an antecedent — leaving the guard owed where nothing could teach it. Mentioning a
    // proposition is not proving it.
    var internal: std.ArrayList(TermId) = .empty;
    for (syn.assumed) |t| try e.conjuncts(t, &internal);
    var out: std.ArrayList(TermId) = .empty;
    for (all.items) |p| {
        const contained = for (internal.items) |x| (if (x == p) break true) else false;
        if (!contained) try out.append(self.ta(), p);
    }
    // …UNLESS A SURVIVOR STILL OWES IT. An assumed obligation is subtracted because the
    // synthetic's own proof teaches it — but the statement's ANTECEDENTS are elaborated before
    // any proof step runs, and `wrapObligations` prepends these AHEAD of the body's own. So a
    // surviving obligation that owes a subtracted one would sit before the antecedent that
    // teaches it and re-owe it. `specialize invIsOk(s)` assumes `ok(s)` (the head's refined
    // binder) and owes `ok(s)` + `ok(inv(s))`: dropping `ok(s)` leaves `ok(inv(s)) -> ok(s) ->
    // …`, whose leading antecedent mentions the guarded `inv(s)` and re-owes `ok(s)`. Keeping
    // it restores `ok(s) -> ok(inv(s)) -> …`; the call site discharges the extra copy from the
    // same step in scope that the assumption would have used (`withGuardPremises` discharges
    // each antecedent independently, so the duplicate costs a step, not a proof).
    for (internal.items) |dropped| {
        var needed = false;
        for (out.items) |survivor| {
            var owes: std.ArrayList(TermId) = .empty;
            try e.collectObligations(survivor, &owes, true);
            for (owes.items) |o| if (o == dropped) {
                needed = true;
            };
        }
        if (!needed) continue;
        const already = for (out.items) |x| (if (x == dropped) break true) else false;
        if (!already) try out.append(self.ta(), dropped);
    }
    // ORDER THEM BY DEPENDENCY. `wrapObligations` emits these as nested antecedents
    // `o0 -> o1 -> … -> goal`, and an antecedent is KNOWN only while what FOLLOWS it
    // elaborates (`Elab`'s `local_known`). So an obligation that itself owes another must come
    // after it: `ok(inv(s))` mentions the guarded `inv(s)` and therefore owes `ok(s)`, so
    // `ok(s) -> ok(inv(s)) -> …` elaborates while the reverse order re-owes `ok(s)` at the
    // leading antecedent, where nothing has been taught yet. `collectObligations` returns
    // post-order over an unordered scan, so the dependency order is not automatic.
    //
    // A selection sort that PRESERVES relative order among independent obligations: repeatedly
    // take the first not-yet-placed obligation none of whose own obligations is still pending.
    // The order must be deterministic — it reaches the synthetic's statement, whose hash names
    // the schema (`Schema.instanceHash`), so an unstable order would mint a new instance per
    // run. Sets here are tiny (one or two guards) and a cycle is impossible: an obligation's
    // own obligations are over strict SUBTERMS.
    const ordered = try self.ta().alloc(TermId, out.items.len);
    const done = try self.ta().alloc(bool, out.items.len);
    @memset(done, false);
    var placed: usize = 0;
    while (placed < ordered.len) {
        var progress = false;
        for (out.items, 0..) |cand, k| {
            if (done[k]) continue;
            var owes: std.ArrayList(TermId) = .empty;
            try e.collectObligations(cand, &owes, true);
            var blocked = false;
            for (owes.items) |o| {
                for (out.items, 0..) |other, oi| {
                    if (oi != k and !done[oi] and other == o) blocked = true;
                }
            }
            if (blocked) continue;
            ordered[placed] = cand;
            placed += 1;
            done[k] = true;
            progress = true;
            break;
        }
        if (!progress) {
            // nothing placeable (a dependency cycle, which subterm ordering forbids): append
            // the remainder in their original order rather than looping.
            for (out.items, 0..) |cand, k| {
                if (done[k]) continue;
                ordered[placed] = cand;
                placed += 1;
                done[k] = true;
            }
            break;
        }
    }
    return ordered;
}

/// Prepend a synthetic's obligations as LEADING ANTECEDENTS of its schema body, `assume`d around
/// its proof (so every step inside knows them, as the citing proof did), and exported back out by
/// `discharge`. The call site discharges them from what it knows (`withGuardPremises` →
/// `refForKnown`), exactly like the premises it cites. The generated theorem thereby states the
/// preconditions of the terms it mentions instead of re-owing them where nothing can teach them.
fn wrapObligations(self: *Prove, b: *Accelerants.Builder, decl: ast.Decl, obls: []const TermId) Error!ast.Decl {
    if (obls.len == 0) return decl;
    const local = decl.theorem.local; // a producer's synthetic is always a local theorem
    var body = local.fact.formula;
    var steps = local.steps;
    var i = obls.len;
    while (i > 0) {
        i -= 1;
        const blk = try b.intern(try std.fmt.allocPrint(self.ctx.arena, "obligation{d}", .{i}));
        const opened = try b.assumeStep(blk, try b.termExpr(obls[i]), steps);
        const exported = try b.implies(try b.termExpr(obls[i]), body);
        const export_label = if (i == 0) try b.intern("conclusion") else try b.intern(try std.fmt.allocPrint(self.ctx.arena, "obligation-export{d}", .{i}));
        const closed = try b.claimStep(export_label, exported, .by, try self.internStr("discharge"), &.{}, try b.oneRef(blk));
        const pair = try self.ctx.arena.alloc(ast.Step, 2);
        pair[0] = opened;
        pair[1] = closed;
        steps = pair;
        body = exported;
    }
    return .{ .theorem = .{ .local = .{ .fact = .{ .name = local.fact.name, .formula = body, .params = local.fact.params }, .steps = steps } } };
}

/// An SRef proving `prop` in block `kb`, from what the proof KNOWS (identity lookup — never a
/// search): a teaching STEP is cited directly (and marked consumed); a teaching BLOCK's
/// hypothesis is restated as a synthetic `hypothesis` step — the assumption itself, a refined
/// GUARD-ARITY PROJECTION for `[by predicate]` / `[by hypothesis]` on a refined `fix`.
///
/// The step claims `goal`; the block's guard is `whole`. When they are equal the plain
/// `.hypothesis` justification is right and this returns null. When `goal` is a strict
/// CONJUNCT of `whole`, the claim is still true and this builds the derivation: restate
/// `whole` by hypothesis, then `and_elim` down to `goal`'s PARENT, and return the final
/// `and_lhs`/`and_rhs` as the claim's own justification.
///
/// WHY THIS EXISTS. A guarded model transfer injects every qualifier on the target sort's
/// refinement chain, conjoined. A source theory written against a single-qualifier sort
/// (`Sub = Grp where inSubgroup`) therefore claims ONE conjunct where the transferred binder
/// carries SEVERAL — which happens exactly when the target's base sort is itself refined
/// (`Perm = Fn where invertible`). Without the projection such a theory can only be modeled
/// onto a universal base.
///
/// SOUNDNESS NOTE, and the current limit: this projects a conjunction DOWN to a conjunct, so
/// every step it licenses was already derivable — the kernel re-checks each `and_lhs`/`and_rhs`
/// it emits. What the engine does NOT yet check is the converse direction: a model may FORGET
/// to overload a guard predicate, and nothing here detects that. Those guarantees are future
/// work (probed 2026-10-15 and NOT adopted: a schema param cannot be a model target).
fn projectBlockGuard(self: *Prove, kb: kernel.BlockId, bref: kernel.BRef, goal: TermId) Error!?kernel.Justification {
    const b = self.low_blocks.items[@intFromEnum(bref.id)];
    const whole = switch (b.kind) {
        .fix => |fx| fx.guard orelse return null,
        .assume => |a| a,
        // AN UNPACK BLOCK'S HYPOTHESIS IS ALSO A CONJUNCTION TO PROJECT FROM. Under a model
        // transfer a relativized `∃x: H` opens as `inH(w) and <body>`, so a `[by hypothesis]`
        // restating just `<body>` — which is what the SOURCE proof wrote — must and_elim past
        // the guard conjunct. `refForKnown` already did this for a KNOWN prop; without it here
        // the explicit hypothesis restatement inside a transferred unpack fails, which is how
        // every ℤ-order theorem citing `lessThanHasAGap` broke (std/integer/ordering.b4m:825).
        .unpack => |uv| blk: {
            const src_f = self.low_steps.items[@intFromEnum(uv.source.id)].formula;
            const sn = self.pool.get(src_f);
            if (sn != .quant or sn.quant.q != .exists) return null;
            break :blk try self.pool.open(sn.quant.body, try self.pool.add(.{ .fvar = uv.v }));
        },
        else => return null,
    };
    if (whole == goal) return null; // the plain hypothesis arm handles it
    var path: std.ArrayList(bool) = .empty;
    if (!try self.conjunctPath(whole, goal, &path)) return null;
    if (path.items.len == 0) return null;
    // restate the whole guard, then and_elim down to the claim's PARENT; the last turn
    // becomes the claim's own justification.
    var step = try self.emitSynthetic(kb, bref.loc, whole, .{ .hypothesis = bref });
    var cur = whole;
    for (path.items[0 .. path.items.len - 1]) |left| {
        const n = self.pool.get(cur);
        cur = if (left) n.bin.lhs else n.bin.rhs;
        step = try self.emitSynthetic(kb, bref.loc, cur, if (left) .{ .and_lhs = step } else .{ .and_rhs = step });
    }
    return if (path.items[path.items.len - 1]) .{ .and_lhs = step } else .{ .and_rhs = step };
}

/// binder's guard (a multi-qualifier guard's conjunct extracted), an unpack witness's guard
/// conjunct. Null when nothing taught it here (a refined result's closure fact has no step).
fn refForKnown(self: *Prove, kb: kernel.BlockId, loc: u32, prop: TermId) Error!?kernel.SRef {
    var t = self.known.lookup(prop, kb) orelse return null;
    // A refined result's closure fact is taught at the root with no step, and it shadows an
    // earlier step that PROVES the same proposition: look past it for a teacher with a proof.
    while (t.step == null and self.low_blocks.items[@intFromEnum(t.block)].kind == .root) {
        t = self.known.lookupFrom(t.next, kb) orelse return null;
    }
    if (t.step) |s| {
        try self.known.reachable.append(self.ta(), s);
        const whole = self.low_steps.items[s].formula;
        if (whole == prop) return .{ .id = @enumFromInt(s), .loc = loc };
        // taught as a CONJUNCT of that step: and_elim down to it.
        return try self.emitConjunctExtractFrom(kb, loc, whole, prop, .{ .id = @enumFromInt(s), .loc = loc });
    }
    const b = self.low_blocks.items[@intFromEnum(t.block)];
    switch (b.kind) {
        .assume => |a| {
            if (a == prop) return try self.emitSynthetic(kb, loc, prop, .{ .hypothesis = .{ .id = t.block, .loc = loc } });
            return try self.emitConjunctExtract(kb, loc, a, prop, t.block);
        },
        .fix => |fx| {
            const g = fx.guard orelse return null;
            if (g == prop) return try self.emitSynthetic(kb, loc, prop, .{ .hypothesis = .{ .id = t.block, .loc = loc } });
            return try self.emitConjunctExtract(kb, loc, g, prop, t.block);
        },
        .unpack => |uv| {
            // the unpacked hypothesis is the opened existential body `guard and P(w)`.
            const src_f = self.low_steps.items[@intFromEnum(uv.source.id)].formula;
            const sn = self.pool.get(src_f);
            if (sn != .quant or sn.quant.q != .exists) return null;
            const hyp = try self.pool.open(sn.quant.body, try self.pool.add(.{ .fvar = uv.v }));
            if (hyp == prop) return try self.emitSynthetic(kb, loc, prop, .{ .hypothesis = .{ .id = t.block, .loc = loc } });
            return try self.emitConjunctExtract(kb, loc, hyp, prop, t.block);
        },
        .root => return null,
    }
}

/// The subset of `refs` that name LOCAL proof steps (in walk scope), resolved to step refs —
/// the simplify accelerant's schema antecedents (a global rule is cited inside the cert).
fn localRefsToSteps(self: *Prove, w: *const Walk, refs: []const lexer.Token) Error![]const kernel.SRef {
    var out: std.ArrayList(kernel.SRef) = .empty;
    for (refs) |r| {
        if (r.qualifier == InternPool.Index.none and w.findStep(tokName(r)) != null) {
            try out.append(self.ta(), try self.resolveStepRef(w, r));
        }
    }
    return out.items;
}

// -- justification lowering ------------------------------------------------------------

fn wantRefs(self: *Prove, c: ast.Step.Claim, n: usize) Error!void {
    if (c.refs.len != n) {
        return self.fail(c.rule.start, "'{s}' expects {d} reference(s), got {d}", .{
            self.text(c.rule), n, c.refs.len,
        });
    }
}

/// ADMIT a trusted `using` step: accept it WITHOUT generating/checking its proof. What
/// "admit" MEANS is the word's own business — it is NOT necessarily a shape check:
///   - accelerant: run the PRODUCER in ADMIT MODE (`self.admit_mode`), so each accelerant does
///     ITS OWN cheap acceptance (usually but not always a goal-shape match) and returns before
///     building any certificate. The accelerant owns what it trusts.
///   - model / theory: elaborate the transferred / imported STATEMENT and α-match the claim.
///   - instantiation: elaborate the schema BODY at the bound args and α-match the claim (after
///     peeling the cited premises off the instance's `->` prefix).
/// Diagnoses + `error.Recover` on rejection (never silently accepts). The AST it reads was made
/// available by `trustedReadPass` (parse + ident resolution); this pass performs NO proof demand.
fn admit(self: *Prove, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!void {
    const word = self.trustWord(c) orelse
        return self.fail(c.rule.start, "internal: admit on a non-using step", .{});
    switch (word) {
        // model: the transferred statement = the source theorem elaborated under M's overlay
        // (relativization included). α-match the claim.
        .model => try self.admitModel(goal, c),
        // import: the imported statement, elaborated in I's namespace (no model). α-match.
        .theory => try self.admitImport(goal, c),
        // an accelerated tactic admits the claim on ITS OWN terms: its phase-2 `decide`.
        else => {
            const tactic = Tactic.of(word).?; // every non-engine word is a variant
            var st = self.site();
            const under = try self.applyLaws(w, &st, c);
            perf.beginSynthetic();
            const decided: Error!void = switch (tactic) {
                inline else => |a| a.decide(&st, w, e, goal, under),
            };
            perf.endSynthetic();
            decided catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.Recover => {
                    // A PARK during decide has no channel to propagate (this returns void), and
                    // should never happen: the READ PASS is where an admitted word's demands are
                    // racked. Reaching here parked means it missed one — a bug worth a visible
                    // diagnostic, not a silent reject (which drops the step's label).
                    if (st.producer_blocker != null) {
                        st.producer_blocker = null;
                        return self.fail(c.rule.start, "internal: '{s}' parked during admit (the read pass missed a demand)", .{self.text(c.rule)});
                    }
                    return error.Recover;
                },
            };
            // An admitted tactic builds no certificate, so nothing carries the citation edges
            // its premises would have had: its cited LOCAL steps are its use-all-facts roots (a
            // global fact cited by name is not a step and needs no root). What the schema slot
            // holds — whether it must resolve, and whether it can be a local step at all — is
            // the tactic's `schema_slot`, read off its type: a `head` is a fact-or-step that
            // must resolve (a typo'd head would otherwise pass `--fast` and fail strict); a
            // `lemma` may be local but a miss is left for strict; a `theory_selector` is an
            // import, never a step.
            if (c.schema) |t| switch (tactic.schemaSlot()) {
                .head => try self.seedAndCheckLocalRoot(w, t),
                .lemma => self.seedLocalRoot(w, t) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.Recover => {},
                },
                .theory_selector, .none => {},
            };
            // A `ns.`-QUALIFIED ref names a global fact, never a local step, so it contributes
            // no root — but it must still RESOLVE; `seedAndCheckLocalRoot` does both.
            for (c.refs) |r| try self.seedAndCheckLocalRoot(w, r);
        },
    }
}

/// Admit `[using model(M) src.thm]`: elaborate `src.thm`'s statement under M's overlay and
/// α-match `goal` (the claim). Uses the shared `elaborateFactStatement` — the SAME relativization
/// the strict transfer applies to the statement — so no divergence.
fn admitModel(self: *Prove, goal: TermId, c: ast.Step.Claim) Error!void {
    if (c.schema == null) return self.fail(c.rule.start, "model citation requires a model name: `[using model(M) src.thm]`", .{});
    if (c.refs.len != 1) return self.fail(c.rule.start, "`[using model(M) …]` cites exactly one transferred theorem", .{});
    const mtok = c.schema.?;
    // a QUALIFIED model name (`I.M`) resolves in I's namespace — same as the strict path.
    const model_ns = if (mtok.qualifier == InternPool.Index.none) self.ns else blk: {
        const qf = (try self.qualifierFile(mtok)) orelse
            return self.fail(mtok.start, "unknown namespace '{s}'", .{self.ctx.interner.stringBytes(mtok.qualifier)});
        break :blk self.ctx.interner.namespace(.universe, qf) catch return error.OutOfMemory;
    };
    const mstate = self.ctx.idents.lookup(self.ctx.io, .{ .namespace = model_ns, .name = tokName(mtok) }) orelse
        return self.fail(mtok.start, "unknown model '{s}'", .{self.text(mtok)});
    const model_ix = switch (mstate) {
        .done => |d| d.index,
        .in_flight => return self.fail(mtok.start, "unknown model '{s}'", .{self.text(mtok)}),
    };
    if (self.ctx.interner.keyOf(model_ix) != .model)
        return self.fail(mtok.start, "'{s}' is not a model", .{self.text(mtok)});
    const rtok = c.refs[0];
    const src_file = if (rtok.qualifier == InternPool.Index.none) self.file else (try self.qualifierFile(rtok)) orelse
        return self.fail(rtok.start, "unknown namespace '{s}'", .{self.ctx.interner.stringBytes(rtok.qualifier)});
    switch (try Demand.elaborateFactStatement(self.ctx, self.h, src_file, self.trustedCiteName(c).?, try self.underAmbient(model_ix), self.pool)) {
        .ready => |stmt| if (!self.pool.alphaEq(stmt, goal))
            return self.fail(c.rule.start, "the claim does not match the model transfer of '{s}':\n  claim:      {s}\n  transfer:   {s}", .{ self.text(rtok), try self.renderTerm(goal), try self.renderTerm(stmt) }),
        .suspended => return self.fail(c.rule.start, "internal: model admission not resolved before process (read-pass bug)", .{}),
        .failed => return error.Recover,
    }
}

/// Shape-check `[using theory(I) thm]`: elaborate `thm`'s statement in I's file, under the model
/// this proof runs under (a transfer's claim is in target space), and α-match `goal`.
fn admitImport(self: *Prove, goal: TermId, c: ast.Step.Claim) Error!void {
    const itok = c.schema orelse return self.fail(c.rule.start, "a theory citation requires a theory name: `[using theory(T) thm]`", .{});
    if (c.refs.len != 1) return self.fail(c.rule.start, "`[using theory(I) …]` cites exactly one imported theorem", .{});
    const rtok = c.refs[0];
    const ifile = (try self.importFile(itok)) orelse return self.fail(itok.start, "unknown import '{s}'", .{self.text(itok)});
    // `definition(N)` cites a definition CLAUSE across the import, published under the mangled
    // name `definition{f}{N}` — so re-mangle, exactly as the strict path does. The bare symbol
    // names a pred/oper, whose decl states no formula, so without this an admitted clause
    // citation failed with "'f' has no stated formula" while strict passed.
    const fname = if (c.definition_arm) |arm|
        self.ctx.interner.definitionClauseName(self.ta(), self.ctx.interner.stringBytes(tokName(rtok)), arm) catch return error.OutOfMemory
    else
        tokName(rtok);
    switch (try Demand.elaborateFactStatement(self.ctx, self.h, ifile, fname, self.model, self.pool)) {
        .ready => |stmt| if (!self.pool.alphaEq(stmt, goal))
            return self.fail(c.rule.start, "the claim does not match imported '{s}.{s}':\n  claim:    {s}\n  imported: {s}", .{ self.text(itok), self.text(rtok), try self.renderTerm(goal), try self.renderTerm(stmt) }),
        .suspended => return self.fail(c.rule.start, "internal: import admission not resolved before process (read-pass bug)", .{}),
        .failed => return error.Recover,
    }
}

fn lowerJustification(self: *Prove, w: *const Walk, e: *Elab, kb: kernel.BlockId, goal: TermId, c: ast.Step.Claim) Error!kernel.Justification {
    // TRUSTED (`--fast <word>`): the step is accelerated — its proof is NOT generated/checked.
    // The word ADMITS the step (its own fast check / an α-match), then we emit `.accelerated`
    // (the kernel checks nothing for it) and RECORD the word (for the summary disclosure). `by`
    // primitives never reach here trusted (trustWord returns null). Publishes nothing; a later
    // strict demand redoes the work.
    if (self.trusted(c)) {
        const schema_transfer = if (self.trustWord(c)) |wd| wd == .model and (try self.transfersSchema(c)) == .yes else false;
        if (!schema_transfer) {
            try self.admit(w, e, goal, c);
            // RECORD the cited steps: `.accelerated` keeps only the tactic name, so without
            // this the use-all-facts walk cannot see what an admitted accelerant consumed and
            // reports its refs dead — an error strict never gives. Refs that do not resolve to
            // a step (a block, a fact name) are skipped: the admitted step is not being
            // checked here, and strict is what diagnoses a bad ref.
            return .{ .accelerated = c.rule.name };
        }
    }
    // An ACCELERANT (`using <accel> …`) lowers to a schema_instance over its generated
    // synthetic schema (the instance was demanded + proven in the read pass).
    if (c.kind == .using and isAccelerant(c.rule.name)) return self.lowerUsing(w, e, kb, goal, c);
    // Otherwise the rule word dispatches by its RESERVED StrId (integer comparison — no
    // strcmp past parsing); a non-rule word here is a typo.
    const kind = InternPool.RuleStr.of(c.rule.name) orelse {
        return self.fail(c.rule.start, "unsupported by the demand prover: '{s}'", .{self.text(c.rule)});
    };
    switch (kind) {
        // `instantiation` resolves a SCHEMA (not a kernel rule) — the instance fact was
        // demanded (racked + proven) in the read pass; look it up, copyIn its formula, and
        // emit the kernel schema_instance justification (peels premises against `c.refs`).
        .instantiation => return self.lowerInstantiate(w, e, kb, goal, c),
        // `using model(M) src.thm` transfers a source theorem: the transferred fact was
        // demanded (proved in namespace (M, src_file)) in the read pass; cite it.
        .model => return self.lowerModel(w, kb, goal, c),
        // `using theory(I) thm` cites an imported theorem across the file boundary — the
        // explicit accelerant seam (the read pass demanded `thm` in I's namespace); cite it.
        .theory => return self.lowerImport(c),
        else => {},
    }
    const wants_args: usize = switch (kind) {
        .apply_at => if (c.args.len == 0) 1 else c.args.len,
        .witness => 1,
        else => 0,
    };
    if (c.args.len != wants_args) {
        return self.fail(c.rule.start, "'{s}' expects {d} argument(s), got {d}", .{
            self.text(c.rule), wants_args, c.args.len,
        });
    }
    switch (kind) {
        .instantiation, .model, .theory => unreachable, // dispatched above
        // `[by definition p]` / `[by definition(N) f]` — cite a clause axiom a definition
        // block emitted. The fact is found by RE-MANGLING (symbol, arm), never by search:
        // the parser published it under `definition{<name>}{<arm>}`, a spelling no source
        // identifier can have. `(N)` is zero-indexed and selects a function's clause; a
        // predicate has one clause and is cited bare (arm 0).
        .definition => {
            try self.wantRefs(c, 1);
            const rtok = c.refs[0];
            const arm: usize = if (c.schema) |a| blk: {
                const txt = self.text(a);
                break :blk std.fmt.parseInt(usize, txt, 10) catch {
                    return self.fail(a.start, "`[by definition(N) …]` takes a clause NUMBER (zero-indexed); got '{s}'", .{txt});
                };
            } else 0;
            const mangled_id = self.ctx.interner.definitionClauseName(self.ta(), self.text(rtok), arm) catch return error.OutOfMemory;
            var lookup = rtok;
            lookup.name = mangled_id;
            const stmt = self.resolveFactRef(lookup) catch |err| switch (err) {
                error.Recover => return self.fail(rtok.start, "'{s}' has no definition clause {d} (a definition block publishes one clause per arm, numbered from 0)", .{ self.text(rtok), arm }),
                else => return err,
            };
            const clause = try self.pool.copyIn(self.ctx.interner, self.ctx.interner.keyOf(stmt).fact.formula);
            if (!self.pool.alphaEq(clause, goal)) {
                const universal = self.model == InternPool.Index.none or self.model == .universe;
                const weakened = if (universal) null else try self.emitWeakening(kb, rtok.start, stmt, clause, goal);
                if (weakened) |just| return just;
                if (try self.citeDefinitionInstance(kb, rtok, arm, stmt, clause, goal)) |just| return just;
            }
            return self.citeOrWeaken(kb, rtok.start, stmt, goal);
        },
        .axiom, .theorem, .cite => {
            try self.wantRefs(c, 1);
            // `cite` names a fact in THIS proof's namespace. A fact from another file crosses
            // through `[using theory(I) thm]` — written by hand or generated by an accelerant —
            // so a qualified ref here is refused, not resolved.
            if (c.refs[0].qualifier != InternPool.Index.none)
                return self.fail(c.refs[0].start, "a fact from another file is cited with `[using theory({s}) {s}]`, not `[by cite {s}.{s}]`", .{
                    self.ctx.interner.stringBytes(c.refs[0].qualifier),
                    self.ctx.interner.stringBytes(tokName(c.refs[0])),
                    self.ctx.interner.stringBytes(c.refs[0].qualifier),
                    self.ctx.interner.stringBytes(tokName(c.refs[0])),
                });
            const stmt = try self.resolveFactRef(c.refs[0]);
            const loc = c.refs[0].start;
            return self.citeOrWeaken(kb, loc, stmt, goal);
        },
        .hypothesis, .predicate => {
            try self.wantRefs(c, 1);
            const bref = try self.resolveBlockRef(w, c.refs[0]);
            // GUARD-ARITY PROJECTION. A `[by predicate <fix>]` (or `[by hypothesis]` on a
            // refined `fix`) claims the binder's guard. Under a GUARDED MODEL TRANSFER whose
            // target sort refines a base that is ITSELF refined, the binder's guard is the
            // CONJUNCTION of every qualifier on the chain, while the source proof — written
            // against its own single-qualifier sort — claims one conjunct. The claim is still
            // true, so project: and_elim down the conjunction to the claimed conjunct.
            //
            // Without this a source theory can only be modeled onto a sort whose base is
            // UNIVERSAL, which is why `std/group/subgroup.b4m` would not transfer onto `Perm`
            // (= `Fn where invertible`): `Sub = Grp where inSubgroup` has one qualifier,
            // `Perm where inAlternating` has two.
            if (try self.projectBlockGuard(kb, bref, goal)) |j| return j;
            return .{ .hypothesis = bref };
        },
        .modus_ponens => {
            try self.wantRefs(c, 2);
            return .{ .modus_ponens = .{
                .implication = try self.resolveStepRef(w, c.refs[0]),
                .antecedent = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
        .discharge => {
            try self.wantRefs(c, 1);
            return .{ .discharge = try self.resolveBlockRef(w, c.refs[0]) };
        },
        .generalize => {
            try self.wantRefs(c, 1);
            return .{ .generalize = try self.resolveBlockRef(w, c.refs[0]) };
        },
        .apply_at => {
            try self.wantRefs(c, 1);
            const start = try self.resolveStepRef(w, c.refs[0]);
            var cur_formula = self.low_steps.items[@intFromEnum(start.id)].formula;
            // Build the elim+discharge chain as a list of ops, each producing a formula from the
            // PREVIOUS step: an `elim` opens a `∀` at an arg; a `discharge` strips a leaked
            // refined-sort guard (`guard(t) -> …`, from a `∀x:H` stored `∀x; guard(x) -> …`) via
            // modus_ponens against a proof of the guard. A multi-guard / nested-binder sort leaks a
            // CHAIN of guards interleaved with binders — strip each before opening the next binder,
            // and any trailing guards after the last. FLUSH emits all but the last op as synthetics
            // and returns the last as the claim's justification (no reiterate rule exists).
            const Op = union(enum) {
                elim: struct { arg: TermId, loc: u32 },
                discharge: struct { guard: kernel.SRef, result: TermId, loc: u32 },
            };
            var ops: std.ArrayList(Op) = .empty;

            // strip leading guards off cur_formula, appending discharge ops; stops at a non-`->`
            // head, at the goal, or at a leading `->` whose antecedent isn't a dischargeable guard.
            const stripGuards = struct {
                fn run(s: *Prove, b: kernel.BlockId, g: TermId, cf: *TermId, list: *std.ArrayList(Op), loc: u32) Error!void {
                    while (true) {
                        const n = s.pool.get(cf.*);
                        if (s.pool.alphaEq(cf.*, g)) return;
                        if (n != .bin or n.bin.op != .implies) return;
                        const gstep = (try s.emitDischargeStep(b, loc, n.bin.lhs)) orelse {
                            try s.unmetModelGuard(n.bin.lhs);
                            return;
                        };
                        try list.append(s.ctx.arena, .{ .discharge = .{ .guard = gstep, .result = n.bin.rhs, .loc = loc } });
                        cf.* = n.bin.rhs;
                    }
                }
            }.run;

            for (c.args) |arg_expr| {
                const aloc = Elab.exprLoc(arg_expr);
                try stripGuards(self, kb, goal, &cur_formula, &ops, aloc);
                const node = self.pool.get(cur_formula);
                if (node != .quant or node.quant.q != .forall) {
                    return self.fail(aloc, "apply_at: '{s}' is not universally quantified here", .{try self.renderTerm(cur_formula)});
                }
                const arg = (try e.elaborateExpr(arg_expr)).id;
                try ops.append(self.ta(), .{ .elim = .{ .arg = arg, .loc = aloc } });
                cur_formula = try self.pool.open(node.quant.body, arg);
            }
            const last_loc = Elab.exprLoc(c.args[c.args.len - 1]);
            try stripGuards(self, kb, goal, &cur_formula, &ops, last_loc);

            // FLUSH: emit ops[0..n-1] as synthetics; the last op's justification is the claim's.
            std.debug.assert(ops.items.len > 0);
            var cur = start;
            var cur_f = self.low_steps.items[@intFromEnum(start.id)].formula;
            for (ops.items, 0..) |op, i| {
                const result: TermId, const just: kernel.Justification = switch (op) {
                    .elim => |el| .{ try self.pool.open(self.pool.get(cur_f).quant.body, el.arg), .{ .apply_at = .{ .step = cur, .with = el.arg, .with_loc = el.loc } } },
                    .discharge => |d| .{ d.result, .{ .modus_ponens = .{ .implication = cur, .antecedent = d.guard } } },
                };
                if (i == ops.items.len - 1) return just;
                cur = try self.emitSynthetic(kb, switch (op) {
                    .elim => |el| el.loc,
                    .discharge => |d| d.loc,
                }, result, just);
                cur_f = result;
            }
            unreachable; // ops is non-empty; the last iteration returns
        },
        .witness => {
            try self.wantRefs(c, 1);
            const arg = try e.elaborateExpr(c.args[0]);
            const aloc = Elab.exprLoc(c.args[0]);
            var step = try self.resolveStepRef(w, c.refs[0]);
            // RELATIVIZED ∃ (model transfer): the goal `∃x; good(x) and P(x)` opens at the witness
            // to `good(w) and P(w)`, but the cited step provides only `P(w)`. Re-conjoin the guard:
            // discharge `good(w)` (source 2b — the witness's own unpack carries it) and both it
            // onto the step, so witness witnesses the full relativized body.
            const gnode = self.pool.get(goal);
            if (gnode == .quant and gnode.quant.q == .exists) {
                const body = try self.pool.open(gnode.quant.body, arg.id);
                const bn = self.pool.get(body);
                const step_f = self.low_steps.items[@intFromEnum(step.id)].formula;
                if (bn == .bin and bn.bin.op == .and_op and !self.pool.alphaEq(step_f, body) and self.pool.alphaEq(bn.bin.rhs, step_f)) {
                    if (try self.emitDischargeStep(kb, aloc, bn.bin.lhs)) |g_step| {
                        step = try self.emitSynthetic(kb, aloc, body, .{ .both = .{ .left = g_step, .right = step } });
                    }
                }
            }
            return .{ .witness = .{
                .step = step,
                .witness = arg.id,
                .witness_loc = aloc,
            } };
        },
        .unpacked => {
            try self.wantRefs(c, 1);
            return .{ .unpacked = try self.resolveBlockRef(w, c.refs[0]) };
        },
        .both => {
            try self.wantRefs(c, 2);
            if (self.isBiconditionalShape(goal)) {
                return self.fail(c.rule.start, "this goal is a biconditional '(X -> Y) and (Y -> X)' — use `make_equivalence` (which is the same rule, named for what it proves)", .{});
            }
            return .{ .both = .{
                .left = try self.resolveStepRef(w, c.refs[0]),
                .right = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
        .and_lhs => {
            try self.wantRefs(c, 1);
            return .{ .and_lhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .and_rhs => {
            try self.wantRefs(c, 1);
            return .{ .and_rhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .make_equivalence => {
            try self.wantRefs(c, 2);
            if (!self.isBiconditionalShape(goal)) {
                return self.fail(c.rule.start, "make_equivalence's goal must be a biconditional (from `P iff Q`); this goal is not of the form '(X -> Y) and (Y -> X)' — did you mean `both`?", .{});
            }
            return .{ .both = .{
                .left = try self.resolveStepRef(w, c.refs[0]),
                .right = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
        .equiv_forward => {
            try self.wantRefs(c, 1);
            return .{ .and_lhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .equiv_converse => {
            try self.wantRefs(c, 1);
            return .{ .and_rhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .either_lhs => {
            try self.wantRefs(c, 1);
            return .{ .either_lhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .either_rhs => {
            try self.wantRefs(c, 1);
            return .{ .either_rhs = try self.resolveStepRef(w, c.refs[0]) };
        },
        .common_conclusion => {
            try self.wantRefs(c, 3);
            return .{ .common_conclusion = .{
                .disj = try self.resolveStepRef(w, c.refs[0]),
                .left = try self.resolveBlockRef(w, c.refs[1]),
                .right = try self.resolveBlockRef(w, c.refs[2]),
            } };
        },
        .contradiction => {
            try self.wantRefs(c, 3);
            return .{ .contradiction = .{
                .block = try self.resolveBlockRef(w, c.refs[0]),
                .s1 = try self.resolveStepRef(w, c.refs[1]),
                .s2 = try self.resolveStepRef(w, c.refs[2]),
            } };
        },
        .ex_falso => {
            try self.wantRefs(c, 2);
            return .{ .ex_falso = .{
                .s1 = try self.resolveStepRef(w, c.refs[0]),
                .s2 = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
        .double_negation => {
            try self.wantRefs(c, 1);
            return .{ .double_negation = try self.resolveStepRef(w, c.refs[0]) };
        },
        .reflexivity => {
            try self.wantRefs(c, 0);
            return .reflexivity;
        },
        .symmetry => {
            try self.wantRefs(c, 1);
            return .{ .symmetry = try self.resolveStepRef(w, c.refs[0]) };
        },
        .rewrite => {
            // ONE REF = CONGRUENCE. `[by rewrite EQ]` on a claim `lhs = rhs` means "the target
            // is this claim's own reflexive instance": synthesize `lhs = lhs` by reflexivity
            // and rewrite in THAT. Hand-rolling it costs two steps, the first of which asserts
            // nothing — 265 of std's 376 `reflexivity` steps exist only to serve a following
            // `rewrite`. The TWO-ref form stays: rewriting inside an ALREADY-PROVED fact is a
            // different move.
            if (c.refs.len == 1) {
                const gnode = self.pool.get(goal);
                if (gnode != .eq)
                    return self.fail(c.rule.start, "one-ref 'rewrite' proves a congruence, so the claim must be an equation; got '{s}'", .{try self.renderTerm(goal)});
                const refl = try self.pool.add(.{ .eq = .{ .lhs = gnode.eq.lhs, .rhs = gnode.eq.lhs } });
                const target = try self.emitSynthetic(kb, c.rule.start, refl, .reflexivity);
                return .{ .rewrite = .{
                    .equation = try self.resolveStepRef(w, c.refs[0]),
                    .target = target,
                } };
            }
            try self.wantRefs(c, 2);
            return .{ .rewrite = .{
                .equation = try self.resolveStepRef(w, c.refs[0]),
                .target = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
        .equiv_rewrite => {
            try self.wantRefs(c, 2);
            return .{ .equiv_rewrite = .{
                .biconditional = try self.resolveStepRef(w, c.refs[0]),
                .target = try self.resolveStepRef(w, c.refs[1]),
            } };
        },
    }
}

// -- conclusion ------------------------------------------------------------------------

/// `Model@theorem` when this proof is a model TRANSFER, else empty (an ordinary proof needs
/// no prefix). The model's own name comes off its `.model` Item's home file + name.
fn transferLabel(self: *Prove) []const u8 {
    if (self.model == InternPool.Index.none or self.model == .universe) return "";
    const key = self.self_key orelse return "";
    // A model Item carries no name (it is structural); the NAME lives in IdentKV, in the
    // universe namespace of the file the model was declared in (`home`). Scan that namespace
    // for the entry bound to this model Index. A composed model (a nested transfer) has no
    // declared name — fall back to the theorem alone rather than printing `model#7`.
    const home = self.ctx.interner.keyOf(self.model).model.home;
    const thm = self.ctx.interner.stringBytes(key.name);
    if (home != InternPool.Index.none) {
        const home_ns = self.ctx.interner.namespace(.universe, home) catch return thm;
        if (self.ctx.idents.nameOf(self.ctx.io, home_ns, self.model)) |n| {
            return std.fmt.allocPrint(self.ctx.arena, "{s}@{s}", .{ self.ctx.interner.stringBytes(n), thm }) catch thm;
        }
    }
    return thm;
}

/// The prefix a diagnostic writes before `entity` to say where it was declared: the name the
/// model's home file imports that file under, else the name this proof's file does, else the
/// file's path. Null for an entity no namespace declared.
fn entityPrefix(ctx: *anyopaque, entity: InternPool.Index) ?[]const u8 {
    const self: *Prove = @ptrCast(@alignCast(ctx));
    const interner = self.ctx.interner;
    const home = self.ctx.idents.homeOf(self.ctx.io, entity) orelse return null;
    const file = interner.keyOf(home.namespace).namespace.file;
    const model_home: InternPool.Index = if (self.model == .universe) InternPool.Index.none else interner.keyOf(self.model).model.home;
    for ([_]InternPool.Index{ model_home, self.step_file }) |importer| {
        if (importer == InternPool.Index.none or importer == file) continue;
        const ns = interner.namespace(.universe, importer) catch continue;
        if (self.ctx.idents.importNameFor(self.ctx.io, ns, file)) |n| return interner.stringBytes(n);
    }
    return interner.stringBytes(interner.keyOf(file).file.path);
}

/// Walk done: seal the root, kernel-check the whole lowering against `goal`, then the
/// use-all-facts pass (unless --draft). True iff the theorem is established.
pub fn finish(self: *Prove, goal: TermId, goal_loc: u32) Allocator.Error!bool {
    self.low_blocks.items[0].last_step = @intCast(self.low_steps.items.len);
    var k: kernel.Kernel = .{
        // The kernel's working memory is this task's: its result is a bool, and a rejection is
        // copied into the sink's own storage. On `ctx.arena` its scratch was never reclaimed.
        .arena = self.taskArena(),
        .pool = self.pool,
        .interner = self.ctx.interner,
        .sink = self.ctx.sink,
        // a rejection's offset indexes THIS proof's file, not the demander's
        .file = self.diagFile(),
        // Under a MODEL this proof is a TRANSFER: it re-proves a source theorem with every
        // global redirected through the overlay, so its claims are in TARGET terms while any
        // fact the model does not map is still in SOURCE terms. Label every rejection
        // `Model@theorem` so that is visible — without it the reader sees two formulas in
        // different vocabularies, in a file they did not write, with nothing naming the model.
        .context = self.transferLabel(),
        .note = self.ctx.modelStackNote(self.ctx.arena, self.model) orelse "",
        .namer = .{ .ctx = self, .prefixOf = entityPrefix },
    };
    const proven = try k.check(.{ .steps = self.low_steps.items, .blocks = self.low_blocks.items }, goal, goal_loc);
    if (!proven) return false;
    // The use-all-facts check is a lint over a COMPLETE citation graph, so it is STRICT-ONLY.
    //
    // Some steps are used ONLY WHEN A CERTIFICATE IS GENERATED. A proved step TEACHES its
    // formula to the rest of its block (`teachAll`), and a later guard obligation can be
    // discharged from it with NO citation in the source: `refForKnown` finds the taught fact
    // and appends that step to `known.reachable`, which is what marks it used (see the
    // `reachable` seeding in `checkAllStepsUsed`). That append happens while BUILDING the
    // certificate. Skip the certificate and the edge never forms, so a step the author wired
    // correctly looks dead.
    //
    // Gating on `admitted.count() == 0` was not enough: it made the lint fire or not depending
    // on which tactics a proof happened to use, so the same dead step was caught in a
    // `by`-only proof and missed in one using `specialize`. Keying it on the file's trust set
    // instead makes the rule one sentence — `--fast` does not dead-check — and preserves the
    // invariant that `--fast` never reports an error strict does not.
    if (!self.ctx.verify.draft and self.ctx.verify.trusted.count() == 0) {
        if (!try self.checkAllStepsUsed()) return false;
    }
    return true;
}

// -- use-all-facts reachability (ported from the eager pass) ---------------------------

fn checkAllStepsUsed(self: *Prove) Allocator.Error!bool {
    const steps = self.low_steps.items;
    const blocks = self.low_blocks.items;
    if (steps.len == 0) return true;
    const arena = self.ta(); // reachability scratch: bitmap + worklist, local to this call
    const reached = try arena.alloc(bool, steps.len);
    @memset(reached, false);
    const lastStepOf = struct {
        fn f(bs: []const kernel.Block, b: kernel.BlockId) ?u32 {
            const blk = bs[@intFromEnum(b)];
            if (blk.last_step > blk.first_step) return blk.last_step - 1;
            return null;
        }
    }.f;
    var seed: ?u32 = null;
    {
        var it: usize = steps.len;
        while (it > 0) {
            it -= 1;
            if (@intFromEnum(steps[it].block) == 0) {
                seed = @intCast(it);
                break;
            }
        }
    }
    const start = seed orelse return true;
    var work: std.ArrayList(u32) = .empty;
    try work.append(arena, start);
    reached[start] = true;
    for (self.known.reachable.items) |di| try mark(reached, &work, arena, di);
    while (work.pop()) |si| {
        {
            var b: ?kernel.BlockId = steps[si].block;
            while (b) |bid| {
                const blk = blocks[@intFromEnum(bid)];
                if (blk.kind == .unpack) try mark(reached, &work, arena, @intFromEnum(blk.kind.unpack.source.id));
                b = blk.parent;
            }
        }
        switch (steps[si].just) {
            .modus_ponens => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.implication.id));
                try mark(reached, &work, arena, @intFromEnum(r.antecedent.id));
            },
            .apply_at => |r| try mark(reached, &work, arena, @intFromEnum(r.step.id)),
            .witness => |r| try mark(reached, &work, arena, @intFromEnum(r.step.id)),
            .both => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.left.id));
                try mark(reached, &work, arena, @intFromEnum(r.right.id));
            },
            .and_lhs, .and_rhs, .either_lhs, .either_rhs, .double_negation, .symmetry => |sr| try mark(reached, &work, arena, @intFromEnum(sr.id)),
            .rewrite => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.equation.id));
                try mark(reached, &work, arena, @intFromEnum(r.target.id));
            },
            .equiv_rewrite => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.biconditional.id));
                try mark(reached, &work, arena, @intFromEnum(r.target.id));
            },
            .ex_falso => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.s1.id));
                try mark(reached, &work, arena, @intFromEnum(r.s2.id));
            },
            .contradiction => |r| {
                if (lastStepOf(blocks, r.block.id)) |ls| try mark(reached, &work, arena, ls);
                try mark(reached, &work, arena, @intFromEnum(r.s1.id));
                try mark(reached, &work, arena, @intFromEnum(r.s2.id));
            },
            .common_conclusion => |r| {
                try mark(reached, &work, arena, @intFromEnum(r.disj.id));
                if (lastStepOf(blocks, r.left.id)) |ls| try mark(reached, &work, arena, ls);
                if (lastStepOf(blocks, r.right.id)) |ls| try mark(reached, &work, arena, ls);
            },
            .discharge, .generalize, .unpacked => |b| {
                if (lastStepOf(blocks, b.id)) |ls| try mark(reached, &work, arena, ls);
            },
            .hypothesis => {},
            .schema_instance => |r| for (r.premises) |p| try mark(reached, &work, arena, @intFromEnum(p.id)),
            .cite_ref, .reflexivity, .accelerated => {},
        }
    }
    var any_dead = false;
    for (steps, 0..) |s, i| {
        if (reached[i]) continue;
        const label = self.ctx.interner.stringBytes(s.label);
        if (std.mem.indexOfScalar(u8, label, '#') != null) continue; // synthetic
        self.ctx.sink.add(self.diagFile(), s.loc, "unused fact: step '{s}' is never used — no later step or the conclusion cites it (a proof must use every fact it introduces; use --draft while filling in a proof)", .{label}) catch return error.OutOfMemory;
        any_dead = true;
    }
    return !any_dead;
}

fn mark(reached: []bool, work: *std.ArrayList(u32), arena: Allocator, id: u32) Allocator.Error!void {
    if (id >= reached.len or reached[id]) return;
    reached[id] = true;
    try work.append(arena, id);
}

// --- tests ----------------------------------------------------------------------------

const testing = std.testing;

test "freshNamedAt: a binder's name is keyed to its SOURCE OFFSET, independent of the mint counter" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const p = try Prove.init(rig.ctx, rig.h, testrig.Rig.source, rig.file, rig.ns);

    // Mint at one offset, then bump the counter the way intervening `fix`es and accelerant
    // labels do, then mint at the SAME offset again. The two names must agree: a binder's
    // identity is its source site, not how much of the proof preceded it.
    //
    // This is the defect this test exists for. With `freshNamed` the two mints differed
    // (measured `a#2` vs `a#4` on a real proof), and that name reaches `Schema.instanceHash`
    // via `hashTerm`'s name-bytes branch — so one written instantiation minted two instances
    // and the prover proved it twice.
    const before = try p.freshNamedAt("a", 617);
    _ = try p.freshNamed("spacer");
    _ = try p.freshNamed("spacer");
    const after = try p.freshNamedAt("a", 617);
    try testing.expectEqual(before, after);
    try testing.expectEqualStrings("a#617", p.ctx.interner.stringBytes(before));

    // and a DIFFERENT offset is a different binder — load-bearing, not incidental. An instance
    // keyed on an eigenvar names THAT variable in its statement, so two proofs binding
    // different variables need two instances; collapsing them broke std/group/subgroup.b4m on the
    // second reverted attempt at this fix.
    const elsewhere = try p.freshNamedAt("a", 1660);
    try testing.expect(before != elsewhere);

    // `freshNamed` itself must still move with the counter — synthetic binders rely on it,
    // because an accelerant stamps one shared loc for a whole generated proof.
    const synth_first = try p.freshNamed("q");
    const synth_second = try p.freshNamed("q");
    try testing.expect(synth_first != synth_second);
}
