//! Elab — walk-side EXPRESSION ELABORATION (Step 8, W4): an `ast.Expr` becomes a
//! scratchpad `term.Pool` term, with names resolved the DEMAND way and sorts/symbols
//! carried as POOL `Index`es. See memory `provetask-step-walk-design`.
//!
//! RESOLUTION ORDER for a name in an expression:
//!   1. expression-local binders (quantifier binders bound during THIS elaboration —
//!      innermost wins; they close into de Bruijn indices),
//!   2. proof-local binders (the Walk's LocalIdentKV: fix eigenvariables, unpack
//!      witnesses — elaborate as the binder's hygienic fvar at its sort),
//!   3. global identifiers via IdentKV `lookup` — the READ PASS already ran, so every
//!      global this expression references is `done`; an absent/in-flight entry here is
//!      diagnosed (defensively) as unresolved, not fetched.
//! Qualified `ns.name` resolves the import first (IdentKV, must be `done`), then the
//! base in the imported namespace.
//!
//! POOL-NATIVE SORTS: terms built here carry pool `Index`es in their `fvar.sort` /
//! `app.sym` fields (cast into the distinct `SortId`/`SymId` enums). `prop_sort` is the
//! pool's reserved Prop (`Index.prop`); at the demand flip `term.SortId.prop` renumbers
//! to the same value and the two spellings collapse.
//!
//! GUARDED OPERS (`requires`): a call to a guarded oper emits its precondition — the stored
//! guard term with the param fvars (`#gN`) substituted by the actual args — as a proof obligation
//! into `tccs`, exactly as a refined param sort does (Step 3c). The guard was reified over `#gN`
//! fvars by FetchTask `reifyGuard`; here `emitGuardObligation` copies + substitutes it.
//!
//! NOT YET SUPPORTED (diagnosed, proof goes red; later layers/phases): lambdas (schema arguments
//! — schemas are unsupported wholesale).

const std = @import("std");
const scratch_arenas = @import("../../scratch.zig");
const Allocator = std.mem.Allocator;
const ast = @import("../../ast.zig");
const lexer = @import("../../lexer.zig");
const InternPool = @import("../../InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("../../term.zig");
const SortId = term.SortId;
const TermId = term.TermId;
const Diagnostics = @import("../../diagnostics.zig");
const IdentKV = @import("../../IdentKV.zig");
const FactKV = @import("../../FactKV.zig");
const Walk = @import("Walk.zig");
const Schema = @import("Schema.zig");
const Context = @import("../../Context.zig");
const kernel = @import("../../kernel.zig");
const print = @import("../../print.zig");

const Elab = @This();

pub const Error = error{ Recover, OutOfMemory };
pub const Typed = struct { id: TermId, sort: SortId };
/// KNOWN PROPOSITIONS — the obligation-discharge table (memory `obligation-discharge-by-
/// identity`). A proposition enters when it is TAUGHT: a binder's refinement guard at a
/// `fix`/`unpack`, an `assume`'s hypothesis, every proved step's formula, a refined-RESULT
/// function's closure fact. A guarded application's REQUIRED proposition (`inH(arg)` for a refined
/// param sort, the substituted precondition of a `requires` oper) is then LOOKED UP by canonical
/// identity (the proof pool is hash-consed: alpha-equal ⇔ same id) — never searched for by
/// content. Visibility is block-structured: an entry taught in block `b` is visible to a use in `b`
/// or any block nested in it; steps precede uses by construction (a step teaches after it is
/// appended). The teaching step is recorded so use-all-facts sees it consumed (`reachable`).
pub const Known = struct {
    /// the driving proof's kernel blocks (parent links), for the ancestor-or-self visibility test
    blocks: *const std.ArrayList(kernel.Block),
    entries: std.ArrayList(Teach) = .empty,
    /// proposition id -> its most recent entry (entries chain backwards via `next`)
    index: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    /// every (proposition, block) pair taught, for `visible`
    taught_in: std.AutoHashMapUnmanaged(struct { prop: TermId, block: kernel.BlockId }, void) = .empty,
    /// step indices a lookup consumed (use-all-facts reachability roots)
    reachable: std.ArrayList(u32) = .empty,
    /// set by a failed lookup; the driver rejects the step after its formula is elaborated
    missed: bool = false,
    /// THE EXPORT OF A CHECKED CONCLUSION IS CHECKED. A `discharge` or `generalize` step
    /// restates its block's concluding step under the block's hypothesis or binder, and that
    /// step already met its guards where it stood — under the hypothesis, at an arbitrary
    /// binder. So while a closing step elaborates, `closing` is the concluding step's index and
    /// the guards it met (`step_met`) are met again (`guardLookup`). Never a citation source —
    /// a kernel step cannot reach into a closed block — so `lookup`, which `refForKnown` cites
    /// through, does not see them.
    closing: ?u32 = null,
    /// the guards the step being elaborated met from this table
    met: std.ArrayList(TermId) = .empty,
    /// step index -> the guards it met (a block's concluding step's, read when it is closed)
    step_met: std.AutoHashMapUnmanaged(u32, []const TermId) = .empty,
    /// kernel block -> the index of its latest step so far (at closing time, its conclusion)
    block_last: std.AutoHashMapUnmanaged(kernel.BlockId, u32) = .empty,
    /// Blocks in which a proposition and its negation are both known. There `ex_falso` proves
    /// anything, every guard included, so every guard is met (`guardLookup`) — which is what
    /// lets a vacuous case conclude a term whose guard the contradiction never states.
    contradictory: std.AutoHashMapUnmanaged(kernel.BlockId, void) = .empty,
    /// the failed lookups of the current step, for the driver to SETTLE: under a model
    /// transfer the model's nominated dischargers may derive one (a closure fact instantiated
    /// for the term, deterministically from the nomination — `Prove.settleMisses`); what remains
    /// is diagnosed there as `unproved obligation`.
    misses: std.ArrayList(Miss) = .empty,

    pub const Teach = struct { prop: TermId, block: kernel.BlockId, step: ?u32, next: ?u32 };
    pub const Miss = struct { prop: TermId, loc: u32 };

    pub fn teach(self: *Known, arena: Allocator, prop: TermId, block: kernel.BlockId, step: ?u32) Allocator.Error!void {
        const idx: u32 = @intCast(self.entries.items.len);
        const gop = try self.index.getOrPut(arena, prop);
        try self.entries.append(arena, .{ .prop = prop, .block = block, .step = step, .next = if (gop.found_existing) gop.value_ptr.* else null });
        gop.value_ptr.* = idx;
        try self.taught_in.put(arena, .{ .prop = prop, .block = block }, {});
    }

    /// Is `prop` visible in block `kb`? One probe per ancestor of `kb`. `lookup` walks the
    /// prop's whole chain of teaching blocks on a miss, which is what a contradiction test
    /// mostly gets, and the chains of a large proof's common facts run to thousands.
    pub fn visible(self: *const Known, prop: TermId, kb: kernel.BlockId) bool {
        var cur: ?kernel.BlockId = kb;
        while (cur) |c| : (cur = self.blocks.items[@intFromEnum(c)].parent) {
            if (self.taught_in.contains(.{ .prop = prop, .block = c })) return true;
        }
        return false;
    }

    /// The visible entry teaching `prop` for a use in block `kb`, if any.
    pub fn lookup(self: *const Known, prop: TermId, kb: kernel.BlockId) ?Teach {
        return self.lookupFrom(self.index.get(prop), kb);
    }

    /// `lookup` resumed at entry `start` of a proposition's chain of teachers (a `Teach.next`).
    pub fn lookupFrom(self: *const Known, start: ?u32, kb: kernel.BlockId) ?Teach {
        var cur = start;
        while (cur) |i| {
            const t = self.entries.items[i];
            if (self.ancestorOrSelf(t.block, kb)) return t;
            cur = t.next;
        }
        return null;
    }

    /// `lookup`, or else a guard the concluding step of the block being closed already met.
    pub fn guardLookup(self: *const Known, prop: TermId, kb: kernel.BlockId) ?Teach {
        if (self.lookup(prop, kb)) |t| return t;
        if (self.closing) |closing| if (self.step_met.get(closing)) |met| {
            if (std.mem.indexOfScalar(TermId, met, prop) != null) return .{ .prop = prop, .block = kb, .step = closing, .next = null };
        };
        var cur: ?kernel.BlockId = kb;
        while (cur) |c| : (cur = self.blocks.items[@intFromEnum(c)].parent) {
            if (self.contradictory.contains(c)) return .{ .prop = prop, .block = kb, .step = null, .next = null };
        }
        return null;
    }

    fn ancestorOrSelf(self: *const Known, a: kernel.BlockId, b: kernel.BlockId) bool {
        var cur: ?kernel.BlockId = b;
        while (cur) |c| {
            if (c == a) return true;
            cur = self.blocks.items[@intFromEnum(c)].parent;
        }
        return false;
    }
};

/// THE PROPOSITION MARKER. `Prop` is NOT a sort — a sort is a domain of individuals, something
/// a binder ranges over and a `oper` returns, and propositions are none of those (the kernel
/// already agrees: `kernel.sortOfTerm` rejects a proposition by NODE KIND and never consults a
/// Prop sort). But the elaborator computes and compares sorts bottom-up, and a proposition has
/// to flow through that same channel, so it travels as a reserved SortId value that matches no
/// real sort. `Index.none` is the pool's absent marker, which is exactly what this is.
pub const prop_sort: SortId = @enumFromInt(@intFromEnum(InternPool.Index.none));

arena: Allocator,
io: std.Io,
/// the owning Context — read-only here (the macro-expansion pass that once ran through Elab
/// now runs BEFORE elaboration, over the AST; see Engine/Expand).
ctx: *Context,
interner: *InternPool,
idents: *IdentKV,
/// the task's term SCRATCHPAD — every term this elaboration builds lives here
scratch: *term.Pool,
sink: *Diagnostics.Sink,
source: []const u8,
/// proof-local binders (fix/unpack) resolve through the walk
walk: *const Walk,
/// the proving file's universe namespace — bare globals resolve here
ns: InternPool.Index,
/// hygienic fresh-name counter, owned by the driving task (proof-unique names)
fresh_counter: *u32,
/// SCHEMA PARAMS in scope while elaborating a schema body/steps (param name -> bound arg);
/// null in ordinary proofs. Consulted BEFORE the global lookup in name/call position: a
/// value param resolves to its term, a generator param BETA-REDUCES at a call. Set by the
/// instance ProveTask (post-init) on the Elab it uses for the schema body/steps.
schema_args: ?*const Schema.SchemaArgs = null,
/// MODEL this elaboration resolves THROUGH (Step 13): when set, every global identifier
/// resolved here is filtered `interner.applyModel(model, source)` — so proving a source
/// theorem in model M's namespace remaps `op`→`add` etc. Null (`.universe` at the call
/// site) in an ordinary proof = identity. Set by the model ProveTask on its Elab.
model: InternPool.Index = .universe,
/// the file this elaboration's offsets index; null = the one its namespace is built over
step_file: ?InternPool.Index = null,
/// SOURCE SPACE: this Elab builds the un-remapped term of a formula whose proof runs under a
/// model transfer (`model` is the universe here; the driving Prove's is not). Proof-local
/// binders were bound in TARGET space (their fvar sort is the model's image), so in this mode
/// a local resolves at its recorded SOURCE sort (`BinderInfo.source_sort`) — otherwise a
/// source symbol's parameter (`Src`) would be checked against a target-sorted fvar (`Tgt`).
/// Set by `Prove.sourceElab`; the accelerant producers' inputs are built this way.
source_space: bool = false,
/// The driving Prove's known-proposition table (see `Known`) and the block a use in this
/// elaboration sits in. Null `known` = obligations not checked (a source-space pass, a throwaway
/// sort-resolution Elab, the read pass — the process pass re-elaborates and checks).
known: ?*Known = null,
known_block: kernel.BlockId = @enumFromInt(0),
/// FORMULA-LOCAL knowledge: an antecedent `P -> …` teaches its consequent, `P and …` its right
/// conjunct. Pushed when the scope opens, popped when it closes — no relativization of anything.
/// (A binder teaches nothing: a proposition about a bound element is never owed, see
/// `requireKnown`.)
local_known: std.ArrayList(TermId) = .empty,
/// STATEMENT (goal) phase: elaborating a fact's STATED formula rather than a proof step. A
/// statement is a CLAIM and carries no obligation of either kind (a `requires` precondition or a
/// refined-sort argument guard): the proof step that writes the guarded term owes its guard
/// there, where something can teach it — a stated law over a bound element (`∀k: NonNeg;
/// … sumUpTo(s, succ(k)) …`) has nothing that could teach `nonneg(succ(k))` at statement level.
/// (User ruling 2026-09-13: "only the proof steps carry the guards".)
in_statement: bool = false,

/// DEFINITION-CLAUSE phase: the symbol a clause defines (its local name), or null. A definition has
/// no proof, so its clause is the one place a guarded application in its body can be owed: every
/// `requires` guard and refined-sort argument there must follow from the clause itself: a refined
/// parameter, an antecedent or left conjunct (a `when` condition), or the defined symbol's own
/// guard, which its head application teaches (`definition_known`) rather than owes.
defining: ?StrId = null,
defining_head_seen: bool = false,
definition_known: std.ArrayList(TermId) = .empty,

/// expression-local binders (quantifiers), innermost last; transient per elaboration
scope: std.ArrayList(ScopeEntry) = .empty,

const ScopeEntry = struct { name: StrId, sort: SortId, fvar: StrId };

pub fn init(
    arena: Allocator,
    io: std.Io,
    ctx: *Context,
    interner: *InternPool,
    idents: *IdentKV,
    scratch: *term.Pool,
    sink: *Diagnostics.Sink,
    source: []const u8,
    walk: *const Walk,
    ns: InternPool.Index,
    fresh_counter: *u32,
) Elab {
    return .{
        .arena = arena,
        .io = io,
        .ctx = ctx,
        .interner = interner,
        .idents = idents,
        .scratch = scratch,
        .sink = sink,
        .source = source,
        .walk = walk,
        .ns = ns,
        .fresh_counter = fresh_counter,
    };
}

/// Elaborate to any sort. Callers wanting a proposition wrap with `requireProp`.
///
/// DE-RECURSIFIED (task #92): the surface-expression spine (`.binary`, `.not`, `.quant`) is
/// walked by an EXPLICIT heap work-stack so a pathologically deep nesting (e.g. `not not …`,
/// long `and`-chains, deep quantifier prefixes) cannot overflow the C stack. Each `Frame` is a
/// "what to do next" continuation; a parallel `results` stack holds finished `Typed` values in
/// post-order. Leaf forms (`.name`/`.call`/`.lambda`) dispatch directly.
///
/// NOTE ON `.call` ARGS: `elaborateCall` still elaborates each argument by a RECURSIVE call
/// into this function (each spins up its own bounded work-stack). Argument nesting therefore
/// still consumes one Zig frame per call-nesting level (`f(f(f(…)))`); the connective/quantifier
/// spine — the dominant deep-nesting driver in practice — is fully iterative. Converting call
/// args too would drag the whole intricate name/macro/schema resolution into the stack; the
/// task explicitly permits leaving `elaborateCall` recursive on args.
pub fn elaborateExpr(self: *Elab, root: *const ast.Expr) Error!Typed {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();

    var frames: std.ArrayList(Frame) = .empty;
    var results: std.ArrayList(Typed) = .empty;
    try frames.append(wa, .{ .elaborate = root });

    while (frames.pop()) |frame| switch (frame) {
        .elaborate => |e| switch (e.*) {
            // leaf forms — resolve directly onto the results stack.
            .name => |tok| try results.append(wa, try self.elaborateName(tok)),
            .call => |c| try results.append(wa, try self.elaborateCall(c)),
            .lambda => |l| return self.fail(l.tok.start, "lambdas (schema arguments) are not supported by the demand prover", .{}),

            .not => |n| {
                // finish AFTER the operand, then push the operand.
                try frames.append(wa, .{ .finish_not = n });
                try frames.append(wa, .{ .elaborate = n.operand });
            },

            .binary => |b| switch (b.op) {
                .equal, .not_equal => {
                    // `=`/`!=`: elaborate lhs THEN rhs (no obligation window), then compare.
                    try frames.append(wa, .{ .finish_eq = b });
                    try frames.append(wa, .{ .elaborate = b.rhs });
                    try frames.append(wa, .{ .elaborate = b.lhs });
                },
                .iff => {
                    // SURFACE SUGAR `P iff Q` → `(P -> Q) and (Q -> P)`. No TCC window (matches
                    // the original: iff snapshots nothing).
                    try frames.append(wa, .{ .finish_iff = b });
                    try frames.append(wa, .{ .elaborate = b.rhs });
                    try frames.append(wa, .{ .elaborate = b.lhs });
                },
                .implies, .and_op, .or_op => {
                    // LHS must FULLY elaborate before the TCC window opens for the RHS. So:
                    // push a mid-frame that (after LHS is on the results stack) opens the
                    // window and pushes the RHS + the finisher. Order on the stack (LIFO):
                    // elaborate(lhs) runs first, then open_binary_rhs.
                    try frames.append(wa, .{ .open_binary_rhs = b });
                    try frames.append(wa, .{ .elaborate = b.lhs });
                },
            },

            .quant => |q| {
                // ENTER: resolve the shared binder sort, compute quals, push scope entries,
                // snapshot the TCC/result-fact windows — then elaborate the body, then LEAVE.
                const refined: SortId = if (q.binders[0].inferred) blk: {
                    // an INFERRED binder (a definition clause's free name; alone in its node):
                    // a name this file declares is that GLOBAL, not a variable — the
                    // quantifier dissolves and the body elaborates in its place. Otherwise it
                    // is a clause variable, sorted by its first use in the body.
                    const bname = try self.localName(q.binders[0].name);
                    if (self.lookupIdent(self.ns, bname) != null) {
                        try frames.append(wa, .{ .require_prop_body = q.body });
                        try frames.append(wa, .{ .elaborate = q.body });
                        continue;
                    }
                    break :blk try self.inferBinderSort(q.body, bname, q.binders[0].name);
                } else try self.resolveBinderSort(q.binders[0]);
                const sort: SortId = @enumFromInt(@intFromEnum(self.interner.carrierOf(@enumFromInt(@intFromEnum(refined)))));
                // A refined binder sort injects its guard. A SYNTHETIC's binder never reaches here
                // refined: its sort token is a stamped carrier Index, and a stamped symbol is final
                // (`resolveSymbolTok`) — so the guards its text already carries are not doubled.
                const quals: []const InternPool.Index = self.interner.qualifiersOf(self.arena, @enumFromInt(@intFromEnum(refined))) catch return error.OutOfMemory;
                const fresh = try self.arena.alloc(StrId, q.binders.len);
                const mark = self.scope.items.len;
                for (q.binders, fresh) |b, *fr| {
                    const bname = try self.localName(b.name);
                    try self.checkNoShadow(bname, b.name);
                    fr.* = try self.freshNamed(bname);
                    try self.scope.append(self.arena, .{ .name = bname, .sort = sort, .fvar = fr.* });
                    if (self.defining != null) {
                        if (try self.conjoinQuals(quals, fr.*, sort)) |guard| try self.definition_known.append(self.arena, guard);
                    }
                }
                try frames.append(wa, .{ .finish_quant = .{
                    .q = q,
                    .sort = sort,
                    .quals = quals,
                    .fresh = fresh,
                    .mark = mark,
                } });
                try frames.append(wa, .{ .require_prop_body = q.body });
                try frames.append(wa, .{ .elaborate = q.body });
            },
        },

        .open_binary_rhs => |b| {
            // LHS is now the TOP of the results stack (fully elaborated). Require prop, open the
            // TCC window, then elaborate the RHS and finish.
            const lhs = try self.requireProp(results.items[results.items.len - 1], b.lhs);
            results.items[results.items.len - 1] = lhs;
            // an antecedent / left conjunct is KNOWN while the rest of the formula elaborates.
            const taught = b.op == .implies or b.op == .and_op;
            if (taught) try self.local_known.append(self.arena, lhs.id);
            try frames.append(wa, .{ .finish_binary = .{ .b = b, .taught = taught } });
            try frames.append(wa, .{ .require_prop_rhs = b.rhs });
            try frames.append(wa, .{ .elaborate = b.rhs });
        },

        .require_prop_rhs => |e| {
            const rhs = try self.requireProp(results.items[results.items.len - 1], e);
            results.items[results.items.len - 1] = rhs;
        },

        .require_prop_body => |e| {
            const body = try self.requireProp(results.items[results.items.len - 1], e);
            results.items[results.items.len - 1] = body;
        },

        .finish_binary => |f| {
            const b = f.b;
            const rhs = results.pop().?;
            const lhs = results.pop().?;
            if (f.taught) _ = self.local_known.pop();
            const op: term.BinOp = switch (b.op) {
                .implies => .implies,
                .and_op => .and_op,
                .or_op => .or_op,
                else => unreachable,
            };
            const id = try self.scratch.add(.{ .bin = .{ .op = op, .lhs = lhs.id, .rhs = rhs.id } });
            try results.append(wa, .{ .id = id, .sort = prop_sort });
        },

        .finish_iff => |b| {
            const rhs = try self.requireProp(results.pop().?, b.rhs);
            const lhs = try self.requireProp(results.pop().?, b.lhs);
            const fwd = try self.scratch.add(.{ .bin = .{ .op = .implies, .lhs = lhs.id, .rhs = rhs.id } });
            const bwd = try self.scratch.add(.{ .bin = .{ .op = .implies, .lhs = rhs.id, .rhs = lhs.id } });
            const id = try self.scratch.add(.{ .bin = .{ .op = .and_op, .lhs = fwd, .rhs = bwd } });
            try results.append(wa, .{ .id = id, .sort = prop_sort });
        },

        .finish_eq => |b| {
            const rhs = results.pop().?;
            const lhs = results.pop().?;
            if (lhs.sort == prop_sort) {
                return self.fail(exprLoc(b.lhs), "'=' compares terms, not propositions", .{});
            }
            // COMPARE CARRIERS, not sort identity. A refined sort and its carrier denote the
            // same individuals (`sort H = G where inH` narrows G by a predicate; it is not a
            // separate domain), so an `H`-sorted term and a `G`-sorted one are comparable. The
            // live case: a refined-RESULT application against a refined BINDER's variable —
            // the binder desugars to a CARRIER-sorted variable plus a guard antecedent, while
            // the application keeps the refined sort, so `comb(E, h) = h` mixes the two.
            // Unrelated sorts still differ at the carrier and are still rejected
            // (`predicated_sort_equation_bad.b4m`).
            const lhs_carrier = self.interner.carrierOf(@enumFromInt(@intFromEnum(lhs.sort)));
            const rhs_carrier = self.interner.carrierOf(@enumFromInt(@intFromEnum(rhs.sort)));
            if (lhs_carrier != rhs_carrier) {
                return self.fail(exprLoc(b.rhs), "expected sort {s}, got {s}", .{
                    try self.sortLabel(lhs.sort, rhs.sort), try self.sortLabel(rhs.sort, lhs.sort),
                });
            }
            const eq = try self.scratch.add(.{ .eq = .{ .lhs = lhs.id, .rhs = rhs.id } });
            const id = if (b.op == .not_equal) try self.scratch.add(.{ .not = eq }) else eq;
            try results.append(wa, .{ .id = id, .sort = prop_sort });
        },

        .finish_not => |n| {
            const inner = try self.requireProp(results.pop().?, n.operand);
            const id = try self.scratch.add(.{ .not = inner.id });
            try results.append(wa, .{ .id = id, .sort = prop_sort });
        },

        .finish_quant => |f| {
            // LEAVE: the body is on the results stack (already require-prop'd). Pop scope, then
            // build the quantifier prefix + relativize the windows exactly as the recursion did.
            const q = f.q;
            const body = results.pop().?;
            self.scope.shrinkRetainingCapacity(f.mark);
            var id = body.id;
            var i = q.binders.len;
            while (i > 0) {
                i -= 1;
                // inject the binder's guard: the CONJUNCTION of its qualifiers (canonical —
                // matches the kernel's guarded-fix generalize derivation and bindProofVar),
                // as a single `guard -> body` (∀) / `guard and body` (∃).
                if (try self.conjoinQuals(f.quals, f.fresh[i], f.sort)) |guard| {
                    const connective: term.BinOp = if (q.q == .forall) .implies else .and_op;
                    id = try self.scratch.add(.{ .bin = .{ .op = connective, .lhs = guard, .rhs = id } });
                }
                id = try self.scratch.close(id, f.fresh[i]);
                id = try self.scratch.add(.{ .quant = .{
                    .q = if (q.q == .forall) .forall else .exists,
                    .sort = f.sort,
                    .hint = tokName(q.binders[i].name),
                    .body = id,
                } });
            }
            try results.append(wa, .{ .id = id, .sort = prop_sort });
        },
    };

    std.debug.assert(results.items.len == 1);
    return results.items[0];
}

/// A work-stack continuation for `elaborateExpr` (de-recursified spine, task #92). Popped LIFO:
/// an `.elaborate` frame decomposes an expr, pushing its finisher THEN its children so children
/// are processed first and their `Typed` results sit on the results stack when the finisher runs.
const Frame = union(enum) {
    /// decompose an expression (leaf → result; compound → push finisher + children).
    elaborate: *const ast.Expr,
    /// LHS of a prop binary is done (top of results); require-prop it, open the RHS TCC window.
    open_binary_rhs: ast.Expr.Binary,
    /// require the top-of-results value to be a proposition (RHS of a binary).
    require_prop_rhs: *const ast.Expr,
    /// require the top-of-results value to be a proposition (quantifier body).
    require_prop_body: *const ast.Expr,
    /// build the prop binary node; pop the LHS from the formula-local knowledge if it taught.
    finish_binary: struct { b: ast.Expr.Binary, taught: bool },
    /// desugar `iff` into `(P->Q) and (Q->P)`.
    finish_iff: ast.Expr.Binary,
    /// build the `eq`/`not eq` node with sort-checks.
    finish_eq: ast.Expr.Binary,
    /// build the `not` node.
    finish_not: @FieldType(ast.Expr, "not"),
    /// LEAVE a quantifier: pop scope, build the binder prefix.
    finish_quant: struct {
        q: @FieldType(ast.Expr, "quant"),
        sort: SortId,
        quals: []const InternPool.Index,
        fresh: []StrId,
        mark: usize,
    },
};

pub fn requireProp(self: *Elab, typed: Typed, e: *const ast.Expr) Error!Typed {
    if (typed.sort != prop_sort) {
        return self.fail(exprLoc(e), "expected a proposition, got a term of sort '{s}'", .{self.sortName(typed.sort)});
    }
    return typed;
}

// -- name resolution -------------------------------------------------------------------

fn elaborateName(self: *Elab, tok: lexer.Token) Error!Typed {
    // a resolved-symbol token is a global by construction — never a local of any kind.
    if (tok.tag == .symbol) return self.elaborateSymRef(tok, self.ns, tok.name);
    if (tok.qualifier != InternPool.Index.none) {
        const target = try self.resolveQualified(tok);
        return self.elaborateSymRef(tok, target.ns, target.base);
    }
    const name = tokName(tok);
    // 1. expression-local quantifier binders (innermost wins)
    var i = self.scope.items.len;
    while (i > 0) {
        i -= 1;
        const entry = self.scope.items[i];
        if (entry.name == name) {
            const id = try self.scratch.add(.{ .fvar = .{ .name = entry.fvar, .sort = entry.sort } });
            return .{ .id = id, .sort = entry.sort };
        }
    }
    // 2. proof-local binders (fix eigenvariables / unpack witnesses)
    if (self.walk.findIdent(name)) |local| {
        // a source-space pass sees the binder at its SOURCE sort (see `source_space`).
        const sort = if (self.source_space) local.info.source_sort else local.info.sort;
        const id = try self.scratch.add(.{ .fvar = .{ .name = local.info.fvar, .sort = sort } });
        return .{ .id = id, .sort = sort };
    }
    // 3. schema parameter (only while elaborating a schema body/steps)
    if (self.schema_args) |sa| if (sa.get(name)) |arg| switch (arg) {
        .value => |v| return .{ .id = v.id, .sort = v.sort },
        // A pred param ALWAYS writes its parens, a nullary one included (`q()`), so NAME
        // position is wrong for either arity — `.call` with zero args handles `q()`.
        .lambda => |lam| return self.fail(tok.start, "schema parameter '{s}' needs its parentheses — write '{s}({s})'", .{
            self.text(tok),
            self.text(tok),
            if (lam.params.len == 0) "" else "…",
        }),
    };
    // 4. global
    return self.elaborateSymRef(tok, self.ns, name);
}

/// A resolved global in NAME position (no written arguments): a constant or a nullary
/// oper/pred applies bare; anything wanting arguments (or that isn't a value) errors.
fn elaborateSymRef(self: *Elab, tok: lexer.Token, ns: InternPool.Index, name: StrId) Error!Typed {
    const sym = self.resolveSymbolTok(tok) orelse self.lookupIdent(ns, name) orelse {
        return self.fail(tok.start, "unknown identifier '{s}'", .{self.text(tok)});
    };
    switch (self.interner.keyOf(sym)) {
        .oper, .pred => |c| {
            const sig = self.interner.keyOf(c.sig).sig;
            if (sig.args.len != 0) {
                return self.fail(tok.start, "'{s}' expects {d} argument(s), got 0", .{ self.text(tok), sig.args.len });
            }
            // A PREDICATE always writes its parens — a nullary proposition is `base()`, never a
            // bare `base`, so that one spelling serves its declaration, its uses, and a schema
            // parameter standing for it. A nullary OPER still applies bare: that is the
            // `const`-shaped zero-arity form, and it is unaffected.
            if (self.interner.keyOf(sym) == .pred) {
                return self.fail(tok.start, "'{s}' is a predicate — write '{s}()'", .{ self.text(tok), self.text(tok) });
            }
            // a nullary guarded oper (guard over globals only, no params) still owes its
            // precondition here; a guarded oper WITH params can't reach name position (the
            // arg-count check above already rejected it).
            try self.emitGuardObligation(c.guard, &.{}, tok.start);
            return self.applyResolved(sym, &.{});
        },
        // a constant is a nullary application — route through applyResolved so a REFINED
        // result sort (`const E: H`) surfaces its closure fact `inH(E)` (Step 3c).
        .constant => return self.applyResolved(sym, &.{}),
        .sort => return self.fail(tok.start, "'{s}' is a sort, not a value", .{self.text(tok)}),
        .import => return self.fail(tok.start, "'{s}' is a namespace, not a value", .{self.text(tok)}),
        else => return self.fail(tok.start, "'{s}' cannot appear in an expression", .{self.text(tok)}),
    }
}

fn elaborateCall(self: *Elab, c: ast.Expr.Call) Error!Typed {
    const dotted = c.callee.tag != .symbol and c.callee.qualifier != InternPool.Index.none;
    const target = if (dotted)
        try self.resolveQualified(c.callee)
    else
        Qualified{ .ns = self.ns, .base = tokName(c.callee) };
    // schema GENERATOR param in call position: beta-reduce (only a bare name is a param).
    if (!dotted) if (self.schema_args) |sa| if (sa.get(target.base)) |arg| switch (arg) {
        .lambda => |lam| return self.applyGeneratorParam(c, lam),
        .value => return self.fail(c.callee.start, "schema parameter '{s}' takes no arguments", .{self.text(c.callee)}),
    };
    const sym = self.resolveSymbolTok(c.callee) orelse self.lookupIdent(target.ns, target.base) orelse {
        return self.fail(c.callee.start, "unknown identifier '{s}'", .{self.text(c.callee)});
    };
    const callable = switch (self.interner.keyOf(sym)) {
        .oper, .pred => |cb| cb,
        else => return self.fail(c.callee.start, "'{s}' is not callable", .{self.text(c.callee)}),
    };
    const sig = self.interner.keyOf(callable.sig).sig;
    if (sig.args.len != c.args.len) {
        return self.fail(c.callee.start, "'{s}' expects {d} argument(s), got {d}", .{
            self.text(c.callee), sig.args.len, c.args.len,
        });
    }
    // the HEAD of a definition clause: the first application of the defined symbol. Its guard and
    // its refined-parameter qualifiers are what a caller owes, so here they are taught, not owed.
    const is_head = !dotted and !self.defining_head_seen and self.defining != null and self.defining.? == target.base;
    if (is_head) self.defining_head_seen = true;
    const arg_ids = try self.arena.alloc(TermId, c.args.len);
    for (c.args, sig.args, arg_ids) |arg, expected_ix, *out| {
        const typed = try self.elaborateExpr(arg);
        // compare at the CARRIER (refined sorts lower before kernel terms)
        const expected: SortId = @enumFromInt(@intFromEnum(self.interner.carrierOf(expected_ix)));
        const actual: SortId = if (typed.sort == prop_sort)
            typed.sort // prop args are rejected by the mismatch below
        else
            @enumFromInt(@intFromEnum(self.interner.carrierOf(@enumFromInt(@intFromEnum(typed.sort)))));
        if (actual != expected) {
            // AN UNMAPPED SYMBOL in a transfer, named rather than left as a type error. The
            // sibling of the undischarged-AXIOM case in `Prove.zig`: there a cited fact
            // arrives in source space, here a called SYMBOL does, because an un-overloaded
            // entity maps to itself. Same test — the model maps the sort we WANTED onto the
            // one we GOT, a pair only the overlay can relate — but the fix is a `:` mapping
            // rather than a `<-` discharge. Composition made this the common case: the
            // callee is often a MIDDLE layer's symbol the outer model never mentioned
            // (an incomplete model discharge reports as a bare sort mismatch).
            if (self.model != InternPool.Index.none and self.model != .universe) {
                const want_img = self.interner.applyModel(self.model, expected_ix);
                if (want_img != expected_ix and
                    @intFromEnum(self.interner.carrierOf(want_img)) == @intFromEnum(self.interner.carrierOf(@enumFromInt(@intFromEnum(typed.sort)))))
                {
                    return self.fail(exprLoc(arg), "'{s}' is not mapped by the model: it still takes '{s}', the model's SOURCE sort, while the proof is in '{s}'. Add its `:` mapping to the model block — a transferred proof may only mention symbols the model interprets.", .{
                        self.text(c.callee), self.sortName(expected), self.sortName(typed.sort),
                    });
                }
            }
            return self.fail(exprLoc(arg), "expected sort {s}, got {s}", .{
                try self.sortLabel(expected, typed.sort), try self.sortLabel(typed.sort, expected),
            });
        }
        // a REFINED param sort demands `inH(arg)` — a proof obligation (Step 3c).
        if (is_head) {
            if (self.interner.isRefined(expected_ix)) {
                const quals = self.interner.qualifiersOf(self.arena, expected_ix) catch return error.OutOfMemory;
                for (quals) |qpred| try self.definition_known.append(self.arena, try self.qualifierApp(qpred, typed.id));
            }
        } else try self.emitArgObligations(expected_ix, typed.id, exprLoc(arg));
        out.* = typed.id;
    }
    // a GUARDED oper demands its (substituted) precondition — the TCC that forbids `div(x, 0)`
    // (mirrors the refined-sort obligation above). Emitted AFTER the args, so a nested guarded
    // arg's obligation is reported before the outer one.
    if (is_head) {
        if (callable.guard != InternPool.no_term) try self.definition_known.append(self.arena, try self.guardProposition(callable.guard, arg_ids));
    } else try self.emitGuardObligation(callable.guard, arg_ids, c.callee.start);
    return self.applyResolved(sym, arg_ids);
}

/// A GUARDED function's precondition, instantiated at a call's actual arguments, is REQUIRED
/// (the obligation that forbids `div(x, 0)`). The stored guard is a term over the hygienic `#gN`
/// param fvars (see FetchTask `reifyGuard`): copy it into the scratchpad, `substFvar` each `#gi`
/// with the corresponding actual arg term (capture-safe — `#` cannot lex, so no userland arg fvar
/// collides), and look the closed result up. No-op for an unguarded oper (`no_term`).
fn emitGuardObligation(self: *Elab, guard: InternPool.TermOff, args: []const TermId, loc: u32) Error!void {
    if (guard == InternPool.no_term) return;
    if (self.known == null) return;
    // a STATEMENT carries no obligation of either kind (user ruling 2026-09-13: a statement is a
    // claim; the proof step that writes the term owes its guard) — same as `emitArgObligations`.
    if (self.in_statement) return;
    try self.requireKnown(try self.guardProposition(guard, args), loc);
}

/// A `requires` guard (a stored term over the hygienic `#gN` param fvars) at actual `args`.
pub fn guardProposition(self: *Elab, guard: InternPool.TermOff, args: []const TermId) Error!TermId {
    var g = self.scratch.copyIn(self.interner, guard) catch return error.OutOfMemory;
    for (args, 0..) |arg, i| {
        const bytes = std.fmt.allocPrint(self.arena, "#g{d}", .{i}) catch return error.OutOfMemory;
        const fv = self.interner.internString(bytes) catch return error.OutOfMemory;
        g = self.scratch.substFvar(g, fv, arg) catch return error.OutOfMemory;
    }
    return g;
}

/// The obligations a TERM owes, appended to `out` (deduplicated by identity, first-seen
/// order): at every application, a refined param's qualifier applied to the arg, and a
/// `requires` guard at the args — for LOCALLY CLOSED subterms only (a proposition over a bound
/// variable belongs to the statement that binds it). Iterative walk; no lookup, no diagnosis —
/// the reading half of `requireKnown`, for a producer that must STATE its synthetic's
/// preconditions (`Prove.wrapObligations`).
pub fn collectObligations(self: *Elab, root: TermId, out: *std.ArrayList(TermId), respect_local: bool) Error!void {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    // each frame carries the FORMULA-LOCAL knowledge on its path (the same rule `requireKnown`
    // applies while elaborating: an antecedent `P -> …` teaches its consequent, `P and …` its
    // right conjunct) — an obligation that formula already discharges is not the caller's.
    const Visit = struct { id: TermId, local: []const TermId };
    var stack: std.ArrayList(Visit) = .empty;
    try stack.append(wa, .{ .id = root, .local = &.{} });
    while (stack.pop()) |f| {
        const node = self.scratch.get(f.id);
        switch (node) {
            .app, .pred => |ap| {
                const callable = switch (self.interner.keyOf(@enumFromInt(@intFromEnum(ap.sym)))) {
                    .oper, .pred => |cb| cb,
                    else => null,
                };
                if (callable) |cb| {
                    const sig = self.interner.keyOf(cb.sig).sig;
                    var all_closed = true;
                    for (ap.args, sig.args) |arg, expected| {
                        const closed = self.scratch.isLocallyClosed(arg);
                        if (!closed) all_closed = false;
                        if (closed and self.interner.isRefined(expected)) {
                            const quals = self.interner.qualifiersOf(self.arena, expected) catch return error.OutOfMemory;
                            // A REFINED-RESULT argument already SATISFIES the qualifier by its
                            // own declaration: `op2(a: H, b: H) => H` asserts `inH(op2(x, y))`,
                            // which is what `applyResolved` surfaces into `known` during an
                            // ordinary elaboration. This pass runs with `known` detached (see
                            // `syntheticObligations`), so without this check the guard is
                            // collected as an obligation the CALL SITE must discharge — and a
                            // caller holding only `inH(x)`/`inH(y)` cannot, since what is owed
                            // is the guard on the COMPOSITE. Before this the same term
                            // checked in a plain step and failed through `specialize`.
                            for (quals) |q| {
                                if (self.argSortSatisfies(arg, q)) continue;
                                try self.appendUnlessLocal(out, f.local, try self.qualifierApp(q, arg));
                            }
                        }
                    }
                    if (cb.guard != InternPool.no_term and all_closed) {
                        try self.appendUnlessLocal(out, f.local, try self.guardProposition(cb.guard, ap.args));
                    }
                }
                for (ap.args) |x| try stack.append(wa, .{ .id = x, .local = f.local });
            },
            .bin => |b| {
                try stack.append(wa, .{ .id = b.lhs, .local = f.local });
                const rhs_local = if (respect_local and (b.op == .implies or b.op == .and_op))
                    try std.mem.concat(wa, TermId, &.{ f.local, &.{b.lhs} })
                else
                    f.local;
                try stack.append(wa, .{ .id = b.rhs, .local = rhs_local });
            },
            .eq => |p| {
                try stack.append(wa, .{ .id = p.lhs, .local = f.local });
                try stack.append(wa, .{ .id = p.rhs, .local = f.local });
            },
            .not => |t| try stack.append(wa, .{ .id = t, .local = f.local }),
            .quant => |q| try stack.append(wa, .{ .id = q.body, .local = f.local }),
            .bvar, .fvar => {},
        }
    }
}

/// Whether `arg`'s own DECLARED result sort is refined by `qual` — i.e. the qualifier holds of
/// `arg` by declaration, so nothing is owed. A oper/const application reads its symbol's result
/// sort; anything else (a bvar, fvar or equation) declares nothing and returns false. The
/// counterpart of the surfacing `applyResolved` does when `known` is attached.
fn argSortSatisfies(self: *const Elab, arg: TermId, qual: InternPool.Index) bool {
    const node = self.scratch.get(arg);
    const sym: InternPool.Index = switch (node) {
        .app => |ap| @enumFromInt(@intFromEnum(ap.sym)),
        else => return false,
    };
    const result = self.interner.symResult(sym);
    if (result == InternPool.Index.none) return false;
    if (!self.interner.isRefined(result)) return false;
    const quals = self.interner.qualifiersOf(self.arena, result) catch return false;
    for (quals) |q| if (q == qual) return true;
    return false;
}

fn appendUnlessLocal(self: *const Elab, out: *std.ArrayList(TermId), local: []const TermId, p: TermId) Allocator.Error!void {
    for (local) |k| if (self.conjunctOf(k, p)) return;
    try appendUnique(self.arena, out, p);
}

fn appendUnique(arena: Allocator, out: *std.ArrayList(TermId), p: TermId) Allocator.Error!void {
    for (out.items) |x| if (x == p) return;
    try out.append(arena, p);
}

/// For a refined param sort, REQUIRE `qpred(arg)` (one per qualifier). No-op for a root param
/// sort or when obligations aren't checked.
fn emitArgObligations(self: *Elab, param_sort: InternPool.Index, arg: TermId, loc: u32) Error!void {
    if (self.known == null) return;
    // a refined-sort argument obligation is NOT enforced in the statement phase (see `in_statement`).
    if (self.in_statement) return;
    if (!self.interner.isRefined(param_sort)) return;
    const quals = self.interner.qualifiersOf(self.arena, param_sort) catch return error.OutOfMemory;
    for (quals) |qpred| try self.requireKnown(try self.qualifierApp(qpred, arg), loc);
}

/// The one discharge: is `prop` KNOWN here? Formula-local knowledge first (identity), then the
/// proof's table from this use's block. A hit through a proved step marks that step reachable;
/// a miss is reported once at the use and flags the driver to reject the step.
/// The members of `root`'s `and`-tree, root included (iterative). A hypothesis makes every
/// conjunct known — and-elimination is structural, not a search.
pub fn conjuncts(self: *Elab, root: TermId, out: *std.ArrayList(TermId)) Allocator.Error!void {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    var stack: std.ArrayList(TermId) = .empty;
    try stack.append(wa, root);
    while (stack.pop()) |cur| {
        try out.append(self.arena, cur);
        const node = self.scratch.get(cur);
        if (node == .bin and node.bin.op == .and_op) {
            try stack.append(wa, node.bin.rhs);
            try stack.append(wa, node.bin.lhs);
        }
    }
}

/// While elaborating a definition clause, `prop` follows from the facts the clause states (the
/// `requires` of the defined symbol, a refined parameter, a `when` condition, the antecedents in
/// front of it) by conjunction elimination and introduction and disjunction introduction: it is a
/// conjunct of one of them, a conjunction whose sides each follow, or a disjunction one of whose
/// sides follows. A clause has no proof step to cite, so it states its guard this way.
fn clauseCovers(self: *const Elab, prop: TermId) bool {
    for (self.definition_known.items) |k| if (self.conjunctOf(k, prop)) return true;
    for (self.local_known.items) |k| if (self.conjunctOf(k, prop)) return true;
    const node = self.scratch.get(prop);
    if (node == .bin and node.bin.op == .and_op) return self.clauseCovers(node.bin.lhs) and self.clauseCovers(node.bin.rhs);
    if (node == .bin and node.bin.op == .or_op) return self.clauseCovers(node.bin.lhs) or self.clauseCovers(node.bin.rhs);
    return false;
}

/// Is `prop` a member of `k`'s `and`-tree (k itself included)?
fn conjunctOf(self: *const Elab, k: TermId, prop: TermId) bool {
    var fb = std.heap.stackFallback(64 * @sizeOf(TermId), self.ctx.gpa);
    const a = fb.get();
    var stack: std.ArrayList(TermId) = .empty;
    defer stack.deinit(a);
    stack.append(a, k) catch return false;
    while (stack.pop()) |cur| {
        if (cur == prop) return true;
        const node = self.scratch.get(cur);
        if (node == .bin and node.bin.op == .and_op) {
            stack.append(a, node.bin.rhs) catch return false;
            stack.append(a, node.bin.lhs) catch return false;
        }
    }
    return false;
}

/// Flip to true to trace every guard-obligation miss (proposition, lookup block, source
/// offset) plus any same-text fact already taught.
const guard_trace = false;

fn requireKnown(self: *Elab, prop: TermId, loc: u32) Error!void {
    const known = self.known orelse return;
    // a proposition about a BOUND element (its subject mentions one of this formula's
    // quantifier binders, still open as a scope fvar while the body elaborates) is not owed:
    // a quantified formula is a CLAIM about all its elements, like a statement (user ruling
    // 2026-09-13); the step that uses a specific element — a `fix`-var, a constant — owes it.
    // A definition clause owes its guards itself, bound elements included (see `defining`).
    if (self.defining == null) {
        for (self.scope.items) |entry| if (self.scratch.occursFree(prop, entry.fvar)) return;
    }
    if (self.defining != null) {
        if (self.clauseCovers(prop)) return;
    } else {
        for (self.local_known.items) |k| if (self.conjunctOf(k, prop)) return;
    }
    if (known.guardLookup(prop, self.known_block)) |t| {
        known.met.append(self.arena, prop) catch return error.OutOfMemory;
        if (t.step) |s| known.reachable.append(self.arena, s) catch return error.OutOfMemory;
        return;
    }
    if (guard_trace) {
        const rendered = self.renderProp(prop) catch "?";
        std.debug.print("[guard-miss] prop={d} '{s}' at kb={d} loc={d} entries={d}\n", .{
            @intFromEnum(prop), rendered, @intFromEnum(self.known_block), loc, known.entries.items.len,
        });
        for (known.entries.items) |t| {
            const r2 = self.renderProp(t.prop) catch "?";
            if (std.mem.eql(u8, r2, rendered))
                std.debug.print("    SAME TEXT taught: prop={d} block={d} step={?d}\n", .{
                    @intFromEnum(t.prop), @intFromEnum(t.block), t.step,
                });
        }
    }
    known.misses.append(self.arena, .{ .prop = prop, .loc = loc }) catch return error.OutOfMemory;
    known.missed = true;
}

/// Render a proposition for a diagnostic.
pub fn renderProp(self: *Elab, prop: TermId) Error![]const u8 {
    return print.render(self.arena, self.scratch, self.interner, prop) catch return error.OutOfMemory;
}

/// Apply a schema GENERATOR param at a call site: elaborate each actual, sort-check against
/// the param's `arg_sorts`, then BETA-REDUCE the kept-free param body — `substFvar` each
/// `params[i]` fvar with the actual. Simultaneous-safe: the param fvars are fresh/distinct
/// hygienic names and the actuals are locally closed, so sequential subst can't capture.
fn applyGeneratorParam(self: *Elab, c: ast.Expr.Call, lam: @FieldType(Schema.SchemaArg, "lambda")) Error!Typed {
    if (c.args.len != lam.arg_sorts.len) {
        return self.fail(c.callee.start, "schema parameter '{s}' expects {d} argument(s), got {d}", .{
            self.text(c.callee), lam.arg_sorts.len, c.args.len,
        });
    }
    var reduced = lam.body;
    for (c.args, lam.arg_sorts, lam.params) |arg, expected_sort, param_fvar| {
        const typed = try self.elaborateExpr(arg);
        const expected: SortId = @enumFromInt(@intFromEnum(self.interner.carrierOf(@enumFromInt(@intFromEnum(expected_sort)))));
        const actual: SortId = if (typed.sort == prop_sort)
            typed.sort
        else
            @enumFromInt(@intFromEnum(self.interner.carrierOf(@enumFromInt(@intFromEnum(typed.sort)))));
        if (actual != expected) {
            return self.fail(exprLoc(arg), "expected sort {s}, got {s}", .{
                try self.sortLabel(expected_sort, typed.sort), try self.sortLabel(typed.sort, expected_sort),
            });
        }
        reduced = try self.scratch.substFvar(reduced, param_fvar, typed.id);
    }
    return .{ .id = reduced, .sort = lam.result_sort };
}

/// Build the app/pred node for a resolved callable symbol; result sort from its sig.
/// A refined RESULT sort SURFACES its closure facts `inH(result)` (an available discharger
/// for later obligations — e.g. `op(h,h): H` lets `f(op(h,h))` type-check).
fn applyResolved(self: *Elab, sym: InternPool.Index, args: []const TermId) Error!Typed {
    const kind: term.AppKind = switch (self.interner.keyOf(sym)) {
        .pred => .pred,
        else => .app,
    };
    const id = try self.scratch.addApp(kind, @enumFromInt(@intFromEnum(sym)), args);
    // A PREDICATE application is a proposition, not a term: it has no result sort to read (its
    // sig's result slot is `Index.none`), and the `.pred` tag computed above is what says so.
    // Only an OPER/CONST application has a sort worth asking for.
    const result: SortId = if (kind == .pred) prop_sort else @enumFromInt(@intFromEnum(self.interner.symResult(sym)));
    // a REFINED result sort TEACHES the application its closure fact `inH(f(…))` — a universal
    // truth about that term, so it is known proof-wide (the root block). A proposition has no
    // result sort, so nothing to teach.
    if (kind != .pred) {
        if (self.known) |known| {
            const result_ix: InternPool.Index = @enumFromInt(@intFromEnum(result));
            if (self.interner.isRefined(result_ix)) {
                const quals = self.interner.qualifiersOf(self.arena, result_ix) catch return error.OutOfMemory;
                for (quals) |qpred| try known.teach(self.arena, try self.qualifierApp(qpred, id), @enumFromInt(0), null);
            }
        }
    }
    return .{ .id = id, .sort = result };
}

/// Resolve a binder's sort to its pool sort Index. A plain binder → the (possibly refined)
/// sort. An INLINE-refined binder `x: S where inH` → an ANONYMOUS refined sort narrowing S
/// by the guard pred (minted fresh, no IdentKV name).
pub fn resolveBinderSort(self: *Elab, b: ast.Binder) Error!SortId {
    const base = try self.resolveSortTok(b.sort);
    // A BINDER ranges over a domain of individuals, and `Prop` is not one — propositions are
    // what you assert ABOUT individuals, never values to quantify over. (That restriction IS
    // first-orderness: a binder's sort must be a term sort, so `forall p: Prop; …` and
    // `forall p: Elem -> Prop; …` are both out of reach, which is why SCHEMAS exist.) `Prop` is
    // legal only as a schema parameter's result, where it names a predicate's shape.
    if (base == prop_sort) {
        return self.fail(b.sort.start, "a binder cannot range over 'Prop': propositions are asserted about individuals, not quantified over (only a schema PARAMETER may be predicate-shaped)", .{});
    }
    const g = b.guard orelse return base;
    const gname = try self.localName(g);
    const gpred = self.resolveSymbolTok(g) orelse self.lookupIdent(self.ns, gname) orelse {
        return self.fail(g.start, "sort refinement '{s}' is not a predicate in scope", .{self.text(g)});
    };
    const carrier = self.interner.carrierOf(@enumFromInt(@intFromEnum(base)));
    const cb = switch (self.interner.keyOf(gpred)) {
        .pred => |c| c,
        else => return self.fail(g.start, "sort refinement '{s}' must be a unary predicate", .{self.text(g)}),
    };
    const sig = self.interner.keyOf(cb.sig).sig;
    if (sig.args.len != 1 or self.interner.carrierOf(sig.args[0]) != carrier) {
        return self.fail(g.start, "sort refinement '{s}' must be a unary predicate over '{s}'", .{ self.text(g), self.text(b.sort) });
    }
    // mint an anonymous refined sort (no IdentKV identity — scratchpad-only interpretation).
    const quals = try self.arena.alloc(InternPool.Index, 1);
    quals[0] = gpred;
    const label = std.fmt.allocPrint(self.arena, "{s} where {s}", .{ self.text(b.sort), self.text(g) }) catch return error.OutOfMemory;
    const nm = self.interner.internString(label) catch return error.OutOfMemory;
    const ix = self.interner.mintSort(.{ .name = nm, .loc = b.sort.start, .refinement = .{ .parent = @enumFromInt(@intFromEnum(base)), .qualifiers = quals } }) catch return error.OutOfMemory;
    return @enumFromInt(@intFromEnum(ix));
}

/// The sort of an inferred clause variable `bname`, read off its FIRST use in `body`: the
/// parameter sort at the argument position it fills in a call to a declared oper/pred (a
/// refined parameter sort refines the variable — the clause then holds under that guard,
/// which is exactly what the call's obligation needs), or, failing that, the result sort of
/// the declared call it is equated with. Iterative walk (task #92), first-appearance order.
fn inferBinderSort(self: *Elab, body: *const ast.Expr, bname: StrId, tok: lexer.Token) Error!SortId {
    var stack: std.ArrayList(*const ast.Expr) = .empty;
    try stack.append(self.arena, body);
    while (stack.pop()) |e| switch (e.*) {
        .name => {},
        .call => |c| {
            if (self.calleeSig(c.callee)) |sig| if (sig.args.len == c.args.len) {
                for (c.args, sig.args) |a, expected| if (isBareName(a, bname)) return @enumFromInt(@intFromEnum(expected));
            };
            var i = c.args.len;
            while (i > 0) {
                i -= 1;
                try stack.append(self.arena, c.args[i]);
            }
        },
        .binary => |b| {
            if (b.op == .equal or b.op == .not_equal) {
                if (isBareName(b.lhs, bname)) if (self.callResultSort(b.rhs)) |s| return s;
                if (isBareName(b.rhs, bname)) if (self.callResultSort(b.lhs)) |s| return s;
            }
            try stack.append(self.arena, b.rhs);
            try stack.append(self.arena, b.lhs);
        },
        .not => |n| try stack.append(self.arena, n.operand),
        .quant => |q| if (!bindsName(q.binders, bname)) try stack.append(self.arena, q.body),
        .lambda => |l| if (!bindsName(l.binders, bname)) try stack.append(self.arena, l.body),
    };
    return self.fail(tok.start, "cannot infer the sort of '{s}': it fills no argument of a declared symbol in this clause (declare it, or use it where its sort is determined)", .{self.text(tok)});
}

fn isBareName(e: *const ast.Expr, name: StrId) bool {
    return e.* == .name and e.name.tag != .symbol and e.name.qualifier == InternPool.Index.none and e.name.name == name;
}

fn bindsName(binders: []const ast.Binder, name: StrId) bool {
    for (binders) |b| if (b.name.name == name) return true;
    return false;
}

/// The signature of a call's callee if it resolves to a declared oper/pred (a schema
/// generator param, an unknown name, or a non-callable yields null — the elaboration proper
/// diagnoses those).
fn calleeSig(self: *Elab, callee: lexer.Token) ?InternPool.Key.Sig {
    const dotted = callee.tag != .symbol and callee.qualifier != InternPool.Index.none;
    const target: Qualified = if (dotted)
        self.resolveQualified(callee) catch return null
    else
        .{ .ns = self.ns, .base = tokName(callee) };
    if (!dotted) if (self.schema_args) |sa| if (sa.get(target.base) != null) return null;
    const sym = self.resolveSymbolTok(callee) orelse self.lookupIdent(target.ns, target.base) orelse return null;
    const callable = switch (self.interner.keyOf(sym)) {
        .oper, .pred => |cb| cb,
        else => return null,
    };
    return self.interner.keyOf(callable.sig).sig;
}

/// The sort an expression's HEAD declares — a call's result sort, or a declared constant's
/// own sort. Used by `inferBinderSort`'s equality rule: `x = succ(n)` pins `x` from `succ`'s
/// result, and `x = ZERO` pins it from `ZERO`'s declaration.
///
/// The constant case was missing, and it is how a `when`-guarded definition block with a
/// `consistency:` declaration failed to elaborate. The synthesized obligation
/// for a guarded/pattern pair conditions a positional binder against the pattern —
/// `arg2 = ZERO` — and with only the call case that binder had nothing to pin it, so the whole
/// block was rejected with a `cannot infer the sort` naming the DEFINED SYMBOL (the positional
/// binder borrows the symbol's token for its span, which is why the diagnostic pointed there
/// rather than at `arg2`).
fn callResultSort(self: *Elab, e: *const ast.Expr) ?SortId {
    switch (e.*) {
        .call => |c| {
            const sig = self.calleeSig(c.callee) orelse return null;
            return @enumFromInt(@intFromEnum(sig.result));
        },
        // a bare name: a declared CONSTANT carries its sort directly (`Key.Constant.sort`),
        // which `calleeSig` cannot report since it only accepts `.oper`/`.pred`. A clause
        // variable resolves to nothing, so the rule simply does not fire for one.
        .name => |n| {
            const sym = self.resolveSymbolTok(n) orelse blk: {
                const dotted = n.tag != .symbol and n.qualifier != InternPool.Index.none;
                const target: Qualified = if (dotted)
                    self.resolveQualified(n) catch return null
                else
                    .{ .ns = self.ns, .base = tokName(n) };
                if (!dotted) if (self.schema_args) |sa| if (sa.get(target.base) != null) return null;
                break :blk self.lookupIdent(target.ns, target.base) orelse return null;
            };
            return switch (self.interner.keyOf(sym)) {
                .constant => |c| @enumFromInt(@intFromEnum(c.sort)),
                else => null,
            };
        },
        else => return null,
    }
}

/// Build the guard proposition for a refinement qualifier at `arg`: an opaque predicate
/// applies (`qpred(arg)`); a macro'd guard (an anonymous `.guard` TERM over `#g0`, see
/// InternPool.Key.Guard) substitutes `arg` for `#g0`.
pub fn qualifierApp(self: *Elab, qual: InternPool.Index, arg: TermId) Error!TermId {
    switch (self.interner.keyOf(qual)) {
        .guard => |g| {
            const t = self.scratch.copyIn(self.interner, g.term) catch return error.OutOfMemory;
            const g0 = self.interner.internString("#g0") catch return error.OutOfMemory;
            return self.scratch.substFvar(t, g0, arg) catch return error.OutOfMemory;
        },
        else => return self.scratch.addApp(.pred, @enumFromInt(@intFromEnum(qual)), &.{arg}),
    }
}

/// The CONJUNCTION of a refined sort's qualifier guards over `fvar` — the CANONICAL
/// relativization guard shape (`inH(v) and inK(v)`, left-fold in declaration order; a single
/// qualifier is just its atom). Matches bindProofVar and the kernel's guarded generalize.
/// Null for an unrefined sort.
fn conjoinQuals(self: *Elab, quals: []const InternPool.Index, fvar: StrId, sort: SortId) Error!?TermId {
    var guard: ?TermId = null;
    for (quals) |qpred| {
        const bound = try self.scratch.add(.{ .fvar = .{ .name = fvar, .sort = sort } });
        const app = try self.qualifierApp(qpred, bound);
        guard = if (guard) |prev| try self.scratch.add(.{ .bin = .{ .op = .and_op, .lhs = prev, .rhs = app } }) else app;
    }
    return guard;
}

pub fn resolveSortTok(self: *Elab, tok: lexer.Token) Error!SortId {
    // `Prop` is the reserved builtin sort (schema generator-param results `P(T)`,
    // etc.) — never a userland-declared/fetched sort. Its name string is reserved, so the
    // check is an integer comparison.
    if (tok.qualifier == InternPool.Index.none and tok.name == InternPool.Index.prop_name) return prop_sort;
    if (self.resolveSymbolTok(tok)) |sym| switch (self.interner.keyOf(sym)) {
        .sort => return @enumFromInt(@intFromEnum(sym)),
        else => return self.fail(tok.start, "'{s}' is not a sort", .{self.text(tok)}),
    };
    const target = if (tok.qualifier != InternPool.Index.none)
        try self.resolveQualified(tok)
    else
        Qualified{ .ns = self.ns, .base = tokName(tok) };
    const sym = self.lookupIdent(target.ns, target.base) orelse {
        return self.fail(tok.start, "unknown sort '{s}'", .{self.text(tok)});
    };
    switch (self.interner.keyOf(sym)) {
        .sort => return @enumFromInt(@intFromEnum(sym)),
        else => return self.fail(tok.start, "'{s}' is not a sort", .{self.text(tok)}),
    }
}

const Qualified = struct { ns: InternPool.Index, base: StrId };

/// A stamped `ns.base` token: the ns must be a `done` import; the base resolves in its
/// namespace. (Multi-level qualification was diagnosed at parse.)
fn resolveQualified(self: *Elab, tok: lexer.Token) Error!Qualified {
    const qtext = self.interner.stringBytes(tok.qualifier);
    const imp = self.lookupIdent(self.ns, tok.qualifier) orelse {
        return self.fail(tok.start, "unknown namespace '{s}'", .{qtext});
    };
    switch (self.interner.keyOf(imp)) {
        .import => |m| return .{ .ns = m.namespace, .base = tokName(tok) },
        else => return self.fail(tok.start, "'{s}' is not a namespace", .{qtext}),
    }
}

/// A `done` IdentKV entry's Index, or null. The read pass ran first, so a live name is
/// expected to be done; absent/in-flight reads as unresolved (diagnosed by callers).
/// The resolved name is filtered through `self.model` BY NAME (`IdentKV.modelImage`; identity
/// for `.universe`), so a model proof remaps source symbols to their targets (Step 13) without
/// an alias mapping leaking onto its siblings or its root.
fn lookupIdent(self: *Elab, ns: InternPool.Index, name: StrId) ?InternPool.Index {
    if (self.idents.lookup(self.io, .{ .namespace = ns, .name = name })) |state| switch (state) {
        // BY NAME, not by Index: a model maps the spellings its block writes, and
        // alias-collapse makes sibling aliases of one origin a single Index (see
        // `IdentKV.modelImage`). The climb follows the alias chain one hop at a time, so a
        // name that aliases a mapped name follows it (`Done.via` is that edge).
        .done => |d| return self.modelImageOf(ns, name, d),
        .in_flight => return null,
    };
    // MODEL-HOME fallback (13e): a transferred proof's re-elaborated synthetics mention
    // TARGET-file symbols (guard preds like `inH`) absent from the source file; they resolve
    // in the model's HOME file (where the model was declared). Mirrors resolveRefs' fallback.
    if (self.model != InternPool.Index.none and self.model != .universe) {
        const home = self.interner.keyOf(self.model).model.home;
        if (home != InternPool.Index.none) {
            const hns = self.interner.namespace(.universe, home) catch return null;
            if (hns != ns) if (self.idents.lookup(self.io, .{ .namespace = hns, .name = name })) |state| switch (state) {
                // a home-file symbol is already in TARGET terms — no applyModel remap.
                .done => |d| return d.index,
                .in_flight => return null,
            };
        }
    }
    return null;
}

/// The model image of a resolved name — the climb lives on IdentKV (`modelImage`), beside the
/// `via` edges it walks.
fn modelImageOf(self: *Elab, ns: InternPool.Index, name: StrId, resolved: IdentKV.Done) InternPool.Index {
    return self.idents.modelImage(self.io, self.model, .{ .namespace = ns, .name = name }, resolved);
}

/// A quantifier binder may not shadow an expression-local, a proof-local, or an
/// ALREADY-FETCHED global. (An unfetched global can slip — nonexistence is unknowable
/// without fetching; a known gap vs the eager checker, acceptable in the red phase.)
///
/// A macro body's binders arrive already renamed to hygienic `name#N` by the expansion
/// pass (Engine/Expand), so they never collide here.
fn checkNoShadow(self: *Elab, name: StrId, tok: lexer.Token) Error!void {
    for (self.scope.items) |entry| {
        if (entry.name == name) {
            return self.fail(tok.start, "'{s}' shadows an enclosing variable; choose a fresh name", .{self.text(tok)});
        }
    }
    if (self.walk.findIdent(name) != null) {
        return self.fail(tok.start, "'{s}' shadows an enclosing variable; choose a fresh name", .{self.text(tok)});
    }
    // The declarations of the proof's OWN file only: `lookupIdent`'s model-home fallback would
    // also see the target file of a model the proof is transferred through, whose names the
    // source proof never wrote — a binder `e` in a transferred group proof is not a shadow of a
    // target file's constant `e`.
    if (self.idents.lookup(self.io, .{ .namespace = self.ns, .name = name })) |state| switch (state) {
        .done => return self.fail(tok.start, "'{s}' shadows a declaration; choose a fresh name", .{self.text(tok)}),
        .in_flight => {},
    };
}

// -- small utilities -------------------------------------------------------------------

/// Mint a hygienic fresh fvar identity: '#' cannot lex, so `#N` never collides with a
/// userland name. Proof-unique via the task-owned counter.
/// A hygienic fresh name with the binder's own stem (`k#7`): unique like `freshName`, but a
/// diagnostic that renders it (an obligation reported inside the binder's scope) shows `k`.
pub fn freshNamed(self: *Elab, stem: StrId) Error!StrId {
    const n = self.fresh_counter.*;
    self.fresh_counter.* += 1;
    const bytes = std.fmt.allocPrint(self.arena, "{s}#{d}", .{ self.interner.stringBytes(stem), n }) catch return error.OutOfMemory;
    return self.interner.internString(bytes) catch return error.OutOfMemory;
}

pub fn freshName(self: *Elab) Error!StrId {
    const n = self.fresh_counter.*;
    self.fresh_counter.* += 1;
    const bytes = std.fmt.allocPrint(self.arena, "#{d}", .{n}) catch return error.OutOfMemory;
    return self.interner.internString(bytes) catch return error.OutOfMemory;
}

fn sortName(self: *const Elab, sort: SortId) []const u8 {
    if (sort == prop_sort) return "Prop";
    return self.interner.sortName(@enumFromInt(@intFromEnum(sort)));
}

/// `sort`, quoted, for a mismatch against `other`; see `Context.sortLabel`.
fn sortLabel(self: *Elab, sort: SortId, other: SortId) Error![]const u8 {
    if (sort == prop_sort or other == prop_sort) return std.fmt.allocPrint(self.arena, "'{s}'", .{self.sortName(sort)});
    return self.ctx.sortLabel(self.arena, @enumFromInt(@intFromEnum(sort)), @enumFromInt(@intFromEnum(other)));
}

/// A stamped token's interned name — the parser stamped every engine-parsed token, so past
/// parsing names are integers, never re-derived from source text.
fn tokName(t: lexer.Token) StrId {
    std.debug.assert(t.name != InternPool.Index.none);
    return t.name;
}

/// A stamped name in a LOCAL-only position (a binder name): a `ns.`-qualified token is
/// rejected — binding only its base name would silently drop the qualifier.
fn localName(self: *Elab, t: lexer.Token) Error!StrId {
    if (t.qualifier != InternPool.Index.none) {
        return self.fail(t.start, "'{s}' cannot be namespace-qualified here", .{self.text(t)});
    }
    return tokName(t);
}

// -- accessors for the schema-instantiation driver (Prove.zig) -------------------------
// These expose the expression-local binder scope + name lookup so the instantiate handler
// can elaborate a lambda ARG's body with its binders in scope (kept-free), reusing this
// Elab's scratchpad + resolution.

pub fn lookupIdentPub(self: *Elab, ns: InternPool.Index, name: StrId) ?InternPool.Index {
    return self.lookupIdent(ns, name);
}

/// A `.symbol` token's identity (see lexer.Token.Tag.symbol), under the ambient model like any
/// resolved name — or EXACT (qualifier `.universe`: the parent-space symbol, no model). Null
/// for an ordinary name token.
pub fn resolveSymbolTok(self: *Elab, tok: lexer.Token) ?InternPool.Index {
    if (tok.tag != .symbol) return null;
    // A MODEL IS APPLIED ONCE PER `using model(M)` CITATION: the cited proof is interpreted as
    // a whole (and cached under `(M, src_file).thm`). Its mapping table is origin → origin and
    // never changes; what varies is which table a name resolution consults. Three kinds of
    // stamped symbol, told apart by the qualifier:
    //   `.universe`   — FINAL. The Index came out of a TERM produced INSIDE that one
    //                   application (an accelerant's synthetic, a guard term): it is already
    //                   interpreted. Applying the model to it again is a second application,
    //                   wrong whenever a model's sources and targets overlap (`set.Element:
    //                   Set` + `set.Set: Collection`; `Thing: Part` with `Part = Thing where
    //                   inPart`).
    //   a NAMESPACE   — a NAME from a macro body, stamped by `Expand` with the namespace it
    //                   resolves in (hygiene: the macro's own file, not the use site). The
    //                   application interprets it here BY NAME, the same as a name written in
    //                   the proof — so a model that moves one spelling of an entity and not
    //                   another sees which one the macro body used.
    //   `.none`       — an Index from a delaborated TERM re-read in source space
    //                   (`Delaborate.run`). No spelling survives a term, so the Index form of
    //                   the model applies; exact whenever the model sends the entity one way.
    if (tok.qualifier == .universe) return tok.name;
    if (tok.qualifier == InternPool.Index.none) return self.interner.applyModel(self.model, tok.name);
    return self.lookupIdent(tok.qualifier, tok.name);
}

/// Current expr-local scope depth — pair with `scopeTruncate` to bracket lambda binders.
pub fn scopeMark(self: *const Elab) usize {
    return self.scope.items.len;
}

pub fn scopeTruncate(self: *Elab, mark: usize) void {
    self.scope.shrinkRetainingCapacity(mark);
}

/// Push an expression-local binder (`name` → the hygienic `fvar` of `sort`), so the lambda
/// body elaborates with it in scope. The instantiate handler keeps these fvars FREE (it
/// does not close them); beta-reduction substitutes them at application.
pub fn pushBinder(self: *Elab, name: StrId, sort: SortId, fvar: StrId) Error!void {
    self.scope.append(self.arena, .{ .name = name, .sort = sort, .fvar = fvar }) catch return error.OutOfMemory;
}

fn text(self: *const Elab, t: lexer.Token) []const u8 {
    // A SYNTHETIC token (accelerant-generated AST) has an empty source span (start == end) but
    // carries the real interned name — render that so a diagnostic on generated code names the
    // identifier instead of an empty slice. Real tokens span their source text.
    if (t.tag == .symbol) return if (t.qualifier == .universe or t.qualifier == InternPool.Index.none)
        self.interner.stringBytes(self.interner.nameOf(t.name))
    else
        self.interner.stringBytes(t.name);
    if (t.start == t.end and t.name != InternPool.Index.none) {
        // a hygienic `name#N` (an expanded macro's binder) renders as the name the author wrote.
        const bytes = self.interner.stringBytes(t.name);
        return bytes[0 .. std.mem.indexOfScalar(u8, bytes, '#') orelse bytes.len];
    }
    return self.source[t.start..t.end];
}

pub fn exprLoc(e: *const ast.Expr) u32 {
    return switch (e.*) {
        .name => |t| t.start,
        .call => |c| c.callee.start,
        .binary => |b| b.tok.start,
        .not => |n| n.tok.start,
        .quant => |q| q.tok.start,
        .lambda => |l| l.tok.start,
    };
}

fn fail(self: *Elab, offset: u32, comptime fmt: []const u8, args: anytype) Error {
    const model = self.interner.keyOf(self.ns).namespace.model;
    if (self.ctx.modelStackNote(self.ctx.arena, model)) |note| {
        self.sink.add(self.diagFile(), offset, fmt ++ "{s}", args ++ .{note}) catch return error.OutOfMemory;
    } else {
        self.sink.add(self.diagFile(), offset, fmt, args) catch return error.OutOfMemory;
    }
    return error.Recover;
}

/// The file this elaboration's offsets index, derived so a diagnostic's file is never ambient state (see diagnostics.zig).
fn diagFile(self: *const Elab) u32 {
    const home = self.step_file orelse self.interner.keyOf(self.ns).namespace.file;
    const fid = self.ctx.fileOf(home) orelse return 0;
    return @intFromEnum(fid);
}

// --- tests ----------------------------------------------------------------------------

const testing = std.testing;
const parser = @import("../../parser.zig");

/// A hand-populated demand world: sort Nat, oper add(Nat,Nat):Nat, pred le(Nat,Nat) —
/// published as `done` IdentKV entries under the fixture file's namespace.
const World = struct {
    arena: Allocator,
    io: std.Io,
    ctx: *Context,
    interner: *InternPool,
    idents: *IdentKV,
    scratch: *term.Pool,
    sink: *Diagnostics.Sink,
    walk: *Walk,
    ns: InternPool.Index,
    fresh: u32 = 0,
    nat: InternPool.Index = undefined,
    add_f: InternPool.Index = undefined,
    le_p: InternPool.Index = undefined,
    /// `pred inH(Nat)`, `sort H = Nat where inH`, `oper shift(h: H): Nat` (a GUARDED param),
    /// `oper mk(n: Nat): H` (a refined RESULT) — the obligation-discharge fixtures.
    inh_p: InternPool.Index = undefined,
    h_sort: InternPool.Index = undefined,
    shift_f: InternPool.Index = undefined,
    mk_f: InternPool.Index = undefined,
    /// A CHAINED refinement whose inner qualifier takes the REFINED parent as its parameter:
    /// `pred inH2(h: H)`, `sort H2 = H where inH2`. `inH2(x)` is only well-formed given
    /// `inH(x)`, so the canonical guard for `H2` must list `inH` FIRST — the dependency order.
    inh2_p: InternPool.Index = undefined,
    h2_sort: InternPool.Index = undefined,

    fn init(arena: Allocator) !*World {
        const w = try arena.create(World);
        const threaded = try arena.create(std.Io.Threaded);
        threaded.* = .init(arena, .{});
        const interner = try arena.create(InternPool);
        interner.* = try .init(arena);
        const idents = try arena.create(IdentKV);
        idents.* = IdentKV.init(interner);
        const scratch = try arena.create(term.Pool);
        scratch.* = term.Pool.init(arena, arena);
        const sink = try arena.create(Diagnostics.Sink);
        sink.* = .init(arena);
        const walk = try arena.create(Walk);
        // a minimal Context for Elab's macro-locator resolution (`declOf`). These tests
        // declare no macros, so its ast_index/pool_file stay empty; only the shared arena/
        // io/interner/sink matter. `facts`/`idents` are embedded-by-value and unused here.
        const ctx = try arena.create(Context);
        ctx.* = .{
            .arena = arena,
            .gpa = arena, // test fixture: arena doubles as the scratch GPA
            .task_backing = arena,
            .io = threaded.io(),
            .sink = sink,
            .interner = interner,
            .facts = FactKV.init(interner),
            .idents = IdentKV.init(interner),
            .read_ctx = null,
            .read_fn = undefined,
            .verify = .{},
            .std_root = "",
        };
        w.* = .{
            .arena = arena,
            .io = threaded.io(),
            .ctx = ctx,
            .interner = interner,
            .idents = idents,
            .scratch = scratch,
            .sink = sink,
            .walk = walk,
            .ns = undefined,
        };
        walk.* = Walk.init(arena, interner, "", sink);

        const file = try interner.intern(.{ .file = .{ .path = try interner.internString("/t/w.b4m") } });
        w.ns = try interner.namespace(.universe, file);

        const nat_name = try interner.internString("Nat");
        w.nat = try idents.publish(w.io, .{ .namespace = w.ns, .name = nat_name }, .{ .sort = .{
            .name = nat_name,
            .loc = 0,
            .refinement = null,
        } });

        const nat2 = [_]InternPool.Index{ w.nat, w.nat };
        const add_sig = try interner.intern(.{ .sig = .{ .result = w.nat, .result_refined = .none, .args = &nat2 } });
        const add_name = try interner.internString("add");
        w.add_f = try idents.publish(w.io, .{ .namespace = w.ns, .name = add_name }, .{ .oper = .{
            .sig = add_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = add_name,
            .loc = 0,
        } });

        const le_sig = try interner.intern(.{ .sig = .{ .result = .none, .result_refined = .none, .args = &nat2 } });
        const le_name = try interner.internString("le");
        w.le_p = try idents.publish(w.io, .{ .namespace = w.ns, .name = le_name }, .{ .pred = .{
            .sig = le_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = le_name,
            .loc = 0,
        } });

        // a global constant `a: Nat`, for tests that need a free term symbol.
        const a_name = try interner.internString("a");
        _ = try idents.publish(w.io, .{ .namespace = w.ns, .name = a_name }, .{ .constant = .{
            .sort = w.nat,
            .name = a_name,
            .loc = 0,
        } });

        // the refinement fixtures: pred inH(Nat); sort H = Nat where inH; shift(h: H): Nat; mk(n: Nat): H.
        const nat1 = [_]InternPool.Index{w.nat};
        const inh_sig = try interner.intern(.{ .sig = .{ .result = .none, .result_refined = .none, .args = &nat1 } });
        const inh_name = try interner.internString("inH");
        w.inh_p = try idents.publish(w.io, .{ .namespace = w.ns, .name = inh_name }, .{ .pred = .{
            .sig = inh_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = inh_name,
            .loc = 0,
        } });
        const h_name = try interner.internString("H");
        const h_quals = try arena.dupe(InternPool.Index, &.{w.inh_p});
        w.h_sort = try idents.publish(w.io, .{ .namespace = w.ns, .name = h_name }, .{ .sort = .{
            .name = h_name,
            .loc = 0,
            .refinement = .{ .parent = w.nat, .qualifiers = h_quals },
        } });
        const h1 = [_]InternPool.Index{w.h_sort};
        const shift_sig = try interner.intern(.{ .sig = .{ .result = w.nat, .result_refined = .none, .args = &h1 } });
        const shift_name = try interner.internString("shift");
        w.shift_f = try idents.publish(w.io, .{ .namespace = w.ns, .name = shift_name }, .{ .oper = .{
            .sig = shift_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = shift_name,
            .loc = 0,
        } });
        const mk_sig = try interner.intern(.{ .sig = .{ .result = w.h_sort, .result_refined = .none, .args = &nat1 } });
        const mk_name = try interner.internString("mk");
        w.mk_f = try idents.publish(w.io, .{ .namespace = w.ns, .name = mk_name }, .{ .oper = .{
            .sig = mk_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = mk_name,
            .loc = 0,
        } });
        // the chain: inH2 over H (a refined PARAMETER), H2 = H where inH2.
        const inh2_sig = try interner.intern(.{ .sig = .{ .result = .none, .result_refined = .none, .args = &h1 } });
        const inh2_name = try interner.internString("inH2");
        w.inh2_p = try idents.publish(w.io, .{ .namespace = w.ns, .name = inh2_name }, .{ .pred = .{
            .sig = inh2_sig,
            .guard = InternPool.no_term,
            .param_names = &.{},
            .name = inh2_name,
            .loc = 0,
        } });
        const h2_name = try interner.internString("H2");
        const h2_quals = try arena.dupe(InternPool.Index, &.{w.inh2_p});
        w.h2_sort = try idents.publish(w.io, .{ .namespace = w.ns, .name = h2_name }, .{ .sort = .{
            .name = h2_name,
            .loc = 0,
            .refinement = .{ .parent = w.h_sort, .qualifiers = h2_quals },
        } });
        return w;
    }

    /// Publish a guarded `div(Nat, Nat): Nat requires le(#g0, #g1)` (the reified guard over
    /// the two param fvars, as FetchTask would).
    fn publishGuardedDiv(w: *World) !void {
        const nat_sort: SortId = @enumFromInt(@intFromEnum(w.nat));
        const g0 = try w.scratch.add(.{ .fvar = .{ .name = try w.interner.internString("#g0"), .sort = nat_sort } });
        const g1 = try w.scratch.add(.{ .fvar = .{ .name = try w.interner.internString("#g1"), .sort = nat_sort } });
        const guard_term = try w.scratch.addApp(.pred, @enumFromInt(@intFromEnum(w.le_p)), &.{ g0, g1 });
        const guard_off = try w.scratch.reify(guard_term, w.interner);
        const nat2 = [_]InternPool.Index{ w.nat, w.nat };
        const div_sig = try w.interner.intern(.{ .sig = .{ .result = w.nat, .result_refined = .none, .args = &nat2 } });
        const div_name = try w.interner.internString("div");
        _ = try w.idents.publish(w.io, .{ .namespace = w.ns, .name = div_name }, .{ .oper = .{
            .sig = div_sig,
            .guard = guard_off,
            .param_names = &.{},
            .name = div_name,
            .loc = 0,
        } });
    }

    /// A fresh known-proposition table over a one-block (root) proof, for tests.
    fn known(w: *World) !*Known {
        const blocks = try w.arena.create(std.ArrayList(kernel.Block));
        blocks.* = .empty;
        try blocks.append(w.arena, .{ .parent = null, .label = try w.interner.internString("proof"), .kind = .root, .first_step = 0, .last_step = 0 });
        const k = try w.arena.create(Known);
        k.* = .{ .blocks = blocks };
        return k;
    }

    /// Elaborate `formula` with obligations CHECKED against `k` (root block); the diagnostics it
    /// raised are left in `w.sink` for the caller to inspect.
    fn checkWith(w: *World, k: *Known, comptime formula: []const u8) !Typed {
        const rig = try w.elabOf(formula);
        rig.elab.known = k;
        const typed = try rig.elab.elaborateExpr(rig.expr);
        try w.settle(rig.elab, k);
        return typed;
    }

    /// What the driver does with the misses Elab recorded and nothing else could settle:
    /// diagnose each as `unproved obligation` (Prove.settleMisses' residue path) and drain them.
    fn settle(w: *World, elab: *Elab, k: *Known) !void {
        for (k.misses.items) |m| {
            try w.sink.add(0, m.loc, "unproved obligation: '{s}'", .{try elab.renderProp(m.prop)});
        }
        k.misses.clearRetainingCapacity();
    }

    fn diagnosticCount(w: *World) usize {
        return w.sink.list.items.len;
    }
    fn lastDiagnostic(w: *World) []const u8 {
        return w.sink.list.items[w.sink.list.items.len - 1].message;
    }

    /// Parse `theorem t: <expr> ...` and hand back the formula expr + an Elab over it.
    fn elabOf(w: *World, comptime formula: []const u8) !struct { elab: *Elab, expr: *const ast.Expr } {
        const source = "theorem t: " ++ formula ++ "\nproof\n  @c |\n    " ++ formula ++ "\n    [by cite ax]\nqed";
        const before = w.sink.list.items.len; // earlier tests' diagnostics may be pending inspection
        var p: parser.Parser = .initInterning(w.arena, source, w.sink, w.interner);
        const parsed = try p.parseFile();
        try testing.expectEqual(before, w.sink.list.items.len);
        const elab = try w.arena.create(Elab);
        elab.* = Elab.init(w.arena, w.io, w.ctx, w.interner, w.idents, w.scratch, w.sink, source, w.walk, w.ns, &w.fresh);
        return .{ .elab = elab, .expr = parsed.decls[0].theorem.local.fact.formula };
    }
};

test "elab: quantified formula — pool-native sorts, de Bruijn closing, prop result" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);

    const rig = try w.elabOf("forall k: Nat; le(add(k, k), k)");
    const typed = try rig.elab.elaborateExpr(rig.expr);
    try testing.expectEqual(Elab.prop_sort, typed.sort);

    // expected shape, built by hand in the same scratchpad: ∀(bvar0): le(add(b0,b0),b0)
    const p = w.scratch;
    const nat_sort: SortId = @enumFromInt(@intFromEnum(w.nat));
    const b0 = try p.add(.{ .bvar = 0 });
    const add_app = try p.addApp(.app, @enumFromInt(@intFromEnum(w.add_f)), &.{ b0, b0 });
    const le_app = try p.addApp(.pred, @enumFromInt(@intFromEnum(w.le_p)), &.{ add_app, b0 });
    const want = try p.add(.{ .quant = .{
        .q = .forall,
        .sort = nat_sort,
        .hint = try w.interner.internString("k"),
        .body = le_app,
    } });
    try testing.expect(p.alphaEq(typed.id, want));
    try testing.expectEqual(@as(usize, 0), w.sink.list.items.len);
}

test "elab: proof-local binder resolves through the Walk's LocalIdentKV" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);

    // seed a proof-local binder `n : Nat` with hygienic fvar "#42" (as a fix-step's
    // process would via pending_binder)
    const nat_sort: SortId = @enumFromInt(@intFromEnum(w.nat));
    const hyg = try w.interner.internString("#42");
    try w.walk.local_idents.append(arena, .{
        .name = try w.interner.internString("n"),
        .block = .root,
        .info = .{ .sort = nat_sort, .fvar = hyg },
    });

    const rig = try w.elabOf("le(n, n)");
    const typed = try rig.elab.elaborateExpr(rig.expr);
    try testing.expectEqual(Elab.prop_sort, typed.sort);

    const p = w.scratch;
    const fv = try p.add(.{ .fvar = .{ .name = hyg, .sort = nat_sort } });
    const want = try p.addApp(.pred, @enumFromInt(@intFromEnum(w.le_p)), &.{ fv, fv });
    try testing.expect(p.alphaEq(typed.id, want));
}

test "elab: sort mismatch and prop-in-'=' diagnose and Recover" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);

    { // an unknown identifier diagnoses (zzz is not published in the World)
        const rig = try w.elabOf("le(zzz, zzz)");
        try testing.expectError(error.Recover, rig.elab.elaborateExpr(rig.expr));
        try testing.expect(w.sink.list.items.len > 0);
        try testing.expect(std.mem.indexOf(u8, w.sink.list.items[0].message, "unknown identifier") != null);
    }
    w.sink.list.clearRetainingCapacity();
    { // '=' on propositions is rejected
        const rig = try w.elabOf("forall k: Nat; le(k, k) = le(k, k)");
        try testing.expectError(error.Recover, rig.elab.elaborateExpr(rig.expr));
        try testing.expect(std.mem.indexOf(u8, w.sink.list.items[0].message, "compares terms") != null);
    }
}

test "elab: a `requires` guard is REQUIRED at the call — unknown is one diagnosis, taught is accepted and consumes the teacher" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    try w.publishGuardedDiv();

    // `div(a, a)` requires `le(a, a)`: nothing taught → exactly ONE diagnosis naming it, and the
    // driver flag set; the elaboration itself still completes (the step is rejected by the driver).
    const k = try w.known();
    const typed = try w.checkWith(k, "le(div(a, a), a)");
    try testing.expectEqual(prop_sort, typed.sort);
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
    try testing.expectEqualStrings("unproved obligation: 'le(a, a)'", w.lastDiagnostic());
    try testing.expect(k.missed);

    // TEACH `le(a, a)` (as a proved step 7 of the root block) → accepted, no new diagnosis, and
    // the teaching step is recorded reachable.
    k.missed = false;
    const a_ix = w.idents.lookup(w.io, .{ .namespace = w.ns, .name = try w.interner.internString("a") }).?.done.index;
    const a_term = try w.scratch.addApp(.app, @enumFromInt(@intFromEnum(a_ix)), &.{});
    const le_a_a = try w.scratch.addApp(.pred, @enumFromInt(@intFromEnum(w.le_p)), &.{ a_term, a_term });
    try k.teach(arena, le_a_a, @enumFromInt(0), 7);
    _ = try w.checkWith(k, "le(div(a, a), a)");
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
    try testing.expect(!k.missed);
    try testing.expectEqualSlices(u32, &.{7}, k.reachable.items);
}

test "elab: a refined param sort requires its qualifier atom for a CLOSED subject; a bound subject is a claim, not owed" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    const k = try w.known();
    // a closed subject with nothing taught: owed, and missed.
    _ = try w.checkWith(k, "le(shift(a), a)");
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
    try testing.expectEqualStrings("unproved obligation: 'inH(a)'", w.lastDiagnostic());
    // a BOUND subject — at H or at Nat — is a quantified claim about every element: never owed.
    _ = try w.checkWith(k, "forall k: H; le(shift(k), k)");
    _ = try w.checkWith(k, "forall k: Nat; le(shift(k), k)");
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
    // …but a closed subject INSIDE a quantifier still is.
    _ = try w.checkWith(k, "forall k: Nat; le(shift(a), k)");
    try testing.expectEqual(@as(usize, 2), w.diagnosticCount());
}

test "elab: an antecedent teaches its consequent only; a left conjunct its right conjunct only" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    const k = try w.known();
    _ = try w.checkWith(k, "inH(a) -> le(shift(a), a)");
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
    _ = try w.checkWith(k, "inH(a) and le(shift(a), a)");
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
    // the other way round nothing is known yet where the use sits.
    _ = try w.checkWith(k, "le(shift(a), a) -> inH(a)");
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
    _ = try w.checkWith(k, "le(shift(a), a) and inH(a)");
    try testing.expectEqual(@as(usize, 2), w.diagnosticCount());
    // an antecedent's knowledge does not leak PAST its implication: `(inH(a) -> P) and Q`.
    _ = try w.checkWith(k, "(inH(a) -> le(a, a)) and le(shift(a), a)");
    try testing.expectEqual(@as(usize, 3), w.diagnosticCount());
    // `or` teaches nothing.
    _ = try w.checkWith(k, "inH(a) or le(shift(a), a)");
    try testing.expectEqual(@as(usize, 4), w.diagnosticCount());
}

test "elab: a CHAINED refinement's canonical guard is in DEPENDENCY order, so its atoms are well-formed on their own" {
    // `pred inH2(h: H)` — the inner qualifier's PARAMETER is the refined parent, so the atom
    // `inH2(x)` owes `inH(x)` by itself. The canonical guard for `H2` must therefore list
    // `inH` FIRST: `and` teaches a left conjunct to its right (asserted by the asymmetry test
    // above), so parent-first makes `inH2(x)` well-formed with nothing else known. Child-first
    // (`inH2(x) and inH(x)`) raises `inH(x)` as an obligation at the left conjunct: through a
    // `specialize`, the instance re-elaborates that guard with the variable FREE and nothing
    // taught, and fails on a guard the formula itself asserts.
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    const k = try w.known();
    // THE SHAPE. `conjoinQuals` is what every quantifier/fix/transfer desugars a refined binder
    // through; over a chain it must put the PARENT's qualifier on the LEFT. (A bound variable
    // would hide a wrong order here — `requireKnown` exempts a proposition about a formula's
    // own binder — so inspect the term rather than elaborate a quantifier over it.)
    const rig = try w.elabOf("le(a, a)");
    const quals = try w.interner.qualifiersOf(arena, w.h2_sort);
    const fv = try w.interner.internString("x#probe");
    const nat_sort: SortId = @enumFromInt(@intFromEnum(w.nat));
    const guard = (try rig.elab.conjoinQuals(quals, fv, nat_sort)).?;
    const gnode = w.scratch.get(guard);
    try testing.expect(gnode == .bin and gnode.bin.op == .and_op);
    const left = w.scratch.get(gnode.bin.lhs);
    const right = w.scratch.get(gnode.bin.rhs);
    try testing.expect(left == .pred and right == .pred);
    try testing.expectEqual(w.inh_p, @as(InternPool.Index, @enumFromInt(@intFromEnum(left.pred.sym))));
    try testing.expectEqual(w.inh2_p, @as(InternPool.Index, @enumFromInt(@intFromEnum(right.pred.sym))));
    // THE CONSEQUENCE. That guard written out in dependency order owes nothing, with the
    // variable a FREE constant and nothing known — the situation a schema instance is in.
    _ = try w.checkWith(k, "inH(a) and inH2(a)");
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
    // written DEPENDENT-FIRST it is still not self-justifying — `inH2(a)` owes `inH(a)` before
    // the right conjunct is reached. Consistent with the asymmetry test: this is the user's
    // ordering, not the canonical one, and it stays rejected.
    _ = try w.checkWith(k, "inH2(a) and inH(a)");
    try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
}

test "elab: a refined RESULT sort teaches the application its closure fact, proof-wide" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    const k = try w.known();
    // `mk(a): H` → `inH(mk(a))` is known → `shift(mk(a))` is fine.
    _ = try w.checkWith(k, "le(shift(mk(a)), a)");
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
    // and it stays known for a LATER elaboration in the same proof (taught at the root block).
    _ = try w.checkWith(k, "le(shift(mk(a)), shift(mk(a)))");
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
}

test "elab: the proof table — a taught COMPOUND is found at another occurrence by identity; visibility is block-structured" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    // root 0, a nested block 1 under it, and a sibling block 2 under it.
    const blocks = try arena.create(std.ArrayList(kernel.Block));
    blocks.* = .empty;
    for ([_]?kernel.BlockId{ null, @enumFromInt(0), @enumFromInt(0) }) |parent| {
        try blocks.append(arena, .{ .parent = parent, .label = try w.interner.internString("b"), .kind = .root, .first_step = 0, .last_step = 0 });
    }
    const k = try arena.create(Known);
    k.* = .{ .blocks = blocks };

    // teach `inH(add(a, a))` INSIDE block 1 (say by a step there).
    const a_ix = w.idents.lookup(w.io, .{ .namespace = w.ns, .name = try w.interner.internString("a") }).?.done.index;
    const a_term = try w.scratch.addApp(.app, @enumFromInt(@intFromEnum(a_ix)), &.{});
    const aa = try w.scratch.addApp(.app, @enumFromInt(@intFromEnum(w.add_f)), &.{ a_term, a_term });
    const inh_aa = try w.scratch.addApp(.pred, @enumFromInt(@intFromEnum(w.inh_p)), &.{aa});
    try k.teach(arena, inh_aa, @enumFromInt(1), 3);

    // a use in block 1 writes `add(a, a)` AFRESH — the hash-consed pool makes it the same term.
    {
        const rig = try w.elabOf("le(shift(add(a, a)), a)");
        rig.elab.known = k;
        rig.elab.known_block = @enumFromInt(1);
        _ = try rig.elab.elaborateExpr(rig.expr);
        try w.settle(rig.elab, k);
        try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
        try testing.expectEqualSlices(u32, &.{3}, k.reachable.items);
    }
    // a use in the SIBLING block 2 does not see block 1's knowledge; nor does the root.
    {
        const rig = try w.elabOf("le(shift(add(a, a)), a)");
        rig.elab.known = k;
        rig.elab.known_block = @enumFromInt(2);
        _ = try rig.elab.elaborateExpr(rig.expr);
        try w.settle(rig.elab, k);
        try testing.expectEqual(@as(usize, 1), w.diagnosticCount());
        try testing.expectEqualStrings("unproved obligation: 'inH(add(a, a))'", w.lastDiagnostic());
    }
    _ = try w.checkWith(k, "le(shift(add(a, a)), a)");
    try testing.expectEqual(@as(usize, 2), w.diagnosticCount());
}

test "elab: collectObligations reads a term's guarded applications — refined params and requires — once each, closed subterms only" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);
    try w.publishGuardedDiv();
    const p = w.scratch;
    const a_ix = w.idents.lookup(w.io, .{ .namespace = w.ns, .name = try w.interner.internString("a") }).?.done.index;
    const a_term = try p.addApp(.app, @enumFromInt(@intFromEnum(a_ix)), &.{});
    const aa = try p.addApp(.app, @enumFromInt(@intFromEnum(w.add_f)), &.{ a_term, a_term });
    const inh_aa = try p.addApp(.pred, @enumFromInt(@intFromEnum(w.inh_p)), &.{aa});
    const le_a_a = try p.addApp(.pred, @enumFromInt(@intFromEnum(w.le_p)), &.{ a_term, a_term });

    // `shift(add(a, a))` twice and `div(a, a)` once: two obligations, in first-seen order.
    const rig = try w.elabOf("le(shift(add(a, a)), div(a, a)) and le(shift(add(a, a)), a)");
    const t = try rig.elab.elaborateExpr(rig.expr); // known == null: nothing checked, nothing taught
    var out: std.ArrayList(TermId) = .empty;
    try rig.elab.collectObligations(t.id, &out, true);
    try testing.expectEqual(@as(usize, 2), out.items.len);
    try testing.expectEqual(inh_aa, out.items[0]);
    try testing.expectEqual(le_a_a, out.items[1]);
    // a left conjunct / antecedent discharges its right side INSIDE the term: not the caller's.
    const rig3 = try w.elabOf("inH(add(a, a)) and le(shift(add(a, a)), a)");
    const t3 = try rig3.elab.elaborateExpr(rig3.expr);
    var out3: std.ArrayList(TermId) = .empty;
    try rig3.elab.collectObligations(t3.id, &out3, true);
    try testing.expectEqual(@as(usize, 0), out3.items.len);
    const rig5 = try w.elabOf("(le(a, a) and inH(add(a, a))) -> le(shift(add(a, a)), a)");
    const t5 = try rig5.elab.elaborateExpr(rig5.expr);
    var out5: std.ArrayList(TermId) = .empty;
    try rig5.elab.collectObligations(t5.id, &out5, true);
    try testing.expectEqual(@as(usize, 0), out5.items.len);
    const rig4 = try w.elabOf("le(shift(add(a, a)), a) and inH(add(a, a))");
    const t4 = try rig4.elab.elaborateExpr(rig4.expr);
    var out4: std.ArrayList(TermId) = .empty;
    try rig4.elab.collectObligations(t4.id, &out4, true);
    try testing.expectEqual(@as(usize, 1), out4.items.len);
    // under a binder the subject is bound: not a term-level obligation.
    const rig2 = try w.elabOf("forall k: Nat; le(shift(k), div(k, k))");
    const t2 = try rig2.elab.elaborateExpr(rig2.expr);
    var out2: std.ArrayList(TermId) = .empty;
    try rig2.elab.collectObligations(t2.id, &out2, true);
    try testing.expectEqual(@as(usize, 0), out2.items.len);
    try testing.expectEqual(@as(usize, 0), w.diagnosticCount());
}

test "elab: pathologically deep spine does not overflow the C stack (task #92)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);

    // Build a ~50k-deep `not not not … le(a,a)` chain of ast.Expr nodes DIRECTLY (bypassing the
    // parser, whose own recursion would overflow first) and elaborate it. Native recursion over
    // this spine would blow the C stack; the work-stack drives it iteratively.
    const depth = 50_000;

    // innermost: `le(a, a)` — a prop leaf.
    const a_tok = lexer.Token{ .tag = .identifier, .start = 0, .end = 0, .name = try w.interner.internString("a") };
    const le_tok = lexer.Token{ .tag = .identifier, .start = 0, .end = 0, .name = try w.interner.internString("le") };
    const a_expr = try ast.createExpr(arena, .elaborate);
    a_expr.* = .{ .name = a_tok };
    const args = try arena.alloc(*const ast.Expr, 2);
    args[0] = a_expr;
    args[1] = a_expr;
    const leaf = try ast.createExpr(arena, .elaborate);
    leaf.* = .{ .call = .{ .callee = le_tok, .args = args } };

    const not_tok = lexer.Token{ .tag = .keyword_not, .start = 0, .end = 0 };
    var cur: *const ast.Expr = leaf;
    var d: usize = 0;
    while (d < depth) : (d += 1) {
        const nxt = try ast.createExpr(arena, .elaborate);
        nxt.* = .{ .not = .{ .tok = not_tok, .operand = cur } };
        cur = nxt;
    }

    var fresh_counter: u32 = 0;
    var e = Elab.init(w.arena, w.io, w.ctx, w.interner, w.idents, w.scratch, w.sink, "", w.walk, w.ns, &fresh_counter);
    const typed = try e.elaborateExpr(cur);
    try testing.expectEqual(Elab.prop_sort, typed.sort);
    try testing.expectEqual(@as(usize, 0), w.sink.list.items.len);
}

// -- delaborate (term -> ast.Expr) round-trips through elaboration -----------------------
// The correctness oracle for `Delaborate`: elaborate a formula to a term, delaborate that
// term back to AST, re-elaborate, and assert the result is alpha-equal to the original.
// Elaboration is the real consumer, so this tests exactly the property that matters — the
// delaborated AST re-elaborates to the same term.

const Delaborate = @import("Delaborate.zig");

/// elaborate `formula` -> T; delaborate T -> AST; re-elaborate -> T'; assert alphaEq(T, T').
fn expectDelaborateRoundTrip(w: *World, comptime formula: []const u8) !void {
    const rig = try w.elabOf(formula);
    const t = try rig.elab.elaborateExpr(rig.expr);
    try testing.expectEqual(@as(usize, 0), w.sink.list.items.len);

    const back = try Delaborate.run(w.arena, w.scratch, w.interner, t.id, 0);
    // a fresh Elab over the same world (new scope), re-elaborating the delaborated AST.
    var fresh_counter: u32 = 0;
    var e2 = Elab.init(w.arena, w.io, w.ctx, w.interner, w.idents, w.scratch, w.sink, "", w.walk, w.ns, &fresh_counter);
    const t2 = try e2.elaborateExpr(back);
    try testing.expectEqual(@as(usize, 0), w.sink.list.items.len);
    try testing.expect(w.scratch.alphaEq(t.id, t2.id));
}

test "delaborate: round-trips atoms, applications, connectives, comparisons, quantifiers" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const w = try World.init(arena);

    // a nested application under a predicate
    try expectDelaborateRoundTrip(w, "le(add(a, a), a)");
    // boolean connectives (and / or / implies), mixed + nested
    try expectDelaborateRoundTrip(w, "(le(a, a) and le(a, a)) -> le(a, a)");
    try expectDelaborateRoundTrip(w, "le(a, a) or (le(a, a) -> le(a, a))");
    // equality and its `!=` (not(eq)) sugar
    try expectDelaborateRoundTrip(w, "a = a");
    try expectDelaborateRoundTrip(w, "a != a");
    // a plain `not`
    try expectDelaborateRoundTrip(w, "not le(a, a)");
    // quantifiers: single, and NESTED (the b1/b2 fresh-binder + de Bruijn structure)
    try expectDelaborateRoundTrip(w, "forall k: Nat; le(k, k)");
    try expectDelaborateRoundTrip(w, "forall m: Nat; forall n: Nat; le(add(m, n), m) -> le(n, m)");
    // a quantifier whose body mixes a bound var with a free global constant symbol
    try expectDelaborateRoundTrip(w, "forall k: Nat; le(add(k, a), a)");
}
