//! The `disequality_symmetry` accelerated tactic — a struct that is one variant of
//! `Accelerants.Tactic`. See `Accelerants.zig` for the three-phase contract it implements.
//!
//! `[using disequality_symmetry premise]` turns `x != y` into `y != x`. Symmetry of EQUALITY is a
//! kernel rule, as an equality axiom; symmetry of DISEQUALITY is derived from it, and the kernel
//! keeps to the axioms, so the derivation lives here and the kernel checks what it emits.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const InternPool = @import("../InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("../term.zig");
const TermId = term.TermId;
const Engine = @import("../Engine.zig");
const Walk = @import("../Engine/ProveTask/Walk.zig");
const Elab = @import("../Engine/ProveTask/Elab.zig");
const Schema = @import("../Engine/ProveTask/Schema.zig");
const Accelerants = @import("../Accelerants.zig");
const Site = @import("Site.zig");
const Error = Site.Error;
const common = @import("common.zig");

pub const schema_slot: Accelerants.SchemaSlot = .none;
/// the cited premise is the antecedent when it is a LOCAL step; a GLOBAL fact is cited
/// inside the certificate instead (so the word reads a fact or a step alike)
pub const premise_shape: Accelerants.PremiseShape = .local_refs_kept;
/// `Claim.args` name LEMMAS (not value terms): the word takes none
pub const lemma_args = false;

/// The two sides of a disequation `not (x = y)`, or null for any other shape.
pub const Sides = struct { lhs: TermId, rhs: TermId };

pub fn readPremise(pool: *const term.Pool, premise: TermId) ?Sides {
    const outer = pool.get(premise);
    if (outer != .not) return null;
    const inner = pool.get(outer.not);
    if (inner != .eq) return null;
    return .{ .lhs = inner.eq.lhs, .rhs = inner.eq.rhs };
}

/// `not (y = x)` for the premise `not (x = y)`.
fn flipped(pool: *term.Pool, s: Sides) Allocator.Error!TermId {
    return pool.add(.{ .not = try pool.add(.{ .eq = .{ .lhs = s.rhs, .rhs = s.lhs } }) });
}

/// Phase 1: nothing beyond the cited premise, which the scaffolding demands from the consts above.
pub fn read(self: @This(), site: *Site, w: *const Walk, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    _ = self;
    _ = site;
    _ = w;
    _ = c;
    return null;
}

pub fn decide(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!void {
    return common.decideFused(self, site, w, e, goal, c);
}

pub fn certify(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    _ = self;
    _ = e;
    return produce(site, w, goal, c);
}

/// THE DECISION is structural and total: the premise must be a disequation and the goal exactly
/// its flip (term ids, so an alpha-comparison). Anything else is refused, identically in
/// `--fast` and strict.
///
/// THE CERTIFICATE is the hand proof: with the premise `x != y` in hand, assume `y = x`, derive
/// `x = y` by `symmetry`, and `contradiction` closes `y != x`. The synthetic schema's body is
/// `premise -> goal` for a local premise (the call site discharges it), or just `goal` when the
/// premise is a global fact, cited inside.
fn produce(site: *Site, w: *const Walk, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    if (c.args.len != 0) return site.fail(c.rule.start, "disequality_symmetry takes no arguments", .{});
    if (c.refs.len != 1) {
        return site.fail(c.rule.start, "disequality_symmetry takes exactly one cited premise, the disequation to flip; got {d}", .{c.refs.len});
    }
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    const ref = c.refs[0];
    const local = ref.qualifier == InternPool.Index.none and w.findStep(Site.tokName(ref)) != null;
    const premise = if (local)
        site.producerPremiseFormula(try site.resolveStepRef(w, ref))
    else
        try common.citedFactFormula(site, ref);

    const sides = readPremise(site.pool, premise) orelse return site.fail(
        c.rule.start,
        "disequality_symmetry: the cited premise '{s}' is not a disequation `x != y`",
        .{try site.renderTerm(premise)},
    );
    const want = try flipped(site.pool, sides);
    if (want != goal) {
        return site.fail(c.rule.start, "disequality_symmetry: the premise '{s}' gives '{s}', but the step claims '{s}'", .{
            try site.renderTerm(premise),
            try site.renderTerm(want),
            try site.renderTerm(goal),
        });
    }

    if (site.admit_mode) {
        site.producer_premise_refs = null;
        site.admit_ok = true;
        return null;
    }

    // abstract the caller's free eigenvariables into schema value params, shared by the premise
    // and the goal, then re-read the sides in param space.
    const abstracted = try common.abstractGoal(site, &b, goal, &.{premise}, &.{});
    const abs = abstracted.abs;
    const goal_p = abstracted.goal_p;
    const premise_p = try common.substFvarsToParams(site, premise, abs);
    const s = readPremise(site.pool, premise_p) orelse return site.fail(c.rule.start, "internal: disequality_symmetry premise unreadable after abstraction", .{});
    const forward = site.pool.get(premise_p).not; // x = y
    const backward = try site.pool.add(.{ .eq = .{ .lhs = s.rhs, .rhs = s.lhs } }); // y = x

    const blk_label = try site.freshNamed("assume-premise");
    const hyp_label = try site.freshNamed("premise");

    var inner: std.ArrayList(ast.Step) = .empty;
    if (local) {
        try inner.append(site.ctx.arena, try b.claimStep(hyp_label, try b.termExpr(premise_p), .by, try common.internStrRt(site, "hypothesis"), &.{}, try b.oneRef(blk_label)));
    } else {
        try inner.append(site.ctx.arena, try b.citeStep(hyp_label, try b.termExpr(premise_p), ref));
    }
    try emitFlip(site, &b, forward, backward, goal_p, hyp_label, &inner);

    var steps: []ast.Step = undefined;
    var body_prop: TermId = undefined;
    if (local) {
        body_prop = try common.impliesChain(site, goal_p, &.{premise_p});
        steps = try site.ctx.arena.alloc(ast.Step, 2);
        steps[0] = try b.assumeTerm(blk_label, premise_p, inner.items);
        steps[1] = try b.claimStep(try b.intern("conclusion"), try b.termExpr(body_prop), .by, try common.internStrRt(site, "discharge"), &.{}, try b.oneRef(blk_label));
    } else {
        body_prop = goal_p;
        steps = inner.items;
    }

    const hash = Schema.termHash(site.ctx.interner, site.pool, body_prop);
    const name = try b.intern(try std.fmt.allocPrint(site.ctx.arena, "disequality_symmetry{{{x}}}", .{hash}));

    const params = try site.ctx.arena.alloc(ast.SchemaParam, abs.names.len);
    for (abs.names, abs.sorts, params) |pname, sort, *pp| {
        pp.* = .{ .name = b.tok(pname), .kind = .{ .value = b.sortTok(sort) } };
    }

    return .{
        .name = name,
        .decl = .{ .theorem = .{ .local = .{ .fact = .{ .name = b.tok(name), .formula = try b.termExpr(body_prop), .params = params }, .steps = steps } } },
        .args = abs.args,
        .premises = c.refs,
        .seen = b.seen.items,
        .assumed = b.assumed.items,
        .fvar_binds = try common.fvarBinds(site, w, abs),
    };
}

/// With `premise_label` restating `x != y`: `assume y = x { y = x; x = y by symmetry }`, then
/// `contradiction` gives `y != x`.
fn emitFlip(site: *Site, b: *Accelerants.Builder, forward: TermId, backward: TermId, goal: TermId, premise_label: StrId, out: *std.ArrayList(ast.Step)) Error!void {
    const equal_blk = try site.freshNamed("assume-flipped-equal");
    const equal = try site.freshNamed("flipped-equal");
    const unflipped = try site.freshNamed("unflipped-equal");

    var equal_steps: std.ArrayList(ast.Step) = .empty;
    try equal_steps.append(site.ctx.arena, try step(site, b, equal, backward, "hypothesis", &.{equal_blk}));
    try equal_steps.append(site.ctx.arena, try step(site, b, unflipped, forward, "symmetry", &.{equal}));

    try out.append(site.ctx.arena, try b.assumeTerm(equal_blk, backward, equal_steps.items));
    try out.append(site.ctx.arena, try step(site, b, try b.intern("conclusion-flipped"), goal, "contradiction", &.{ equal_blk, unflipped, premise_label }));
}

fn step(site: *Site, b: *Accelerants.Builder, label: StrId, formula: TermId, rule: []const u8, refs: []const StrId) Error!ast.Step {
    const toks = try site.ctx.arena.alloc(@TypeOf(b.tok(.none)), refs.len);
    for (refs, toks) |nm, *t| t.* = b.tok(nm);
    return b.claimStep(label, try b.termExpr(formula), .by, try common.internStrRt(site, rule), &.{}, toks);
}
