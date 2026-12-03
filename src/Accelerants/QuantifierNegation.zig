//! The `quantifier_negation` accelerated tactic — a struct that is one variant of
//! `Accelerants.Tactic`. See `Accelerants.zig` for the three-phase contract it implements.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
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

/// Which of the four De Morgan moves the premise names. The premise is the whole input: each
/// shape licenses exactly one conclusion, so recognizing the premise IS picking the move.
pub const Move = enum {
    /// `not (forall x; B)`  =>  `exists x; not B` — the CLASSICAL one (needs double negation)
    negated_universal,
    /// `not (exists x; B)`  =>  `forall x; not B`
    negated_existential,
    /// `exists x; not B`    =>  `not (forall x; B)`
    witnessed_negation,
    /// `forall x; not B`    =>  `not (exists x; B)`
    universal_negation,
};

/// The premise's shape, decoded: the move it licenses plus the binder it crosses. `body` is the
/// quantifier's body with the binder still BOUND (de Bruijn), as read off the premise — the
/// dual re-quantifies it, so it is never opened here.
pub const Read = struct {
    move: Move,
    sort: term.SortId,
    hint: StrId,
    /// the body as it appears under the premise's binder: `B` for the two negated-quantifier
    /// moves, and ALSO `B` for the two negation-bodied ones (the `not` is stripped)
    body: TermId,
};

/// Decode a premise into the move it licenses, or null if it is none of the four shapes.
pub fn readPremise(pool: *const term.Pool, premise: TermId) ?Read {
    const outer = pool.get(premise);
    // `not (forall x; B)` / `not (exists x; B)`: the negation is OUTSIDE the binder.
    if (outer == .not) {
        const inner = pool.get(outer.not);
        if (inner != .quant) return null;
        return .{
            .move = switch (inner.quant.q) {
                .forall => .negated_universal,
                .exists => .negated_existential,
            },
            .sort = inner.quant.sort,
            .hint = inner.quant.hint,
            .body = inner.quant.body,
        };
    }
    // `exists x; not B` / `forall x; not B`: the negation is INSIDE the binder. A quantifier
    // whose body is not a negation licenses nothing — there is no negation to move.
    if (outer == .quant) {
        const body = pool.get(outer.quant.body);
        if (body != .not) return null;
        return .{
            .move = switch (outer.quant.q) {
                .exists => .witnessed_negation,
                .forall => .universal_negation,
            },
            .sort = outer.quant.sort,
            .hint = outer.quant.hint,
            .body = body.not,
        };
    }
    return null;
}

/// The one conclusion `r` licenses — the goal the call site must have stated. Built by
/// re-quantifying `r.body` on the other side of the negation.
pub fn dualOf(pool: *term.Pool, r: Read) Allocator.Error!TermId {
    const quant = struct {
        fn mk(p: *term.Pool, q: term.Quantifier, sort: term.SortId, hint: StrId, body: TermId) Allocator.Error!TermId {
            return p.add(.{ .quant = .{ .q = q, .sort = sort, .hint = hint, .body = body } });
        }
    }.mk;
    return switch (r.move) {
        // not (forall x; B)  =>  exists x; not B
        .negated_universal => quant(pool, .exists, r.sort, r.hint, try pool.add(.{ .not = r.body })),
        // not (exists x; B)  =>  forall x; not B
        .negated_existential => quant(pool, .forall, r.sort, r.hint, try pool.add(.{ .not = r.body })),
        // exists x; not B  =>  not (forall x; B)
        .witnessed_negation => pool.add(.{ .not = try quant(pool, .forall, r.sort, r.hint, r.body) }),
        // forall x; not B  =>  not (exists x; B)
        .universal_negation => pool.add(.{ .not = try quant(pool, .exists, r.sort, r.hint, r.body) }),
    };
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
    return produceQuantifierNegation(site, w, e, goal, c);
}

/// `[using quantifier_negation premise]` — move a negation across a quantifier. THE PREMISE
/// PICKS THE MOVE: each of the four shapes licenses exactly one conclusion, so the decision
/// reads the premise, computes that conclusion, and checks the GOAL IS IT (term ids, so an
/// alpha-comparison). Both halves must match — an unrecognised premise and a goal that is not
/// the dual are both refused, identically in `--fast` and strict, since the decision is total:
/// it never admits a move it could not certify.
///
/// The certificate is then mechanical, one skeleton per move. Three are constructive; the
/// classical `not (forall …) -> exists …` needs the double-negation detour (assume the
/// existential fails, derive the universal pointwise, contradict the premise).
///
/// The synthetic schema (tautology-shaped): body = `premise -> goal`; proof = `assume premise`
/// around the move's skeleton. The call site discharges the antecedent with its one ref.
pub fn produceQuantifierNegation(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    _ = e;
    if (c.args.len != 0) return site.fail(c.rule.start, "quantifier_negation takes no arguments", .{});
    if (c.refs.len != 1) {
        return site.fail(c.rule.start, "quantifier_negation takes exactly one cited premise — the negated-or-plain quantifier whose shape picks the direction; got {d}", .{c.refs.len});
    }
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    // THE PREMISE IS A STEP OR A FACT. A live local step label becomes the synthetic's
    // antecedent, discharged by the call site; a global axiom/theorem is cited INSIDE the
    // certificate (phase 1 already demanded it). Every other accelerant reads its refs this
    // way, so the word takes a fact or a step alike.
    const ref = c.refs[0];
    const local = ref.qualifier == InternPool.Index.none and w.findStep(Site.tokName(ref)) != null;
    const premise = if (local)
        site.producerPremiseFormula(try site.resolveStepRef(w, ref))
    else
        (try common.citedFactFormula(site, ref)).formula;

    // DECIDE (the structural check, run in BOTH modes). Read the premise's shape; a shape none
    // of the four moves recognises is an author error — the word's whole contract is that the
    // premise decides, so an unreadable premise means the wrong step was cited.
    const r = readPremise(site.pool, premise) orelse return site.fail(
        c.rule.start,
        "quantifier_negation: the cited premise '{s}' is not a negated quantifier (`not (forall …)` / `not (exists …)`) nor a quantified negation (`forall …; not …` / `exists …; not …`)",
        .{try site.renderTerm(premise)},
    );
    const dual = try dualOf(site.pool, r);
    if (dual != goal) {
        return site.fail(c.rule.start, "quantifier_negation: the premise '{s}' gives '{s}', but the step claims '{s}'", .{
            try site.renderTerm(premise),
            try site.renderTerm(dual),
            try site.renderTerm(goal),
        });
    }

    // ADMIT: premise and goal are dual, so the move's skeleton demonstrably certifies — only
    // emitting it is pruned. The decision above was the whole check; nothing is deferred to it.
    if (site.admit_mode) {
        site.producer_premise_refs = null;
        site.admit_ok = true;
        return null;
    }

    // ABSTRACT the free caller-local eigenvars (an enclosing `fix n { … }` around this step —
    // the shape every bounded-quantifier use has) into schema value params, shared across the
    // premise AND the goal. The decision ran on the ORIGINAL terms; fvar substitution is
    // uniform, so the quantifier structure the move reads is identical.
    const abstracted = try common.abstractGoal(site, &b, goal, &.{premise}, &.{});
    const abs = abstracted.abs;
    const goal_p = abstracted.goal_p;
    const premise_p = try common.substFvarsToParams(site, premise, abs);
    // re-read in param space: the skeleton's terms must speak the params.
    const r_p = readPremise(site.pool, premise_p) orelse return site.fail(c.rule.start, "internal: quantifier_negation premise unreadable after abstraction", .{});

    const blk_label = try site.freshNamed("assume-premise");
    const hyp_label = try site.freshNamed("premise");

    // A LOCAL premise is an antecedent: the proof assumes it, restates the hypothesis, runs the
    // move, and discharges — so the body is `premise -> goal`. A GLOBAL one is already proved:
    // the proof cites it and runs the move directly, so the body is just `goal`.
    var steps: []ast.Step = undefined;
    var body_prop: TermId = undefined;
    if (local) {
        var inner: std.ArrayList(ast.Step) = .empty;
        try inner.append(site.ctx.arena, try b.claimStep(
            hyp_label,
            try b.termExpr(premise_p),
            .by,
            try common.internStrRt(site, "hypothesis"),
            &.{},
            try b.oneRef(blk_label),
        ));
        try emitMove(site, &b, r_p, premise_p, goal_p, hyp_label, .{ .hypothesis = blk_label }, &inner);
        body_prop = try common.impliesChain(site, goal_p, &.{premise_p});
        steps = try site.ctx.arena.alloc(ast.Step, 2);
        steps[0] = try b.assumeTerm(blk_label, premise_p, inner.items);
        steps[1] = try b.claimStep(
            try b.intern("conclusion"),
            try b.termExpr(body_prop),
            .by,
            try common.internStrRt(site, "discharge"),
            &.{},
            try b.oneRef(blk_label),
        );
    } else {
        var inner: std.ArrayList(ast.Step) = .empty;
        try inner.append(site.ctx.arena, try b.claimStep(
            hyp_label,
            try b.termExpr(premise_p),
            .by,
            try common.internStrRt(site, "cite"),
            &.{},
            try common.headRef(site, ref),
        ));
        try emitMove(site, &b, r_p, premise_p, goal_p, hyp_label, .{ .cite = ref }, &inner);
        body_prop = goal_p;
        steps = inner.items;
    }

    const hash = Schema.termHash(site.ctx.interner, site.pool, body_prop);
    const name = try b.intern(try std.fmt.allocPrint(site.ctx.arena, "quantifier_negation{{{x}}}", .{hash}));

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

// -- the four certificate skeletons -----------------------------------------------------
//
// Each appends to `out` the steps deriving the move's dual, inside a context where
// `premise_label` restates the premise. All four were written by hand against the kernel
// first; these emit those proofs with the binder sort/hint and body term substituted in.

fn emitMove(site: *Site, b: *Accelerants.Builder, r: Read, premise: TermId, goal: TermId, premise_label: StrId, prov: Provenance, out: *std.ArrayList(ast.Step)) Error!void {
    return switch (r.move) {
        .negated_universal => emitNegatedUniversal(site, b, r, premise, goal, premise_label, out),
        .negated_existential => emitNegatedExistential(site, b, r, goal, premise_label, out),
        .witnessed_negation => emitWitnessedNegation(site, b, r, premise, goal, premise_label, out),
        .universal_negation => emitUniversalNegation(site, b, r, premise, goal, prov, out),
    };
}

/// HOW A SKELETON RE-DERIVES THE PREMISE inside a nested block. Only move 4 needs this: a
/// `contradiction`'s pair must both live in its own block, so that move restates the premise
/// one level in. A LOCAL premise is the enclosing `assume`'s hypothesis; a GLOBAL one is cited
/// again, which is legal at any depth.
const Provenance = union(enum) {
    /// restate `[by hypothesis <block>]`
    hypothesis: StrId,
    /// re-cite `[by cite <fact>]`
    cite: lexer.Token,
};

/// A `fix <hint>: <sort> { steps }` block over the move's binder. The binder is written with
/// the eigenvariable's DISPLAY name (`#`-trimmed): a delaborated fvar renders that way, so the
/// binder and the body's occurrences spell the same thing and re-resolve to each other.
fn fixBlock(site: *Site, b: *Accelerants.Builder, r: Read, eigen: StrId, label: StrId, steps: []const ast.Step) Error!ast.Step {
    return .{ .label = b.tok(label), .body = .{ .fix = .{
        .name = b.tok(try common.displayName(site, eigen)),
        .sort = b.sortTok(r.sort),
        .steps = steps,
    } } };
}

/// An `unpack <hint>: <sort> from <src> { steps }` block over the move's binder, its binder
/// written with the eigenvariable's display name (see `fixBlock`).
fn unpackBlock(site: *Site, b: *Accelerants.Builder, r: Read, eigen: StrId, label: StrId, from: StrId, steps: []const ast.Step) Error!ast.Step {
    return .{ .label = b.tok(label), .body = .{ .unpack = .{
        .name = b.tok(try common.displayName(site, eigen)),
        .sort = b.sortTok(r.sort),
        .from = b.tok(from),
        .steps = steps,
    } } };
}

/// The eigenvariable name a skeleton's `fix`/`unpack` binds: the premise's own binder hint,
/// so the body opened at it delaborates to a name the binder resolves. A hintless binder
/// (a synthetic premise) falls back to a fresh one.
fn eigenName(site: *Site, r: Read) Error!StrId {
    const hint = site.ctx.interner.stringBytes(r.hint);
    if (hint.len == 0) return site.freshNamed("q");
    return site.freshNamed(hint);
}

/// The move's body opened at the eigenvariable `name`: `B[x := name]`.
fn openAt(site: *Site, r: Read, name: StrId) Error!TermId {
    const fv = try site.pool.add(.{ .fvar = .{ .name = name, .sort = r.sort } });
    return site.pool.open(r.body, fv);
}

/// A one-term argument slice for a rule that takes its term in parens (`apply_at(t)`,
/// `witness(t)`). ARENA-ALLOCATED: an anonymous `&.{…}` of a runtime pointer points at a
/// temporary, which the expander later reads as a corrupt expr.
fn oneArg(site: *Site, b: *Accelerants.Builder, name: StrId) Error![]const *const ast.Expr {
    const a = try site.ctx.arena.alloc(*const ast.Expr, 1);
    a[0] = try b.nameExpr(try common.displayName(site, name));
    return a;
}

fn step(site: *Site, b: *Accelerants.Builder, label: StrId, formula: TermId, rule: []const u8, args: []const *const ast.Expr, refs: []const StrId) Error!ast.Step {
    const toks = try site.ctx.arena.alloc(@TypeOf(b.tok(.none)), refs.len);
    for (refs, toks) |nm, *t| t.* = b.tok(nm);
    return b.claimStep(label, try b.termExpr(formula), .by, try common.internStrRt(site, rule), args, toks);
}

/// MOVE 1 — `not (forall x; B)` => `exists x; not B`. THE CLASSICAL ONE: there is no witness to
/// produce, so the proof is by double negation. Assume the existential fails; then for each x,
/// `not B(x)` would witness it, so `not not B(x)`, so `B(x)`; generalize to the universal, which
/// contradicts the premise. The existential therefore cannot fail.
fn emitNegatedUniversal(site: *Site, b: *Accelerants.Builder, r: Read, premise: TermId, goal: TermId, premise_label: StrId, out: *std.ArrayList(ast.Step)) Error!void {
    const no_witness_blk = try site.freshNamed("assume-no-witness");
    const no_witness = try site.freshNamed("no-witness");
    const fails_blk = try site.freshNamed("assume-instance-fails");
    const fails = try site.freshNamed("instance-fails");
    const witnessed = try site.freshNamed("conclusion-a-witness");
    const cannot_fail = try site.freshNamed("instance-cannot-fail");
    const holds = try site.freshNamed("conclusion-instance-holds");
    const fix_label = try site.freshNamed("generalize");
    const universal = try site.freshNamed("conclusion-universal-holds");
    const dn = try site.freshNamed("witness-cannot-fail");

    // the universal the premise negates, and its body at the eigenvariable.
    const eigen = try eigenName(site, r);
    const body_at = try openAt(site, r, eigen);
    const neg_body_at = try site.pool.add(.{ .not = body_at });
    const the_universal = site.pool.get(premise).not;

    // innermost: `assume not B(x) { … }` yields the existential, contradicting `no-witness`.
    var fails_steps: std.ArrayList(ast.Step) = .empty;
    try fails_steps.append(site.ctx.arena, try step(site, b, fails, neg_body_at, "hypothesis", &.{}, &.{fails_blk}));
    try fails_steps.append(site.ctx.arena, try step(site, b, witnessed, goal, "witness", try oneArg(site, b, eigen), &.{fails}));

    // per-x: the instance cannot fail, so it holds.
    var fix_steps: std.ArrayList(ast.Step) = .empty;
    try fix_steps.append(site.ctx.arena, try b.assumeTerm(fails_blk, neg_body_at, fails_steps.items));
    try fix_steps.append(site.ctx.arena, try step(site, b, cannot_fail, try site.pool.add(.{ .not = neg_body_at }), "contradiction", &.{}, &.{ fails_blk, witnessed, no_witness }));
    try fix_steps.append(site.ctx.arena, try step(site, b, holds, body_at, "double_negation", &.{}, &.{cannot_fail}));

    // assuming no witness derives the universal — which the premise denies.
    var no_witness_steps: std.ArrayList(ast.Step) = .empty;
    try no_witness_steps.append(site.ctx.arena, try step(site, b, no_witness, try site.pool.add(.{ .not = goal }), "hypothesis", &.{}, &.{no_witness_blk}));
    try no_witness_steps.append(site.ctx.arena, try fixBlock(site, b, r, eigen, fix_label, fix_steps.items));
    try no_witness_steps.append(site.ctx.arena, try step(site, b, universal, the_universal, "generalize", &.{}, &.{fix_label}));

    try out.append(site.ctx.arena, try b.assumeTerm(no_witness_blk, try site.pool.add(.{ .not = goal }), no_witness_steps.items));
    try out.append(site.ctx.arena, try step(site, b, dn, try site.pool.add(.{ .not = try site.pool.add(.{ .not = goal }) }), "contradiction", &.{}, &.{ no_witness_blk, universal, premise_label }));
    try out.append(site.ctx.arena, try step(site, b, try b.intern("conclusion-the-dual"), goal, "double_negation", &.{}, &.{dn}));
}

/// MOVE 2 — `not (exists x; B)` => `forall x; not B`. Constructive: fix x, assume `B(x)`, witness
/// it into the existential the premise denies, contradiction.
fn emitNegatedExistential(site: *Site, b: *Accelerants.Builder, r: Read, goal: TermId, premise_label: StrId, out: *std.ArrayList(ast.Step)) Error!void {
    const holds_blk = try site.freshNamed("assume-instance-holds");
    const holds = try site.freshNamed("instance-holds");
    const witnessed = try site.freshNamed("a-witness");
    const fails = try site.freshNamed("conclusion-instance-fails");
    const fix_label = try site.freshNamed("generalize");

    const eigen = try eigenName(site, r);
    const body_at = try openAt(site, r, eigen);
    // the existential the premise negates: re-close the body under `exists`.
    const the_existential = try site.pool.add(.{ .quant = .{ .q = .exists, .sort = r.sort, .hint = r.hint, .body = r.body } });

    var holds_steps: std.ArrayList(ast.Step) = .empty;
    try holds_steps.append(site.ctx.arena, try step(site, b, holds, body_at, "hypothesis", &.{}, &.{holds_blk}));
    try holds_steps.append(site.ctx.arena, try step(site, b, witnessed, the_existential, "witness", try oneArg(site, b, eigen), &.{holds}));

    var fix_steps: std.ArrayList(ast.Step) = .empty;
    try fix_steps.append(site.ctx.arena, try b.assumeTerm(holds_blk, body_at, holds_steps.items));
    try fix_steps.append(site.ctx.arena, try step(site, b, fails, try site.pool.add(.{ .not = body_at }), "contradiction", &.{}, &.{ holds_blk, witnessed, premise_label }));

    try out.append(site.ctx.arena, try fixBlock(site, b, r, eigen, fix_label, fix_steps.items));
    try out.append(site.ctx.arena, try step(site, b, try b.intern("conclusion-the-dual"), goal, "generalize", &.{}, &.{fix_label}));
}

/// MOVE 3 — `exists x; not B` => `not (forall x; B)`. Constructive: unpack the witness, assume
/// the universal, apply it at the witness, contradiction.
fn emitWitnessedNegation(site: *Site, b: *Accelerants.Builder, r: Read, premise: TermId, goal: TermId, premise_label: StrId, out: *std.ArrayList(ast.Step)) Error!void {
    _ = premise;
    const unpack_label = try site.freshNamed("with-witness");
    const witness_fails = try site.freshNamed("witness-fails");
    const universal_blk = try site.freshNamed("assume-universal-holds");
    const universal = try site.freshNamed("universal-holds");
    const witness_holds = try site.freshNamed("conclusion-witness-holds");
    const universal_fails = try site.freshNamed("conclusion-universal-fails");

    const eigen = try eigenName(site, r);
    const body_at = try openAt(site, r, eigen);
    // the universal the goal negates.
    const the_universal = site.pool.get(goal).not;

    var universal_steps: std.ArrayList(ast.Step) = .empty;
    try universal_steps.append(site.ctx.arena, try step(site, b, universal, the_universal, "hypothesis", &.{}, &.{universal_blk}));
    try universal_steps.append(site.ctx.arena, try step(site, b, witness_holds, body_at, "apply_at", try oneArg(site, b, eigen), &.{universal}));

    var unpack_steps: std.ArrayList(ast.Step) = .empty;
    try unpack_steps.append(site.ctx.arena, try step(site, b, witness_fails, try site.pool.add(.{ .not = body_at }), "hypothesis", &.{}, &.{unpack_label}));
    try unpack_steps.append(site.ctx.arena, try b.assumeTerm(universal_blk, the_universal, universal_steps.items));
    try unpack_steps.append(site.ctx.arena, try step(site, b, universal_fails, goal, "contradiction", &.{}, &.{ universal_blk, witness_holds, witness_fails }));

    try out.append(site.ctx.arena, try unpackBlock(site, b, r, eigen, unpack_label, premise_label, unpack_steps.items));
    try out.append(site.ctx.arena, try step(site, b, try b.intern("conclusion-the-dual"), goal, "unpacked", &.{}, &.{unpack_label}));
}

/// MOVE 4 — `forall x; not B` => `not (exists x; B)`. Constructive, with one wrinkle: a
/// `contradiction`'s pair must both live INSIDE its block, so the unpack cannot export half of
/// one. It exports the NEGATION OF THE PREMISE instead (anything follows from the witness
/// contradiction), which the premise restated inside the assume then contradicts.
fn emitUniversalNegation(site: *Site, b: *Accelerants.Builder, r: Read, premise: TermId, goal: TermId, prov: Provenance, out: *std.ArrayList(ast.Step)) Error!void {
    const exists_blk = try site.freshNamed("assume-a-witness");
    const exists_label = try site.freshNamed("a-witness-exists");
    const premise_inner = try site.freshNamed("premise-holds");
    const unpack_label = try site.freshNamed("with-witness");
    const witness_holds = try site.freshNamed("witness-holds");
    const witness_fails = try site.freshNamed("witness-fails");
    const premise_fails = try site.freshNamed("conclusion-premise-fails");
    const premise_fails_out = try site.freshNamed("premise-fails");

    const eigen = try eigenName(site, r);
    const body_at = try openAt(site, r, eigen);
    const neg_body_at = try site.pool.add(.{ .not = body_at });
    // the existential the goal negates.
    const the_existential = site.pool.get(goal).not;
    const neg_premise = try site.pool.add(.{ .not = premise });

    var unpack_steps: std.ArrayList(ast.Step) = .empty;
    try unpack_steps.append(site.ctx.arena, try step(site, b, witness_holds, body_at, "hypothesis", &.{}, &.{unpack_label}));
    try unpack_steps.append(site.ctx.arena, try step(site, b, witness_fails, neg_body_at, "apply_at", try oneArg(site, b, eigen), &.{premise_inner}));
    try unpack_steps.append(site.ctx.arena, try step(site, b, premise_fails, neg_premise, "ex_falso", &.{}, &.{ witness_holds, witness_fails }));

    var exists_steps: std.ArrayList(ast.Step) = .empty;
    try exists_steps.append(site.ctx.arena, try step(site, b, exists_label, the_existential, "hypothesis", &.{}, &.{exists_blk}));
    // the premise again, INSIDE this block: `contradiction` requires both of its pair here.
    try exists_steps.append(site.ctx.arena, switch (prov) {
        .hypothesis => |blk| try step(site, b, premise_inner, premise, "hypothesis", &.{}, &.{blk}),
        .cite => |fact| try b.claimStep(premise_inner, try b.termExpr(premise), .by, try common.internStrRt(site, "cite"), &.{}, try common.headRef(site, fact)),
    });
    try exists_steps.append(site.ctx.arena, try unpackBlock(site, b, r, eigen, unpack_label, exists_label, unpack_steps.items));
    try exists_steps.append(site.ctx.arena, try step(site, b, premise_fails_out, neg_premise, "unpacked", &.{}, &.{unpack_label}));

    try out.append(site.ctx.arena, try b.assumeTerm(exists_blk, the_existential, exists_steps.items));
    try out.append(site.ctx.arena, try step(site, b, try b.intern("conclusion-the-dual"), goal, "contradiction", &.{}, &.{ exists_blk, premise_inner, premise_fails_out }));
}
