//! The `linear_combination` accelerated tactic — a struct that is one variant of
//! `Accelerants.Tactic`. See `Accelerants.zig` for the three-phase contract it implements.
//!
//! `[using linear_combination(theory) h₁ … hₖ]` proves an equation `s = t` from equations
//! `aᵢ = bᵢ` when `s − t` is a combination `Σ cᵢ·(aᵢ − bᵢ)` with polynomial coefficients `cᵢ`, in
//! a commutative ring. The coefficients are FOUND (`groebner.membership`, ideal membership over ℚ
//! on the statement's atoms) and never trusted: the certificate is
//!
//!   s = t + Σ cᵢ·(aᵢ − bᵢ)    a `polynomial` identity
//!   s = t + Σ cᵢ·(bᵢ − bᵢ)    one kernel `rewrite` per hypothesis, at its own slot
//!   t + Σ cᵢ·(bᵢ − bᵢ) = t    a `polynomial` identity
//!   s = t                     a kernel `rewrite`
//!
//! so a wrong coefficient fails the first `polynomial` step, which the kernel re-checks.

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
const EqCert = @import("EqCert.zig");
const Polynomial = @import("Polynomial.zig");
const polycanon = @import("polycanon.zig");
const groebner = @import("groebner.zig");
const scratch_arenas = @import("../scratch.zig");
const Site = @import("Site.zig");
const Error = Site.Error;
const common = @import("common.zig");

pub const schema_slot: Accelerants.SchemaSlot = .theory_selector;
pub const premise_shape: Accelerants.PremiseShape = .local_refs_kept;
/// `Claim.args` name LEMMAS (not value terms): demanded as facts, never elaborated as terms
pub const lemma_args = false;

/// the largest integer coefficient written out as a repeated sum
const max_coefficient = 64;
/// the highest numeral exponent of a `power` expanded into a product
const max_exponent = 64;

/// Phase 1: the ring vocabulary, demanded exactly as `polynomial` demands it — the certificate
/// is written in it, and its two `polynomial` steps read it again.
pub fn read(self: @This(), site: *Site, w: *const Walk, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    _ = self;
    return Polynomial.read(.{ .quantified = false }, site, w, c);
}

pub fn decide(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!void {
    return common.decideFused(self, site, w, e, goal, c);
}

pub fn certify(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    _ = self;
    _ = e;
    return produce(site, w, goal, c);
}

/// A cited equation: its formula, the label the certificate cites it under (a restated
/// hypothesis for a local step, a `cite` step for a global fact) and which of the two it is.
const Hyp = struct { formula: TermId, label: StrId, local: bool, head: lexer.Token };

fn produce(site: *Site, w: *const Walk, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    if (c.args.len != 0) return site.fail(c.rule.start, "linear_combination takes no arguments (the theory is the parenthesized selector)", .{});
    if (site.pool.get(goal) != .eq) return site.fail(c.rule.start, "linear_combination proves an equation; the goal is not one", .{});
    if (c.refs.len == 0) return site.fail(c.rule.start, "linear_combination needs at least one cited equation (an identity is `polynomial`)", .{});
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    const goal_sort = site.termSort(site.pool.get(goal).eq.lhs);
    const hyps = try site.ctx.arena.alloc(Hyp, c.refs.len);
    for (c.refs, hyps) |ref, *out| {
        const is_local = ref.qualifier == InternPool.Index.none and w.findStep(Site.tokName(ref)) != null;
        if (is_local) {
            const sref = try site.resolveStepRef(w, ref);
            out.* = .{ .formula = site.producerPremiseFormula(sref), .label = try common.premiseHypLabel(site, ref), .local = true, .head = ref };
        } else {
            out.* = .{ .formula = try common.citedFactFormula(site, ref), .label = try site.freshNamed("linear-combination-cite"), .local = false, .head = ref };
        }
        const f = site.pool.get(out.formula);
        if (f != .eq) return site.fail(ref.start, "linear_combination: '{s}' is not an equation", .{site.text(ref)});
        if (site.termSort(f.eq.lhs) != goal_sort) return site.fail(ref.start, "linear_combination: '{s}' is an equation in another sort than the goal's", .{site.text(ref)});
    }

    // the ring vocabulary: what the statements spell, completed from the theory
    var ops: polycanon.Ops = .{ .add = null, .mul = null, .zero = null, .one = null, .neg = null, .sub = null, .succ = null, .prev = null, .sort = @enumFromInt(@intFromEnum(goal_sort)) };
    var have_add = false;
    var have_mul = false;
    try polycanon.collectPolyOps(site, goal, &ops, &have_add, &have_mul);
    for (hyps) |h| try polycanon.collectPolyOps(site, h.formula, &ops, &have_add, &have_mul);
    ops = (try Polynomial.requireRingOps(site, c.schema, ops)) orelse return null;

    // abstract the caller's free variables into the schema's params
    var local_formulae: std.ArrayList(TermId) = .empty;
    for (hyps) |h| if (h.local) try local_formulae.append(site.ctx.arena, h.formula);
    const ag = try common.abstractGoal(site, &b, goal, local_formulae.items, &.{});
    const abs = ag.abs;
    const s = site.pool.get(ag.goal_p).eq.lhs;
    const t = site.pool.get(ag.goal_p).eq.rhs;
    const sides = try site.ctx.arena.alloc([2]TermId, hyps.len);
    for (hyps, sides) |h, *out| {
        const f = site.pool.get(try common.substFvarsToParams(site, h.formula, abs)).eq;
        out.* = .{ f.lhs, f.rhs };
    }

    // SEARCH: the coefficients, over ℚ on the statements' atoms
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    var conv: Convert = .{ .site = site, .ops = ops, .atoms = .empty, .arena = scratch.allocator() };
    try conv.collect(s);
    try conv.collect(t);
    for (sides) |sd| {
        try conv.collect(sd[0]);
        try conv.collect(sd[1]);
    }
    var ctx: groebner.Ctx = .{ .arena = scratch.allocator(), .nvars = conv.atoms.items.len };
    const gens = try scratch.allocator().alloc(groebner.Poly, sides.len);
    const found = membership: {
        for (sides, gens) |sd, *g| g.* = conv.difference(&ctx, sd[0], sd[1]) catch |err| break :membership err;
        const target = conv.difference(&ctx, s, t) catch |err| break :membership err;
        break :membership groebner.membership(&ctx, gens, target);
    } catch |err| switch (err) {
        error.TooHard => return site.fail(c.rule.start, "linear_combination: the search for coefficients exceeded its bounds", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };
    const coefficients = found orelse return site.fail(c.rule.start, "linear_combination: '{s}' is not a combination of the cited equations", .{
        try site.renderTerm(try common.unabstract(site, ag.goal_p, abs)),
    });
    var denominator: i128 = 1;
    for (coefficients) |cf| for (cf) |tm| {
        denominator = std.math.mul(i128, @divExact(denominator, gcdI(denominator, tm.c.d)), tm.c.d) catch
            return site.fail(c.rule.start, "linear_combination: the coefficients are too large", .{});
    };
    if (denominator != 1) return site.fail(c.rule.start, "linear_combination: the goal is a combination of the cited equations only with fractional coefficients ({d} times it is one)", .{denominator});

    if (site.admit_mode) {
        site.producer_premise_refs = null;
        site.admit_ok = true;
        return null;
    }

    // EMIT
    var used: std.ArrayList(usize) = .empty;
    const coefficient_terms = try site.ctx.arena.alloc(TermId, hyps.len);
    for (coefficients, coefficient_terms, 0..) |cf, *ct, i| {
        if (cf.len == 0) continue;
        ct.* = try conv.toTerm(cf, c.rule.start);
        try used.append(site.ctx.arena, i);
    }
    var body_steps: std.ArrayList(ast.Step) = .empty;
    for (used.items) |i| if (!hyps[i].local) {
        const eq = try site.pool.add(.{ .eq = .{ .lhs = sides[i][0], .rhs = sides[i][1] } });
        try body_steps.append(site.ctx.arena, try b.citeStep(hyps[i].label, try b.termExpr(eq), hyps[i].head));
    };

    const labels = try site.ctx.arena.alloc(StrId, hyps.len);
    for (hyps, labels) |h, *l| l.* = h.label;
    const eq_prop = ag.goal_p;
    _ = try emitCombination(site, &b, c.schema, &conv, s, t, labels, sides, used.items, coefficient_terms, &body_steps);

    // local equations become the schema's antecedents, discharged at the call site
    var local_cites: std.ArrayList(EqCert.RuleCite) = .empty;
    var local_kept: std.ArrayList(TermId) = .empty;
    for (hyps, sides) |h, sd| if (h.local) {
        try local_cites.append(site.ctx.arena, .{ .local = .{ .hyp = h.label } });
        try local_kept.append(site.ctx.arena, try site.pool.add(.{ .eq = .{ .lhs = sd[0], .rhs = sd[1] } }));
    };
    const kept = try common.keptPremises(site, local_cites.items, local_kept.items, body_steps.items);
    const kept_refs = try common.keptRefTokens(site, w, c.refs, local_cites.items, body_steps.items);
    const steps = try common.wrapSimplifyPremises(site, &b, local_cites.items, local_kept.items, eq_prop, body_steps.items);
    const full_prop = try common.impliesChain(site, eq_prop, kept);
    const body_expr = try b.termExpr(full_prop);
    const params = try site.ctx.arena.alloc(ast.SchemaParam, abs.names.len);
    for (abs.names, abs.sorts, params) |name, sort, *pp| {
        pp.* = .{ .name = b.tok(name), .kind = .{ .value = b.sortTok(sort) } };
    }
    const hash = Schema.termHash(site.ctx.interner, site.pool, full_prop);
    const name = try b.intern(try std.fmt.allocPrint(site.ctx.arena, "linear_combination{{{x}}}", .{hash}));
    return .{
        .name = name,
        .decl = .{ .theorem = .{ .local = .{ .fact = .{ .name = b.tok(name), .formula = body_expr, .params = params }, .steps = steps } } },
        .args = abs.args,
        .premises = kept_refs,
        .seen = b.seen.items,
        .assumed = b.assumed.items,
        .fvar_binds = try common.fvarBinds(site, w, abs),
    };
}

/// Emit a proof of `s = t` into `out` from equations `sides[i]` (each proved at `labels[i]`):
/// `s = t + Σ cᵢ·(aᵢ − bᵢ)` over the `used` ones, rewritten one equation at a time and closed
/// by the vanishing identity. With nothing used it is one `polynomial` step. The coefficients are
/// TERMS; a wrong one fails the first `polynomial` step. Returns the label proving `s = t`.
pub fn emitCombination(site: *Site, b: *Accelerants.Builder, schema: ?lexer.Token, conv: *Convert, s: TermId, t: TermId, labels: []const StrId, sides: []const [2]TermId, used: []const usize, coefficient_terms: []const TermId, out: *std.ArrayList(ast.Step)) Error!StrId {
    const polynomial_word = try site.internStr("polynomial");
    const eq_prop = try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = t } });
    if (used.len == 0) {
        const label = try site.freshNamed("linear-combination");
        var step = try b.claimStep(label, try b.termExpr(eq_prop), .using, polynomial_word, &.{}, &.{});
        step.body.claim.schema = schema;
        try out.append(site.ctx.arena, step);
        return label;
    }
    // the left sides still unrewritten from `first` on; rewrite them one at a time
    const current = try site.ctx.arena.alloc(TermId, used.len);
    for (used, current) |i, *cur| cur.* = sides[i][0];
    const identity = try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = try conv.withCombination(t, used, coefficient_terms, current, sides) } });
    var label = try site.freshNamed("linear-combination");
    var step = try b.claimStep(label, try b.termExpr(identity), .using, polynomial_word, &.{}, &.{});
    step.body.claim.schema = schema;
    try out.append(site.ctx.arena, step);
    for (used, 0..) |i, k| {
        current[k] = sides[i][1];
        const next = try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = try conv.withCombination(t, used, coefficient_terms, current, sides) } });
        const refs = try site.ctx.arena.alloc(lexer.Token, 2);
        refs[0] = b.tok(labels[i]);
        refs[1] = b.tok(label);
        label = try site.freshNamed("linear-combination");
        try out.append(site.ctx.arena, try b.claimStep(label, try b.termExpr(next), .by, try site.internStr("rewrite"), &.{}, refs));
    }
    const vanished = try conv.withCombination(t, used, coefficient_terms, current, sides);
    const vanishes = try site.pool.add(.{ .eq = .{ .lhs = vanished, .rhs = t } });
    const vanishes_label = try site.freshNamed("linear-combination");
    var vstep = try b.claimStep(vanishes_label, try b.termExpr(vanishes), .using, polynomial_word, &.{}, &.{});
    vstep.body.claim.schema = schema;
    try out.append(site.ctx.arena, vstep);
    const refs = try site.ctx.arena.alloc(lexer.Token, 2);
    refs[0] = b.tok(vanishes_label);
    refs[1] = b.tok(label);
    const done = try site.freshNamed("linear-combination");
    try out.append(site.ctx.arena, try b.claimStep(done, try b.termExpr(eq_prop), .by, try site.internStr("rewrite"), &.{}, refs));
    return done;
}

fn gcdI(a: i128, b: i128) i128 {
    var x: i128 = if (a < 0) -a else a;
    var y: i128 = if (b < 0) -b else b;
    while (y != 0) {
        const r = @mod(x, y);
        x = y;
        y = r;
    }
    return if (x == 0) 1 else x;
}

/// Between kernel terms and `groebner` polynomials: the ring operations are read by symbol, and
/// every other subterm is an ATOM, a variable of the search (alpha-equal subterms are one atom).
pub const Convert = struct {
    site: *Site,
    ops: polycanon.Ops,
    atoms: std.ArrayList(TermId),
    arena: Allocator,

    fn is(_: *const Convert, sym: ?term.SymId, a: term.Node.App, arity: usize) bool {
        return sym != null and a.sym == sym.? and a.args.len == arity;
    }

    /// The exponent of `power(base, n)` when `n` is a numeral, else null.
    fn numeralExponent(self: *const Convert, a: term.Node.App) ?usize {
        if (!self.is(self.ops.power, a, 2)) return null;
        var cur = self.site.pool.args(a)[1];
        var n: usize = 0;
        while (n <= max_exponent) {
            const node = self.site.pool.get(cur);
            if (node != .app) return null;
            if (self.is(self.ops.exponent_zero, node.app, 0)) return n;
            if (!self.is(self.ops.exponent_succ, node.app, 1)) return null;
            cur = self.site.pool.args(node.app)[0];
            n += 1;
        }
        return null;
    }

    pub fn atomIndex(self: *Convert, id: TermId) ?usize {
        for (self.atoms.items, 0..) |a, i| if (self.site.pool.alphaEq(a, id)) return i;
        return null;
    }

    pub fn collect(self: *Convert, id: TermId) Error!void {
        const node = self.site.pool.get(id);
        if (node == .app) {
            const a = node.app;
            const args = self.site.pool.args(a);
            if (self.is(self.ops.add, a, 2) or self.is(self.ops.mul, a, 2) or self.is(self.ops.sub, a, 2)) {
                try self.collect(args[0]);
                return self.collect(args[1]);
            }
            if (self.is(self.ops.neg, a, 1)) return self.collect(args[0]);
            if (self.is(self.ops.zero, a, 0) or self.is(self.ops.one, a, 0)) return;
            if (self.numeralExponent(a) != null) return self.collect(args[0]);
        }
        if (self.atomIndex(id) == null) try self.atoms.append(self.arena, id);
    }

    pub fn poly(self: *Convert, ctx: *groebner.Ctx, id: TermId) groebner.Error!groebner.Poly {
        const node = self.site.pool.get(id);
        if (node == .app) {
            const a = node.app;
            const args = self.site.pool.args(a);
            if (self.is(self.ops.add, a, 2)) return ctx.add(try self.poly(ctx, args[0]), try self.poly(ctx, args[1]));
            if (self.is(self.ops.mul, a, 2)) return ctx.mul(try self.poly(ctx, args[0]), try self.poly(ctx, args[1]));
            if (self.is(self.ops.sub, a, 2)) return ctx.sub(try self.poly(ctx, args[0]), try self.poly(ctx, args[1]));
            if (self.is(self.ops.neg, a, 1)) return ctx.scale(try self.poly(ctx, args[0]), groebner.Q.int(-1));
            if (self.is(self.ops.zero, a, 0)) return &.{};
            if (self.is(self.ops.one, a, 0)) return ctx.constant(groebner.Q.one);
            if (self.numeralExponent(a)) |n| {
                const base = try self.poly(ctx, args[0]);
                var out = try ctx.constant(groebner.Q.one);
                for (0..n) |_| out = try ctx.mul(out, base);
                return out;
            }
        }
        return ctx.variable(self.atomIndex(id).?);
    }

    pub fn difference(self: *Convert, ctx: *groebner.Ctx, lhs: TermId, rhs: TermId) groebner.Error!groebner.Poly {
        return ctx.sub(try self.poly(ctx, lhs), try self.poly(ctx, rhs));
    }

    fn app(self: *Convert, sym: ?term.SymId, args: []const TermId) Error!TermId {
        return self.site.pool.addApp(.app, sym.?, args);
    }

    /// An integer-coefficient polynomial as a ring term: each monomial a product of its atoms
    /// (`ONE` when constant), written |k| times and negated when k < 0.
    pub fn toTerm(self: *Convert, p: groebner.Poly, loc: u32) Error!TermId {
        var sum: ?TermId = null;
        var i = p.len;
        while (i > 0) {
            i -= 1;
            const tm = p[i];
            var product: ?TermId = null;
            var v = tm.m.len;
            while (v > 0) {
                v -= 1;
                for (0..tm.m[v]) |_| {
                    product = if (product) |pr| try self.app(self.ops.mul, &.{ self.atoms.items[v], pr }) else self.atoms.items[v];
                }
            }
            const mono = product orelse try self.app(self.ops.one, &.{});
            const k = tm.c.n;
            const magnitude: u128 = @abs(k);
            if (magnitude > max_coefficient) return self.site.fail(loc, "linear_combination: a coefficient ({d}) is too large to write out", .{k});
            var copies = mono;
            for (1..@intCast(magnitude)) |_| copies = try self.app(self.ops.add, &.{ mono, copies });
            const signed = if (k < 0) try self.app(self.ops.neg, &.{copies}) else copies;
            sum = if (sum) |sm| try self.app(self.ops.add, &.{ signed, sm }) else signed;
        }
        return sum.?;
    }

    /// `a − b`, as `sub` when the theory spells it, else `a + neg(b)`.
    pub fn minus(self: *Convert, a: TermId, b: TermId) Error!TermId {
        if (self.ops.sub != null) return self.app(self.ops.sub, &.{ a, b });
        return self.app(self.ops.add, &.{ a, try self.app(self.ops.neg, &.{b}) });
    }

    /// `t + Σ cᵢ·(currentᵢ − bᵢ)` over the used hypotheses.
    pub fn withCombination(self: *Convert, t: TermId, used: []const usize, coefficients: []const TermId, current: []const TermId, sides: []const [2]TermId) Error!TermId {
        var sum: ?TermId = null;
        var k = used.len;
        while (k > 0) {
            k -= 1;
            const i = used[k];
            const summand = try self.app(self.ops.mul, &.{ coefficients[i], try self.minus(current[k], sides[i][1]) });
            sum = if (sum) |sm| try self.app(self.ops.add, &.{ summand, sm }) else summand;
        }
        return self.app(self.ops.add, &.{ t, sum.? });
    }
};

