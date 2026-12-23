//! Ideal membership over ℚ: is a polynomial a combination of given polynomials, and with which
//! coefficients? The search behind `linear_combination`. It runs Buchberger's algorithm with every
//! basis element carrying its COFACTORS (its expression in the generators), so a goal that
//! reduces to zero comes back as `goal = Σ cᵢ·genᵢ`. The search is untrusted: the tactic hands the
//! coefficients to the kernel as an ordinary `polynomial` identity, which is what is checked.
//!
//! Polynomials are in `nvars` variables (the caller's atoms), terms sorted by degree-reverse-
//! lexicographic order, largest first, with no zero coefficients. Coefficients are `i128`
//! rationals; an overflow, or a basis past the caps below, is `error.TooHard`: the tactic reports
//! it rather than guess.

const std = @import("std");
const Allocator = std.mem.Allocator;
const testing = std.testing;

pub const Error = Allocator.Error || error{TooHard};

/// the most basis elements, S-pair reductions and reduction steps one search may take
const max_basis = 64;
const max_pairs = 4096;
const max_steps = 200_000;
const max_terms = 4096;

/// A rational, normalized: `d > 0`, `gcd(|n|, d) = 1`.
pub const Q = struct {
    n: i128,
    d: i128,

    pub const zero: Q = .{ .n = 0, .d = 1 };
    pub const one: Q = .{ .n = 1, .d = 1 };

    pub fn int(n: i128) Q {
        return .{ .n = n, .d = 1 };
    }

    fn make(n: i128, d: i128) error{TooHard}!Q {
        std.debug.assert(d != 0);
        var nn = n;
        var dd = d;
        if (dd < 0) {
            nn = std.math.negate(nn) catch return error.TooHard;
            dd = std.math.negate(dd) catch return error.TooHard;
        }
        const g = gcd(@abs(nn), @intCast(dd));
        if (g > 1) {
            nn = @divExact(nn, @as(i128, @intCast(g)));
            dd = @divExact(dd, @as(i128, @intCast(g)));
        }
        return .{ .n = nn, .d = dd };
    }

    pub fn isZero(a: Q) bool {
        return a.n == 0;
    }

    pub fn add(a: Q, b: Q) error{TooHard}!Q {
        const l = std.math.mul(i128, a.n, b.d) catch return error.TooHard;
        const r = std.math.mul(i128, b.n, a.d) catch return error.TooHard;
        const n = std.math.add(i128, l, r) catch return error.TooHard;
        const d = std.math.mul(i128, a.d, b.d) catch return error.TooHard;
        return make(n, d);
    }

    pub fn neg(a: Q) error{TooHard}!Q {
        return .{ .n = std.math.negate(a.n) catch return error.TooHard, .d = a.d };
    }

    pub fn mul(a: Q, b: Q) error{TooHard}!Q {
        const n = std.math.mul(i128, a.n, b.n) catch return error.TooHard;
        const d = std.math.mul(i128, a.d, b.d) catch return error.TooHard;
        return make(n, d);
    }

    pub fn div(a: Q, b: Q) error{TooHard}!Q {
        std.debug.assert(b.n != 0);
        const n = std.math.mul(i128, a.n, b.d) catch return error.TooHard;
        const d = std.math.mul(i128, a.d, b.n) catch return error.TooHard;
        return make(n, d);
    }

    pub fn eql(a: Q, b: Q) bool {
        return a.n == b.n and a.d == b.d;
    }
};

fn gcd(a: u128, b: u128) u128 {
    var x = a;
    var y = b;
    while (y != 0) {
        const t = x % y;
        x = y;
        y = t;
    }
    return x;
}

/// A monomial: one exponent per variable.
pub const Mono = []const u16;

pub const Term = struct { c: Q, m: Mono };

/// A polynomial: terms in strictly decreasing monomial order, no zero coefficient.
pub const Poly = []const Term;

fn degree(m: Mono) u32 {
    var s: u32 = 0;
    for (m) |e| s += e;
    return s;
}

/// Degree-reverse-lexicographic order: higher total degree first; at equal degree, the monomial
/// with the SMALLER exponent at the last variable where they differ is the larger.
pub fn order(a: Mono, b: Mono) std.math.Order {
    const da = degree(a);
    const db = degree(b);
    if (da != db) return std.math.order(da, db);
    var i = a.len;
    while (i > 0) {
        i -= 1;
        if (a[i] != b[i]) return std.math.order(b[i], a[i]);
    }
    return .eq;
}

fn divides(a: Mono, b: Mono) bool {
    for (a, b) |x, y| if (x > y) return false;
    return true;
}

/// The search's working state: the allocator its polynomials live on and the shared budget.
pub const Ctx = struct {
    arena: Allocator,
    nvars: usize,
    steps: usize = 0,

    fn mono(self: *Ctx) Allocator.Error![]u16 {
        const m = try self.arena.alloc(u16, self.nvars);
        @memset(m, 0);
        return m;
    }

    fn monoMul(self: *Ctx, a: Mono, b: Mono) Error!Mono {
        const m = try self.arena.alloc(u16, self.nvars);
        for (m, a, b) |*o, x, y| o.* = std.math.add(u16, x, y) catch return error.TooHard;
        return m;
    }

    fn monoDiv(self: *Ctx, a: Mono, b: Mono) Allocator.Error!Mono {
        const m = try self.arena.alloc(u16, self.nvars);
        for (m, a, b) |*o, x, y| o.* = x - y;
        return m;
    }

    fn monoLcm(self: *Ctx, a: Mono, b: Mono) Allocator.Error!Mono {
        const m = try self.arena.alloc(u16, self.nvars);
        for (m, a, b) |*o, x, y| o.* = @max(x, y);
        return m;
    }

    /// The constant `c`.
    pub fn constant(self: *Ctx, c: Q) Allocator.Error!Poly {
        if (c.isZero()) return &.{};
        const t = try self.arena.alloc(Term, 1);
        t[0] = .{ .c = c, .m = try self.mono() };
        return t;
    }

    /// The variable `v`.
    pub fn variable(self: *Ctx, v: usize) Allocator.Error!Poly {
        const m = try self.mono();
        m[v] = 1;
        const t = try self.arena.alloc(Term, 1);
        t[0] = .{ .c = Q.one, .m = m };
        return t;
    }

    pub fn add(self: *Ctx, a: Poly, b: Poly) Error!Poly {
        var out: std.ArrayList(Term) = try .initCapacity(self.arena, a.len + b.len);
        var i: usize = 0;
        var j: usize = 0;
        while (i < a.len or j < b.len) {
            if (j == b.len or (i < a.len and order(a[i].m, b[j].m) == .gt)) {
                out.appendAssumeCapacity(a[i]);
                i += 1;
            } else if (i == a.len or order(a[i].m, b[j].m) == .lt) {
                out.appendAssumeCapacity(b[j]);
                j += 1;
            } else {
                const c = try a[i].c.add(b[j].c);
                if (!c.isZero()) out.appendAssumeCapacity(.{ .c = c, .m = a[i].m });
                i += 1;
                j += 1;
            }
        }
        if (out.items.len > max_terms) return error.TooHard;
        return out.items;
    }

    /// `p · c · m`.
    pub fn mulTerm(self: *Ctx, p: Poly, c: Q, m: Mono) Error!Poly {
        if (c.isZero()) return &.{};
        const out = try self.arena.alloc(Term, p.len);
        for (p, out) |t, *o| o.* = .{ .c = try t.c.mul(c), .m = try self.monoMul(t.m, m) };
        return out;
    }

    pub fn scale(self: *Ctx, p: Poly, c: Q) Error!Poly {
        return self.mulTerm(p, c, try self.mono());
    }

    pub fn sub(self: *Ctx, a: Poly, b: Poly) Error!Poly {
        return self.add(a, try self.scale(b, try Q.one.neg()));
    }

    pub fn mul(self: *Ctx, a: Poly, b: Poly) Error!Poly {
        var out: Poly = &.{};
        for (b) |t| out = try self.add(out, try self.mulTerm(a, t.c, t.m));
        return out;
    }

    pub fn eql(a: Poly, b: Poly) bool {
        if (a.len != b.len) return false;
        for (a, b) |x, y| if (!x.c.eql(y.c) or order(x.m, y.m) != .eq) return false;
        return true;
    }
};

/// A basis element and its cofactors: `p = Σ cof[i]·gens[i]`.
const Element = struct { p: Poly, cof: []Poly };

/// Reduce `p` fully by `basis`, returning the remainder `r` and the multiples `a` subtracted:
/// `p = r + Σ_i a[i]·gens[i]`.
fn reduce(ctx: *Ctx, basis: []const Element, ngens: usize, p0: Poly) Error!struct { r: Poly, a: []Poly } {
    const a = try ctx.arena.alloc(Poly, ngens);
    @memset(a, &.{});
    var p = p0;
    var r: std.ArrayList(Term) = .empty;
    outer: while (p.len != 0) {
        ctx.steps += 1;
        if (ctx.steps > max_steps) return error.TooHard;
        const lt = p[0];
        for (basis) |g| {
            if (!divides(g.p[0].m, lt.m)) continue;
            const c = try lt.c.div(g.p[0].c);
            const m = try ctx.monoDiv(lt.m, g.p[0].m);
            p = try ctx.sub(p, try ctx.mulTerm(g.p, c, m));
            for (a, g.cof) |*ai, gi| {
                if (gi.len != 0) ai.* = try ctx.add(ai.*, try ctx.mulTerm(gi, c, m));
            }
            continue :outer;
        }
        try r.append(ctx.arena, lt);
        p = p[1..];
    }
    return .{ .r = r.items, .a = a };
}

/// Coefficients `c` with `goal = Σ c[i]·gens[i]`, or null when `goal` is not in the ideal the
/// generators span.
pub fn membership(ctx: *Ctx, gens: []const Poly, goal: Poly) Error!?[]Poly {
    var basis: std.ArrayList(Element) = .empty;
    for (gens, 0..) |g, i| {
        if (g.len == 0) continue;
        const cof = try ctx.arena.alloc(Poly, gens.len);
        @memset(cof, &.{});
        cof[i] = try ctx.constant(Q.one);
        try basis.append(ctx.arena, .{ .p = g, .cof = cof });
    }
    if (try tryGoal(ctx, basis.items, gens.len, goal)) |c| return c;

    const Pair = struct { i: usize, j: usize };
    var pairs: std.ArrayList(Pair) = .empty;
    for (0..basis.items.len) |j| for (0..j) |i| try pairs.append(ctx.arena, .{ .i = i, .j = j });
    var done: usize = 0;
    while (pairs.items.len != 0) {
        done += 1;
        if (done > max_pairs) return error.TooHard;
        const pr = pairs.orderedRemove(0);
        const gi = basis.items[pr.i];
        const gj = basis.items[pr.j];
        // Buchberger's first criterion: coprime leading monomials reduce to zero
        const coprime = for (gi.p[0].m, gj.p[0].m) |x, y| {
            if (x != 0 and y != 0) break false;
        } else true;
        if (coprime) continue;
        const l = try ctx.monoLcm(gi.p[0].m, gj.p[0].m);
        const ci = try Q.one.div(gi.p[0].c);
        const cj = try Q.one.div(gj.p[0].c);
        const mi = try ctx.monoDiv(l, gi.p[0].m);
        const mj = try ctx.monoDiv(l, gj.p[0].m);
        const s = try ctx.sub(try ctx.mulTerm(gi.p, ci, mi), try ctx.mulTerm(gj.p, cj, mj));
        const scof = try ctx.arena.alloc(Poly, gens.len);
        for (scof, gi.cof, gj.cof) |*o, x, y| o.* = try ctx.sub(try ctx.mulTerm(x, ci, mi), try ctx.mulTerm(y, cj, mj));
        const red = try reduce(ctx, basis.items, gens.len, s);
        if (red.r.len == 0) continue;
        const cof = try ctx.arena.alloc(Poly, gens.len);
        for (cof, scof, red.a) |*o, x, y| o.* = try ctx.sub(x, y);
        if (basis.items.len >= max_basis) return error.TooHard;
        try basis.append(ctx.arena, .{ .p = red.r, .cof = cof });
        const k = basis.items.len - 1;
        for (0..k) |i| try pairs.append(ctx.arena, .{ .i = i, .j = k });
        if (try tryGoal(ctx, basis.items, gens.len, goal)) |c| return c;
    }
    return null;
}

/// The goal's coefficients if it reduces to zero by `basis` (a member, whether or not the basis is
/// complete yet), else null.
fn tryGoal(ctx: *Ctx, basis: []const Element, ngens: usize, goal: Poly) Error!?[]Poly {
    const red = try reduce(ctx, basis, ngens, goal);
    if (red.r.len != 0) return null;
    return red.a;
}

test "membership: y³ − 1 from xy − 1 and x − y² is (xy − 1) − y·(x − y²)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    var ctx: Ctx = .{ .arena = arena_state.allocator(), .nvars = 2 };
    const x = try ctx.variable(0);
    const y = try ctx.variable(1);
    const one = try ctx.constant(Q.one);
    const f1 = try ctx.sub(try ctx.mul(x, y), one);
    const f2 = try ctx.sub(x, try ctx.mul(y, y));
    const goal = try ctx.sub(try ctx.mul(y, try ctx.mul(y, y)), one);
    const c = (try membership(&ctx, &.{ f1, f2 }, goal)).?;
    const back = try ctx.add(try ctx.mul(c[0], f1), try ctx.mul(c[1], f2));
    try testing.expect(Ctx.eql(back, goal));
}

test "membership: x is not in the ideal of x² (a radical member is not a member)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    var ctx: Ctx = .{ .arena = arena_state.allocator(), .nvars = 1 };
    const x = try ctx.variable(0);
    try testing.expect((try membership(&ctx, &.{try ctx.mul(x, x)}, x)) == null);
}

test "membership: a member found only after completing the basis" {
    // gens x² − y and xy − 1; the goal y² − x is in the ideal (y·(x² − y) − x·(xy − 1) = x − y²)
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    var ctx: Ctx = .{ .arena = arena_state.allocator(), .nvars = 2 };
    const x = try ctx.variable(0);
    const y = try ctx.variable(1);
    const one = try ctx.constant(Q.one);
    const f1 = try ctx.sub(try ctx.mul(x, x), y);
    const f2 = try ctx.sub(try ctx.mul(x, y), one);
    const goal = try ctx.sub(try ctx.mul(y, y), x);
    const c = (try membership(&ctx, &.{ f1, f2 }, goal)).?;
    const back = try ctx.add(try ctx.mul(c[0], f1), try ctx.mul(c[1], f2));
    try testing.expect(Ctx.eql(back, goal));
}
