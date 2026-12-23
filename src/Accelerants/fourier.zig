//! Fourier–Motzkin refutation over ℚ, with the multipliers kept: given rows `pᵢ > 0` (strict),
//! `pᵢ ≥ 0` (nonstrict) and `pᵢ = 0` (equations), find integers `mᵢ` — nonnegative on the order
//! rows, of either sign on the equations, positive on at least one strict row — with
//! `Σ mᵢ·pᵢ ≡ 0`. Such a combination sums to `0 > 0`, which is the contradiction a certificate
//! replays.
//!
//! Each distinct non-constant MONOMIAL of the rows is one variable, so a product `x·y` is as
//! opaque here as an atom: the procedure is linear in the monomials. The caller includes the
//! row `1 > 0` (`zeroLessThanOne`), which absorbs any constant left over: a combination summing to
//! a constant `k ≤ 0` becomes `0` with `-k` more copies of it.
//!
//! A PURE computation over `groebner` polynomials: no term pool, no kernel. Returns null when the
//! rows are satisfiable, `error.TooHard` past its bounds.

const std = @import("std");
const Allocator = std.mem.Allocator;
const groebner = @import("groebner.zig");
const Q = groebner.Q;
const Poly = groebner.Poly;
const Mono = groebner.Mono;

pub const Error = groebner.Error;

pub const Kind = enum { strict, nonstrict, eq };
pub const Row = struct { poly: Poly, kind: Kind };

/// the most rows one elimination may hold
const max_rows = 2000;

/// A linear row over the monomial variables: `Σ coeffs[v]·v + konst ⋈ 0`, and the combination of
/// the original rows it is.
const Lin = struct { coeffs: []Q, konst: Q, mult: []Q, kind: Kind };

/// Multipliers refuting `rows`, or null when they are satisfiable over ℚ.
pub fn refute(arena: Allocator, rows: []const Row) Error!?[]i128 {
    return eliminate(arena, rows, null);
}

/// A point satisfying satisfiable `rows`: a value for each monomial variable. A monomial not
/// listed is unconstrained, so any value (zero, say) extends the point. Null when the rows are
/// unsatisfiable.
pub const Model = struct {
    monos: []const Mono,
    values: []const Q,

    /// the value of `p` at this point, an unlisted monomial taken as zero
    pub fn eval(self: Model, p: Poly) error{TooHard}!Q {
        var acc = Q.zero;
        for (p) |t| {
            if (isConstant(t.m)) {
                acc = try acc.add(t.c);
                continue;
            }
            for (self.monos, self.values) |m, v| if (std.mem.eql(u16, m, t.m)) {
                acc = try acc.add(try t.c.mul(v));
            };
        }
        return acc;
    }
};

pub fn model(arena: Allocator, rows: []const Row) Error!?Model {
    var trace: Trace = .{};
    if (try eliminate(arena, rows, &trace) != null) return null;
    const nv = trace.monos.len;
    const values = try arena.alloc(Q, nv);
    @memset(values, Q.zero);
    // the eliminated variables, last first: each lies between its stage's bounds
    var v = trace.stages.items.len;
    while (v > 0) {
        v -= 1;
        var lo: ?Q = null;
        var hi: ?Q = null;
        for (trace.stages.items[v]) |l| {
            const c = l.coeffs[v];
            if (c.isZero() or l.kind == .eq) continue;
            var rest = l.konst;
            for (l.coeffs, values, 0..) |cu, x, u| if (u != v) {
                rest = try rest.add(try cu.mul(x));
            };
            const bound = try (try rest.neg()).div(c);
            // satisfiable rows leave a nonempty interval, so its midpoint (or its one point,
            // when a pair of nonstrict bounds meet) satisfies every bound
            if (c.n > 0) {
                if (lo == null or less(lo.?, bound)) lo = bound;
            } else if (hi == null or less(bound, hi.?)) hi = bound;
        }
        values[v] = if (lo != null and hi != null)
            (if (Q.eql(lo.?, hi.?)) lo.? else try (try lo.?.add(hi.?)).div(Q.int(2)))
        else if (lo) |l| try l.add(Q.one) else if (hi) |h| try h.add(Q.int(-1)) else Q.zero;
    }
    // the pivoted variables, last pivot first, from their equations
    var k = trace.pivots.items.len;
    while (k > 0) {
        k -= 1;
        const pv = trace.pivots.items[k];
        var rest = pv.row.konst;
        for (pv.row.coeffs, values, 0..) |cu, x, u| if (u != pv.v) {
            rest = try rest.add(try cu.mul(x));
        };
        values[pv.v] = try (try rest.neg()).div(pv.row.coeffs[pv.v]);
    }
    return .{ .monos = trace.monos, .values = values };
}

fn less(a: Q, b: Q) bool {
    return @as(i256, a.n) * b.d < @as(i256, b.n) * a.d;
}

/// What an elimination did, for `model` to retrace: the variables, each equation pivot, and the
/// rows standing before each variable's Fourier–Motzkin step.
const Trace = struct {
    monos: []const Mono = &.{},
    pivots: std.ArrayList(struct { v: usize, row: Lin }) = .empty,
    stages: std.ArrayList([]const Lin) = .empty,
};

fn eliminate(arena: Allocator, rows: []const Row, trace: ?*Trace) Error!?[]i128 {
    // the variables: the distinct non-constant monomials
    var monos: std.ArrayList(Mono) = .empty;
    for (rows) |r| for (r.poly) |t| {
        if (isConstant(t.m)) continue;
        for (monos.items) |m| {
            if (std.mem.eql(u16, m, t.m)) break;
        } else try monos.append(arena, t.m);
    };
    const nv = monos.items.len;
    if (trace) |tr| tr.monos = monos.items;

    var lins: std.ArrayList(Lin) = .empty;
    for (rows, 0..) |r, i| {
        const l: Lin = .{ .coeffs = try arena.alloc(Q, nv), .konst = Q.zero, .mult = try arena.alloc(Q, rows.len), .kind = r.kind };
        @memset(l.coeffs, Q.zero);
        @memset(l.mult, Q.zero);
        l.mult[i] = Q.one;
        var konst = Q.zero;
        for (r.poly) |t| {
            if (isConstant(t.m)) {
                konst = try konst.add(t.c);
                continue;
            }
            for (monos.items, 0..) |m, v| if (std.mem.eql(u16, m, t.m)) {
                l.coeffs[v] = try l.coeffs[v].add(t.c);
            };
        }
        var with_konst = l;
        with_konst.konst = konst;
        try lins.append(arena, with_konst);
    }

    // equations first: each pivots one variable out of every other row
    while (true) {
        if (try contradiction(arena, lins.items, rows)) |m| return m;
        const pivot = for (lins.items, 0..) |l, i| {
            if (l.kind == .eq) if (firstVar(l)) |v| break .{ i, v };
        } else break;
        const p = lins.items[pivot[0]];
        if (trace) |tr| try tr.pivots.append(arena, .{ .v = pivot[1], .row = p });
        var next: std.ArrayList(Lin) = .empty;
        for (lins.items, 0..) |l, i| {
            if (i == pivot[0]) continue;
            const c = l.coeffs[pivot[1]];
            if (c.isZero()) {
                try next.append(arena, l);
                continue;
            }
            // l - (c / p_v)·p: the variable cancels; an equation's multiplier may be negative
            try next.append(arena, try combine(arena, Q.one, l, try (try c.div(p.coeffs[pivot[1]])).neg(), p, l.kind));
        }
        lins = next;
    }

    // then the strict rows, one variable at a time
    for (0..nv) |v| {
        if (try contradiction(arena, lins.items, rows)) |m| return m;
        if (trace) |tr| try tr.stages.append(arena, lins.items);
        var next: std.ArrayList(Lin) = .empty;
        var pos: std.ArrayList(Lin) = .empty;
        var neg: std.ArrayList(Lin) = .empty;
        for (lins.items) |l| {
            const c = l.coeffs[v];
            if (c.isZero()) {
                try next.append(arena, l);
            } else if (l.kind == .eq) {
                // an equation left with this variable has every variable before it gone; it
                // constrains nothing the strict rows need, so it is dropped
                continue;
            } else if (c.n > 0) try pos.append(arena, l) else try neg.append(arena, l);
        }
        for (pos.items) |p| for (neg.items) |n| {
            if (next.items.len >= max_rows) return error.TooHard;
            // (-c_n)·p + c_p·n, both multipliers positive; strict when either row is
            const kind: Kind = if (p.kind == .strict or n.kind == .strict) .strict else .nonstrict;
            try next.append(arena, try combine(arena, try n.coeffs[v].neg(), p, p.coeffs[v], n, kind));
        };
        lins = next;
    }
    return try contradiction(arena, lins.items, rows);
}

fn isConstant(m: Mono) bool {
    for (m) |e| if (e != 0) return false;
    return true;
}

fn firstVar(l: Lin) ?usize {
    for (l.coeffs, 0..) |c, v| if (!c.isZero()) return v;
    return null;
}

/// a·x + b·y, of `kind`
fn combine(arena: Allocator, a: Q, x: Lin, b: Q, y: Lin, kind: Kind) Error!Lin {
    const out: Lin = .{ .coeffs = try arena.alloc(Q, x.coeffs.len), .konst = try (try a.mul(x.konst)).add(try b.mul(y.konst)), .mult = try arena.alloc(Q, x.mult.len), .kind = kind };
    for (out.coeffs, x.coeffs, y.coeffs) |*o, p, q| o.* = try (try a.mul(p)).add(try b.mul(q));
    for (out.mult, x.mult, y.mult) |*o, p, q| o.* = try (try a.mul(p)).add(try b.mul(q));
    return out;
}

/// A row with no variable left that cannot hold — a strict row `k > 0` with `k ≤ 0`, a nonstrict
/// `k ≥ 0` with `k < 0`, or an equation `k = 0` with `k ≠ 0` — as integer multipliers summing the rows to exactly `0`, the
/// constant absorbed by the `1 > 0` row (the first constant strict row).
fn contradiction(arena: Allocator, lins: []const Lin, rows: []const Row) Error!?[]i128 {
    const one_row = for (rows, 0..) |r, i| {
        if (r.kind == .strict and r.poly.len == 1 and isConstant(r.poly[0].m) and r.poly[0].c.n > 0) break i;
    } else null;
    for (lins) |l| {
        if (firstVar(l) != null) continue;
        var mult = l.mult;
        var konst = l.konst;
        switch (l.kind) {
            .strict => if (konst.n > 0) continue,
            .nonstrict => if (konst.n >= 0) continue,
            .eq => {
                if (konst.isZero()) continue;
                if (konst.n > 0) {
                    // an equation's sign is free: turn it to a negative constant
                    const flipped = try arena.alloc(Q, mult.len);
                    for (flipped, mult) |*o, m| o.* = try m.neg();
                    mult = flipped;
                    konst = try konst.neg();
                }
            },
        }
        // the combination sums to the constant `konst ≤ 0`; `-konst` copies of `1 > 0` make it 0
        var out = try arena.dupe(Q, mult);
        if (!konst.isZero()) {
            const oi = one_row orelse continue;
            const unit = rows[oi].poly[0].c;
            out[oi] = try out[oi].add(try (try konst.neg()).div(unit));
        }
        return try integral(arena, out, rows);
    }
    return null;
}

/// The multipliers over a common denominator, divided by their content; null when no strict row
/// is used (the contradiction must come from a strict row).
fn integral(arena: Allocator, mult: []const Q, rows: []const Row) Error!?[]i128 {
    var den: i128 = 1;
    for (mult) |m| den = try lcm(den, m.d);
    const out = try arena.alloc(i128, mult.len);
    var g: u128 = 0;
    var strict_used = false;
    for (mult, out, rows) |m, *o, r| {
        o.* = std.math.mul(i128, m.n, @divExact(den, m.d)) catch return error.TooHard;
        if (o.* != 0) g = if (g == 0) @abs(o.*) else std.math.gcd(g, @abs(o.*));
        if (r.kind == .strict and o.* > 0) strict_used = true;
    }
    if (!strict_used) return null;
    const gi: i128 = @intCast(g);
    for (out) |*o| o.* = @divExact(o.*, gi);
    return out;
}

fn lcm(a: i128, b: i128) error{TooHard}!i128 {
    const g = std.math.gcd(@abs(a), @abs(b));
    const q: i128 = @intCast(@abs(a) / g);
    return std.math.mul(i128, q, @intCast(@abs(b))) catch error.TooHard;
}

// --- tests ---

const testing = std.testing;

fn linear(arena: Allocator, ctx: *groebner.Ctx, coeffs: []const i128, konst: i128) !Poly {
    var p: Poly = try ctx.constant(Q.int(konst));
    for (coeffs, 0..) |c, v| {
        if (c == 0) continue;
        p = try ctx.add(p, try ctx.scale(try ctx.variable(v), Q.int(c)));
    }
    _ = arena;
    return p;
}

test "x > 0 and -x > 0 refute with multipliers 1, 1" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 1 };
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{1}, 0), .kind = .strict },
        .{ .poly = try linear(a, &ctx, &.{-1}, 0), .kind = .strict },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    const m = (try refute(a, &rows)).?;
    try testing.expectEqualSlices(i128, &.{ 1, 1, 0 }, m);
}

test "2x < 2y and y <= x (as y - x = 0 here) refute through the equation" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 2 };
    const rows = [_]Row{
        // 2y - 2x > 0
        .{ .poly = try linear(a, &ctx, &.{ -2, 2 }, 0), .kind = .strict },
        // x - y = 0
        .{ .poly = try linear(a, &ctx, &.{ 1, -1 }, 0), .kind = .eq },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    const m = (try refute(a, &rows)).?;
    try testing.expectEqualSlices(i128, &.{ 1, 2, 0 }, m);
}

test "x > 0 and 1 - x > 0 are satisfiable" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 1 };
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{1}, 0), .kind = .strict },
        .{ .poly = try linear(a, &ctx, &.{-1}, 1), .kind = .strict },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    try testing.expect((try refute(a, &rows)) == null);
}

test "a leftover constant is absorbed by the 1 > 0 row" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 1 };
    // x - 3 > 0 and 1 - x > 0: sum is -2 > 0
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{1}, -3), .kind = .strict },
        .{ .poly = try linear(a, &ctx, &.{-1}, 1), .kind = .strict },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    const m = (try refute(a, &rows)).?;
    try testing.expectEqualSlices(i128, &.{ 1, 1, 2 }, m);
}

test "a nonstrict row: x >= 0 and -x - 1 >= 0 refute through 1 > 0" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 1 };
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{1}, 0), .kind = .nonstrict },
        .{ .poly = try linear(a, &ctx, &.{-1}, -1), .kind = .nonstrict },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    const m = (try refute(a, &rows)).?;
    try testing.expectEqualSlices(i128, &.{ 1, 1, 1 }, m);
}

test "two nonstrict rows x >= 0 and -x >= 0 are satisfiable" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 1 };
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{1}, 0), .kind = .nonstrict },
        .{ .poly = try linear(a, &ctx, &.{-1}, 0), .kind = .nonstrict },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    try testing.expect((try refute(a, &rows)) == null);
}

test "a model of x > 0, 1 - x > 0 lies strictly between" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var ctx: groebner.Ctx = .{ .arena = a, .nvars = 2 };
    const rows = [_]Row{
        .{ .poly = try linear(a, &ctx, &.{ 1, 0 }, 0), .kind = .strict },
        .{ .poly = try linear(a, &ctx, &.{ -1, 0 }, 1), .kind = .strict },
        // y = x + x
        .{ .poly = try linear(a, &ctx, &.{ 2, -1 }, 0), .kind = .eq },
        .{ .poly = try ctx.constant(Q.one), .kind = .strict },
    };
    const m = (try model(a, &rows)).?;
    for (rows) |r| {
        const v = try m.eval(r.poly);
        switch (r.kind) {
            .strict => try testing.expect(v.n > 0),
            .nonstrict => try testing.expect(v.n >= 0),
            .eq => try testing.expect(v.isZero()),
        }
    }
}
