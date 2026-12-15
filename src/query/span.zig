//! Source text of AST pieces, for the queries that print what an author wrote: a formula's
//! token span, rebalanced and whitespace-collapsed. No pretty-printer — the source IS the
//! rendering.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const Token = @import("../lexer.zig").Token;

/// Surface syntax of a formula: the source slice spanning all its tokens, with
/// internal runs of whitespace/newlines collapsed to a single space. Faithful
/// to what was written, no pretty-printer needed.
///
/// The AST stores only content tokens, not the structural `(`/`)` around a call
/// or explicit-paren group — so the token span can omit a trailing `)` (a
/// call's close) or a leading `(` (a wrapping group). Rebalance by scanning the
/// source outward: consume one `)` forward per unmatched `(`, and one `(`
/// backward per unmatched `)`.
pub fn formulaText(arena: Allocator, source: []const u8, e: *const ast.Expr) ![]const u8 {
    const s = formulaSpan(arena, source, e);
    return collapse(arena, source[s.lo..s.hi]);
}

/// The byte range `formulaText` renders: the formula's token span, rebalanced.
pub const Span = struct { lo: u32, hi: u32 };

pub fn formulaSpan(arena: Allocator, source: []const u8, e: *const ast.Expr) Span {
    var lo: u32 = std.math.maxInt(u32);
    var hi: u32 = 0;
    spanExpr(arena, e, &lo, &hi);

    // A NULLARY call (`q()`) spans only its callee — there are no argument tokens to
    // carry the span past the parens, and a balance count cannot see them because they
    // sit outside the span. Take them explicitly, so a nullary predicate prints with the
    // parens it must be written with.
    if (hi < source.len and source[hi] == '(') {
        var j = hi + 1;
        while (j < source.len and (source[j] == ' ' or source[j] == '\t')) j += 1;
        if (j < source.len and source[j] == ')') hi = j + 1;
    }

    return balance(source, lo, hi);
}

/// Widen `source[lo..hi]` until its parentheses balance. The DEPTH PROFILE decides, not the
/// net count: `(A) and (B)` spanned from `A` to `B` reads `A) and (B`, whose count is even
/// but whose depth dips to -1 — one `(` sits before the span and one `)` after it.
pub fn balance(source: []const u8, lo_in: u32, hi_in: u32) Span {
    var lo = lo_in;
    var hi = hi_in;
    var depth: i32 = 0;
    var lowest: i32 = 0;
    for (source[lo..hi]) |c| {
        if (c == '(') depth += 1;
        if (c == ')') depth -= 1;
        lowest = @min(lowest, depth);
    }
    // each dip below zero closes a `(` that opened before the span: walk back to it.
    var need_open = -lowest;
    while (need_open > 0 and lo > 0) {
        lo -= 1;
        if (source[lo] == '(') need_open -= 1;
    }
    // every `(` left open at the end, the reopened ones included, closes after the span.
    var need_close = depth - lowest;
    while (need_close > 0 and hi < source.len) : (hi += 1) {
        if (source[hi] == ')') need_close -= 1;
    }
    return .{ .lo = lo, .hi = hi };
}

fn spanTok(t: Token, lo: *u32, hi: *u32) void {
    if (t.start < lo.*) lo.* = t.start;
    if (t.end > hi.*) hi.* = t.end;
}

/// Fold over the expr tree accumulating the min/max token offsets. Iterative
/// work-stack (span is order-independent, so no ordering constraint on the walk).
fn spanExpr(arena: Allocator, root: *const ast.Expr, lo: *u32, hi: *u32) void {
    var stack: std.ArrayList(*const ast.Expr) = .empty;
    stack.append(arena, root) catch return;
    while (stack.pop()) |e| {
        switch (e.*) {
            .name => |t| spanTok(t, lo, hi),
            .call => |c| {
                spanTok(c.callee, lo, hi);
                for (c.args) |a| stack.append(arena, a) catch return;
            },
            .binary => |b| {
                spanTok(b.tok, lo, hi);
                stack.append(arena, b.lhs) catch return;
                stack.append(arena, b.rhs) catch return;
            },
            .not => |n| {
                spanTok(n.tok, lo, hi);
                stack.append(arena, n.operand) catch return;
            },
            .quant => |q| {
                spanTok(q.tok, lo, hi);
                for (q.binders) |b| {
                    spanTok(b.name, lo, hi);
                    spanTok(b.sort, lo, hi);
                }
                stack.append(arena, q.body) catch return;
            },
            .lambda => |l| {
                spanTok(l.tok, lo, hi);
                for (l.binders) |b| {
                    spanTok(b.name, lo, hi);
                    spanTok(b.sort, lo, hi);
                }
                stack.append(arena, l.body) catch return;
            },
        }
    }
}

/// Collapse internal whitespace runs (incl. newlines from a wrapped formula) to
/// single spaces; trim ends. Arena-allocated.
pub fn collapse(arena: Allocator, s: []const u8) ![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    var in_space = false;
    for (s) |c| {
        if (c == ' ' or c == '\t' or c == '\n' or c == '\r') {
            in_space = true;
            continue;
        }
        if (in_space and buf.items.len > 0) try buf.append(arena, ' ');
        in_space = false;
        try buf.append(arena, c);
    }
    return buf.toOwnedSlice(arena);
}
