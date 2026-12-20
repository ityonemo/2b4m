//! What the AST's `render` methods write to: source text being laid out.
//!
//! A `render` method says how its node reads; the canvas owns what all of them share — the
//! current column, the width limit, and where comments go.
//!
//! SPACING IS PENDING until the next text is written. `space`, `line` and `blank` only record
//! what should separate the last text from the next, so a comment can still be placed between
//! the two: a trailing comment joins the line just written, a comment block takes lines of its
//! own.
//!
//! COMMENTS HAVE NO NODE, only a position (`ast.Trivia`). `reach(at)` writes every one that
//! starts before `at`, and `token` reaches its own position first, so one in the middle of a
//! formula survives without any `render` method knowing it is there.
//!
//! A GENERATED declaration (an accelerant's certificate) has tokens with no source text: their
//! names live in the interner, which `init` then takes. Such a tree has no comments either.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Token = @import("lexer.zig").Token;
const ast = @import("ast.zig");
const InternPool = @import("InternPool.zig");

const Canvas = @This();

/// The column a line is broken to stay within, unless its indent leaves less than `min_room`:
/// a deeply nested line then gets `min_room` columns past its indent. A single token longer than
/// the limit overflows.
pub const width = 100;
const min_room = 60;

pub const Error = Allocator.Error;

arena: Allocator,
source: []const u8,
/// spells the tokens that have no source text; null for a parsed file
interner: ?*const InternPool = null,
/// in source order; `next_trivia` is the first one not written yet
trivia: []const ast.Trivia,
next_trivia: usize = 0,
out: std.ArrayList(u8) = .empty,
/// columns used on the current line
column: usize = 0,
gap: Gap = .none,
/// the indent of the line a pending `.line` or `.blank` starts
indent: usize = 0,
/// the indent of the line being written, which a break forced by a comment continues from
line_indent: usize = 0,
/// the last thing written was `verbatim`
ended_verbatim: bool = false,

const Gap = enum { none, space, line, blank };

pub fn init(arena: Allocator, source: []const u8, trivia: []const ast.Trivia) Canvas {
    return .{ .arena = arena, .source = source, .trivia = trivia };
}

/// A canvas for a generated declaration, whose tokens the interner spells.
/// A real token in it (one copied from a step) spells from `source`.
pub fn initGenerated(arena: Allocator, source: []const u8, interner: *const InternPool) Canvas {
    return .{ .arena = arena, .source = source, .trivia = &.{}, .interner = interner };
}

/// Separate the last text from the next with one space.
pub fn space(self: *Canvas) void {
    if (self.gap == .none) self.gap = .space;
}

/// Start a new line at `indent` before the next text.
pub fn line(self: *Canvas, indent: usize) void {
    if (self.gap != .blank) self.gap = .line;
    self.indent = indent;
}

/// Leave one blank line before the next text, which starts at column 0.
pub fn blank(self: *Canvas) void {
    self.gap = .blank;
    self.indent = 0;
}

/// Write `bytes`, which holds no line break, after settling the pending gap.
pub fn text(self: *Canvas, bytes: []const u8) Error!void {
    switch (self.gap) {
        .none => {},
        .space => {
            try self.out.append(self.arena, ' ');
            self.column += 1;
        },
        .line, .blank => {
            if (!self.atLineStart()) try self.out.append(self.arena, '\n');
            if (self.gap == .blank and self.out.items.len != 0) try self.out.append(self.arena, '\n');
            try self.out.appendNTimes(self.arena, ' ', self.indent);
            self.column = self.indent;
            self.line_indent = self.indent;
        },
    }
    self.gap = .none;
    self.ended_verbatim = false;
    try self.out.appendSlice(self.arena, bytes);
    self.column += bytes.len;
}

/// Write a token, after every comment that precedes it.
pub fn token(self: *Canvas, t: Token) Error!void {
    try self.reach(t.start);
    try self.text(self.spelling(t));
}

/// The text of a token, for a caller building a string of its own. A generated token spells
/// its interned name with every mangle trimmed: `{hash}` (accelerant naming), `#` (hygiene),
/// `$`. A `.symbol` token spells its entity's name, an anonymous one as `_`.
pub fn spelling(self: *const Canvas, t: Token) []const u8 {
    const interner = self.interner orelse return self.source[t.start..t.end];
    if (t.tag == .symbol) {
        // a namespaced symbol token carries the NAME itself; the exact and term-derived forms
        // carry the entity (see Elab.resolveSymbolTok)
        if (t.qualifier != .universe and t.qualifier != InternPool.Index.none) return interner.stringBytes(t.name);
        const name = interner.nameOf(t.name);
        return if (name == InternPool.Index.none) "_" else interner.stringBytes(name);
    }
    if (t.start != t.end or t.name == InternPool.Index.none) return self.source[t.start..t.end];
    const bytes = interner.stringBytes(t.name);
    var end = bytes.len;
    for ([_]u8{ '{', '#', '$' }) |ch| {
        if (std.mem.indexOfScalar(u8, bytes, ch)) |i| end = @min(end, i);
    }
    return bytes[0..end];
}

/// The text of a step label or a reference to one. A generated label is `freshNamed`
/// (`simplify#7`): every label of one producer shares the stem, so it spells as the kebab
/// label `simplify-7`, which is unique and legal, where trimming would collide them.
pub fn labelSpelling(self: *const Canvas, t: Token) Error![]const u8 {
    const interner = self.interner orelse return self.spelling(t);
    if (t.tag == .symbol or t.start != t.end or t.name == InternPool.Index.none) return self.spelling(t);
    const bytes = interner.stringBytes(t.name);
    const i = std.mem.indexOfScalar(u8, bytes, '#') orelse return bytes;
    return std.mem.concat(self.arena, u8, &.{ bytes[0..i], "-", bytes[i + 1 ..] });
}

/// How many columns a token takes.
pub fn widthOf(self: *const Canvas, t: Token) usize {
    return self.spelling(t).len;
}

/// Write every comment that starts before `at`, keeping the pending gap for what follows.
pub fn reach(self: *Canvas, at: u32) Error!void {
    while (self.peekTrivia(at)) |item| {
        self.next_trivia += 1;
        try self.place(item);
    }
}

/// The next unwritten comment or prose, if it starts before `at`. For a caller that decides
/// the spacing around each one (`ast.File.render`); take it with `next_trivia += 1`.
pub fn peekTrivia(self: *const Canvas, at: u32) ?ast.Trivia {
    if (self.next_trivia >= self.trivia.len) return null;
    const item = self.trivia[self.next_trivia];
    return if (item.at < at) item else null;
}

/// Write one comment or stretch of prose on the lines it needs, then start a new line.
pub fn place(self: *Canvas, item: ast.Trivia) Error!void {
    const indent = if (self.gap == .line or self.gap == .blank) self.indent else self.line_indent + 2;
    switch (item.kind) {
        .trailing => {
            const pending = self.gap;
            self.gap = if (self.atLineStart()) .none else .space;
            try item.render(self);
            self.gap = if (pending == .blank) .blank else .line;
        },
        .block, .prose => {
            if (self.gap == .none or self.gap == .space) self.gap = .line;
            self.indent = indent;
            try item.render(self);
            self.gap = .line;
        },
    }
    self.indent = indent;
}

/// Copy `bytes` through unchanged, from the start of a line.
pub fn verbatim(self: *Canvas, bytes: []const u8) Error!void {
    if (!self.atLineStart()) try self.out.append(self.arena, '\n');
    try self.out.appendSlice(self.arena, bytes);
    self.gap = .none;
    self.column = 0;
    self.ended_verbatim = true;
}

fn atLineStart(self: *const Canvas) bool {
    return self.out.items.len == 0 or self.out.items[self.out.items.len - 1] == '\n';
}

/// The column the next text would start at.
pub fn nextColumn(self: *const Canvas) usize {
    return switch (self.gap) {
        .none => self.column,
        .space => self.column + 1,
        .line, .blank => self.indent,
    };
}

/// Do `len` more columns fit on the line the next text lands on?
pub fn fits(self: *const Canvas, len: usize) bool {
    const indent = if (self.gap == .line or self.gap == .blank) self.indent else self.line_indent;
    return self.nextColumn() + len <= @max(width, indent + min_room);
}

/// The finished text. A file ends in a newline unless it ends in prose, which is copied as is.
pub fn finish(self: *Canvas) Error![]const u8 {
    if (!self.atLineStart() and !self.ended_verbatim) try self.out.append(self.arena, '\n');
    return self.out.items;
}

// --- tests ---

const testing = std.testing;

test "a generated token spells its interned name with the mangle trimmed; a label keeps its number" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var interner = try InternPool.init(arena);
    const canvas: Canvas = .initGenerated(arena, "abc foo", &interner);
    const hygienic: Token = .{ .tag = .identifier, .start = 0, .end = 0, .name = try interner.internString("x#3") };
    try testing.expectEqualStrings("x", canvas.spelling(hygienic));
    try testing.expectEqualStrings("x-3", try canvas.labelSpelling(hygienic));
    const mangled: Token = .{ .tag = .identifier, .start = 0, .end = 0, .name = try interner.internString("lemma{m2}") };
    try testing.expectEqualStrings("lemma", canvas.spelling(mangled));
    const real: Token = .{ .tag = .identifier, .start = 4, .end = 7 };
    try testing.expectEqualStrings("foo", canvas.spelling(real));
    try testing.expectEqual(@as(usize, 3), canvas.widthOf(real));
}
