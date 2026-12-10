//! `2b4m fmt`: strictly a whitespace and indentation normalizer.
//!
//! It reflows the token stream — line structure, indent depth, spacing
//! between tokens — and nothing else. It never checks or rewrites names and
//! never enforces naming conventions. Because it is token-based it does not
//! require the file to parse; it formats whatever lexes.
//!
//! Canonical shape (each proof step is a label-led block, Fitch-ledger style):
//!   - declarations at column 0, one per line
//!   - `proof` / `qed` at column 0
//!   - a step's LABEL is `@name |`, alone on its line, indented two spaces per
//!     block depth. The `@` sigil marks a definition (citations stay bare); it
//!     sits at the left margin so labels form a scannable gutter column
//!   - the step's statement (or block header `fix …`/`assume …`/`case …`)
//!     goes on the NEXT line, +2 under the label
//!   - the `[by ...]` justification (and a `case`'s split) aligns WITH the
//!     statement, one column beneath the label
//!   - a block's inner steps indent one more level (+2 past the block header);
//!     the closing `}` aligns with the header
//!   - comments preserved: standalone comments keep their own line (at the
//!     current indent); trailing comments stay attached to their line
//!   - blank lines collapse to at most one, preserved where the author put
//!     them
//!   - the author's line breaks WITHIN a statement are preserved; the
//!     continuation is re-indented two spaces past the line it continues
//!     (fmt decides indentation, not where formulas break)

const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer.zig");
const Token = lexer.Token;
const Tag = Token.Tag;

/// What a `}` closes. fmt tracks brace nesting to decide indentation, so it must
/// reject a file whose nesting is incoherent rather than drive `extra_depth`
/// negative (a panic in Debug, a wrapped counter and garbage indent in release).
pub const Diagnostic = struct {
    /// 1-based, as diagnostics everywhere else in the project are
    line: u32,
    col: u32,
    /// `<line>:<col>: error: <what>`, ready to print
    message: []const u8,
};

pub const Result = struct {
    /// the formatted source — only when `diagnostic == null`
    text: []const u8,
    diagnostic: ?Diagnostic,
};

/// Format `source`, or report the first brace imbalance. `fmt` is token-based and
/// does not need the file to PARSE, but it does need the braces to BALANCE, since
/// indentation is a function of nesting depth.
pub fn check(arena: Allocator, source: []const u8) Allocator.Error!Result {
    // Canonicalize the definition sections FIRST, on the TEXT, so everything downstream still
    // sees tokens in source order. Permuting the token slice instead does not work: `render`
    // computes `source[prev_end..tok.start]` to count blank lines between tokens, so a
    // reordered slice walks those offsets backwards and panics (`start index 160 is larger
    // than end index 119`). Source order is an invariant of the renderer, not an accident.
    const canonical = try canonicalizeSections(arena, source);

    // tokenize fully (with comments) for one-token lookahead
    var toks: std.ArrayList(Token) = .empty;
    var lex: lexer.Lexer = .init(canonical);
    lex.keep_comments = true;
    while (true) {
        const t = lex.next();
        try toks.append(arena, t);
        if (t.tag == .eof) break;
    }

    if (try braceImbalance(arena, canonical, toks.items)) |d|
        return .{ .text = canonical, .diagnostic = d };

    var out: std.Io.Writer.Allocating = .init(arena);
    render(&out.writer, canonical, toks.items) catch return error.OutOfMemory;
    return .{ .text = try out.toOwnedSlice(), .diagnostic = null };
}

/// Walk the token stream counting braces, so `render` can assume they balance.
/// Reports the FIRST problem: an unmatched `}`, or blocks still open at the `qed`
/// that ends a proof (or at end of file). Returns null when the file is sound.
fn braceImbalance(arena: Allocator, source: []const u8, toks: []const Token) Allocator.Error!?Diagnostic {
    var depth: u32 = 0;
    for (toks) |tok| switch (tok.tag) {
        .l_brace => depth += 1,
        .r_brace => {
            if (depth == 0) return try diagnose(arena, source, tok.start, "unbalanced '}}' — no open block to close", .{});
            depth -= 1;
        },
        // `qed` ends a proof, so every block it opened must be closed by now.
        // Reported here rather than at EOF because this is where the author can see it.
        .keyword_qed => {
            if (depth != 0) return try diagnose(arena, source, tok.start, "{d} block{s} left open at 'qed'", .{ depth, plural(depth) });
        },
        .eof => if (depth != 0) return try diagnose(arena, source, tok.start, "{d} block{s} left open at end of file", .{ depth, plural(depth) }),
        else => {},
    };
    return null;
}

fn plural(n: u32) []const u8 {
    return if (n == 1) "" else "s";
}

/// Render one diagnostic at a byte offset, resolving it to a 1-based line and column.
fn diagnose(arena: Allocator, source: []const u8, at: u32, comptime what: []const u8, args: anytype) Allocator.Error!Diagnostic {
    var line: u32 = 1;
    var line_start: u32 = 0;
    for (source[0..@min(at, source.len)], 0..) |c, i| {
        if (c == '\n') {
            line += 1;
            line_start = @intCast(i + 1);
        }
    }
    const col = at - line_start + 1;
    return .{
        .line = line,
        .col = col,
        .message = try std.fmt.allocPrint(arena, "{d}:{d}: error: " ++ what, .{ line, col } ++ args),
    };
}

/// Back-compatible shim: format, or return the source unchanged if the braces do
/// not balance. Prefer `check`, which reports WHY.
pub fn format(arena: Allocator, source: []const u8) Allocator.Error![]const u8 {
    return (try check(arena, source)).text;
}

/// The canonical order of a definition block's well-formedness sections, and the only place it
/// is defined. The PARSER accepts them in any order — they are independent obligations, so the
/// grammar imposes no sequence — and `fmt` settles on one so diffs stay stable and a reader
/// meets them in the same sequence every time.
///
/// Ordered weakest first: what the arms say about each other (`consistency:`), then about the
/// domain (`totality:`), then about the recursion (`termination:`), then what the implicit case
/// owes. `existence:` precedes `uniqueness:` because a value must exist before uniqueness means
/// anything.
const section_order = [_][]const u8{ "consistency", "totality", "termination", "existence", "uniqueness" };

/// Reorder each definition block's sections into `section_order`, on the TEXT.
///
/// LINE-BASED and deliberately conservative. A section is a line whose first word is a section
/// keyword; it owns that line plus any continuation lines (more-indented, or not starting with a
/// section keyword) up to the next section or the next unindented line. Runs are permuted whole,
/// so comments and continuations travel with the section they belong to.
///
/// Anything unexpected leaves the file untouched: a formatter that garbles an edge case is worse
/// than one that declines. In particular a run containing a line this cannot classify is skipped
/// entirely rather than partially reordered.
fn canonicalizeSections(arena: Allocator, source: []const u8) Allocator.Error![]const u8 {
    // first word of a line, ignoring leading space
    const firstWord = struct {
        fn f(line: []const u8) []const u8 {
            var a: usize = 0;
            while (a < line.len and (line[a] == ' ' or line[a] == '\t')) a += 1;
            var b = a;
            while (b < line.len and (std.ascii.isAlphanumeric(line[b]) or line[b] == '_')) b += 1;
            return line[a..b];
        }
    }.f;
    const rankOf = struct {
        fn f(w: []const u8) ?usize {
            for (section_order, 0..) |s, i| if (std.mem.eql(u8, w, s)) return i;
            return null;
        }
    }.f;

    // split into lines, keeping their extents
    var lines: std.ArrayList([]const u8) = .empty;
    var it = std.mem.splitScalar(u8, source, '\n');
    while (it.next()) |l| try lines.append(arena, l);

    // does any run need reordering?
    var needs = false;
    {
        var last: ?usize = null;
        for (lines.items) |l| {
            const w = firstWord(l);
            if (rankOf(w)) |r| {
                if (last) |prev| if (r < prev) {
                    needs = true;
                    break;
                };
                last = r;
            } else if (w.len != 0 and l.len != 0 and l[0] != ' ' and l[0] != '\t') {
                last = null; // an unindented non-section line ends the run
            }
        }
    }
    if (!needs) return source;

    var out: std.ArrayList([]const u8) = .empty;
    var i: usize = 0;
    while (i < lines.items.len) {
        const w = firstWord(lines.items[i]);
        if (rankOf(w) == null) {
            try out.append(arena, lines.items[i]);
            i += 1;
            continue;
        }
        // collect the run: each section plus its continuation lines
        const Chunk = struct { rank: usize, lines: []const []const u8 };
        var chunks: std.ArrayList(Chunk) = .empty;
        while (i < lines.items.len) {
            const rank = rankOf(firstWord(lines.items[i])) orelse break;
            const from = i;
            i += 1;
            while (i < lines.items.len) {
                const l = lines.items[i];
                if (l.len == 0) break; // a blank line ends the section
                if (rankOf(firstWord(l)) != null) break;
                if (l[0] != ' ' and l[0] != '\t') break; // unindented: a new declaration
                i += 1;
            }
            try chunks.append(arena, .{ .rank = rank, .lines = lines.items[from..i] });
        }
        // stable insertion sort by rank. The decrement is INSIDE the body: a
        // `: (b -= 1)` continue-expression still runs when `b` hits 0 and underflows `usize`.
        const items = chunks.items;
        for (1..items.len) |a| {
            var b = a;
            while (b > 0 and items[b - 1].rank > items[b].rank) {
                const tmp = items[b - 1];
                items[b - 1] = items[b];
                items[b] = tmp;
                b -= 1;
            }
        }
        for (items) |c| try out.appendSlice(arena, c.lines);
    }

    var buf: std.ArrayList(u8) = .empty;
    for (out.items, 0..) |l, n| {
        if (n != 0) try buf.append(arena, '\n');
        try buf.appendSlice(arena, l);
    }
    return buf.items;
}

/// Is `toks[i]` (an `.l_brace`) a `termination:` ENTRY PAIR — `{theorem, predicate}` — rather
/// than a block opener? The only `{` in the language that is not a block, so the formatter must
/// keep it inline instead of breaking the line and shifting the indent.
///
/// Decided LOCALLY from the four tokens that follow, not from a state machine spanning the
/// switch: a pair is exactly `{ identifier , identifier }`. A block header's brace is always
/// followed by a label or a declaration keyword, never by that shape, so there is no overlap.
fn isTerminationPair(toks: []const Token, i: usize) bool {
    if (i + 4 >= toks.len) return false;
    return toks[i + 1].tag == .identifier and
        toks[i + 2].tag == .comma and
        toks[i + 3].tag == .identifier and
        toks[i + 4].tag == .r_brace;
}

fn render(w: *std.Io.Writer, source: []const u8, toks: []const Token) std.Io.Writer.Error!void {
    var depth: u32 = 0; // block depth inside a proof
    var in_proof = false;
    var in_bracket = false; // inside a [by ...] justification
    var in_pair = false; // inside a `termination:` `{theorem, predicate}` entry (not a block)
    var line_empty = true; // nothing emitted on the current line yet
    var owner_indent: u32 = 0; // indent of the line being continued
    // the token after a step-label `|` opens the statement on its own line; it
    // becomes the OWNER of any wrapped continuation, so we re-anchor
    // `owner_indent` to its indent (not the label's) when it prints.
    var after_pipe = false;
    var prev_tag: Tag = .eof;
    var prev_end: u32 = 0;
    // Every block header (`fix`/`assume`/`unpack`/`case`) sits on a
    // label-continuation line (+2 past its label), so its body is one level
    // past that. Each open brace adds an extra indent level, undone at `}`.
    var extra_depth: u32 = 0; // extra indent levels currently in effect

    for (toks, 0..) |tok, i| {
        if (tok.tag == .eof) break;
        const text = source[tok.start..tok.end];
        const gap = newlineCount(source[prev_end..tok.start]);

        // where does this token want to go?
        const wants_new_line: bool, const indent: u32 = decide: {
            switch (tok.tag) {
                // inside [by ...], `axiom`/`theorem`/`model` are citations, not decls
                .keyword_theory, .keyword_forward, .keyword_sort, .keyword_const, .keyword_define, .keyword_oper, .keyword_pred, .keyword_fact, .keyword_axiom, .keyword_theorem, .keyword_lemma, .keyword_exercise, .keyword_hole, .keyword_model => {
                    if (in_bracket) break :decide .{ false, 0 };
                    break :decide .{ true, 0 };
                },
                .keyword_proof, .keyword_qed => break :decide .{ true, 0 },
                .comment => {
                    // standalone comments get their own line at context indent,
                    // aligned with the steps they annotate (so they carry the
                    // block's `extra_depth`, like labels/`[`/`case`/`}` do);
                    // trailing comments stay on the current line.
                    if (gap >= 1 or line_empty) break :decide .{ true, (depth + extra_depth) * 2 };
                    break :decide .{ false, 0 };
                },
                .identifier, .kebab_identifier, .at_label => {
                    // a step label: a (possibly kebab, possibly already
                    // `@`-sigiled) name directly before '|'
                    if (in_proof and i + 1 < toks.len and toks[i + 1].tag == .pipe) {
                        break :decide .{ true, (depth + extra_depth) * 2 };
                    }
                    break :decide .{ false, 0 };
                },
                .l_bracket => {
                    if (in_proof) break :decide .{ true, (depth + extra_depth) * 2 + 2 };
                    break :decide .{ false, 0 };
                },
                // `case` starts on its own line under the goal it justifies,
                // aligned with the goal statement (like a `[by ...]` line).
                .keyword_case => {
                    if (in_proof) break :decide .{ true, (depth + extra_depth) * 2 + 2 };
                    break :decide .{ false, 0 };
                },
                // a `}` aligns with the block header that opened it (which sits
                // one extra level in, on a label-continuation line), so it keeps
                // this block's still-in-effect extra level.
                // ...unless it closes a `termination:` entry pair, which is inline.
                .r_brace => {
                    if (in_pair) break :decide .{ false, 0 };
                    break :decide .{ true, (depth - 1 + extra_depth) * 2 };
                },
                else => break :decide .{ false, 0 },
            }
        };

        // a non-structural token on a fresh source line continues its
        // statement: keep the author's break, re-indent to owner + 2
        const continues = !wants_new_line and gap >= 1 and prev_tag != .eof;
        if ((wants_new_line or continues) and !line_empty) {
            try w.writeAll("\n");
            line_empty = true;
        }
        if (line_empty) {
            if (wants_new_line) {
                // author blank lines survive (collapsed to one)
                if (gap >= 2 and prev_tag != .eof) try w.writeAll("\n");
                try w.splatByteAll(' ', indent);
                // a standalone comment annotates the lines around it; it never OWNS the
                // continuation that follows (a model mapping after a comment keeps its indent).
                if (tok.tag != .comment) owner_indent = indent;
            } else {
                const line_indent = owner_indent + 2;
                try w.splatByteAll(' ', line_indent);
                // the statement opener directly after a `|` becomes the owner of
                // its own continuations, so re-anchor here (a plain wrapped line
                // keeps the existing owner).
                if (after_pipe) owner_indent = line_indent;
            }
            after_pipe = false;
        } else if (needSpace(prev_tag, tok.tag, in_pair)) {
            try w.writeAll(" ");
        }
        // a step label is emitted with the `@` sigil. `.at_label` text already
        // carries it; a bare name before `|` gets one prepended. This makes fmt
        // idempotent whether the source uses `@name |` or the old `name |`.
        const bare_label = (tok.tag == .identifier or tok.tag == .kebab_identifier) and
            in_proof and i + 1 < toks.len and toks[i + 1].tag == .pipe;
        if (bare_label) try w.writeAll("@");
        try w.writeAll(text);
        line_empty = false;

        // state transitions and forced line ends
        switch (tok.tag) {
            .keyword_proof => {
                in_proof = true;
                depth = 1;
                try w.writeAll("\n");
                line_empty = true;
            },
            .keyword_qed => {
                in_proof = false;
                depth = 0;
                extra_depth = 0;
                try w.writeAll("\n");
                line_empty = true;
            },
            .pipe => {
                // a step label sits alone on its line; the statement (or block
                // header) it introduces starts on the next line, indented +2 as
                // a continuation. `|` is only ever the step-label delimiter. That
                // next line owns any further continuations, so flag it.
                if (in_proof) {
                    try w.writeAll("\n");
                    line_empty = true;
                    after_pipe = true;
                }
            },
            .l_brace => if (isTerminationPair(toks, i)) {
                // a `termination:` entry pair stays INLINE: no newline, no depth change.
                in_pair = true;
            } else {
                // in a proof, every block header (`fix …`, `assume …`,
                // `case …`) sits on a label-continuation line, one level (+2)
                // past its label; its body is one level past THAT, so the brace
                // carries an extra indent level (undone at its matching `}`). A
                // top-level `{` (a `model … { … }` declaration body), by contrast,
                // opens at column 0 — its closing `}` returns to column 0, so it
                // gets NO extra_depth (only depth, keeping the r_brace math at 0).
                depth += 1;
                if (in_proof) extra_depth += 1;
                try w.writeAll("\n");
                line_empty = true;
            },
            .r_brace => if (in_pair) {
                in_pair = false;
            } else {
                if (in_proof) extra_depth -= 1;
                depth -= 1;
                try w.writeAll("\n");
                line_empty = true;
            },
            .l_bracket => in_bracket = true,
            .r_bracket => {
                in_bracket = false;
                try w.writeAll("\n");
                line_empty = true;
            },
            .comment => {
                try w.writeAll("\n");
                line_empty = true;
            },
            else => {},
        }

        prev_tag = tok.tag;
        prev_end = tok.end;
    }
    if (!line_empty) try w.writeAll("\n");
}

fn newlineCount(s: []const u8) u32 {
    var n: u32 = 0;
    for (s) |c| {
        if (c == '\n') n += 1;
    }
    return n;
}

/// spacing between two adjacent tokens on the same line.
///
/// `in_pair` is set inside a `termination:` entry pair, whose braces hug their contents
/// (`{thm, pred}`) rather than being spaced like a block's.
fn needSpace(prev: Tag, cur: Tag, in_pair: bool) bool {
    if (in_pair) {
        if (cur == .r_brace or prev == .l_brace) return false;
    }
    switch (cur) {
        .r_paren, .r_bracket, .comma, .dot, .colon, .semicolon => return false,
        // a step label reads `label |` — a space separates the tag from its pipe
        .pipe => return true,
        // `model(Instance)` / `import(NS)` cite with no space, like `arithmetic(peano)`
        // — `model`/`import` are keywords here, not identifiers, so admit them explicitly.
        .l_paren => return prev != .identifier and prev != .kebab_identifier and prev != .l_paren and prev != .keyword_model and prev != .keyword_theory,
        else => {},
    }
    switch (prev) {
        .l_paren, .l_bracket, .pipe => return prev == .pipe, // 'label| formula'
        else => return true,
    }
}

// --- tests ---

const testing = std.testing;

fn expectFmt(input: []const u8, expected: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const got = try format(arena_state.allocator(), input);
    try testing.expectEqualStrings(expected, got);
    // idempotency: formatting is a fixpoint
    const again = try format(arena_state.allocator(), got);
    try testing.expectEqualStrings(expected, again);
}

test "declarations normalize to one per line at column 0" {
    try expectFmt(
        "sort   Nat\n  const ZERO:Nat\noper succ( n:Nat ) => Nat\naxiom a:forall b:Nat ;succ(b)!=ZERO\n",
        "sort Nat\nconst ZERO: Nat\noper succ(n: Nat) => Nat\naxiom a: forall b: Nat; succ(b) != ZERO\n",
    );
}

test "a `hole` declaration is top-level: resets to column 0" {
    try expectFmt(
        "pred p()\n  hole h: p()\n",
        "pred p()\nhole h: p()\n",
    );
}

test "proof steps: label alone on its line; statement and justification aligned; block body +4" {
    try expectFmt(
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  outer| assume p() {   inner| p()
        \\  [by hypothesis outer]  }
        \\  conclusion| p() -> p() [by discharge outer]
        \\qed
        \\
    ,
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\    }
        \\  @conclusion |
        \\    p() -> p()
        \\    [by discharge outer]
        \\qed
        \\
    );
}

test "case: arms nest one level under `case`, closing brace aligns with it" {
    try expectFmt(
        \\pred p()
        \\pred q()
        \\theorem t: q()
        \\proof
        \\  d| p() or q() [by cite e]
        \\  r| q()
        \\  case d {
        \\  a| assume p() { c| q() [by hypothesis a] }
        \\  b| assume q() { c| q() [by hypothesis b] }
        \\  }
        \\qed
        \\
    ,
        \\pred p()
        \\pred q()
        \\theorem t: q()
        \\proof
        \\  @d |
        \\    p() or q()
        \\    [by cite e]
        \\  @r |
        \\    q()
        \\    case d {
        \\      @a |
        \\        assume p() {
        \\          @c |
        \\            q()
        \\            [by hypothesis a]
        \\        }
        \\      @b |
        \\        assume q() {
        \\          @c |
        \\            q()
        \\            [by hypothesis b]
        \\        }
        \\    }
        \\qed
        \\
    );
}

test "comments: standalone keeps its line at indent, trailing stays attached" {
    try expectFmt(
        \\// header
        \\pred p()
        \\theorem t: p()
        \\proof
        \\// why
        \\  conclusion| p() // trailing
        \\  [by cite missing]
        \\qed
        \\
    ,
        \\// header
        \\pred p()
        \\theorem t: p()
        \\proof
        \\  // why
        \\  @conclusion |
        \\    p() // trailing
        \\    [by cite missing]
        \\qed
        \\
    );
}

test "a standalone comment inside a model block does not re-anchor the mappings after it" {
    try expectFmt(
        \\sort Thing
        \\model M {
        \\  Thing: Thing
        \\  // why
        \\  Thing: Thing
        \\}
        \\
    ,
        \\sort Thing
        \\model M {
        \\  Thing: Thing
        \\  // why
        \\  Thing: Thing
        \\}
        \\
    );
}

test "blank lines collapse to one and survive where placed" {
    try expectFmt(
        "sort Nat\n\n\n\nconst ZERO: Nat\n",
        "sort Nat\n\nconst ZERO: Nat\n",
    );
}

test "standalone comment inside a nested block aligns with the steps (carries extra_depth)" {
    // a comment inside a `fix` block must indent to the block's step level, not
    // the shallower `depth*2` that ignores the brace's extra level.
    try expectFmt(
        \\pred p(a: Nat)
        \\theorem t: forall a: Nat; p(a)
        \\proof
        \\  g| fix a: Nat {
        \\  // why this step
        \\  s| p(a) [by cite e]
        \\  }
        \\  conclusion| forall a: Nat; p(a) [by generalize g]
        \\qed
        \\
    ,
        \\pred p(a: Nat)
        \\theorem t: forall a: Nat; p(a)
        \\proof
        \\  @g |
        \\    fix a: Nat {
        \\      // why this step
        \\      @s |
        \\        p(a)
        \\        [by cite e]
        \\    }
        \\  @conclusion |
        \\    forall a: Nat; p(a)
        \\    [by generalize g]
        \\qed
        \\
    );
}

test "wrapped formula continuation inside a nested block re-indents to owner + 2" {
    // the continuation of a multi-line formula indents two past the FORMULA
    // line (its owner), not two past the label — inside nested proof blocks the
    // owner is the formula, which sits at label + 2.
    try expectFmt(
        \\pred p(a: Nat, b: Nat)
        \\theorem t: forall a: Nat; p(a, a)
        \\proof
        \\  g| fix a: Nat {
        \\  s| forall b: Nat;
        \\  p(a, b)
        \\  [by cite e]
        \\  }
        \\  conclusion| forall a: Nat; p(a, a) [by generalize g]
        \\qed
        \\
    ,
        \\pred p(a: Nat, b: Nat)
        \\theorem t: forall a: Nat; p(a, a)
        \\proof
        \\  @g |
        \\    fix a: Nat {
        \\      @s |
        \\        forall b: Nat;
        \\          p(a, b)
        \\        [by cite e]
        \\    }
        \\  @conclusion |
        \\    forall a: Nat; p(a, a)
        \\    [by generalize g]
        \\qed
        \\
    );
}

test "author line breaks within statements survive; continuation re-indents to +2" {
    try expectFmt(
        \\axiom induction(prop(Nat)):
        \\      prop(ZERO) -> forall n: Nat; prop(n)
        \\theorem t: forall n: Nat.
        \\ is_zero(n)
        \\proof
        \\  conclusion| forall n: Nat; is_zero(n)
        \\    [by instantiate induction((fun k: Nat => is_zero(k))) base step]
        \\qed
        \\
    ,
        \\axiom induction(prop(Nat)):
        \\  prop(ZERO) -> forall n: Nat; prop(n)
        \\theorem t: forall n: Nat.
        \\  is_zero(n)
        \\proof
        \\  @conclusion |
        \\    forall n: Nat; is_zero(n)
        \\    [by instantiate induction((fun k: Nat => is_zero(k))) base step]
        \\qed
        \\
    );
}

// An unbalanced proof brace is a SYNTAX error, and fmt cannot indent a file whose
// nesting is incoherent — `extra_depth` would go negative. It must say so, with a
// location, rather than panicking (Debug) or wrapping the counter and emitting
// garbage indentation (ReleaseFast). See `no-warnings-hard-errors`.

fn expectFmtError(input: []const u8, expected_msg: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const r = try check(arena, input);
    const d = r.diagnostic orelse {
        std.debug.print("expected a diagnostic, got formatted output\n", .{});
        return error.TestExpectedError;
    };
    try testing.expectEqualStrings(expected_msg, d.message);
}

test "an extra `}` in a proof is reported with its location, not a panic" {
    try expectFmtError(
        \\sort T
        \\const C: T
        \\theorem triv: C = C
        \\proof {
        \\  @a | C = C [by reflexivity]
        \\  }
        \\} qed
        \\
    ,
        // `proof {` opens one block; the `}` at 6:3 closes it, so the extra is 7:1
        "7:1: error: unbalanced '}' — no open block to close",
    );
}

test "a proof whose block is never closed is reported at `qed`" {
    try expectFmtError(
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\qed
        \\
    ,
        "9:1: error: 1 block left open at 'qed'",
    );
}

test "an unclosed block at end of file is reported at EOF" {
    try expectFmtError(
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\
    ,
        "9:1: error: 1 block left open at end of file",
    );
}

test "a top-level `}` with no open declaration block is reported" {
    try expectFmtError("sort T\n}\n", "2:1: error: unbalanced '}' — no open block to close");
}

test "a balanced file still formats (the guard does not fire on good input)" {
    try expectFmt(
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  outer| assume p() { inner| p() [by hypothesis outer] }
        \\  conclusion| p() -> p() [by discharge outer]
        \\qed
        \\
    ,
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\    }
        \\  @conclusion |
        \\    p() -> p()
        \\    [by discharge outer]
        \\qed
        \\
    );
}

test "a `termination:` entry pair stays inline — the one `{` that is not a block" {
    // REGRESSION: `{theorem, predicate}` was formatted as a block, so fmt broke the line,
    // shifted the indent, and left a stray `}` at column 0 — and re-broke it every run, so an
    // affected file could never reach a formatted fixed point. Three places had to agree: the
    // newline decision, the depth bookkeeping, and the spacing rule.
    try expectFmt(
        \\sort N
        \\const Z: N
        \\oper prev(n: N) => N requires n != Z
        \\oper g(i: N, j: N) => N:
        \\  g(i, Z) = i;
        \\  g(i, j) = g(prev(i), prev(j)) when i != Z and j != Z;
        \\  g(Z, j) = Z when j != Z.
        \\  termination(peano): _, {gIsGrounded, gGrounded}, _
        \\
    ,
        \\sort N
        \\const Z: N
        \\oper prev(n: N) => N requires n != Z
        \\oper g(i: N, j: N) => N:
        \\  g(i, Z) = i;
        \\  g(i, j) = g(prev(i), prev(j)) when i != Z and j != Z;
        \\  g(Z, j) = Z when j != Z.
        \\  termination(peano): _, {gIsGrounded, gGrounded}, _
        \\
    );
}

test "a BLOCK brace still breaks — the pair exception is narrow" {
    // The pair is detected from the four tokens after `{` (`ident , ident }`), so a block
    // header's brace is untouched. Guards against the exception widening into proof blocks.
    try expectFmt(
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer | assume p() { @inner | p() [by hypothesis outer] }
        \\  @conclusion | p() -> p() [by discharge outer]
        \\qed
        \\
    ,
        \\pred p()
        \\theorem t: p() -> p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\    }
        \\  @conclusion |
        \\    p() -> p()
        \\    [by discharge outer]
        \\qed
        \\
    );
}

test "fmt canonicalizes the definition sections, and leaves a canonical block alone" {
    // The PARSER accepts any order (they are independent obligations); `fmt` settles on one so
    // diffs stay stable. Written reversed here, emitted canonical.
    try expectFmt(
        \\sort N
        \\const Z: N
        \\oper s(a: N) => N
        \\oper g(a: N, n: N) => N:
        \\  g(a, n) = a when n = Z;
        \\  g(a, n) = s(a) when n != Z.
        \\  termination(peano): _, _
        \\  consistency: _
        \\
    ,
        \\sort N
        \\const Z: N
        \\oper s(a: N) => N
        \\oper g(a: N, n: N) => N:
        \\  g(a, n) = a when n = Z;
        \\  g(a, n) = s(a) when n != Z.
        \\  consistency: _
        \\  termination(peano): _, _
        \\
    );

    // ALREADY CANONICAL: byte-identical out. The whole `std` corpus is in this state, so the
    // pass must be a no-op there — it returns the source slice untouched when nothing is out of
    // order, rather than rebuilding it.
    try expectFmt(
        \\oper g(a: N, n: N) => N:
        \\  g(a, n) = a when n = Z;
        \\  g(a, n) = s(a) when n != Z.
        \\  consistency: _
        \\  totality(peano): gCovers
        \\
    ,
        \\oper g(a: N, n: N) => N:
        \\  g(a, n) = a when n = Z;
        \\  g(a, n) = s(a) when n != Z.
        \\  consistency: _
        \\  totality(peano): gCovers
        \\
    );
}
