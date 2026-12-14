//! `2b4m edit <op>` — STRUCTURAL edits to a `.b4m` file, each one checked.
//!
//! Every operation here is something that was previously done with an ad-hoc
//! python script, and the failure mode they share is that a textual edit cannot
//! see the file's structure: `s.replace(old, new)` hits comments and qualified
//! names, `s.index(anchor)` finds the FIRST of two near-identical proofs, and a
//! brace spliced at the wrong depth surfaces as a parse error hundreds of lines
//! away. So each operation below works on LEXED TOKENS and refuses an ambiguous
//! or unresolvable request rather than guessing.
//!
//! This module is the pure transform: source in, new source (or a diagnostic)
//! out. The caller writes the file, re-runs `check`, and reverts on failure —
//! the policy half, which lives in main.zig because it does the I/O.
//!
//! ## What each operation refuses
//!
//! The refusals ARE the feature; a silent no-op is the python failure being
//! replaced. So:
//!
//! - `rename` refuses an undeclared `old` and an already-taken `new`. It rewrites
//!   only tokens whose WHOLE spelling is `old`, which is what keeps it off
//!   `peano.addZeroLeft` (one token, spelling `peano.addZeroLeft`) — a rename
//!   must never respell a qualified name, since that name belongs to the source
//!   theory. In comments it rewrites every WHOLE-WORD occurrence inside a
//!   BACKTICKED SPAN — a backtick marks a deliberate reference, so `` `old` ``,
//!   `` `old(x)` `` and `` `f(old(x)) = y` `` all move while `` `older(x)` ``
//!   does not — and REPORTS an unbackticked prose mention without touching it,
//!   since prose may be using the word in its ordinary sense.
//! - `rename-binder` renames a bound variable inside ONE declaration and refuses a `new`
//!   already spelled there (it would merge two variables), an `old` or `new` that is a
//!   declaration of the file, and a step label spelled like either.
//! - `replace` refuses both a missing match and an AMBIGUOUS one. This is the
//!   property hand-written slicing lacks and the reason a wrong-proof splice is
//!   possible at all.
//! - `insert-step` / `insert-block` refuse an unknown theorem and an unknown
//!   anchor label, and locate the anchor WITHIN the named theorem — so two
//!   proofs sharing a label spelling cannot be confused.
//! - `insert-block` refuses a body whose braces are already balanced: closing
//!   the block and writing its discharge step is the whole job, and a closed
//!   body means `insert-step` was wanted.
//! - `new-fact` refuses a taken name and a body that is not a top-level fact.
//!   Which KIND it is comes from the stdin keyword, and that decides both the
//!   manifest entry and where the declaration may legally sit. A standing
//!   `intheory` entry is NOT a taken name — it is a promise this command exists
//!   to keep, so the fact lands and the entry is reused rather than doubled.
//! - `prune` reports when there is nothing to prune rather than rewriting a file
//!   it did not change.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer.zig");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const diagnostics = @import("diagnostics.zig");
const Token = lexer.Token;
const fmt_mod = @import("fmt.zig");

pub const Result = struct {
    /// the edited source — `null` when the operation failed (`text` is then the
    /// diagnostic) or when there was nothing to do
    source: ?[]const u8,
    /// the human-readable report (a diagnostic on failure, a summary on success)
    text: []const u8,
    ok: bool,
};

fn err(arena: Allocator, comptime fmt: []const u8, args: anytype) Allocator.Error!Result {
    return .{ .source = null, .text = try std.fmt.allocPrint(arena, "error: " ++ fmt, args), .ok = false };
}

/// Every token in `source`, comments included. One pass, reused by each operation —
/// the edits are all offset-addressed, so a token list IS the structural index.
fn tokenize(arena: Allocator, source: []const u8) Allocator.Error![]Token {
    var lex: lexer.Lexer = .init(source);
    lex.keep_comments = true;
    var list: std.ArrayList(Token) = .empty;
    while (true) {
        const tok = lex.next();
        if (tok.tag == .eof) break;
        try list.append(arena, tok);
    }
    return list.toOwnedSlice(arena);
}

/// Is this token's spelling exactly `name`? The guard that makes rename
/// content-aware: a qualified name lexes as ONE token spanning `ns.name`, so it
/// never compares equal to a bare `name` and is never rewritten.
fn spelled(source: []const u8, tok: Token, name: []const u8) bool {
    return std.mem.eql(u8, source[tok.start..tok.end], name);
}

const DeclKind = enum {
    theorem,
    lemma,
    exercise,
    axiom,
    hole,
    sort,
    /// `const` — spelled `konst` because `const` is a Zig keyword; `spelling()`
    /// gives the 2b4m word, which is what any report must print.
    konst,
    oper,
    pred,
    fact,
    theory,
    define,
    intheory,
    model,

    fn spelling(kind: DeclKind) []const u8 {
        return switch (kind) {
            .konst => "const",
            else => @tagName(kind),
        };
    }
};

/// A top-level declaration: what it declares, where its name sits, and the byte
/// range of the whole declaration (used by `prune` to excise it and by
/// `new-fact` to place a declaration relative to it).
const Decl = struct {
    kind: DeclKind,
    name: []const u8,
    /// offsets of the NAME token
    name_start: u32,
    name_end: u32,
    /// the declaration's own span: from its keyword to just past its end
    /// (`qed` for a proof, end-of-line otherwise)
    start: u32,
    end: u32,
};

/// Is `offset` the first non-blank thing on its line? A top-level declaration keyword
/// always is; the same word inside a justification never is.
fn atLineStart(source: []const u8, offset: u32) bool {
    var k = offset;
    while (k > 0 and source[k - 1] != '\n') {
        k -= 1;
        if (source[k] != ' ' and source[k] != '\t' and source[k] != '\r') return false;
    }
    return true;
}

/// Scan top-level declarations. Deliberately shallow — it tracks brace depth and
/// proof bodies so a `fix`/`assume` inside a proof is never mistaken for a
/// declaration, but it does not build an AST: every operation here is
/// offset-addressed, and the parser's AST does not carry the offsets of the
/// things being edited (an `intheory` entry, a comment, a step's indentation).
fn declarations(arena: Allocator, source: []const u8, toks: []const Token) Allocator.Error![]Decl {
    var list: std.ArrayList(Decl) = .empty;
    var i: usize = 0;
    while (i < toks.len) : (i += 1) {
        const kind: DeclKind = switch (toks[i].tag) {
            .keyword_theorem => .theorem,
            .keyword_lemma => .lemma,
            .keyword_exercise => .exercise,
            .keyword_axiom => .axiom,
            .keyword_hole => .hole,
            .keyword_sort => .sort,
            .keyword_const => .konst,
            .keyword_oper => .oper,
            .keyword_pred => .pred,
            .keyword_fact => .fact,
            .keyword_theory => .theory,
            .keyword_define => .define,
            .keyword_forward => .intheory,
            .keyword_model => .model,
            else => continue,
        };
        if (i + 1 >= toks.len) continue;
        const name_tok = toks[i + 1];
        if (name_tok.tag != .identifier and name_tok.tag != .kebab_identifier) continue;

        // the declaration's end: `qed` for a proof-carrying decl, the MATCHING
        // BRACE for a `model` block, else the last token before the next
        // top-level declaration keyword.
        var j = i + 1;
        var end = name_tok.end;
        var depth: u32 = 0;
        while (j < toks.len) : (j += 1) {
            switch (toks[j].tag) {
                .l_brace => depth += 1,
                .r_brace => if (depth > 0) {
                    depth -= 1;
                    // a `model` has no `qed`: its closing brace IS its end, and
                    // taking the next-keyword fallback instead would swallow the
                    // blank lines and comment belonging to what follows.
                    if (kind == .model and depth == 0) {
                        end = toks[j].end;
                        break;
                    }
                },
                .keyword_qed => {
                    end = toks[j].end;
                    break;
                },
                .keyword_theorem, .keyword_lemma, .keyword_exercise, .keyword_axiom, .keyword_hole, .keyword_sort, .keyword_const, .keyword_oper, .keyword_pred, .keyword_fact, .keyword_theory, .keyword_define, .keyword_forward, .keyword_model => {
                    // ONLY AT THE START OF A LINE. These words also occur INSIDE a proof —
                    // `[using model(M) src.thm]` carries `model`, `[by definition f]` carries
                    // `define`'s kin — and treating one as the next declaration ends the span
                    // early, before the `qed`. Measured: deleting a lemma whose only
                    // justification was `[using model(…)]` removed five of its six lines and
                    // left a stray `qed`, which the next parse reports as
                    // `expected a declaration, got 'qed'`.
                    if (depth == 0 and j > i + 1 and atLineStart(source, toks[j].start)) break;
                },
                else => {},
            }
            // A comment never extends a declaration: the comment lines between a
            // vocabulary declaration and the next keyword belong to what FOLLOWS.
            // Counting them pruned the next declaration's strategy comment along with
            // the dead alias above it. A same-line trailing comment still goes with
            // its declaration, because `lineSpan` takes whole lines.
            if (depth == 0 and toks[j].tag != .comment) end = toks[j].end;
        }
        try list.append(arena, .{
            .kind = kind,
            .name = source[name_tok.start..name_tok.end],
            .name_start = name_tok.start,
            .name_end = name_tok.end,
            .start = toks[i].start,
            .end = end,
        });
    }
    return list.toOwnedSlice(arena);
}

/// Extend a declaration's span to swallow the whole LINES it occupies, plus any
/// comment lines immediately above it (a declaration's strategy comment belongs
/// to it, so pruning or moving the declaration takes its comment along).
fn lineSpan(source: []const u8, start: u32, end: u32) Span {
    var s = start;
    while (s > 0 and source[s - 1] != '\n') s -= 1;
    // walk back over contiguous comment lines
    while (s > 0) {
        var prev_start = s - 1;
        while (prev_start > 0 and source[prev_start - 1] != '\n') prev_start -= 1;
        const prev = std.mem.trim(u8, source[prev_start .. s - 1], " \t\r");
        if (!std.mem.startsWith(u8, prev, "//")) break;
        s = prev_start;
    }
    var e = end;
    while (e < source.len and source[e] != '\n') e += 1;
    if (e < source.len) e += 1; // include the newline
    return .{ .start = s, .end = e };
}

/// Remove `spans` (sorted, non-overlapping, each from `lineSpan`) from `source`. At each cut,
/// if the text kept so far ends in a blank line and the text after the cut begins with one,
/// one of the two is dropped, so deleting a declaration that sat between blank-line separators
/// leaves one separator rather than two.
fn excise(arena: Allocator, source: []const u8, spans: []const Span) Allocator.Error![]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    var cursor: u32 = 0;
    for (spans) |span| {
        out.writer.writeAll(source[cursor..span.start]) catch return error.OutOfMemory;
        cursor = span.end;
        const kept = out.written();
        const ends_blank = kept.len == 0 or std.mem.endsWith(u8, kept, "\n\n");
        if (ends_blank) {
            var e = cursor;
            while (e < source.len and (source[e] == ' ' or source[e] == '\t' or source[e] == '\r')) e += 1;
            if (e < source.len and source[e] == '\n') cursor = e + 1;
        }
    }
    out.writer.writeAll(source[cursor..]) catch return error.OutOfMemory;
    return out.toOwnedSlice();
}

const Span = struct { start: u32, end: u32 };

// -- rename -------------------------------------------------------------------

/// `2b4m edit rename <file> <old> <new>` — an IDENTIFIER rename, not a textual
/// substitution. Rewrites every token spelled exactly `old` (so qualified names,
/// which lex as one `ns.old` token, are untouched) plus backticked `` `old` ``
/// mentions in comments; reports bare prose mentions without touching them.
///
/// When `old` names a `theory` import, it is a NAMESPACE, and its uses are the
/// qualifiers `old.X`: those are rewritten to `new.X` too. Only the head segment
/// moves — `X` belongs to the imported file.
///
/// A QUALIFIED `old` (`ns.Old` -> `ns.New`) is the importer's half of renaming a
/// declaration in another file: it rewrites the tokens spelled exactly `ns.Old`.
pub fn rename(arena: Allocator, source: []const u8, old: []const u8, new: []const u8) Allocator.Error!Result {
    if (old.len == 0 or new.len == 0) return err(arena, "rename takes a nonempty old and new name\n", .{});
    if (std.mem.eql(u8, old, new)) return err(arena, "'{s}' and '{s}' are the same name\n", .{ old, new });

    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);

    // A QUALIFIED rename `ns.Old` -> `ns.New` follows a declaration renamed in the
    // imported file: it rewrites this file's uses of it and nothing else. The
    // namespace must be one of this file's imports and must stay the same; the
    // check afterwards is what confirms `ns.New` exists.
    if (std.mem.indexOfScalar(u8, old, '.')) |dot| {
        const namespace = old[0..dot];
        if (!(new.len > dot + 1 and std.mem.startsWith(u8, new, namespace) and new[dot] == '.')) {
            return err(arena, "a qualified rename keeps its namespace: '{s}' -> '{s}.<name>'\n", .{ old, namespace });
        }
        var imported = false;
        for (decls) |d| {
            if (d.kind == .theory and std.mem.eql(u8, d.name, namespace)) imported = true;
        }
        if (!imported) return err(arena, "'{s}' is not a theory this file imports\n", .{namespace});
    } else if (std.mem.indexOfScalar(u8, new, '.') != null) {
        return err(arena, "'{s}' is qualified but '{s}' is not — a rename cannot move a name between namespaces\n", .{ new, old });
    }
    const qualified = std.mem.indexOfScalar(u8, old, '.') != null;

    var declares_old = false;
    var is_namespace = false;
    for (decls) |d| {
        if (std.mem.eql(u8, d.name, old)) {
            declares_old = true;
            if (d.kind == .theory) is_namespace = true;
        }
        // `intheory` is a forward entry for a theorem declared below, not an
        // independent claim on the name, so it does not count as a collision.
        if (!qualified and std.mem.eql(u8, d.name, new) and d.kind != .intheory) {
            return err(arena, "'{s}' is already declared in this file (line {d}) — pick another name\n", .{ new, line(source, d.name_start) });
        }
    }
    if (!declares_old and !qualified and !namesTerminationPredicate(source, toks, old)) {
        return err(arena, "'{s}' is not declared in this file — rename only renames a declaration it owns (a qualified name belongs to its source theory)\n", .{old});
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    var cursor: u32 = 0;
    var refs: usize = 0;
    var prose: std.ArrayList(u32) = .empty; // lines carrying a bare prose mention

    for (toks) |tok| {
        if (tok.tag == .comment) {
            const text = source[tok.start..tok.end];
            const rewritten = try renameInComment(arena, text, old, new, &refs);
            if (rewritten) |r| {
                w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
                w.writeAll(r) catch return error.OutOfMemory;
                cursor = tok.end;
            }
            // Report on what SURVIVES, not on whether a rewrite happened: a comment can
            // hold both a backticked span (rewritten) and a bare mention (left), and an
            // unterminated backtick leaves a mention inside no span at all. Testing the
            // rewritten text is what keeps either from being skipped silently.
            if (mentionsBare(rewritten orelse text, old)) {
                try prose.append(arena, line(source, tok.start));
            }
            continue;
        }
        // `@label` tokens carry the `@` in their span; a label is a proof-local
        // name in its own space, never a declaration, so it is not a reference.
        if (tok.tag != .identifier and tok.tag != .kebab_identifier) continue;
        if (is_namespace and qualifiedBy(source, tok, old)) {
            w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
            w.writeAll(new) catch return error.OutOfMemory;
            cursor = tok.start + @as(u32, @intCast(old.len));
            refs += 1;
            continue;
        }
        if (qualified and citedThroughImport(source, tok, old)) {
            // `[using import(ns) Old]` spells the imported fact bare, so it is a use of
            // `ns.Old` that no qualified token shows.
            w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
            w.writeAll(new[std.mem.indexOfScalar(u8, new, '.').? + 1 ..]) catch return error.OutOfMemory;
            cursor = tok.end;
            refs += 1;
            continue;
        }
        if (!spelled(source, tok, old)) continue;
        w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
        w.writeAll(new) catch return error.OutOfMemory;
        cursor = tok.end;
        refs += 1;
    }
    w.writeAll(source[cursor..]) catch return error.OutOfMemory;

    var report: std.Io.Writer.Allocating = .init(arena);
    const rw = &report.writer;
    rw.print("renamed '{s}' -> '{s}': {d} reference(s)\n", .{ old, new, refs }) catch return error.OutOfMemory;
    if (prose.items.len > 0) {
        rw.print("NOT rewritten — {d} bare prose mention(s) of '{s}', which may be the ordinary word:\n", .{ prose.items.len, old }) catch return error.OutOfMemory;
        for (prose.items) |l| rw.print("  line {d}\n", .{l}) catch return error.OutOfMemory;
        rw.writeAll("  (backtick a mention to have it renamed with the identifier)\n") catch return error.OutOfMemory;
    }
    return .{ .source = try out.toOwnedSlice(), .text = try report.toOwnedSlice(), .ok = true };
}

/// Does a `termination:` section name `name` as the generated predicate of a recursive
/// arm (`{theorem, name}`)? That entry is where the predicate is declared: the checker
/// generates its meaning, but the spelling is the file's own.
fn namesTerminationPredicate(source: []const u8, toks: []const Token, name: []const u8) bool {
    var k: usize = 0;
    while (k + 4 < toks.len) : (k += 1) {
        if (toks[k].tag != .l_brace or toks[k + 2].tag != .comma or toks[k + 4].tag != .r_brace) continue;
        if (toks[k + 1].tag != .identifier or toks[k + 3].tag != .identifier) continue;
        if (!spelled(source, toks[k + 3], name)) continue;
        // walk back through this section's entries to its `termination` head
        var b = k;
        while (b > 0) {
            b -= 1;
            const t = toks[b];
            if (t.tag == .identifier and spelled(source, t, "termination")) return true;
            switch (t.tag) {
                .l_brace, .r_brace, .comma, .identifier, .l_paren, .r_paren, .colon, .comment => {},
                else => if (!spelled(source, t, "_")) break,
            }
        }
    }
    return false;
}

/// Is `tok` the bare fact of an `import(ns) X` citation, where `qualified_name` is `ns.X`?
fn citedThroughImport(source: []const u8, tok: Token, qualified_name: []const u8) bool {
    const dot = std.mem.indexOfScalar(u8, qualified_name, '.') orelse return false;
    if (!std.mem.eql(u8, source[tok.start..tok.end], qualified_name[dot + 1 ..])) return false;
    const before = std.mem.trimEnd(u8, source[0..tok.start], " \t\r\n");
    var tail = before;
    if (!std.mem.endsWith(u8, tail, ")")) return false;
    tail = std.mem.trimEnd(u8, tail[0 .. tail.len - 1], " \t");
    if (!std.mem.endsWith(u8, tail, qualified_name[0..dot])) return false;
    tail = std.mem.trimEnd(u8, tail[0 .. tail.len - dot], " \t");
    if (!std.mem.endsWith(u8, tail, "(")) return false;
    tail = std.mem.trimEnd(u8, tail[0 .. tail.len - 1], " \t");
    if (!std.mem.endsWith(u8, tail, "import")) return false;
    const head = tail.len - "import".len;
    return head == 0 or !isNameByte(tail[head - 1]);
}

/// Is `tok` a qualified name whose head segment is `namespace` (`namespace.X…`)?
fn qualifiedBy(source: []const u8, tok: Token, namespace: []const u8) bool {
    const text = source[tok.start..tok.end];
    return text.len > namespace.len + 1 and std.mem.startsWith(u8, text, namespace) and text[namespace.len] == '.';
}

/// Rewrite mentions of `old` inside the BACKTICKED SPANS of one comment. Returns null
/// when no span mentions it.
///
/// A backtick marks a DELIBERATE reference, so inside one every WHOLE-WORD occurrence is
/// renamed — not just a span that is exactly the bare identifier. The corpus writes
/// `` `expValue(x)` ``, `` `outer(expValue(h))` `` and `` `1 - expValue(k) <= 2k` `` far more
/// often than a bare `` `expValue` ``, and leaving those stale makes a rename look complete
/// when it is not.
///
/// Whole-word is what keeps `` `widgetry(ZERO)` `` from being hit by a rename of `widget`.
fn renameInComment(arena: Allocator, text: []const u8, old: []const u8, new: []const u8, refs: *usize) Allocator.Error!?[]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    var rest = text;
    var hit = false;
    while (std.mem.indexOfScalar(u8, rest, '`')) |open| {
        // an unterminated backtick is not a span: emit the remainder untouched
        const close_rel = std.mem.indexOfScalar(u8, rest[open + 1 ..], '`') orelse break;
        const close = open + 1 + close_rel;
        out.writer.writeAll(rest[0 .. open + 1]) catch return error.OutOfMemory;
        if (try renameWholeWords(arena, rest[open + 1 .. close], old, new, refs)) |r| {
            out.writer.writeAll(r) catch return error.OutOfMemory;
            hit = true;
        } else {
            out.writer.writeAll(rest[open + 1 .. close]) catch return error.OutOfMemory;
        }
        out.writer.writeByte('`') catch return error.OutOfMemory;
        rest = rest[close + 1 ..];
    }
    if (!hit) return null;
    out.writer.writeAll(rest) catch return error.OutOfMemory;
    return try out.toOwnedSlice();
}

/// Replace every whole-word `old` in `span` with `new`; null when there is none.
fn renameWholeWords(arena: Allocator, span: []const u8, old: []const u8, new: []const u8, refs: *usize) Allocator.Error!?[]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    var at: usize = 0;
    var hit = false;
    while (std.mem.indexOfPos(u8, span, at, old)) |found| {
        const before_ok = found == 0 or !isNameByte(span[found - 1]);
        const after = found + old.len;
        const after_ok = after >= span.len or !isNameByte(span[after]);
        if (before_ok and after_ok) {
            out.writer.writeAll(span[at..found]) catch return error.OutOfMemory;
            out.writer.writeAll(new) catch return error.OutOfMemory;
            at = after;
            hit = true;
            refs.* += 1;
        } else {
            at = found + 1;
        }
    }
    if (!hit) return null;
    out.writer.writeAll(span[at..]) catch return error.OutOfMemory;
    return try out.toOwnedSlice();
}

/// A byte that can be part of an IDENTIFIER. The BACKTICK is excluded deliberately, so a
/// span's own delimiters never block a whole-word match at its edge.
fn isNameByte(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_' or c == '-';
}

/// Does `text` still hold a whole-word mention of `old`? Called on a comment AFTER any
/// backticked span has been rewritten, so what it finds is what a reader would see stale.
///
/// Word boundaries are IDENTIFIER bytes: counting the backtick as one made a mention
/// next to it invisible, which is how an unterminated
/// `` `old `` — inside no span, so never rewritten — went unreported.
fn mentionsBare(text: []const u8, old: []const u8) bool {
    var at: usize = 0;
    while (std.mem.indexOfPos(u8, text, at, old)) |found| {
        const before_ok = found == 0 or !isNameByte(text[found - 1]);
        const after = found + old.len;
        const after_ok = after >= text.len or !isNameByte(text[after]);
        if (before_ok and after_ok) return true;
        at = found + 1;
    }
    return false;
}

fn line(source: []const u8, offset: u32) u32 {
    var n: u32 = 1;
    for (source[0..offset]) |c| if (c == '\n') {
        n += 1;
    };
    return n;
}

// -- rename-binder ------------------------------------------------------------

/// `2b4m edit rename-binder <file> <declaration> <old> <new>` — rename a BOUND
/// VARIABLE inside one declaration: its statement, its proof, and the comment lines
/// directly above it.
///
/// A bound name has no identity outside its declaration (a statement is compared up to
/// alpha-equivalence, so no citer anywhere depends on the spelling), which is why the
/// scope is one declaration and nothing else in the file or the corpus moves. Inside
/// it, every identifier token spelled exactly `old` is the variable: a step label is
/// the one other thing an unqualified identifier can name, so a label spelled `old`
/// or `new` is refused rather than guessed about.
///
/// The stock structural labels move with the variable — `@generalize-<old>` and
/// `@discharge-<old>`, definitions and references — since they spell its name by
/// convention. Any other label carrying `old` as a hyphen segment is REPORTED, not
/// rewritten: `a` in `@is-a-group` is an article.
///
/// Refused: an unknown declaration, an `old` that does not occur in it, an `old` that is
/// a top-level declaration of the file (that is a symbol, and `rename` owns it), and a
/// `new` already spelled in the declaration or declared in the file — either would
/// merge two names into one.
pub fn renameBinder(arena: Allocator, source: []const u8, decl_name: []const u8, old: []const u8, new: []const u8) Allocator.Error!Result {
    if (!isBinderName(old) or !isBinderName(new)) {
        return err(arena, "rename-binder takes plain variable names (letters, digits, `_`), not '{s}' -> '{s}'\n", .{ old, new });
    }
    if (std.mem.eql(u8, old, new)) return err(arena, "'{s}' and '{s}' are the same name\n", .{ old, new });

    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const decl = findNamed(decls, decl_name) orelse
        return err(arena, "no declaration named '{s}' in this file\n", .{decl_name});
    for (decls) |d| {
        if (d.kind == .intheory) continue;
        if (std.mem.eql(u8, d.name, old)) {
            return err(arena, "'{s}' is a {s} declared at line {d}, not a bound variable — use `rename`\n", .{ old, d.kind.spelling(), line(source, d.name_start) });
        }
        if (std.mem.eql(u8, d.name, new)) {
            return err(arena, "'{s}' is a {s} declared at line {d} — a bound variable cannot take its name\n", .{ new, d.kind.spelling(), line(source, d.name_start) });
        }
    }

    // the declaration plus the comment lines directly above it (its strategy comment)
    const span = lineSpan(source, decl.start, decl.end);

    const gen_old = try std.fmt.allocPrint(arena, "generalize-{s}", .{old});
    const dis_old = try std.fmt.allocPrint(arena, "discharge-{s}", .{old});
    const kebab_new = try kebabOf(arena, new);
    const gen_new = try std.fmt.allocPrint(arena, "generalize-{s}", .{kebab_new});
    const dis_new = try std.fmt.allocPrint(arena, "discharge-{s}", .{kebab_new});

    // First pass: what does the declaration already spell?
    var occurs = false;
    for (toks) |tok| {
        if (tok.start < span.start or tok.end > span.end) continue;
        switch (tok.tag) {
            .at_label => {
                const label = source[tok.start + 1 .. tok.end];
                if (std.mem.eql(u8, label, old) or std.mem.eql(u8, label, new)) {
                    return err(arena, "step label '@{s}' at line {d} is spelled like a variable here — rename the label first\n", .{ label, line(source, tok.start) });
                }
            },
            .identifier => {
                if (spelled(source, tok, new)) {
                    return err(arena, "'{s}' already occurs in '{s}' (line {d}) — renaming '{s}' to it would merge two names\n", .{ new, decl_name, line(source, tok.start), old });
                }
                if (spelled(source, tok, old)) occurs = true;
            },
            else => {},
        }
    }
    if (!occurs) return err(arena, "'{s}' does not occur in '{s}'\n", .{ old, decl_name });

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    var cursor: u32 = 0;
    var refs: usize = 0;
    var labels: usize = 0;
    var other_labels: std.ArrayList(u32) = .empty;

    for (toks) |tok| {
        if (tok.start < span.start or tok.end > span.end) continue;
        switch (tok.tag) {
            .comment => {
                const rewritten = try renameInComment(arena, source[tok.start..tok.end], old, new, &refs);
                if (rewritten) |r| {
                    w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
                    w.writeAll(r) catch return error.OutOfMemory;
                    cursor = tok.end;
                }
            },
            .identifier => if (spelled(source, tok, old)) {
                w.writeAll(source[cursor..tok.start]) catch return error.OutOfMemory;
                w.writeAll(new) catch return error.OutOfMemory;
                cursor = tok.end;
                refs += 1;
            },
            .at_label, .kebab_identifier => {
                const at: u32 = if (tok.tag == .at_label) 1 else 0;
                const label = source[tok.start + at .. tok.end];
                const replacement: ?[]const u8 = if (std.mem.eql(u8, label, gen_old))
                    gen_new
                else if (std.mem.eql(u8, label, dis_old))
                    dis_new
                else
                    null;
                if (replacement) |r| {
                    w.writeAll(source[cursor .. tok.start + at]) catch return error.OutOfMemory;
                    w.writeAll(r) catch return error.OutOfMemory;
                    cursor = tok.end;
                    labels += 1;
                } else if (tok.tag == .at_label and hasSegment(label, old)) {
                    try other_labels.append(arena, line(source, tok.start));
                }
            },
            else => {},
        }
    }
    w.writeAll(source[cursor..]) catch return error.OutOfMemory;

    var report: std.Io.Writer.Allocating = .init(arena);
    const rw = &report.writer;
    rw.print("renamed bound '{s}' -> '{s}' in '{s}': {d} reference(s), {d} label(s)\n", .{ old, new, decl_name, refs, labels }) catch return error.OutOfMemory;
    if (other_labels.items.len > 0) {
        rw.print("NOT rewritten — {d} label(s) with '{s}' as a word, which may not mean the variable:\n", .{ other_labels.items.len, old }) catch return error.OutOfMemory;
        for (other_labels.items) |l| rw.print("  line {d}\n", .{l}) catch return error.OutOfMemory;
    }
    return .{ .source = try out.toOwnedSlice(), .text = try report.toOwnedSlice(), .ok = true };
}

/// A plain variable name: letters, digits and `_`, starting with a letter.
fn isBinderName(name: []const u8) bool {
    if (name.len == 0 or !std.ascii.isAlphabetic(name[0])) return false;
    for (name) |c| if (!(std.ascii.isAlphanumeric(c) or c == '_')) return false;
    return true;
}

/// A variable's spelling inside a kebab-case label: lowercase, `_` written `-`.
fn kebabOf(arena: Allocator, name: []const u8) Allocator.Error![]const u8 {
    const out = try arena.alloc(u8, name.len);
    for (name, 0..) |c, k| out[k] = if (c == '_') '-' else std.ascii.toLower(c);
    return out;
}

/// Is `word` one of the hyphen-separated segments of `label`?
fn hasSegment(label: []const u8, word: []const u8) bool {
    var it = std.mem.splitScalar(u8, label, '-');
    while (it.next()) |seg| if (std.mem.eql(u8, seg, word)) return true;
    return false;
}

// -- replace ------------------------------------------------------------------

/// `2b4m edit replace <file>` with `old\n@@@\nnew\n` on stdin — a textual
/// replacement that REFUSES an ambiguous or absent match. That refusal is the
/// entire difference from `s.replace(old, new)`, and it is the one that prevents
/// a splice landing in the wrong one of two near-identical proofs.
pub fn replace(arena: Allocator, source: []const u8, spec: []const u8) Allocator.Error!Result {
    const sep = "\n@@@\n";
    const at = std.mem.indexOf(u8, spec, sep) orelse
        return err(arena, "replace reads `<old>\\n@@@\\n<new>` on stdin — no '@@@' separator found\n", .{});
    const old = spec[0..at];
    var new = spec[at + sep.len ..];
    // stdin almost always carries a trailing newline the author did not mean as
    // part of the replacement text
    if (std.mem.endsWith(u8, new, "\n")) new = new[0 .. new.len - 1];
    if (old.len == 0) return err(arena, "replace needs a nonempty search text\n", .{});

    var count: usize = 0;
    var first: usize = 0;
    var at_pos: usize = 0;
    while (std.mem.indexOfPos(u8, source, at_pos, old)) |found| {
        if (count == 0) first = found;
        count += 1;
        at_pos = found + 1;
    }
    if (count == 0) return err(arena, "no match for the given text\n", .{});
    if (count > 1) {
        return err(arena, "ambiguous: {d} matches for the given text — give more surrounding context so exactly one matches\n", .{count});
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.writeAll(source[0..first]) catch return error.OutOfMemory;
    out.writer.writeAll(new) catch return error.OutOfMemory;
    out.writer.writeAll(source[first + old.len ..]) catch return error.OutOfMemory;
    return .{
        .source = try out.toOwnedSlice(),
        .text = try std.fmt.allocPrint(arena, "replaced 1 occurrence at line {d}\n", .{line(source, @intCast(first))}),
        .ok = true,
    };
}

// -- prune --------------------------------------------------------------------

/// `2b4m edit prune <file>` — drop top-level declarations nothing in the file
/// cites. `check` already REPORTS these (an unused alias is a hard error); this
/// performs the repair, which was 31% of the structural breakage in the python
/// audit.
///
/// Scope: ALIASES and `intheory` entries only. A theorem, axiom or definition
/// nothing cites may still be the file's whole point (the library's own exports),
/// so removing one is a mathematical decision, not a mechanical repair.
pub fn prune(arena: Allocator, source: []const u8) Allocator.Error!Result {
    return pruneWith(arena, source, .{});
}

pub const PruneOptions = struct {
    /// Leave every `fact` alias in place. An accelerant's generated proof cites some facts by
    /// WELL-KNOWN NAME, which no source token spells, so a `fact` alias can read as uncited and
    /// still be load-bearing. The gate retries with this set when the full prune breaks the
    /// strict check — the other kinds of alias are never cited that way.
    keep_facts: bool = false,
};

pub fn pruneWith(arena: Allocator, source: []const u8, options: PruneOptions) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);

    var dead: std.ArrayList(Decl) = .empty;
    var kept: std.ArrayList(Decl) = .empty;
    for (decls) |d| {
        switch (d.kind) {
            .sort, .konst, .oper, .pred, .fact, .define => {},
            else => continue,
        }
        // an alias is used iff some OTHER token spells its name
        var uses: usize = 0;
        for (toks) |tok| {
            if (tok.tag == .comment) continue;
            if (tok.start == d.name_start) continue; // its own declaration
            if (tok.tag != .identifier and tok.tag != .kebab_identifier) continue;
            if (spelled(source, tok, d.name)) uses += 1;
        }
        if (uses != 0) continue;
        if (d.kind == .fact and options.keep_facts) {
            try kept.append(arena, d);
        } else {
            try dead.append(arena, d);
        }
    }

    var report: std.Io.Writer.Allocating = .init(arena);
    if (kept.items.len != 0) {
        report.writer.print("kept {d} uncited `fact` alias(es) — pruning them broke the strict check, and a generated proof may cite any of them by name; remove one by hand only if the check stays green without it:\n", .{kept.items.len}) catch return error.OutOfMemory;
        for (kept.items) |d| {
            report.writer.print("  line {d}: fact {s}\n", .{ line(source, d.name_start), d.name }) catch return error.OutOfMemory;
        }
    }
    if (dead.items.len == 0) {
        report.writer.writeAll("nothing to prune: every declaration is cited\n") catch return error.OutOfMemory;
        return .{ .source = null, .text = try report.toOwnedSlice(), .ok = true };
    }

    var spans: std.ArrayList(Span) = .empty;
    for (dead.items) |d| try spans.append(arena, lineSpan(source, d.start, d.end));
    const pruned = try excise(arena, source, spans.items);

    report.writer.print("pruned {d} uncited declaration(s):\n", .{dead.items.len}) catch return error.OutOfMemory;
    for (dead.items) |d| {
        report.writer.print("  line {d}: {s} {s}\n", .{ line(source, d.name_start), d.kind.spelling(), d.name }) catch return error.OutOfMemory;
    }
    return .{ .source = pruned, .text = try report.toOwnedSlice(), .ok = true };
}

// -- step/block insertion -----------------------------------------------------

/// A proof step's anchor: where its `@label` sits and at what indentation.
const Anchor = struct {
    /// offset of the line start of the `@label` line (where the insertion goes)
    line_start: u32,
    /// the anchor's own indentation, in spaces — the depth an inserted step is
    /// re-indented to
    indent: usize,
};

fn findTheorem(decls: []const Decl, name: []const u8) ?Decl {
    for (decls) |d| {
        switch (d.kind) {
            // every proof-carrying declaration: an exercise's steps are addressed exactly
            // as a theorem's are
            .theorem, .lemma, .exercise => {},
            else => continue,
        }
        if (std.mem.eql(u8, d.name, name)) return d;
    }
    return null;
}

/// Find `@label` WITHIN one theorem's span. Scoping to the theorem is what stops
/// the classic failure: two near-identical proofs in one file share label
/// spellings, and a file-wide search finds the first, which is almost never the
/// one meant.
fn findAnchor(source: []const u8, toks: []const Token, thm: Decl, label: []const u8) ?Anchor {
    for (toks) |tok| {
        if (tok.tag != .at_label) continue;
        if (tok.start < thm.start or tok.end > thm.end) continue;
        if (!std.mem.eql(u8, source[tok.start + 1 .. tok.end], label)) continue;
        var ls = tok.start;
        while (ls > 0 and source[ls - 1] != '\n') ls -= 1;
        var indent: usize = 0;
        while (ls + indent < source.len and source[ls + indent] == ' ') indent += 1;
        return .{ .line_start = ls, .indent = indent };
    }
    return null;
}

/// Re-indent a block of text from its own left margin to `indent` spaces.
/// The body arrives verbatim from stdin — written at whatever margin was
/// convenient — and must land at the anchor's depth. Computing the shift from the
/// body's own minimum indentation is what makes "verbatim" and "correctly nested"
/// both true.
fn reindent(arena: Allocator, body: []const u8, indent: usize) Allocator.Error![]const u8 {
    var min: usize = std.math.maxInt(usize);
    var it = std.mem.splitScalar(u8, body, '\n');
    while (it.next()) |l| {
        if (std.mem.trim(u8, l, " \t\r").len == 0) continue;
        var n: usize = 0;
        while (n < l.len and l[n] == ' ') n += 1;
        min = @min(min, n);
    }
    if (min == std.math.maxInt(usize)) min = 0;

    var out: std.Io.Writer.Allocating = .init(arena);
    var lines = std.mem.splitScalar(u8, body, '\n');
    var first = true;
    while (lines.next()) |l| {
        if (!first) out.writer.writeByte('\n') catch return error.OutOfMemory;
        first = false;
        const trimmed = std.mem.trimEnd(u8, l, " \t\r");
        if (trimmed.len == 0) continue;
        const stripped = if (trimmed.len >= min) trimmed[min..] else std.mem.trimStart(u8, trimmed, " ");
        out.writer.splatByteAll(' ', indent) catch return error.OutOfMemory;
        out.writer.writeAll(stripped) catch return error.OutOfMemory;
    }
    return out.toOwnedSlice();
}

/// `2b4m edit insert-step <file> <theorem> <before-label>` with the step body on
/// stdin. The body goes in VERBATIM (re-indented to the anchor's depth) — the
/// author wrote the step, not the tool.
///
/// FLAT STEPS ONLY: a body containing a brace is refused and sent to
/// `insert-block`. A balanced block would splice perfectly well — the parser is
/// whitespace-insensitive and `reindent` handles the nesting — but taking that
/// route means hand-writing the closing brace and the discharge step, which is
/// the bookkeeping `insert-block` exists to supply. An UNBALANCED one is worse:
/// with no brace check here it spliced straight through and left the file with
/// a block open at `qed`.
pub fn insertStep(
    arena: Allocator,
    source: []const u8,
    theorem: []const u8,
    before: []const u8,
    body: []const u8,
) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const thm = findTheorem(decls, theorem) orelse
        return err(arena, "no theorem, lemma or exercise named '{s}' in this file\n", .{theorem});
    const anchor = findAnchor(source, toks, thm, before) orelse
        return err(arena, "no step labeled '{s}' in theorem '{s}'\n", .{ before, theorem });

    const trimmed = std.mem.trim(u8, body, " \t\r\n");
    if (trimmed.len == 0) return err(arena, "insert-step reads the step body on stdin — got nothing\n", .{});

    // A BLOCK BELONGS TO `insert-block`. Tested on the LEXED tokens, so a brace
    // inside a comment or a string is not a block — only a real `{`/`}` is.
    const body_toks = try tokenize(arena, trimmed);
    for (body_toks) |tok| switch (tok.tag) {
        .l_brace, .r_brace => return err(
            arena,
            "insert-step takes FLAT steps; this body contains a block (line {d}) — use `2b4m edit insert-block`, which writes the closing brace and the discharge step for you\n",
            .{line(trimmed, tok.start)},
        ),
        else => {},
    };

    const placed = try reindent(arena, trimmed, anchor.indent);

    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.writeAll(source[0..anchor.line_start]) catch return error.OutOfMemory;
    out.writer.writeAll(placed) catch return error.OutOfMemory;
    out.writer.writeByte('\n') catch return error.OutOfMemory;
    out.writer.writeAll(source[anchor.line_start..]) catch return error.OutOfMemory;

    const spliced = try out.toOwnedSlice();
    return .{
        .source = try formatDeclaration(arena, spliced, theorem),
        .text = try std.fmt.allocPrint(arena, "inserted {d} line(s) before `{s}` in '{s}', at indent {d}\n", .{ std.mem.count(u8, placed, "\n") + 1, before, theorem, anchor.indent }),
        .ok = true,
    };
}

/// What kind of block an opening line starts, which fixes its discharge rule.
const BlockKind = enum {
    /// `fix x: S {` — discharged by `generalize`, conclusion gets a `forall` prefix
    fix,
    /// `assume F {` — discharged by `discharge`, conclusion becomes `F -> …`
    assume,
    /// `unpack … {` — discharged by `unpacked`, conclusion is the witness-free statement
    unpack,
};

const Opening = struct {
    kind: BlockKind,
    /// `fix`: the binder plus its sort, as written (`m: Nat`)
    binder: []const u8,
    /// `assume`: the assumed formula, as written
    formula: []const u8,
};

/// `2b4m edit insert-block <file> <theorem> <before-label>` with an UNCLOSED
/// block opening on stdin — exactly as it would appear in the file, brace open.
/// The tool supplies what is mechanical: the closing brace, the discharge step,
/// and that step's statement (the block's last claim under its binder/antecedent
/// prefix).
///
/// Writing the opening yourself and having the closing supplied is the split that
/// matters: the opening is content (which binder, which hypothesis), and the
/// closing is bookkeeping at a depth that is easy to get wrong by hand.
pub fn insertBlock(
    arena: Allocator,
    source: []const u8,
    theorem: []const u8,
    before: []const u8,
    body: []const u8,
    closer_label: ?[]const u8,
) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const thm = findTheorem(decls, theorem) orelse
        return err(arena, "no theorem, lemma or exercise named '{s}' in this file\n", .{theorem});
    const anchor = findAnchor(source, toks, thm, before) orelse
        return err(arena, "no step labeled '{s}' in theorem '{s}'\n", .{ before, theorem });

    const trimmed = std.mem.trim(u8, body, " \t\r\n");
    if (trimmed.len == 0) return err(arena, "insert-block reads the block's opening on stdin — got nothing\n", .{});

    // Braces must be UNBALANCED (one open) — closing it is the job. Counted on
    // the LEXED tokens, so a brace inside a comment or a string is not nesting.
    var depth: i32 = 0;
    var saw_brace = false;
    const opening_toks = try tokenize(arena, trimmed);
    for (opening_toks) |tok| switch (tok.tag) {
        .l_brace => {
            depth += 1;
            saw_brace = true;
        },
        .r_brace => {
            depth -= 1;
            saw_brace = true;
        },
        else => {},
    };
    // NO BRACE AT ALL is a different mistake from a CLOSED one, and saying
    // "already closed" about a body that was never opened sends the author
    // looking for a brace that isn't there.
    if (!saw_brace) {
        return err(arena, "insert-block reads a block OPENING, and this body has no block in it — a flat step goes in with `2b4m edit insert-step`\n", .{});
    }
    if (depth == 0) {
        return err(arena, "the block on stdin is already closed — insert-block supplies the closing brace and the discharge step, so give it the opening UNCLOSED: drop the final `}}` and the discharge step you wrote after it\n", .{});
    }
    if (depth < 0) return err(arena, "the block on stdin closes more braces than it opens\n", .{});
    if (depth > 1) return err(arena, "the block on stdin leaves {d} braces open — insert-block closes exactly one\n", .{depth});

    const block_label = labelOf(trimmed) orelse
        return err(arena, "the block on stdin has no `@label` — its first line should be `@label |`\n", .{});
    const opening = parseOpening(trimmed) orelse
        return err(arena, "cannot read the block opening: expected a `fix <var>: <Sort> {{`, `assume <formula> {{`, or `unpack … {{` line\n", .{});
    const last = lastStep(trimmed) orelse
        return err(arena, "the block on stdin has no step inside it to discharge\n", .{});

    // the discharge step's statement, from the block's own last claim
    const statement = switch (opening.kind) {
        .fix => try std.fmt.allocPrint(arena, "forall {s}; {s}", .{ opening.binder, last.claim }),
        .assume => try std.fmt.allocPrint(arena, "{s} -> {s}", .{ opening.formula, last.claim }),
        .unpack => last.claim,
    };
    const rule = switch (opening.kind) {
        .fix => "generalize",
        .assume => "discharge",
        .unpack => "unpacked",
    };
    const cited = closer_label orelse block_label;

    var piece: std.Io.Writer.Allocating = .init(arena);
    piece.writer.writeAll(trimmed) catch return error.OutOfMemory;
    // close the block at the opening's own indentation
    piece.writer.print("\n{s}}}", .{spaces(opening_indent(trimmed))}) catch return error.OutOfMemory;
    piece.writer.print("\n@{s} |\n  {s}\n  [by {s} {s}]", .{ dischargeLabel(arena, opening, cited) catch return error.OutOfMemory, statement, rule, cited }) catch return error.OutOfMemory;

    const placed = try reindent(arena, try piece.toOwnedSlice(), anchor.indent);

    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.writeAll(source[0..anchor.line_start]) catch return error.OutOfMemory;
    out.writer.writeAll(placed) catch return error.OutOfMemory;
    out.writer.writeByte('\n') catch return error.OutOfMemory;
    out.writer.writeAll(source[anchor.line_start..]) catch return error.OutOfMemory;

    const spliced_block = try out.toOwnedSlice();
    return .{
        .source = try formatDeclaration(arena, spliced_block, theorem),
        .text = try std.fmt.allocPrint(
            arena,
            "inserted a `{s}` block before `{s}` in '{s}', closed at indent {d}, discharged by `{s} {s}`\n",
            .{ @tagName(opening.kind), before, theorem, anchor.indent, rule, cited },
        ),
        .ok = true,
    };
}

fn spaces(n: usize) []const u8 {
    const pad = " " ** 64;
    return pad[0..@min(n, pad.len)];
}

/// Indentation of the line that opens the block (the `fix`/`assume` line), which
/// is where its closing brace belongs.
fn opening_indent(body: []const u8) usize {
    var it = std.mem.splitScalar(u8, body, '\n');
    while (it.next()) |l| {
        const t = std.mem.trimStart(u8, l, " ");
        if (std.mem.startsWith(u8, t, "fix ") or std.mem.startsWith(u8, t, "assume ") or std.mem.startsWith(u8, t, "unpack ")) {
            return l.len - t.len;
        }
    }
    return 0;
}

/// The block's own `@label` — its first line's label, which the discharge cites.
fn labelOf(body: []const u8) ?[]const u8 {
    const t = std.mem.trimStart(u8, body, " \t\r\n");
    if (t.len == 0 or t[0] != '@') return null;
    var n: usize = 1;
    while (n < t.len and isNameByte(t[n])) n += 1;
    if (n == 1) return null;
    return t[1..n];
}

/// A discharge step's own label, by the conventions in agents/style-guide.md:
/// a `fix` generalizing `x` discharges as `@discharge-x`; an `assume` exports as
/// `@<block-label>-implies-conclusion`; an `unpack` as `@<block-label>-concluded`.
fn dischargeLabel(arena: Allocator, opening: Opening, cited: []const u8) Allocator.Error![]const u8 {
    return switch (opening.kind) {
        .fix => blk: {
            const name = std.mem.sliceTo(opening.binder, ':');
            break :blk try std.fmt.allocPrint(arena, "discharge-{s}", .{std.mem.trim(u8, name, " ")});
        },
        .assume => try std.fmt.allocPrint(arena, "{s}-implies-conclusion", .{cited}),
        .unpack => try std.fmt.allocPrint(arena, "{s}-concluded", .{cited}),
    };
}

/// Read the block's opening line to learn its kind and what it binds/assumes.
fn parseOpening(body: []const u8) ?Opening {
    var it = std.mem.splitScalar(u8, body, '\n');
    while (it.next()) |l| {
        const t = std.mem.trim(u8, l, " \t\r");
        if (std.mem.startsWith(u8, t, "fix ")) {
            const rest = std.mem.trim(u8, t["fix ".len..], " \t");
            const brace = std.mem.lastIndexOfScalar(u8, rest, '{') orelse return null;
            return .{ .kind = .fix, .binder = std.mem.trim(u8, rest[0..brace], " \t"), .formula = "" };
        }
        if (std.mem.startsWith(u8, t, "assume ")) {
            const rest = std.mem.trim(u8, t["assume ".len..], " \t");
            const brace = std.mem.lastIndexOfScalar(u8, rest, '{') orelse return null;
            return .{ .kind = .assume, .binder = "", .formula = std.mem.trim(u8, rest[0..brace], " \t") };
        }
        if (std.mem.startsWith(u8, t, "unpack ")) {
            return .{ .kind = .unpack, .binder = "", .formula = "" };
        }
    }
    return null;
}

/// A step's CLAIM — what the discharge step must restate. (A step's label is
/// read separately by `labelOf`, from the block's first line.)
const Step = struct { claim: []const u8 };

/// The LAST step inside the block — whose claim the discharge step restates. A
/// step is `@label |` then its formula on the following line(s); the claim is
/// everything up to the `[by …]` justification.
fn lastStep(body: []const u8) ?Step {
    var lines: std.ArrayList([]const u8) = .empty;
    var fba_buf: [64 * 1024]u8 = undefined;
    var fba: std.heap.FixedBufferAllocator = .init(&fba_buf);
    var it = std.mem.splitScalar(u8, body, '\n');
    while (it.next()) |l| lines.append(fba.allocator(), l) catch return null;

    var i: usize = lines.items.len;
    while (i > 0) {
        i -= 1;
        const t = std.mem.trim(u8, lines.items[i], " \t\r");
        if (t.len == 0 or t[0] != '@') continue;
        // the claim: the rest of this line after `|`, else the following lines
        // until the `[by …]`/`[using …]` justification
        if (std.mem.indexOfScalar(u8, t, '|')) |bar| {
            const inline_rest = std.mem.trim(u8, t[bar + 1 ..], " \t");
            if (inline_rest.len > 0) {
                const cut = std.mem.indexOfScalar(u8, inline_rest, '[') orelse inline_rest.len;
                const claim = std.mem.trim(u8, inline_rest[0..cut], " \t");
                if (claim.len > 0) return .{ .claim = claim };
            }
        }
        var claim_lines: std.ArrayList([]const u8) = .empty;
        var j = i + 1;
        while (j < lines.items.len) : (j += 1) {
            const c = std.mem.trim(u8, lines.items[j], " \t\r");
            if (c.len == 0) continue;
            if (c[0] == '[' or c[0] == '@' or c[0] == '}') break;
            claim_lines.append(fba.allocator(), c) catch return null;
        }
        if (claim_lines.items.len == 0) continue;
        const claim = std.mem.join(fba.allocator(), " ", claim_lines.items) catch return null;
        return .{ .claim = claim };
    }
    return null;
}

// -- new-fact -----------------------------------------------------------------

/// Which top-level fact arrived on stdin, and what that implies. The KEYWORD
/// selects the kind, so one command handles all five; what differs is the
/// manifest entry and where the declaration may legally sit.
const FactKind = enum {
    theorem,
    lemma,
    exercise,
    axiom,
    hole,
    model,

    fn parse(body: []const u8) ?FactKind {
        inline for (@typeInfo(FactKind).@"enum".fields) |f| {
            if (std.mem.startsWith(u8, body, @tagName(@field(FactKind, f.name)) ++ " ")) {
                return @field(FactKind, f.name);
            }
        }
        return null;
    }

    /// Does this kind owe an `intheory` manifest entry? Only a `theorem` does:
    /// the manifest lists what the file EXPORTS and promises to prove. A `lemma`
    /// is the file's own working step; an `exercise` is citable by nothing, so it
    /// exports nothing to list; an `axiom`/`hole` is an assumption, not a promise;
    /// a `model` is structure reuse and proves nothing of its own.
    fn owesManifest(kind: FactKind) bool {
        return kind == .theorem;
    }

    /// Must this kind sit in the file's HEADER — before the first
    /// `theorem`/`lemma`/`model`? Under `--library` an `axiom`, `hole` or `model`
    /// after the first proof is an error: a library file's header declares
    /// everything it assumes and promises before any of it is used. So appending
    /// one at end of file would pass a plain check and fail the library gate,
    /// which is the gate that matters for `std/`.
    /// "a theorem" / "an axiom" — the report reads as prose, so the article has
    /// to follow the word.
    fn article(kind: FactKind) []const u8 {
        return switch (kind) {
            .axiom, .exercise => "an",
            .theorem, .lemma, .hole, .model => "a",
        };
    }

    fn belongsInHeader(kind: FactKind) bool {
        return switch (kind) {
            .axiom, .hole, .model => true,
            // an exercise carries a proof, so like a theorem it may follow one.
            .theorem, .lemma, .exercise => false,
        };
    }
};

/// `2b4m edit new-fact <file> [before-name]` with a WHOLE top-level fact on
/// stdin — a `theorem`, `lemma`, `axiom`, `hole` or `model`. The stdin keyword
/// selects the kind, and the kind decides two things the author would otherwise
/// have to remember:
///
/// 1. **The `intheory` entry**, written for a `theorem` and only a theorem.
/// 2. **WHERE it may go.** An `axiom`/`hole`/`model` is placed in the HEADER,
///    because `--library` rejects one that follows the first proof.
///
/// `--after <identifier>` overrides placement to just after a named VOCABULARY
/// declaration, which is how a `model` lands immediately after the `fact` aliases
/// whose obligations it discharges.
pub fn newFact(
    arena: Allocator,
    source: []const u8,
    body: []const u8,
    before: ?[]const u8,
    after: ?[]const u8,
) Allocator.Error!Result {
    const trimmed = std.mem.trim(u8, body, " \t\r\n");
    if (trimmed.len == 0) return err(arena, "new-fact reads a whole top-level fact on stdin — got nothing\n", .{});
    if (before != null and after != null) {
        return err(arena, "at most one placement: a positional name places the fact BEFORE it, --after places it AFTER a vocabulary declaration\n", .{});
    }

    // THE KEYWORD IS READ PAST ANY LEADING COMMENT. A fact arrives with its
    // strategy comment attached, and the house style puts a `// -- section --`
    // banner above that with a BLANK LINE between — so line one is routinely a
    // comment and the keyword sits further down. The comment travels with the
    // declaration either way; only the kind and name come from the declaration.
    const declaration = splitLeadingComment(trimmed).declaration;
    const kind = FactKind.parse(declaration) orelse return err(
        arena,
        "expected a top-level fact on stdin — `theorem`, `lemma`, `axiom`, `hole` or `model` — got: {s}\n",
        .{firstLine(trimmed)},
    );
    const name = declaredName(declaration, @tagName(kind)) orelse
        return err(arena, "cannot read the name from: {s}\n", .{firstLine(declaration)});

    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    // AN `intheory` ENTRY IS A PROMISE, NOT A CLAIM ON THE NAME. A file forwards
    // what it will prove and proves it below, so an entry and its theorem coexist
    // by design — and an entry whose theorem is missing is a file mid-authoring,
    // where writing that theorem is precisely this command's job. Treating the
    // entry as a collision refused the natural "declare in the manifest, then
    // write the proof" order. (`rename` excludes `intheory` for the same reason.)
    //
    // ONLY A `theorem` CAN KEEP IT, since that is what the entry promises. A
    // `lemma` of the forwarded name leaves the promise unfulfilled AND is
    // uncitable from outside, so it is refused here rather than reported as
    // keeping a promise it cannot keep.
    var promised = false;
    for (decls) |d| {
        if (!std.mem.eql(u8, d.name, name)) continue;
        if (d.kind == .intheory) {
            if (kind != .theorem) {
                return err(
                    arena,
                    "the manifest promises a THEOREM named '{s}' (line {d}), so only a `theorem` can keep that promise — this is {s} {s}\n",
                    .{ name, line(source, d.name_start), kind.article(), @tagName(kind) },
                );
            }
            promised = true;
            continue;
        }
        return err(arena, "'{s}' is already declared in this file (line {d})\n", .{ name, line(source, d.name_start) });
    }

    // WHERE IT GOES, and what the report should say about that.
    var insert_at: u32 = @intCast(source.len);
    var placement: []const u8 = "at end of file";
    if (before) |b| {
        const target = findNamed(decls, b) orelse
            return err(arena, "no declaration named '{s}' to place before\n", .{b});
        insert_at = lineSpan(source, target.start, target.end).start;
        placement = try std.fmt.allocPrint(arena, "before `{s}`", .{b});
    } else if (after) |a| {
        const target = findNamed(decls, a) orelse
            return err(arena, "no declaration named '{s}' in this file\n", .{a});
        if (!isVocabulary(target.kind)) {
            return err(
                arena,
                "--after names a VOCABULARY declaration (a sort/const/oper/pred alias, a `fact`, or a `theory`); '{s}' is a {s} — to place relative to a proof, give its name as the positional argument instead\n",
                .{ a, target.kind.spelling() },
            );
        }
        insert_at = lineSpan(source, target.start, target.end).end;
        placement = try std.fmt.allocPrint(arena, "after `{s}`", .{a});
    } else if (kind.belongsInHeader()) {
        // just before the first proof — the end of the header. `--library` rejects
        // an axiom/hole/model that follows one.
        insert_at = headerEnd(source, decls);
        placement = "in the header, before the first proof";
    }

    // where the `intheory` entry goes: after the LAST existing one, else at the
    // start of the first proof's line.
    // A STANDING PROMISE IS REUSED, NOT RESTATED: `promised` means the manifest
    // already names this theorem, so writing a second entry would make the file a
    // duplicate declaration of its own promise.
    var manifest_at: ?u32 = null;
    if (kind.owesManifest() and !promised) {
        for (decls) |d| {
            // just past the END OF ITS LINE, not its `lineSpan` — a declaration's
            // span runs to the next keyword, which here would swallow the blank
            // line and the strategy comment belonging to the first theorem, and
            // the entry would land between that comment and the theorem it
            // describes.
            if (d.kind == .intheory) manifest_at = endOfLine(source, d.name_end);
        }
        if (manifest_at == null) manifest_at = headerEnd(source, decls);
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    var cursor: u32 = 0;
    // emit in offset order: the manifest entry may sit before or after the body
    const manifest_first = manifest_at != null and manifest_at.? <= insert_at;
    if (manifest_first) {
        w.writeAll(source[cursor..manifest_at.?]) catch return error.OutOfMemory;
        w.print("intheory {s}\n", .{name}) catch return error.OutOfMemory;
        cursor = manifest_at.?;
    }
    w.writeAll(source[cursor..insert_at]) catch return error.OutOfMemory;
    if (insert_at == source.len and source.len > 0 and source[source.len - 1] != '\n') {
        w.writeByte('\n') catch return error.OutOfMemory;
    }
    if (insert_at == source.len) w.writeByte('\n') catch return error.OutOfMemory;
    w.writeAll(trimmed) catch return error.OutOfMemory;
    w.writeByte('\n') catch return error.OutOfMemory;
    if (insert_at != source.len) w.writeByte('\n') catch return error.OutOfMemory;
    cursor = insert_at;
    if (!manifest_first) {
        if (manifest_at) |m| {
            w.writeAll(source[cursor..m]) catch return error.OutOfMemory;
            w.print("intheory {s}\n", .{name}) catch return error.OutOfMemory;
            cursor = m;
        }
    }
    w.writeAll(source[cursor..]) catch return error.OutOfMemory;

    var report: std.Io.Writer.Allocating = .init(arena);
    report.writer.print("added {s} '{s}' {s}", .{ @tagName(kind), name, placement }) catch return error.OutOfMemory;
    if (promised) {
        report.writer.print(", keeping a promise already in the manifest\n", .{}) catch return error.OutOfMemory;
    } else if (kind.owesManifest()) {
        report.writer.print(", with `intheory {s}`\n", .{name}) catch return error.OutOfMemory;
    } else {
        report.writer.print(" ({s} {s} needs no manifest entry)\n", .{ kind.article(), @tagName(kind) }) catch return error.OutOfMemory;
    }
    // THE INSERTION IS THE UNIT HERE: `new-fact` authors a whole declaration, so
    // that declaration is what gets normalized — the rest of the file is no more
    // this edit's business than it is an `insert-step`'s.
    const with_fact = try out.toOwnedSlice();
    return .{
        .source = try formatDeclaration(arena, with_fact, name),
        .text = try report.toOwnedSlice(),
        .ok = true,
    };
}

/// Is this a VOCABULARY declaration — one that names a symbol or re-exports a
/// fact, rather than asserting or proving something? These are what `--after` may
/// target, and (per `### KEYWORD: intheory`) the ones that stay legal anywhere in
/// a library file, since none of them adds an assumption or a promise.
fn isVocabulary(kind: DeclKind) bool {
    return switch (kind) {
        .sort, .konst, .oper, .pred, .fact, .theory, .define => true,
        .theorem, .lemma, .exercise, .axiom, .hole, .model, .intheory => false,
    };
}

/// Any declaration by name, whatever its kind.
fn findNamed(decls: []const Decl, name: []const u8) ?Decl {
    for (decls) |d| {
        if (d.kind == .intheory) continue; // a forward entry, not the declaration
        if (std.mem.eql(u8, d.name, name)) return d;
    }
    return null;
}

/// Where the file's HEADER ends: the start of the first `theorem`, `lemma` or
/// `model` line. That boundary is `--library`'s rule — everything a library file
/// assumes and promises is declared before any of it is used — and it is what
/// `2b4m index` prints.
fn headerEnd(source: []const u8, decls: []const Decl) u32 {
    for (decls) |d| switch (d.kind) {
        .theorem, .lemma, .model => return lineSpan(source, d.start, d.end).start,
        else => {},
    };
    return @intCast(source.len);
}

/// Just past the newline ending the line `offset` sits on.
fn endOfLine(source: []const u8, offset: u32) u32 {
    var e = offset;
    while (e < source.len and source[e] != '\n') e += 1;
    if (e < source.len) e += 1;
    return e;
}

fn firstLine(text: []const u8) []const u8 {
    return text[0 .. std.mem.indexOfScalar(u8, text, '\n') orelse text.len];
}

/// The name a declaration gives itself, read off the text after its keyword.
fn declaredName(body: []const u8, keyword: []const u8) ?[]const u8 {
    const t = std.mem.trimStart(u8, body[keyword.len..], " \t");
    var n: usize = 0;
    while (n < t.len and ((t[n] >= 'a' and t[n] <= 'z') or (t[n] >= 'A' and t[n] <= 'Z') or (t[n] >= '0' and t[n] <= '9') or t[n] == '_')) n += 1;
    return if (n == 0) null else t[0..n];
}

// -- delete-step --------------------------------------------------------------

/// A step's full extent: where its `@label` line starts and where the step ends.
/// Computed rather than assumed — a step is USUALLY three lines (label / formula /
/// justification) but may be one (the inline form) or several (a wrapped formula),
/// so "label plus two" is wrong often enough to matter.
/// A BLOCK step needs no special case here: its span is found the same way (the
/// brace depth below carries it past the block's body), and `deleteStep` refuses it
/// through the citation check, since the step that discharges a block always cites
/// it.
const StepSpan = struct {
    start: u32,
    end: u32,
};

/// The extent of the step labelled `label` inside `thm`: from its line start to
/// just before the next `@label` at or above its own indentation (or the `qed`).
fn stepSpan(source: []const u8, toks: []const Token, thm: Decl, label: []const u8) ?StepSpan {
    const anchor = findAnchor(source, toks, thm, label) orelse return null;

    // the end: the next `@label` line whose indentation is <= this one's, or `qed`.
    var end: u32 = thm.end;
    var depth: i32 = 0;
    var i = anchor.line_start;
    var seen_own_label = false;
    while (i < thm.end) {
        // walk line by line
        var line_end = i;
        while (line_end < source.len and source[line_end] != '\n') line_end += 1;
        const text = source[i..line_end];
        for (text) |c| switch (c) {
            '{' => depth += 1,
            '}' => depth -= 1,
            else => {},
        };
        const trimmed = std.mem.trimStart(u8, text, " ");
        const line_indent = text.len - trimmed.len;
        if (std.mem.startsWith(u8, trimmed, "@")) {
            if (seen_own_label and depth <= 0 and line_indent <= anchor.indent) {
                end = i;
                break;
            }
            seen_own_label = true;
        }
        if (std.mem.eql(u8, std.mem.trim(u8, text, " \t\r"), "qed")) {
            end = i;
            break;
        }
        i = line_end + 1;
        if (i >= thm.end) {
            end = thm.end;
            break;
        }
    }
    return .{ .start = anchor.line_start, .end = end };
}

/// Every step label inside `thm` that CITES `label` in its justification. The
/// refusal criterion: a cited step may not be deleted, and naming the citers is
/// what makes the refusal actionable.
fn citersOf(
    arena: Allocator,
    source: []const u8,
    toks: []const Token,
    thm: Decl,
    label: []const u8,
    own: StepSpan,
) Allocator.Error![][]const u8 {
    var list: std.ArrayList([]const u8) = .empty;
    var current: []const u8 = "";
    for (toks) |tok| {
        if (tok.start < thm.start or tok.end > thm.end) continue;
        if (tok.tag == .at_label) {
            current = source[tok.start + 1 .. tok.end];
            continue;
        }
        // a citation is a bare identifier/kebab token spelled like the label, in a
        // justification — and never the step's own definition
        if (tok.tag != .identifier and tok.tag != .kebab_identifier) continue;
        if (tok.start >= own.start and tok.start < own.end) continue;
        if (!spelled(source, tok, label)) continue;
        // record the enclosing step once
        var already = false;
        for (list.items) |seen| {
            if (std.mem.eql(u8, seen, current)) already = true;
        }
        if (!already and current.len > 0) try list.append(arena, current);
    }
    return list.toOwnedSlice(arena);
}

/// `2b4m edit delete-step <file> <theorem> <label>` — remove a step nothing cites.
///
/// Mechanizes the engine's own `unused fact: step 'X' is never used`. REFUSES when
/// a later step or the conclusion cites the label, naming the citers: that refusal
/// is the whole value over `sed -i '/@label/,+2d'`, which breaks the proof
/// silently and surfaces the error elsewhere.
///
/// Default `--norevert`, and for a reason worth stating: you delete a step
/// EXPECTING breakage. What the check then reports — which steps actually depended
/// on it — is the answer you were after, so reverting would discard it.
pub fn deleteStep(
    arena: Allocator,
    source: []const u8,
    theorem: []const u8,
    label: []const u8,
) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const thm = findTheorem(decls, theorem) orelse
        return err(arena, "no theorem, lemma or exercise named '{s}' in this file\n", .{theorem});
    const span = stepSpan(source, toks, thm, label) orelse
        return err(arena, "no step labeled '{s}' in theorem '{s}'\n", .{ label, theorem });

    // NO SEPARATE BLOCK-STEP REFUSAL. A block step is ALWAYS cited — by the
    // `generalize`/`discharge`/`unpacked` step that closes it, which is what makes
    // it a block rather than a dead end — so the citation check below refuses every
    // one of them already, naming the discharge as the citer. A dedicated check
    // would be unreachable code wearing the costume of a safeguard.
    const citers = try citersOf(arena, source, toks, thm, label, span);
    if (citers.len > 0) {
        var report: std.Io.Writer.Allocating = .init(arena);
        report.writer.print("error: step '{s}' is cited by {d} later step(s), so deleting it would break the proof:\n", .{ label, citers.len }) catch return error.OutOfMemory;
        for (citers) |c| report.writer.print("  @{s}\n", .{c}) catch return error.OutOfMemory;
        report.writer.writeAll("  (delete those first, or rewrite them not to cite it)\n") catch return error.OutOfMemory;
        return .{ .source = null, .text = try report.toOwnedSlice(), .ok = false };
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.writeAll(source[0..span.start]) catch return error.OutOfMemory;
    out.writer.writeAll(source[span.end..]) catch return error.OutOfMemory;
    const trimmed_source = try out.toOwnedSlice();
    return .{
        // a deletion cannot mis-indent what remains, but it can leave a stray
        // blank line where the step was — which `fmt` collapses
        .source = try formatDeclaration(arena, trimmed_source, theorem),
        .text = try std.fmt.allocPrint(
            arena,
            "deleted step `{s}` from '{s}' ({d} line(s)); nothing cited it\n",
            .{ label, theorem, std.mem.count(u8, source[span.start..span.end], "\n") },
        ),
        .ok = true,
    };
}

// -- delete-lemma -------------------------------------------------------------

/// Collect every CITATION-SLOT token in a step tree. The slots are exactly the
/// places a fact name may legally appear as a reference: `refs` (what the rule
/// consumes), the `rule` token itself (`[by cite X]` puts the name there for
/// some spellings), `schema` (an `instantiation`'s target), and `fallback`
/// (`arithmetic`'s manual certificate).
///
/// WHY THE AST AND NOT A TOKEN SCAN. A bare-token search cannot tell a citation
/// from a same-spelled STEP LABEL, `fix` BINDER, or symbol inside a formula —
/// and all three occur. Measured on a fixture: a decoy proof with a step
/// `@targetLemma` beside a real `[by cite targetLemma]` makes a token scan
/// report two citers where there is one, which would refuse a safe deletion.
/// The AST separates `Step.label` and `FixBlock.name` from `Claim.refs` by
/// construction, so the search is positional rather than textual.
fn collectRefs(arena: Allocator, steps: []const ast.Step, out: *std.ArrayList(lexer.Token)) Allocator.Error!void {
    for (steps) |step| switch (step.body) {
        .claim => |c| {
            try out.append(arena, c.rule);
            for (c.refs) |r| try out.append(arena, r);
            if (c.schema) |sc| try out.append(arena, sc);
            if (c.fallback) |fb| try out.append(arena, fb);
        },
        .assume => |b| try collectRefs(arena, b.steps, out),
        .fix => |b| try collectRefs(arena, b.steps, out),
        .unpack => |b| {
            // `unpack x: S from <step>` — the `from` IS a reference
            try out.append(arena, b.from);
            try collectRefs(arena, b.steps, out);
        },
        .case => |b| {
            // `case <disj> { arms }` — the eliminated disjunction IS a reference
            try out.append(arena, b.disj);
            for (b.arms) |arm| try collectRefs(arena, arm.steps, out);
        },
    };
}

/// Every top-level declaration whose body CITES `name`, found through the AST.
///
/// Also covers the non-proof routes a lemma could in principle be named by: a
/// `model` block's obligation discharges (`src <- localThm`) and a `fact`
/// alias's target. Both are REJECTED by the engine for a lemma, so finding one
/// means the file is already broken — but reporting it is better than deleting
/// out from under it.
fn lemmaCiters(
    arena: Allocator,
    source: []const u8,
    decls: []const ast.Decl,
    name: []const u8,
) Allocator.Error![][]const u8 {
    var list: std.ArrayList([]const u8) = .empty;
    for (decls) |decl| {
        var hits: std.ArrayList(lexer.Token) = .empty;
        const owner: []const u8 = switch (decl) {
            .theorem => |t| switch (t) {
                .local => |l| blk: {
                    try collectRefs(arena, l.steps, &hits);
                    break :blk tokenText(source, l.fact.name);
                },
                .alias => |a| blk: {
                    try hits.append(arena, a.target);
                    break :blk tokenText(source, a.name);
                },
            },
            .fact => |a| blk: {
                try hits.append(arena, a.target);
                break :blk tokenText(source, a.name);
            },
            .model => |m| blk: {
                for (m.obligations) |o| try hits.append(arena, o.target);
                break :blk tokenText(source, m.name);
            },
            else => continue,
        };
        // never count the declaration against itself
        if (std.mem.eql(u8, owner, name)) continue;
        for (hits.items) |tok| {
            if (!spelledToken(source, tok, name)) continue;
            var already = false;
            for (list.items) |seen| if (std.mem.eql(u8, seen, owner)) {
                already = true;
            };
            if (!already) try list.append(arena, owner);
            break;
        }
    }
    return list.toOwnedSlice(arena);
}

/// A token's source text, quotes and all.
fn tokenText(source: []const u8, tok: lexer.Token) []const u8 {
    return source[tok.start..tok.end];
}

/// Does `tok` name `want`? Matches the WHOLE spelling, so a qualified
/// `ns.want` (one token) is not a match — correct here, since a qualified name
/// can never reach a lemma.
fn spelledToken(source: []const u8, tok: lexer.Token, want: []const u8) bool {
    return std.mem.eql(u8, tokenText(source, tok), want);
}

/// `2b4m edit delete-lemma <file> <name>` — remove a `lemma` nothing cites.
///
/// Mechanizes the engine's own `lemma 'X' is never cited in this file`, which
/// names deletion as one of its three repairs. REFUSES when some declaration
/// cites it, naming them.
///
/// LEMMAS ONLY, and that restriction is what makes the operation SOUND rather
/// than merely cautious. A `lemma` is file-local by language rule — enforced at
/// four independent sites: a cross-file cite is rejected, a `fact` re-export of
/// one is rejected, a `model` cannot map it, and the uncited check above reads
/// the same scope — so "nothing in this file cites it" IS "nothing cites it",
/// and a single-file scan is a COMPLETE citation search.
///
/// No such scan exists for a `theorem`. A theorem is reachable by qualified
/// name, through `using import`, through a `fact` re-export, through a model's
/// `<-`, and by WELL-KNOWN NAME from an accelerant's generated proof — that last
/// one spelled by no source token anywhere, so even a whole-corpus grep cannot
/// see it. Deleting a theorem on the strength of a local scan would be a
/// soundness claim the search cannot support, so this refuses one and says to
/// demote it first with `edit local`, where the uncited check then reports
/// honestly whether anything was reaching it.
///
/// Default `--norevert`, for `delete-step`'s reason: you delete EXPECTING
/// breakage, and what the check then reports — which lemmas only this one kept
/// alive — is the answer you were after.
pub fn deleteLemma(arena: Allocator, source: []const u8, name: []const u8) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const fact = findProofFact(decls, name) orelse
        return err(arena, "'{s}' is not declared in this file as a theorem or lemma\n", .{name});

    if (fact.kind != .lemma) {
        return err(
            arena,
            "'{s}' is a `{s}`, not a `lemma`, so a single-file scan cannot prove nothing cites it:\n" ++
                "  a theorem is reachable by qualified name, `using import`, a `fact` re-export, a\n" ++
                "  model's `<-`, and by well-known name from an accelerant's generated proof — which\n" ++
                "  no source token spells.\n" ++
                "  demote it first (`2b4m edit local <file> {s}`); the uncited-lemma check then reports\n" ++
                "  whether anything was reaching it.\n",
            .{ name, fact.kind.spelling(), name },
        );
    }

    // THE SEARCH IS AST-BASED, the splice offset-based. Parsing here is what
    // makes "nothing cites it" a positional claim about citation slots rather
    // than a textual one about spellings.
    const sink = try arena.create(diagnostics.Sink);
    sink.* = .init(arena);
    var p: parser.Parser = .init(arena, source, sink);
    const parsed = p.parseFile() catch
        return err(arena, "'{s}' does not parse, so its citations cannot be read; fix the file first\n", .{name});

    const citers = try lemmaCiters(arena, source, parsed.decls, name);
    if (citers.len > 0) {
        var report: std.Io.Writer.Allocating = .init(arena);
        report.writer.print("error: lemma '{s}' is cited by {d} declaration(s), so deleting it would break them:\n", .{ name, citers.len }) catch return error.OutOfMemory;
        for (citers) |c| report.writer.print("  {s}\n", .{c}) catch return error.OutOfMemory;
        report.writer.writeAll("  (delete those first, or rewrite them not to cite it)\n") catch return error.OutOfMemory;
        return .{ .source = null, .text = try report.toOwnedSlice(), .ok = false };
    }

    const span = lineSpan(source, fact.start, fact.end);
    return .{
        .source = try excise(arena, source, &.{span}),
        .text = try std.fmt.allocPrint(
            arena,
            "deleted lemma `{s}` ({d} line(s), its comment included); nothing cited it\n",
            .{ name, std.mem.count(u8, source[span.start..span.end], "\n") },
        ),
        .ok = true,
    };
}

// -- export / local -----------------------------------------------------------

/// Where a fact's `intheory` entry sits, if it has one.
fn manifestEntry(source: []const u8, decls: []const Decl, name: []const u8) ?Decl {
    for (decls) |d| {
        if (d.kind != .intheory) continue;
        if (std.mem.eql(u8, d.name, name)) return d;
    }
    _ = source;
    return null;
}

/// Find a `theorem` or `lemma` declaration by name, whichever it is.
fn findProofFact(decls: []const Decl, name: []const u8) ?Decl {
    for (decls) |d| {
        switch (d.kind) {
            .theorem, .lemma, .exercise => {},
            else => continue,
        }
        if (std.mem.eql(u8, d.name, name)) return d;
    }
    return null;
}

/// `2b4m edit export <file> <name>` — make a fact a `theorem` and ensure its
/// `intheory` entry.
///
/// Mechanizes the engine's own prescription, which names this exact repair: "'X'
/// is a `lemma`: it is not exported, so another file cannot re-export it either.
/// Make it a `theorem` where it is declared (and add its `intheory` entry)."
///
/// IDEMPOTENT, and its ONLY failure is a name that is not there. So it need not
/// care what the declaration currently says — all three starting states converge:
/// a `lemma` without an entry gets both changes, a `theorem` without one gets the
/// entry (the gap `new-fact` left, since that writes an entry only alongside a
/// declaration), and a `theorem` that already has one is a reported no-op.
///
/// RUNS NO CHECK. Exporting strictly WIDENS visibility — a `lemma` is citable in
/// its own file, a `theorem` there and elsewhere — so nothing that checked can
/// stop checking, and the one new obligation is the manifest entry this writes.
pub fn exportFact(arena: Allocator, source: []const u8, name: []const u8) Allocator.Error!Result {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const fact = findProofFact(decls, name) orelse
        return err(arena, "'{s}' is not declared in this file as a theorem or lemma\n", .{name});
    const entry = manifestEntry(source, decls, name);

    if (fact.kind == .theorem and entry != null) {
        return .{
            .source = null,
            .text = try std.fmt.allocPrint(arena, "'{s}' is already exported: a theorem with its manifest entry\n", .{name}),
            .ok = true,
        };
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    var cursor: u32 = 0;

    // the manifest entry goes after the LAST existing one, else at the header's end
    var manifest_at: ?u32 = null;
    if (entry == null) {
        for (decls) |d| {
            if (d.kind == .intheory) manifest_at = endOfLine(source, d.name_end);
        }
        if (manifest_at == null) manifest_at = headerEnd(source, decls);
    }

    // emit in offset order: the entry may precede or follow the declaration
    if (manifest_at) |m| {
        if (m <= fact.start) {
            w.writeAll(source[cursor..m]) catch return error.OutOfMemory;
            w.print("intheory {s}\n", .{name}) catch return error.OutOfMemory;
            cursor = m;
        }
    }
    if (fact.kind == .lemma) {
        // rewrite the keyword, which sits at the declaration's start
        w.writeAll(source[cursor..fact.start]) catch return error.OutOfMemory;
        w.writeAll("theorem") catch return error.OutOfMemory;
        cursor = fact.start + @as(u32, "lemma".len);
    }
    if (manifest_at) |m| {
        if (m > fact.start) {
            w.writeAll(source[cursor..m]) catch return error.OutOfMemory;
            w.print("intheory {s}\n", .{name}) catch return error.OutOfMemory;
            cursor = m;
        }
    }
    w.writeAll(source[cursor..]) catch return error.OutOfMemory;

    var report: std.Io.Writer.Allocating = .init(arena);
    if (fact.kind == .lemma) {
        report.writer.print("exported '{s}': now `theorem {s}`", .{ name, name }) catch return error.OutOfMemory;
    } else {
        report.writer.print("'{s}' was already a theorem", .{name}) catch return error.OutOfMemory;
    }
    if (entry == null) {
        report.writer.print(", with `intheory {s}` added\n", .{name}) catch return error.OutOfMemory;
    } else {
        report.writer.writeAll(", and already had its manifest entry\n") catch return error.OutOfMemory;
    }
    report.writer.writeAll("no check run: exporting only widens visibility, so nothing that checked can stop checking\n") catch return error.OutOfMemory;
    return .{ .source = try out.toOwnedSlice(), .text = try report.toOwnedSlice(), .ok = true };
}

/// `2b4m edit local <file> <name>` — make a theorem a `lemma`, dropping its
/// `intheory` entry.
///
/// The reverse of `export`, and the repair for the manifest diagnostic's other
/// branch ("…or make it a `lemma` if the file should not export it"). Its only
/// failure is a name that is not there; a fact that is already a `lemma` is a
/// reported no-op.
///
/// RUNS NO CHECK, and for a sharper reason than `export`'s. Localizing NARROWS
/// visibility, so it genuinely can break a library — by orphaning an axiom that
/// nothing reaches any more — but only `check --library` sees that. A per-file
/// `check --fast` would PASS and falsely reassure, which is worse than no check at
/// all. So this reports what it did and leaves the verdict to the user's gate.
pub fn localizeFact(arena: Allocator, source: []const u8, name: []const u8) Allocator.Error!Result {
    return unexportFact(arena, source, name, .lemma);
}

/// `2b4m edit exercise <file> <name>` — make a fact an `exercise`, dropping its `intheory`
/// entry.
///
/// The other direction out of the manifest. `local` says "this file still works with it";
/// `exercise` says "nothing should, including this file" — it is the keyword for a declaration
/// that DEMONSTRATES what another fact provides, so depending on one means depending on the
/// demonstration rather than the thing.
///
/// THE EXPORT-HYGIENE USE. An `examples.b4m` exists to reach its theory's headline results so
/// that an uncited export elsewhere is a real signal. Its own declarations are therefore
/// uncited BY CONSTRUCTION, which `theorem` + `intheory` cannot express and `exercise` states
/// exactly.
///
/// RUNS NO CHECK, for `local`'s sharper reason: this NARROWS visibility further than `local`
/// does, and only `check --library` sees what that orphans.
pub fn exerciseFact(arena: Allocator, source: []const u8, name: []const u8) Allocator.Error!Result {
    return unexportFact(arena, source, name, .exercise);
}

/// The shared body of `local` and `exercise`: rewrite the declaration keyword and drop the
/// `intheory` line. They differ only in the target keyword and what the report says, so the
/// offset bookkeeping — which must emit in source order, since the manifest entry may sit
/// either side of the declaration — lives in one place.
fn unexportFact(
    arena: Allocator,
    source: []const u8,
    name: []const u8,
    target: DeclKind,
) Allocator.Error!Result {
    const target_word = target.spelling();
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    const fact = findProofFact(decls, name) orelse
        return err(arena, "'{s}' is not declared in this file as a theorem, lemma or exercise\n", .{name});
    const entry = manifestEntry(source, decls, name);

    if (fact.kind == target and entry == null) {
        return .{
            .source = null,
            .text = try std.fmt.allocPrint(arena, "'{s}' is already {s} `{s}` with no manifest entry\n", .{ name, if (target == .exercise) "an" else "a", target_word }),
            .ok = true,
        };
    }

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    var cursor: u32 = 0;

    // drop the manifest entry's whole LINE, then rewrite the keyword — in offset
    // order, since the entry may sit either side of the declaration.
    const entry_span: ?struct { start: u32, end: u32 } = if (entry) |e| blk: {
        var s = e.start;
        while (s > 0 and source[s - 1] != '\n') s -= 1;
        break :blk .{ .start = s, .end = endOfLine(source, e.name_end) };
    } else null;

    if (entry_span) |es| {
        if (es.start <= fact.start) {
            w.writeAll(source[cursor..es.start]) catch return error.OutOfMemory;
            cursor = es.end;
        }
    }
    if (fact.kind != target) {
        w.writeAll(source[cursor..fact.start]) catch return error.OutOfMemory;
        w.writeAll(target_word) catch return error.OutOfMemory;
        cursor = fact.start + @as(u32, @intCast(fact.kind.spelling().len));
    }
    if (entry_span) |es| {
        if (es.start > fact.start) {
            w.writeAll(source[cursor..es.start]) catch return error.OutOfMemory;
            cursor = es.end;
        }
    }
    w.writeAll(source[cursor..]) catch return error.OutOfMemory;

    var report: std.Io.Writer.Allocating = .init(arena);
    if (fact.kind != target) {
        report.writer.print("'{s}' is now `{s} {s}`", .{ name, target_word, name }) catch return error.OutOfMemory;
    } else {
        report.writer.print("'{s}' was already {s} {s}", .{ name, if (target == .exercise) "an" else "a", target_word }) catch return error.OutOfMemory;
    }
    if (entry != null) {
        report.writer.print(", dropped `intheory {s}`\n", .{name}) catch return error.OutOfMemory;
    } else {
        report.writer.writeAll(", and had no manifest entry\n") catch return error.OutOfMemory;
    }
    report.writer.writeAll("no check run: a per-file check cannot see what narrowing visibility breaks — `check --library` is what rejects an axiom nothing rests on any more\n") catch return error.OutOfMemory;
    return .{ .source = try out.toOwnedSlice(), .text = try report.toOwnedSlice(), .ok = true };
}

// -- move ---------------------------------------------------------------------

/// A `move`'s two outputs. Every other operation rewrites ONE file; this one
/// rewrites two, so it has its own result shape rather than contorting `Result`.
pub const MoveResult = struct {
    /// the source with the declaration (and its manifest entry) removed
    source: ?[]const u8,
    /// the destination with the declaration added
    destination: ?[]const u8,
    text: []const u8,
    ok: bool,
};

fn moveErr(arena: Allocator, comptime fmt: []const u8, args: anytype) Allocator.Error!MoveResult {
    return .{
        .source = null,
        .destination = null,
        .text = try std.fmt.allocPrint(arena, "error: " ++ fmt, args),
        .ok = false,
    };
}

/// `2b4m edit move <from> <name> <to>` — relocate a declaration between files.
///
/// THE WORKFLOW THIS EXISTS FOR: a theorem is worked out in a probe file, then
/// moved into the library file that owns it. By hand that is three scripted steps
/// — extract a range, splice it at a chosen position, rewrite the citations whose
/// RESOLUTION changed — and it was the last common edit with no tool, which is why
/// it kept drawing scripted edits even after the rest of `edit` existed.
///
/// WHAT IT REWRITES, and what it refuses:
///
/// A citation's resolution changes only when it crosses the boundary differently
/// after the move. There are two such cases and the command handles ONE:
///
///  - `[using import(D) f]` where `D` is the DESTINATION becomes `[by cite f]`,
///    because the fact is local on arrival. Mechanical, so it is done.
///  - a citation of something left behind in the SOURCE would become cross-file,
///    needing a new import in the destination. Which alias to introduce is the
///    caller's decision, so a declaration whose proof cites a sibling staying
///    behind is REFUSED rather than guessed at. Likewise a declaration something
///    left behind cites: moving it would orphan that citation.
pub fn move(
    arena: Allocator,
    from_source: []const u8,
    from_path: []const u8,
    name: []const u8,
    to_source: []const u8,
    to_path: []const u8,
) Allocator.Error!MoveResult {
    if (std.mem.eql(u8, from_path, to_path)) {
        return moveErr(arena, "source and destination are the same file ('{s}')\n", .{from_path});
    }

    const from_toks = try tokenize(arena, from_source);
    const from_decls = try declarations(arena, from_source, from_toks);
    const decl = findNamed(from_decls, name) orelse
        return moveErr(arena, "'{s}' is not declared in '{s}'\n", .{ name, from_path });

    // REFUSAL 1: something staying behind cites the mover.
    const span = lineSpan(from_source, decl.start, decl.end);
    var citers: std.ArrayList([]const u8) = .empty;
    for (from_decls) |other| {
        if (other.kind == .intheory) continue;
        if (std.mem.eql(u8, other.name, name)) continue;
        const other_span = lineSpan(from_source, other.start, other.end);
        // does `other`'s text mention the moved name?
        for (from_toks) |tok| {
            if (tok.tag == .comment) continue;
            if (tok.start < other_span.start or tok.end > other_span.end) continue;
            if (tok.tag != .identifier and tok.tag != .kebab_identifier) continue;
            if (!spelled(from_source, tok, name)) continue;
            var already = false;
            for (citers.items) |seen| {
                if (std.mem.eql(u8, seen, other.name)) already = true;
            }
            if (!already) try citers.append(arena, other.name);
            break;
        }
    }
    if (citers.items.len > 0) {
        var report: std.Io.Writer.Allocating = .init(arena);
        report.writer.print("error: '{s}' is cited by {d} declaration(s) staying in '{s}', so moving it would orphan those citations across a file boundary:\n", .{ name, citers.items.len, from_path }) catch return error.OutOfMemory;
        for (citers.items) |c| report.writer.print("  {s}\n", .{c}) catch return error.OutOfMemory;
        report.writer.writeAll("  (move those too, or add the import yourself — which alias to introduce is your call, not this command's)\n") catch return error.OutOfMemory;
        return .{ .source = null, .destination = null, .text = try report.toOwnedSlice(), .ok = false };
    }

    const body = from_source[span.start..span.end];

    // ONE CONDITION, TWO REWRITES. Find the alias the SOURCE uses for the
    // destination — by PATH, since the alias name is the source file's choice —
    // and everything naming the destination through it becomes local on arrival:
    //
    //   `[using import(D) f]`      -> `[by cite f]`        the fact is local now
    //   `[using polynomial(D)]`    -> `[using polynomial]` a file cannot name itself
    //
    // The second is why a moved proof used to arrive broken: a theory selector
    // naming the destination has no referent there (`reference not found: 'real'`),
    // because a file never imports itself and spells its own theory bare.
    const dest_alias = destinationAlias(from_source, from_toks, to_path);
    var rewritten = body;
    var localized: usize = 0;
    var unqualified: usize = 0;
    if (dest_alias) |alias| {
        const pattern = try std.fmt.allocPrint(arena, "[using import({s}) ", .{alias});
        var out: std.Io.Writer.Allocating = .init(arena);
        var rest = body;
        while (std.mem.indexOf(u8, rest, pattern)) |at| {
            out.writer.writeAll(rest[0..at]) catch return error.OutOfMemory;
            out.writer.writeAll("[by cite ") catch return error.OutOfMemory;
            rest = rest[at + pattern.len ..];
            localized += 1;
        }
        out.writer.writeAll(rest) catch return error.OutOfMemory;
        rewritten = try out.toOwnedSlice();

        // THE THEORY SELECTORS, by name — see `theory_selector_words`.
        for (theory_selector_words) |word| {
            const from_pat = try std.fmt.allocPrint(arena, "[using {s}({s})]", .{ word, alias });
            const to_pat = try std.fmt.allocPrint(arena, "[using {s}]", .{word});
            var sel_out: std.Io.Writer.Allocating = .init(arena);
            var sel_rest = rewritten;
            while (std.mem.indexOf(u8, sel_rest, from_pat)) |at| {
                sel_out.writer.writeAll(sel_rest[0..at]) catch return error.OutOfMemory;
                sel_out.writer.writeAll(to_pat) catch return error.OutOfMemory;
                sel_rest = sel_rest[at + from_pat.len ..];
                unqualified += 1;
            }
            sel_out.writer.writeAll(sel_rest) catch return error.OutOfMemory;
            rewritten = try sel_out.toOwnedSlice();
        }
    }

    // THE SOURCE: excise the declaration and its manifest entry.
    var src_out: std.Io.Writer.Allocating = .init(arena);
    const entry = manifestEntry(from_source, from_decls, name);
    const entry_span: ?struct { start: u32, end: u32 } = if (entry) |e| blk: {
        var s = e.start;
        while (s > 0 and from_source[s - 1] != '\n') s -= 1;
        break :blk .{ .start = s, .end = endOfLine(from_source, e.name_end) };
    } else null;
    var cursor: u32 = 0;
    // emit in offset order
    if (entry_span) |es| {
        if (es.start <= span.start) {
            src_out.writer.writeAll(from_source[cursor..es.start]) catch return error.OutOfMemory;
            cursor = es.end;
        }
    }
    src_out.writer.writeAll(from_source[cursor..span.start]) catch return error.OutOfMemory;
    cursor = span.end;
    if (entry_span) |es| {
        if (es.start > span.start) {
            src_out.writer.writeAll(from_source[cursor..es.start]) catch return error.OutOfMemory;
            cursor = es.end;
        }
    }
    src_out.writer.writeAll(from_source[cursor..]) catch return error.OutOfMemory;

    // THE DESTINATION: `newFact` already knows where each kind belongs and writes
    // the manifest entry, so reuse it rather than duplicating that placement logic.
    //
    // It wants the DECLARATION, so the leading comment block is split off and
    // re-attached after placement — the comment belongs to the declaration and must
    // travel with it, but `newFact` reads the first line to learn the kind.
    const split = splitLeadingComment(rewritten);
    const placed = try newFact(arena, to_source, split.declaration, null, null);
    if (!placed.ok) {
        return .{
            .source = null,
            .destination = null,
            .text = try std.fmt.allocPrint(arena, "error: cannot place '{s}' in '{s}': {s}", .{ name, to_path, placed.text }),
            .ok = false,
        };
    }

    var report: std.Io.Writer.Allocating = .init(arena);
    report.writer.print("moved `{s}` from '{s}' to '{s}'\n", .{ name, from_path, to_path }) catch return error.OutOfMemory;
    if (localized > 0) {
        report.writer.print("  {d} citation(s) became local: `import({s}) …` -> `by cite …`\n", .{ localized, dest_alias.? }) catch return error.OutOfMemory;
    }
    if (unqualified > 0) {
        report.writer.print("  {d} theory selector(s) dropped: `({s})` -> bare, the destination's own theory\n", .{ unqualified, dest_alias.? }) catch return error.OutOfMemory;
    }
    report.writer.writeAll(placed.text) catch return error.OutOfMemory;
    // re-attach the comment block ahead of the placed declaration
    var dest = placed.source.?;
    if (split.comment.len > 0) {
        if (std.mem.indexOf(u8, dest, split.declaration)) |at| {
            var with_comment: std.Io.Writer.Allocating = .init(arena);
            with_comment.writer.writeAll(dest[0..at]) catch return error.OutOfMemory;
            with_comment.writer.writeAll(split.comment) catch return error.OutOfMemory;
            with_comment.writer.writeAll(dest[at..]) catch return error.OutOfMemory;
            dest = try with_comment.toOwnedSlice();
        }
    }

    return .{
        .source = try src_out.toOwnedSlice(),
        .destination = dest,
        .text = try report.toOwnedSlice(),
        .ok = true,
    };
}

/// Split a moved body into its leading comment block and the declaration proper.
/// A declaration's strategy comment belongs to it and travels with it, but
/// `newFact` reads the first line to learn the kind, so the two must be handed
/// over separately.
fn splitLeadingComment(body: []const u8) struct { comment: []const u8, declaration: []const u8 } {
    var i: usize = 0;
    while (i < body.len) {
        var line_end = i;
        while (line_end < body.len and body[line_end] != '\n') line_end += 1;
        const trimmed = std.mem.trim(u8, body[i..line_end], " \t\r");
        if (!std.mem.startsWith(u8, trimmed, "//") and trimmed.len != 0) break;
        i = line_end + 1;
        if (i >= body.len) break;
    }
    return .{ .comment = body[0..i], .declaration = body[i..] };
}

/// Normalize the indentation of ONE declaration, leaving every other byte of the
/// file exactly as it was.
///
/// WHY SCOPED RATHER THAN WHOLE-FILE. 2b4m is whitespace-insensitive, so a body
/// piped in flush left parses and checks — it just lands with its formula on the
/// label's column instead of two past it. Running `fmt` fixes that, but running
/// it over the WHOLE file makes the edit touch lines nobody asked about:
/// `std/real/continuity/intermediate-value.b4m` was five lines off `fmt`-clean in
/// three places when this was written, so a one-step insert there would have
/// silently rewritten all of them. The declaration named on the command line is
/// the edit's remit; the rest of the file is not.
///
/// SAFE BECAUSE `fmt` IS TOKEN-BASED and computes indentation from brace depth,
/// not from surrounding context — so formatting a declaration's slice gives
/// byte-identical output to formatting it inside the whole file. Its
/// section-reordering pass only permutes a definition block's obligation
/// sections (`consistency:`/`totality:`/…), which cannot occur inside a proof.
///
/// Returns `source` unchanged when the slice will not format — a brace imbalance
/// is the expected case for a generative edit whose result does not check yet,
/// and refusing to format is strictly better than mangling it.
fn formatSpan(arena: Allocator, source: []const u8, start: u32, end: u32) Allocator.Error![]const u8 {
    const slice = source[start..end];
    const result = try fmt_mod.check(arena, slice);
    if (result.diagnostic != null) return source;

    // `fmt` formats a FILE, so it guarantees a trailing newline. A declaration's
    // span ends at its last token (`qed`), with the newline after it belonging to
    // the file — splicing fmt's copy back in would add a blank line at every
    // edit, which accumulates.
    const formatted = std.mem.trimEnd(u8, result.text, "\n");
    if (std.mem.eql(u8, slice, formatted)) return source;

    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.writeAll(source[0..start]) catch return error.OutOfMemory;
    out.writer.writeAll(formatted) catch return error.OutOfMemory;
    out.writer.writeAll(source[end..]) catch return error.OutOfMemory;
    return out.toOwnedSlice();
}

/// `formatSpan` over the declaration named `name`, found in the edited source.
/// A name that is not there (or a file that no longer lexes) formats nothing.
///
/// SKIPS `intheory`, which `declarations` also reports under the declared name.
/// A theorem in the manifest is named TWICE in the file, the manifest entry comes
/// first, and taking the first match formatted that one-line span instead of the
/// proof — a silent no-op that looked exactly like the formatter not running.
fn formatDeclaration(arena: Allocator, source: []const u8, name: []const u8) Allocator.Error![]const u8 {
    const toks = try tokenize(arena, source);
    const decls = try declarations(arena, source, toks);
    for (decls) |d| {
        if (d.kind == .intheory) continue;
        if (std.mem.eql(u8, d.name, name)) return formatSpan(arena, source, d.start, d.end);
    }
    return source;
}

/// Accelerant words whose parenthesized argument is a THEORY ALIAS, so a `move`
/// must drop it when it names the destination (a file spells its own theory bare).
///
/// The authority is each tactic's `schema_slot: .theory_selector` in
/// `src/Accelerants/`, NOT the parser's `isTheoryRule` — that predicate also
/// covers words sharing the parenthesized SYNTAX whose argument is something
/// else entirely, and rewriting those would be a bug:
///
///   `model(AdditiveGroup)`                 a locally-declared model — unchanged by a move
///   `extensionality_quantified(funcExt)`   `schema_slot: .lemma` — an unfold lemma
///   `assoc(associative)`                   a fact; not a theory rule at all
///
/// Matching by NAME rather than by bracket shape is what makes that safe. The
/// shape does not separate them: `assoc(associative)` ends in `)]` exactly as a
/// theory selector does (87 corpus uses), so a shape-based rewrite would reach
/// it. A fact name and a theory alias cannot actually collide in a checkable
/// file — the engine rejects `assoc(<alias>)` as "names an identifier, not an
/// axiom/theorem" — but the word list is the reason this code never depends on
/// that.
///
/// `definition_consistency` is the fourth, and is here for completeness rather
/// than because proofs use it: it is an autocertificate convenience for a
/// definition block's obligation, so an authored step naming it is already a
/// smell. It costs one array entry to handle, and a `move` that met one would
/// otherwise break the same way.
const theory_selector_words = [_][]const u8{
    "polynomial",
    "polynomial_quantified",
    "arithmetic",
    "definition_consistency",
};

/// The local alias a file uses for `path`, read off its `theory X <<< "…"` lines.
/// Matched on the PATH rather than the name, since the alias is the importing
/// file's own choice — and compared on the BASENAME, because an import path is
/// relative to the importing file while the command's argument is relative to the
/// working directory.
fn destinationAlias(source: []const u8, toks: []const Token, to_path: []const u8) ?[]const u8 {
    const wanted = std.fs.path.basename(to_path);
    var i: usize = 0;
    while (i + 2 < toks.len) : (i += 1) {
        if (toks[i].tag != .keyword_theory) continue;
        const alias_tok = toks[i + 1];
        if (alias_tok.tag != .identifier) continue;
        // the path is the next `string` token
        var j = i + 2;
        while (j < toks.len and toks[j].tag != .string) : (j += 1) {
            if (toks[j].tag == .keyword_theory) break;
        }
        if (j >= toks.len or toks[j].tag != .string) continue;
        const raw = source[toks[j].start..toks[j].end];
        const inner = std.mem.trim(u8, raw, "\"");
        if (std.mem.eql(u8, std.fs.path.basename(inner), wanted)) {
            return source[alias_tok.start..alias_tok.end];
        }
    }
    return null;
}

test "formatDeclaration skips the `intheory` entry sharing the name" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // A theorem in the manifest is named TWICE and the manifest entry comes
    // FIRST, so a first-match lookup formats that one-line span and leaves the
    // proof blatted — indistinguishable from the formatter not running at all.
    const source =
        "intheory b\n\ntheorem b: y = y\nproof\n@conclusion |\ny = y\n[by reflexivity]\nqed\n";
    const out = try formatDeclaration(arena, source, "b");
    try std_testing.expect(std.mem.indexOf(u8, out, "  @conclusion |\n    y = y\n    [by reflexivity]") != null);
    try std_testing.expect(std.mem.indexOf(u8, out, "intheory b\n") != null);
}

test "formatSpan normalizes one declaration and leaves the rest byte-identical" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // the second theorem is blatted (formula on the label's column); the FIRST is
    // deliberately mis-indented too, and must survive untouched
    const source =
        "theorem a: x = x\nproof\n      @conclusion |\n   x = x\n   [by reflexivity]\nqed\n\n" ++
        "theorem b: y = y\nproof\n@conclusion |\ny = y\n[by reflexivity]\nqed\n";
    const out = try formatDeclaration(arena, source, "b");

    // theorem b is now canonical
    try std_testing.expect(std.mem.indexOf(u8, out, "  @conclusion |\n    y = y\n    [by reflexivity]") != null);
    // theorem a is untouched, odd indentation and all
    try std_testing.expect(std.mem.indexOf(u8, out, "      @conclusion |\n   x = x\n   [by reflexivity]") != null);
}

test "rename rewrites the identifier anywhere inside a backticked span" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // A backtick marks a DELIBERATE reference, so every whole-word occurrence of the
    // identifier inside one is renamed — as the head of an application, as an argument,
    // nested, and bare. What stays is an unbackticked mention (it may be the ordinary
    // word) and a word that merely CONTAINS the name.
    const source =
        \\theory real <<< "std/real.b4m"
        \\sort Real = real.Real
        \\const ZERO = real.ZERO
        \\// bare: `widget`
        \\// head: `widget(ZERO)`
        \\// argument: `outer(widget(ZERO))`
        \\// expression: `widget(ZERO) = ZERO`
        \\// prose: widget is a thing
        \\// substring: `widgetry(ZERO)`
        \\oper widget(a: Real) => Real
        \\
    ;
    const r = try rename(arena, source, "widget", "gadget");
    try std_testing.expect(r.ok);
    const got = r.source.?;

    try std_testing.expect(std.mem.indexOf(u8, got, "`gadget`") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`gadget(ZERO)`") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`outer(gadget(ZERO))`") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`gadget(ZERO) = ZERO`") != null);
    // the declaration itself
    try std_testing.expect(std.mem.indexOf(u8, got, "oper gadget(a: Real)") != null);

    // an unbackticked prose mention is left alone AND reported
    try std_testing.expect(std.mem.indexOf(u8, got, "prose: widget is a thing") != null);
    try std_testing.expect(std.mem.indexOf(u8, r.text, "bare prose mention") != null);

    // a longer word merely containing the name is untouched
    try std_testing.expect(std.mem.indexOf(u8, got, "`widgetry(ZERO)`") != null);
}

test "rename of a theory import rewrites its qualifiers" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // A namespace is used through its qualifiers, so renaming the import must carry
    // `qpoly.X` along. A name that merely STARTS with the namespace's spelling
    // (`qpolyish.X`) is a different namespace and stays.
    const source =
        \\theory qpoly <<< "std/rational/polynomial.b4m"
        \\theory qpolyish <<< "std/rational.b4m"
        \\sort QPoly = qpoly.QPoly
        \\// see `qpoly.qaddP`
        \\oper f(p: QPoly) => QPoly
        \\axiom fDef: forall p: QPoly; f(p) = qpoly.qaddP(p, qpolyish.ZERO)
        \\
    ;
    const r = try rename(arena, source, "qpoly", "rat_poly");
    try std_testing.expect(r.ok);
    const got = r.source.?;
    try std_testing.expect(std.mem.indexOf(u8, got, "theory rat_poly <<<") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "sort QPoly = rat_poly.QPoly") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "f(p) = rat_poly.qaddP(p, qpolyish.ZERO)") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`rat_poly.qaddP`") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "qpoly.") == null);
}

test "a qualified rename rewrites exactly that qualified name" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const source =
        \\theory poly <<< "std/rational/polynomial.b4m"
        \\// a `poly.QPoly` is a polynomial
        \\oper f(p: poly.QPoly) => poly.QPolyish
        \\
    ;
    const r = try rename(arena, source, "poly.QPoly", "poly.RatPoly");
    try std_testing.expect(r.ok);
    const got = r.source.?;
    try std_testing.expect(std.mem.indexOf(u8, got, "oper f(p: poly.RatPoly) => poly.QPolyish") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`poly.RatPoly`") != null);

    // `import(ns) X` spells the imported fact bare; it is renamed with `ns.X`, and a
    // bare `X` cited through ANOTHER import is not.
    const cites =
        \\theory poly <<< "a.b4m"
        \\theory other <<< "b.b4m"
        \\// [using import(poly) qEvalZero] [using import(other) qEvalZero]
        \\theorem t: P proof @conclusion | P [using import(poly) qEvalZero] qed
        \\theorem u: P proof @conclusion | P [using import(other) qEvalZero] qed
        \\
    ;
    const c = try rename(arena, cites, "poly.qEvalZero", "poly.ratEvalZero");
    try std_testing.expect(c.ok);
    try std_testing.expect(std.mem.indexOf(u8, c.source.?, "[using import(poly) ratEvalZero] qed") != null);
    try std_testing.expect(std.mem.indexOf(u8, c.source.?, "[using import(other) qEvalZero] qed") != null);

    // the namespace must be an import of this file, and must not change
    try std_testing.expect(!(try rename(arena, source, "other.QPoly", "other.RatPoly")).ok);
    try std_testing.expect(!(try rename(arena, source, "poly.QPoly", "other.RatPoly")).ok);
    try std_testing.expect(!(try rename(arena, source, "QPoly", "poly.RatPoly")).ok);
}

test "rename treats a termination predicate as the file's own declaration" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const source =
        \\oper qpower(a: Rat, n: Nat) => Rat:
        \\  qpower(a, n) = ONE when n = ZERO;
        \\  qpower(a, n) = mul(a, qpower(a, prev(n))) when n != ZERO
        \\  termination(peano): _, {qpowerIsGrounded, qpowerGrounded}
        \\theorem t: qpowerGrounded(ZERO) proof @conclusion | qpowerGrounded(ZERO) [by definition qpowerGrounded] qed
        \\
    ;
    const r = try rename(arena, source, "qpowerGrounded", "ratPowerGrounded");
    try std_testing.expect(r.ok);
    try std_testing.expect(std.mem.indexOf(u8, r.source.?, "{qpowerIsGrounded, ratPowerGrounded}") != null);
    try std_testing.expect(std.mem.indexOf(u8, r.source.?, "qpowerGrounded") == null);
}

test "rename-binder renames one declaration's variable, its stock labels, and its comment" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // `z` is bound in BOTH theorems; only the named one moves. Its strategy comment's
    // backticked mention moves with it, `@generalize-z`/`@discharge-z` follow the
    // variable, and `@z-is-a-point` is reported rather than rewritten.
    const source =
        \\sort Point
        \\pred near(a: Point, b: Point)
        \\axiom nearRefl: forall p: Point; near(p, p)
        \\intheory first
        \\intheory second
        \\// Strategy: specialize at `z`.
        \\theorem first: forall z: Point; near(z, z)
        \\proof
        \\  @generalize-z |
        \\    fix z: Point {
        \\      @z-is-a-point |
        \\        near(z, z)
        \\        [by apply_at(z) refl]
        \\      @refl |
        \\        forall p: Point; near(p, p)
        \\        [by cite nearRefl]
        \\    }
        \\  @conclusion |
        \\    forall z: Point; near(z, z)
        \\    [by generalize generalize-z]
        \\qed
        \\theorem second: forall z: Point; near(z, z)
        \\proof
        \\  @conclusion |
        \\    forall z: Point; near(z, z)
        \\    [by cite nearRefl]
        \\qed
        \\
    ;
    const r = try renameBinder(arena, source, "first", "z", "x");
    try std_testing.expect(r.ok);
    const got = r.source.?;

    try std_testing.expect(std.mem.indexOf(u8, got, "// Strategy: specialize at `x`.") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "theorem first: forall x: Point; near(x, x)") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "@generalize-x |") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "[by generalize generalize-x]") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "fix x: Point {") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "[by apply_at(x) refl]") != null);
    // the other theorem keeps its own `z`
    try std_testing.expect(std.mem.indexOf(u8, got, "theorem second: forall z: Point; near(z, z)") != null);
    // a label using the letter as a word is reported, not rewritten
    try std_testing.expect(std.mem.indexOf(u8, got, "@z-is-a-point |") != null);
    try std_testing.expect(std.mem.indexOf(u8, r.text, "NOT rewritten") != null);
}

test "rename-binder refuses what would merge or misread names" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const source =
        \\sort Point
        \\pred near(a: Point, b: Point)
        \\intheory t
        \\theorem t: forall a, b: Point; near(a, b) -> near(a, b)
        \\proof
        \\  @b |
        \\    near(a, b) -> near(a, b)
        \\    [using tautology]
        \\  @conclusion |
        \\    forall a, b: Point; near(a, b) -> near(a, b)
        \\    [by generalize b]
        \\qed
        \\
    ;
    // `new` already bound in the declaration: two variables would become one
    try std_testing.expect(!(try renameBinder(arena, source, "t", "a", "b")).ok);
    // a step label shares the variable's spelling
    try std_testing.expect(!(try renameBinder(arena, source, "t", "b", "c")).ok);
    // `old` is a symbol of the file, which `rename` owns
    try std_testing.expect(!(try renameBinder(arena, source, "t", "near", "close")).ok);
    // `new` is a symbol of the file
    try std_testing.expect(!(try renameBinder(arena, source, "t", "a", "near")).ok);
    // absent variable, unknown declaration, and a non-variable spelling
    try std_testing.expect(!(try renameBinder(arena, source, "t", "q", "r")).ok);
    try std_testing.expect(!(try renameBinder(arena, source, "missing", "a", "x")).ok);
    try std_testing.expect(!(try renameBinder(arena, source, "t", "a", "x.y")).ok);
}

test "rename reports a mention it left, even in a comment it rewrote" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // Two ways a mention survives a comment that WAS rewritten: a bare prose mention beside
    // a backticked one, and an UNTERMINATED backtick (inside no span, so never rewritten).
    // Reporting must test what survives, not whether a rewrite happened — otherwise either
    // is skipped silently and the rename looks complete.
    const source =
        \\theory real <<< "std/real.b4m"
        \\sort Real = real.Real
        \\// mixed: `widget(ZERO)` and bare widget here
        \\// unterminated: `widget trails off
        \\oper widget(a: Real) => Real
        \\
    ;
    const r = try rename(arena, source, "widget", "gadget");
    try std_testing.expect(r.ok);
    const got = r.source.?;

    // the backticked span moved; both stale mentions stayed
    try std_testing.expect(std.mem.indexOf(u8, got, "`gadget(ZERO)`") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "bare widget here") != null);
    try std_testing.expect(std.mem.indexOf(u8, got, "`widget trails off") != null);

    // and BOTH lines are reported
    try std_testing.expect(std.mem.indexOf(u8, r.text, "2 bare prose mention") != null);
}

test "prune takes a declaration's own comment and leaves the next declaration's" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // A vocabulary declaration has no `qed` or brace to end it, so its span runs to the next
    // declaration keyword. The comment lines in between belong to what FOLLOWS, and pruning
    // the dead alias must leave them — and must not leave a doubled blank line behind.
    const source =
        \\theory peano <<< "std/peano.b4m"
        \\sort Nat = peano.Nat
        \\
        \\// The dead alias's own comment.
        \\define dead(x) = x
        \\
        \\// The live alias's comment, which must survive.
        \\define live(n) = peano.succ(n)
        \\axiom liveIsCited: forall n: Nat; live(n) = live(n)
        \\
    ;
    const r = try prune(arena, source);
    try std_testing.expect(r.ok);
    try std_testing.expectEqualStrings(
        \\theory peano <<< "std/peano.b4m"
        \\sort Nat = peano.Nat
        \\
        \\// The live alias's comment, which must survive.
        \\define live(n) = peano.succ(n)
        \\axiom liveIsCited: forall n: Nat; live(n) = live(n)
        \\
    , r.source.?);
}

test "delete-lemma leaves one blank line between its neighbours, not two" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const source =
        \\sort Nat
        \\const Z: Nat
        \\
        \\// The first.
        \\lemma first: Z = Z
        \\proof
        \\  @conclusion |
        \\    Z = Z
        \\    [by reflexivity]
        \\qed
        \\
        \\// The dead one.
        \\lemma dead: Z = Z
        \\proof
        \\  @conclusion |
        \\    Z = Z
        \\    [by reflexivity]
        \\qed
        \\
        \\// The last.
        \\lemma last: Z = Z
        \\proof
        \\  @conclusion |
        \\    Z = Z
        \\    [by reflexivity]
        \\qed
        \\
    ;
    const r = try deleteLemma(arena, source, "dead");
    try std_testing.expect(r.ok);
    try std_testing.expectEqualStrings(
        \\sort Nat
        \\const Z: Nat
        \\
        \\// The first.
        \\lemma first: Z = Z
        \\proof
        \\  @conclusion |
        \\    Z = Z
        \\    [by reflexivity]
        \\qed
        \\
        \\// The last.
        \\lemma last: Z = Z
        \\proof
        \\  @conclusion |
        \\    Z = Z
        \\    [by reflexivity]
        \\qed
        \\
    , r.source.?);
}

test "the step operations address an exercise as well as a theorem" {
    const std_testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(std_testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // An examples file holds `exercise` declarations, which carry proofs exactly as a theorem
    // does, so delete-step and insert-step must find their steps the same way.
    const source =
        \\theory peano <<< "std/peano.b4m"
        \\sort Nat = peano.Nat
        \\
        \\exercise reflexive: forall n: Nat; n = n
        \\proof
        \\  @unused |
        \\    forall n: Nat; n = n
        \\    [by cite peano.reflexive]
        \\  @conclusion |
        \\    forall n: Nat; n = n
        \\    [by cite peano.reflexive]
        \\qed
        \\
    ;
    const deleted = try deleteStep(arena, source, "reflexive", "unused");
    try std_testing.expect(deleted.ok);
    try std_testing.expect(std.mem.indexOf(u8, deleted.source.?, "@unused") == null);

    const inserted = try insertStep(arena, deleted.source.?, "reflexive", "conclusion",
        \\@again |
        \\forall n: Nat; n = n
        \\[by cite peano.reflexive]
    );
    try std_testing.expect(inserted.ok);
    try std_testing.expect(std.mem.indexOf(u8, inserted.source.?, "@again") != null);
}
