//! `2b4m query search <path> <query>` — fuzzy/token search over theorem and
//! axiom names + statements. `<path>` is a directory (search every `.b4m`
//! under it — corpus discovery) or a file (search it + everything it
//! transitively imports — scope-aware, citable-from-here). Ranks by name
//! substring/token hits, then statement token overlap. One line per hit,
//! best first.
//!
//! Self-contained and deterministic — no ML/embeddings. This module is PURE: the caller
//! (main.zig) reads the corpus through the engine's parse (`Corpus`) and passes the parsed files here.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const span = @import("span.zig");
const Token = @import("../lexer.zig").Token;

pub const File = @import("../query.zig").File;
pub const Result = struct { text: []const u8, ok: bool };

const Hit = struct {
    score: i32,
    path: []const u8,
    line: usize,
    kind: []const u8,
    sig: []const u8, // one-line "kind name: formula"
};

/// Search `files` for `query`. Returns the ranked hit list as text. A file the parse
/// diagnosed is skipped: an unparseable file must not sink a corpus-wide search.
pub fn search(arena: Allocator, files: []const File, query: []const u8) Allocator.Error!Result {
    const terms = try tokenize(arena, query);

    var hits: std.ArrayList(Hit) = .empty;
    for (files) |f| {
        if (!f.clean()) continue;
        var clauses: Clauses = try .init(arena, f.decls);
        for (f.decls) |decl| {
            const cand = try candidate(arena, f.source, &clauses, decl) orelse continue;
            const sc = score(terms, cand.name, cand.sig);
            if (sc <= 0) continue;
            const loc = std.zig.findLineColumn(f.source, cand.name_off);
            try hits.append(arena, .{
                .score = sc,
                .path = f.path,
                .line = loc.line + 1,
                .kind = cand.kind,
                .sig = cand.sig,
            });
        }
    }

    std.mem.sort(Hit, hits.items, {}, lessThan);

    var out: std.Io.Writer.Allocating = .init(arena);
    if (hits.items.len == 0) {
        out.writer.print("no fact matching '{s}'\n", .{query}) catch return error.OutOfMemory;
        return .{ .text = try out.toOwnedSlice(), .ok = false };
    }
    for (hits.items) |h| {
        out.writer.print("{s}:{d}:  {s}\n", .{ h.path, h.line, h.sig }) catch return error.OutOfMemory;
    }
    return .{ .text = try out.toOwnedSlice(), .ok = true };
}

fn lessThan(_: void, a: Hit, b: Hit) bool {
    if (a.score != b.score) return a.score > b.score; // higher score first
    // stable tiebreak: path then line
    const c = std.mem.order(u8, a.path, b.path);
    if (c != .eq) return c == .lt;
    return a.line < b.line;
}

const Candidate = struct { name: []const u8, name_off: u32, kind: []const u8, sig: []const u8 };

/// A searchable declaration (theorem, lemma, exercise, axiom or hole, incl. schemas, and a
/// definition clause) → its name +
/// one-line signature. Others (oper/pred/import/alias/…) are skipped.
fn candidate(arena: Allocator, source: []const u8, clauses: *Clauses, decl: ast.Decl) Allocator.Error!?Candidate {
    const fact: ast.Fact, const kind: []const u8 = switch (decl) {
        // a theorem (incl. proof-carrying schema = theorem with params); alias skipped.
        .theorem => |t| switch (t) {
            // a definition block's SYNTHESIZED obligation, staged on the symbol's own token
            .local => |l| if (clauses.symbols.contains(l.fact.name.start)) return null else .{ l.fact, @tagName(l.fact.visibility) },
            .alias => return null,
        },
        // an axiom (incl. axiom-schema = axiom with params); alias skipped.
        .axiom => |a| switch (a) {
            .local => |f| if (try clauses.label(arena, source, f)) |label| return .{
                .name = tok(source, f.name),
                .name_off = f.name.start,
                .kind = "definition",
                .sig = try std.mem.concat(arena, u8, &.{ label, ": ", try span.formulaText(arena, source, clauseBody(f.formula)) }),
            } else .{ f, "axiom" },
            .alias => return null,
        },
        // a hole (cited or bare) is assumed like an axiom, pending a proof.
        .hole => |h| switch (h) {
            .local => |f| .{ f, "hole" },
            .alias => return null,
        },
        else => return null,
    };
    return .{
        .name = tok(source, fact.name),
        .name_off = fact.name.start,
        .kind = kind,
        .sig = try stmtSig(arena, source, kind, fact),
    };
}

/// The one-line statement `<kind> <name>: <formula>`, read off the AST: the source from the
/// name through the end of the formula's span (a schema's parameter list rides between them),
/// whitespace-collapsed. The keyword is the declaration's kind, which is how it is spelled.
fn stmtSig(arena: Allocator, source: []const u8, kind: []const u8, fact: ast.Fact) Allocator.Error![]const u8 {
    const s = span.formulaSpan(arena, source, fact.formula);
    const body = try span.collapse(arena, source[fact.name.start..s.hi]);
    return std.mem.concat(arena, u8, &.{ kind, " ", body });
}

/// A staged clause's statement under its quantifiers: the binders are the operation's own
/// parameter tokens, so the quantifier's span would reach back into the signature.
fn clauseBody(e: *const ast.Expr) *const ast.Expr {
    var cur = e;
    while (cur.* == .quant) cur = cur.quant.body;
    return cur;
}

/// A definition block's CLAUSES, which the parser stages as axioms named by the symbol's own
/// token. Listed the way they are cited: `definition(N) f` for an operation's arm N,
/// `definition p` for a predicate's single clause.
const Clauses = struct {
    /// symbol token offset -> is it a predicate
    symbols: std.AutoHashMapUnmanaged(u32, bool) = .empty,
    /// symbol token offset -> clauses seen so far
    seen: std.AutoHashMapUnmanaged(u32, u32) = .empty,

    fn init(arena: Allocator, decls: []const ast.Decl) Allocator.Error!Clauses {
        var c: Clauses = .{};
        for (decls) |decl| switch (decl) {
            .oper => |o| if (o == .local) try c.symbols.put(arena, o.local.name.start, false),
            .pred => |p| if (p == .local) try c.symbols.put(arena, p.local.name.start, true),
            else => {},
        };
        return c;
    }

    /// The citation label of `f` if it is a staged clause, else null.
    fn label(self: *Clauses, arena: Allocator, source: []const u8, f: ast.Fact) Allocator.Error!?[]const u8 {
        const is_pred = self.symbols.get(f.name.start) orelse return null;
        const name = tok(source, f.name);
        if (is_pred) return try std.mem.concat(arena, u8, &.{ "definition ", name });
        const gop = try self.seen.getOrPut(arena, f.name.start);
        if (!gop.found_existing) gop.value_ptr.* = 0;
        defer gop.value_ptr.* += 1;
        return try std.fmt.allocPrint(arena, "definition({d}) {s}", .{ gop.value_ptr.*, name });
    }
};

fn tok(source: []const u8, t: Token) []const u8 {
    return source[t.start..t.end];
}

// -- scoring ---------------------------------------------------------------

/// Higher is better. Name matches weigh most; statement token overlap adds a
/// smaller amount. Substring beats token; exact-name beats substring.
fn score(terms: []const []const u8, name: []const u8, sig: []const u8) i32 {
    if (terms.len == 0) return 0;
    var s: i32 = 0;
    for (terms) |term| {
        var hit = false;
        // exact name (case-insensitive)
        if (eqIgnoreCase(name, term)) {
            s += 100;
            hit = true;
        } else if (containsIgnoreCase(name, term)) {
            // substring of the name (e.g. "cancel" in "mulCancelLeft")
            s += 40;
            hit = true;
        }
        // token overlap with the statement (name is included in sig)
        if (containsIgnoreCase(sig, term)) {
            s += 8;
            hit = true;
        }
        if (!hit) return 0; // every query term must match somewhere (AND)
    }
    return s;
}

// -- text helpers ----------------------------------------------------------

/// Split on whitespace and camelCase/underscore boundaries → lowercase tokens.
fn tokenize(arena: Allocator, s: []const u8) Allocator.Error![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    var it = std.mem.tokenizeAny(u8, s, " \t\n\r");
    while (it.next()) |w| {
        try out.append(arena, w);
    }
    return out.items;
}

fn lower(c: u8) u8 {
    return if (c >= 'A' and c <= 'Z') c + 32 else c;
}

fn eqIgnoreCase(a: []const u8, b: []const u8) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (lower(x) != lower(y)) return false;
    return true;
}

fn containsIgnoreCase(haystack: []const u8, needle: []const u8) bool {
    if (needle.len == 0) return true;
    if (needle.len > haystack.len) return false;
    var i: usize = 0;
    while (i + needle.len <= haystack.len) : (i += 1) {
        var ok = true;
        for (needle, 0..) |n, k| {
            if (lower(haystack[i + k]) != lower(n)) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}
