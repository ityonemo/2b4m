//! `2b4m query fact <file> <name>` — the full source of one fact: a theorem, lemma,
//! exercise, axiom or hole.
//!
//! Prints the declaration verbatim: its leading doc-comment (the contiguous
//! `//` block directly above it, blank-line-terminated), the statement, and for a
//! proof the whole `proof … qed` body, exactly as written. An axiom or hole has no
//! body, so its statement prints under a marker saying it is assumed.
//!
//! An ALIAS (`fact addZeroRight = peano.addZeroRight`) is a pointer, not a
//! declaration, so it is RESOLVED: follow the qualified target across the import
//! graph until the real declaration is found, and print THAT. A `forward` name resolves to its later
//! definition in the same file.
//!
//! Reads the engine's parse of each file (`query.File`), never elaborates; the printed span is
//! cut from the source. Cross-file hops go through the caller's `query.Fetch`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const query = @import("../query.zig");
const lexer = @import("../lexer.zig");
const Token = lexer.Token;

pub const Result = struct {
    text: []const u8,
    ok: bool,
};

/// Resolve and render `name` from `file`. Follows aliases across files via
/// `fetch`. `std_root` is where `std/…` imports resolve (as in the loader).
pub fn fact(
    arena: Allocator,
    file: query.File,
    name: []const u8,
    fetch: query.Fetch,
    std_root: []const u8,
    sig_only: bool,
) Allocator.Error!Result {
    var q: Query = .{ .arena = arena, .fetch = fetch, .std_root = std_root, .sig_only = sig_only };
    return q.resolve(file, name, 0);
}

const Query = struct {
    arena: Allocator,
    fetch: query.Fetch,
    std_root: []const u8,
    /// `--sig`: emit just the statement (kind + name + formula), wrap-collapsed
    /// to one line, no doc-comment, no proof body.
    sig_only: bool = false,

    const max_hops = 32; // alias-chain depth guard (cycles / runaway)

    fn err(self: *Query, comptime fmt: []const u8, args: anytype) Allocator.Error!Result {
        return .{ .text = try std.fmt.allocPrint(self.arena, fmt ++ "\n", args), .ok = false };
    }

    fn resolve(self: *Query, parsed: query.File, name: []const u8, hop: u32) Allocator.Error!Result {
        if (hop > max_hops) return self.err("error: alias chain too deep resolving '{s}'", .{name});
        if (!parsed.clean()) return .{ .text = try parsed.renderDiagnostics(self.arena), .ok = false };
        const source = parsed.source;
        const file = try parsed.authored(self.arena);

        // find the named declaration. A `theorem`/`lemma`/`exercise` (or a proof-carrying
        // schema) WITH a proof is the real thing: print it. An `axiom` or a `hole` has no proof:
        // print its statement under a marker saying which. An alias points elsewhere: follow it.
        for (file.decls) |decl| switch (decl) {
            // a `fact X = ns.y` RE-EXPORT follows to its target, whatever kind that is.
            .fact => |a| if (nameEql(source, a.name, name)) return self.follow(parsed, tokenText(source, a.target), hop),
            // a theorem (incl. proof-carrying schema = theorem with params) prints its proof;
            // a theorem alias follows to its target.
            .theorem => |t| switch (t) {
                .local => |l| if (nameEql(source, l.fact.name, name)) return self.printProof(source, l.fact, l.qed),
                .alias => |a| if (nameEql(source, a.name, name)) return self.follow(parsed, tokenText(source, a.target), hop),
            },
            // an axiom (incl. axiom-schema = axiom with params) is an assumption family; an
            // axiom alias follows to its target.
            .axiom => |ax| switch (ax) {
                .local => |f| if (nameEql(source, f.name, name)) return self.printAssumption(source, f, "// axiomatic — postulated, no proof\n"),
                .alias => |a| if (nameEql(source, a.name, name)) return self.follow(parsed, tokenText(source, a.target), hop),
            },
            // a hole is assumed too, pending a proof (or, cited, on a named source's authority).
            .hole => |ho| switch (ho) {
                .local => |f| if (nameEql(source, f.name, name)) return self.printAssumption(source, f, if (f.cites != null) "// cited hole — assumed on the cited source's authority, no proof\n" else "// hole — assumed, not yet proved\n"),
                .alias => |a| if (nameEql(source, a.name, name)) return self.follow(parsed, tokenText(source, a.target), hop),
            },
            else => {},
        };
        return self.err("error: no fact '{s}' in this file", .{name});
    }

    /// Follow an alias target: bare `name` => later definition in THIS file;
    /// qualified `ns.name` => resolve `ns` to its import path and recurse there.
    fn follow(self: *Query, parsed: query.File, target: []const u8, hop: u32) Allocator.Error!Result {
        if (std.mem.lastIndexOfScalar(u8, target, '.')) |dot| {
            const ns = target[0..dot];
            const local = target[dot + 1 ..];
            const import_path = try parsed.importPath(self.arena, ns, self.std_root) orelse
                return self.err("error: alias target namespace '{s}' is not imported", .{ns});
            const next = self.fetch.get(import_path) catch
                return self.err("error: cannot open '{s}': file not found", .{import_path});
            return self.resolve(next, local, hop + 1);
        }
        // bare target: a forward/local name — resolve within this same file.
        return self.resolve(parsed, target, hop + 1);
    }

    /// Emit a proof's verbatim source: its leading `//` comment block through `qed`. Under
    /// `--sig`, just the statement (keyword through the formula), wrap-collapsed to one line.
    fn printProof(self: *Query, source: []const u8, stated: ast.Fact, qed: ?Token) Allocator.Error!Result {
        const kw = keywordStart(source, stated.name.start);
        if (self.sig_only) return self.emitLine(try collapse(self.arena, source[kw..statementEnd(self.arena, source, stated)]));
        const end = if (qed) |q| q.end else statementEnd(self.arena, source, stated);
        var out: std.Io.Writer.Allocating = .init(self.arena);
        out.writer.writeAll(source[docStart(source, kw)..end]) catch return error.OutOfMemory;
        out.writer.writeByte('\n') catch return error.OutOfMemory;
        return .{ .text = try out.toOwnedSlice(), .ok = true };
    }

    /// An axiom or hole has no proof to inspect: print its verbatim statement (leading
    /// comment through the statement) under `marker`, so the caller knows this is assumed,
    /// not derived. Under `--sig`, just the statement, one line, no marker.
    fn printAssumption(self: *Query, source: []const u8, stated: ast.Fact, marker: []const u8) Allocator.Error!Result {
        const kw = keywordStart(source, stated.name.start);
        const end = statementEnd(self.arena, source, stated);
        if (self.sig_only) return self.emitLine(try collapse(self.arena, source[kw..end]));
        var out: std.Io.Writer.Allocating = .init(self.arena);
        out.writer.writeAll(marker) catch return error.OutOfMemory;
        out.writer.writeAll(source[docStart(source, kw)..end]) catch return error.OutOfMemory;
        out.writer.writeByte('\n') catch return error.OutOfMemory;
        return .{ .text = try out.toOwnedSlice(), .ok = true };
    }

    fn emitLine(self: *Query, line: []const u8) Allocator.Error!Result {
        var out: std.Io.Writer.Allocating = .init(self.arena);
        out.writer.print("{s}\n", .{line}) catch return error.OutOfMemory;
        return .{ .text = try out.toOwnedSlice(), .ok = true };
    }
};

/// Where a declaration's keyword starts: back from its name over the whitespace and the
/// keyword itself (`theorem`, `axiom`, `hole`, …).
fn keywordStart(source: []const u8, name_start: u32) u32 {
    var i = name_start;
    while (i > 0 and (source[i - 1] == ' ' or source[i - 1] == '\t')) i -= 1;
    while (i > 0 and std.ascii.isAlphabetic(source[i - 1])) i -= 1;
    return i;
}

/// Where the statement ends: the formula's span, rebalanced from the name so a schema's
/// parameter list and a hole's `cites "…"` ride along.
fn statementEnd(arena: Allocator, source: []const u8, stated: ast.Fact) u32 {
    const formula = query.span.formulaSpan(arena, source, stated.formula);
    return query.span.balance(source, stated.name.start, formula.hi).hi;
}

/// Extend `start` (a keyword at the start of its line) back over the `//` comment lines
/// directly above it, stopping at a blank line or anything else.
fn docStart(source: []const u8, start: u32) u32 {
    var top = start;
    while (top > 0) {
        // the line above `top`: [above, top - 1)
        const line_end = top - 1;
        var above = line_end;
        while (above > 0 and source[above - 1] != '\n') above -= 1;
        const text = std.mem.trimStart(u8, source[above..line_end], " \t");
        if (!std.mem.startsWith(u8, text, "//")) break;
        top = above;
    }
    // land on the first comment's own column, not its line's indentation
    while (top < start and (source[top] == ' ' or source[top] == '\t')) top += 1;
    return top;
}

/// Collapse internal whitespace/newline runs to single spaces; trim ends.
fn collapse(arena: Allocator, s: []const u8) Allocator.Error![]const u8 {
    return query.span.collapse(arena, s);
}

fn tokenText(source: []const u8, t: Token) []const u8 {
    return source[t.start..t.end];
}

fn nameEql(source: []const u8, t: Token, name: []const u8) bool {
    return std.mem.eql(u8, source[t.start..t.end], name);
}
