//! `2b4m query <op>` — read-only proof-corpus navigation. Each op is its own module under
//! `query/`; this file is the namespace that groups them (a data-less Zig struct is a module).
//!
//! All but one never elaborate and never check. The exception is `instance`, which decodes a
//! `Schema{<hash>}` and therefore MUST run the prover: a hash exists only as a product of
//! elaboration, so there is nothing to read without one.

pub const outline = @import("query/outline.zig");
pub const claims = @import("query/claims.zig");
pub const theorem = @import("query/theorem.zig");
pub const whereis = @import("query/whereis.zig");
pub const search = @import("query/search.zig");
pub const uses = @import("query/uses.zig");
pub const cites = @import("query/cites.zig");
pub const instance = @import("query/instance.zig");

pub const span = @import("query/span.zig");

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("ast.zig");
const diagnostics = @import("diagnostics.zig");
const Token = @import("lexer.zig").Token;

/// One file a query reads: its source and the engine's AST of it (`Corpus`, the parse-only
/// engine run). Every query reads files this way, so none of them lexes or parses on its own.
pub const File = struct {
    path: []const u8,
    source: []const u8,
    decls: []const ast.Decl,
    /// What the parse diagnosed in this file (a parse error, a duplicate declaration, an
    /// unreadable import), each `file` field 0 and its offset into `source`.
    diagnostics: []const diagnostics.Diagnostic = &.{},
    /// Name-token offsets of the declarations a DEFINITION BLOCK's symbol carries: the
    /// parser stages each clause (an axiom) and each synthesized obligation (a theorem) on the
    /// symbol's own token. Sorted. Author-written declarations never sit there.
    staged: []const u32 = &.{},
    /// Name-token offsets of the predicates a `termination:` entry makes the parser GENERATE
    /// (`fibGrounded` for `fib`), declared on the token the author wrote in the entry. Sorted.
    generated: []const u32 = &.{},

    pub fn clean(self: File) bool {
        return self.diagnostics.len == 0;
    }

    /// The diagnostics in `check`'s `path:line:col: error:` form.
    pub fn renderDiagnostics(self: File, arena: Allocator) Allocator.Error![]const u8 {
        var sink: diagnostics.Sink = .init(arena);
        try sink.list.appendSlice(arena, self.diagnostics);
        var out: std.Io.Writer.Allocating = .init(arena);
        const files = [_]diagnostics.FileSrc{.{ .path = self.path, .source = self.source }};
        sink.render(&out.writer, &files) catch return error.OutOfMemory;
        return out.toOwnedSlice();
    }

    /// The declarations an author WROTE: `decls` without the clauses and obligations a
    /// definition block staged, which a query listing proofs or facts must not show.
    pub fn authored(self: File, arena: Allocator) Allocator.Error!ast.File {
        if (self.staged.len == 0 and self.generated.len == 0) return .{ .decls = self.decls };
        var out: std.ArrayList(ast.Decl) = .empty;
        for (self.decls) |decl| {
            const name: ?Token = switch (decl) {
                .theorem => |t| if (t == .local) t.local.fact.name else null,
                .axiom => |a| if (a == .local) a.local.name else null,
                .pred => |p| if (p == .local) p.local.name else null,
                else => null,
            };
            if (name) |n| if (self.isStaged(n) or self.isGenerated(n)) continue;
            try out.append(arena, decl);
        }
        return .{ .decls = out.items };
    }

    /// Is the declaration named by `name` one a definition block staged (a clause or a
    /// synthesized obligation) rather than one an author wrote?
    pub fn isStaged(self: File, name: Token) bool {
        return contains(self.staged, name.start);
    }

    /// Is the declaration named by `name` a termination predicate the parser generated (the
    /// `pred` or its clause)?
    pub fn isGenerated(self: File, name: Token) bool {
        return contains(self.generated, name.start);
    }

    /// The file `theory ns <<< "…"` names, resolved as the engine resolves it: a `std/…` path
    /// at `std_root`, anything else beside this file. Null when nothing is imported as `ns`.
    pub fn importPath(self: File, arena: Allocator, ns: []const u8, std_root: []const u8) Allocator.Error!?[]const u8 {
        for (self.decls) |decl| {
            if (decl != .import) continue;
            const im = decl.import;
            if (!std.mem.eql(u8, self.source[im.ns.start..im.ns.end], ns)) continue;
            const quoted = self.source[im.path.start..im.path.end];
            const raw = if (quoted.len >= 2 and quoted[0] == '"') quoted[1 .. quoted.len - 1] else quoted;
            if (std.mem.startsWith(u8, raw, "std/"))
                return try std.fs.path.resolve(arena, &.{ std_root, raw["std/".len..] });
            return try std.fs.path.resolve(arena, &.{ std.fs.path.dirname(self.path) orelse ".", raw });
        }
        return null;
    }
};

fn contains(sorted: []const u32, x: u32) bool {
    return std.sort.binarySearch(u32, sorted, x, struct {
        fn order(want: u32, have: u32) std.math.Order {
            return std.math.order(want, have);
        }
    }.order) != null;
}

/// Hands a query the parsed file at a path, parsing it on first request — how the queries
/// that follow an alias across files reach the next file. The CLI's is `Corpus.fetch`.
pub const Fetch = struct {
    ctx: *anyopaque,
    get_fn: *const fn (ctx: *anyopaque, path: []const u8) anyerror!File,

    pub fn get(self: Fetch, path: []const u8) anyerror!File {
        return self.get_fn(self.ctx, path);
    }
};
