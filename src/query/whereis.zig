//! `2b4m query whereis <file> <identifier>` — trace an identifier to its origin.
//!
//! Given a file and a name, follow every alias/import hop from where the name is
//! referenced to its ORIGINAL definition, printing the chain: each hop's
//! `file:line` and source line, with the final definition marked `[origin]`.
//!
//! This is the file-chase made a query: grep finds one hop (`X = ns.X`); this
//! walks the whole alias graph across files so you don't re-grep per hop. Works
//! for any named declaration (theorem/axiom/oper/pred/sort/const/define/schema)
//! and for import namespaces (whose origin is the imported file itself).
//!
//! Reads the engine's parse of each file (`query.File`); cross-file hops go through the
//! caller's `query.Fetch`, and an import resolves as the engine resolves it.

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

pub fn whereis(
    arena: Allocator,
    file: query.File,
    name: []const u8,
    fetch: query.Fetch,
    std_root: []const u8,
) Allocator.Error!Result {
    var q: Query = .{ .arena = arena, .fetch = fetch, .std_root = std_root };
    var out: std.Io.Writer.Allocating = .init(arena);
    q.out = &out.writer;
    q.out.print("{s}\n", .{name}) catch return error.OutOfMemory;
    const ok = q.trace(file, name, 0) catch return error.OutOfMemory;
    return .{ .text = try out.toOwnedSlice(), .ok = ok };
}

const Query = struct {
    arena: Allocator,
    fetch: query.Fetch,
    std_root: []const u8,
    out: *std.Io.Writer = undefined,

    const max_hops = 32;

    fn err(self: *Query, comptime fmt: []const u8, args: anytype) Allocator.Error!bool {
        self.out.print("  error: " ++ fmt ++ "\n", args) catch return error.OutOfMemory;
        return false;
    }

    /// Emit one chain hop: `  <path>:<line>:  <source line>` (+ ` [origin]`).
    fn hop(self: *Query, path: []const u8, source: []const u8, tok: Token, origin: bool) Allocator.Error!void {
        const loc = std.zig.findLineColumn(source, tok.start);
        const line_text = sourceLine(source, tok.start);
        self.out.print("  {s}:{d}:  {s}{s}\n", .{
            path, loc.line + 1, line_text, if (origin) "  [origin]" else "",
        }) catch return error.OutOfMemory;
    }

    /// Follow the alias/import chain to its origin. Each hop advances at most one
    /// link, so this is LINEAR (tail) recursion — expressed here as a loop over
    /// the mutable (path, source, name) cursor, bounded by `max_hops`.
    fn trace(self: *Query, file_in: query.File, name_in: []const u8, depth_in: u32) Allocator.Error!bool {
        var parsed = file_in;
        var name = name_in;
        var depth = depth_in;
        while (true) {
            if (depth > max_hops) return self.err("alias chain too deep", .{});

            if (!parsed.clean()) {
                self.out.writeAll(try parsed.renderDiagnostics(self.arena)) catch return error.OutOfMemory;
                return false;
            }
            const path = parsed.path;
            const source = parsed.source;
            const file = try parsed.authored(self.arena);

            var advanced = false;
            for (file.decls) |decl| {
                const d = declName(source, decl);
                if (d == null or !std.mem.eql(u8, d.?.name, name)) continue;
                // an alias (any kind) points onward: print this hop, then follow the target.
                if (ast.aliasOf(&decl)) |a| {
                    try self.hop(path, source, a.name, false);
                    const target = tokenText(source, a.target);
                    if (std.mem.lastIndexOfScalar(u8, target, '.')) |dot| {
                        const ns = target[0..dot];
                        const local = target[dot + 1 ..];
                        const next = try parsed.importPath(self.arena, ns, self.std_root) orelse
                            return self.err("alias target namespace '{s}' is not imported", .{ns});
                        parsed = self.fetch.get(next) catch
                            return self.err("cannot open '{s}'", .{next});
                        name = local;
                    } else {
                        // bare target: a forward/local name in this same file.
                        name = target;
                    }
                    depth += 1;
                    advanced = true;
                    break;
                }
                switch (decl) {
                    // an import namespace: the origin IS the imported file.
                    .import => |im| {
                        const raw_quoted = tokenText(source, im.path);
                        const raw = raw_quoted[1 .. raw_quoted.len - 1];
                        const resolved = try parsed.importPath(self.arena, name, self.std_root);
                        try self.hop(path, source, im.ns, false);
                        self.out.print("  {s}  [origin: imported file]\n", .{resolved orelse raw}) catch return error.OutOfMemory;
                        return true;
                    },
                    // any real definition: this is the origin.
                    else => {
                        try self.hop(path, source, d.?.token, true);
                        return true;
                    },
                }
            }
            if (!advanced) return self.err("no declaration named '{s}' in {s}", .{ name, path });
        }
    }
};

const Named = struct { name: []const u8, token: Token };

/// The declared name + its token for any named decl (null for `forward`, which
/// is a manifest entry, not a definition — its real def appears elsewhere).
fn declName(source: []const u8, decl: ast.Decl) ?Named {
    if (decl == .forward) return null; // a manifest entry, not a definition
    const t = ast.declName(&decl);
    return .{ .name = source[t.start..t.end], .token = t };
}

fn tokenText(source: []const u8, t: Token) []const u8 {
    return source[t.start..t.end];
}

/// The whole source line containing byte `off`, trimmed of trailing whitespace.
fn sourceLine(source: []const u8, off: u32) []const u8 {
    var start = off;
    while (start > 0 and source[start - 1] != '\n') start -= 1;
    var end = off;
    while (end < source.len and source[end] != '\n') end += 1;
    return std.mem.trimEnd(u8, source[start..end], " \t\r");
}
