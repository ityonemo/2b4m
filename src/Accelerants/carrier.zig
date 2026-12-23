//! WHICH SORT a step, a symbol or a theory is about. A tactic that binds operations by well-known
//! name settles this first, so one carrier's `add` is never taken for another's, and
//! a transfer`s substitution selects steps by it.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Context = @import("../Context.zig");
const Engine = @import("../Engine.zig");
const FactKV = @import("../FactKV.zig");
const InternPool = @import("../InternPool.zig");
const term = @import("../term.zig");
const SortId = term.SortId;
const TermId = term.TermId;
const Demand = @import("../Engine/ProveTask/Demand.zig");
const RefScan = @import("../Engine/ProveTask/RefScan.zig");

pub const SymKind = enum { oper, pred, constant };

/// The vocabulary a theory supplies where a step and its file are silent. Not `nonneg`: whether
/// variables are constrained is the proving file's own request.
pub const vocabulary = [_][]const u8{ "add", "mul", "succ", "prev", "ZERO", "ONE", "neg", "sub", "lessThan", "recip" };

/// The sort a vocabulary symbol is ABOUT: an operation's or constant's result, a relation's
/// first argument. Null for a nullary relation.
pub fn ofSymbol(interner: *const InternPool, sym: term.SymId, kind: SymKind) ?SortId {
    const ix: InternPool.Index = @enumFromInt(@intFromEnum(sym));
    if (kind != .pred) return @enumFromInt(@intFromEnum(interner.symResult(ix)));
    const args = interner.keyOf(interner.keyOf(ix).pred.sig).sig.args;
    return if (args.len == 0) null else @enumFromInt(@intFromEnum(args[0]));
}

/// The sort a formula's CONCLUSION is about: past binders and antecedents, the first equation or
/// `lessThan`/`nonneg` atom, left to right. Null when it holds none.
pub fn ofFormula(interner: *const InternPool, pool: *term.Pool, formula: TermId) ?SortId {
    var fb = std.heap.stackFallback(term.Pool.inline_stack * @sizeOf(TermId), pool.gpa);
    const a = fb.get();
    var stack: std.ArrayList(TermId) = .empty;
    defer stack.deinit(a);
    stack.append(a, formula) catch return null;
    while (stack.pop()) |cur| switch (pool.get(cur)) {
        .quant => |q| {
            // opened, so that a bare bound variable in the body still has its sort
            const v = pool.add(.{ .fvar = .{ .name = q.hint, .sort = q.sort } }) catch return null;
            stack.append(a, pool.open(q.body, v) catch return null) catch return null;
        },
        .not => |inner| stack.append(a, inner) catch return null,
        // the conclusion before the antecedent; the left conjunct or disjunct before the right
        .bin => |b| {
            stack.append(a, if (b.op == .implies) b.lhs else b.rhs) catch return null;
            stack.append(a, if (b.op == .implies) b.rhs else b.lhs) catch return null;
        },
        .eq => |p| switch (pool.get(p.lhs)) {
            .fvar => |v| return v.sort,
            .app => |ap| return ofSymbol(interner, ap.sym, .oper),
            else => {},
        },
        .pred => |ap| {
            const name = interner.stringBytes(interner.nameOf(@enumFromInt(@intFromEnum(ap.sym))));
            if (std.mem.eql(u8, name, "lessThan") or std.mem.eql(u8, name, "nonneg")) {
                if (ofSymbol(interner, ap.sym, .pred)) |sort| return sort;
            }
        },
        else => {},
    };
    return null;
}

/// The symbol `name` denotes in `ns` as `model` reads it. Null when it is absent, unfetched, or
/// of another kind.
pub fn lookup(ctx: *Context, ns: InternPool.Index, model: InternPool.Index, name: []const u8, kind: SymKind) ?term.SymId {
    const nid = ctx.interner.internString(name) catch return null;
    const state = ctx.idents.lookup(ctx.io, .{ .namespace = ns, .name = nid }) orelse return null;
    const ix = switch (state) {
        .done => |d| ctx.idents.modelImage(ctx.io, model, .{ .namespace = ns, .name = nid }, d),
        .in_flight => return null,
    };
    return switch (ctx.interner.keyOf(ix)) {
        .oper => if (kind == .oper) @enumFromInt(@intFromEnum(ix)) else null,
        .pred => if (kind == .pred) @enumFromInt(@intFromEnum(ix)) else null,
        .constant => if (kind == .constant) @enumFromInt(@intFromEnum(ix)) else null,
        else => null,
    };
}

/// The sort the theory at `ns`, read through `model`, is about: its `add`'s, else its `succ`'s,
/// else its `lessThan`'s.
pub fn ofTheory(ctx: *Context, ns: InternPool.Index, model: InternPool.Index) ?SortId {
    inline for (.{ .{ "add", .oper }, .{ "succ", .oper }, .{ "lessThan", .pred } }) |entry| {
        if (lookup(ctx, ns, model, entry[0], entry[1])) |sym| if (ofSymbol(ctx.interner, sym, entry[1])) |sort| return sort;
    }
    return null;
}

/// Demand a theory's file and the vocabulary it declares, so `lookup` and `ofTheory` can answer.
/// `at` is the offset that asked, in `loc_file`.
pub fn demandTheory(ctx: *Context, h: *Engine.Handle, file: InternPool.Index, model: InternPool.Index, parent: ?FactKV.Key, at: u32, loc_file: InternPool.Index) Allocator.Error!?Engine.TaskIndex {
    switch (try ctx.demandParse(h, file)) {
        .parsed => {},
        .parsing => |t| return t,
        .unparsed => return null,
    }
    const fid = ctx.fileOf(file).?;
    var refs: std.ArrayList(RefScan.Ref) = .empty;
    for (vocabulary) |name| {
        const nid = try ctx.interner.internString(name);
        const decl = ctx.declOf(fid, nid) orelse continue;
        if (decl.* == .macro) continue; // a macro, not an identifier to fetch
        try refs.append(ctx.arena, .{ .ns = null, .name = nid, .domain = .ident, .loc = at, .loc_file = loc_file });
    }
    return Demand.resolveRefs(ctx, h, file, try ctx.interner.namespace(.universe, file), model, parent, refs.items);
}
