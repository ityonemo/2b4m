//! Delaborate — the inverse of expression elaboration: a kernel `term.TermId` back to an
//! `ast.Expr` tree. The SIBLING of `print.zig` (which renders a term to surface *text*):
//! same structural walk, but emitting AST NODES instead of bytes — no intermediate string,
//! no reparse. `print.zig`'s round-trip test is the correctness oracle the two share.
//!
//! WHY: an accelerant that GENERATES a synthetic decl (e.g. `specialize`'s synthetic schema,
//! whose body is built from the caller's kernel-term claim/premises) needs those terms as
//! `ast.Expr` so the ordinary demand pipeline (parse-shaped ProveTask → Elab → kernel)
//! re-elaborates + re-checks them. The terms exist only as kernel `TermId`s at the call
//! site; this bridges them to AST. See memory `accelerants-emit-ast`.
//!
//! SYNTHETIC TOKENS: every emitted `Token` carries a stamped `.name`/`.qualifier` StrId (the
//! only thing engine consumers read past parsing) and a caller-supplied `loc` in `.start`/
//! `.end` (a valid offset in the target file, used only if a diagnostic renders it — a
//! synthetic never-failing body never triggers one). No source buffer is materialized.
//!
//! BINDER NAMES: a quantifier binder is emitted as a fresh sequential name `b1, b2, …` keyed
//! to its DEPTH — bvars are de Bruijn (positional), so the printed name is cosmetic; a fresh
//! per-depth name is collision-free and re-closes to the identical de Bruijn structure
//! (alpha-equal to the original). `bN` interns like any identifier.
//!
//! SYMBOLS carry IDENTITY, not names: a term's app/pred callee and quantifier binder sort are
//! emitted as `.symbol` tokens holding the InternPool Index itself (see lexer.Token.Tag.symbol)
//! — re-elaboration resolves them without a name lookup, so a term mentioning symbols the
//! re-elaboration file never declared (a schema instantiated at another file's args) or an
//! anonymous refined sort (no IdentKV name) round-trips. `run` stamps them `.none` (the
//! ambient model interprets them on re-elaboration — a SOURCE-space term); `runExact` stamps
//! them `.universe` (FINAL — a term already in the space the proof runs in). Accelerant
//! synthetics are built from in-space terms and use `runExact`; see `Elab.resolveSymbolTok`.
//!
//! LIMITS (caller's responsibility): a FREE fvar delaborates to its `#`-trimmed name, which
//! re-resolves only if that name is in the re-elaboration scope — so the caller must ensure
//! the term has no free caller-locals it can't resolve there (`specialize` abstracts those
//! into schema params).

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../../ast.zig");
const lexer = @import("../../lexer.zig");
const Token = lexer.Token;
const InternPool = @import("../../InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("../../term.zig");
const TermId = term.TermId;

const Delaborate = @This();

arena: Allocator,
pool: *const term.Pool,
interner: *InternPool,
/// dummy source offset stamped into every synthetic token's start/end (diagnostics only).
loc: u32,
/// enclosing binder NAMES (their interned StrIds), innermost last — a bvar indexes this.
bound: std.ArrayList(StrId) = .empty,
/// emit EXACT symbol tokens (`.qualifier = .universe`: the parent space, no model applied) —
/// for a term that already lives in the parent space (a refined sort's guard).
exact: bool = false,
/// OPTIONAL persistent DAG-dedup memo, shared across many `go` calls (one accelerant synthetic
/// delaborates its goal, each step formula, each premise — many terms sharing big closed
/// subterms, e.g. the cited lemma's statement repeated). Caller owns it (lives on the Builder's
/// arena), so a term delaborated once is reused across the whole synthetic. Still depth-0 only
/// (see `go`): a shared entry is always a closed, context-free term. A memo must not be reused
/// across a `.exact`/non-`.exact` mix — the symbol qualifier differs. `Builder.termExpr` is all
/// `.exact`, so its one memo is consistent.
shared_memo: ?*std.AutoHashMapUnmanaged(TermId, *const ast.Expr) = null,
shared_memo_arena: Allocator = undefined,

pub const Memo = std.AutoHashMapUnmanaged(TermId, *const ast.Expr);

/// Delaborate `id` into a fresh `ast.Expr` tree on `arena`. `loc` is stamped into every
/// synthetic token (a valid offset in the file the AST will be elaborated against).
pub fn run(arena: Allocator, pool: *const term.Pool, interner: *InternPool, id: TermId, loc: u32) Allocator.Error!*const ast.Expr {
    var d: Delaborate = .{ .arena = arena, .pool = pool, .interner = interner, .loc = loc };
    return d.go(id);
}

/// Like `run`, emitting EXACT symbol tokens (no model applies on re-elaboration).
pub fn runExact(arena: Allocator, pool: *const term.Pool, interner: *InternPool, id: TermId, loc: u32) Allocator.Error!*const ast.Expr {
    var d: Delaborate = .{ .arena = arena, .pool = pool, .interner = interner, .loc = loc, .exact = true };
    return d.go(id);
}

/// `runExact` with a caller-owned persistent memo, so repeated closed subterms across this
/// synthetic's many delaborations share one AST. `memo_arena` backs the memo's growth.
pub fn runExactMemo(arena: Allocator, pool: *const term.Pool, interner: *InternPool, id: TermId, loc: u32, memo: *Memo, memo_arena: Allocator) Allocator.Error!*const ast.Expr {
    var d: Delaborate = .{ .arena = arena, .pool = pool, .interner = interner, .loc = loc, .exact = true, .shared_memo = memo, .shared_memo_arena = memo_arena };
    return d.go(id);
}

/// A synthetic identifier token carrying the stamped name (no qualifier).
fn tok(self: *Delaborate, name: StrId) Token {
    return .{ .tag = .identifier, .start = self.loc, .end = self.loc, .name = name };
}

/// A synthetic SYMBOL token: the resolved identity `sym` itself (no name lookup on re-elab).
fn symTok(self: *Delaborate, sym: InternPool.Index) Token {
    return .{ .tag = .symbol, .start = self.loc, .end = self.loc, .name = sym, .qualifier = if (self.exact) .universe else .none };
}

fn box(self: *Delaborate, e: ast.Expr) Allocator.Error!*const ast.Expr {
    const mt = @import("../../memtrack.zig");
    mt.noteNode(&mt.n_nodes_delaborate, &mt.bytes_delaborate, @sizeOf(ast.Expr));
    const p = try self.arena.create(ast.Expr);
    p.* = e;
    return p;
}

/// The name a bound variable at de Bruijn index `i` was emitted under.
fn boundName(self: *const Delaborate, i: u16) StrId {
    return self.bound.items[self.bound.items.len - 1 - i];
}

/// A fresh binder name `b<depth>` for a quantifier entered at the current depth.
fn freshBinder(self: *Delaborate) Allocator.Error!StrId {
    const bytes = try std.fmt.allocPrint(self.arena, "b{d}", .{self.bound.items.len + 1});
    return self.interner.internString(bytes) catch error.OutOfMemory;
}

/// An fvar/sort NAME's display form: trim at the first `#` (the hygiene mangle), which can
/// never appear in a userland name — recovering the name the author wrote. Re-interned so
/// the emitted token's stamped id matches what re-elaboration will look up.
fn displayId(self: *Delaborate, name: StrId) Allocator.Error!StrId {
    const s = self.interner.stringBytes(name);
    if (std.mem.indexOfScalar(u8, s, '#')) |i| {
        return self.interner.internString(s[0..i]) catch error.OutOfMemory;
    }
    return name;
}

/// Delaborate a term to an `ast.Expr`. ITERATIVE two-color post-order (was native recursion) —
/// a deep term can't overflow. A node is EXPANDED (children pushed reversed) then REBUILT from its
/// children's ast results (on a results stack). A `.quant` also pushes an `enter` (fresh binder
/// name onto `self.bound`, so the body's bvars resolve) and, after its body, a `pop_bound`. Scratch
/// stacks on the pool's GPA, freed on return; the built AST is on `self.arena` (durable).
fn go(self: *Delaborate, root: TermId) Allocator.Error!*const ast.Expr {
    var scratch: std.heap.ArenaAllocator = .init(self.pool.gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const Frame = union(enum) {
        expand: TermId,
        rebuild: TermId, // its children's ast results are the top of `results`
        memo_fill: TermId, // record `results` top as id's shared AST (DAG dedup, depth-0 only)
        pop_bound,
    };
    var work: std.ArrayList(Frame) = .empty;
    var results: std.ArrayList(*const ast.Expr) = .empty;
    // DAG DEDUP: the kernel term is a DAG (interned — a shared subterm is one TermId); delaborate
    // flattens it to a tree, materializing every reference as a fresh subtree. Memoize TermId ->
    // its AST so a shared subterm maps to one shared `*ast.Expr` (AST is immutable `*const`, so
    // sharing is safe). ONLY at binder depth 0: a public TermId is locally closed EXCEPT inside a
    // quantifier body (see term.zig invariant), where its `bN` names depend on the binder stack —
    // so its AST is NOT context-free and must not be shared. Depth 0 catches the big wins (the
    // closed lemma-statement subterms repeated across a synthetic's steps).
    var memo: std.AutoHashMapUnmanaged(TermId, *const ast.Expr) = .empty;
    // MEMSTATS: visits vs distinct TermIds in THIS go call (measures sharing delaborate loses).
    var visits: usize = 0;
    var distinct: std.AutoHashMapUnmanaged(TermId, void) = .empty;
    try work.append(a, .{ .expand = root });
    while (work.pop()) |frame| switch (frame) {
        .pop_bound => _ = self.bound.pop(),
        .memo_fill => |id| {
            const built_ast = results.items[results.items.len - 1];
            memo.put(a, id, built_ast) catch {};
            if (self.shared_memo) |sm| sm.put(self.shared_memo_arena, id, built_ast) catch {};
        },
        .expand => |id| {
            visits += 1;
            _ = distinct.getOrPut(a, id) catch {};
            // DAG dedup hit (depth 0 only — see `memo`). Check the persistent cross-`go` memo
            // first (shared across this synthetic's delaborations), then the per-`go` memo.
            if (self.bound.items.len == 0) {
                if (self.shared_memo) |sm| {
                    if (sm.get(id)) |shared| {
                        try results.append(a, shared);
                        continue;
                    }
                }
                if (memo.get(id)) |shared| {
                    try results.append(a, shared);
                    continue;
                }
            }
            // At depth 0 a miss on a COMPOUND node schedules a memo_fill after its rebuild; a
            // leaf is memoized inline below. (Inside a quantifier, no memoization.)
            const memoize = self.bound.items.len == 0;
            switch (self.pool.get(id)) {
                // leaves build directly onto `results`.
                .bvar => |i| try results.append(a, try self.box(.{ .name = self.tok(self.boundName(i)) })),
                .fvar => |v| {
                    try results.append(a, try self.box(.{ .name = self.tok(try self.displayId(v.name)) }));
                    if (memoize) memo.put(a, id, results.items[results.items.len - 1]) catch {};
                },
                .app, .pred => |ap| {
                    if (ap.args.len == 0) {
                        const callee = self.symTok(@enumFromInt(@intFromEnum(ap.sym)));
                        // A nullary PREDICATE prints `base()` — a predicate always writes its
                        // parens, so the surface form must round-trip through re-elaboration
                        // (which rejects a bare `base`). A nullary APP is a const/nullary func
                        // and stays bare. The node tag already tells them apart.
                        try results.append(a, if (self.pool.get(id) == .pred)
                            try self.box(.{ .call = .{ .callee = callee, .args = &.{} } })
                        else
                            try self.box(.{ .name = callee }));
                        if (memoize) memo.put(a, id, results.items[results.items.len - 1]) catch {};
                    } else {
                        if (memoize) try work.append(a, .{ .memo_fill = id });
                        try work.append(a, .{ .rebuild = id });
                        const src = self.pool.args(ap);
                        var i: usize = src.len;
                        while (i > 0) {
                            i -= 1;
                            try work.append(a, .{ .expand = src[i] }); // reversed → arg 0 first
                        }
                    }
                },
                .eq, .not, .bin => {
                    if (memoize) try work.append(a, .{ .memo_fill = id });
                    try work.append(a, .{ .rebuild = id });
                    // push children reversed (rhs then lhs) so lhs result lands first.
                    switch (self.pool.get(id)) {
                        .eq => |p| {
                            try work.append(a, .{ .expand = p.rhs });
                            try work.append(a, .{ .expand = p.lhs });
                        },
                        .not => |t| try work.append(a, .{ .expand = t }),
                        .bin => |b| {
                            try work.append(a, .{ .expand = b.rhs });
                            try work.append(a, .{ .expand = b.lhs });
                        },
                        else => unreachable,
                    }
                },
                .quant => |q| {
                    // ENTER: fresh binder name in scope for the body; rebuild after; pop after that.
                    // memo_fill is pushed FIRST so it runs LAST — after pop_bound restores depth 0,
                    // where this (closed) quant term is shareable.
                    if (memoize) try work.append(a, .{ .memo_fill = id });
                    const bname = try self.freshBinder();
                    try self.bound.append(self.arena, bname);
                    try work.append(a, .pop_bound);
                    try work.append(a, .{ .rebuild = id });
                    try work.append(a, .{ .expand = q.body });
                },
            }
        },
        .rebuild => |id| switch (self.pool.get(id)) {
            .app, .pred => |ap| {
                const callee = self.symTok(@enumFromInt(@intFromEnum(ap.sym)));
                const n = ap.args.len;
                const kids = results.items[results.items.len - n ..];
                const args = try self.arena.dupe(*const ast.Expr, kids);
                results.items.len -= n;
                try results.append(a, try self.box(.{ .call = .{ .callee = callee, .args = args } }));
            },
            .eq => {
                const rhs = results.pop().?;
                const lhs = results.pop().?;
                try results.append(a, try self.boxBinary(.equal, lhs, rhs));
            },
            .not => |t| {
                const inner = results.pop().?;
                // sugar mirror: not(eq) delaborates to `!=` (matches print.zig). The eq's operands
                // are `inner`'s children — but `inner` is already the `=` ast; re-wrap as `!=`.
                if (self.pool.get(t) == .eq) {
                    try results.append(a, self.rewrapNotEq(inner));
                } else {
                    try results.append(a, try self.box(.{ .not = .{ .tok = self.tok(.none), .operand = inner } }));
                }
            },
            .bin => |b| {
                const rhs = results.pop().?;
                const lhs = results.pop().?;
                const op: ast.Expr.BinOp = switch (b.op) {
                    .implies => .implies,
                    .and_op => .and_op,
                    .or_op => .or_op,
                };
                try results.append(a, try self.boxBinary(op, lhs, rhs));
            },
            .quant => |q| {
                const body = results.pop().?;
                const sort_tok = self.symTok(@enumFromInt(@intFromEnum(q.sort)));
                const binders = try self.arena.alloc(ast.Binder, 1);
                binders[0] = .{ .name = self.tok(self.bound.items[self.bound.items.len - 1]), .sort = sort_tok };
                try results.append(a, try self.box(.{ .quant = .{
                    .q = if (q.q == .forall) .forall else .exists,
                    .tok = self.tok(.none),
                    .binders = binders,
                    .body = body,
                } }));
            },
            .bvar, .fvar => unreachable, // leaves never rebuild
        },
    };
    {
        const mt = @import("../../memtrack.zig");
        const dcount = distinct.count();
        mt.delab_visits += visits;
        mt.delab_distinct += dcount;
        if (visits > mt.delab_max_visits) {
            mt.delab_max_visits = visits;
            mt.delab_max_distinct = dcount;
        }
    }
    return results.items[0];
}

/// Build a binary ast node from already-built operand ASTs.
fn boxBinary(self: *Delaborate, op: ast.Expr.BinOp, lhs: *const ast.Expr, rhs: *const ast.Expr) Allocator.Error!*const ast.Expr {
    return self.box(.{ .binary = .{ .op = op, .tok = self.tok(.none), .lhs = lhs, .rhs = rhs } });
}

/// Given an already-built `=` binary ast, re-wrap it as `!=` (the not(eq) sugar). The `=` node's
/// operands are reused verbatim.
fn rewrapNotEq(self: *Delaborate, eq_ast: *const ast.Expr) *const ast.Expr {
    const e = eq_ast.binary;
    return self.box(.{ .binary = .{ .op = .not_equal, .tok = self.tok(.none), .lhs = e.lhs, .rhs = e.rhs } }) catch eq_ast;
}
