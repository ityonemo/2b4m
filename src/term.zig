//! Kernel terms: flat pool of immutable nodes, u32 ids, LOCALLY NAMELESS —
//! bound variables are de Bruijn indices (`bvar`), free variables are named
//! (`fvar`). This is the soundness core:
//!   - substituting a locally-closed term for an fvar can never capture
//!     (binders are indices, not names), so substFvar needs no renaming;
//!   - alpha-equivalence is structural equality ignoring binder name hints;
//!   - eigenvariable conditions are fvar occurrence checks.
//! There is deliberately NO lambda node: lambdas exist only in the surface AST
//! and are beta-reduced away during elaboration.

const std = @import("std");
const scratch_arenas = @import("scratch.zig");
const Allocator = std.mem.Allocator;
const InternPool = @import("InternPool.zig");
const StrId = InternPool.StrId;

pub const SortId = enum(u32) {
    /// the builtin sort of propositions — numerically the POOL's reserved Prop Item
    /// (`InternPool.Index.prop`): in the demand world a SortId IS a pool Index, and the
    /// pool seeds universe(0) / "Prop" string(1) / Prop sort(2).
    prop = 2,
    _,
};
pub const SymId = enum(u32) { _ };
pub const TermId = enum(u32) { _ };

pub const Quantifier = enum(u8) { forall, exists };
pub const BinOp = enum(u8) { and_op, or_op, implies };
pub const AppKind = enum { app, pred };

pub const Node = union(enum) {
    /// bound variable: de Bruijn index (innermost binder = 0)
    bvar: u16,
    /// free variable (or eigenvariable): named, sorted
    fvar: Fvar,
    /// function/constant application (constants are 0-ary opers)
    app: App,
    /// predicate application
    pred: App,
    /// equality between two terms of the same (non-prop) sort
    eq: Pair,
    not: TermId,
    bin: Bin,
    quant: Quant,

    pub const Fvar = struct { name: StrId, sort: SortId };
    /// An application's args are an ARENA-OWNED slice that never moves: a caller may hold
    /// `pool.args(app)` across any pool mutation (the former `extra` list reallocated on
    /// growth, and a slice held across an `open`/`addApp` went stale — the "stale-slice trap").
    pub const App = struct { sym: SymId, args: []const TermId };
    pub const Pair = struct { lhs: TermId, rhs: TermId };
    pub const Bin = struct { op: BinOp, lhs: TermId, rhs: TermId };
    pub const Quant = struct { q: Quantifier, sort: SortId, hint: StrId, body: TermId };
};

/// Leaf action for the shared traversal: what to do at bvar/fvar nodes.
/// `depth` = number of binders passed on the way down.
const Transform = union(enum) {
    /// fvar `name` -> bvar(depth)   (build a quantifier body: "close over x")
    close: StrId,
    /// bvar(depth) -> `term`        (instantiate a binder: "open with u")
    open: TermId,
    /// fvar `name` -> `term`        (capture-free by construction)
    subst_fvar: struct { name: StrId, term: TermId },
};

pub const Pool = struct {
    /// DURABLE term storage for this pool's lifetime (nodes/extra grow here). For a per-ProveTask
    /// pool this is `ctx.arena`; for a scratch pool, whatever the caller passed.
    arena: Allocator,
    /// THREAD-SAFE program-wide GPA for TRANSIENT scratch (recursion work-stacks) that must be
    /// RECLAIMED, not leaked into the never-reset main arena. A recursion spins up
    /// `ArenaAllocator.init(pool.gpa)` + `defer deinit`. Set at `init`; for scratch/test pools that
    /// never recurse deeply, passing the same `arena` is acceptable (small, short-lived).
    gpa: Allocator,
    nodes: std.ArrayList(Node) = .empty,
    /// HASH-CONSING (the "no content addressing" ruling, see memory `obligation-discharge-by-
    /// identity`): structurally identical nodes share ONE id, so a term written twice — or reached
    /// twice by substitution — IS one term, and alpha-equality of locally closed terms is id
    /// equality. The set holds every node's id, probed by its structural `Key` (children are already
    /// canonical when a parent is built, so a shallow key over child ids is a deep identity). The
    /// key agrees with `alphaEq` EXACTLY: a quantifier's binder `hint` is NOT part of it.
    index: std.HashMapUnmanaged(TermId, void, IdContext, std.hash_map.default_max_load_percentage) = .empty,

    pub fn init(arena: Allocator, gpa: Allocator) Pool {
        return .{ .arena = arena, .gpa = gpa };
    }

    pub fn get(self: *const Pool, id: TermId) Node {
        return self.nodes.items[@intFromEnum(id)];
    }

    /// The canonical id of `node`: the existing structurally identical node's, else a fresh one.
    /// An app/pred node passed here must already have its args in `extra` (use `addApp` to build
    /// one from an argument list).
    pub fn add(self: *Pool, node: Node) Allocator.Error!TermId {
        const gop = try self.index.getOrPutContextAdapted(self.arena, keyOf(node), KeyContext{ .pool = self }, IdContext{ .pool = self });
        if (gop.found_existing) return gop.key_ptr.*;
        const id: TermId = @enumFromInt(self.nodes.items.len);
        try self.nodes.append(self.arena, node);
        @import("perf.zig").termNode();
        gop.key_ptr.* = id;
        return id;
    }

    /// Build an app/pred node from a symbol and argument list (canonical: an identical
    /// application already in the pool is returned, and nothing is allocated).
    pub fn addApp(self: *Pool, kind: AppKind, sym: SymId, arg_ids: []const TermId) Allocator.Error!TermId {
        const app_key: Key.App = .{ .sym = sym, .args = arg_ids };
        const key: Key = switch (kind) {
            .app => .{ .app = app_key },
            .pred => .{ .pred = app_key },
        };
        const gop = try self.index.getOrPutContextAdapted(self.arena, key, KeyContext{ .pool = self }, IdContext{ .pool = self });
        if (gop.found_existing) return gop.key_ptr.*;
        const app: Node.App = .{ .sym = sym, .args = try self.arena.dupe(TermId, arg_ids) };
        const id: TermId = @enumFromInt(self.nodes.items.len);
        try self.nodes.append(self.arena, switch (kind) {
            .app => .{ .app = app },
            .pred => .{ .pred = app },
        });
        @import("perf.zig").termNode();
        gop.key_ptr.* = id;
        return id;
    }

    /// A node's STRUCTURAL identity: the node with its app args as a slice (so a caller's
    /// argument list keys the same as a stored one) and WITHOUT a quantifier's hint.
    const Key = union(enum) {
        bvar: u16,
        fvar: Node.Fvar,
        app: App,
        pred: App,
        eq: Node.Pair,
        not: TermId,
        bin: Node.Bin,
        quant: Quant,

        const App = struct { sym: SymId, args: []const TermId };
        const Quant = struct { q: Quantifier, sort: SortId, body: TermId };

        fn hash(k: Key) u64 {
            var h = std.hash.Wyhash.init(0);
            std.hash.autoHash(&h, std.meta.activeTag(k));
            switch (k) {
                .bvar => |i| std.hash.autoHash(&h, i),
                .fvar => |v| std.hash.autoHash(&h, v),
                .app, .pred => |a| {
                    std.hash.autoHash(&h, a.sym);
                    std.hash.autoHash(&h, a.args.len);
                    for (a.args) |id| std.hash.autoHash(&h, id);
                },
                .eq => |p| std.hash.autoHash(&h, p),
                .not => |t| std.hash.autoHash(&h, t),
                .bin => |b| std.hash.autoHash(&h, b),
                .quant => |q| std.hash.autoHash(&h, q),
            }
            return h.final();
        }

        fn eql(a: Key, b: Key) bool {
            if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
            return switch (a) {
                .bvar => |i| i == b.bvar,
                .fvar => |v| v.name == b.fvar.name and v.sort == b.fvar.sort,
                .app => |x| x.sym == b.app.sym and std.mem.eql(TermId, x.args, b.app.args),
                .pred => |x| x.sym == b.pred.sym and std.mem.eql(TermId, x.args, b.pred.args),
                .eq => |p| p.lhs == b.eq.lhs and p.rhs == b.eq.rhs,
                .not => |t| t == b.not,
                .bin => |x| x.op == b.bin.op and x.lhs == b.bin.lhs and x.rhs == b.bin.rhs,
                .quant => |q| q.q == b.quant.q and q.sort == b.quant.sort and q.body == b.quant.body,
            };
        }
    };

    fn keyOf(node: Node) Key {
        return switch (node) {
            .bvar => |i| .{ .bvar = i },
            .fvar => |v| .{ .fvar = v },
            .app => |a| .{ .app = .{ .sym = a.sym, .args = a.args } },
            .pred => |a| .{ .pred = .{ .sym = a.sym, .args = a.args } },
            .eq => |p| .{ .eq = p },
            .not => |t| .{ .not = t },
            .bin => |b| .{ .bin = b },
            .quant => |q| .{ .quant = .{ .q = q.q, .sort = q.sort, .body = q.body } },
        };
    }

    /// The set's own context: an id hashes/compares as the node it names.
    const IdContext = struct {
        pool: *const Pool,
        pub fn hash(self: IdContext, id: TermId) u64 {
            return Key.hash(keyOf(self.pool.get(id)));
        }
        pub fn eql(self: IdContext, a: TermId, b: TermId) bool {
            return a == b or Key.eql(keyOf(self.pool.get(a)), keyOf(self.pool.get(b)));
        }
    };

    /// The probe context: a not-yet-stored `Key` against the stored ids.
    const KeyContext = struct {
        pool: *const Pool,
        pub fn hash(self: KeyContext, k: Key) u64 {
            _ = self;
            return Key.hash(k);
        }
        pub fn eql(self: KeyContext, k: Key, id: TermId) bool {
            return Key.eql(k, keyOf(self.pool.get(id)));
        }
    };

    pub fn args(self: *const Pool, app: Node.App) []const TermId {
        _ = self;
        return app.args;
    }

    // --- the substitution calculus ---
    // Invariant: every public TermId is locally closed (no loose bvars) except
    // quantifier bodies and stored guards (params as loose bvars); the public
    // entry points preserve local closure. Replacement terms must be locally
    // closed, which is why no shifting is ever needed.

    /// fvar `name` -> bound variable of a new innermost binder.
    /// The result is a body with one loose bvar, ready to wrap in a `quant`.
    pub fn close(self: *Pool, id: TermId, name: StrId) Allocator.Error!TermId {
        return self.walk(id, .{ .close = name }, 0);
    }

    /// Instantiate the binder of quantifier body `id` with locally-closed `u`.
    pub fn open(self: *Pool, id: TermId, u: TermId) Allocator.Error!TermId {
        return self.walk(id, .{ .open = u }, 0);
    }

    /// Substitute locally-closed `u` for every occurrence of fvar `name`.
    pub fn substFvar(self: *Pool, id: TermId, name: StrId, u: TermId) Allocator.Error!TermId {
        return self.walk(id, .{ .subst_fvar = .{ .name = name, .term = u } }, 0);
    }

    /// Replace every subterm alpha-equal to `from` with `to` (all occurrences).
    /// `from`/`to` are locally closed (equation sides), so no depth shifting is
    /// needed. Mirrors the kernel's `rewriteMatches` acceptance (all-occurrences
    /// is a valid instance of its "some occurrences" congruence walk), so a step
    /// justified by rewriting toward this result kernel-checks. Used by the
    /// `chain` accelerant to construct each rewrite target.
    pub fn rewriteAll(self: *Pool, id: TermId, from: TermId, to: TermId) Allocator.Error!TermId {
        return self.rebuildWalk(id, RewriteVisitor{ .from = from, .to = to });
    }

    /// `rewriteAll` as a `rebuildWalk` visitor: at EVERY node, an `alphaEq(id, from)` match
    /// short-circuits to `to` (that is why it's in `leaf`, which fires per-node pre-descent); a
    /// leaf that doesn't match is the identity; interior nodes rebuild from children. `from`/`to`
    /// are locally closed (equation sides), so no depth shifting — depth is ignored.
    const RewriteVisitor = struct {
        from: TermId,
        to: TermId,

        fn leaf(v: RewriteVisitor, pool: *Pool, id: TermId, node: Node, _: u16) Allocator.Error!?TermId {
            if (pool.alphaEq(id, v.from)) return v.to;
            return switch (node) {
                .bvar, .fvar => id, // a non-matching leaf is unchanged
                else => null, // interior: descend + rebuild
            };
        }

        fn rebuild(_: RewriteVisitor, pool: *Pool, _: TermId, node: Node, _: u16, kids: []const TermId) Allocator.Error!TermId {
            // matches the original: interior nodes always build fresh (no sharing check).
            return switch (node) {
                .app => try pool.addApp(.app, node.app.sym, kids),
                .pred => try pool.addApp(.pred, node.pred.sym, kids),
                .eq => try pool.add(.{ .eq = .{ .lhs = kids[0], .rhs = kids[1] } }),
                .not => try pool.add(.{ .not = kids[0] }),
                .bin => try pool.add(.{ .bin = .{ .op = node.bin.op, .lhs = kids[0], .rhs = kids[1] } }),
                .quant => |q| try pool.add(.{ .quant = .{ .q = q.q, .sort = q.sort, .hint = q.hint, .body = kids[0] } }),
                .bvar, .fvar => unreachable,
            };
        }
    };

    /// The number of stack frames an INLINE (`stackFallback`) work-stack holds before spilling to
    /// the GPA. A term this deep is already pathological; the common case never spills. `pub` so
    /// callers outside term.zig (Prove/simplify/Schema single-tree walks) size their inline buffer.
    pub const inline_stack = 256;

    /// Push a node's direct child TermIds onto `stack` (the single-tree traversal frontier). Leaf
    /// nodes (`bvar`/`fvar`) push nothing. `pub` — shared by iterative single-tree walks in Prove/
    /// simplify/Schema too, not just the term.zig predicates.
    pub fn pushChildren(self: *const Pool, stack: *std.ArrayList(TermId), a: std.mem.Allocator, node: Node) Allocator.Error!void {
        switch (node) {
            .bvar, .fvar => {},
            .app, .pred => |ap| try stack.appendSlice(a, self.args(ap)),
            .eq => |p| {
                try stack.append(a, p.lhs);
                try stack.append(a, p.rhs);
            },
            .not => |t| try stack.append(a, t),
            .bin => |b| {
                try stack.append(a, b.lhs);
                try stack.append(a, b.rhs);
            },
            .quant => |q| try stack.append(a, q.body),
        }
    }

    /// Does fvar `name` occur (free) anywhere in `id`? (eigenvariable check.) Iterative work-stack
    /// (was native recursion) — a pathologically deep term can no longer overflow the C stack. The
    /// stack is INLINE up to `inline_stack` frames, spilling to `self.gpa` (reclaimed on return)
    /// only for a deeper term. A bvar never matches (a free var is an fvar); alloc-free otherwise.
    pub fn occursFree(self: *const Pool, id: TermId, name: StrId) bool {
        var fb = std.heap.stackFallback(inline_stack * @sizeOf(TermId), self.gpa);
        const a = fb.get();
        var stack: std.ArrayList(TermId) = .empty;
        defer stack.deinit(a);
        stack.append(a, id) catch return true; // OOM: conservatively assume it occurs (sound: an
        // eigenvar check that over-reports "occurs" only ever REJECTS a step, never accepts one)
        while (stack.pop()) |cur| {
            const node = self.get(cur);
            switch (node) {
                .fvar => |v| if (v.name == name) return true,
                else => self.pushChildren(&stack, a, node) catch return true,
            }
        }
        return false;
    }

    /// Is `id` LOCALLY CLOSED — no loose bound variable (every `bvar` sits under enough
    /// binders)? Iterative work-stack over (node, binders-passed) pairs.
    pub fn isLocallyClosed(self: *const Pool, id: TermId) bool {
        var fb = std.heap.stackFallback(inline_stack * @sizeOf(struct { TermId, u16 }), self.gpa);
        const a = fb.get();
        var stack: std.ArrayList(struct { TermId, u16 }) = .empty;
        defer stack.deinit(a);
        stack.append(a, .{ id, 0 }) catch return false; // OOM: conservatively "not closed"
        while (stack.pop()) |f| {
            const node = self.get(f[0]);
            switch (node) {
                .bvar => |i| if (i >= f[1]) return false,
                .fvar => {},
                .app, .pred => |ap| for (ap.args) |x| stack.append(a, .{ x, f[1] }) catch return false,
                .eq => |p| {
                    stack.append(a, .{ p.lhs, f[1] }) catch return false;
                    stack.append(a, .{ p.rhs, f[1] }) catch return false;
                },
                .not => |t| stack.append(a, .{ t, f[1] }) catch return false,
                .bin => |b| {
                    stack.append(a, .{ b.lhs, f[1] }) catch return false;
                    stack.append(a, .{ b.rhs, f[1] }) catch return false;
                },
                .quant => |q| stack.append(a, .{ q.body, f[1] + 1 }) catch return false,
            }
        }
        return true;
    }

    /// Does any function/predicate application in `id` use a symbol whose
    /// declared name is `name`? (Used by the named-theory contract to detect a
    /// goal referencing an arithmetic symbol the theory failed to provide.)
    /// `EnvT` is duck-typed to avoid a term->env import cycle: it needs
    /// `sym(SymId) -> struct { name: StrId, ... }`.
    pub fn usesSymNamed(self: *const Pool, env: anytype, name: StrId, id: TermId) bool {
        var fb = std.heap.stackFallback(inline_stack * @sizeOf(TermId), self.gpa);
        const a = fb.get();
        var stack: std.ArrayList(TermId) = .empty;
        defer stack.deinit(a);
        stack.append(a, id) catch return true; // OOM: conservatively "uses" (the named-theory
        // contract only DIAGNOSES a used-but-unprovided symbol; over-reporting can't accept a bad proof)
        while (stack.pop()) |cur| {
            const node = self.get(cur);
            switch (node) {
                .app, .pred => |ap| if (env.sym(ap.sym).name == name) return true,
                else => {},
            }
            self.pushChildren(&stack, a, node) catch return true;
        }
        return false;
    }

    /// Alpha-equivalence: structural equality ignoring quantifier name hints
    /// (bound variables are indices, so hints carry no meaning).
    pub fn alphaEq(self: *const Pool, a: TermId, b: TermId) bool {
        // iterative parallel two-tree walk (was native recursion): a work-stack of `(x, y)` pairs
        // that must ALL match (a conjunction — stack order is irrelevant). At each pair: same tag,
        // matching node scalars, then push the child pairs. A mismatch short-circuits false. INLINE
        // up to `inline_stack` pairs, spilling to `self.gpa` only for a deeper term.
        var fb = std.heap.stackFallback(inline_stack * @sizeOf([2]TermId), self.gpa);
        const al = fb.get();
        var stack: std.ArrayList([2]TermId) = .empty;
        defer stack.deinit(al);
        stack.append(al, .{ a, b }) catch return false; // OOM: conservatively "not equal" (a
        // failed alphaEq only ever REJECTS a claim — sound to under-report equality)
        while (stack.pop()) |pair| {
            const x = pair[0];
            const y = pair[1];
            if (x == y) continue;
            const nx = self.get(x);
            const ny = self.get(y);
            if (std.meta.activeTag(nx) != std.meta.activeTag(ny)) return false;
            const ok = switch (nx) {
                .bvar => |i| i == ny.bvar,
                .fvar => |v| v.name == ny.fvar.name and v.sort == ny.fvar.sort,
                .app => |p| self.pushAppPairs(&stack, al, p, ny.app) catch return false,
                .pred => |p| self.pushAppPairs(&stack, al, p, ny.pred) catch return false,
                .eq => |p| blk: {
                    stack.append(al, .{ p.lhs, ny.eq.lhs }) catch return false;
                    stack.append(al, .{ p.rhs, ny.eq.rhs }) catch return false;
                    break :blk true;
                },
                .not => |t| blk: {
                    stack.append(al, .{ t, ny.not }) catch return false;
                    break :blk true;
                },
                .bin => |p| blk: {
                    if (p.op != ny.bin.op) break :blk false;
                    stack.append(al, .{ p.lhs, ny.bin.lhs }) catch return false;
                    stack.append(al, .{ p.rhs, ny.bin.rhs }) catch return false;
                    break :blk true;
                },
                .quant => |q| blk: {
                    if (q.q != ny.quant.q or q.sort != ny.quant.sort) break :blk false; // hint ignored
                    stack.append(al, .{ q.body, ny.quant.body }) catch return false;
                    break :blk true;
                },
            };
            if (!ok) return false;
        }
        return true;
    }

    /// alphaEq helper: two apps match iff same sym + arity; push their arg pairs onto the frontier.
    /// Returns false (no push) on a sym/arity mismatch. May allocate (`stack` spill).
    fn pushAppPairs(self: *const Pool, stack: *std.ArrayList([2]TermId), al: std.mem.Allocator, x: Node.App, y: Node.App) Allocator.Error!bool {
        if (x.sym != y.sym or x.args.len != y.args.len) return false;
        for (self.args(x), self.args(y)) |ax, ay| try stack.append(al, .{ ax, ay });
        return true;
    }

    /// A total structural order over terms, consistent with alphaEq
    /// (alpha-equal terms compare `.eq`; quantifier hints ignored). Used to
    /// canonicalize AC-rearranged sums: both sides sort their summands the
    /// same way iff the multisets match. Only totality and consistency
    /// matter for soundness — the certificate is kernel-checked, so a
    /// mis-order can only fail to join, never prove a falsehood.
    /// `ip` supplies the NAMES the order compares: a symbol or sort by `(name bytes, source
    /// offset)`, an fvar by its name bytes. Interned indices follow the demand schedule, so an
    /// order over them makes two runs sort one sum differently and cite different laws
    /// (`addNegLeft` in one, `addNegRight` in the next). Pass null only for a pool whose ids
    /// were never interned (unit tests): it orders by raw index.
    pub fn termOrder(self: *const Pool, ip: ?*const InternPool, a: TermId, b: TermId) std.math.Order {
        // iterative lexicographic compare (was native recursion). The result is the FIRST non-`.eq`
        // comparison in a fixed order (a scalar-then-children-left-to-right walk), so ORDER MATTERS:
        // sub-comparisons are pushed onto a LIFO stack in REVERSE so they pop in the intended order.
        // Each pair, when reached, first compares its node's scalars (tag/op/sort/…); a difference
        // returns immediately; else its child pairs are pushed (reversed). INLINE up to
        // `inline_stack` pairs, spilling to `self.gpa` only for a deeper term.
        var fb = std.heap.stackFallback(inline_stack * @sizeOf([2]TermId), self.gpa);
        const al = fb.get();
        var stack: std.ArrayList([2]TermId) = .empty;
        defer stack.deinit(al);
        // OOM anywhere → conservatively `.eq` (soundness-neutral: termOrder only canonicalizes
        // AC-rearranged sums; a mis-order can fail to join, never prove a falsehood — see doc above).
        stack.append(al, .{ a, b }) catch return .eq;
        while (stack.pop()) |pair| {
            const x = pair[0];
            const y = pair[1];
            if (x == y) continue;
            const nx = self.get(x);
            const ny = self.get(y);
            const tx = @intFromEnum(std.meta.activeTag(nx));
            const ty = @intFromEnum(std.meta.activeTag(ny));
            if (tx != ty) return std.math.order(tx, ty);
            const leaf: ?std.math.Order = switch (nx) {
                .bvar => |i| nonEq(std.math.order(i, ny.bvar)),
                .fvar => |v| nonEq(orderString(ip, v.name, ny.fvar.name)) orelse
                    nonEq(orderItem(ip, @intFromEnum(v.sort), @intFromEnum(ny.fvar.sort))),
                .app => |p| nonEq(self.pushOrderApp(ip, &stack, al, p, ny.app) catch return .eq),
                .pred => |p| nonEq(self.pushOrderApp(ip, &stack, al, p, ny.pred) catch return .eq),
                .not => |t| blk: {
                    stack.append(al, .{ t, ny.not }) catch return .eq;
                    break :blk null;
                },
                .eq => |p| blk: {
                    // rhs pushed first so lhs (deeper on stack top) pops + compares FIRST.
                    stack.append(al, .{ p.rhs, ny.eq.rhs }) catch return .eq;
                    stack.append(al, .{ p.lhs, ny.eq.lhs }) catch return .eq;
                    break :blk null;
                },
                .bin => |p| blk: {
                    if (nonEq(std.math.order(@intFromEnum(p.op), @intFromEnum(ny.bin.op)))) |o| break :blk o;
                    stack.append(al, .{ p.rhs, ny.bin.rhs }) catch return .eq;
                    stack.append(al, .{ p.lhs, ny.bin.lhs }) catch return .eq;
                    break :blk null;
                },
                .quant => |q| blk: {
                    if (nonEq(std.math.order(@intFromEnum(q.q), @intFromEnum(ny.quant.q)))) |o| break :blk o;
                    if (nonEq(orderItem(ip, @intFromEnum(q.sort), @intFromEnum(ny.quant.sort)))) |o| break :blk o;
                    stack.append(al, .{ q.body, ny.quant.body }) catch return .eq; // hint ignored
                    break :blk null;
                },
            };
            if (leaf) |o| return o; // first difference wins
        }
        return .eq;
    }

    /// termOrder on two interned Items (a symbol or a sort): by name bytes, then source offset, so
    /// the result does not depend on the order they were interned in. The index breaks a tie only
    /// between two same-named Items at one offset of different files, or for unnamed slots.
    fn orderItem(ip: ?*const InternPool, a: u32, b: u32) std.math.Order {
        if (a == b) return .eq;
        if (ip) |pool| {
            const x: InternPool.Index = @enumFromInt(a);
            const y: InternPool.Index = @enumFromInt(b);
            if (pool.isNamedItem(x) and pool.isNamedItem(y)) {
                const by_name = std.mem.order(u8, pool.stringBytes(pool.nameOf(x)), pool.stringBytes(pool.nameOf(y)));
                if (by_name != .eq) return by_name;
                const by_loc = std.math.order(pool.locOf(x), pool.locOf(y));
                if (by_loc != .eq) return by_loc;
            }
        }
        return std.math.order(a, b);
    }

    /// termOrder on two interned strings: by their bytes (an equal-bytes pair is one StrId).
    fn orderString(ip: ?*const InternPool, a: StrId, b: StrId) std.math.Order {
        if (a == b) return .eq;
        if (ip) |pool| return std.mem.order(u8, pool.stringBytes(a), pool.stringBytes(b));
        return std.math.order(@intFromEnum(a), @intFromEnum(b));
    }

    /// `null` iff the order is `.eq`; used to "keep looking" on a tie.
    fn nonEq(o: std.math.Order) ?std.math.Order {
        return if (o == .eq) null else o;
    }

    /// termOrder helper: compare two apps' sym then arity; on a tie push their arg pairs (reversed,
    /// so arg 0 compares first) and return `.eq` (keep looking). Returns the sym/arity difference else.
    fn pushOrderApp(self: *const Pool, ip: ?*const InternPool, stack: *std.ArrayList([2]TermId), al: std.mem.Allocator, x: Node.App, y: Node.App) Allocator.Error!std.math.Order {
        const sym = orderItem(ip, @intFromEnum(x.sym), @intFromEnum(y.sym));
        if (sym != .eq) return sym;
        const len = std.math.order(x.args.len, y.args.len);
        if (len != .eq) return len;
        const xs = self.args(x);
        const ys = self.args(y);
        var i: usize = xs.len;
        while (i > 0) { // push reversed: arg 0 ends on top, compares first
            i -= 1;
            try stack.append(al, .{ xs[i], ys[i] });
        }
        return .eq;
    }

    /// The direct children of a node as TermIds, into `buf` (an app/pred can have many; the
    /// fixed forms fit in 2). Snapshots app args (they alias `extra`, which a rebuild grows —
    /// the stale-slice trap). Returns the child slice. Leaves return an empty slice.
    fn childrenOf(self: *const Pool, node: Node, buf: *std.ArrayList(TermId), a: std.mem.Allocator) Allocator.Error![]const TermId {
        const base = buf.items.len;
        switch (node) {
            .bvar, .fvar => {},
            .app, .pred => |ap| try buf.appendSlice(a, self.args(ap)),
            .eq => |p| try buf.appendSlice(a, &.{ p.lhs, p.rhs }),
            .not => |t| try buf.append(a, t),
            .bin => |b| try buf.appendSlice(a, &.{ b.lhs, b.rhs }),
            .quant => |q| try buf.append(a, q.body),
        }
        return buf.items[base..];
    }

    /// ITERATIVE POST-ORDER REBUILD engine (replaces the native recursion in walk/rewriteAll/
    /// remapFormula — a pathologically deep term can no longer overflow the C stack). Drives a
    /// two-color explicit stack: a node is first EXPANDED (its children pushed, deeper), then on
    /// its second pop REBUILT from the children results already on a result stack. `depth` = de
    /// Bruijn binders passed (incremented into a quant body). The comptime `Visitor` supplies the
    /// transform via two methods (duck-typed):
    ///   - `leaf(pool, id, node, depth) !?TermId` — a result for a bvar/fvar (or any node it wants
    ///     to short-circuit WITHOUT descending, e.g. rewriteAll's whole-node match / remap's fvar);
    ///     null = descend + rebuild normally.
    ///   - `rebuild(pool, id, node, depth, kids) !TermId` — reassemble an interior node from its
    ///     rebuilt children `kids` (same order as `childrenOf`); owns sharing / symbol-remap /
    ///     guard-injection. Only called for nodes `leaf` returned null on.
    /// Scratch (the two stacks + child snapshots) lives in a GPA-backed arena, reclaimed on return.
    fn rebuildWalk(self: *Pool, root: TermId, visitor: anytype) Allocator.Error!TermId {
        var scratch = scratch_arenas.borrow();
        defer scratch.release();
        const a = scratch.allocator();

        const Frame = struct { id: TermId, depth: u16, expanded: bool };
        var work: std.ArrayList(Frame) = .empty;
        var results: std.ArrayList(TermId) = .empty; // rebuilt ids, consumed by parents
        var kidbuf: std.ArrayList(TermId) = .empty; // child-id snapshots (reused per expand)

        try work.append(a, .{ .id = root, .depth = 0, .expanded = false });
        while (work.pop()) |f| {
            const node = self.get(f.id);
            if (!f.expanded) {
                if (try visitor.leaf(self, f.id, node, f.depth)) |r| {
                    try results.append(a, r);
                    continue;
                }
                // re-push EXPANDED (rebuilt after its children), then push children deeper.
                try work.append(a, .{ .id = f.id, .depth = f.depth, .expanded = true });
                const child_depth = f.depth + @as(u16, if (node == .quant) 1 else 0);
                kidbuf.clearRetainingCapacity();
                const kids = try self.childrenOf(node, &kidbuf, a);
                // push in REVERSE so child 0 is processed first → its result lands first on
                // `results` (parents read kids in original order).
                var i: usize = kids.len;
                while (i > 0) {
                    i -= 1;
                    try work.append(a, .{ .id = kids[i], .depth = child_depth, .expanded = false });
                }
            } else {
                // children results are the top `n` of `results` (in order). Rebuild, replace them.
                const n = childArity(node);
                const kids = results.items[results.items.len - n ..];
                const rebuilt = try visitor.rebuild(self, f.id, node, f.depth, kids);
                results.items.len -= n;
                try results.append(a, rebuilt);
            }
        }
        return results.items[0];
    }

    /// How many direct children a node has (matches `childrenOf`).
    fn childArity(node: Node) usize {
        return switch (node) {
            .bvar, .fvar => 0,
            .app, .pred => |ap| ap.args.len,
            .not, .quant => 1,
            .eq, .bin => 2,
        };
    }

    /// Shared traversal for close/open/substFvar. Returns the original id when nothing changed
    /// underneath (keeps the pool small via sharing). Iterative (see `rebuildWalk`).
    fn walk(self: *Pool, id: TermId, t: Transform, depth: u16) Allocator.Error!TermId {
        std.debug.assert(depth == 0); // public entry points always start at binder depth 0
        return self.rebuildWalk(id, WalkVisitor{ .t = t });
    }

    /// `walk`'s transform as a `rebuildWalk` visitor: leaf handling for bvar/fvar per the
    /// Transform; interior nodes rebuilt with structure-sharing (unchanged children → original id).
    const WalkVisitor = struct {
        t: Transform,

        fn leaf(v: WalkVisitor, pool: *Pool, id: TermId, node: Node, depth: u16) Allocator.Error!?TermId {
            switch (node) {
                .bvar => |i| return switch (v.t) {
                    .open => |u| if (i == depth) u else id, // replacement locally closed → no shift
                    else => id,
                },
                .fvar => |fv| return switch (v.t) {
                    .close => |name| if (fv.name == name) try pool.add(.{ .bvar = depth }) else id,
                    .subst_fvar => |s| if (fv.name == s.name) s.term else id,
                    .open => id,
                },
                else => return null, // interior: descend + rebuild
            }
        }

        fn rebuild(_: WalkVisitor, pool: *Pool, id: TermId, node: Node, _: u16, kids: []const TermId) Allocator.Error!TermId {
            switch (node) {
                .app, .pred => |ap| {
                    var changed = false;
                    for (kids, pool.args(ap)) |k, old| {
                        if (k != old) changed = true;
                    }
                    if (!changed) return id;
                    return pool.addApp(if (node == .app) .app else .pred, ap.sym, kids);
                },
                .eq => |p| {
                    if (kids[0] == p.lhs and kids[1] == p.rhs) return id;
                    return pool.add(.{ .eq = .{ .lhs = kids[0], .rhs = kids[1] } });
                },
                .not => |inner| {
                    if (kids[0] == inner) return id;
                    return pool.add(.{ .not = kids[0] });
                },
                .bin => |b| {
                    if (kids[0] == b.lhs and kids[1] == b.rhs) return id;
                    return pool.add(.{ .bin = .{ .op = b.op, .lhs = kids[0], .rhs = kids[1] } });
                },
                .quant => |q| {
                    if (kids[0] == q.body) return id;
                    return pool.add(.{ .quant = .{ .q = q.q, .sort = q.sort, .hint = q.hint, .body = kids[0] } });
                },
                .bvar, .fvar => unreachable, // handled by leaf
            }
        }
    };

    /// A structure-interpretation mapping for `remapFormula`: rewrite each
    /// SortId and SymId of a source theory to its image in the target. The maps
    /// are small association lists (a theory's primitives: a carrier + a few
    /// ops), looked up linearly. An entry absent from a map is left unchanged
    /// (sorts/syms the mapping doesn't mention — e.g. `Prop`, shared builtins —
    /// pass through). `guard`, when set, relativizes: every quantifier over the
    /// mapped `carrier` sort gets its body wrapped `guard(x) -> body`.
    pub const Remap = struct {
        pub const SortPair = struct { from: SortId, to: SortId };
        pub const SymPair = struct { from: SymId, to: SymId };
        pub const Guard = struct { pred: SymId, carrier: SortId };
        /// a source symbol whose model TARGET is a `macro` (transparent) symbol:
        /// the remap replaces the source application not with an application of the
        /// target symbol (which would leave a dangling `DEFINED` name) but with the
        /// target's BODY, expanded. `from` is the source SymId; `body` its target
        /// macro's stored term. (Current macros are nullary — no arg substitution.)
        pub const Expand = struct { from: SymId, body: TermId };

        sorts: []const SortPair,
        syms: []const SymPair,
        /// carrier-guard relativization (guarded models); null = unguarded
        guard: ?Guard = null,
        /// source symbols whose target is a transparent macro — expanded to `body`
        expands: []const Expand = &.{},

        pub fn sort(self: Remap, s: SortId) SortId {
            for (self.sorts) |m| if (m.from == s) return m.to;
            return s;
        }
        pub fn sym(self: Remap, s: SymId) SymId {
            for (self.syms) |m| if (m.from == s) return m.to;
            return s;
        }
        /// If source symbol `s`'s target is a transparent macro, its expanded body.
        pub fn expansionOf(self: Remap, s: SymId) ?TermId {
            for (self.expands) |e| if (e.from == s) return e.body;
            return null;
        }

        fn hasSortFrom(self: Remap, s: SortId) bool {
            for (self.sorts) |m| if (m.from == s) return true;
            return false;
        }
        fn hasSymFrom(self: Remap, s: SymId) bool {
            for (self.syms) |m| if (m.from == s) return true;
            return false;
        }

        /// Does `formula` mention any sort or symbol this remap substitutes?
        /// ("Is it affected by the substitution?")
        ///
        /// UNUSED — nothing calls this (`grep '.affects('` finds only this definition).
        /// The citation rule it was written for is enforced instead by `applyModel`'s
        /// universe fixpoint: an un-overloaded entity remaps to ITSELF, so citing an
        /// undischarged abstract axiom fails by statement mismatch rather than by an
        /// explicit affected-ness test. Delete this, or wire it in to get the better
        /// diagnostic. See design/model-design.md.
        pub fn affects(self: Remap, pool: *const Pool, formula: TermId) bool {
            // iterative single-tree predicate (was native recursion) — depth-safe. A node "affects"
            // if it mentions a mapped sort (fvar sort, quant sort) or a mapped sym (app/pred head).
            var fb = std.heap.stackFallback(inline_stack * @sizeOf(TermId), pool.gpa);
            const a = fb.get();
            var stack: std.ArrayList(TermId) = .empty;
            defer stack.deinit(a);
            stack.append(a, formula) catch return true; // OOM: conservatively "affected"
            while (stack.pop()) |cur| {
                const node = pool.get(cur);
                switch (node) {
                    .fvar => |v| if (self.hasSortFrom(v.sort)) return true,
                    .app, .pred => |ap| if (self.hasSymFrom(ap.sym)) return true,
                    .quant => |q| if (self.hasSortFrom(q.sort)) return true,
                    else => {},
                }
                pool.pushChildren(&stack, a, node) catch return true;
            }
            return false;
        }
    };

    /// Rewrite a source-theory formula through a structure interpretation
    /// (`Remap`): substitute every SortId and SymId to its image, and — for a
    /// guarded model — inject `guard(x) ->` at each quantifier over the mapped
    /// carrier. Locally-nameless representation makes this capture-free: binder
    /// STRUCTURE (de Bruijn indices, nesting) is preserved exactly; only the
    /// sorts/syms decorating it change. This is the `model` transfer engine —
    /// run OUT (remap a source theorem to the target goal) and IN (remap a
    /// source axiom to check the discharging local fact). See design/model-design.md.
    ///
    /// NOTE the `carrier` in `guard` is the SOURCE sort (pre-remap): the guard
    /// fires on a `quant` whose (source) sort is the carrier, so we test before
    /// substituting. The injected `guard(bvar 0)` references the just-bound
    /// variable; because we inject INSIDE the quantifier body the de Bruijn
    /// index 0 is correct (innermost binder).
    pub fn remapFormula(self: *Pool, id: TermId, remap: Remap) Allocator.Error!TermId {
        return self.rebuildWalk(id, RemapVisitor{ .remap = remap });
    }

    /// `remapFormula` as a `rebuildWalk` visitor. `leaf`: bvar identity; fvar → sort-remapped;
    /// an app/pred whose sym has a macro TARGET short-circuits to the expanded body (NO descent —
    /// current macros are nullary). `rebuild`: sym-remap app/pred, rebuild the fixed forms, and at
    /// a quant over the (source) carrier inject the guard `guard(bvar 0) -> body` (`∀`, implication)
    /// / `guard(bvar 0) and body` (`∃`, conjunction) INSIDE the binder — de Bruijn 0 is the just-
    /// bound var. Does NOT preserve sharing (matches the original: always builds fresh).
    const RemapVisitor = struct {
        remap: Remap,

        fn leaf(v: RemapVisitor, pool: *Pool, id: TermId, node: Node, _: u16) Allocator.Error!?TermId {
            switch (node) {
                .bvar => return id,
                .fvar => |fv| {
                    const s = v.remap.sort(fv.sort);
                    return if (s == fv.sort) id else try pool.add(.{ .fvar = .{ .name = fv.name, .sort = s } });
                },
                .app, .pred => |ap| {
                    // a source sym whose target is a transparent macro expands to its body
                    // (nullary → no arg substitution); replaces the app WITHOUT descending.
                    if (v.remap.expansionOf(ap.sym)) |body| return body;
                    return null; // ordinary app: descend + rebuild (sym-remapped there)
                },
                else => return null,
            }
        }

        fn rebuild(v: RemapVisitor, pool: *Pool, _: TermId, node: Node, _: u16, kids: []const TermId) Allocator.Error!TermId {
            switch (node) {
                .app => return pool.addApp(.app, v.remap.sym(node.app.sym), kids),
                .pred => return pool.addApp(.pred, v.remap.sym(node.pred.sym), kids),
                .eq => return pool.add(.{ .eq = .{ .lhs = kids[0], .rhs = kids[1] } }),
                .not => return pool.add(.{ .not = kids[0] }),
                .bin => |b| return pool.add(.{ .bin = .{ .op = b.op, .lhs = kids[0], .rhs = kids[1] } }),
                .quant => |q| {
                    var body = kids[0];
                    if (v.remap.guard) |g| if (q.sort == g.carrier) {
                        const bound = try pool.add(.{ .bvar = 0 });
                        const guard_app = try pool.addApp(.pred, g.pred, &.{bound});
                        const connective: BinOp = switch (q.q) {
                            .forall => .implies,
                            .exists => .and_op,
                        };
                        body = try pool.add(.{ .bin = .{ .op = connective, .lhs = guard_app, .rhs = body } });
                    };
                    return pool.add(.{ .quant = .{ .q = q.q, .sort = v.remap.sort(q.sort), .hint = q.hint, .body = body } });
                },
                .bvar, .fvar => unreachable,
            }
        }
    };

    // === DURABLE serialization: scratchpad <-> InternPool `extra` ===================
    //
    // Terms are NOT interned Items (2b4m is explicit — no term dedup). A DURABLE term (a
    // fact's formula, a callable's guard, a macro's body) lives as a SELF-CONTAINED u32
    // run in the InternPool's `extra`; this Pool is the per-task SCRATCHPAD where terms are
    // constructed (TermId = index into `nodes`). `reify` serializes a scratchpad term into
    // `extra`; `copyIn` rebuilds a durable term into fresh scratchpad nodes. The calculus
    // (walk/alphaEq/…) only ever runs on the scratchpad TermId form.
    //
    // RUN FORMAT — `[word_count, ...payload...]`. Payload is a POST-ORDER sequence of nodes
    // (children before parents), so a child ref is a back-reference to an earlier node's
    // LOCAL index (0-based within the payload). The ROOT is the last node. Each node is a
    // variable-width u32 group headed by a tag (values match `Node`'s field order):
    //   bvar  [0, debruijn]
    //   fvar  [1, name:Index, sort:Index]
    //   app   [2, sym:Index, argc, argloc0, …]     (arglocN = local node index)
    //   pred  [3, sym:Index, argc, argloc0, …]
    //   eq    [4, lhs_loc, rhs_loc]
    //   not   [5, operand_loc]
    //   bin   [6, op, lhs_loc, rhs_loc]
    //   quant [7, q, sort:Index, hint:Index, body_loc]
    // Index-typed fields are DURABLE pool Indexes (interned strings/sorts/syms); child
    // positions are LOCAL back-refs. No dedup, no sharing across runs (each durable term is
    // owned by exactly one entity), so an inlined run makes reify/copyIn a linear splice.

    const TermTag = enum(u32) { bvar, fvar, app, pred, eq, not, bin, quant };

    /// Mutable state threaded through the post-order reify DFS.
    const Reifier = struct {
        pool: *const Pool,
        arena: Allocator,
        words: std.ArrayList(u32) = .empty, // the payload (node groups, post-order)
        next_ordinal: u32 = 0, // next node's LOCAL index (0-based by appearance)
        seen: std.AutoHashMapUnmanaged(TermId, u32) = .empty, // TermId -> its local ordinal

        /// Emit `id`'s subtree post-order (children before parents); return `id`'s LOCAL node
        /// ordinal. A repeated scratchpad TermId is emitted once (shared within this run, via
        /// `seen`). ITERATIVE (was native recursion): a two-color explicit stack — a node is first
        /// EXPANDED (children pushed, deeper) then on its second pop EMITTED (children already
        /// emitted → their ordinals are in `seen`). Depth-safe for a pathologically deep term.
        fn go(r: *Reifier, root: TermId) Allocator.Error!u32 {
            const Frame = struct { id: TermId, expanded: bool };
            var work: std.ArrayList(Frame) = .empty;
            try work.append(r.arena, .{ .id = root, .expanded = false });
            while (work.pop()) |f| {
                if (r.seen.contains(f.id)) continue; // already emitted (shared subterm)
                const node = r.pool.get(f.id);
                if (!f.expanded) {
                    // leaves emit immediately (no children); interior nodes re-push EXPANDED then
                    // push their children (reversed → child 0 emitted first, matching the recursion).
                    switch (node) {
                        .bvar => |b| {
                            try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.bvar), b });
                            continue;
                        },
                        .fvar => |v| {
                            try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.fvar), @intFromEnum(v.name), @intFromEnum(v.sort) });
                            continue;
                        },
                        else => {},
                    }
                    try work.append(r.arena, .{ .id = f.id, .expanded = true });
                    var kidbuf: std.ArrayList(TermId) = .empty;
                    const kids = try r.pool.childrenOf(node, &kidbuf, r.arena);
                    var i: usize = kids.len;
                    while (i > 0) {
                        i -= 1;
                        try work.append(r.arena, .{ .id = kids[i], .expanded = false });
                    }
                } else {
                    // children are emitted; read their ordinals from `seen` (present by construction).
                    switch (node) {
                        .not => |t| try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.not), r.seen.get(t).? }),
                        .eq => |p| try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.eq), r.seen.get(p.lhs).?, r.seen.get(p.rhs).? }),
                        .bin => |b| try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.bin), @intFromEnum(b.op), r.seen.get(b.lhs).?, r.seen.get(b.rhs).? }),
                        .quant => |q| try r.emitSeen(f.id, &.{ @intFromEnum(TermTag.quant), @intFromEnum(q.q), @intFromEnum(q.sort), @intFromEnum(q.hint), r.seen.get(q.body).? }),
                        .app, .pred => |a| {
                            const tag: TermTag = if (node == .app) .app else .pred;
                            const arg_ids = r.pool.args(a);
                            var group: std.ArrayList(u32) = .empty;
                            try group.append(r.arena, @intFromEnum(tag));
                            try group.append(r.arena, @intFromEnum(a.sym));
                            try group.append(r.arena, @intCast(arg_ids.len));
                            for (arg_ids) |arg| try group.append(r.arena, r.seen.get(arg).?);
                            try r.emitSeen(f.id, group.items);
                        },
                        .bvar, .fvar => unreachable, // emitted on the unexpanded pop
                    }
                }
            }
            return r.seen.get(root).?;
        }

        /// Emit a node group + record `id`'s local ordinal in `seen` (its position in the run).
        fn emitSeen(r: *Reifier, id: TermId, group: []const u32) Allocator.Error!void {
            const ord = r.next_ordinal;
            try r.words.appendSlice(r.arena, group);
            r.next_ordinal += 1;
            try r.seen.put(r.arena, id, ord);
        }
    };

    /// Serialize scratchpad term `id` into `ip`'s `extra` as a self-contained run; return
    /// the run's start offset. A pool WRITE — the caller must hold `ip`'s write-mutex.
    /// Run = `[word_count, ...post-order node groups...]`.
    pub fn reify(self: *const Pool, id: TermId, ip: *InternPool) Allocator.Error!u32 {
        // Everything here is SCRATCH: `appendExtraRun` copies the finished run into `extra`, so
        // the work stack, the `seen` map, the child buffers and the run itself die on return.
        // On the interner's arena they never did — ~236 MB over `check std --library`.
        var scratch = scratch_arenas.borrow();
        defer scratch.release();
        var r: Reifier = .{ .pool = self, .arena = scratch.allocator() };
        _ = try r.go(id);
        var run: std.ArrayList(u32) = .empty;
        try run.append(r.arena, @intCast(r.words.items.len));
        try run.appendSlice(r.arena, r.words.items);
        return ip.appendExtraRun(run.items);
    }

    /// Rebuild a durable term (serialized at `off` in `ip.extra`) into THIS scratchpad;
    /// return the root's fresh `TermId`. Walks the payload node-by-node (post-order, so a
    /// child ordinal always resolves to an already-built TermId); the LAST node is the root.
    pub fn copyIn(self: *Pool, ip: *const InternPool, off: u32) Allocator.Error!TermId {
        const word_count = ip.extraRunLen(off);
        const payload = ip.extraRun(off + 1, word_count);
        // ordinal -> rebuilt scratchpad TermId (grows as we walk; capacity = node count is
        // unknown up-front, so use a dynamic list).
        var built: std.ArrayList(TermId) = .empty;
        var i: usize = 0;
        while (i < payload.len) {
            const tag: TermTag = @enumFromInt(payload[i]);
            const id: TermId = switch (tag) {
                .bvar => blk: {
                    const b: u16 = @intCast(payload[i + 1]);
                    i += 2;
                    break :blk try self.add(.{ .bvar = b });
                },
                .fvar => blk: {
                    const name: StrId = @enumFromInt(payload[i + 1]);
                    const sort: SortId = @enumFromInt(payload[i + 2]);
                    i += 3;
                    break :blk try self.add(.{ .fvar = .{ .name = name, .sort = sort } });
                },
                .not => blk: {
                    const c = built.items[payload[i + 1]];
                    i += 2;
                    break :blk try self.add(.{ .not = c });
                },
                .eq => blk: {
                    const l = built.items[payload[i + 1]];
                    const rr = built.items[payload[i + 2]];
                    i += 3;
                    break :blk try self.add(.{ .eq = .{ .lhs = l, .rhs = rr } });
                },
                .bin => blk: {
                    const op: BinOp = @enumFromInt(payload[i + 1]);
                    const l = built.items[payload[i + 2]];
                    const rr = built.items[payload[i + 3]];
                    i += 4;
                    break :blk try self.add(.{ .bin = .{ .op = op, .lhs = l, .rhs = rr } });
                },
                .quant => blk: {
                    const q: Quantifier = @enumFromInt(payload[i + 1]);
                    const sort: SortId = @enumFromInt(payload[i + 2]);
                    const hint: StrId = @enumFromInt(payload[i + 3]);
                    const body = built.items[payload[i + 4]];
                    i += 5;
                    break :blk try self.add(.{ .quant = .{ .q = q, .sort = sort, .hint = hint, .body = body } });
                },
                .app, .pred => blk: {
                    const sym: SymId = @enumFromInt(payload[i + 1]);
                    const argc = payload[i + 2];
                    const args_buf = try self.arena.alloc(TermId, argc);
                    for (args_buf, 0..) |*out, j| out.* = built.items[payload[i + 3 + j]];
                    i += 3 + argc;
                    break :blk try self.addApp(if (tag == .app) .app else .pred, sym, args_buf);
                },
            };
            try built.append(self.arena, id);
        }
        return built.items[built.items.len - 1]; // root = last node (post-order)
    }
};

// --- tests ---

const testing = std.testing;

const nat: SortId = @enumFromInt(1);
fn sid(n: u32) StrId {
    return @enumFromInt(n);
}
fn tsym(n: u32) SymId {
    return @enumFromInt(n);
}

test "close/open round-trip" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // x = x  with x free
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const x_eq_x = try p.add(.{ .eq = .{ .lhs = x, .rhs = x } });

    // close over x: bvar0 = bvar0
    const body = try p.close(x_eq_x, sid(1));
    const b0 = p.get(body).eq;
    try testing.expectEqual(Node{ .bvar = 0 }, p.get(b0.lhs));

    // open with a fresh fvar y: y = y, alpha-equal to original modulo the name
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    const reopened = try p.open(body, y);
    const r = p.get(reopened).eq;
    try testing.expectEqual(sid(2), p.get(r.lhs).fvar.name);

    // open with x restores the original exactly
    const restored = try p.open(body, x);
    try testing.expect(p.alphaEq(restored, x_eq_x));
}

test "classic capture case: substituting y for x under a binder named y cannot capture" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // forall y: nat. x = y   (x free, y bound — hint says "y")
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const by = try p.add(.{ .bvar = 0 });
    const inner = try p.add(.{ .eq = .{ .lhs = x, .rhs = by } });
    const t = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(2), .body = inner } });

    // substitute the FREE variable y for x
    const y_free = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    const result = try p.substFvar(t, sid(1), y_free);

    // result must be: forall y'. y = y'  — i.e. fvar y NOT captured as bvar
    const rq = p.get(result).quant;
    const req = p.get(rq.body).eq;
    try testing.expectEqual(Node{ .fvar = .{ .name = sid(2), .sort = nat } }, p.get(req.lhs));
    try testing.expectEqual(Node{ .bvar = 0 }, p.get(req.rhs));
}

test "alphaEq ignores binder hints, distinguishes structure" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // forall n: nat. n = n   vs   forall m: nat. m = m   (different hints)
    const b0 = try p.add(.{ .bvar = 0 });
    const body = try p.add(.{ .eq = .{ .lhs = b0, .rhs = b0 } });
    const tn = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(1), .body = body } });
    const tm = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(2), .body = body } });
    try testing.expect(p.alphaEq(tn, tm));

    // exists n. n = n differs from forall n. n = n
    const te = try p.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = sid(1), .body = body } });
    try testing.expect(!p.alphaEq(tn, te));

    // different fvar names are NOT alpha-equal (free names are meaningful)
    const fx = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const fy = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    try testing.expect(!p.alphaEq(fx, fy));
}

test "occursFree sees through binders; open substitutes at correct depth" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // body of `forall a. exists b. f(a, x)`: bvar1 under two binders + free x
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const b1 = try p.add(.{ .bvar = 1 });
    const fx = try p.addApp(.app, tsym(1), &.{ b1, x });
    const feq = try p.add(.{ .eq = .{ .lhs = fx, .rhs = x } });
    const ex = try p.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = sid(3), .body = feq } });

    try testing.expect(p.occursFree(ex, sid(1)));
    try testing.expect(!p.occursFree(ex, sid(2)));

    // open the OUTER binder (bvar 1 inside `ex` since it sits under one quant):
    const z = try p.add(.{ .fvar = .{ .name = sid(4), .sort = nat } });
    const opened = try p.open(ex, z);
    const oq = p.get(opened).quant;
    const oeq = p.get(oq.body).eq;
    const oapp = p.get(oeq.lhs).app;
    try testing.expectEqual(Node{ .fvar = .{ .name = sid(4), .sort = nat } }, p.get(p.args(oapp)[0]));
    // x untouched
    try testing.expectEqual(Node{ .fvar = .{ .name = sid(1), .sort = nat } }, p.get(p.args(oapp)[1]));
}

test "hash-cons: the same node added twice is ONE id, and the pool does not grow" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    const x1 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const x2 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    try testing.expectEqual(x1, x2);
    const e1 = try p.add(.{ .eq = .{ .lhs = x1, .rhs = x1 } });
    const n = p.nodes.items.len;
    const e2 = try p.add(.{ .eq = .{ .lhs = x2, .rhs = x2 } });
    try testing.expectEqual(e1, e2);
    try testing.expectEqual(n, p.nodes.items.len);
    // a DIFFERENT node is a different id: another name, another sort, another node kind.
    try testing.expect(x1 != try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } }));
    try testing.expect(x1 != try p.add(.{ .fvar = .{ .name = sid(1), .sort = @enumFromInt(5) } }));
    try testing.expect(e1 != try p.add(.{ .not = e1 }));
}

test "hash-cons: addApp with the same symbol and args is ONE id, and the pool does not grow" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    const fxy1 = try p.addApp(.app, tsym(7), &.{ x, y });
    const n = p.nodes.items.len;
    const fxy2 = try p.addApp(.app, tsym(7), &.{ x, y });
    try testing.expectEqual(fxy1, fxy2);
    try testing.expectEqual(n, p.nodes.items.len);
    // arg ORDER, symbol, and app-vs-pred all distinguish.
    try testing.expect(fxy1 != try p.addApp(.app, tsym(7), &.{ y, x }));
    try testing.expect(fxy1 != try p.addApp(.app, tsym(8), &.{ x, y }));
    try testing.expect(fxy1 != try p.addApp(.pred, tsym(7), &.{ x, y }));
    // a compound built from canonical children is canonical too: the same term twice.
    const g1 = try p.addApp(.app, tsym(9), &.{fxy1});
    const g2 = try p.addApp(.app, tsym(9), &.{try p.addApp(.app, tsym(7), &.{ x, y })});
    try testing.expectEqual(g1, g2);
}

test "hash-cons: quantifiers differing only in their binder HINT are one id (the key agrees with alphaEq)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // `exists k; f(k)` written by the author vs the same body under a hygienically renamed
    // `k#7` from an expanded macro: alpha-equal, so ONE term.
    const b0 = try p.add(.{ .bvar = 0 });
    const fb = try p.addApp(.app, tsym(3), &.{b0});
    const ek = try p.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = sid(1), .body = fb } });
    const ek7 = try p.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = sid(77), .body = fb } });
    try testing.expectEqual(ek, ek7);
    // but the quantifier kind and the binder sort still distinguish.
    try testing.expect(ek != try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(1), .body = fb } }));
    try testing.expect(ek != try p.add(.{ .quant = .{ .q = .exists, .sort = @enumFromInt(5), .hint = sid(1), .body = fb } }));
}

test "hash-cons: open(close(t, x), x) is t ITSELF, and alphaEq is id equality on locally closed terms" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // t = forall n; f(n, x)   (x free)
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const b0 = try p.add(.{ .bvar = 0 });
    const body = try p.addApp(.app, tsym(3), &.{ b0, x });
    const t = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(2), .body = body } });
    // close over x then reopen at x: the substitution calculus canonicalizes through `add`, so the
    // round trip lands on the very same id — not merely an alpha-equal copy.
    const closed = try p.close(t, sid(1));
    const reopened = try p.open(closed, x);
    try testing.expectEqual(t, reopened);
    // the same term built along a different path (a fresh fvar node for x, a fresh body) is
    // the same id; a different term is not.
    const x_again = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const body_again = try p.addApp(.app, tsym(3), &.{ try p.add(.{ .bvar = 0 }), x_again });
    const t_again = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(99), .body = body_again } });
    try testing.expectEqual(t, t_again);
    try testing.expect(p.alphaEq(t, t_again));
    const y = try p.add(.{ .fvar = .{ .name = sid(5), .sort = nat } });
    const other = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(2), .body = try p.addApp(.app, tsym(3), &.{ b0, y }) } });
    try testing.expect(t != other);
    try testing.expect(!p.alphaEq(t, other));
}

test "unchanged subtrees share ids (no pool bloat)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const c = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    const t = try p.add(.{ .eq = .{ .lhs = x, .rhs = c } });

    const before = p.nodes.items.len;
    const unchanged = try p.substFvar(t, sid(9), x); // sid(9) doesn't occur
    try testing.expectEqual(t, unchanged);
    try testing.expectEqual(before, p.nodes.items.len);
}

test "termOrder: total, consistent with alphaEq, transitive" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    const z = try p.add(.{ .fvar = .{ .name = sid(3), .sort = nat } });
    // a second x built independently must compare .eq (consistency w/ alphaEq)
    const x2 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });

    try testing.expectEqual(std.math.Order.eq, p.termOrder(null, x, x2));
    try testing.expect(p.alphaEq(x, x2));
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, x, y));
    try testing.expectEqual(std.math.Order.gt, p.termOrder(null, y, x));
    // transitivity: x < y < z
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, y, z));
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, x, z));

    // compound atoms order structurally and stay total
    const fx = try p.addApp(.app, tsym(7), &.{x});
    const fy = try p.addApp(.app, tsym(7), &.{y});
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, fx, fy));
    // different tags: fvar (leaf) vs app compare by tag, consistently
    try testing.expect(p.termOrder(null, x, fx) != .eq);
    try testing.expectEqual(p.termOrder(null, x, fx), invert(p.termOrder(null, fx, x)));
}

fn invert(o: std.math.Order) std.math.Order {
    return switch (o) {
        .lt => .gt,
        .gt => .lt,
        .eq => .eq,
    };
}

test "occursFree: deep term does not overflow the C stack (iterative work-stack)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // a nesting FAR past the old native-recursion C-stack limit AND past `inline_stack` (so the
    // work-stack spills to the GPA): not(not(…not(fvar x)…)), 200k deep.
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    var cur = x;
    var i: usize = 0;
    while (i < 200_000) : (i += 1) cur = try p.add(.{ .not = cur });

    // x occurs (recursion into the whole chain never overflows); a different name does not.
    try testing.expect(p.occursFree(cur, sid(1)));
    try testing.expect(!p.occursFree(cur, sid(2)));

    // alphaEq + termOrder over the same deep chain: a copy compares equal, a chain differing only
    // at the DEEPEST leaf still resolves (first-difference-wins survives the reverse-push).
    var cur2 = x;
    i = 0;
    while (i < 200_000) : (i += 1) cur2 = try p.add(.{ .not = cur2 });
    try testing.expect(p.alphaEq(cur, cur2));
    try testing.expectEqual(std.math.Order.eq, p.termOrder(null, cur, cur2));
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } }); // x < y by name
    var deepy = y;
    i = 0;
    while (i < 200_000) : (i += 1) deepy = try p.add(.{ .not = deepy });
    try testing.expect(!p.alphaEq(cur, deepy));
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, cur, deepy)); // difference at the leaf
    try testing.expectEqual(std.math.Order.gt, p.termOrder(null, deepy, cur));
}

test "walk (substFvar): deep term rebuilds without overflow (iterative rebuildWalk)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // not(not(…not(x)…)) 200k deep; substitute x := y throughout, then confirm the result is
    // not(not(…y…)) at the same depth and the ORIGINAL is unchanged (sharing on the untouched path
    // is moot here — every node contains x, so all rebuild — but depth-safety is the point).
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    var cur = x;
    var i: usize = 0;
    while (i < 200_000) : (i += 1) cur = try p.add(.{ .not = cur });

    const subst = try p.substFvar(cur, sid(1), y);
    try testing.expect(!p.occursFree(subst, sid(1))); // x gone
    try testing.expect(p.occursFree(subst, sid(2))); // y present
    try testing.expect(p.occursFree(cur, sid(1))); // original untouched (immutable pool)
    // substituting a name that doesn't occur SHARES the original (no rebuild).
    try testing.expectEqual(cur, try p.substFvar(cur, sid(3), y));
}

test "termOrder: first-difference-wins across args (reverse-push order)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const y = try p.add(.{ .fvar = .{ .name = sid(2), .sort = nat } });
    // f(x, y) vs f(y, x): they differ at arg 0 (x<y) — arg 0 must decide, not arg 1.
    const fxy = try p.addApp(.app, tsym(7), &.{ x, y });
    const fyx = try p.addApp(.app, tsym(7), &.{ y, x });
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, fxy, fyx));
    try testing.expectEqual(std.math.Order.gt, p.termOrder(null, fyx, fxy));
    // f(x, x) vs f(x, y): agree at arg 0, differ at arg 1 (x<y).
    const fxx = try p.addApp(.app, tsym(7), &.{ x, x });
    try testing.expectEqual(std.math.Order.lt, p.termOrder(null, fxx, fxy));
}

fn ssort(n: u32) SortId {
    return @enumFromInt(n);
}

test "remapFormula: unguarded sort+sym substitution over a quantified formula" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // source theory: sort Grp = 1, op = sym 1.
    // formula: forall a: Grp; op(a, a) = a   (a group-flavoured shape)
    const grp = ssort(1);
    const rat = ssort(2);
    const op = tsym(1);
    const add = tsym(2);

    const a_fv = try p.add(.{ .fvar = .{ .name = sid(1), .sort = grp } });
    const op_aa = try p.addApp(.app, op, &.{ a_fv, a_fv });
    const eq = try p.add(.{ .eq = .{ .lhs = op_aa, .rhs = a_fv } });
    const body = try p.close(eq, sid(1));
    const src = try p.add(.{ .quant = .{ .q = .forall, .sort = grp, .hint = sid(1), .body = body } });

    // remap Grp->Rat, op->add.
    const remap: Pool.Remap = .{
        .sorts = &.{.{ .from = grp, .to = rat }},
        .syms = &.{.{ .from = op, .to = add }},
    };
    const out = try p.remapFormula(src, remap);

    // expected: forall a: Rat; add(a, a) = a
    const a2 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = rat } });
    const add_aa = try p.addApp(.app, add, &.{ a2, a2 });
    const eq2 = try p.add(.{ .eq = .{ .lhs = add_aa, .rhs = a2 } });
    const body2 = try p.close(eq2, sid(1));
    const want = try p.add(.{ .quant = .{ .q = .forall, .sort = rat, .hint = sid(1), .body = body2 } });

    try testing.expect(p.alphaEq(out, want));
}

test "remapFormula: guarded model injects guard(x) -> at the carrier binder" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // source: forall a: Grp; op(a, a) = a   remapped Grp->Rat, op->mul,
    // GUARDED by nonzero (pred sym 9) over the carrier Grp.
    const grp = ssort(1);
    const rat = ssort(2);
    const op = tsym(1);
    const mul = tsym(3);
    const nonzero = tsym(9);

    const a_fv = try p.add(.{ .fvar = .{ .name = sid(1), .sort = grp } });
    const op_aa = try p.addApp(.app, op, &.{ a_fv, a_fv });
    const eq = try p.add(.{ .eq = .{ .lhs = op_aa, .rhs = a_fv } });
    const body = try p.close(eq, sid(1));
    const src = try p.add(.{ .quant = .{ .q = .forall, .sort = grp, .hint = sid(1), .body = body } });

    const remap: Pool.Remap = .{
        .sorts = &.{.{ .from = grp, .to = rat }},
        .syms = &.{.{ .from = op, .to = mul }},
        .guard = .{ .pred = nonzero, .carrier = grp },
    };
    const out = try p.remapFormula(src, remap);

    // expected: forall a: Rat; nonzero(a) -> mul(a, a) = a
    // build the body with a bvar-0 guard antecedent.
    const a2 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = rat } });
    const mul_aa = try p.addApp(.app, mul, &.{ a2, a2 });
    const eq2 = try p.add(.{ .eq = .{ .lhs = mul_aa, .rhs = a2 } });
    const guard_a = try p.addApp(.pred, nonzero, &.{a2});
    const impl = try p.add(.{ .bin = .{ .op = .implies, .lhs = guard_a, .rhs = eq2 } });
    // close over BOTH occurrences (guard's a and body's a share name sid(1))
    const body2 = try p.close(impl, sid(1));
    const want = try p.add(.{ .quant = .{ .q = .forall, .sort = rat, .hint = sid(1), .body = body2 } });

    try testing.expect(p.alphaEq(out, want));
}

test "remapFormula: guarded model uses `and` (not `->`) for an EXISTENTIAL binder" {
    // ∃x; P(x) relativized to a subset is `∃x; guard(x) and P(x)` — a witness
    // that is BOTH in the subset AND satisfies P. (Using `->` here would be a
    // near-vacuous, unsound relativization; regression-pin the `and`.)
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    const grp = ssort(1);
    const rat = ssort(2);
    const op = tsym(1);
    const mul = tsym(3);
    const nonzero = tsym(9);

    // source: exists a: Grp; op(a, a) = a
    const a_fv = try p.add(.{ .fvar = .{ .name = sid(1), .sort = grp } });
    const op_aa = try p.addApp(.app, op, &.{ a_fv, a_fv });
    const eq = try p.add(.{ .eq = .{ .lhs = op_aa, .rhs = a_fv } });
    const body = try p.close(eq, sid(1));
    const src = try p.add(.{ .quant = .{ .q = .exists, .sort = grp, .hint = sid(1), .body = body } });

    const remap: Pool.Remap = .{
        .sorts = &.{.{ .from = grp, .to = rat }},
        .syms = &.{.{ .from = op, .to = mul }},
        .guard = .{ .pred = nonzero, .carrier = grp },
    };
    const out = try p.remapFormula(src, remap);

    // expected: exists a: Rat; nonzero(a) and mul(a, a) = a  (AND, not implies)
    const a2 = try p.add(.{ .fvar = .{ .name = sid(1), .sort = rat } });
    const mul_aa = try p.addApp(.app, mul, &.{ a2, a2 });
    const eq2 = try p.add(.{ .eq = .{ .lhs = mul_aa, .rhs = a2 } });
    const guard_a = try p.addApp(.pred, nonzero, &.{a2});
    const conj = try p.add(.{ .bin = .{ .op = .and_op, .lhs = guard_a, .rhs = eq2 } });
    const body2 = try p.close(conj, sid(1));
    const want = try p.add(.{ .quant = .{ .q = .exists, .sort = rat, .hint = sid(1), .body = body2 } });

    try testing.expect(p.alphaEq(out, want));

    // and NOT the `->` form (the pre-fix bug).
    const impl = try p.add(.{ .bin = .{ .op = .implies, .lhs = guard_a, .rhs = eq2 } });
    const bad_body = try p.close(impl, sid(1));
    const bad = try p.add(.{ .quant = .{ .q = .exists, .sort = rat, .hint = sid(1), .body = bad_body } });
    try testing.expect(!p.alphaEq(out, bad));
}

test "remapFormula: sorts/syms absent from the map pass through unchanged" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // formula mentions Prop-level pred `related` (sym 5) over sort 1, plus a
    // sort 3 the map doesn't touch — remap only sort 1 -> 2.
    const s1 = ssort(1);
    const s3 = ssort(3);
    const related = tsym(5);

    const a_fv = try p.add(.{ .fvar = .{ .name = sid(1), .sort = s1 } });
    const b_fv = try p.add(.{ .fvar = .{ .name = sid(2), .sort = s3 } });
    const rel = try p.addApp(.pred, related, &.{ a_fv, b_fv });

    const remap: Pool.Remap = .{
        .sorts = &.{.{ .from = s1, .to = ssort(2) }},
        .syms = &.{}, // related untouched
    };
    const out = try p.remapFormula(rel, remap);
    const on = p.get(out).pred;
    // related stays; first arg's sort became 2; second arg's sort stays 3.
    try testing.expectEqual(related, on.sym);
    try testing.expectEqual(ssort(2), p.get(p.args(on)[0]).fvar.sort);
    try testing.expectEqual(s3, p.get(p.args(on)[1]).fvar.sort);
}

// --- durable serialization: reify -> extra -> copyIn round-trips ---
// (Repurposed from the retired InternPool `term_*` Item tests: terms are no longer
// interned entities; these verify the term round-trips through the pool's `extra` instead.)

/// Round-trip `id` through `ip.extra` and back into the SAME scratchpad `p`, asserting the
/// rebuilt term is alpha-equal to the original. Same-pool round-trip works because the repr
/// is locally-nameless with no dedup: `copyIn` appends fresh-but-structurally-identical
/// nodes, so `alphaEq(rebuilt, id)` holds.
fn expectReifyRoundTrip(ip: *InternPool, p: *Pool, id: TermId) !void {
    const off = try p.reify(id, ip);
    const rebuilt = try p.copyIn(ip, off);
    try testing.expect(p.alphaEq(rebuilt, id));
}

test "reify/copyIn: every node kind round-trips through extra" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var pool: Pool = .init(arena, arena);
    const p = &pool;
    var ip: InternPool = try .init(arena);

    // bvar, fvar
    const b0 = try p.add(.{ .bvar = 0 });
    try expectReifyRoundTrip(&ip, p, b0);
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    try expectReifyRoundTrip(&ip, p, x);

    // app(add, x, b0) and pred(P, x) — variable-length, with shared subterms
    const add = tsym(7);
    const app = try p.addApp(.app, add, &.{ x, b0 });
    try expectReifyRoundTrip(&ip, p, app);
    const pred = try p.addApp(.pred, tsym(9), &.{x});
    try expectReifyRoundTrip(&ip, p, pred);

    // eq, not
    const eq = try p.add(.{ .eq = .{ .lhs = app, .rhs = b0 } });
    try expectReifyRoundTrip(&ip, p, eq);
    const neg = try p.add(.{ .not = eq });
    try expectReifyRoundTrip(&ip, p, neg);

    // bin (all ops), quant (both), nested — the whole tree
    const conj = try p.add(.{ .bin = .{ .op = .and_op, .lhs = eq, .rhs = neg } });
    try expectReifyRoundTrip(&ip, p, conj);
    const body = try p.close(conj, sid(1)); // close over x -> a loose bvar
    const fa = try p.add(.{ .quant = .{ .q = .forall, .sort = nat, .hint = sid(1), .body = body } });
    try expectReifyRoundTrip(&ip, p, fa);
    const ex = try p.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = sid(2), .body = body } });
    try expectReifyRoundTrip(&ip, p, ex);
}

test "reify/copyIn: shared subterm emitted once, rebuilt consistently" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var pool: Pool = .init(arena, arena);
    const p = &pool;
    var ip: InternPool = try .init(arena);

    // f(x, x): x appears twice — reify emits it once (dedup within the run), copyIn
    // rebuilds a valid tree either way; assert structural round-trip.
    const x = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    const fxx = try p.addApp(.app, tsym(1), &.{ x, x });
    try expectReifyRoundTrip(&ip, p, fxx);
}

test "reify/copyIn: deep term round-trips without overflow (iterative reify+copyIn)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var pool: Pool = .init(arena, arena);
    const p = &pool;
    var ip: InternPool = try .init(arena);

    // 200k-deep not-chain: reify's post-order emit (iterative) + copyIn's linear rebuild both
    // handle it without a C-stack overflow, and the round-trip is structure-preserving.
    var cur = try p.add(.{ .fvar = .{ .name = sid(1), .sort = nat } });
    var i: usize = 0;
    while (i < 200_000) : (i += 1) cur = try p.add(.{ .not = cur });
    try expectReifyRoundTrip(&ip, p, cur);
}

test "termOrder: with an interner, the order follows names, not the order they were interned in" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const _a = arena_state.allocator();
    var ip: InternPool = try .init(_a);
    var pool: Pool = .init(_a, _a);
    const p = &pool;

    // `beta` is interned FIRST, so its index is the smaller; by name it sorts after `alpha`.
    const sort = try ip.mintSort(.{ .name = try ip.internString("Thing"), .loc = 1 });
    const beta = try ip.mintConstant(.{ .sort = sort, .name = try ip.internString("beta"), .loc = 10 });
    const alpha = try ip.mintConstant(.{ .sort = sort, .name = try ip.internString("alpha"), .loc = 20 });
    try testing.expect(@intFromEnum(beta) < @intFromEnum(alpha));
    const b = try p.addApp(.app, @enumFromInt(@intFromEnum(beta)), &.{});
    const a = try p.addApp(.app, @enumFromInt(@intFromEnum(alpha)), &.{});
    try testing.expectEqual(std.math.Order.lt, p.termOrder(&ip, a, b));
    try testing.expectEqual(std.math.Order.gt, p.termOrder(&ip, b, a));
    try testing.expectEqual(std.math.Order.gt, p.termOrder(null, a, b)); // raw index order

    // the same for fvars: `zed` is interned before `abe`
    const sort_id: SortId = @enumFromInt(@intFromEnum(sort));
    const zed = try p.add(.{ .fvar = .{ .name = try ip.internString("zed"), .sort = sort_id } });
    const abe = try p.add(.{ .fvar = .{ .name = try ip.internString("abe"), .sort = sort_id } });
    try testing.expectEqual(std.math.Order.lt, p.termOrder(&ip, abe, zed));
}
