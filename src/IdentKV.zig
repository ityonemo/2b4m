//! IdentKV — the demand table for IDENTIFIERS (sort/const/oper/pred/import), filled
//! by FetchTask. `(namespace, name) -> State`, where State is `done` (the interned
//! identifier `Index`) or `in_flight` (the TaskIndex currently fetching it); "absent" = no
//! entry. The pool holds the identifier's CONTENT (its refinement/sort/signature/body);
//! IdentKV owns its `(namespace,name)` IDENTITY AND the done/in-flight/absent lifecycle.
//! The non-fact sibling of FactKV — same shape, same lock discipline; differs only in what
//! it produces (an identifier, not a fact).
//! (Deliberately a peer clone of FactKV, NOT a shared generic — two concrete tables read
//! clearer than a generalization extracted from one instance.)
//!
//! CONCURRENCY (see the internpool-concurrency-model memory; single-threaded today, so
//! locks are uncontended). `claimOrLookup` and `publish` take the RwLock EXCLUSIVE and hold
//! it across the whole check(->claim | ->mint->publish), so two fetchers can't both see
//! "absent" and both claim/build (the dedup race). The mint nests the InternPool
//! WRITE-MUTEX (lock order IdentKV -> InternPool, never reversed).

const std = @import("std");
const InternPool = @import("InternPool.zig");
const Engine = @import("Engine.zig");

const IdentKV = @This();

/// Key: an identifier's identity — its namespace + name.
pub const Key = struct { namespace: InternPool.Index, name: InternPool.StrId };

/// The stored value: `done` (the interned identifier token — durable) or `in_flight` (the
/// `TaskIndex` currently fetching it; others block on it). "Absent" = no map entry.
pub const State = union(enum) {
    done: Done,
    in_flight: Engine.TaskIndex,
};

/// A resolved identifier: its interned `Index`, plus — when this name is an ALIAS — the
/// IMMEDIATE target it aliases, one hop up.
///
/// WHY THE HOP IS KEPT. Alias-collapse binds `sort A = B` to B's own Index, which is what the
/// kernel wants (identity by origin) but erases that `A` got there VIA `B`. A `model` mapping
/// an alias binds a NAME, so resolving `A` under a model must be able to ask "is my immediate
/// target mapped?" and climb one link at a time. The question is asked LAZILY, when `A` is
/// demanded — which is why the edge is recorded at publish rather than found by scanning a
/// file's aliases: a forward scan sees only what has already been fetched, and fetch order is
/// scheduling, not content.
pub const Done = struct {
    index: InternPool.Index,
    /// the immediate alias target's `(namespace, name)`, or null when this is not an alias
    via: ?Key = null,
};

/// What `claimOrLookup` tells a FetchTask to do (the entry protocol's 3 branches):
/// - `done`: already fetched (its token) — nothing to do.
/// - `in_flight`: another task (this TaskIndex) is fetching it — SUSPEND blocked-on it.
/// - `claimed`: it was absent; you just claimed it — BEGIN FETCHING.
pub const Outcome = union(enum) {
    done: InternPool.Index,
    in_flight: Engine.TaskIndex,
    claimed,
};

pool: *InternPool,
map: std.AutoHashMapUnmanaged(Key, State) = .empty,
/// Where each minted sort, constant, operation and predicate was declared. A mint is never
/// shared, so each has exactly one.
home: std.AutoHashMapUnmanaged(InternPool.Index, Key) = .empty,
lock: std.Io.RwLock = .init,

pub fn init(pool: *InternPool) IdentKV {
    return .{ .pool = pool };
}

/// A plain READ of the current state — no claim, no side effects. Used by ELABORATION,
/// which runs after a read pass has ensured its names are `done` and only needs to map
/// name -> Index (an absent/in_flight result there is a driver bug or a benign race).
/// Takes the exclusive lock for simplicity (uncontended single-threaded; a shared-read
/// optimization can come with real multi-threading).
pub fn lookup(self: *IdentKV, io: std.Io, key: Key) ?State {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    return self.map.get(key);
}

/// The namespace and name `index` was declared under; null for an index this table did not mint.
pub fn homeOf(self: *IdentKV, io: std.Io, index: InternPool.Index) ?Key {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    return self.home.get(index);
}

/// REVERSE lookup: the name bound to `index` in `namespace`, or null. A scan, not an index —
/// this is a DIAGNOSTIC-only path (a model Item carries no name of its own, so a message that
/// wants to say `M` rather than `model#7` has to find it here), and a namespace holds a few
/// dozen entries. Mirrors `FactKV.claimOf`, which scans for the same reason.
pub fn nameOf(self: *IdentKV, io: std.Io, namespace: InternPool.Index, index: InternPool.Index) ?InternPool.StrId {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var it = self.map.iterator();
    while (it.next()) |entry| {
        if (entry.key_ptr.namespace != namespace) continue;
        switch (entry.value_ptr.*) {
            .done => |d| if (d.index == index) return entry.key_ptr.name,
            .in_flight => {},
        }
    }
    return null;
}

/// The local name `namespace` imports `file` under (`theory series <<< "…"` gives `series`), or
/// null when it does not import it. A scan; DIAGNOSTIC-only, like `nameOf`.
pub fn importNameFor(self: *IdentKV, io: std.Io, namespace: InternPool.Index, file: InternPool.Index) ?InternPool.StrId {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var it = self.map.iterator();
    while (it.next()) |entry| {
        if (entry.key_ptr.namespace != namespace) continue;
        const index = switch (entry.value_ptr.*) {
            .done => |d| d.index,
            .in_flight => continue,
        };
        if (!self.pool.isNamedItem(index)) continue;
        switch (self.pool.keyOf(index)) {
            .import => |m| if (self.pool.keyOf(m.namespace).namespace.file == file) return entry.key_ptr.name,
            else => {},
        }
    }
    return null;
}

/// REVERSE lookup: the identifier `task` claimed and has not published, or null. A scan;
/// DIAGNOSTIC-only, like `nameOf` (it names the members of an alias cycle).
pub fn claimOf(self: *IdentKV, io: std.Io, task: Engine.TaskIndex) ?Key {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var it = self.map.iterator();
    while (it.next()) |entry| switch (entry.value_ptr.*) {
        .in_flight => |t| if (t == task) return entry.key_ptr.*,
        .done => {},
    };
    return null;
}

/// The FetchTask ENTRY PROTOCOL, atomic under the EXCLUSIVE lock (the claim in the absent
/// case must share the critical section with the lookup, or two fetchers both see "absent"
/// and both claim). `self_task` is the calling fetch-task's own `TaskIndex`.
pub fn claimOrLookup(self: *IdentKV, io: std.Io, key: Key, self_task: Engine.TaskIndex) std.mem.Allocator.Error!Outcome {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    if (self.map.get(key)) |state| return switch (state) {
        .done => |d| .{ .done = d.index },
        .in_flight => |task| .{ .in_flight = task },
    };
    try self.map.put(self.pool.arena, key, .{ .in_flight = self_task });
    return .claimed;
}

/// A descriptor for the identifier a fetcher wants minted — one variant per concrete pool
/// identifier kind, carrying that kind's content (the fetcher assembled it; `publish`
/// mints it under the correct nested lock). Mirrors the pool's identifier `Key`s.
pub const Mint = union(enum) {
    sort: InternPool.Key.Sort,
    constant: InternPool.Key.Constant,
    oper: InternPool.Key.Callable,
    pred: InternPool.Key.Callable,
    import: InternPool.Key.Import,
    /// a MODEL (interpretation). Unlike the others, a model is DEDUPED by content
    /// (parent+overlay), so it goes through `get`, not a `mint*`; a model name in IdentKV
    /// maps to that (possibly shared) `.model` Index.
    model: InternPool.Key.Model,
    /// ALIAS-COLLAPSE (Foundation C): bind this name to an ALREADY-EXISTING pool `Index` —
    /// mint NOTHING. `sort A = B` / `const X = Y` / `oper f = g` / `pred p = q` bind the
    /// local name to the target's origin Index, so kernel terms + lookups coincide
    /// (identity by origin, transitive to the defining entity). The fetcher resolves the
    /// target (demanding it + walking a chain of aliases) and publishes its Index here.
    /// `via` is the IMMEDIATE target's key, kept so model resolution can climb one hop (see
    /// `Done.via`); null for a non-alias mint.
    existing: struct { index: InternPool.Index, via: ?Key = null },
};

/// The MODEL IMAGE of a resolved name: what `key` denotes under `model`.
///
/// The rule — a model maps `(namespace, name)` PAIRS, and an alias follows what it aliases:
///   1. if the model maps `key` itself, that is the answer;
///   2. else if `key` is an alias (`resolved.via`), ask the same question of its IMMEDIATE
///      target, one hop at a time;
///   3. else the name is one the model never spelled, and it denotes itself.
///
/// So a sibling alias of a mapped name, and the root the aliases collapse to, stay where they
/// are: a model moves exactly the spellings its block writes (and what aliases them). That is
/// what lets one entity play two roles in a source file — `real.Real` as the values a series
/// takes and as the magnitudes that bound it — with a model moving one role and not the other.
///
/// Each hop asks only "is this exact pair mapped?" (`lexicalImageOf`): a name we climbed to is
/// asked about on its own terms. Lazy-safe: every `via` edge was recorded when its own name
/// was fetched, so no hop depends on declarations not yet demanded.
pub fn modelImage(self: *IdentKV, io: std.Io, model: InternPool.Index, key: Key, resolved: Done) InternPool.Index {
    if (model == InternPool.Index.none or model == .universe) return resolved.index;
    var cur_key = key;
    var cur = resolved;
    var hops: usize = 0;
    while (hops < 64) : (hops += 1) { // a cycle is impossible (an alias resolves before it publishes), but never spin
        if (self.pool.lexicalImageOf(model, cur_key.namespace, cur_key.name, cur.index)) |mapped| return mapped;
        const via = cur.via orelse break; // not an alias: nothing left to ask
        // AN UNRESOLVED HOP IS A BUG, NOT A RESULT. The read pass exists so that every name a
        // computation touches is resolved before the computation runs; an alias whose target is
        // absent or still in flight here means the read pass did not demand it. Returning the
        // partial image instead made a model's composed content depend on run timing, so two
        // sweeps of one corpus minted different model namespaces. Loud, with the hop named, so
        // the missing demand is identifiable the first time it fires.
        const up = self.lookup(io, via) orelse std.debug.panic("modelImage: alias hop '{s}' of '{s}' was never demanded (read-pass gap)", .{ self.pool.stringBytes(via.name), self.pool.stringBytes(key.name) });
        switch (up) {
            .done => |d| {
                cur_key = via;
                cur = d;
            },
            .in_flight => std.debug.panic("modelImage: alias hop '{s}' of '{s}' is still in flight (read-pass gap)", .{ self.pool.stringBytes(via.name), self.pool.stringBytes(key.name) }),
        }
    }
    return resolved.index;
}

/// SUCCESS transition: the claiming task fetched `key`, so mint its concrete identifier
/// (per `mint`) and flip the entry in_flight -> done. Returns the identifier `Index`. The
/// mint nests the InternPool write-mutex inside the exclusive lock (order IdentKV ->
/// InternPool). Callers then wake anyone parked on the claiming task's index (engine-side).
pub fn publish(self: *IdentKV, io: std.Io, key: Key, mint: Mint) std.mem.Allocator.Error!InternPool.Index {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    const index = try self.mintUnderLock(mint);
    switch (mint) {
        .sort, .constant, .oper, .pred => try self.home.put(self.pool.arena, index, key),
        .import, .model, .existing => {},
    }
    const via: ?Key = if (mint == .existing) mint.existing.via else null;
    try self.map.put(self.pool.arena, key, .{ .done = .{ .index = index, .via = via } });
    return index;
}

/// Dispatch the concrete pool mint for a `Mint` descriptor. Called with the InternPool
/// write-mutex already held (via `publish`).
fn mintUnderLock(self: *IdentKV, mint: Mint) std.mem.Allocator.Error!InternPool.Index {
    return switch (mint) {
        .sort => |s| self.pool.mintSort(s),
        .constant => |c| self.pool.mintConstant(c),
        .oper => |c| self.pool.mintOper(c),
        .pred => |c| self.pool.mintPred(c),
        .import => |m| self.pool.mintImport(m),
        .model => |m| self.pool.intern(.{ .model = m }), // deduped by content (parent+overlay)
        .existing => |e| e.index, // alias-collapse: bind to the target's origin Index, mint nothing
    };
}

test "IdentKV demand table: claim -> in_flight -> publish -> done, deduped per key" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    var pool: InternPool = try .init(arena_state.allocator());
    var kv: IdentKV = .init(&pool);

    var threaded: std.Io.Threaded = .init(arena_state.allocator(), .{});
    const io = threaded.io();

    const f = try pool.intern(.{ .file = .{ .path = try pool.internString("std/peano.b4m") } });
    const ns = try pool.namespace(.universe, f);
    const nat = try pool.internString("Nat");
    const k = IdentKV.Key{ .namespace = ns, .name = nat };

    const my_task: Engine.TaskIndex = @enumFromInt(7);
    const other_task: Engine.TaskIndex = @enumFromInt(3);

    // ABSENT -> claim with my task; begin fetching.
    try std.testing.expectEqual(IdentKV.Outcome.claimed, try kv.claimOrLookup(io, k, my_task));
    // now IN-FLIGHT -> a second fetcher is told to suspend on the claiming task.
    try std.testing.expectEqual(IdentKV.Outcome{ .in_flight = my_task }, try kv.claimOrLookup(io, k, other_task));
    // PUBLISH -> mints the concrete identifier (a root sort here), flips in_flight -> done.
    const ident = try kv.publish(io, k, .{ .sort = .{ .name = k.name, .loc = 0, .refinement = null } });
    try std.testing.expect(pool.keyOf(ident).sort.refinement == null);
    // now DONE -> lookups return the token, fetch-nothing.
    try std.testing.expectEqual(IdentKV.Outcome{ .done = ident }, try kv.claimOrLookup(io, k, other_task));
}
