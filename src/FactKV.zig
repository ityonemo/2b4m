//! FactKV — the `(namespace, name) -> fact Index` resolution/coordination table over the
//! InternPool. It is the demand layer above the pool: a citation resolves a fact by its
//! `(namespace, name)`, and a scan/prove creates one if absent. Holds BOTH axioms and
//! theorems (one mechanism; the axiom/theorem distinction is the fact's `kind`, branched
//! only at the prove-or-not boundary — an axiom is a resolve-and-store leaf).
//!
//! It is the DEMAND TABLE: `(namespace, name) -> State`, where State is `proven` (an
//! interned fact token) or `in_flight` (the TaskIndex currently proving it); "absent" =
//! no entry. The pool holds only bare fact tokens (no identity); FactKV owns the identity
//! index AND this proven/in-flight/absent lifecycle.
//!
//! CONCURRENCY (see the internpool-concurrency-model memory; single-threaded today, so
//! locks are uncontended). `claimOrLookup` and `publish` take the RwLock EXCLUSIVE and
//! hold it across the whole check(->claim | ->mint->publish), so two provers can't both
//! see "absent" and both claim/build (the dedup race). The mint nests the InternPool
//! WRITE-MUTEX (lock order FactKV -> InternPool, never reversed). (A lock-free SHARED
//! `read` fast path can be added if a read-only hot path emerges.)

const std = @import("std");
const InternPool = @import("InternPool.zig");
const Engine = @import("Engine.zig");

const FactKV = @This();

/// Key: a fact's identity — its namespace + name (NOT its kind; kind isn't identity).
pub const Key = struct { namespace: InternPool.Index, name: InternPool.StrId };

/// The state of a `(namespace, name)` in the demand graph — the entry's stored value.
/// PROVEN: an interned fact token (durable, done). IN-FLIGHT: the `TaskIndex` currently
/// proving it (transient; others block on it). PENDING: declared and demandable but nothing
/// has demanded it yet. "Absent" is the map having no entry.
///
/// PENDING EXISTS TO MAKE "NEVER DEMANDED" OBSERVABLE, and is only ever stored for a LEMMA.
/// A lemma is not racked as a root (its proof waits for a citation), so without this state a
/// never-cited lemma is indistinguishable from a name this file never declared — both are
/// simply absent. Registering it as `pending` splits the two, which is what lets the
/// uncited-lemma check be an end-of-run sweep over the demand table rather than a
/// parse-time scan of the source text.
///
/// At the CLAIM SITE pending behaves exactly like absent: a citation overwrites it with
/// `in_flight` and the citer proves it. The distinction is visible only to the sweep.
pub const State = union(enum) {
    proven: InternPool.Index,
    in_flight: Engine.TaskIndex,
    pending,
};

/// What `claimOrLookup` tells a prover to do (the entry protocol's 3 branches):
/// - `proven`: already proven (its fact token) — nothing to do.
/// - `in_flight`: another task (this TaskIndex) is proving it — SUSPEND blocked-on it.
/// - `claimed`: it was absent; you just claimed it — BEGIN PROVING.
pub const Outcome = union(enum) {
    proven: InternPool.Index,
    in_flight: Engine.TaskIndex,
    claimed,
};

pool: *InternPool,
map: std.AutoHashMapUnmanaged(Key, State) = .empty,
/// The IMMEDIATE alias target of each fact ALIAS (`fact X = ns.y` records `X -> ns.y`), kept
/// so `modelImage` can climb one hop at a time — the fact-side twin of `IdentKV.Done.via`.
/// Alias-collapse binds the alias to the origin's Index, which erases how it got there; a
/// model maps NAMES, so the hop must be recorded.
via: std.AutoHashMapUnmanaged(Key, Key) = .empty,
lock: std.Io.RwLock = .init,

pub fn init(pool: *InternPool) FactKV {
    return .{ .pool = pool };
}

/// A plain READ of the current state — no claim, no side effects. Used by citation
/// resolution (a step's read pass ensures its cited facts are `proven` before the
/// justification lowering maps name -> fact Index). Exclusive lock for simplicity
/// (uncontended single-threaded; a shared-read optimization can come with real threads).
pub fn lookup(self: *FactKV, io: std.Io, key: Key) ?State {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    return self.map.get(key);
}

/// The `(namespace, name)` a task CLAIMED and never published — the fact it was proving
/// when it got stuck. Used to name a wedged task in a diagnostic; null when the task holds
/// no claim (a Parse/Fetch/Model task, or one whose claim was published).
pub fn claimOf(self: *FactKV, io: std.Io, task: Engine.TaskIndex) ?Key {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var it = self.map.iterator();
    while (it.next()) |entry| switch (entry.value_ptr.*) {
        .in_flight => |t| if (t == task) return entry.key_ptr.*,
        .proven, .pending => {},
    };
    return null;
}

/// The ProveTask ENTRY PROTOCOL, atomic under the EXCLUSIVE lock (the claim in the absent
/// case must be part of the same critical section as the lookup, or two provers both see
/// "absent" and both claim). `self_task` is the calling prove-task's own `TaskIndex`.
///   - PROVEN   -> `.proven(index)`         (nothing to do)
///   - IN-FLIGHT-> `.in_flight(TaskIndex)`  (SUSPEND blocked-on it)
///   - ABSENT   -> store `self_task` in-flight, return `.claimed` (BEGIN PROVING)
/// (Uses the exclusive lock even for the proven/in-flight read: the claim branch mutates,
/// so the whole op must be exclusive. A pure lock-free `read` can be added later if a
/// read-only hot path emerges.)
pub fn claimOrLookup(self: *FactKV, io: std.Io, key: Key, self_task: Engine.TaskIndex) std.mem.Allocator.Error!Outcome {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    if (self.map.get(key)) |state| switch (state) {
        .proven => |index| return .{ .proven = index },
        .in_flight => |task| return .{ .in_flight = task },
        // PENDING -> fall through to the claim below: a citation has arrived for a lemma
        // nothing had demanded, so the citer claims and proves it exactly as in the absent
        // case. Overwriting the entry is what takes it out of the sweep's report.
        .pending => {},
    };
    try self.map.put(self.pool.arena, key, .{ .in_flight = self_task });
    return .claimed;
}

/// Register `key` as PENDING — declared and demandable, but nothing has demanded it yet.
/// Used by root seeding for a LEMMA, which is not racked as a root: its proof waits for a
/// citation. A no-op if the key already has any state (a re-seed must not clobber a proof,
/// and `pending` is the weakest state so there is never a reason to overwrite forward).
pub fn markPending(self: *FactKV, io: std.Io, key: Key) std.mem.Allocator.Error!void {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    if (self.map.contains(key)) return;
    try self.map.put(self.pool.arena, key, .pending);
}

/// Every `(namespace, name)` still PENDING — declared but never demanded. The uncited-lemma
/// check is exactly this list, read after the engine goes quiescent. Caller owns the slice.
pub fn stillPending(self: *FactKV, io: std.Io, arena: std.mem.Allocator) std.mem.Allocator.Error![]Key {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var out: std.ArrayList(Key) = .empty;
    var it = self.map.iterator();
    while (it.next()) |entry| if (entry.value_ptr.* == .pending) try out.append(arena, entry.key_ptr.*);
    return out.items;
}

/// Every `(namespace, name)` that is PROVEN, with its fact Index — the whole of what a run
/// established. `--list-proved` is exactly this, rendered; the caller owns the slice.
///
/// WHY A DUMP AND NOT A STREAM ON `publish`: a streamed append would hold this table's
/// exclusive lock across a file write, and — the deciding reason — would leave a PARTIAL file
/// behind on a failed run, which is worse than none. A partial list diffs against a complete
/// one as "my change stopped proving these" when the run merely died. Dumping at the end means
/// the file is absent or whole. Sorting also needs the full set, and sortedness is the flag's
/// entire purpose.
pub const Proven = struct { key: Key, fact: InternPool.Index };

pub fn allProven(self: *FactKV, io: std.Io, arena: std.mem.Allocator) std.mem.Allocator.Error![]Proven {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var out: std.ArrayList(Proven) = .empty;
    var it = self.map.iterator();
    while (it.next()) |entry| switch (entry.value_ptr.*) {
        .proven => |ix| try out.append(arena, .{ .key = entry.key_ptr.*, .fact = ix }),
        .in_flight, .pending => {},
    };
    return out.items;
}

/// SUCCESS, step 1 of 2: mint the fact token (carrying its `kind` + the `formula` it asserts)
/// WITHOUT making it visible — `key` stays in_flight, so no lookup can see the fact yet. The
/// caller records every side table keyed by the fact (axiom/hole taint, origin, proof parent)
/// and only THEN `commit`s. The order is the point: a fact turns visible the instant it is
/// `.proven`, and a concurrent citer resolving it before its axiom taint is recorded inherits
/// nothing — the cited axioms then read as unused.
pub fn mint(self: *FactKV, key: Key, kind: InternPool.Key.Kind, formula: InternPool.TermOff, loc: u32) std.mem.Allocator.Error!InternPool.Index {
    // the fact's name IS its identity key's name; loc comes from the caller (declaration site).
    return self.pool.mintFact(kind, formula, key.name, loc);
}

/// SUCCESS, step 2 of 2: flip `key` in_flight -> proven, binding the fact `mint` returned.
/// From here on every lookup sees it. Callers then wake anyone parked on the claiming task's
/// index (engine-side).
pub fn commit(self: *FactKV, io: std.Io, key: Key, fact: InternPool.Index) std.mem.Allocator.Error!void {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    try self.map.put(self.pool.arena, key, .{ .proven = fact });
    @import("perf.zig").bump(.facts_published);
}

/// A SCHEMA (a fact WITH params) resolves through the fact table like any axiom/theorem, but
/// carries no ground formula — its content is a LOCATOR back to its AST decl. Mint the
/// `.schema` locator (under the nested InternPool write-mutex, order FactKV -> InternPool)
/// and flip in_flight -> proven. The instantiation path reads it back, expects `.schema`, and
/// re-reads params/body/steps from the by-name AST registry. (Its producer is a ProveTask —
/// FetchTask never touches facts.)
pub fn publishSchema(self: *FactKV, io: std.Io, key: Key, s: InternPool.Key.Schema) std.mem.Allocator.Error!InternPool.Index {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    const index = try self.pool.mintSchema(s);
    try self.map.put(self.pool.arena, key, .{ .proven = index });
    @import("perf.zig").bump(.facts_published);
    return index;
}

/// ALIAS-COLLAPSE (Foundation C): bind `key` to an ALREADY-PROVEN fact `Index` — mint
/// nothing. `theorem foo = bar.baz` / `axiom foo = bar.baz` maps `foo` to the origin fact's
/// Index, so a citation of `foo` resolves to the same proven fact (identity by origin). The
/// origin was kernel-checked by its own ProveTask; the alias re-uses that verified fact
/// (sound in strict mode — the formula IS the origin's). Transitive: aliasing an alias binds
/// to the origin the first alias already collapsed to.
pub fn publishExisting(self: *FactKV, io: std.Io, key: Key, index: InternPool.Index, via: Key) std.mem.Allocator.Error!void {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    try self.map.put(self.pool.arena, key, .{ .proven = index });
    try self.via.put(self.pool.arena, key, via);
}

/// Is `key` a fact ALIAS (published through `publishExisting`)? Model mappings record whether
/// their source spelling is an alias or the entity's own declaration.
pub fn isAlias(self: *FactKV, io: std.Io, key: Key) bool {
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    return self.via.contains(key);
}

/// The MODEL IMAGE of a fact resolved by name: what the citation `key` denotes under `model` —
/// the local fact a `<-` discharges it with, or `resolved` itself when the model never spelled
/// this name. Same rule as `IdentKV.modelImage`: the model maps the `(namespace, name)` pairs
/// its block writes; an alias follows its immediate target one hop at a time (`via`); any
/// other spelling denotes itself. Must not be called with the lock held (takes it).
pub fn modelImage(self: *FactKV, io: std.Io, model: InternPool.Index, key: Key, resolved: InternPool.Index) InternPool.Index {
    if (model == InternPool.Index.none or model == .universe) return resolved;
    self.lock.lockUncancelable(io);
    defer self.lock.unlock(io);
    var cur = key;
    var hops: usize = 0;
    while (hops < 64) : (hops += 1) { // a cycle is impossible (an alias resolves before it publishes), but never spin
        if (self.pool.lexicalImageOf(model, cur.namespace, cur.name, resolved)) |mapped| return mapped;
        cur = self.via.get(cur) orelse {
            // A missing `via` is the chain's genuine end ONLY if `cur` is a proven non-alias. If
            // `cur` is absent or in flight, its alias hop (if any) was never recorded, and walking
            // on from a partial image is the timing bug `IdentKV.modelImage` describes.
            const st = self.map.get(cur) orelse std.debug.panic("modelImage: alias hop '{s}' was never demanded (read-pass gap)", .{self.pool.stringBytes(cur.name)});
            if (st != .proven) std.debug.panic("modelImage: alias hop '{s}' is not yet proven (read-pass gap)", .{self.pool.stringBytes(cur.name)});
            break;
        };
    }
    return resolved;
}

test "FactKV demand table: claim -> in_flight -> publish -> proven; the entry protocol" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    var pool: InternPool = try .init(arena_state.allocator());
    var kv: FactKV = .init(&pool);

    var threaded: std.Io.Threaded = .init(arena_state.allocator(), .{});
    const io = threaded.io();

    const f = try pool.intern(.{ .file = .{ .path = try pool.internString("std/integer.b4m") } });
    const ns = try pool.namespace(.universe, f);
    const comm = try pool.internString("addIsCommutative");
    const k = FactKV.Key{ .namespace = ns, .name = comm };

    const my_task: Engine.TaskIndex = @enumFromInt(7);
    const other_task: Engine.TaskIndex = @enumFromInt(3);

    // ABSENT -> claim it with my task index; I'm told to begin proving.
    try std.testing.expectEqual(FactKV.Outcome.claimed, try kv.claimOrLookup(io, k, my_task));

    // now IN-FLIGHT -> a second (redundant) prover looking it up is told to suspend on the
    // task that claimed it (my_task), NOT to prove.
    try std.testing.expectEqual(
        FactKV.Outcome{ .in_flight = my_task },
        try kv.claimOrLookup(io, k, other_task),
    );

    // MINT on success: the fact token (kind + formula) exists but is NOT yet visible.
    // formula = a reified-term `extra` offset (Step 3); any u32 works for this round-trip.
    const formula: InternPool.TermOff = 5;
    const fact = try kv.mint(k, .theorem, formula, 0);
    try std.testing.expectEqual(
        FactKV.Outcome{ .in_flight = my_task },
        try kv.claimOrLookup(io, k, other_task),
    );
    // COMMIT: in-flight -> proven.
    try kv.commit(io, k, fact);
    try std.testing.expectEqual(InternPool.Key.Kind.theorem, pool.keyOf(fact).fact.kind);
    try std.testing.expectEqual(formula, pool.keyOf(fact).fact.formula);
    try std.testing.expectEqual(k.name, pool.keyOf(fact).fact.name);

    // now PROVEN -> any lookup returns the fact index, prove-nothing.
    try std.testing.expectEqual(
        FactKV.Outcome{ .proven = fact },
        try kv.claimOrLookup(io, k, other_task),
    );
}
