//! MEMORY TRACKING (`check --perf-memory`): opt-in counting allocators. With the flag off nothing
//! here is in any allocation path — the engine is handed the plain allocators. With it on, the
//! engine wraps each allocator it builds (`wrap`) and every call through a wrapper is counted:
//!
//! - per allocator KIND: allocations, bytes requested, frees, bytes freed, resizes. Thread-local,
//!   like `perf`'s counters.
//! - LIVE and PEAK bytes for the kinds whose frees are real (`gpa`, and `task_chunks` — the
//!   chunks the task arenas take from their backing). Global atomics: the only place a true
//!   peak is computable, and these calls are rare next to arena allocations.
//! - per CALL SITE: bytes and count, in per-thread maps merged at report. With frame pointers a
//!   site is keyed by its whole stack (`depth` frames); at report the site is the stack's first
//!   frame outside Zig's standard library (so a hash map growing is charged to whoever grew it),
//!   and the stacks reaching each site are listed under it. Without frame pointers, the single
//!   return address the Allocator interface reports.
//!
//! The run arena is never reset, so its chunk-level peak is simply its final capacity, which the
//! caller passes to `report`.

const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;

pub const Kind = enum {
    /// `ctx.arena`, the run arena: what callers ask of it.
    run,
    /// `ctx.gpa`: transient scratch that is really freed.
    gpa,
    /// a ProveTask's arena: what callers ask of it.
    task,
    /// the chunks every task arena takes from its backing (the raw gpa).
    task_chunks,
    /// the chunks the per-thread scratch arenas take (src/scratch.zig), retained ones included.
    scratch,

    fn tracksLive(self: Kind) bool {
        return self == .gpa or self == .task_chunks or self == .scratch;
    }
};
const n_kinds = @typeInfo(Kind).@"enum".fields.len;

/// Set once by `main` before the run when `--perf-memory` is given.
pub var on: bool = false;

const with_stacks = !builtin.omit_frame_pointer;
const depth = if (with_stacks) 8 else 1;

const Stats = struct {
    allocs: u64 = 0,
    alloc_bytes: u64 = 0,
    frees: u64 = 0,
    free_bytes: u64 = 0,
    resizes: u64 = 0,
};

const Key = struct { kind: Kind, frames: [depth]usize };
const Site = struct { bytes: u64 = 0, count: u64 = 0 };

const Block = struct {
    stats: [n_kinds]Stats = @splat(.{}),
    sites: std.AutoHashMapUnmanaged(Key, Site) = .empty,
    next: ?*Block = null,
};

var blocks: std.atomic.Value(?*Block) = .init(null);
threadlocal var mine: ?*Block = null;

var live: [n_kinds]std.atomic.Value(u64) = @splat(.init(0));
var peak: [n_kinds]std.atomic.Value(u64) = @splat(.init(0));

// The bookkeeping's own memory: never through a wrapper (that would count itself).
const book = std.heap.smp_allocator;

fn block() *Block {
    if (mine) |b| return b;
    const b = book.create(Block) catch @panic("perfmem: out of memory");
    b.* = .{};
    var head = blocks.load(.acquire);
    while (true) {
        b.next = head;
        head = blocks.cmpxchgWeak(head, b, .release, .acquire) orelse break;
    }
    mine = b;
    return b;
}

/// A counting allocator over `backing`, filed under `kind`.
pub const Counting = struct {
    backing: Allocator,
    kind: Kind,

    pub fn allocator(self: *Counting) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    const vtable: Allocator.VTable = .{ .alloc = alloc, .resize = resize, .remap = remap, .free = free };

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
        const self: *Counting = @ptrCast(@alignCast(ctx));
        const p = self.backing.rawAlloc(len, alignment, ret_addr) orelse return null;
        const b = block();
        const s = &b.stats[@intFromEnum(self.kind)];
        s.allocs += 1;
        s.alloc_bytes += len;
        if (self.kind.tracksLive()) grow(self.kind, len);
        noteSite(b, self.kind, len, ret_addr);
        return p;
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) bool {
        const self: *Counting = @ptrCast(@alignCast(ctx));
        if (!self.backing.rawResize(memory, alignment, new_len, ret_addr)) return false;
        resized(self.kind, memory.len, new_len);
        return true;
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
        const self: *Counting = @ptrCast(@alignCast(ctx));
        const p = self.backing.rawRemap(memory, alignment, new_len, ret_addr) orelse return null;
        resized(self.kind, memory.len, new_len);
        return p;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, ret_addr: usize) void {
        const self: *Counting = @ptrCast(@alignCast(ctx));
        self.backing.rawFree(memory, alignment, ret_addr);
        const s = &block().stats[@intFromEnum(self.kind)];
        s.frees += 1;
        s.free_bytes += memory.len;
        if (self.kind.tracksLive()) _ = live[@intFromEnum(self.kind)].fetchSub(memory.len, .monotonic);
    }
};

/// `backing` behind a fresh counting wrapper of `kind`. The wrapper lives on `home` (it must
/// outlive every allocation made through it — give it the same lifetime as `backing`).
pub fn wrap(home: Allocator, backing: Allocator, kind: Kind) Allocator.Error!Allocator {
    const c = try home.create(Counting);
    c.* = .{ .backing = backing, .kind = kind };
    return c.allocator();
}

fn grow(kind: Kind, n: usize) void {
    const now = live[@intFromEnum(kind)].fetchAdd(n, .monotonic) + n;
    _ = peak[@intFromEnum(kind)].fetchMax(now, .monotonic);
}

fn resized(kind: Kind, old_len: usize, new_len: usize) void {
    block().stats[@intFromEnum(kind)].resizes += 1;
    if (!kind.tracksLive()) return;
    if (new_len > old_len) grow(kind, new_len - old_len) else _ = live[@intFromEnum(kind)].fetchSub(old_len - new_len, .monotonic);
}

fn noteSite(b: *Block, kind: Kind, len: usize, ret_addr: usize) void {
    var key: Key = .{ .kind = kind, .frames = @splat(0) };
    if (with_stacks) walkFrom(ret_addr, &key.frames) else key.frames[0] = ret_addr;
    const g = b.sites.getOrPut(book, key) catch return;
    if (!g.found_existing) g.value_ptr.* = .{};
    g.value_ptr.bytes += len;
    g.value_ptr.count += 1;
}

/// The stack from the allocating call site outward: walk the frame-pointer chain, skip the
/// allocator's own frames up to `ret_addr` (the caller the Allocator interface reports), and
/// keep `depth` frames from there. If `ret_addr` never shows up, keep the frames as walked.
fn walkFrom(ret_addr: usize, out: *[depth]usize) void {
    const extra = 4;
    var raw: [depth + extra]usize = @splat(0);
    var n: usize = 0;
    var fp = @frameAddress();
    while (n < raw.len) {
        if (fp == 0 or fp & (@alignOf(usize) - 1) != 0) break;
        const next_fp = @as(*const usize, @ptrFromInt(fp)).*;
        const ret = @as(*const usize, @ptrFromInt(fp + @sizeOf(usize))).*;
        if (ret == 0) break;
        raw[n] = ret;
        n += 1;
        if (next_fp <= fp or next_fp - fp > (1 << 24)) break;
        fp = next_fp;
    }
    const start = std.mem.indexOfScalar(usize, raw[0..n], ret_addr) orelse 0;
    const keep = @min(depth, n - @min(n, start));
    @memcpy(out[0..keep], raw[start..][0..keep]);
}

// ---------------------------------------------------------------------------------------------
// report

const Merged = struct {
    key: Key,
    site: Site,
    /// index of the frame that is the call site (the first outside the standard library)
    at: u8,
    fn siteAddr(self: Merged) usize {
        return self.key.frames[self.at];
    }
};
const Group = struct { addr: usize, kind: Kind, site: Site, first: usize, len: usize };

/// Print the memory report. `run_capacity` is the run arena's final reserved size. Call only
/// after the run has quiesced.
pub fn report(io: std.Io, w: *std.Io.Writer, run_capacity: usize) !void {
    var arena_state: std.heap.ArenaAllocator = .init(book);
    defer arena_state.deinit();
    const a = arena_state.allocator();

    try w.print("perf memory (peak RSS {d} MB; run arena reserved {d} MB):\n", .{ peakRssMb(), run_capacity >> 20 });
    try w.print("  {s:<12} {s:>12} {s:>10} {s:>12} {s:>10} {s:>10} {s:>10} {s:>10}\n", .{ "allocator", "allocs", "MB asked", "frees", "MB freed", "resizes", "live MB", "peak MB" });
    try w.print("  (MB asked = initial requests; MB freed = final sizes, so resizes can make it larger)\n", .{});
    inline for (@typeInfo(Kind).@"enum".fields) |f| {
        const k: Kind = @enumFromInt(f.value);
        var s: Stats = .{};
        var it = blocks.load(.acquire);
        while (it) |b| : (it = b.next) {
            const t = b.stats[f.value];
            s.allocs += t.allocs;
            s.alloc_bytes += t.alloc_bytes;
            s.frees += t.frees;
            s.free_bytes += t.free_bytes;
            s.resizes += t.resizes;
        }
        if (k.tracksLive()) {
            try w.print("  {s:<12} {d:>12} {f} {d:>12} {f} {d:>10} {f} {f}\n", .{ f.name, s.allocs, mb(s.alloc_bytes), s.frees, mb(s.free_bytes), s.resizes, mb(live[f.value].load(.monotonic)), mb(peak[f.value].load(.monotonic)) });
        } else {
            try w.print("  {s:<12} {d:>12} {f} {d:>12} {f} {d:>10} {s:>10} {s:>10}\n", .{ f.name, s.allocs, mb(s.alloc_bytes), s.frees, mb(s.free_bytes), s.resizes, "-", "-" });
        }
    }

    // merge every thread's sites
    var merged_map: std.AutoHashMapUnmanaged(Key, Site) = .empty;
    var it = blocks.load(.acquire);
    while (it) |b| : (it = b.next) {
        var si = b.sites.iterator();
        while (si.next()) |e| {
            const g = try merged_map.getOrPut(a, e.key_ptr.*);
            if (!g.found_existing) g.value_ptr.* = .{};
            g.value_ptr.bytes += e.value_ptr.bytes;
            g.value_ptr.count += e.value_ptr.count;
        }
    }
    var sym: Symbolizer = .{ .io = io, .arena = a };
    var merged: std.ArrayList(Merged) = .empty;
    var mi = merged_map.iterator();
    while (mi.next()) |e| {
        const at = try sym.siteIndex(&e.key_ptr.frames);
        try merged.append(a, .{ .key = e.key_ptr.*, .site = e.value_ptr.*, .at = at });
    }
    // group by (kind, call site): sort so each group is contiguous, stacks inside by bytes
    std.mem.sort(Merged, merged.items, {}, struct {
        fn lt(_: void, x: Merged, y: Merged) bool {
            if (x.key.kind != y.key.kind) return @intFromEnum(x.key.kind) < @intFromEnum(y.key.kind);
            if (x.siteAddr() != y.siteAddr()) return x.siteAddr() < y.siteAddr();
            return x.site.bytes > y.site.bytes;
        }
    }.lt);
    var groups: std.ArrayList(Group) = .empty;
    for (merged.items, 0..) |m, i| {
        if (groups.items.len > 0) {
            const g = &groups.items[groups.items.len - 1];
            if (g.kind == m.key.kind and g.addr == m.siteAddr()) {
                g.site.bytes += m.site.bytes;
                g.site.count += m.site.count;
                g.len += 1;
                continue;
            }
        }
        try groups.append(a, .{ .addr = m.siteAddr(), .kind = m.key.kind, .site = m.site, .first = i, .len = 1 });
    }

    if (!with_stacks) try w.print("  (no frame pointers in this build: showing the call site the allocator reports, without stacks)\n", .{});
    for ([_]bool{ true, false }) |by_bytes| {
        std.mem.sort(Group, groups.items, by_bytes, struct {
            fn lt(bytes: bool, x: Group, y: Group) bool {
                return if (bytes) x.site.bytes > y.site.bytes else x.site.count > y.site.count;
            }
        }.lt);
        try w.print("\n  top call sites by {s}:\n", .{if (by_bytes) "bytes" else "count"});
        try w.print("  {s:>10} {s:>12} {s:>8}  {s:<11} {s}\n", .{ "MB", "count", "avg B", "allocator", "site" });
        for (groups.items[0..@min(top_n, groups.items.len)]) |g| {
            try w.print("  {f} {d:>12} {d:>8}  {s:<11} ", .{ mb(g.site.bytes), g.site.count, g.site.bytes / @max(1, g.site.count), @tagName(g.kind) });
            try sym.write(w, g.addr);
            try w.writeByte('\n');
            if (!with_stacks) continue;
            // the stacks reaching this site, heaviest first (already sorted by bytes)
            for (merged.items[g.first..][0..@min(stacks_per_site, g.len)]) |m| {
                try w.print("  {s:>10} {d:>12}  {d:>3}% ", .{ "", m.site.count, m.site.bytes * 100 / @max(1, g.site.bytes) });
                for (m.key.frames[m.at + 1 ..], 0..) |fr, i| {
                    if (fr == 0) break;
                    try w.writeAll(if (i == 0) "<- " else " <- ");
                    try sym.writeName(w, fr);
                }
                try w.writeByte('\n');
            }
        }
    }
}

/// Bytes as megabytes with one decimal ("0.3"), for a peak that would round to 0.
fn mb(bytes: u64) MbText {
    return .{ .bytes = bytes };
}
const MbText = struct {
    bytes: u64,
    pub fn format(self: MbText, w: *std.Io.Writer) std.Io.Writer.Error!void {
        const tenths = self.bytes * 10 >> 20;
        var buf: [32]u8 = undefined;
        const txt = std.fmt.bufPrint(&buf, "{d}.{d}", .{ tenths / 10, tenths % 10 }) catch unreachable;
        try w.alignBufferOptions(txt, .{ .width = 10, .alignment = .right });
    }
};

const top_n = 25;
const stacks_per_site = 3;

fn peakRssMb() u64 {
    if (builtin.os.tag != .linux) return 0;
    const ru = std.posix.getrusage(std.posix.rusage.SELF);
    return @as(u64, @intCast(ru.maxrss)) >> 10; // Linux reports KB
}

/// Return address -> `function file:line`, from the binary's own debug info; raw hex when the
/// lookup fails.
const Symbolizer = struct {
    io: std.Io,
    arena: Allocator,
    cache: std.AutoHashMapUnmanaged(usize, ?std.debug.Symbol) = .empty,

    fn lookup(self: *Symbolizer, addr: usize) ?std.debug.Symbol {
        const g = self.cache.getOrPut(self.arena, addr) catch return null;
        if (g.found_existing) return g.value_ptr.*;
        g.value_ptr.* = blk: {
            const di = std.debug.getSelfDebugInfo() catch break :blk null;
            var out: std.ArrayList(std.debug.Symbol) = .empty;
            // a return address points AFTER the call; step back into it for the right line
            di.getSymbols(self.io, self.arena, self.arena, addr -| 1, false, &out) catch break :blk null;
            break :blk if (out.items.len > 0) out.items[0] else null;
        };
        return g.value_ptr.*;
    }

    /// The frame that is the call site: the first one outside Zig's standard library (an
    /// allocator's own frames, a container growing). Falls back to the first frame.
    fn siteIndex(self: *Symbolizer, frames: *const [depth]usize) !u8 {
        for (frames, 0..) |fr, i| {
            if (fr == 0) break;
            const s = self.lookup(fr) orelse return @intCast(i);
            const loc = s.source_location orelse return @intCast(i);
            if (std.mem.indexOf(u8, loc.file_name, "/lib/std/") == null) return @intCast(i);
        }
        return 0;
    }

    fn write(self: *Symbolizer, w: *std.Io.Writer, addr: usize) !void {
        const s = self.lookup(addr) orelse return w.print("0x{x}", .{addr});
        try w.writeAll(s.name orelse "?");
        if (s.source_location) |loc| try w.print("  {s}:{d}", .{ std.fs.path.basename(loc.file_name), loc.line });
    }

    fn writeName(self: *Symbolizer, w: *std.Io.Writer, addr: usize) !void {
        const s = self.lookup(addr) orelse return w.print("0x{x}", .{addr});
        try w.writeAll(s.name orelse "?");
    }
};

test "perfmem: a counting wrapper counts and tracks live/peak for gpa" {
    const before = blk: {
        var s: u64 = 0;
        var it = blocks.load(.acquire);
        while (it) |b| : (it = b.next) s += b.stats[@intFromEnum(Kind.gpa)].allocs;
        break :blk s;
    };
    var c: Counting = .{ .backing = std.testing.allocator, .kind = .gpa };
    const al = c.allocator();
    const live0 = live[@intFromEnum(Kind.gpa)].load(.monotonic);
    const x = try al.alloc(u8, 100);
    try std.testing.expectEqual(live0 + 100, live[@intFromEnum(Kind.gpa)].load(.monotonic));
    try std.testing.expect(peak[@intFromEnum(Kind.gpa)].load(.monotonic) >= live0 + 100);
    al.free(x);
    try std.testing.expectEqual(live0, live[@intFromEnum(Kind.gpa)].load(.monotonic));
    var s: u64 = 0;
    var it = blocks.load(.acquire);
    while (it) |b| : (it = b.next) s += b.stats[@intFromEnum(Kind.gpa)].allocs;
    try std.testing.expectEqual(before + 1, s);
}
