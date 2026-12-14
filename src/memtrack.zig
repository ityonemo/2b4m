//! MEMSTATS probe (TEMPORARY): a tracking allocator that attributes every `alloc` to its
//! caller's return address and tallies total bytes per site. At run end, `report` prints the
//! top sites by bytes — pinpointing which call site grows `ctx.arena` to ~22 GB. Delete when
//! the leak is located.

const std = @import("std");

// NO LOCK: this probe is run at -j1 (single worker), so the arena allocs are serialized.
var sites: std.AutoHashMapUnmanaged(usize, Site) = .empty;
var tracking: std.mem.Allocator = undefined;
var armed: bool = false;

const Site = struct { bytes: usize = 0, count: usize = 0 };

pub fn wrap(backing: std.mem.Allocator) std.mem.Allocator {
    tracking = backing;
    armed = true;
    return .{ .ptr = undefined, .vtable = &vtable };
}

const vtable: std.mem.Allocator.VTable = .{
    .alloc = allocFn,
    .resize = resizeFn,
    .remap = remapFn,
    .free = freeFn,
};

// STACK ATTRIBUTION (needs `-Dframe-pointers=true`): one return address names only the innermost
// caller, which for a generic container (a hash map's growIfNeeded) is the container itself.
// With frame pointers, record the first `depth` return addresses of each distinct stack.
const depth = 6;
const Stack = struct { bytes: usize = 0, count: usize = 0, frames: [depth]usize = @splat(0) };
var stacks: std.AutoHashMapUnmanaged(u64, Stack) = .empty;
fn walkStack(out: *[depth]usize) void {
    var fp = @frameAddress();
    var n: usize = 0;
    while (n < depth) {
        if (fp == 0 or fp & 7 != 0) break;
        const next_fp = @as(*const usize, @ptrFromInt(fp)).*;
        const ret = @as(*const usize, @ptrFromInt(fp + 8)).*;
        if (ret == 0) break;
        out[n] = ret;
        n += 1;
        if (next_fp <= fp or next_fp - fp > (1 << 24)) break;
        fp = next_fp;
    }
}
fn noteStack(len: usize) void {
    if (@import("builtin").omit_frame_pointer) return;
    var frames: [depth]usize = @splat(0);
    walkStack(&frames);
    var h: u64 = 1469598103934665603;
    for (frames) |f| h = (h ^ f) *% 1099511628211;
    const g = stacks.getOrPut(std.heap.page_allocator, h) catch return;
    if (!g.found_existing) g.value_ptr.* = .{ .frames = frames };
    g.value_ptr.bytes += len;
    g.value_ptr.count += 1;
}

fn allocFn(_: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
    const p = tracking.vtable.alloc(tracking.ptr, len, alignment, ret_addr);
    if (p != null and armed and on) noteStack(len);
    if (p != null and armed and on) {
        const gop = sites.getOrPut(std.heap.page_allocator, ret_addr) catch return p;
        if (!gop.found_existing) gop.value_ptr.* = .{};
        gop.value_ptr.bytes += len;
        gop.value_ptr.count += 1;
    }
    return p;
}

fn resizeFn(_: *anyopaque, buf: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) bool {
    return tracking.vtable.resize(tracking.ptr, buf, alignment, new_len, ret_addr);
}

fn remapFn(_: *anyopaque, buf: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
    return tracking.vtable.remap(tracking.ptr, buf, alignment, new_len, ret_addr);
}

fn freeFn(_: *anyopaque, buf: []u8, alignment: std.mem.Alignment, ret_addr: usize) void {
    tracking.vtable.free(tracking.ptr, buf, alignment, ret_addr);
}

const Entry = struct { addr: usize, site: Site };

/// The probes report only when `B4M_MEMTRACK` is set. They are investigation scaffolding and
/// may be removed wholesale; nothing should come to depend on their output.
pub var on: bool = false; // set once by `main` from the environment
pub fn enabled() bool {
    return on;
}

pub fn report() void {
    if (!enabled()) return;
    // collect, sort by bytes desc, print top 20.
    var list: std.ArrayListUnmanaged(Entry) = .empty;
    var it = sites.iterator();
    while (it.next()) |e| list.append(std.heap.page_allocator, .{ .addr = e.key_ptr.*, .site = e.value_ptr.* }) catch {};
    std.mem.sort(Entry, list.items, {}, struct {
        fn lt(_: void, a: Entry, b: Entry) bool {
            return a.site.bytes > b.site.bytes;
        }
    }.lt);
    var total: usize = 0;
    for (list.items) |e| total += e.site.bytes;
    std.debug.print("[memtrack] ctx.arena allocation sites: {d} sites, {d} MB total (fresh allocations only; in-place growth is not counted)\n", .{ list.items.len, total >> 20 });
    for (list.items) |e| {
        std.debug.print("[memsite] {d} {d} 0x{x}\n", .{ e.site.bytes, e.site.count, e.addr });
    }
    var sit = stacks.valueIterator();
    while (sit.next()) |st| {
        std.debug.print("[memstack] {d} {d}", .{ st.bytes, st.count });
        for (st.frames) |f| std.debug.print(" 0x{x}", .{f});
        std.debug.print("\n", .{});
    }
}
