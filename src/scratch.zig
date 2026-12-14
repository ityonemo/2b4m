//! Per-thread reusable scratch arenas.
//!
//! A function that needs throwaway memory for the length of one call (a work stack, a visited
//! set, a file it reads and parses) borrows an arena here instead of building one on the GPA:
//!
//!     var scratch = scratch.borrow();
//!     defer scratch.release();
//!     const a = scratch.allocator();
//!
//! Each thread keeps a stack of arenas, one per nesting depth. `borrow` takes the arena at the
//! thread's current depth and steps the depth up; `release` resets that arena and steps back
//! down. A call that borrows while an outer call holds a borrow gets the NEXT arena, so an inner
//! reset never touches an outer call's memory. A reset keeps up to `retain_limit` bytes of the
//! arena's chunks, so after warm-up a borrow allocates nothing from the backing allocator.
//!
//! Rules:
//! - release in reverse order of borrow: `defer release()` straight after `borrow()`.
//! - nothing allocated from a borrow may outlive its release.
//! - a borrow never spans a task suspension; tasks suspend by returning, so a call-scoped
//!   borrow cannot. The engine's threads are OS threads (`std.Io.Threaded`), never fibers, so
//!   thread-local state is never shared between two interleaved calls.
//!
//! Past `max_depth` nested borrows a borrow builds its own arena and frees it on release.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ArenaAllocator = std.heap.ArenaAllocator;
const perf = @import("perf.zig");

/// Chunk bytes a depth's arena keeps across a reset; anything above goes back to `backing`.
pub const retain_limit = 1 << 20;
/// Nested borrows served from the thread's stack; deeper ones build their own arena.
pub const max_depth = 64;

/// Where scratch arenas take their chunks. Set by `newContext`, before any worker starts.
pub var backing: Allocator = std.heap.smp_allocator;

const Slot = struct {
    state: ArenaAllocator.State = .init,
    /// the allocator `state`'s chunks came from (null: none yet); a slot whose chunks came from
    /// an older `backing` returns them there before taking new ones.
    child: ?Allocator = null,
};

threadlocal var slots: [max_depth]Slot = @splat(.{});
threadlocal var depth: u32 = 0;

pub const Borrow = struct {
    arena: ArenaAllocator,
    /// the stack depth this borrow took, or null for an overflow borrow with its own arena.
    slot: ?u32,

    pub fn allocator(self: *Borrow) Allocator {
        return self.arena.allocator();
    }

    pub fn release(self: *Borrow) void {
        const i = self.slot orelse return self.arena.deinit();
        std.debug.assert(depth == i + 1); // released out of order
        _ = self.arena.reset(.{ .retain_with_limit = retain_limit });
        slots[i] = .{ .state = self.arena.state, .child = self.arena.child_allocator };
        depth = i;
    }
};

pub fn borrow() Borrow {
    perf.bump(.scratch_borrows);
    if (depth >= max_depth) {
        perf.bump(.scratch_overflows);
        return .{ .arena = .init(backing), .slot = null };
    }
    const i = depth;
    depth = i + 1;
    const slot = &slots[i];
    if (slot.child) |child| if (!sameAllocator(child, backing)) {
        slot.state.promote(child).deinit();
        slot.* = .{};
    };
    return .{ .arena = slot.state.promote(backing), .slot = i };
}

/// Return every chunk this thread's slots retain. Call when a thread is done borrowing for good
/// (a worker's exit); borrowing again afterwards is fine and starts cold.
pub fn releaseThread() void {
    std.debug.assert(depth == 0);
    for (&slots) |*slot| {
        if (slot.child) |child| slot.state.promote(child).deinit();
        slot.* = .{};
    }
}

fn sameAllocator(a: Allocator, b: Allocator) bool {
    return a.ptr == b.ptr and a.vtable == b.vtable;
}

test "scratch: nested borrows use distinct arenas and an inner reset spares the outer" {
    var outer = borrow();
    defer outer.release();
    const keep = try outer.allocator().alloc(u8, 64);
    @memset(keep, 0xAB);
    {
        var inner = borrow();
        defer inner.release();
        const junk = try inner.allocator().alloc(u8, 4096);
        @memset(junk, 0xCD);
    }
    for (keep) |b| try std.testing.expectEqual(@as(u8, 0xAB), b);
    {
        var again = borrow(); // the same depth as `inner` was: reused, not rebuilt
        defer again.release();
        try std.testing.expect(again.slot.? == outer.slot.? + 1);
    }
}

test "scratch: borrows past max_depth get their own arena" {
    var held: [max_depth + 2]Borrow = undefined;
    for (&held) |*b| {
        b.* = borrow();
        _ = try b.allocator().alloc(u8, 16);
    }
    try std.testing.expect(held[max_depth - 1].slot != null);
    try std.testing.expect(held[max_depth].slot == null);
    var i = held.len;
    while (i > 0) {
        i -= 1;
        held[i].release();
    }
    try std.testing.expectEqual(@as(u32, 0), depth);
    releaseThread();
}
