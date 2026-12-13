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

// MEMSTATS counters: how often key hot paths run, to separate "runs once, big" from
// "runs astronomically often" (re-entry multiplication).
pub var n_run_entries: usize = 0; // ProveTask.run invocations (re-entries included)
pub var n_term_expr: usize = 0; // Builder.termExpr calls (accelerant delaboration)
pub var n_walk_process: usize = 0; // Walk process-step invocations (re-driven each resume)
pub var n_expand_proof: usize = 0; // Expand.expandProof invocations
pub var n_expand_expr: usize = 0; // Expand.expandExpr invocations (per expanded formula/arg)
// Distinct (file,name) keys that got expanded — if this is far below n_expand_proof, the same
// decl is re-expanded many times (across imports / per schema-instance).
var expand_keys: std.AutoHashMapUnmanaged(u64, void) = .empty;
pub fn noteExpandKey(file: u32, name: u32) void {
    const k = (@as(u64, file) << 32) | @as(u64, name);
    _ = expand_keys.getOrPut(std.heap.page_allocator, k) catch return;
}

// AST NODE CENSUS — count nodes by population to resolve "is the 10 GB really AST?".
pub var n_nodes_parser: usize = 0; // ast.Expr created by the parser (REAL source AST)
pub var n_nodes_delaborate: usize = 0; // ast.Expr created by Delaborate (SYNTHETIC, termExpr storm)
pub var n_nodes_expand: usize = 0; // ast.Expr created by Expand (expanded AST)
pub var bytes_parser: usize = 0; // total bytes of parser-created AST
pub var bytes_delaborate: usize = 0; // total bytes of Delaborate-created AST
pub var bytes_expand: usize = 0; // total bytes of Expand-created AST
pub fn noteNode(which: *usize, bytes_acc: *usize, sz: usize) void {
    which.* += 1;
    bytes_acc.* += sz;
}

// A counting allocator that passes through to a backing allocator while tallying every alloc
// (count + bytes). Used to wrap the PARSER's arena, so all real-AST allocation is measured
// exactly (the parser allocates AST + a little bookkeeping on this arena). `n_nodes_parser`
// here counts ALLOCATIONS, not strictly Expr nodes, but on the parse arena that is ~all AST.
var parse_backing: std.mem.Allocator = undefined;
pub fn wrapParse(backing: std.mem.Allocator) std.mem.Allocator {
    parse_backing = backing;
    return .{ .ptr = undefined, .vtable = &parse_vtable };
}
const parse_vtable: std.mem.Allocator.VTable = .{
    .alloc = struct {
        fn f(_: *anyopaque, len: usize, a: std.mem.Alignment, ra: usize) ?[*]u8 {
            const p = parse_backing.vtable.alloc(parse_backing.ptr, len, a, ra);
            if (p != null) {
                n_nodes_parser += 1;
                bytes_parser += len;
            }
            return p;
        }
    }.f,
    .resize = struct {
        fn f(_: *anyopaque, b: []u8, a: std.mem.Alignment, n: usize, ra: usize) bool {
            return parse_backing.vtable.resize(parse_backing.ptr, b, a, n, ra);
        }
    }.f,
    .remap = struct {
        fn f(_: *anyopaque, b: []u8, a: std.mem.Alignment, n: usize, ra: usize) ?[*]u8 {
            return parse_backing.vtable.remap(parse_backing.ptr, b, a, n, ra);
        }
    }.f,
    .free = struct {
        fn f(_: *anyopaque, b: []u8, a: std.mem.Alignment, ra: usize) void {
            parse_backing.vtable.free(parse_backing.ptr, b, a, ra);
        }
    }.f,
};
pub var n_real_theorems: usize = 0; // parsed `theorem` decls
// Delaborate DAG-flattening measurement: total node visits vs distinct TermIds, summed over
// all `go` calls. If visits >> distinct, delaborate is de-sharing an interned DAG into a tree.
pub var delab_visits: usize = 0;
pub var delab_distinct: usize = 0;
pub var delab_max_visits: usize = 0; // the single largest `go` call (node count)
pub var delab_max_distinct: usize = 0; // distinct TermIds in that largest call
pub var n_synth_published: usize = 0; // publishSchema calls (synthetic schema publications)
var synth_names: std.AutoHashMapUnmanaged(u32, void) = .empty; // distinct synthetic schema names
pub fn noteSynthName(name: u32) void {
    _ = synth_names.getOrPut(std.heap.page_allocator, name) catch return;
}
pub fn synthDistinct() usize {
    return synth_names.count();
}
pub fn bump(counter: *usize) void {
    counter.* += 1;
}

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

fn allocFn(_: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
    const p = tracking.vtable.alloc(tracking.ptr, len, alignment, ret_addr);
    if (p != null and armed) {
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

pub fn report() void {
    // collect, sort by bytes desc, print top 20.
    var list: std.ArrayListUnmanaged(Entry) = .empty;
    var it = sites.iterator();
    while (it.next()) |e| list.append(std.heap.page_allocator, .{ .addr = e.key_ptr.*, .site = e.value_ptr.* }) catch {};
    std.mem.sort(Entry, list.items, {}, struct {
        fn lt(_: void, a: Entry, b: Entry) bool {
            return a.site.bytes > b.site.bytes;
        }
    }.lt);
    std.debug.print("[memtrack] counters: run_entries={d} term_expr={d} walk_process={d}\n", .{ n_run_entries, n_term_expr, n_walk_process });
    std.debug.print("[memtrack] expand: expandProof={d} expandExpr={d} distinct_decls={d}\n", .{ n_expand_proof, n_expand_expr, expand_keys.count() });
    std.debug.print("[memtrack] AST nodes: parser={d} delaborate={d} expand={d}\n", .{ n_nodes_parser, n_nodes_delaborate, n_nodes_expand });
    std.debug.print("[memtrack] AST bytes: parser={d}MB delaborate={d}MB expand={d}MB  total={d}MB\n", .{ bytes_parser >> 20, bytes_delaborate >> 20, bytes_expand >> 20, (bytes_parser + bytes_delaborate + bytes_expand) >> 20 });
    const ast = @import("ast.zig");
    std.debug.print("[memtrack] node sizes: Expr={d}B Step={d}B Decl={d}B\n", .{ @sizeOf(ast.Expr), @sizeOf(ast.Step), @sizeOf(ast.Decl) });
    if (n_real_theorems > 0) std.debug.print("[memtrack] nodes/real-theorem: parser={d}\n", .{n_nodes_parser / n_real_theorems});
    if (synthDistinct() > 0) std.debug.print("[memtrack] nodes/synth-theorem: delaborate={d} expand-per-distinct-decl={d}\n", .{ n_nodes_delaborate / synthDistinct(), n_nodes_expand / @max(1, expand_keys.count()) });
    std.debug.print("[memtrack] delaborate DAG-flatten: visits={d} distinct={d} (sharing-lost {d}.{d}x)  largest go: {d} visits / {d} distinct\n", .{ delab_visits, delab_distinct, if (delab_distinct > 0) delab_visits / delab_distinct else 0, if (delab_distinct > 0) (delab_visits * 10 / delab_distinct) % 10 else 0, delab_max_visits, delab_max_distinct });
    std.debug.print("[memtrack] theorems: real={d}  synth_published={d}  synth_distinct={d}  (double-tap ratio {d}.{d}x)\n", .{ n_real_theorems, n_synth_published, synthDistinct(), if (synthDistinct() > 0) n_synth_published / synthDistinct() else 0, if (synthDistinct() > 0) (n_synth_published * 10 / synthDistinct()) % 10 else 0 });
    std.debug.print("[memtrack] top ctx.arena allocation sites by bytes:\n", .{});
    var shown: usize = 0;
    for (list.items) |e| {
        if (shown >= 20) break;
        std.debug.print("[memtrack]   {d:>8} MB  x{d:<8}  ret_addr=0x{x}\n", .{ e.site.bytes >> 20, e.site.count, e.addr });
        shown += 1;
    }
}
