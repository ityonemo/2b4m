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
// EXPAND ATTRIBUTION (-j1 only): which entry point drives expandExpr. `tag` is set by the
// caller just before it enters Expand. 0=untagged 1=Demand.factStatement 2=Fetch.guard
// 3=Fetch.requires 4=Prove.axiom/hole/instance-formula 5=expandProof 6=expandStatedFormula
pub var tag: usize = 0;
pub var tag_calls: [8]usize = @splat(0);
pub var tag_suspended: [8]usize = @splat(0);
pub var tag_exprs: [8]usize = @splat(0);
var tag_keys: [8]std.AutoHashMapUnmanaged(usize, void) = @splat(.empty);
pub var run_calls: usize = 0;
pub var run_distinct_sum: usize = 0;
pub var run_dup_runs: usize = 0;
pub var run_dup_calls: usize = 0;
pub var run_dup_distinct: usize = 0;
var run_set: std.AutoHashMapUnmanaged(usize, void) = .empty;
var run_n: usize = 0;
pub fn runBegin() void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    run_set.clearRetainingCapacity();
    run_n = 0;
}
pub var cur_name: []const u8 = "?";
pub var cur_instance: bool = false;
const Bucket = struct { runs: usize = 0, calls: usize = 0, distinct: usize = 0 };
var by_prefix: std.StringHashMapUnmanaged(Bucket) = .empty;
fn prefixOf(n: []const u8) []const u8 {
    var i: usize = 0;
    while (i < n.len and (std.ascii.isAlphabetic(n[i]) or n[i] == '_')) i += 1;
    // a REAL theorem's name is all letters: fold those into one bucket
    if (i == n.len) return if (cur_instance) "(instance of a parsed schema)" else "(parsed-theorem)";
    return n[0..i];
}
pub fn reportPrefixes() void {
    var it = by_prefix.iterator();
    while (it.next()) |e| std.debug.print("[memtrack] runs by decl kind {s:<28} runs={d:<7} calls={d:<9} distinct-roots={d}\n", .{ e.key_ptr.*, e.value_ptr.runs, e.value_ptr.calls, e.value_ptr.distinct });
}
pub fn runEnd() void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    {
        const pa = std.heap.page_allocator;
        const k = pa.dupe(u8, prefixOf(cur_name)) catch "?";
        const g = by_prefix.getOrPut(pa, k) catch unreachable;
        if (!g.found_existing) g.value_ptr.* = .{};
        g.value_ptr.runs += 1;
        g.value_ptr.calls += run_n;
        g.value_ptr.distinct += run_set.count();
    }
    run_calls += run_n;
    run_distinct_sum += run_set.count();
    if (run_n > run_set.count() * 2) {
        run_dup_runs += 1;
        run_dup_calls += run_n;
        run_dup_distinct += run_set.count();
    }
}
pub fn noteTagFormula(formula: usize) void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    run_n += 1;
    _ = run_set.getOrPut(std.heap.page_allocator, formula) catch {};
    tag_exprs[tag] += 1;
    _ = tag_keys[tag].getOrPut(std.heap.page_allocator, formula) catch return;
}
pub fn reportTags() void {
    const names = [_][]const u8{ "untagged", "Demand.factStatement", "Fetch.guard", "Fetch.requires", "Prove.formula", "expandProof", "statedFormula", "-" };
    for (names, 0..) |n, i| {
        if (tag_calls[i] == 0 and tag_exprs[i] == 0) continue;
        std.debug.print("[memtrack] expand by entry {s:<22} calls={d:<8} suspended={d:<8} expandExpr={d:<9} distinct_formulas={d}\n", .{ n, tag_calls[i], tag_suspended[i], tag_exprs[i], tag_keys[i].count() });
    }
}
pub var n_expand_in_define: usize = 0; // expandExpr calls whose env is inside a define substitution
// distinct (formula-ptr, env-def-ptr) expandExpr roots — total vs distinct = re-expansion waste.
var expand_expr_keys: std.AutoHashMapUnmanaged(u64, void) = .empty;
var expand_formula_keys: std.AutoHashMapUnmanaged(usize, void) = .empty;
pub fn noteExpandExprKey(formula: usize, env: usize) void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    _ = expand_expr_keys.getOrPut(std.heap.page_allocator, (@as(u64, @truncate(formula)) << 20) ^ @as(u64, @truncate(env))) catch return;
    _ = expand_formula_keys.getOrPut(std.heap.page_allocator, formula) catch return;
}
pub fn expandFormulaDistinct() usize {
    return expand_formula_keys.count();
}
pub fn expandExprDistinct() usize {
    return expand_expr_keys.count();
}
// Distinct (file,name) keys that got expanded — if this is far below n_expand_proof, the same
// decl is re-expanded many times (across imports / per schema-instance).
var expand_keys: std.AutoHashMapUnmanaged(u64, void) = .empty;
pub fn noteExpandKey(file: u32, name: u32) void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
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
    if (!on) return; // the maps below are unlocked: single-threaded runs only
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
    std.debug.print("[memtrack] counters: run_entries={d} term_expr={d} walk_process={d}\n", .{ n_run_entries, n_term_expr, n_walk_process });
    reportTags();
    reportProofRuns();
    reportPrefixes();
    std.debug.print("[memtrack] expand: expandProof={d} expandExpr={d} distinct(formula+env)={d} distinct(formula-only)={d}\n", .{ n_expand_proof, n_expand_expr, expandExprDistinct(), expandFormulaDistinct() });
    std.debug.print("[memtrack] AST nodes: parser={d} delaborate={d} expand={d}\n", .{ n_nodes_parser, n_nodes_delaborate, n_nodes_expand });
    std.debug.print("[memtrack] AST bytes: parser={d}MB delaborate={d}MB expand={d}MB  total={d}MB\n", .{ bytes_parser >> 20, bytes_delaborate >> 20, bytes_expand >> 20, (bytes_parser + bytes_delaborate + bytes_expand) >> 20 });
    const ast = @import("ast.zig");
    std.debug.print("[memtrack] node sizes: Expr={d}B Step={d}B Decl={d}B\n", .{ @sizeOf(ast.Expr), @sizeOf(ast.Step), @sizeOf(ast.Decl) });
    if (n_real_theorems > 0) std.debug.print("[memtrack] nodes/real-theorem: parser={d}\n", .{n_nodes_parser / n_real_theorems});
    if (synthDistinct() > 0) std.debug.print("[memtrack] nodes/synth-theorem: delaborate={d} expand-per-distinct-decl={d}\n", .{ n_nodes_delaborate / synthDistinct(), n_nodes_expand / @max(1, expand_keys.count()) });
    std.debug.print("[memtrack] delaborate DAG-flatten: visits={d} distinct={d} (sharing-lost {d}.{d}x)  largest go: {d} visits / {d} distinct\n", .{ delab_visits, delab_distinct, if (delab_distinct > 0) delab_visits / delab_distinct else 0, if (delab_distinct > 0) (delab_visits * 10 / delab_distinct) % 10 else 0, delab_max_visits, delab_max_distinct });
    std.debug.print("[memtrack] theorems: real={d}  synth_published={d}  synth_distinct={d}  (double-tap ratio {d}.{d}x)\n", .{ n_real_theorems, n_synth_published, synthDistinct(), if (synthDistinct() > 0) n_synth_published / synthDistinct() else 0, if (synthDistinct() > 0) (n_synth_published * 10 / synthDistinct()) % 10 else 0 });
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

// PROOF-RUN ATTRIBUTION (-j1): expandExpr volume per expandProof call, split by outcome and by
// whether this (formula, model, arena-kind) was already expanded to completion before.
pub var pr_first_ready: usize = 0;
pub var pr_repeat_ready: usize = 0;
pub var pr_suspended: usize = 0;
pub var pr_n_first: usize = 0;
pub var pr_n_repeat: usize = 0;
pub var pr_n_susp: usize = 0;
pub var pr_max_susp_per_key: usize = 0;
var pr_ready_keys: std.AutoHashMapUnmanaged(u64, void) = .empty;
var pr_susp_keys: std.AutoHashMapUnmanaged(u64, usize) = .empty;
pub fn noteProofRun(key: u64, spent: usize, suspended: bool) void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    const pa = std.heap.page_allocator;
    if (suspended) {
        pr_suspended += spent;
        pr_n_susp += 1;
        const g = pr_susp_keys.getOrPut(pa, key) catch return;
        if (!g.found_existing) g.value_ptr.* = 0;
        g.value_ptr.* += 1;
        if (g.value_ptr.* > pr_max_susp_per_key) pr_max_susp_per_key = g.value_ptr.*;
        return;
    }
    const g = pr_ready_keys.getOrPut(pa, key) catch return;
    if (g.found_existing) {
        pr_repeat_ready += spent;
        pr_n_repeat += 1;
    } else {
        pr_first_ready += spent;
        pr_n_first += 1;
    }
}
pub var mr_universe: usize = 0;
pub var mr_model: usize = 0;
var mr_by_model: std.AutoHashMapUnmanaged(u64, usize) = .empty;
var mr_models_per_formula: std.AutoHashMapUnmanaged(usize, usize) = .empty;
pub fn noteModelRun(model: u64, formula: usize, spent: usize, universe: bool) void {
    if (!on) return; // the maps below are unlocked: single-threaded runs only
    const pa = std.heap.page_allocator;
    if (universe) mr_universe += spent else mr_model += spent;
    const g = mr_by_model.getOrPut(pa, model) catch return;
    if (!g.found_existing) g.value_ptr.* = 0;
    g.value_ptr.* += spent;
    const f = mr_models_per_formula.getOrPut(pa, formula) catch return;
    if (!f.found_existing) f.value_ptr.* = 0;
    f.value_ptr.* += 1;
}
pub fn reportProofRuns() void {
    std.debug.print("[memtrack] intra-run sharing: calls={d} sum-of-distinct-roots={d} | runs with >2x dup: n={d} calls={d} distinct={d}\n", .{ run_calls, run_distinct_sum, run_dup_runs, run_dup_calls, run_dup_distinct });
    std.debug.print("[memtrack] expandProof exprs: universe={d} under-a-model={d} distinct-models={d} distinct-source-proofs={d}\n", .{ mr_universe, mr_model, mr_by_model.count(), mr_models_per_formula.count() });
    var hist: [8]usize = @splat(0);
    var it = mr_models_per_formula.valueIterator();
    while (it.next()) |v| {
        const b: usize = if (v.* == 1) 0 else if (v.* <= 2) 1 else if (v.* <= 4) 2 else if (v.* <= 8) 3 else if (v.* <= 16) 4 else if (v.* <= 32) 5 else if (v.* <= 64) 6 else 7;
        hist[b] += 1;
    }
    std.debug.print("[memtrack] runs per source proof: 1={d} 2={d} 3-4={d} 5-8={d} 9-16={d} 17-32={d} 33-64={d} 65+={d}\n", .{ hist[0], hist[1], hist[2], hist[3], hist[4], hist[5], hist[6], hist[7] });
    std.debug.print("[memtrack] expandProof runs: first-ready n={d} exprs={d} | repeat-ready n={d} exprs={d} | suspended n={d} exprs={d} (distinct keys {d}, max suspends/key {d})\n", .{ pr_n_first, pr_first_ready, pr_n_repeat, pr_repeat_ready, pr_n_susp, pr_suspended, pr_susp_keys.count(), pr_max_susp_per_key });
}
