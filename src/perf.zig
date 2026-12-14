//! PERFORMANCE COUNTERS (`check --perf`): a fixed set of named event counts, always compiled in
//! and always counting. `--perf` only decides whether the table is printed.
//!
//! Each thread counts into its own `Block`, so a bump is a plain read-add-write with no lock and
//! no atomic. A block is allocated on the thread's first bump and linked into a global list that
//! outlives the thread (engine workers can exit before the report), and `report` sums the list
//! once the run has quiesced.
//!
//! SYNTHETIC vs NATURAL: node counts are split by what the node is FOR. A thread counts as
//! working for an accelerant while it is inside an accelerant's `read`/`decide`/`certify`, and
//! for the whole of a ProveTask run that checks a synthetic decl (`withSynthetic`). Everything
//! else — modelling included — is natural.

const std = @import("std");

pub const Counter = enum {
    // nodes, split by purpose (totals are derived in the report)
    syntax_nodes_natural,
    syntax_nodes_synthetic,
    term_nodes_natural,
    term_nodes_synthetic,
    // syntax nodes by the code that created them
    syntax_nodes_parser,
    syntax_nodes_expand,
    syntax_nodes_delaborate,
    syntax_nodes_elaborate,
    syntax_nodes_fetch,
    syntax_nodes_prove,
    syntax_nodes_accelerant,
    // expansion
    expand_calls,
    expand_memo_hits,
    expand_proofs,
    // proving
    prove_runs,
    kernel_steps,
    tautology_steps,
    term_expr_calls,
    synthetics_registered,
    facts_published,
    // engine
    tasks_racked,
    tasks_suspended,
    // scratch
    scratch_borrows,
    scratch_overflows,

    pub fn describe(self: Counter) []const u8 {
        return switch (self) {
            .syntax_nodes_natural => "syntax nodes created for ordinary checking (modelling included)",
            .syntax_nodes_synthetic => "syntax nodes created for an accelerant or the check of its synthetic",
            .term_nodes_natural => "new term-pool nodes for ordinary checking",
            .term_nodes_synthetic => "new term-pool nodes for an accelerant or its synthetic",
            .syntax_nodes_parser => "syntax nodes created by the parser",
            .syntax_nodes_expand => "syntax nodes created by expansion",
            .syntax_nodes_delaborate => "syntax nodes created by delaboration (term -> syntax)",
            .syntax_nodes_elaborate => "syntax nodes created by elaboration",
            .syntax_nodes_fetch => "syntax nodes created by fetch tasks",
            .syntax_nodes_prove => "syntax nodes created by prove tasks",
            .syntax_nodes_accelerant => "syntax nodes created by accelerant code directly",
            .expand_calls => "Expand.expandExpr calls",
            .expand_memo_hits => "expandExpr calls answered by the per-proof memo",
            .expand_proofs => "proof expansions started (Expand.expandProofResumable)",
            .prove_runs => "ProveTask.run entries (resumptions included)",
            .kernel_steps => "steps checked by the kernel",
            .tautology_steps => "steps emitted by tautology certificates",
            .term_expr_calls => "Builder.termExpr calls (accelerant delaborations)",
            .synthetics_registered => "synthetic proofs registered (one per step per space)",
            .facts_published => "facts committed as proven (schemas included)",
            .tasks_racked => "tasks placed on the run queue",
            .tasks_suspended => "tasks parked waiting on another",
            .scratch_borrows => "scratch arenas borrowed (src/scratch.zig)",
            .scratch_overflows => "scratch borrows nested past max_depth (own arena each)",
        };
    }
};

const n_counters = @typeInfo(Counter).@"enum".fields.len;

const Block = struct {
    counts: [n_counters]u64 = @splat(0),
    next: ?*Block = null,
};

/// Every thread's block, newest first. Pushed lock-free; never popped.
var blocks: std.atomic.Value(?*Block) = .init(null);
threadlocal var mine: ?*Block = null;
threadlocal var synthetic_depth: u32 = 0;

fn register() *Block {
    // page_allocator: a block must outlive its thread, and this runs once per thread.
    const b = std.heap.page_allocator.create(Block) catch @panic("perf: out of memory");
    b.* = .{};
    var head = blocks.load(.acquire);
    while (true) {
        b.next = head;
        head = blocks.cmpxchgWeak(head, b, .release, .acquire) orelse break;
    }
    mine = b;
    return b;
}

pub inline fn add(comptime which: Counter, n: u64) void {
    const b = mine orelse register();
    b.counts[@intFromEnum(which)] += n;
}

pub inline fn bump(comptime which: Counter) void {
    add(which, 1);
}

/// The code that created a syntax node (see `ast.createExpr`).
pub const Source = enum { parser, expand, delaborate, elaborate, fetch, prove, accelerant };

pub inline fn syntaxNode(comptime source: Source) void {
    const b = mine orelse register();
    b.counts[@intFromEnum(@field(Counter, "syntax_nodes_" ++ @tagName(source)))] += 1;
    const purpose: Counter = if (synthetic_depth > 0) .syntax_nodes_synthetic else .syntax_nodes_natural;
    b.counts[@intFromEnum(purpose)] += 1;
}

pub inline fn termNode() void {
    const b = mine orelse register();
    const purpose: Counter = if (synthetic_depth > 0) .term_nodes_synthetic else .term_nodes_natural;
    b.counts[@intFromEnum(purpose)] += 1;
}

/// Mark this thread as working for an accelerant until the matching `endSynthetic`. Nests.
pub inline fn beginSynthetic() void {
    synthetic_depth += 1;
}

pub inline fn endSynthetic() void {
    synthetic_depth -= 1;
}

/// The sum of `which` over every thread. Call only after the run has quiesced.
pub fn total(which: Counter) u64 {
    var sum: u64 = 0;
    var it = blocks.load(.acquire);
    while (it) |b| : (it = b.next) sum += b.counts[@intFromEnum(which)];
    return sum;
}

/// Print the table. Call only after the run has quiesced.
pub fn report(w: *std.Io.Writer) std.Io.Writer.Error!void {
    try w.print("perf counters:\n", .{});
    const syntax = total(.syntax_nodes_natural) + total(.syntax_nodes_synthetic);
    const terms = total(.term_nodes_natural) + total(.term_nodes_synthetic);
    try w.print("  {s:<26} {d:>14}  {s}\n", .{ "syntax_nodes", syntax, "every syntax node created" });
    try w.print("  {s:<26} {d:>14}  {s}\n", .{ "term_nodes", terms, "every new term-pool node" });
    inline for (@typeInfo(Counter).@"enum".fields) |f| {
        const c: Counter = @enumFromInt(f.value);
        try w.print("  {s:<26} {d:>14}  {s}\n", .{ f.name, total(c), c.describe() });
    }
}

test "perf: a bump lands in this thread's block and totals sum every thread" {
    const before = total(.prove_runs);
    bump(.prove_runs);
    add(.prove_runs, 2);
    const T = struct {
        fn run() void {
            bump(.prove_runs);
        }
    };
    const t = try std.Thread.spawn(.{}, T.run, .{});
    t.join();
    // the spawned thread has exited; its block is still counted.
    try std.testing.expectEqual(before + 4, total(.prove_runs));
}

test "perf: nodes count as synthetic only inside begin/endSynthetic" {
    const nat = total(.term_nodes_natural);
    const syn = total(.term_nodes_synthetic);
    termNode();
    beginSynthetic();
    termNode();
    beginSynthetic(); // nested
    termNode();
    endSynthetic();
    endSynthetic();
    termNode();
    try std.testing.expectEqual(nat + 2, total(.term_nodes_natural));
    try std.testing.expectEqual(syn + 2, total(.term_nodes_synthetic));
}
