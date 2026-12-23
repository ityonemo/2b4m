//! 2b4m core library. All proof-checking logic is exposed from here;
//! src/main.zig is a thin CLI wrapper.
//!
//! POST-FLIP (Step 8 W5): checking runs on the DEMAND ENGINE — parse tasks discover the
//! file set, the root scan racks a ProveTask per theorem, and Fetch/Prove tasks pull
//! everything cited on demand (see Engine.zig / Context.zig). The eager Elaborator and
//! `env` are gone. The Phase-5 rebuilds have landed: schemas, models, accelerants, macros,
//! holes, guarded opers, `--fast` admit-trust and `--draft` all work on the demand path;
//! the summary reports accelerated/hole buckets again.

const std = @import("std");

pub const lexer = @import("lexer.zig");
pub const ast = @import("ast.zig");
pub const parser = @import("parser.zig");
pub const diagnostics = @import("diagnostics.zig");
pub const InternPool = @import("InternPool.zig");
pub const FactKV = @import("FactKV.zig");
pub const IdentKV = @import("IdentKV.zig");
pub const term = @import("term.zig");
pub const Verify = @import("Verify.zig");
pub const Engine = @import("Engine.zig");
pub const Context = @import("Context.zig");
pub const Walk = @import("Engine/ProveTask/Walk.zig");
pub const RefScan = @import("Engine/ProveTask/RefScan.zig");
pub const Elab = @import("Engine/ProveTask/Elab.zig");
pub const Prove = @import("Engine/ProveTask/Prove.zig");
pub const Schema = @import("Engine/ProveTask/Schema.zig");
pub const Delaborate = @import("Engine/ProveTask/Delaborate.zig");
pub const Expand = @import("Engine/Expand.zig");
pub const Accelerants = @import("Accelerants.zig");
pub const smt = @import("Accelerants/smt.zig");
pub const rewrite = @import("Accelerants/rewrite.zig");
pub const EqCert = @import("Accelerants/EqCert.zig");
pub const print = @import("print.zig");
pub const kernel = @import("kernel.zig");
pub const fmt = @import("fmt.zig");
pub const literate = @import("literate.zig");
pub const index = @import("index.zig");
pub const edit = @import("edit.zig");

pub const query = @import("query.zig");
pub const debug = @import("debug.zig");

pub const ReadFileFn = Context.ReadFileFn;
pub const perf = @import("perf.zig");
pub const perfmem = @import("perfmem.zig");
pub const scratch_arenas = @import("scratch.zig");


const builtin = @import("builtin");
/// Program-wide THREAD-SAFE general-purpose allocator — the backing for TRANSIENT scratch arenas
/// (recursion work-stacks, throwaway pools) that must be RECLAIMED, distinct from the durable main
/// arena (which is never reset). `smp_allocator` in release (a process-global thread-safe singleton
/// GPA — one per process); `DebugAllocator` in debug (leak/UAF detection; its `thread_safe`
/// defaults to `!single_threaded`). The engine is single-threaded today; the thread-safe choice is
/// forward-looking (the parked-queue/lock scaffolding anticipates multithreading) but free.
var debug_gpa: std.heap.DebugAllocator(.{}) = .init;
pub fn gpa() std.mem.Allocator {
    return if (builtin.mode == .Debug) debug_gpa.allocator() else std.heap.smp_allocator;
}

/// Build a fresh demand-checking Context (interner + KV tables + shared scratchpad).
fn newContext(
    io: std.Io,
    arena_in: std.mem.Allocator,
    read_ctx: ?*anyopaque,
    read_fn: ReadFileFn,
    verify: Verify,
    std_root: []const u8,
) !*Context {
    // `--perf-memory`: count what the run asks of each allocator. Off, these are the plain
    // allocators and nothing here is in any allocation path. The wrappers live on the run arena,
    // which outlives everything allocated through them.
    const arena = if (perfmem.on) try perfmem.wrap(arena_in, arena_in, .run) else arena_in;
    const run_gpa = if (perfmem.on) try perfmem.wrap(arena_in, gpa(), .gpa) else gpa();
    // `--audit-task-arenas`: task arenas draw from the page allocator, so a freed task's pages
    // are unmapped and a stale read faults (see `Verify.audit_task_arenas`).
    const task_source = if (verify.audit_task_arenas) std.heap.page_allocator else gpa();
    const task_backing = if (perfmem.on) try perfmem.wrap(arena_in, task_source, .task_chunks) else task_source;
    scratch_arenas.backing = if (perfmem.on) try perfmem.wrap(arena_in, gpa(), .scratch) else gpa();
    const sink = try arena.create(diagnostics.Sink);
    sink.* = .init(arena);
    const interner = try arena.create(InternPool);
    interner.* = try .init(arena);
    const context = try arena.create(Context);
    context.* = .{
        .arena = arena,
        .gpa = run_gpa, // program-wide thread-safe GPA for transient scratch (see `gpa`)
        .task_backing = task_backing,
        .io = io,
        .sink = sink,
        .interner = interner,
        .facts = .init(interner),
        .idents = .init(interner),
        .read_ctx = read_ctx,
        .read_fn = read_fn,
        .verify = verify,
        .std_root = std_root,
        // the identity of a relatively-spelled file is its path against this directory
        .cwd = std.process.currentPathAlloc(io, arena) catch "",
    };
    return context;
}

/// Count the root file's checking outcome: how many local theorems are `proven` facts in
/// FactKV (published by their ProveTasks). We do NOT track how many theorems were DECLARED
/// — a file that proves zero theorems is a clean success (a declarations-only dependency).
const Counts = struct {
    proven: usize,
};

/// A single-theorem check that named a SCHEMA proves nothing: a schema is checked at its
/// instantiations by design (its ProveTask only publishes a locator), so the run would end
/// "0 facts proved" with no word of why. Say so, at the declaration. (A missing name is
/// the racked task's own diagnostic; an axiom is a legitimate statement-elaborating task.)
fn noteSchemaRoot(ctx: *Context, theorem: ?[]const u8) !void {
    const t = theorem orelse return;
    const name = try ctx.interner.internString(t);
    const decl = ctx.declOf(ctx.root_file, name) orelse return;
    const fact = ast.factOf(decl) orelse return;
    if (fact.params == null) return;
    try ctx.sink.add(@intCast(@intFromEnum(ctx.root_file)), fact.name.start, "'{s}' is a schema; it is checked at its instantiations — check a theorem that instantiates it", .{t});
}

/// `only` = a single-theorem check's theorem: the file's other theorems may have been PROVED
/// (demanded by the named one) but were not ASKED about, so they are not counted.
fn countRoot(context: *Context, only: ?[]const u8) !Counts {
    const want: ?InternPool.StrId = if (only) |t| try context.interner.internString(t) else null;
    var proven: usize = 0;
    for (context.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const root_parsed = context.parsed.get(root_idx);
        const root_source = context.files.get(root_idx).source;
        const root_pool_file = try context.fileIndex(context.files.get(root_idx).path);
        const ns = try context.interner.namespace(.universe, root_pool_file);
        for (root_parsed.decls) |decl| {
            if (decl != .theorem) continue;
            // count only LOCAL theorems (things this file sets out to PROVE); a theorem ALIAS is
            // a re-export, not a proof obligation (its origin is proved elsewhere). Under a
            // single-theorem check only the named one was ever proved, so only it counts.
            if (decl.theorem != .local) continue;
            const name_tok = ast.theoremName(decl.theorem);
            const name = try context.interner.internString(root_source[name_tok.start..name_tok.end]);
            if (want) |w| if (name != w) continue;
            if (context.facts.lookup(context.io, .{ .namespace = ns, .name = name })) |state| {
                if (state == .proven) proven += 1;
            }
        }
    }
    return .{ .proven = proven };
}

pub const CheckResult = struct {
    file: ast.File,
    sink: *diagnostics.Sink,
    declarations: usize,
    facts_proved: usize,

    pub fn ok(self: *const CheckResult) bool {
        return self.sink.list.items.len == 0;
    }
};

/// An in-memory file set for tests: a read_fn that serves these paths and nothing else.
pub const MemFile = struct { path: []const u8, source: []const u8 };
const MemFiles = struct { files: []const MemFile };
fn readMem(ctx: ?*anyopaque, _: std.mem.Allocator, path: []const u8) anyerror![]const u8 {
    const mem: *const MemFiles = @ptrCast(@alignCast(ctx.?));
    for (mem.files) |f| if (std.mem.eql(u8, f.path, path)) return f.source;
    return error.FileNotFound;
}

/// Check in-memory files as the roots of one run (a directory check over a fake tree), with
/// the full report. Every path is a root; `library` asks for the unused-axiom report.
pub fn checkSources(arena: std.mem.Allocator, files: []const MemFile, library: bool) !ProjectResult {
    var threaded: std.Io.Threaded = .init(arena, .{});
    const io = threaded.io();
    const mem = try arena.create(MemFiles);
    mem.* = .{ .files = files };
    const roots = try arena.alloc(Context.Root, files.len);
    for (files, roots) |f, *r| r.* = .{ .path = f.path };
    const loaded = try loadProject(io, arena, roots, @ptrCast(mem), &readMem, .custom, .{}, "");
    return summarize(arena, loaded, roots, true, library);
}

/// Check a .b4m source (single file; imports unresolvable). All allocations go into
/// `arena`; diagnostics are collected in the result's sink (rendered by the caller).
pub fn checkSource(arena: std.mem.Allocator, source: []const u8) !CheckResult {
    return checkSourceTheorem(arena, source, null);
}

/// `checkSource` restricted to ONE root theorem (`theorem` = its name), or every root
/// theorem when null.
pub fn checkSourceTheorem(arena: std.mem.Allocator, source: []const u8, theorem: ?[]const u8) !CheckResult {
    var threaded: std.Io.Threaded = .init(arena, .{});
    const io = threaded.io();
    const mem = try arena.create(MemFiles);
    mem.* = .{ .files = try arena.dupe(MemFile, &.{.{ .path = "/check/source.b4m", .source = source }}) };
    const context = try newContext(io, arena, @ptrCast(mem), &readMem, .{}, "");
    _ = try context.loadRoots(&.{.{ .path = "/check/source.b4m", .theorem = theorem }});
    try noteSchemaRoot(context, theorem);
    const counts = try countRoot(context, theorem);
    return .{
        .file = context.parsed.get(@intFromEnum(context.root_file)),
        .sink = context.sink,
        .declarations = context.declarations,
        .facts_proved = counts.proven,
    };
}

// --- multi-file checking (imports) ---

pub const ProjectResult = struct {
    files: []const diagnostics.FileSrc,
    sink: *diagnostics.Sink,
    declarations: usize,
    facts_proved: usize,
    holes: []const Hole,
    /// how many ROOTS were checked (1 for a file; a directory's file count).
    files_checked: usize,
    /// `--trace-facts`: one entry per resolved citation, in completion order. Empty unless
    /// asked. Accumulated during the run (the engine interleaves tasks, so writing as we go
    /// would shred the lines into each other) and printed by the driver at the end.
    fact_trace: []const []const u8,
    /// `--list-proved`: the rendered list of every PROVEN fact, `file:line:kind:name`, sorted.
    /// Empty unless asked. A SET, where `fact_trace` is a LOG — a fact cited forty times appears
    /// once here and forty times there — which is what makes this diffable between two runs.
    proved_list: []const u8,
    /// `query instance <hash>`: the decoded preimage of every instance whose name carries that
    /// hash — schema, model, and each parameter bound to its argument. Empty unless asked, and
    /// empty-when-asked is itself the answer ("no instantiation in this run hashes to that").
    decoded_instances: []const []const u8,
    /// `--library`: the root files' axioms NO root theorem rests on — a library must not ship
    /// assumptions nothing uses. Empty unless asked. Same shape as `axioms` (never a hole).
    unused_axioms: []const Axiom,
    /// `--library`: the root files' models nothing cites. A model is built only when cited, so
    /// an uncited one was never checked at all — its mapping could name an import the file
    /// does not declare and still pass. Empty unless asked.
    unused_models: []const Axiom,
    /// `--library`: root-file operations and predicates no fact mentions, and macros nothing
    /// expands. Declared and never used; a model mapping one transfers nothing. Empty unless asked.
    unused_vocabulary: []const Axiom,
    /// `--library`: root-file theorem-schemas no proof instantiated, so their bodies were never
    /// checked.
    uninstantiated_schemas: []const Axiom,
    /// the axioms the checked theorem(s) transitively rest on — only computed when the caller
    /// asked (`--axioms`); empty otherwise. A HOLE reached by the proof appears here with
    /// `is_hole` set: it is an axiom to the kernel, and the report says so explicitly.
    axioms: []const Axiom,

    /// the model transfers the checked theorem(s)' OWN proofs cite, `[using model(M) src.thm]`
    /// — only computed with `axioms`. The axiom list of a transfer reads like a local proof's
    /// (both rest on the target's axioms), so this says which it is.
    transfers: []const Transfer = &.{},

    pub const Transfer = struct {
        model: []const u8,
        /// the file the model is declared in
        model_path: []const u8,
        /// the file the transferred theorem comes from
        source_path: []const u8,
    };

    pub const Axiom = struct {
        name: []const u8,
        path: []const u8,
        line: usize,
        /// this "axiom" is a `hole` — an aspirational placeholder the kernel treats as an axiom
        is_hole: bool,
        /// this "axiom" is a DEFINITION CLAUSE, emitted by a `pred`/`oper` definition block
        /// rather than written as an assumption. Both are axioms to the kernel, but only one
        /// is something a reader should WEIGH: a definition introduces a symbol (doubting it
        /// is not coherent), an assumption constrains a primitive. Set from the mangled
        /// publication name; see `definitionName`.
        is_definition: bool = false,
    };

    pub const Hole = struct {
        name: []const u8,
        path: []const u8,
        line: usize,
        /// theorem names that (transitively) rest on this hole
        dependents: []const []const u8,
        /// the CITED-HOLE locator (`hole x cites "src": …`), or null for a bare hole. A cited
        /// hole does NOT fail a strict check: the citation asserts an external authority this
        /// checker cannot verify, so the run discloses it rather than rejecting it. Bare holes
        /// are still rejected — a citation is the only thing that buys passage.
        cites: ?[]const u8 = null,
    };

    pub fn ok(self: *const ProjectResult) bool {
        return self.sink.list.items.len == 0;
    }
};

/// The axioms the ROOT theorems transitively rest on (`--axioms`), sorted by file then line so
/// the report is stable. Reads `ctx.axiom_taint` — the set each proved root fact recorded — and
/// resolves every axiom Index through `ctx.axiom_origin` to a name + site. A hole is flagged:
/// the kernel treats it as an axiom, and the report should not quietly pass it off as one.
fn collectAxioms(arena: std.mem.Allocator, ctx: *Context, only: ?[]const u8) ![]const ProjectResult.Axiom {
    const want: ?InternPool.StrId = if (only) |t| try ctx.interner.internString(t) else null;
    // union the axiom sets of every root theorem that was actually proved (one, under a
    // single-theorem check — the others were never racked).
    var seen: std.AutoHashMapUnmanaged(InternPool.Index, void) = .empty;
    var out: std.ArrayList(ProjectResult.Axiom) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const root_pf = try ctx.fileIndex(ctx.files.get(root_idx).path);
        const rns = try ctx.interner.namespace(.universe, root_pf);
        for (ctx.parsed.get(root_idx).decls) |decl| {
            if (decl != .theorem) continue;
            const nt = ast.theoremName(decl.theorem);
            const name = try ctx.interner.internString(rsrc[nt.start..nt.end]);
            if (want) |w| if (name != w) continue;
            const state = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = name }) orelse continue;
            if (state != .proven) continue;
            const axs = ctx.axiom_taint.get(state.proven) orelse continue;
            for (axs) |a| {
                if ((try seen.getOrPut(arena, a)).found_existing) continue;
                if (try axiomSite(ctx, a)) |site| try out.append(arena, site);
            }
        }
    }
    std.mem.sort(ProjectResult.Axiom, out.items, {}, axiomLessThan);
    return out.items;
}

/// The model transfers the root theorem(s)' own proofs cite (the `--axioms` report's transfer
/// lines), deduped across roots, sorted by model then source.
fn collectTransfers(arena: std.mem.Allocator, ctx: *Context, only: ?[]const u8) ![]const ProjectResult.Transfer {
    const want: ?InternPool.StrId = if (only) |t| try ctx.interner.internString(t) else null;
    var seen: std.AutoHashMapUnmanaged(Context.Transfer, void) = .empty;
    var out: std.ArrayList(ProjectResult.Transfer) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const root_pf = try ctx.fileIndex(ctx.files.get(root_idx).path);
        const rns = try ctx.interner.namespace(.universe, root_pf);
        for (ctx.parsed.get(root_idx).decls) |decl| {
            if (decl != .theorem) continue;
            const nt = ast.theoremName(decl.theorem);
            const name = try ctx.interner.internString(rsrc[nt.start..nt.end]);
            if (want) |w| if (name != w) continue;
            const state = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = name }) orelse continue;
            if (state != .proven) continue;
            const ts = ctx.transfers.get(state.proven) orelse continue;
            for (ts) |t| {
                if ((try seen.getOrPut(arena, t)).found_existing) continue;
                const home = ctx.interner.keyOf(t.model).model.home;
                const home_ns = try ctx.interner.namespace(.universe, home);
                const model_name = ctx.idents.nameOf(ctx.io, home_ns, t.model) orelse continue;
                const model_fid = ctx.fileOf(home) orelse continue;
                const source_fid = ctx.fileOf(t.source_file) orelse continue;
                try out.append(arena, .{
                    .model = ctx.interner.stringBytes(model_name),
                    .model_path = ctx.files.get(@intFromEnum(model_fid)).path,
                    .source_path = ctx.files.get(@intFromEnum(source_fid)).path,
                });
            }
        }
    }
    std.mem.sort(ProjectResult.Transfer, out.items, {}, transferLessThan);
    return out.items;
}

fn transferLessThan(_: void, x: ProjectResult.Transfer, y: ProjectResult.Transfer) bool {
    const order = std.mem.order(u8, x.model, y.model);
    if (order != .eq) return order == .lt;
    return std.mem.lessThan(u8, x.source_path, y.source_path);
}

/// The loaded project state after a demand run: for tools that must READ the result
/// rather than just count it.
pub const LoadedProject = struct {
    interner: *InternPool,
    context: *Context,
    sink: *diagnostics.Sink,
    root_file: Context.FileId,
    files: []const diagnostics.FileSrc,
    declarations: usize,
};

/// What the paths a run names actually are. The thread-pool loader and the inline read go
/// through `read_fn`, so they work over anything; the io_uring loader opens the PATH itself,
/// so it is only eligible when the paths are real files on this machine.
pub const Source = enum { filesystem, custom };

/// Run the demand loader/checker and hand back the world. `checkProject` is this + the
/// count summary.
pub fn loadProject(
    io: std.Io,
    arena: std.mem.Allocator,
    roots: []const Context.Root,
    read_ctx: ?*anyopaque,
    read_fn: ReadFileFn,
    source: Source,
    verify: Verify,
    std_root: []const u8,
) !LoadedProject {
    const context = try newContext(io, arena, read_ctx, read_fn, verify, std_root);
    // canonicalize every root path (the engine keys files by canonical path, so a root and
    // the same file reached as an import are one FileId).
    const canon = try arena.alloc(Context.Root, roots.len);
    for (roots, canon) |r, *c| c.* = .{ .path = try std.fs.path.resolve(arena, &.{r.path}), .theorem = r.theorem };
    const root_file = try withLoader(io, context, source, verify, roots.len, Context.loadRoots, .{ context, canon });
    return .{
        .interner = context.interner,
        .context = context,
        .sink = context.sink,
        .root_file = root_file,
        .files = try context.fileList(arena),
        .declarations = context.declarations,
    };
}

/// THE QUERIES' READ: the corpus as the engine parses it, proving nothing. One Context, parsed
/// into on demand through the same ParseTasks and file loader a check uses, so a file is read
/// and parsed once however many queries or alias hops reach it. Author hygiene is relaxed as
/// under `--draft`: a navigation query reads files a check would reject for style.
pub const Corpus = struct {
    io: std.Io,
    arena: std.mem.Allocator,
    context: *Context,

    pub fn init(io: std.Io, arena: std.mem.Allocator, read_fn: ReadFileFn, std_root: []const u8) !Corpus {
        return .{ .io = io, .arena = arena, .context = try newContext(io, arena, null, read_fn, .{ .draft = true }, std_root) };
    }

    /// Parse `paths` — and, when `transitive`, everything they import — and hand back every
    /// file parsed so far, sorted by path (a transitive run discovers imports in scheduling
    /// order).
    pub fn parse(self: *Corpus, paths: []const []const u8, transitive: bool) ![]const query.File {
        try self.load(paths, transitive);
        var out: std.ArrayList(query.File) = .empty;
        for (0..self.context.files.len) |i| {
            const idx: u32 = @intCast(i);
            if (self.context.parse_state.get(idx) != .parsed) continue;
            try out.append(self.arena, try self.fileAt(idx));
        }
        std.mem.sort(query.File, out.items, {}, struct {
            fn lessThan(_: void, a: query.File, b: query.File) bool {
                return std.mem.lessThan(u8, a.path, b.path);
            }
        }.lessThan);
        return out.items;
    }

    /// The file at `path`, parsed on first request. `error.FileNotFound` when it cannot be read.
    pub fn file(self: *Corpus, path: []const u8) !query.File {
        _ = try std.Io.Dir.cwd().statFile(self.io, path, .{});
        try self.load(&.{path}, false);
        const fid = (try self.context.lookupFile(try std.fs.path.resolve(self.arena, &.{path}))) orelse return error.FileNotFound;
        return self.fileAt(@intFromEnum(fid));
    }

    /// `file` as the `query.Fetch` the alias-following queries take.
    pub fn fetch(self: *Corpus) query.Fetch {
        return .{ .ctx = self, .get_fn = struct {
            fn get(ctx: *anyopaque, path: []const u8) anyerror!query.File {
                const corpus: *Corpus = @ptrCast(@alignCast(ctx));
                return corpus.file(path);
            }
        }.get };
    }

    fn load(self: *Corpus, paths: []const []const u8, transitive: bool) !void {
        const canon = try self.arena.alloc([]const u8, paths.len);
        for (paths, canon) |p, *c| c.* = try std.fs.path.resolve(self.arena, &.{p});
        try withLoader(self.io, self.context, .filesystem, self.context.verify, paths.len, Context.parseFiles, .{ self.context, canon, transitive });
    }

    fn fileAt(self: *Corpus, idx: u32) !query.File {
        const f = self.context.files.get(idx);
        const decls = self.context.parsed.get(idx).decls;
        var diags: std.ArrayList(diagnostics.Diagnostic) = .empty;
        for (self.context.sink.list.items) |d| {
            if (d.file == idx) try diags.append(self.arena, .{ .file = 0, .offset = d.offset, .message = d.message });
        }
        var symbols: std.AutoHashMapUnmanaged(u32, void) = .empty;
        for (decls) |decl| switch (decl) {
            .oper => |o| if (o == .local) try symbols.put(self.arena, o.local.name.start, {}),
            .pred => |p| if (p == .local) try symbols.put(self.arena, p.local.name.start, {}),
            else => {},
        };
        var staged: std.ArrayList(u32) = .empty;
        for (decls) |decl| {
            const name = switch (decl) {
                .theorem => |t| if (t == .local) t.local.fact.name else continue,
                .axiom => |a| if (a == .local) a.local.name else continue,
                else => continue,
            };
            if (symbols.contains(name.start)) try staged.append(self.arena, name.start);
        }
        std.mem.sort(u32, staged.items, {}, std.sort.asc(u32));
        var generated: std.ArrayList(u32) = .empty;
        for (decls) |decl| {
            if (decl != .oper or decl.oper != .local) continue;
            const declared = decl.oper.local.termination orelse continue;
            for (declared.entries) |entry| if (entry) |pair| try generated.append(self.arena, pair.predicate.start);
        }
        std.mem.sort(u32, generated.items, {}, std.sort.asc(u32));
        return .{ .path = f.path, .source = f.source, .decls = decls, .diagnostics = diags.items, .staged = staged.items, .generated = generated.items };
    }
};

/// Run `func(args)` — a load over `context` — with the run's FILE LOADER attached.
///
/// The loader is owned by this frame (see Engine/Loader.zig). The thread pool is
/// always built (cheap; it is the fallback): its gpa must be thread-safe and must really
/// free (`Group.Task.destroy`) — `gpa()`, never an arena. On Linux with no explicit
/// `--io-threads` the io_uring backend is tried first; a refusal (seccomp, an old kernel)
/// silently leaves the pool in charge. `func` drains every load before returning, so
/// neither teardown ever joins a thread mid-read. Declaration order = teardown order
/// reversed: loader detached from the context, ring, then pool.
fn withLoader(
    io: std.Io,
    context: *Context,
    source: Source,
    verify: Verify,
    n_roots: usize,
    comptime func: anytype,
    args: anytype,
) @typeInfo(@TypeOf(func)).@"fn".return_type.? {
    const arena = context.arena;
    const pool_ceiling = @min(verify.io_threads orelse Verify.max_io_threads, Verify.max_io_threads);
    var threaded: std.Io.Threaded = .init(gpa(), .{ .concurrent_limit = .limited(pool_ceiling) });
    defer threaded.deinit();
    var loader: Engine.Loader = .{ .backend = .{ .pool = .{ .io = threaded.io() } } };
    const ring: ?*Engine.Loader.Ring = if (Engine.Loader.uring_supported and source == .filesystem and !verify.effectiveSyncIo() and verify.io_threads == null)
        Engine.Loader.Ring.init(gpa(), io) catch null
    else
        null;
    defer if (ring) |r| r.deinit();
    if (ring) |r| loader.backend = .{ .ring = r };
    context.loader = if (verify.effectiveSyncIo()) null else &loader;
    defer context.loader = null; // the backends die with this frame; the context outlives it
    if (context.loader) |l| {
        if (verify.trace_facts) context.traceLine(std.fmt.allocPrint(arena, "[load] backend = {s}\n", .{l.name()}) catch "");
        // pre-warm the pool: a directory check reads (at least) every root, a single-file
        // check a handful of imports — spawn those threads now, off the critical path, not
        // one at a time under the first submissions. Clamped to the ceiling (a hold beyond
        // it would be refused, harmlessly). A no-op for the ring.
        const floor: usize = if (n_roots > 1) n_roots else 5;
        l.prewarm(@min(floor, pool_ceiling));
    }
    return @call(.auto, func, args);
}

pub fn checkProject(
    io: std.Io,
    arena: std.mem.Allocator,
    roots: []const Context.Root,
    read_ctx: ?*anyopaque,
    read_fn: ReadFileFn,
    source: Source,
    verify: Verify,
    std_root: []const u8,
    want_axioms: bool,
    library: bool,
) !ProjectResult {
    const loaded = try loadProject(io, arena, roots, read_ctx, read_fn, source, verify, std_root);
    return summarize(arena, loaded, roots, want_axioms, library);
}

/// The run's REPORT: counts, holes, and — when asked — the axiom report and the library's
/// unused axioms. Pure reading of the finished context.
fn summarize(arena: std.mem.Allocator, loaded: LoadedProject, roots: []const Context.Root, want_axioms: bool, library: bool) !ProjectResult {
    // a single-theorem check is one root with a theorem; a directory's roots name none.
    const theorem: ?[]const u8 = if (roots.len == 1) roots[0].theorem else null;
    try noteSchemaRoot(loaded.context, theorem);
    const counts = try countRoot(loaded.context, theorem);
    // RENDERED here, written by the driver — the same split `fact_trace` uses, and the reason is
    // the same: output belongs at the CLI boundary, which owns every surface.
    // RENDERED here, written by the driver — the same split `fact_trace` uses: output belongs at
    // the CLI boundary, which owns every surface.
    const proved_list: []const u8 = if (loaded.context.verify.list_proved != null)
        try loaded.context.provedList()
    else
        "";
    // resolve every REACHED hole (a `hole` decl whose ProveTask published) to a reportable
    // {name, path, line, dependents}. The summary discloses all sites (default rejects; --draft
    // allows). DEPENDENTS (blast-radius) = the ROOT theorems whose proof transitively rests on
    // the hole (from `hole_taint`); built by scanning the root theorems once.
    const ctx = loaded.context;
    // hole-name StrId -> the root theorem names that rest on it.
    var deps: std.AutoHashMapUnmanaged(InternPool.StrId, std.ArrayList([]const u8)) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const root_pf = try ctx.fileIndex(ctx.files.get(root_idx).path);
        const rns = try ctx.interner.namespace(.universe, root_pf);
        // scan EVERY root theorem — LOCAL (proved here) AND ALIAS (a re-export of a fact proved
        // elsewhere). An alias resolves in the root ns to its ORIGIN fact Index, which carries
        // the origin's taint, so a re-exported hole-resting theorem shows in the blast-radius.
        for (ctx.parsed.get(root_idx).decls) |decl| {
            if (decl != .theorem) continue;
            const nt = ast.theoremName(decl.theorem);
            const tname_str = rsrc[nt.start..nt.end];
            const tname = try ctx.interner.internString(tname_str);
            const state = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = tname }) orelse continue;
            if (state != .proven) continue;
            const taint = ctx.hole_taint.get(state.proven) orelse continue;
            for (taint) |hole_name| {
                const gop = try deps.getOrPut(arena, hole_name);
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(arena, tname_str);
            }
        }
    }
    var holes: std.ArrayList(ProjectResult.Hole) = .empty;
    for (ctx.holes_reached.items) |h| {
        const fid = ctx.fileOf(h.file) orelse continue;
        const f = ctx.files.get(@intFromEnum(fid));
        const lc = std.zig.findLineColumn(f.source, h.loc);
        const dep_list: []const []const u8 = if (deps.get(h.name)) |d| d.items else &.{};
        try holes.append(arena, .{
            .name = ctx.interner.stringBytes(h.name),
            .path = f.path,
            .line = lc.line + 1,
            .dependents = dep_list,
            .cites = if (h.cites == InternPool.Index.none) null else ctx.interner.stringBytes(h.cites),
        });
    }
    // `holes_reached` is filled in the order proofs REACHED the holes — i.e. in scheduling
    // order, which is not part of the output contract (a `--chaos` sweep prints a different
    // order per seed). Sort by declaration site, as the axiom report does.
    std.mem.sort(ProjectResult.Hole, holes.items, {}, holeLessThan);
    return .{
        .files = loaded.files,
        .sink = loaded.sink,
        .proved_list = proved_list,
        .declarations = loaded.declarations,
        .facts_proved = counts.proven,
        .holes = holes.items,
        .axioms = if (want_axioms) try collectAxioms(arena, ctx, theorem) else &.{},
        .transfers = if (want_axioms) try collectTransfers(arena, ctx, theorem) else &.{},
        .files_checked = roots.len,
        .fact_trace = ctx.fact_trace.items,
        .decoded_instances = ctx.decoded_instances.items,
        .unused_axioms = if (library) try collectUnusedAxioms(arena, ctx) else &.{},
        .unused_models = if (library) try collectUnusedModels(arena, ctx) else &.{},
        .unused_vocabulary = if (library) try collectUnusedVocabulary(arena, ctx) else &.{},
        .uninstantiated_schemas = if (library) try collectUninstantiatedSchemas(arena, ctx) else &.{},
    };
}

/// The site of an axiom Index for a report: a ground axiom's from `axiom_origin` (recorded at
/// publish), a schema axiom's from its locator key. Null = not an axiom we can place.
fn axiomSite(ctx: *Context, ix: InternPool.Index) !?ProjectResult.Axiom {
    const name: InternPool.StrId, const file: InternPool.Index, const loc: u32 = switch (ctx.interner.keyOf(ix)) {
        .schema => |sk| .{ sk.name, sk.file, sk.loc },
        else => if (ctx.axiom_origin.get(ix)) |o| .{ o.name, o.file, o.loc } else return null,
    };
    const fid = ctx.fileOf(file) orelse return null;
    const f = ctx.files.get(@intFromEnum(fid));
    var is_hole = false;
    for (ctx.holes_reached.items) |hh| {
        if (hh.file == file and hh.loc == loc) is_hole = true;
    }
    const raw = ctx.interner.stringBytes(name);
    // a definition clause reports under the SYMBOL it defines, with its arm — never the
    // mangled spelling, which is a publication detail.
    if (InternPool.definitionClauseParts(raw)) |d| return .{
        .name = std.fmt.allocPrint(ctx.arena, "{s} (clause {s})", .{ d.symbol, d.arm }) catch return null,
        .path = f.path,
        .line = std.zig.findLineColumn(f.source, loc).line + 1,
        .is_hole = is_hole,
        .is_definition = true,
    };
    return .{
        .name = raw,
        .path = f.path,
        .line = std.zig.findLineColumn(f.source, loc).line + 1,
        .is_hole = is_hole,
    };
}

fn holeLessThan(_: void, x: ProjectResult.Hole, y: ProjectResult.Hole) bool {
    if (!std.mem.eql(u8, x.path, y.path)) return std.mem.lessThan(u8, x.path, y.path);
    if (x.line != y.line) return x.line < y.line;
    return std.mem.lessThan(u8, x.name, y.name);
}

fn axiomLessThan(_: void, x: ProjectResult.Axiom, y: ProjectResult.Axiom) bool {
    if (!std.mem.eql(u8, x.path, y.path)) return std.mem.lessThan(u8, x.path, y.path);
    return x.line < y.line;
}

/// Every axiom Index some ROOT theorem (local or re-exported) transitively rests on — the
/// library's USED set.
fn usedAxioms(arena: std.mem.Allocator, ctx: *Context) !std.AutoHashMapUnmanaged(InternPool.Index, void) {
    var used: std.AutoHashMapUnmanaged(InternPool.Index, void) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(ctx.files.get(root_idx).path));
        for (ctx.parsed.get(root_idx).decls) |decl| {
            if (decl != .theorem) continue;
            const nt = ast.theoremName(decl.theorem);
            const name = try ctx.interner.internString(rsrc[nt.start..nt.end]);
            const state = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = name }) orelse continue;
            if (state != .proven) continue;
            for (ctx.axiom_taint.get(state.proven) orelse continue) |a| try used.put(arena, a, {});
        }
    }
    // a fact a MODEL names as a discharger is used by the model machinery — it never appears in
    // a proof's citation closure, but it is exactly as consumed.
    var it = ctx.model_discharged.keyIterator();
    while (it.next()) |k| try used.put(arena, k.*, {});

    // So is a fact an IMPLICIT definition names as its `existence:` or `uniqueness:` obligation.
    // The block consumes it to earn the right to be a definition rather than an assumption —
    // the same shape of consumption as a model discharger, and equally absent from any proof's
    // citation closure.
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(ctx.files.get(root_idx).path));
        for (ctx.parsed.get(root_idx).decls) |decl| {
            const det = switch (decl) {
                .constant => |c| switch (c) {
                    .local => |l| l.determinacy,
                    else => null,
                },
                .oper => |f| switch (f) {
                    .local => |l| l.determinacy,
                    else => null,
                },
                else => null,
            } orelse continue;
            for ([_]lexer.Token{ det.existence, det.uniqueness }) |t| {
                const nm = try ctx.interner.internString(rsrc[t.start..t.end]);
                const st = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = nm }) orelse continue;
                if (st == .proven) try used.put(arena, st.proven, {});
            }
        }
    }

    // And so is the theorem a RECURSIVE definition names as its `termination:` obligation.
    // Same shape again: the block consumes it to earn the right to recurse, and nothing else
    // cites it — discharging it IS its purpose.
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const rsrc = ctx.files.get(root_idx).source;
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(ctx.files.get(root_idx).path));
        for (ctx.parsed.get(root_idx).decls) |decl| {
            const declared = switch (decl) {
                .oper => |f| switch (f) {
                    .local => |l| l.termination,
                    else => null,
                },
                else => null,
            } orelse continue;
            for (declared.entries) |entry| {
                const pair = entry orelse continue;
                const nm = try ctx.interner.internString(rsrc[pair.theorem.start..pair.theorem.end]);
                const st = ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = nm }) orelse continue;
                if (st == .proven) try used.put(arena, st.proven, {});
            }
        }
    }
    return used;
}

/// `--library`: the root files' LOCAL axioms (ground and schema) that no root theorem rests on.
/// An axiom never even demanded has no fact entry; one only elaborated as a root statement has
/// an entry but is in nobody's closure. Both are unused. Holes are not axioms here (they are
/// reported on their own terms).
fn collectUnusedAxioms(arena: std.mem.Allocator, ctx: *Context) ![]const ProjectResult.Axiom {
    var used = try usedAxioms(arena, ctx);
    defer used.deinit(arena);
    var out: std.ArrayList(ProjectResult.Axiom) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const f = ctx.files.get(root_idx);
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(f.path));
        for (ctx.parsed.get(root_idx).decls) |decl| {
            if (decl != .axiom or decl.axiom != .local) continue;
            const name_tok = decl.axiom.local.name;
            if (ctx.facts.lookup(ctx.io, .{ .namespace = rns, .name = name_tok.name })) |state| {
                if (state == .proven and used.contains(state.proven)) continue;
            }
            const raw = ctx.interner.stringBytes(name_tok.name);
            const un = InternPool.definitionClauseParts(raw);
            try out.append(arena, .{
                .name = if (un) |d| try std.fmt.allocPrint(arena, "{s} (clause {s})", .{ d.symbol, d.arm }) else raw,
                .path = f.path,
                .line = std.zig.findLineColumn(f.source, name_tok.start).line + 1,
                .is_hole = false,
                .is_definition = un != null,
            });
        }
    }
    std.mem.sort(ProjectResult.Axiom, out.items, {}, axiomLessThan);
    return out.items;
}

/// The root files' models that nothing resolved: a cited model is BUILT (`ModelTask` publishes
/// its name to `idents`), so a model with no ident is one no citation reached.
fn collectUnusedModels(arena: std.mem.Allocator, ctx: *Context) ![]const ProjectResult.Axiom {
    var out: std.ArrayList(ProjectResult.Axiom) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const f = ctx.files.get(root_idx);
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(f.path));
        for (ctx.parsed.get(root_idx).decls) |*decl| {
            if (decl.* != .model) continue;
            const name_tok = ast.declName(decl);
            if (ctx.idents.lookup(ctx.io, .{ .namespace = rns, .name = name_tok.name }) != null) continue;
            try out.append(arena, .{
                .name = ctx.interner.stringBytes(name_tok.name),
                .path = f.path,
                .line = std.zig.findLineColumn(f.source, name_tok.start).line + 1,
                .is_hole = false,
                .is_definition = false,
            });
        }
    }
    std.mem.sort(ProjectResult.Axiom, out.items, {}, axiomLessThan);
    return out.items;
}

/// `--library`: the root files' own operations and predicates that no fact mentions — no axiom,
/// hole, definition clause, theorem, lemma or exercise states anything with them — and their
/// macros that no expansion unfolded. Such a symbol is declared and never used, and a model
/// mapping it transfers nothing. A symbol with a
/// definition block is used by its own clauses and is not a candidate. A symbol a theorem
/// mentions but no law constrains is a PARAMETER: what the theorem says holds for every reading
/// of it, so it is used.
fn collectUnusedVocabulary(arena: std.mem.Allocator, ctx: *Context) ![]const ProjectResult.Axiom {
    // Every symbol a published fact applies. One pool takes every formula, so one pass over its
    // nodes reads them all.
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const sa = scratch.allocator();
    var pool = term.Pool.init(sa, sa);
    var it = ctx.facts.map.valueIterator();
    while (it.next()) |state| switch (state.*) {
        .proven => |ix| switch (ctx.interner.keyOf(ix)) {
            .fact => |f| _ = try pool.copyIn(ctx.interner, f.formula),
            else => {},
        },
        else => {},
    };
    var it_axioms = ctx.axiom_origin.keyIterator();
    while (it_axioms.next()) |ix| switch (ctx.interner.keyOf(ix.*)) {
        .fact => |f| _ = try pool.copyIn(ctx.interner, f.formula),
        else => {},
    };
    var mentioned: std.AutoHashMapUnmanaged(InternPool.Index, void) = .empty;
    for (pool.nodes.items) |node| switch (node) {
        .app, .pred => |a| try mentioned.put(sa, @enumFromInt(@intFromEnum(a.sym)), {}),
        else => {},
    };

    var out: std.ArrayList(ProjectResult.Axiom) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const f = ctx.files.get(root_idx);
        const rns = try ctx.interner.namespace(.universe, try ctx.fileIndex(f.path));
        for (ctx.parsed.get(root_idx).decls) |*decl| {
            const name_tok = switch (decl.*) {
                .oper => |o| switch (o) {
                    .local => |l| if (l.definition != null or l.determinacy != null) continue else l.name,
                    .alias => continue,
                },
                .pred => |p| switch (p) {
                    .local => |l| if (l.definition != null) continue else l.name,
                    .alias => continue,
                },
                .macro => |m| {
                    const file = try ctx.fileIndex(f.path);
                    if (ctx.macros_expanded.contains(.{ .file = file, .name = m.name.name })) continue;
                    // a model that maps a symbol ONTO the macro uses it, whether or not a
                    // transfer happened to expand it
                    if (macroIsAModelTarget(ctx, file, m.name.name)) continue;
                    try out.append(arena, .{
                        .name = ctx.interner.stringBytes(m.name.name),
                        .path = f.path,
                        .line = std.zig.findLineColumn(f.source, m.name.start).line + 1,
                        .is_hole = false,
                        .is_definition = false,
                    });
                    continue;
                },
                else => continue,
            };
            if (ctx.idents.lookup(ctx.io, .{ .namespace = rns, .name = name_tok.name })) |state| switch (state) {
                .done => |d| if (mentioned.contains(d.index)) continue,
                .in_flight => {},
            };
            try out.append(arena, .{
                .name = ctx.interner.stringBytes(name_tok.name),
                .path = f.path,
                .line = std.zig.findLineColumn(f.source, name_tok.start).line + 1,
                .is_hole = false,
                .is_definition = false,
            });
        }
    }
    std.mem.sort(ProjectResult.Axiom, out.items, {}, axiomLessThan);
    return out.items;
}

fn macroIsAModelTarget(ctx: *Context, file: InternPool.Index, name: InternPool.StrId) bool {
    var it = ctx.model_macro_targets.valueIterator();
    while (it.next()) |hit| {
        if (hit.def.file == file and hit.def.name == name) return true;
    }
    return false;
}

/// The root files' theorem-schemas (a `theorem` or `lemma` with parameters) that no proof
/// instantiated: a schema's body is proved only at an instance, so these were never checked.
fn collectUninstantiatedSchemas(arena: std.mem.Allocator, ctx: *Context) ![]const ProjectResult.Axiom {
    var out: std.ArrayList(ProjectResult.Axiom) = .empty;
    for (ctx.root_files.items) |rf| {
        const root_idx = @intFromEnum(rf);
        const f = ctx.files.get(root_idx);
        const file = try ctx.fileIndex(f.path);
        for (ctx.parsed.get(root_idx).decls) |*decl| {
            if (decl.* != .theorem) continue;
            const fact = ast.factOf(decl) orelse continue;
            if (fact.params == null) continue;
            const name_tok = ast.declName(decl);
            if (ctx.schemas_instantiated.contains(.{ .file = file, .name = name_tok.name })) continue;
            try out.append(arena, .{
                .name = ctx.interner.stringBytes(name_tok.name),
                .path = f.path,
                .line = std.zig.findLineColumn(f.source, name_tok.start).line + 1,
                .is_hole = false,
                .is_definition = false,
            });
        }
    }
    std.mem.sort(ProjectResult.Axiom, out.items, {}, axiomLessThan);
    return out.items;
}

/// `2b4m check`'s non-flag positionals: `[trust words…] <file | dir> [theorem]`. The trust words
/// are a closed vocabulary (`Verify.Word.parse`), so the path is the FIRST positional that is
/// not one of them — a file or a directory, whatever it is named; at most one positional may
/// follow it — the theorem to check alone. Null = the shape is wrong (usage).
pub const CheckArgs = struct { words: []const []const u8, path: []const u8, theorem: ?[]const u8 };
pub fn splitCheckArgs(positionals: []const []const u8) ?CheckArgs {
    if (positionals.len == 0) return null;
    var i: usize = 0;
    while (i < positionals.len and Verify.Word.parse(positionals[i]) != null) i += 1;
    if (i == positionals.len) return null; // nothing but trust words
    const rest = positionals[i + 1 ..];
    if (rest.len > 1) return null;
    return .{ .words = positionals[0..i], .path = positionals[i], .theorem = if (rest.len == 1) rest[0] else null };
}

test "splitCheckArgs: words before the file, an optional theorem after it" {
    const one = splitCheckArgs(&.{"a.b4m"}).?;
    try std.testing.expectEqualStrings("a.b4m", one.path);
    try std.testing.expectEqual(@as(usize, 0), one.words.len);
    try std.testing.expect(one.theorem == null);
    const thm = splitCheckArgs(&.{ "a.b4m", "foo" }).?;
    try std.testing.expectEqualStrings("foo", thm.theorem.?);
    const words = splitCheckArgs(&.{ "tautology", "model", "lit.md", "foo" }).?;
    try std.testing.expectEqual(@as(usize, 2), words.words.len);
    try std.testing.expectEqualStrings("lit.md", words.path);
    try std.testing.expectEqualStrings("foo", words.theorem.?);
    try std.testing.expect(splitCheckArgs(&.{ "a.b4m", "foo", "bar" }) == null);
    try std.testing.expect(splitCheckArgs(&.{}) == null);
    // a DIRECTORY has no suffix: it is the first non-word positional, and may take no theorem
    // at the split level (the CLI rejects that pairing with its own message).
    const dir = splitCheckArgs(&.{ "arithmetic", "some/dir", "thm" }).?;
    try std.testing.expectEqualStrings("some/dir", dir.path);
    try std.testing.expectEqualStrings("thm", dir.theorem.?);
    try std.testing.expectEqual(@as(usize, 1), dir.words.len);
    // only trust words: no path
    try std.testing.expect(splitCheckArgs(&.{ "arithmetic", "tautology" }) == null);
}

const single_theorem_source =
    \\pred p()
    \\pred q()
    \\axiom pq: p()
    \\intheory good
    \\theorem good: p()
    \\proof
    \\  @conclusion |
    \\    p()
    \\    [by cite pq]
    \\qed
    \\intheory broken
    \\theorem broken: q()
    \\proof
    \\  @conclusion |
    \\    q()
    \\    [by cite pq]
    \\qed
    \\
;

test "a single-theorem check proves only the named theorem; the file's other proofs are not run" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    // the whole file: the broken proof is diagnosed.
    const whole = try checkSource(arena, single_theorem_source);
    try std.testing.expect(!whole.ok());
    // just `good`: clean, one fact proved — `broken` is never run.
    const good = try checkSourceTheorem(arena, single_theorem_source, "good");
    try std.testing.expect(good.ok());
    try std.testing.expectEqual(@as(usize, 1), good.facts_proved);
    // just `broken`: its diagnosis, nothing else.
    const broken = try checkSourceTheorem(arena, single_theorem_source, "broken");
    try std.testing.expect(!broken.ok());
    try std.testing.expectEqual(@as(usize, 0), broken.facts_proved);
}

test "a single-theorem check: a missing name is the racked task's diagnostic; an axiom elaborates; a schema is noted" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    // the entry racks a ProveTask for the name; a miss is THAT task's diagnostic.
    const missing = try checkSourceTheorem(arena, single_theorem_source, "nosuch");
    try std.testing.expectEqual(@as(usize, 1), missing.sink.list.items.len);
    try std.testing.expectEqualStrings("reference not found: 'nosuch'", missing.sink.list.items[0].message);
    // an axiom is a legitimate root task (its statement is elaborated); nothing is PROVED.
    const axiom = try checkSourceTheorem(arena, single_theorem_source, "pq");
    try std.testing.expect(axiom.ok());
    try std.testing.expectEqual(@as(usize, 0), axiom.facts_proved);
    const schema = try checkSourceTheorem(arena, "sort T\npred p(x: T)\nintheory sch\ntheorem sch(prop(T)): forall x: T; prop(x) -> prop(x)\nproof\n  @conclusion |\n    forall x: T; prop(x) -> prop(x)\n    [using tautology]\nqed\n", "sch");
    try std.testing.expectEqual(@as(usize, 1), schema.sink.list.items.len);
    try std.testing.expectEqualStrings("'sch' is a schema; it is checked at its instantiations — check a theorem that instantiates it", schema.sink.list.items[0].message);
}

test "splitCheckArgs: --axioms is a flag, not a positional" {
    // the flag is stripped by main's loop before splitCheckArgs sees the positionals, so
    // the file + theorem shape is unaffected by it.
    const a = splitCheckArgs(&.{ "f.b4m", "thm" }).?;
    try std.testing.expectEqualStrings("f.b4m", a.path);
    try std.testing.expectEqualStrings("thm", a.theorem.?);
}

test "library: an axiom no root theorem rests on is unused; one reached through an import, or a schema reached by instantiation, is used" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const files = [_]MemFile{
        .{ .path = "/lib/base.b4m", .source =
        \\sort Nat
        \\const ZERO: Nat
        \\pred even(n: Nat)
        \\axiom zeroEven: even(ZERO)
        \\axiom spare: forall n: Nat; even(n)
        \\axiom evenInduction(prop(Nat)): prop(ZERO) -> forall n: Nat; prop(n)
        \\intheory zeroIsEven
        \\theorem zeroIsEven: even(ZERO)
        \\proof
        \\  @conclusion |
        \\    even(ZERO)
        \\    [by cite zeroEven]
        \\qed
        \\
        },
        .{ .path = "/lib/client.b4m", .source =
        \\theory base <<< "base.b4m"
        \\sort Nat = base.Nat
        \\const ZERO = base.ZERO
        \\pred even = base.even
        \\intheory viaImport
        \\theorem viaImport: even(ZERO)
        \\proof
        \\  @conclusion |
        \\    even(ZERO)
        \\    [using theory(base) zeroIsEven]
        \\qed
        \\intheory allEven
        \\theorem allEven: even(ZERO) -> forall n: Nat; even(n)
        \\proof
        \\  @conclusion |
        \\    even(ZERO) -> forall n: Nat; even(n)
        \\    [using instantiation base.evenInduction(fun k: Nat => even(k))]
        \\qed
        \\
        },
    };
    const r = try checkSources(arena, &files, true);
    try std.testing.expect(r.ok());
    try std.testing.expectEqual(@as(usize, 3), r.facts_proved);
    // `spare` alone is unused: zeroEven is cited, evenInduction is instantiated (a schema
    // reached through its locator), and the report names the site.
    try std.testing.expectEqual(@as(usize, 1), r.unused_axioms.len);
    try std.testing.expectEqualStrings("spare", r.unused_axioms[0].name);
    try std.testing.expectEqual(@as(usize, 5), r.unused_axioms[0].line);
    // the `--axioms` union sees both used axioms, the schema by its own name.
    try std.testing.expectEqual(@as(usize, 2), r.axioms.len);
}

test "library: a fact a model names as a discharger is USED, not unused" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const files = [_]MemFile{
        .{ .path = "/lib/theory.b4m", .source =
        \\sort Elem
        \\const UNIT: Elem
        \\oper op(a: Elem, b: Elem) => Elem
        \\axiom opUnitLeft: forall a: Elem; op(UNIT, a) = a
        \\intheory opUnitTwice
        \\theorem opUnitTwice: forall a: Elem; op(UNIT, op(UNIT, a)) = op(UNIT, a)
        \\proof
        \\  @generalize-a |
        \\    fix a: Elem {
        \\      @unit-left |
        \\        forall b: Elem; op(UNIT, b) = b
        \\        [by cite opUnitLeft]
        \\      @conclusion-twice |
        \\        op(UNIT, op(UNIT, a)) = op(UNIT, a)
        \\        [by apply_at(op(UNIT, a)) unit-left]
        \\    }
        \\  @conclusion |
        \\    forall a: Elem; op(UNIT, op(UNIT, a)) = op(UNIT, a)
        \\    [by generalize generalize-a]
        \\qed
        \\
        },
        .{ .path = "/lib/concrete.b4m", .source =
        \\theory abstract <<< "theory.b4m"
        \\sort Thing
        \\const ZED: Thing
        \\oper combine(a: Thing, b: Thing) => Thing
        \\axiom combineZedLeft: forall a: Thing; combine(ZED, a) = a
        \\model ThingModel {
        \\  abstract.Elem: Thing
        \\  abstract.UNIT: ZED
        \\  abstract.op: combine
        \\  abstract.opUnitLeft <- combineZedLeft
        \\}
        \\intheory combineZedTwice
        \\theorem combineZedTwice: forall a: Thing; combine(ZED, combine(ZED, a)) = combine(ZED, a)
        \\proof
        \\  @conclusion |
        \\    forall a: Thing; combine(ZED, combine(ZED, a)) = combine(ZED, a)
        \\    [using model(ThingModel) abstract.opUnitTwice]
        \\qed
        \\
        },
    };
    const r = try checkSources(arena, &files, true);
    try std.testing.expect(r.ok());
    // `combineZedLeft` is cited by NO proof — the model discharges `abstract.opUnitLeft` with it.
    // That is a use.
    for (r.unused_axioms) |a| std.debug.print("unexpected unused: {s}\n", .{a.name});
    try std.testing.expectEqual(@as(usize, 0), r.unused_axioms.len);
    try std.testing.expectEqual(@as(usize, 0), r.unused_models.len);
}

test "library: a model nothing cites is UNUSED, since it was never built" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const files = [_]MemFile{
        .{ .path = "/lib/theory.b4m", .source =
        \\sort Elem
        \\const UNIT: Elem
        \\intheory unitIsUnit
        \\theorem unitIsUnit: UNIT = UNIT
        \\proof
        \\  @conclusion |
        \\    UNIT = UNIT
        \\    [by reflexivity]
        \\qed
        \\
        },
        .{ .path = "/lib/concrete.b4m", .source =
        \\theory abstract <<< "theory.b4m"
        \\sort Thing
        \\const ZED: Thing
        \\const ONE: Thing
        \\model ZedModel {
        \\  abstract.Elem: Thing
        \\  abstract.UNIT: ZED
        \\}
        \\model OneModel {
        \\  abstract.Elem: Thing
        \\  abstract.UNIT: ONE
        \\}
        \\intheory zedIsZed
        \\theorem zedIsZed: ZED = ZED
        \\proof
        \\  @conclusion |
        \\    ZED = ZED
        \\    [using model(ZedModel) abstract.unitIsUnit]
        \\qed
        \\
        },
    };
    const r = try checkSources(arena, &files, true);
    try std.testing.expect(r.ok());
    // `ZedModel` is cited, so built; `OneModel` is cited by nothing, and the report names its site.
    try std.testing.expectEqual(@as(usize, 1), r.unused_models.len);
    try std.testing.expectEqualStrings("OneModel", r.unused_models[0].name);
    try std.testing.expectEqual(@as(usize, 9), r.unused_models[0].line);
}

test "library: a schema nothing instantiates is UNINSTANTIATED, since its body was never checked" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const files = [_]MemFile{
        .{ .path = "/lib/theory.b4m", .source =
        \\sort Elem
        \\const UNIT: Elem
        \\intheory selfImplies
        \\theorem selfImplies(prop(Elem)): prop(UNIT) -> prop(UNIT)
        \\proof
        \\  @given-prop |
        \\    assume prop(UNIT) {
        \\      @conclusion-prop |
        \\        prop(UNIT)
        \\        [by hypothesis given-prop]
        \\    }
        \\  @conclusion |
        \\    prop(UNIT) -> prop(UNIT)
        \\    [by discharge given-prop]
        \\qed
        \\
        },
        .{ .path = "/lib/concrete.b4m", .source =
        \\theory abstract <<< "theory.b4m"
        \\sort Thing
        \\const ZED: Thing
        \\pred isZed(x: Thing)
        \\model ZedModel {
        \\  abstract.Elem: Thing
        \\  abstract.UNIT: ZED
        \\}
        \\intheory zedImpliesZed
        \\theorem zedImpliesZed: isZed(ZED) -> isZed(ZED)
        \\proof
        \\  @conclusion |
        \\    isZed(ZED) -> isZed(ZED)
        \\    [using model(ZedModel) abstract.selfImplies((fun x: Thing => isZed(x)))]
        \\qed
        \\intheory localImplies
        \\theorem localImplies(prop(Thing)): prop(ZED) -> prop(ZED)
        \\proof
        \\  @given-prop |
        \\    assume prop(ZED) {
        \\      @conclusion-prop |
        \\        prop(ZED)
        \\        [by hypothesis given-prop]
        \\    }
        \\  @conclusion |
        \\    prop(ZED) -> prop(ZED)
        \\    [by discharge given-prop]
        \\qed
        \\
        },
    };
    const r = try checkSources(arena, &files, true);
    try std.testing.expect(r.ok());
    // `selfImplies` is instantiated through the model; `localImplies` by nothing.
    try std.testing.expectEqual(@as(usize, 1), r.uninstantiated_schemas.len);
    try std.testing.expectEqualStrings("localImplies", r.uninstantiated_schemas[0].name);
    try std.testing.expectEqual(@as(usize, 17), r.uninstantiated_schemas[0].line);
}

test {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(query.outline);
    std.testing.refAllDecls(query.fact);
    std.testing.refAllDecls(query.whereis);
    std.testing.refAllDecls(query.search);
    std.testing.refAllDecls(query.uses);
    std.testing.refAllDecls(query.instance);
    std.testing.refAllDecls(query.cites);
    std.testing.refAllDecls(debug.taint);
    std.testing.refAllDecls(debug.accelerant);
    std.testing.refAllDecls(debug.model);
    std.testing.refAllDecls(literate);
    // engine task-payload sub-files (their tests aren't reached by the shallow @This() ref)
    std.testing.refAllDecls(Engine.ParseTask);
    std.testing.refAllDecls(Engine.ProveTask);
    std.testing.refAllDecls(Engine.FetchTask);
    std.testing.refAllDecls(Engine.ModelTask);
    std.testing.refAllDecls(@import("Engine/ProveTask/Prove.zig"));
    std.testing.refAllDecls(@import("Accelerants/polycanon.zig"));
    std.testing.refAllDecls(@import("Accelerants/groebner.zig"));
    std.testing.refAllDecls(@import("Accelerants/fourier.zig"));
}
