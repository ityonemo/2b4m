//! The checker's shared world — the CONTEXT everything operates against: the interner,
//! the demand tables (FactKV/IdentKV), diagnostics sink, verify config, and the per-file
//! tables (files/parsed/import_maps) keyed by FileId. It is threaded to every engine task
//! (the engine's `ctx`). Term scratchpads are PER-PROOF (each ProveTask's `Prove` owns
//! one), not shared here — the substitution calculus is per-proof construction work.
//! LOADING is a thing you DO with a context (`loadProject`), not a separate abstraction —
//! hence Context, not "Loader".
//!
//! `loadProject` racks the root ParseTask and runs the engine to quiescence: parsing
//! discovers + parses the transitive file set, the root scan racks a ProveTask per
//! requested theorem, and DEMAND does the rest (ProveTasks pull FetchTasks/ProveTasks
//! for what they cite; everything suspends/resumes on the KV protocols). There is no
//! eager elaborate phase — the demand pipeline IS the checker.
//!
//! This FILE IS the context struct (capitalized-file = top-level-struct convention):
//! `const Context = @import("Context.zig")` yields the type directly.
//!
//! File identity is context-global and IS the namespace's file component: the InternPool
//! does the file DEDUP (intern the resolved path -> a `.file` entity Index; the same path
//! collapses to the same Index), and `pool_file` maps that Index -> the dense `FileId`
//! that cursors the per-file tables. `discover` mints a FileId only on a pool-file MISS.

const std = @import("std");
const ast = @import("ast.zig");
const diagnostics = @import("diagnostics.zig");
const Segmented = @import("segmented.zig").Segmented;
const InternPool = @import("InternPool.zig");
const Engine = @import("Engine.zig");
const FactKV = @import("FactKV.zig");
const IdentKV = @import("IdentKV.zig");
const Verify = @import("Verify.zig");

const Context = @This();

pub const ReadFileFn = *const fn (ctx: ?*anyopaque, arena: std.mem.Allocator, path: []const u8) anyerror![]const u8;

/// Dense per-context file id, cursoring the per-file tables (files/parsed/import_maps).
/// (Formerly env.FileId; env is gone — the dense id is a Context concern.)
pub const FileId = enum(u32) { _ };

/// raw-import-path StrId -> resolved child FileId, for one file.
const ImportMap = std.AutoHashMapUnmanaged(InternPool.StrId, FileId);

/// Key into the by-name AST registry: a decl is addressed by its file + stamped name.
pub const DeclKey = struct { file: FileId, name: InternPool.StrId };

/// Key into the synthetic-by-step map: the file + the byte offset of the citing step's rule
/// token (the `loc` every accelerant stamps on its synthetic) + the SPACE it was produced in.
///
/// The model is part of the key because one step produces one synthetic PER SPACE. A step
/// inside a theorem transferred through two models yields three (universe, M1, M2) at a
/// single `(file, loc)`; keyed without the model, keep-first silently kept whichever space
/// was scheduled first and the rest were unreachable. Generation was already model-aware —
/// a synthetic produced under a model is renamed `…{m<N>}` — so the distinct decls existed
/// and only this index collapsed them.
pub const SyntheticKey = struct { file: FileId, loc: u32, model: InternPool.Index };

/// Key for the macro-expansion cache. The decl is identified by its SOURCE FORMULA pointer
/// (stable across every instance/importer that expands it — the first attempt keyed on the
/// unique per-instance schema NAME and never hit), plus its home file and the model space.
/// `scope` is not in the key: it is a property of the decl (a schema's param names), constant
/// for a given source formula.
pub const ExpandKey = struct { file: InternPool.Index, formula: usize, model: InternPool.Index };

/// One space a step produced a synthetic in — what `syntheticSpacesAt` enumerates.
pub const SyntheticSpace = struct { model: InternPool.Index, decl: *const ast.Decl };

/// DURABLE allocator — the process-lifetime main arena (never reset). Holds the AST, InternPool,
/// facts, task payloads, per-Pool nodes — everything read by pointer/Index after a task returns.
arena: std.mem.Allocator,
/// THREAD-SAFE program-wide GPA (see `root.gpa`) for TRANSIENT scratch that must be RECLAIMED:
/// recursion work-stacks + throwaway pools spin up `ArenaAllocator.init(ctx.gpa)` + `defer deinit`
/// rather than leaking into the never-reset main arena. Distinct from `arena` by lifetime.
gpa: std.mem.Allocator,
/// What each ProveTask's arena draws its chunks from: the raw program GPA (`root.gpa`), or —
/// under `--perf-memory` — that GPA behind a `task_chunks` counter, kept apart from `gpa` so a
/// chunk is not counted twice.
task_backing: std.mem.Allocator,
/// The Io handle (from Zig 0.16 "juicy main" `init.io`), threaded through the entry
/// points. Writers use it to take the InternPool write-mutex / KV RwLocks. Reads are
/// lock-free and never need it. Single-threaded today, so locks are uncontended.
///
/// LOCK ORDER: there is none to keep, and that is deliberate. Audited 2026-09-29: no code
/// path holds two of `files_lock`/`ast_lock`/`side_lock` at once — every critical section is
/// one short read or write with no self-calls, the sole exception being
/// `copyModelMacroTargets`, which calls the `…Locked` variant precisely so it cannot
/// re-enter. All three are confined to this file. Keep it that way: if a critical section
/// ever needs to call out, split the call out of the section rather than nesting locks.
///
/// They stay SEPARATE (not merged, and NOT rolled into InternPool) because they guard
/// different phases with different disciplines. The pool's `write_lock` guards WRITES only —
/// the pool is append-only, so `get` is lock-free — whereas these guard hash maps that
/// REHASH on growth, so their readers must lock too. Merging would drag the engine's hottest
/// read path under a lock. Within a phase, consolidation is right and already done:
/// `side_lock` covers eight low-traffic tables because one lock-order edge beats eight.
///
/// THE RECURRING BUG is not lock count but reach-past: these maps are public fields, so a
/// caller can `.get()` them directly and skip the accessor. Five such accesses were fixed on
/// 2026-09-29 (`inheritAxioms`, `inheritHoles`, `modelMacroTarget`) after
/// one of them segfaulted intermittently. Read DURING proving only via the accessors below.
///
/// EVIDENCE, stated honestly: the `inheritAxioms` crash was seen ONCE, in one suite run, with
/// a stack trace inside `hash_map.getIndex` probing metadata. It did NOT reproduce — 40 runs
/// of the crashing file and 12 whole-`std` sweeps on the pre-fix binary were all clean, as
/// were `--chaos` runs. So these fixes are justified BY INSPECTION (a rehash under an
/// unguarded read is unsound regardless), not by a before/after reproduction. Corroboration:
/// the same unguarded-side-table shape was found and fixed in the diagnostics Sink on
/// 2026-09-26, so this is a known failure mode here, not a theory invented to fit one crash.
io: std.Io,
sink: *diagnostics.Sink,
/// Guards the per-file tables' growth and the parse claim (see `files`/`demandParse`). A
/// self-contained spinlock, like `Engine.mutex` and `InternPool.intern_lock`: uncontended
/// single-threaded, and the critical sections are marked for when workers land.
files_lock: InternPool.Lock = .{},
/// Guards the by-name AST registry (`ast_index`, `synthetic_at`). Unlike the file tables
/// these are written DURING proving — an accelerant producer registers the synthetic decl it
/// generated — so reads take it too: a hashmap rehashes on growth.
ast_lock: InternPool.Lock = .{},
/// Guards the publish-time SIDE TABLES — `accelerated`, `axiom_origin`, `axiom_taint`,
/// `hole_taint`, `model_discharged`, `model_macro_targets`, `holes_reached`
/// — plus the `declarations` counter and the `fact_trace` buffer. One lock for all of them:
/// they are low-traffic, written only as a task publishes, and never held together, so one
/// lock-order edge beats eight. Reporting READS (root.zig) run after quiescence and are
/// unguarded by design; reads DURING proving must go through `axiomTaintOf`/`holeTaintOf`,
/// which take the lock — an unguarded `get` there segfaults when a concurrent publish
/// rehashes the map (seen 2026-09-29 in `inheritAxioms`, intermittent under -j).
side_lock: InternPool.Lock = .{},
interner: *InternPool,
/// The fact resolution/coordination table over `interner` (see FactKV). Filled by
/// ProveTask (the scan's roots + every demanded citation).
facts: FactKV,
/// The identifier resolution/coordination table over `interner` (see IdentKV). Filled
/// by FetchTask on demand.
idents: IdentKV,
files: Segmented(diagnostics.FileSrc) = .empty,
/// Per file: WHERE it was discovered from — the `import` token in the parent that named it —
/// or null for a root. A file's ParseTask READS the file; when the read fails, this is where
/// "cannot open" is reported (the parent's import site), the way an eager reader would have.
origins: Segmented(?Origin) = .empty,
/// pool `.file` entity Index -> the dense FileId cursoring the per-file tables. The
/// InternPool does the path dedup (same resolved path -> same file Index); this maps that
/// interned identity onto the FileId used to index files/parsed/import_maps. A second
/// reference to a file resolves through the pool to the same Index -> same FileId (so
/// cyclic file imports are naturally fine: the id exists before parsing completes).
pool_file: std.AutoHashMapUnmanaged(InternPool.Index, FileId) = .empty,
read_ctx: ?*anyopaque,
read_fn: ReadFileFn,
/// The off-worker file loader (`Engine/Loader.zig`), when the run has one: `root.loadProject`
/// configures it unless `--sync-io`. Null = every read is inline on the demanding worker (the
/// in-process test rigs that call `loadRoots` directly, and `--sync-io`). Valid only for the
/// duration of `loadRoots` — the pool it fronts is owned by the caller's frame.
loader: ?*Engine.Loader = null,
/// which verification layers are active (see Verify).
verify: Verify,
/// the standard library root: import paths beginning "std/" resolve here
/// (the prefix is reserved) instead of relative to the importing file
std_root: []const u8,
/// the absolute working directory: a relative path is keyed against it, so one file spelled
/// relatively and absolutely is one file. Empty when it could not be read (paths then key as
/// spelled).
cwd: []const u8 = "",
declarations: usize = 0,

/// FILL-ON-PARSE tables, indexed by FileId (grown in lockstep with `files`, so
/// `@intFromEnum(fid)` is the index). The engine's parse tasks populate these; the
/// demand tasks read them. `import_maps[fid]` is that file's raw->child import
/// resolution; `parsed[fid]` its AST; `parse_state[fid]` its demand-parse lifecycle.
///
/// GUARDED BY `files_lock`: these five grow together in `discover`, and `parse_state` also
/// carries the parse CLAIM. Reads of an already-populated slot are safe unguarded (the
/// tables only ever grow, and a slot is written once), but any growth or claim is a
/// transaction.
parsed: Segmented(ast.File) = .empty,
/// BY-NAME AST registry: `(FileId, name StrId) -> the decl`. Populated by ParseTask
/// alongside `parsed[fid]` (one entry per named decl, keyed by its stamped name). The
/// demand tasks resolve a decl by NAME through this (O(1)) instead of linear-scanning
/// `parsed[fid].decls`. SYNTHETIC decls (accelerant-generated schemas, e.g. specialize's
/// `head[N]`) are inserted here under their mangled StrId with no positional slot — the
/// instance/schema path finds them by name identically. `parsed[fid].decls` (the ordered
/// slice) stays for the order/iteration consumers (root scan, queries).
ast_index: std.AutoHashMapUnmanaged(DeclKey, *const ast.Decl) = .empty,
/// SYNTHETIC decl by STEP: `(FileId, the citing step's rule-token offset) -> the registry key
/// of the accelerant-generated decl that step produced` (filled by `Prove.demandUsing` beside
/// `registerDecl`, keep-first). The debug reprint (`2b4m debug accelerant`) locates a step's
/// synthetic through this; the engine itself resolves synthetics by NAME via `ast_index`.
synthetic_at: std.AutoHashMapUnmanaged(SyntheticKey, DeclKey) = .empty,
/// Every `word(A <- B)` substitution written in a citation the run demanded, the transferred facts
/// whose steps used one, and the facts each substituted transfer cites (all guarded by
/// `side_lock`). Citations writing the same entries share one substituted model, so a use is kept
/// against the fact whose proof made it, and `reportUnusedSubstitutions` asks of each citation
/// whether a fact its own theorem's proof reaches made one.
substitutions_written: std.AutoArrayHashMapUnmanaged(WrittenAt, WrittenSubstitution) = .empty,
substitutions_used: std.AutoHashMapUnmanaged(SubstitutionUse, void) = .empty,
substitution_cites: std.AutoArrayHashMapUnmanaged(SubstitutionCite, void) = .empty,
/// The NAMES of every synthetic decl (`registerSynthetic`), so a task can ask "am I checking
/// generated proof?" — `--perf` counts such work as synthetic. A synthetic name carries a
/// `{hash}` no source identifier can spell, so a name alone settles it. Guarded by `ast_lock`.
synthetic_names: std.AutoHashMapUnmanaged(InternPool.StrId, void) = .empty,
/// MACRO-EXPANSION CACHE (keyed by SOURCE FORMULA — see `ExpandKey`): a decl's body is
/// expanded by every instance/importer task, identically (expansion substitutes
/// `macro`s and shadows param NAMES, independent of a schema instance's args). Measured ~2.6x
/// re-expansion. The output is pure `ast` on `ctx.arena` (no pool-local refs), so it is safe to
/// share cross-task. Boxed opaque (the `Expand.Proof` type lives in the engine layer). Only a
/// fully-resolved `.ready` result is cached. Guarded by `ast_lock`.
expand_cache: std.AutoHashMapUnmanaged(ExpandKey, *anyopaque) = .empty,
import_maps: Segmented(ImportMap) = .empty,
/// LAZY-PARSE state per FileId (Step 11): a file is discovered (source read, FileId +
/// table slots reserved) LONG before it is parsed — parsing is on demand, when a
/// Fetch/Prove task first needs the file's AST. `unparsed` = discovered only;
/// `parsing` = a ParseTask (this TaskIndex) is parsing it, suspend blocked-on it;
/// `parsed` = `parsed[fid]` is populated, proceed. Mirrors the FactKV/IdentKV protocol
/// but keyed by the dense FileId (a plain array, not a hashmap).
parse_state: Segmented(ParseState) = .empty,
/// the root FileId (its theorems are the roots of demand).
root_file: FileId = undefined,
/// The files this run was ASKED ABOUT — one for a single-file check, N for a directory. Set
/// by whoever racks the roots, all before the workers start, and never changed after — so it is
/// read without a lock. It exists for REPORTING (the summary counts, the axiom report and the
/// hole blast-radius all walk "the files the user named"), and for the one engine decision that
/// depends on it: `Verify.within_roots`, which proves only these files' theorems. `root_file`
/// is the first entry.
root_files: std.ArrayList(FileId) = .empty,
/// HOLES REACHED during the run: a `hole` decl is treated as an AXIOM everywhere except that
/// ProveTask records it here when it publishes (i.e. when something DEMANDED it). The summary
/// reports these (default mode rejects a hole-reaching result; --draft allows). See
/// [[hole-mechanism]].
holes_reached: std.ArrayList(HoleDecl) = .empty,
/// AXIOM ORIGINS: a published AXIOM's fact Index -> where it was declared. Recorded at publish
/// (the only place the declaring file is in hand); read by the `--axioms` report to name each
/// axiom's file:line. A `hole` publishes as an axiom and is recorded here too — the report
/// separates them by asking `holes_reached`.
axiom_origin: std.AutoHashMapUnmanaged(InternPool.Index, HoleDecl) = .empty,
/// `--trace-facts` output, ACCUMULATED rather than written as it happens: the demand engine
/// interleaves tasks, so writing each line to stderr when it is produced shreds them into each
/// other. The driver prints this once the run is quiescent.
fact_trace: std.ArrayList([]const u8) = .empty,
/// `query instance` matches, ACCUMULATED like `fact_trace` and for the same reason: the engine
/// interleaves tasks, so a match is found at an unpredictable moment and the driver reports it
/// once the run is quiescent. Usually one entry; more than one means a hash was asked about
/// that several instances share, which is itself worth seeing.
decoded_instances: std.ArrayList([]const u8) = .empty,
/// MODEL-DISCHARGED facts: every LOCAL fact a `model` names as the thing that discharges a
/// source obligation (`src <- local`, or a guard witness on a `:` map).
/// Such a fact is USED — by the model machinery rather than by a proof's citation closure, so
/// it never enters `axiom_taint` — and `--library` must not call it unused. Recorded by
/// ModelTask as each mapping resolves.
model_discharged: std.AutoHashMapUnmanaged(InternPool.Index, void) = .empty,
/// INSTANTIATED SCHEMAS: each `(file, name)` of a schema some proof demanded an instance of.
/// A theorem-schema's body is checked only at an instance, so `--library` fails on a root-file
/// one that is absent here: it was never checked at all. Under `side_lock`.
schemas_instantiated: std.AutoHashMapUnmanaged(SchemaAt, void) = .empty,
/// EXPANDED MACROS: each `(file, name)` of a macro some expansion unfolded. A macro is invisible
/// past expansion, so this is the only record of its use: `--library` fails on a root-file macro
/// absent here. Under `side_lock`.
macros_expanded: std.AutoHashMapUnmanaged(MacroAt, void) = .empty,
/// AXIOM TAINT (the `--axioms` report): a published fact Index -> the AXIOM fact Indexes its
/// proof transitively rests on. An axiom maps to `&.{itself}`; a theorem citing it INHERITS
/// that list (via `resolveFactRef`, accumulated in `Prove.axioms_used`) — the same side-channel
/// shape as `hole_taint`, and likewise never consulted for a proof verdict.
axiom_taint: std.AutoHashMapUnmanaged(InternPool.Index, []const InternPool.Index) = .empty,
/// MODEL TRANSFERS (the `--axioms` report): a published fact Index -> the model transfers its
/// OWN proof cites, `[using model(M) src.thm]`, one per (model, source file). Direct steps
/// only, not inherited: it answers "is this proof a transfer?", which the axiom list cannot,
/// since a transfer rests on the target's axioms the way a local proof does. Under `side_lock`.
transfers: std.AutoHashMapUnmanaged(InternPool.Index, []const Transfer) = .empty,
/// THE PROOF TREE: a published fact Index -> the `(namespace, name)` of the proof that
/// DEMANDED it, or null for a root (a theorem the run was asked to check).
///
/// The parent is a KEY, not an Index, because a fact's Index does not exist until its
/// statement is elaborated (`Key.Fact` includes the formula) — whereas a demanding proof
/// knows its own `(namespace, name)` from the moment it starts. The namespace already
/// encodes `(model, file)`, so a model TRANSFER and its source are distinct parents.
///
/// One node per ProveTask that actually proves something — a `.theorem` or a schema
/// `.instance`. An AXIOM and a HOLE are LEAVES and get no node: their assertion IS the
/// fact, nothing was demanded to establish it (they seed `axiom_taint` with themselves
/// instead).
///
/// The parent pointer IS the demand chain: walk it to a root to recover "why was this
/// proved". A fact is keyed in a namespace and `Key.Namespace = {model, file}`, so a model
/// TRANSFER of `src.thm` and the source `src.thm` are distinct nodes — which is what lets a
/// failed transfer say "model M cannot transfer src.thm" against the citing step rather
/// than against the source theorem's own line (the diagnostic that cost this project two
/// wrong root-cause analyses).
///
/// APPEND-ONLY and keyed by interned identity, so it is insensitive to scheduling: a second
/// demander of an already-proven fact adds nothing (the first proof is the one that
/// happened). Report ORDER must still come from declaration sites, never from task order.
proof_parent: std.AutoHashMapUnmanaged(InternPool.Index, ?FactKV.Key) = .empty,
/// HOLE TAINT (for the summary's blast-radius): a published fact Index -> the hole NAMES it
/// transitively rests on. A `hole` maps to `&.{its own name}`; a theorem citing a hole-tainted
/// fact INHERITS that list (via `resolveFactRef`, accumulated in `Prove.holes_used`). Read to
/// report, per hole, which theorems rest on it ("rested on by: …"). Hole = axiom everywhere
/// else; this is a pure reporting side-channel, never consulted for the proof verdict.
hole_taint: std.AutoHashMapUnmanaged(InternPool.Index, []const InternPool.StrId) = .empty,
/// MACRO EXPANSION (Engine/Expand): the hygienic-binder counter (`name#N` — program-wide, so
/// two expansions nested by substitution never rename to the same binder).
expand_fresh: u32 = 0,
/// MODEL MAPPINGS ONTO DEFINES: `model M { src.UNIT: DOUBLED }` where `DOUBLED` is a macro. A
/// macro has no pool Index, so it cannot sit in M's mapping table; instead the mapping is
/// recorded here — (M, the source NAME as written) → the macro — and the expansion pass,
/// expanding a source proof under M, treats that source name AS the macro (substituting its
/// body, in the parent space). Keyed by `(namespace, name)` like every other mapping, so one
/// spelling of an entity can expand to a macro while a sibling spelling stays a symbol; the
/// entity Index rides along for composition. Filled by ModelTask at publish; composed models
/// copy their inner's entries (`copyModelMacroTargets`), and the pass walks a model's parent
/// chain for the rest.
model_macro_targets: std.AutoHashMapUnmanaged(ModelMacroKey, ModelMacroHit) = .empty,

pub const ModelMacroKey = struct { model: InternPool.Index, ns: InternPool.Index, name: InternPool.StrId };
/// What a macro-target key maps to: the macro, plus the source entity the name resolves to.
pub const ModelMacroHit = struct { src: InternPool.Index, def: MacroKey };

/// `cites` is the CITED-HOLE locator (`hole x cites "src": …`), interned; `.none` for a bare
/// hole. A cited hole is still disclosed, but it does not fail a strict check — the citation
/// is an external authority this checker cannot verify, so it reports it instead.
pub const HoleDecl = struct {
    name: InternPool.StrId,
    file: InternPool.Index,
    loc: u32,
    cites: InternPool.StrId = .none,
};

/// Where a file was discovered from: the import token (`loc`, in `file`) that named it.
pub const Origin = struct { file: FileId, loc: u32 };

/// A macro's identity (its home file + name) — the key of the expansion pass's per-macro
/// "alias written as a macro" lint (diagnosed once, at the first use).
pub const MacroKey = struct { file: InternPool.Index, name: InternPool.StrId };

pub const ParseState = union(enum) {
    unparsed,
    parsing: Engine.TaskIndex,
    parsed,
};

/// Intern a resolved path to its `.file` entity Index — the context-global file
/// identity. The InternPool dedups: the same path always yields the same Index.
pub fn fileIndex(self: *Context, resolved_path: []const u8) !InternPool.Index {
    // identity is the ABSOLUTE path: an import spelled relatively and one spelled absolutely
    // name the same file. The display path (`files[].path`) keeps the caller's spelling.
    var buffer: [std.fs.max_path_bytes]u8 = undefined;
    var fixed: std.heap.FixedBufferAllocator = .init(&buffer);
    const key = if (self.cwd.len == 0 or std.fs.path.isAbsolute(resolved_path))
        resolved_path
    else
        std.fs.path.resolve(fixed.allocator(), &.{ self.cwd, resolved_path }) catch resolved_path;
    const path_id = try self.interner.internString(key);
    return self.interner.intern(.{ .file = .{ .path = path_id } });
}

/// The FileId already assigned to a resolved path, or null if not yet discovered. Reads
/// through the pool (interns the path -> file Index -> the pool_file map).
pub fn lookupFile(self: *Context, resolved_path: []const u8) !?FileId {
    return self.fileOf(try self.fileIndex(resolved_path));
}

/// Register a newly-discovered file: intern its path (the file entity), assign a FileId,
/// reserve its table slots. IDEMPOTENT — a repeat path returns the existing FileId
/// (the pool dedups the path to one file Index, and pool_file maps it to one FileId).
/// Pub: the parse task (Engine/ParseTask.zig) discovers a file's imports.
pub fn discover(self: *Context, resolved_path: []const u8, origin: ?Origin) !FileId {
    const file_index = try self.fileIndex(resolved_path);
    // ONE TRANSACTION: check, mint the id, grow the five per-file tables, record the
    // mapping. Two tasks discovering the same path concurrently would otherwise both miss
    // and both mint, giving one file two FileIds — and the appends themselves must not
    // interleave, since the tables are grown in lockstep and indexed by that id.
    self.files_lock.lock();
    defer self.files_lock.unlock();
    // direct map read, NOT `fileOf`: we already hold `files_lock` (it is not reentrant).
    if (self.pool_file.get(file_index)) |existing| return existing;

    const file_id: FileId = @enumFromInt(self.files.len);
    // the SOURCE is not read here: the file's ParseTask reads it (and extracts a literate
    // document's 2b4m blocks) when the file is actually parsed. Until then it is empty.
    _ = try self.files.append(self.arena, .{ .path = resolved_path, .source = "" });
    _ = try self.origins.append(self.arena, origin);
    _ = try self.parsed.append(self.arena, .{ .decls = &.{} });
    _ = try self.import_maps.append(self.arena, .{});
    _ = try self.parse_state.append(self.arena, .unparsed);
    try self.pool_file.put(self.arena, file_index, file_id);
    return file_id;
}

/// TEST RIG entry: discover `path` with its source ALREADY IN HAND (an in-memory fixture that
/// parses + registers the file itself, bypassing ParseTask). Production never preloads — a
/// ParseTask reads its own file.
pub fn preload(self: *Context, path: []const u8, source: []const u8) !FileId {
    const fid = try self.discover(path, null);
    self.files.at(@intFromEnum(fid)).source = source; // in place
    return fid;
}

/// Register one decl in the by-name AST registry under (file, its stamped name). A
/// duplicate name in a file leaves the FIRST winning (later decls don't overwrite): this is
/// LOAD-BEARING — the re-entrant demand tasks (Model/Fetch materialization) re-register a
/// file's decls idempotently and rely on keep-first silence. Returns `true` if this was a
/// FRESH insert, `false` if the name was already registered. Only ParseTask's first,
/// authoritative pass acts on `false` (a genuine intra-file duplicate declaration); the
/// re-registration callers ignore it. A `forward` (`intheory`) decl is SKIPPED (returns
/// true): it is a manifest PROMISE, not a definition — it must never occupy a name's slot
/// (else it shadows the real theorem the promise refers to); ParseTask checks fulfilment
/// separately.
pub fn registerDecl(self: *Context, file: FileId, decl: *const ast.Decl) std.mem.Allocator.Error!bool {
    if (decl.* == .forward) return true;
    self.ast_lock.lock();
    defer self.ast_lock.unlock();
    const gop = try self.ast_index.getOrPut(self.arena, .{ .file = file, .name = ast.declName(decl).name });
    if (!gop.found_existing) gop.value_ptr.* = decl;
    return !gop.found_existing;
}

/// The macro a source NAME (written at `(ns, name)`) maps onto under `model` (or a model up
/// its parent chain — a composed model's parent is its outer model, whose entries apply to
/// every name the inner leaves alone). Null = no macro mapping.
/// Takes `side_lock`: `copyModelMacroTargets` writes this map DURING proving (a ModelTask
/// composing two models), and a rehash under an unguarded read walks freed metadata.
pub fn modelMacroTarget(self: *const Context, model: InternPool.Index, ns: InternPool.Index, name: InternPool.StrId) ?MacroKey {
    // ALIASES FOLLOW THE NAME THEY ALIAS, as `IdentKV.modelImage` has it for a symbol target: ask at
    // the written spelling, then at its immediate alias target, and so to the root. A spelling the
    // model maps onto a symbol answers for itself, so the climb stops there. One lock at a time:
    // `side_lock` is released before the ident table is read.
    const idents = @constCast(&self.idents);
    var key: IdentKV.Key = .{ .namespace = ns, .name = name };
    var hops: usize = 0;
    while (hops < 64) : (hops += 1) {
        if (self.modelMacroTargetAt(model, key.namespace, key.name)) |d| return d;
        const done = switch (idents.lookup(self.io, key) orelse return null) {
            .done => |d| d,
            .in_flight => return null,
        };
        if (model != InternPool.Index.none and model != .universe and
            self.interner.lexicalImageOf(model, key.namespace, key.name, done.index) != null) return null;
        key = done.via orelse return null;
    }
    return null;
}

/// The lookup at exactly the spelling `(ns, name)`.
fn modelMacroTargetAt(self: *const Context, model: InternPool.Index, ns: InternPool.Index, name: InternPool.StrId) ?MacroKey {
    const lock = @constCast(&self.side_lock);
    lock.lock();
    defer lock.unlock();
    return self.modelMacroTargetLocked(model, ns, name);
}

/// The lookup proper — callers already holding `side_lock` use this.
fn modelMacroTargetLocked(self: *const Context, model: InternPool.Index, ns: InternPool.Index, name: InternPool.StrId) ?MacroKey {
    var cur = model;
    while (cur != InternPool.Index.none and cur != .universe) {
        if (self.model_macro_targets.get(.{ .model = cur, .ns = ns, .name = name })) |d| return d.def;
        const m = self.interner.keyOf(cur).model;
        if (m.parent == cur) break;
        cur = m.parent;
    }
    return null;
}

/// COMPOSE two models, `outer ∘ inner`, resolving each inner target under the outer model BY
/// THE SPELLING IT WAS WRITTEN AT — the same way a name in a proof resolves, alias climb
/// included — so the composed model agrees with name resolution. A target with no spelling (its
/// declaration is not in the registry) falls back to its root Index. See `InternPool.composeModelWith`.
pub fn composeModel(self: *Context, outer: InternPool.Index, inner: InternPool.Index) std.mem.Allocator.Error!InternPool.Index {
    return self.interner.composeModelWith(self.io, outer, inner, ByName{ .ctx = self });
}

const ByName = struct {
    ctx: *Context,
    pub fn image(self: ByName, outer: InternPool.Index, e: InternPool.Key.Lexical) InternPool.Index {
        if (e.tgt_ns == InternPool.Index.none) return self.ctx.interner.applyModel(outer, e.tgt);
        if (self.ctx.idents.lookup(self.ctx.io, .{ .namespace = e.tgt_ns, .name = e.tgt_name })) |st| switch (st) {
            .done => |d| return self.ctx.idents.modelImage(self.ctx.io, outer, .{ .namespace = e.tgt_ns, .name = e.tgt_name }, d),
            .in_flight => {},
        };
        if (self.ctx.facts.lookup(self.ctx.io, .{ .namespace = e.tgt_ns, .name = e.tgt_name })) |st| switch (st) {
            .proven => |x| return self.ctx.facts.modelImage(self.ctx.io, outer, .{ .namespace = e.tgt_ns, .name = e.tgt_name }, x),
            // neither yields an image yet; `pending` is an undemanded lemma, which a model
            // never maps (a lemma is not exported, so no model block can name it).
            .in_flight, .pending => {},
        };
        return self.ctx.interner.applyModel(outer, e.tgt);
    }
};

/// After `composed = outer ∘ inner`: the inner's macro mappings apply to the composed model
/// as-is (its sources are the composed model's sources); an outer macro mapping of a symbol
/// the inner maps ONTO (`inner: s → t`, `outer: t → D`) applies to `s`. Outer mappings of
/// symbols the inner leaves alone are found through the parent chain (composed.parent = outer).
pub fn copyModelMacroTargets(self: *Context, composed: InternPool.Index, outer: InternPool.Index, inner: InternPool.Index) std.mem.Allocator.Error!void {
    // The outer's hits first: each lookup climbs aliases and takes its own locks.
    const Entry = struct { key: ModelMacroKey, hit: ModelMacroHit };
    var pending: std.ArrayList(Entry) = .empty;
    for (self.interner.keyOf(inner).model.lexical) |m| {
        if (m.tgt_ns == InternPool.Index.none) continue; // a target with no spelling names no macro
        if (self.modelMacroTarget(outer, m.tgt_ns, m.tgt_name)) |d| try pending.append(self.arena, .{ .key = .{ .model = composed, .ns = m.ns, .name = m.name }, .hit = .{ .src = m.src, .def = d } });
    }
    // ONE lock across the read-modify-write: the iterator and the puts below must not interleave
    // with another task's lookup.
    self.side_lock.lock();
    defer self.side_lock.unlock();
    var it = self.model_macro_targets.iterator();
    while (it.next()) |e| {
        if (e.key_ptr.model == inner) try pending.append(self.arena, .{ .key = .{ .model = composed, .ns = e.key_ptr.ns, .name = e.key_ptr.name }, .hit = e.value_ptr.* });
    }
    for (pending.items) |p| try self.model_macro_targets.put(self.arena, p.key, p.hit);
}

/// Resolve a decl by NAME in a file (registry lookup; null = no such decl). Replaces the
/// linear `parsed[fid].decls` name-scans, and transparently serves synthetic decls.
pub fn declOf(self: *const Context, file: FileId, name: InternPool.StrId) ?*const ast.Decl {
    // A read takes the lock too: the map REHASHES on growth, so an unguarded read can race
    // a concurrent `registerDecl` (the accelerant producers register synthetics DURING
    // proving, so this map is not write-once). `@constCast` because the lock is mutable
    // state on an otherwise-read-only view.
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    return self.ast_index.get(.{ .file = file, .name = name });
}

/// Record that the step at `loc` in `file`, proving in `model`, produced the synthetic `decl` (keep-first WITHIN a space: a step produces its synthetic once per
/// space, and re-proving the same space is deterministic, so the first stays the answer).
pub fn registerSynthetic(self: *Context, file: FileId, loc: u32, model: InternPool.Index, decl: DeclKey) std.mem.Allocator.Error!void {
    self.ast_lock.lock();
    defer self.ast_lock.unlock();
    const gop = try self.synthetic_at.getOrPut(self.arena, .{ .file = file, .loc = loc, .model = model });
    if (!gop.found_existing) {
        gop.value_ptr.* = decl;
        @import("perf.zig").bump(.synthetics_registered);
    }
    try self.synthetic_names.put(self.arena, decl.name, {});
}

/// Is `name` a synthetic decl (one an accelerant generated)? See `synthetic_names`.
pub fn isSyntheticName(self: *const Context, name: InternPool.StrId) bool {
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    return self.synthetic_names.contains(name);
}

/// The cached expansion for a decl (keyed by its source formula pointer), or null. Opaque:
/// the caller owns the boxed `Expand.Proof`.
pub fn expandCached(self: *const Context, file: InternPool.Index, formula: usize, model: InternPool.Index) ?*anyopaque {
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    return self.expand_cache.get(.{ .file = file, .formula = formula, .model = model });
}

/// Record a decl's expansion. Keep-first (deterministic). `box` is on `ctx.arena`.
pub fn putExpandCache(self: *Context, file: InternPool.Index, formula: usize, model: InternPool.Index, box: *anyopaque) std.mem.Allocator.Error!void {
    self.ast_lock.lock();
    defer self.ast_lock.unlock();
    const gop = try self.expand_cache.getOrPut(self.arena, .{ .file = file, .formula = formula, .model = model });
    if (!gop.found_existing) gop.value_ptr.* = box;
}

/// The synthetic decl the step at `loc` in `file` produced IN `model`'s space, if any.
/// `.universe` (equivalently `.none`) is the ordinary un-modelled space.
pub fn syntheticAt(self: *const Context, file: FileId, loc: u32, model: InternPool.Index) ?*const ast.Decl {
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    const key = self.synthetic_at.get(.{ .file = file, .loc = loc, .model = model }) orelse return null;
    return self.ast_index.get(key);
}

/// Did the step at `loc` in `file` produce a synthetic in ANY space? For callers asking
/// "is this offset inside a generated proof?" rather than reading one particular space —
/// a step reached only under a model has no universe-space entry to find.
pub fn syntheticAtAnySpace(self: *const Context, file: FileId, loc: u32) bool {
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    var it = self.synthetic_at.iterator();
    while (it.next()) |e| {
        if (e.key_ptr.file == file and e.key_ptr.loc == loc) return true;
    }
    return false;
}

/// Every space in which the step at `loc` in `file` produced a synthetic, as (model, decl)
/// pairs — what `debug accelerant` enumerates when asked for a step's spaces. Allocated in
/// `arena`; order is the map's, so callers that show it to a user should sort.
pub fn syntheticSpacesAt(
    self: *const Context,
    arena: std.mem.Allocator,
    file: FileId,
    loc: u32,
) std.mem.Allocator.Error![]const SyntheticSpace {
    const Pair = SyntheticSpace;
    const lock = @constCast(&self.ast_lock);
    lock.lock();
    defer lock.unlock();
    var out: std.ArrayList(Pair) = .empty;
    var it = self.synthetic_at.iterator();
    while (it.next()) |e| {
        if (e.key_ptr.file != file or e.key_ptr.loc != loc) continue;
        const decl = self.ast_index.get(e.value_ptr.*) orelse continue;
        try out.append(arena, .{ .model = e.key_ptr.model, .decl = decl });
    }
    return out.items;
}

/// Ensure `file`'s AST is available, the LAZY-PARSE demand step. Returns:
///   - `.parsed`  → `parsed[fid]` is populated; the caller proceeds.
///   - `.parsing` → a ParseTask is producing it; the caller SUSPENDS on that TaskIndex.
/// On the first (`unparsed`) call it racks the file's ParseTask (claiming `parsing` with
/// that task's index) and returns `.parsing`. Idempotent: a second demander sees the
/// live `parsing` and suspends on the same task. `h` racks; single-threaded so the
/// discover→check→rack window is uncontended.
/// PUBLISH a file as parsed. Taken under `files_lock` — the lock `demandParse` READS the
/// state under — so that everything the ParseTask wrote before this point (the decl
/// registrations, the import map) happens-before any reader that observes `.parsed`.
///
/// A plain store here was a real race: nothing ordered it after the writes it announces,
/// so the compiler may hoist it above the preceding `ast_lock` release and a reader on
/// another thread can see `.parsed` while `declOf` still misses. In `Expand.resolveDeclMacro`
/// a miss means "not a macro", the guard is left opaque, and a FetchTask later hits the
/// macro-misuse arm: `'isBig' is a macro — it expands where it is used` on
/// `define_guard_nested.b4m`, 2 runs in 20 at `-j8` and never under `--chaos` (which
/// reorders the schedule without threads — this needs two).
pub fn markParsed(self: *Context, fid: FileId) void {
    self.files_lock.lock();
    defer self.files_lock.unlock();
    self.parse_state.set(@intFromEnum(fid), .parsed);
}

pub fn demandParse(self: *Context, h: *Engine.Handle, file: InternPool.Index) std.mem.Allocator.Error!ParseState {
    const fid = self.fileOf(file) orelse return .unparsed; // undiscovered — caller errors
    const idx = @intFromEnum(fid);
    // The CLAIM (`unparsed` -> rack -> `.parsing`) is one transaction for the same reason
    // `discover` is: two demanders racing it would rack two ParseTasks for one file, which
    // double-registers its decls and double-counts `declarations`.
    self.files_lock.lock();
    defer self.files_lock.unlock();
    switch (self.parse_state.get(idx)) {
        .parsed => return .parsed,
        .parsing => |t| return .{ .parsing = t },
        .unparsed => {
            const t = try h.rackIndexed(try Engine.ParseTask.new(self.arena, .{ .file_id = fid }));
            self.parse_state.set(idx, .{ .parsing = t });
            return .{ .parsing = t };
        },
    }
}

/// The demand entry — ONE engine pass to quiescence (Step 11: parsing is itself lazy).
/// Rack the root ParseTask; it parses the root and, being the root, scans its theorems
/// and racks a ProveTask each. From there DEMAND drives everything: a Prove/Fetch task
/// that needs a not-yet-parsed cited file racks that file's ParseTask (`demandParse`) and
/// suspends until it completes. Imported files are parsed only when cited into — no eager
/// transitive parse. (Loading is a thing you DO with a context.)
pub fn loadProject(self: *Context, root_path: []const u8) !FileId {
    return self.loadRoots(&.{.{ .path = root_path }});
}

/// A root of the run: a file the user asked to check — a PATH; its ParseTask reads it. With
/// `theorem` null, EVERY local theorem (and axiom statement) in it is a proof obligation; with a
/// name, only that theorem is.
pub const Root = struct { path: []const u8, theorem: ?[]const u8 = null };

/// THE ENTRY: rack the tasks the request names, then run the engine once to quiescence.
///   - `check <file>`           → a ParseTask that SEEDS proofs (racks a ProveTask per theorem).
///   - `check <file> <theorem>` → a ParseTask that seeds nothing + the ONE ProveTask, racked
///                                here; it suspends on the parse and resolves the name itself
///                                (a missing/misused name is that task's diagnostic).
///   - `check <dir>`            → a seeding ParseTask per file.
/// The entry only racks; from there DEMAND drives everything (an import is parsed when cited
/// into, a fact proved when cited). Sharing the pass is why a directory is N roots and not N
/// runs: a fact two roots cite is proved once. Returns the first root (`self.root_file`).
/// The dense FileId a diagnostic whose offset indexes `file` renders against. Every
/// `sink.add` takes its file explicitly (see diagnostics.zig — it must never be ambient
/// state), and the demand tasks hold pool `.file` Indexes, so this is the bridge. 0 when
/// the file is undiscovered: an offset with nowhere to anchor, which `render` clamps.
/// One model-macro mapping: the source name as written (`ns`, `name`), the entity it resolves
/// to, and the macro it maps onto.
pub const ModelMacroTarget = struct { ns: InternPool.Index, name: InternPool.StrId, src: InternPool.Index, def: MacroKey };

/// Record a model's macro targets. Guarded: a ModelTask publishes these DURING proving,
/// while other tasks are calling `modelMacroTarget`.
pub fn recordModelMacroTargets(self: *Context, model: InternPool.Index, targets: []const ModelMacroTarget) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    for (targets) |t| try self.model_macro_targets.put(self.arena, .{ .model = model, .ns = t.ns, .name = t.name }, .{ .src = t.src, .def = t.def });
}

/// Read `fact`'s axiom set UNDER THE LOCK — for readers that run DURING proving, where a
/// concurrent publish can rehash the map out from under an unguarded `get`. (The reporting
/// reads in root.zig run after quiescence and stay unguarded by design.)
pub fn axiomTaintOf(self: *const Context, fact: InternPool.Index) ?[]const InternPool.Index {
    const lock = @constCast(&self.side_lock);
    lock.lock();
    defer lock.unlock();
    return self.axiom_taint.get(fact);
}

/// Same, for the hole taint.
pub fn holeTaintOf(self: *const Context, fact: InternPool.Index) ?[]const InternPool.StrId {
    const lock = @constCast(&self.side_lock);
    lock.lock();
    defer lock.unlock();
    return self.hole_taint.get(fact);
}

/// Record that `fact` rests on `axioms` (the `--axioms` report's edge). Publish-time.
pub fn recordAxiomTaint(self: *Context, fact: InternPool.Index, axioms: []const InternPool.Index) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.axiom_taint.put(self.arena, fact, axioms);
}

/// Record `fact`'s parent in the proof tree — the fact whose proof demanded it, or
/// `InternPool.Index.none` for a root. Keep-first: a fact is proved once, and the demander
/// that raced to it first is the one whose proof actually caused the work.
pub fn recordProofParent(self: *Context, fact: InternPool.Index, parent: ?FactKV.Key) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    const gop = try self.proof_parent.getOrPut(self.arena, fact);
    if (!gop.found_existing) gop.value_ptr.* = parent;
}

/// The chain of facts that led to `fact` being proved, innermost FIRST (`fact` itself, then
/// its demander, ...) up to a root. Bounded by the table size, so a cycle cannot loop
/// forever. Reads unguarded: callers use it after quiescence, when nothing is still writing.
pub fn proofChain(self: *const Context, arena: std.mem.Allocator, fact: InternPool.Index) std.mem.Allocator.Error![]const FactKV.Key {
    var out: std.ArrayList(FactKV.Key) = .empty;
    var cur: ?FactKV.Key = self.proof_parent.get(fact) orelse null;
    var hops: usize = 0;
    while (hops <= self.proof_parent.count()) : (hops += 1) {
        const key = cur orelse break; // a root: nobody demanded it
        try out.append(arena, key);
        // `lookup` takes the table's lock, so it needs a mutable receiver; this walk is
        // logically read-only (same pattern as `declOf`/`fileOf`).
        const state = @constCast(&self.facts).lookup(self.io, key) orelse break;
        const parent_fact = switch (state) {
            .proven => |ix| ix,
            // not proved, so there is no parent link to follow: `in_flight` is still being
            // proved, `pending` is an undemanded lemma. The chain ends here either way.
            .in_flight, .pending => break,
        };
        cur = self.proof_parent.get(parent_fact) orelse null;
    }
    return out.items;
}

/// Record where the axiom `fact` was declared (its site in the `--axioms` report).
pub fn recordAxiomOrigin(self: *Context, fact: InternPool.Index, decl: HoleDecl) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.axiom_origin.put(self.arena, fact, decl);
}

/// Record that `fact` rests on the named `holes` (the `--draft` blast radius).
pub fn recordHoleTaint(self: *Context, fact: InternPool.Index, holes: []const InternPool.StrId) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.hole_taint.put(self.arena, fact, holes);
}

/// Record that a hole declaration was actually REACHED by a proof. Once per declaration site:
/// every instance of a hole schema reaches the same hole.
pub fn recordHoleReached(self: *Context, decl: HoleDecl) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    for (self.holes_reached.items) |seen| {
        if (seen.file == decl.file and seen.loc == decl.loc) return;
    }
    try self.holes_reached.append(self.arena, decl);
}

pub const SchemaAt = struct { file: InternPool.Index, name: InternPool.StrId };

pub const MacroAt = struct { file: InternPool.Index, name: InternPool.StrId };

/// Note that an expansion unfolded the macro `name` declared in `file`.
pub fn recordMacroExpanded(self: *Context, at: MacroAt) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.macros_expanded.put(self.arena, at, {});
}

/// Note that a proof demanded an instance of the schema `name` declared in `file`.
pub fn recordSchemaInstantiated(self: *Context, at: SchemaAt) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.schemas_instantiated.put(self.arena, at, {});
}

/// A `[using model(M) src.thm]` step: the model it names and the file `src.thm` comes from.
pub const Transfer = struct { model: InternPool.Index, source_file: InternPool.Index };

/// Record the model transfers `fact`'s own proof cites (the `--axioms` report). Publish-time.
pub fn recordTransfers(self: *Context, fact: InternPool.Index, transfers: []const Transfer) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.transfers.put(self.arena, fact, transfers);
}

/// Record that a `model` names `fact` as a discharger — `--library` counts that as USE.
pub fn recordModelDischarged(self: *Context, fact: InternPool.Index) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.model_discharged.put(self.arena, fact, {});
}

/// Add to the running declaration count (the summary line's total).
pub fn addDeclarations(self: *Context, n: usize) void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    self.declarations += n;
}

/// Append a `--trace-facts` line. Buffered on the Context because per-task stderr writers
/// interleave into shredded output; printed once, before the verdict.
pub fn traceLine(self: *Context, line: []const u8) void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    self.fact_trace.append(self.arena, line) catch {};
}

/// Record a `query instance` match. Same lock as `traceLine` and for the same reason — this is
/// a side table written by a task mid-run (`[[side-table-lock-discipline]]`).
///
/// DEDUPED BY TEXT, because a ProveTask is RE-ENTERED: it suspends on a dependency and resumes,
/// running `run` again each time, so one instance reported itself three times on the first
/// working version. Deduping on the rendered text is right rather than counting entries — two
/// genuinely distinct instances sharing a queried hash (the collision case, worth seeing)
/// render differently, while one instance re-entered renders identically.
pub fn noteDecodedInstance(self: *Context, text: []const u8) void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    for (self.decoded_instances.items) |have| if (std.mem.eql(u8, have, text)) return;
    self.decoded_instances.append(self.arena, text) catch {};
}

/// A sort, quoted, for a mismatch diagnostic against `other`: `'Fn'`. Two sorts from different
/// files may share a name, and "expected sort 'Fn', got 'Fn'" then says nothing, so when the
/// names agree each is followed by the file that declared it: `'Fn' (from std/function.b4m)`.
pub fn sortLabel(self: *Context, arena: std.mem.Allocator, sort: InternPool.Index, other: InternPool.Index) std.mem.Allocator.Error![]const u8 {
    const name = self.interner.sortName(sort);
    const plain = try std.fmt.allocPrint(arena, "'{s}'", .{name});
    if (sort == other or !std.mem.eql(u8, name, self.interner.sortName(other))) return plain;
    const home = self.idents.homeOf(self.io, sort) orelse return plain;
    const fid = self.fileOf(self.interner.keyOf(home.namespace).namespace.file) orelse return plain;
    // the display path, spelled as the file was reached, as every diagnostic prints it
    return std.fmt.allocPrint(arena, "'{s}' (from {s})", .{ name, self.files.get(@intFromEnum(fid)).path });
}

/// The file table as a flat slice, for the diagnostic renderer (which indexes it by the
/// `file` each diagnostic carries). Built on `arena` AFTER the run, when the table has
/// stopped growing — the segmented store exists precisely so the live table need not be
/// contiguous while tasks are appending to it.
/// The dense FileId a pool `.file` Index was discovered as, or null. GUARDED: `discover`
/// inserts into this map, which REHASHES on growth, so an unguarded read can race a
/// concurrent discovery — and every task does this lookup constantly.
pub fn fileOf(self: *const Context, file: InternPool.Index) ?FileId {
    const lock = @constCast(&self.files_lock);
    lock.lock();
    defer lock.unlock();
    return self.pool_file.get(file);
}

/// An error raised while re-checking a proof through a model reports the SOURCE file's offset,
/// so the consumer is not on the line. This is the note that names it: the model stack, each
/// model with the file its block is declared in, the source's side first and the consuming file last. Null outside a transfer.
pub fn modelStackNote(self: *const Context, arena: std.mem.Allocator, model: InternPool.Index) ?[]const u8 {
    if (model == InternPool.Index.none or model == .universe) return null;
    var buf: std.ArrayList(u8) = .empty;
    buf.appendSlice(arena, "\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:") catch return null;
    var m = model;
    var depth: usize = 0;
    while (m != InternPool.Index.none and m != .universe and depth < 32) : (depth += 1) {
        const key = self.interner.keyOf(m);
        if (key != .model) break;
        const path = if (self.fileOf(key.model.home)) |fid| self.files.get(@intFromEnum(fid)).path else "?";
        const named = if (key.model.home != InternPool.Index.none)
            if (self.interner.namespace(.universe, key.model.home)) |home_ns| @constCast(&self.idents).nameOf(self.io, home_ns, if (key.model.declared != InternPool.Index.none) key.model.declared else m) else |_| null
        else
            null;
        if (named) |n| {
            buf.print(arena, "\n    model {s}, declared in {s}", .{ self.interner.stringBytes(n), path }) catch return null;
        } else {
            buf.print(arena, "\n    model declared in {s}", .{path}) catch return null;
        }
        m = key.model.parent;
    }
    return buf.items;
}

/// Is `fid` one of the files this run was asked about? Lock-free: `root_files` is complete
/// before any worker runs.
pub fn isRootFile(self: *const Context, fid: FileId) bool {
    return std.mem.indexOfScalar(FileId, self.root_files.items, fid) != null;
}

pub fn fileList(self: *const Context, arena: std.mem.Allocator) std.mem.Allocator.Error![]const diagnostics.FileSrc {
    const out = try arena.alloc(diagnostics.FileSrc, self.files.len);
    for (out, 0..) |*slot, i| slot.* = self.files.get(@intCast(i));
    return out;
}

pub fn diagFile(self: *const Context, file: InternPool.Index) u32 {
    const fid = self.fileOf(file) orelse return 0;
    return @intFromEnum(fid);
}

pub fn loadRoots(self: *Context, roots: []const Root) !FileId {
    std.debug.assert(roots.len > 0);
    var eng = Engine.init(self.arena, self, self.io);
    // Every off-worker load reports to `eng` (`externalEnd`), so all of them must land before
    // this frame ends — including on the failure path, where `runWorkers` returns with loads
    // still in flight. `runWorkers` joins every worker first, so nothing submits after it
    // returns and the barrier is exact.
    defer if (self.loader) |l| l.drain();
    eng.trace = self.verify.trace_facts;
    if (self.verify.chaos_seed) |seed| eng.chaos = .init(seed); // --chaos: shuffle scheduling
    for (roots) |r| {
        const fid = try self.discover(r.path, null);
        try self.root_files.append(self.arena, fid);
        // a path listed twice (or already discovered as another root's import) parses once —
        // `parse_state` is the guard.
        if (self.parse_state.get(@intFromEnum(fid)) == .unparsed) {
            const t = try eng.rack(try Engine.ParseTask.new(self.arena, .{ .file_id = fid, .seed_proofs = r.theorem == null }));
            self.parse_state.set(@intFromEnum(fid), .{ .parsing = t });
        }
        if (r.theorem) |name| {
            _ = try eng.rack(try Engine.ProveTask.new(self.arena, .{ .file = try self.fileIndex(r.path), .name = try self.interner.internString(name) }));
        }
    }
    self.root_file = self.root_files.items[0];
    try eng.runWorkers(self.verify.effectiveWorkers());
    try self.reportWedge(&eng);
    try self.reportUnusedSubstitutions();
    // AFTER quiescence: whatever is still `pending` was declared and never demanded. Suppressed
    // under a SINGLE-THEOREM check, where only the named root was ever a demand source — a
    // narrow check must not report file-wide hygiene it had no chance to exercise.
    const single = for (roots) |r| {
        if (r.theorem != null) break true;
    } else false;
    if (!single) try self.reportUncitedLemmas();
    return self.root_file;
}

/// A PARSE-ONLY run, for the read-only queries: parse `paths` through the same ParseTasks and
/// loader a check uses, seeding no proofs, and — when `transitive` — everything they import.
/// A ParseTask only DISCOVERS its imports, so the closure takes one round per import depth:
/// each round parses the previous round's unparsed imports. Repeat calls reuse what is
/// already parsed. The ASTs land in `parsed`.
pub fn parseFiles(self: *Context, paths: []const []const u8, transitive: bool) !void {
    defer if (self.loader) |l| l.drain();
    var frontier: std.ArrayList(FileId) = .empty;
    for (paths) |p| try frontier.append(self.arena, try self.discover(p, null));
    while (frontier.items.len > 0) {
        var eng = Engine.init(self.arena, self, self.io);
        for (frontier.items) |fid| {
            const idx = @intFromEnum(fid);
            if (self.parse_state.get(idx) != .unparsed) continue;
            const t = try eng.rack(try Engine.ParseTask.new(self.arena, .{ .file_id = fid }));
            self.parse_state.set(idx, .{ .parsing = t });
        }
        try eng.runWorkers(self.verify.effectiveWorkers());
        if (!transitive) return;
        var next: std.ArrayList(FileId) = .empty;
        for (frontier.items) |fid| {
            var it = self.import_maps.at(@intFromEnum(fid)).valueIterator();
            while (it.next()) |child| {
                if (self.parse_state.get(@intFromEnum(child.*)) == .unparsed) try next.append(self.arena, child.*);
            }
        }
        frontier = next;
    }
}

/// A run that ends with tasks still PARKED abandoned work: nothing could wake them. Report
/// the ones that form a CYCLE — tasks waiting on each other, so no order could have helped.
///
/// The other kind of wedge is a task parked behind a proof that FAILED: that proof published
/// nothing, so its `in_flight` claim stands forever and its citers never wake. Its root cause
/// is already in the sink (the failure's own diagnostic), so re-reporting the consequence
/// would add an error to every failing file. `Engine.Wedged.in_cycle` is exactly that split.
///
/// Why this must exist: without it a citation cycle is SILENT — the theorems are simply never
/// proved, the run looks quiescent, and `2b4m check` prints `OK: 0 facts proved` and exits
/// 0. Silence must never imply verification.
/// Collect every name a step tree CITES, for the uncited-lemma filter. Syntactic and coarse
/// on purpose: it answers "would this have been demanded had the schema been instantiated",
/// so over-collecting is safe (it only ever excuses a lemma from the hygiene report) while
/// missing one would produce a false complaint.
fn collectCited(
    arena: std.mem.Allocator,
    out: *std.AutoHashMapUnmanaged(InternPool.StrId, void),
    steps: []const ast.Step,
) std.mem.Allocator.Error!void {
    for (steps) |step| switch (step.body) {
        .claim => |c| {
            for (c.refs) |r| try out.put(arena, r.name, {});
            if (c.schema) |sc| try out.put(arena, sc.name, {});
            if (c.fallback) |fb| try out.put(arena, fb.name, {});
        },
        .assume => |b| try collectCited(arena, out, b.steps),
        .fix => |b| try collectCited(arena, out, b.steps),
        .unpack => |b| {
            try out.put(arena, b.from.name, {});
            try collectCited(arena, out, b.steps);
        },
        .case => |b| {
            try out.put(arena, b.disj.name, {});
            for (b.arms) |arm| try collectCited(arena, out, arm.steps);
        },
    };
}

const WrittenAt = struct { file: u32, loc: u32, id: InternPool.SubstitutionId };
/// `cited` is the transferred theorem the citation names, in the substituted model's namespace;
/// null where the citation is admitted without its transfer being demanded.
pub const WrittenSubstitution = struct { id: InternPool.SubstitutionId, cited: ?FactKV.Key, file: u32, loc: u32, tactic: []const u8, source: []const u8 };
const SubstitutionUse = struct { id: InternPool.SubstitutionId, fact: FactKV.Key };
const SubstitutionCite = struct { from: FactKV.Key, to: FactKV.Key };

/// Note one entry of a citation's `word(A <- B)` substitutions. Idempotent: a step is re-read on every resume.
pub fn writeSubstitution(self: *Context, s: WrittenSubstitution) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    const slot = try self.substitutions_written.getOrPut(self.arena, .{ .file = s.file, .loc = s.loc, .id = s.id });
    if (!slot.found_existing or slot.value_ptr.cited == null) slot.value_ptr.* = s;
}

/// Note that a step of `fact`'s proof took its laws from entry `id`.
pub fn useSubstitution(self: *Context, id: InternPool.SubstitutionId, fact: FactKV.Key) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.substitutions_used.put(self.arena, .{ .id = id, .fact = fact }, {});
}

/// Note that `from`'s proof, a transfer under substitutions, cites `to`.
pub fn citeUnderSubstitution(self: *Context, from: FactKV.Key, to: FactKV.Key) std.mem.Allocator.Error!void {
    self.side_lock.lock();
    defer self.side_lock.unlock();
    try self.substitution_cites.put(self.arena, .{ .from = from, .to = to }, {});
}

/// A substitution no step used says something false about the theorem it is written on. Asked once
/// the run is quiescent, and only of a run whose proofs all finished and whose transfers were walked:
/// a failed proof may have stopped short of the step, and a step `--fast` admits hides what its proof
/// cites, so a run that trusts any word leaves the question to strict.
fn reportUnusedSubstitutions(self: *Context) !void {
    if (self.verify.trusted.count() != 0) return;
    if (self.sink.list.items.len != 0) return;
    var reach: std.AutoArrayHashMapUnmanaged(FactKV.Key, void) = .empty;
    for (self.substitutions_written.values()) |s| {
        if (try self.substitutionReached(&reach, s)) continue;
        try self.sink.add(s.file, s.loc, "no `{s}` step of this transfer is about the sort of '{s}'; drop the substitution", .{ s.tactic, s.source });
    }
}

/// Whether a step of `s.cited`'s proof, or of a fact that proof reaches through the facts
/// substituted transfers cite, used entry `s.id`.
fn substitutionReached(self: *Context, reach: *std.AutoArrayHashMapUnmanaged(FactKV.Key, void), s: WrittenSubstitution) !bool {
    reach.clearRetainingCapacity();
    try reach.put(self.arena, s.cited orelse return false, {});
    var i: usize = 0;
    while (i < reach.count()) : (i += 1) {
        const at = reach.keys()[i];
        if (self.substitutions_used.contains(.{ .id = s.id, .fact = at })) return true;
        for (self.substitution_cites.keys()) |e| if (std.meta.eql(e.from, at)) try reach.put(self.arena, e.to, {});
    }
    return false;
}

/// THE UNCITED-LEMMA CHECK, as a demand-graph query: every lemma still `pending` after the
/// engine goes quiescent was never cited, because a citation is exactly what flips it to
/// `in_flight`. Author hygiene, so `--draft` relaxes it — the same gate the `intheory` rule and
/// `Expand.lintAliasShaped` use.
///
/// WHY NOT A SOURCE SCAN. The predecessor walked the AST asking "does some step name this
/// token?", which is satisfied by a citation from a theorem that FAILED or was never proved —
/// a false pass. Reading the demand table instead means the report follows what actually
/// happened.
fn reportUncitedLemmas(self: *Context) !void {
    if (self.verify.draft) return;
    // NOT UNDER `--fast`. A trusted `using` word is ADMITTED from its cited statement instead
    // of racking a ProveTask, so the citation never flips its target `pending` -> `in_flight`
    // and a lemma reached only that way reads as never-demanded. This check is a query over the
    // demand graph, and `--fast` is the mode that does not build one — so it has nothing valid
    // to read, rather than a weaker thing to read.
    if (!self.verify.trusted.eql(Verify.Word.Set.initEmpty())) return;
    // NOT UNDER `--fast`. A trusted `using` word is ADMITTED from its statement instead of
    // racking a ProveTask, so the citation never flips its target `pending` -> `in_flight` and
    // every lemma reached only that way would report as uncited. Measured: 763 false reports
    // across `std/` against zero in strict mode — a straight violation of the invariant that
    // the two modes agree BOTH ways. The check is author hygiene over the
    // demand graph, and `--fast` is precisely the mode that does not build one.
    if (!self.verify.trusted.eql(Verify.Word.Set.initEmpty())) return;
    const pending = try self.facts.stillPending(self.io, self.arena);
    // SUBTRACT WHAT A LAZY CONSTRUCT WOULD HAVE DEMANDED. Two declarations are deliberately
    // not elaborated unless used — a theorem-SCHEMA (instantiated on demand, #93) and a
    // `model` (validated only when cited) — so a lemma reachable only through one of them is
    // never demanded, yet is legitimately reachable by a future caller. Reporting it would
    // force a `theorem` promotion that pads the export manifest, which is the thing the
    // lemma keyword exists to avoid.
    //
    // THE SUBTRACTION IS TRANSITIVE, and has to be. A schema's own steps are only the FIRST
    // level: a lemma the schema cites may itself cite another, and that one is just as
    // undemanded and just as legitimately reachable. Measured on
    // `std/permutation/alternating-identities.b4m`: a one-level subtraction reported 52 live
    // lemmas as uncited, every one of them a second- or third-level cite under the schema
    // `aTwistOfAFamilyMemberIsInTheSubgroup` — the chain is schema ->
    // `aThreeCycleIsTheSquareOfItsTwist` -> `theSquareAgreesEverywhere`, and only the middle
    // link was excused.
    //
    // NOT KNOWN TO BE SUFFICIENT. This closes over the citations a lemma's SOURCE names, which
    // is what the AST can see. It does not cover a name an accelerant's GENERATED proof reaches
    // for — `polynomial`/`arithmetic`/`assoc` resolve well-known names in the citing file's
    // scope, spelled by no source token — so a lemma whose only consumer is a generated
    // certificate under a lazy construct may still report. Closing that properly may need
    // DUMMY SCHEMATIC EXECUTIONS: instantiate each schema at placeholder arguments purely to
    // see what its proof demands. Left undone deliberately; the source closure is what is
    // measured to fix the observed false reports.
    //
    // This runs HERE, after `runWorkers` has gone quiescent over EVERY root, so a directory
    // check subtracts across all its files rather than per file.
    var excused: std.AutoHashMapUnmanaged(InternPool.StrId, void) = .empty;
    // the frontier: names newly excused this round, whose own bodies still need walking
    var frontier: std.ArrayList(InternPool.StrId) = .empty;
    for (self.root_files.items) |rf| {
        for (self.parsed.get(@intFromEnum(rf)).decls) |decl| switch (decl) {
            // a schema's body: the names its steps cite
            .theorem => |t| switch (t) {
                .local => |l| if (l.fact.params != null) try collectCited(self.arena, &excused, l.steps),
                .alias => {},
            },
            // a model's `<-` discharges, the LOCAL fact on the right of each arrow, and its
            // `-|` closure facts and `(…)` membership facts: every fact the model demands
            // when it is validated, which happens only when something cites the model
            .model => |m| {
                for (m.obligations) |o| try excused.put(self.arena, o.target.name, {});
                for (m.identifiers) |im| switch (im) {
                    .basic => {},
                    .refined_sort => |r| for (r.dischargers) |d| try excused.put(self.arena, d.name, {}),
                    .closed_operation => |c| for (c.closure_facts) |f| try excused.put(self.arena, f.name, {}),
                };
            },
            else => {},
        };
    }
    // seed the frontier with everything the first level found, then close over it
    {
        var it = excused.keyIterator();
        while (it.next()) |k| try frontier.append(self.arena, k.*);
    }
    while (frontier.pop()) |name| {
        for (self.root_files.items) |rf| {
            const decl = self.declOf(rf, name) orelse continue;
            switch (decl.*) {
                .theorem => |t| switch (t) {
                    .local => |l| {
                        var found: std.AutoHashMapUnmanaged(InternPool.StrId, void) = .empty;
                        try collectCited(self.arena, &found, l.steps);
                        var it = found.keyIterator();
                        while (it.next()) |k| {
                            const gop = try excused.getOrPut(self.arena, k.*);
                            if (!gop.found_existing) try frontier.append(self.arena, k.*);
                        }
                    },
                    .alias => {},
                },
                else => {},
            }
        }
    }
    for (pending) |key| {
        if (excused.contains(key.name)) continue;
        const home = self.interner.keyOf(key.namespace).namespace.file;
        const fid = self.fileOf(home) orelse continue;
        const decl = self.declOf(fid, key.name) orelse continue;
        const nt = ast.declName(decl);
        try self.sink.add(@intFromEnum(fid), nt.start, "lemma '{s}' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)", .{self.interner.stringBytes(key.name)});
    }
}

/// `--list-proved`: one line per PROVEN fact, `file:line:kind:name`, sorted — the whole of what
/// a run established, rendered so two runs DIFF cleanly.
///
/// NOT `--trace-facts`, which reports one line per CITATION: a fact cited forty times appears
/// forty times there, and the lines carry task indices that shift between runs. This is a SET.
///
/// THREE THINGS ARE EXCLUDED, each because including it makes the list move on its own:
///
///  - SYNTHETIC instances (`specialize{hash}{mint}`, `Schema{hash}`) — an accelerant's own
///    artifacts, named by a hash over arguments plus a mint counter. Measured across three runs
///    of one file: both the counter and the hash varied.
///  - MODEL TRANSFERS (any non-universe namespace) — which composition chains get minted is
///    demand-order dependent. Measured: two `check std --library` sweeps differed by two lines,
///    and `field/order.addLeftSwap` landed in 59-105 model namespaces across runs.
///  - fact kinds with no declaration to point at.
///
/// What remains is what each file DECLARES and the run PROVED. Measured over two sweeps: the
/// 4795 universe facts were IDENTICAL while the 2453 transfers were not.
pub fn provedList(self: *Context) ![]const u8 {
    const Line = struct {
        path: []const u8,
        line: usize,
        kind: []const u8,
        name: []const u8,

        fn lessThan(_: void, a: @This(), b: @This()) bool {
            const c = std.mem.order(u8, a.path, b.path);
            if (c != .eq) return c == .lt;
            if (a.line != b.line) return a.line < b.line;
            return std.mem.order(u8, a.name, b.name) == .lt;
        }
    };
    var lines: std.ArrayList(Line) = .empty;
    const proven = try self.facts.allProven(self.io, self.arena);
    for (proven) |p| {
        // a synthetic instance carries a brace in its name; see the header.
        if (std.mem.indexOfScalar(u8, self.interner.stringBytes(p.key.name), '{') != null) continue;
        const nskey = self.interner.keyOf(p.key.namespace);
        if (nskey != .namespace) continue;
        const m = nskey.namespace.model;
        if (m != .universe and m != InternPool.Index.none) continue; // a model transfer
        const fid = self.fileOf(nskey.namespace.file) orelse continue;
        const decl = self.declOf(fid, p.key.name) orelse continue;
        const kind: []const u8 = switch (decl.*) {
            // the SURFACE spelling: a lemma and an exercise are both fact-kind `theorem` to the
            // kernel, and collapsing them would lose what a reader asked about.
            .theorem => |t| switch (t) {
                .local => |l| if (l.fact.params != null) "schema" else @tagName(l.fact.visibility),
                .alias => continue,
            },
            .axiom => |a| switch (a) {
                .local => |f| if (f.params != null) "axiom-schema" else "axiom",
                .alias => continue,
            },
            .hole => "hole",
            else => continue,
        };
        const nt = ast.declName(decl);
        const src = self.files.get(@intFromEnum(fid));
        try lines.append(self.arena, .{
            .path = src.path,
            .line = lineOfOffset(src.source, nt.start),
            .kind = kind,
            .name = self.interner.stringBytes(p.key.name),
        });
    }
    std.mem.sort(Line, lines.items, {}, Line.lessThan);
    var out: std.ArrayList(u8) = .empty;
    for (lines.items) |l| try out.print(self.arena, "{s}:{d}:{s}:{s}\n", .{ l.path, l.line, l.kind, l.name });
    return out.items;
}

/// 1-based line of a byte offset, matching diagnostic coordinates.
fn lineOfOffset(source: []const u8, at: u32) usize {
    var line: usize = 1;
    var i: usize = 0;
    while (i < at and i < source.len) : (i += 1) {
        if (source[i] == '\n') line += 1;
    }
    return line;
}

fn reportWedge(self: *Context, eng: *Engine) !void {
    const stuck = try eng.wedged(self.arena);
    if (stuck.len == 0) return;

    // Name each cycle member by the fact it claimed but never published, ordered by
    // declaration site so the report does not depend on task numbering (which is
    // scheduling, not content — see `Verify.chaos_seed`).
    var members: std.ArrayList(WedgeMember) = .empty;
    for (stuck) |w| {
        if (!w.in_cycle) continue; // parked behind a failure: already diagnosed
        const key = self.facts.claimOf(self.io, w.task) orelse continue;
        // A cycle whose fact is nonetheless PROVEN is abandoned duplicate work, not a
        // failure: a second task claimed the same fact, the two waited on each other, and
        // the winner published. (Real in the corpus: a theorem and the synthetic its own
        // `arithmetic` step generates can each demand the other, while the theorem still
        // proves by the ordinary path.) Only an UNPROVEN fact is a genuine wedge.
        if (self.facts.lookup(self.io, key)) |state| if (state == .proven) continue;
        if (try self.wedgeMember(key)) |m| try members.append(self.arena, m);
    }
    if (members.items.len == 0) {
        if (try self.reportAliasCycle(stuck)) return;
        return self.reportSilentWedge(stuck);
    }
    const Member = WedgeMember;
    const lessThan = struct {
        fn f(_: void, x: Member, y: Member) bool {
            if (x.file != y.file) return @intFromEnum(x.file) < @intFromEnum(y.file);
            return x.loc < y.loc;
        }
    }.f;
    std.mem.sort(Member, members.items, {}, lessThan);

    // one error per participant, at its declaration, naming the whole cycle.
    var names: std.ArrayList(u8) = .empty;
    for (members.items, 0..) |m, i| {
        if (i > 0) try names.appendSlice(self.arena, ", ");
        try names.appendSlice(self.arena, m.name);
    }
    for (members.items) |m| {
        try self.sink.add(@intFromEnum(m.file), m.loc, "{s} is part of a citation cycle ({s}) — each proof waits on the next, so none can be proved", .{ m.subject, names.items });
    }
}

/// A cycle of IDENTIFIER fetches: aliases whose chain never reaches a declaration
/// (`pred p = b.p` in one file, `pred p = a.p` in the other). No fact is claimed by a member,
/// so the proofs parked behind the cycle are consequences; the aliases are named instead.
/// Silent when the sink already holds an error, as `reportSilentWedge` is.
/// Returns whether anything was reported.
fn reportAliasCycle(self: *Context, stuck: []const Engine.Wedged) !bool {
    // A cycle inside ONE file is diagnosed by the parser; this names the cross-file ones.
    if (self.sink.list.items.len != 0) return false;
    var members: std.ArrayList(WedgeMember) = .empty;
    for (stuck) |w| {
        if (!w.in_cycle) continue;
        const key = self.idents.claimOf(self.io, w.task) orelse continue;
        const home = self.interner.keyOf(key.namespace).namespace.file;
        const fid = self.fileOf(home) orelse continue;
        const decl = self.declOf(fid, key.name) orelse continue;
        const bytes = self.interner.stringBytes(key.name);
        try members.append(self.arena, .{
            .file = fid,
            .loc = ast.declName(decl).start,
            .name = try std.fmt.allocPrint(self.arena, "{s} in {s}", .{ bytes, self.files.get(@intFromEnum(fid)).path }),
            .subject = try std.fmt.allocPrint(self.arena, "'{s}'", .{bytes}),
        });
    }
    if (members.items.len == 0) return false;
    const lessThan = struct {
        fn f(_: void, x: WedgeMember, y: WedgeMember) bool {
            if (x.file != y.file) return @intFromEnum(x.file) < @intFromEnum(y.file);
            return x.loc < y.loc;
        }
    }.f;
    std.mem.sort(WedgeMember, members.items, {}, lessThan);
    var names: std.ArrayList(u8) = .empty;
    for (members.items, 0..) |m, i| {
        if (i > 0) try names.appendSlice(self.arena, ", ");
        try names.appendSlice(self.arena, m.name);
    }
    for (members.items) |m| {
        try self.sink.add(@intFromEnum(m.file), m.loc, "{s} is part of an alias cycle ({s}) — each alias waits on the next, so none reaches a declaration", .{ m.subject, names.items });
    }
    return true;
}

/// `name` is how the cycle list names it, `subject` how its own diagnostic does.
const WedgeMember = struct { file: FileId, loc: u32, name: []const u8, subject: []const u8 };

/// Where a stalled fact was declared, for its diagnostic. A schema INSTANCE (`ping{18a0…}`) has no
/// declaration of its own, so it is placed at its schema's and named as an instance of it.
fn wedgeMember(self: *Context, key: FactKV.Key) !?WedgeMember {
    const home = self.interner.keyOf(key.namespace).namespace.file;
    const fid = self.fileOf(home) orelse return null;
    const bytes = self.interner.stringBytes(key.name);
    if (self.declOf(fid, key.name)) |decl| return .{ .file = fid, .loc = ast.declName(decl).start, .name = bytes, .subject = try std.fmt.allocPrint(self.arena, "'{s}'", .{bytes}) };
    const brace = std.mem.indexOfScalar(u8, bytes, '{') orelse return null;
    const schema = try self.interner.internString(bytes[0..brace]);
    const decl = self.declOf(fid, schema) orelse return null;
    const schema_bytes = bytes[0..brace];
    return .{ .file = fid, .loc = ast.declName(decl).start, .name = try std.fmt.allocPrint(self.arena, "{s} (an instance)", .{schema_bytes}), .subject = try std.fmt.allocPrint(self.arena, "an instance of '{s}'", .{schema_bytes}) };
}

/// THE BACKSTOP. Tasks left parked behind something that published nothing, with no error in the
/// sink to say why: whatever stalled them failed silently, and a run that ends this way must not
/// read as a pass. So each unproven one is reported as never proved. A stall behind a diagnosed
/// failure is left alone, as `reportWedge` leaves it: the failure's own error already fails the run.
fn reportSilentWedge(self: *Context, stuck: []const Engine.Wedged) !void {
    if (self.sink.list.items.len != 0) return;
    var reported = false;
    for (stuck) |w| {
        const key = self.facts.claimOf(self.io, w.task) orelse continue;
        if (self.facts.lookup(self.io, key)) |state| if (state == .proven) continue;
        const m = (try self.wedgeMember(key)) orelse continue;
        try self.sink.add(@intFromEnum(m.file), m.loc, "{s} was never proved: its proof waited on another that never finished, and nothing reported why", .{m.subject});
        reported = true;
    }
    if (!reported) try self.sink.add(@intFromEnum(self.root_files.items[0]), 0, "the check stalled: a proof waited on another that never finished, and nothing reported why", .{});
}
