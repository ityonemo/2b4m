//! The parse task: payload + behavior. `src/Engine/` is where all engine task payloads
//! live (ParseTask now; ProveTask and friends alongside it later).
//!
//! This FILE IS the payload struct (capitalized-file = top-level-struct convention):
//! `const ParseTask = @import("Engine/ParseTask.zig")` yields the type directly. It is
//! self-contained: `new()` packages a payload into a rack-ready `Engine.Task` (bundling
//! the run-fn), and `run` IS that run-fn — the parse-task body.
//!
//! A FileId is assigned at DISCOVERY time (so a child's id exists before its parse runs —
//! cyclic-import safe); the SOURCE is read HERE, by the file's own ParseTask — nobody hands
//! it in (a `.md` is a literate document: its ```2b4m blocks are extracted here too).
//!
//! THE READ IS OFF-WORKER when the run has a loader (`Engine/Loader.zig`, the default): the
//! first entry hands the file to the I/O pool and SUSPENDS ON ITSELF — the blocker is an
//! operation, not a task; `Engine.external` keeps the run alive and the pool thread's
//! `externalEnd` is the wake. The resumed entry finds the bytes published on the payload
//! (`state == .landed`) and parses. Without a loader (test rigs, `--sync-io`), or when the
//! pool refuses the submission, the read happens inline and the task never suspends — the
//! post-read half is one function either way, so the two paths cannot drift.
//!
//! LAZY PARSING (Step 11): a ParseTask parses ONE file. It discovers + resolves that
//! file's imports (populating `import_maps` so a qualified `ns.name` can find the child's
//! FileId) but does NOT rack the children's ParseTasks — a child is parsed only when a
//! Fetch/Prove task first cites into it (via `Context.demandParse`, which racks the
//! ParseTask and suspends on it). At completion this task marks its file `parsed`
//! (waking anyone suspended on it). The ROOT ParseTask additionally scans its theorems
//! and racks the ProveTasks that seed demand.

const std = @import("std");
const parser = @import("../parser.zig");
const ast = @import("../ast.zig");
const Engine = @import("../Engine.zig");
const Context = @import("../Context.zig");
const literate = @import("../literate.zig");
const InternPool = @import("../InternPool.zig");

const ParseTask = @This();

/// The file to parse. Its path is on the Context (`files[file_id].path`); the task reads it.
file_id: Context.FileId,
/// Does this parse SEED PROOFS? True when something asked for this file to be CHECKED (the
/// entry point racked it) — the task scans the parsed decls and racks a ProveTask per local
/// theorem + axiom statement. False when the file is merely being read because something cited
/// into it (`demandParse`): its theorems are proved only where they are cited. The entry point
/// also sets it false when it racks a specific ProveTask itself (`check <file> <theorem>`),
/// since it has already said what to prove.
seed_proofs: bool = false,

/// The load's lifecycle — the IDEMPOTENCE GUARD for a re-entered run (like `ProveTask.st`).
/// `unsent`: nothing read yet. `in_flight`: handed to the loader (a resumed run must NOT
/// submit again — the `completions` requeue rule can re-run a task before its read lands).
/// `landed`: `load_bytes`/`load_err` are valid. The loader thread writes those two fields
/// and THEN stores `.landed` with release; the worker acquires the state before reading them.
state: std.atomic.Value(LoadState) = .init(.unsent),
/// Valid once `state == .landed` (see `state`). The read's outcome: the source bytes
/// (a `.md` already extracted), or the error the read hit.
load_bytes: []const u8 = &.{},
load_err: ?anyerror = null,

pub const LoadState = enum(u8) { unsent, in_flight, landed };
pub const LoadResult = union(enum) { bytes: []const u8, failed: anyerror };

/// READ a file — the one place source enters the engine. Callable from ANY thread: the
/// durable output (the bytes read to render time) lands on `ctx.arena`, whose bump is
/// thread-safe; a literate `.md`'s raw bytes are transient — read into a scratch arena,
/// extracted onto `ctx.arena`, the scratch reclaimed here. Failures are DATA (the caller
/// diagnoses on its worker, where `sink`/`origins` belong).
pub fn readSource(ctx: *Context, path: []const u8) LoadResult {
    if (std.mem.endsWith(u8, path, ".md")) {
        var scratch: std.heap.ArenaAllocator = .init(ctx.gpa);
        defer scratch.deinit();
        const raw = ctx.read_fn(ctx.read_ctx, scratch.allocator(), path) catch |e| return .{ .failed = e };
        // ```2b4m blocks with every other line blanked, so offsets index the document as written
        const source = literate.extract(ctx.arena, raw) catch |e| return .{ .failed = e };
        return .{ .bytes = source };
    }
    const bytes = ctx.read_fn(ctx.read_ctx, ctx.arena, path) catch |e| return .{ .failed = e };
    return .{ .bytes = bytes };
}

/// `--io-delay`: the simulated slow read, for the paths that read synchronously (inline here,
/// or on a pool thread). Sleeps through `io` — the caller's, so a pool thread uses its own.
pub fn ioDelay(ctx: *const Context, io: std.Io) void {
    if (ctx.verify.io_delay_ns == 0) return;
    std.Io.sleep(io, .fromNanoseconds(@intCast(ctx.verify.io_delay_ns)), .awake) catch {};
}

/// Publish a read's outcome on the task (any thread). The fields go first, the state last
/// with release — the resumed run's acquire of `.landed` is what makes them visible.
pub fn land(task: *ParseTask, result: LoadResult) void {
    switch (result) {
        .bytes => |b| task.load_bytes = b,
        .failed => |e| task.load_err = e,
    }
    task.state.store(.landed, .release);
}

/// Package a payload into a rack-ready `Engine.Task`. Arena-allocates the payload (so it
/// outlives the queue slot behind the engine's type-erased `*anyopaque`) and bundles the
/// typed `runErased`. Call sites just `try h.rack(ParseTask.new(arena, .{…}))`.
pub fn new(arena: std.mem.Allocator, payload: ParseTask) std.mem.Allocator.Error!Engine.Task {
    const p = try arena.create(ParseTask);
    p.* = payload;
    return .{ .payload = p, .run = &runErased };
}

/// The engine calls this with the type-erased payload; cast back and dispatch to `run`.
fn runErased(self: *Context, payload: *anyopaque, h: *Engine.Handle) std.mem.Allocator.Error!void {
    const task: *ParseTask = @ptrCast(@alignCast(payload));
    return run(self, task, h);
}

/// The parse-task body: parse ONE file, resolve its imports (DISCOVER each child + record
/// the raw-path -> child-FileId map, so citations can find it — but do NOT rack the
/// child's ParseTask; that happens on demand when something cites into it). Mark the file
/// `parsed` at the end (the completion wakes anyone suspended in `demandParse`). If this
/// is the root file, scan its theorems and rack the seed ProveTasks.
/// Does `decl`'s proof name `want` anywhere a citation can appear? Walks the step tree —
/// a claim's rule refs, its `instantiation` schema slot, its `fallback(thm)`, and the step
/// a `case`/`unpack` block reads — plus every nested block. Syntactic by design: this
/// answers "is this name mentioned", not "is it load-bearing".
fn declCites(decl: ast.Decl, want: InternPool.StrId) bool {
    const steps = switch (decl) {
        .theorem => |t| switch (t) {
            .local => |l| l.steps,
            .alias => |a| return a.target.name == want,
        },
        .fact => |a| return a.target.name == want,
        .axiom => |x| switch (x) {
            .alias => |a| return a.target.name == want,
            .local => return false,
        },
        else => return false,
    };
    return stepsCite(steps, want);
}

/// `declCites`'s recursion over a step list. Depth is the proof's block nesting, which the
/// parser already bounded, so native recursion is safe here.
fn stepsCite(steps: []const ast.Step, want: InternPool.StrId) bool {
    for (steps) |step| switch (step.body) {
        .claim => |c| {
            for (c.refs) |r| if (r.name == want) return true;
            if (c.schema) |sc| if (sc.name == want) return true;
            if (c.fallback) |fb| if (fb.name == want) return true;
        },
        .assume => |b| if (stepsCite(b.steps, want)) return true,
        .fix => |b| if (stepsCite(b.steps, want)) return true,
        .unpack => |b| {
            if (b.from.name == want) return true;
            if (stepsCite(b.steps, want)) return true;
        },
        .case => |b| {
            if (b.disj.name == want) return true;
            for (b.arms) |arm| if (stepsCite(arm.steps, want)) return true;
        },
    };
    return false;
}

pub fn run(self: *Context, task: *ParseTask, h: *Engine.Handle) std.mem.Allocator.Error!void {
    const idx = @intFromEnum(task.file_id);
    const path = self.files.get(idx).path;
    // READ the file — off-worker when there is a loader (see the header), else inline.
    switch (task.state.load(.acquire)) {
        .unsent => {
            if (self.loader) |l| {
                task.state.store(.in_flight, .monotonic); // before the hand-off: a re-run must see it
                if (l.submit(self, h.engine, task, h.self_index)) |_| {
                    if (self.verify.trace_facts) {
                        const line = std.fmt.allocPrint(self.arena, "[load] task#{d} = {s}\n", .{ @intFromEnum(h.self_index), path }) catch "";
                        self.traceLine(line);
                    }
                    h.suspendOn(h.self_index); // the blocker is an OPERATION, not a task (`external` keeps the run alive)
                    return;
                } else |_| {
                    // the pool refused (ceiling reached / no thread): read inline, this run
                    task.state.store(.unsent, .monotonic);
                }
            }
            ioDelay(self, self.io);
            task.land(readSource(self, path));
        },
        // Re-run before the read landed (the `completions` requeue rule): wait again. Each
        // re-run needs a FRESH completion, and completions are finite, so this cannot spin.
        .in_flight => {
            h.suspendOn(h.self_index);
            return;
        },
        .landed => {},
    }
    if (self.verify.trace_facts) {
        const line = std.fmt.allocPrint(self.arena, "[parse] task#{d} = {s}\n", .{ @intFromEnum(h.self_index), path }) catch "";
        self.traceLine(line);
    }
    // A file that cannot be read is diagnosed where it was NAMED — the parent's import token
    // — or at the top of the file itself for a root; it then counts as parsed-and-empty so
    // whatever cited into it proceeds to its own "reference not found". (An allocation
    // failure is the run's, not the file's — re-raised as this task's error.)
    if (task.load_err) |e| {
        if (e == error.OutOfMemory) return error.OutOfMemory;
        if (self.origins.get(idx)) |o| {
            // diagnosed at the IMPORT token, so it belongs to the importing file
            try self.sink.add(@intFromEnum(o.file), o.loc, "cannot open '{s}': file not found", .{path});
        } else {
            try self.sink.add(idx, 0, "cannot open '{s}': file not found", .{path});
        }
        self.markParsed(task.file_id); // under files_lock: publishes the registrations above
        return;
    }
    const source = task.load_bytes;
    self.files.at(idx).source = source; // in place: `at` is a stable pointer
    var p: parser.Parser = .initInterningInFile(self.arena, source, self.sink, self.interner, idx);
    // The library HEADER STRUCTURE rule is `--library`-only and `.b4m`-only: a published
    // library's files declare their whole assumption surface up front, while a literate `.md`
    // is a document whose prose drives its declaration order.
    p.library_structure = self.verify.library and !std.mem.endsWith(u8, path, ".md");
    const parsed = try p.parseFile();
    self.parsed.set(idx, parsed);
    self.addDeclarations(parsed.decls.len);
    // register each decl by name for O(1) by-name resolution (the demand tasks look up
    // decls by name, not position). The parsed slice is arena-stable, so the pointers hold.
    // This is the AUTHORITATIVE first pass: a name already registered here is a genuine
    // intra-file duplicate declaration — diagnosed at the later decl's name token (the
    // demand engine would otherwise silently keep the first and never notice, since a file
    // is only elaborated on demand). `forward` (intheory) decls register nothing and never
    // collide (registerDecl returns true for them).
    for (self.parsed.get(idx).decls) |*decl| {
        const fresh = try self.registerDecl(task.file_id, decl);
        if (!fresh) {
            const nt = ast.declName(decl);
            try self.sink.add(idx, nt.start, "duplicate declaration of '{s}'", .{self.interner.stringBytes(nt.name)});
        }
    }

    // FORWARD (`intheory name`) is a manifest PROMISE that `name` is defined later in this file
    // as a THEOREM. It lands NOWHERE durable (not the registry, not the pool); ParseTask just
    // checks the promise holds (the real theorem registered above) and drops it. A missing name
    // or a name defined as something OTHER than a theorem (an axiom, etc.) is diagnosed.
    for (self.parsed.get(idx).decls) |decl| {
        if (decl != .forward) continue;
        const promised = decl.forward.name;
        const target = self.declOf(task.file_id, promised.name) orelse {
            try self.sink.add(idx, promised.start, "forwarded theorem '{s}' is never defined", .{self.interner.stringBytes(promised.name)});
            continue;
        };
        if (target.* != .theorem) {
            const kind: []const u8 = switch (target.*) {
                .axiom => "an axiom",
                .hole => "a hole",
                else => "a non-theorem",
            };
            try self.sink.add(idx, promised.start, "'{s}' is forwarded as a theorem but defined as {s}", .{ self.interner.stringBytes(promised.name), kind });
        }
    }

    // …AND THE CONVERSE: every `theorem` must have its manifest entry. The two directions
    // together make the `intheory` block a VERIFIED TABLE OF CONTENTS — a reader learns what
    // a file proves from its header, and the header cannot drift from the body. A `lemma` is
    // exempt by construction: it is the file's own working step, not part of what it
    // publishes, so it has nothing to announce.
    //
    // Author hygiene, not soundness — so `--draft` relaxes it, which is what keeps a
    // work-in-progress file writable.
    if (!self.verify.draft) {
        for (self.parsed.get(idx).decls) |decl| {
            if (decl != .theorem or decl.theorem != .local) continue;
            if (!decl.theorem.local.fact.exported) continue; // a lemma announces nothing
            const name = decl.theorem.local.fact.name;
            // A SYNTHESIZED consistency obligation (`definition-<sym>-{i,j}`, staged for a `_`
            // entry) announces nothing either: the manifest is a table of contents for what the
            // author PUBLISHES, and this name is unwritable from source — nobody can add the
            // entry, and nobody can cite it. Same exemption the mangled definition clauses get.
            const spelled = self.interner.stringBytes(name.name);
            if (InternPool.consistencyPairParts(spelled) != null) continue;
            // A DETERMINACY obligation is the same case: `definition-<sym>-existence` and
            // `-uniqueness` are staged, unwritable from source, and cited by nobody.
            if (InternPool.determinacyObligationParts(spelled) != null) continue;
            const declared = for (self.parsed.get(idx).decls) |d| {
                if (d == .forward and d.forward.name.name == name.name) break true;
            } else false;
            if (!declared) {
                try self.sink.add(idx, name.start, "theorem '{s}' is not in this file's `intheory` manifest — add `intheory {s}` above, or make it a `lemma` if the file should not export it", .{
                    self.interner.stringBytes(name.name),
                    self.interner.stringBytes(name.name),
                });
            }
        }
    }

    // A LEMMA NOTHING CITES IS DEAD WEIGHT. It cannot be cited from another file — that is
    // what `lemma` means — so an uncited one is reachable by nobody: the proof carries no
    // load, and without this nothing would report it. The author either wires it up, promotes
    // it to a `theorem` (announcing it in the manifest), or deletes it.
    //
    // USE is syntactic, like the unused-theory and unused-alias checks: some step in some
    // proof of this file names it. That is deliberately coarse — a mention in a comment or in
    // prose does not count, and it cannot miss a real citation, which is the property that
    // matters for a hygiene rule.
    //
    // Author hygiene, so `--draft` relaxes it (same gate as the `intheory` rule above and
    // `Expand.lintAliasShaped`).
    if (!self.verify.draft) {
        for (self.parsed.get(idx).decls) |decl| {
            if (decl != .theorem or decl != .theorem) continue;
            if (decl.theorem != .local) continue;
            if (decl.theorem.local.fact.exported) continue; // a theorem's audience is elsewhere
            const name = decl.theorem.local.fact.name;
            var cited = false;
            for (self.parsed.get(idx).decls) |other| {
                if (other == .theorem and other.theorem == .local and
                    other.theorem.local.fact.name.start == name.start) continue; // itself
                if (declCites(other, name.name)) {
                    cited = true;
                    break;
                }
            }
            if (!cited) {
                try self.sink.add(idx, name.start, "lemma '{s}' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)", .{self.interner.stringBytes(name.name)});
            }
        }
    }

    // resolved import-path strings are TRANSIENT — used only to look the child file up / discover
    // it, then dropped (the common re-reference / std-hit case retains nothing). Resolve them into
    // a GPA-backed scratch arena (reclaimed at the end of the loop) instead of leaking every path
    // into the never-reset main arena. TRAP: `discover` RETAINS the path (stores it in
    // `files[].path`, read later by diagnostics), so on the discover branch we DUPE it onto the
    // main arena; the scratch string stays purely transient otherwise.
    var path_scratch: std.heap.ArenaAllocator = .init(self.gpa);
    defer path_scratch.deinit();
    const scratch = path_scratch.allocator();
    for (parsed.decls) |decl| {
        if (decl != .import) continue;
        const d = decl.import;
        // the parser stamped the quote-stripped path string; path RESOLUTION (fs joins)
        // works on its bytes — that's I/O, not name comparison.
        const raw = self.interner.stringBytes(d.path.name);
        const resolved = if (std.mem.startsWith(u8, raw, "std/"))
            try std.fs.path.resolve(scratch, &.{ self.std_root, raw["std/".len..] })
        else
            try std.fs.path.resolve(scratch, &.{ std.fs.path.dirname(path) orelse ".", raw });

        const child: Context.FileId = if (try self.lookupFile(resolved)) |existing|
            existing // already discovered (incl. a cyclic re-reference) — reuse id
        else
            // DISCOVER the child (reserve its FileId + table slots) so the import resolves —
            // nothing is READ: a citation into it racks its ParseTask, which reads it (and
            // reports a missing file at THIS import token). Import resolution only needs the
            // child's identity. discover RETAINS the path → dupe it durably (the scratch copy
            // is freed below).
            try self.discover(try self.arena.dupe(u8, resolved), .{ .file = task.file_id, .loc = d.path.start });
        try self.import_maps.at(idx).put(self.arena, d.path.name, child); // mutated in place
    }

    // this file's AST is now populated — mark it parsed so `demandParse` waiters wake.
    self.markParsed(task.file_id); // under files_lock: publishes the registrations above

    // the ROOT file's theorems are the roots of demand: scan + rack a ProveTask each.
    // (Only the root — imported files' theorems are demanded by citations, not proved
    // just for being imported.)
    if (task.seed_proofs) {
        const file_index = try self.fileIndex(path);
        for (parsed.decls) |decl| {
            switch (decl) {
                // a LOCAL theorem is a root of demand — rack its ProveTask; BUT a
                // theorem-SCHEMA (params != null) is a template, NOT proved as a root (it is
                // instantiated on demand). A schema is NOT checked at its decl: soundness comes
                // from the PER-INSTANCE proof at each `[using instantiation …]` (which the kernel
                // always runs). A schema need not be a true universal — a narrow one is bad form,
                // not wrong, and a bad instantiation fails at its use site (#93). An alias theorem
                // proves nothing new.
                //
                // A `lemma` (a local theorem that is NOT exported) is DEMAND-DRIVEN: it is not
                // racked here, so it is proved only where a cited proof pulls on it. The
                // never-demanded case is reported at the END of the run by the uncited sweep,
                // which is what makes that check a demand-graph query rather than a text scan.
                // Naming a lemma explicitly still proves it — the entry point racks a ProveTask
                // for a named root directly (`Context.rackRoots`), independent of this seeding.
                .theorem => |t| switch (t) {
                    .local => |l| {
                        if (l.fact.params == null and l.fact.exported) {
                            try h.rack(try Engine.ProveTask.new(self.arena, .{ .file = file_index, .name = l.fact.name.name }));
                        }
                    },
                    .alias => {},
                },
                // a root-file AXIOM is not "proved", but its ProveTask still ELABORATES its
                // stated formula — which discharges any guarded/refined-application obligation
                // in the statement (an axiom asserting `div(ZERO, ZERO) = …` owes `ZERO != ZERO`,
                // else it smuggles a partial function outside its domain). A ground axiom's task
                // is a leaf publish; a schema-axiom (params) stays an on-demand template.
                .axiom => |a| switch (a) {
                    .local => |f| {
                        if (f.params == null) {
                            try h.rack(try Engine.ProveTask.new(self.arena, .{ .file = file_index, .name = f.name.name }));
                        }
                    },
                    .alias => {},
                },
                // a `model` decl is NOT built eagerly — a model is validated only when it is
                // actually CITED (`[by model(M) …]` racks its ModelTask). An unused model,
                // even a malformed one, is inert: nothing depends on it, so nothing is wrong.
                else => {},
            }
        }
    }
}
