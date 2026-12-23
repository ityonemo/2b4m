//! Verify — which verification the check run TRUSTS without kernel-checking. Lives standalone
//! (it used to be `elaborate.Verify`; the eager Elaborator is gone). Wired from CLI flags in
//! main.zig and threaded through Context to the demand prover.
//!
//! TRUST MODEL (`--fast`): a `using` step (accelerant / model / import) may be TRUSTED — its
//! proof is NOT generated or kernel-checked; instead the word ADMITS the step (an accelerant runs
//! its own cheap acceptance; model/import α-match the cited — already-proven-elsewhere — statement
//! against the claim), the step is disclosed as accelerated, and NOTHING is cached (a later strict
//! demand redoes the full check). `by` primitives are ALWAYS kernel-checked, in every mode.
//!
//! NOT trustable: `instantiation`. `admit` is shape-only, but the whole content of a schema
//! instantiation is the body's PROOF AT THE ARGS — shape-only admit would skip the per-instance
//! proof, which is the only soundness gate (a schema need not be a universal — see #93). So
//! `[using instantiation …]` is ALWAYS strict-proved; it has no `Word` and cannot be trusted.
//!
//! `Verify.trusted` is a per-word set over the trustable `using` words; a word is trusted iff it
//! is in the set. The CLI builds it: `--fast` (all), `--fast-only W…` (allowlist), `--fast-except
//! W…` (all but). Group words (`<tactic>_all`, `engine`) expand at parse time (see `Word.parse`).

const std = @import("std");

/// A trustable `using` rule word. One variant per word (the `_quantified` variants are
/// INDEPENDENT trust units); the parser's group words (`arithmetic_all`, `engine`) expand to
/// these. Kept in sync with `InternPool.RuleStr`'s `using`-side words + the accelerant set.
pub const Word = enum {
    // engine words (`instantiation` is NOT here — it is never trustable; see the module doc)
    model,
    theory,
    // accelerant tactics (base + independent _quantified)
    simplify,
    simplify_quantified,
    assoc,
    assoc_quantified,
    assoc_commut,
    assoc_commut_quantified,
    polynomial,
    polynomial_quantified,
    arithmetic,
    arithmetic_quantified,
    tautology,
    specialize,
    chain,
    extensionality,
    extensionality_quantified,
    /// moves a negation across a quantifier (De Morgan). The CITED PREMISE's shape picks
    /// which of the four moves; the decision checks the goal IS that move's dual, so a
    /// refused goal is refused identically in both modes
    quantifier_negation,
    /// flips a disequation, `x != y` to `y != x`: symmetry of equality is a kernel rule, and
    /// this is derived from it, so it is a word rather than a kernel case. The goal must be
    /// the cited premise flipped, refused identically in both modes
    disequality_symmetry,
    /// proves an equation from cited equations when the difference of its sides is a
    /// combination of theirs with polynomial coefficients; the coefficients are searched for
    /// (ideal membership) and the certificate is two `polynomial` identities and the rewrites
    /// between them, so `--fast` skips only the emission
    linear_combination,
    /// discharges a definition block's clause-pair consistency obligation by instantiating
    /// the sort's shared vacuity schema; the certificate is a kernel `instantiation` step and
    /// is always producible, so trusting this word buys nothing
    definition_consistency,

    pub const Set = std.EnumSet(Word);

    /// Every trustable word (bare `--fast` trusts all of these).
    pub fn all() Set {
        return Set.initFull();
    }

    /// The ENGINE words — the `engine` group word. (`instantiation` is NOT trustable, so the
    /// engine group is just `model` + `import`.)
    pub fn engine() Set {
        var s = Set.initEmpty();
        s.insert(.model);
        s.insert(.theory);
        return s;
    }

    /// Resolve a CLI word (an individual word or a group word) into the set it names, or null if
    /// it is not a valid trust word. Group words: `engine` (the 3 engine words) and
    /// `<tactic>_all` for the six tactics that HAVE a `_quantified` variant
    /// (`arithmetic_all` == {arithmetic, arithmetic_quantified}, etc.).
    pub fn parse(name: []const u8) ?Set {
        if (std.mem.eql(u8, name, "engine")) return engine();
        // `<tactic>_all` groups a base tactic with its `_quantified` variant.
        const groups = .{ "simplify", "assoc", "assoc_commut", "polynomial", "arithmetic", "extensionality" };
        inline for (groups) |g| {
            if (std.mem.eql(u8, name, g ++ "_all")) {
                var s = Set.initEmpty();
                s.insert(@field(Word, g));
                s.insert(@field(Word, g ++ "_quantified"));
                return s;
            }
        }
        // an individual word.
        inline for (@typeInfo(Word).@"enum".fields) |f| {
            if (std.mem.eql(u8, name, f.name)) {
                var s = Set.initEmpty();
                s.insert(@field(Word, f.name));
                return s;
            }
        }
        return null;
    }
};

/// The set of `using` words TRUSTED (accelerated, cert not built). Empty = strict (the default:
/// everything kernel-checked). Populated by the CLI `--fast` parsing.
trusted: Word.Set = Word.Set.initEmpty(),
/// WITHIN-ROOTS mode: prove the ROOT files strictly and take every other file's theorems at
/// their statements, as if they were axioms. A strict check of one file otherwise follows its
/// citations into every file they reach and proves those theorems too, so its verdict depends
/// on the health of the whole import graph. Under this mode the verdict is about the root files
/// alone: every certificate generated inside them is still built and kernel-checked, but a
/// citation that leaves them is admitted at its statement. A theorem transferred through a
/// model is still proved — re-proving it under the model is what the model is for.
///
/// INTERNAL: no CLI flag sets it. `2b4m edit prune` gates with it, because an edit to one file
/// cannot break another file's proofs, so checking them is cost without information.
within_roots: bool = false,
/// `--library` mode: the file set is a published LIBRARY, not a working directory, so the
/// stricter publishing rules apply — no axiom nothing rests on, and the per-file STRUCTURE
/// rule (a `.b4m` file's header declares its whole assumption surface before any proof).
/// Set only for a directory check; `.md` files are exempt from the structure rule, being
/// documents whose prose drives their order.
library: bool = false,
/// `--draft` mode: a WIP proof. The single coarse "work in progress" bit that author-hygiene
/// checks consult to relax — NOT rejecting a proof for a dead step (a fact it introduces but
/// never uses), etc. (Holes are allowed under `--draft` too, gated in main.) NOT a trust bypass.
draft: bool = false,
/// `--trace-facts`: print, for every fact CITATION the prover resolves, what it resolved TO —
/// the namespace (universe, or a `(model, file)` pair), the declaring site, and the statement.
/// A diagnostic for the class of bug where a citation reaches the wrong COPY of a name: two
/// theorems can share a name across theories, and a model transfer publishes a second copy of
/// its source's facts, so "which one did this step actually get?" is not answerable from the
/// source text. Written to stderr as the run proceeds; never affects the verdict.
trace_facts: bool = false,
/// `--list-proved[=PATH]`: after the run, emit one line per PROVEN fact as
/// `file:line:kind:name`. Null = not asked for; empty slice = asked for, to stdout; a path =
/// write there.
///
/// WHAT IT IS FOR: "did my change alter what gets proved?" Two runs diff cleanly, which
/// `--trace-facts` cannot do — it emits task-level scheduling whose task IDs differ between
/// runs. SORTED AND DETERMINISTIC is therefore a guarantee, not an accident of scheduling.
/// Never affects the verdict.
list_proved: ?[]const u8 = null,
/// `query instance <file> <hash>`: the hash to DECODE, as the author pasted it — a bare
/// `2e5cfa07d7a3de11` or the full `induction{2e5cfa07d7a3de11}` spelling. Null = not querying.
///
/// A schema instance is NAMED by hashing its arguments (`Schema.instanceHash`), so a log line
/// identifies an instance only in the sense that two identical instantiations collide. The
/// preimage — `(schema_name, params, args)` — lives on the IN-FLIGHT task and nothing maps
/// `name -> payload`, so after a run the association is gone.
///
/// Rather than re-derive it (enumerate candidate instantiations, recompute the hash for each,
/// and hope to reproduce six per-accelerant recipes plus the model-transfer parameter
/// extension), this re-runs the check and MATCHES ON THE NAME the engine itself minted. The
/// hash is then never recomputed, which is why none of the plan's four hazards apply: the
/// engine already did the hashing, correctly, by construction.
decode_instance: ?[]const u8 = null,
/// `--chaos[=SEED]`: shuffle the engine's scheduling order under a fixed seed, so a run
/// explores a DIFFERENT task interleaving while staying single-threaded and reproducible.
///
/// Output is a function of (tree, roots), never of scheduling — that is the determinism
/// contract the goldens encode. This is how the contract is TESTED: check the corpus under
/// many seeds and diff. Any difference is a determinism bug (something leaked task order
/// into output), caught here without threads to confuse the diagnosis. Null = off.
///
/// REPRODUCIBILITY IS NOT FREE, and the seed alone does not buy it (fixed 2026-10-22): a
/// seed only determines `Engine.pull`'s choice among the tasks that are RUNNABLE, and two
/// other inputs decide which those are. Several workers draw from the one PRNG concurrently,
/// and — the subtler half — ASYNC file reads complete in wall-clock order, so each run wakes
/// a different set of parse tasks at a different time. Measured before the fix on
/// `std/counted.b4m` at `-j1 --chaos=7`: three runs, three different schedules; and even
/// WITHOUT chaos, `-j1` gave 3857/3857/3875 citations while `-j1 --sync-io` gave 3179 every
/// time. So chaos now IMPLIES `-j1` and `--sync-io` (see `effectiveWorkers` /
/// `effectiveSyncIo`) — otherwise `--chaos=<seed>` cannot replay the schedule it found,
/// which is the one thing a seed is for.
///
/// Note what never varied: the VERDICT. Across seeds 1/7/42/999 and repeated runs the
/// result was identical; only how much work the demand engine redid to reach it moved. That
/// is the determinism contract holding while its test harness was broken.
chaos_seed: ?u64 = null,
/// `--audit-task-arenas` (engine debugging; see DEBUG.md): back every ProveTask arena with
/// `std.heap.page_allocator` instead of the GPA. A concluded task's pages are then unmapped,
/// so a stale pointer into its scratch FAULTS at the access instead of reading reused memory.
audit_task_arenas: bool = false,
/// `-j<n>`: how many worker threads prove in parallel; null = `defaultWorkers()`.
///
/// DEFAULT (user ruling 2026-09-20): `max(1, logical_cpus / 2)` — the logical CPU count
/// HALVED. The prover is compute-bound and lock-heavy, and the measured optimum sits at the
/// PHYSICAL core count: on an 8-core/16-thread box `check std` runs 0.68 s at `-j8` and
/// regresses to 0.78 s at `-j16`, consistent with SMT siblings splitting one core's
/// execution units (a spinning sibling steals cycles from the very lock holder it waits
/// on). Halving the logical count lands on physical cores wherever SMT is on.
///
/// On a machine WITHOUT SMT this undershoots by 2x. That is accepted on purpose: the
/// binary does not parse `/sys` to find physical cores. `-j<n>` always exists, and a user
/// who wants physical-core precision wraps `2b4m` in a shell script that reads
/// `/sys/devices/system/cpu/*/topology` and passes `-j`. That is the documented contract.
///
/// (`-j1` was the default while a scheduling race was open — a task could park on a
/// blocker that had already finished, so `dir_ok -j4` sometimes counted 2 theorems where
/// `-j1` counted 3. That was found and fixed, and std/aata are byte-identical from `-j1`
/// to `-j16`; output is a function of (tree, roots), never of scheduling.)
workers: ?usize = null,
/// `--schema-repeats=N`: how many times one schema may appear in a single chain of instances (an
/// instance whose proof instantiates another, and so on) before the check fails. A schema's proof
/// is the same at every instance, so a chain that repeats a schema never finishes: every proof
/// that can check has each schema once per chain, and the limit only decides how soon a chain
/// that cannot finish is given up. It never changes which proofs pass. The default stops a runaway
/// chain in well under a second; a chain whose argument grows at each level costs more per level as it
/// goes, so a much higher limit runs out of memory before it is reached.
schema_repeats: u32 = 1_000,
/// `--sync-io`: read every source file INLINE on the prover worker that demanded it — the
/// pre-loader code path — instead of handing the read to the I/O pool (`Engine/Loader.zig`).
/// Reads are asynchronous BY DEFAULT; this is the explicit opt-out and the bisection
/// baseline, and the suite pins a gate to it so the inline path stays exercised.
sync_io: bool = false,
/// `--io-threads=<n>`: use the THREAD-POOL loader backend with `n` as its ceiling (capped at
/// `max_io_threads`). Unset (the default) means: on Linux the io_uring backend — ONE ring
/// thread, no count to tune — falling back to the pool at `max_io_threads` where the ring is
/// refused; elsewhere the pool at `max_io_threads`. Naming a count therefore selects the pool
/// as well as sizing it, which is what keeps that path exercised on Linux. The pool is sized
/// separately from `-j` on purpose: a loader thread sleeps in the kernel, so SMT costs it
/// nothing and it may exceed the core count. A load the pool cannot take (ceiling reached) is
/// read inline, so a small ceiling is slower, never wrong. (See `Engine/Loader.zig`.)
io_threads: ?usize = null,

/// `--io-delay=<us>` in nanoseconds: sleep this long inside EVERY source-file read, to
/// simulate a slow filesystem (cold cache, NFS, sshfs) on a machine whose page cache cannot
/// be dropped. A measurement knob, not a tuning one: it is how the cost of a blocking read —
/// and the benefit of reads that are off-worker — is made visible and reproducible. Applied
/// by whichever path reads: the inline read, a pool thread (both sleep before the read), or
/// the ring (a linked timeout ahead of the open, so the delay itself is asynchronous). 0 = off.
io_delay_ns: u64 = 0,

pub const max_io_threads = 64;

/// Worker count to actually run with: `--chaos` pins ONE worker, because a shared PRNG drawn
/// from several threads makes the seed meaningless. Otherwise `-j<n>`, else the default.
pub fn effectiveWorkers(self: Verify) usize {
    if (self.chaos_seed != null) return 1;
    return self.workers orelse defaultWorkers();
}

/// Whether to read source files inline: `--chaos` forces it, because async completions land
/// in wall-clock order and so decide which tasks are runnable — the seed cannot control that.
pub fn effectiveSyncIo(self: Verify) bool {
    return self.sync_io or self.chaos_seed != null;
}

const Verify = @This();

/// The default worker count: logical CPUs halved, never below 1. See `workers`.
pub fn defaultWorkers() usize {
    const logical = std.Thread.getCpuCount() catch 2;
    return @max(1, logical / 2);
}

/// Is the `using` word named by `rule_word` (an `InternPool.RuleStr` — but resolved by the
/// caller to a `Word`) currently trusted? Callers map their rule to a `Word` first.
pub fn trusts(self: *const Verify, word: Word) bool {
    return self.trusted.contains(word);
}

test "group words expand" {
    const testing = std.testing;
    try testing.expect(Word.parse("engine").?.contains(.model));
    try testing.expect(Word.parse("engine").?.contains(.theory));
    try testing.expect(!Word.parse("engine").?.contains(.polynomial));
    const pa = Word.parse("polynomial_all").?;
    try testing.expect(pa.contains(.polynomial));
    try testing.expect(pa.contains(.polynomial_quantified));
    try testing.expect(!pa.contains(.simplify));
    try testing.expect(Word.parse("tautology").?.contains(.tautology));
    try testing.expect(Word.parse("tautology_all") == null); // no _all for a singleton
    try testing.expect(Word.parse("nonsense") == null);
    try testing.expect(Word.parse("instantiation") == null); // never trustable (see #93)
    try testing.expect(Word.all().contains(.model));
}
