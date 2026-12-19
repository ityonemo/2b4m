# Debugging the engine

Tools for working ON 2b4m: measuring it, and catching engine bugs. For debugging a PROOF, see
`agents/debug-guide.md` and `2b4m debug`.

Before any timing or memory measurement, check for stray checks from an interrupted
`zig build test`: killing the build does not kill the `2b4m check` processes it spawned.

```
ps -eo pid,etime,pcpu,args | grep -E '\.zig-cache/o/.*/2b4m' | grep -v grep
```

## `--perf` — what did the run do?

```
2b4m check std --library --perf
```

Prints a table of event counters after the run, whatever the verdict: syntax and term nodes
created, `expandExpr` calls and memo hits, `expandProof` calls, prove-task runs, kernel steps,
tautology steps, accelerant delaborations, synthetics registered, facts published, tasks racked
and suspended. The counters live in `src/perf.zig`; add one there and bump it where the event
happens.

The counters are always compiled in and always counting. Each thread counts into its own
block, so a bump is a plain add with no lock, and `--perf` adds nothing to the run's cost.

Node counts are split two ways:

- **by source**: `syntax_nodes_parser`, `_expand`, `_delaborate`, … — every `ast.Expr` is made
  by `ast.createExpr`, which names its creator. The sources sum to `syntax_nodes`.
- **by purpose**: `_synthetic` is work done FOR an accelerant — inside a tactic's
  `read`/`decide`/`certify`, or anywhere in a prove task checking an instance of a synthetic
  schema. Everything else is `_natural`, modelling included (a model transfer counts as
  synthetic only where its source proof itself uses a tactic).

## `--perf-memory` — where does the memory go?

```
2b4m check std --library --perf-memory
```

Wraps every allocator the engine builds in a counting allocator, and prints:

- per allocator — `run` (the run arena), `gpa`, `task` (what task code asks of its arena) and
  `task_chunks` (what the task arenas take from their backing): allocations, bytes requested,
  frees, bytes freed, resizes. `gpa` and `task_chunks` also show live and peak bytes; the run
  arena is never reset, so its peak is the "run arena reserved" figure in the header.
- peak RSS for the process.
- the top call sites by bytes and by count, each with the stacks that reach it. A site is the
  first frame outside Zig's standard library, so a growing hash map is charged to whoever grew
  it.

Opt-in because it is not free: every allocation goes through a wrapper and a per-thread hash
map. Time runs without it. It is safe at any `-j`.

Stacks need frame pointers. ReleaseFast on x86-64 Linux keeps them by default; where it does
not, build with `zig build -Dframe-pointers=true`. Without them the report shows only the call
site the Allocator interface reports, and says so.

### Where memory accumulates, and what cannot be cached

The run arena (`ctx.arena`) lives for the whole run and is never reset, so anything allocated
there accumulates across every file in a directory sweep. Anything deterministic per (task,
step) that lands on it is multiplied by the re-drive count, since a ProveTask's walk re-drives
every step on each resume. Cache it per task, or allocate it on the task arena so it dies at
conclusion (`Expand.Options.out_arena`).

Four caches look like savings and are not available, each for a structural reason:

- `expandExpr` cannot be memoized by source formula, even with file and model in the key:
  expansion reads the Expander's live `locals`/`scope` (proof-local `fix`/`unpack` names),
  which are not in `Env`. A repeated expansion is fixed by removing the repeated calls.
- The synthesis cache cannot be shared across tasks: `Synthetic.seen` holds `TermId`s valid only
  in the producing task's pool. Per-task is the widest sound scope.
- The obligation-wrapped synthetic decl cannot be cached across tasks: `syntheticObligations`
  reads the live walk.
- Instance-path expansion cannot move to a task arena: its result is shared across instances
  through `expand_cache`.

A certificate's excluded-middle lemma cannot be hoisted to its root. `atom or not atom` depends
on no branch assumption, but stating it can depend on a branch's guard: an atom `recip(z) = w`
owes `nonzero(z)`, which an enclosing arm has assumed and the root has not, so the hoisted lemma
fails with `unproved obligation`.

## `--audit-task-arenas` — does anything outlive its task?

```
2b4m check std --library --audit-task-arenas
```

Backs every prove task's arena with `std.heap.page_allocator` instead of the GPA. When a task
concludes its arena is freed and its pages unmapped, so a pointer that outlived the task
FAULTS at the access instead of silently reading reused memory. Run it after moving any
allocation onto a task arena; a clean run of std and aata means nothing kept a pointer into
task scratch. Slower and hungrier than a normal run (page granularity), so audit only.

## `--chaos[=SEED]` — does the output depend on the schedule?

```
2b4m check --chaos=42 <file | dir>
```

Shuffles the engine's scheduling order under a fixed seed. The run does the same WORK in a
different ORDER: a different task is pulled each time, so suspensions and wakeups interleave
differently, deterministically per seed.

`--chaos` IMPLIES `-j1 --sync-io`, and it has to. A seed only picks among the tasks that are
RUNNABLE, while the worker count and async read-completion order decide which tasks those
are — so without pinning both, the same seed replayed a different schedule (measured: it
bites even at `-j1`, because IO completion still varies). The verdict was never affected,
only how much work got redone.

This exists to TEST the determinism contract: output is a function of (tree, roots), never
of scheduling — that is what the goldens encode, and what lets the engine reorder freely.
So the check is a diff:

```
2b4m check std > base.txt
for s in 1 2 3 7 42 99; do 2b4m check std --chaos=$s | diff base.txt - || echo "seed $s DIFFERS"; done
```

Any difference is a determinism BUG — something leaked task order into output (an
append-ordered list printed as-is, a count taken from scheduling, a hashmap iterated into a
message). Because it is single-threaded and seeded, the failing schedule replays exactly,
which is why this is worth reaching for BEFORE blaming a race.

Note `--trace-facts` is deliberately exempt: it is a view OF the schedule, so its output is
*expected* to change under `--chaos`. Never put it in a golden.

