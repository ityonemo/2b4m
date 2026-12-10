# Work queue

**The ORDERED near-term sequence.** This file answers "what next?" — one list, in order, with
the blocking relationships named. It is deliberately short.

**An item lives in exactly ONE file.** When work is queued it MOVES here from `PINNED.md` and
is deleted there, so entries below are self-contained — there is no "see PINNED for detail".
`PINNED.md` keeps what is *not* scheduled: an unordered pool of independently-startable items.
If something here gets deprioritised, move it back.

**Completed entries are DELETED, not ticked** — the commit history records what happened. Keep
each entry's "blocked by" accurate, because that is the part that rots fastest and the part a
reader actually needs.

---

## 1. Cleanup

**Blocked by: nothing. In progress.** The user's "refactor" in this queue means CLEANUP — recorded because
the word invites the wrong reading, and memory `architecture-refactor-roadmap` describes a
different, much larger effort that is NOT this entry.

**TWO MECHANISM PARTS FIRST — (a) and (b) below — then the three audit surfaces.** The
user's framing: the lemma/exercise work and the export sweep are implicitly part of this
cleanup, not separate queue entries.

The audit surfaces:

**(c) Audit the top-level docs.** Nine files at root, and the plan docs are the suspect ones —
a delivered plan is worse than no plan, because it reads as outstanding work.

| file | size | status to establish |
|---|---|---|
| `GUIDE.md` | 138K | the language reference; audit for drift, not deletion |
| `PAINPOINTS.md` | 138K | append-only log; check nothing live is buried |
| `README.md` | 20K | |
| `QUEUE.md` / `PINNED.md` | 18K / 21K | keep in sync, one home per item |
| `EXP-SERIES-SHARED-PLAN.md` | 43K | **DELIVERED** — verified: all 7 trig axioms retired, `cexp` survives only as a deliberate alias. Delete it. |
| `ABSTRACT-INTEGRAL-PLAN.md` | 6K | re-probe; step 1 is done, later steps are entry A |
| `LOCAL-KEYWORD-PLAN.md` | 4K | memory `keyword-renames` says `local` is NOT started |
| `SORT-MODEL-SUBSORT-DISCIPLINE.md` | 6K | parked by the user 2026-11-30, still open |

**(d) Create `AGENTS.md`** — it does not exist yet. NOTE THE EXISTING LAYOUT before adding a
fourth place for instructions: `agents/` holds the canonical files (`2b4m-cheatsheet.md`,
`style-guide.md`, `debug-guide.md`, `no-python-edits.sh`), and `.claude/rules/` +
`.claude/hooks/` SYMLINK into it, plus three rules of their own (`aata-guide.md`,
`editing-proofs.md`, `std-guide.md`). That arrangement is deliberate and consistent — verified,
not duplication. `AGENTS.md` should be the entry point that points AT these, not a copy of them.

**(e) Delete stale memories.** 154 files in
`~/.claude/projects/-home-ityonemo-code-2b4m/memory/`. Known rot: items recorded as pending that
have since landed, and anything naming a file or flag that no longer exists — memory is explicit
that a recalled fact reflects what was true when written. `MEMORY.md` is the loaded index, so
every deletion needs its pointer line removed too.

Known content debt to fold in, each verified today:

- **The duplicate `intheory aPointwiseSumOfSummableSeriesSumsToTheSum`** in
  `std/complex/sequence/series.b4m` — confirmed, 2 entries. The manifest accepts a repeated
  entry without complaint, which is itself worth a PAINPOINTS note.
- **The `cexp` spelling collapse** — confirmed, 59 sites, purely cosmetic.
- **A marker for definition-in-long-form axioms.** The user confirmed these are "definition"
  axioms to be renamed under a future `definition-reform`; until then nothing distinguishes one
  from an ordinary axiom. Leave the definitions alone, add the marker.

**NOT in scope unless chosen deliberately:** `PINNED.md` items 3 and 4 (`ring.negAdd`'s
orientation, removing `definitionOfSubtraction`) are real cleanups but each is a multi-file
change with its own blast radius, so they stay pinned rather than being swept in.

### 1(a). `lemma` becomes DEMAND-DRIVEN, and a new `exercise` keyword

**Status: HALF DONE.** The `lemma` half LANDED (`983f55f0`, `9a4475bb`): a lemma is
demand-driven, and the uncited check is now an end-of-run demand-graph query with the
schema/model subtraction. **`exercise` is NOT built** — that is what remains, and it is what
(b) needs.

### What is wrong today

The uncited-lemma check is a **purely syntactic scan at parse time**
(`src/Engine/ParseTask.zig:296-322`): for each `lemma`, loop over every other declaration and
ask `declCites(other, name)` — does some step anywhere name this token? Its own comment says it
is "deliberately coarse". Two consequences, both measured:

- It runs BEFORE any proving, so it knows nothing about what was actually demanded. A citation
  from a theorem that was never checked still satisfies it.
- A `lemma` is racked as a demand ROOT like any local theorem (`ParseTask.zig:374`), so its
  proof obligation is eager: a broken uncited lemma reports BOTH the uncited complaint and the
  proof failure.

The consequence that matters: an uncited lemma is a HARD ERROR, so an examples file cannot be
built out of lemmas — each would need a citation, which defeats the point.

### The design

| situation | wanted behaviour |
|---|---|
| whole-file or `--library` check | a lemma is proved **only if demanded** by something that was itself proved; a never-demanded lemma is reported at the END of the run |
| single-theorem check naming a THEOREM | lemma proved only if that theorem's graph reaches it; NO uncited report (a narrow check should not report file-wide hygiene) |
| single-theorem check naming a LEMMA | **proved** — asking for it by name IS the demand, and it bypasses the not-until-cited lockout. No uncited complaint |
| `exercise` declaration (NEW) | proved on a file check, and **cannot be cited** by anything |

1. **`lemma` racks but does not prove until cited.** The lemma is still REGISTERED, so the
   uncited check becomes an end-of-run sweep — "which registered lemmas were never demanded?" —
   rather than a text scan. That fits the engine's demand-driven shape instead of fighting it.
2. **Naming a lemma explicitly bypasses the lockout.** The lockout means "do not prove
   speculatively", not "refuse when asked". VERIFIED this already works today
   (`2b4m check <file> <lemma>` proves it), so the requirement is that the new lockout must not
   break it.
3. **`exercise` is the new keyword** for what an examples file wants: triggered by `check`,
   uncitable. Nothing should ever depend on an example, and today the only way to get a
   file-check-triggered fact is `theorem` + `intheory`, which pollutes the export manifest with
   things that are not exports.

### Why the side effect is correct, not a regression

Under this design a single-theorem check can leave a lemma unreported that a full check would
flag. That is the right semantics (user's call): a narrow check should report only what its
demand graph reaches. Today's syntactic scan gives a FALSE PASS in the same situation — it is
satisfied by a citation from a theorem it never proved — so the new behaviour is strictly more
honest.

### Before implementing

- The uncited-lemma rule is gated on `!self.verify.draft`, so `--draft` relaxes it; keep that.
- `declCites` becomes dead if nothing else uses it — check before deleting.
- The error text names the remedies ("cite it, make it a `theorem` … or delete it"); it should
  gain `exercise` as a fourth remedy once that exists.
- Memory `intheory-overused-vs-lemma` records the user's observation that `theorem` + `intheory`
  gets over-used where `lemma` belongs. `exercise` removes the last legitimate reason to reach
  for `intheory` on a non-export, so that memory should be updated when this lands.
- Expect fixtures under `tests/cases/` asserting the current uncited-lemma message.

### 1(a-ii). `check --list-proved[=PATH]` — a diffable list of what got proved

**Status: DESIGNED with the user 2026-12-10, NOT built.** Small, and it makes 1(b) measurable.

`--list-proved[=PATH]` emits one line per proved fact, **`file:line:kind:name`** —
e.g. `std/real/units.b4m:63:axiom:powerSucc`. Bare form writes to stdout (for a quick
`| wc -l`), a path for the real use. **Sorted and deterministic**, since an unsorted list from
a multithreaded run would diff as pure noise; that is a guarantee, not an accident of
scheduling.

**WHY A FILE AND NOT STDOUT.** `--list-proved=before.txt`, then `=after.txt`, then `diff` is
the whole workflow. Writing to a path keeps the list out of the verdict line and any
diagnostics, and a file written only on completion is honest about a failed run where stdout
would silently truncate. It is also a few thousand lines — awkward in a terminal, and worse in
an agent's context.

**WHY `line` EARNS ITS PLACE:** it is clickable, matches how every diagnostic in the corpus
reads, and disambiguates the mangled definition clauses where several facts share a stem
(`definition{sub}{0}`). Putting `kind` before `name` groups by declaration type within a file,
which is what you want when scanning for "which LEMMAS got proved".

**THE QUESTION IT ANSWERS:** "did my engine change alter what gets proved?" That recurs
whenever anyone touches racking or demand — and it was NOT answerable during the lemma work
above. `--trace-facts` dumps ~200k lines of task-level scheduling whose task IDs differ
between runs, so two traces are not diffable; the 3775 -> 3773 theorem drop could be bounded
but never attributed to specific facts without rebuilding the old binary.

**WHERE IT HOOKS:** `countRoot` (`src/root.zig:116`) already walks every root declaration and
asks the fact store whether it is `.proven`. It has the file, the name token (hence the line
via `lineCol`, `src/debug/taint.zig:182`) and the decl kind — so this is a few lines there plus
a `Verify` flag, not new machinery.

### 1(b). The EXPORT-HYGIENE sweep: headlines into examples, scaffolding into lemmas

**Blocked by (a)** — `exercise` is what an examples file should use. Pilot landed `c7b13c28`.

**THE USER'S RESOLUTION for the headline tension:** a theory's top result is exported because it
IS the point of the theory, not because a downstream file needs it — so cite it in the theory's
examples file, the same job `<namespace>/examples.b4m` already does for AXIOMS under
`--library`. Once headlines are cited, a genuinely-uncited export becomes a real signal instead
of noise.

**MEASURED: of 2655 `intheory` entries under `std/`, 700 are never named outside their own
file.** That breaks into four very different things, and only the last is the work:

| category | count | status |
|---|---|---|
| already inside a `*examples.b4m` | 63 | by design — nothing imports an examples file, ever |
| model-discharge targets (`<- name` in their own file) | 34 | used, just not by name from elsewhere |
| inside a file NOTHING imports | ~180 | a bigger question than the export (below) |
| live orphans | ~420 | the sweep |

Roughly **12 theories need their examples file extended, ~20 need one created**.

**THE SWEEP IS TWO-SIDED AND CANNOT BE MECHANICAL.** The pilot proved this on
`real/differentiable/mean-value.b4m`: `theMeanValueTheorem` and `rollesTheorem` are genuine
headlines, but `theTiltsEndpointsAgree`, `aPointStrictlyInsideHasARadius`,
`theTiltsQuotientIsTheShiftedQuotient` and five more are internal scaffolding that should be
`lemma` and not exported at all. Every one of them IS cited within its own file, so nothing is
dead — they are OVER-EXPORTED. So each name needs a judgement: headline → cite in examples,
scaffolding → demote. Memory `intheory-overused-vs-lemma` is the same observation from the
other direction.

**THE PILOT'S SHAPE, to copy:** `std/real/differentiable/examples.b4m` restates each headline
verbatim and closes it with one `[using import(...) <name>]`. Reachability is the point; a
contrived instance would prove less and rot faster. Once `exercise` exists these become
`exercise` rather than `theorem` + `intheory`.

### The separate finding: 30 `std/` files are imported by NOTHING

14 are `*examples.b4m` (by design). Of the other 12, several are expected in-progress leaves —
`real/heine-borel.b4m` is entry B, `real/metric/holomorphic.b4m` and `complex/contour.b4m` are
entry A's machinery.

**But `std/complex/polynomial.b4m` has 51 exports, zero importers and zero consumers** — an
entire parallel ℂ polynomial tower nothing uses. That is not export hygiene, it is a "why does
this file exist" question and needs a decision before anyone touches its exports. The full list:
`real/heine-borel`, `rational/abs`, `permutation/group`, `primes/divisibility-parity`,
`real/continuity/boundedness`, `real/differentiable/mean-value`, `real/metric/holomorphic`,
`complex/contour`, `complex/continuity`, `complex/polynomial`, `group/counted-listings`,
`subgroup/products`.

### Caveats on the measurement, so it is not over-trusted

- Matching was by NAME SUBSTRING across files, so a theorem reached only through a `model(...)`
  transfer of an ABSTRACT source counts as uncited though it is reachable. The 34 caught above
  are only those discharged in their own file.
- `aata/` and `examples/` were counted as consumers, so "uncited" means uncited by anything,
  not merely by `std/`.

## 2. Carathéodory / the chain rule

**Blocked by: entry 1.** `(f∘g)'(a) = f'(g(a))·g'(a)`.

**THE ROUTE IS DECIDED: Carathéodory** (user, 2026-12-10 — "caratheodory, please"). The
alternative was the classical quotient-of-quotients argument, which needs a case split where
`g(z) = g(a)` near `a`; that split is genuinely fiddly formally, and the standard textbook proof
is subtly wrong without it. Carathéodory characterizes differentiability as "there is a
CONTINUOUS `φ` with `f(z) − f(a) = φ(z)·(z − a)`", after which the chain rule is
`φ_f(g(z))·φ_g(z)` with **no split anywhere**. The price, accepted: a second characterization
plus the theorem that the two agree, so every existing derivative theorem then has two front
doors.

Needs, in order:

1. **A pointwise COMPOSITION builder — the TENTH.** `std/real/function.b4m` has nine
   (negation, sum, product, scaling, shift, tilt, identity, constant, power); composition is
   missing, on the same `functionFromSpec` template as the rest.
2. **The Carathéodory characterization** stated, and the equivalence theorem against
   `isDerivativeAt`.
3. **The chain rule** as `φ_f(g(z))·φ_g(z)`.

---

## Queued behind the above, with no order fixed yet

Order between these two is fixed (Goursat first), but they are not scheduled against entries
1-4 above.

## A. Goursat/Cauchy — the chain, and where it stands (started 2026-12-02)

GOAL: `holomorphic => analytic`, which is what the IDENTITY THEOREM needs and therefore what
GRH gap #7 (analytic continuation) needs. The identity theorem's "zero set of f-g is open" half
is FALSE from differentiability alone — real counterexamples exist — and holds for holomorphic
functions precisely because they are locally power series. So that half IS this theorem.

THE CHAIN:

  1. Riemann integral of a `Value`-valued function over a real interval   DONE
  2. C instance (model it)                                                DONE
  2b. the ML BOUND, |int| <= M(b-a)                                       DONE
  3. paths [0,1] -> C and their derivatives                               DONE
  4. the contour integral, int f(gamma(t)) gamma'(t) dt                   DONE
  5. GOURSAT: int over a triangle boundary = 0                            not started
  6. Cauchy integral theorem, then the formula                            not started
  7. geometric expansion of 1/(z-a) inside the formula => analytic        not started

R's integral instance is still unbuilt — only C was needed, and building R's would be an
unexercised instance.

STEPS 3-4 ARE DONE: `std/complex/contour.b4m`, 5 theorems, 3 axioms. A CONTOUR CARRIES ITS
VELOCITY — `position(c, t)` is gamma(t), `velocity(c, t)` is gamma'(t), given together rather
than the second derived from the first. A path is `Real -> Complex`, so its derivative divides a
complex difference by a REAL step: a third notion, distinct from both the self-map derivative
and the complex one. "A smooth path" is a hypothesis in every contour argument, and carrying the
velocity is what that amounts to.

The parameter runs 0 to 1, which fixes the endpoints and supplies the nondegeneracy `0 < 1` that
integral uniqueness asks for, once.

`aTracedIntegrandExists` is what makes the contour integral FORMABLE: the velocity is an
integrand by `integrandFromSpec`, and its pointwise product with `f` is one by
`aPointwiseProductIntegrandExists`.

STEP 2b IS DONE: the ML bound, in three layers.

`std/real/approximation.b4m` (NEW) proves the principle every epsilon argument ends on: a bound
every approximation respects is respected by the thing approximated. The separating epsilon is
the mechanism, with a HALVING, because the integral's approximations give a weak bound
(`|int| - |sum| <= eps`) and the separation reads a strict one.

`std/real/vector.b4m` gained the norm laws proper — `theZeroHasNoSize`,
`theNormOfASumIsAtMostTheSumOfNorms`, `aNonnegativeScalingMultipliesTheNorm`, and
`theNormIsTheDistanceFromZero`, which ties the size family to the difference family the epsilon
machinery reads. Then the Riemann-sum bound by induction, the reverse triangle inequality, and
`theIntegralIsBoundedByTheBoundTimesTheWidth`.

THE INDUCTION CARRIES A `k <= n` GUARD. `isPartitionOf` orders the ticks only BELOW n; past the
count the sequence is unconstrained, so an unguarded induction would claim what the partition
does not give. That turned a plain induction into a bounded one and wanted
`std/peano/order.b4m`'s new `aSuccessorBoundIsAStrictBound` (`succ(a) <= b` is `a < b`).

WHAT STEP 5 STILL NEEDS, measured rather than guessed. Goursat subdivides a triangle into 4,
keeps the one whose boundary integral is at least a quarter of the whole, and iterates; the
nested triangles shrink to a point where differentiability makes `f` affine, and an affine
function's integral over a closed contour vanishes, forcing the whole to be zero. Three pieces
are absent:

  - the integral of an AFFINE function over a closed contour is zero (needs integral linearity,
    which `std/real/vector.b4m` does not yet have — sums and scalings of integrands)
  - NESTED INTERVALS / shrinking sets converge to a point (nothing in std does this)
  - the triangle SUBDIVISION geometry itself, and the 4-way split of the boundary integral

Integral linearity is the one to build next: Goursat needs it, and so does every other
integration argument.

STEP 1 IS DONE: `std/real/vector.b4m`, 8 theorems, 11 axioms all exercised, no holes.

The parameter is REAL and the integrand is NOT, which is the shape of the whole file:
partitions, widths and the mesh are real; summands and the integral are `Value`s. The carrier
supplies a normed real vector space — `ZERO`, `add`, `scale(Real, Value)`, `abs` — which R
discharges with `mul` and C with `mul(fromReal(r), z)`.

`thePartitionsAtAnyMeshExist` is the key obligation, and not derivable: the interval must be
subdividable as finely as wanted. Without it `integratesTo` is VACUOUS — no partition meets the
mesh, so every value is an integral — the same vacuity `noPointIsIsolated` guards for limits.
`theIntegralIsUnique` needs `a < b` for exactly that reason.

Four carrier axioms were written and REMOVED because nothing rested on them: a plain triangle
inequality (superseded by the midpoint form over differences), `scalingByZero`, a
vanishing-difference law, and the norm of a nonnegative scaling. The last will likely return
when a sum BOUND is proved; `--library` is right to refuse it until then.

STEP 5'S RECURSION IS NOT A BLOCKER — FIRETESTED 2026-12-02, and I had called it the expected
trouble spot twice without checking.

`std/function/iterate.b4m` ALREADY EXISTS: `iterate(f, n, x)` with `iterateZero` and
`iterateSucc`. That turns primitive recursion into a CLOSED FORM, which is exactly what
`sequenceFromSpec` accepts. Measured on a toy system with `Triangle` opaque and `pick` an
arbitrary choice map (`/tmp` scratch, both theorems green):

  theBisectionSequenceExists           at(s, i) = iterate(pick, i, t0), via sequenceFromSpec
  theBisectionSequenceObeysTheRecursion  at(s, 0) = t0 and at(s, n+1) = pick(at(s, n))

The second is the one that matters — the recursion LAW, which is what a bisection argument
consumes — and it falls straight out of `iterateZero`/`iterateSucc` read through the sequence.

So NO recursive-construction schema is needed. The same route would have shortened the
Bolzano-Weierstrass approach to Cauchy-completeness, had `completeness` not offered a better
one. GENERAL LESSON: before concluding that recursion blocks a construction, check for an
iterate operator — a closed form through `iterate` satisfies a spec-based builder.

The normed layer is `std/real/normed-series.b4m` (absolute convergence) and
`std/real/vector.b4m` (an abstract normed real vector space, plus the Riemann integral of a
`Value`-valued function over it — RENAMED from `normed-integral.b4m` 2026-12-10, since the
carrier is the part other files will want; see `PINNED.md` item 9). It sits under `std/real/` because `abs`
and `dist` map into `Real` — a theory ABOUT ℝ parameterized over a carrier, the same reason
`std/real/metric.b4m` sits where it does. The `normed-` prefix on the series file rather than a
`sequence/series/` path: these are the abstractions ℝ and ℂ both MODEL, not members of either
carrier's own development, and `std/real/integral.b4m` stays free for the ℝ instance (which
needs the order on values the abstract theory lacks).

## B. Heine-Borel is blocked on FAMILY UNIONS, not on its proof (measured 2026-12-03)

`std/real/heine-borel.b4m` carries the cover vocabulary and two monotonicity facts; the theorem
is not proved and should NOT be proved in its current form.

THE PROOF IS UNBLOCKED, and each part was checked rather than assumed: the midpoint ordering is
ℝ arithmetic; the recursive interval choice is two mutually recursive `oper`s (firetested — the
state is a PAIR of reals, so Bolzano-Weierstrass's single-`Nat`-state `chain` does not transfer);
the widths vanish by `aLimitFixedByAFactorIsZero`, since halving fixes the limit by a factor; the
contradiction at the shared point reads `isOpen` once, for a ball, which
`std/real/metric/open.b4m` has.

THE STATEMENT IS THE BLOCKER. A cover is a SET of open sets. `std/set.b4m` carries only BINARY
union — no union over a family — and there is no sort of sets of sets, so "every open cover" is
unwritable. The file's `Family` + `inMember` encoding (an ℕ-indexed family given by its
membership relation) is a workaround that does not recover the uncountable case.

ORDER OF WORK: family unions in `std/set.b4m`, then the theorem stated generally. Proving the
indexed version first would mean writing the bisection twice.

WHAT DOES NOT NEED THIS: the EXTREME VALUE THEOREM, which is what the FTC chain wants, follows
from Bolzano-Weierstrass with no cover machinery at all.

**On Heine-Borel's blocker:** the user noted "sets of sets are a thing", which reframes family
unions as ordinary work rather than a blocker.

### Other, unordered

- **A PAINPOINTS renumbering pass**, to run with the docs audit in entry 3 rather than
  piecemeal. Addressed entries are deleted and not renumbered, so the sequence has gaps; the
  numbers are stable ledger identifiers and nothing outside that file should cite them.
