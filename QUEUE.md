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

## 1. Move the evaluation theory to the RING layer, then flip `power` once

**Blocked by: nothing. In progress.**

**THE USER'S DECISION (2026-12-10): prove everything at the RING layer, then model it into
field, ℚ, ℝ, ℂ.** Supersedes the narrower "flip the four `power` declarations" framing — the
orientation defect is real but it is a symptom; the cause is that the whole evaluation theory
sits one layer too high.

**MEASURED, and this is what makes the move safe:** `power` and `evalUpTo` are declared in
`std/field/polynomial.b4m` but use only `mulF`, `addF`, `oneF`, `zeroF` — **no division, no
inverses**. Across all fourteen facts about them, including the termination machinery and the
root-finding lemma `aLinearFactorMultipliesTheEvaluation`, the count of `divF`/`recipF`/`invF`
occurrences is **ZERO**, and the only field axiom cited anywhere is `field.addZeroRight`, which
is a RING theorem (`std/ring.b4m:97`). `std/ring/polynomial.b4m` already has `oneR`, `mulR`,
`addR`, `coeff` — and currently has NO `power` and NO `evalUpTo` at all, which is exactly the
asymmetry.

**Order of work — move first, flip once** (user's call), so the four concrete files are touched
once rather than twice and the relocated definition lands already-correct:

1. **Move `power` + `evalUpTo` + their ~14 facts** from `field/polynomial.b4m` into
   `ring/polynomial.b4m`, flipping the orientation to `mul(power(a, prev n), a)` in the new home.
   ~510 mentions of `power`/`evalUpTo` in the field file to re-point.
2. **Field models or aliases them** from the ring layer.
3. **Re-point the three concrete discharges** — `fieldpoly.power <- power` /`<- cpower` /
   `<- qpower` in `real`, `complex`, `rational` polynomial files.

| file | symbol | role today |
|---|---|---|
| `std/ring/polynomial.b4m` | — | **has neither; the destination** |
| `std/field/polynomial.b4m:2738` | `power`, `evalUpTo` | the model SOURCE today |
| `std/real/polynomial.b4m:95` | `power` | discharges `fieldpoly.power <- power` |
| `std/complex/polynomial.b4m:103` | `cpower` | discharges `fieldpoly.power <- cpower` |
| `std/rational/polynomial.b4m:738` | `qpower` | discharges `fieldpoly.power <- qpower` |

**Constraints that survive the reframing:**

- **The concrete definition blocks must stay definition blocks.** A definitional axiom is
  overloadable only by a definition, so a concrete `power` cannot become a plain alias of its
  carrier's primitive — probed, error is explicit: *"'power' discharges the definition
  'fieldpoly.power', so it must itself be a definition block"*. So the ~106-line termination
  proof per concrete file STAYS. The win is correct orientation, citability against `d/dx xⁿ`,
  and one proof of the evaluation theory instead of a field-layer one.
- **All the discharges move together** or the models stop discharging
  (memory `definitional-discharge-in-models`).
- `revalUpTo`'s own termination machinery is INDEPENDENT of `power`'s — `power(a, prev k)` is a
  value in its payload, not a recursive call. This change does not disturb it.

**Why memory `polynomial-layering-stops-at-ring` does NOT block this.** That ruling forbids
INVENTING an abstract D[x]/UFD[x]. This is the opposite direction: pushing existing theory DOWN
to the ring layer where its operations already live, not adding a layer.

**`field/units.power` is NOT the duplicate it looks like.** `field/units.b4m` has
`sort F = field_order.OrderedField`; `field/polynomial.b4m` has `sort F = field.Field`.
Polynomials need no order, so the polynomial layer cannot reuse the units power — it is declared
on a strictly narrower sort. (No cycle would have blocked the import either; the sort mismatch
is the whole reason.)

**ℕ's `powerSucc` was the same orientation defect one layer down and is already fixed**
(`2e73809f`) — that flip is the worked precedent, including the lesson that `aata/` needs
grepping too: three occurrences in `2.3-primes-exercises.md` and two integration tests asserting
on the old output.

## 2. Finish the polynomial work

**Blocked by: entry 1.**

`revalUpTo` by induction → all of polynomial differentiation. Polynomial CONTINUITY is unblocked
by the same transfers (`continuity/arithmetic.b4m` already has the sum and product halves).

**The ingredients are in place. Do not re-derive them.**

- Linearity of the derivative is PROVED — `theSumsDerivativeIsTheSumOfTheDerivatives` and
  `theScalingsDerivativeIsTheScaledDerivative` (`34cba476`, `f735997b`), each with the quotient
  lemma it needed.
- `d/dx xⁿ⁺¹ = (n+1)xⁿ` is PROVED (`89b72119`) as
  `differentiable/arithmetic.aPowerHasThePowerRuleDerivative`, stated over `succ n` so the
  coefficient never needs `n − 1`.
- The product rule, `aDifferentiableFunctionIsContinuousThere`, and
  `functionsAgreeingAwayFromAPointShareTheLimit` are all proved.
- `rEvalZero` / `rEvalSucc` already exist in `std/real/polynomial.b4m`, and `rEvalSucc` is a
  clean `succ`-form recursion with the `k != NAT_ZERO` guard already discharged — so the
  definition's `peano.prev` descent never reaches the proof. Cite the theorem, not the clause.

**THE BRIDGE FILE IS DECIDED (user, 2026-12-10): `std/real/polynomial/function.b4m`.**
`revalUpTo(p, a, k)` is a term in `a` while `isDerivativeAt` takes an `Fn`, so the induction needs
a builder giving `apply(g, z) = revalUpTo(p, z, k)`. Neither existing file can state it —
`real/function.b4m` cannot know `RPoly` (it is low-level and widely imported, so pulling the
polynomial tower in would cost every consumer), and `real/polynomial.b4m` does not import
function theory at all. No cycle: nothing in polynomial's tower imports `real/function.b4m`.
The builder was probed GREEN in that file before being backed out, on the
`aPowerFunctionExists` template.

**MEASURED, against an earlier wrong claim:** `functionFromSpec` IS citable from another file as
`[using instantiation function.functionFromSpec(...)]`. Only the BARE spelling fails
("reference not found"). `real/function.b4m`'s header had said a schema "cannot be reached by
alias"; corrected in `f6145bc3`.

**Two things worth not re-deriving.**

A difference quotient is pinned only where `z != a`, while every limit transfer takes an
UNCONDITIONAL pointwise spec. `functionsAgreeingAwayFromAPointShareTheLimit` is the bridge:
`tendsTo`'s condition is `0 < dist(z, a)`, so a limit never reads the value AT the point, and a
spec holding off `a` is as good as one holding everywhere. Expect it once per guarded equation —
"differentiable implies continuous" uses it TWICE.

There is no quotient-of-a-sum fact in the corpus, and none is needed: identify a derived quotient
by MULTIPLYING THROUGH by the divisor, let `polynomial(real)` collapse it, then come back with
`aFactorIsTheQuotientOfTheProduct`. `theSumOfQuotientsIsTheQuotientOfTheSum` and
`theScaledQuotientIsTheQuotientOfTheScaled` do exactly this and are the worked examples.

**A `polynomial(real)` trap, hit three times now.** It reads applied terms as OPAQUE ATOMS —
`power(a, succ n)`, `toReal(succ n)`, `div(e, w)` — and supplying the relevant equations as
cited rewrites does NOT substitute them; it checks them against the goal and reports "sides
expand differently". Open the atoms with `simplify` FIRST, let `polynomial` close the residue,
then `chain` back.

## 3. Cleanup

**Blocked by: entry 2.** The user's "refactor" in this queue means CLEANUP — recorded because
the word invites the wrong reading, and memory `architecture-refactor-roadmap` describes a
different, much larger effort that is NOT this entry.

Three things:

**(a) Audit the top-level docs.** Nine files at root, and the plan docs are the suspect ones —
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

**(b) Create `AGENTS.md`** — it does not exist yet. NOTE THE EXISTING LAYOUT before adding a
fourth place for instructions: `agents/` holds the canonical files (`2b4m-cheatsheet.md`,
`style-guide.md`, `debug-guide.md`, `no-python-edits.sh`), and `.claude/rules/` +
`.claude/hooks/` SYMLINK into it, plus three rules of their own (`aata-guide.md`,
`editing-proofs.md`, `std-guide.md`). That arrangement is deliberate and consistent — verified,
not duplication. `AGENTS.md` should be the entry point that points AT these, not a copy of them.

**(c) Delete stale memories.** 154 files in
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

## 4. Carathéodory / the chain rule

**Blocked by: entry 3.** `(f∘g)'(a) = f'(g(a))·g'(a)`.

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
