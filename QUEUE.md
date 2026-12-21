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

## Next: an abstract linearity layer for continuity and differentiability

**Scheduled ahead of the matrix design** (user, 2026-12-18). The earlier finding still governs
HOW: linearity is a vector-space notion, so the work starts from the vector space
(`std/real/vector.b4m`, and `Fn` given genuine additive structure), not from an abstraction
invented over a bare `Fn` and reconciled with the real thing later. The observation behind it:
`tendsTo`, `continuousAt` and `isDerivativeAt` are all linear, so they share arithmetic
parameters and their sum/scaling theorems have a common shape. What follows is the measurement
of what abstracting that shape would and would not save.

**The duplication is shallower than the statements suggest.** In
`std/real/continuity/arithmetic.b4m`:

| theorem | proof lines |
|---|---|
| `theSumTendsToTheSum` | 475 |
| `theScalingTendsToTheScaling` | 310 |
| `theSumIsContinuousWhereBothAre` | 123 |
| `theScalingIsContinuousWhereTheFunctionIs` | 96 |

The `continuousAt` pair is ALREADY thin, because each one unfolds `continuousAt` into `tendsTo`
and defers to the limit theorem above it — that duplication is factored out by ordinary
citation, not by an abstraction. The `tendsTo` pair is the bulk and is **not** a shared proof:
the sum splits ε as `ε/2 + ε/2` and fuses two deltas by `min`; the scaling divides by `|m|` and
must dodge `m = 0`. They share a skeleton (pick δ, bound, triangle-inequality) but no reusable
lemma. So a linearity layer would unify the STATEMENTS and leave both ε–δ arguments standing,
which is the expensive part.

**Two structural obstacles, either of which must be paid first.**

1. **`Fn` carries no algebraic structure.** `std/real/function.b4m` declares a bare `sort Fn`
   with `apply`; pointwise sum and scaling exist only as BUILDER theorems
   (`aPointwiseSumExists`, `aPointwiseScalingExists`) returning existentials, not as operations.
   There is no `add: Fn × Fn -> Fn` term to state a homomorphism law about, so `Fn` would have
   to become a genuine additive structure first — touching every existing builder-and-unpack
   proof.
2. **The predicates carry a value parameter.** The law is not "P is closed under +" but
   "P(f, L) and P(h, M) -> P(f+h, add(L, M))" — predicate and value move together, a GRAPH
   condition. That is the shape memory `normed-group-limit-transfer` already settled for
   convergence, and it went to an abstract METRIC layer with guarded transfer, NOT a linearity
   layer. The corpus has already abstracted limits once, along the axis where the ε–δ proofs
   actually live; linearity is a different axis.

The module and linear-map layers exist (below), but there is no abstraction over FUNCTION
carriers, so an `Fn`-based linearity layer is still greenfield. But the ℝ-vector-space seed exists:
**`std/real/vector.b4m`** axiomatizes an abstract normed real vector space at its `Value`
carrier — `ZERO`, `add`, `scale(Real, Value)`, `sub`, `abs`, with `addingIsAssociative`,
`addingIsCommutative`, `addingZeroChangesNothing`, `aScalingDistributesOverASum` and the norm
laws — discharged twice, by ℝ with `mul` and by ℂ with `mul(fromReal(r), z)`. So the
abstract-ℝ-vector-space shape works.

**THE VECTOR SPACE IS PARTIAL, and these are the exact gaps.** It states only what a Riemann
argument reads (each axiom's comment names its consumer). Missing:

| absent law | why it matters |
|---|---|
| additive inverses | `sub` is a primitive `oper`, NOT `add(a, neg(b))` — there is no `neg` and no `add(a, neg(a)) = ZERO` |
| `scale(ONE, v) = v` | any "the derivative of `1·f` is `f'`" step |
| `scale(r, scale(s, v)) = scale(mul(r, s), v)` | composing two scalings |
| distribution over a SCALAR sum | `scale(add(r, s), v) = add(scale(r, v), scale(s, v))` |
| ungated norm-scaling | `aNonnegativeScalingMultipliesTheNorm` is guarded `0 <= r`, because subinterval widths are nonnegative; a scaling rule with a NEGATIVE constant needs `abs(scale(r, v)) = mul(abs(r), abs(v))` |

Those are what a derivative-linearity consumer needs, and they are recorded in `vector.b4m`'s
header too. They are absent ON PURPOSE: an axiom no theorem reads trips the unused-axiom gate,
so each arrives with its first consumer rather than up front.

**What `vector.b4m` does NOT have, and this item needs, is `Fn` as a carrier.** `Fn` is a bare
sort whose pointwise sum/scaling exist only as builder theorems (see obstacle 1 above), so
modelling the vector space onto it means giving `Fn` genuine additive structure first. That is
the real cost, and it is why the gate is vectors rather than a quick abstraction here.

**WHERE THE PATTERN STANDS.** `std/real/differentiable/arithmetic.b4m` has the sum and
scaling rules (`theSumsDerivativeIsTheSumOfTheDerivatives`,
`theScalingsDerivativeIsTheScaledDerivative`) beside the constant, identity, product and power
rules. So the sum/scale pattern exists in TRIPLICATE — limits, continuity, derivatives — plus
series' own (`pointwiseSumOfSeriesExists` / `aScaledSeriesExists`). That is where abstraction
normally starts to earn its cost, but it is the earliest sensible moment, not the trigger:
**the gate is vectors** (above). Abstracting now means paying for `Fn`'s restructuring to get
back mostly statement-shuffling, and paying again if a vector or module layer later wants
`Fn` shaped its own way.

**THE LAYERING (user, 2026-12-20): modules, then linearity, then vector spaces, then the
carriers as models.** `Vector` names the abstract vector space's sort; concrete
vectors are under the matrix design.

1. **Modules — BUILT.** `std/ring/module.b4m` (a ring acting on an abelian group, its
   elementary laws, combinations by recursion, the span and its closure),
   `std/ring/module/submodule.b4m` (closure, combinations, a submodule holds the span of its
   elements) and `std/ring/module/linear.b4m` (a linear map M → N: homomorphism transfers,
   kernel and image as submodules, the kernel criterion for injectivity), with
   `linear/span.b4m` (a linear map carries combinations, and the image of a span is the span of
   the image listing) and `linear/composite.b4m` (a composite of linear maps is linear).
2. **Vector spaces — BUILT.** `std/field/vector.b4m` (sort `Vector` is the module's own, so every
   module theorem applies; αv = 0 ⇒ α = 0 or v = 0, independence, bases, unique coordinates) and
   `std/field/vector/dimension.b4m` (more vectors than a span has are dependent, an independent
   listing is no longer than a spanning one, all bases have one length).
3. **Linear maps of vector spaces — BUILT.** `std/field/vector/linear.b4m`: a map of the
   abstract `Vector` modeled onto `std/ring/module/linear.b4m`, so its laws transfer, and
   rank–nullity (a kernel basis of k vectors and m vectors mapping to an image basis give
   k + m = n).
4. **The carriers as models — BUILT.** F[x] over F (`std/field/polynomial/vector.b4m`),
   functions ℝ→ℝ (`std/real/function/vector.b4m`), real sequences
   (`std/real/sequence/vector.b4m`) and the integrand values (`std/real/vector.b4m`, which
   `std/complex/integral.b4m` discharges at ℂ), each a `model` of the module layer that also
   sends the scalars where they live. The analytic operations are guarded linear maps, each a
   model of `std/ring/module/linear.b4m` whose source is a refined sort:
   - the limit, on the convergent sequences (`std/real/sequence/vector/limit.b4m`);
   - the sum of a series, on the summable sequences (`std/real/sequence/vector/series.b4m`);
   - the derivative at a declared point, on the functions differentiable there
     (`std/real/function/vector/derivative.b4m`);
   - the integral over a declared nondegenerate interval, on the integrable integrands
     (`std/real/vector/integral.b4m`), with the scaling rule for integrals proved there.
5. **aata §20.1–§20.3 — BUILT** (`vendor/aata/src/vect.xml`), without the Chapter 20
   exercises. Results Judson leaves to the exercises (Proposition 20.11, Theorem 20.15) are
   proved in the running text of `aata/20.3-linear-independence.md`, with no import of
   `std/field/vector/`; std supplies only the module laws, finite choice and ℕ.

## Then: the Chinese Remainder Theorem, ring/ideal form with Judson's ℤ instance

- Judson proves it over the integers as simultaneous congruences in §16.5
  (`vendor/aata/src/rings.xml`, "Chinese Remainder Theorem").
- aata stops at §16.4, and `aata/7.2-public-key-cryptography.md` leaves RSA's non-unit case as
  prose because CRT is unavailable.
- Scheduled before GRH, which needs it: the GRH Lean reference (`examples/grh-lean`) uses CRT
  in 17 files, mostly in the ideal/ring form (comaximal ideals, places, adeles, polynomial
  jets).
- So a std version should be the ring/ideal CRT, with Judson's integer statement as its ℤ
  instance, transcribed into `aata/16.5-…` when the chapter is reached.

## Then, together: nonlinear real decision, and `polynomial(model(M))`

Two questions about what `polynomial`'s neighbourhood should decide, taken up at the same time.

### Nonlinear real decision beyond `polynomial`

`arithmetic` decides linear facts and `polynomial` ring identities; nothing certifies a
nonlinear INEQUALITY (an SOS / Positivstellensatz certificate) or entailment from polynomial
hypotheses (a Gröbner basis). Decide whether either is wanted, and find the first proof on the
way to GRH that would use it.

### Assess `polynomial(model(M))` across the corpus

- The idea: let `polynomial` read the ring structure through a model's own `:` map, so it runs
  over a polynomial carrier whose operations are `addP`/`mulP`. Today it binds
  `add`/`mul`/`ZERO`/`succ` by well-known name and reports `the goal has no add/mul structure`
  there.
- A misbound operator then becomes a model error, caught where models are checked, rather than
  a tactic normalizing nonsense.
- Before building, measure how much it would collapse:
  - the hand-written ring-algebra steps over polynomial carriers (each polynomial layer states
    its own distributivity, identity and negation lemmas because no tactic supplies them);
  - the explicit steps written where a proof moved down a layer and lost its scalar-layer
    `polynomial` step. For example, porting `theNegationIsTheMinusOneScaling` from ℚ[x] to the
    ring layer turned one `[using polynomial(rational)]` into `ring.mulNegLeft` plus
    `mulOneLeftR`.
- Open design questions:
  - can the canonical expansion run in the source theory and transfer, or must it run in the
    target?
  - how does it sit with the `--fast` boundary, where `model` already drops the per-axiom
    coverage check?

## Then: GRH phase 1 — break the proof into parallel files

GRH runs in three phases. This one makes the proof parallel. Phase 2 fills std with what Phase 1
borrows from Mathlib, and phase 3 proves the internals.

**The target** is the five statements of `examples/grh-lean/grh/src/Statements.lean`.

**Steps 1-4 of `examples/grh-lean/2b4m/README.md` are already built:**
- series and convergence;
- functions between two sorts;
- Dirichlet characters;
- the L-series converging for Re(s) > 1 (`std/theories/dirichlet/lseries.b4m`).

**What the phase produces.** The argument is broken into many files under
`examples/grh-lean/2b4m/`, largely paralleling `examples/grh-lean/grh-compact/` (796 Lean files)
but not bound to it.

That directory is inside the `examples/grh-lean` submodule. The user has authorized editing it
for this work: each change commits in the submodule, and 2b4m commits the pointer bump.

**The shape of each file:**
- Its headline result is a `theorem`, proved by citing `<headline>Internals`.
- `<headline>Internals` is a bare `hole` stating the argument's skeleton,
  `prerequisite1 -> prerequisite2 -> prerequisite3 -> headline`.
- Each prerequisite is a `theorem` in that file, proved
  `[using theory(other_file) prerequisiteTheorem]` from the file that owns it.

**Mathlib results std lacks.** Each one becomes `hole someTheorem cites "std/…:someTheorem"`, where
the locator is the std file and name the theorem should eventually have. Each also gets its own
phase-2 entry in this file, placed where its consumers make it reasonable. Those entries will
naturally fall on either side of the matrix design.

**The purpose is sharding.** Phase 3's agents each take a file and work alone, without merge
conflicts, and every commit still checks through the whole stack.

**Done when** `2b4m check --draft` of the top statement file is green and lists every
intermediate hole. It must be the strict `--draft` run, not `--fast`. The bare internals holes
fail a plain strict check by design, while the `cites` holes pass it.

## Then: design a matrix theory

§7.1's last construction encrypts PAIRS of letters with an invertible 2×2 matrix over ℤ_26,
and §9's `det : GL_2(R) -> R*` wants the same. There is no matrix theory in std; both aata
sites are recorded as prose meanwhile. The work is the DESIGN: matrices were deferred during
Chapter 4 because no good shape had been worked out (user, 2026-11-20), and settling that shape
comes before any file is written.

**It is NOT blocked on a missing mechanism.** Parameterization is done THROUGH `model`
(`[[sort-parameterization-via-model]]`, user ruling 2026-10-21: "models are already
parametrized"), and both patterns a matrix theory needs already exist:
  - a sort over a SORT is a model with the theory's axioms restated — `std/collection.b4m`
    (`set.Element: Set`, `set.Set: Collection`) IS `Set(Set)`;
  - a sort over a VALUE is `const n` + a reading `pred` + `sort … where …`, then a GUARDED
    model runs any theory inside it (the balloon's test 3).

So `Matrix(n, m, R)` is expressible: fix the dimensions as consts, refine a sort by a
reading predicate, and let a guarded model carry the ring axioms into it. What is missing is
the DESIGN — which of those two shapes matrix entries want, how `det`/`GL` are stated so one
theory serves several dimensions, and whether the entries live in the one-universe
`Element` style std already half-uses or in a many-sorted style. That is a modelling
decision, not a kernel feature.

The one genuinely new ground in that memory is a parameter that is a BOUND variable (no
model targets a `fix`-block eigenvariable). A matrix theory over FIXED dimension consts does
not need it; a theorem quantifying "for all n" over dimensions would.

**The motivating consumer will probably not be aata.** Formalizing Masullo's GRH manuscript
(`examples/music-of-primes/`) would need linear algebra at a different altitude: its 21 uses
of "matrix" all mean the **matrix trace of a continuous operator with respect to a Schauder
basis** — the trace of an infinite-dimensional operator as a convergent sum of diagonal
entries — not finite arrays. It uses "basis"/"bases" 474 times and "vector space" 607, with
Schauder bases (Def 4.1.1.1: a bi-orthogonal sequence in `E × E*` whose coefficient
functionals are continuous) as the central object.

So two distinct needs, and the cheap one does NOT subsume the hard one:
  - aata: finite matrices over a ring, `det`, `GL_2` — small, self-contained.
  - a manuscript-scale formalization: topological vector spaces, bi-orthogonal systems,
    convergence of operator traces. That is Mathlib-scale and would want its own plan.

Whichever is taken up first, do it because a consumer needs it, which is the standing rule
for std additions.

**Concrete vectors, `Vec(sort, n)`.** `Vector` is the abstract vector space's sort (the
linearity entry above); `Vec(sort, n)` names a concrete one, and its shape is part of this
design, since a matrix acts on those vectors.

**ℝⁿ GOES AT `std/real/vector/r_n.b4m`** (user's naming, 2026-12-10) — the CONCRETE instance
beside the ABSTRACT one, which is why `vector.b4m` is the parent of a `vector/` directory in the
usual corpus shape (`real/trig.b4m` + `real/trig/`). NOT STARTED, and nothing depends on it yet.
When it is built it should MODEL `vector.b4m`'s carrier rather than restate the laws, the way
ℂ's integral already does; expect the partial-axiom gaps listed in the linearity entry to be the first thing it wants,
since an ℝⁿ consumer has no reason to stay inside the nonnegative-scaling guard.

The `Vec(sort, n)` naming puts that path in question: settle whether ℝⁿ is `Vec(Real, n)` at the
field-level vector layer or stays at `r_n.b4m` as part of this design.

**ONE SPLIT DEFERRED.** `vector.b4m` is 3224 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Extracting the
carrier into its own file, so `r_n.b4m` could import the axioms without 3000 lines of
integration, is deferred (user's call 2026-12-10). Worth revisiting when
`r_n.b4m` is actually built — the open risk is that `std/complex/integral.b4m`'s model block
would then have to map across two source namespaces instead of one. Memory
`model-source-theory-only` says a multi-namespace overlay works, so this is expected to be fine,
but it is UNMEASURED.

## Then: GRH phase 3 — prove the internals, in parallel

Agents take the files phase 1 laid out, one each, and replace each `<headline>Internals` hole
with a proof. The phase-1 layout keeps agents out of each other's files, and every commit still
checks through the stack.

The phase-2 std entries replace the `cites` holes as they land. Phase 3 ends when a plain strict
`check` of the top statement file is fully verified.

Step 5 of `examples/grh-lean/2b4m/README.md` lands here: the analytic continuation that
Mathlib's `LFunction` is. `examples/grh-lean/2b4m/GAPS.md` lists the open design questions, and
`ABSTRACT-INTEGRAL-PLAN.md` is scheduled within this work.

## Then: a `//-` pretty-printed restatement of each formula, from `2b4m fmt`

Every line of a proof that holds a formula gets a `//-` comment that restates it in
pretty-printed mathematics, produced by `fmt` from the formula rather than written by hand:

    forall x: Real; lessThan(x, add(x, ONE))
    //- ∀ x ∈ ℝ, x < x + 1

Symbolic quantifiers and membership, infix operators, numerals instead of `succ` towers, `√`,
`∸` and the like. `//-` is its own comment kind, so it is never mistaken for a why-comment; it is
the one sanctioned restatement of a step, which an ordinary `//` comment must not be. Open: the
notation table (per theory, or one corpus-wide), where the comment sits relative to the step,
and whether `fmt --check` fails on a missing or stale `//-` line.

## Very last: the kernel-rule usage counter (the user is building this)

**The user's own item; not mine to start.**

- **What it is:** a bitmap with one bit per kernel rule (a `u16`, or wider if the rules outgrow
  it).
- **How it is set:** by an atomic OR wherever the kernel checks a rule, so concurrent proofs
  record without a lock.
- **What it is for:** for any given proof, report which kernel rules it uses.

The motivation is the ruling that kernel rules roughly correspond to the ZF axioms, with derived
logic kept in accelerants (which is why disequality symmetry is the accelerant
`disequality_symmetry` and not a case of the kernel's `symmetry`). Because of that ruling, a
report of the rules a proof uses reads as a report of the axioms it uses.
