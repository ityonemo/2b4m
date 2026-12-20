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

## Next: `std/group/abelian.b4m`, the abelian group

An abelian group is a theory of its own, as the commutative ring is (`std/ring/commutative.b4m`):
`std/group/abelian.b4m` holds `opIsCommutative`, and every group theorem that needs
commutativity moves there. `std/group.b4m` then states no commutativity at all, and a group
theorem is one that holds in every group.

What moves today: `opIsCommutative` itself (`std/group.b4m:78`, an opt-in axiom there now), the
results that cite it (`squareIdImpliesAbelian`, `opLeftSwap`, the abelian-only theorems in
`std/group/klein.b4m`, `std/group/order.b4m`, `std/group/power.b4m`, `std/group/ordering.b4m`
and the other citers `2b4m query uses` finds), and the `assoc_commut` laws for `op`.

A carrier models both theories in ONE block, since a model maps names from several theories,
each at its own root:

```
theory group <<< "std/group.b4m"
theory abelian <<< "std/group/abelian.b4m"

model RingIsAnAdditiveGroup {
  group.Group: Ring
  group.op: add
  …
  group.opIsAssociative <- addIsAssociative
  …
  abelian.opIsCommutative <- addIsCommutative
}
```

So each carrier that now discharges `group.opIsCommutative` (`RingIsAnAdditiveGroup`, ℤ, the
power files) keeps its one model and changes only that line's root, and its transfers reach the
group theorems and the abelian ones alike.

## Then: the commutative ring and the field, layered the same way

`std/ring/commutative.b4m`, `std/ring/integral-domain.b4m` and `std/field.b4m` each declare a
sort of their own (`Ring`, `IntegralDomain`, `Field`), restate every ring axiom over it, add
`mulIsCommutative`, and model `ring` to get its theorems back. Layer them as the abelian group
is layered on the group:

- `std/ring/commutative.b4m` aliases `ring`'s sort and operations and holds only
  `mulIsCommutative` and the theorems that need it (the `mulLeftSwap` that sorts a product, the
  right unit read off the left, the laws `polynomial(ring_commutative)` resolves there).
- `std/field.b4m` adds `recip` and its axioms over the ring's sort and states no commutativity,
  so a theorem there holds without it. `std/field/commutative.b4m` holds the field theorems
  that need commutativity, citing `ring_commutative.mulIsCommutative`; it declares no
  commutativity axiom of its own. ℚ, ℝ and ℂ take `field/commutative`.
- Every layer sits on the ring's sort, so commutativity is ONE axiom,
  `ring_commutative.mulIsCommutative`, and a carrier discharges it once, directly in the one
  block that models every layer it has, each name at the theory that declares it:
  ℤ, ℤ_n and a polynomial ring model `ring` and `ring_commutative`; ℚ, ℝ and ℂ add `field`.
  Its transfers reach all of them.
- No carrier models the integral domain; the field theory does, and keeps doing so in
  `std/field.b4m`. `FieldIsAnIntegralDomain` proves the domain's `noZeroDivisors` from
  reciprocals, and multiplicative cancellation (`cancelMulLeft`) transfers back. A field need
  not be commutative, so neither is the domain: `std/ring/integral-domain.b4m` states only
  `noZeroDivisors` and `oneNotZero` over the ring's sort, and no commutativity. It needs none:
  of its theorems, `mulOneRight`, `mulZero*`, `negZero` and `mulNegLeft` are the ring's own once
  the sort is shared, and `aProductOfNonzerosIsNonzero` and `cancelMulLeft`/`Right` hold in any
  ring without zero divisors (`cancelMulRight` cites commutativity today and is re-proved from
  right distributivity). Nothing combines a domain with commutativity, so there is no
  `domain/commutative.b4m`: a commutative field takes commutativity from `ring_commutative`
  and cancellation from the domain, through the field. The ring root's
  `integralDomainMulIsCommutative` forward goes.

## Then: a group action theory, ahead of the vector work

A group G acting on a set X (Judson ch. 14, `vendor/aata/src/actions.xml`): `act(g, x)` with
`act(E, x) = x` and `act(op(g, h), x) = act(g, act(h, x))`, X a sort of its own that a concrete
action models. From §14.1: each g acts invertibly, G-equivalence is an equivalence relation
(the orbits), the stabilizer G_x is a subgroup, and gx = hx exactly when h⁻¹g ∈ G_x, the
correspondence the orbit-stabilizer count reads off. The group acting on itself by left
multiplication is the first model: its axioms are the left identity and associativity.

## Then: an abstract linearity layer for continuity and differentiability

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

There is no `linear` or `module` theory in `std/`, and no abstraction over FUNCTION carriers —
so an `Fn`-based linearity layer is still greenfield. But the ℝ-vector-space seed exists:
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

**ℝⁿ GOES AT `std/real/vector/r_n.b4m`** (user's naming, 2026-12-10) — the CONCRETE instance
beside the ABSTRACT one, which is why `vector.b4m` is the parent of a `vector/` directory in the
usual corpus shape (`real/trig.b4m` + `real/trig/`). NOT STARTED, and nothing depends on it yet.
When it is built it should MODEL `vector.b4m`'s carrier rather than restate the laws, the way
ℂ's integral already does; expect the partial-axiom gaps above to be the first thing it wants,
since an ℝⁿ consumer has no reason to stay inside the nonnegative-scaling guard.

**What `vector.b4m` does NOT have, and this item needs, is `Fn` as a carrier.** `Fn` is a bare
sort whose pointwise sum/scaling exist only as builder theorems (see obstacle 1 above), so
modelling the vector space onto it means giving `Fn` genuine additive structure first. That is
the real cost, and it is why the gate is vectors rather than a quick abstraction here.

**ONE SPLIT DEFERRED.** `vector.b4m` is 3224 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Extracting the
carrier into its own file, so `r_n.b4m` could import the axioms without 3000 lines of
integration, is deferred (user's call 2026-12-10). Worth revisiting when
`r_n.b4m` is actually built — the open risk is that `std/complex/integral.b4m`'s model block
would then have to map across two source namespaces instead of one. Memory
`model-source-theory-only` says a multi-namespace overlay works, so this is expected to be fine,
but it is UNMEASURED.

**WHERE THE PATTERN STANDS.** `std/real/differentiable/arithmetic.b4m` has the sum and
scaling rules (`theSumsDerivativeIsTheSumOfTheDerivatives`,
`theScalingsDerivativeIsTheScaledDerivative`) beside the constant, identity, product and power
rules. So the sum/scale pattern exists in TRIPLICATE — limits, continuity, derivatives — plus
series' own (`pointwiseSumOfSeriesExists` / `aScaledSeriesExists`). That is where abstraction
normally starts to earn its cost, but it is the earliest sensible moment, not the trigger:
**the gate is vectors** (above). Abstracting now means paying for `Fn`'s restructuring to get
back mostly statement-shuffling, and paying again if a vector or module layer later wants
`Fn` shaped its own way.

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

## Then: GRH

**Blocked by:** clearing out `PAINPOINTS.md`, this file and part of `PINNED.md` first.

The target is the five statements of `examples/grh-lean/grh/src/Statements.lean`. Steps 1-4 of
`examples/grh-lean/2b4m/README.md` are built: series and convergence, functions between two
sorts, Dirichlet characters, and the L-series converging for Re(s) > 1
(`std/theories/dirichlet/lseries.b4m`). Step 5, the analytic continuation that Mathlib's
`LFunction` is, is not. `examples/grh-lean/2b4m/GAPS.md` lists the open design questions, and
`ABSTRACT-INTEGRAL-PLAN.md` is scheduled within this work.

The user has a specific strategy for this; it is to be written here when the work starts.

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
