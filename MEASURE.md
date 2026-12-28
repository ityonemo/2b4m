# Measure and the Lebesgue integral: the design

Plan for the QUEUE.md entry "std: measure and the Lebesgue integral" (wave 2). It is a design a swarm builds
from; nothing here is built. It answers the sort shape, the primitives, the file layout, the integral, the
Lebesgue measure, and the task list, and it lists the decisions that need the user (section 7) with a
recommendation for each. Every std name quoted below was read in the tree; names marked NEW are proposals.

## 0. What std already gives, and what it lacks

Built and reused:

- Sets over one universe: `std/set.b4m` (`Element`, `Set`, `member`, `union`, `intersection`, `difference`,
  `complement`, `EMPTY_SET`, `extensionality`, and the comprehension axiom `setFromPredicate(spec(Element))`).
  `std/set/finite.b4m` has `isFinite`, `hasSize`, `segment`, `bijectsOnto`. `std/collection.b4m` is sets of sets
  (`Collection`, `inCollection`, `bigUnion`, `bigIntersection`, `UNIVERSE`, `pairwiseDisjoint`, `isPartition`).
- Sequences of sets: `SetSeq` with `setAt(s, i)` (`std/set/subsets.b4m`; used by `std/topology/compact.b4m`).
  It has only two axioms (`setSeqSingleton`, `setSeqConcat`): no extensionality and no builder.
- General sequences: `std/function/sequence.b4m` (`Seq`, `at`, `sequenceExtensionality`, `sequenceFromSpec`, and the
  `combine`/`foldUpTo` fold layer, which `std/real/sequence/series.b4m` models as `sumUpTo`). A sequence of
  another value sort is that theory modelled with `element.Element` sent to the value sort, as
  `std/real/extended-nonnegative/sequence.b4m` does for `ExtendedSequence`.
- Topology on the universe: `std/topology.b4m` (primitive `isOpen(A: Set)` with three axioms, `isNeighbourhood`,
  `interior`, `closure`, `isContinuous`), `std/topology/map.b4m` for two spaces at once (a second predicate
  `isOpenPointSet` on the same sets, and one model `PointSetIsATopology`), `std/topology/product.b4m`
  (`Element`, `Point`, `Pair` for three carriers), `std/topology/compact.b4m`. The reals are a topological space
  by the model `RealSetsAreATopology` of `std/real/heine-borel.b4m`, which declares its own `RealSet` sort with
  `member(x: Real, A: RealSet)`, and proves `[a, b]` compact there.
- The extended nonnegative reals: `std/real/extended-nonnegative.b4m` (`ExtendedNonnegativeReal`, `INFINITY`,
  `embed(x) requires 0 <= x`, `hasRealPart`, guarded `realPart`, `lessOrEqual`, total `add`, `mul` guarded
  `requires a != INFINITY and b != INFINITY`, `power` guarded the same way), `.../division.b4m`, `.../power.b4m`,
  `.../sequence.b4m` (`ExtendedSequence`, `at`, `tendsToInfinity`, `tendsToReal`, `convergesTo`, and
  `aConvergentSequenceBelowABoundHasItsLimitBelowTheBound`).
- Unconditional sums of REALS: `std/series/unconditional.b4m` (`hasUnconditionalSum`, guarded
  `unconditionalSum(A, f) requires isUnconditionallySummable`, reindexing, dominated convergence for families of
  reals, `FamilySequence`/`familyAt`). Real families are `RealMap` with `valueAt` (`std/set/monoid/real.b4m`:
  a real at each `Element`, with `realMapFromSpec`, and the finite `setSum`).
- Real analysis: `completeness(s(Real))` in `std/real.b4m` (the least upper bound as a predicate schema),
  `std/real/heine-borel.b4m`, `std/real/integer-cut.b4m`, the Riemann integral of `std/real/vector.b4m`
  (`riemannSum`, `integratesTo`, `isIntegrableOn`, and the GUARDED `integral(f, a, b) requires isIntegrableOn`).
- Choice: `std/choice.b4m` has three axioms (`aChosenElementIsAMember`, `everySetCanBeWellOrdered`, `zornsLemma`);
  `design/conventions.md` demands a header naming the theorem that needs choice and the weakest form.

What is MISSING and the measure files cannot do without (each is a task in section 6):

1. No sum of a sequence of extended nonnegative reals, and no supremum of a set of them. `unconditional.b4m` sums
   reals only. Every measure statement (countable additivity, the lower integral, monotone convergence) needs both.
2. No product `0 * INFINITY`. `mul` excludes `INFINITY` entirely, and measure theory writes `0 * ∞ = 0` and
   `c * ∞ = ∞` for `c > 0`.
3. `SetSeq` cannot be built (no `sequenceFromSpec`), so no disjointification, no partial unions.
4. No countable choice below the full axioms.

## 1. The sort shape

### Decision: a theory with primitives and axioms, one measure space per instance, reached by a model

This is topology's shape, and it is the precedent the design follows. `std/topology.b4m` has the primitive
`isOpen(A: Set)` over the universe's `Element` and `Set` and three axioms; a topology is reached at each instance
by a `model` (`RealSetsAreATopology`, the metric and order topologies). The σ-algebra and the measure are the same
kind of theory:

```
pred isMeasurable(A: Set)                                  // NEW, std/measure/sigma-algebra.b4m
oper measure(A: Set) => ExtendedNonnegativeReal            // NEW, std/measure/basic.b4m
  requires isMeasurable(A)
```

- The points are `Element` and the sets `Set`, aliases of `set.Element` and `set.Set` exactly as
  `std/topology.b4m` writes them, so the set algebra transfers and the theory is carrier-polymorphic through the
  model that sends `set.Element`/`set.Set` onto the instance's own sorts.
- `measure` is the guarded operation: the measure of a non-measurable set is not a term, and nothing stands in for it.
  (An OUTER measure, section 5, is a different theory whose `outerMeasure(A)` is total, because the literature writes
  the outer measure of every subset.)
- A σ-algebra with no measure (the Borel algebra, a generated algebra, measurability of functions) is the layer
  `std/measure/sigma-algebra.b4m`, which declares `isMeasurable` and its axioms alone; `std/measure/basic.b4m` imports it
  and adds `measure`. A measure's algebra is the algebra of the SAME theory instance, so no object carries it.
- A declared sort of measurable sets is not used: the sort-shape rule says to refine only when callers need not mention
  the test, and every integral statement mentions it. A sort of measure spaces is an alternative that departs
  from precedent (decision D1).

**How two measure spaces coexist in one subtheory.** As topology does it. Two measures on ONE carrier are a second
predicate and operation beside the ambient ones (`std/topology/uniform/topology.b4m` writes `isUniformlyOpen` beside
`isOpen`; `std/topology/map.b4m` writes `isOpenPointSet`), with one model that makes the second pair the theory's
own so every theorem transfers. Two spaces on DIFFERENT carriers (product, image measure, a measurable map) follow
`std/topology/product.b4m`: `Element`/`Set` for one, `Point`/`PointSet` for the other, `Pair`/`PairSet` for the
product, each a model of the one template. Wave 2 needs a single measure space per file, plus one comparison pair
in the files that restrict a measure or compare two (absolute continuity, density).

A known limit, stated as a property: a model is module-level, so a theorem proved for the ambient measure holds at a
fixed measure, and a statement that quantifies over measures (the density and restriction rows of the GRH tables)
is built as a second measure beside the first by the pair-of-predicates idiom, not as a variable.

The topology of the carrier and the measure theory share the carrier by sharing `set.Element`/`set.Set`: the Borel
algebra of section 5 is a nullary oper of a file that imports both templates.

## 2. Primitives, axioms, definitions

A countable union is the union of a `SetSeq` (`std/set/subsets.b4m`, `setAt`):

```
oper unionOfSeq(s: SetSeq) => Set       // NEW, std/set/sequence.b4m
  member(a, unionOfSeq(s)) iff (exists i: Nat; member(a, setAt(s, i)))
```

defined by an implicit clause whose existence is `setFromPredicate` and whose uniqueness is `extensionality` (how
`std/topology.b4m` defines `interior` and `preimage`). `intersectionOfSeq` is the dual. `SetSeq` also needs
`sequenceExtensionality` and `sequenceFromSpec`, the two axioms `ExtendedSequence` has
(`std/real/extended-nonnegative/sequence.b4m`), so that disjointifications and partial unions can be built.

### σ-algebra (std/measure/sigma-algebra.b4m)

Axioms of the primitive `isMeasurable(A)`, in topology's style:

- `theWholeSpaceIsMeasurable`: `isMeasurable(complement(EMPTY_SET))`.
- `aComplementOfAMeasurableSetIsMeasurable`.
- `aCountableUnionOfMeasurableSetsIsMeasurable`: for every `s: SetSeq` whose every `setAt(s, i)` is measurable,
  `unionOfSeq(s)` is.

Everything else is a theorem: the empty set; a finite union, intersection, difference; a countable intersection; the
limit superior and inferior; the disjointification of a sequence.

### Measure (std/measure/basic.b4m)

Axioms of the primitive `measure(A)`:

- `theEmptySetHasMeasureZero`: `measure(EMPTY_SET) = ZERO` (of `ExtendedNonnegativeReal`).
- `measureIsCountablyAdditive`: for a `SetSeq` of pairwise disjoint measurable sets, the series of the measures has as
  its sum the measure of the union, stated through the series relation of task P1,
  `hasSeriesSum(measures, measure(unionOfSeq(s)))`, where the measure sequence is produced by
  `aSequenceWithPrescribedEntriesExists`. NOT the unconditional sum of reals (`std/series/unconditional.b4m` carries
  a real value and a summability guard; a measure may be infinite).

Theorems: finite additivity, monotonicity, `measure(A ∪ B) + measure(A ∩ B) = measure A + measure B`, countable
subadditivity, continuity from below (`measure(⋃ A_n) = sup measure(A_n)` for an increasing sequence) and from above under
a finite first set. Null sets, `holdsAlmostEverywhere` (a measurable null set off which the property holds).

`measure` is constrained, not defined, so its laws are axioms (as `add` in a ring); everything else is a definition
block or a theorem.

## 3. File layout and dependency order

Prerequisites outside `std/measure/` come first (each is one agent):

| file | content | needs choice |
|---|---|---|
| P1 `std/real/extended-nonnegative/series.b4m` | `ExtendedSeries`/partial sums by modelling the fold layer of `function/sequence.b4m` at `combine = add`; `hasSeriesSum(s, value)` as partial sums converging (via `convergesTo`); the total `seriesSum(s)` (admissible: every series of nonnegative terms has a value in [0, ∞], and the literature writes `∑ a_n ∈ [0, ∞]`); monotone, additive, scalar; a nonnegative real series' sum agrees with the real one; swapping the order of a double series (Tonelli for series) | no |
| P2 `std/real/extended-nonnegative/supremum.b4m` | the least upper bound of a set of extended values as a predicate schema (like `completeness(s(Real))`): `isSupremum(a, spec)`; existence for every predicate from real completeness plus the `INFINITY` case; uniqueness; a monotone sequence converges to its supremum; sup of a sum, sup commutes with `add` along increasing sequences | no |
| P3 `std/real/extended-nonnegative/product.b4m` | the total product with `0 * ∞ = 0` (decision D2); associative, commutative, distributive, monotone, agrees with `mul` on finite values; scaling a monotone limit | no |
| P4 `std/set/sequence.b4m` | `SetSeq` extensionality and `setSeqFromSpec` (the model `ASetSeqIsASequence` of `function/sequence.b4m`); `unionOfSeq`, `intersectionOfSeq`, monotone and disjoint sequences, disjointification, the partial unions, limit superior and inferior | no |
| P5 `std/choice/countable.b4m` | countable choice: a sequence of nonempty sets has a sequence of members, proved from `aChosenElementIsAMember` | yes (the one place; header names the weakest form) |

The measure files, in dependency order:

| file | content | choice |
|---|---|---|
| M1 `std/measure/sigma-algebra.b4m` | `isMeasurable`, its axioms and the closure theorems of section 2 | no |
| M2 `std/measure/generated.b4m` | the σ-algebra generated by a `Collection`, as a second predicate beside `isMeasurable` (measurable iff measurable in every σ-algebra containing `C`), the smallest-algebra theorem; the π-λ (Dynkin) theorem, used for uniqueness of a measure from a generating π-system | no |
| M3 `std/measure/basic.b4m` | `measure`, its axioms, the theorems of section 2 | no |
| M4 `std/measure/measurable.b4m` | `ExtendedMap` (a value of `ExtendedNonnegativeReal` at each `Element`, `valueAt`, `extendedMapFromSpec`; same shape as `RealMap`); `isMeasurableMap(f)` iff every `{x : f(x) > c}` for real `c >= 0` is measurable (NO topology on ℝ≥0∞ needed); indicators, sums, products, suprema and infima of sequences, limits, the `RealMap` version and its positive and negative parts | no |
| M5 `std/measure/simple.b4m` | step representations (a finite listing: `SetSeq` of measurable sets, real nonnegative coefficients in a `RealSeq` of `std/real/sequence.b4m`, a length), the integral of a representation `sum c_i * measure A_i` (using P3 and P1), invariance under refining the sets (via finite additivity), monotonicity, additivity on simple functions, scalar | no |
| M6 `std/measure/lower-integral.b4m` | the lower integral `lintegral(f)`, an implicit-clause oper whose predicate is "least upper bound of the integrals of step representations below `f`" (P2 gives existence, the zero representation shows the set is nonempty); monotone in `f`, `lintegral` of an indicator is the measure of the set, of a simple function is its integral, scalar | no |
| M7 `std/measure/convergence.b4m` | monotone convergence, additivity of `lintegral` (from monotone convergence and simple approximation), `lintegral` of a series, Fatou, Markov and `lintegral f = 0` iff `f = 0` a.e., density | no |
| M8 `std/measure/integrable.b4m` | `isIntegrable(f)` for a `RealMap`; the guarded `integral(f) requires isIntegrable`; linearity; `|∫ f| <= ∫ |f|`; monotone | no |
| M9 `std/measure/dominated.b4m` | dominated convergence; continuity of a parameter integral | no |
| M10 `std/measure/outer.b4m` | outer measures, Carathéodory's theorem: the sets splitting every set additively are a σ-algebra on which the outer measure is a measure | no |
| M11 `std/measure/borel.b4m` | the Borel algebra from the ambient topology (section 5) | no |
| M12 `std/measure/lebesgue.b4m` with `lebesgue/{outer,interval,measurable,invariance}.b4m` | Lebesgue outer measure on ℝ, its value on intervals, Borel sets measurable, translation invariance, the Lebesgue measure on the Borel algebra | yes: countable choice (M12a only) |
| M0 `std/measure.b4m` | the root, forwarding the takeaway theorems of M1-M9 with `fact` exports | no |

`std/measure/examples.b4m` (and `examples.b4m` per subdirectory, as `std/real/continuity/examples.b4m` does) holds
one `exercise` per axiom and per model, as `check std --library` demands.

Wave 3 and 4 files (`bochner`, `product`, `fubini`, `lp`, `haar`, `riemann`) are outside this design, and every
choice above leaves them room: a second carrier is another model of the template, a Banach-valued function is a
`RealMap`'s analogue, `pushforward` arrives once two carriers exist.

## 4. The Lebesgue integral of a nonnegative function

**Representation of a function.** A function from points to ℝ≥0∞ is a primitive sort `ExtendedMap` with
`valueAt(f, x)` (named by the subscript rule where it meets `RealMap`'s `valueAt`), extensionality, and a spec
builder: the `RealMap` shape of `std/set/monoid/real.b4m`, not `Fn` of `std/function/homogeneous.b4m` (a self-map
of ONE sort) and not a predicate on pairs. A real-valued integrand is a `RealMap`. The measurable maps are a
predicate (`isMeasurableMap`), not a refined sort.

**Simple functions** are not a sort. A step representation is a listing (sets, coefficients, length): the repo's
counting idiom (`std/set/subsets.b4m`, `std/permutation/count.b4m`) is a listing, and std has no function with a
finite range as a sort. The integral of a representation is a finite sum over the listing. The integral
of a SIMPLE FUNCTION is not defined at all; the lower integral is a supremum over representations, so independence
of representation is only needed where additivity is proved, and then it is the refinement lemma of M5.

**The statements, in order.**

1. M4: the measurable maps are closed under sum, product by a constant, supremum of a sequence, limit.
2. M5: for a representation `R` with values below `f`, `integral(R) <= integral(R')` when `R'` refines `R`;
   monotone in the function; additive on common refinements.
3. M6: `lintegral(f)` is the supremum of `integral(R)` over representations below `f`; `lintegral` of the
   indicator of `A` is `measure(A)`; monotone in `f`; scalar for a finite constant.
4. M7, monotone convergence: for an increasing sequence `f_n` of measurable maps, `lintegral(sup f_n)` is the
   supremum of `lintegral(f_n)`. Proof: `<=` is monotonicity; `>=` fixes a representation `R <= sup f_n` and a
   `c < 1`, applies continuity from below to `{f_n >= c R}`. (No choice. The approximating sequence of
   representations of a measurable map is the explicit dyadic one, using `std/real/integer-cut.b4m`'s floor.)
5. M7: additivity `lintegral(f + g) = lintegral f + lintegral g` (monotone convergence applied to the dyadic
   approximations, where additivity is M5); the integral of a series of nonnegative maps is the series of
   integrals (`lintegral_tsum` row); Fatou, `lintegral(liminf f_n) <= liminf lintegral(f_n)` (monotone
   convergence on the infima).
6. M8: `isIntegrable(f)` iff `f` is measurable and `lintegral(|f|)` is finite; the integral is the difference of
   the lower integrals of the positive and negative parts, real because both are finite; the Riemann-style
   guard idiom `integral(f, a, b) requires isIntegrableOn` of `std/real/vector.b4m` is the model for this guard.
   Linearity, monotonicity, the triangle inequality.
7. M9: dominated convergence: measurable maps converging a.e. with `|f_n| <= g`, `g` integrable, give integrable limit
   and convergent integrals. Fatou applied to `g ± f_n`.

The signed integral is GUARDED by integrability: the total value `0` for a non-integrable function is not written
by the literature (it is a convention of one formalization), so `std` does not state it. This is the queue's
"An integrable guard on every integral".

## 5. The Lebesgue measure on ℝ and the Borel sets

**Borel sets.** The Borel σ-algebra is the algebra generated (M2) by the open sets. The topology gives the
collection: `isOpen` of the ambient `std/topology.b4m`, and ℝ's instance is `RealSetsAreATopology`
(`std/real/heine-borel.b4m`). The file M11 imports both templates modelled at the same carrier and defines the Borel
measurability predicate from `isOpen`. A continuous map is Borel measurable; a
real function measurable in the sense of M4 is Borel measurable on `[0, ∞)`-valued target. The carrier models:
the measure template sends `set.Element`/`set.Set` onto `Real`/`RealSet`, the same maps `RealSetsAreATopology`
uses, so the measure on ℝ and the topology of ℝ talk about the same sets.

**Route: Carathéodory.** The alternatives are (a) the Hahn–Kolmogorov extension of the length premeasure on
the semi-ring of half-open intervals, (b) the Riesz construction from the Riemann or gauge integral
(`std: the gauge, Haar and Riesz route beside Lebesgue`, the choice-free route), (c) Carathéodory from the outer
measure. Recommended: (c).

- M10 is generic: an outer measure (total on all sets, zero on the empty set, monotone, countably subadditive) and
  the σ-algebra of Carathéodory-measurable sets; the theorem that the restriction is a measure. It is reusable for
  Haar measure, Hausdorff measures and the product measure of wave 3. It is choice-free.
- M12 `lebesgue/outer.b4m`: the outer measure `λ*(A) = inf` over countable covers of `A` by open intervals of the sum
  of the lengths. A cover is two `RealSeq` of endpoints; the sums are `seriesSum` of P1. The infimum is a
  supremum-of-lower-bounds in ℝ≥0∞ (P2). Subadditivity of `λ*` needs a cover for each of countably many sets within
  `ε / 2^n`: COUNTABLE CHOICE (P5). Header: "countable subadditivity of the Lebesgue outer measure is not provable
  from set theory without countable choice (it is false in models where ℝ is a countable union of countable sets)".
- `lebesgue/interval.b4m`: `λ*([a, b]) = b - a`. The hard direction `>=` is a finite-subcover argument:
  `std/real/heine-borel.b4m` supplies compactness of `[a, b]` and `aLocalPropertyHoldsOnTheInterval`.
- `lebesgue/measurable.b4m`: open intervals (hence all open sets, countable unions of intervals) are Carathéodory
  measurable, so the Borel algebra is contained in it. The Lebesgue measure on ℝ is the restriction of `λ*` to the
  Borel algebra, a measure of ℝ by a model that discharges the axioms. The completion is deferred.
- `lebesgue/invariance.b4m`: translation invariance and scaling by `c` multiplies by `|c|`; the open ball of radius
  `r` has measure `2r` (a row in the GRH tables: `aDilatedBallHasTheVolumeScaledByThePowerOfTheDimension` is the
  n-dimensional form, wave 3).

The gauge route (b) is complementary, not a substitute: the queue keeps the Lebesgue entry and the gauge integral
is a second carrier of the abstract integral theory. The comparison theorem is a wave 4 file.

## 6. The swarm plan

Estimates are lines of `.b4m` including examples, taken from comparable files: `std/real/extended-nonnegative/sequence.b4m`
815, `.../division.b4m` 747, `std/series/geometric.b4m` 567, `std/real/sequence/series.b4m` 866,
`std/topology/uniform.b4m` 290, `std/real/metric/compact.b4m` 564, `std/topology/map.b4m` 1783,
`std/topology/compact.b4m` 2979, `std/real/vector/integral.b4m` 2622, `std/real/heine-borel.b4m` 2296,
`std/series/unconditional.b4m` 10325 (an outlier, it carries the whole family theory). A task is one agent's job
(a file or a file and its examples), built in a worktree, strict-checked, committed per green proof. The estimates
count proof lines, which run long in this system: expect the upper end.

| id | task | depends on | est. lines |
|---|---|---|---|
| T1 | P1 series of ℝ≥0∞ | extended-nonnegative/sequence | 1200-1800 |
| T2 | P2 supremum in ℝ≥0∞ | extended-nonnegative/sequence | 1000-1500 |
| T3 | P3 total product in ℝ≥0∞ | extended-nonnegative (and D2) | 700-1000 |
| T4 | P4 `SetSeq` builders and countable union | set/subsets, set | 800-1200 |
| T5 | P5 countable choice | choice (and D3) | 300-500 |
| T6 | M1 σ-algebras | T4 | 1000-1500 |
| T7 | M2 generated algebra and Dynkin | T6 | 1200-1800 |
| T8 | M3 measures | T1, T2, T6 | 2000-3000 |
| T9 | M4 measurable maps | T6, T2 | 1500-2500 |
| T10 | M5 step representations | T8, T9, T3 | 2500-3500 |
| T11 | M6 lower integral | T10, T2 | 1500-2500 |
| T12 | M7 monotone convergence, additivity, Fatou | T11, T9 | 3000-4500 (split: monotone convergence; additivity; Fatou and series) |
| T13 | M8 integrable maps | T12 | 2000-3000 |
| T14 | M9 dominated convergence | T13 | 800-1500 |
| T15 | M10 outer measures, Carathéodory | T8, T1, T2 | 2000-3000 |
| T16 | M11 Borel algebra | T7, topology, real/heine-borel | 600-1000 |
| T17 | M12 Lebesgue: outer, interval | T15, T5, T16 | 3000-4500 |
| T18 | M12 Lebesgue: measurability, invariance | T17 | 2000-3000 |
| T19 | M0 root, forwards, examples | all | 400-700 |

Parallelism: T1-T5 are independent and start together. T6-T7 can run beside T1-T5's end. After T8 and T9, T10-T14 are a
chain; T15-T18 can run beside T10-T14 once T8 lands. The critical path is T1/T2, T8, T10, T11, T12, T13, T14. The
whole is about 30000 lines, comparable to the determinant and Galois layers; a swarm of 6-8 agents, with the wave cycle
of `examples/grh-lean/2b4m/WAVES.md`.

Conventions every task obeys: bare names for the file's subject (an `ExtendedNonnegativeReal` file suffixes `Real`
for the reals it visits only if a name collides; a measure file writes `add` of ℝ≥0∞ bare and the visiting reals
with the suffix); no totalizing oper (every guarded oper gets `requires`; the sum and product on ℝ≥0∞ are the
admissible total cases, D2); a primitive's axioms are exercised by `examples.b4m`; no history in file text; `intheory`
for each theorem; strict check before commit.

## 7. Decisions for the user

Theory axioms (the σ-algebra laws, countable additivity, `measure(EMPTY_SET) = ZERO`, the `SetSeq` constructors) are
the ordinary content of a std theory and are not decisions. The items below are the ones new in kind.

**D1. Departure from the precedent: objects instead of a model per instance.** The design follows topology. Its limit
is that restriction, density, translates and sections of a product are measures built inside an argument, which a
module-level model reaches only at fixed measures (section 1). The alternative departs from precedent: a sort
`Measure` and a sort `SigmaAlgebra` whose elements carry their data, with `measureOf(mu, A) requires
isMeasurable(algebraOf(mu), A)` (the matrix convention of QUEUE.md), so measures are quantified and two measures on one
carrier need no model. Recommendation: stay with the theory and the model per instance, since every wave 2 statement is
at one measure, and take the objects only if wave 3 (Bochner, product, Fubini, Haar) shows the pair-of-predicates idiom
too heavy; the Haar and product files are where that would be decided, and the wave 2 statements transfer to objects
through a model that maps the predicate to `isMeasurable(algebraOf(mu), ·)` at a fixed `mu`.

**D2. The product `0 * ∞ = 0` on ℝ≥0∞ (task T3), and the total series sum and supremum.** This totalizes a function.
`mul` is guarded away from `INFINITY`. The convention is the universal measure-theory convention (it makes the integral
of an indicator `c * measure A` right when `measure A = ∞` and `c = 0`), so it passes the "literature writes the total
value" test. Recommendation: yes, as a NEW oper, leaving the guarded `mul` untouched. `seriesSum` and the supremum are
total by the same test (a series of nonnegative terms always has a value in [0, ∞]); the supremum is stated as a
relation `isSupremum(a, spec)` with the oper defined where existence is automatic (the lower integral), so `sup ∅` is
never written.

**D3. Countable choice (task T5).** Needed once, for the countable subadditivity of the Lebesgue outer measure; the
weakest form is countable choice, and `std/choice.b4m` states only the full axioms. Recommendation: derive countable
choice as a theorem from `aChosenElementIsAMember` in `std/choice/countable.b4m` (no new axiom) and cite it from
`lebesgue/outer.b4m` with the header the conventions require (countable subadditivity of the outer measure is not
provable without it). The choice-free gauge route is the user's separate direction for a different integral and does
not replace this one.

**D4. The signed integral is guarded by integrability** (the queue's "integrable guard"): the total value `0` for a
non-integrable function is not written by the literature. Recommendation: guarded, as the Riemann `integral(f, a, b)
requires isIntegrableOn` already is. Listed because it is a totalization question; no action needed unless the user
disagrees.

Everything else in this document is a design choice inside precedent: the carrier of ℝ is the model onto
`Real`/`RealSet` as `RealSetsAreATopology` does, the Lebesgue measure is restricted to the Borel algebra with no
completion, and the work is about 30000 lines in 19 tasks, the first release being T1-T14 (the integral for an abstract
measure) and the second T15-T18 (the Lebesgue measure).
