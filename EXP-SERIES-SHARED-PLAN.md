# Sharing the exponential series between ℝ and ℂ

**Status: PLANNED, not built.** User direction 2026-12-08, on branch `exp-series-shared`. The
engine prerequisite — a `model` mapping binding the NAME it is written at, so two aliases of
`real.Real` can play two roles — landed in `692a6b2`.

## The ruling this carries out

ℂ's `exp` MODELS ℝ's `exp` directly (user, 2026-12-04): a deliberate exception to
never-model-ℂ-off-ℝ, earned because `Σ zⁿ/n!` is the same series at both carriers with the same
convergence argument and the same Cauchy-product proof of `exp(a+b) = exp(a)exp(b)`. Nothing in
that development reads an order on the VALUES — the order lives on the MAGNITUDES, which stay in
ℝ at both carriers.

The boundary of the exception is the boundary of this plan: anything comparing values stays
per-carrier under the ordinary rule.

## Why this is dangerous, and what the branch protects

`std/real/exp-series.b4m` (5,326 lines, 49 theorems) and
`std/real/sequence/series/cauchy-product.b4m` (7,412 lines, 32 theorems) are the foundation
under `exp.b4m`'s five retired axioms, `exp-continuity.b4m`, `log` as an implicit definition,
`pow`, the p-series, and the L-series. A regression here is a regression in GRH step 4. Every
commit on this branch keeps `check std --library` at 3519 and `aata` at 506; the branch merges
only when both do and the ℂ side proves something it could not before.

## What was MEASURED, not assumed

Every theorem in both files was classified by what its order comparisons are READ ON. The
first pass counted 735 "bare value" comparisons in the Cauchy product — a grep artefact (it
caught only un-nested `abs`). Reclassified by head symbol:

| compared term's head | count | role |
|---|---|---|
| `abs(…)` | 579 | magnitude — ℝ at both carriers |
| ℕ indices (`j`, `thr`, `n`, `succ`, `peano.add`) | ~230 | threshold — ℕ |
| `mul(…)` of bounds, `ep`, `x`, `y` | ~150 | ε / bound arithmetic — ℝ |
| `sumUpTo(mags, …)`, `term(mags, …)` | 8 | the MAGNITUDE SERIES — ℝ |
| a value-role term | **0** | — |

The one value×value product in the whole file is `crossTerm(a, b, j, k) = mul(term(a, j),
term(b, k))`. Every other `mul` multiplies bounds. **The Cauchy product is a theory about an
abstract `Value` with `abs : Value → Real`** — your ruling's exact boundary — and
`std/real/normed-series.b4m` IS that theory, lacking only `mul` on `Value` and
`abs(mul(a, b)) = mul(abs(a), abs(b))`.

`std/real/binomial.b4m`: 58 order mentions, ALL on ℕ indices inside the fold (`n`, `c`, `k`).
Pure algebra; shares.

`std/real/exp-series.b4m` splits in two, and the split is the plan's spine:

**Shares** — reads no order on values, or only on `|x|`:
- `expSeries` / `theExponentialSeriesHasItsTerms`, `exp` / `theExponentialIsItsSeriesTotal`
- `theExponentialAtZeroIsOne`, `theFirstTermIsOne`, `theFirstPartialSumIsOne`, the factorial
  and power bookkeeping
- `theExponentialIsMultiplicative` — measured dependency surface: `cauchy.mertensTheorem`,
  `theMagnitudesAreTheTermsAtTheMagnitude`, `theExponentialSeriesIsAlwaysSummable`,
  `series.theTotalIsSummedTo`, `theDiagonalIsTheSumSeriesTerm`. **Zero value-order reads.**
- `theExponentialSeriesIsSummableAtEveryReal` — and this is the finding that makes the plan
  cheap: the ℝ proof ALREADY handles sign by "the magnitude series is the exponential series at
  `|x|`, summable by the nonnegative case, then `absoluteConvergenceImpliesConvergence`". That
  is precisely the shape ℂ needs. The value-order reads live inside the `x ≥ 0` sub-case
  (`theExponentialSeriesIsSummable`, the tail/ratio bounds, `theTermIsNonnegative`), which on ℂ
  is not re-proved at all — it is the REAL series at `|z|`, cited.

**Stays ℝ-only** — true of ℝ by its statement, false or meaningless on ℂ:
`theExponentialIsPositive`, `theExponentialIsStrictlyMonotone`, `theExponentialIsInjective`,
`theExponentialDominatesOnePlusTheBase`, `theExponentialExceedsOneOnThePositives`,
`theExponentialIsAtLeastOneOnTheNonnegatives`, `theTwoSidedTailBound`,
`theExponentialAtTheNegationIsTheReciprocal` (the latter two by their proofs; the statements
might transfer later but nothing needs them to).

Consumers confirm the split: `exp.b4m` cites `theExponentialAtZeroIsOne` (expZero),
`theExponentialIsMultiplicative` (expAdd) and `theExponentialIsPositive` (expIsPositive) —
two shared, one ℝ-only, exactly as classified.

## The architecture

Three layers, each a model of the one above, no file moving and no proof rewritten except
where the rewrite IS the sharing.

```
std/real/normed-series.b4m                 abstract: Value, add, abs : Value -> Real
   + mul on Value, abs(mul) = mul(abs)      (extend in place; both carriers already model it)
        ^
std/real/sequence/series/cauchy-product.b4m   RE-ROOTED on the abstract layer
        ^                                   (its 32 theorems become theorems of Value)
std/real/exp-series.b4m                    SPLIT: shared core on Value / ℝ-only growth on Real
        ^                        ^
   model: Value = Real      model: Value = Complex
   std/real/exp.b4m         std/complex/exp.b4m  (cexp becomes the series total;
   (unchanged surface)       Euler's formula becomes a THEOREM)
```

**The two-roles trick is what makes the re-root a vocabulary change.** Today
`cauchy-product.b4m` has ONE `sort Real = real.Real` playing both the value role (`term`,
`sumUpTo`, `crossTerm`) and the magnitude role (`abs`, `magSumUpTo`, every `ep`). Re-rooting
means: `sort Value = normed_series.Value` for the first, `sort Real = real.Real` for the second,
and the engine now keeps them apart under a model. Under `Value = Real` both collapse to one
Index and every existing proof is unchanged — that is the regression guard. Under
`Value = Complex` only the value role moves.

## Phases — bottom-up, each independently green

**0. The probe — DONE, and the engine accepts the shape.** `aRowIsItsFactorTimesAPartialSum`
(the smallest Cauchy-product theorem that exercises `crossTerm`, with two `polynomial(real)`
steps) copied byte-faithfully into a two-role file — `sort Value = real.Real` for what the series
carries, the magnitude role untouched — and transferred to ℂ:
`OK: 1234 declarations, 1 theorems proven`, resting on `complex.b4m`'s ring axioms and
`complex/sequence/series.b4m`'s fold axioms (not ℝ's); dropping any one `<-` fails it.

What it took, and what it did NOT take:
- **The model block must span EVERY namespace the re-proof reaches** — `src`, `real` AND
  `series` — because a transfer re-proves the source body, and `polynomial(real)`'s certificate
  cites `real.mulZeroRight` while the proof's own steps cite `import(series)
  aPartialSumAppendsTheNextTerm`. A `:` at the alias is not enough; the axioms of each reached
  namespace need their `<-`. `2b4m debug model <file> <M>` lists exactly what is missing, per
  namespace ("45 undischarged (<-): …").
- It did NOT need `field` or `ring` even though `real.mulZeroRight` is proved by
  `model(RealField) field.mulZeroRight` by `model(FieldIsRing) ring.mulZeroRight`: once
  `real.*`'s ring axioms are discharged the composed chain resolves them there. Composed models
  (depth 2 and 3, sibling model-step in the same proof, definition blocks in the inner layer)
  were all tested in isolation and all work — none was the obstacle.
- The minimal block is 12 `real.*` lines + 12 `series.*` lines. `recip`/`fieldInverse`/
  `oneNotZero` are not needed for the algebraic half.
- NOT the ℂ-from-ℝ circularity: mapping `real.Real` onto a fresh sort `T` with no ℝ inside
  behaves identically, so `re`/`im`/`fromReal` are not in play for this half. They WILL be for
  the ℂ bridge lemma in phase 4, which is where that hazard has to be watched.

The fixture lives at `tests/cases/model/alias/model_alias_two_roles_series.b4m`.

**1. Extend `normed-series.b4m` with multiplication — DONE.** `Value` is now a commutative
ring with a multiplicative magnitude: `ONE`, `mul`, `neg`, and `sub` as a DEFINITION block (the
same clause ℝ, ℂ and ℚ declare, so a carrier discharges it arm-for-arm with
`normed_series.sub <- real.sub`); the ring axioms spelled exactly as `std/ring.b4m` spells them
(left identity and inverse, both distributive laws) plus `mulIsCommutative` and `mulOneLeft`;
`theMagnitudeIsNonnegative`, `theMagnitudeOfAProductIsTheProductOfTheMagnitudes`,
`theDistanceIsTheMagnitudeOfTheDifference`. `theZeroIsAdditivelyNeutral` is gone — it was
`addZeroRight`, which now transfers. `std/ring.b4m` is modelled onto `Value` (`AValueIsARing`)
and the derived laws `polynomial(normed_series)` cites BY NAME — `addZeroRight`, `addNegRight`,
`mulZeroLeft/Right`, `negAdd`, `negZero`, `negNeg`, `mulNegLeft/Right`, `addLeftSwap`,
`aSelfDifferenceIsZero` — are one-line transfers, with `mulOneRight` and `mulLeftSwap` derived
(ring does not assume commutative `mul`). This is exactly `std/field.b4m`'s shim pattern, and
it is what phase 2's `polynomial(normed_series)` steps resolve against. Discharged by ℝ and ℂ in
`ARealSeriesIsNormed` / `AComplexSeriesIsNormed`; each carrier adds one theorem,
`theDistanceIsTheMagnitudeOfTheDifference` (reflexivity through its `dist` define). `--library`
3519 → 3537, suite 235/235, aata 506.

Two things learned here that phase 2 inherits: `polynomial(T)` needs the WHOLE ring-lemma
vocabulary in T's namespace (`src/Accelerants/polycanon.zig` is the list) and needs `sub` to be
a definition block, since it cites the clause as `definition{sub}{0}`; and a `model` block counts
as "the first proof" for `--library`'s header rule, so it must sit BELOW every axiom of its file.

**2. Re-root `cauchy-product.b4m` — DONE** (`5584f3f`, `1e91550`). The file moved to
`std/real/normed-series/cauchy-product.b4m` and is a theory over `Value`: every series, fold and
cross term in `Value`, every bound, ε and magnitude partial sum in `Real`. All 32 theorems carry
over as the same proofs with the roles spelled apart; 35 theorems with 3 helper lemmas.
`OK: 1891 declarations, 35 theorems proven`.

What changed shape, and why:
- **The absolute-convergence hypothesis is a REAL SEQUENCE, not a companion series.** A
  companion `mags: Series` with `term(mags, i) = abs(term(a, i))` would be a series over `Real`,
  and the abstract layer has one `Series` sort, over `Value`. Mertens now takes
  `mags: sequence.Seq` with `at(mags, k) = magSumUpTo(a, k)` converging to `mtot`. Two lemmas
  read it — `aConvergentRealSequenceHasSmallLateGaps` (a convergent real sequence is Cauchy) and
  `theMagnitudeSumsAreAtMostTheirLimit` (the fold is nondecreasing) — replacing the three
  `series_convergence.*` facts the ℝ file cited.
- **The uniform bound on the shifted tails is re-proved** through the real sequence
  `k ↦ |B_k − B|`, built by ℝ's `sequenceFromSpec`, shown to converge to zero from the normed
  layer's ε–N meaning of convergence, then bounded by ℝ's `aConvergentSequenceIsBounded`. The
  old proof applied that ℝ theorem to the `Value` partial-sum sequence directly.
- **`normed-series.b4m` gained three obligations** — `theMeaningOfConvergence` (ε–N, in
  `abs(sub(…))` form, which both carriers state verbatim once ℂ's `dist` macro expands),
  `sequenceFromSpec` and `seriesFromSpec` for its own `Seq`/`Series` — discharged from each
  carrier's limit and sequence theories exactly as `abstract_series` already is. Plus
  `theMagnitudeFoldIsNondecreasing`, `theMagnitudeFoldIsMonotone`, `theMagnitudeIsNeverBelowZero`.
- **ℝ's file at the old path is thin**: the six folds re-declared over `Real` with their 14
  recursion axioms, one model block `ARealSeriesHasACauchyProduct` (repeating
  `ARealSeriesIsNormed` line for line — a model is one overlay and cannot borrow another block's
  discharges), and `mertensTheorem` restated in the companion-series form through
  `theMagnitudeFoldIsTheCompanionsPartialSum`. `exp-series.b4m` is byte-for-byte untouched.
- **A carrier re-declares the folds.** Confirmed by the phase-0 fixture and again here: a
  transferred proof needs a target for every symbol it reaches, and the folds are the abstract
  theory's own. Fourteen axioms per carrier is the price; the proofs are not repeated.

Lessons that will recur in phase 3:
- **The checker is the role auditor.** Rename the Real role out of the way first
  (`edit rename ZERO REAL_ZERO`, keeping the file green), rewrite the header, then let
  `check --fast` name each mismatched site; batch the fixes as line-range `sed`/`perl`
  substitutions anchored on the theorem (`rng`/`lnum` helpers computed at run time) and
  re-check. ~25 rounds for 7,000 lines. Multi-line formulas need `perl -0` patterns; a
  single-line `sed` silently misses them.
- **Hoisted ℝ identities split by role.** A hoist like `forall x, t, y: Real;
  sub(add(x, t), y) = add(sub(x, y), t)` was used on BOTH roles; it needs a `Value` twin
  (`aTermMovesOutOfADifference`, a lemma, since a hoist is flat and the proof needs blocks).
- **A discharge of the wrong SHAPE is accepted at the block and fails at the first transfer.**
  `theMagnitudeIsNonnegative <- real_abs.absIsNonnegative` (`0 <= |a|` vs `not (|a| < 0)`) sat
  green through phase 1 and broke when `theMagnitudeIsNeverBelowZero` transferred.
  `absIsAtLeastZero` now carries the at-most form; check a `<-` target's statement, not its name.
- **`--fast` cannot verify a file whose model discharges a definition block on ℂ.**
  `check --fast std/complex/sequence/series.b4m` fails with `'sub' has no stated formula`
  while the plain check passes; ℝ's identical block passes both. Recorded in PAINPOINTS; the
  plain check is the gate, and `edit` operations on that file report "kept despite the failing
  check" for every edit.

The phase-3 gap this exposed: `exp`'s terms are `mul(power(x, i), recip(toReal(factorial(i))))`
— a `Value` raised to a power, SCALED BY A REAL. The abstract core needs `power: Value × Nat →
Value` (ℝ `real_units.power`, ℂ `polar.power`, both with the same two recursion axioms) AND a
real scaling `scale: Real × Value → Value` with the ℝ-algebra laws and `|scale(r, z)| =
|r|·|z|` (ℝ: `real.mul`; ℂ: `mul(fromReal(r), z)`, discharged from `fromReal`'s homomorphism
axioms). The binomial theorem the diagonal identity uses (`std/real/binomial.b4m`, ℕ-scaling)
is ℝ-specific and would need the same treatment over `Value`. Phase 3 is therefore larger than
"two inductions"; see the open question at the end.

**3. Split `exp-series.b4m` — DONE** (`c33df12`, `4dfa4e5`, `dd84906`). Three layers under
the user's ruling that the carrier is spelled `Real` and ℝ substitutes to ℂ (`sort Real =
normed_series.Value`; the fixed ℝ is `Magnitude`):
- `std/ring/commutative.b4m` (commutative ring with unit, the `polynomial` vocabulary surfaced
  once) and `std/ring/binomial.b4m` (the binomial theorem re-rooted there, with `natEmbed`,
  `scale`, `power` as its own folds). `std/real/binomial.b4m` is ℝ's thin instance.
- `std/real/scale.b4m`: the ℝ-action `scale(z, c)` on the normed carrier, six laws, scalar
  second so ℝ's `mul(power(x, i), recip(f))` IS the scaled form. `normed-series.b4m` gained
  `power`, `theMagnitudeOfOneIsOne`, `aSummableSeriesHasOneTotal`, finite support and
  eventually-constant convergence.
- `std/real/exp-series/nonnegative.b4m`: the REAL series and everything about it that does not
  mention `exp` (33 theorems, text unchanged). `std/real/normed-series/exp.b4m`: the shared core
  (14 theorems: existence, summability through the magnitude bridge to the real series at `|x|`,
  `exp` as the total, `exp(0) = 1`, the binomial diagonal through the model of
  `std/ring/binomial.b4m`, multiplicativity by the abstract Mertens). `std/real/exp-series.b4m`:
  `exp` as the sum, the model `TheRealExponential`, four transfers, the growth theorems.
  `std/real/exp.b4m` and every other consumer untouched.

Caught: a `<-` discharge is instantiated in the SOURCE's binder order (PAINPOINTS 46 again, by
position rather than shape). Measured: `polynomial` cannot cancel `T + neg(T)` when `T` is an
opaque application; state such identities at variables and specialize (the corpus already does).

**4. ℂ's `exp` as the series total — DONE** (`5e10c6f`, `71bf002`). In a NEW file,
`std/complex/exp-series.b4m`, not in `complex/exp.b4m`: the plan's premise that the Euler
`cexp` had no consumer was wrong INSIDE that file — its complex powers rest on `|cexp(z)| =
exp(re z)` and `cexp(fromReal r) = fromReal(exp r)`, which the Euler form gives and the series
form cannot without Euler's formula (phase 5). So the two coexist: `complex/exp.b4m` keeps
`cexp` (Euler) and `pow`; `complex/exp-series.b4m` has the SERIES exponential `exp`, an
IMPLICIT DEFINITION (the total of `expSeries(z)`; existence = the shared summability theorem
transferred, uniqueness = a series has one total), with `exp(0) = 1`, `exp(z + w) =
exp(z)·exp(w)` and `exp(fromReal(r)) = fromReal(exp(r))`. What ℂ supplies the model: the real
scaling `mul(z, fromReal(c))` and its six laws, `natEmbed`/`natScale` as definitions, the
binomial and Cauchy-product folds (re-declared, 18 axioms), `theModulusOfARealIsItsAbsoluteValue`.
22 theorems. The bridge lemma the plan named is `theMagnitudeOfATermIsTheTermAtTheMagnitude`
in the core, proved once for every carrier.

**5. Euler's formula as a theorem** — `cexp(it) = cos t + i sin t`. NOT in this branch's scope:
`sin`/`cos` are ADJOINED on ℝ (`trig.b4m`, four axioms), not series, so there is nothing to
compare term-by-term. The ruling named this as the expected follow-on (trig as power series,
then Euler by term matching). Record it; do not start it here.

## Risks, in the order they would bite

1. **The engine refuses the two-role shape on a real file.** Mitigated by phase 0; this is why
   it is first. The three fixture tests pass, but a 7,000-line file with 39 imports is a
   different animal from a 20-line fixture.
2. **Guard obligations on the re-rooted Cauchy product.** `real.div` appears 246 times in
   `cauchy-product.b4m` (`real.nonzero` 31 times) — all on BOUNDS, so they stay ℝ and should be
   untouched, but a guard that today is met by an ℝ fact about a value-role term would need its
   `Value` twin. Count them in phase 2 before starting.
3. **`std` relies on alias→root transfer by Index** (`ring_poly.R: F` with theorems over
   `ring.Ring`). The new lexical rule permits it (the root is not overloaded, only not shadowed)
   and nothing in `std` changed — but phase 2 is the first time a real file is written AGAINST
   the new semantics rather than merely surviving them. Watch for a transfer that used to go
   through by Index and now stops at a sibling.
4. **The `x ≥ 0` sub-case leaks value order into the shared file.** It must not: on ℂ that case
   is the REAL series at `|z|`, cited. If re-rooting drags `theTermIsNonnegative` and friends
   into `Value`, the split in phase 3 is wrong — those belong on the ℝ-only side.
5. **Mertens on ℂ needs `|mags|`-side facts the ℂ series layer lacks.** Measured against the
   39 imports: every `real.*` fact is about ℝ bounds (stays), every `real_abs.*` fact has a
   `complex_modulus` twin (`absMul`, `triangleInequality`, `absNonneg`, `absOfZeroIsZero`,
   `theModulusOfANonnegativeRealIsItself` — all present). The `series_convergence.*` facts
   (`theMagnitudeFoldIsTheCompanionsPartialSum`, `aSummableSeriesHasSmallLateGaps`,
   `thePartialSumsOfANonnegativeSeriesAreAtMostItsTotal`) are about the MAGNITUDE series, hence
   ℝ, hence cited as-is. Expected clean, but phase 2 is where it is confirmed.

## What this does NOT do

- Does not touch `exp.b4m`'s surface, `exp-continuity.b4m`, `log`, `pow`, the p-series, or the
  L-series. Their imports resolve to the same names; the ℝ model collapses to today's Indexes.
- Does not make `sin`/`cos` series (phase 5, out of scope).
- Does not share the growth theorems — they are ℝ's, by their statements.
- Does not touch `cauchy-product.b4m`'s PROOFS beyond the vocabulary re-root. If a proof needs
  rewriting to share, that is a finding, not a task: record it and ask.

## Lessons already paid for, so they are not paid twice

- A grep for order mentions measures SPELLING, not ROLE. `abs(…)` nested inside `mul(…)` or
  `sub(…)` is invisible to a pattern on the first argument. Classify by head symbol.
- A `model` mapping keyed by Index cannot separate two aliases of one origin; by name alone or
  by file it breaks composed chains. The key is `(namespace, name)`, and the alias edge
  (`IdentKV.Done.via`) must be RECORDED at publish, not found by scanning — a forward scan sees
  only what is already fetched, and fetch order is scheduling, not content.
- "This theorem reads value order so it cannot share" is wrong when the value-order read is
  inside a sub-case that the other carrier does not take. Check what the ALL-INPUTS theorem
  actually cites before classifying.

## Open question for phase 3 (2026-12-08)

`exp`'s terms are `mul(power(x, i), recip(toReal(factorial(i))))`: a `Value` to a ℕ power,
scaled by a REAL. Re-rooting `exp-series.b4m` therefore needs, on the abstract layer:

1. `power: Value × Nat → Value` with the two recursion axioms (ℝ: `real_units.power`, ℂ:
   `polar.power` — both already shaped `power(z, 0) = ONE`, `power(z, succ n) = mul(power(z, n), z)`,
   to be confirmed).
2. `scale: Real × Value → Value`, an ℝ-ALGEBRA structure: `scale(1, z) = z`,
   `scale(r, scale(s, z)) = scale(r·s, z)`, `scale(r, mul(z, w)) = mul(scale(r, z), w)`,
   distribution over `add` both ways, and `|scale(r, z)| = |r|·|z|`. ℝ discharges with
   `real.mul`; ℂ with `mul(fromReal(r), z)`, each law one line from `fromReal`'s homomorphism
   axioms and `absMul`.
3. The BINOMIAL THEOREM over `Value`. `std/real/binomial.b4m` is ℝ-specific (its coefficients
   enter by ℕ-scaling, its one `toReal` fact is ℝ's) but uses no order — it is commutative-ring
   algebra. Either re-root it the way the Cauchy product was (a `std/ring/binomial.b4m` or a
   `Value` version, with ℝ as a thin instance re-declaring its three folds), or re-prove the
   diagonal identity directly over `Value` in the core.

Then the shared core (`expSeries`, `exp` as the total, summability at every point through the
magnitude bridge to the REAL series at `|z|`, `exp(0) = 1`, `exp(a+b) = exp(a)exp(b)`) is a
`Value` theory, and ℝ/ℂ each model it. The growth theorems (positivity, monotonicity,
injectivity, the `1 + x` bound) stay on ℝ.

Decisions needed: (a) `scale` as above, or `fromReal: Real → Value` as the primitive (ℝ then
needs an identity operation it does not have); (b) binomial re-rooted as its own abstract file
or inlined; (c) whether `std/real/exp-series.b4m` is re-rooted in place with the growth
theorems moved out, or a new core file is cut out of it. The plan's own preference is (c) =
whichever leaves `exp.b4m`'s imports untouched.

## Phase 6 — the two-role rebuild (DONE 2026-12-09)

The abstract-carrier architecture of phases 1–4 was REJECTED by the user on 2026-12-08: "i wanted
exp to be defined over R, and to substitute C over that carrier"; "we shouldn't have an 'abstract
carrier' we should just have R"; "real/exp.b4m should have its own alias of Real, that is what
gets overloaded when we use the formulae for Complex, and it should also have a secondary alias
of Real for epsilons." Phase 6 rebuilt the branch to that shape. Nothing of phases 1–4's
mathematics was lost — the theorem texts moved; the carrier's axioms became an interface of
aliases.

### The shape

A TWO-ROLE FILE is an ordinary ℝ file that spells `real.Real` under two names: `Real` for the
values a series takes, `Magnitude` for the epsilons, bounds and sizes. Every value-role
operation and fact a proof cites is the file's OWN spelling — an alias (`oper add = real.add`,
`fact theTriangleInequality = real_abs.triangleInequality`) or the file's own declaration —
and the magnitude role is spelled through `real`'s names. A model that names the value
spellings (`absolute.Real: Complex`, `absolute.theTriangleInequality <- complex_modulus.
triangleInequality`, …) carries every theorem to ℂ with the magnitudes still real. ℝ needs no
model: the file IS ℝ's.

| file | role |
|---|---|
| `std/real/sequence/series/absolute.b4m` | the normed layer's theorems over ℝ in two roles; `magSumUpTo`; the interface every two-role file shares |
| `std/real/sequence/series/cauchy-product.b4m` | the Cauchy product and Mertens, on absolute.b4m's spellings |
| `std/real/exp.b4m` | the series, `exp` as an implicit definition, `exp(0) = 1`, multiplicativity, ℝ's order bounds; `scale`/`natEmbed`/`natScale` as spellings of ℝ's product and scaling.b4m |
| `std/real/exp/summable.b4m` | the magnitude half (was exp-series/nonnegative.b4m) |
| `std/real/exp/analytic.b4m` | `log`, `pow`, `e` (was exp.b4m) |
| `std/real/exp/continuity.b4m` | continuity (was exp-continuity.b4m) |
| `std/complex/exp.b4m` | ℂ's series `exp` by ONE model of the three two-role files, plus `cexp` and `pow` |

Gone: `std/real/normed-series.b4m`, `normed-series/cauchy-product.b4m`, `normed-series/exp.b4m`,
`std/real/exp-series.b4m`, `std/real/scale.b4m`, `std/real/binomial.b4m`,
`std/complex/exp-series.b4m`, the thin ℝ Cauchy-product instance.

### What the engine needed, each landed with a fixture

- A model maps exactly the SPELLINGS its block writes (`5548de3`): facts too; no Index
  fallback; aliases follow the name they alias; the root stays unless named. The Index-only
  sites read the root spelling; composition resolves targets by their written spelling.
  Six std blocks had leaned on the fallback and now name the root.
- A `<-` at a FACT ALIAS discharges it whatever its origin's kind (`004bd89`) — the two-role
  interface is aliases of ℝ THEOREMS.
- An alias of a DEFINITION SYMBOL carries the origin's clauses under its own spelling
  (`f4eb583`) — `oper sub = real.sub` is ℝ's `sub`, so the metric facts stated with it still
  match, and `polynomial` and `[by definition(0) sub]` cite the clause in the alias's spelling;
  a model discharges it arm for arm at the alias.
- An `instantiation` of a schema the model discharges instantiates the DISCHARGING schema as
  an ordinary universe instance (`74be08d`) — the aliased schema's parameters are spelled at
  the root, which the model leaves alone.

### Rules that fell out, now in GUIDE.md / std-guide

- NAME THE ROOT when modelling a theory; name an alias alone only for the two-roles trick.
- A two-role file's value role routes EVERY reach into another file through its own aliases;
  `polynomial(<two-role import>)` so the certificate cites the aliased ring laws.
- ℝ's helper facts a two-role file needs live in ℝ files and are aliased, never restated.

Gates at the end: `check std --library` 215 files, 3591 theorems (3607 before — the retired
shims and thin restatements); `check aata` 506; suite 235/235. Phase 5 (Euler's formula
unifying `exp` with `cexp`) remains out of scope.

## Phase 5 — Euler's formula (APPROVED 2026-12-09, not started)

**The executable version of this section — verified against the files, with four corrections the
sketch below does not carry — is `~/.claude/plans/mighty-whistling-shannon.md`.** Read that one
before starting. The corrections: summability cannot use `theRatioTest` on the alternating series
(use absolute convergence, and ratio-test the BUILT magnitude series instead); `conjAdd`,
`power(i, n)` and an exported powers-of-a-negation fact are all absent and must be stated;
`completeness` is least-upper-bound only, so π is an initial-segment supremum rather than a
minimum; and stage 0 spikes the even/odd split in `drafts/` first.

**The obstacle that decides the shape.** `std/real/trig.b4m` adjoins `sin`, `cos`, `pi` with
seven axioms (values at 0, the two addition formulas, Pythagoras, the values at π). They do NOT
determine the functions: for any odd `k`, `cos(kt), sin(kt)` satisfies all seven. So
`exp(i·t) = cis(t)` is not a theorem of the current trig file. Same disease the old `exp` axioms
had; same cure: construct the functions, retire the axioms.

**The route.** Euler's formula is a series rearrangement: split `exp(i·t)` into even and odd
indices, `i^(2k) = (−1)^k` makes the halves `Σ (−1)^k t^(2k)/(2k)!` and `i·Σ (−1)^k t^(2k+1)/(2k+1)!`.
With `cos`/`sin` DEFINED as those series the old axioms fall out: addition formulas = re/im parts
of `exp(i(a+b)) = exp(ia)·exp(ib)` (already proved on the branch); Pythagoras =
`exp(it)·exp(−it) = exp(0) = 1` with `exp(−it) = conj(exp(it))`; values at 0 = first terms. Only π
is new: `pi/2` := least positive zero of `cos` — needs `cos 0 = 1`, `cos 2 < 0` (series tail
bound), continuity of `cos`, IVT (`std/real/continuity/intermediate-value.b4m`), least-zero via
`completeness`. `cos π = −1`, `sin π = 0` then follow from double angles at `π/2`.

**Stages, each committed green:**
1. `trig.b4m` as a construction: `sinSeries`, `cosSeries` summable by `ratio.theRatioTest`
   (terms dominated by the exponential's), `sin`/`cos` implicit definitions exactly like `exp`.
   Keep the seven axioms for this commit so nothing downstream moves.
2. Two series lemmas ℝ lacks: (a) a summable series is the sum of its even and odd subseries
   (the real work of the phase — index bookkeeping); (b) conjugation passes through a convergent
   complex series.
3. Euler in `std/complex/exp.b4m`: `exp(fromReal(a) + i·b) = fromReal(exp a)·cis(b)`, hence
   `cexp = exp`; complex powers rest on the series `exp`; `cexp` goes.
4. Addition formulas, Pythagoras, values at 0 become theorems; five axioms retired.
5. π defined as above; `cosPi`, `sinPi` proved; last two axioms retired. `trig.b4m` has zero
   axioms, as `exp` does today.

**Sizing.** Stages 1, 3, 4: a day each on the `exp` pattern. Stage 2: a few hundred lines,
uncertain. Stage 5: a real-analysis argument about the size of `exp/continuity.b4m`. No engine
work foreseen. **Not** doing: axiomatizing the series expansions (definition-in-disguise, and π
stays adjoined).

**Consumers to keep green:** `std/complex/polar.b4m` (cis, DeMoivre, roots of unity use
`cosPi`/`sinPi`/`twoPi`), `std/complex/exp.b4m` (`cexp`, `pow`), `std/theories/dirichlet/lseries.b4m`
(`complex_exp.pow`, `aComplexPowerIsNonzero`).

## Phase 5 progress — stages 1 through 4 DELIVERED, stage 5 (π) is the only gap

Stages 1–4 are built, green and committed. `check std --library` and `check aata` have exactly
ONE remaining error across the whole corpus — `twoPi` unresolved in `std/complex/polar.b4m` —
and the suite's 10 failures are all that same reference. Nothing else regressed.

### What landed

| stage | result |
|---|---|
| 1 | `peano/parity.evenForm`; `complex/i-powers.b4m`'s three powers-of-`i` facts; one export |
| 2 | `sin`/`cos` CONSTRUCTED off sparse series in `std/real/trig.b4m`; the seven axioms gone |
| 3 | `theImaginaryExponentialIsCosinePlusISine` — EULER, termwise then at the totals; `cexp` collapsed to `oper cexp = exp` |
| 4 | `std/real/trig/addition.b4m` — `cosAdd`, `sinAdd`, `pythagorean` re-exported |

Also `cosZero`/`sinZero` as theorems, and `cos` even / `sin` odd (`cosNeg`/`sinNeg`), which
`pythagorean` needs.

### The infrastructure Euler turned out to need (none of it in the plan)

The plan said stage 3 would be "the easy one". The termwise identity was; carrying it to the
totals was not, because ℂ's limit and series layers had no algebra at all:

- `complex/sequence/limit.b4m`: `theDistanceBetweenSumsIsAtMostTheSumOfDistances` and
  `aPointwiseSumConvergesToTheSum` (the ε/2 sum rule); then
  `theDistanceBetweenMultiplesScalesByTheModulus` and `aUnitMultipleConvergesToTheMultiple`.
  The unit restriction is deliberate: a general factor needs ε/|c| plus a `c = 0` branch, and
  the only consumer is Euler, where the factor is `i`.
- `complex/sequence/series.b4m`: the same two at series level, plus
  `aSeriesWithPrescribedTermsExists` taking a TERM FUNCTION.
- `complex/modulus.b4m`: `|i| = 1`, which is what makes multiplication by `i` an isometry.
- The ℝ twins could not serve: the series Euler combines are COMPLEX.

### THE STRUCTURAL FINDING: `power` was in the wrong file, and it was a cycle

`polar.b4m` declared `oper power(z, n)` — ℂ's natural powers — and `complex/exp.b4m` needs
`power`, while `polar.b4m`'s addition formulas now come FROM Euler in `exp.b4m`. So `polar`
sat both above and below `exp`.

Fixed by moving the operation to a new `std/complex/power.b4m` with what multiplication alone
proves (`powerOfOne`, `theModulusOfAPowerIsThePowerOfTheModulus`, `re`/`im` of `ONE`, and
`reOfImaginaryTerm`/`imOfImaginaryTerm`); DeMoivre and the roots of unity read `cis` and stayed.
`polar.b4m` aliases the nine names it re-exports. That is also why Euler is STATED AGAINST
`cos`/`sin` and not against `polar.cis`, and why `cosAdd` lives in a new file above `exp.b4m`
rather than in `trig.b4m`: `trig.b4m` sits below ℂ and cannot cite ℂ's exponential.

### Two plan corrections worth keeping

- **`conjAdd` is not needed, and neither is any conjugation.** `pythagorean` comes from
  `exp(it)·exp(−it) = exp(0) = 1` with `cos` even and `sin` odd — the plan already said this;
  what it did not say is that cos/sin PARITY then has to be proved, which is five facts off
  the series (`theExponentialSeriesAtANegationAlternates`, the even/odd powers of −1, the two
  termwise parity lemmas, then `cosNeg`/`sinNeg`).
- **The sparse shape paid off exactly as designed.** No reindexing anywhere in stages 2–4.
  `cosZero`/`sinZero` came straight off the index-0 term facts.

### Stage 5 — what is left, and the one thing that still needs designing

`std/complex/polar.b4m` needs `pi` and `twoPi`; `cosTwoPi`/`sinTwoPi` then follow from
`cosPi`/`sinPi` and the addition formulas, and belong in `trig/addition.b4m` (their old proofs
in `git show 7f5d979:std/real/trig.b4m` transfer unchanged).

The route in `~/.claude/plans/mighty-whistling-shannon.md` still holds: `cos` as an `Fn`,
continuity, the sign change at 2, the IVT (root form — apply it to `neg(cos)` or flip the
interval), and `pi/2` as the SUPREMUM of `{t : 0 ≤ t ≤ 2 and cos positive on [0, t]}`, since
`completeness` is a least-upper-bound schema and not a minimum principle.

**The open design question is the continuity estimate.** `exp/continuity.b4m` transports one
estimate at zero by the addition formula, and that half carries over — from `cosAdd`/`sinAdd`
plus `|cos| ≤ 1` and `|sin| ≤ 1` (both from `pythagorean`),
`|cos(x+h) − cos x| ≤ |cos h − 1| + |sin h|`. What is NOT in hand is the estimate AT ZERO.
`exp.theTwoSidedTailBound` cannot be copied: it rests on the exponential's strict monotonicity,
which the trig functions do not have. The available route is a termwise one — `cos h − 1` and
`sin h` are each a tail of a series dominated by `expSeries(|h|)`'s tail from index 1, and
`convergence.aDominatedSeriesHasTheSmallerTotal` would close it — but it needs a series
pinned by a TWO-CLAUSE definition (zero at index 0, `term(expSeries(|h|), n)` above it) rather
than a shift, because `series.b4m:540` declined to build index shifting. That construction is
the unbuilt piece; it is a day's work, not a blocker.

## Stage 5 progress — continuity DONE, `cos 2 < 0` is the remaining estimate

Everything stage 5 needs except the sign change and the supremum is built and green. The
corpus still has exactly ONE unresolved reference (`twoPi` in `std/complex/polar.b4m`).

| piece | state |
|---|---|
| `\|cos h − 1\| <= 2\|h\|`, `\|sin h\| <= 2\|h\|` | `std/real/trig/bound.b4m` |
| `\|cos\| <= 1`, `\|sin\| <= 1` | `std/real/trig/addition.b4m` |
| `cos`, `sin` as `Fn` values | `std/real/trig/continuity.b4m` |
| continuity at zero | same file, one citation each |
| continuity EVERYWHERE | same file, both functions |
| `cos 2 < 0` | **NOT BUILT** — see below |
| π as a supremum, `cosPi`, `sinPi` | not built |

### Three reusable pieces came out of it

The continuity work was written as shared lemmas rather than inline, because
`std/real/exp/continuity.b4m` already carries the same arguments specialized to `exp` and
`sin`/`cos` would have been a third and fourth copy:

- `std/real/continuity/lipschitz-at-zero.b4m` — `aLinearBoundNearZeroGivesContinuityThere`
  is the ε/δ algebra (`delta = min(ep/2, 1/2)`) over an arbitrary `Fn`, with the linear bound
  as a hypothesis. The shape `exp.theTwoSidedTailBound` and both trig bounds already have.
  Also `theDistanceFromZeroIsTheMagnitude` and `subtractingZeroChangesNothing`.
- `continuityAtZeroSpreadsUnderAPairedIncrementBound` — the transport. **The hypothesis is a
  PAIR of functions**, and that is the one structural difference from `exp`: `cos(x+h) − cos x`
  reads BOTH functions' increments at zero, where `exp`'s factors through itself alone. So
  `exp/continuity.b4m`'s multiplicative transport does not generalize, and a single-function
  statement cannot cover trig.
- `aUnitCombinationIsBoundedByTheParts` — `|a·u + b·v| <= |u| + |v|` for `|a|, |b| <= 1`,
  which is what makes both increment bounds fall straight out of the addition formulas.

`|cos| <= 1` is proved through the MODULUS (`cos t` is a component of `exp(i·t)`, whose modulus
is 1), not through `pythagorean`: the square-root step `c² <= 1 -> |c| <= 1` has no
monotone-squares fact in the corpus to lean on.

### THE REMAINING ESTIMATE, and why it is not the near-zero one again

`cos 2 < 0` needs the series at `t = 2`, where every near-zero tool is out of scope:
`trig/bound.b4m`'s estimates and `exp_summable.theTailTermsAreGeometricBelowAHalf` are all
guarded by `2|h| <= 1`, i.e. `|h| <= 1/2`.

The argument is `cos 2 = 1 − 2 + 2/3 − …`, so it needs the partial sum through index 3
(`1 − 2 + 2/3 = −1/3`) plus a bound on the tail from index 4, where the terms at `t = 2`
shrink by a factor `4/((k+1)(k+2)) <= 4/30`. Two pieces neither of which exists:

- a **four-fold shift** — `series.aShiftedSeriesExists` shifts by ONE, and
  `series.b4m:540` deliberately declined a shift at arbitrary depth ("would want index
  arithmetic inside the partial-sum induction for nothing gained here"), so this is four
  iterations plus the partial-sum bookkeeping;
- a **geometric tail bound valid at `t = 2`** — its own ratio argument, sized against
  `exp.theExponentialTailIsUnderTwiceTheBase` (~300 lines).

This is the one place the SPARSE series costs rather than saves, exactly as the plan predicted:
the bound has to hold at the zero entries too, so every termwise step carries the vanishing
parity along.

**Then** π is the supremum of `{t : 0 <= t <= 2 and cos positive on [0, t]}` via `completeness`,
`cosPi`/`sinPi` follow from the double-angle identities at π/2, and `cosTwoPi`/`sinTwoPi`
transfer unchanged from `git show 7f5d979:std/real/trig.b4m` once `cosPi`/`sinPi` keep their
names — they belong in `trig/addition.b4m`, where `cosAdd` now lives.

## Stage 5 COMPLETE — π is constructed, all seven axioms retired

`check std --library` 224 files / 3736 theorems, `check aata` 506, `zig build test` passing.
`std/real/trig.b4m` declares no axiom that constrains `sin`/`cos`; the seven are theorems:

| fact | where it lives now |
|---|---|
| `cosZero`, `sinZero` | `std/real/trig.b4m` |
| `cosAdd`, `sinAdd`, `pythagorean` | `std/real/trig/addition.b4m` |
| `cosPi`, `sinPi` | `std/real/trig/pi.b4m` |

`cosTwoPi`/`sinTwoPi` and `twoPi` live in `trig/pi.b4m` rather than `trig/addition.b4m` as
predicted above — they are facts ABOUT π, and `addition.b4m` sits below π in the layering.

### `cos 2 < 0` needed neither of the two pieces this doc predicted

The four-fold shift and the geometric tail bound at `t = 2` were both avoided. What closed it
(`std/real/trig/sign.b4m`, 52 theorems) was **the term ratio recursion**
`theNextExponentialTermScalesByTheBaseOverTheIndex`: `T_{i+1} = T_i · x/(i+1)` on the TERMS,
not on their quotient. That eliminated every factorial evaluation — the reason a tail bound
looked expensive — and a tail from index 8 under `2·THE_BOUND` then suffices against a partial
sum of `−1 + 2/3`.

**The cost that was real** is numeral arithmetic, not series machinery: `arithmetic` cannot
certify numeral mul/add of succ-towers and `polynomial(real)` treats `TWO` as an opaque atom,
so numerals are written as ONE-sums and each exact value is hand-unfolded. PAINPOINTS 49.

### π is a nullary `oper`, because `const` carries no definition block

```
oper halfPi() => Real:
  less_or_equal(ZERO, halfPi()) and less_or_equal(halfPi(), TWO) and cos(halfPi()) = ZERO
  and (forall c: Real;
  less_or_equal(ZERO, c) -> less_or_equal(c, TWO) -> cos(c) = ZERO -> less_or_equal(halfPi(), c)).
  existence: theLeastZeroOfTheCosineExists,
  uniqueness: theLeastZeroOfTheCosineIsUnique
```

The parens are mandatory and the diagnostic does not point at them. PAINPOINTS 50.

### The supremum sign argument is TWO branches, and branch 2 is the larger

Branch 1 (`0 <= cos(m)`) collides a negative value's continuity delta with the members
approaching the supremum from below. Branch 2 (`cos(m) <= 0`) needs the supremum to be a
MEMBER first, then the IVT zero strictly beyond it for room, then a witness past the
supremum — four supporting lemmas. `real.b4m`'s `aSupremumIsApproachedFromBelow` was a
genuine gap: `completeness` gives ub + leastness but no way to FIND members near the sup.

### Two residuals, both deliberate, neither a hole

1. **The four trig series-shape axioms stay axioms.** A `Series` is opaque and what is pinned
   is `term` APPLIED to it, so no definition-block clause can be headed by the symbol being
   defined. `expSeries` (`real/exp/summable.b4m:75`) uses the identical shape — this is the
   corpus convention for a series. GUIDE.md:680 is explicit that a declared symbol plus a
   named axiom IS the long form of a definition, so these are definitions in long form; what
   is missing is a way to SAY so, which would also make `consistency`/`totality` real
   obligations here. `everyIndexIsDoubledOrItsSuccessor` in that file already proves the
   exhaustiveness such a check would demand.
2. **`cexp` survives as `oper cexp = exp`** with 59 spellings in `std/complex/exp.b4m`. The
   two exponentials ARE unified (identity by origin, so `pow`'s axiom already reads `exp`);
   collapsing the spellings is cosmetic and `2b4m edit` has no fold-an-alias-into-its-target
   operation.
