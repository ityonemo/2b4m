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

**2. Re-root `cauchy-product.b4m`.** Replace `sort Real = real.Real` by the two-role pair;
`crossTerm`, `diagonalUpTo`, `triangleUpTo`, `rowUpTo`, `shortenedRowsUpTo`,
`weightedPartialSums`, `boundedWeightSum` land in `Value`; `abs`, `magSumUpTo`, bounds and ε's
stay `Real`. The 39 cross-file facts it imports split the same way — the `real.*` order and
arithmetic facts stay as they are (they are about bounds), the `series.*`/`limit.*` facts
become `normed_series.*`. Expect this to be where the real work is: ~50 import lines and the
guard obligations they carry. Check after every theorem; `exp-series.b4m` is the only consumer.

**3. Split `exp-series.b4m`.** The shared core moves to a new `std/real/exp-series-core.b4m`
rooted on `Value` (or the file is re-rooted and the growth theorems move OUT to
`exp-growth.b4m` — decide by which leaves `exp.b4m`'s imports untouched; prefer that one).
Needs `power` on `Value` (iterated `mul`) and `scale : Nat × Value → Value`; both are one
induction each. The all-reals summability proof stays as written, citing the ℝ-only
nonnegative case through the magnitude bridge.

**4. ℂ's `exp` as the series total.** In `std/complex/exp.b4m`: model the core at
`Value = Complex`, define `cexp` by `theExponentialIsItsSeriesTotal`, prove the ONE bridge
lemma `|zⁿ/n!| = |z|ⁿ/n!` from `theModulusOfAPowerIsThePowerOfTheModulus` + `absMul` +
`theModulusOfANonnegativeRealIsItself` (all present), and get `cexp(a+b) = cexp(a)cexp(b)` and
`cexp(0) = 1` as transfers. `cexp` has NO consumer outside `complex/exp.b4m` (measured), so
superseding the Euler `define` ripples nowhere. Keep `theComplexExponentialOfARealIsTheRealExponential`
— the agreement-on-the-cut fact — re-proved from the two series having the same terms.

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
