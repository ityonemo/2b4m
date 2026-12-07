# Constructing `exp` from its power series

`std/real/exp.b4m` adjoins `exp` and pins it with six axioms. Its header states the intent —
`exp(x) = Σ xⁿ/n!`, "the five identities below are what that construction derives; they stand
as axioms until it lands" — and names the cost: the identities do NOT determine `exp` (every
`a^x` with `a > 0`, `a != 1` satisfies them), so monotonicity and growth do not follow.

That missing growth is a live blocker, not a nicety. Measured: `tautology` refutes
`0 < x -> 1 < exp(x)` from the six axioms, and without it there is no `exp` monotonicity, hence
no `log` monotonicity, hence no `pow` base-monotonicity, hence no p-series — and the p-series is
what proves a Dirichlet L-series converges for `Re(s) > 1`.

## What is already built

The hard analysis is done, which is why this is now reachable:

- `std/real/sequence/series/cauchy-product.b4m` — the Cauchy product and **Mertens' theorem**
  (32 theorems). This is what `exp(a+b) = exp(a)·exp(b)` runs on: the product of the two series
  collects by anti-diagonal, and the binomial theorem collapses each anti-diagonal.
- `std/real/binomial.b4m` — **the binomial theorem** on ℝ, `(a+b)ⁿ = binomialSum(a, b, n, n+1)`,
  with coefficients entering by repeated addition (`scale`) so ℕ needs no ring map into ℝ.
- `std/real/sequence/series/convergence.b4m` — `theComparisonTest`,
  `aNonnegativeSeriesWithBoundedPartialSumsIsSummable`, `termwiseBoundsBoundThePartialSums`,
  `thePartialSumsOfANonnegativeSeriesAreAtMostItsTotal`.
- `std/real/sequence/series/geometric.b4m` — the sub-unit geometric series and its closed form,
  the dominating series for every ratio test.
- `std/peano/factorial.b4m` (`factorialIsPositive`, `factorialIsNotZero`),
  `std/real/scaling.b4m` (`toRealOfSuccIsPositive`, `theRealsAreArchimedean`,
  `theEmbeddingIsMultiplicative`).

## What is missing, in build order

### DONE SO FAR

- the ratio test, with a constant (`std/real/sequence/series/ratio.b4m`)
- nine `power` laws (`std/real/power.b4m`), including the exponent-addition, product,
  reciprocal-cancellation, antitone and magnitude laws
- the exp series: it EXISTS, its term recursion, the threshold ratio bound, THE GAP INDUCTION,
  the index-shaped bound, and SUMMABILITY — first for `0 <= x`, then at EVERY real through
  absolute convergence
- `expSeries(x)` as an `oper` pinned by its terms (sound because `seriesExtensionality` makes
  the terms determine the series), with `summable(expSeries(x))` proved at every real so the
  `sum` guard is discharged once
- `expValue(x) = sum(expSeries(x))`, and `theExponentialIsTheValueTheSeriesConvergesTo`

### 1. A RATIO TEST — DONE

Nothing decides summability from a bound on consecutive ratios. The three convergence theorems
above compose into one without tail surgery, which matters because the corpus has NO
"summability depends only on the tail" — so the test must bound EVERY partial sum, not just a
tail.

The shape that avoids tail surgery: bound the term itself, globally, by `C·rⁿ`. For the exp
series that constant exists because the first `N` terms are finitely many.

### 2. CONVERGENCE OF THE EXP SERIES — DONE

`Σ |x|ⁿ/n!` summable for every `x`. Route: pick `N` with `toReal(N) >= 2|x|` (Archimedean),
then past `N` each term is at most half its predecessor, so the terms are bounded by
`(term at N)·(1/2)^(n-N)` — a geometric series with ratio 1/2. Below `N` there are finitely
many terms, which is where the global constant comes from.

### 3. REWRITE `exp.b4m` TO DEFINE RATHER THAN ASSUME — PARTLY DONE

`expValue` exists and is pinned to the series total. What remains is rebuilding the five
identities as theorems and aliasing `exp` to it.

**`expZero` IS NOW UNBLOCKED, and needs only small arithmetic.** Both former blockers are
closed: `aPositivePowerOfZeroIsZero` is exported from `std/real/power.b4m`, and
`aSeriesWhoseTermsVanishSumsToItsFinitePart` is in `.../series/convergence.b4m`. The route is
written and the shape is right — the series at 0 is `1 + 0 + 0 + …`, so the terms vanish at and
past index 1 and the series sums to `sumUpTo(_, 1)`, which is the single term at index 0.

What a drafted attempt found MISSING, each a one-liner someone will want again:

| wanted | state |
|---|---|
| `toReal(peano.ONE) = ONE` | absent — `scaling.b4m` has only `toRealZero`/`toRealSucc` |
| `recip(ONE) = ONE` | absent |
| `nonzero(ONE)` | only as the axiom `oneNotZero: ONE != ZERO`; needs the `nonzeroMeaning` bridge |
| `mul(ONE, ONE) = ONE`, `add(ZERO, ONE) = ONE` | `polynomial` handles these inline, no lemma needed |

Do those four first, in `scaling.b4m` and `real.b4m` where they belong, then `expZero` is
assembly.

`expAdd` wants Mertens (built) plus the binomial theorem (built), so it is assembly rather
than new analysis, but it is the larger of the two.

Keep `oper exp(x: Real) => Real` with ONE axiom `exp(x) = sum(expSeries(x))`, plus a proved
`summable(expSeries(x))` so the `sum` guard is discharged once. NOT a `define`: a `define`
whose body calls the guarded `sum` propagates that obligation to every use site — the trap
`.claude/rules/std-guide.md` records for `abs` (84 sites).

Then the six axioms become theorems:
- `expZero` — the series at 0 is `1 + 0 + 0 + …`
- `expAdd` — Mertens + the binomial theorem
- `expIsPositive` — positive terms
- `logOfExp` / `expOfLog` — these pin `log`, which is still adjoined; they stay axioms unless
  `log` is also constructed
- `definitionOfTheAnalyticPower` — unchanged, it defines `pow` from `exp`/`log`

### 4. THE GROWTH FACT, now a THEOREM

`expExceedsOneOnThePositives`: `0 < x -> 1 < exp(x)`, from the series' positive terms.

**Already verified to buy what it needs to**: with that fact assumed, `expIsStrictlyMonotone`
proves — `exp(y) = exp(y−x)·exp(x)` by `expAdd`, the factor exceeds one, and
`real.lessThanMulPositiveRight` scales the positive `exp(x)` up. Checked green as a probe.

## Then the chain this unblocks

```
exp monotonicity  ->  log monotonicity  ->  pow base-monotonicity
  ->  p-series (Σ 1/n^k summable for k > 1)
    ->  L-series convergence for Re(s) > 1   [GRH roadmap step 4]
```

`log` monotonicity is derivable but not a one-liner: `tautology` cannot link the order atoms,
so it needs the trichotomy cases eliminated through `exp`'s monotonicity and injectivity.
