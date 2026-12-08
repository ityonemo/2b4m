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

**`expZero` IS DONE** — `theExponentialAtZeroIsOne` in `std/real/exp-series.b4m`, the first of
`exp`'s five identities derived rather than assumed. The series at 0 is `1 + 0 + 0 + …`: its
terms vanish at and past index 1, so `aSeriesWhoseTermsVanishSumsToItsFinitePart` sums it to
`sumUpTo(_, 1)`, the single term at index 0, which is `0^0/0! = 1/1 = 1`.

Its three missing prerequisites are also in, in `real.b4m`: `oneIsNonzero`,
`recipOfOneIsOne`, `theEmbeddingOfOneIsOne`.

**WHAT REMAINS of exp's identities:**

| identity | state |
|---|---|
| `expZero` | **DONE** |
| `expIsPositive` | the terms are nonnegative and the first is 1, so the total is at least 1 — wants "a nonneg series' total dominates each partial sum", which `thePartialSumsOfANonnegativeSeriesAreAtMostItsTotal` already gives in the other direction |
| `expAdd` | BLOCKED on one missing lemma — see below |
| `expIsPositive` | HALF DONE: `theExponentialIsAtLeastOneOnTheNonnegatives`. The negative half needs `expAdd` (`exp(x)·exp(-x) = 1`), because for `x < 0` the terms alternate and no partial sum bounds the total from below. |

### `expAdd`: THE CHAIN, AND THE ONE MISSING LINK

    exp(x)·exp(y) = Σ_n [ Σ_{j+k=n} (x^j/j!)(y^k/k!) ]     mertensTheorem        BUILT
                  = Σ_n (x+y)^n/n!                          per-diagonal identity  BLOCKED
                  = exp(x+y)                                definition

Mertens' shape fits directly: it takes the anti-diagonal series `c` with
`term(c, n) = diagonalUpTo(a, b, n, succ(n))` and concludes `summableTo(c, btot·atot)`.
And `diagonalUpTo`'s fold and `binomialSum`'s fold ALIGN — both recurse on the index with
`monus(n, c)` in the second exponent.

**The per-diagonal identity is what is missing**, and it reduces to arithmetic:

      Σ_{j<=n} (x^j/j!)·(y^(n-j)/(n-j)!)  =  (x+y)^n / n!

The binomial theorem gives `(x+y)^n = Σ_{j<=n} C(n,j)·x^j·y^(n-j)`, so the two agree IFF

      C(n,j) · j! · (n-j)!  =  n!            <-- THE FACTORIAL FORMULA FOR `choose`

**THE BASE CASE IS IN** — `theFactorialFormulaAtZero` in `std/peano/binomial.b4m`, with
`atMostZeroIsZero` added to `peano/order.b4m` to give it its shape. What remains is the
induction step, and THE ARGUMENT IS FULLY WORKED OUT — three cases, every supporting fact
confirmed present:

GOAL at `succ(n)`, for every `k <= succ(n)`:  `C(n+1,k) · k! · (n+1−k)! = (n+1)!`

| case | route | facts |
|---|---|---|
| `k = 0` | `1 · 1 · (n+1)! = (n+1)!`, no hypothesis needed | `chooseZeroRight`, `monusAtZero`, `factorialZero` |
| `k = succ(j)`, `j < n` | Pascal splits into two terms; the first is the hypothesis at `j` times `(j+1)`, the second the hypothesis at `j+1` times `(n−j)`; they sum to `n!·[(j+1)+(n−j)] = n!·(n+1) = (n+1)!` | `chooseSucc`, `monusSteps`, `factorialSucc`, `monusThenAddRecoversTheMinuend`, `succReflectsAtMost` |
| `k = succ(j)`, `j = n` | Pascal's SECOND term vanishes (`C(n,n+1) = 0` above the diagonal), and the first gives `n!·(n+1)` directly since `n−j = 0` | `chooseAboveTheDiagonalVanishes` |

The third case is the one worth flagging: the general route needs `j+1 <= n` to write
`(n−j)! = (n−j)·(n−(j+1))!`, and at `j = n` that fails — but there the above-diagonal
vanishing makes the whole second term zero, so it is a separate branch rather than a gap.
`lessOrEqualSplit` supplies the `j < n` vs `j = n` split.

It is a two-variable induction: the claim is quantified over `k` INSIDE the induction on `n`,
because the step consumes the hypothesis at BOTH `j` and `succ(j)`.

Gotchas the probe found: `monusAtZero` is the name (not `monusZeroRight`), and
`polynomial(peano)` will NOT consume rewrite steps as refs — each substitution needs its own
`chain` step before the final collapse.

| `logOfExp` / `expOfLog` | these pin `log`, which is still adjoined — they stay axioms unless `log` is also constructed |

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

## CONTINUITY OF THE SERIES — the last gate on `log` (scoped, not built)

`log`'s `uniqueness:` obligation is DONE (`theExponentialIsInjective`, proved from strict
monotonicity, non-circularly). What remains is `existence:` — surjectivity onto the positives —
which needs IVT (built) plus unboundedness (the keystone supplies it) plus CONTINUITY of `exp`.

### The route: continuity AT ZERO ONLY, then transport

A general power-series continuity theorem would want uniform convergence on compacts, and the
corpus has NO uniform-convergence machinery (the four `uniform` hits in `std/` are prose and
local bounds). `exp` does not need it:

    exp(x + h) − exp(x) = exp(x) · (exp(h) − 1)

so continuity at EVERY `x` follows from continuity at 0 alone, by the (now unrestricted)
multiplicativity. That turns a general theory into one ε–δ estimate.

### What continuity at 0 needs: `|exp(h) − 1| <= 2|h|` for `|h| <= 1/2`

The term bound is already proved for exactly this shape.
`theTermsAreUnderAConstantGeometricPastTheThreshold` gives, for `0 <= x` and `2x <= toReal(n)`,

    x^(n+g)/(n+g)!  <=  (x^n/n!) · 2^n · (1/2)^(n+g)

and at `n = 1` the hypothesis is `2h <= 1`, i.e. exactly `h <= 1/2`. So the tail past index 1
is under a geometric series with ratio 1/2 and leading factor `h`, summing to `2h`.

### The chain to lift a termwise bound to a bound on TOTALS

`termwiseBoundsBoundThePartialSums` bounds partial sums, not totals. The bridge is:

1. `termwiseBoundsBoundThePartialSums` — a's partial sums <= b's;
2. `thePartialSumsOfANonnegativeSeriesAreAtMostItsTotal` — b's partial sums <= b's total;
3. transitivity — a's partial sums <= b's total;
4. `aLimitRespectsAnUpperBound` (`std/real/sequence/limit.b4m`) — a's TOTAL <= b's total.

Step 4 is the one that was missing from my first reading; it exists.

### Order of work

1. ~~the tail bound `exp(h) − 1 <= 2h` for `0 <= h <= 1/2`~~ — **DONE**,
   `theExponentialTailIsUnderTwiceTheBase`. Needed five supporting theorems that did not
   exist: a shifted series' total, a dominated series' total, a scaled series' total, the
   half-geometric's total, and a scaled-series builder. All general, all now in `std`.
2. ~~the two-sided version, for `|h| <= 1/2`~~ — **DONE**, `theTwoSidedTailBound`. The
   negative side is NOT a mirror image: for `h < 0` the series' terms alternate, so the
   termwise domination does not apply. It goes through the reciprocal instead
   (`exp(-k) = 1/exp(k)`), which needed four more absent general facts — reciprocal-order on
   ℝ (two), the `<=` negation flip, and "two bounds give a magnitude bound". Each is the
   non-strict companion to a strict fact that already existed.
3. ~~`continuousAt(exp, 0)`~~ — **DONE**, `theExponentialIsContinuousAtZero` in the new
   `std/real/exp-continuity.b4m`. δ = min(ε/2, 1/2). No series reasoning, as expected, but
   `sub(z, ZERO) = z` did not exist anywhere and `polynomial(real)` needs `TWO` expanded to
   `add(ONE, ONE)` by hand before it will touch `2 * (x/2)`.
4. ~~`continuousAt(exp, x)` for every x, by multiplicativity~~ — **DONE**,
   `theExponentialIsContinuousEverywhere`, via `theDifferenceFactorsThroughTheShift`
   (`exp(z) - exp(x) = exp(x) * (exp(z-x) - 1)`). Given ε at `x`, run step 3 at
   `ε / (exp(x) + 1)`; the `+1` is forced because `aBoundedFactorScalesTheError` wants a
   STRICT bound on the factor.
5. **NEXT**: IVT + unboundedness gives surjectivity onto the positives, and `log` becomes an
   implicit definition with both obligations discharged. `uniqueness:` is already done
   (`theExponentialIsInjective`). For `existence:` the pieces are: IVT (built, in
   `std/real/continuity/intermediate-value.b4m`), the continuity just proved, and
   unboundedness from the keystone `1 + x <= exp(x)` — above any target `y`, take `x = y`;
   below it, use `exp(-x) = 1/exp(x)` to get arbitrarily small values.

### What NOT to try

- **The log Taylor series.** `log(1+u) = u − u²/2 + …` converges only for `|u| < 1`, so it
  covers `(0,2)` and extending needs `log(xy) = log x + log y` — which is what the
  construction is for. It also still needs power-series continuity, just of another series.
- **A continuous-bijection-has-a-continuous-inverse theorem.** Absent, and every form takes
  `exp`'s continuity as a HYPOTHESIS, so it cannot replace this work. (Worth building AFTER,
  for `log`'s continuity: the right form is strictly-monotone-on-an-interval, not compactness —
  ℝ is not compact. `std/real/function.b4m` has no inverse notion at all today.)
