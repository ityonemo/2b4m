# After `exp`: the chain from monotonicity to L-series

`exp` is CONSTRUCTED. `std/real/exp-series.b4m` builds it as `Σ xⁿ/n!`, `std/real/exp.b4m`
aliases that symbol, and its former axioms are theorems; `log` is an implicit definition whose
determinacy obligations are discharged. One axiom remains in `exp.b4m`,
`definitionOfTheAnalyticPower`, which genuinely defines `pow`.

What that bought, and what is still owed, is below. The construction narrative lives in the
commit history (`eaf51e3`, `ed45b3e`, and the continuity chain before them).

## What `exp` now provides

| fact | where |
|---|---|
| `exp(0) = 1`, `exp(a+b) = exp a · exp b`, `0 < exp x` | `std/real/exp.b4m`, theorems |
| `1 + x <= exp(x)` — the growth keystone | `std/real/exp-series.b4m` |
| strict monotonicity, injectivity | `std/real/exp-series.b4m` |
| continuity everywhere | `std/real/exp-continuity.b4m` |
| surjectivity onto the positives | `std/real/exp-continuity.b4m` |
| `log` as a checked implicit definition | `std/real/exp.b4m` |

## The chain this unblocks — NOT BUILT

```
log monotonicity  ->  pow base-monotonicity
  ->  p-series (Σ 1/n^k summable for k > 1)
    ->  L-series convergence for Re(s) > 1   [GRH roadmap step 4]
```

**`log` monotonicity** is the first rung and is derivable but not a one-liner: `tautology`
cannot link the order atoms, so it needs the trichotomy cases eliminated through `exp`'s
monotonicity and injectivity. Both are in hand.

**Two bridges are still OWED** between the exponent operations, neither built —
`pow(a, b) = power(a, b)` for `b : Nat` and `0 < a` (induction on `b`, `expAdd` as the step),
and `pow(e, x) = exp(x)` through `log e = 1`. `.claude/rules/std-guide.md` records the
three-operation convention they bridge. Until they exist, a proof cannot move between `pow`
and `power`.

## What NOT to try

- **The log Taylor series.** `log(1+u) = u − u²/2 + …` converges only for `|u| < 1`, so it
  covers `(0,2)` and extending needs `log(xy) = log x + log y` — available now, but the series
  would still need its own continuity argument for no gain.
- **A continuous-bijection-has-a-continuous-inverse theorem**, if what is wanted is `log`'s
  CONTINUITY. The right form is strictly-monotone-on-an-interval, NOT compactness — ℝ is not
  compact. `std/real/function.b4m` has no inverse notion today, so this is a build rather than
  a citation.

## The lesson worth keeping from the construction

Nineteen theorems across six files, and most were NOT about `exp` — they were general facts
the corpus lacked: a shifted series' total, a dominated series' total, a scaled series' total
and its builder, reciprocal-order on ℝ, "two bounds give a magnitude bound", a pointwise shift
preserving continuity, `sub(z, ZERO) = z`.

**Six of them were the `<=` companion to a `<` fact that already existed** — built when the
limit layer needed the strict version, never built for the non-strict one. Expect that pattern
again in any order-heavy build.
