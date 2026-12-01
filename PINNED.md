# Pinned work — parked mid-session 2026-12-01

Open items, in the order they came up. Each is independently startable.

## 1. Re-point `std/real/sequence/limit.b4m` at `std/real/metric.b4m`

**Status: NOT STARTED.** Asked for 2026-12-01, deferred to implement `sub` on `ring` first.

ℝ's limit file proves its ~6 metric theorems locally; `std/real/metric.b4m` now proves the same
ones abstractly, and `std/complex/sequence/limit.b4m` already transfers them. So **uniqueness is
currently proved twice** — duplication introduced by the metric layer landing after ℝ's file.

The transfer is PROVED to work: a scratch probe modelled `metric.Point: Real`,
`metric.dist: rdist` (a `define` for `abs(sub(x, y))`), and landed
`theLimitIsTheValueConvergedTo` and `aConstantSequenceConvergesToItsValue` on ℝ's own symbols,
with the negative control firing. The four distance obligations are ℝ-side work:
`abs` nonneg, symmetry (`absOfADifferenceIsSymmetric` exists), the vanishing biconditional, and
the triangle inequality in `dist` form (`triangleInequalityThroughAMidpoint` exists).

Cost: touches 4652 green lines for no new mathematics. The user mentioned ROOT REFACTORING is
coming, which may move `std/real/metric.b4m` again — folding the re-point into that pass avoids
churning ℝ twice.

## 2. The convergence ALGEBRA on ℂ (and shared?)

**Status: NOT STARTED.** The question "can we model the algebra as a ring?" is OPEN and the
answer is *not quite* — measured below.

ℝ's `aPointwiseSumConvergesToTheSum` is ~274 lines, and needs exactly TWO value-side facts:

1. `sub(add(x, y), add(c, d)) = add(sub(x, c), sub(y, d))` — via `polynomial_quantified(real)`
2. `abs(add(x, y)) <= add(abs(x), abs(y))` — the plain triangle inequality

Everything else in it is ε-side (ε/2, `max` to fuse thresholds, transitivity). So the algebra
layer needs a RING **plus a norm** — `std/ring.b4m` has no `abs`, and cannot: `abs` needs an
order or a modulus. A ring alone is not enough.

Not yet tested: whether an abstract "normed ring" (ring + `abs: Ring -> Real` + triangle
inequality) lets `polynomial_quantified` canonicalize over the abstract sort. That is the one
unknown gating a shared algebra layer. If it fails, the six algebraic theorems stay local to ℝ
and ℂ (~400 lines duplicated, which is the status quo).

`std/complex/sequence.b4m`'s derived builders (pointwise sum/product/negation, constant) are
already in place waiting for this.

## 3. The Dirichlet L-series — the original goal

**Status: BLOCKED on nothing structural; it is now ordinary work.** GRH gap #6.

Everything it needs exists: the coprimality bridge (`std/integer/mod-n-units.b4m`) decides
unit-hood from an integer, `n^s` exists (`std/real/exp.b4m` + `std/complex/exp.b4m`), ℂ has
convergence (`std/complex/sequence/limit.b4m`), and the character is built
(`std/theories/dirichlet/character.b4m`).

Remaining: χ extended by ZERO off the units (a different symbol from `chi`, resting on the
coprimality bridge), then the series `sum over n of chi(n)/n^s` as a complex series — which
needs a complex SERIES layer that does not exist yet (ℝ's is
`std/real/sequence/series.b4m`, 581 lines plus 1710 of convergence tests).

## 4. Earlier parked item: the sort-shape discipline investigation

`SORT-MODEL-SUBSORT-DISCIPLINE.md`, parked by the user 2026-11-30. Unchanged.

## 5. `ring.negAdd` is oriented against the corpus (and against `polynomial`)

**Found 2026-12-01 while adding `sub` to `ring`.** `std/ring.b4m:342` states

    negAdd: add(neg(a), neg(b)) = neg(add(a, b))

while `std/field.b4m`, `std/complex.b4m` and `std/integer.b4m` all state the SAME fact the other
way round — `neg(add(a, b)) = add(neg(a), neg(b))` — and that is the orientation
`polynomial`'s generated proof expects. So `polynomial_quantified(ring)` on a `sub`-shaped goal
fails with "step claims … but the theorem derives …" even with `definitionOfSubtraction` aliased
into scope.

`ring.b4m` is the ODD ONE OUT, so the fix is to flip it. Blast radius: five live callers
(`std/integer/order.b4m:57`, `std/integer/divides.b4m:262`, `std/ring/order.b4m:34` re-export it
as a `fact`; `std/ring/polynomial.b4m:2823,3093` cite it with `specialize`), plus `ring.b4m`'s
own use at line 631 which currently has to flip it with `symmetry`. Not a drive-by.

Workaround until then: at the ring layer, prove a `sub` identity by hand (unfold with
`definitionOfSubtraction`, then `polynomial` on the `add`/`neg` form) rather than letting
`polynomial` see the `sub`.

## 6. One test golden pins a line number in a FOREIGN file

`tests/test_tactics.zig:552` asserts the exact stderr of
`tests/cases/model/discharge/omits_axiom_bad.b4m`, and that stderr names
`std/ring.b4m:<line>` — the SOURCE theory, not the fixture. So any edit to `std/ring.b4m`
breaks a test about model-discharge semantics. It shifted twice in one session (82 -> 91 -> 92)
while adding `sub` and flipping `negAdd`.

`tests/Ctx.zig` has only `expectStdErrEqual`; there is no contains-style assertion. A
`failContains` helper (or matching on the message without the `file:line:col` prefix) would make
the intent — "this fixture fails with THIS diagnostic" — robust against unrelated edits to the
theory it happens to cite. Not done: test-harness scope, separate from any std refactor.

## 7. `definitionOfSubtraction` cannot be removed yet — the clause is alias-unreachable

**ATTEMPTED 2026-12-01, REVERTED.** The goal was to delete the five
`definitionOfSubtraction` theorems and have `polynomial` cite `sub`'s definition CLAUSE
directly, so the definition block is the only source of truth.

The accelerant change itself WORKS: pointing `polycanon.zig` at
`interner.definitionClauseName("sub", 0)` — the published mangled name `definition{sub}{0}` —
through the existing `RuleCite.global` arm made a shim-free fixture certify
(`polynomial_quantified` on `mul(x, sub(y, y)) = ZERO`, no theorem in sight).

**Why it was reverted: a definition clause is only reachable in the theory that DECLARES the
block.** 33 files reach `sub` by ALIAS (`oper sub = integer.sub`), and an alias does not carry
the mangled clause — nor can a file alias it by hand, since `{` and `}` are not identifier
characters (deliberately: the name is "unreachable from source two ways over"). So
`tests/cases/tactics/polynomial/polynomial_neg.b4m`, which qualifies as
`polynomial_quantified(int_divides)` where `int_divides` merely aliases ℤ's `sub`, fails with
"cites 'definition{sub}{0}', which is not in scope here" — and qualifying every call site at
its DECLARING theory is not viable across 33 aliasing files.

Routes, none taken:
- make an `oper` alias re-export its target's definition clauses (parser/InternPool change,
  and the right fix if definition blocks are to be first-class across aliases);
- give `polycanon` a fallback: try the clause, then the theorem name;
- add a `RuleCite.definition` variant emitting `[by definition(0) sub]` — note the arm numeral
  is read with `self.text(tok)` from SOURCE SPAN (`Prove.zig:3163`), so a synthetic token
  carries no text and this needs a real AST field, not just a token.

Until one lands, the five `definitionOfSubtraction` theorems stay as the citable name next to
the definition block that states the same thing.
