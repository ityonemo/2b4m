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

## 7. Remove `definitionOfSubtraction`: `polycanon` must cite the clause via `import(I)`

**Route established 2026-12-01; the surface is now settled, the accelerant work is not.**

The goal: delete the five `definitionOfSubtraction` theorems so `sub`'s definition block is the
only source of truth.

Pointing `polycanon.zig` at the published clause name `definition{sub}{0}` through
`RuleCite.global` makes a shim-free fixture certify — measured. It fails on files that reach
`sub` by ALIAS (33 of them), because the plain `definition` rule resolves in LOCAL scope, and
`polycanon` passes either no qualifier (bare `polynomial`) or the selector's.

I first concluded the clause was "reachable only in its declaring theory". That was WRONG:
`[using import(I) definition(N) sym]` resolves it cross-file and always did. The qualified form
`[by definition(N) ns.f]` is now REJECTED on purpose (user's call — one way to do it), with a
diagnostic naming the import form; see `tests/cases/definition/clause_cite_*`.

So what remains is: have the generated certificate cite the clause the way the import path
does, i.e. resolve it in the DECLARING theory's namespace. `polycanon` holds `ops.sub`'s
InternPool index, so the declaring file should be recoverable from it; the question is whether
`RuleCite.global`'s token can carry that namespace, or whether a new `RuleCite` variant is
wanted that emits the `import(I) definition(N)` shape.

Gotcha for any token-based approach: the plain-`definition` rule reads its arm from the token's
SOURCE SPAN (`Prove.zig:3163`, `self.text(a)`), so a synthetic token carries no numeral — that
path needs a real AST field (`definition_arm`), not a fabricated `.number` token.
