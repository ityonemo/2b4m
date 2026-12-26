# An abstract integral theory, modelled by every concrete integral

**Status: DESIGNED, not built.** User direction 2026-12-05. Scheduled as the LAST phase of the
GRH prerequisites, together with enough measure theory to carry the GRH argument.

## The idea

One abstract theory stating what every integral satisfies — linearity, interval-additivity,
monotonicity, the norm bound, uniqueness — which each concrete integral MODELS by discharging
those as obligations from its own construction. Theorems resting only on those laws are then
proved once.

| | |
|---|---|
| `std/real/vector.b4m` | Riemann–Darboux, partitions + mesh, `Value`-valued over a real parameter |
| `std/complex/integral.b4m` | that theory at `Value = Complex` |
| a measure integral | wanted; σ-algebra, countable additivity, no partition sequence |
| Riemann–Stieltjes `∫f dg` | wanted if the explicit formula goes via partial summation |
| **the abstract theory** | what they all model |

## THE THEORY IS AXIOMATIC, NOT CONSTRUCTIVE — and that is the whole design

The shared facts are *derived* in each construction: `vector.b4m`'s
`aPointwiseSumIntegratesToTheSum` unfolds `integratesTo` into the ε–mesh condition over
partitions and proves linearity there. A measure integral would derive the same fact from
simple functions. There is no construction both share.

So the abstract theory ASSUMES those laws and each carrier discharges them. This is exactly the
shape `std/function/sequence/series.b4m` already uses: it takes `convergesTo` as a PRIMITIVE and
states `limitsAreUnique` as an obligation, because a series argument never asks why limits are
unique. Same reasoning, same mechanism.

**Consequence worth stating plainly:** the abstract theory can prove nothing about
INTEGRABILITY. No "continuous functions are integrable", no Lebesgue criterion, no Fubini —
those are construction facts and stay per-integral. What transfers is everything that reads the
integral as a linear, additive, monotone functional.

## What transfers, measured against the one integral that exists

`std/real/vector.b4m`'s six theorems split:

**Construction-independent (5)** — would move to the abstract theory:
`theIntegralIsUnique`, `theIntegralIsTheValueIntegratedTo`, `aFunctionWithAnIntegralIsIntegrable`
(the guarded-operation/relation pairing), `aPointwiseSumIntegratesToTheSum` (linearity),
`theIntegralIsBoundedByTheBoundTimesTheWidth` (the basic estimate).

**Riemann-specific (1)** — stays: `theFirstRiemannCellIsItsOwnSum` (the empty Riemann sum is the
axiom `theEmptyRiemannSumIsZero`). The file's `theAdditiveLeftSwap` is a `lemma`, local to it.

**The existing linearity proof is not wasted** — under this architecture it stays exactly where
it is and is re-aimed at a `<-` obligation instead of being an exported theorem. A re-pointing,
not a rewrite.

**What the abstract layer would then earn:** integration by parts, the mean value inequality,
change of variables, interval splitting, dominated bounds — each proved once rather than per
carrier.

## Why LAST, not now

**With one integral the layer costs more than it returns.** It would add its axioms plus the
model wiring and hand back facts `vector.b4m` already has. The second integral is what
makes it pay, and is also what reveals which axioms are genuinely shared rather than guessed
from a single instance.

Same lesson as `model-cannot-be-parameterized` (memory, 2026-12-05): check the CONSUMER before
fixing the interface. Here the second consumer does not exist yet.

## Which integral the GRH path actually needs

Measured 2026-12-05. `std/theories/dirichlet/lseries.b4m` imports NO integral — L-series
convergence is pure series machinery. So nothing on the current critical path is blocked.

Further along:

* **The explicit formula** via a contour/Mellin integral `∫ f(σ+it) dt` is "ℂ-valued integrand,
  real parameter" — which `vector.b4m` already is.
* **Partial summation / Abel summation** is Riemann–Stieltjes against a step function, so that
  route wants `∫f dg`.
* **The Lean reference** (`examples/grh-lean`) rests on `MeasureTheory` throughout — `lintegral`,
  Bochner, `volume`, L² norms — so a measure integral is what that development assumes.

"Enough measure theory to get through the GRH" is therefore its own sizing exercise, not done
here.

## On Riemann and measure theory, since it bears on the file layout

Riemann is **characterised** measure-theoretically and **subsumed** by Lebesgue, but not
**constructed** from a measure:

* Riemann-integrable (bounded, on `[a,b]`) ⟹ Lebesgue-integrable, same value. A theorem relating
  two independent definitions.
* **Lebesgue's criterion**: bounded `f` is Riemann-integrable iff its discontinuity set has
  measure zero. Characterises WHICH functions are integrable, not what the integral IS.
* The Riemann–Darboux integral itself remains partition-defined. Its weakness relative to
  Lebesgue comes from the partition structure, not from a measure.

So a measure theory does not displace `vector.b4m`; the connections are theorems
between them, and the files coexist. This is the reason `std/real/integral.b4m` and a bare
`integral.b4m` stay unclaimed — see memory `normed-belongs-under-real`.

## The gauge integral as the measure-free integral for the GRH path

**Status: DIRECTION, not built.
here.** The Lean reference assumes Lebesgue integration, and Lebesgue theory needs countable or
dependent choice (and full choice only for non-measurable sets). This corpus is choice-free
(`std/real/continuity/extreme-value.b4m` is routed to avoid even countable choice), so the
measure integral is the one place the GRH path would introduce a choice principle. The
alternative is a **gauge (Henstock–Kurzweil) integral** as a second carrier of the abstract
theory above, with the improper Riemann integral as a special case.

### What it covers

| machinery | gauge suitability |
|---|---|
| Fourier transforms of Schwartz functions | excellent |
| Poisson summation | excellent |
| Gaussian integrals | excellent |
| Mellin transforms | excellent, under convergence conditions |
| Fourier inversion for smooth functions | excellent |
| Plancherel | possible, with further development |
| Haar integration | see below |
| automorphic representation theory | not assessed |

**Poisson summation** for a Schwartz function `f`, `Σ f(n) = Σ f̂(n)` with
`f̂(ξ) = ∫ f(x) e^{-2πixξ} dx`, follows from uniform convergence of the periodisation,
integration by parts, absolute convergence of numerical series, Fourier series of smooth
periodic functions and elementary estimates on rapidly decreasing functions. None of these needs
Lebesgue integration or choice; the improper Riemann integral already suffices. The shortened proof
the Lean development follows uses Poisson summation for its sieve estimate
(`GlobalSieve`), so this step is on the path. Poisson summation also enters the Poincaré-series
computation, where it is repeated and paired with local Bessel functions on real Lie groups;
that use is a Haar integral on a group, not a Schwartz function on ℝ.

### Riemann–Lebesgue is not needed in its general form

The Riemann–Lebesgue lemma fails for arbitrary Henstock–Kurzweil integrable functions. For a
Schwartz function, `k` integrations by parts give

    f̂(ξ) = (2πiξ)^{-k} ∫ f^{(k)}(x) e^{-2πixξ} dx,    |f̂(ξ)| ≤ ‖f^{(k)}‖₁ / (2π|ξ|)^k,

so the transform decays faster than every inverse power, which is stronger than the lemma's
conclusion on this class. Every integral in that argument is a gauge (indeed improper Riemann)
integral.

### Haar measure does not need choice here

Haar's construction on a second-countable group needs no full choice, and every group on the
GRH path is of that kind. On a profinite group or a p-adic field the Haar integral of a locally
constant compactly supported function is a finite sum over cosets. On the matrix and unitary
groups it is an explicit density in a chart (the Lean development already works in the Cayley
chart), integrated by a gauge integral on ℝⁿ. The general existence theorem for arbitrary
locally compact groups does use choice, and is not needed.

### Survey of the GRH statements

A keyword classification of 948 integral or measure statements (about 18% of all GRH statements,
150 files; precision of the classes roughly 70-80%, so counts are good to about 10 points):

| class | statements | gauge verdict |
|---|---|---|
| continuous, Schwartz, Gaussian, Mellin, Fourier on ℝⁿ | 64 | transfers |
| generic integral calculus (linearity, monotonicity, series) | 214 | transfers, with an integrability hypothesis added |
| Lebesgue machinery (a.e., Fubini, dominated convergence, L^p, Plancherel) | 60 | most transfer at an integrable majorant or absolute integrability; about 20 (L^p completeness, convergence in measure) have no substitute |
| adelic and p-adic | 129 | locally constant compactly supported functions: finite sums over a content on compact opens |
| Haar on real Lie groups | 169 | charts plus a Jacobian, stated now over an abstract group measure, so restated |
| Haar on abstract locally compact groups | 167 | needs a positive-functional integral, not a gauge integral on ℝⁿ |
| measure of sets only | 56 | separate content theory |
| unclear | 89 | unresolved |

Riemann–Lebesgue in its general form is used by no statement. About 60 statements quote a Bochner
integral with no integrability hypothesis and so rely on Mathlib's value 0 for a non-integrable
function; each needs an `integrable` guard.

### Survey of the adelic statements

Read from `examples/grh-lean/2b4m/lib` (adelic, weil, class-field, general/measure,
discrete-series/cusp-kernel). About 120 statement headers were read closely and about 300 more
classified from their names only, so the counts are approximate.

| bin | statements | note |
|---|---|---|
| compact space or cocompact quotient | ~35 | definite groups; finite volume follows from cocompactness |
| finite sums at finite places, class sums, volumes of compact opens | ~55 | `classIntegral_eq_classSum`, `setIntegral_eq_finsum` |
| archimedean place only | ~40 | Gaussian and theta integrals, convolutions at the real group |
| abstract Haar on second-countable locally compact groups | ~85 | stated second countable in the abstract layer |
| genuinely non-compact adelic | ~16 | the risk |

The non-compact residue sits in the theta-lift files (`weil/dual-pair`, `mixed-model`, `lift`,
`periods`, `reduction`), where the signature is arbitrary and the quotient is non-compact. Every
sum-integral interchange in them carries an integrable or summable majorant, usually rapid decay,
which is the hypothesis the gauge dominated convergence theorem needs. No general finite-volume
theorem for G(Q)\G(A) is stated, and second countability of G(A) is assumed, not proved.

Two costs to disclose. `quotMean` and the class sums pick representatives with `Quotient.out`, so
choice enters at the statement level. The Mathlib measure layer (Haar existence, Bochner integral)
is assumed throughout, so an alternative construction must supply that interface.

### What is lost, and how it is disclosed

The general Riemann–Lebesgue lemma, `L²` as a complete quotient space, and convergence theorems
for sequences of merely measurable functions are not available from a gauge integral. A GRH
statement that states one of these in its Lean form is restated at the weaker hypothesis and
carries a `// lost:` line (see memory `restated-specialized-convention`). That list is the
account of how the choice-free development deviates from the Lean reference.

## What the gauge integral covers, and where it stops

**The superset.** On an interval, and on ℝⁿ with the multi-dimensional gauge, every
Lebesgue-integrable function is gauge-integrable with the same value. A function is
Lebesgue-integrable exactly when it and its absolute value are gauge-integrable. A Lebesgue
statement about an integrable function therefore restates as a gauge statement with the same
value, and the gauge integral needs no choice: the existence of a gauge on a tagged
partition (Cousin's lemma) uses only the compactness of an interval.

**Masking.** A statement about `f` on a set `A` restates as the integral of `f·1_A`.
Multiplying by the indicator of an interval keeps gauge-integrability. Multiplying by the
indicator of an arbitrary measurable set keeps it only for an absolutely integrable `f`,
which is exactly the Lebesgue-integrable class. A gauge-integrable function that is not
absolutely integrable can lose integrability under such a mask. A restatement by masking
therefore carries the hypothesis that `f` is absolutely integrable.

**Values on a null set do not matter.** The gauge integral is unchanged by altering `f` on a
countable set, or on any null set. Std's reals are finite, so a function "infinite at each
point 1/n" is a function with some finite value there, and any such value gives the same
integral. Poles at a countable set are handled by a gauge that shrinks at the nth point
as ε·2⁻ⁿ. The function Σ 2⁻ⁿ|x − 1/n|^(−1/2), set to 0 on {1/n}, is Lebesgue-integrable and
so gauge-integrable with the same value.

**Where the gauge integral stops.**

- **Extended values.** Mathlib's `lintegral` takes values in ℝ≥0∞, so a nonnegative function
  with a divergent integral has integral ∞. The gauge integral is real-valued. A statement
  about such an integral needs an extended notion for nonnegative functions: the supremum of
  the integrals of the truncations.
- **Non-integrable functions.** About 60 GRH statements quote a Bochner integral with no
  integrability hypothesis and rely on its value 0 for a non-integrable function. Each needs
  an `integrable` hypothesis added.
- **Convergence.** The gauge integral has monotone convergence with bounded integrals, and
  dominated convergence with an integrable majorant. About 20 statements (completeness of
  L^p, convergence in measure) have no substitute.
- **Choice outside the integral.** A statement can use choice for a reason unrelated to the
  integral, for instance `Quotient.out` at the statement level. Restating an integral does
  not remove it.
- **Statements against proofs.** The survey checks that statements restate. That the proofs
  go through without choice is a separate question.

## Stieltjes integrals and Abel summation

The GRH Lean sources (`grh-compact/src`, `grh/src`) name no Stieltjes integral. They use
Abel summation, the Mathlib lemma `sum_mul_eq_sub_integral_mul₀`, which expresses
`∑ f(n)·g(n)` as a boundary term minus the integral of `(∑ f)·g'`. The partial sum `∑ f` is
a step function and `g'` is continuous, so the integrand is a bounded function with
finitely many jumps on a compact interval. It is gauge-integrable, so a gauge restatement
needs no Stieltjes integral. The uses are:

- `New/Reduction/Zeros/PrimeNumberTheorem.lean` (the prime sum in a residue class),
- `New/Reduction/Zeros/PrimeError.lean` (the Dirichlet series of `λ(n)`, `re s > 2`),
- `Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` (`|𝖿_χ(s)| ≤ 1 + 4N|s|`).

`GAPS.md` lists a Riemann–Stieltjes integral `∫f dg` as wanted, so that Abel summation could
be stated as one. Since no GRH statement names it, the Abel-summation lemma by itself, stated
for step functions, is the smaller vocabulary to build first.

## Open

* Whether the abstract theory's parameter is the INTEGRAND sort or a function sort — our
  `Integrand`/`valueAt` pairing exists because an `oper` cannot take a function parameter.
* Whether interval-additivity is an axiom or follows from the others at this level of
  abstraction.
* Whether monotonicity belongs at all: it reads an ORDER on values, which `Value` lacks (the
  same boundary that `exp-models-across-carriers` records for ℂ). Likely a REFINEMENT of the
  theory for ordered carriers, not a base axiom.
