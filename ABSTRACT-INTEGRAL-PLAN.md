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

## Open

* Whether the abstract theory's parameter is the INTEGRAND sort or a function sort — our
  `Integrand`/`valueAt` pairing exists because an `oper` cannot take a function parameter.
* Whether interval-additivity is an axiom or follows from the others at this level of
  abstraction.
* Whether monotonicity belongs at all: it reads an ORDER on values, which `Value` lacks (the
  same boundary that `exp-models-across-carriers` records for ℂ). Likely a REFINEMENT of the
  theory for ordered carriers, not a base axiom.
