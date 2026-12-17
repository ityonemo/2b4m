# Work queue

**The ORDERED near-term sequence.** This file answers "what next?" — one list, in order, with
the blocking relationships named. It is deliberately short.

**An item lives in exactly ONE file.** When work is queued it MOVES here from `PINNED.md` and
is deleted there, so entries below are self-contained — there is no "see PINNED for detail".
`PINNED.md` keeps what is *not* scheduled: an unordered pool of independently-startable items.
If something here gets deprioritised, move it back.

**Completed entries are DELETED, not ticked** — the commit history records what happened. Keep
each entry's "blocked by" accurate, because that is the part that rots fastest and the part a
reader actually needs.

---

## Next: A, then B

The Cauchy chain comes first.

## A. Goursat/Cauchy — holomorphic implies analytic

GOAL: `holomorphic => analytic`, which is what the IDENTITY THEOREM needs and therefore what
GRH gap #7 (analytic continuation) needs. The identity theorem's "zero set of f-g is open" half
is FALSE from differentiability alone — real counterexamples exist — and holds for holomorphic
functions precisely because they are locally power series. So that half IS this theorem.

THE CHAIN:

  1. Riemann integral of a `Value`-valued function over a real interval   DONE
  2. C instance (model it)                                                DONE
  2b. the ML BOUND, |int| <= M(b-a)                                       DONE
  3. paths [0,1] -> C and their derivatives                               DONE
  4. the contour integral, int f(gamma(t)) gamma'(t) dt                   DONE
  5. GOURSAT, on midpoint sums round a triangle                            DONE
  5b. the integral along a segment, and Goursat for it                     DONE
  6. a primitive on a closed convex region; it evaluates every integral    DONE
  6b. Cauchy's integral formula                                            DONE
  7. geometric expansion of 1/(z-a) inside the formula => analytic        in progress

WHERE THINGS LIVE. `std/real/vector.b4m` is the abstract normed real vector space at a `Value`
carrier plus the Riemann integral over it: partitions and the mesh are real, summands and the
integral are `Value`s. `std/complex/integral.b4m` is its ℂ instance (R's is unbuilt — nothing
needs it). `std/complex/contour.b4m` carries a contour WITH its velocity (`position(c, t)`,
`velocity(c, t)`), since a path's derivative divides a complex difference by a real step — a
third notion beside the self-map and complex derivatives. `std/real/approximation.b4m` holds the
epsilon principle the ML bound ends on.

`thePartitionsAtAnyMeshExist` is the obligation that keeps `integratesTo` from being VACUOUS: if
no partition met the mesh, every value would be an integral. `theIntegralIsUnique` needs `a < b`
for the same reason.

WHAT STEP 5 SAYS. `goursatsTheorem` (`std/complex/goursat.b4m`): for `f` differentiable at every
point of a region closed under midpoints and limits, the midpoint sums round any triangle in the
region tend to zero. It is about SUMS (`std/complex/midpoint-sum.b4m`), because their algebra is
exact at every level: reversal, the four-way split, and affine functions all hold with no limit
taken, so the descent owes no integrability.

WHAT STEP 5b SAYS. `integratesAlong(f, p, q, value)` (`std/complex/segment/integral.b4m`): the midpoint
sums from `p` to `q` converge to `value`. A function continuous along the segment has such a value, it
is unique, reversing the segment negates it, and where `f` is within a bound of a constant it is within
the bound times the length of the constant times the step.

`aDetourKeepsTheIntegral` (`std/complex/goursat/integral.b4m`) is Goursat read with one side reversed: in
a region closed under midpoints and limits, the integrals from `a` to `b` and `b` to `c` add to the one
from `a` to `c`.

WHAT STEP 6 SAYS. `std/complex/goursat/primitive.b4m`: a function differentiable on a closed convex region
has a primitive there, and along any segment whose points are interior the integral is the change in ANY
primitive. Round a closed chain of segments the changes cancel, which is Cauchy's theorem.

WHAT STEP 6b SAYS. `cauchysIntegralFormula` (`std/complex/goursat/integral-formula.b4m`): for `f` differentiable
in a disc round `a`, and `w` inside a circle round `a` in the disc, the integral of `f(z) / (z - w)` round
the circle is `2 pi i f(w)`. The circle is `z = a + exp(u)`, with `u` along the segment from `rho` to
`rho + 2 pi i`, so the theorem is about a segment integral and its integrand carries the factor `exp(u)`.

The proof finds an antiderivative, in two parts:

  - the difference quotient of `f` at `w` is continuous, and differentiable off `w`, so it has a primitive
    in the disc (`std/complex/goursat/punctured.b4m`). The circle closes, so its change is zero
  - `exp(u) / (exp(u) + c)` is the derivative of a logarithm that gains `2 pi i` over a period
    (`std/complex/exp/shifted-logarithm.b4m`). With `c = a - w`, `f(w)` times it is the rest

HOW STEP 7 GOES. On the circle `z = center + exp(u)`, write `E = exp(u)` and `d = w - center`. The finite
geometric sum is exact:

    E / (E - d) = sum over n < N of d^n / E^n  +  (d / E)^N * E / (E - d)

so the formula's integrand `f(z) E / (z - w)` is `sum over n < N of d^n g_n(u)`, with `g_n(u) = f(z) / E^n`
independent of `w`, plus a remainder whose modulus is at most `M t^N r / (r - |d|)`, where `M` bounds
`|f|` on the circle and `t = |d| / r < 1`. The ML bound makes the remainder's integral at most a
constant times `t^N`, so the partial sums of `d^n (integral of g_n) / (2 pi i)` converge to `f(w)`. No
sum and integral are interchanged; only finitely many integrals are ever added.

  7a. `integratesAlong` of a sum, of a constant multiple, and of a finite sum
  7b. a function continuous along a segment is bounded there (`aLocalPropertyHoldsOnTheInterval`)
  7c. the remainder identity above
  7d. the theorem: differentiable on a disc of radius `R` => on each smaller disc, a power series
      whose coefficients do not depend on the point

Whether the segment integral agrees with `contourIntegratesTo` (`std/complex/contour.b4m`) is a
separate theorem. Nothing in this chain needs it. The scaling half of `integratesTo`'s linearity exists for a NONZERO
constant (`aConstantMultipleIntegratesToTheMultiple`, `std/complex/integral.b4m`).

## B. Heine-Borel: state it over a collection of sets, then prove it

`std/real/heine-borel.b4m` carries an ℕ-indexed cover vocabulary (`Family` + `inMember`) and two
monotonicity facts; the theorem is not proved, and should not be proved over that encoding,
which does not recover the uncountable case.

THE PROOF IS AN INSTANCE of `aLocalPropertyHoldsOnTheInterval` (`std/real/interval-induction.b4m`): a
property of intervals that joins and holds locally holds on the whole interval. "Finitely many members
of the cover contain `[a, b]`" joins by taking both families, and holds locally because the member
containing a point contains a ball round it (`isOpen`, `std/real/metric/open.b4m`). No bisection and no
sequence of intervals is needed.

THE STATEMENT'S VOCABULARY EXISTS. A cover is a set of open sets, and `std/collection.b4m` has
the sort of sets of sets (`Collection`) with its union (`bigUnion`), over `std/set.b4m`'s
`Element`. std already models `element.Element: Real` elsewhere (`std/real/sequence.b4m`). The
open step is reaching `collection.b4m` at ℝ's points and restating the cover vocabulary over it;
that route is untried.

ORDER OF WORK: the cover vocabulary over `collection.b4m`, then the theorem.

WHAT DOES NOT NEED THIS: the EXTREME VALUE THEOREM, which is what the FTC chain wants, follows
from Bolzano-Weierstrass with no cover machinery at all.

### Other, unordered

- **Import identity depends on how a path is SPELLED.** `ParseTask.zig` resolves an import path
  lexically (`std.fs.path.resolve`), so one file imported once by an absolute path and once by a
  relative one is two namespaces. Repro: `base.b4m`; `mid.b4m` with
  `theory b <<< "<abs>/base.b4m"` and `fact cIsC = b.cIsC`; `top.b4m` with
  `theory b <<< "base.b4m"`, `theory m <<< "mid.b4m"`, citing `[using import(m) cIsC]` for
  `b.C = b.C`. `check top.b4m` from that directory fails `step claims 'C = C' but the axiom
  derives 'C = C'`; `check <abs>/top.b4m` passes. Identity should key on the canonical file.

- **The l-value rule for recursive definition blocks is unbuilt.** A destructuring l-value
  (`dbl(succ(m)) = succ(succ(dbl(m)))`) is accepted by the parser; only `termination:` stands
  in its way. `src/parser.zig` (~L2662) holds the rule switched off, blocked on telling a
  lower-case `const` from a binder; its comment at ~L2621 says it is live, which is wrong.

- **Nonlinear real decision beyond `polynomial`.** `arithmetic` decides linear facts and
  `polynomial` ring identities; nothing certifies a nonlinear INEQUALITY (an SOS /
  Positivstellensatz certificate) or entailment from polynomial hypotheses (a Gröbner basis).
  Decide whether either is wanted, once a concrete proof needs it.

- **IMPORT HYGIENE: confirm no import kind leaks transitively.** design/namespaces.md states
  the rule — importing `X` exposes `X.*` only, never `X`'s own imports as bare namespaces —
  and a probe on 2026-12-10 confirmed it for a sort and a const (a file importing only
  `std/group/subgroup.b4m` and writing `group.E` fails with `reference not found: 'group'`).
  What remains is narrow: probe the other reachable kinds (`oper`, `pred`, a `fact`
  citation, a `model` source name), and record any one that still leaks. Do NOT "implement"
  the change before checking — there may be nothing to implement.

- **A marker for definition-in-long-form axioms.** The user confirmed these are "definition"
  axioms to be renamed under a future `definition-reform`; until then nothing distinguishes one
  from an ordinary axiom. Leave the definitions alone, add the marker.

- **`2b4m edit prune` reverts a good edit.** On `std/peano/monus.b4m` (before its aliases were
  trimmed) prune removed 16 uncited aliases, then its own re-check failed with "this step cites
  a fact the model does not discharge" at four steps of `std/monoid/monus.b4m`, and it reverted.
  The same pruned file passes a fresh `2b4m check` every time, and so does removing all 16 by
  hand. So prune's in-process re-check disagrees with a cold `check` after a model transfer:
  likely stale model or synthetic state carried over from the pre-edit load. Reproduce by
  restoring those 16 aliases (`git show 0f4c442a^:std/peano/subtraction.b4m` has the
  vocabulary block) and running `2b4m edit prune std/peano/monus.b4m`. Its "kept N aliases —
  pruning them broke the strict check" message on `std/peano/subtraction.b4m` may be the same
  bug for some of them.
