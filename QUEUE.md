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
  5b. a continuous function's midpoint sums along a segment CONVERGE       not started
  6. Cauchy integral theorem, then the formula                            not started
  7. geometric expansion of 1/(z-a) inside the formula => analytic        not started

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

WHAT STEP 5b STILL NEEDS. Cauchy's theorem and formula speak of an integral, so the sums along a
segment need a limit to name.

  - UNIFORM CONTINUITY on a segment, from Bolzano-Weierstrass (`std/real/bolzano-weierstrass.b4m`)
    or a bisection; nothing in std states it
  - the midpoint sums of a continuous function are then CAUCHY: refining one level changes each
    piece by the oscillation times its length. `aCauchySequenceConverges` gives the limit
  - the SEGMENT INTEGRAL as that limit, inheriting additivity, reversal and the length bound from
    the sums, and Goursat by uniqueness of limits
  - additivity at an ARBITRARY point of the segment, not only its midpoint, which the primitive
    `F(z) = int_[c,z] f` in step 6 reads through a thin triangle

Whether the segment integral agrees with `contourIntegratesTo` (`std/complex/contour.b4m`) is a
separate theorem. Step 6 needs it only where a contour that is not a polygon appears, which the
circle in the formula is. The scaling half of `integratesTo`'s linearity exists for a NONZERO
constant (`aConstantMultipleIntegratesToTheMultiple`, `std/complex/integral.b4m`).

## B. Heine-Borel: state it over a collection of sets, then prove it

`std/real/heine-borel.b4m` carries an ℕ-indexed cover vocabulary (`Family` + `inMember`) and two
monotonicity facts; the theorem is not proved, and should not be proved over that encoding,
which does not recover the uncountable case.

THE PROOF IS UNBLOCKED: the midpoint ordering is ℝ arithmetic; the recursive interval choice is
two mutually recursive `oper`s (the state is a PAIR of reals, so Bolzano-Weierstrass's
single-`Nat`-state `chain` does not transfer); the widths vanish by `aLimitFixedByAFactorIsZero`;
the contradiction at the shared point reads `isOpen` once, for a ball, which
`std/real/metric/open.b4m` has.

THE STATEMENT'S VOCABULARY EXISTS. A cover is a set of open sets, and `std/collection.b4m` has
the sort of sets of sets (`Collection`) with its union (`bigUnion`), over `std/set.b4m`'s
`Element`. std already models `element.Element: Real` elsewhere (`std/real/sequence.b4m`). The
open step is reaching `collection.b4m` at ℝ's points and restating the cover vocabulary over it;
that route is untried.

ORDER OF WORK: the cover vocabulary over `collection.b4m`, then the theorem. Proving the indexed
version first would mean writing the bisection twice.

WHAT DOES NOT NEED THIS: the EXTREME VALUE THEOREM, which is what the FTC chain wants, follows
from Bolzano-Weierstrass with no cover machinery at all.

### Other, unordered

- **INVESTIGATE: tactics that bind operators by bare NAME pick up another carrier's.** A goal over
  one sort can hold an opaque leaf with a second carrier's operations inside it: the real-valued
  `abs(sub(z, w))` at complex `z`, `w`, which is what every distance becomes when a metric theorem
  transfers to ℂ. A tactic that scans the whole goal for something called `sub` can then bind ℂ's.
  `polynomial` counts only operations valued in the equation's own sort
  (`src/Accelerants/polycanon.zig`, `collectPolyOps`; fixture `polynomial_other_sort_leaf.b4m`).
  `assoc_commut` reads only the head of the left side, so it is not exposed. Two things to settle:

  1. **`arithmetic` scans the same way, with no sort check** (`src/Accelerants/Arithmetic.zig`,
     `collectArithSyms`), and it reads premises as well as the goal. Build the two-carrier fixture
     for it. `presburger.zig`'s `linearLeaf` also treats a free variable of any sort as an unknown
     over ℤ, so check that `--fast` cannot ACCEPT a false mixed-sort goal, not only that strict
     mode fails to certify a true one.
  2. **Take the ring from an OVERLAY instead of from names** (user direction, 2026-12-16). A `model`
     already says which operation plays `add`, `mul`, `sub`, and discharges the ring laws for them,
     so `polynomial(model(M))` would bind by identity and scan nothing. Two carriers in one goal
     could not be confused, and a carrier whose operations are `addP`/`mulP` would get the tactic
     for the first time. PAINPOINTS 22 holds the parked form of the idea with its open questions;
     PAINPOINTS 14 is the matching problem with the LEMMAS the certificate cites, which an overlay
     would also settle, since the model names the fact behind each law. Decide whether
     `polynomial(real)` stays as it is or becomes shorthand for the overlay a theory declares for
     itself.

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
