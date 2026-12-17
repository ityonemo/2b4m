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

## Next: B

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
