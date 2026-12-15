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

## 1. Cleanup

**Blocked by: nothing. In progress.** The user's "refactor" in this queue means CLEANUP — recorded because
the word invites the wrong reading: the engine rebuild (landed; design/lazy-eval.md) was a
different, much larger effort that is NOT this entry.

**ORDER:** the audit surface (f), then (i) LAST — it is the one piece that touches an
accelerant's generated certificate, so it wants a quiet tree. (j) is independent and small.

The audit surface:

**(f) Create `AGENTS.md`** — it does not exist yet. NOTE THE EXISTING LAYOUT before adding a
fourth place for instructions: `agents/` holds the canonical files (`2b4m-cheatsheet.md`,
`style-guide.md`, `debug-guide.md`, `no-python-edits.sh`), and `.claude/rules/` +
`.claude/hooks/` SYMLINK into it, plus three rules of their own (`aata-guide.md`,
`editing-proofs.md`, `std-guide.md`). That arrangement is deliberate and consistent — verified,
not duplication. `AGENTS.md` should be the entry point that points AT these, not a copy of them.

### 1(i). Remove `definitionOfSub`: `polycanon` must cite the clause via `import(I)`

**Route established 2026-12-01; the surface is now settled, the accelerant work is not.**

The goal: delete the `definitionOfSub` declarations (eight files) so `sub`'s definition block is the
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

Second gotcha, and it bites any NEW reader of a clause: the name is MANGLED
(`definition{sub}{0}`), and every path that resolves one has to re-derive it — the bare symbol
names the `oper`, whose decl states no formula. There are now four such re-derivations
(`RefScan`'s `.definition` and `.import` arms, `Prove.resolveFactIn`'s import path, and the two
admit readers `trustedCiteName`/`admitImport`). The last two were MISSING until 2026-12-10 and
made `[using import(I) definition(N) f]` pass strict while failing `--fast`. The admit readers now cover it.
A fifth re-derivation in `polycanon` is what this item needs, so expect the same trap.

### 1(j). Route the scope-walking queries through the Loader

**Blocked by: nothing. Small.** `query cites`, `query search` and the other corpus walks read
every file in scope through `collectSearchFiles` — a synchronous `readSource` per file, serially,
before any parsing starts. The engine's `Loader` already does these reads asynchronously
(io_uring ring thread) and the queries bypass it. The WALK itself needs no scheduling — a parse
depends on nothing but its own bytes, and the citation index is built from tables complete
before any lookup — so this is a reads-only change: feed parses from the Loader, keep the pass
sequential. Not the task engine; nothing in a query ever waits on another task's result.

### 1(l). Review std for theories that should be built on one another

Some files re-declare a structure another theory already owns, and re-prove what it already
proves. Where one is a special case or an extension of the other, build it on the owner:
import its sorts, operations and axioms, and `model` it for a map or structure of one's own.

The pattern, done for homomorphisms: `std/group/isomorphism.b4m` and
`std/ring/isomorphism.b4m` extend the homomorphism theories, and both first isomorphism
theorems model them, taking `eta`'s injectivity from the trivial-kernel criterion.

Known candidate: `std/peano/indexed.b4m` has the signature of `std/accessed.b4m` (a sort read by
`at`), with `Index` fixed to ℕ. `accessed` assumes extensionality and builds nothing; `indexed`
assumes the building operations and no extensionality. `indexed` could take its sort and `at`
from `accessed`; no current user of either needs what the other assumes.

Look for: sorts and group or ring axioms declared by hand, two files with the same axiom
block, and hand proofs of facts a modeled theory would give (identity and inverse
preservation, cancellation, one-sided laws, injectivity from a kernel).

### 1(m). Two follow-ons from the monoid power

- **A theorem used as a discharge does not cross a second model.** `std/ring/power.b4m` discharges
  the monoid's right unit law with `mulOneRight`, a theorem. Under a model of the ring the engine
  leaves that theorem in the ring's own sorts, and the source proof fails with "cites a fact the
  model does not discharge"; mapping the theorem is refused as "model maps only axioms". The way
  through in use is a `fact` alias at each layer, which the outer model may map. Decide whether the
  engine should materialize the theorem instead (`Context.composeModel`, `ByName.image`).
- **`peano.aDescentByOneIsGrounded` can replace most hand-written grounding proofs.** Every
  `power` uses it; the other recursions on `prev` (std has 100 `termination(peano)` blocks in all)
  still carry their own induction.

## 2. Carathéodory / the chain rule

**Blocked by: nothing.** `(f∘g)'(a) = f'(g(a))·g'(a)`.

**THE ROUTE IS DECIDED: Carathéodory** (user, 2026-12-10 — "caratheodory, please"). The
alternative was the classical quotient-of-quotients argument, which needs a case split where
`g(z) = g(a)` near `a`; that split is genuinely fiddly formally, and the standard textbook proof
is subtly wrong without it. Carathéodory characterizes differentiability as "there is a
CONTINUOUS `φ` with `f(z) − f(a) = φ(z)·(z − a)`", after which the chain rule is
`φ_f(g(z))·φ_g(z)` with **no split anywhere**. The price, accepted: a second characterization
plus the theorem that the two agree, so every existing derivative theorem then has two front
doors.

Needs, in order:

1. **A pointwise COMPOSITION builder — the TENTH.** `std/real/function.b4m` has nine
   (negation, sum, product, scaling, shift, tilt, identity, constant, power); composition is
   missing, on the same `functionFromSpec` template as the rest.
2. **The Carathéodory characterization** stated, and the equivalence theorem against
   `isDerivativeAt`.
3. **The chain rule** as `φ_f(g(z))·φ_g(z)`.

---

## Queued behind the above, with no order fixed yet

Order between these two is fixed (Goursat first), but they are not scheduled against entries
1-4 above.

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
  5. GOURSAT: int over a triangle boundary = 0                            not started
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

WHAT STEP 5 STILL NEEDS. Goursat subdivides a triangle into 4, keeps the one whose boundary
integral is at least a quarter of the whole, and iterates; the nested triangles shrink to a point
where differentiability makes `f` affine, and an affine function's integral over a closed
contour vanishes. Three pieces are absent:

  - the integral of an AFFINE function over a closed contour is zero. This needs integral
    linearity: the SUM half exists (`aPointwiseSumIntegratesToTheSum`), the SCALING half does not.
  - NESTED INTERVALS / shrinking sets converge to a point (nothing in std does this)
  - the triangle SUBDIVISION geometry, and the 4-way split of the boundary integral

The scaling half of integral linearity is the one to build next: Goursat needs it, and so does
every other integration argument.

STEP 5'S RECURSION IS NOT A BLOCKER. `std/function/iterate.b4m` gives `iterate(f, n, x)` with
`iterateZero`/`iterateSucc`, a closed form `sequenceFromSpec` accepts, so the bisection sequence
`at(s, i) = iterate(pick, i, t0)` exists and obeys `at(s, n+1) = pick(at(s, n))` with no
recursive-construction schema. GENERAL LESSON: before concluding that recursion blocks a
construction, check for an iterate operator.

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
