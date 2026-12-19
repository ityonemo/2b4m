# Definition well-formedness — the four obligations

A `pred`/`oper` DEFINITION BLOCK claims to pin down its symbol. Four obligations check that it
does, each guarding a distinct way the claim can fail:

| obligation | asks | failure it prevents |
|---|---|---|
| `consistency:` | do the arms AGREE where they overlap? | a block proving `ZERO = ONE` |
| `existence:` / `uniqueness:` | does the characterized value EXIST, uniquely? | a symbol denoting nothing, or a set |
| `termination:` | does the recursion REACH A BASE? | `g(n) = s(g(n))`, which has no fixed point |
| `totality:` | do the arms COVER the domain? | a symbol left UNDETERMINED somewhere |

`GUIDE.md` documents the syntax and semantics. This file records the parts that are not
derivable from the surface — why these four, and why not the alternatives.

## `consistency:` and `totality:` are duals

Consistency guards against arms CONTRADICTING; totality against arms NOT REACHING. A block can
satisfy the first and fail the second — arms that never overlap make every consistency pair
vacuous while some input matches no arm at all.

Truncated subtraction shows the gap. Written with two arms, `monus(i, ZERO) = i` and a
descending step for `i != ZERO and j != ZERO`, the arms never overlap, so consistency is
satisfied — and `monus(ZERO, j)` for `j != ZERO` matches NEITHER, leaving undetermined the
flooring case that is the entire reason the symbol exists. Only a coverage check sees it;
`std/peano/monus.b4m` states the third arm.

## Consistency is DEMANDED where two arms may hold at once

The parser asks, per arm pair, whether the two conditions can both be true under a truth table
over their atoms (the same reading totality uses below). An arm's condition is its guard and its
patterns, stated at the declaration's parameters. A block with such a pair and no
`consistency:` is rejected at its name. A pair that excludes itself propositionally owes
nothing, but its entry is still written, so an entry list always has one per pair.

An IMPLICIT block takes no `consistency:`. Its `existence:` obligation asks for one value
satisfying every arm at once, which arms disagreeing on an overlap cannot have.

The synthesized statement for a pair binds the declaration's parameters first, in order. A
parameter either arm pattern-matches is bound as its positional slot `argN`, and the other
arm's bare parameter at that position is renamed to it. Without the rename a pattern arm
(`power(a, ZERO_INT)`) and a guarded arm (`power(a, n) … when lessThanInt(ZERO_INT, n)`) give
conditions on two unrelated variables, and the statement does not even elaborate. The
declaration's `requires` guard is the first condition, because the arms are defined only where
it holds and their right-hand sides owe it.

`definition_consistency` (`_`) closes a constructor split and a pair whose conditions contain a
proposition beside its negation. Its generated proof reports no guard to the caller, since the
goal is closed: the terms the vacuous case concludes are met by the contradiction (a block
where a proposition and its negation are both known meets every guard), and the restatements
outward meet what the concluding step met.

## Totality is AUTODETECTED where the arms are propositionally exhaustive

The obligation is demanded only when the disjunction of the arms' conditions is not a
propositional tautology (truth table over their distinct atoms, opaque non-propositional
subformulas, the 16-atom cap `tautology` uses). Declaring `totality:` on a block that covers
propositionally is an error: the obligation is not owed.

The commonest multi-arm shape — a pattern arm plus its exact negation — passes with no
theorem, and is total BY CONSTRUCTION: `prev`-descent needs a guard, and the natural guard is
the base pattern negated.

Three shapes it recognizes: two-way complementarity (`n = ZERO` / `n != ZERO`), a PREDICATE
split (`p(x)` / `not p(x)`), and `swap`'s three-way (`x = u` / `x = v` /
`x != u and x != v`). The last is why this is a general propositional test rather than a
pairwise complementarity check — `swap`'s third arm is the conjunction of the others'
negations, which no pairwise test sees.

**A disequation is its equation NEGATED, not a separate atom.** Without that normalization the
truth table admits "both false" and the commonest shape goes undetected.

**It is deliberately conservative.** It refuses `n = ZERO` beside `lessThan(ONE, n)`, which
leaves a real gap at `ONE`. Deciding that pair needs arithmetic, and a detector that reasons is
a prover that can be wrong. A refusal means the author names a theorem — which is precisely
where someone should be made to look.

## Termination: why the obligation is a generated predicate

Five other framings do not work:

| framing | why it fails |
|---|---|
| syntactic decrease | `f(g(x)) = f(x)` passes while `g` is the identity |
| a decreasing MEASURE | "decrease" needs a well-founded relation 2b4m lacks — and some legitimate recursions INCREASE (a ladder operator maps level `n` to `n+1`) |
| reachability with an explicit `N` | faithful but unstatable: iterating a multi-call step is not function application |
| generated AXIOMS giving the predicate meaning | a soundness check that emits assumptions returns exactly what it was meant to remove |
| base cases as DISJUNCTS of the predicate | instantiating at `ZERO` requires WRITING `sub(ZERO, TWO)`, whose guard is false; guard discharge is per-term, not flow-sensitive |

**The framing that works:** the checker GENERATES a predicate transcribing the recursive arm's
call sites — one conjunct per call, each a disjunction of that call grounded with its argument
hitting a terminating arm's pattern — and the author proves the arm's own guard implies it. The
base alternatives are what make the recursion bottom out: a conjunction of the bare grounded
calls would have a step and no base, and be unprovable.

**The obligation names no ordering and no induction principle.** How to prove it is the
author's choice, which is the design's one load-bearing insight.

**Several recursive arms share ONE predicate.** A call from one recursive arm may land in
another (a negative arm reflecting through `neg` into the positive one), and a predicate per
arm, following only its own arm's calls, is circular there: `g(-1)` needs `g(1)` needs `g(-1)`,
although the recursion terminates. The shared predicate is the Bove–Capretta domain
predicate: one conjunct per recursive arm, guarded by that arm's condition and stated over the
declared parameters, at the union of the arms' controlling slots —

    G(x) iff (cond_1(x) -> <arm 1's calls grounded>) and (cond_2(x) -> <arm 2's calls grounded>)

— and each arm still owes `cond_i -> G(params)`. `G` stands only where the symbol stood, never
under a negation, so the least fixpoint (the arguments where the recursion terminates)
satisfies the definition and anything proved from it holds there. A block with one recursive
arm keeps the unguarded single-arm form, which is the same predicate with the one guard
dropped.

**Only the CONTROLLING slots are transcribed** — those the arm's guard names. A riding slot
carrying a guarded operation would make the predicate uninstantiable where that guard fails:
`prev(j)` on a riding exponent would owe `ZERO != ZERO` at `j = 0`, although termination does
not depend on that slot at all.

## One definition: an `oper` cannot be unsound; a `pred` only through an assumption

A CYCLE through several definitions (`a(x) = next(b(x))` with `b(x) = a(x)`) is outside the
obligations, which see one definition at a time. It can be inconsistent. `--axioms` discloses
every definition a result rests on, and judging them for recursive soundness is the reader's.

An `oper`'s clause is an EQUATION, so it has no propositional structure to negate. The nearest
analogue to negative self-reference is `f(n) = succ(f(n))`, which `termination:` rejects. The
three remaining failure modes are each covered (no fixed point → `termination:`; overlapping
arms with different values → `consistency:`, which refuses the trivial discharge so the author
would have to prove `ZERO = ONE`; a nonexistent characterized value → `existence:`).

A `pred` block admits NEGATIVE SELF-REFERENCE: `pred q(n): q(n) iff (not q(n)).` has no
solution. The clause calls `q`, so the block is recursive and owes `termination:` — and the
generated `qGrounded(n)` is characterized only by `qGrounded(n)`, so the obligation is
unprovable and an honest author is stopped. Discharge it with an ASSUMED fact (a cited `hole`,
an axiom) and the block proves `q(c) and not q(c)`. No check looks for this: `--axioms` lists
the definition, and a definition that says its predicate is its own negation is the reader's to
reject, as a cycle through several definitions is.

The separate standing caveat: a bare `oper` plus a hand-written axiom is just an axiom, and
nothing stops a false one. That is the `axiom`-vs-`hole` discipline, not a well-formedness gap.

## RECURSION AND CASE-SPLITTING BOTH NEED AN INDUCTIVELY GENERATED SORT

On a bare abstract sort (`sort N` with `Z`/`s` declared and no induction schema) a recursive
definition's obligation is GENUINELY unprovable — nothing forbids an element whose
predecessor chain never reaches `Z` — and a `Z`/`s(n)` coverage split is equally unprovable.
The honest fix is to state the induction schema, which is the assumption such a definition
always rested on (`tests/cases/model/definition/model_definition_source.b4m` states one for
exactly this reason).

## What a definition is NOT

`peano.add` and `peano.mul` are PRIMITIVES constrained by axioms, not definitions.
`addZeroLeft` + `addSuccLeft` characterize a symbol that has no prior meaning — nothing defines
`add` in terms of something else, so those two axioms ARE its theory. Contrast `monus`, which
gets its meaning from `prev`. Converting a primitive to a definition block would saddle it with
three obligations about something that was never underdetermined.

## A recurring hazard: the parser cannot classify a NAME

A clause variable and a constant cannot be told apart by SPELLING: casing is convention only
(`aata` declares `const intZero`, and `pi`/`e`/`i` are constants). `collectClauseVars` reads
the file's declarations (`declared_names`), never case. Misclassifying a name is not cosmetic:

- a recursive arm whose l-value RENAMES a declared parameter makes the generated predicate's
  base branch reflexive (`j = j`), so the termination obligation would fall to
  `[by reflexivity]` with no induction — a VACUOUS DISCHARGE. The parser rejects the rename
  in the recursive arm;
- reading a constant as a variable quantifies it (`exists intZero_at1; n = intZero_at1`),
  destroying complementarity, so a covering block appears to owe a totality obligation.

**The lesson: read STRUCTURE, not names.** Classify a name by what the file declares and an
argument by its shape, and verify a synthesized statement by reading it back off the checker.
