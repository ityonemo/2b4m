# `model` — structure reuse ("X is-a Y")

A `model` declaration says *this concrete thing satisfies that abstract theory*, and in
exchange the theory's whole derived corpus becomes citable at the concrete thing. It is
how `std/rational.b4m` gets the field corpus without re-deriving it, and how one proof
over an abstract `Group` serves ℚ-under-addition, ℚ∖{0}-under-multiplication, and every
subgroup.

## How `model` works, in general

A `model` declaration **creates a universe of discourse** — an interpretation in which the
source theory's vocabulary means something else — and **names it**, so the universe can be
referred to. The body is a bag of overloads saying what each source symbol means in that
universe, and which local facts pay off the source theory's axioms:

```2b4m
// std/integer/mod-n.b4m — ℤ_n is a group
model ZnIsAGroup {
  group.Group: Zn                         // `:`  interprets a sort
  group.E: ZERO                           // `:`  interprets a const
  group.op: add                           // `:`  interprets an oper
  group.inverse: neg
  group.opIsAssociative <- addIsAssociative   // `<-` discharges an axiom obligation
  group.opIdentityLeft <- addIdentityLeft
  group.opInverseLeft <- addInverseLeft
}
```

A sort mapping is not a privileged "carrier header" — it is one more overload. The name is
mandatory because the universe is the thing being named: two models over the same source
coexist on one carrier (ℚ under addition and ℚ∖{0} under multiplication are both groups)
and are told apart only by it.

**Two kinds of line, and they take DIFFERENT arrows:**

| arrow | left side | right side | reads as |
|---|---|---|---|
| `:` | a sort, const, oper or pred | the symbol it means here | "is interpreted as" |
| `<-` | an axiom of the source theory (also a definition block's symbol, below, or a schema) | a fact that establishes it | "is discharged by" |

An axiom obligation names a *fact* — an existing axiom or theorem whose formula already
has the remapped shape — never a proof block. Using the wrong arrow is a hard error in
both directions, each with its own gate: `:` on an axiom
(`tests/cases/model/model_axiom_colon_bad.b4m`) and `<-` on a symbol with no definition
clauses (`tests/cases/model/model_symbol_arrow_bad.b4m`). A source THEOREM is not mappable
where it is declared — it materializes through the mapped axioms
(`tests/cases/model/model_maps_theorem_bad.b4m`). Two exceptions: a theorem SCHEMA, which a
carrier discharges with `<-` by a schema of its own, since an instantiation is a
per-instance proof with nothing to materialize from; and a `fact` ALIAS of a theorem, where
`<-` discharges that spelling (below), so a laws file that re-exports what its carriers
supply lets each carrier's model pay it directly. Keeping them distinct means the block
says which lines are *definitions of meaning* and which are *debts being paid*.

### `Model@axiom` — an obligation the source theory's own model owes

When the source theory `B` models `A` and discharges `A`'s axiom with a theorem, an outer model of
`B` has nothing to map: the theorem is not mappable, yet a proof of `A` transferred through both
models cites the axiom. The outer block names the obligation through the model that owes it,
`b.BIsA@a.axiom <- fact`.

The key is the one a transferred fact already has. A mapping is keyed by `(namespace, name)`, and
`InternPool.namespaceThrough` gives the axiom's namespace as seen through `BIsA`; a longer path
nests the models. Composing `outer ∘ inner` (`composeModelWith`) asks `outer` for that key first and
follows `inner`'s own discharger only when there is none. `ModelTask.obligationThrough` resolves
the path: each step in the file of the model before it, each model required to discharge the rest.
The entry is keyed as an alias spelling, so `applyModel` never reads it as a mapping of the axiom
itself. Guard witnesses (`tgt(f)`, `tgt -| f`) are not obligations with a name, so a path cannot
reach them. Fixtures: `tests/cases/model/through/`.

### `definition` — a definition block discharges a definition block, arm for arm

A multi-clause `oper f(…) => U: f(…) = …; f(…) = …` publishes one obligation per clause,
and those clauses have **no user-facing names** — so there is nothing to put on the right
of a `<-` per arm. Instead the SYMBOL stands for the whole obligation set, and clause 0
discharges clause 0, clause 1 clause 1:

```2b4m
oper madd(a: M, b: M) => M:
  madd(MZ, b) = b;
  madd(a, b) = msucc(madd(mprev(a), b)) when a != MZ.
  termination(peano): _, {maddIsGrounded, maddGrounded}

model Mod {
  base.N: M
  base.NZ: MZ
  base.nsucc: msucc
  base.nprev: mprev
  base.nadd <- madd      // interprets `nadd` AND discharges its clauses, arm for arm
}
```

The `<-` line carries the interpretation with it: the clause bodies mention the symbol, so
pairing the clauses without mapping the symbol would be incoherent, and `base.nadd <- madd`
records `base.nadd := madd` as well. A separate `base.nadd: madd` line is accepted but adds
nothing. The converse does not hold: `:` alone interprets a source definition by a target
with no clauses to pair (a bare `oper`), and pays off nothing.

Three rules make the pairing meaningful:

- **A definitional axiom is overloadable ONLY by another definition.** You cannot discharge
  a definition's clause with an unrelated theorem that happens to match
  (`tests/cases/model/definition/model_definition_bad.b4m`).
- **The clause COUNTS must agree**, checked at the model
  (`tests/cases/model/definition/model_definition_arity_bad.b4m`).
- **The pairing is NOT shape-checked at the model.** A mismatched pair is caught at the
  first citation that rests on it, where the diagnostic can show both formulas ("step claims
  X but the axiom derives Y").

To cite one clause of a transferred definition, index it — zero-based:

```2b4m
[using model(Mod) definition(0) base.nadd]     // the madd(MZ, b) = b arm
[using model(Mod) definition(1) base.nadd]     // the descending arm
```

Outside a model the same form cites a definition's clause directly — `[by definition(N) f]`
for an operation clause, `[by definition p]` with no index for a single-clause predicate.
A definition clause is a **ground fact**, so `definition` is a `by` rule; it appears under
`using` only behind the engine word that carries it across a universe or a file —
`[using model(M) definition(N) src.f]`, or `[using theory(I) definition(N) f]` for a clause
declared in another file (a qualified `[by definition(N) I.f]` is rejected).

### A model's universe is referable from anywhere

The named universe is not private to the file that declares it. A model is referred to
like any other declaration — bare when it is in scope, qualified through an import when it
is not:

```2b4m
theory rational <<< "std/rational.b4m"
…
[using model(rational.RatIsAnOrderedCommutativeField) ordering.zeroLessThanOne]
```

That is `std/rational/integer-ordering.b4m` citing a universe declared in
`std/rational.b4m`; four files under `std/rational/` cite that one universe. So a theory
can establish *once* that its carrier satisfies some abstract theory, and every file
downstream cites that universe rather than re-declaring an identical model of its own.

### The overlay chain, and the universe fixpoint

Mechanically a model is an **overlay with a parent**. Each line of its block is recorded
against the SPELLING it was written at — the `(namespace, name)` pair on its left — and
resolving a name in a model namespace asks the chain for an image of that spelling
(`InternPool.lexicalImageOf`), walking from the model to its parents. **An un-overloaded
entity returns UNCHANGED** — the universe fixpoint, and the load-bearing line: it is what
makes citing an undischarged abstract axiom fail (see below).

**The mapping is lexical: a model maps exactly the spellings its block writes.** A name that
ALIASES a mapped name climbs to its immediate target and asks again, so a line at the ROOT
declaration reaches every alias of it. A line at an alias moves that spelling alone: the
root, and any sibling alias of it, stay where they are. That is what lets one source serve
two roles — the root has two images, and each alias takes its own
(`tests/cases/model/alias/model_alias_two_roles*.b4m`). A site that holds an elaborated term
rather than a name (a binder's sort, a delaborated symbol) has no spelling to ask about, and
reads the mapping written at the entity's root (`InternPool.applyModel`).

`.universe` is the empty overlay, hence the identity, which is why an ordinary proof and a
transferred proof run the same code path with `model = .universe` in the ordinary case.

### Citing a transferred theorem

```2b4m
theorem unitsCancelLeft: forall x, y, z: QStar; mul(x, y) = mul(x, z) -> y = z
proof
  @conclusion |
    forall x, y, z: QStar; mul(x, y) = mul(x, z) -> y = z
    [using model(QStarIsAGroup) group.cancelLeft]
qed
```

The cite names **both** the universe (which interpretation) and the source theorem (what
to transfer), because a sort has several models. The universe may be bare or
import-qualified, per the section above. Spelling follows the parameterized-tactic
convention — instance in parens as the mode selector, source theorem as a bare ref, no
`with` particle. `model` is an **engine word** (`Verify.Word.engine()` is exactly
`{model, import}`), so it is `[using …]`, never `[by …]`.

### What strict mode actually does

A `[using model(M) src.thm]` step **demands a transferred ProveTask** keyed by
`(M, src_file)` — `Prove.demandTransfer` — and suspends until it proves. The source
theorem's proof is genuinely re-elaborated and kernel-checked in target space; the
obligation discharge *is* that checking, so nothing is taken on faith.

Two consequences worth knowing:

- a transferred SCHEMA additionally demands the discharging schema's instance at this
  proof's own arguments (`demandSchemaTransfer`);
- a proof running under a transfer keeps its formulas in **both** spaces — `goal` in
  target space and `goal_source` in source space — because an accelerant builds in
  SOURCE space and the mapping applies afterwards. `Prove.underModel()` is the test.

Under `--fast`, `model` is trustable: the transfer is admitted without re-proving the
source. The decision still runs, so a goal the mapping does not actually yield is still
refused — see `acceleration.md` for where that boundary falls per word.

### Substituted laws — `arithmetic(A <- B)` on a citation

`[using model(M) src.thm arithmetic(A <- B)]` makes the substitution part of the model the
transfer runs under. `Prove.substituted` resolves each entry, checks that `M` sends `A`'s
sort to the sort of `B`'s laws, and wraps the effective model in a child,
`InternPool.withSubstitutions(model, entries)`: same home, `parent` the effective model,
carrying `(tactic, A's root sort, laws file, laws model)` per entry. Being a distinct model,
it keys its own transfer namespace, so the theorem and every lemma re-proved for it
(they run under `self.model`) inherit the substitutions, and a nested transfer composes
under it.

Each accelerant step of a proof under such a model asks `Prove.applyLaws` where its laws
are. The step's goal is elaborated in SOURCE space and `carrier.ofFormula` names the sort it
is about (from a premise when the goal has no relation). When `substitutionFor(model, tactic,
root sort)` finds an entry, the step's `Site.laws` points at the entry's file, that file's
universe namespace and model, and the claim's own `(theory)` selector is dropped.
Without a substitution, `assoc_commut` places its own laws (`placeLaws`): from the spelling the
step writes, through `Site.source_goal` under a transfer, reading `Site.substituted` to leave a
substitution alone. The accelerant builds its certificate in the laws' namespace;
`demandUsing` declares the synthetic decl in the laws' file, and the instance carries
`step_file` so its diagnostics point at the citing step. `Context.reportUnusedSubstitutions`
reports an entry no step used, after quiescence, in a run with no other errors and no `model`
trust.

Citations that write the same entries share one substituted model, and so one transfer of
anything they both reach. A use is therefore kept against the transferred fact whose proof made
it, and a substituted transfer records each fact it cites: through its steps (`resolveRefs`),
a nested model citation (`demandTransfer`), a schema instance (`demandInstance`) and a `fact`
alias hop (`bindAlias`). An entry is used for a citation when a fact its own theorem reaches
along those records used it, so whether a citation passes does not depend on what else the run
checks.

### Relativization — the guarded case

When a source sort maps onto a **predicated** (refined) target sort, the model is
relativized by that sort's qualifier: every source binder over the mapped sort picks up a
`guard(bound) ->` antecedent. Guarding is *inferred from a mapping*, never declared:

```2b4m
// std/rational/units.b4m — ℚ∖{0} is a group under multiplication
sort QStar = Rat where nonzero
model QStarIsAGroup {
  group.Group: QStar                                // predicated ⇒ relativized by `nonzero`
  group.E: ONE(oneIsNonzero)                        // a const names its BASE fact
  group.op: mul -| productOfNonzeroIsNonzero        // an oper names its CLOSURE fact
  group.inverse: recip -| recipOfNonzeroIsNonzero
  group.opIsAssociative <- mulIsAssociative         // unguarded: stronger than asked
  group.opIdentityLeft <- mulOneLeft
  group.opInverseLeft <- rational.recipMulLeft      // already guarded by nonzero
}
```

Applied uniformly in both directions. OUT: `group.cancelLeft`'s
`forall a,b,c: Group; op(a,b)=op(a,c) -> b=c` comes back relativized over the carrier, with
a `nonzero(_)` antecedent per binder. IN: the discharging fact must ALREADY carry the
guards — the checker does not synthesize or strip them, which is why `unitsAreAssociative` is
stated over `QStar` rather than over bare `Rat`.

So a guarded model nominates **guard dischargers** right on the `:` lines — a const's base
fact in parens, an oper's closure fact after `-|` — because a refined target makes every
mapped symbol owe its guard. They are looked up by `InternPool.modelDischargers` and
discharged at the call site by `Prove.withGuardPremises`.

## Why you can't cite an un-overloaded axiom over an abstract sort

This is the soundness question the mechanism turns on.

**The rule.** When a transfer's re-elaboration reaches a cited fact, there are four cases:

| the cited fact | what happens |
|---|---|
| overloaded by the model | cite the fact that discharges it |
| not overloaded, and **unaffected** by the interpretation | cite as-is. The remap is the identity on it, so it is a genuinely shared fact |
| not overloaded, affected, a THEOREM | re-prove it under the model too |
| not overloaded, affected, an AXIOM | **must fail.** Its meaning shifts under the interpretation and nothing discharges it |

The last row is the important one. An abstract theory's axiom is a *constraint you promised
to honour*; citing it un-overloaded inside a transfer would assume the very thing the model
exists to establish. The obligation set is therefore **not** the source theory's declared
axiom list (unbounded and cross-file — a group-powers proof may lean on an arithmetic axiom
three files away). It is *whatever the proof actually cited*.

**How it is enforced: the universe fixpoint, not a separate check.** An un-overloaded
entity maps to *itself*. So a transfer reaching an undischarged abstract axiom re-derives
that axiom's SOURCE-space statement while the step's goal is in TARGET space, and the two
do not match. The citation fails **by statement mismatch**.

**The error names the cause, by a sort test rather than by bookkeeping.** The mismatch
is recognisable by shape: the proof is a transfer, and the model maps the sort the citation
WANTED onto the sort the proof GOT. Only the overlay relates a pair that way, so the
mismatch IS the undischarged citation, and the diagnostic says so — "this step cites a fact
the model does not discharge … Add that fact's `<-` obligation to the model block".
No obligation ledger is kept; the test is local to the failing step, which is what keeps the mechanism free of the
enumeration it deliberately avoids.

It still surfaces at the SOURCE theory's own line (that is where the citation lives), and a
failure that is not an argument sort-check — a composed model whose middle layer is
incomplete — can still report as a bare mismatch inside the source theory's proof.

**A model is a FULL OVERLAY, not a filter scoped to its source theory.** Citing
`[using model(M) other.thm]` where `M` says nothing about `other` is legal and sound: the
overlay is the identity on everything it does not map, so the cited theorem transfers
unchanged — it is the second row of the table above, not a mistake. Conversely, when `M`
*does* map the cited theory's symbols, the same citation yields the statement under the
mapping. The boundary is therefore not "which theory the theorem came from" but
**"every axiom the proof actually cited is discharged"**.

Four probes pin this down (`tests/cases/model/discharge/`), differing only in what the
model maps:

| probe | model | cited | strict |
|---|---|---|---|
| `omits_axiom_bad` | ring → T, commutativity NOT discharged | `ring.addZeroRight`, whose proof cites it | **rejected** |
| `omits_axiom_ok` | the same, commutativity discharged | the same | OK |
| `unrelated_theory_ok` | ring → T | `peano.addZeroRight` (ℕ, untouched) | OK — identity on it |
| `overlay_applies_ok` | peano → T | `peano.addZeroRight` (mapped) | OK — statement about T |

The first pair differs by ONE discharge line (and the axiom it names), which is what makes it evidence rather than
assertion. `omits_axiom_bad` also passes `--fast`, per the section below.

**The corollary for authors:** a fixed const/pred + axioms section IS a model source, and
is indistinguishable from dead code — or from a restriction — until some fixture
demonstrates the model. `std/group/order.b4m`'s `A`/`N` section and `std/group/subgroup.b4m`'s
`inSubgroup` are both of this shape: each looks like one fixed subject and transfers to
any.

## Partial models are legal — at the prover's risk

A model **need not map every source axiom**. A partial mapping is an interpretation with
an undischarged obligation, and the MODE decides the consequence:

- **`--fast`** never inspects which source axioms the transferred theorem's proof reached,
  so a transfer resting on an unmapped axiom **passes**. Disclosed as accelerated-by-model
  in the summary, invisible otherwise.
- **strict** re-elaborates, hits the unmapped axiom, and **rejects**.

> **THE WARNING.** A `--fast` green build over a partial model may FAIL strict. Treat it
> as provisional until plain `check` agrees.

### Partial models as a reverse-mathematics probe

The asymmetry is also a feature: comment out one obligation line, re-run strict, and the
checker names exactly the transferred theorems that genuinely used that axiom — "does
`cancelLeft` need inverses, or only associativity and identity?" It is sound as a probe
because a strict rejection means the proof really did cite the missing axiom.

## The design invariant

**Stay comptime-shaped: explicit at the cite, structural not nominal, resolved-to-concrete
and done, no dictionary, no search.** Test any proposed extension by asking whether it is a
comptime transform or needs a resolution mechanism.

- the cite always NAMES its universe — no instance search, no action at a distance;
- a carrier never *declares conformance*; you assert a mapping and the checker verifies the
  shape, failing at the use site;
- the remap emits the concrete statement and is done — no dictionary passing, no residual
  machinery at checking time;
- the kernel never learns what a "structure" is.

Three things would break this and are NON-GOALS: automatic model discovery, transitive
chains resolved by search, and coherence machinery to reconcile two paths to one theorem
(there are no paths — there is one named cite).

## See also

- `acceleration.md` — the trust boundary per word, and where `model` sits among the
  accelerated tactics.
- `namespaces.md` — the `{model, file}` namespace concept built on this.
- `../GUIDE.md` — the language reference.
