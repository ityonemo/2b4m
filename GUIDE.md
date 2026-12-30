# 2b4m language guide

This guide covers the whole surface: every keyword, the proof rules, how
the kernel establishes trust, and the built-in automation. For naming and
style conventions see `agents/style-guide.md` and `design/conventions.md`; for the accelerated-tactic registry see
`design/acceleration.md`.

## Index (how to extract one rule/tactic/keyword)

This file is greppable by anchor. Every proof rule, accelerant, and declaration
keyword has a **leaf section** headed `### RULE: <name>`, `### TACTIC: <name>`, or
`### KEYWORD: <name>`. Each leaf is flat (it contains **no** sub-heading), so you
can print exactly one topic — from its anchor up to the next heading of any level —
with awk:

```
awk '/^#+ /{p=0} /^### RULE: common_conclusion$/{p=1} p' GUIDE.md
```

`/^#+ /` matches any markdown heading; `p` turns on at the anchor and off at the
next heading, printing just that section. Swap the anchor to look up any entry
below. The overview tables (`### Justification rules (overview table)`,
`## Query commands`) are *not* leaves — they are at-a-glance indexes.

| Anchor | Topic |
|---|---|
| `KEYWORD: sort` | declare a sort / predicated (subset) sorts |
| `KEYWORD: const` | uninterpreted constant of a sort |
| `KEYWORD: macro` | name a term (transparent expansion) |
| `KEYWORD: oper` | function symbol; `requires` guards |
| `KEYWORD: pred` | predicate (function into `Prop`) |
| `KEYWORD: axiom` | assert a formula without proof |
| `KEYWORD: definition` | define a declared symbol apart from its declaration |
| `KEYWORD: theorem` | assert a formula with a checked `proof … qed` |
| `KEYWORD: lemma` | the same, for a result the file does NOT export |
| `KEYWORD: exercise` | the same, for a result NOTHING may cite — a file demonstrating its theory |
| `KEYWORD: fact` | localize a named fact (axiom, theorem, hole) from an imported namespace |
| `KEYWORD: hole` | aspirational placeholder (the "sorry"); `--draft` |
| `KEYWORD: intheory` | forward-declare a theorem — REQUIRED (verified TOC) |
| `KEYWORD: theory` | load another file under a namespace |
| `KEYWORD: model` | declare a local structure models an abstract theory |
| `JUSTIFICATION: by` | instruct the kernel to use one of the below RULEs |
| `JUSTIFICATION: using` | kernel should use one of the below accelerated TACTICs |
| `RULE: cite` | cite an axiom, theorem, or hole verbatim (kind-agnostic) |
| `RULE: definition` | cite a clause of a definition block (`by definition(N) f`) |
| `RULE: hypothesis` | restate an enclosing block's assumption/witness |
| `RULE: predicate` | surface a predicated `fix h: H` binder's guard |
| `RULE: modus_ponens` | from `P -> Q` and `P`, conclude `Q` |
| `RULE: discharge` | discharge an `assume` block as an implication |
| `RULE: generalize` | discharge a `fix` block as a universal |
| `RULE: apply_at` | specialize a universal at one or more terms |
| `RULE: witness` | from `P[t]`, conclude `exists x; P[x]` |
| `RULE: unpacked` | export an `unpack` block's witness-free conclusion |
| `RULE: both` | conjunction from both conjuncts (rejects iff shape) |
| `RULE: and_lhs` / `and_rhs` | project a conjunction |
| `RULE: make_equivalence` | a biconditional from its two directions |
| `RULE: equiv_forward` / `equiv_converse` | recover a direction of an iff |
| `RULE: either_lhs` / `either_rhs` | inject into a disjunction |
| `RULE: common_conclusion` | binary case analysis over a disjunction |
| `RULE: contradiction` | derive a negation from a contradiction |
| `RULE: ex_falso` | from a contradiction, conclude anything |
| `RULE: double_negation` | from `not not P`, conclude `P` |
| `RULE: reflexivity` | `t = t` |
| `RULE: symmetry` | from `x = y`, conclude `y = x` |
| `RULE: rewrite` | replace an equation's LHS by its RHS in a target |
| `RULE: equiv_rewrite` | replace `P` by `Q` given `P iff Q` in a target |
| `TACTIC: instantiation` | monomorphize a schema (`using`) |
| `TACTIC: specialize` | apply a forall-theorem at args + discharge antecedents, in one step |
| `TACTIC: chain` | prove A = Z from equations used any direction + congruence |
| `TACTIC: model` | transfer a theory's theorem through a named model |
| `TACTIC: import` | cite a fact from an import's file across the file boundary |
| `TACTIC: simplify` | equational rewriting to a common normal form (documents `simplify_quantified` inline) |
| `TACTIC: assoc_commut` | associative-commutative reordering of a sum |
| `TACTIC: assoc` | associativity-only reordering (non-commutative) |
| `TACTIC: polynomial` | nonlinear `add`/`mul` polynomial identities |
| `TACTIC: linear_combination` | an equation from polynomial equations, the coefficients searched for |
| `TACTIC: extensionality` | extensionality-reduction (sets/functions) |
| `TACTIC: tautology` | propositional consequence |
| `TACTIC: quantifier_negation` | move a negation across a quantifier (De Morgan), the premise picking the direction |
| `TACTIC: disequality_symmetry` | from `x != y`, conclude `y != x` |
| `TACTIC: arithmetic` | linear arithmetic over Nat |

(The `_quantified` variant of a tactic — `simplify_quantified`, `assoc_commut_quantified`,
`assoc_quantified`, `polynomial_quantified`, `extensionality_quantified` — is documented inside its
base tactic's leaf; it peels a leading `forall` prefix without a hand `fix`.)

## Files and checking

A `.b4m` file is a sequence of declarations. `2b4m check file.b4m` verifies
them in order; every failure is reported as `file:line:col: error:
<message>` on stderr, and success prints one summary line:

```
OK: 18 declarations, 6 facts proved
```

**One theorem.** `2b4m check <file> <theorem>` proves only that theorem and
whatever it cites — the file's other proofs never run. That is the iteration
loop for a long file (pair it with `--fast`). A name that is not there is
`reference not found`; a SCHEMA is reported as checked at its instantiations
(it has no proof of its own to run); an axiom is a legitimate target — its
statement is elaborated, and the run says `0 facts proved`.

**A directory.** `2b4m check <dir>` checks every `.b4m` and `.md` under it,
recursively, in ONE engine pass — so a fact two files cite is proved once, not
once per file — and prints one aggregate line:

```
OK: 47 files, 1862 declarations, 468 facts proved
```

A `.md` with no ```` ```2b4m ```` block parses to nothing and costs nothing. A
theorem argument selects within one file, so it cannot be combined with a
directory.

**What a proof rests on.** `--axioms` reports the axioms the checked
theorem(s) transitively bottom out in, with the site each was declared at. It
follows the demand graph, not the surface syntax, so it sees through accelerant
certificates, `instantiation`, model transfers and imports — things `query
uses` cannot:

```
$ 2b4m check examples/gauss.b4m gaussSum --axioms
OK: 286 declarations, 1 facts proved
  — rests on 7 axiom(s):
      sumToZero  (examples/gauss.b4m:50)
      sumToSucc  (examples/gauss.b4m:52)
      addZeroLeft  (std/peano.b4m:80)
      …
      induction  (std/peano.b4m:132)
```

(`2b4m query uses` shows `gaussSum` citing five facts by name; the other two —
`addSuccLeft`, `mulSuccLeft` — arrive only inside the certificates its
`arithmetic` steps generate, which is exactly the gap a syntactic scan leaves.)

A model transfer rests on the TARGET's axioms, the ones its model's discharges are proved
from, so its list reads like a local proof's. The report adds a line for each
`[using model(M) src.thm]` step the checked proof itself takes:

```
  — by transfer through IntPolyIsARingPoly (std/integer/polynomial.b4m) from std/ring/polynomial/leading.b4m
```

A `hole` is an axiom as far as the kernel is concerned, so it is listed too and
marked `— HOLE`. Default mode rejects a hole-bearing run before the report, so a
marked hole appears only under `--draft`.

**A library owes its own examples.** `--library` (a directory) additionally
FAILS on any axiom declared in that directory that no theorem in it rests on.
An axiom no derivation ever touches is one whose binders, guards and direction
have never been checked, so `std/` carries a `<namespace>/examples.b4m` per
theory demonstrating exactly those axioms nothing else exercises. A fact a
`model` names as a discharger (`src <- local`, a guard witness) counts as
used — that is consumption by the model machinery rather
than by a citation. It also FAILS on a `model` nothing in the
directory cites: a model is built only when cited, so an uncited one has never been
checked at all, and a stale name in its mapping would pass.

It FAILS, too, on VOCABULARY nothing uses: an `oper` or `pred` declared in the directory that
no fact there mentions (no axiom, hole, definition clause, theorem, lemma or exercise states
anything with it), and a `macro` nothing expands. A symbol with no fact behind it is a name with
no mathematics, and a model mapping it transfers nothing. One a theorem mentions but no law
constrains is a parameter, so it passes: what the theorem says holds for every reading of it.
A model that maps a symbol onto a macro uses the macro.

**A proof must use every fact it introduces.** `check` rejects a step whose formula no
later step and not the conclusion ever reaches — `unused fact: step 'x' is never used`.
Dead steps are usually abandoned attempts, and the check keeps a proof's skeleton honest.
Two exemptions, both principled: `--draft` suspends it (you are mid-construction), and it
does not run on a proof containing an ADMITTED step (one whose `using` word was trusted
under `--fast`). An admitted step builds no certificate, so the citations its proof would
have carried are absent — including a guard obligation discharged from a step the author
never names — and the check could only report false positives. Strict mode always runs
it, and strict is the gate. Corollary, worth knowing before you delete anything: if plain
`check` passes a file and `--fast` reports an unused fact, `--fast` is wrong and the step
is load-bearing. See `### WHAT A TACTIC IS GIVEN vs WHAT IT FINDS` under Automation.

**When a run does something you cannot explain from the source**, `--trace-facts` reports
which fact each citation actually resolved to, and in which namespace — the question a name
alone cannot answer once model transfers have published second copies of a theory's theorems.
See `agents/debug-guide.md` for that flag and the other diagnostics.

By default `2b4m check` **verifies everything**: `by arithmetic`/`by
tautology` must produce a checkable certificate (an accelerated fallback is a hard
error), and every `using` step (accelerant / model / theory) is verified.
`--fast` defers that verification per `using` WORD during development, and the
summary's verdict line reads `— fast-checked` instead of `— fully verified`. A trusted word's step is *admitted* (accepted by
its own cheap check / statement match) rather than kernel-checked:
- `--fast` — trust ALL `using` words
- `--fast-only W…` — trust ONLY the listed words (allowlist)
- `--fast-except W…` — trust all words EXCEPT the listed (denylist)
  Words are accelerant tactics (`arithmetic`, `tautology`, `polynomial`,
  `simplify`, … + their `_quantified` variants) and the engine words `model` /
  `theory` (group word `engine`). `instantiation` is never trustable.
- `--draft` — allow `hole`s (aspirational placeholders); orthogonal to the
  above. Default mode rejects any file with holes and lists them.

Re-run plain `2b4m check` to fully verify before finalizing.

`2b4m fmt <file>` rewrites a file in canonical layout (`--check` reports instead of
rewriting). It parses the file and prints the tree back, so the spacing and line breaks you
typed do not matter, with one exception: a blank line between two comments keeps them separate
blocks. Comments are kept, names are never changed, and in a literate `.md` only the code
blocks are touched. A file whose proofs are wrong still formats; one that does not parse is
refused with the parser's error. The layout itself is in `design/conventions.md`.

**What `--fast` promises, exactly: a STRUCTURAL check up to a TRUST BOUNDARY.** It tells
you the proof's shape is sound — the steps compose, the rules take the arity they take, the
blocks discharge — and, at each `using` step, that the accelerant's own interface holds:
its DECISION runs (both sides really do normalize alike, the arithmetic really is valid,
the BFS really connects), and the vocabulary and cited statements that decision reads
really resolve. A goal an accelerant's decision REFUTES is rejected in both modes, with the
same diagnostic (swept across every trustable word, each with its own gate, and
`specialize` is the one gated exception).

What `--fast` does not do is **drill into the certificate**. That is where the boundary
falls, and two failures live beyond it:

1. **An accelerant decided "true" but no kernel certificate exists.** `--fast` admitted the
   verdict; strict demands the proof. Sometimes that is a benign certification gap (the goal
   IS true, no certifier covers its shape — `arithmetic` says "valid but no certifier could
   prove it here"). Sometimes the decision was reasoning over a vocabulary that does not mean
   what it assumes: a decision binds `add`, `mul`, `ZERO`, `succ`, `lessThan` by well-known
   NAME and never checks the bound symbol obeys the laws it needs, so over a theory
   whose `add` is not associative, Presburger can return valid. **Strict still rejects that** —
   its certificate must discharge against the theory's DECLARED AXIOMS, and a misbound operator
   has no axiom to license the rewrite — but from inside `--fast` the two cases are
   indistinguishable, because both are a true verdict with no certificate. The decision is a
   FILTER; the certificate is the AUTHORITY.
2. **A reference bound to the WRONG declaration of the RIGHT SHAPE.** This is not a
   `--fast` defect — a shape-only check cannot distinguish two declarations of the same
   form. Sibling theories reuse names for the same *idea* at different sorts, so the risk
   scales with how many theories a proof cites across. For example, `correspondence.b4m`'s
   `axiom hHasIdentity: inHsub(E_G)` versus `subgroup.b4m`'s
   `axiom subgroupHasIdentity: inSubgroup(E)` (re-exported as `hHasIdentity`) are
   structurally identical and bind differently; and `complex/polar.b4m` carries both
   `deMoivresTheorem` (cis form, 2 args) and `deMoivrePolar` (3 args), so a file that aliases the
   latter as `deMoivresTheorem` silently rebinds citations of the former. Strict reports these as
   `step claims X but the axiom derives Y` or a sort mismatch.

Both escape the boundary the same way: by **what a name denotes**. Name things strangely —
an operator that does not obey its namesake's laws, a local alias colliding with a sibling
theory's — and `--fast` has no way to notice, because noticing is the certificate's job.

`design/acceleration.md` tabulates, under "Where the `--fast` trust boundary falls, per word", exactly
what `--fast` keeps and what it drops for every trustable word. Two cases there are worth knowing before relying on a `--fast` green:
`specialize` is the one word where `--fast` admits a goal strict REFUTES (gated, with the
reason recorded), and `model` keeps the statement α-match but drops the per-axiom
obligation-coverage check, so a partial model passes `--fast` and fails strict.

So: `--fast` for the write-fix loop, strict before closing any site. When you alias a
`std` theorem under a new local name, check whether a sibling `std` name now collides
with your choice.

## Declaration keywords

### KEYWORD: sort

Declares a sort (a domain of discourse). `Prop`, the sort of propositions,
is currently the only built-in. Sorts are typically capitalized; the
following declares "Natural Numbers":

```2b4m
sort Nat
```

**Predicated sorts (`sort H = G where inH`).**
A **predicated sort** names `G` restricted to the elements satisfying a unary
predicate `inH` — the natural way to write a subset (a subgroup, the
nonnegatives, …). It introduces no new kernel sort: `H` *is* `G`, and every use of
`H` desugars to `G` with the guard `inH` injected — as a hypothesis, an obligation,
or a postcondition, depending on position. Pure sugar; everything stays
kernel-checked.

```2b4m
pred inH(g: G)
sort H = G where inH          // H is "G where inH holds"
sort HK = G where inH and inK // several qualifiers: the guard is their CONJUNCTION
```

Chained `and` qualifiers (or a refined sort refining another refined sort) accumulate
into one CONJOINED guard `(inH(x) and inK(x)) ->` — the canonical shape the kernel's
guarded `generalize` derives, so statements, `fix` blocks, and model transfers all agree.

The guard appears at each position `H` is used:

- **Quantifier binders** — `forall h: H; P` means `forall h: G; inH(h) -> P`;
  `exists h: H; P` means `exists h: G; inH(h) and P` (an existential over `H`
  *asserts* membership).
- **`fix h: H`** — the fix block carries `inH(h)` as its guard: surface it with
  `[by predicate <fix-label>]`, and `generalize` concludes the relativized
  `forall h; inH(h) -> …`. `unpack h: H` needs nothing special — the existential
  it opens already carries `inH(h)` as a conjunct (project it with `and_lhs`).
- **Function arguments** — `oper f(x: H) => R` makes every call owe `inH(t)` for the
  actual argument `t` (an undischarged obligation is an error), like a `requires`.
- **Function results** — `oper op(a: H, b: H) => H` asserts `op` is *closed* on `H`
  (an uninterpreted function's signature is an assertion, on par with an axiom):
  each application `op(x, y)` makes `inH(op(x, y))` available, so a downstream
  `f(op(x, y))` composes for free — the subgroup-closure pattern.
- **Constants** — `const E: H` asserts `E ∈ H` (the nullary case of a function
  result): a reference to `E` makes `inH(E)` available, so `f(E)` composes.

An **anonymous** predicated sort may be written inline anywhere a sort appears,
without a named `sort` declaration:

```2b4m
oper f(x: G where inH) => R              // inline-refined argument
theorem t: forall h: G where inH; P(h) // inline-refined binder
```

The `where` clause is a bare predicate name (applied to the bound variable); for a
conjunction of conditions, `macro` a predicate for it and refine by that name.

### KEYWORD: const

Declares an uninterpreted constant of a sort.

```2b4m
const ZERO: Nat
```

A `const` this file defines writes its one explicit clause on the declaration, with `=` after the
sort, and is cited `[by definition NAME]`:

```2b4m
const TWO: Nat = succ(succ(ZERO))
```

A definition block (`const C: S:` then its clause) is for an IMPLICIT clause, one that characterizes
the constant without equating it to anything, and owes `existence:` and `uniqueness:`. A one-arm
explicit block is an error (`--draft` relaxes it).

A const cannot recurse: it has no argument to descend on.

### KEYWORD: macro

Names a term or a proposition.  Expansion is performed transparently at
elaboration — the kernel only ever sees the underlying term, so definitions add
nothing to the trusted surface and work everywhere a term does, including inside
automation. Definitions may build on each other. The sort is inferred.

```2b4m
macro TWO = succ(succ(ZERO))
macro FOUR = succ(succ(TWO))
```

A macro may take PARAMETERS, making it a macro function or predicate. **Parameters
take no sort** — a macro is not a declaration, it is an expansion: the arguments
arrive already elaborated at each use, and the body's own elaboration types every
use of them. A declared param sort would be a second source of the same fact, able
only to agree (noise) or to disagree (a spurious error). Writing one is an error.

```2b4m
macro divides(d, n) = exists k: Int; n = mul(d, k)   // parameters are bare names
macro even(n) = divides(TWO, n)                      // macros build on macros
```

A macro is a MACRO, not a declaration: it is substituted wherever it appears, before
anything else looks at the text (imports resolved, body substituted, repeated until
nothing changes). So a macro can stand anywhere an expression can — including as a
`where` guard (`sort Big = Nat where isBig`, `forall x: Nat where isBig; …`) and as a
model mapping's target (`model M { src.UNIT: DOUBLED }`) — and can be re-exported by an
alias (`pred does_divide = int_divides.divides`). It has no identity of its own, so it
cannot be *named* where a symbol is required (a model mapping's SOURCE, a citation).

A macro that merely FORWARDS another symbol is an ALIAS written as a macro, and is a parse
error (`--draft` relaxes it): `macro lt(a, b) = ordering.lessThan(a, b)` (the macro's own
parameters, in order) or
`macro NOUGHT = ZERO` (another symbol alone), whatever the target is: local or imported, a
declared symbol or a macro. Write the alias form `pred lt = ordering.lessThan`
(`oper`, `const`) instead: an alias binds the name to the target, a model mapping and a
downstream alias reach through it, and it re-exports a macro as well as a declared symbol. A
reordered, partial or repeated argument list (`macro gt(a, b) = ordering.lessThan(b, a)`), or a
body that is more than the one application, is a genuine macro and is fine.

### KEYWORD: oper

Declares a function symbol with argument and result sorts. An optional
`requires` clause guards the function: an application in a PROOF STEP incurs a
proof obligation that the guard holds, discharged against facts visible at that
step (an undischarged obligation is an error). See **Who owes a `requires`
guard** below for exactly which positions owe it — the three exemptions there are
the difference between a guarded operation being usable and being unusable.

```2b4m
oper succ(n: Nat) => Nat
oper div(a: Nat, b: Nat) => Nat requires b != ZERO
```

The result sort follows `=>`, not `:` — the same arrow a lambda uses
(`fun k: Nat => body`), reading the same way: takes these, gives that. The colon
is reserved for a DEFINITION block, where a declaration carries its defining
clauses (`oper add(a: Nat, b: Nat) => Nat:` followed by its arms).

One explicit clause can go on the declaration itself, with `=` after the result sort:
`oper double(n: Nat) => Nat = add(n, n)` is the clause `double(n) = add(n, n)`, cited
`[by definition double]`. It owes nothing, and it cannot recurse: a body that mentions the
operation is rejected, and a recursive definition takes a block with `termination:`. A block with
one unguarded arm of that shape is an error (`--draft` relaxes it): the short form says it. A guarded
operation takes a block, because an `=` after `requires …` is read as part of the guard.

#### Who owes a `requires` guard

Three exemptions apply, checked in this order (`Elab.requireKnown`). Each has cost real
work to rediscover, so they are stated as rules with their failure mode.

**1. A STATEMENT owes nothing.** A fact's stated formula is a CLAIM, not a use: `theorem t:
forall z: Real; z != a -> apply(q, z) = div(n, sub(z, a))` declares fine with no guard in
sight. Only proof steps carry guards. The same goes for an `axiom`. A definition clause is
the exception, and owes its guards (below).

**2. A guard mentioning a STILL-OPEN BINDER is not owed.** While the body of `forall z: …`
elaborates, `z` is an open scope fvar, so an obligation whose subject mentions `z` is
skipped entirely — a quantified formula is a claim about all its elements. So a step whose
*whole formula* is `forall z: Real; z != a -> … div(…, sub(z, a)) …` owes nothing, however
it was produced.

This is the exemption that makes the quantified quotient spec constructible, and missing it
is what makes the shape look impossible. The guard bites only once `z` is a CONCRETE
element — a `fix`-bound variable, a constant — which happens when you `specialize` at it or
work inside a `fix z` block.

**3. FORMULA-LOCAL knowledge discharges it.** Within one formula, an antecedent teaches its
consequent and `P and …` teaches its right conjunct. So in `nonzero(sub(z,a)) -> … div(…,
sub(z,a)) …` the antecedent discharges the guard in the consequent, with nothing else in
scope.

Otherwise the guard must be **taught by a visible step**: `Known.lookup` is an EXACT match
on the interned proposition, visible if taught in an ancestor-or-self block, re-checked
after accelerant lowering (`Prove.settleMisses`). Two consequences worth holding onto:

- **Exact match, not entailment.** `z != a` in scope does NOT discharge `nonzero(sub(z,a))`
  even though `nonzero` is definitional (`nonzero(a) iff not (a = ZERO)`). Derive the guard
  in its own step, in the literal form the obligation names.
- **A `discharge` or `generalize` restates a CHECKED conclusion.** It meets every guard its
  block's concluding step met where that step stood, under the block's hypothesis or at its
  arbitrary binder, so a guard derived inside the block is not derived again outside it. A
  guard the concluding step never owed is still the parent's to meet.
- **A contradictory block meets every guard.** Where a proposition and its negation are both
  known, `ex_falso` would prove anything, so no guard is owed there: a vacuous case concludes
  a term without first stating its guard.

**The practical consequence for `div`-shaped work**: prefer transforming a guarded formula
WHOLE over rebuilding it element-by-element. A function-level equation (`functionExtensionality`
turning pointwise agreement into `q = r`) plus one `rewrite` moves an entire quotient spec with
no guard obligation anywhere, because exemption 2 covers the quantified formula and the guarded
subterm is only ever substituted into, never constructed at a concrete element.

**A DEFINITION CLAUSE owes the guard of every guarded application in its body.** `oper f(a:
T) => U = g(a)` with `g` guarded by `requires p(a)` is an error unless the clause already has
`p(a)`: from a refined parameter sort of `f`, from `f`'s own `requires`, or from a `when`
condition (or antecedent) on the clause. The clause covers a guard that is a conjunct of
something it states, a disjunct of it (stating `A` covers `A or B`), or a conjunction of facts it
states between them. There is no equality reasoning, predicate unfolding or arithmetic: a guard
that is true by a theorem or about constants is stated as a `when` condition, and the proofs
that unfold the definition at an argument meet it from the step that proves it (`by definition f`
at arguments). The same holds for a block clause and for the long form `definition`. Clauses
the engine writes itself (a recursive grounded clause) and model transfers are exempt. The miss
reads `the definition of 'f' owes 'G', which its clause does not state`.

A block with `requires` states its coverage obligation (`totality:`) under that guard.

### KEYWORD: pred

Declares a predicate (a function into `Prop`). A predicate ALWAYS writes its
parameter list, so a zero-argument one — an atomic proposition — is `raining()`,
never a bare `raining`. That one spelling serves every position: the
declaration, a use in a formula, a schema parameter standing for it
(`theorem t(q()): …`), and the argument supplied for that parameter
(`instantiation t(raining())`).

```2b4m
pred lessThan(a: Nat, b: Nat)
pred raining()
```

(A nullary *function* is different: its zero-arity form is `const`, and a
`oper nil() => Nat` does apply bare as `nil`, like any constant.)

A predicate declared with no defining clauses is OPAQUE: it has no meaning
beyond whatever axioms constrain it. Follow the declaration with `:` and a
clause to MACRO it instead — see **DEFINITION BLOCKS** below.

### DEFINITION BLOCKS

**A one-clause predicate** writes `iff` straight after its parameters, with no head to repeat:

```2b4m
pred isZero(n: Nat) iff n = ZERO
```

It defines `isZero` by the clause `isZero(n) iff n = ZERO`, cited `[by definition isZero]`. Its body names only the parameters, what it binds and declared symbols,
and cannot recurse. A predicate with several arms, or one that recurses, takes a block, whose
arms each read `p(…) iff …`; a one-arm block that declares no sections is rejected outside
`--draft`. Anything else is written as a `definition`.

A `const`, `pred` or `oper` declaration may carry the clauses that characterize it: follow
the declaration with `:`, then one or more clauses separated by `;`. Each clause
is written **exactly as the axiom it becomes** — the checker wraps it in the
declaration's binders and emits an ordinary axiom, so there is nothing to learn
about how it desugars.

```2b4m
pred isSmall(n: Nat):
  isSmall(n) iff (n = ZERO) when n = ZERO;
  isSmall(n) iff (n = succ(ZERO)) when n != ZERO.
  consistency(peano): _

oper add(a: Nat, b: Nat) => Nat:
  add(ZERO, b) = b;
  add(a, b) = succ(add(prev(a), b)) when a != ZERO.
  termination(peano): _, {addIsGrounded, addGrounded}

oper double(n: Nat) => Nat = add(n, n)
```

(`double` has one explicit clause, so it is written on the declaration. `add` recurses, so it declares `termination:` — see THE FOUR WELL-FORMEDNESS OBLIGATIONS
below.)

**The clause list ends with `.`** — it separates the clauses from the block's
WELL-FORMEDNESS declarations, which follow it. Clauses are `;`-separated, so a
dropped separator reports as "expected ';' before the next clause or '.' to end
the definition" rather than as a puzzling error on the next line.

A predicate has one clause and writes its own connective (`iff` for a
proposition). A function may have several — a recursive definition needs one per
case, and neither clause alone is the definition.

**What a clause quantifies.** The declaration's params that the clause MENTIONS,
at their declared sorts (a param it does not mention is not quantified: the base
clause above becomes `forall b: Nat; add(ZERO, b) = b`, exactly as you would write
it by hand), then the clause's own free variables (`k` in `predOr(a, succ(k)) = k`, below), in
first-appearance order. A clause variable's sort is inferred from its USE — the
parameter sort at the argument position it fills (`k` is a `Nat` because `succ`
takes one; `x` in `member(x, union(a, b)) iff …` is an `Element` because `member`'s
first argument is), or the result sort of the declared call it is equated with. A
name the file DECLARES (`identityFn` in `cycle(s, ZERO) = identityFn`)
is that global, never a variable. A variable that fills no argument of a declared
symbol is an error ("cannot infer the sort of …"): declare it, or use it where its
sort is determined. **Case plays no part**: any name in a clause that the file does
not declare is a variable, so a mistyped symbol becomes one too.

**Clause guards.** When the heads do not themselves distinguish the cases, a
clause may carry a guard, `when` after the head:

```2b4m
oper abs(x: Int) => Int:
  abs(x) = x       when not lessThan(x, ZERO);
  abs(x) = neg(x)  when lessThan(x, ZERO).
```

**Every clause states its own condition in full.** Unlike a pattern-matching
language, clauses here are NOT ordered and there is no first-match-wins: each
becomes a standalone axiom, and axioms have no precedence. Two clauses that
overlap and disagree are simply inconsistent — as with hand-written axiom pairs, nothing
catches that unless the block declares the `consistency:` obligation below.

**Proving the clauses agree** is what a clause-pair CONSISTENCY obligation states:
where two clauses' conditions both hold, their right-hand sides are equal.

A multi-clause block DECLARES which theorem proves each pair, after the clause list's `.`. It
is OWED when some two arms' conditions may hold at once — a truth table over their atoms, as
for `totality:`, with `x != t` read as the negation of `x = t`. Arms that exclude each other
propositionally (`n = ZERO` / `n != ZERO`) owe nothing, and declaring it there is allowed. An
IMPLICIT block takes no `consistency:`: its `existence:` obligation already asks for one value
satisfying every arm at once.

```2b4m
oper swap(x: Element, u: Element, v: Element) => Element:
  swap(x, u, v) = v when x = u;
  swap(x, u, v) = u when x = v;
  swap(x, u, v) = x when x != u and x != v.
  consistency: swapOverlapAgrees, _, _
```

One entry per unordered clause PAIR, in canonical order — `(0,1)`, `(0,2)`, … `(1,2)`,
… A NAME points that pair at a theorem you wrote; `_` discharges it with the tactic.
Every position is written out even when automatic, so a reader sees how many pairs
exist and a miscount is an error rather than a silent default. A single-clause block
has no pairs and declares nothing.

The synthesized pair statement binds the declaration's parameters first, in order, then the
arms' pattern variables. A parameter either arm pattern-matches is bound as its positional
slot (`arg2`), and the other arm's bare parameter there is renamed to the same slot, so both
conditions speak of one value. The declaration's `requires` guard is the first condition:

```2b4m
// power(a, ZERO_INT) = ONE  beside  power(a, n) = … when lessThanInt(ZERO_INT, n)
forall a: Real; forall arg2: Int;
  ((nonzero(a) or nonneg(arg2)) and arg2 = ZERO_INT and lessThanInt(ZERO_INT, arg2)) ->
    ONE = mul(power(a, integer.prev(arg2)), a)
```

`_` closes a pair whose conditions are a constructor split or contain a condition and its
negation. Any other overlap, such as `n = ZERO` beside `lessThan(ZERO, n)`, needs a named
theorem (`std/real/power.b4m` has three).

**Name the sort's theory when a `_` entry needs its vacuity schema**, written
`consistency(<theory>):`:

```2b4m
oper predOr(a: Nat, n: Nat) => Nat:
  predOr(a, ZERO) = a;
  predOr(a, succ(k)) = k.
  consistency(peano): _
  totality(peano): predOrCovers
```

The selector is OPTIONAL and means "look here for the vacuity schema". Omit it when the
file owns its own constructors and states its own schema — local resolution is then
right. Give it whenever the constructors come from an import, INCLUDING through local
aliases: `ZERO` and `succ` above are aliases of `peano.ZERO`/`peano.succ`, and without
`(peano)` the staged proof cannot reach `zeroSuccSplitIsVacuous`.

For a block splitting on a sort's CONSTRUCTORS the conditions never both hold, so
the obligation is vacuous — but vacuously true is still something to prove, and the
proof is the same every time. `definition_consistency(<theory>)` emits it: `fix` the
binders the obligation quantifies, instantiate that theory's shared vacuity schema
(`zeroSuccSplitIsVacuous` for ℕ, in `std/peano.b4m`) at the clause pair's own
equation, and `generalize` back out. The selector names the theory that declares the
constructors — the one that can prove they are distinct.

The word proves nothing itself, which is why it cannot be unsound: it emits an
`instantiation` and the kernel checks the fit. Conditions that CAN both hold do not
match the schema's shape, so such a goal is rejected rather than discharged.

In a definition block, write `_`. The tactic can also be written as a step, on an obligation
stated by hand; that form exists to test the tactic directly:

```2b4m
theorem cpowerClausesAgree: forall a: Complex; forall k, n: Nat;
  (k = ZERO and k = succ(n)) -> ONE = mul(a, power(a, n))
proof
  @conclusion |
    forall a: Complex; forall k, n: Nat;
      (k = ZERO and k = succ(n)) -> ONE = mul(a, power(a, n))
    [using definition_consistency(peano)]
qed
```

### THE FOUR WELL-FORMEDNESS OBLIGATIONS

A definition block claims to pin its symbol down. Four obligations check that it does, each
guarding a different way the claim can fail. Each is DECLARED after the clause list's `.`, and
each names a theorem you prove (or `_` where a tactic discharges it).

| obligation | asks | without it |
|---|---|---|
| `consistency:` | do the arms AGREE where they overlap? | the block can prove `ZERO = ONE` |
| `existence:` / `uniqueness:` | does the characterized value EXIST, uniquely? | the symbol may denote nothing, or a set |
| `termination:` | does the recursion REACH A BASE? | `g(n) = s(g(n))` asserts a value equal to its own successor |
| `totality:` | do the arms COVER the domain? | the symbol is UNDETERMINED somewhere |

`consistency:` is above. The other three follow. **The checker SYNTHESIZES the statement each
obligation needs** — you never write it — so when a named theorem states something else, the
error prints both what it states and what was wanted.

#### `existence:` / `uniqueness:` — for an IMPLICIT definition

A clause is EXPLICIT when its left side is headed by the symbol (`recip(a) = …`): the symbol
rewrites away and is eliminable. A clause is IMPLICIT when it characterizes the value instead:

```2b4m
oper recip(a: Field) => Field requires nonzero(a):
  mul(a, recip(a)) = ONE.
  existence: everyNonzeroHasAnInverse,
  uniqueness: inversesAreUnique
```

`mul(a, recip(a)) = ONE` says what `recip(a)` must satisfy without saying what it IS. That
only defines something if such a value exists and is unique — otherwise the clause is an
assumption wearing a definition's clothes. Both are REQUIRED on an implicit block, and both
are stated about the PROPERTY rather than about the defined symbol; stated about the symbol
they would be circular.

Only `oper` can be implicitly defined. A `pred` gets both for free: it is total, and any
condition on it determines it pointwise.

#### `termination(<theory>):` — for a RECURSIVE definition

```2b4m
oper fib(n: Nat) => Nat:
  fib(ZERO) = ZERO;
  fib(ONE) = ONE;
  fib(n) = add(fib(prev(n)), fib(prev(prev(n)))) when lessThan(ONE, n).
  totality(peano): fibCovers
  termination(peano): _, _, {fibIsGrounded, fibGrounded}
```

(Three arms, so it owes `totality:` as well — `n = ZERO` / `n = ONE` / `ONE < n` is not
propositionally exhaustive. **The sections parse in ANY ORDER** — they are independent
obligations, so the grammar imposes no sequence — and `2b4m fmt` reorders them canonically:
`consistency:`, `totality:`, `termination:`, `existence:`/`uniqueness:`, weakest first.)

One entry per clause, in order: `_` for a terminating arm, `{theorem, predicate}` for a
recursive one. The pair names the theorem you prove and the predicate the checker GENERATES —
a transcription of that arm's call sites, one conjunct per call, each a disjunction of the call
grounded with its argument hitting a terminating arm's pattern. It is a DEFINITION, so it is
eliminable and citable with `by definition`, never an axiom.

**Several recursive arms share ONE predicate**, and every entry names it, since a call from
one arm may land in another. A negative arm reflecting into a positive one is the usual case:

```2b4m
oper twice(n: Int) => Int:
  twice(ZERO) = ZERO;
  twice(n) = succ(succ(twice(prev(n)))) when lessThan(ZERO, n);
  twice(n) = neg(twice(neg(n))) when lessThan(n, ZERO).
  totality(integer): twiceCovers
  termination(integer): _, {twiceIsGroundedAbove, twiceGrounded},
  {twiceIsGroundedBelow, twiceGrounded}
```

The shared predicate carries each arm's calls under that arm's own condition, stated over the
declared parameters:

```
twiceGrounded(n) iff (lessThan(ZERO, n) -> (twiceGrounded(prev(n)) or prev(n) = ZERO))
                 and (lessThan(n, ZERO) -> (twiceGrounded(neg(n)) or neg(n) = ZERO))
```

So each arm's obligation can lean on another's: at a negative `n` the first conjunct is
vacuous and `neg(n)` is positive, grounded by the positive arm's theorem. A predicate per arm
could not express this, being circular across the arms (`-1` needs `1` needs `-1`).
`tests/cases/definition/termination/cross-arm.b4m` is the worked case.

The obligation is the recursive arm's own guard:

```
forall n: Nat; lessThan(ONE, n) -> fibGrounded(n)
```

**It names no ordering and no induction principle** — how to prove it is yours to choose
(`peano.induction` for a one-step descent, strong induction for one reaching further back).
That is deliberate: some legitimate recursions INCREASE (a ladder operator maps level `n` to
`n+1`), so termination cannot be "something decreases".

Two rules a recursive block must follow, both enforced where the block is written:

- **Every arm must be EXPLICIT.** An implicit clause makes the symbol non-eliminable, so no
  arm's recursion can be grounded and there are no call sites to transcribe.
- **Every l-value argument is a bare parameter or a term with no free variables.** `succ(n)`
  destructures and puts the descent on the LEFT, where the checker cannot read it; write the
  descent on the right (`prev(n)`) instead. `ZERO` and `succ(ZERO)` are fine, being closed.
  Relatedly, a recursive block's clauses may not RENAME the declared parameters, in any arm —
  the checker reads base patterns by slot, and a rename makes the generated predicate's base
  branch reflexive, which would let the obligation be discharged vacuously.

`prev` is the natural descent: `oper prev(n: Nat) => Nat requires n != ZERO` in `std/peano.b4m`.
Its guard is a disequation the arm's own condition supplies, where `sub(n, ONE)` would owe the
order fact `lessOrEqual(ONE, n)` and need a bridging lemma.

#### `totality(<theory>):` — do the arms cover?

```2b4m
oper theCofactorIndex(i: Nat, j: Nat, k: Nat) => Nat:
  theCofactorIndex(i, j, ZERO) = monus(i, j);
  theCofactorIndex(i, j, succ(k)) = monus(monus(i, j), succ(k)).
  totality(peano): theCofactorIndexCovers
```

`consistency:` and `totality:` are duals: one guards against arms CONTRADICTING, the other
against arms NOT REACHING. A block can satisfy the first and fail the second — arms that never
overlap make every consistency pair vacuous while some input matches no arm at all.

The obligation is the arms' conditions DISJOINED, over the parameters. A pattern contributes an
existential, because a pattern binds its own variables:

```
forall i, j, k: Nat; k = ZERO or (exists k_at3: Nat; k = succ(k_at3))
```

**It is usually AUTODETECTED and you declare nothing.** When the arms' conditions are
propositionally exhaustive the block covers by construction, and the checker says so — a
`totality:` declaration there is rejected as an obligation you do not owe. Three such shapes:

- two-way complementarity — `n = ZERO` and `n != ZERO`
- a PREDICATE split — `p(x)` and `not p(x)`
- `swap`'s three-way — `x = u`, `x = v`, `x != u and x != v`

Autodetection is deliberately SYNTACTIC: it refuses `n = ZERO` beside `lessThan(ONE, n)`,
which leaves a real gap at `ONE`. Deciding that pair needs arithmetic, and a detector that
reasons could be wrong — so a refusal means you name a theorem, which is where a reader should
look.

A `ZERO`/`succ(k)` split is total on ℕ but NOT propositionally (the two conditions are
unrelated atoms), so it owes the declaration above — a restatement of `peano.zeroOrSucc` under
the block's other parameters.

#### What the obligations do NOT cover

The obligations are checked one definition at a time. Definitions that refer to each other
(`a(x) = next(b(x))` with `b(x) = a(x)`) owe nothing for the cycle and can be inconsistent, so
checking that is the reader's part: `--axioms` discloses each definition a result rests on.

On its own, an `oper` or `const` block that satisfies all four cannot be unsound: its clause is
an EQUATION, with no propositional structure to negate. A `pred` block is different —
`pred q(n): q(n) iff (not q(n)).` is recursive, so it owes `termination:`, whose generated
predicate is unprovable; but discharged by an assumed fact (a cited `hole`), it proves
`q(c) and not q(c)`. That is NEGATIVE SELF-REFERENCE, orthogonal to all four obligations, and
no check looks for it: `--axioms` lists the definition, and rejecting it is the reader's part.

And a bare `oper` plus a separately-named axiom owes NOTHING — you are asserting on your own
authority, which is the `axiom`-vs-`hole` discipline rather than a well-formedness question.
`design/definition-wellformedness.md` records the rationale behind all four.

**Citing a clause** uses `by definition`, with the clause number for a function
(zero-indexed; a predicate has one clause and cites bare):

```2b4m
@definition-of-is-zero |
  forall n: Nat; isZero(n) iff n = ZERO
  [by definition isZero]

@base-clause |
  forall b: Nat; add(ZERO, b) = b
  [by definition(0) add]
```

**The long form: `definition`.** A one-clause definition may also be written apart from
the declaration, as a `definition` whose head restates the symbol applied to fresh
variables:

```2b4m
pred isZero(n: Nat)
definition isZero(m): isZero(m) iff m = ZERO
```

It states the same fact the block would, under the same generated name, so it is cited
the same way (`by definition isZero`) and reported the same way. The head binds one
variable per declared parameter, at that parameter's sort, so its names are the
clause's own; a `const` takes no parentheses (`definition TWO: TWO = add(ONE, ONE)`).
The symbol is a `pred`, `oper` or `const` this file declares, anywhere in the file, with
no definition block and no other `definition`. Like an `axiom`, a `definition` belongs in
a library file's header. It has no name of its own, so `by cite` cannot reach it.

The long form takes one NON-RECURSIVE clause: `f` appears only as its head `f(<head>)`. An
EXPLICIT clause (`f(<head>) = …` or `f(<head>) iff …`, its left side exactly the head, under any
`forall` and `->` guards) owes nothing. An IMPLICIT one characterizes `f(<head>)` by a property
and declares `existence:` and `uniqueness:` after the clause, which the checker synthesizes and
checks as it does for a block:

```2b4m
definition limitAt(f, p): hasLimitAt(f, p) -> tendsTo(f, p, limitAt(f, p))
  existence: aLimitExistsWhereThereIsOne,
  uniqueness: theLimitOfAFunctionIsUnique
```

A predicate is always explicit. A recursive clause owes `termination:`, which only a definition
block declares.

Where a rule wants a fact rather than a citation — a `specialize` head, a `simplify`
rewrite, a model's `<-` target — `definition(f)` names it:
`[using specialize definition(isZero)(ZERO)]`, `src.ax <- definition(f)`.

**`--axioms` tells the two apart.** A definition clause is reported as a
DEFINITION rather than listed beside genuine assumptions, because it is not
something to weigh: it introduces a symbol, where an assumption constrains a
primitive. `--library` likewise reports an unused definition as a definition —
and still fails on one, since a definition is as much a library's surface as an
axiom is.

**How this differs from `macro`.** A `macro` is a MACRO: it is substituted
before anything else looks at the text, the kernel never sees the name, and it
therefore cannot be cited, mapped by a model, or named anywhere a symbol is
required. A definition block declares a REAL symbol and characterizes it with an
axiom. Reach for `macro` for an abbreviation, a definition block for a symbol
that must exist in its own right.

### KEYWORD: axiom

Asserts a formula without proof. Axioms are the file's assumptions; a proof cites
one with `[by cite NAME]`, and `2b4m query uses` lists every fact a proof cites.

```2b4m
axiom addZeroLeft: forall b: Nat; add(ZERO, b) = b
```

### KEYWORD: definition

Defines a `pred`, `oper` or `const` this file declares, apart from its declaration: the
head restates the symbol applied to fresh variables, which bind the clause. It is cited
`[by definition NAME]`, never `by cite`, and `--axioms` reports it as a DEFINITION rather
than an assumption. See `DEFINITION BLOCKS`, "The long form".

```2b4m
definition double(n): double(n) = add(n, n)
```

### KEYWORD: theorem

Asserts a formula with a `proof ... qed` block, which the kernel checks.

```2b4m
theorem addZeroRight: forall n: Nat; add(n, ZERO) = n
proof
  ...
qed
```

### KEYWORD: lemma

The same declaration as `theorem` — identical syntax, identical kernel treatment (a
lemma's fact kind IS `theorem`) — declaring a result **this file does not export**. It
says "a step on the way to something here", so a reader need not weigh it as part of
the file's interface.

Its proof obligation is **demand-driven**, which is the one way it differs from a
`theorem`: a theorem is a root of demand and proved for being declared, while a lemma
is proved where a citation pulls on it. A broken lemma nothing cites therefore reports
only that nothing cites it; the proof error appears as soon as something does. Naming
the lemma yourself (`2b4m check <file> <lemma>`) is itself a demand, so that proves it.

```2b4m
lemma addZeroOnTheLeft: forall b: Nat; add(ZERO, b) = b
proof
  ...
qed
```

Cite it within its own file exactly like a theorem. Another file may not, by either
route — naming it through the declaring file's namespace (`[using theory(I) helper]`)
or re-exporting it with a `fact` alias. Both are errors that
name the lemma and offer the fix: make it a `theorem` where it is declared, and add
its `intheory` entry.

Note that a lemma needs no `intheory` entry of its own, which is the other half of
the same idea: the manifest lists what a file EXPORTS, and a lemma is not that.

For a result nothing should cite *at all* — a file demonstrating its theory rather
than contributing to it — see `### KEYWORD: exercise`, which is a root of demand like
a theorem but citable by nobody.

**A lemma nothing cites is an error.** Nothing outside the file can reach it, so an
uncited one is reachable by nobody — the proof carries no load and without the check
nothing would say so. Wire it up, promote it to a `theorem` (adding its manifest
entry), make it an `exercise` if its job is to demonstrate rather than to be used, or
delete it. `--draft` relaxes this.

The check is a **demand-graph query**, not a scan of the source text: a lemma is
registered as *pending* and a citation is what moves it off that list, so what is
still pending once the engine goes quiescent was never demanded. Two consequences
worth knowing:

- **A single-theorem check reports nothing here.** Only the named root was ever a
  demand source, so a narrow check has no basis for a file-wide hygiene claim. The
  whole-file and directory runs are where the report belongs.
- **Two lazy constructs are subtracted before reporting.** Neither a theorem-SCHEMA's
  body (instantiated on demand) nor a `model` (validated only when cited) is elaborated
  unless used, so a lemma reachable only through one is never demanded — yet remains
  reachable by a caller who instantiates the schema or cites the model. Reporting those
  would force a `theorem` promotion that pads the manifest, which is the thing `lemma`
  exists to avoid.

### KEYWORD: exercise

The third proof-carrying declaration, with the same syntax as `theorem` and `lemma`
and the same kernel treatment (all three intern as fact kind `theorem`). What it
changes is who may cite the name:

```2b4m
exercise theProductRuleHolds: forall f, h, g: Fn; forall a, df, dh: Real;
  ((forall z: Real; apply(g, z) = mul(apply(f, z), apply(h, z)))
  and isDerivativeAt(f, a, df)
  and isDerivativeAt(h, a, dh)) ->
  isDerivativeAt(g, a, add(mul(apply(h, a), df), mul(apply(f, a), dh)))
proof
  @conclusion |
    …
    [using theory(arithmetic) theProductsDerivativeIsTheProductRule]
qed
```

Two properties, and no other keyword has them together:

- **A ROOT OF DEMAND**, like a `theorem`: proved for being declared, so an ordinary
  file or directory `check` runs it. It does not wait for a citation, which it could
  never receive.
- **CITABLE BY NOTHING** — not from another file, and not from its own. This is the
  one place `exercise` is stricter than `lemma`, which its own file cites freely.

**It owes no `intheory` entry.** The manifest is a table of contents for what a file
EXPORTS; an exercise exports nothing.

**WHAT IT IS FOR.** A `<namespace>/examples.b4m` whose job is to EXERCISE what its
theory publishes rather than to publish anything itself. `--library` already requires
that every axiom a library declares is rested on by some theorem there, which is why
those files exist; the same argument reaches a theory's HEADLINE results, which are
exported because they are the point of the theory rather than because a later file
happens to need them. Citing them in an exercise makes a genuinely-uncited export a
real signal instead of noise.

Neither alternative works. Built from `theorem`s, an examples file pads the export
manifest with things that are not exports. Built from `lemma`s it cannot exist at
all: a lemma is demand-driven, so each would need a citation — the opposite of the
point, since nothing should depend on a demonstration.

**The refusal reaches every route a name travels**: a bare in-file citation, a
`[using theory(I) name]`, and a `fact` re-export.

### KEYWORD: fact

**Localizes a named fact** — an `axiom`, a proven `theorem`, or a `hole` — from an
imported namespace, binding it to a local name whatever its origin kind:

```2b4m
fact addZeroLeft = peano.addZeroLeft      // origin is an axiom
fact addZeroRight = peano.addZeroRight    // origin is a theorem
fact remmert = analytic.remmert           // origin is a cited hole
```

ALIAS-ONLY: there is no `fact X: <formula>` local form. A local claim always HAS
a kind — `axiom` for this theory's own primitive, `theorem` for a proved result,
`hole` (optionally with `cites`) for an unproved one — so a bare `fact` is a hard
error that names those three.

Why one keyword rather than restating the target's kind: that kind is the
**target's** property. The alias cannot know it and nothing would check it, so a
restated kind could silently disagree with its origin. `2b4m check --axioms` resolves every fact to its ORIGIN and
reports the true kind there, so nothing is lost. `axiom X = …` and
`theorem X = …` are hard errors naming `fact`.

Alias-collapse is unchanged: identity is by ORIGIN, so the re-export and its
target are the same entity everywhere.

### KEYWORD: hole

An **aspirational placeholder** — a claim stated up front, accepted mechanically
like an `axiom`, but tracked as a hole. Use it to **scaffold** (state a lemma,
build the proof that needs it, fill it in later) or to **reason conditionally**
("suppose an odd perfect number exists; here is what follows"). Cited exactly
like an axiom: `[by cite myHole]`.

```2b4m
hole zeroIsEven: even(ZERO)
```

Holes are **disclosed, never silent**: a theorem that (transitively) rests on a
hole is tracked, and **default mode REJECTS the file** — it exits nonzero and
lists each hole with its `file:line` and the theorems that depend on it, so a
hole-bearing result is never mistaken for complete. `--draft` allows holes
(exit 0) with a loud banner naming them. Holes are **orthogonal** to the speed
flags: `--fast` never accepts a hole; only `--draft` does. Once you prove a
hole, turn it into a `theorem`.

A hole with a parameter list is a **hole schema**, used through `[using instantiation h(args)]` like any
schema. Every instance rests on the hole, so it is disclosed the same way: default mode rejects a bare one
(listed once however many instances reach it), `--axioms` marks it `— HOLE`, and a cited one
(`hole h(prop(Nat)) cites "…": …`) passes as a cited hole.

**Scaffolding with holes — the top-down workflow.** The primary use. State the goal as a
`theorem`, every missing piece as a `hole`, and write the goal's proof first; then
discharge the holes leaf-first. The payoff is that the CONSUMER fixes each interface
instead of you guessing it, which is where inventing a signature bottom-up goes wrong.
Practical notes:

- **The checker is your worklist.** Each `check --draft` reports the next unresolved
  reference by name; stub it as a hole and continue. You do not have to foresee the
  helper set.
- **A hole in a LIBRARY directory poisons its gate.** One hole anywhere under a directory
  checked with `--library` forces that whole sweep into `--draft`, which hides every other
  file's problems. Keep hole-bearing scaffolds outside the library and move them in
  once filled.
- **An UNCITED hole is invisible.** Disclosure is driven by what DEPENDS on a hole, so a
  stub nothing cites is silently ignored rather than reported. Holes are load-bearing
  stubs, not a to-do list.
- **There is no mid-proof stub.** `[by hole]` is a parse error — `hole` is a top-level
  declaration only. A gap inside a proof must be lifted to its own named hole with a fully
  written statement, so top-down front-loads the design thinking rather than deferring it.
- **Finish on plain `check`.** Default mode prints each remaining hole with its
  `file:line` and the theorems resting on it, which makes an exact regression golden while
  the work is in progress.

**`cites` OR BARE — the choice names which task you are doing.** `hole X cites "<locator>":
<statement>` passes strict `check`; a bare `hole` does not. That is not a convenience
difference, it is a statement about who owes the proof:

- A **LOGICAL CHECK** asks "do these steps compose?" — so the author's own claims are
  PREMISES of the question, granted with `cites`. A bare hole there would assert a debt you
  deliberately chose not to take on, and the check would never go green.
- A **FULL FORMALIZATION** asks "is this true from foundations?" — so an author's assertion is
  exactly what you owe, and it is a BARE hole. `cites` narrows to genuine literature.

The same statement therefore gets opposite treatment in the two tasks, and a
`cites "assertion: …"` properly becomes a bare hole when the task shifts from checking to
formalizing. A bare `hole` is ALWAYS a pin for later.

Tier the locator so `--axioms` reads as an accounting: `standard:` (classical, with a textbook
source), `assertion:` (the source asserts without proving), `gap:` (absent from the source
entirely), `refuted:` (false, counterexample checked). `cites` records WHERE a claim came
from, never that it is true.

**When NOT to bother.** If the statement is already given — a textbook's own lemma, a
signature the source dictates — build it bottom-up; its shape is not in question and the
hole machinery only adds the costs above.

### Schemas — a parameter list, not a keyword

Schematic axioms and theorems. There is no `schematic` keyword — the parameter
list alone is what makes a declaration a schema.
A parenthesized parameter list makes an `axiom` or `theorem` **schematic**:
a stored form with `comptime` semantics. Each `instantiate` use substitutes
concrete, written-out arguments and (for theorem schemas) re-checks the proof at
that instance. Predicate- and function-valued parameters are supplied as `fun`
lambdas.

A parameter's SHAPE says what kind of thing it stands for — there is no keyword,
and the four shapes are distinguished on one-token lookahead after the name:

| spelling | kind | supplied as |
|---|---|---|
| `x: Nat` | a VALUE of that sort | a term |
| `q()` | a nullary predicate — a PROPOSITION | a proposition |
| `prop(Nat)`, `spec(Elem, Elem)` | a PREDICATE of that arity (result is `Prop`, always) | `fun x: Nat => …` |
| `f(Item) => Item` | a FUNCTION with that result sort | `fun x: Item => …` |

A predicate parameter writes no result because it cannot have one — a predicate
is always into `Prop`. Note `(prop: Nat)` is unambiguously a VALUE parameter (the
`:`); the predicate one means is `prop(Nat)`.

**A lambda's binders are COMMA-SEPARATED GROUPS, each with its own sort.** Same-sort binders
group (`fun y, z: Element => …`) and groups of different sorts separate with a comma too:

```
fun i: Nat, v: Q => …            // spec(Nat, Q)
fun a, b: Nat, v: Q => …         // spec(Nat, Nat, Q) — (a,b : Nat) then (v : Q)
```

```2b4m
axiom induction(prop(Nat)):
  prop(ZERO) -> (forall k: Nat; prop(k) -> prop(succ(k))) -> forall n: Nat; prop(n)

theorem contrapositive(p(), q()): (p() -> q()) -> (not q()) -> (not p())
proof
  ...
qed
```

**Schema well-formedness (the per-instance gate).**
A theorem schema's proof body is verified **once per instantiation site**: at
each `[using instantiation NAME(args) …]`, the body is elaborated at the real
arguments and kernel-checked. That per-instance proof is the *only* soundness
gate, and it always runs — `instantiation` is never `--fast`-trustable (admitting
it shape-only would skip exactly this proof).

A schema need **not** be a true universal. A narrow schema whose body only holds
for some arguments is bad form, not an error — it simply declares fine and fails
at the first instantiation whose arguments make the body unprovable (the prover
catches you there). There is no declaration-time check: an *uninstantiated*
schema is never verified (nothing demands its body).

The rule of thumb: **a schema is checked where it is used**, like a macro whose
expansion must prove out at each call. If you want a schema treated like a
theorem (proved standalone), instantiate it — or wrap it in a named theorem.

Instantiations are **not cached**: a plain theorem is checked once and cited
by reference thereafter, but a schema's proof is re-run at every instantiation
site (the parameters differ, so there is no single fixed result to cache). If
an expensive instance is reused, **realize it into a named theorem** — write a
plain `theorem` whose one step is `[using instantiation NAME(args) ...]`, and cite
that theorem from then on. Naming pays the instantiation cost once and reuses
it through the ordinary `proven`-flag mechanism; it also keeps the reuse
explicit and greppable rather than hidden in a kernel memo table.

(This is guidance for today, not a guarantee. We may cache instantiations
directly in the future — but a proof checker whose *soundness surface* has to
care about assistant speed is a design smell, so any such cache would have to
earn its keep without expanding what must be trusted. For now, caching stays
in the language, as named theorems.)

**A schema cannot instantiate itself.** Its proof is the same at every instance, so a proof that
instantiates its own schema, directly or through another, always reaches a further instance and
never ends. Two checks stop it at the instantiation that would continue it. An instance already
in progress further up the chain is reported as `cyclic schema instantiation of 'ping'`. A schema
that would appear more than `--schema-repeats` times in one chain (default 1000) is reported
with that limit. The second catches a schema that instantiates itself at a growing argument,
where every instance is new. Every proof that can check uses each schema once per chain, so the
limit never changes which proofs pass, only how soon a runaway one stops. Recursion over a
schema's argument comes from an induction principle the proof cites, not from the schema
citing itself.

### KEYWORD: intheory

Forward-declares a theorem: `intheory <name>` promises that `<name>` will be
proved later in this file — a verified table of contents. (The name reads as
"in theory it holds — you're on the hook to prove it later.") A missing or
wrongly-kinded definition is an error at the `intheory` line.

```2b4m
intheory addIsCommutative
```

A theory whose proofs live in sub-theory files makes the same promise with a
FORWARD — an alias to the fact another file proved — grouped in the same
section:

```2b4m
theory divides_theory <<< "std/integer/divides.b4m"
fact gcdGreatest = divides_theory.gcdGreatest
```

**Required.** Every `theorem` a file proves must have its manifest entry, and every
entry must be kept — the two directions together make the header a VERIFIED TABLE OF
CONTENTS that cannot drift from the body. A reader learns what a file proves without
reading it.

A `lemma` is exempt by construction: it is the file's own working step, not part of
what the file publishes, so it has nothing to announce. That is the choice the
diagnostic offers — add the entry, or make it a `lemma`.

This is author hygiene rather than soundness, so `--draft` relaxes it; a
work-in-progress file stays writable.

**Under `--library`, the manifest must also be in the HEADER.** A library file's header
is its interface: everything it ASSUMES (`axiom`, `hole`) and PROMISES (`intheory`) is
declared before the first `theorem`, `lemma` or `model`, so a reader learns both without
reading a proof. After that point those three are errors.

Vocabulary stays legal anywhere — `sort`, `oper`, `const`, `pred`, `macro`, a `fact`
alias, a further `theory` declaration — since none of it adds an assumption or a promise.
A `fact` is header vocabulary rather than a boundary: an alias is a local name for the
same thing, so it is the same kind of declaration as the `sort`/`oper` aliases it sits
among.

The rule applies ONLY under `--library` (a working directory is not a published library)
and ONLY to `.b4m` files — a literate `.md` is a document whose prose drives its
declaration order.

**`2b4m index <file.b4m>` prints that header** — every line before the first `theorem`,
`lemma` or `model`, with the trailing newline stripped. It is how you read a file's
interface without opening its proofs: what it assumes, what it promises, and the
vocabulary it speaks. A file with no proof is entirely header, so its whole contents are
printed. `.b4m` only, for the reason above.

`intheory` promises a fact proved later in THIS file; a forward is that promise
kept in another. Forward a theory's takeaway RESULTS, not the lemmas that got
there — a consumer wanting a lemma imports the sub-theory directly. Name the
import so it cannot collide with what it forwards (`divides_theory`, not
`divides`).

### KEYWORD: theory

Loads another file under a namespace. Members are referenced with
qualified names (`peano.Nat`, `peano.addZeroLeft`). Paths beginning
`std/` resolve in the standard library (`$B4M_STD_DIR`, default `./std`);
other paths resolve relative to the importing file.

```2b4m
theory peano <<< "std/peano.b4m"
```

A fact from another file is cited whole with a `theory` `using` step, or by a qualified
`I.thm` in an accelerant's head or ref slot (`[using specialize I.thm(args) …]`); a kernel
`[by cite …]` names a same-file fact only. A `theory` step is fully
verified by default; under `--fast` (or `--fast-only theory`) it is *admitted* — accepted
by matching the cited statement — and disclosed in the summary. Admitting the
word trusts the citation SHAPE, not the imported proof: a demanded imported
theorem is still re-checked in its own file, so a broken import is caught
regardless of the flag. Imported schematic theorems are always re-checked at
each instantiation (`instantiation` is never trustable).

### Aliases — a declaration keyword + `= ns.name`

Any declaration keyword followed by `= qualified.name` creates a
kind-checked **view** of an imported entity — a local name for the same
thing, not a copy, so facts proved through either spelling interoperate.

```2b4m
sort Nat = peano.Nat
oper add = peano.add
fact addZeroLeft = peano.addZeroLeft
fact addIsCommutative = peano.addIsCommutative
```

### KEYWORD: model

Declares that a local sort **is a model of** a (usually imported) abstract theory, so
that theory's whole proven corpus transfers to the local sort — a working
feature used throughout `std/`. A `model NAME { … }` block interprets the
abstract theory's primitives as local symbols (with `:`) and discharges its
axiom obligations with local facts (with `<-`), and in exchange every theorem the
theory proves becomes citable at your sort via `[using model(NAME) source.thm]`.
Where an alias
identifies one entity with another, a `model` is a **named namespace of overloads** —
you map each of the theory's primitives (its sorts, operations, constants) and
discharge each of its axioms, and in exchange every theorem the theory proves becomes
citable at your sort.

```2b4m
theory group <<< "std/group.b4m"

model RingIsAnAdditiveGroup {
  group.Group:      Rat               // `:` — a sort interpretation
  group.E:        ZERO              // `:` — primitives: source symbol : local symbol
  group.op:       add
  group.inverse:  neg
  group.opIsAssociative   <- addIsAssociative  // `<-` — an axiom obligation discharged by a local fact
  // ... one `<-` line per remaining group axiom
}
```

(A `model` can also map same-file content, naming its symbols bare — most
useful for regression tests and test probes.)

There is **no header of any kind** — a `model` is just its mappings, a bag of
overloads. Two line forms, distinguished by operator:
- **`source : target`** — INTERPRET a source sort or symbol as a local one (a
  sort-mapping like `group.Group: Rat` is just one more overload in the bag). The
  target's arity/sort-shape must be compatible with the source's.
- **`source <- localFact`** — DISCHARGE a source axiom obligation with a local
  axiom or theorem whose formula, seen through the mapping, *is* that axiom.
Using `:` on an axiom (or `<-` on a symbol) is a hard error — the two relations
are distinct (interpretation vs. verification) and the syntax must say which you
mean. A source *theorem* is not mappable at all (it materializes through the
mapped axioms) — when the source theory uses such a theorem to discharge ANOTHER model's
axiom, name that obligation instead, with `Model@axiom` (below). To discharge an obligation with a theorem transferred through ANOTHER
model, forward it by hand: a one-line `lemma t: <stmt> [using model(Other) src.thm]`,
then `src.ax <- t`.

**What a mapping names: a SPELLING.** A model maps `(namespace, name)` pairs — the
spellings its block writes — and nothing else. The spelling you name moves; a name that
*aliases* it follows, one hop at a time; every other spelling, the ROOT declaration
included, denotes itself. So **name the root** (`group.Group: Perm`) when the whole
structure should move: every alias anywhere above it follows. Naming only an alias
(`subgroup.Group: Perm`) moves that spelling alone — proofs in `group.b4m` re-proved under
the model keep `Group`, and the first citation across the two fails with a sort mismatch.
That narrowness is a feature: a source file can use ONE entity in TWO ROLES under two
spellings (`real.Real` as the values a series takes and as the magnitudes bounding it),
and a model moves one role by naming only its spelling. Facts obey the same rule: a
`<-` keyed at a fact alias discharges citations of THAT name, not of the origin axiom.

**A `:` target is a SYMBOL or a `macro`**, never an expression written in the block. To map
`ring_poly.ONEP` onto `monomial(oneF, ZERO)`, name the expression first (`macro monomialOne =
monomial(oneF, ZERO)`, or an `oper` with a defining clause) and map onto the name. An applied term
in that position parses as the guarded-const form, so the error speaks of a guard witness.

**A `<-` target must STATE what the source states once mapped**, up to renaming bound variables;
an equivalent statement is not enough, and nothing compares them at the block. The first transfer
that cites the discharge fails instead (`step claims … but instantiate derives …`). Read the
target's statement, not its name: `absIsNonnegative` sounds like `0 <= |a|` and is not.
`2b4m debug model` lists the block's pairs.

**Aliases are the two-role interface, and three forms of them discharge.** A `fact` alias of
an ℝ THEOREM (`fact theTriangleInequality = real_abs.triangleInequality`) is discharged by a
`<-` at the alias whatever its origin's kind — at home it is the theorem, under the model the
discharging fact. An alias of a DEFINITION SYMBOL (`oper sub = real.sub`) carries the origin's
clauses under its own spelling: `[by definition(0) sub]` and `polynomial(<that file>)` cite
`definition{sub}{0}` there, and `<- csub` discharges it arm for arm at the alias. A `fact`
alias of a SCHEMA discharged by `<-` is INSTANTIATED as the discharging schema, an ordinary
instance over its own file, so the args written in the source file's spelling meet parameters
that already speak the target's sorts. `std/real/exp.b4m` and `std/complex/exp.b4m` are the
worked case.

**Guarded models — mapping onto a refined (subset) sort.**
A model is **GUARDED** (relativized to a subset) exactly when a sort-mapping's
target is a **predicated sort** — e.g. `group.Group: GrpH` where
`sort GrpH = Group where inH`. Each transferred theorem is then RELATIVIZED — a
`inH(x) ->` guard is injected at every binder over the mapped sort (a
multi-qualifier sort `Group where inH and inK` injects the **conjunction**
`(inH(x) and inK(x)) ->`). Re-running the source proof, an instantiation at a
witness `t` owes `inH(t)`; the model must supply the fact that establishes it. It
does so by NOMINATING dischargers, right on the `:` symbol-map that introduces the
obligation — with a spelling that differs by symbol kind:

- **`src.C: TGT(fact, …)`** — a CONST mapped to `TGT` nominates the GROUND base
  fact(s) proving `TGT`'s membership, one per guard predicate of the target sort
  (parens form). E.g. `group.E: ZERO(zeroInH)` where `axiom zeroInH: inH(ZERO)`.
- **`src.op: F -| closure, …`** — an OPER mapped to `F` nominates the CLOSURE
  fact(s): `F` preserves membership. E.g. `group.op: add -| addClosed` where
  `axiom addClosed: forall a, b; inH(a) -> inH(b) -> inH(add(a, b))`. The `-|`
  reverse-turnstile reads like `<-`: the obligation-bearer on the left, the
  discharging fact on the right. A comma list gives one closure per guard predicate.

Using the parens form on an oper (or `-|` on a const) is a hard error. At each
membership obligation the transfer walks the witness term: a const cites its base
fact, a `fix`-bound variable uses its block guard, a composite `op(a, b)` applies
`op`'s nominated closure and RECURSES on the guarded arguments. An UNCONDITIONAL
source axiom mapped to itself is auto-WEAKENED (`∀a; P ⊢ ∀a; inH(a) -> P`), no
hand-written relativized copy needed; a definition clause paired by `src.f <- f` is
weakened the same way. The inserted steps are ordinary ones, and the kernel checks them.

```2b4m
// the subgroup H ⊆ G is a group: map group's sort onto `Group where inH`, nominate
// the membership facts, and the whole group corpus transfers relativized to H.
sort GrpH = Group where inH
axiom identityInH: inH(E)
axiom invClosed:   forall a: Group; inH(a) -> inH(inverse(a))

model SubgroupIsGroup {
  group.Group:     GrpH
  group.E:       E(identityInH)          // const → base fact
  group.op:      op -| opClosed           // oper → closure fact
  group.inverse: inverse -| invClosed
  group.opIsAssociative  <- group.opIsAssociative         // unconditional axiom, auto-weakened
}
```

To discharge an obligation by transferring a theorem THROUGH another model, forward
it with a one-line lemma and discharge with that:

```2b4m
lemma hOpIsAssociative: forall a, b, c: H; op(op(a, b), c) = op(a, op(b, c))
proof
  @conclusion |
    forall a, b, c: H; op(op(a, b), c) = op(a, op(b, c))
    [using model(HSubGroup) subgroup.opIsAssociative]
qed

model HGroup {
  …
  group.opIsAssociative <- hOpIsAssociative
}
```

This is the composition that layers `subgroup`-is-a-group onto `group`-is-a-group (see
`tests/cases/model/model_subgroup_transfer.b4m`). The transfer stays a citable,
greppable fact rather than being hidden inside the model block.

**An obligation the source theory's own model discharged: `Model@axiom`.** Suppose `B` models
`A` and pays `A`'s axiom with a THEOREM of `B`. A model of `B` that re-proves one of `A`'s
theorems needs that axiom at its own sort, and has no name for it: `B`'s fact is a theorem, so
it is not mappable. The obligation itself is, read through the model that owes it:

```2b4m
// std/rational/polynomial.b4m — F[x] models a ring, and its ring axioms are theorems
model RatPolyIsAFieldPoly {
  …
  field_poly.PolyIsARing@ring.addZeroLeft <- addZeroLeft
}
```

Write what follows the `@` as the left side of a `<-` in THAT model's block; it is resolved in that
model's file, so this file need not import `ring`. The path nests, one model per layer,
outermost first: `two.TwoIsOne@one.OneIsBase@base.opAssoc`. It is always a `<-`, and the fact is
checked where the source proof cites the axiom, like any other discharge. Fixtures:
`tests/cases/model/through/`.

A model **may leave some axioms unmapped**. Citing a transferred theorem whose
proof depends on an unmapped axiom is **rejected**: under the transfer the unmapped
source axiom stays the source axiom, so its formula fails to match the transferred
step's (relativized) claim, and the step doesn't check.

The head is just `model NAME {` — there is NO `=` header or `where` on the head.
No mapping is distinguished: the sort a source theory reasons over is mapped by an
ordinary line in the block, and any guard is inferred from a predicated target
sort (below). The instance is **named** because one sort can model one theory more
than one way — ℚ is a group under `+` *and* (on ℚ∖{0}) under `×`. Each named model
keeps its own mapping; a use names which.

**Guarded models.** A model is relativized to a subdomain NOT via a header, but by
mapping the source theory's sort onto a **predicated (refined) sort** — the guard is
inferred from that sort's qualifier:

```2b4m
sort NonzeroRat = Rat where nonzero   // the refined (predicated) sort
model MultiplicativeGroup {
  group.Group:      NonzeroRat          // predicated target → the model is guarded by `nonzero`
  group.op:       mul
  group.E:        ONE
  group.inverse:  reciprocal
  // ... axiom obligations, each already guarded by `nonzero`
}
```

Mapping `group.Group` onto the predicated `NonzeroRat` (= `Rat where nonzero`) makes
the model guarded: every transferred theorem picks up a `nonzero(...)` guard on each
of its bound variables (a `forall a: Group; P(a)` becomes `forall a: Rat; nonzero(a)
-> P(a)`), and the local facts discharging the axioms must carry the same guards.
The guard is a unary predicate over the mapped sort (or the conjunction of several, `where
inH and inK`); for a compound condition, `pred`-declare it or `macro` it.

**Using a transferred theorem** — cite it through the model with the `model`
justification rule (see *Justification rules* / *Automation*):

```2b4m
theorem addCancelLeft: forall a, x, y: Rat; add(a, x) = add(a, y) -> x = y
proof
  @conclusion |
    forall a, x, y: Rat; add(a, x) = add(a, y) -> x = y
    [using model(RingIsAnAdditiveGroup) group.cancelLeft]
qed
```

`[using model(RingIsAnAdditiveGroup) group.cancelLeft]` takes `group`'s abstract
theorem, rewrites it through the `RingIsAnAdditiveGroup` mapping (relativizing by the
guard if any), and checks the result equals the goal. It is an **accelerant**, and
precisely what `--fast` keeps versus drops here is worth knowing: the α-match of the
transferred statement against the claim **still runs** (so a claim that is not the
transfer of the cited theorem is rejected in both modes), and the theorem is marked
accelerated in the summary. What `--fast` drops is the per-axiom OBLIGATION COVERAGE
check — whether the mapping actually discharges every axiom the source theorem's proof
rests on. In default mode that check runs, and the transfer is legitimate because the
obligations were verified and the source theorem was already proven over the abstract
sort — so nothing is trusted that wasn't derived.

**Transferring a SCHEMA.** A model can also transfer a source theory's *schema*
(an induction/recursion family like `peano.induction`, parameterized by a
predicate). Discharge it with a `<-` line whose source is the schema and whose
target is a **locally-declared schema** of the same shape — an axiom *or* a
theorem (a schema is discharged with `<-` whether the source is an axiom or a proven
schema):

```2b4m
model NonNegIntsAreNat {
  peano.Nat: NonNegInts         // NonNegInts = Int where nonneg  (guards the transfer)
  peano.succ: succ
  // ... axiom obligations ...
  peano.induction <- nonnegInduction
}
```

The discharge target (`nonnegInduction`) must itself be a schema; its statement
must be the **guard-relativized remap** of the source's body (every `∀` over the
sort gains `nonneg(x) ->`). That match is verified once, at the model declaration
(even if the schema is never cited). Then `[using model(NonNegIntsAreNat) peano.induction]`
inside a schema body instantiates the discharge at the caller's predicate
parameter — kernel-checked, untainted. (A schema transfer is only cited *inside a
schema body*, where a predicate parameter exists to instantiate.)

Note a schema transfer moves the *shape*, not any free lunch: a model's sort
still owns whatever axiomatic commitment the schema encodes (the discharge is
typically a local `axiom`). E.g. ℤ-induction cannot be derived from ℕ — the
nonneg model gives only the conditional nonneg schema — so ℤ still axiomatizes
its induction; the transfer just guarantees the nonneg schema is exactly ℕ's,
relativized.

> `model` is 2b4m's lightweight take on what typeclasses (Lean), locales
> (Isabelle), and module functors (Rocq) do — but explicit and search-free: you
> name the instance at every use, the mapping is one level deep, and the transfer
> is a checked source-to-source rewrite that never enters the kernel. No instance
> resolution, no coherence machinery. (See `design/model-design.md`.)

### SET SIZE vs SORT SIZE — how to count anything

**One `size` serves the whole library: `std/set/finite.b4m`'s.** Never write a second
counting notion. Which route you take depends only on what the thing being counted is.

| what you are counting | route |
|---|---|
| a `Set` of `Element` | `std/set/finite.b4m` directly — `size`, `hasSize`, `isFinite` |
| a structure whose carrier IS `element.Element` | model `std/group/size.b4m`'s pattern: declare the structure on `Element`, model the abstract theory onto it, and `size` applies natively. A subobject is a `Set` VALUE, so it can be QUANTIFIED over |
| a subobject of a carrier that is NOT `Element` (`group.Group`, `Perm`, `Zn`, `Quot`, …) | model **`std/peano/sized.b4m`**: supply `embed: Carrier => Element` + its injectivity, and the subobject's IMAGE is a countable `Set`. `std/group/sized-group.b4m` does this at `group.Group` |

**Why the third route exists, and why it is not optional.** `finite.b4m` is single-sorted by
design: `hasSize(a, n)` is "equinumerous with `segment(n)`", and `segment` embeds ℕ *into the
universe being counted* via `numeral: Nat => Element`. That is what lets counting work with
ordinary one-sorted `Fn`s. It also means **`finite.b4m` cannot be INSTANTIATED over another
carrier** — `numeral` into a FINITE carrier (`Perm`, `Zn`) is inconsistent. So you never lift
counting *onto* a carrier; you lift the carrier's *objects into* `Element` and count there.

**What the injection costs.** `embed` + `embedInjective` is a signature assumption, not a
mathematical claim: nothing is proved about `embed` beyond injectivity, and any carrier admits
such a map because `Element` is unconstrained. It is correctly an `axiom` rather than a `hole`
— there is nothing to prove, and no citation to find.

**What it buys.** `std/peano/sized.b4m` proves the transfer facts ONCE: a subobject reifies to a set
(`theImageExists`), membership agrees (`theImageContainsExactlyTheSubobject`), the order is
well defined (`theImageHasAUniqueSize`), and — the payoff — a **pointwise implication on the
carrier becomes `subset` of the images** (`imageRespectsImplication`). With that last one,
every `finite.b4m` theorem phrased in `subset` (`subsetOfFiniteIsFinite`,
`properSubsetIsSmaller`, `pigeonhole`, `disjointUnionSizesAdd`) speaks about the carrier's
subobjects with nothing restated. A consumer's theorems are then one line each:
`[using model(M) sized.<thm>]`.

**The LISTING encoding is the legacy route for PROOFS, and a peer for STATEMENTS.**
`std/group/lagrange.b4m` and `std/group/coset.b4m` encode `|G| = n` as `listsTheGroup(v, n)`
— a sequence of n distinct entries covering the group. Those proofs stand; do not rewrite them, and prefer `size`
vocabulary for new results.

**When a result must hold in BOTH worlds, state it against `std/counted.b4m`.** That is the
abstract counting interface: a `Sort`, `hasCount(A, n)`, `within(A, B)`, and two axioms —
a count is unique, and counting is monotone under inclusion. Both representations model it:
`std/set/counted.b4m` (Sort := `Set`, hasCount := `hasSize`, within := `subset`) and
`std/group/counted-listings.b4m` (Sort := a reified `Listing` sort with `theSeq`/`theLength`
projections, within := `listingWithin`). A theorem proved once in `counted.b4m` transfers to both
as a one-line `[using model(M) counted.<thm>]`.

Two things to know before reusing that pattern. **A pair must be reified**: `counted.Sort`
is one sort, so the listing world needs a `Listing` sort with projections rather than modeling
`(Seq, Nat)` directly. And **the interface is deliberately weak** — strictness under proper
inclusion was left out, because the set world has it (`properSubsetIsSmaller`) but the listing
world has no such lemma and proving it needs a fresh induction over sequences. An interface one
representation cannot honestly discharge is worth less than a narrow one both can; add an axiom
when a consumer needs it and both sides can pay.

**So there are THREE counting tools, and they do different jobs:** `finite.b4m` is the ground
truth for sets of `Element`; `sized.b4m` carries finite.b4m's FULL strength onto a foreign
carrier by injection (use it when you want pigeonhole, disjoint unions, bijections there);
`counted.b4m` carries a WEAK common core across every representation (use it when the result
must not care how the thing is counted).

**Two things `model` ALREADY does — do not build a mechanism for them.** Both come up
as "we need parameterized sorts"; neither needs one.

- **A sort parameterized over a SORT** (`Set(X)` — sets of sets, sets of permutations):
  declare the instance's symbols, restate the theory's axioms over the new sort, and
  `model` the theory onto them; its whole corpus transfers. `std/collection.b4m` is the
  precedent: `element.Element: Set`, `set.Set: Collection`, six restated membership axioms,
  and the entire set algebra holds of collections one line each. The restating IS the
  instantiation — comptime generics, in this language's shape.
- **A sort parameterized over a VALUE** (the elements of `H`, residues mod `N`): a `const`
  for the parameter, a predicate that reads it, and `where` — `const H: Set`,
  `pred inH(x: Element) iff member(x, H)`, `sort HSort = Element where inH`. A guarded
  model onto `HSort` then runs any theory inside it (`std/group/size/examples.b4m`'s
  `HElementsAreAGroup` runs group theory inside a subgroup given as a set). The bridge BACK — from a
  refined sort to a `Set` value, so it can be quantified over, sized, compared — is
  `std/set.b4m`'s `setFromPredicate` comprehension schema; `std/set/examples.b4m` shows
  both moves. What this does NOT reach: a parameter that is a *bound* variable (no
  model targets a `fix`-block eigenvariable). Inside an ambient structure on `Element`
  that rarely matters — the ambient theorems already hold of `h`'s members — and the one
  honest residual is a quotient by a bound `N`, whose operation `mulQ(N, ·, ·)` differs
  from the ambient one.


## Formulas

Quantifier binders end with a semicolon; connectives are words; `->` is
implication (right-associative), `and`, `or`, `not` are the other boolean
operators, `iff` is the biconditional (lowest precedence), and `=` / `!=`
compare terms of the same sort.

`P iff Q` is **surface sugar** — it desugars to `(P -> Q) and (Q -> P)` and never
reaches the kernel. So a biconditional is proved with `make_equivalence`, eliminated with
`equiv_forward`/`equiv_converse`, and — because `tautology` sees the
desugared conjunction — `tautology` decides `iff` goals and consumes `iff`
hypotheses for free. `equiv_rewrite` substitutes across it (see Justification rules).
Because the shape `(X -> Y) and (Y -> X)` is canonically a biconditional, `both`
is forbidden from producing it (use `make_equivalence`) and `make_equivalence` requires it.

**Mixed boolean operators require explicit parentheses.** A same-operator
chain is fine unparenthesized (`a or b or c`, `a -> b -> c`, `not not a`),
but nesting *different* boolean operators must be spelled out — `a and b or c`
is a parse error; write `(a and b) or c` or `a and (b or c)`. This applies to
all four operators, so `not p` as an operand of `and`/`or`/`->` also needs
parens (`(not p) and q`, `a -> (not b)`). The rule removes the classic
precedence-memory footgun: a formula reads one way to everyone, or it doesn't
parse. (`=` / `!=` are comparisons, not boolean operators, so they never need
parens against a connective: `x = y and p` is `(x = y) and p`.)

**A quantifier extends as far to the right as it can.** `forall x: S; p(x) -> q()` is one `forall` whose
body is `p(x) -> q()`, not `(forall x: S; p(x)) -> q()`; the two are different formulas, and a step that
claims one where the other is derived fails with `step claims … but the axiom derives …`. A quantified
antecedent, or a quantified conjunct or disjunct, is therefore written in parentheses:

```2b4m
(forall x: S; p(x)) -> q()          // a universal antecedent
p() and (exists x: S; q(x))         // a quantified conjunct
forall x: S; p(x) -> q()            // the quantifier covers the whole implication
```

```2b4m
forall a, b: Nat; add(a, b) = add(b, a)
exists w: Nat; add(x, succ(w)) = y
(not (p() or q())) -> ((not p()) and (not q()))
```

`fun k: Nat => ...` lambdas appear only as schema arguments; they are
beta-reduced away during instantiation.

## Proofs

A proof is a sequence of steps. Each step is an `@`-sigiled label on its own
line, then — indented beneath it — the formula and its bracketed
justification:

```2b4m
@have-imp |
  p() -> q()
  [by cite pImpliesQ]
@conclusion |
  q()
  [by modus_ponens have-imp have-p]
```

The `@` marks a step **definition**; it sits at the left margin so labels form
a scannable gutter column. Citations of a label are **bare** (no `@`) — the
sigil distinguishes a definition from a use. The final step of the proof must
state the theorem's formula. Labels are the reference currency: rules cite
earlier steps and enclosing blocks by (bare) label.

### Subproof keywords

**`assume`** opens a block under a hypothesis; discharging it with
`discharge` yields the implication, with `contradiction` the negation.

```2b4m
@hyp |
  assume lessThan(a, b) {
    ...
  }
@imp |
  lessThan(a, b) -> lessThan(a, succ(b))
  [by discharge hyp]
```

**`fix`** opens a block with a fresh, arbitrary variable; discharging it
with `generalize` yields the universal. Fix variables must be globally
fresh within the proof.

```2b4m
@gen |
  fix n: Nat {
    ...
  }
@all |
  forall n: Nat; ...
  [by generalize gen]
```

**`unpack ... from`** opens a block naming the witness of a previously
established existential; `unpacked` exports any witness-free conclusion.

```2b4m
@use-witness |
  unpack u: Nat from witnessed {
    @hu |
      add(a, succ(u)) = b
      [by hypothesis use-witness]
    ...
  }
@exported |
  lessThan(a, b)
  [by unpacked use-witness]
```

**`case`** states a goal, then proves it by splitting a previously
established disjunction into one arm per disjunct — sugar for a (possibly
nested) `common_conclusion`. Each arm is an `assume`-block over one disjunct that must
conclude the goal. A left-nested `(A or B) or C` fans out automatically; you
write N arms, not a hand-nested `common_conclusion` tree.

```2b4m
@result |
  q1 = q2
  case tri-q1q2 {
    @arm-lt |
      assume lessThan(q1, q2) {
        ...
        @out |
          q1 = q2
          [by ...]
      }
    @arm-eq |
      assume q1 = q2 {
        @out |
          q1 = q2
          [by hypothesis arm-eq]
      }
    @arm-gt |
      assume lessThan(q2, q1) {
        ...
        @out |
          q1 = q2
          [by ...]
      }
  }
```

The disjunction (`tri-q1q2`) is any prior step proving `A or B or ...`; the
"kind" of split is whatever lemma produced it (`trichotomy`, `zeroOrSucc`,
…). To split an existential, `unpack` its witness first, then
`case` on a disjunction about the now-in-scope witness. `case` is elaborator
sugar: the kernel checks the synthesized `common_conclusion` exactly as if hand-written,
so it adds no trust.

Steps may cite labels across the whole enclosing block regardless of textual
order (resolution is topologically sorted; a citation cycle is an error).
Nothing inside a closed subproof leaks out except through its discharge rule.

### Justification rules (overview table)

Every step ends with a bracketed justification whose FIRST word is one of **two
keywords** — the parser enforces the split:

- **`[by <rule> <refs>]`** — a KERNEL PRIMITIVE: pure inference the kernel checks
  directly. These are the entries anchored `RULE:`; the full list is the `by` half of
  the partition below. Refs are
  step or block labels (and fact names for `cite`). Term arguments go in parens:
  `[by apply_at(succ(b)) some-step]`.
- **`[using <name> <refs>]`** — ENGINE-MEDIATED: not a single kernel inference, so the
  engine stands between the step and the kernel. Two flavours, and the difference
  matters for what `--fast` is trusting:
  - **ACCELERANTS GENERATE A PROOF** — `simplify`, `assoc_commut`, `assoc`,
    `polynomial`, `linear_combination`, `tautology`, `arithmetic`, `chain`,
    `extensionality`, `specialize`, and `instantiation` build kernel steps that are then checked.
  - **`model` and `theory` GENERATE NOTHING** — they RELOCATE a fact that is already
    proved elsewhere: `theory` cites across a file boundary, `model` remaps a source
    theory's theorem through a named model. Neither creates a theory or an implicit
    assumption, and there is no certificate to emit, which is why citing a proven fact
    IS the justification.

  `using` marks exactly the steps a future `--fast` could trust, so a `by`-only proof
  means the same under every mode.

Writing `using` on a kernel primitive, or `by` on an accelerant, is a hard parse
error (with an actionable message). This table is the at-a-glance index; the
gotcha-heavy and non-obvious entries get their own greppable leaf below it —
`### RULE: <name>` for a kernel primitive, `### TACTIC: <name>` for a `using`
word (see the Index for the full anchor list). **The anchor prefix tracks the
partition**: every `RULE:` leaf is a `by` word and every `TACTIC:` leaf is a
`using` word, so the label tells you which keyword a step must use.

**The complete partition** (every rule word is on exactly one side):

- **`by`** (kernel primitives): `cite`, `definition`, `hypothesis`, `predicate`, `modus_ponens`,
  `discharge`, `generalize`, `apply_at`, `witness`, `unpacked`,
  `both`, `and_lhs`, `and_rhs`, `make_equivalence`, `equiv_forward`,
  `equiv_converse`, `either_lhs`, `either_rhs`, `common_conclusion`, `contradiction`,
  `ex_falso`, `double_negation`, `reflexivity`, `symmetry`, `rewrite`, `equiv_rewrite`.
- **`using`** (engine proof-generation): `instantiation`, `model`, `theory`, and the
  accelerant tactics — `simplify`, `simplify_quantified`, `assoc_commut`,
  `assoc_commut_quantified`, `assoc`, `assoc_quantified`, `polynomial`,
  `polynomial_quantified`, `linear_combination`, `tautology`, `arithmetic`,
  `arithmetic_quantified`, `specialize`, `chain`, `extensionality`,
  `extensionality_quantified`, `quantifier_negation`, `disequality_symmetry`,
  `definition_consistency`.

| Rule | Meaning |
|---|---|
| `cite NAME` | cite a fact (axiom OR theorem) verbatim — kind-agnostic; the kernel picks its arm by the resolved fact's kind |
| `definition NAME` / `definition(N) NAME` | cite a definition block's clause axiom — bare for a predicate, `(N)` (zero-indexed) for a function's clause N |
| `hypothesis BLOCK` | restate an enclosing block's assumption (or unpacked witness fact) |
| `predicate FIXBLOCK` | surface the guard of a predicated `fix h: H` binder — the fact `inH(h)` its refined sort provides |
| `modus_ponens IMP ANT` | from `P -> Q` and `P`, conclude `Q` |
| `discharge BLOCK` | discharge an assume block as an implication |
| `generalize BLOCK` | discharge a fix block as a universal |
| `apply_at(t, ...) STEP` | specialize a universal at one or more terms — `apply_at(A, B)` peels two binders in one step (the intermediate chain is synthesized) |
| `witness(t) STEP` | from `P[t]`, conclude `exists x; P[x]` |
| `unpacked BLOCK` | export an unpack block's witness-free conclusion |
| `both L R` | conjunction from both conjuncts. REJECTS a biconditional-shape goal `(X -> Y) and (Y -> X)` — use `make_equivalence` |
| `and_lhs STEP` / `and_rhs STEP` | project a conjunction |
| `make_equivalence FWD BWD` | a biconditional `P iff Q` from its two directions (`P -> Q` then `Q -> P`). Requires an `iff`-shaped goal (a plain conjunction is `both`'s job) |
| `equiv_forward STEP` / `equiv_converse STEP` | recover a direction of `P iff Q` (`P -> Q` / `Q -> P`) |
| `either_lhs STEP` / `either_rhs STEP` | inject into a disjunction |
| `common_conclusion DISJ LBLOCK RBLOCK` | case analysis: both assume blocks conclude the claim |
| `contradiction BLOCK S1 S2` | the assumption led to the contradiction `S1`/`S2`, so its negation holds |
| `ex_falso S1 S2` | from a contradiction, conclude anything |
| `double_negation STEP` | from `not not P`, conclude `P` |
| `reflexivity` | `t = t` |
| `symmetry STEP` | from a proven `x = y`, conclude `y = x` |
| `rewrite EQ` | ONE ref — a CONGRUENCE: the target is the claim's own reflexive instance, so `f(a) = f(b)` follows from `a = b` in one step. The claim must be an equation |
| `rewrite EQ TARGET` | replace occurrences of the equation's left side with its right side in `TARGET` |
| `equiv_rewrite BICOND TARGET` | the propositional analogue of `rewrite`: from `P iff Q`, replace the sub-proposition `P` by `Q` at any position in `TARGET` (under connectives and quantifiers). A kernel-checked rule, no accelerant taint |
| `using instantiation NAME(args) refs...` | monomorphize a schema; refs discharge its leading antecedents |
| `simplify refs...` | tactic: join both sides of an equation by rewriting (see Automation) |
| `simplify_quantified refs...` | tactic: `simplify` under a `forall` prefix, without a hand `fix` (see Automation) |
| `assoc_commut [refs...]` | tactic: reorder an associative-commutative sum by the laws named after its operator (`<op>IsAssociative`, `<op>IsCommutative`, `<op>LeftSwap`), found from the spelling the step writes; cited refs (e.g. distributivity) pre-normalize first (see Automation) |
| `assoc_commut_quantified [refs...]` | tactic: `assoc_commut` under a `forall` prefix, without a hand `fix` (see Automation) |
| `assoc(assocLemma)` | tactic: prove `s = t` when equal by **associativity alone** of one operator — right-nests both sides and compares. The associativity lemma is required; no reordering, no commutativity (see Automation) |
| `assoc_quantified(assocLemma)` | tactic: `assoc` under a `forall` prefix, without a hand `fix` (see Automation) |
| `polynomial(theory)` | tactic: prove an `add`/`mul` polynomial identity `s = t` by expanding both sides to a canonical sorted sum of sorted monomials (see Automation) |
| `polynomial_quantified(theory)` | tactic: `polynomial` under a `forall` prefix, without a hand `fix` (see Automation) |
| `linear_combination(theory) refs...` | tactic: prove `s = t` from cited equations when `s − t` is a combination of theirs with polynomial coefficients, found by search (see Automation) |
| `tautology refs...` | tactic: propositional consequence (see Automation) |
| `arithmetic refs...` | tactic: linear arithmetic over Nat (see Automation) |
| `model(INSTANCE) source.theorem` | transfer an abstract theory's theorem to a sort that models it, remapped through the named model (see `KEYWORD: model` and `TACTIC: model`) |
| `theory(I) thm` | cite a fact (axiom or theorem) from import `I`'s file across the file boundary (see `TACTIC: import`) |

The leaves below cover each rule that has a gotcha or a non-obvious ref count;
the simple rules get a one-line leaf too, so every rule name is greppable.

### RULE: cite

`[by cite NAME]` — cite a fact (an `axiom`, a proven `theorem`, or a `hole`)
verbatim; no refs. The goal must be the cited fact's formula exactly (up to
α-equivalence). KIND-AGNOSTIC: you don't name axiom-vs-theorem — the kernel picks
its arm by the resolved fact's kind. (`axiom` and `theorem` are not
rule words — use `cite`.) `cite` names a fact in THIS file; a
qualified `[by cite I.name]` is an error, and a fact from another file is cited with
`[using theory(I) name]`.

### RULE: definition

`[by definition NAME]` / `[by definition(N) NAME]` — cite the clause axiom a definition
block emitted, or a `definition NAME(…): …`; no refs. A predicate has one clause and cites
bare; `(N)` selects a function's clause, zero-indexed. `NAME` is unqualified: a block in this file, or a local alias
of an imported symbol (`pred isZero = lib.isZero`), which carries its origin's clauses. A
qualified `definition(N) lib.f` is an error; without an alias, write
`[using theory(lib) definition(N) f]`. In any other fact slot, `definition(NAME)` names
clause 0: `[using specialize definition(isZero)(ZERO)]`. See `DEFINITION BLOCKS`.

The step claims the clause as stated, quantified over its parameters, or the clause at
arguments: the arguments are read off the claim, so `isZero(ZERO) iff ZERO = ZERO` is
`[by definition isZero]` too. A guard of the clause that the claim does not restate (a refined
parameter's qualifier, a `requires`, a `when` condition) is met from a step or a hypothesis in
scope; one that nothing states is an error naming the guard.

### RULE: hypothesis

`[by hypothesis BLOCK]` — restate an enclosing `assume` block's assumption, or the
witness fact of an enclosing `unpack` block. One ref: the block label.

```2b4m
assume lessThan(a, b) {
  @h |
    lessThan(a, b)
    [by hypothesis <this-block-label>]
}
```

### RULE: predicate

`[by predicate FIXBLOCK]` — surface the guard of a predicated `fix h: H` binder:
the fact `inH(h)` that the refined sort `H = G where inH` provides. One ref: the
`fix` block label. See `KEYWORD: sort` (predicated sorts).

### RULE: modus_ponens

`[by modus_ponens IMP ANT]` — two refs: a step proving `P -> Q` and a step proving
`P`; concludes `Q`.

```2b4m
@q |
  q()
  [by modus_ponens have-imp have-p]
```

### RULE: discharge

`[by discharge BLOCK]` — one ref: an `assume P { … }` block whose last step is
`Q`; concludes `P -> Q`.

### RULE: generalize

`[by generalize BLOCK]` — one ref: a `fix x: S { … }` block whose last step is
`P(x)`; concludes `forall x: S; P(x)`. The fix variable must be globally fresh.
(For a predicated `fix x: H`, the conclusion is the relativized
`forall x: G; inH(x) -> P(x)`.)

### RULE: apply_at

`[by apply_at(t, ...) STEP]` — one step ref (a universal) plus a **parenthesized
term list**. The **multi-arg form peels several binders in one step**:
`apply_at(A, B) STEP` on `forall x; forall y; P(x, y)` yields `P(A, B)` — the
intermediate `forall y; P(A, y)` chain is synthesized for you. Supply one term per
binder you want to peel.

```2b4m
@specialized |
  P(A, B)
  [by apply_at(A, B) universal-step]
```

### RULE: witness

`[by witness(t) STEP]` — one step ref proving `P[t]` plus the witness term `t`
in parens; concludes `exists x; P[x]`.

### RULE: unpacked

`[by unpacked BLOCK]` — one ref: an `unpack u: S from WIT { … }` block whose
last step is **witness-free** (does not mention `u`); exports that conclusion. The
eigenvariable `u` may not escape — a conclusion mentioning `u` is a kernel error.

```2b4m
@exported |
  lessThan(a, b)          // no `u` here
  [by unpacked use-witness]
```

### RULE: both

`[by both L R]` — two refs, one per conjunct; concludes `L and R`. **REJECTS a
biconditional-shaped goal** `(X -> Y) and (Y -> X)` — that shape is canonically an
`iff`, so use `make_equivalence` for it. Conversely, a plain (non-iff) conjunction is
`both`'s job, not `make_equivalence`'s.

### RULE: and_lhs

`[by and_lhs STEP]` — one ref proving `L and R`; projects the left conjunct
`L`. (`and_rhs` projects `R`.)

### RULE: and_rhs

`[by and_rhs STEP]` — one ref proving `L and R`; projects the right conjunct
`R`.

### RULE: make_equivalence

`[by make_equivalence FWD BWD]` — two refs: a step proving `P -> Q` and a step proving
`Q -> P`; concludes `P iff Q`. **Requires an `iff`-shaped goal.** `both`
rejects that shape, and `make_equivalence` rejects a plain conjunction — the two are
complementary. `iff` is surface sugar for `(P -> Q) and (Q -> P)`.

```2b4m
@bicond |
  P iff Q
  [by make_equivalence forward-imp backward-imp]
```

### RULE: equiv_forward

`[by equiv_forward STEP]` — one ref proving `P iff Q`; recovers the forward
direction `P -> Q`. (`equiv_converse` recovers `Q -> P`.)

### RULE: equiv_converse

`[by equiv_converse STEP]` — one ref proving `P iff Q`; recovers the backward
direction `Q -> P`.

### RULE: either_lhs

`[by either_lhs STEP]` — one ref proving `P`; concludes `P or Q` for the goal's
right disjunct `Q`. (`either_rhs` proves `Q` to conclude `P or Q`.)

### RULE: either_rhs

`[by either_rhs STEP]` — one ref proving `Q`; concludes `P or Q`.

### RULE: common_conclusion

`[by common_conclusion DISJ LBLOCK RBLOCK]` — **THREE refs, and it is BINARY**: a step proving
`A or B`, then two `assume` blocks — `assume A { … }` and `assume B { … }` — **each
of which must conclude the same goal**. That shared conclusion is the result.

```2b4m
@left |
  assume A {
    …
    @out |
      R
      [by …]
  }
@right |
  assume B {
    …
    @out |
      R
      [by …]
  }
@goal-from-cases |
  R
  [by common_conclusion disj left right]
```

Footgun: `common_conclusion` is **not N-ary**. A three-way split `(A or B) or C` needs either a
hand-nested `common_conclusion` (elim the outer, then elim `A or B` inside the left arm) or —
far better — the `case` sugar, which fans out a left-nested disjunction into N
arms automatically (see `case` under Subproof keywords).

### RULE: contradiction

`[by contradiction BLOCK S1 S2]` — **THREE refs**: an `assume P { … }` block and two of
its steps `S1`, `S2` that contradict each other (`S1 = X`, `S2 = not X`). Concludes
`not P`. The contradiction pair is named explicitly; both steps must live inside the
block.

```2b4m
@neg |
  not even(ONE)
  [by contradiction assumed-block contra-a contra-b]
```

### RULE: ex_falso

`[by ex_falso S1 S2]` — two refs proving `X` and `not X`; concludes **any** goal
(ex falso). Use it to close an unreachable arm.

### RULE: double_negation

`[by double_negation STEP]` — one ref proving `not not P`; concludes `P`.

### RULE: reflexivity

`[by reflexivity]` — no refs; proves `t = t` (the goal must be a syntactic equality
of a term with itself).

### RULE: symmetry

`[by symmetry STEP]` — one ref proving `x = y`; concludes `y = x`. It takes an equation; a
disequation flips with `[using disequality_symmetry STEP]` (`### TACTIC: disequality_symmetry`).

### RULE: rewrite

`[by rewrite EQ]` — ONE ref, a CONGRUENCE: the target is the claim's own reflexive
instance, so from `a = b` the claim `f(a) = f(b)` is one step. Use it whenever you would
otherwise write a `t = t` by `reflexivity` purely to have something to rewrite in.

```2b4m
@congruent |
  f(a) = f(b)
  [by rewrite eq-a-b]
```

The claim must be an EQUATION (there is nothing else for a congruence to mean); a
non-equation claim with one ref is a diagnosed error.

`[by rewrite EQ TARGET]` — two refs: an equation `a = b` and a target step; replaces
occurrences of `a` with `b` — **or** `b` with `a` — in the target. **Bidirectional:**
the kernel tries both orientations, so you do **not** need a preceding `symmetry`
step just to reorient the equation (a true `a = b` licenses substituting either
way). A claim reachable in NEITHER direction is rejected. (The tactic `simplify`
rewrites both sides to a common form when many rewrites would be needed.)

```2b4m
@rewritten |
  P(b)
  [by rewrite eq-a-b target-Pa]
```

### RULE: equiv_rewrite

`[by equiv_rewrite BICOND TARGET]` — two refs: a biconditional `P iff Q` and a target
step; the **propositional analogue of `rewrite`**. It replaces the sub-proposition
`P` by `Q` — **or `Q` by `P`** (bidirectional, like `rewrite`) — at any position in
the target, **under connectives and quantifiers**, which plain `rewrite` (a
term-equation rule) cannot reach. A kernel-checked rule with **no accelerant taint**.

```2b4m
@rewritten |
  R(Q)
  [by equiv_rewrite bicond-P-Q target-R-of-P]
```

### TACTIC: instantiation

`[using instantiation NAME(args) refs...]` — monomorphize the schema `NAME` at the
written-out `args` (formula params supplied as `fun … => …` lambdas). Trailing refs
discharge the instance's **leading antecedents** (its `->` premises), left to right.
The proof body is re-checked at this instance (see "Schemas", above). Reusing an
expensive instance? Realize it into a named theorem and cite that instead.

```2b4m
@applied |
  (not q()) -> (not p())
  [using instantiation contrapositive(p(), q()) have-p-imp-q]
```

### TACTIC: specialize

`[using specialize HEAD(args) hyps...]` — apply a `forall`-quantified fact `HEAD` in
ONE step: it ∀-elims `HEAD` at each written-out `args` (peeling the universal
prefix), then modus_ponens each trailing hyp ref against a leading `->` antecedent,
left to right. The result must be the goal. **`HEAD` may be a declared THEOREM/AXIOM
name OR a LOCAL STEP LABEL** — a `forall`-shaped fact held in a proof step (an
`assume`d, unpacked, or derived universal). So a local universal gets the same
one-liner as a named lemma (no need to hand-roll `apply_at` + `modus_ponens`).

This is pure sugar over `apply_at` + `modus_ponens` — it EMITS those kernel
steps as a certificate the kernel re-checks, so it is fully verified and carries no
`--fast` taint. It exists to collapse the ubiquitous three-step "apply a lemma"
ritual (`@rule | ∀…; P->Q [by cite L]` / `@at-a | P(a)->Q(a) [by apply_at(a)
rule]` / `@got | Q(a) [by modus_ponens at-a hyp]`) into a single step with no
throwaway `-rule`/`-at-args` labels.

```2b4m
// forall a, d; d>0 -> exists q,r; a = dq+r ∧ 0≤r<d, applied at (a, d):
@decomposed |
  exists q: Int; exists r: Int; a = add(mul(d, q), r) and isNonneg(r) and lessThan(r, d)
  [using specialize divisionAlgorithmExists(a, d) d-is-positive]
```

Multi-arg peels several binders; multiple hyps discharge several antecedents, each matched
by content. With NO hyps it is a bare specialization (just the ∀-elim chain). For a
parameterized SCHEMA (a `prop`-parameter), use `instantiation` instead — `specialize`
is for ordinary quantified theorems.

**The claim may KEEP antecedents.** Given `law: forall x; p(x) -> q(x) -> r(x)` and only a
`q(C)` step, `[using specialize law(C) q-step]` proves `p(C) -> r(C)`: the antecedents the
claim states stay, in the instance's order, and the rest are discharged by the hyps (or, for a
refined binder's guard, from the context). A kept antecedent must be one of the instance's,
in that order.

**`HEAD` and the hyps may be QUALIFIED** (`lib.thm`): a fact from another file is cited
through the accelerant's slot, as with every accelerated word.

### TACTIC: chain

`[using chain eq1 eq2 ...]` — prove an equality goal `A = Z` from the cited
equations, used in ANY direction and closed under congruence. Each `eqN` is a
proven step / axiom / theorem of the form `X = Y`; `chain` searches (BFS) for
a rewrite path connecting `A` to `Z`, using each equation forward OR backward, and
because rewriting substitutes congruent SUBTERMS it gets congruence
(`a = b ⟹ f(…a…) = f(…b…)`) for free.

Where `simplify` orients each equation left-to-right and reduces both sides to a
normal form (and FAILS when the equations must point in conflicting directions),
`chain` is orientation-free — it is the tool for a hand-run transitivity
chain (`A = B`, `C = B`, `D = C` ⊢ `A = D`). It emits a `reflexivity` +
`symmetry`/`rewrite` certificate the kernel re-checks (no `--fast` taint).

```2b4m
// A = B, C = B (backwards), D = C ⊢ A = D, plus a congruence in one:
@a-equals-d |
  mul(pu(s, k), at(s, k)) = mul(pu(t2, lprev), at(s, k))
  [using chain s-succ-product-splits equal-products t2-product-is-l-product tm-equals-sk]
```

Use `simplify` for oriented normal-form equalities (ring identities), `chain`
for stitching a bag of equations (some used backward) into `A = Z`.

**Args and hyps INTERLEAVE by formula structure.** `specialize` walks the cited
formula: at each `forall` it consumes the next argument, at each leading `->` it
consumes the next hypothesis, in the order the formula dictates. So the common
guarded-induction shape `forall k; guard(k) -> forall s, t; …` is applied in one
step — the args `(k, s, t)` and the hyps thread through the interleaved binders and
antecedents automatically:

```2b4m
// forall k; isNonneg(k) -> forall s,t,l; isNonneg(l) -> … -> k = l
@k-equals-l |
  k = l
  [using specialize factorizationLengthUnique(k, s, t, l) k-nonneg l-nonneg s-primes t-primes eq]
```

### TACTIC: model

`[using model(INSTANCE) source.theorem]` — transfer an abstract theory's proven theorem
to a sort that models it. It takes the source theorem, rewrites it through the named
model's mapping (relativizing by the guard if the model is guarded), and checks the
result equals the goal. See `KEYWORD: model` for the mapping block.

```2b4m
@conclusion |
  forall a, x, y: Rat; add(a, x) = add(a, y) -> x = y
  [using model(RingIsAnAdditiveGroup) group.cancelLeft]
```

It is an **accelerant**: in default (strict) mode it is legitimate because the
model's axiom obligations were checked and the source theorem was already proven, so
nothing untrusted enters. Under `--fast` the statement α-match still runs — a claim that
is not the transfer of the cited theorem fails in both modes — but the per-axiom
OBLIGATION COVERAGE check does not. So a model that leaves some source axioms unmapped is
**rejected** in strict mode when a cited transferred theorem depends on a missing
obligation (named in the error), while `--fast` passes it provisionally.

**Where a transferred `arithmetic` or `polynomial` step takes its laws.** Re-proving the
source theorem runs its accelerant steps again, and each cites the laws of the theory it
names: `[using arithmetic(integer)]` cites ℤ's `addIsAssociative`, `addSuccRight` and so on.
Under a GUARDED model those laws come back guarded (`isInteger(a) -> …`), which an
unguarded certificate cannot use. Write after the cited theorem which system's steps take
their laws from where:

```2b4m
@the-integer-identity |
  forall a, b: IntRats; … -> (exists x: IntRats; exists y: IntRats; add(mul(a, x), mul(b, y)) = ONE)
  [using model(rational.IntRatsAreInt) integer.coprimeBezout
    arithmetic(integer <- rational) polynomial(integer <- rational)]
```

`arithmetic(integer <- rational)` sends every `arithmetic` step of `coprimeBezout`, and of
every lemma re-proved for it, whose goal is about ℤ's sort to `rational`'s laws. A step about
another system (ℕ exponents, sequence indices) is not touched, at any depth. The entries
come after the theorem and any premises, one per accelerant and source system:

- `A` is an import naming a theory; `B` is an import or a model in scope (`I.M` for a
  model of another file). A theory on the right supplies its own laws; a model supplies
  `A`'s laws read through it.
- It is an error when the model does not send `A`'s sort to `B`'s, when an entry
  repeats an accelerant and a system, and when no step of the transfer is about `A`'s sort
  (that last is a strict-mode check: `--fast` admits the transfer without walking it).
- A substituted step names its premises by step label, not by fact.
- Only `arithmetic`, `polynomial` and `assoc_commut` take an entry. `<-` is legal in a
  justification only here, and `[using arithmetic(integer)]` in an ordinary proof is unchanged.

The substitutions are part of the transfer's identity: the same theorem transferred with
and without them are two different facts, each proved once.

### TACTIC: import

`[using theory(I) thm]` — cite a theorem `thm` from theory `I`'s file across the file
boundary. `I` names a `theory` declaration in scope; `thm` is a theorem (or axiom) that file
proves; the goal must equal its formula (up to α-equivalence).

```2b4m
theory lib <<< "std/lib.b4m"
// ...
@conclusion |
  forall n: Nat; succ(n) = succ(n)
  [using theory(lib) congThm]
```

This cites an imported fact WHOLE — the goal is its statement — as an accelerated step
`--fast` can trust as a unit, mirroring `model`. An accelerant reaches an imported fact
the same way through a qualified name in its head or ref slot (`[using specialize
lib.thm(args) h]`, `[using tautology lib.thm h]`). A qualified `[by cite lib.thm]` is an
error; the kernel `by cite` names a SAME-file fact.

## The kernel

The trusted core is deliberately tiny, and everything else is built to
keep it that way.

- **Only concrete first-order logic ever reaches it.** The kernel checks a
  lowered proof: a flat list of steps and blocks, each step carrying its
  formula and justification. It re-derives every rule application itself —
  claim mismatches, inaccessible references, unclosed blocks, and
  eigenvariable violations are all kernel errors.
- **The elaborator is untrusted.** Parsing, name resolution, sort
  checking, schema monomorphization, and every tactic live outside the
  trust boundary. They can only *prepare* steps; the kernel accepts
  nothing on their word (with the single, disclosed exception of accelerated
  steps — see below).
- **Terms are locally nameless.** Bound variables are de Bruijn indices,
  free variables are named and sorted. Substitution can never capture,
  alpha-equivalence is structural equality, and eigenvariable conditions
  are simple occurrence checks.
- **Schemas are checked per instance.** A schema body is stored as a form;
  instantiation substitutes the written-out arguments (capture-proof by
  construction) and produces a concrete formula the kernel can check. A
  theorem schema's stored proof is re-elaborated and re-checked at every
  instantiation.
- **Guards become obligations.** Applying a `requires`-guarded function
  raises a proof obligation, wrapped in whatever logical context surrounds
  the application (binders, antecedents, left conjuncts) and matched
  against facts available where it is owed.

## Automation

The tactic rules discharge goals in one step. Those with an accelerated path follow the same
trust policy, **certificate first, accelerated fallback**:

1. The tactic first tries to emit a *certificate*: ordinary kernel steps
   (rewrites, case splits, witness introductions) synthesized into the
   proof and checked like hand-written ones. A certificated use **emits kernel steps**
   — exactly as trustworthy as a manual proof.
2. Only when the goal is decidable but outside the certificate fragment
   does the tactic reach for its *accelerated* path: the decision procedure's verdict.
   By default this is a **hard error** — the goal must certify. Only under
   `--fast` is the accelerated verdict accepted (without a derivation), and the run's
   summary reads `— fast-checked`.

A failed tactic is never admitted: wrong goals produce located errors
with copy-pasteable detail (unjoinable normal forms, propositional
countermodels, concrete arithmetic counterexamples).

### WHAT A TACTIC IS GIVEN vs WHAT IT FINDS

Two kinds of fact reach a tactic, and the distinction is a rule, not an accident:

- **LOGICAL INPUTS are always named.** Whatever the inference *consumes* is written out,
  as a plain list after the rule's own arguments:
  `[using <tactic> <tactic_args>(…) input1 input2 …]`. These are the hypotheses
  `specialize` modus-ponenses against the cited lemma's `->` chain, `chain`'s equations,
  `simplify`'s rewrite rules, `tautology`'s premises, `arithmetic`'s linear facts. A
  tactic never goes looking for them.

  **Each named input is a LOCAL STEP LABEL or a GLOBAL FACT NAME, interchangeably** — the
  same slot takes either, for every accelerated word. A local step becomes an antecedent of
  the generated schema, discharged at the call site; a global axiom or theorem is already
  proved, so it is cited INSIDE the certificate instead. Nothing you write changes between
  the two cases. (This is unlike `[by apply_at]`, a kernel rule, which needs the fact
  introduced as its own `[by cite]` step first.)

- **GUARD OBLIGATIONS are found, not named.** Writing a term can *owe* a proposition: a
  `requires` guard (`div(a, b)` owes `b != ZERO`), or a refined-sort qualifier at an
  argument (applying `forall f: Perm` at a plain `Fn` owes `invertible(f)`, since
  `sort Perm = Fn where invertible`). These are **well-formedness side conditions on a
  term the author already wrote** — the proposition is fully determined by the term plus
  the declaration, so the only open question is whether it is known here. The checker
  searches what the proof has established in scope (`fix`-block guards, enclosing
  `assume` hypotheses, proved steps) and discharges it; an undischargeable one is a
  located `unproved obligation` error.

So the list after a tactic is exactly its logical inputs, and the ordering of that list
is always knowable from the mathematics rather than from the tactic's internals:
`specialize`'s order is the cited lemma's antecedent order, `chain`'s is the order its
equations must meet in, and for `tautology` / `simplify` / `arithmetic` the list is a
SET where order carries no information at all.

Why the line matters: a guard obligation does not appear in the cited lemma's `->` chain
(it comes from a *binder's sort*), so it has no position in that list — a label there
could not be told from the next hypothesis without knowing the tactic's own conventions.
And requiring it to be named would mean spelling out, by hand, hypothesis restatements
the checker can and must find anyway.

**Consequence for `--fast`.** The search's result is recorded as a side effect of
performing it. An admitted (`--fast`) step builds no certificate and never computes its
obligations, so it contributes none of those records — which is why the use-all-facts
lint ("a proof must use every fact it introduces") runs only on a proof where every step
was actually proved. Under `--fast` it could report only false positives, and the
standing invariant is that **`--fast` never reports an error strict does not**. Strict
always runs the lint, and strict is the gate. If the two modes ever disagree on an
`unused fact` error, `--fast` is the broken side — the step is load-bearing; do not
delete it (see `agents/debug-guide.md`).

### TACTIC: simplify

Equational rewriting (always emits kernel steps).

`[using simplify f1 f2 ...]` proves an equation by rewriting both sides to a
common normal form using the cited facts (universally quantified equations
or equation steps) as left-to-right rules. The certificate *is* the
rewrite chain; there is no accelerated path. Cycling rule sets hit a hard rewrite cap
instead of hanging.

```2b4m
@succ-case |
  add(succ(k), ZERO) = succ(k)
  [using simplify addSuccLeft inductive-hypothesis]
```

`simplify` proves a bare equation; on a `forall x…; s = t` goal use
`simplify_quantified`, which peels the universal prefix (no hand `fix`),
runs the same core on the body, and closes with `generalize`. Each tactic
suggests the other if you pick the wrong one for the goal shape.

### TACTIC: assoc_commut

Associative-commutative reordering.

`[using assoc_commut]` proves `s = t` when both are sums over an associative-
commutative operator with the same multiset of summands, differing only by
associativity and commutativity — including sums whose summands are **arbitrary
opaque terms** (`sumTo(k)`, `mul(k, k)`), which `simplify` cannot reorder (a
commutativity rewrite rule loops) and `arithmetic` treats as opaque and
declines. It re-associates each side to a canonical form and emits the swap
chain as kernel steps; different multisets are a located `assoc_commut: sides
have different summands` error.

```2b4m
@swapped |
  add(add(a, b), add(c, d)) = add(add(a, c), add(b, d))
  [using assoc_commut]
```

**Where the laws come from.** `assoc_commut` names no laws. The operator is the head of the
goal's left side (after any cited distribution, below), any binary operation, and the step cites
`<op>IsAssociative`, `<op>IsCommutative` and `<op>LeftSwap`, named after it:

- in the proving file, when it declares all three under the name the step spells the operator by;
- otherwise down that spelling's alias chain, at the first file that declares all three under the
  name it has there. `oper addReal = real.add` with no `addReal…` laws cites
  `real.addIsAssociative`, `real.addIsCommutative` and `real.addLeftSwap`.
- when cited distribution makes the goal a sum of another operation, which the step does not
  spell, where that operation is declared.

A custom operator states its laws under these names:

```2b4m
axiom joinIsAssociative: forall a, b, c: T; join(join(a, b), c) = join(a, join(b, c))
axiom joinIsCommutative: forall a, b: T; join(a, b) = join(b, a)
axiom joinLeftSwap: forall x, y, r: T; join(x, join(y, r)) = join(y, join(x, r))

@reorder |
  join(join(a, b), join(c, d)) = join(join(a, c), join(b, d))
  [using assoc_commut]
```

An argument (`assoc_commut(…)`) is a located error. Under a model transfer the laws are found
from the source step's spelling and read through the model, like every law the source cites; a
guarded model hands them back guarded, which `assoc_commut(A <- B)` on the citation redirects
(see `TACTIC: model`).

**Under a `forall` prefix**, use `assoc_commut_quantified` (peels the binders,
no hand `fix`), the AC analog of `simplify_quantified`.

**Distributivity**: cite rewrite lemmas (e.g. `mulDistributesOverAddRight`) as trailing
refs and `assoc_commut` applies them L→R to each side as pre-normalization
*before* the reorder — so `mul(add(a, b), c) = add(mul(b, c), mul(a, c))`
certifies in one step (distribute, then AC-sort the resulting sum of products):

```2b4m
@conclusion |
  forall a, b, c: Nat; mul(add(a, b), c) = add(mul(b, c), mul(a, c))
  [using assoc_commut_quantified mulDistributesOverAddRight]
```

**The `--fast` accelerated path**: a theory that declares an operator
but doesn't *prove* its AC laws can't certify — the default declines ("the generated proof of this
step cites 'addIsAssociative', which is not in scope here"). Under `--fast`, `assoc_commut` **decides** the
reordering by comparing sorted multisets structurally, WITHOUT resolving any
lemma — **trusting** that the operator is associative-commutative. That
presumption about a symbol whose laws are never checked is why the result is
**accelerated**, and the run reads `— fast-checked`.

### TACTIC: assoc

Associativity-only reordering.

`[using assoc(assocLemma)]` proves `s = t` when both are equal by **associativity
alone** of a single operator — the non-commutative sibling of `assoc_commut`.
It right-nests each side (associativity is confluent and terminating, so
right-nesting is a canonical form) and compares; no reordering, no
commutativity. This is what you reach for in **non-commutative** algebra (group
theory: rearranging `(ab)c` ↔ `a(bc)`), where `assoc_commut` does not apply.

```2b4m
// a custom group operator `op` with its associativity axiom `opIsAssociative`
@rearrange |
  op(op(op(a, b), c), d) = op(a, op(b, op(c, d)))
  [using assoc(opIsAssociative)]
```

**The associativity lemma is REQUIRED** — there is no bare form and no
assumption the operator is `add`/`mul`. `assoc` takes exactly one argument, the
lemma of shape `f(f(a,b),c) = f(a,f(b,c))`, and recovers the operator `f` from
it. This keeps `assoc` fully parameterized by its cited axiom (zero dependence
on ambient scope or well-known names). Bare `[using assoc]` is a located error;
sides that differ by more than associativity report `assoc: sides differ by more
than associativity`. **Under a `forall` prefix**, use `assoc_quantified`.

It regroups and never inserts or cancels a pair. Sides that agree only once a pair such as
`op(h, inverse(h))` is added or removed are not equal by associativity, so write the
cancellation out: flatten, regroup, cancel the pair, absorb the identity.

**The `--fast` accelerated path**: under `--fast`, `assoc` skips *emitting* the rewrite
certificate — it structurally right-nests both sides and compares, presuming the
operator is associative without kernel-checking the rearrangement. By default it certifies (the rewrite chain is checked).

### TACTIC: polynomial

Nonlinear identities.

`[using polynomial(theory)]` proves an `add`/`mul` polynomial identity `s = t`
when both sides expand to the same polynomial — the nonlinear analogue of
`assoc_commut`. It canonicalizes each side to a **sorted sum of sorted
monomials**: distribute `mul` over `add`, sort each monomial's factors, sort the
sum, and fold identity/zero factors. Where `assoc_commut` reorders a sum with a
*fixed* multiset of summands, `polynomial` first *expands* products — so
`(a+b)² = a²+2ab+b²` certifies in one step, which neither `assoc_commut` (it
doesn't distribute the square) nor `arithmetic` (nonlinear, `mul` of two
variables is opaque) can do. It emits a ring-rewrite certificate the kernel
re-checks; different expansions are a located `polynomial: sides expand
differently: '<nf(s)>' vs '<nf(t)>'` error.

```2b4m
@square |
  forall a, b: Nat;
    mul(add(a, b), add(a, b)) = add(mul(a, a), add(mul(a, b), add(mul(a, b), mul(b, b))))
  [using polynomial_quantified(peano)]
```

Like `arithmetic`, it is **theory-parameterized**: `polynomial(peano)` resolves
the ring vocabulary (`add`/`mul`) and lemmas against the named upstream module,
independent of local aliases; bare `polynomial` resolves against local scope.
**Under a `forall` prefix**, use `polynomial_quantified` (peels the binders).

In a **ring theory** (`neg`/`sub` and their lemmas in scope, e.g. `integer`),
`polynomial` also:
- **expands `sub`/`neg`** — `sub(a,b)` unfolds to `add(a, neg(b))` by `sub`'s own definition
  clause (as `arithmetic` unfolds it too, so a `sub` needs its definition block, here or at the
  end of its alias, and no separate lemma) and `neg`
  pushes to the leaves (`neg(a·b) = neg(a)·b`, `neg(neg x) = x`), so
  `a·(b−c) = a·b − a·c` certifies in one step;
- **cancels additive inverses** — `t + neg(t) → 0`, so `a·r + neg(a·r) = 0`;
- **folds numeral coefficients by expansion** — a `succ`-tower coefficient
  expands into repeated addition (`mul(TWO, q)` and `add(q, q)` meet at the same
  sum), so `2q + 2q = 4q`, `(2q)² = 4q²`, and `(2q+1)² = 4q² + 4q + 1` certify
  directly. (In a pure-ℕ theory like `peano`, `neg`/`sub` are absent and those
  folds are simply skipped — `polynomial(peano)` is unchanged.)

**A power at a natural exponent unfolds by its laws.** Where the theory states
`powerZero`/`powerSucc` (or, spelling the operation `powerAtNatural`, the
`powerAtNaturalZero`/`powerAtNaturalSucc` pair), `power(t, n)` unfolds by
`power(a, ZERO) = ONE` and `power(a, succ(n)) = mul(power(a, n), a)`. A numeral
exponent therefore expands into repeated multiplication, so `power(x, 2) = x·x` and
`(x+1)² = x² + 2x + 1` certify. A successor over a symbolic exponent unfolds once,
`power(x, succ(k)) = x·power(x, k)`, and the symbolic power below it stays a factor.
A theory stating neither pair leaves every power an opaque factor.


Scope: identities only (`=`); cancellation (`x·a = x·b ⊢ a = b`) is not an
identity — that stays with `mulCancel`/`arithmetic`. `neg(x)` on a bare variable
stays an opaque atom (the coefficient model is unsigned), so `x + neg(x)` cancels
but `polynomial` does not reason about the *sign* of an isolated `neg` variable.

**The `--fast` accelerated path**: on a theory too thin to certify (`add`/`mul` declared
but the ring lemmas absent), the default declines ("the generated proof of this step cites
'mulDistributesOverAddLeft', which is not in scope here"). Under `--fast`, `polynomial` **decides** the identity by comparing
pure syntactic semiring normal forms — no lemmas consulted — **trusting** that
`add`/`mul` form a commutative semiring. That presumption about symbols whose
laws are never checked is why the result is **accelerated** (`polynomial` is listed in the NOT
FULLY VERIFIED banner). A false identity is still rejected (the accelerated tactic *decides*); the
acceleration is for the unproven ring-structure assumption, not for the comparison.

### TACTIC: linear_combination

`[using linear_combination(theory) eq1 eq2 …]` proves an equation `s = t` from cited
equations `aᵢ = bᵢ` when `s − t` is a combination `Σ cᵢ·(aᵢ − bᵢ)` whose coefficients `cᵢ`
are polynomials, in a commutative ring. It is how a conclusion follows from polynomial
HYPOTHESES, where `polynomial` proves only identities.

```2b4m
@x-times-y |
  mul(x, y) = ONE
  [by hypothesis product]
@x-is-a-square |
  x = mul(y, y)
  [by hypothesis square]
@conclusion |
  mul(y, mul(y, y)) = ONE
  [using linear_combination(ring) x-times-y x-is-a-square]
```

You do not write the coefficients: the tactic searches for them. It reads every
subterm that is not `add`, `mul`, `neg`, `sub`, `ZERO`, `ONE` or a power at a numeral
exponent as an atom, and decides ideal membership over ℚ on the atoms with a Gröbner
basis. The search is never trusted. The certificate is

1. `s = t + Σ cᵢ·(aᵢ − bᵢ)`, a `polynomial` identity;
2. one kernel `rewrite` per cited equation, at its own slot, giving `s = t + Σ cᵢ·(bᵢ − bᵢ)`;
3. `t + Σ cᵢ·(bᵢ − bᵢ) = t`, a `polynomial` identity;
4. `s = t`, a kernel `rewrite`.

So the theory must give `polynomial` its laws (the selector works as `polynomial`'s does),
and it must declare `neg` and `ONE`, which the certificate writes. A cited equation is a
local step or a global fact. One the combination does not need takes no part in the
certificate.

The tactic refuses, in both modes and with the same diagnostic:
- a goal that is not a combination of the cited equations (`mul(x, x) = mul(y, y)` does
  not give `x = y`);
- a combination that needs a fractional coefficient (`x + x = y + y` gives `x = y` only
  by halving, which a ring cannot do; the diagnostic names the multiple of the goal that
  IS a combination);
- a cited premise that is not an equation, or is one in another sort than the goal's.

Inequalities are out of scope: a combination proves an equation.

### TACTIC: extensionality

Extensionality-reduction.

`[using extensionality(<extLemma>) <unfold lemmas…>]` proves an equation `LHS = RHS`
between extensional objects by the *element-chase*: reduce `LHS = RHS`, through the
cited extensionality lemma, to its pointwise obligation; fix an element; unfold the
operators with the cited characterization lemmas; and close the residue. It is the
mapping/set analogue of `polynomial` — a **structure tactic**: the SAME tactic proves
set equations and function equations (and any extensional theory), selected by the
lemmas you cite. Under a `forall` prefix, use `extensionality_quantified`.
(Prior art: Lean's `ext`.)

```2b4m
@intersection-commutes |
  forall a, b: Set; intersection(a, b) = intersection(b, a)
  [using extensionality_quantified(extensionality) intersectionMember]

@compose-associates |
  forall h, g, f: Fn; compose(compose(h, g), f) = compose(h, compose(g, f))
  [using extensionality_quantified(functionExtensionality) composeApply]
```

The parenthesized argument is the theory's extensionality lemma (`set.extensionality`,
`function.functionExtensionality`, or a local alias of either); the element sort is read
off that lemma's pointwise binder, so nothing is looked up by name. The remaining
refs are the unfold lemmas for the operators the equation mentions (`unionMember`,
`differenceMember`, `composeApply`, `identityApply`, …) — cite exactly the ones the
sides use. The tactic reads the residue's shape to pick its closer: a **set** equation
unfolds `member(x, ·)` and closes the propositional residue with `tautology`; a
**function** equation unfolds `apply(·, x)` and closes the equational residue with the
rewrite join. One line replaces the ~85-line hand element-chase; every emitted step is
a kernel tactic. A false identity is rejected — the pointwise residue reports a
countermodel or the rewrite join fails to meet.

### TACTIC: tautology

Propositional consequence.

`[using tautology refs...]` proves any goal that follows propositionally from
the cited premises, treating non-propositional subformulas as opaque
atoms. Valid goals replay as certificates (case splits via an inline
excluded middle); non-consequences report a countermodel
(`countermodel: p := true, q := false`). Atom limit: 16.

**"Opaque atom" is the whole story, and it is the one thing that surprises people.**
`tautology` knows the connectives and NOTHING about what sits under them. Two atoms
that a reader sees as related are, to it, unrelated — so it will refuse goals that
look obviously true:

- **An equation and a disequation are two atoms, not a contradiction.** From
  `power(g, m) = g` and `g != E`, it will NOT conclude `power(g, m) != E`. It reports
  `countermodel: power(g, m) = g := true, g = E := false, power(g, m) = E := true` —
  consistent, because nothing tells it that the first two atoms constrain the third.
  Derive the equality chain explicitly instead: assume the negation, `chain` to
  `g = E`, `discharge`, and THEN hand the implication plus `g != E` to `tautology`.
- **A quantified statement is one atom.** `forall x: T; p(x)` does not yield `p(a)`.
  Reasoning INSIDE a quantifier wants `fix` + `specialize` (or `apply_at`), and only
  the resulting quantifier-free facts are `tautology`'s business. For the one move the
  atom view blocks most often — pushing a negation across a quantifier — use
  `quantifier_negation`, which reads the binder `tautology` cannot see.
- **`f(a) = b` says nothing about `f`.** Congruence, injectivity and function
  application are all invisible to it; those are `rewrite`, `symmetry`, and the
  relevant lemma.

The countermodel is the tell: if it names atoms you *believe* are linked, the link is
the step you still owe. What `tautology` IS for: collapsing a modus-ponens ladder,
combining `and`/`or`/`->`/`iff` hypotheses, and closing a goal from a derived
implication plus its refuting fact — the apply-a-lemma idiom, once the
non-propositional work is already done as its own steps.

### TACTIC: quantifier_negation

Move a negation across a quantifier (De Morgan for binders).

`[using quantifier_negation premise]` takes exactly ONE cited premise, and **the premise's
shape picks the direction.** One word, four moves:

| cited premise | goal it licenses |
|---|---|
| `not (forall x: S; B)` | `exists x: S; not B` |
| `not (exists x: S; B)` | `forall x: S; not B` |
| `exists x: S; not B` | `not (forall x: S; B)` |
| `forall x: S; not B` | `not (exists x: S; B)` |

So a consumer writes the conclusion it wants and cites the hypothesis it has; there is no
direction argument to get wrong.

```2b4m
@the-bound-fails |
  not (forall m: Real; lessOrEqual(n, m) -> lessOrEqual(apply(f, m), bound))
  [by hypothesis given-the-bound-fails]
@a-counterexample |
  exists m: Real; not (lessOrEqual(n, m) -> lessOrEqual(apply(f, m), bound))
  [using quantifier_negation the-bound-fails]
```

**The tactic is blind to the body, which is the point.** It moves the negation across the
BINDER and negates whatever body it finds — an atom, an implication, a nested quantifier,
anything. The bounded-quantifier shape above is what nearly every real use looks like (`n`
is not a peak, `f` is not bounded, `f` is not continuous at `x`), and the consumer takes the
resulting implication apart itself.

**Rows 3 and 4 need the body headed by `not`.** `exists x: S; p(x)` licenses nothing —
there is no negation to move — and is refused.

**What it checks, and when.** The DECISION reads the premise, computes the single conclusion
that shape licenses, and compares it with the goal. Both halves must match: an unrecognised
premise is refused (`the cited premise '…' is not a negated quantifier …`), and a recognised
premise whose dual is not the stated goal is refused with both printed (`the premise '…'
gives '…', but the step claims '…'`). That decision is the WHOLE check — it is total, never
admitting a move it could not certify — so `--fast` and strict refuse identically. The
certificate it then emits is mechanical: three of the moves are constructive, and
`not (forall …)` takes the classical double-negation detour, since there is no witness to
produce.

**Why it is a word at all:** `tautology` cannot make these moves. A quantified formula is
one opaque atom to it, so a negated quantifier and its dual are two unrelated atoms (see
`### TACTIC: tautology`). Hand-rolling one move costs about fifty lines.

### TACTIC: disequality_symmetry

Flip a disequation: from `x != y`, conclude `y != x`.

`[using disequality_symmetry premise]` takes exactly ONE cited premise, a local step or a
global fact, and the goal must be that premise flipped. It works at any sort, since it reads
only the two sides.

```2b4m
@zero-is-no-successor |
  ZERO != succ(n)
  [using disequality_symmetry successor-is-not-zero]
```

**What it checks, and when.** The decision is structural and total: the premise must be a
disequation (`the cited premise '…' is not a disequation`), and the goal exactly its flip
(`the premise '…' gives '…', but the step claims '…'`). Both modes refuse identically. The
certificate is the hand proof: assume `y = x`, derive `x = y` by `symmetry`, and
`contradiction` against the premise.

**Why it is a word and not a case of `symmetry`.** The kernel's rules track the axioms, and
symmetry of equality is one. Symmetry of disequality is derived from it, so it is an
accelerant whose certificate the kernel checks. `tautology` cannot do the flip either: it reads
`x = y` and `y = x` as unrelated atoms.

### TACTIC: arithmetic

Linear arithmetic over Nat.

`[using arithmetic refs...]` decides goals over `ZERO`, `ONE`, `succ`, `add`,
`mul`-by-literal, `=`, `!=`, and `lessThan`, with full propositional
structure and quantifiers over Nat; anything else becomes an opaque
propositional atom in an SMT-style combination. The vocabulary is
recognized by those well-known names in the current scope, and
certificates additionally use the standard peano lemmas
(`addZeroRight`, `addIsCommutative`, `addLeftSwap`, `aGapShowsLessThan`,
`lessThanHasAGap`, ...) when they resolve — import them from `std/peano.b4m`
to keep uses emitting kernel steps. Certificates cover ground and universally quantified
linear goals, order goals, constant-witness existentials, hypothesis
chains, and mixed skeletons; goals whose replay would itself require
induction fall back to the accelerated path. False statements report concrete
values: `arithmetic: false at a := 0, b := 0`; a relation that is only
undecidable because it hides a nonlinear term (e.g. `mul(a, b) = mul(b, a)`)
reports `'mul(a, b)' is outside linear arithmetic` rather than a countermodel. Such a step
needs a certificate (the facts that fix the term's value, cited) or a `fallback(thm)`, in both
modes: `--fast` does not accept a goal its decision could not settle.

```2b4m
@conc-in |
  lessThan(a, succ(b))
  [using arithmetic have]
```

**Over an ordered field** such as ℝ (a carrier whose theory declares `recip`), the decision
reads variables over ℚ, not ℤ: `a < b -> b < add(a, ONE) -> false` is refuted at
`a := -1/2, b := 0`. The order certifier combines strict hypotheses (the goal's
antecedents and cited local premises) by transitivity, sums of bounds, and translation by a
common addend. Every such step holds in any ordered field, so `[using arithmetic(real) h]`
proves `add(a, c) < add(b, c)` from `h: a < b`, given `lessThanTransitive`,
`additionPreservesOrder` and `addIsCommutative` in the selected theory. A ground order between
numerals (`lessThan(ONE, TWO)`) is built from `zeroLessThanOne` with `addZeroRight`. Any other
linear consequence is certified as a Farkas combination: the hypotheses, each a whole number of
times, plus copies of `ZERO < ONE`, sum to `X < Y`; the cited and assumed equations prove
`Y = X` as `linear_combination` does; and `X < X` contradicts `lessThanIrreflexive`. So
`add(a, a) < add(b, b)` gives `a < b`, and a `not lessThan(b, a)` hypothesis is split by
`lessThanTrichotomy`. Products are read in polynomial normal form, each monomial one opaque
value: `mul(a, b)` and `mul(b, a)` are the same, and `mul(add(a, ONE), b) < add(b, ONE)` follows
from `mul(a, b) < ONE`. When the cited facts leave a product free, `arithmetic` adds facts about
products that hold of every value: `0 < (y − x)·(v − u)` from hypotheses `x < y` and `u < v`
(`positiveProduct`), and `0 ≤ t·t` for an atom or a sum or difference of two
(`squareNonneg`). A product so added is multiplied again, up to degree four, and an equation is
multiplied by an atom. So `0 < a -> a < b -> a·a < b·b`, `2·a·b ≤ a·a + b·b`,
`0 < x -> 0 < x·x·x + x` and `x·x = x -> 0 < x -> x = ONE` are proved with no citation. A fact
beyond these (a degree past four, a square of a longer sum, a product with a `not (a < b)`
literal) is cited.
A `div` stays outside the fragment over ℝ.

**A defined constant is read through its clause.** A `const` with a definition block
(`const TWO: Real = add(ONE, ONE)`) is otherwise an opaque symbol; `arithmetic` adds its
clause as a premise and cites it, so `lessThan(ZERO, TWO)` decides and certifies. The constant must
be declared in the proving file or in the theory the step selects.

> [!WARNING]
> This may be expanded in the future to support signed integers (exact, as
> everything in 2b4m).

The full trust statement for each accelerated tactic — module, verdict semantics,
certificate coverage — lives in `design/acceleration.md`.

## Query commands (read-only inspection)

`2b4m query <op>` inspects `.b4m` files (and `.md` literate documents — the
`2b4m` blocks are extracted the same way `check` does) without checking them,
for navigating a proof corpus. grep is the right tool for most searches (label
audits, "who uses `[using arithmetic]`", counting); these cover the cases grep
can't do cleanly.

| Command | What it does |
|---|---|
| `2b4m query outline <file> [theorem]` | the proof *skeleton*: one line per step (bare label), with a header on each block opener (`fix`/`assume`/`unpack`/`case`). No theorem arg = every proof in the file. |
| `2b4m query claims <file> [theorem]` | the same skeleton as `outline`, but each step shows its **claim formula** instead of its label — the propositions the proof establishes, label-free (block openers keep their `fix`/`assume`/`case` headers). Reads as the mathematical content; `outline` reads as the table of contents. Works on proof-carrying schemas too. |
| `2b4m query fact <file> <name> [--sig]` | the full verbatim source of one fact (a theorem, lemma, exercise, axiom or hole) — statement + `proof … qed` + leading doc-comment. Follows aliases across files to the real declaration; an axiom or hole prints under a marker saying it is assumed. `--sig` prints **just the statement** (kind + name + formula), wrap-collapsed to one line — handy for reading binder order/arity before a `apply_at`. |
| `2b4m query whereis <file> <identifier>` | trace an identifier through every alias/import hop to its **origin** — the file-chase as one command. Works for any named decl (theorem/axiom/oper/pred/sort/const/macro/schema) and for import namespaces. Each hop shows `file:line` + the source line; the origin is marked. |
| `2b4m query search <path> <query>` | fuzzy-search fact (theorem, lemma, exercise, axiom, hole) **names + statements** — find a lemma by concept when you don't recall its name (`search std cancel` → `mulCancelLeft`, `addCancelLeft`, …). `<path>` is a **directory** (search every `.b4m`/`.md` under it, RECURSIVELY — corpus discovery, so `search std <term>` really does cover `std/group/`, `std/permutation/`, …) or a **file** (search it + everything it transitively imports — only results citable from there). Ranked, one line per hit: `file:line  <kind> <name>: <statement>`. A definition block's clauses are listed the way they are cited: `definition(N) f: <clause>`, or `definition p: <clause>` for a predicate. Query terms are AND'd. Self-contained/deterministic (no ML). |
| `2b4m query cites <target> [scope]` | the REVERSE of `uses`: **who cites this fact?** `<target>` is `<file>:<name>` (one fact), `<file>` (every fact of it), or a `<dir>` (every file's facts, headers qualified `file:name:`). A FACT is a `theorem`, `axiom`, `hole`, or `fact` alias (shown `name (fact)`); a `lemma`/`exercise` is refused with the reason. `[scope]` is the directory searched for CITERS and **defaults to the target's own directory**, which is the export-hygiene question: `2b4m query cites std` counts only std's citations of std's facts. **NEVER PASS `.`** — it sweeps the whole repo and counts `tests/` fixtures, scratch directories, a stale `zig-out/` copy and GUIDE's own worked examples as citers. Name the directory you mean: `query cites std/x.b4m:thm aata` asks whether a transliteration reaches it. Every file in scope is parsed once; each reference resolves through the CITING file's own `theory` imports to a `(file, name)` pair, never by spelling, so two files exporting one name are two facts. A `fact Y = A.x` alias is a citation of `A.x` AND a node of its own: the chase STOPS at it, so a dangling alias chain peels one `(uncited)` at a time back to the root. Positions read: step refs, `instantiation`/`specialize` heads, `fallback(thm)`, the assoc family's paren lemmas, both sides of a model `<-`, a guarded model's `C: T(f)` / `op: F -| f`, and a definition block's `existence:`/`uniqueness:`/named `consistency:`/`termination:`/`totality:` theorems. A bare ref spelling a step label is the step; `unpack … from` and `case` are step-only slots. A citer reads `file:line kind owner:@step`, a model `file:line model Name srcName`, a definition `file:line definition f:@section`, an alias `file:line fact aliasName`. **TWO BLIND SPOTS, both because this reads SOURCE TOKENS and never elaborates.** (1) An ACCELERANT'S GENERATED PROOF cites by WELL-KNOWN NAME — `polynomial`/`arithmetic`/`assoc` reach for `addIsCommutative`, `mulLeftSwap`, `negNeg`, `induction` and ~40 more in the citing file's scope, and no source token spells them, so an alias or theorem whose only consumer is a generated certificate reads as `(uncited)`. The tell is a file that runs `[using polynomial(T)]`/`[using arithmetic(T)]` and carries a block of ring-axiom aliases; `check <file>` (strict, not `--fast`) is what proves one load-bearing, since the generated cite must resolve for the certificate to build. (2) A fact reached through a model's SOURCE namespace without importing the source directly. `check --trace-facts` is the authority for both: it reports what each citation actually resolved to. |

```
$ 2b4m query whereis std/peano/parity.b4m addZeroRight
addZeroRight
  std/peano/parity.b4m:30:  fact addZeroRight = peano.addZeroRight
  std/peano.b4m:139:  theorem addZeroRight: forall n: Nat; add(n, ZERO) = n  [origin]
```

## Edit (structural edits, each gated by a check)

`2b4m edit <op>` makes a STRUCTURAL change to a `.b4m` file and then checks the
result. It exists because a textual edit cannot see the file's structure, and the
three ways that bites are all routine: `s.replace(old, new)` hits comments and
qualified names; `s.index(anchor)` finds the FIRST of two near-identical proofs,
which is almost never the one meant; and a brace spliced at the wrong depth
surfaces as a parse error hundreds of lines away. Each operation below works on
LEXED TOKENS and **refuses an ambiguous or unresolvable request** rather than
guessing — the refusal is the feature.

| Command | What it does |
|---|---|
| `2b4m edit rename <file> <old> <new>` | an **identifier** rename, not a textual one. Rewrites every token spelled exactly `old` — so `peano.<old>` (ONE token, spelling `peano.<old>`) is untouched, which is what keeps a rename off a name belonging to another theory. The exception is renaming a `theory` IMPORT: an import is a namespace, so every `old.X` qualifier becomes `new.X` (only the head segment moves; `X` belongs to the imported file). And a QUALIFIED rename, `rename <file> ns.Old ns.New` with `ns` one of the file's imports, is the importer's half of renaming a declaration in another file: it rewrites exactly the tokens spelled `ns.Old` plus the bare `Old` of an `theory(ns) Old` citation, and the check confirms `ns.New` exists. In comments it rewrites every WHOLE-WORD occurrence inside a BACKTICKED SPAN — a backtick marks a deliberate reference, so `` `old` ``, `` `old(x)` `` and `` `f(old(x)) = y` `` are all rewritten, while `` `older(x)` `` is not — and REPORTS an unbackticked prose mention without touching it, since prose may mean the ordinary word. Refuses an undeclared `old` and an already-taken `new`. |
| `2b4m edit rename-binder <file> <declaration> <old> <new>` | renames a **bound variable** inside ONE declaration: its statement, its proof, and the comment lines directly above it (backticked mentions). A bound name has no identity outside its declaration, so nothing else in the file or corpus moves. No label is rewritten: every label spelling `old` as a word is listed with its line, for renaming by hand. Refuses an `old` that does not occur, an `old` or `new` that is a declaration of the file, a `new` already spelled in the declaration (it would merge two variables), and a step label spelled like either. Reverts on a failed check. |
| `2b4m edit prune <file>` | drop top-level ALIASES nothing in the file cites — the repair for the `alias 'X' is never used` error. Scope is aliases only: a theorem or axiom nothing cites may be the file's whole point, so removing one is a mathematical decision, not a mechanical repair. |
| `2b4m edit replace <file>` | a textual replacement that refuses a MISSING or **AMBIGUOUS** match. Reads `<old>\n@@@\n<new>` on stdin. The refusal is the whole difference from `s.replace`. |
| `2b4m edit insert-step <file> <theorem> <before-label>` | insert one or more FLAT steps read VERBATIM from stdin, re-indented from their own margin to the anchor's depth, immediately before `<before-label>`. A body containing a block is REFUSED and sent to `insert-block`. The anchor is located WITHIN the named theorem, so two proofs sharing a label spelling cannot be confused. |
| `2b4m edit insert-block <file> <theorem> <before-label>` | insert a nested block whose OPENING you write on stdin, **deliberately unclosed** — exactly ONE brace left open. The tool supplies what is mechanical: the closing brace at the opening's own indent, the discharge step, and that step's statement. `--closer <label>` overrides which step the discharge cites. |
| `2b4m edit new-fact <file> [before-name] [--after <ident>]` | add a whole top-level fact read from stdin — a `theorem`, `lemma`, `exercise`, `axiom`, `hole` or `model`. The stdin KEYWORD selects the kind, and the kind decides two things: whether an `intheory` entry is written (only a `theorem` owes one), and where the declaration may sit. See below. |
| `2b4m edit delete-step <file> <theorem> <label>` | remove a step, REFUSING when any later step or the conclusion cites the label (and naming the citers). Mechanizes the engine's own `unused fact: step 'X' is never used`. The step's extent is COMPUTED, not assumed: a step is usually three lines but may be one (inline) or several (a wrapped formula). A block step is refused by the same citation check, since the step discharging a block always cites it. |
| `2b4m edit delete-lemma <file> <name>` | remove a top-level `lemma`, taking its strategy comment with it, REFUSING when any declaration cites it (and naming them). **LEMMAS ONLY, and that is the soundness argument rather than caution**: a `lemma` is file-local by language rule — a cross-file cite, a `fact` re-export and a `model` mapping of one are each rejected — so "nothing in this file cites it" IS "nothing cites it", and a single-file search is COMPLETE. No such search exists for a `theorem`, which is reachable by qualified name, `using theory`, a `fact` re-export, a model's `<-`, and by WELL-KNOWN NAME from an accelerant's generated proof — that last spelled by no source token anywhere. A theorem is therefore refused outright, with `edit local` named as the first step. The citation search reads the **AST's citation slots** (`refs`, `rule`, `schema`, `fallback`, a `case`'s disjunction, an `unpack`'s source), not token spellings: a step label or `fix` binder spelled like the lemma is not a citation, and counting it would refuse a safe deletion. |
| `2b4m edit export <file> <name>` | make a fact a `theorem` and ensure its `intheory` entry. IDEMPOTENT — a `lemma` gets both changes, a `theorem` missing its entry gets the entry, one that has both is a reported no-op. Its ONLY failure is a name that is not declared. Runs no check. |
| `2b4m edit local <file> <name>` | the reverse: make a fact a `lemma` and drop its `intheory` entry. Same single failure mode, same no-op behaviour, also runs no check. |
| `2b4m edit exercise <file> <name>` | make a fact an `exercise` and drop its `intheory` entry. Same single failure mode and no-op behaviour as `local`; runs no check. |
| `2b4m edit move <from> <name> <to>` | relocate a declaration (with its leading comment and its `intheory` entry) from one file to another, REWRITING the citations whose resolution changes: `[using theory(D) f]` where `D` is the destination becomes `[by cite f]`, because the fact is local on arrival. REFUSES when something staying behind cites the mover — that would need a new import, and which alias to introduce is your call. The only operation that writes TWO files, so it checks both and reverts BOTH on failure; `--into` is refused and `--dry-run` prints both results. |

**The two insert commands PARTITION on the brace**, and each refuses the other's
input by name: braces → `insert-block`, no braces → `insert-step`. The test is on
LEXED tokens, so a brace inside a comment is not a block.

Nothing technical forces the split — a balanced block splices fine through
`insert-step`. The reason is that writing one there means hand-writing the closing
brace and the discharge step, which is exactly the bookkeeping `insert-block`
exists to supply, at the depth where it is easiest to get wrong.

**Flags.** `--dry-run` prints the result and writes nothing. `--into <path>`
writes the result elsewhere, leaving the subject alone. `--revert` / `--norevert`
override the per-operation default below.

**The check gate, and what it promises.** After writing, `edit` runs the
equivalent of `check --fast` on the result. `--fast` is deliberate: this runs on
every edit, so it has to be cheap enough not to get skipped, and what it buys is
exactly the class of damage a structural edit does — the steps compose, the blocks
discharge, the references resolve. It does **not** drill into certificates, so
`check --fast: OK` is not a finished proof; plain `2b4m check` remains the finish
line (see "What `--fast` promises, exactly" under Files and checking).

**`prune` is the exception: its gate is STRICT, within the file.** It removes names, and an
accelerant's generated proof cites some names (`addIsAssociative`, for one) that no source
token spells, so such an alias reads as uncited. A `--fast` run never generates that proof and
would pass the removal. So `prune` builds every certificate in the file, while taking any
citation into another file at its statement — removing an alias here cannot break a proof
there. When the full prune fails that check, `prune` retries once keeping every `fact` alias
(the only kind a generated proof cites) and reports the ones it kept; the dead aliases of every
other kind still go. It reports `check (strict, within the file): OK`.

**THREE CHECK POLICIES, because what the check is FOR differs by operation.** The
question that sorts them is "do you expect this edit to check?"

| operation | the check is | on failure |
|---|---|---|
| `rename`, `prune`, `replace` | a **GATE** — a broken result is never what was wanted | reverted |
| `delete-step`, `delete-lemma`, `insert-step`, `insert-block`, `new-fact` | **INFORMATION** — you expect it may not check, and what depended on the thing you changed IS the answer | kept (`--norevert`) |
| `export`, `local` | **not run at all** | — |

`--revert` / `--norevert` override the first two rows; the third ignores them.
Either way a failing check exits 1 and prints the checker's own diagnostic.

**Why `delete-step` keeps a failing edit.** You delete a step expecting breakage —
the check then names exactly which later steps depended on it, which is the thing
you wanted to find out. Reverting would throw the answer away.

**Why `export` and `local` run no check.** `export` only WIDENS visibility (a
`lemma` is citable in its own file, a `theorem` there and elsewhere), so nothing
that checked can stop checking — there is nothing for a check to find. `local`
NARROWS it and genuinely can break a library, by orphaning an axiom nothing
reaches any more — but only `check std --library` sees that, and a passing
per-file `check --fast` would print a green line over a real breakage, which is
worse than printing nothing. Both say in their output that no check ran, so
silence is not mistaken for a pass.

### `new-fact`: the keyword picks the kind, the kind picks the placement

One command takes all six top-level facts, because the declaration on stdin
already says which it is. What the command adds is the two consequences an author
has to remember:

| on stdin | `intheory` entry? | placed where, by default |
|---|---|---|
| `theorem` | **yes** | end of file |
| `lemma` | no — not part of what the file publishes | end of file |
| `exercise` | no — it exports nothing | end of file |
| `axiom` | no — an assumption, not a promise | **the header** |
| `hole` | no | **the header** |
| `model` | no — structure reuse, proving nothing of its own | **the header** |

**Why the header for three of them.** Under `--library`, an `axiom`, `hole` or
`model` that follows the first proof is an error — a library file's header
declares everything it assumes and promises before any of it is used (see
`### KEYWORD: intheory`). So appending one at end of file would pass a plain
`check` and fail `check std --library`, which is the gate that matters for `std/`.
`new-fact` places it before the first `theorem`/`lemma`/`model` instead, which is
exactly the boundary `2b4m index` prints.

**Placement overrides, mutually exclusive.** A positional name places the fact
BEFORE that declaration. `--after <identifier>` places it immediately after a
named **vocabulary** declaration — a `sort`/`const`/`oper`/`pred` alias, a `fact`,
or a `theory`. `--after` refuses a theorem or axiom: it names vocabulary, and
placing a fact relative to a proof is what the positional form is for.

**A standing `intheory` entry is a PROMISE, not a collision.** Declaring what a
file will prove and then proving it is the normal order, so `new-fact` on a name
the manifest already forwards FULFILLS that promise: it writes the theorem, reuses
the entry rather than adding a second, and says so —

```
added theorem 'thePromisedLaw' at end of file, keeping a promise already in the manifest
```

A real collision — an existing `theorem`, `lemma`, `axiom`, `hole` or `model` of
that name — is still refused with the line it is declared on.

`--after` is how a `model` block lands immediately after the `fact` aliases whose
obligations it discharges:

```
$ printf 'model NatIsOrdered {\n  ordering.Sort: Nat\n  ordering.lessThan: lessThan\n  ordering.lessThanTransitive <- lessThanTransitive\n}\n' \
    | 2b4m edit new-fact ordered.b4m --after trichotomy
added model 'NatIsOrdered' after `trichotomy` (a model needs no manifest entry)
check --fast: OK (ordered.b4m) — structure holds; plain `2b4m check` is the finish line
```

### Just blat the body out — do not hand-indent stdin

2b4m is whitespace-insensitive, so **write every line of a piped body flush left**
and let the tool place it. `insert-step` strips the body's own margin and re-adds
the anchor's, so the absolute margin never matters and relative structure (if you
bother with any) is preserved:

```
$ printf '@blatted |\nadd(ZERO, n) = n\n[using specialize the-neutral-law(n)]\n' \
    | 2b4m edit insert-step proof.b4m zeroIsLeftNeutralTwice conclusion-at-n
inserted 3 line(s) before `conclusion-at-n` in 'zeroIsLeftNeutralTwice', at indent 6
```

**The edit normalizes it for you**, so there is no second step: `insert-step`,
`insert-block`, `delete-step`, `new-fact` and `move` run `fmt` over the ONE
declaration they touched. A body piped in flush left comes back in canonical shape
— label at the anchor's depth, formula and justification two past it, a nested
block's brace aligned with its header.

**Scoped to the declaration, never the file.** The unit is what you named on the
command line: `insert-step`/`insert-block`/`delete-step` format their `<theorem>`,
`new-fact` and `move` format the declaration they placed. Everything else is left
byte-identical: the rest of the file is not the edit's business.

This is safe because a declaration's layout does not depend on what surrounds it, so
formatting its slice is byte-identical to formatting it inside the whole file. A slice
that does not parse is left alone.

`2b4m fmt <file>` is still there for the whole-file pass when you want it.

### `insert-block`: you write the opening, the tool closes it

The split is the point. Which binder to fix and which hypothesis to assume is
CONTENT; the closing brace and the discharge step are bookkeeping at a depth
that is easy to get wrong by hand. So stdin carries the opening exactly as it
would appear in the file, brace open and nothing after it:

```
$ printf '@generalize-m |\n  fix m: Nat {\n    @conclusion-at-m |\n      add(ZERO, m) = m\n      [using specialize the-neutral-law(m)]\n' \
    | 2b4m edit insert-block proof.b4m zeroIsLeftNeutralTwice conclusion
inserted a `fix` block before `conclusion` in 'zeroIsLeftNeutralTwice', closed at indent 2, discharged by `generalize generalize-m`
```

and what lands in the file is the block plus its closing and discharge:

```2b4m
  @generalize-m |
    fix m: Nat {
      @conclusion-at-m |
        add(ZERO, m) = m
        [using specialize the-neutral-law(m)]
    }
  @discharge-m |
    forall m: Nat; add(ZERO, m) = m
    [by generalize generalize-m]
```

A body whose braces are already BALANCED is refused: closing the block is the
whole job, so a closed body means the brace and the discharge were written by
hand — drop both and send the opening. A body with NO brace at all gets a
different diagnostic and is sent to `insert-step`. The discharge is
fixed by the block kind — `fix` → `generalize` with a `forall` prefix on the
block's last claim, `assume` → `discharge` with that claim behind the antecedent,
`unpack` → `unpacked` with the witness-free claim — and the label follows the
conventions in `agents/style-guide.md` (`@discharge-<var>` for a `fix`).

## Debug (inspect an accelerant's output)

`2b4m debug accelerant <file> <selector>` reprints the **synthetic theorem** an
accelerated step produced — statement + proof, as valid 2b4m. In strict mode every
`[using <tactic> …]` wraps its certificate into a kernel-checked, count-suppressed
theorem (named after its tactic, its free variables lifted to parameters, and any fact
from another file cited as `[using theory(I) …]`; see `design/acceleration.md`); `debug` materializes and prints it. The selector is a **line
number** or an enclosing **theorem + step-label** pair.

```
$ 2b4m debug accelerant tests/cases/tactics/farkas/farkas.b4m belowBothWaysIsAbsurd conclusion
theorem arithmetic:
  forall b1: Nat; forall b2: Nat; lessThan(b1, b2) -> lessThan(b2, b1) -> lessThan(b1, b1)
proof
  ...
                  @arith-26 |
                    lessThan(a, a)
                    [by modus_ponens arith-25 order-hyp-17]
  ...
qed
```

A step inside a theorem that gets TRANSFERRED produces one synthetic **per space**, so
`--model <Name>` (repeatable) picks which to reprint; the names compose left-to-right,
outermost first, matching how the citation nests. With no flag you get the universe space —
the ordinary un-modelled proof. The difference is substantive: the universe reprint is in the
SOURCE vocabulary, the model reprint is the TARGET-space formula the kernel actually
re-checked, and a transfer onto a refined sort shows its relativization (a guard premise per
binder). Asking for a space the step did not produce lists the spaces it did.

The reprint is laid out as `2b4m fmt` lays out source, by the same code, with the parentheses
the grammar needs added where the generated tree records none. The output round-trips: fed
back through `2b4m check` it re-verifies from scratch.
It loads through the full multi-file loader, so it works on files with imports
(and on recursive synthetics like a `model` materialization citing another). The
kernel-steps → 2b4m-source renderer underneath is also the IR a mechanical
Lean/Isabelle/Rocq export would consume.

`2b4m debug taint <file> [theorem]` is the companion trust-entry audit: per proof,
every step whose rule is a decision tactic (`arithmetic`, `tautology`,
`polynomial`, `assoc_commut`, `assoc`, `extensionality`, and the `_quantified` forms of the
last three), at its `file:line:col`. It does not flag `specialize`, `chain`, `simplify`,
`quantifier_negation`, `disequality_symmetry`, `model` or `theory`, which `--fast` also trusts, so a clean report is
not a guarantee; plain `check` is. Pure over the AST (no elaboration), like the `query` commands.

`2b4m debug model <file> [Name]` prints a model's **mapping surface** grouped by
source theory, and the checklist that matters: which of each theory's declarations
the model never mentions — `unmapped (:)` for symbols, `undischarged (<-)` for
axioms. Without a name it reports every model in the file. A guarded mapping shows
the dischargers it nominates, since those are part of what the model owes.

```
$ 2b4m debug model tests/cases/model/composed/composed_missing_axiom_bad.b4m
model TopIsMid  (tests/cases/model/composed/composed_missing_axiom_bad.b4m:14)

  from middle  <<< tests/cases/model/composed/middle.b4m
    Mid: Top
    MZ: TZ
    mop: top_op
    mopUnitLeft <- topUnitLeft
    — 1 undischarged (<-): mopAssoc
```

Read it when a transfer fails. An omitted discharge does not report as an omitted
discharge: it surfaces as a sort mismatch inside the **source** theory's own proof,
a file you may never have opened (the diagnostic names the cause at the failure
site; this is the up-front half).

**A nonempty list is not an error.** A model need only cover what the theorems it
transfers actually reach, and the obligation set is "whatever the proof cited" —
known only at elaboration. Most `std` models are deliberately partial. So this is a
checklist to read against a failure, and the thing to diff when a transfer that used
to work stops. Pure over the AST, like `taint`; aliases are followed to their
origin, so a re-export whose origin is mapped is not reported.
