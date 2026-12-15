# Pain points — what the language and library still lack

Consolidated 2026-11-17 from seven per-chapter logs (ch5, 6, 7, 9, 10, 11, 17), each kept
WHILE transliterating its chapter. Organized by KIND rather than by chapter, because the
chapter a thing was hit in stops mattering once two chapters hit it.

**The standing rule, inherited from every source file: an ADDRESSED entry is DELETED, not
annotated.** What is here is what is still missing. A "resolved" ledger at the bottom keeps
one line per removed entry so nobody re-derives it.

**Every entry below was re-probed 2026-11-17** against the current corpus; the probe is
named where it is not obvious. Four entries died in that pass and moved to the ledger.

**Re-probed again 2026-11-29** after the `Fn`-primitive re-root: entry 2 (the single-sorted
function theory) died and moved to the ledger. Entries are NOT renumbered — the numbers are
stable identifiers for the ledger, and nothing outside this file should cite them (user ruling:
"these numbers are not relevant, and should never have been referenced in the corpus in the
first place"). Two `std/` comments that did cite them were rewritten to describe the thing
instead.

**A RENUMBERING PASS IS PENDING** (user, 2026-12-10), to be done as part of the naming/docs
audit rather than piecemeal. Until then the sequence has gaps where addressed entries were
deleted — a gap is a RESOLVED entry, not an oversight. Entry 51 (the missing merge gate) is the
most recent: `.git/hooks/pre-merge-commit` is now installed and verified in both directions, so
the entry was deleted per the standing rule above.

---

# PART 1 — STRUCTURAL GAPS

The expensive ones. Each is a thing the library cannot express, not a thing somebody
forgot to write.

## 1. No sort of GROUPS (nor of subgroups, nor of theories)

A group is a THEORY — a sort plus operations plus axioms — so `forall G: Group` is
unwritable, and identity-by-origin sharpens it: `theory group` twice names ONE theory, so two
abstract groups must be declared independently.

**What does NOT follow, and was asserted wrongly twice:** "cannot quantify over theories"
does not mean "cannot state theorems about several theories". You must FIX the arity by
declaring that many, and declaring is cheap. Cayley's Theorem needs six declarations and then
proves (13 theorems, `std/group/isomorphism.b4m`); transitivity of ≅ declares a third group
and proves the composite's operation-preservation in one `rewrite`.

What is genuinely out of reach is narrower: the RELATION ≅ cannot be NAMED, because naming it
quantifies over pairs of theories. Every instance you declare is provable; "for all groups
G, H" is not. Same shape for simplicity (ch10: stated per-subgroup) and for Sylow, where the
blocker is RECURSION OVER GROUPS — Sylow I recurs at C(x) and G/N.

**THE RULE this produced:** treat "std has no X" as a fact about a FILE, never about the
language. A claim of "unstatable" requires a FAILED PROBE, not a search — and the probe is
usually to write the 5–10 lines that declare the structure and ask what is missing.
DECLARE, THEN MODEL: a fresh sort plus three axioms plus one `model` block inherits a corpus.

## 3. The convolution layer is restated FIVE times

R[x], F[x], ℤ_p[x], ℤ[x], ℚ[x] each declare their own convolution recursion — re-probed:
still five. Character-for-character identical but for the coefficient sort's name.

The duplication is in the INSTANTIATION MECHANISM, not the abstraction:
`std/ring/polynomial.b4m` is genuinely generic (`sort R` abstract, all 19 theorems over an
arbitrary commutative ring). What is missing is any way to say "`ring_poly` at coefficient
sort `Q`" and have the sort and its axioms come into being.

Same shape, same cause: **`Seq` is re-postulated per carrier** (33 files declare a Seq-like
sort or an `at`), and **`disequalityIsSymmetric` exists in four files**, once per sort, with
no home. Measurement in `drafts/algebra-layering/README.md` (54 axioms below the abstract
layer) and entry 17d.

**What would have saved the time on the ℚ[x] instance:** a `--library` check that a declared
`oper` with no axiom mentioning it is flagged. `mulRatPoly` was mapped but LAWLESS, and nothing
said so — the probe was `fieldpoly.convolution` rejecting a `QPoly`.

## 4. A theorem-SCHEMA crosses a model ONLY WITH EXPLICIT ARGS — and the diagnostic hides that

**PARTLY RESOLVED, and the entry was wrong.** A schema DOES cross a model when the citation
supplies its arguments:

    [using model(M) src.schema((fun i: Index => <rhs>))]        // WORKS

Measured: a schema over an abstract `Carrier`/`Index`/`Value` with an extensionality axiom,
modeled onto `IntPoly`/`Nat`/`Int`, instantiated at a concrete coefficient spec — proved, with
the schema body re-checked under the overlay. `Prove.zig`'s own comment says why: with explicit
args there is nothing to discharge, because the instance is the source's proof re-checked under
the model, exactly as a plain transfer is for a non-schema theorem.

WHAT STILL FAILS is the ARGUMENT-FREE citation:

    [using model(M) src.sch]                                     // `… the model does not discharge`

With no args there is nothing to instantiate at, so a discharge (`sch <- <local schema>`) is
the only available meaning — and that wants a POSITED LOCAL SCHEMA, an axiom, which the
axiomatization rule forbids for something provable. So the limit is real but narrow: it is
about the arg-free form, not about schemas and models in general.

**TWO TRAPS that made this read as a flat impossibility:**

- **`instantiation` and `model(M)` cannot both appear.** `[using model(M) instantiation
  src.sch((fun …))]` fails with "`[using model(M) …]` cites exactly one transferred theorem",
  because `c.schema` is a single field already holding the model name — so `instantiation`
  lands in the REF slot. The working form omits the keyword entirely. This error reads like a
  refusal of the combination and is really a surface conflict.
- **A schema's abstract sorts do not unify with concrete ones.** Instantiating without a model
  gives `expected sort 'Index', got 'Nat'`. The model is what remaps them, so the two features
  are not alternatives — the model is REQUIRED for a cross-sort use.

So `std/peano/indexed.b4m`'s `mappedListExists` and the ℚ re-proofs of
`nonnegWellOrdering`/`nonnegStrongInduction` may be recoverable: each needs a model onto the
abstract source plus an args-carrying citation. Not re-probed at those sites.

## 5. ℤ_n's modulus is a single `const N`, so there is no FAMILY of cyclic groups

Re-probed: `std/integer/mod-n.b4m:49` still `const N: Int`. Theorem 9.21 compares ℤ_m × ℤ_n
with ℤ_mn for VARYING m and n — three members of a family indexed by the modulus.

This is deliberate: memory `zn-via-models-spike` settled that indexed sorts are NOT the
answer. The cost is that a theorem whose content is a relationship BETWEEN moduli is out of
reach, and §9.2's headline result is exactly that.

## 6. No CARDINALITY, so |G| = [G:H]·|H| is a statement about LISTINGS

Counts are listings by convention (§6.2), so "|G| = |H| across an isomorphism" means "φ's
image of a listing of G is a listing of H of the same length" — reachable, since φ is
injective and surjective, but not built. Theorem 9.6 (4) and (5) are the same shape: the
machinery exists over ONE group and does not travel along φ.

## 7. No STRUCTURAL query, so a differently-shaped twin is invisible

2378 theorems across 151 files is past what a reader holds. Cost a theorem written twice (90
lines of `powerSequenceExists` before finding `counting.powersAreListed`) and three confident
claims that std lacked things it has.

**A NAME index would not have helped** — in the sharpest case the statement was in hand
(`compose(compose(sigma, cycle(s,k)), inverse(sigma)) = cycle(t,k)`) and still declared
missing, because finding it required already suspecting the word "conjugate".

`query search` matches name and statement TEXT by token overlap, and a well-chosen query
often suffices now. What it cannot do is match a SHAPE — a pattern with holes, matching up to
alpha-renaming, sort aliasing and binder order:

    2b4m query shape std "compose(compose(?s, ?f), inverse(?s)) = ?"

Token search gets there when operator names are distinctive; it does not when the shape
matters and the vocabulary is common (`op`, `add`, `mul` are everywhere), nor up to a sort
alias. See memory `std-has-no-index`.

## 8. RSA's gcd ≠ 1 case is unreachable (and that is honest)

Judson splits on `gcd(x,n) = 1` (x is a unit, Euler applies — PROVED) versus `≠ 1`, which
needs n's FACTORIZATION as pq, the Chinese Remainder Theorem, and `x < n`. None exists in
std. What is proved is RSA-for-units, the case the chapter computes with.

**The honest framing:** the group fact is the mathematics; the second case is an artifact of
RSA being stated over all of ℤ_n rather than over U(n).

## 8b. Matrices are deferred PENDING A GOOD DESIGN

§7.1's last construction encrypts PAIRS of letters with an invertible 2×2 matrix over ℤ_26,
and §9's `det : GL_2(R) -> R*` wants the same. There is no matrix theory in std and the user
deferred matrices during Chapter 4 — **deferred, not ruled out, and the blocker is that
there is no GOOD DESIGN yet** (user, 2026-11-20). Both aata sites are recorded as prose
meanwhile. Listed here so the absence is not re-discovered as a gap.

That framing is the useful part: this is not waiting on a free afternoon, it is waiting on
someone working out the right shape.

**It is NOT blocked on a missing mechanism.** Parameterization is done THROUGH `model`
(`[[sort-parameterization-via-model]]`, user ruling 2026-10-21: "models are already
parametrized"), and both patterns a matrix theory needs already exist:
  - a sort over a SORT is a model with the theory's axioms restated — `std/collection.b4m`
    (`set.Element: Set`, `set.Set: Collection`) IS `Set(Set)`;
  - a sort over a VALUE is `const n` + a reading `pred` + `sort … where …`, then a GUARDED
    model runs any theory inside it (the balloon's test 3).

So `Matrix(n, m, R)` is expressible: fix the dimensions as consts, refine a sort by a
reading predicate, and let a guarded model carry the ring axioms into it. What is missing is
the DESIGN — which of those two shapes matrix entries want, how `det`/`GL` are stated so one
theory serves several dimensions, and whether the entries live in the one-universe
`Element` style std already half-uses or in a many-sorted style. That is a modelling
decision, not a kernel feature.

The one genuinely new ground in that memory is a parameter that is a BOUND variable (no
model targets a `fix`-block eigenvariable). A matrix theory over FIXED dimension consts does
not need it; a theorem quantifying "for all n" over dimensions would.

**The motivating consumer will probably not be aata.** Formalizing Masullo's GRH manuscript
(`examples/music-of-primes/`) would need linear algebra at a different altitude: its 21 uses
of "matrix" all mean the **matrix trace of a continuous operator with respect to a Schauder
basis** — the trace of an infinite-dimensional operator as a convergent sum of diagonal
entries — not finite arrays. It uses "basis"/"bases" 474 times and "vector space" 607, with
Schauder bases (Def 4.1.1.1: a bi-orthogonal sequence in `E × E*` whose coefficient
functionals are continuous) as the central object.

So two distinct needs, and the cheap one does NOT subsume the hard one:
  - aata: finite matrices over a ring, `det`, `GL_2` — small, self-contained.
  - a manuscript-scale formalization: topological vector spaces, bi-orthogonal systems,
    convergence of operator traces. That is Mathlib-scale and would want its own plan.

Whichever is taken up first, do it because a consumer needs it, which is the standing rule
for std additions.

## 9. The cube's motions need finite case work, not an induction

8 vertices, 12 edges, 24 motions. The n-gon machinery of `std/permutation/dihedral.b4m`
would apply, but "six faces on top × four rotations" is a geometric count with NO n to
induct on. The even/odd vertex split is prose for the same reason. Marked in place in
`aata/5.2-dihedral-groups.md`.

---

# PART 2 — ENGINE DEFECTS AND MISSING CHECKS

Things the engine could reasonably do and does not.

## 10. A discharger must list its binders in its axiom's order

A model's `<-` discharge compares binders in order. A discharger that binds the same variables in
another order is logically the same statement, and it is rejected:

    error: M@thm: step claims 'forall a: Item; forall b: Item; forall c: Item; holds(a, b, c)'
    but the axiom derives 'forall z: Item; forall y: Item; forall x: Item; holds(x, y, z)'

The error is reported at the transferred theorem, in the source file, not at the `<-` line, so
it reads as a fault in the source.

**Worth fixing:** accept a discharger whose binders are a permutation of the axiom's, or at
least report the mismatch at the `<-` site.

## 11. An UNCONSUMED conjunct in a predicate gets no scrutiny at all

`isTheIntegerDecomposition`'s coprimality conjunct put both monomials at index ZERO, so the
polynomial's only nonzero coefficient was `r + s` — the condition was about the single number
`r+s`, not about `r` and `s` being coprime. **It checked green from the day it was written and
would have forever**, because nothing downstream consumed it.

This is the *restated argument* failure mode: a type-correct encoding of a different claim
than the source makes. **What found it:** building the consumer forced "what ARE this
polynomial's coefficients", and the probe answered `add(r, s)`.

**Generalizes:** any std predicate with a conjunct nothing has consumed carries this risk.
Worth a sweep.

## 11b. A definition's `consistency:` entry was not validated — CLOSED

Found 2026-11-29 while building `max`/`min` on `std/ordering.b4m`: a two-arm definition whose
conditions OVERLAP owes a consistency proof, and the entry naming an unrelated theorem
(`consistency: lessOrEqualRefl`, about nothing but reflexivity) checked green.

**Closed the same day.** `--library` now synthesizes the obligation and compares it against the
named theorem's statement, failing with both sides printed. Verified by re-running the original
symptom, which is now rejected:

```
- max — 'lessOrEqualRefl' does not state the obligation for clauses 0 and 1
    it states:  forall a: Ordered; lessThan(a, a) or a = a
    wanted:     forall a: Ordered; forall b: Ordered; ((lessThan(a, b) or a = b) and …) -> b = a
```

`totality:` and `termination:` get the same treatment. **The obligation is the arms' conditions
taken IN ARM ORDER**, so a shared coverage theorem only serves two blocks whose arms are listed
in the same order — which is why `max` and `min` both put the `a <= b` arm first.

**The matcher runs after the engine drains**, so it holds no `Engine.Handle` and cannot rack a
demand. It therefore once elaborated raw AST, and a statement written with a `define` died as
`unknown identifier` under `--library` while the plain check passed. `Expand` is the only reader
of the define registry, so the matcher now runs the expansion pre-pass handle-free
(`Expand.expandStatedFormula`); an impossible demand reports "uncomparable" rather than
inventing a verdict. Regression: `tests/cases/definition/library-define-stated/`.

## 12. An UNINSTANTIATED SCHEMA reports "0 theorems proven" and exits 0

A schema's body is checked at its instantiations, so a schema no instance exercises is as
unverified as a hole while looking green. `std/permutation/listing.b4m` therefore ends with a
concrete instance to drive the chain. Not a bug by the current design — worth a diagnostic.

## 13. `polynomial` cannot see inside a term with a Nat subterm

`[using polynomial(rational)]` fails `expected sort 'Q', got 'Nat'` when the goal holds a
power whose exponent is a `Nat` — i.e. any `power(s, k)`.

**Workaround (re-probed, still needed):** state the law over ABSTRACT ℚ variables and
`specialize` at the compound term, so the tactic never descends into the exponent.
`addingAndSubtractingCancels` and `theNegatedProductFromZero` exist only for this.

## 14. `polynomial`'s hardcoded rules cite source-space formulas under a transfer

The hardcoded rule set cites ring lemmas by well-known NAME with SOURCE-SPACE formulas, so
under a transfer the cite claims a guard-free universal while the resolved theorem is
relativized. The hardcoded set makes this a design question, not a one-line fix.

## 15. A model target must be a SYMBOL, not an expression

`ring_poly.ONEP` could not map onto `monomial(oneF, ZERO)`; it needed a declared
`oper monomialOne()` with a defining axiom. Cheap once seen, but the error does not say
"write a symbol" — it says the name is not found.

## 16. A definition block cannot infer a clause variable's sort under an existential

`pred inImage(s: PermG): inImage(s) iff (exists g: G; s = lam(g))` fails with "cannot infer
the sort of 'g'". A declared `pred` plus a named `axiom` works — and is what a model needs
anyway, since a definition clause's name is mangled.

## 16b. The index-arithmetic lemmas live in the wrong file

`indexSplits`, `belowTheBaseIsBelowTheSum` and `indexPastTheBase` are pure Peano-order facts
— "an index below base+m is either below base or is base+j for some j<m" — with NO
permutation content, but they are declared in `std/permutation/count.b4m`. They belong in
`std/peano/ordering.b4m` (or a `std/peano/block-index.b4m`). Mechanical move.

Re-probed: still there, and five files import `permutation/count.b4m`, some only for these
three. The earlier four-way DUPLICATION is gone (they are proved once and imported), so the
cost is just the misleading dependency — a block decomposition over any carrier imports the
permutation counting theory for three Peano facts.

## 16c. A DANGLING ALIAS passes `check` — and that is the cost of demand-driven resolution

**SETTLED BY DESIGN, user ruling 2026-11-17 — not a defect to plug.** Recorded here because
the behaviour is surprising and the reasons against each fix are not re-derivable.

Both of these print `OK, exit 0`:

    theory group_lagrange <<< "std/group/lagrange.b4m"   // the file exists
    sort G = group_lagrange.Grp                          // makes the theory decl "used"
    fact lagrange = group_lagrange.noSuchTheoremAtAll    // this name does NOT exist

    theory lib <<< "no-such-file.b4m"                    // the FILE does not exist
    sort A = lib.X
    const Z: A                                           // else the unused-alias check fires

One cause: **a DECLARATION is never demanded — only a proof demands anything.** Measured with
`--trace-facts`: `Context.discover` allocates a FileId and never READS the file, so on the
first repro `std/group/lagrange.b4m` is never parsed at all, not even by the `sort` alias.
All five alias kinds accept a nonexistent target.

**THE RULING: do not fix it by parsing at the import.** Racking a ParseTask per `theory`
declaration works and was nearly built — it makes every reachable file parsed by quiescence,
reducing the member check to a `declOf` lookup. It is still wrong: `[using import(I) thm]`
exists so a proof pulls in exactly the facts it NAMES instead of traversing the file tree.
Parsing at every import makes each of std's 916 `theory` declarations a traversal root and
trades that property away for a narrow class of authoring error.

**Three things any future attempt must respect:**

1. **An import is a CONSUMPTION; a declaration is a PUBLICATION.** "This file never reaches
   it" is locally decidable; "nothing needs this" is a whole-corpus question.
2. **The AGGREGATOR requirement is SOUNDNESS, not convenience.** `std/peano.b4m` must keep
   `pred lessThan` even though it never says `lessThan` itself, because 16 neighbouring
   `fact` re-exports are PHRASED in it. Delete it and `peano.b4m` passes ALONE while the
   LIBRARY sweep fails with `reference not found` — an undemanded `fact` is never resolved,
   so only a whole-library strict run sees it. (std declares 1426 non-`fact` aliases, so
   "unused in its own file" routinely does not mean dead.)
3. **One breakage class is unfixable in a parser, in principle.** An accelerant resolves
   lemmas by BARE NAME at proof time, so no syntactic analysis can predict a reference the
   accelerant generates later.

**If revisited, `--library` is the place** — every file is already a root there, so the parse
is paid for and no laziness is traded. **The blocker there is that no symbol-usage graph
exists:** the unused-axiom check rides on `ctx.axiom_taint` (per proven theorem, the facts its
proof rests on), but sorts, consts, opers and preds are used by appearing in STATEMENTS AND
TERMS rather than in a citation closure, and every `Context` side table is fact-level.
Building that graph is the design question to answer first.

The accurate narrow claim, worth keeping: **a syntactic check can tell you a name was
MENTIONED; only resolution can tell you it RESOLVES.**

## 16d. `specialize` cannot cite a DEFINITION BLOCK's clause

`[using specialize somePred(args) hyps]` fails when `somePred` is declared by a definition
block rather than by a `pred` + named `axiom`:

    standard/analysis.b4m:108:6: error: 'partitionsTheDomain' has no stated formula
                                        (an alias or a non-fact)

`specialize` reads its head's STATEMENT (`Context.elaborateFactStatement`), and a definition
clause is not a stated fact — `ast.factOf` returns null for it. The diagnostic's "an alias
or a non-fact" is accurate but points at the wrong suspect: a `fact` alias resolves fine
(`factOrigin` chases the chain, including a qualified `ns.y` hop), so in practice this error
means A DEFINITION BLOCK, not an alias.

Workaround: keep the `cite`/`apply_at`/`modus_ponens` tower, or cite the clause directly with
`[by definition(0) p]` / `[using import(I) definition(0) I.p]` and `apply_at` that. Four such
towers in `examples/music-of-primes/trace-formula/trace-formula.b4m` could not be collapsed
for this reason, where seven citing holes and theorems collapsed to one `specialize` each.

Repro: a definition-block pred aliased across a file boundary, then `specialize`d —
`[using specialize partitionsTheDomain(L) given]` against `std`-style
`pred p(x: T): p(x) iff q(x)`.

Whether this is worth fixing is a design call: a one-clause `iff` definition has an obvious
statement to hand `specialize`, but a multi-clause `oper` definition does not, so the fix
would have to be clause-indexed (`specialize p.0(args)`) or restricted to the single-clause
case. Deferred, not diagnosed as a bug.

## 16e. No way to mark an `axiom` as a DEFINITION, so `--axioms` mislabels it

A definition BLOCK is reported by `--axioms` as `— DEFINITION`, set apart from genuine
assumptions. The long form — `pred p(...)` plus a separately-named `axiom` — is reported as a
plain axiom, even when the axiom's content is purely definitional (it says what `p` MEANS and
constrains nothing that existed before).

That is usually a style question, but it becomes a correctness question whenever the axiom
list is the deliverable. Measured instance (`examples/music-of-primes`, 2026-11-20): two
definitional axioms sat in a 54-entry `--axioms` report beside 37 cited holes, and the
published assumption count was wrong until an audit of the report caught them. The artifact's
whole purpose was an honest accounting of what a proof rests on.

Not a contrived case either — the long form was FORCED. A definition block cannot infer a
bound variable's sort under a quantifier (entry 16), so any definitional `iff` whose body
quantifies has to be written long:

    pred noZerosRightOfTheCriticalLine()
    axiom noZerosRightMeansNoZeroIsRight:
      noZerosRightOfTheCriticalLine() iff
      (forall r: Zero; isNonTrivialZero(r) -> (not rightOfTheCriticalLine(r)))

So the two painpoints compose: 16 pushes you out of the definition block, and this one then
mislabels what you wrote.

Wanted: a way to say "this axiom is definitional" and have `--axioms` report it as a
DEFINITION. Shape undecided — a `definition` keyword in place of `axiom`, a modifier, or
simply fixing entry 16 so the block form accepts quantified bodies (which would dissolve this
entry rather than solve it, and may be the better fix).

DEFERRED by user 2026-11-20 — recorded, not scheduled. Current workaround is a comment at the
declaration telling the reader to count it with the definitions, which is exactly the kind of
thing a comment should not have to carry.

## 16f. 2b4m does not stop a user building an inconsistent system from a definition block

**NOT a kernel soundness bug.** A definition clause is a user-written axiom and the kernel
does exactly what it is told; per the standing ruling, an unsound definition is a USER ERROR.
What this entry reports is that 2b4m neither prevents nor discloses it.

A single-clause block whose defined symbol appears on BOTH sides — an IMPLICIT definition — is
accepted with nothing checking that any such value exists. The user gets an inconsistency, and
the report says there is nothing to weigh.

Minimal reproduction, over `std/peano.b4m` where we know no multiplicative inverse of ZERO
exists:

    oper natRecip(a: Nat) => Nat:
      mul(a, natRecip(a)) = ONE.

    theorem zeroHasAnInverse: mul(ZERO, natRecip(ZERO)) = ONE
    proof
      @all | forall a: Nat; mul(a, natRecip(a)) = ONE [by definition(0) natRecip]
      @conclusion | mul(ZERO, natRecip(ZERO)) = ONE [by apply_at(ZERO) all]
    qed

    theorem contradiction: ZERO = ONE        // from peano's own mulZeroLeft
    proof … qed

`ZERO = ONE` checks. **It passes STRICT check** (no `--draft` needed), and `--axioms` reports
the culprit as `natRecip (clause 0) — DEFINITION`, i.e. explicitly *not an assumption to
weigh* — so a reader auditing the proof is told the only real assumption is `mulZeroLeft`.

**The disclosure failure is the defect, not the acceptance.** A user who writes a bad axiom
and is TOLD it is an axiom has been served correctly — they can weigh it and find it wanting.
Here the user wrote something that reads like an abbreviation, got an existence assumption, and
the report characterized it as carrying no assumption at all.

### Why the existing machinery does not catch it

`consistency:` checks that MULTIPLE CLAUSES AGREE where they overlap, one obligation per
unordered pair. A single clause makes zero pairs, so the check correctly finds nothing to do.
Existence is a different question and is outside its remit — `--library` passes too.

The explicit case is fine, because the defined symbol does not appear on the right:
`f(Z) = Z` is eliminable, and eliminability is what makes a definition conservative. The bug
is that the block form does not REQUIRE eliminability; it just happens to hold for every
block in the corpus today.

### What distinguishes the sound case

An implicit definition (`recip(a)` characterized by `mul(a, recip(a)) = ONE`) is legitimate
mathematics, but only with two discharged obligations:

- **existence** — `forall a; nonzero(a) -> exists y; mul(a, y) = ONE`
- **uniqueness** — `mul(a,y) = ONE and mul(a,z) = ONE -> y = z`

Without existence the symbol may denote nothing and the definition is inconsistent (above).
Without uniqueness it is underdetermined, which is an axiom's job rather than a definition's.

**Why the form exists at all:** `stageDefinitionAxiom` (`parser.zig:1107`) stages a clause
"exactly as written" — it collects free variables, quantifies, and stages the formula verbatim,
never inspecting the left-hand side. So the implicit form was never designed; it fell out of
the clause being taken literally.

`IMPLICIT-DEFINITION-PLAN.md` designs the guard: the block dispatches on whether the clause's
LHS is an L-VALUE (`f(args)` alone — explicit, eliminable, `consistency:`) or not (implicit, so
`existence:` + `uniqueness:` are required). No new keyword; the test is syntactic and decided
at parse time.

Mandatory obligations also make a typo fail loudly rather than silently switching regime: a
fat-fingered explicit clause reports "this needs existence and uniqueness", which names what
actually went wrong.

Minimum viable fix if that plan is not built: detect the shape and report it as an AXIOM
rather than a DEFINITION. One predicate on the clause, and the disclosure is restored — the
user then weighs what they wrote, which is all the standing ruling asks.

### Scope — the corpus ALREADY uses implicit definitions, 30 of them

A first draft of this entry claimed no corpus file exploits the gap. **That was wrong.** A
scan for clauses whose LHS is not an application of the defined symbol finds **30 in `std/`**,
concentrated in the polynomial layers:

    oper addRealPoly(p: RPoly, q: RPoly) => RPoly:
      coeffRealPoly(addRealPoly(p, q), i) = real.add(coeffRealPoly(p, i), coeffRealPoly(q, i)).

That is a textbook implicit definition: `addRealPoly(p,q)` is characterized by what its coefficients
are, not given by a rewrite. The polynomial is defined THROUGH `coeffRealPoly`.

**They are mathematically sound, and the reason is instructive.** Each needs a polynomial to be
determined by its coefficient sequence — which is exactly the uniqueness obligation — and the
corpus does state it: `polyExtensionality` (`std/ring/polynomial.b4m:84`), as a separate axiom.
Existence is likewise fine, since every coefficient sequence of the right shape has a
polynomial.

So the corpus is correct, but **by convention rather than by enforcement**: nothing connects a
definition clause to the extensionality axiom that licenses it, and nothing would complain if a
file wrote such a clause without one. The 30 are the proof that the implicit form is WANTED,
and the `natRecip` repro is the proof that it is currently unguarded.

**Migration consequence:** whatever this costs, it is not greenfield. Requiring
`existence:`/`uniqueness:` on non-l-value clauses makes 30 existing definitions fail until each
names its obligations — and for the polynomial family that is one shared pair of facts, not 30
new proofs. Worth confirming before building.

### MEASURED: the obligations now PARSE and are REQUIRED, but nothing checks what they STATE

`346b6da` closed the declaration half — an implicit block without `existence:`/`uniqueness:` is
a parse error, and the 29 corpus blocks were migrated to name theirs. What did NOT land is the
checking: `existence_obligation`/`uniqueness_obligation` are fields in `src/ast.zig` read by
nothing, and the only consumer of the named tokens (`src/root.zig`, the used-facts walk) marks
them USED so they do not trip the uncited-fact lint. So a block may name anything:

    oper bogus(x: Real) => Real:
      mul(ZERO, bogus(x)) = ONE.          // no such value exists
      existence: trivial,                  // `theorem trivial: ZERO = ZERO`
      uniqueness: trivial

`ZERO = ONE` follows, checks STRICT with zero holes, and `--axioms` reports
`bogus (clause 0) — DEFINITION`. Same signature as the `natRecip` repro above, reached through
the form that was supposed to prevent it.

**38 of the 39 named obligations are AXIOMS**, corpus-wide (`hasSizeIsUnique` is the only proved
one). So the migration landed the declarations and assumed the content — which is defensible as
disclosure (they are axioms and `--axioms` says so) but means the form currently buys nothing
over writing the clause as a plain axiom.

### The synthesis is DERIVABLE — measured against all 29 blocks

The obligation statements are the clause with the defined application abstracted to a fresh
binder, the declaration's parameters quantified outside, and each arm's own free variables
inside:

    existence:   forall <params>; <guard> -> exists v; <arms at v>
    uniqueness:  forall <params>; <guard> -> forall v w; <arms at v> -> <arms at w> -> v = w

Probed by generating these for every implicit block and diffing against the hand-written axiom:
**23 of 25 symbols synthesize the hand-written statement exactly**, including the multi-arm
`rmonomial` (`exists v; (coeffRealPoly(v,k) = a) and forall i; i != k -> coeffRealPoly(v,i) = ZERO`).

TWO SYNTHESIS BUGS remain, both found by that diff and both outside the obligation design:

- **A nullary `oper`/`const` spelled lowercase is read as a clause VARIABLE.**
  `collectClauseVars` classifies by case (`anything upper-case or qualified is a global`), so
  `std/field/polynomial.b4m`'s `const zeroF = field.ZERO` gets quantified: `monomial`'s
  obligation came out `forall i; forall zeroF; …`. Pre-existing in that helper; the synthesis is
  just its first consumer that quantifies over the result in this position.
- **The witness binder can CAPTURE a parameter.** `swap(u, v)` has a parameter named `v`, and a
  hardcoded witness `v` collided — `apply(v, x) = v`. Needs freshening against the parameter
  list, which `positionalBinder` already does for `consistency:`.

Also learned: an arm's `when` CONDITION is not the declaration's `requires` guard, and the two
must not be conflated. `swap`'s three arms are each conditional, and the hand-written axiom
makes each condition an antecedent ON ITS ARM (`(x = u -> apply(f,x) = v) and …`) with the
shared clause variable quantified ONCE outside the conjunction.

**And uniqueness is not the shape the corpus names.** Every site cites sort EXTENSIONALITY
(`(forall i; coeffIntPoly(p,i) = coeffIntPoly(q,i)) -> p = q`), which is clause-independent and serves every
operation on the sort. It IMPLIES the synthesized per-clause shape — proved as a probe, the
derivation is mechanical (specialize both specs, flip one, chain, generalize, apply
extensionality) — so a checker can accept it, but by bridging rather than by matching
statements. That decision is the one open design question.

## 16g. A NEGATIVELY self-referential pred definition is accepted, and is inconsistent

Live, verified 2026-11-23. Independent of 16f and of the termination work — recorded because
it was found while establishing that the generated `isGrounded` predicate is safe.

    pred q(n: N):
      q(n) iff (not q(n)).

    theorem anything: q(c) and (not q(c))
    proof
      @def | forall n: N; q(n) iff (not q(n)) [by definition(0) q]
      @at  | q(c) iff (not q(c))              [by apply_at(c) def]
      @conclusion | q(c) and (not q(c))       [using tautology at]
    qed

Checks, exit 0. As with 16f this is NOT a kernel soundness bug — the clause is a user-written
axiom and the kernel does as told — but the tool neither prevents nor discloses it.

### What distinguishes the sound case

A recursive pred definition constrains a truth assignment. A POSITIVE one always has a
solution (`q(n) iff q(pred(n))` is satisfied by everything-true), so it is consistent. A
NEGATIVE one — the defined predicate appearing under a `not`, or on the left of an `->`
within its own body — may have none, and the above has none.

So the criterion is POLARITY, not termination: the defined symbol must occur only positively
in its own clause bodies. That is a syntactic check on the clause, and unlike a termination
heuristic it is not an approximation of something harder — positivity IS the condition.

### Scope

Probed: no corpus pred definition is negatively self-referential, so nothing is broken today.
The generated predicate of `DEFINITION-SOUNDNESS-PLAN.md`'s termination design cannot exhibit
it either — the generator only substitutes `f(t) -> isGrounded(t)` at call sites, so the
predicate appears exactly where the function did and can never land under a negation.

This is therefore a hazard for HAND-WRITTEN preds only, and the fix is small: reject a clause
whose body mentions the defined predicate negatively.

## 17. `2b4m check tests/cases` is a runaway

The whole fixture directory as one sweep: pathological fixtures, 6.8 GB RSS, >8 min. Use
test_sweeps' curated directories.

## 17b. `specialize` cannot compose with `import(I)` — the trust seam's biggest hole

`[using import(I) thm]` is documented (`GUIDE.md:1795-1813`) as the file-boundary **trust
seam** and "the PREFERRED way to cite an imported theorem"; a qualified `[by cite lib.thm]` is
explicitly described there as "a re-checked obligation with no accelerant seam".

But `specialize` takes no `import(...)` form. `[using specialize import(pair) fstOfPair(a, b)]`
is a parse error (`expected ']', got '('`), so an imported `forall` theorem needed at concrete
arguments must be written `[using specialize pair.fstOfPair(a, b)]` — off the seam.

**Measured, 2026-11-26:** 1678 `using specialize` steps name a QUALIFIED (cross-file) fact,
against 439 total uses of `using import(`. So ~79% of cross-file citation in the corpus bypasses
the seam, and it bypasses it for the one reason the seam most wants to cover — the step is
mechanical, so a future `--fast` could trust it as a unit but will instead re-check all 1678.

The fix is additive: accept `import(I)` as a prefix on `specialize`'s fact argument, resolving
through `I`'s namespace exactly as the `import` tactic does, and mint the same seam. Nothing
about the specialization changes; only which trust record it carries.

## 17c. A missing guard discharge reports as a generic CLAIM MISMATCH

Guarded models work (parens for a const, `-|` for a func; `std/real/units.b4m` is the
production example). What is poor is the error when a discharge is ABSENT:

```
model_guarded_source.b4m:26:4: error: ThingModel@opUnitAtUnit: step claims
  'combine(ZED, ZED) = ZED' but apply_at derives 'good(ZED) -> combine(ZED, ZED) = ZED'
```

Accurate, and almost unactionable. Three things are wrong with it as a diagnostic:

- **It does not say `good` is a REFINEMENT GUARD** of the model's target sort. It reads as an
  ordinary claim mismatch — a broken proof — rather than an incomplete model block.
- **It does not name the fix.** The two forms are `source.UNIT: ZED(goodZed)` for a const and
  `source.op: combine -| goodCombine` for a func, and which one applies is known at the
  failure site: the undischarged antecedent's argument is the mapped entity.
- **It is reported in the SOURCE theory's file** (`model_guarded_source.b4m:26`), which the
  author may not have written, with the model name only as a bare prefix. The edit belongs in
  the model block in the author's own file.

Compare the two messages that are already good — the unmapped symbol
(`Elab.zig:563`) and the undischarged axiom (`Prove.zig:1652`) both name the entity, both
sorts, and the exact syntax to add. This case should match them.

Fixture: `tests/cases/model/guarded/model_guarded_noclose.b4m` (whose header comment claims a
"clean error" that is no longer clean — the message it quotes is not the one emitted).

**Not a soundness issue, and the laziness is by design** (user, 2026-11-26): obligations are
checked per TRANSFER, not per declaration, because the real obligation set is only knowable at
elaboration. A model is a claim you draw on, not a contract you pre-pay. The ask is purely a
better message.

## 17d. `--axioms` has TWO BLIND SPOTS when judging where a theorem belongs

`check --axioms <file> <theorem>` is the right tool for "is this proof generic?" — what a proof
CITES settles it, where the statement's vocabulary does not. A statement over `coeffRatPoly` and
`rational.mul` looks ℚ-specific and may rest on nothing but ring axioms. That much works.

**But it cannot tell a MODEL TRANSFER from a local proof.** A transfer still rests on the
target's axioms, so an already-transferred theorem reports the target's own CONSTRUCTION
axioms. `theIntegerProductsLeadingCoefficient` listed ℤ's `addSuccLeft`, `addPrevLeft`,
`intCases`, `nonnegInduction` — which reads exactly like an induction over ℤ's constructors and
is in fact the transferred proof's transitive closure. Three of four "duplications" surveyed
this way were already one-line transfers. **The direct check is `grep "using model"` inside the
proof body**, and it takes one command.

**And it cannot see UNPORTED SCAFFOLDING beneath a proof.** `negationPreservesTheDegree` read as
generic and was — but porting it meant first porting a 75-line helper the axiom list never
mentioned. Survey the dependency chain, not just the axiom list.

**Two further survey hazards, both measured:**

- **A survey goes stale from your OWN work.** An agent surveying six dependencies ported one
  mid-run, then reported its original count and wrongly concluded a three-deep chain blocked it,
  when five of six were by then in place. Re-check immediately before acting.
- **And from an unchecked candidate file.** Another missed that two generic lemmas already lived
  in `std/ring/polynomial/leading.b4m`, because its grep covered `polynomial.b4m` and
  `monomial.b4m` only. Grep the whole layer, not the file you expect.

**The process rule this all serves:** before inducting over a polynomial recursion, check
whether the fact belongs one layer down — one `--axioms` call plus a grep of the layer below.
And **when adding a directional lemma, add both directions**: a layer gets built to satisfy one
consumer, that consumer's proofs happen to be left-handed, and the right forms are never
written, invisible until something blocks. Five such gaps surfaced in one refactor
(`std/ring.b4m` had no `neg(ZERO) = ZERO`, hence no nonzero-negation fact; `negationOfZeroIsZero`
was never re-exported into `ring/polynomial.b4m`; `leading.b4m` aliased `degreeAtMost` but not
`definitionOfHasDegreeAtMost`).

---

# PART 3 — TACTIC AND LANGUAGE BOUNDARIES

Not defects — real boundaries that cost a round each until known. Several are now
documented; they stay here because the COST is the point.

## 18. `simplify` proves IDENTITIES, not CONSEQUENCES

Re-probed: a rearrangement like `0 = X + r·t ⟹ X = r·(−t)` is not a `simplify` goal at all,
however simple it looks. Easily the chapter's most frequent single friction, hit at a
dozen-plus sites.

`simplify` DOES chain substitutions (`A = B`, `B = C` ⊢ `f(A) = f(C)`). The boundary is
consequence-vs-identity, plus the rewrite limit on long chains. **When it fails, write the
explicit `rewrite` chain** — each is bidirectional and does one substitution, and since the
one-ref form landed a congruence needs no reflexive scaffold.

## 19. `specialize` discharges antecedents POSITIONALLY, with no way to skip one

`gaussLemmaAtDOne` has seven antecedents with the scaling equation SIXTH; handing it over
first matched it against antecedent one. Reordering the CALLER's hypotheses does not help.

**What works: claim the instance VERBATIM — scaling antecedent included — then discharge that
one antecedent with `tautology`**, which consumes an implication by CONTENT rather than
position.

Also: `specialize` on a `forall`-quantified AXIOM treats the binder as a premise to discharge
("cannot discharge the guard premise") — `apply_at` is the right rule.

**And it needs term args for binders that FOLLOW a premise.** `conjugationIsMultiplicative`
is `forall sigma; invertible(sigma) -> forall f, g; …`, and specializing at `sigma` alone
leaves `f`/`g` unbound — the diagnostic shows the remainder as `forall b1: Fn; forall b2: Fn`,
accurate but easy to misread as a shape mismatch. **Put EVERY term in the parens regardless of
where its binder sits.**

Two more citation shapes, a cycle each:

- **Inside a `case` arm, the arm label names a SUBPROOF.** `[using tautology <arm-label>]`
  errors ("names a subproof; a step reference is required") — restate the assumption first
  with `[by hypothesis <arm-label>]`.
- **A schema citing a schema instantiates the inner one AT ITS OWN PARAMETER:**
  `[using instantiation innerSchema((fun g: Fn => inQ(g))) refs]`.

## 20. An admitted `specialize` SHRINKS the proof `--fast` examines

`--fast` passed a lemma that strict rejected with `simplify: normal forms differ` — even
though `simplify` KEEPS its decision under `--fast`. It didn't fail because `--fast` never
REACHED it: the enclosing `specialize` is admitted on "a head is present", so the steps
underneath were never demanded.

**The general rule, which I got wrong twice in one turn:** it is NOT that `specialize` is
uniquely able to admit what strict refutes — per `design/acceleration.md`'s table every word
can, and the shared mechanism is WHAT A NAME DENOTES. What is special is narrower:
`specialize` is the one word whose admit drops the claim-vs-instance match, and therefore the
one whose admit reduces the amount of proof under examination. **A `--fast` green over a proof
containing a `specialize` says strictly less than a `--fast` green elsewhere.**

## 21. `tautology` sees ATOMS, not content

Documented, still costs rounds. `e = ONE` plus `ONE | ONE` does NOT give `e | ONE` — an
equation and a predicate are unrelated atoms. `power(g,m) = g` plus `g != E` does not give
`power(g,m) != E`. The countermodel names the atoms it set independently, which is the tell.
Fix: do the non-propositional step yourself, then let `tautology` close it.

An `iff` axiom likewise needs explicit elimination before either direction is usable.

## 21b. `tautology` cannot push NEGATION THROUGH A QUANTIFIER — CLOSED by `quantifier_negation`

A `forall` is ONE ATOM to `tautology`, so `not (forall x; P(x))` and `exists x; not P(x)` are
two unrelated atoms and neither yields the other. Same for `not (exists x; P(x))` versus
`forall x; not P(x)`. This is NOT entry 21's "atoms are unrelated" — there the two atoms were
genuinely different propositions and the user owed a real step. Here they are classically
EQUIVALENT, the equivalence is the only thing wanted, and nothing in the language supplies it:
the 26 kernel primitives have no quantifier-negation rule, and no accelerant covers it.

Measured 2026-12-03 building `std/real/bolzano-weierstrass.b4m`. Unfolding "n is not a peak"
(`not (forall m; n <= m -> s_m <= s_n)`) into the usable "some later entry is strictly larger"
(`exists m; n <= m and s_n < s_m`) read as one `tautology` step and is not one:

```
tautology: not a propositional consequence; countermodel:
  forall m: Nat; (lessThan(n, m) or n = m) -> (… ) := false,
  exists m: Nat; not ((lessThan(n, m) or n = m) -> (…)) := false
```

Both set to false independently — the countermodel tell from entry 21, but with a different
cause and a much more expensive fix.

**The workaround, ~50 lines per use.** Assume the negation of the target existential; derive
the universal by `generalize` over a `fix`, proving each instance by a NESTED contradiction
(assume the instance fails, exhibit it as the missing witness, contradict the assumption);
then `both` that universal against the hypothesis's negated universal and `tautology` the
outer contradiction. Two nested contradiction blocks for one De Morgan step.

**CLOSED 2026-12-03 by the `quantifier_negation` accelerant** (`ddd6b78`). One word covers all
four directions, and the CITED PREMISE's shape picks which — so the unfolding above is one step:

```2b4m
@a-counterexample |
  exists m: Nat; not (lessOrEqual(n, m) -> lessOrEqual(at(s, m), at(s, n)))
  [using quantifier_negation the-peak-fails]
```

The route this entry proposed (a kernel primitive pair, or teaching `tautology` to look under a
binder) is not the route taken. An accelerant is the right layer: the move is decidable from the
premise's shape alone, so the decision is a term-shape match and the certificate is one of four
fixed skeletons — no search, and nothing added to the kernel's 26 rules.

The decision checks BOTH halves (the premise is one of the four shapes, and the goal is the dual
that shape licenses), which makes it total: it never admits a move it could not certify, so
`--fast` and strict refuse identically. See `### TACTIC: quantifier_negation` in GUIDE.md.

`std/quantifier-negation.b4m` is deleted with its examples file: the word subsumes it, and the
five consumer sites across three files each collapsed to one step — dropping two model blocks
and the `Element`-sort indirection they existed to cross.


## 22. `polynomial` is a SCALAR-layer tactic

It binds `add`/`mul`/`ZERO`/`succ` by WELL-KNOWN NAME, so over a polynomial carrier whose
operations are `addP`/`mulP` it reports `the goal has no add/mul structure`. Confirmed across
the corpus: every `using polynomial(...)` sits over the COEFFICIENT ring.

Easy to misread as "broken here", because the goal plainly IS a ring identity. **Corollary
worth planning around:** a new polynomial layer must state its own
distributivity/identity/negation lemmas, since no tactic will supply them.

**IDEA, PARKED (user, 2026-11-25): let `polynomial` synthesize OVER A MODEL.** Better than the
operation-name mapping this entry's neighbours have floated, because a `model` already carries
the DISCHARGE that its mapping is sound — `polynomial(model(M))` would read the ring structure
through M's own `:` map, so a misbound operator is a model error caught where models are
checked, not a tactic that silently normalizes nonsense. The name-mapping alternative has
nothing behind it but the certificate.

Not scoped. The open questions are whether the tactic's canonical expansion can run in the
source theory and transfer, or must run in the target; and how it interacts with the `--fast`
trust boundary, where `model` already drops the per-axiom obligation-coverage check.

**IT ALSO ASSUMES COMMUTATIVE MULTIPLICATION, with no way to ask for less (user, 2026-11-29).**
`pushTriple` (`src/Accelerants/polycanon.zig:386`) pushes the assoc/comm/swap triple for BOTH
`add` and `mul` unconditionally, so `mulIsCommutative` must resolve by bare name or the step
fails with `cites 'mulIsCommutative', which is not in scope here`. That is correct behaviour —
sorting a monomial's factors is exactly what needs commutativity — but it means the tactic is
unusable over a ring that does not assume it. Hit while building `std/ring/ordering.b4m`, where
`std/ring.b4m` is deliberately a general (possibly non-commutative) ring.

**SUGGESTION: a "don't assume commutativity" option**, either as a flag on `polynomial` or as a
separate tactic word. The non-commutative normal form is the standard one for a free algebra
`R⟨x₁…xₙ⟩`: distribute, keep each monomial's factor ORDER fixed (monomials are words, not
multisets), sort the SUM by a word order, collect like words. Same algorithm minus the
sort-the-factors step, equally decidable, and strictly sound — anything it proves is also true
commutatively.

Worth knowing before scoping it: its useful range is NARROWER than the commutative tactic's,
because the headline nonlinear identities are not theorems without commutativity.
`(a+b)² = a² + 2ab + b²` is false in general — it is `a² + ab + ba + b²`, and the middle terms
do not collect. So the option would mostly earn its keep on distributivity and
inverse bookkeeping, which is linear in each variable.

In the instance that prompted this, the two failing steps did not need polynomial reasoning at
all — `(b + (-a))·c = b·c + -(a·c)` is right-distributivity plus `mulNegLeft`, and
`(bc + -(ac)) + ac = bc` is additive cancellation — so reaching for the tactic was the mistake
and the diagnostic caught it. The option is still worth having for matrix or group rings, where
`AB != BA` is load-bearing and the bookkeeping gets deep enough that hand steps stop being
reasonable.

**AND IT BITES WHEN MOVING A PROOF DOWN A LAYER, measured 2026-11-25.** Porting
`theNegationIsTheMinusOneScaling` from ℚ[x] to the ring layer: ℚ[x] closed `(-1)·x = -x` with
one `[using polynomial(rational)]` step, and there is no `polynomial(ring)` over an abstract
`R`, so the generic proof spends two explicit steps instead (`ring.mulNegLeft`, then
`mulOneLeftR`). Small in this instance — but it means a genericization estimate cannot assume
a tactic step ports as a tactic step. Budget explicit algebra for every scalar-tactic step in
the proof being moved.

**`power` IS AN OPAQUE ATOM TO IT, even at a literal exponent (user, 2026-12-04).** The tactic
canonicalizes to sorted sums of sorted monomials over `add`/`mul` (plus `sub`/`neg` in a ring),
and `power` is simply not in that vocabulary — so `power(x, 2) = mul(x, x)` does not certify:

    polynomial: sides expand differently: 'power(x, succ(succ(ZERO)))' vs 'mul(x, x)'

This is worth fixing rather than working around, because `power` IS in the base vocabulary of
the files that want the tactic — ℕ, ℤ, ℚ, ℝ, ℂ and the field/polynomial layers all declare or
alias it (see the exponent convention in `.claude/rules/std-guide.md`), so a goal mixing
`power` with `mul` is ordinary, not exotic. The shape of the fix is small: at a NUMERAL
exponent, expand `power(t, n)` into `n` copies of `t` in the monomial before sorting — the same
move the tactic already makes for numeral COEFFICIENTS, where a `succ`-tower expands into
repeated addition. A symbolic exponent stays opaque, as it must.

**WANTED (user, 2026-12-04): `polynomial` should DETECT `power(...)` and do the right thing.**
Deferred rather than declined — not built when found, but it is a gap in the tactic, not a
rule about how to write proofs. Until it lands, read the diagnostic correctly: the goal is a
ring identity, the tactic is right to decline, and what is missing is the tactic's vocabulary
rather than anything in the proof.

## 23. Smaller language facts, each of which cost a round

- **A step cannot carry its own `proof … qed`.** An inner universal needing its own induction
  must be its own TOP-LEVEL theorem. The error points at the step, so it reads as a syntax
  slip rather than "this wants to be a lemma". (Hit twice in one session; and the parser's
  recovery then swallows the NEXT declaration, so the cascade is confusing.)
- **`or` is LEFT-associative** — trichotomy is `(k<0 or k=0) or 0<k`, and a `case` split must
  nest accordingly. Cost two rounds in two files.
- **`case` is a step's JUSTIFICATION, not a step of its own.**
- **A definition-block clause is UNIVERSALLY QUANTIFIED.**
- **`unpack` is `unpack v: Sort from step`**, not `unpack step as v`.
- **A nullary `oper` takes no parens; a nullary `pred` does.**
- **`import(X) law` yields the whole UNIVERSAL**, so every use at concrete arguments needs a
  `specialize` on top. Easy to forget because the citation reads like the instance.
- **Associativity orientation:** `mulIsAssociative` gives `(ab)c = a(bc)`; half of uses want
  the mirror and need `symmetry`. Cheap individually, frequent in aggregate.
- **A theorem's TERM arguments and HYPOTHESES are separate lists**, and the error is oblique.
- **A model-transferred theorem keeps the SOURCE's binder order.** Read the source statement;
  do not guess. (The diagnostic is good, once read as "your ref landed in the wrong slot".)
- **Two same-named sorts from different origins print identically** (`expected sort 'Fn', got
  'Fn'`) — path canonicalization decides identity, so import everything the same way.
- **`--axioms` lists an axiom per ORIGIN**, which reads like a bug and is not.
- **`at` has the same spelling for Seq and Points**, and it bit three times.
- **`Element` is an UNCONSTRAINED sort**, so "there are at least five points" has no
  expression.
- **Lemma-name guessing still fails**: `lessThanSucc` (really `lessThanSelf`),
  `nothingBelowZero` (`notLessThanZero`), `succReflectsLessThan` (`succReflectsOrder`).
  Grep the statement SHAPE, never the name you'd expect.
- **ℚ gaps:** no cancellation lemma (`field/units.b4m`'s is over `Nonzero`); has
  `addSuccLeft` but no `addSuccRight`.
- **Right-hand companions go missing in pairs** — `polyAddNegRight`, `polyAddZeroRight`,
  `polyMulDistributesOverAddRight` all absent while every LEFT form existed; ℤ_n has
  `addInverseLeft` and no right form (the affine proof derives it inline in three steps,
  though `addCommutes` and `addIdentityRight` both exist). Each is two lines from its left
  twin plus commutativity. When a layer is built to satisfy one consumer's left-handed
  proofs, the right forms never get written — add both while the file is open.
- **A schema cannot recurse on its own argument**, and the growing-term form HANGS.
- **A test-harness failure message ECHOES the expected output.** Twice I read those lines as
  program output and hunted a nondeterminism bug that did not exist.
- **`assoc` CANNOT INSERT A CANCELLING PAIR.** Both of Judson's Second-Isomorphism
  regroupings insert `h h^-1`, so the sides are NOT equal by associativity alone — `assoc`
  right-nests both and compares; it cannot invent the pair. Each needs the cancellation
  written out (flatten, regroup, cancel, absorb the identity).
- **A `define` ALIAS NEEDS ITS PARAMETER.** `define inImage = homomorphism.inImage` fails
  with "expects 0 arguments, got 1"; write `define inImage(x) = homomorphism.inImage(x)`.
- **A TRANSFERRED AXIOM MAY ARRIVE IN THE OPPOSITE ORIENTATION.** `opGAssoc` through a model
  gave the associativity reversed from the source axiom, so regrouping needed a `symmetry`.
  Check the orientation rather than assuming it.
- **A lemma may live off the transfer path.** `inverseIdentity` is in
  `std/group/sequence.b4m` and `std/group/factor.b4m`, not `std/group.b4m`, so it is NOT on
  a model's transfer path — a local model of `std/group.b4m` at the target's symbols is the
  route. (Re-probed: still two copies, neither in the parent, which is also an instance of
  entry 3.)
- **Normality ORIENTATION.** std states it `inN(n) -> inN(g n g^-1)`; Judson writes
  `h^-1 n h`, which is the axiom at `g = h^-1`, so reaching his form needs an
  `invInvolution` rewrite.

## 23c. A REFINED BINDER and a REFINED RESULT cannot both be used in one law

The blocker for making `std/function-pairs` canonical. Two documented, individually correct
rules collide:

- a refined BINDER desugars to a carrier-sorted variable plus a guard ANTECEDENT
  (`tests/cases/sorts/predicated_sort_binders.b4m`), so `forall s, r: SelfMap; … = …`
  elaborates to `isFunctionSelf(s) -> isFunctionSelf(r) -> … = …`;
- `simplify` and `rewrite` require an EQUATION, and reject that implication
  ("'composeApply' is not an equation").

Measured on the re-root (`sort Fn = function_hom.SelfMap`): **46 of 86 errors** are that, across
13 files, almost all in `std/permutation/*`. Stating the laws over the CARRIER instead removes
them and produces 45 `simplify: normal forms differ` in exchange — the rule no longer applies to
a `SelfMap`-valued term — so the two framings trade one failure class for another.

**What does NOT fix it** (each tried, in a throwaway worktree, and discarded):

- carrier-sorted binders on the pointwise laws — the trade above.
- a second `SelfMap`-valued composition symbol beside the relation-valued one — errors then
  appear in BOTH sort directions, since the two symbols need relating.
- the `apply_at` carrier fix below. It is a REAL fix (its own entry) and removed the 22 sort
  mismatches, but the equation-vs-implication count was unchanged.

**TWO OF THREE OBSTACLES FIXED** (2026-11-27, `common.zig` ungate + `rewrite.termSort`
carrier lowering). The re-root's 46 "not an equation" errors are gone; the error class moved
to the third obstacle below, which is gated as a failing fixture
(`tests/cases/sorts/simplify_refined_result_arg.b4m`). Re-measured: 45 of 86 are now that.

**THE THIRD OBSTACLE — the DISCHARGE, not yet built.** `EqCert.emitInstance` opens the rule
one binder at a time and STRIPS the guard each opening leaks, claiming the stripped form. The
kernel's `apply_at` derives the UNSTRIPPED form, so the claim mismatches. Under a model the
instance ProveTask discharged the leaked guard and the stripped claim matched; in the universe
nothing does.

Claiming the raw form instead does NOT work — probed: the next `apply_at` cannot open an
implication. So each leaked guard must be discharged INLINE as it is opened, by modus ponens
against a step proving it.

**THE TARGET SHAPE IS VERIFIED** (hand-written and checked, 2026-11-27): the closure fact
arrives as an ANTECEDENT of the synthetic, and each opening is an `apply_at` / `modus_ponens`
PAIR rather than a strip:

```2b4m
theorem handCert: forall i, j: Pt;
  isFn(tr(i, j)) -> app(cmp(tr(i,j), tr(i,j)), i) = app(tr(i,j), app(tr(i,j), i))
…
@e1 | isFn(tr(i,j)) -> forall b1: Rel; …   [by apply_at(tr(i, j)) law]
@m1 | forall b1: Rel; …                     [by modus_ponens e1 g]
```

So the work is two-sided and both halves are located:
- `EqCert.emitInstance` emits `apply_at` + `modus_ponens` per leaked guard instead of
  stripping (it has `b.interner`, so it can see which witnesses carry a refined result sort);
- `common.buildSimplify` adds those WITNESS guards to the list it already passes to
  `paramGuards`/`wrapParamGuards`, so `withGuardPremises` discharges them at the call site —
  the same route the abstracted-param guards already take.

**Why the kernel is NOT the place:** no justification rule asserts a predicate from a term's
declared sort, and adding one would put a refinement typing rule inside the trusted core. The
20 rules stay as they are; the closure fact is an obligation the ELABORATOR supplies.

**DONE** (`e49b001`): the cert now claims what the kernel derives and discharges each leaked
guard by modus ponens against a synthetic antecedent, which `withGuardPremises` discharges at
the call site. Both negative controls still reject and now name the undischargeable guard
rather than a claim mismatch. `witness_guards = null` keeps the legacy strip for the model path.

## 23d. RESOLVED — an operation whose closure must be CITED returns the UNREFINED sort

Not an engine gap. The system should not invent axioms, and it does not have to: the shape was
wrong, not the machinery.

**The problem.** `oper tr(u, v) => Map` (a REFINED result, `Map = Rel where isFn`) makes
`isFn(tr(i, j))` true BY DECLARATION. `Elab.applyResolved` teaches it into `known` at block 0
so an obligation can be satisfied by LOOKUP during elaboration. But `dischargeGoal` must
produce an actual proof STEP, every step needs a `kernel.Justification`, and no rule asserts a
predicate from a term's declared sort — probed: `theorem t: forall i, j; isFn(tr(i, j))` is
unprovable. So the fact is known and UNCITABLE, and a guard antecedent mentioning it cannot be
discharged.

**The resolution, measured.** Declare the operation at the UNREFINED sort and state its closure
as an ordinary fact:

```2b4m
oper tr(u: Pt, v: Pt) => Rel                    // not => Map
axiom trIsFn: forall u, v: Pt; isFn(tr(u, v))   // or a THEOREM, where it is provable
…
@tr-is-fn | isFn(tr(i, j))  [using specialize trIsFn(i, j)]
@c | app(cmp(tr(i,j), tr(i,j)), i) = …  [using simplify cmpApp]   // discharges from the step
```

Checked end to end: `dischargeGoal` finds the proved STEP and the rewrite goes through. No new
axiom is invented by the system — the author states what they are claiming, which is the point.

**The rule this gives:** a refined RESULT sort is for terms whose closure is only ever needed
for TYPING (`subCombine(a: Sub, b: Sub) => Sub` feeding another `Sub` parameter — the
`predicated_sort_closure.b4m` case, which works). When the closure fact must be CITED — fed to
a guard, a rewrite rule's binder, an accelerant — the operation returns the unrefined sort and
the fact is stated. `std/set/finite.b4m`'s `swap(u, v) => Fn` is already the second shape:
`Fn` is unrefined and `std/permutation/*` proves `invertible(swap(…))` where it needs it.

**What this means for the `function.b4m` re-root:** `Fn` should alias the UNREFINED
`SelfRelation`, not the refined `SelfMap`. That was the framing measured at 169 errors against
the refined one's 212 — and the 130 obligations that made it look worse were mostly the three
engine defects since fixed (`5def6ea`, `025f166`, `e72e876`, `b6f634a`, `1c906e0`, `e49b001`).
Worth re-measuring before choosing again.

## 23e. The re-root's REAL cost is relativization, and a total `apply` is not a way out

Measured 2026-11-27, with `Fn` aliased to the UNREFINED `SelfRelation` per 23d and all six
engine fixes in place.

| `applyMap` | errors | verdict |
|---|---|---|
| guarded `requires isFunctionSelf(f)` | **169** | sound; every one is `isFunctionSelf(…)` owed on a bound variable or composite |
| total | **1** (`--library` wanting 4 closure axioms exercised) | **UNSOUND — do not use** |

The total variant is not an option, and the reason is worth stating because the 1-vs-169 gap
is otherwise tempting. `std/function.b4m`'s `apply` has always been total, legitimately: `Fn`
was OPAQUE, so every `Fn` WAS a function and there was no junk case. Alias `Fn` to the carrier
and a non-function relation becomes writable, so a total `apply` invents a value where the
mathematics has none. Probed directly — `forall r: SelfRelation; applyMap(r, a) = applyMap(r, a)`
checks clean, which is exactly the junk term the no-totalization rule exists to forbid.

So the honest choice is the 169, and they are not engine defects: they are the relativization
a guarded operation genuinely owes. `std/set/finite.b4m` (45) and `std/permutation/dihedral.b4m`
(26) carry the most. Each is an `isFunctionSelf` the proof must supply — from a binder, a
closure fact, or a `fix` guard — which is ordinary authoring, not a blocker.

**Why the refined `SelfMap` framing is not the escape either:** it absorbs the guard into sort
membership (that is what refined sorts are for), but then the pointwise laws cannot be stated
as bare equations, which is 23c. The two framings trade relativization against rule shape.

**THE 169 UNDERSTATE IT — measured by attempting the smallest file.** The errors are where a
proof STEP owes a guard; the real work is that each affected THEOREM's STATEMENT changes. With
`Fn` unrefined, `theorem composeIdentityLeft: forall f: Fn; compose(identityFn, f) = f`
quantifies over non-functions, where its `apply`-based proof has no content — so the statement
becomes `forall f: Fn; isFunction(f) -> …` and the proof gains an `assume`/`discharge` nesting
plus a closure derivation for every composite it writes. Converting ONE such theorem touched
its statement, its binder structure and three steps.

Counted across the ten affected files: **194 theorem statements quantify over a bare `Fn` or
`Perm`**, out of 530 theorems total. That is the actual scope — not 169 step repairs but ~194
statement-and-proof conversions, each of which must also be checked for whether the
unrestricted claim is still TRUE (relational composition is associative for all relations, so
`composeAssoc` needs no hypothesis; `composeIdentityLeft` via `apply` does).

**One design error found and worth keeping:** my first attempt declared `composeMap`/
`identityMap` as a SECOND pair of symbols beside the relational `composeSelf`/`identitySelf`,
never tied to them — so nothing could prove associativity, because the symbol with the
relational characterisation was not the one `Fn` aliased. Aliasing `compose` directly to
`composeSelf` fixed that and made every remaining obligation a COMPOSITE closure fact, which
`composeOfFunctionsIsAFunction` discharges. Uniformly dischargeable, just numerous.

**ATTEMPTED, AND THE IDIOM IS SETTLED** (2026-11-27). Work parked at
`drafts/reroot-function-wip.patch` — the carrier surface, `std/function.b4m` re-rooted, and
`composeAssoc` converted as the reference case. Not on `main`: the pre-commit hook correctly
refuses a red `std`, and it should stay refusing.

What the reference conversion settled, each learned by getting it wrong first:

- hypotheses go on the STATEMENT, and must be threaded through every outer `generalize` —
  three restatements for a three-binder theorem, not just the conclusion.
- every composite the proof writes needs its own closure derivation, INCLUDING the triple
  composites `funcExtensionality` applies `apply` to (`compose(compose(h, g), f)`), which is
  easy to miss because they appear only in the extensionality cite.
- premises go in the CARRIER's antecedent order. `composeOfFunctionsIsAFunction` is stated
  `isFunctionSelf(r) -> isFunctionSelf(s) -> …` — r before s — so a cite at `(h, g)` passes
  `g`'s guard first. Getting this backwards reads as a premise mismatch, not an order error.
- `applyMap` collapses into `applySelf`: once `Fn` is the unrefined carrier the two
  declarations are identical, and `applyMap` existed only to be unguarded on the refined sort.

Cost of the reference case: **67 lines for one theorem.**

**AND IT COMPOUNDS, which the 169 did not show.** Guarding `composeAssoc` pushed the branch
total 169 → 177: each converted theorem hands its hypotheses to every consumer. Measured
**154 citation sites** of `composeAssoc`/`composeIdentityLeft`/`composeIdentityRight`/
`funcExtensionality` across **27 files**, on top of the 194 statement conversions. So the error
count RISES through the middle of the project and only falls at the end — which means the
usual "keep the gate green at each commit" discipline cannot apply, and the whole conversion
has to land as one branch.

**What this means:** the re-root is sound and reachable, and it is a ~194-theorem conversion —
a project, not a session. The right shape is one file at a time with `std --library` green at
each commit, starting from `std/function/invertible.b4m` (12 theorems) to settle the idiom, then
`std/set/finite.b4m` and the permutation family. Every statement that gains an `isFunction`
hypothesis is a claim the corpus was previously making WITHOUT it, which is the soundness
argument for doing it at all.

## 23b. A DEFINITION BLOCK cannot have a QUANTIFIED body

A definition block's clause may not introduce its own binders. The body sees only the head's
parameters, so any `forall`/`exists` inside it fails sort inference:

```2b4m
sort Thing   sort Other   pred rel(t: Thing, o: Other)
pred single(t: Thing):
  single(t) iff (forall o, p: Other; rel(t, o) -> rel(t, p) -> o = p).
// error: cannot infer the sort of 'o': it fills no argument of a declared symbol in this clause
```

The sort IS written on the binder; the elaborator does not consult it. Fixture:
`tests/cases/definition/quantified_body.b4m`.

**It is the definition block, not the formula.** The IDENTICAL formula as a plain declaration
plus an `iff` axiom checks fine. Isolated with locally declared sorts and no imports, so it is
neither an alias nor a cross-file issue — my first two hypotheses (alias hides argument sorts;
imported sort unavailable) were both WRONG, and the qualified-name and local-sort variants
falsified them.

**Consequence for authoring.** The style guide's "prefer a DEFINITION BLOCK over a declaration
plus a separately-named axiom" cannot be followed for any predicate whose meaning quantifies —
`singleValued`, `totalOn`, `injective`-style conditions. Those must stay the long form, which
also costs the invented name the definition block exists to avoid (`singleValuedMeaning`).
`std/function-pairs.b4m` hit this on its first two predicates.

---

## 23f. `arithmetic` DECIDES linear ℝ goals but can certify none of them — MEASURED

Hit 2026-12-03 closing the Extreme Value Theorem. A goal over ℝ mixing `div` with the order:

```
arithmetic: 'div(sub(top, v), TWO)' is outside linear arithmetic
```

I read that as "`arithmetic` is pure-ℤ, so it cannot help over ℝ" and hand-rolled the proof.
**The user doubts that reading, and it is NOT verified** — the probe above only shows `div` is
outside the LINEAR fragment, which would be true over any carrier. The engine is documented as
SORT-AGNOSTIC (memory `arithmetic-pure-integer-engine`: variables range over ℤ, nonnegativity
is theory-supplied via a well-known `nonneg` pred, no sort filter) — so a LINEAR goal over ℝ
may well be in reach, and the real limit here might be division alone.

**ANSWERED 2026-12-03, same session.** Probe 1 ran exactly as written — a purely linear ℝ goal,
no `div`:

```2b4m
theorem addPreservesOrder: forall a, b, c: Real;
  lessThan(a, b) -> lessThan(real.add(a, c), real.add(b, c))
  [using arithmetic(real)]
```

- **`--fast`: PASSES.** The decision accepts it, so the engine really is sort-agnostic and a
  linear ℝ goal IS in the fragment. The user's doubt was right; my "pure-ℤ, cannot help over ℝ"
  reading was wrong.
- **strict: FAILS**, and not on the fragment — on the CERTIFIERS. All four decline by shape:

```
'arithmetic' is valid but no certifier could prove it here:
  - equation/order/exists: form not in certification scope
  - mixed-skeleton: form not in certification scope
  - farkas: form not in certification scope
  - cooper: form not in certification scope
```

**So the limit is neither the carrier nor `div`** — it is that no certifier handles an ORDER goal
over a non-ℕ/ℤ carrier. `div` was a red herring: the same decline appears with `div` nowhere in
sight.

**Consequence for the corpus:** `arithmetic` is unusable over ℝ in strict mode, which is the only
mode that counts, so the hand-rolled ℝ order lemmas are NOT redundant after all — they are the
only route. The grep finding no `using arithmetic` under `std/real/` was the first kind of
suggestive, not the second.

**What would close the gap:** a certifier for linear order goals over an ordered field, emitting
the field's own order axioms (`lessThanAddBoth`, `lessThanSubRight`, transitivity) the way
`farkas` emits ℤ's. The decision already says which goals it would serve.

**Why it matters:** several ℝ order-arithmetic steps in `std/real/continuity/extreme-value.b4m`
were written by hand (shift, rejoin, regroup, fold) that a working `arithmetic` would close in
one step each. If (1) passes, that is a large simplification available across the analytic
layer, and the ~8 hand-rolled order lemmas added this session are candidates to collapse.

# PART 4 — WHAT WORKED (process, kept because it was learned expensively)

## 24. READ THE SOURCE BEFORE SCOPING

Chapter 10's central lesson, learned three times in one chapter. A "we lack the machinery"
note is a claim about the SOURCE's proof, not about the tool — and it DECAYS. One such entry
claimed Judson's parity lemma needs induction over a non-ℕ well-founded order and stood for a
year; **both halves were wrong.** His proof is TWO NESTED ORDINARY INDUCTIONS, and both were
already in the library. Now proved: 57 theorems, hole-free.

## 25. Reason from a PROBE, not from the shape of a declaration

The root cause running through several wrong turns. Each was settled in minutes by a scratch
file, an `--axioms` run, or a `std.debug.print`. The corpus has cheap instruments; the failure
is not reaching for them before forming a view.

Worked examples: `theSubject` was declared a blocker and is actually a model PARAMETER (an
uninterpreted `func` with no defining axiom is as good as a parameter, because `model` is
exactly the mechanism for fixing parameters — the two-model probe takes minutes);
`polynomial` was assumed unable to do something it does; four claims that std lacked things
it has.

## 26. DECLARE, THEN MODEL — it costs almost nothing

`isomorphism.b4m` declares G and H with three axioms each, then two `model` blocks make both
real groups, so right identity, right inverse, cancellation and identity-uniqueness all
transfer instead of being re-proved twice. Six axioms of boilerplate for two full corpora.

Lagrange generalizes to ANY subgroup the same way: `inSubgroup` is a model source. And
**a fixed const/pred + axioms section IS a model source**, indistinguishable from dead code
until some fixture demonstrates the model.

## 26b. A coset is its MEMBERSHIP PREDICATE, and the source's equalities survive that

There is no sort of subsets of a group, so §10.1's `gN = Ng` is extensional agreement of two
predicates and `aN = bN` is `inSubgroup(a⁻¹b)`. **Both are exactly how Judson USES them** — he
never needs the coset as an object, only membership and equality — so the transliteration is
faithful rather than a workaround.

The general move: when the missing object is only ever USED through a predicate, the predicate
IS the encoding, and checking that against the source's usage is what tells you so.

## 27. Prove algebra at the layer that owns it, then transfer

ℚ[x]'s negation algebra was rebuilt generically at `ring_poly`; F[x] then paid SEVEN one-line
transfers instead of seven inductions. **Check the layer below before inducting** — ℚ[x]
hand-proved four negation theorems (305 lines) that an existing, already-complete model could
have transferred.

The cost of a missing generic theorem is not "it gets proved twice" — it is that the second
proof lands at the WRONG LAYER, by induction, and the next carrier faces the same choice. The
check is one `--axioms` call plus a grep of the layer below.

**And generic-vs-specific is decided by what a proof CITES, not what its statement mentions.**
Five ℚ[x] theorems full of `rational.mul` rest on zero field axioms — ring theorems wearing
ℚ's vocabulary. Conversely one that STATES a domain fact rests on `recipMulRight`. Naming
reveals neither direction; `--axioms` reveals both.

## 28. A conclusion that is TRUE but HARMLESS is the hardest defect to see

A theorem whose conclusion follows from fewer hypotheses than it lists checks green forever,
and the name usually claims more than the statement. Seen three times in one chapter.

**The checker verifies the steps prove the stated formula. It cannot tell you the formula is
weaker than you meant, or that the name oversells it.** Three tools do: the **dead-step
lint** (unused hypotheses are the loudest signal), **`--axioms`** (two independent constants
where one was intended shows as two axioms), and **asking what the conclusion rules out**
before naming it.

## 28b. A HYPOTHESIS NOTHING CAN DISCHARGE checks green, and the gates cannot see it

Entry 28's dual. There the CONCLUSION was weaker than meant; here a HYPOTHESIS is stronger
than anything upstream can supply, so the theorem is true, provable, green — and unusable by
the consumer it was written for.

**`--library` is structurally blind to this.** An unreachable hypothesis makes the theorem
vacuously fine to prove and fine to check; the dead-step lint only fires on a hypothesis the
PROOF ignores, not on one the CALLER cannot produce. `--axioms` sees nothing either, since the
assumption set is unchanged.

Hit THREE TIMES in one session (2026-12-03, the Extreme Value Theorem), each a different
shape:

1. **A REPRESENTATION mismatch.** `bisectLeft`/`bisectRight` are `oper`s on the stage index;
   `std/real/nested.b4m` wants `Seq`. Caught before writing the consumer; cost two
   `sequenceFromSpec` instantiations.
2. **AN UNSATISFIABLE hypothesis, introduced by a local fix.** Making a narrowness bound strict
   to satisfy a `specialize` arity turned `hi - lo <= d` into `hi - lo < d` FOR ALL positive
   `d` — true only of a degenerate interval. The theorem was committed green before the defect
   was found.
3. **AN UNDISCHARGEABLE one.** Two bisection lemmas asked for LEASTNESS over the current stage;
   the assembly has leastness over `[a, b]`, and it does not descend to subintervals. Also
   committed green first.

**THE DISCIPLINE: before writing a theorem's consumer, ask of every hypothesis "what upstream
fact produces this?"** and answer with a named theorem, not a plausible-sounding sentence. Each
of the three above took about a minute to spot that way and a long edit to repair afterwards.

**The one gate that helps, indirectly:** once the proof body is rewritten WITHOUT the suspect
hypothesis, the dead-step lint flags its restatements as unused — which distinguishes "spurious"
from "merely awkward". That is a confirmation step, not a detection one; the proof has to be
rewritten first on suspicion.

**A corollary on method:** repairing one of these means editing a hypothesis out of every
restatement in a nested proof (7 and 9 sites in the two cases above, each at a different
indent). A scripted replacement broke the file and was reverted; doing it by hand, targeting
each site by its exact indentation, worked. For a long proof this is hand work.

## 29. A predicate whose conjuncts are each provable can still be UNREACHABLE

Because the HYPOTHESES of the proving theorems do not match the CONCLUSIONS of the producing
ones. Counting conjuncts measures nothing. **The composition audit — matching each theorem's
demanded premises against what the chain supplies — is the only thing that found any of
these, and it found one every time it was run.**

One still open: the descent step gives `lessThan(ZERO, e)` (POSITIVE only) and unbounded
divisibility, while coprimality needs all integer `e` (negative and zero matter, since `-1`
divides `ONE`) and a BOUNDED range.

Related reusable shape: **when a producer reports a BOUNDED fact and a consumer wants the
UNBOUNDED one, the missing premise is a DEGREE BOUND**, and it usually already exists in the
producer's own equation rather than needing a new axiom.

## 30. Top-down with `hole` pays for itself — and a `hole` cannot be stubbed mid-proof

The block decomposition and the parity lemma both came out of stating the endpoint first. And
because `hole` is a top-level declaration only, a gap must be its own NAMED hole with a fully
written statement — which forces a better factoring than stubbing mid-proof would.

## 31. `--library` is real pressure, not ceremony

The first draft of `isomorphism.b4m` reasoned entirely in H, so G's structure was declared but
idle and `check --library` failed with "2 unused axiom(s)". Adding Cayley's Theorem fixed it
GENUINELY rather than with a token example. The gate turned "I should probably do Cayley" into
"the library is inconsistent until I do".

Chapter 11 hit it three more times, each a real design problem rather than a formality:

1. `homomorphism.b4m`'s `opGAssoc` unused — the file was treating G as a SET WITH A MAP
   rather than as a group, and `GIsAGroup` was declared and never cited. Fixed by proving
   kernel-trivial-iff-injective, which actually consumes G's group structure.
2. `factor.b4m` with ALL FOUR of N's axioms unused — `clsCongruent` and `opQHom` already
   encoded that N is normal, so the lifted laws never cited N's structure. The gate was
   saying N was decorative. Fixed by proving, FROM N's axioms, what the posited ones require.
3. `correspondence.b4m` with three unused — each became a real theorem.

**The pattern: an unused axiom in a theory file means the theory is assuming structure it
does not use, which is nearly always a MISSING THEOREM rather than a spurious axiom.**

## 32. An ASSUMED axiom is never exercised by a proof

Check it against the DEGENERATE instances of every define it quantifies over. The trivial
transposition `(a a) = id` made an assumed parity lemma yield `2 | 1`, and everything
downstream was vacuously "proved". `--axioms` shows what is assumed; **nothing shows what is
inconsistent.**

## 33. Judson's route is not always cheapest — but prove that before diverging

§17.2's uniqueness step wanted degree ADDITIVITY; mutual divisibility was cheaper and
`twoGcdsDivideEachOther` already supplied it. The discipline that makes this legitimate: the
aata rule allows a divergent proof structure, noted in a `>` aside. The divergence gets
WRITTEN DOWN with its reason, not silently substituted.

## 34. Measurement hygiene

- **A counting measurement must EXCLUDE what you are about to delete.**
- **Before strengthening what feeds a proof, grep what the proof CONSUMES.**
- **Probe whether an accelerant already does it** before writing a helper.
- **Verify computationally first**, then look for the statement that drops the structure.
- **A generator should be demand-driven**, and precompute its table before branching. (I
  started a Python emitter four times and deleted it three.)
- **Cite a theorem by CONTENT, not by a derived number** — PreTeXt auto-numbers, so counting
  blocks in the XML is unreliable.

## 34b. A `Schema{hash}` is decoded by RE-RUNNING, not by recomputing the hash

`2b4m query instance <file> <hash> [theorem]` decodes a schema-instance hash from a log, and
`--trace-facts` expands the preimage inline beneath the hash in the run that minted it. Built
2026-11-25; the plan that designed them is retired.

**The design lesson.** The plan proposed enumerating candidate instantiations and RECOMPUTING
each hash to find a match. The implementation instead re-runs the check and matches the name the
ENGINE minted — because recomputing means reproducing every `termHash` recipe plus
`freeFvarParams`' parameter extension, `hashEntity`'s reserved-slot rule, and the
`args`/`args_source` asymmetry, each a way to compute a different number and report "no match"
on a hash that does decode. Matching the engine's own output makes the hashing correct by
construction, and all four of those hazards stay the engine's business. Cost is one check per
query: 0.94s on the 10,115-line `std/field/polynomial.b4m`.

**ACCELERANT HASHES ARE NOT REPRODUCIBLE ACROSS RUNS.** The plan asserted reproducibility as the
precondition for decoding at all, and that holds for DECLARED schemas (`instanceHash` hashes
name bytes and `loc`, not allocation-ordered `Index`es). It does NOT hold for accelerant-minted
ones: their inner `termHash` hashes ordinary fvars by NAME (`Schema.zig:126`), and those carry
the prover's `#<n>` disambiguation suffix whose numbering follows the demand schedule — three
runs, three hashes. Stable under `-j1 --sync-io`. So a hash quoted from a parallel run may be
undecodable in principle, not merely unmatched.

## 35. "Nothing cites this" does not mean dead — three distinct ways a dead-theorem sweep
misfires, found doing a corpus-wide audit

Measured 2026-12-03/04. A mechanical "no citation found" scan is NECESSARY but not SUFFICIENT
for deletion. Three separate failure modes, each caught only by reading the file's own prose or
by the FULL corpus check catching a break the sweep's own per-file discipline could not see:

1. **Headline framing.** A theorem the file's own header or a preceding comment names as part
   of "N facts," "both halves," "PAYOFF," or an explicitly-enumerated documented set, even with
   zero citations. `std/real/units.b4m`'s `unitsCancelLeft`/`recipIsUnique` were both labeled
   "PAYOFF: the group corpus on ℝ*" — exactly the point of the model construction above them,
   deleted anyway because nothing happened to cite them yet. Same pattern independently in
   `std/permutation/power.b4m` (`permPowerOne` labeled "PAYOFF: the exponent laws"),
   `std/group/isomorphism.b4m` (`abelianTransfers`, the one half of the header's stated
   "abelian/cyclic structure transfers" promise that was actually proved), and
   `std/group/size.b4m` (all 5 theorems deleted, leaving a file whose header exists entirely to
   state what they prove with zero theorems left).
2. **The library's-own-axiom-exercise theorem.** A theorem whose entire purpose is satisfying
   `--library`'s "every axiom/definition-clause must be exercised" rule — by design nothing else
   will ever cite it, so citation count cannot distinguish it from genuine dead code. Tell:
   comments like "the library's demonstration that this definition says what it should," versus
   headline framing's "this file proves X." Confirmed instances: `std/group.b4m`'s
   `theIdentityIsNotNonzero`, `std/ring/polynomial.b4m`'s `monusFloorsAtZero`.
3. **A bare-name collision hides a REAL cross-file citer from a same-file-only check.** The
   single most reliable signal this session for catching a wrongful deletion was a stale
   `> NB: This theorem exists in std in 'path:line:name'` cross-reference from an `aata/*.md`
   literate translation — it caught the majority of restorations (6+ of the confirmed cases).
   But it is not the ONLY shape: `std/rational/integer-product.b4m` cited
   `std/rational/polynomial.b4m`'s `addRatPolyCoeff` via `[using import(qpoly) addRatPolyCoeff]`,
   invisible to any check scoped to the declaring file alone — only the full `check std
   --library` sweep surfaced it, as `reference not found`.

**A fourth, procedural lesson, costlier than any single misfire:** counting bare OCCURRENCES of
a name (`grep -c`) as a proxy for "has a real citer" is unreliable — a name can appear exactly
twice (declaration + manifest line) and still be dead, or appear exactly twice and have one of
those two be a REAL citation inside a sibling theorem's proof. The only trustworthy test is
reading what surrounds each occurrence, or — cheaper and in the end what actually caught both
misses in this session — running the real `check`, which fails precisely and immediately
(`reference not found: 'evalRatPolyZero'`) when a citer survives a deletion that should not have
happened. **Treat `./2b4m check` as the adjudicator, not a confirmation step** run once at the
end: run it after EVERY file's batch of deletions, not after the whole sweep.

**What this implies for any future sweep, mechanical or by-hand:** before deleting a
zero-citation theorem, check (a) the file's own header for an enumerated/headline promise naming
it, (b) whether its comment reads as a definition-exerciser rather than a deliverable, and (c)
the FULL corpus (not just the declaring file) for both a prose cross-reference and a real
`using import(...)`/`using model(...)` citation. Then run the real checker on the file
immediately — never batch several files' deletions before checking any of them.

**TWO OF THE THREE FAILURE MODES NOW HAVE TOOLS, and the third has a keyword — but the corpus
has not been swept, so this entry stands.**

- **Mode 3 (a hidden cross-file citer) IS SOLVED.** `2b4m query cites <file|dir>` reports every
  citer of an export AT ITS STEP, across the whole corpus in under a second, and sees the
  `using import(...)` and `model` `<-` routes a per-file grep cannot. The fourth procedural
  lesson — that `grep -c` on a name is unreliable — is answered by the same command.
- **Mode 2 (the axiom-exerciser) HAS A REMEDY, APPLIED.** `exercise` is a declaration that a file
  check runs but nothing may cite, so an exerciser declared that way is not indistinguishable from
  dead code. The pre-commit hook refuses an uncited `std` theorem.
- **Mode 1 (headline framing) IS STILL A JUDGEMENT.** No tool can tell "the point of this file"
  from "nothing needed it yet". The resolution is the same keyword applied the other way: cite
  the headline in the theory's `examples.b4m` so it HAS a citer, which is what makes a remaining
  `(uncited)` a real signal.

**Two shape facts.** An accelerant instance is named `specialize{A}{B}` — TWO brace groups,
because the synthetic schema is itself `specialize{A}` and `instanceHash` wraps that; the LAST
group is the instance hash. And which instances exist depends on what the run demanded, so a
hash from `check <file> <thm>` need not appear in a whole-file check — hence the optional
theorem argument, which the no-match message points at.

**One hash can decode to SEVERAL instances** — a universe one and a model-transferred one, the
latter printing its source-space arguments too. Reporting one side would mislead, which is what
the plan warned about and is now visible rather than theoretical.

## 34c. Check-time scaling, and why a Lean line-count UNDER-estimates

Measured 2026-11-26: `std --library` is 226k lines / 2605 theorems / **9.8s wall** (40s user —
parallel across cores). About 23k lines/sec wall, 270 theorems/sec.

**Do not extrapolate a transcription's cost from the SOURCE's line count.** Two corrections,
the second from the user:

- Cost tracks proof STEP count and which accelerants fire, not source volume. `tautology`
  builds a truth table (16-atom cap); `arithmetic` runs Cooper QE. An analysis-heavy file
  leaning on those is far costlier per line than a `rewrite` ladder.
- **Lean proofs are TERSER than 2b4m proofs** (user). `simp`/`ring`/`linarith`/`omega` and
  `calc` each stand in for what 2b4m spells as explicit steps, so N lines of Lean expands to
  several times N lines of 2b4m — not 1:1.

Worked example, to stop the naive version being re-derived: grh-lean is ~300k lines. At the
measured wall rate that is ~13s IF the transcription were 1:1. It is not; at a 3-5x expansion
with accelerant-heavy proofs the honest figure is **tens of minutes**, which is where the user
put it. My first estimate assumed the 1:1 ratio — the one input there was no evidence for.

**The comparison point that matters** (user, 2026-11-26): people check GRH in Lean in about
**18 hours**. Tens of minutes against 18 hours is two to three orders of magnitude, and it is
architectural rather than a tuning difference:

- Lean spends its time on proof SEARCH inside elaboration — `simp` rewriting to fixpoint
  against a large lemma set, `linarith`'s simplex, typeclass resolution, unification.
- 2b4m checks fully-explicit steps against a small kernel, with no search in the hot path. The
  accelerants that do search (`arithmetic`'s Cooper QE, `tautology`'s truth table) EMIT
  CERTIFICATES, so a re-check replays a decision instead of re-deriving it.

That is the whole point of "write the steps, check them cheaply" over "search for the steps
every build", and it is the strongest quantitative argument for the design.

The standing conclusion either way: **verification is not the bottleneck and will not become
one.** That is why the `--library` sweep can run on every commit. The scarce resource is proof
AUTHORING.

---

# RESOLVED AND REMOVED (ledger)

One line each, so nobody re-derives them. Chapter of origin in brackets.

- **A MODEL-TRANSFERRED schema's predicate argument could not CAPTURE a local binder**
  [2026-12-03] — FIXED same day. `Prove.demandSchemaTransferUnder` built a FRESH EMPTY `Walk`
  for the argument elaboration, and `Elab` resolves proof-local binders through the walk
  (`Elab.zig:471`) before falling through to globals — so an argument mentioning the citing
  proof's `fix` or `unpack` binder died as `unknown identifier` while a closed one passed. The
  direct-instantiation path never had this, because it receives the proof's live `Elab` from its
  caller. Fix: thread `*const Walk` through `demandTransfer` / `demandSchemaTransfer` /
  `demandSchemaTransferUnder` / `lowerModel` from the two entry points that already hold one
  (`readPass`, `lowerJustification`). Pinned by
  `tests/cases/model/schema/model_schema_lambda_capture.b4m`, the model-path sibling of
  `tests/cases/schema/schema_lambda_capture.b4m`, exercising a `fix` eigenvariable and an
  `unpack` witness with a top-level constant as the control; negative control confirmed both
  capture cases fail without the fix.

**Died in the 2026-11-29 `Fn`-primitive re-root** — `std/function.b4m` is now a TWO-SORTED
theory over `std/relation.b4m`'s `Left`/`Right` parameters, and `std/function/homogeneous.b4m`
is the parallel single-sorted construction with `Fn` PRIMITIVE.

- **`std/function.b4m` was SINGLE-SORTED, so a cross-sort map was not an `Fn`** [ch1] — FIXED.
  `Left`/`Right` are the pair theory's parameters, so a map between two different sorts is
  ordinary, and `injective`/`surjective`/`invertible` are reusable over it (probed: a caller
  gets all three from `anInvertibleRelationIsAnInjectiveSurjectiveFunction` with no
  re-derivation). The painpoint asked for "a two-sorted function theory of which today's `Fn`
  is the diagonal case"; that is exactly the shape built. What it did NOT anticipate: the
  single-sorted side is better served by a PRIMITIVE `Fn` than by the diagonal of the generic
  one — a refined subsort of `Relation` needs a carving predicate, and that predicate lands in
  every caller's face (~196 obligations across 19 files before the inversion).

**Died in the 2026-11-26/27 refined-sort sweep** — one family: the two halves of predicated
sorts disagreed about which sort a term carries. A refined BINDER desugars to a carrier-sorted
variable plus a guard antecedent; a refined RESULT keeps the refined sort. Nothing in 2606
theorems combined both until `std/function.b4m`'s re-root, so all three were FALSE REJECTIONS —
the engine refusing valid proofs, never admitting invalid ones. Each is gated by a passing
fixture AND a negative control, in `tests/cases/sorts/`.

- **A refined-RESULT argument re-owed its own closure guard through `specialize`** — FIXED
  (`5def6ea`): `Elab.collectObligations` skips a refined-sort argument guard when the
  argument's own declared result sort carries that qualifier (`argSortSatisfies`). The cause
  was `syntheticObligations` detaching `known` — correct for computing what the CALL SITE owes,
  but the same flag gates `applyResolved`'s closure surfacing, so a fact true BY DECLARATION
  became a debt no caller could pay (what was owed was the guard on the COMPOSITE). Negatives:
  a base-sorted result and a DIFFERENT qualifier both still owe.
- **An equation could not mix a refined sort with its carrier** — FIXED (`025f166`):
  `Elab.finish_eq` compares CARRIERS, not sort identity. `sort H = G where inH` narrows G by a
  predicate rather than naming a separate domain, so an `H`-sorted term and a `G`-sorted one
  are comparable. Negative: unrelated sorts differ at the carrier and stay rejected.
- **A chained refinement's canonical guard was in the WRONG ORDER** — FIXED (`e72e876`):
  `InternPool.qualifiersOf` returns DEPENDENCY order (root's qualifiers first; a level's own
  keep their declared order, so intersections are untouched). A child's qualifier may take the
  REFINED PARENT as its parameter (`pred inC(b: B)`), so `inC(x)` presupposes `inB(x)` — and
  `and` teaches left-to-right only, so child-first owed at its own left conjunct. Found by
  changing ONE declaration (`pred inC(a: A)`) and watching the fixture pass. Six earlier
  patches had each measured something true one step DOWNSTREAM (cross-pool TermIds, the
  instance's `known` table, the synthetic's shape — which was correct throughout). **The
  lesson, which is entry 34's in sharper form: a measurement tells you WHERE something is
  true, not WHY.** The question that found it — "what single declaration would make this go
  away?" — should have been the first probe, not the seventh.

**Died in the 2026-11-17 consolidation probe:**

- **An incomplete model discharge reports as a bare sort mismatch** [ch17 #2] — FIXED
  (`322c31a`, `c8d6b78`): both shapes now name the unmapped entity AND what to write for it
  (a `<-` discharge for an axiom, a `:` mapping for a symbol). Gated by
  `tests/cases/model/composed/` and `tests/cases/model/discharge/`. The up-front half shipped
  as `2b4m debug model` (`a6596db`): a model's mapping surface per source theory plus what it
  leaves `unmapped (:)` / `undischarged (<-)`. SYNTACTIC by design — the real obligation set
  is "whatever the proof cited", known only at elaboration — so a nonempty list is NOT an
  error: across `std`'s 83 models only 14 theory sections are fully covered, because a model
  need only cover what the theorems it transfers reach. Three false-positive classes stay
  excluded, each from a real rule: aliases whose ORIGIN is mapped (identity-by-origin), the
  model's own TARGETS (a same-file model's file declares both theories), and guards of target
  sorts. See `[[debug-model-command]]`.
- **The two schema-across-a-model diagnostics point opposite directions** [ch17 #3] — the
  message is now one clear sentence naming the undischarged schema obligation. The LIMIT
  (entry 4 above) is unchanged.
- **`abstract axiom` is needed to verify a model's qualifier axioms** — NOT NEEDED, and the
  mechanism is why: a transfer RE-PROVES the source body under the overlay, and an
  un-overloaded entity maps to ITSELF, so an undischarged citation fails by statement
  mismatch. Gated five ways.
- **A tactic's generated terms re-owe a guard a step in scope proved** — FIXED (`43f63f3`):
  the obligation becomes a stated antecedent the call site discharges.

**Earlier:**

- **A listing's length is not known to be unique (for groups)** [ch6] — re-proved as
  `anyTwoGroupListingsHaveTheSameLength`, 141 lines.
- **§6.3's stand-in schema is circular** [ch6] — resolved by the container theory the entry
  itself predicted; `std/peano/indexed.b4m` carries it.
- **PARITY lives in an aata chapter file, not std** [ch10] — lifted to
  `std/permutation/alternating.b4m`.
- **The four-case cycle analysis needs concrete cycle arithmetic** [ch10] — retired by probe;
  extensionality plus `parity.b4m`'s deciders cover it.
- **Generation by a SET** [ch10] — never needed; Judson's step unpacks to an existing
  subgroup-products lemma.
- **A cycle's LENGTH / decomposition SHAPE / conjugation as relabelling** [ch10] — all three
  were already in std and asserted absent without grepping.
- **A FIXED-CONSTANT development is reachable only through a model nobody wrote** [ch6] — the
  model got written; see entry 26.

---

## 36. An AXIOM may write a guarded term unguarded; a PROOF instantiating it may not

`std/peano/nested-sum.b4m` states its own recurrence with an unguarded guarded operation:

```2b4m
oper sub(a: Nat, b: Nat) => Nat requires ordering.lessOrEqual(b, a)   // std/peano/subtraction.b4m
axiom shortenedRowsSucc: forall m, n: Nat;
  shortenedRows(succ(m), n) = combine(shortenedRows(m, n), rowUpTo(m, sub(n, m)))
```

`sub(n, m)` owes `m <= n`, which is false for `m > n`. The axiom declares fine — nothing
discharges a guard inside an axiom's STATEMENT — and the file's own proofs are fine, because
each one has the bound in hand from the rearrangement's `m <= succ(n)` guard.

**What bites is a CONSUMER whose induction instantiates the recurrence at a free row count.**
Carrying the same shape into `std/real/sequence/series/cauchy-product.b4m` produced
`unproved obligation: 'lessThan(k, n) or k = n'` at the instantiation site — twice, in two
different lemmas, because the guard is owed per use and the induction has no such bound.

**THE FIX IS `monus`, AND IT IS THE CORRECT OPERATOR, not a workaround.** Past the diagonal a
row genuinely contributes nothing, which is exactly what the flooring `monus(n, m) = ZERO` for
`m > n` expresses; and `monus` agrees with `sub` on `m <= n`, where the rearrangement lives. The
counterparts needed are already proved and guard-free on the term: `monusRisesWithItsMinuend`
replaces `succOfSubLeft` (and takes ONE hypothesis rather than two), `monusSelfVanishes`
replaces `subSelf`.

**The general lesson:** a guarded operation inside an axiom is a debt deferred to every
instantiation, not a discharged one. When writing a recurrence over an index that may run past
its bound, reach for the TOTAL operation at declaration time — the guard buys nothing there and
costs every consumer. Same judgement as `binomialSum`'s truncated exponent in
`std/real/binomial.b4m`.

## 37. `polynomial(<theory>)` DESCENDS INTO AN OPAQUE OPERAND'S FOREIGN-SORT ARGUMENT — decides, then fails to certify

**Live.** Fixture: `tests/cases/accel/polynomial_nat_subterm_in_opaque_operand.b4m`.

A goal that is a pure ℝ identity, whose operands are opaque `oper`s taking a ℕ argument,
certifies only when that argument is a BARE VARIABLE. Give it an arithmetic ℕ subterm and
`polynomial(real)` reaches inside and tries to certify the ℕ `add` as an ℝ one:

```2b4m
oper fold(i: Nat) => Real

// A — certifies, strict and fast
mul(b, fold(i)) = mul(fold(i), b)                                  [using polynomial(real)]

// B — passes --fast, FAILS strict: expected sort 'Nat', got 'Real'
mul(b, sub(fold(peano.add(i, g)), fold(i)))
  = mul(sub(fold(peano.add(i, g)), fold(i)), b)                    [using polynomial(real)]
```

Both goals are the same ℝ commutation `x·y = y·x`; the ℕ index arithmetic is irrelevant to it
and should be opaque. The error points at the `polynomial(real)` site itself, not at a subterm.

**THIS IS THE `--fast` TRUST BOUNDARY, in the form that surprises** (cheat-sheet failure mode
1): the DECISION is right — the identity is true, both sides really do normalize alike — and the
CERTIFICATE is what cannot be built. So the step is admitted under `--fast` and rejected by
plain `check`, with nothing in the fast output hinting which steps are at risk.

**THE WORKAROUND, which is cheap:** state the identity over PLAIN VARIABLES in the theory's own
sort and `specialize` it at the opaque terms.

```2b4m
@a-product-commutes |
  forall x, y: Real; mul(x, y) = mul(y, x)
  [by generalize generalize-commute-x]          // proved by polynomial(real) at variables
...
[using specialize a-product-commutes(bnd, sub(magSumUpTo(a, peano.add(i, g)), magSumUpTo(a, i)))]
```

`std/real/sequence/series/cauchy-product.b4m` carries three such hoisted identities
(`a-product-commutes`, `a-term-moves-out-of-a-difference`,
`a-scaled-difference-splits-off-a-term`) for exactly this reason, and
`std/real/sequence/series/convergence.b4m` repeats one of them.

**NOT to be confused with** `polynomial`'s documented fragment limits (entry 22: `power` is an
opaque atom to it). That is a DECISION limit — it declines. This is a CERTIFICATION bug — it
accepts and then cannot discharge, which is strictly worse because `--fast` hides it.

**Fix direction:** `polynomial` should treat a term whose sort is not the theory's carrier as an
atom WITHOUT recursing into its arguments. The arguments cannot contribute to a carrier-sorted
identity, so visiting them is pure cost even where it does not misfire.

## 38. INTERMITTENT: `'dist' is a define` from `std/complex/sequence/series.b4m:203` during a full sweep

**Live, not reproduced on demand.** Seen twice on 2026-12-05, both times during
`check std --library`, both times on a sweep that passed on an immediate rerun with NOTHING
changed in between:

```
std/complex/sequence/series.b4m:203:23: error: 'dist' is a define — it expands where it is used
                                               and cannot be named here
```

Line 203 is `normed_series.dist: limit.dist` in the model block `AComplexSeriesIsNormed` — a
qualified reference to ℂ's `define dist(z, w) = abs(sub(z, w))` as a model TARGET, which is
legal and which `2b4m debug model` resolves correctly. Three consecutive reruns of the same
command were green.

**Why it matters more than a one-off:** the failure is in the SLOW GATE, so it reads as "your
change broke ℂ" when nothing did. It cost a wrong diagnosis once already — the first sighting
was attributed to an edit of `convergence.b4m` and chased for several steps before a rerun came
up clean and the real error turned out to be an unresolved reference elsewhere in the same
sweep.

**What is NOT known:** whether it is order-dependent (the engine's run queue is a LIFO stack, so
sweep order varies — see memory `engine-run-queue-is-a-stack`), a race on a side table during
parallel proving (`side-table-lock-discipline` records four such reads found before), or
something about `define` resolution specifically when the owning file is parsed after the
citing one.

**If it recurs:** capture the sweep order (`-j 1` to serialize) and whether `-j 1` ever
reproduces it. A `define` reached by qualified name from another file is the narrow surface —
ℂ's normed model is currently the ONLY site in the corpus that does this, which is consistent
with it being a latent resolution race nothing else exercises.

## 40. CORPUS SWEEP WANTED: single-letter binders spent against their conventional reading

`.claude/rules/style-guide.md` now reserves single-letter binders by sort (user, 2026-12-06):
`a,b,c` abstract-structure elements; `m,n` naturals/integers; `i,j,k` indices; `x,y` reals
(`z` only in a genuinely 3-D setting, `w` only in 4-D); `z,w` complex; `p,q` prime integers or a quotient's integer numerator/denominator pair;
`f,g,h` functions. Anything else takes a meaningful `snake_case` word.

The corpus predates that rule and violates it at scale. Measured 2026-12-06:

| shape | sites | verdict |
|---|---|---|
| `z`/`w` bound at sort `Real` or `Point` | 505 | WRONG unless genuinely a 3rd/4th coordinate |
| `z` bound at sort `Complex` | 155 | correct |
| `p`/`q` bound at sort `Fn` | 126 | WRONG — both of `p`'s readings are integer-shaped (a prime, or a quotient's numerator), so `p: Fn` actively misleads |

**Where the `z: Real` habit comes from, and why it is not simply my mess.** The abstract
metric layer's own `definitionOfTendsTo` binds `forall z: Point`, and every ε–δ proof
downstream copied it — 58 sites in files written long before this session, then ~335 more in
`std/real/continuity/{mean-value,negation,arithmetic}.b4m` that followed suit. So the fix is a
convention change propagating outward from `std/real/metric/continuity.b4m`, not a local tidy.

**Why it matters rather than being cosmetic.** A one-letter name is a CLAIM about what the
thing is. `p: Fn` tells a reader "prime" and then hands them a function; `z: Real` tells them
"complex" and hands them a real. In a corpus with no index (see `std-has-no-index`) those
signals are a large part of how a reader navigates, and a false one costs more than a verbose
name would.

**The direction for everything else: LONGER.** The reserved table is a closed list — a letter
absent from it is not "available". Binders outside those readings take a word that says what
they are, and when in doubt the longer name wins. A fuller variable-naming scheme is still to
be settled (user, 2026-12-06: "we can come up with a variable naming scheme later"), so this
sweep should fix the clear violations above and not try to pre-empt that design.

**The sweep, in dependency order** (each step is mechanical but must be done per-file, since
renaming a statement binder forces the matching proof binder — the checker enforces no
shadowing and "reuse the statement's own binder name"):

1. `p`/`q` at sort `Fn` → a meaningful word (`quotient_func` where it realizes a difference
   quotient, which is most of the 126). Smallest and least entangled; do it first.
2. `z: Real`/`z: Point` → `x`, starting at `std/real/metric/continuity.b4m`'s
   `definitionOfTendsTo` so the convention flows the right way. 505 sites.
3. Leave `z: Complex` alone — those 155 are correct.

**Do NOT do this during a proof build.** It touches statements, so every dependent proof
re-checks; it wants its own pass against a green tree, one file per commit.

## 41. `arithmetic` says "the statement is false" for a TRUE ℕ order fact over `add` with a variable addend

**Live.** `[using arithmetic(peano)]` on `n <= add(n, g)` — true, and exactly the linear shape
Presburger exists for — fails with

    error: arithmetic: the statement is false

**ISOLATED by a four-way probe**, because the first two diagnoses were wrong:

| spelling | verdict |
|---|---|
| `nat_less_than(n, succ(n))` | **passes** |
| `nat_less_than(n, add(n, succ(ZERO)))` | **passes** |
| `nat_less_than(n, add(n, succ(g)))` | reported FALSE |
| `peano.lessOrEqual(n, add(n, g))` | reported FALSE |
| `nat_less_than(n, succ(add(n, g))) or n = succ(add(n, g))` (the raw disjunction) | reported FALSE |

So it is NOT the `define` (`peano.lessOrEqual` chains through `order.lessOrEqual` to a
disjunction, and the hand-expanded disjunction fails identically), and NOT `succ`, and NOT the
`or`. The trigger is **`add` whose second argument is a VARIABLE**: with a closed addend the
same claim decides.

**The diagnostic is the actionable defect, separate from the limitation.** Whatever the fragment
boundary is, "the statement is false" is the wrong side of it to report. An author reads that as
a mathematical error and goes looking for one; the obvious next move — weakening the claim —
makes it no more decidable. "Valid but no certifier could prove it here" is the message this
family already has for a different case, and it would have been correct here.

**Workaround.** Go through the gap characterization:

```2b4m
@gap-characterization |
  forall a, b: Nat; peano.lessOrEqual(a, b) iff (exists d: Nat; peano.add(a, d) = b)
  [using import(peano_order) lessOrEqualIsGapExistential]
```

then `witness` the gap, `equiv_converse`, `modus_ponens`. Four steps for what should be one —
used twice in `std/real/exp-series.b4m` (`theThresholdIsBelowEveryLaterIndex`,
`theGapWitnessesTheOrder`) and once more for `0 <= n`.

**Fix criteria.** Two independent things: (1) report "valid but not certifiable here" rather
than FALSE whenever the decision procedure declines rather than refutes — a wrong-direction
verdict is worse than no verdict; (2) find why a variable addend leaves the fragment at all,
since `n <= n + g` is the canonical Presburger example.

## 42. `edit move` does not rehome an import the destination aliases differently — MIGHT NOT BE PAINFUL

**Live, and deliberately so.** Recorded for visibility, not because it is known to hurt: nobody
has yet hit it on a move that mattered, and the entry exists so the next person who does has the
reasoning rather than rediscovering it.

`move` localizes everything naming the DESTINATION — `[using import(D) f]` becomes
`[by cite f]`, and a theory selector `[using polynomial(D)]` loses its parenthetical, since a
file spells its own theory bare and cannot import itself. What it leaves alone is an
`import(X)` for any OTHER theory: if the destination aliases `X` under a different name, or
does not import it at all, the moved proof arrives citing a name that does not resolve there.

**Not silent.** The gate reverts BOTH files with the checker's own diagnostic naming the
unresolved reference, and a second mechanical pass fixes it. That is the reason this may never
be worth building: the failure is loud, the repair is one `edit replace`, and the cost is one
extra call on an operation that is already rare.

**Why it is a design question rather than a missing rewrite.** Two cases, and they want
different things:

- the destination imports `X` under another alias → a rename to that alias, mechanical;
- the destination does not import `X` at all → an import must be ADDED, and which alias to
  introduce is a decision about that file's vocabulary. `std`'s naming rules make it a real
  choice (the file's own subject takes the bare name, a visitor takes a full-word prefix), so a
  tool that picked one would be guessing exactly where this command is designed to stop — the
  same reason a citation left orphaned by a move is REFUSED rather than repaired.

**If it is built, report rather than perform**: name which aliases differ and which imports are
missing, and let the author write them.


## 43. A GUARDED TERM IN A `specialize` INSTANCE OWES ITS GUARD WHERE NOTHING CAN TEACH IT

**Live, and the fix is GUIDANCE — reach for `apply_at` instead.** The engine behaviour is
deliberate and documented (`src/Engine/ProveTask/Elab.zig:1625`); what is missing is a signpost,
because the diagnostic names a guard the proof visibly discharges three lines above.

**THE SYMPTOM.** A step instantiates a quantified fact whose conclusion mentions a guarded
application — `pow(TWO, e)`, `recip(x)`, `sum(s)` — and the checker reports

    error: unproved obligation: 'lessThan(ZERO, TWO)'

with the column pointing at the REFERENCE, not at the step's own formula. The guard is already
a step in the same proof, at the top level and before the citation. Moving it earlier, later,
immediately adjacent, or passing it to `specialize` as an extra ref changes nothing.

**THE MECHANISM.** A `specialize` instance re-elaborates its conclusion with the knowledge
table DETACHED (`syntheticObligations`), so a guard in that conclusion is owed in a context
where *nothing has been taught*. No step can reach it. `Elab.zig:1625` states it directly —
"through a `specialize`, the instance re-elaborates that guard with the variable FREE and
nothing taught" — and `Elab.zig:650`'s comment records the same asymmetry from the other side:
"Before this the same term checked in a plain step and failed through `specialize`."

**HOW TO SEE IT IN ONE RUN.** Flip `const guard_trace = false` to `true` at
`src/Engine/ProveTask/Elab.zig:770` and rebuild. The trace line carries the decisive field:

    [guard-miss] prop=125 'lessThan(ZERO, TWO)' at kb=0 loc=50713 entries=0

`entries=0` is the answer — the table is EMPTY, so this is not a wrong-block or stale-lookup
problem and no amount of moving the guard will help. A nonzero `entries` with a `SAME TEXT
taught` line underneath is the different, genuinely-ordering bug.

**THE FIX.** Use the kernel rule `[by apply_at(args) <fact>]` rather than the accelerant
`[using specialize <fact>(args)]`. `apply_at` elaborates in the step context, where the guard
is known. The instance is the same; only the elaboration context differs.

**WHY A PROBE WILL NOT REPRODUCE IT CASUALLY.** A minimal fixture whose guarded term involves
only literal constants passes through BOTH routes — three such fixtures passed here before the
source made the mechanism plain. The failure wants a guarded application inside a quantified
conclusion reached through an instantiation; cheap probes miss it, so read `requireKnown`
rather than varying the surface.
## Keeping this file honest

**A fixed defect is DELETED, not marked resolved.** This file is for traps that will bite
again; an entry whose mechanism is now documented elsewhere (`GUIDE.md`, a rule file, memory) is
duplication, and a reader who stops at the heading learns the wrong thing. The commit history
records what was fixed.

Entry numbers are NOT reused after a deletion — a later reference to "PAINPOINTS 37" in a commit
message or a file comment must keep pointing at the same thing.

## Source files

Consolidated from `CHAPTER{5,6,7,9,10,11,17}-PAINPOINTS`, all deleted in favour of this file.
Their git history holds the per-chapter narrative if the context of a particular entry is
wanted.

## 44. A CROSS-NAMESPACE MODEL'S MISSING `<-` REPORTS AS TWO IDENTICAL FORMULAS

**Live; the fix is a RENDERER change, and the workaround is `2b4m debug model`.**

**THE SYMPTOM.** A model block maps a source file's alias (`src.Value: Complex`) and transfers
a theorem whose proof cites a fact from a namespace the block never mentions — here
`[using import(series) aPartialSumAppendsTheNextTerm]`, ℝ's series layer. The rejection is:

    step claims 'forall s: Series; forall k: Nat; sumUpTo(s, succ(k)) = add(sumUpTo(s, k), term(s, k))'
    but the axiom derives 'forall s: Series; forall k: Nat; sumUpTo(s, succ(k)) = add(sumUpTo(s, k), term(s, k))'

Byte-for-byte the same string on both sides. The two `Series` are DIFFERENT SORTS — the
claim's resolved through the model to `complex/sequence/series.b4m`'s, the axiom's is still
`real/sequence/series.b4m`'s, because that namespace was never mapped and an un-overloaded
entity maps to itself — but `InternPool.sortName` (`src/InternPool.zig:710`) prints the bare
`name` StrId with no namespace, so the reader is shown a tautology and told it failed.

**THE MECHANISM, which is correct.** A transfer re-proves the SOURCE BODY under the overlay.
Every fact that body reaches — by `import(X)`, by a tactic's certificate (`polynomial(real)`
cites `real.mulZeroRight`), by a nested `model(...)` step — resolves in its own namespace, and
if the block has no `<-` for it, the cite arrives in source terms. The rule is: **a model block
must span every namespace the re-proof reaches, not only the one the mapped alias lives in.**
That is by design (a model is a full overlay over the universe), and it is exactly what makes
the two-roles trick work — but nothing tells the author which namespaces those are.

**THE WORKAROUND, which is good.** `2b4m debug model <file> <Model>` prints the surface per
source namespace with `— N undischarged (<-): …` under each. In the case above it listed 45
undischarged facts under `from real` and no `from series` block at all; adding the named
lines was mechanical. Reach for it on the first "step claims X but the axiom derives X".

**THE FIX WANTED.** When the two formulas in a claim-vs-derivation rejection render identically,
qualify every sort and symbol whose Index differs between the two sides with its declaring
file (`series.Series` vs `cseries.Series`), and append one sentence: "the model block does not
map namespace `series`; see `2b4m debug model`." The information is all present at the
failure site (`Prove.zig:1652` has both Indexes); only the rendering discards it.

**WHAT IT IS NOT.** Not alias collapse, not composed-model depth (2 and 3 both verified
working), not definition blocks in an inner layer, not ℂ being built from ℝ — each was tested
in isolation with byte-aligned fixtures and ruled out. Three wrong diagnoses were made before
`debug model` was consulted; consult it first.

Fixture: `tests/cases/model/alias/model_alias_two_roles_series.b4m` (the passing form).

## 45. `--fast` REJECTS A MODEL THAT DISCHARGES A DEFINITION BLOCK — ON ℂ, NOT ON ℝ

**Live; the plain check is unaffected, so this is a `--fast`-only gap, but it blinds `2b4m edit`.**

**THE SYMPTOM.** `check --fast std/complex/sequence/series.b4m` fails with

    std/complex.b4m:26:6: error: 'sub' has no stated formula (an alias or a non-fact)

while the plain `check` of the same file passes (`OK: 2394 declarations, 12 theorems proven`).
Line 26 of `complex.b4m` is `oper sub(a: Complex, b: Complex) => Complex:` — a DEFINITION
BLOCK — and the file's model `AComplexSeriesIsNormed` discharges the normed layer's `sub`
definitionally, `normed_series.sub <- complex.sub`. ℝ's twin block in
`std/real/sequence/series/convergence.b4m` has the identical line `normed_series.sub <- real.sub`
against ℝ's identical definition block and passes BOTH checks.

**WHAT IT COSTS.** Every `2b4m edit` operation on the ℂ file runs `check --fast` to verify
itself and reports "kept despite the failing check" (or REVERTS, for `rename`/`prune`/`replace`
without `--norevert`), so the tool's safety net is off for that file. Run the plain check by
hand after each edit there.

**WHAT IT IS NOT.** Not the definitional-discharge mechanism (the plain check accepts it and the
transferred theorems rest on the right clauses), and not the ℂ file's own `sub` (it has none —
the target is `complex.sub`, qualified). The asymmetry with ℝ is unexplained; whatever the
`--fast` admit path looks up for a `<-` target, it finds a statement for `real.sub` and none for
`complex.sub`. Start at the `--fast` model-admit path's handling of a definition-block target.

Repro: the two carrier files at `1e91550`.

## 46. A `<-` DISCHARGE OF THE WRONG SHAPE IS ACCEPTED AT THE BLOCK AND FAILS AT THE FIRST TRANSFER

**By design (see [[theorem-schema-transfer]]'s note on schemas: the per-use check is the gate),
but it bites a model author one phase late.**

**THE SYMPTOM.** `normed_series.theMagnitudeIsNonnegative <- real_abs.absIsNonnegative` — the
source axiom is `real_at_most(REAL_ZERO, abs(a))`, the target theorem is
`not lessThan(abs(a), ZERO)`. Same fact, different formula. The block checked green and the
library gate passed. One commit later, the first theorem whose transfer CITES that discharge
(`theMagnitudeIsNeverBelowZero`, re-proved under the ℝ model) failed with

    step claims 'lessThan(ZERO, abs(a)) or ZERO = abs(a)' but instantiate derives 'not lessThan(abs(a), ZERO)'

**THE RULE.** A `<-` target must be α-equal to the source statement after mapping, not merely
equivalent; nothing checks that at the block. When writing a discharge, read the target's
STATEMENT, not its name — `absIsNonnegative` sounds like `0 <= |a|` and is not. The fix here
was `real_abs.absIsAtLeastZero`, the at-most form, added for the purpose.

**THE FIX WANTED.** `2b4m debug model` could render each `<-` pair's two statements side by
side (source remapped vs target) and flag the non-α-equal ones; the information is in
`ModelTask`. Until then: `debug model` the block, then `check` a theorem that cites each
discharge you are unsure of.

## 47. A MODEL `:` MAPPING ONTO ANOTHER FILE'S `define` ELABORATES ONLY WHEN THAT FILE IS THE CHECK ROOT

**Live; the workaround is a local macro.**

**THE SYMPTOM.** `std/complex/sequence/series.b4m` mapped `normed_series.dist: limit.dist`, where
`limit.dist` is `define dist(z, w) = abs(sub(z, w))` in `std/complex/sequence/limit.b4m`.
`check std/complex/sequence/series.b4m` passed, and so did `check std --library`. But
`check std/theories/dirichlet/lseries.b4m` — which reaches the series file by import — failed on
that line:

    std/complex/sequence/series.b4m:216:23: error: 'dist' is a define — it expands where it is used and cannot be named here

The same line in `std/real/sequence/series/cauchy-product.b4m` passed its own check and the
checks of its importers, while a fresh `std/real/exp-series.b4m` with the identical mapping was
rejected on its own check. So whether a qualified macro is accepted as a mapping target depends
on which file the check is rooted at and on how the import is reached, not on the mapping.

**THE WORKAROUND.** Spell the macro locally and map that — `define dist(z, w) = abs(sub(z, w))`
in the model's own file, `normed_series.dist: dist` — which is what
`std/real/sequence/series/convergence.b4m` always did. Both ℝ and ℂ blocks now do.

**THE FIX WANTED.** Either accept a qualified macro as a `:` target uniformly (it is a macro
either way; the mapping could expand it once) or reject it uniformly at the block, with the
local-macro form named in the message. The root-dependence is the bug.

## 48. A MODEL BLOCK THAT NAMES AN ALIAS BUT NOT THE ROOT FAILS AT THE CITATION, NOT AT THE BLOCK

**Live; the rule is in GUIDE.md "What a mapping names", the fix is to name the root.**

**THE SYMPTOM.** A block maps a theory through a re-exporting file's aliases —
`group_power.Grp: Perm`, `group_power.op: compose`, `group_power.opAssoc <- composeAssoc` —
and transfers fine until a transferred proof reaches `group.b4m`'s own theorems, which are
re-proved in `group.b4m`'s spelling. Nothing there was named, so `Grp`/`op` stay, and the
failure surfaces at the first step that meets both spellings: `expected sort 'Grp', got 'Fn'`
at a `specialize`, or — when the block mixes spellings, naming `group.opAssoc` at the root but
`op` through the alias — `assoc: sides differ by more than associativity` inside `group.b4m`,
with a lemma over `compose` and a goal over `op`. Neither message names the block or the
missing spelling.

**THE MECHANISM, which is correct.** A model maps the spellings it writes; an alias follows
the name it aliases, never the other way round. Mapping `group_power.Grp` cannot reach
`group.Grp`, because that would also drag every OTHER alias of `group.Grp` along — the thing
the two-roles design needs it not to do.

**THE FIX.** Name the ROOT: `group.Grp: Perm`, `group.op: compose`, `group.opAssoc <- …`.
Every alias above it then follows, so the alias-level lines become redundant and can go.
`2b4m debug model` lists the block per namespace; a namespace whose root the proofs reach
but which the block never names is the gap.

**THE FIX WANTED.** When a transferred step fails a sort match and the mismatched sort has a
spelling the model never named while an ALIAS of it is named, say so: "`group.Grp` is not
mapped; the block names `group_power.Grp`, an alias of it — name the root." The information
is at the failure site (the sort Index and the block's entries carry their rootness).

**TWO RESIDUALS, by design.** A site that holds an elaborated TERM and no spelling (guard
relativization of a binder's sort, a schema argument's sort) reads what the model does to the
ROOT spelling — so a guarded model over a two-role source relativizes both roles alike. And a
composed model is complete as an OUTER only: its entries keep no target spelling, so it must
not be the inner of a further composition (`Prove` never does that; `debug accelerant`
composes left to right for the same reason).

## 49. NUMERAL ARITHMETIC IS NOT CERTIFIABLE, AND A LONG PROOF PAYS FOR IT EVERY RUN

**WHAT HAPPENS.** `arithmetic` DECIDES a ground numeral identity and then cannot certify it.
Measured, all three with `succ`-tower operands:

| goal | verdict |
|---|---|
| `mul(2, 3) = 6` | `'arithmetic' is valid but no certifier could prove it here` |
| `add(3, 3) = 6` | same |
| `factorial(4) = 24` | `'factorial(succ(succ(succ(succ(ZERO)))))' is outside linear arithmetic` |

`polynomial(peano)` gets one step further and stops in a different place: it expands `2·3` to
`add(3, 3)` and then reports `sides expand differently: 'add(succ(succ(succ(ZERO))),
succ(succ(succ(ZERO))))' vs 'succ(succ(succ(succ(succ(succ(ZERO))))))'` — it normalizes the
product but has no rule that folds a `succ` tower.

So every ground numeral fact is hand-unfolded from the recursion axioms: `factorialSucc` per
factor, `mulOneRight`/`mulOneLeft` to close each product, `oneIsSuccZero` to reconcile
`peano.ONE` against `succ(ZERO)` (they are DISTINCT TERMS, and a `specialize` of
`mulOneRight` lands on `mul(n, ONE)` where a goal written with `succ(ZERO)` wants
`mul(n, succ(ZERO))` — a mismatch the error reports as two near-identical formulae).
`theFactorialAtOneIsOne` in `std/real/exp/summable.b4m` is 17 lines for `1! = 1`, and that is
the cheapest case.

**WHY IT IS NOT A BUG.** The certifier is declining to admit what it cannot prove, which is
the kernel working. Widening `arithmetic` to evaluate factorials and numeral products means a
new decision procedure inside the trusted path — the user ruled that out explicitly
(2026-12-09): "I don't think I necessarily want to build in an arithmetic engine, because that
exposes a potential undesirable kernel soundness boundary."

**THE COST IS RE-PAID ON EVERY CHECK.** The work is not just writing it once. A locate-a-sign
argument (`cos 2 < 0`: a partial sum through index 8, four factorials, four powers, each
embedded into ℝ, then exact rational arithmetic through guarded reciprocals) is several
hundred steps of pure bookkeeping with no mathematical content, and the whole of it is
re-certified on every `check`.

**THE FIX WANTED (user, 2026-12-09), and why it is NOT the ruled-out engine change.** Let a
theorem be MARKED as dumb computation and skipped under `--fast`. That changes nothing about
what the kernel admits: the certificate is still required by plain `check`, and the marker
only says which obligations a developer chooses not to re-verify on every iteration. It is the
existing `--fast` trust boundary applied per-theorem instead of per-`using`-word — declared at
the theorem, visible in the file, and reported by `--axioms` like any other trust declaration.

Open questions it needs answering first: whether the marker is a new keyword or an attribute
on `theorem`; whether `--fast` skipping it is enough or a `check` cache keyed on the
statement hash is the real want (the proof never changes, so re-certifying it is pure waste);
and whether the marker should be REFUSED on a theorem whose statement is not ground, so it
cannot creep onto real mathematics.

**THE WORKAROUND, meanwhile: choose the inequality, not the value.** A sign argument rarely
needs an exact rational. `cos 2 < 0` wants `sumUpTo(cosSeries(2), 8) + tail < 0`, and the
partial sum `1 − 2 + 2/3 − 4/45` does not have to be evaluated: with the tail bounded by
`4/315`, any upper bound `T_4 <= 3/4` suffices, and the negative term `T_6 <= 0` can be
dropped entirely. That trades an exact rational for one integer comparison (`64 <= 72`).
**Check the margin before committing to a looser bound** — `T_4 < 1` is too lossy here and
gives the WRONG SIGN (`+1/3`), which is not obvious until the arithmetic is written out.

## 50. A DEFINED CONSTANT HAS ONE SURFACE FORM, AND IT IS A NULLARY `oper` WITH PARENS

A constant pinned by a description rather than adjoined — π as the least zero of `cos` in
`[0, 2]` — needs an implicit definition block. `const` cannot carry one (`const NAME: Sort`
is the whole of its grammar), so the only route is a nullary `oper`. And the parens are
MANDATORY in the declaration:

```
oper halfPi => Real:        // error: cannot infer the sort of 'halfPi':
                            //   it fills no argument of a declared symbol in this clause
oper halfPi() => Real:      // parses
```

The diagnostic is about sort inference in the clause, which does not point at the missing
parens. Nullary `pred` already requires its parens (`pred q()`), and the elaborated reason
is the same — a bare name in a clause body is an unbound variable, not an application — but
the convention is documented for `pred` and not for `oper`, where the cheat-sheet says the
opposite ("a nullary `oper` stays bare, being `const`-shaped"). That line is right for a
DECLARED nullary oper and wrong for a DEFINED one.

`std/real/trig/pi.b4m` is the only instance in the corpus, so the reference would benefit
from the example more than from a rule.

## 52. `--fast` REJECTED TWO THINGS STRICT ACCEPTS, AND NOTHING WAS CHECKING THAT DIRECTION

The invariant is that `--fast` and strict agree BOTH ways. Two definition-block forms broke it,
and `check --fast std --library` reported ten errors while plain `check std --library` was green.

Neither was visible from the test suite, for one reason worth naming: **every definition fixture
was asserted strict-only.** The shapes were all gated — `consistency_tactic`,
`consistency_complementary`, `clause_cite_import_ok` — just never under `--fast`. Adding the
flag to fixtures that already existed surfaced both bugs; no new fixture was needed.

### (a) `definition_consistency` had no `--fast` acceptance — FIXED

`design/acceleration.md` lists the word as trustable and argues it buys only the emission,
"because the certificate is a kernel `instantiation` of the sort's shared vacuity schema and is
always producible." The implementation disagreed: every site reported `'X' cannot admit this step
under --fast (no fast acceptance)`.

Cause: an accelerant opts into admission by setting `site.admit_ok = true` at its decision point
(`common.decideFused` documents it — "a producer that reaches its decision accepts; one that
returns without deciding is not admit-aware, which is a reject"). `DefinitionConsistency.zig`
never set it. One guard after `peel` fixes it, since `peel` succeeding IS the decision.

In `std/` the diagnostic named the SYMBOL (`'abs'`, `'sub'`) rather than the word, because a
declaration's `consistency: _` entry stages its proof from the declaration — so the error reads
as being about the operator, which is what made it look like a definition-block problem.

Minimal repro, 17 lines: a two-arm `oper` with `consistency: _`. Removing just the `consistency`
line makes both modes agree — that one-line delta is what isolates it.

### (b) `[using import(I) definition(N) f]` failed under `--fast` — FIXED

Citing a definition clause ACROSS a file boundary passes strict and fails `--fast` with
`'f' has no stated formula (an alias or a non-fact)`, pointing at the SOURCE file's `oper`.

A clause is reached by a mangled name (`definitionClauseName(sym, arm)` → `definition{sub}{0}`),
which the strict path re-derives at `Prove.zig:2435` for exactly this citation. The `import`
fast path does not, so the demand arrives as the bare symbol; `Demand.zig` finds the `oper`,
calls `ast.factOf`, gets null, and reports the message correctly for the name it was given.
`--trace-facts` shows it: `'sub': a local func in file#1`. No accelerant mentions
`definition_arm` at all.

**Same-file `[by definition(N) f]` was fine in both modes** — the divergence was the cross-file
form only, which is why it survived per-file checking and appeared only in the `--library` sweep.
Seven `std/` sites, all single-clause `sub`/`div`/`nonzero`.

**TWO admit-path readers needed it, and fixing one was not enough.** `import` is trusted, so its
admission reads the statement instead of racking a ProveTask — and that happens TWICE: once in
the read pass (`trustedCiteName`, which drives the whole admission early so suspending is still
legal) and once at process (`admitImport`). Both passed `tokName(refs[0])`. Patching only
`admitImport` left the fixture red, because the read pass had already failed the demand.

The locating move was comparing `--trace-facts` between modes: strict showed
`[prove] task#21 = definition{sub}{0} in ns#48` while `--fast` never formed that name at all.
That is what distinguished "wrong namespace" from "wrong name", after two wrong guesses (a local
alias of the symbol, then the `.definition` vs `.import` dispatch in `RefScan` — both of which
turned out to mangle correctly).

## 53. WHICH MODEL TRANSFERS EXIST IS DEMAND-ORDER DEPENDENT (narrowed, not fixed)

**Live.** A fact's set of model-transfer namespaces varies between runs of the same corpus, even
single-threaded. `check std --library --list-proved` is the handle: its universe facts are
byte-identical across runs (6 runs, one hash, 4797 lines), which is why the flag excludes
transfers — including them made the output move on its own.

**What was fixed, and what was not.** Entry's predecessor cause — `demandTransfer` falling back
to the transfer-namespace copy of a schema when the universe copy was absent, so `modelImage`
walked a key with no entry — is FIXED (`7a73e693`, rack-or-block). That removed the variance in
`addLeftSwap`'s *count* going 59/97/105/59/59 across sweeps. What remains is that a composed
model's identity is content-addressed over its `lexical` and `dischargers` lists
(`InternPool.keyEql`/`modelEql` compare pairwise by position), and `Context.ByName.image` can
still produce different content for the same `(outer, inner)` pair depending on whether a
target was `.proven` at that moment — the `.in_flight`/`.pending` arm falls through to
`applyModel`, which is a DIFFERENT reading than `facts.modelImage`.

**Why it was not fixed here.** Two attempts made it worse, both measured:

- suspending the composing task on ITSELF (`.blocked = self.h.self_index`) — 5 distinct outputs
  in 6 runs. A self-block is a re-run request, not a wait, so the retry can observe the same
  state and compose provisionally again.
- suspending on the unresolved target's owner — 6 distinct outputs in 6 runs.

Neither converged, and the library stayed green throughout, so nothing unsound — but moving the
variance around without a model of why is how a working engine gets broken. **Before attempting
again: understand why waiting there does not converge.** The suspicion is that the composition
happens at a point where the demand that would resolve the target has not been racked yet, so
blocking on anything is blocking on work nobody has asked for.

**The canary, cheap to re-run:** five `check std --library -j1 --trace-facts` sweeps; count
`addLeftSwap`'s distinct `ns#` values. It should be constant. Before the fix it was
59/97/105/59/59; after, still varying between 59 and 67 — smaller, not gone.

**NOT the same as entry 38** (intermittent `'dist' is a define`), though they smell alike —
both are model-target resolution reaching a not-yet-ready entry. If 38 ever gets a reproducer,
check whether this is it.

## 54. The uncited-lemma excusal may need DUMMY SCHEMATIC EXECUTIONS, not just a source closure

`reportUncitedLemmas` subtracts what a LAZY construct would have demanded — a theorem-SCHEMA is
instantiated on demand and a `model` is validated only when cited, so a lemma reachable only
through one is never demanded yet is legitimately reachable by a future caller.

That subtraction is now a TRANSITIVE CLOSURE over what the excused lemmas' own sources cite,
which fixed a measured false-positive class: on `std/permutation/alternating-identities.b4m`,
a one-level subtraction reported 52 live lemmas as uncited. Every one was a second- or
third-level cite under the schema `aTwistOfAFamilyMemberIsInTheSubgroup`; the chain runs
schema -> `aThreeCycleIsTheSquareOfItsTwist` -> `theSquareAgreesEverywhere` and only the middle
link was excused.

**THE CLOSURE IS NOT KNOWN TO BE SUFFICIENT.** It closes over citations a lemma's SOURCE names,
which is what the AST can see. It does not cover a name an ACCELERANT'S GENERATED PROOF reaches
for: `polynomial`/`arithmetic`/`assoc` resolve well-known names in the citing file's scope, and
no source token spells them. So a lemma whose only consumer is a generated certificate reached
through a lazy construct can still report falsely.

**What closing it properly may take:** instantiate each schema at PLACEHOLDER ARGUMENTS purely
to observe what its proof demands — a dummy schematic execution — and subtract that. Deliberately
not attempted; the source closure is what the observed reports needed, and a dummy execution
raises its own questions (what is a valid placeholder for an arbitrary predicate parameter, and
does a failed dummy run pollute the demand graph it is being read from).

**The tell that this is biting:** a file that runs a theorem-schema or a `model` AND uses
`[using polynomial(T)]`/`[using arithmetic(T)]`, reporting a lemma as uncited that a reader can
see cited. `check --trace-facts` is the authority — it reports what each citation actually
resolved to.

## 55. The AXIOM/DEFINITION EXERCISER: unreached by design, and no citation query can see it

A theorem whose role is to make a DECLARED axiom or DEFINITION CLAUSE legitimate under
`check <dir> --library`. Nothing cites it — that is the point, not a defect — so every citation
query reports it unreached and an export-hygiene sweep that trusts the query deletes it.

**The tell, and it is predictive:** a per-carrier INTERFACE file, whose declarations are
prefixed for the carrier (`c*` for ℂ, `r*` for ℝ, `*InA`/`*InB`/`*InC` for abstract rings) and
whose theorems restate a generic theory's laws at that carrier. Those theorems are the only
consumers of the carrier's own `oper`/`define`/`axiom` declarations.

**Four measured instances:**

| file | theorems | orphans if deleted |
|---|---|---|
| `std/complex/polynomial.b4m` | 33 | 36 — definition clauses AND axioms, ℂ's whole polynomial vocabulary |
| `std/real/polynomial.b4m` | 29 | same shape, not re-measured |
| `std/ring/isomorphism.b4m` | 6 | 21 ring axioms across sorts A, B, C |
| `std/group/isomorphism.b4m` | 1 (`compositePreservesIdentity`) | `opKIdentityLeft`, `opKInverseLeft` |

**THE GATE SEQUENCE FOR ANY DELETION IS BOTH, and neither substitutes:**

- `check std --library` catches an orphaned axiom or definition clause
- `zig build test` catches a broken citer that no std-scoped query sees — `tests/` is outside
  every `query cites std` scope, and `std/group/subgroup.b4m`'s `opAssoc`/`opIdentityLeft`/
  `opInverseLeft` are reached ONLY from `tests/cases/model/model_subgroup_transfer.b4m`

Both near-misses in this class passed one gate and failed the other.

**Consequence for the planned no-uncited-theorems commit flag:** it must not trip on this
category, which means the flag cannot be a pure citation query. The honest discriminator is
"would deleting this orphan a `--library` declaration?", which is only answerable by trying it.

## 56. `check std --library` peak memory: the run arena is never reset

`ctx.arena` lives for the whole run and is never reset, so anything allocated there accumulates
across every file in a directory sweep. On `check std --library -j1` that reached 22.6 GB; it is
~6.4 GB with per-task arenas, a per-task synthesis cache, an expansion cache keyed by
source-formula pointer, and a delaborate memo that keeps the interned term DAG shared instead
of flattening it to a tree.

`zig build test` approached 25 GB before the fixes below and OOM-killed the machine; it no
longer needs a memory cap.

**THE SHAPE TO WATCH FOR:** anything deterministic per (task, step) that lands on the run arena
is multiplied by the re-drive count — a ProveTask's walk re-drives every step on each resume.
Cache it per task, or allocate it on the task arena so it dies at conclusion
(`Expand.Options.out_arena`).

**RESOLVED: `expandExpr` ran ~11x per distinct source formula.** The multiplier was inside a
single `expandProof` run, and every affected run was a `tautology` certificate: its AST is a
DAG (delaboration memoizes per kernel term), it restates its goal at every split, and
expanding each occurrence afresh flattened the DAG back into a tree. Two fixes: a per-run
expansion memo, cleared whenever the proof's local names change; and a `tautology` certificate
that CITES a goal subformula which is a premise (or a conjunct of one) instead of
case-splitting on its atoms, which shrank the certificates about tenfold. Peak RSS for
`check std --library` is now ~2.1 GB.

**A TRAP FOUND ON THE WAY: do not hoist a certificate's excluded-middle lemma to its root.**
`atom or not atom` depends on no branch assumption, but STATING it can depend on a branch's
guard — an atom `recip(z) = w` owes `nonzero(z)`, which an enclosing arm has assumed and the
root has not. Hoisting fails with `unproved obligation`.

Still uninvestigated: ~1.9 GB of `ast.Step` list growth at two `addOne` sites (measured before
the fixes above; re-measure first).

**FOUR DEAD ENDS — each fails for a structural reason, so do not retry as-is:**

- memoizing `expandExpr` by source formula is UNSOUND, even with file and model in the key:
  expansion reads the Expander's live `locals`/`scope` (proof-local `fix`/`unpack` names),
  which are not in `Env`. The 11x has to be fixed by removing the repeated CALLS.
- a CROSS-TASK synthesis cache segfaults: `Synthetic.seen` holds `TermId`s valid only in the
  producing task's pool. Per-task is the widest sound scope.
- caching the obligation-wrapped synthetic decl across tasks is wrong:
  `syntheticObligations` reads the live walk.
- instance-path expansion cannot move to a task arena: its result is shared across instances
  through `expand_cache`.

**Auditing an arena lifetime:** `check --audit-task-arenas` backs every task arena with
`std.heap.page_allocator`, so a stale read faults at the access instead of reading reused memory.

Measure with `check --perf` (event counters) and `check --perf-memory` (allocations per allocator
and per call site; stacks in a `-Dframe-pointers=true` build). Both are safe at any `-j`.

## 57. A model that nothing cites is never resolved

A `model` block naming an import the file does not declare passes a full `check`. The same
block, once cited, fails with `reference not found`. Probe: add a model mapping `nothing.Sort:
Nat` to any file and cite it nowhere.

So a rename can leave stale names in an uncited model that no gate reports, and a test that
expects `check --fast: OK` for a newly added model says nothing about the model's names. An
uncited `fact X = ns.y` is likewise never resolved.

## 58. `fmt` reflows tokens; refactor it to render the parsed AST

`src/fmt.zig` imports only the lexer. It never parses: it reflows the token stream (line
breaks, indentation, spacing) and formats whatever lexes. The one AST-to-source printer is the
`Renderer` in `src/debug/accelerant.zig`, which reprints a generated certificate. So the repo
has two printers that can disagree about canonical layout, and the one users run cannot see
structure, only tokens.

Refactor `fmt` to parse the file and render the AST. What the token approach gives today and an
AST renderer must keep:

- **comments**, standalone and trailing — the AST carries none;
- **the author's line breaks inside a statement**, which `fmt` preserves on purpose;
- **files that do not parse** — `fmt` formats them now; an AST renderer would need a
  fallback or a parse error.

The certificate `Renderer` would then share the AST printer. One known wart there to fix on
the way: it picks between ` HEAD` and `(theory)` after the rule word by comparing the rule's
text with `"instantiation"` and `"specialize"`; the AST should record which form was parsed.
