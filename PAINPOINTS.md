# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it. (Consolidated from the per-chapter
`CHAPTER{5,6,7,9,10,11,17}-PAINPOINTS` logs; their git history holds the per-chapter narrative.)

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too. The "resolved" ledger at the
bottom keeps one line per removed entry so nobody re-derives it.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry, recorded in the ledger. No number appears twice; a new entry takes the next unused number.

**Every defect and boundary entry (Parts 1–3 and 5) was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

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

## 3. The convolution layer is restated once per carrier

ℝ[x], ℂ[x], F[x], ℤ_n[x], ℤ[x], ℚ[x] each declare their own `convolution` definition block —
six now (`std/{real,complex,field,integer,rational}/polynomial.b4m`,
`std/integer/polynomial/mod-n.b4m`), each with its own `convolutionZero`/`convolutionSucc`.
Character-for-character identical but for the coefficient sort's name.

The duplication is in the INSTANTIATION MECHANISM, not the abstraction:
`std/ring/polynomial.b4m` is genuinely generic (`sort R` abstract, all 19 theorems over an
arbitrary commutative ring). What is missing is any way to say "`ring_poly` at coefficient
sort `Q`" and have the sort and its axioms come into being.

Same shape, same cause: **`Seq` is re-postulated per carrier** — 15 `std` files declare a
primitive Seq-like sort or an `at` of their own. And **`disequalityIsSymmetric` has no general
home**: it is proved once, over `Element`, in `std/permutation/alternating.b4m`, and
`std/set/finite.b4m` documents that it cannot reach it.

**What would have saved the time on the ℚ[x] instance:** a `--library` check that a declared
`oper` with no axiom mentioning it is flagged. `mulRatPoly` was mapped but LAWLESS, and nothing
said so — the probe was `fieldpoly.convolution` rejecting a `QPoly`.

## 4. A theorem-SCHEMA across a model: two traps that read as an impossibility

A schema DOES cross a model. The citation supplies its arguments right after the cited name,
the slot `instantiation NAME(args)` uses:

    [using model(M) src.schema((fun i: Index => <rhs>))]

and inside a schema body the arg-free form works, the citing schema's own parameters standing
in. Outside one, the arg-free form is rejected with a message naming both fixes
(`tests/cases/model/schema/model_schema_bare_cite_rejected.b4m`). What remains are two traps:

- **`instantiation` and `model(M)` cannot both appear.** `[using model(M) instantiation
  src.sch((fun …))]` fails with "`[by model(M) …]` cites exactly one transferred theorem" —
  note the message even spells the wrong keyword — because the single schema slot already holds
  the model name, so `instantiation` lands in the REF slot. The working form omits the keyword.
  The error reads like a refusal of the combination and is really a surface conflict.
- **A schema's abstract sorts do not unify with concrete ones.** Instantiating without a model
  gives `expected sort 'Index', got 'Nat'`. The model is what remaps them, so the two features
  are not alternatives — the model is REQUIRED for a cross-sort use.

`std/rational/natural-wellordering.b4m` is the corpus example: ℤ's `nonnegWellOrdering` on ℚ's
cut, its own schema parameter passed along as `(fun z: Rat => prop(z))`.

## 5. ℤ_n's modulus is a single `const N`, so there is no FAMILY of cyclic groups

Re-probed: `std/integer/mod-n.b4m:52` still `const N: Int`. Theorem 9.21 compares ℤ_m × ℤ_n
with ℤ_mn for VARYING m and n — three members of a family indexed by the modulus.

This is deliberate: memory `zn-via-models-spike` settled that indexed sorts are NOT the
answer. The cost is that a theorem whose content is a relationship BETWEEN moduli is out of
reach, and §9.2's headline result is exactly that.

## 6. A size does not travel along an isomorphism, and Lagrange is stated over LISTINGS

`size`/`hasSize` exist for sets (`std/set/finite.b4m`) and serve group and subgroup orders
through a group on `element.Element` (`std/group/size.b4m`, `std/group/sized-group.b4m`). What
is not built on top of them:

- **|G| = |H| across an isomorphism.** Nothing transports a size along φ, though φ being
  injective and surjective makes it reachable. Theorem 9.6 (4) and (5) are the same shape: the
  machinery exists over ONE group and does not travel along φ.
- **Lagrange in terms of `size`.** `std/group/lagrange.b4m` states |G| = [G:H]·|H| over
  listings (`lagrangesTheorem` quantifies over `reps`/`h_listing` sequences and their lengths),
  per the §6.2 convention; no bridge restates it over `size`.

## 7. No STRUCTURAL query, so a differently-shaped twin is invisible

2303 theorems across 363 `std` files is past what a reader holds. Cost a theorem written twice (90
lines of `powerSequenceExists` before finding `powersAreListed` in `std/group/counting.b4m`) and three confident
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

## 12. An UNINSTANTIATED SCHEMA reports "0 theorems proven" and exits 0

A schema's body is checked at its instantiations, so a schema no instance exercises is as
unverified as a hole while looking green. `std/permutation/listing.b4m` therefore ends with a
concrete instance to drive the chain. Not a bug by the current design — worth a diagnostic.

## 14. `polynomial`'s hardcoded rules cite source-space formulas under a transfer

The hardcoded rule set cites ring lemmas by well-known NAME with SOURCE-SPACE formulas, and
`arithmetic`'s certificates do the same. Under a transfer through a GUARDED model the cited name
resolves to the relativized law (`isInteger(n1) -> …`), which the guard-free claim does not match,
so the step fails.

A citation says where such steps take their laws instead:
`[using model(M) src.thm arithmetic(integer <- rational) polynomial(integer <- rational)]` (GUIDE,
`TACTIC: model`). `std/rational/` writes it on each transfer through `IntRatsAreInt` that has such steps.

**The theory on the right of `<-` must state every rule the tactic can cite, not the ones one run
cites.** A certificate sorts summands by interned symbol index, which follows the schedule, so the
same step may cite `addNegLeft` in one run and `addNegRight` in the next. A theory missing one of
them passes most `check`s and fails the rest. The rule names are the string literals in
`Arithmetic.zig`'s `pushAdditiveElim` and in `polycanon.zig`.

## 15. A model target must be a SYMBOL or a `define`, not an inline expression

`ring_poly.ONEP` cannot map onto `monomial(oneF, ZERO)` written in the block. A local
`define` naming the expression works as the target (`tests/cases/model/model_define_target.b4m`),
as does a declared `oper monomialOne()` with a defining clause (`std/field/polynomial.b4m`).
Cheap once seen, but the diagnostic misleads: an applied term in target position parses as the
guarded-const form, so `src.UNIT: comb(E, E)` reports "the `(…)` guard-witness form is only
valid mapping to a CONST; 'comb' is not a constant" — nothing says "name the expression".

## 16b. The index-arithmetic lemmas live in the wrong file

`indexSplits`, `belowTheBaseIsBelowTheSum` (theorems) and `indexPastTheBase` (a lemma) are pure
Peano-order facts — "an index below base+m is either below base or is base+j for some j<m" —
with NO permutation content, but they are declared in `std/permutation/count.b4m`. They belong
in `std/peano/ordering.b4m` (or a `std/peano/block-index.b4m`). Mechanical move.

They are proved once and imported, so the cost is the misleading dependency: five `std` files
import `permutation/count.b4m`, and a block decomposition over any carrier imports the
permutation counting theory for these Peano facts.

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
reducing the member check to a `declOf` lookup. It is still wrong: `[using theory(I) thm]`
exists so a proof pulls in exactly the facts it NAMES instead of traversing the file tree.
Parsing at every import makes each of std's ~1500 `theory` declarations a traversal root and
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
block rather than by a `pred` + named `axiom`, whether the block is local or aliased from
another file:

    error: 'p' names an identifier, not an axiom/theorem

`specialize` reads its head's STATEMENT, and a definition clause is not a stated fact — it is
reached only through its mangled clause name, which `[by definition(N) p]` forms and a
`specialize` head does not. The diagnostic is accurate but does not say that the route is
`definition`.

Workaround: cite the clause directly with `[by definition(0) p]` (same file) or
`[using theory(I) definition(0) p]` (across a file boundary) and `apply_at` that, or keep the
`cite`/`apply_at`/`modus_ponens` tower. Four such towers in
`examples/music-of-primes/trace-formula/trace-formula.b4m` could not be collapsed for this
reason, where seven citing holes and theorems collapsed to one `specialize` each.

Repro: `pred p(x: T): p(x) iff q(x).` then `[using specialize p(C)]` at a step claiming
`p(C) iff q(C)`.

Whether this is worth fixing is a design call: a one-clause `iff` definition has an obvious
statement to hand `specialize`, but a multi-clause `oper` definition does not, so the fix
would have to be clause-indexed (`specialize p.0(args)`) or restricted to the single-clause
case. Deferred, not diagnosed as a bug.

## 16g. A NEGATIVELY self-referential pred definition is accepted, and is inconsistent

The one definition-block shape the well-formedness obligations do not cover
(`design/definition-wellformedness.md`, "An `oper` block cannot be unsound; a `pred` block
can"). A self-referential clause is RECURSIVE, so it owes `termination(<theory>):`; supply that
obligation as a cited hole and the contradiction goes through:

    pred q(n: Nat):
      q(n) iff (not q(n)).
      termination(peano): { qTerm, qGrounded }
    hole qTerm cites "…": forall n: Nat; qGrounded(n)

    theorem anything: q(ZERO) and (not q(ZERO))
    proof
      @def | forall n: Nat; q(n) iff (not q(n)) [by definition(0) q]
      @at  | q(ZERO) iff (not q(ZERO))           [by apply_at(ZERO) def]
      @conclusion | q(ZERO) and (not q(ZERO))    [using tautology at]
    qed

Checks, and `check --axioms <file> anything` reports only `q (clause 0) — DEFINITION`: the
assumed termination fact is not in the theorem's closure, so the audit of the contradiction
names nothing to weigh. NOT a kernel soundness bug — the clause is a user-written axiom and the
kernel does as told — but the tool neither prevents nor discloses it. (The termination
obligation itself is unprovable here, since the generated `qGrounded(n)` is characterized only
by `qGrounded(n)`, so an honest author is stopped; one who assumes it is not warned.)

### What distinguishes the sound case

A recursive pred definition constrains a truth assignment. A POSITIVE one always has a
solution (`q(n) iff q(pred(n))` is satisfied by everything-true), so it is consistent. A
NEGATIVE one — the defined predicate appearing under a `not`, or on the left of an `->`
within its own body — may have none, and the above has none.

So the criterion is POLARITY, not termination: the defined symbol must occur only positively
in its own clause bodies. That is a syntactic check on the clause, and unlike a termination
heuristic it is not an approximation of something harder — positivity IS the condition.

### Scope

No corpus pred definition is negatively self-referential, so nothing is broken today. The
generated termination predicate cannot exhibit it either — the generator only substitutes
`f(t) -> isGrounded(t)` at call sites, so the predicate appears exactly where the function did
and can never land under a negation.

This is therefore a hazard for HAND-WRITTEN preds only, and the fix is small: reject a clause
whose body mentions the defined predicate negatively.

## 17b. `specialize` cannot compose with `theory(I)` — the trust seam's biggest hole

`[using theory(I) thm]` is documented (`GUIDE.md`, `### TACTIC: import`) as the file-boundary
**trust seam** and the ONE way to cite an imported fact; a qualified `[by cite lib.thm]` is an
error.

But `specialize` takes no `theory(...)` form, and its HEAD may still be qualified.
`[using specialize theory(src) unitLeft(UNIT)]` is a parse error (`expected ']', got '('`),
while `[using specialize src.unitLeft(UNIT)]` checks — so an imported `forall` theorem needed at
concrete arguments is cited off the seam, through the one qualified form the import rule did
not close.

**Measured:** ~2000 `using specialize` steps in `std`/`aata` name a QUALIFIED (cross-file)
head, against ~3600 uses of `using theory(`. So over a third of cross-file citation bypasses the
seam, for the one reason the seam most wants to cover — the step is mechanical, so `--fast`
could trust it as a unit but instead re-checks each one.

The fix is additive: accept `theory(I)` as a prefix on `specialize`'s head, resolving through
`I`'s namespace exactly as the `import` tactic does, and mint the same seam. Nothing about the
specialization changes; only which trust record it carries.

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
(`src/Engine/ProveTask/Elab.zig`, "is not mapped by the model") and the undischarged axiom
(`src/Engine/ProveTask/Prove.zig`, "the model does not discharge") both name the entity, both
sorts, and the exact syntax to add. This case should match them.

Fixture: `tests/cases/model/guarded/model_guarded_noclose.b4m` (its header comment quotes a
"cannot prove 'good(WOT)'" message; the one emitted is the claim mismatch above).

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

## 19. `specialize` cannot discharge a LATER antecedent while leaving an earlier one open

The hypotheses handed to `specialize` are matched by content, so their order does not matter
(`law: forall x; p(x) -> q(x) -> r(x)` specialized with `q`-step then `p`-step gives `r(C)`).
What it cannot do is SKIP one: handing over only the `q` step and claiming `p(C) -> r(C)` fails
with "the claim does not match the instance's conclusion … instance: p(C) -> q(C) -> r(C)" —
nothing was discharged. `gaussLemmaAtDOne` has seven antecedents with the scaling equation
SIXTH, which is exactly this shape.

**What works: claim the instance VERBATIM — every antecedent included — then discharge the one
you have with `tautology`**, which consumes an implication by CONTENT rather than position.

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
`pushTriple` (`src/Accelerants/polycanon.zig`) pushes the assoc/comm/swap triple for BOTH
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
- **A DECLARED nullary `oper` takes no parens; a nullary `pred` does**, and so does a nullary
  `oper` DEFINED by an implicit clause (entry 50).
- **`theory(X) law` yields the whole UNIVERSAL**, so every use at concrete arguments needs a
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
- **Right-hand companions go missing in pairs.** ℤ_n has `addInverseLeft` and no right form
  (`std/integer/mod-n.b4m`; the affine proof derives it inline in three steps). It is two lines
  from its left twin plus commutativity. When a layer is built to satisfy one consumer's
  left-handed proofs, the right forms never get written — add both while the file is open.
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
- **Normality ORIENTATION.** std states it `inN(n) -> inN(g n g^-1)`; Judson writes
  `h^-1 n h`, which is the axiom at `g = h^-1`, so reaching his form needs an
  `invInvolution` rewrite.

## 23f. `arithmetic` DECIDES linear ℝ goals but can certify none of them

The decision procedure is sort-agnostic, so a LINEAR order goal over ℝ is in its fragment —
and no certifier covers it:

```2b4m
theorem addPreservesOrder: forall a, b, c: Real;
  lessThan(a, b) -> lessThan(add(a, c), add(b, c))
  … [using arithmetic(real)]
```

- **`--fast`: PASSES.** The decision accepts it.
- **strict: FAILS** on the certifiers, all four declining by shape:

```
'arithmetic' is valid but no certifier could prove it here:
  - equation/order/exists: form not in certification scope
  - mixed-skeleton: form not in certification scope
  - farkas: form not in certification scope
  - cooper: form not in certification scope
```

So the limit is neither the carrier nor `div` (`'div(sub(top, v), TWO)' is outside linear
arithmetic` is a separate, correct refusal): no certifier handles an ORDER goal over a
non-ℕ/ℤ carrier. `arithmetic` is therefore unusable over ℝ in strict mode, and the hand-rolled
ℝ order lemmas are the only route.

**What would close the gap:** a certifier for linear order goals over an ordered field,
emitting the field's own order axioms (`lessThanAddBoth`, `lessThanSubRight`, transitivity) the
way `farkas` emits ℤ's. The decision already says which goals it would serve.

**Why it matters:** the ℝ order-arithmetic steps in
`std/real/continuity/extreme-value.b4m` (shift, rejoin, regroup, fold) and the hand-rolled ℝ
order lemmas across the analytic layer would each collapse to one step.

---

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
ones: their inner `termHash` hashes ordinary fvars by NAME (`src/Engine/ProveTask/Schema.zig`, `termHash`), and those carry
the prover's `#<n>` disambiguation suffix whose numbering follows the demand schedule — three
runs, three hashes. Stable under `-j1 --sync-io`. So a hash quoted from a parallel run may be
undecodable in principle, not merely unmatched.

**Two shape facts.** An accelerant instance is named `specialize{A}{B}` — TWO brace groups,
because the synthetic schema is itself `specialize{A}` and `instanceHash` wraps that; the LAST
group is the instance hash. And which instances exist depends on what the run demanded, so a
hash from `check <file> <thm>` need not appear in a whole-file check — hence the optional
theorem argument, which the no-match message points at.

**One hash can decode to SEVERAL instances** — a universe one and a model-transferred one, the
latter printing its source-space arguments too. Reporting one side would mislead, which is what
the plan warned about and is now visible rather than theoretical.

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
   `std/rational/polynomial.b4m`'s `addRatPolyCoeff` via `[using theory(qpoly) addRatPolyCoeff]`,
   invisible to any check scoped to the declaring file alone — only the full `check std
   --library` sweep surfaced it, as `reference not found`.

**A fourth, procedural lesson, costlier than any single misfire:** counting bare OCCURRENCES of
a name (`grep -c`) as a proxy for "has a real citer" is unreliable — a name can appear exactly
twice (declaration + manifest line) and still be dead, or appear exactly twice and have one of
those two be a REAL citation inside a sibling theorem's proof. The only trustworthy test is
reading what surrounds each occurrence, or — cheaper and in the end what actually caught both
misses in this session — running the real `check`, which fails precisely and immediately
(`reference not found: 'evalRatPolyZero'`) when a citer survives a deletion that should not have
happened. **Treat `2b4m check` as the adjudicator, not a confirmation step** run once at the
end: run it after EVERY file's batch of deletions, not after the whole sweep.

**What this implies for any future sweep, mechanical or by-hand:** before deleting a
zero-citation theorem, check (a) the file's own header for an enumerated/headline promise naming
it, (b) whether its comment reads as a definition-exerciser rather than a deliverable, and (c)
the FULL corpus (not just the declaring file) for both a prose cross-reference and a real
`using theory(...)`/`using model(...)` citation. Then run the real checker on the file
immediately — never batch several files' deletions before checking any of them.

**TWO OF THE THREE FAILURE MODES NOW HAVE TOOLS, and the third has a keyword — but the corpus
has not been swept, so this entry stands.**

- **Mode 3 (a hidden cross-file citer) IS SOLVED.** `2b4m query cites <file|dir>` reports every
  citer of an export AT ITS STEP, across the whole corpus in under a second, and sees the
  `using theory(...)` and `model` `<-` routes a per-file grep cannot. The fourth procedural
  lesson — that `grep -c` on a name is unreliable — is answered by the same command.
- **Mode 2 (the axiom-exerciser) HAS A REMEDY, APPLIED.** `exercise` is a declaration that a file
  check runs but nothing may cite, so an exerciser declared that way is not indistinguishable from
  dead code. The pre-commit hook refuses an uncited `std` theorem.
- **Mode 1 (headline framing) IS STILL A JUDGEMENT.** No tool can tell "the point of this file"
  from "nothing needed it yet". The resolution is the same keyword applied the other way: cite
  the headline in the theory's `examples.b4m` so it HAS a citer, which is what makes a remaining
  `(uncited)` a real signal.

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

# PART 5 — LATER ENTRIES (not yet filed under a part above)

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
`std/ring/binomial.b4m`.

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

## 40. Single-letter binders spent against their conventional reading — the residue

`agents/style-guide.md` ("### Variables") reserves single letters by what the variable is, as a
CLOSED list. The large violation classes are gone (`z: Real` and `z`/`p: Point` are now
sanctioned readings; `p`/`q` at sort `Fn` swept). What remains:

- **`w` at sort `Real`** — `w` is reserved for complex numbers and vectors. Eight sites:
  `std/real.b4m` (4: lines ~581, 1030, 1033, 4556) and `std/real/exp/continuity.b4m` (4).
- **`p, q, r: Fn`** — one site, `aata/1.2.2-functions-exercises.md`; check against the
  transcription exception before renaming.

Renaming a statement binder forces the matching proof binder, so fix each per file with
`2b4m edit rename-binder`, against a green tree, not during a proof build.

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
  [using theory(peano_order) lessOrEqualIsGapExistential]
```

then `witness` the gap, `equiv_converse`, `modus_ponens`. Four steps for what should be one —
the route `std/real/exp.b4m`, `std/real/trig.b4m` and the series files take wherever they
need `n <= n + g`.

**Fix criteria.** Two independent things: (1) report "valid but not certifiable here" rather
than FALSE whenever the decision procedure declines rather than refutes — a wrong-direction
verdict is worse than no verdict; (2) find why a variable addend leaves the fragment at all,
since `n <= n + g` is the canonical Presburger example.

## 42. `edit move` does not rehome an import the destination aliases differently — MIGHT NOT BE PAINFUL

**Live, and deliberately so.** Recorded for visibility, not because it is known to hurt: nobody
has yet hit it on a move that mattered, and the entry exists so the next person who does has the
reasoning rather than rediscovering it.

`move` localizes everything naming the DESTINATION — `[using theory(D) f]` becomes
`[by cite f]`, and a theory selector `[using polynomial(D)]` loses its parenthetical, since a
file spells its own theory bare and cannot import itself. What it leaves alone is an
`theory(X)` for any OTHER theory: if the destination aliases `X` under a different name, or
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
deliberate and documented (`src/Engine/ProveTask/Elab.zig:1647`); what is missing is a signpost,
because the diagnostic names a guard the proof visibly discharges three lines above.

**THE SYMPTOM.** A step instantiates a quantified fact whose conclusion mentions a guarded
application — `pow(TWO, e)`, `recip(x)`, `sum(s)` — and the checker reports

    error: unproved obligation: 'lessThan(ZERO, TWO)'

with the column pointing at the REFERENCE, not at the step's own formula. The guard is already
a step in the same proof, at the top level and before the citation. Moving it earlier, later,
immediately adjacent, or passing it to `specialize` as an extra ref changes nothing.

**THE MECHANISM.** A `specialize` instance re-elaborates its conclusion with the knowledge
table DETACHED (`syntheticObligations`), so a guard in that conclusion is owed in a context
where *nothing has been taught*. No step can reach it. `Elab.zig:1647` states it directly —
"through a `specialize`, the instance re-elaborates that guard with the variable FREE and
nothing taught" — and `Elab.zig:659`'s comment records the same asymmetry from the other side:
"Before this the same term checked in a plain step and failed through `specialize`."

**HOW TO SEE IT IN ONE RUN.** Flip `const guard_trace = false` to `true` at
`src/Engine/ProveTask/Elab.zig:771` and rebuild. The trace line carries the decisive field:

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
rather than varying the surface. A reproducer that does fail: in
`std/real/sequence/series/p-series.b4m`, rewrite `@the-condensed-at-s`'s
`[by apply_at(exponent, s) the-condensed-term]` as
`[using specialize the-condensed-term(exponent, s)]` and the check reports
`unproved obligation: 'lessThan(ZERO, TWO)'`.

## 44. A CROSS-NAMESPACE MODEL'S MISSING `<-` REPORTS AS TWO IDENTICAL FORMULAS

**Live; the fix is a RENDERER change, and the workaround is `2b4m debug model`.**

**THE SYMPTOM.** A model block maps a source file's alias (`src.Value: Complex`) and transfers
a theorem whose proof cites a fact from a namespace the block never mentions — here
`[using theory(series) aPartialSumAppendsTheNextTerm]`, ℝ's series layer. The rejection is:

    step claims 'forall s: Series; forall k: Nat; sumUpTo(s, succ(k)) = add(sumUpTo(s, k), term(s, k))'
    but the axiom derives 'forall s: Series; forall k: Nat; sumUpTo(s, succ(k)) = add(sumUpTo(s, k), term(s, k))'

Byte-for-byte the same string on both sides. The two `Series` are DIFFERENT SORTS — the
claim's resolved through the model to `complex/sequence/series.b4m`'s, the axiom's is still
`real/sequence/series.b4m`'s, because that namespace was never mapped and an un-overloaded
entity maps to itself — but `InternPool.sortName` (`src/InternPool.zig`) prints the bare
`name` StrId with no namespace, so the reader is shown a tautology and told it failed.

**THE MECHANISM, which is correct.** A transfer re-proves the SOURCE BODY under the overlay.
Every fact that body reaches — by `theory(X)`, by a tactic's certificate (`polynomial(real)`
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
failure site (the kernel's claim-vs-derivation check, `src/kernel.zig`, holds both terms); only the
rendering discards it.

**WHAT IT IS NOT.** Not alias collapse, not composed-model depth (2 and 3 both verified
working), not definition blocks in an inner layer, not ℂ being built from ℝ — each was tested
in isolation with byte-aligned fixtures and ruled out. Three wrong diagnoses were made before
`debug model` was consulted; consult it first.

Fixture: `tests/cases/model/alias/model_alias_two_roles_series.b4m` (the passing form). Deleting its
`series.aPartialSumAppendsTheNextTerm <- …` line reproduces the identical-formulas rejection.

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

## 49. FACTORIALS AND NUMERAL ORDER ARE NOT CERTIFIABLE, AND A LONG PROOF PAYS FOR IT EVERY RUN

**WHAT HAPPENS.** Over ℕ, `arithmetic(peano)` certifies a ground numeral EQUATION, but not a
ground ORDER fact over products, and nothing evaluates a factorial. All with `succ`-tower
operands:

| goal | verdict |
|---|---|
| `mul(2, 3) = 6`, `add(3, 3) = 6` | certifies |
| `lessThan(mul(2, 3), mul(2, 4))` | `'arithmetic' is valid but no certifier could prove it here` |
| `factorial(3) = 6` | `'factorial(succ(succ(succ(ZERO))))' is outside linear arithmetic` |

`polynomial(peano)` does not fold numerals at all: it expands `2·3` to
`add(3, 3)` and then reports `sides expand differently: 'add(succ(succ(succ(ZERO))),
succ(succ(succ(ZERO))))' vs 'succ(succ(succ(succ(succ(succ(ZERO))))))'` — it normalizes the
product but has no rule that folds a `succ` tower.

So every factorial, and every numeral order fact (over ℝ none certifies — entry 23f), is
hand-unfolded from the recursion axioms: `factorialSucc` per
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

## 50. An IMPLICITLY defined constant needs a nullary `oper` WITH PARENS, and the error does not say so

A constant pinned by a description rather than adjoined — π as the least zero of `cos` in
`[0, 2]` — needs an implicit definition block. `const` cannot carry one (`const NAME: Sort`
is the whole of its grammar), so the route is a nullary `oper`. An EXPLICIT clause accepts the
bare form (`oper c => Real: c = ZERO.` checks), but an IMPLICIT one does not:

```
oper halfPi => Real:                 // error: cannot infer the sort of 'halfPi':
  mul(ONE, halfPi) = ZERO.           //   it fills no argument of a declared symbol in this clause
oper halfPi() => Real:               // parses
  mul(ONE, halfPi()) = ZERO.
```

The diagnostic is about sort inference in the clause, which does not point at the missing
parens — the bare name in an implicit clause is read as an unbound variable, not an
application. The convention itself is documented (`agents/2b4m-cheatsheet.md`, "Declaration
keywords": a DEFINED nullary oper writes its parens); the message should name it.
`std/real/trig/pi.b4m`'s `HALF_PI()` and `pi()` are the corpus instances.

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

**A related symptom, now unreproduced** (ledger: the intermittent `'dist' is a define` in a
full sweep): also model-target resolution reaching a not-yet-ready entry. If it recurs, check
whether this is it.

Not re-probed 2026-12-15: the canary needs repeated library sweeps.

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

**The pre-commit uncited-theorem check is a pure citation query** (`query cites std std` in
`.git/hooks/pre-commit`), so an exerciser declared as a `theorem` reads `(uncited)` and blocks
the commit; declare it an `exercise`, which nothing may cite and the query does not list. Before
DELETING anything this category might contain, the honest discriminator is still "would
deleting this orphan a `--library` declaration?", which is only answerable by trying it.

## 56. `check std --library` peak memory: the run arena is never reset

`ctx.arena` lives for the whole run and is never reset (`src/Context.zig`: "the process-lifetime
main arena"), so anything allocated there accumulates across every file in a directory sweep.
Peak RSS for `check std --library` is ~2.1 GB after per-task arenas, a per-task synthesis cache,
an expansion cache keyed by source-formula pointer, a delaborate memo that keeps the interned
term DAG shared, a per-run expansion memo, and `tautology` certificates that cite a premise
subformula instead of case-splitting on its atoms. What is still open is marked below; the rest
is the guidance those fixes produced.

**THE SHAPE TO WATCH FOR:** anything deterministic per (task, step) that lands on the run arena
is multiplied by the re-drive count — a ProveTask's walk re-drives every step on each resume.
Cache it per task, or allocate it on the task arena so it dies at conclusion
(`Expand.Options.out_arena`).

**A TRAP FOUND ON THE WAY: do not hoist a certificate's excluded-middle lemma to its root.**
`atom or not atom` depends on no branch assumption, but STATING it can depend on a branch's
guard — an atom `recip(z) = w` owes `nonzero(z)`, which an enclosing arm has assumed and the
root has not. Hoisting fails with `unproved obligation`.

**STILL OPEN:** ~1.9 GB of `ast.Step` list growth at two `addOne` sites, measured before most of
the fixes above — re-measure first.

**FOUR DEAD ENDS — each fails for a structural reason, so do not retry as-is:**

- memoizing `expandExpr` by source formula is UNSOUND, even with file and model in the key:
  expansion reads the Expander's live `locals`/`scope` (proof-local `fix`/`unpack` names),
  which are not in `Env`. A repeated expansion has to be fixed by removing the repeated CALLS.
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

## 58. Two printers of 2b4m source can disagree

`2b4m fmt` prints a parsed file through the AST's `render` methods (`src/ast.zig`), which read
the tree as written, comments included. `debug accelerant` prints a GENERATED certificate through
its own `Renderer` (`src/debug/accelerant.zig`), because a synthetic declaration's tokens have no
source text: their names live in the interner, and no parentheses are recorded, so it has to work
out where they are needed. The same construct can therefore come out in two layouts.

Giving `Canvas` a way to spell a token that has no source, and the `render` methods a way to add
the parentheses a generated tree needs, would let the certificate printer go.

## 59. A multi-arm definition block owes NO `consistency:` obligation, so its arms may disagree

`consistency:` is checked when written (a mismatching theorem is rejected) but never DEMANDED.
A block whose arms overlap and disagree is accepted in strict and `--library`:

```2b4m
sort S
const A: S
const B: S
pred p(a: S)
axiom tot: forall a: S; p(a) or p(a)
oper f(a: S) => S:
  f(a) = A when p(a);
  f(a) = B when p(a).
  totality: tot
```

Both `forall a: S; p(a) -> f(a) = A` (`by definition(0) f`) and the `= B` clause prove, so any
`p(c)` yields `A = B`. `totality:` IS demanded for the same block (drop it and the block is
rejected), so the asymmetry is the gap: demand one `consistency:` entry per overlapping arm
pair, with `_` for the pairs the tactic closes.

## 60. Two `_` entries in one `consistency:` list share one certificate

`syntheticName` in `src/Accelerants/DefinitionConsistency.zig` keys the generated proof on
`c.rule.start`, which every staged `_` entry shares, so the second `_` reuses the first pair's
certificate. Repro (`check --draft`):

```2b4m
sort Element
hole swapOverlapAgrees: forall x, u, v: Element; (x = u and x = v) -> v = u
oper swap(x: Element, u: Element, v: Element) => Element:
  swap(x, u, v) = v when x = u;
  swap(x, u, v) = u when x = v;
  swap(x, u, v) = x when x != u and x != v.
  consistency: swapOverlapAgrees, _, _
```

The third pair fails with `step claims '…(x = v and (x != u and x != v)) -> u = x' but
instantiate derives '…(b1 = b2 and (b1 != b2 and b1 != b3)) -> b3 = b1'` — pair (0,2)'s
statement. One `_` works.

## 61. `consistency:` on an IMPLICIT block loses the sort of a binder

An implicit block (`existence:`/`uniqueness:`, e.g. the `swap` at `std/set/finite.b4m:157`)
given a `consistency:` list reports `cannot infer the sort of 'x': it fills no argument of a
declared symbol` on its clauses; the same block without `consistency:` checks. The synthesized
pair obligation appears to drop the left-hand side, the only place `x` fills an argument.

## 62. A guard in a DISCHARGED conclusion is not found when it is derived from an antecedent

`tests/cases/accel/guard_in_discharged_conclusion_from_antecedent.b4m` (red on purpose): a
guarded `div` in a discharged conclusion, with its guard `nonzero(sub(z, a))` DERIVED from an
enclosing `z != a`, fails `unproved obligation: 'nonzero(sub(z, a))'`. The same term as an
ordinary step, guard derived above it, passes; so does hoisting `assume nonzero(sub(z, a))`
into its own antecedent. The elaborator could search derived steps here as it does for a
non-discharged step.

## 63. A schema's FUNCTION argument cannot say that it stays inside a guarded sort

`std/peano/indexed.b4m`'s `mappedListExists(f(Item) => Item)` transfers to any carrier whose `Item`
is an ordinary sort: `Points`, `SetSeq` and group sequences all cite it. At permutations, where
`Item` is `Perm` (`Fn where invertible`), the citation
`indexed.mappedListExists((fun a: Perm => compose(f, a)))` fails inside the transferred proof with
"cannot discharge the guard premise 'invertible(compose(f, at(s, ZERO)))'". The refusal is right: the
proof applies `f` to an entry and needs the result in `Item`, and nothing in the citation says the
map preserves `invertible`. A model's symbol mapping has a place for that (`at -| atIsAPermutation`);
a schema argument has none.

The cost is `std/permutation/sequence.b4m`'s `mappedSequenceExists`, which repeats the container's
induction by hand.

---

# RESOLVED AND REMOVED (ledger)

One line each, so nobody re-derives them. Chapter of origin in brackets.

**Removed in the 2026-12-15 re-probe** (entry number in brackets; the numbers stay retired):

- **A definition's `consistency:` entry was not validated** [11b] — FIXED: `--library`
  synthesizes the obligation and compares it to the named theorem
  (`tests/cases/definition/library-consistency-mismatch/`).
- **`polynomial` cannot see inside a term with a Nat subterm** [13] — FIXED: `polynomial(rational)`
  certifies an identity over `power(s, k)` with `k: Nat`.
- **A definition block cannot infer a clause variable's sort under an existential** [16] — FIXED:
  `inImage(s) iff (exists g: G; s = lam(g))` checks as a block.
- **No way to mark an `axiom` as a DEFINITION** [16e] — DISSOLVED, as the entry predicted, by the
  fix to 16/23b: a quantified body (nullary `pred` included) now fits a definition block, which
  `--axioms` reports as `— DEFINITION`.
- **A definition block lets a user build an inconsistent system** [16f] — FIXED for `oper`
  blocks: an implicit clause must name `existence:`/`uniqueness:`, and the checker synthesizes
  both and rejects a named theorem stating anything else (the `bogus`/`trivial` repro fails
  with both sides printed). The `pred` residue is entry 16g.
- **`2b4m check tests/cases` is a runaway** [17] — the whole fixture tree now finishes in ~40 s
  at ~3.3 GB peak RSS.
- **`tautology` cannot push NEGATION THROUGH A QUANTIFIER** [21b] — FIXED by the
  `quantifier_negation` accelerant (`### TACTIC: quantifier_negation` in GUIDE.md).
- **A REFINED BINDER and a REFINED RESULT cannot both be used in one law** [23c] — RESOLVED with
  23d: the certificate claims what the kernel derives and names the undischargeable guard
  (`tests/cases/sorts/simplify_refined_result_arg.b4m`, now a rejecting fixture); a closure fact
  that must be CITED takes the unrefined result sort plus a stated closure fact.
- **An operation whose closure must be CITED returns the UNREFINED sort** [23d] — the rule above;
  never an engine gap.
- **The `Fn` re-root's cost is relativization** [23e] — MOOT: the re-root aliasing `Fn` to the
  unrefined relation sort was not taken; `Fn` is primitive in `std/function/homogeneous.b4m`
  (see the re-root ledger block below).
- **A DEFINITION BLOCK cannot have a QUANTIFIED body** [23b] — FIXED:
  `tests/cases/definition/quantified_body.b4m` checks strict and `--fast`.
- **INTERMITTENT `'dist' is a define` during a full sweep** [38] — the site (a model `:` target
  naming another file's `define`) no longer exists in `std`, and the mechanism probed under 47
  now resolves uniformly; never reproduced on demand. Entry 53 keeps the look-alike.
- **`--fast` rejects a model that discharges a definition block on ℂ** [45] — FIXED:
  `check --fast std/complex/sequence/series.b4m` passes with `absolute.sub <- complex.sub`.
- **A model `:` mapping onto another file's `define` elaborates only at the check root** [47] —
  FIXED: a model mapping a source symbol to a qualified, parameterized `define` in a third file
  checks both rooted at the model's file and through an importer that re-proves the transfer.
- **`--fast` rejected two definition-block forms strict accepts** [52] — both FIXED
  (`definition_consistency` admits under `--fast`; `[using theory(I) definition(N) f]` forms the
  clause name on both `--fast` admit paths), gated by the definition fixtures under `--fast`.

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

## 64. Aliasing ℤ's `nonneg` makes `--fast` accept false claims about ℤ

`arithmetic` takes a `nonneg` predicate in the proving file as a request to assume every variable of
the sort nonnegative. ℕ means that; ℤ's `nonneg` is an ordinary predicate that negative integers fail.
A file with `pred nonneg = integer.nonneg` therefore has
`forall a: Int; nonneg(a) or lessThan(prev(ZERO), a)` accepted under `--fast`, though it is false at
`a = -5`. Strict mode rejects it for want of a certificate. The assumption needs a sounder trigger
than the name, such as a theory that proves `forall n; nonneg(n)`.

## 65. `--fast` rejects an `theory(…)` step inside a model transfer that strict accepts

Under a model transfer, `--fast` compares an `[using theory(ring) X]` step's claim in the target's
space against the imported statement in the source's. `check --fast std/rational/examples.b4m`
fails at `std/ring/integer-cut.b4m:649` (`negZero`: the two statements print alike, but their sorts
are `Rat` and `Ring`), and `--fast-except model` on a file that transfers through
`rational.IntRatsAreInt` fails at line 493 of the same file
(`forall x: Rat; …` against `forall a: Ring; …`). Strict mode checks both files. `--fast` must
never reject what strict certifies.

## 66. `--fast` rejects a model citation of a theorem schema that strict accepts

`check --fast std/complex/segment.b4m` fails with "'aContinuousFunctionIsUniformlyContinuousAlongAPath'
is a schema; its statement is not a ground formula" (`std/real/metric/continuity/uniform.b4m:302`). The
step is `[using model(continuity.ComplexIsLimitable) metric_continuity.<schema theorem>(<path>)]`:
under `--fast` the transfer is admitted from the cited statement, and the statement reader
(`Demand.zig`, the `fact.params != null` refusal) has no instantiation to apply. Strict mode checks the
file. `--fast` must never reject what strict certifies.
