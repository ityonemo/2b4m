# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 65 or higher** (64 is the highest number ever used); bump this line
when you add one.

**Every defect and boundary entry was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

---

# PART 1 — STRUCTURAL GAPS

The expensive ones. Each is a thing the library cannot express, not a thing somebody
forgot to write.

## 3. `disequalityIsSymmetric` has no general home

It is proved once, over `Element`, in `std/permutation/alternating.b4m`, and `std/set/finite.b4m`
documents that it cannot reach it.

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

Not defects — real boundaries that cost a round each until known. Some are also documented
elsewhere; they stay here because the COST is the point.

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
  `oper` DEFINED by an implicit clause.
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
- **A `macro` ALIAS NEEDS ITS PARAMETER.** `macro inImage = homomorphism.inImage` fails
  with "expects 0 arguments, got 1"; write `macro inImage(x) = homomorphism.inImage(x)`.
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

# PART 5 — LATER ENTRIES (not yet filed under a part above)

## 41. `arithmetic` decides `n <= add(n, g)` over ℕ but has no certificate for it

**Live.** `[using arithmetic(peano)]` on `peano.lessOrEqual(n, peano.add(n, g))`, with `g` a
variable, is decided VALID, so `--fast` accepts it, and strict fails with

    'arithmetic' is valid but no certifier could prove it here

The strict form `n < add(n, succ(g))` certifies, through `aGapShowsLessThan` with gap `g`. The
`<=` goal reaches the certifiers as the disjunction `lessThan(n, add(n, g)) or n = add(n, g)`,
which none of them takes: which disjunct holds depends on `g`. Fixture:
`tests/cases/accel/arithmetic_variable_addend_or_equal.b4m`.

**Workaround.** Go through the gap characterization:

```2b4m
@gap-characterization |
  forall a, b: Nat; peano.lessOrEqual(a, b) iff (exists d: Nat; peano.add(a, d) = b)
  [using theory(peano_order) lessOrEqualIsGapExistential]
```

then `witness` the gap, `equiv_converse`, `modus_ponens`.

**Fix criteria.** A certificate for a `<=` goal whose gap `d` the tower difference computes:
prove `add(s, d) = t`, `witness` it, and close with `lessOrEqualIsGapExistential`'s converse.
The workaround above, generated.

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
