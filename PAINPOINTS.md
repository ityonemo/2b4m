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
