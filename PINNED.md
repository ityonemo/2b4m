# Pinned work

Open items, each independently startable. **Completed items are DELETED, not marked done** —
what a plan file is for is what remains; the commit history records what happened.

Every item below was re-probed against the tree when last touched, so none is kept on a stale
premise.

**This file is an unordered POOL.** For the ordered near-term sequence — what to do next, and
what blocks what — see `QUEUE.md`. An item lives in exactly one of the two: when it is
scheduled it moves to QUEUE whole and is deleted here.

## 4. WATCH: `dist` is a `macro` at the instances (measured 2026-12-01, kept)

The ABSTRACT theory is already right — `std/real/metric.b4m:54` declares
`oper dist(a: Point, b: Point) => Real`, a genuine primitive as a metric space requires. Only
the two instances abbreviate: `macro dist(x, y) = abs(sub(x, y))`.

**Why it stays.** The two ε–N definitions of `convergesTo` are spelled DIFFERENTLY — ℝ's says
`abs(sub(at(s, i), el))` (it predates the metric layer), ℂ's says `dist(at(s, i), el)` — and
both discharge the SAME obligation `metric.theMeaningOfConvergence`. That works only because `dist` unfolds on contact.

**Cost of making it an `oper`, measured by doing it:** converting ℂ's to a definition block
breaks four proofs, each wanting an explicit unfold —
`step claims 'dist(z, w) = dist(w, z)' but symmetry derives 'abs(sub(z, w)) = abs(sub(w, z))'`
— and ℝ's definition would need rewording. No benefit identified in exchange.

**What would change the calculus** (the reason this is a WATCH and not a closed question): a
`macro` cannot be model-MAPPED or CITED. Neither is needed today — the mapping runs
abstract→concrete (`metric.dist: dist`), which is fine. If something later needs to cite an
instance's `dist` as a fact, or model THROUGH it, revisit.

## 6. Model overload with DIFFERENT arm structures — what actually happens

**Status: NOT INVESTIGATED.** A known issue, recorded so it is not rediscovered.

`base.f <- tgt.f` pairs two definition blocks' clauses ARM FOR ARM. Both sides must be
definition blocks, and the pairing expects the same clause count — the symbol stands for its
whole obligation set because a block's clauses have no user-facing name (they publish mangled
as `definition{sym}{arm}`).

**The pairing is deliberately NOT shape-checked at the model site**, by ruling: *"if the shape
differs, then uses won't check out."* A mismatched pair is meant to surface at the first
citation, where the diagnostic can show both formulas, rather than being re-derived at the
model where it would say less.

**What is unknown is whether that actually holds** when the two blocks are shaped differently
— a one-armed source against a two-armed target, a `when`-guarded arm against an
unconditional one, or a recursive target against a non-recursive source. The failure might
surface at the citation as intended, or silently pair the wrong arms, or be accepted and
produce a discharge that proves something other than what either side states.

**Probe shape:** a source theory with `oper twice(x) = step(step(x))` (one arm) modeled onto a
target whose `twice` is split `twice(BASE) = BASE; twice(x) = … when x != BASE` (two arms),
then cite a transferred theorem and read what the diagnostic says. Vary the direction too
(two-armed source, one-armed target), since the arm counts are not symmetric in the pairing.

Related: the `model` mechanism's other two guarded gaps are in memory
(`guarded-model-overload-requirement`, `required-on-model-primitive`); this is distinct from
both — it is about CLAUSE pairing, not about guards.

## 9. Does the segment integral agree with `contourIntegratesTo`?

**Status: NOT STARTED. Nothing needs it yet.**

ℂ has two integrals along a path. `integratesAlong(f, p, q, value)` (`std/complex/segment/integral.b4m`)
is the limit of midpoint sums along a segment, and is what Goursat, Cauchy's integral formula and the
power series theorem (`std/complex/goursat/power-series.b4m`) are stated with. `contourIntegratesTo`
(`std/complex/contour.b4m`) is the Riemann integral of `f(gamma(t)) gamma'(t)` over a contour that
carries its velocity. That the two agree on a segment is a separate theorem. Build it when a consumer
needs a contour that is not a segment. The scaling half of `integratesTo`'s linearity holds only for a
NONZERO constant (`aConstantMultipleIntegratesToTheMultiple`, `std/complex/integral.b4m`).

## 10. No STRUCTURAL query, so a differently-shaped twin is invisible

4465 proved facts across 410 `std` files is past what a reader holds. Cost a theorem written twice (90
lines of `powerSequenceExists` before finding `powersAreListed` in `std/group/counting.b4m`) and three confident
claims that std lacked things it has.

**A NAME index would not have helped** — in the sharpest case the statement was in hand
(`compose(compose(sigma, cycle(s,k)), inverse(sigma)) = cycle(t,k)`) and still declared
missing, because finding it required already suspecting the word "conjugate".

`query search` matches name and statement TEXT by token overlap, and a well-chosen query
often suffices now; `query cites` lists what cites a fact. Neither can match a SHAPE — a
pattern with holes, matching up to alpha-renaming, sort aliasing and binder order:

    2b4m query shape std "compose(compose(?s, ?f), inverse(?s)) = ?"

Token search gets there when operator names are distinctive; it does not when the shape
matters and the vocabulary is common (`op`, `add`, `mul` are everywhere), nor up to a sort
alias. See memory `std-has-no-index`.

## 12. The uncited-lemma excusal may need DUMMY SCHEMATIC EXECUTIONS, not just a source closure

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

## 15. Mark a theorem as computation, skipped by `--fast`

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

So every factorial, and every numeral order fact (over ℝ a numeral such as `TWO` is outside `arithmetic`'s fragment), is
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

**Proposed strategy for the marker, for the user's review (not started):**

- **Syntax:** an attribute on the declaration, `theorem computation cosTwoIsNegative: …`. That
  is one reserved word in a fixed slot, and no new declaration kind.
- **Behaviour:**
  - Under `--fast` its proof is not walked. It is admitted like an accelerated verdict, and the
    summary line discloses it.
  - Plain `check` proves it as usual.
- **Refused on a non-ground statement** (any binder or quantifier), so the marker cannot spread
  onto real mathematics.
- **`--axioms`** lists such theorems under their own heading, "computation (unchecked under
  `--fast`)".
- **Open:** is a statement-hash cache in plain `check` the real want instead, since the proof
  never changes?

## 17. A non-commutative option for `polynomial`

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


## 19. `arithmetic` order certificates for the premise shapes `farkas` does not take

Strict `arithmetic` certifies order goals over ℕ, ℤ and ℝ by composing and refuting order edges
(`design/acceleration.md`, the Farkas certifier). Only a `lessThan` atom becomes an edge, so
these shapes are still decided and not certified ("'arithmetic' is valid but no certifier could
prove it here"); `--fast` admits them:

- **a `<=` premise**, which is the disjunction `lessThan(a, b) or a = b`:
  `lessOrEqual(c, m) ⊢ not lessThan(m, c)`;
- **a negated order premise**: `not lessThan(i, succ(k)) ⊢ not lessThan(i, k)`;
- **an equation premise or antecedent feeding an order**: `M = succ(ZERO) ⊢ lessThan(ZERO, M)`,
  `forall n, m: Nat; n = m -> (not lessThan(n, m))`;
- **an edge translated by a variable addend**: `lessThan(ZERO, M) ⊢
  lessThan(succ(ZERO), add(M, succ(ZERO)))`.

**Sites written by hand that these would shorten:**

| site | shape |
|---|---|
| `std/group/order.b4m`, `@conclusion-not-m-less` (a case split over `m-le-m`) | `<=` premise |
| `aata/4.1-cyclic-subgroups.md`, the case splits over `m-le-r` and `m0-le-m` | `<=` premise |
| `std/rational/integer-product.b4m`, `@i-not-below-k` and `@i-is-not-k` (beside `@given-i-not-below-succ-k`) | negated order premise |

**The likely route:**
- a `<=` premise splits into its two arms, each certified (an order edge, or an equation that
  rewrites the edges as a negated conclusion's already does), joined by `common_conclusion`;
- `not lessThan(a, b)` becomes `b <= a` through `lessOrEqualIsNotGreater`, and then splits the
  same way. ℕ and ℝ state the law at their roots; ℤ proves it in `std/integer/ordering.b4m`,
  and `std/integer.b4m` would need to export it for `arithmetic(integer)` to cite it;
- equation premises rewrite the edges likewise;
- weighted edges (`x + c ≤ y`) let an edge and a constant gap compose without first being proved
  as a separate `lessThan`.

## 20. Count the cycles of a permutation

`std/permutation/coloring.b4m` counts the colorings a permutation σ fixes as |Y|^n where n is the
number of listed orbits of σ that partition the points, and `std/permutation/orbit-cycle.b4m`
proves the forward orbit of x is the cycle (x σx … σᵏx). What is missing is "n = the number of
cycles in σ's cycle decomposition": `decomposesIntoDisjointCycles` admits any number of identity
factors (empty support, disjoint from everything) and does not list fixed points as 1-cycles, so
it fixes no count. The build is a COMPLETE decomposition, whose cycles' point lists partition
every point (a sequence of point lists, which does not exist yet), each cycle's points the orbit
of its first entry, and σ the product of those cycles. aata §14.3's Proposition 14.21 reads
"σ has n cycles" as n listed orbits until then; aata §5.1 stays as written.

## 21. Product facts `arithmetic` does not yet add over an ordered field

Over a field, `arithmetic` adds product facts when the cited facts leave a product free
(`design/acceleration.md`, "Products over an ordered field"). It multiplies two STRICT literals'
gaps, squares an atom or a sum or difference of two, and scales an equation by an atom, up to
degree four. These true statements still need their product fact cited:

- **a product with a `not (a < b)` literal**, the nonstrict row `a − b ≥ 0`:
  `mul(a, b) = ONE -> lessThan(ZERO, a) -> lessThan(ZERO, b)` needs `0 ≤ a·(−b)`. ℝ states
  `mulNonneg` (`0 ≤ x -> 0 ≤ y -> 0 ≤ x·y`), so the certificate could cite it the way it cites
  `squareNonneg`; or the trichotomy split could turn the literal into its strict and equal arms
  before the search;
- **an equation scaled by a monomial of degree two or more**, or by a sum;
- **a square of a longer sum**, such as `(a + b − c)²`;
- **degree five and up**.

**The likely route:** each is one more candidate family in `DenseRefuter.run`, chosen by the
same countermodel loop. The bounds (six literals, six atoms, ten factors, six rounds, twelve
facts) keep a failing step fast; a wider family should be tried only after the narrower ones
are exhausted.

## 22. The Chinese Remainder Theorem in aata

std has the two-ideal form (`std/ring/commutative/chinese-remainder.b4m`) and its ℤ instance
(`std/integer/chinese-remainder.b4m`: coprime nonzero m and n, a solution, uniqueness modulo
mn). Two aata sites wait on it:

- `aata/16.5-…` transcribes Judson's integer statement (`vendor/aata/src/rings.xml`, "Chinese
  Remainder Theorem") when aata reaches that section;
- `aata/7.2-public-key-cryptography.md` leaves RSA's non-unit case as prose; the ℤ form covers
  it.

## 23. A generalizable Stieltjes integral system

Partial summation expresses `∑ f(n)·g(n)` through an integral against a step function, and a
Stieltjes integral `∫f dg` states that directly: `g` is the partial sum of `f` and the integral
is a finite sum over its jumps. `examples/grh-lean/2b4m/GAPS.md` lists a Riemann–Stieltjes
integral as wanted and absent. The GRH Lean sources name no Stieltjes integral. They use the
Mathlib Abel summation lemma `sum_mul_eq_sub_integral_mul₀` in three places (the prime sum in a
residue class, the Dirichlet series of `λ(n)`, and the growth bound on `𝖿_χ`), whose integrand
`(∑ f)·g′` is a bounded function with finitely many jumps on a compact interval. The gauge
integral covers that integrand (`ABSTRACT-INTEGRAL-PLAN.md`, "Stieltjes integrals and Abel
summation").

The aim is one abstract Stieltjes system over an integrator `g`, from which the Riemann–Stieltjes,
Lebesgue–Stieltjes and gauge–Stieltjes integrals are each derived as a model, the way the abstract
integral theory carries the Riemann, Lebesgue and gauge integrals. The system states the laws a
Stieltjes integral has (linearity in the integrand, additivity over intervals, the integrator's
jumps, integration by parts, the Abel summation formula) and each carrier discharges them.

Options, smallest first:

- Abel summation for a step function and a continuously differentiable `g`, stated with the
  integral that exists, and no Stieltjes integral at all.
- The abstract Stieltjes system over a monotone (then bounded-variation) integrator, with the
  Riemann–Stieltjes carrier first, by Riemann–Stieltjes sums and refinement.
- The Lebesgue–Stieltjes carrier by model onto a measure, for the monotone case, and the
  gauge–Stieltjes carrier by gauges, for the integrands the gauge integral covers.

Settle which the GRH call sites need by reading the three proofs before choosing; a reading
that finds only the bounded step-function case needs the first option alone.

## 24. Names of the sorts

Pairs of elements are elements (`std/set/pairing.b4m`), so the pair-level sorts are gone, and the set algebra is stated once, at `Element` and `Set`. Raised:

- The universe of the homogeneous function and relation theories is `Element`; the point-set-topology theories keep the name `Point` as an alias of `Element` (`std/topology/map.b4m`, `product.b4m`), and the group-action theories keep their own `Point` sorts. Settled.
- `std/relation/homogeneous.b4m` takes its parent's names (`Pair`, `Relation`, `pair`, `fst`, `snd`), by the style guide's rule that a specialization keeps its parent's names. Settled.
- Plural sort names (`Elements`, `Points`, `Sets`) were considered and set aside: a sort names what one inhabitant is (`g: Group`, `A: Set`), the operation suffix rule (`addRing`, `unionRelation`) would read as operations on collections, and the change touches most of the library.
- A more specific name for the universe than `Element` (`Item`, `Atom`), or a comment at the sort's declaration, would address `Element` also being the word for any member of any set.

## 25. Evaluation into an algebra and substitution of polynomials for variables

Parked (user, 2026-12-27) until the QUEUE item "the multivariate polynomials over a target ring" says how the polynomial algebra is built. `evaluate(p, point)` in `std/ring/polynomial/multivariate/evaluation.b4m` takes points in the coefficient ring only, so a polynomial-valued point (substitution) and a point in a bigger ring (evaluation at a matrix, or at a root in an extension) have no `evaluate`. Both are the one construction: a coefficient ring A, a commutative target ring B, a ring map A → B, and a point with one B-element per variable. The GRH rows that need it are `MvPolynomial.bind₁` (with its composition law and its commutation with mapping coefficients) and `Polynomial.aeval` (about 73 files mention one of them). The work that waits on it: substitution and its composition, the evaluation of a univariate polynomial at an element of an algebra over the coefficients, and the matrix evaluation of the characteristic polynomial.

## 26. A cohesive unification of the smallness axioms

Several std files each posit a smallness assumption of the same shape: a sort is no bigger than the
universe `Element`, stated as an injection `embedX : X => Element` and its injectivity, so that
`std/peano/sized.b4m` (and `std/set/finite.b4m`) can count a predicate on `X` through a model:
`codeIsInjective` for ideals (`std/choice/ideal.b4m`), `embedGroupInjective`
(`std/group/sized-group.b4m`), `embedClassInjective` (`std/ring/ideal/index.b4m`), the one for
automorphism functions of a field (`embedAutomorphismInjective`, `std/field/automorphism/finite-group/listing.b4m`), `embedFieldInjective` (the labelled zero set of a polynomial, `std/field/polynomial/zero-count/injection.b4m`), `embedRingInjective` (the cardinality of an ideal, `std/ring/ideal/`), and `embedFnInjective` with `embedFn` (the product topology of a family: a family is a function `Fn`, not an `Element`, so the injection lets the product topology be a model of the root topology; `std/embed/fn/embedding.b4m`); permutations (also `Fn`) reuse `embedFn` for the determinant over the set of all permutations, a consumer of the pattern that adds no seventh axiom. Each file declares its own, with its own prose about why the sort
is small.

Wanted: one place that states the pattern, and a uniform way to reach it, so a reader of `--axioms`
sees one named kind of assumption instead of a family of lookalikes, and a new counting consumer
does not add a fresh axiom by copying the last one. The design questions:

- whether the assumption is one theory (a template with one `embed` and one injectivity that each
  sort models), which a model cannot do for several sorts at once (a model is module-level), or one
  axiom schema over a sort predicate;
- how to keep the consistency argument visible: the injection is safe for sorts of functions on the
  field's elements, ideals and quotient classes, and unsound for a sort as large as a powerset
  (filters on the universe would give an injection `Set => Element`, refuted by Cantor), so the
  unification must not make that mistake easy;
- whether sets of `Element` (counted without any injection) and the sorts that need it should share
  a counting layer.

## 27. The from-specification (comprehension) axioms: one concept, kept in separate theories

A theory that declares a sort of finite or infinite data (sequences, series, matrices, ring maps,
collections of sets, submodules, ideals, families) needs a way to say that an object exists with
prescribed values, since the language has no comprehension of its own. Each theory posits one axiom
of the same shape: given a specification `spec(...)` (a predicate assigning each index a value, or a
predicate on members), an object of the sort exists whose entries agree with it, with extensionality
as the companion axiom that makes the object unique. About forty of them are in std under many
spellings: `sequenceFromSpec`, `seriesFromSpec`, `scalarSeqFromSpec`, `elementSeqFromSpec`,
`setSeqFromSpecification`, `matFromSpec`, `ringMapFromSpec`, `functionFromSpec`, `realMapFromSpec`,
`rowFromSpec`, `setFromPredicate`, `idealFromPredicate`, `submoduleFromPredicate`,
`aCollectionOfSetsWithAGivenSpecificationExists`, `aFunctionOnADomainExists` and the others.

**Not wanted: one shared file or one parameterized axiom.** The sorts differ (a model is
module-level, sorts are not parameterized), each axiom is stated at its own sort, and a model of a
theory discharges the theory's own copy; every attempt to share one declaration across sorts ran
into the same wall as the ring-polymorphic matrix layer. Code stays per theory, each copy reading
the same.

**Wanted: a conceptual unification.**

- a written catalogue (in `design/`, as built, or in the std guide) of the pattern with its exact
  shape, the companion extensionality axiom, why each such axiom is consistent (a specification
  assigns values to indices of a sort the object ranges over, never over a sort as large as the
  object's own powerset), and the list of every instance with its file;
- the naming convention is in `agents/style-guide.md` (Builder axioms): `<sort>FromSpec`,
  `<sort>FromPredicate`, `<sort>Extensionality`; the oddly spelled instances
  (`aCollectionOf…WithAGivenSpecificationExists`, `aFunctionOnADomainExists`,
  `setSeqFromSpecification`) are renamed when their files are next touched, not in a sweep;
- a lint, in the spirit of `agents/suffix-check.pl`, that lists every axiom whose name or shape
  matches the pattern but is not in the catalogue, so a new theory does not add a lookalike that
  misses a consistency review;
- `--axioms` grouping them under one heading, so a reader sees "builders" separately from the
  substantive axioms (the other half of the smallness item, PINNED 26).

## 28. Engine: a definition owes the guard of each guarded application in its clause

A definition is not checked for the guards of the opers it applies: `oper bad(a: Residue, b: Residue) => Residue = add(a, b)`, where `add` requires `modulus(a) = modulus(b)`, checks without owing that guard, and the same holds inside the clause of a definition block. Decided (user, 2026-12-30): the definition owes the guard, because a definition has no proof whose steps could owe it later (a theorem STATEMENT owes none; the proof step that writes the guarded term does).

**Built, not landed:** branch `engine-definition-guards`. A clause must cover the guard of everything it applies from a refined parameter, a `when` condition or leading conjunct, or the defined symbol's own `requires`; the termination predicate the engine generates for a recursive block is exempt.

**What blocks it.** With the rule on, `check std --library` rejects 77 definitions in 32 files, of three kinds:

- the guard is missing and can be written into the definition (`prev(j)` with no guard on `j` in the polynomial convolution files; the `add(a, b)` wrappers of `std/integer/residue/modulus-two.b4m`; `len(v) = len(w)` in `std/vec/scaling/laws/`);
- the guard is a THEOREM, not something the clause states (`abs(z) = sqrtReal(normSq(z))` in `std/complex/modulus.b4m`, whose guard is `normSqNonneg`; the matrix `entry` clauses of `std/mat.b4m` and `std/mat/polynomial.b4m`; `power` at an integer exponent);
- the guard is a fact about constants (`lessThan(ZERO, TWO)`, `isDifferentiableAt(f, POINT)`).

A definition has no way to cite the theorem that makes its guard true, so the second and third kinds need a design decision first:

- a section on the definition block naming the discharging theorems, beside `consistency:` and `termination:` (keeps the rule strict, the citation sits at the definition); or
- clause-local guards only, which forces `abs` and its like to carry a `requires` at every use.

Then: repair the std definitions, a red and a green fixture under `tests/cases/`, the three gates, and delete PAINPOINT 84 if this resolves it.

## 29. ℕ has no partial `prev`: downward recursion names its predecessor by a relation

`peano.prev(n)` is `requires n != ZERO`, the only partial predecessor in std (ℤ, ℚ and ℝ have a total `prev`). It is the descent of ℕ recursion: about 135 recursive arms of the form `f(n) = … f(prev(n)) … when n != ZERO`, in about 820 lines across 60 files. Every one states the guard its `prev` owes, so none of them fails the rule that a definition owes its guards; the partial `prev` is still the source of every guard that was missed.

Design: the arm says `n = succ(k)` for a free `k` and recurses on `k`, so the descent is visible on the right and no guard exists to owe. Open points:

- the engine must read `n = succ(k)` as a recognised descent for `termination:` (today the descent is `prev` of a parameter, and a constructor pattern on the left is rejected on purpose);
- the generated grounded predicate and `peano.aDescentByOneIsGrounded` change shape accordingly;
- `monus(n, ONE)` is not an option: it invents a value at `ZERO`.

Order: after the guard rule lands (PINNED 28 is its record), as its own project: engine descent first, then the 135 arms by file, then delete `peano.prev` and its guarded uses.
