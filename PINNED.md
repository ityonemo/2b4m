# Pinned work

Open items, each independently startable. **Completed items are DELETED, not marked done** —
what a plan file is for is what remains; the commit history records what happened.

Every item below was re-probed against the tree when last touched, so none is kept on a stale
premise.

**This file is an unordered POOL.** For the ordered near-term sequence — what to do next, and
what blocks what — see `QUEUE.md`. An item can appear in both: QUEUE fixes *when*, and the
PINNED item remains the source of truth for *how*.

## 2. Earlier parked item: the sort-shape discipline investigation

`SORT-MODEL-SUBSORT-DISCIPLINE.md`, parked by the user 2026-11-30. Unchanged.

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

## 5. ℂ has no `functionFromSpec`, so it can build no derived function at all

**Status: NOT STARTED. A capability gap, not a soundness one.**

`std/complex/continuity.b4m` declares `sort Fn` and `functionExtensionality` by hand and models
NOTHING onto `std/function.b4m`. So ℂ has no comprehension, and therefore none of ℝ's eight
pointwise builders have a ℂ counterpart — a ℂ theorem needing a derived function must take it
as an extra hypothesis, and a ℂ theorem that must EXHIBIT one cannot be stated.

**This is NOT the sort-conflation wall.** `functionFromSpec` mentions no order:

```
(forall a: Left; exists b: Right; spec(a,b) and unique) -> (exists f: Fn; forall a; spec(a, apply(f,a)))
```

so ℂ can model `std/function.b4m` for it directly, exactly as `std/real/function.b4m` does —
the `exp` test applies (nothing reads an order on the value sort). The ℝ/ℂ obstruction recorded
in `normed-group-limit-transfer` is about ε-side comparisons and does not reach this.

**The shape:** a `std/complex/function.b4m` mirroring the ℝ one — `Fn`, `apply`, the model onto
`std/function.b4m` (which supplies extensionality AND comprehension, so ℂ's hand-written
extensionality axiom retires), then whichever builders ℂ's consumers want.

**Why it will matter:** the GRH path's contour integrals are over CONSTRUCTED ℂ functions.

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

## 7. `sort X = Y` should be a LINKAGE, so ε-like roles can be separated and ℝ lifted into ℂ

**THE GOAL: lift as much of ℝ into ℂ as possible.** The wall today is SORT CONFLATION, not
aliasing — in `std/real/sequence/limit.b4m` the one sort `Real` plays TWO roles, the sequence's
value sort AND the sort of epsilon (`forall epsilon: Real; lessThan(ZERO, epsilon)`). A model maps a
symbol once, so `Real: Complex` moves both roles, epsilon's comparisons land on ℂ, and the
proof demands an order ℂ has not got (memory `normed-group-limit-transfer` has the measured
error). Every ε–N proof in the corpus is stuck behind this.

### The semantics wanted (user, this session)

`sort X = Y` should create a LINKAGE in the base universe rather than collapsing the two names
into one entity. Then, under a model overlay:

- **`X` is open to being reassigned** to something else, OR to staying the same;
- **mapping `Y` in the overlay does NOT affect `X`** — `X` still resolves to
  `base_universe.Y`.

That second half is the load-bearing one: it is what lets a source theory keep writing `Real`
for epsilon while a model sends the VALUE role to `Complex`, with no re-parameterization of the
source file.

### What works today

**Model mapping is lexical: a model maps exactly the spellings its block writes.** So a source
that SPELLS its two roles differently can be split. Write the value role through an alias
(`sort Value = real.Real`), keep `Real` for epsilon, and map only `Value`: the magnitude role
stays ℝ. This is gated by `tests/cases/model/alias/model_alias_two_roles*.b4m`, including a
Cauchy-product theorem with `polynomial(real)` steps carried to ℂ
(`model_alias_two_roles_series.b4m`). `std/complex/exp.b4m` uses it in std.

Importing the SAME file twice under two names does NOT give two roles: a namespace's identity
is its origin file, so both names are one namespace and mapping one moves both.

So what remains is the corpus, not the engine: `std/real/sequence/limit.b4m` and the ε–N proofs
built on it write ONE spelling, `Real`, for both roles, and nothing says which occurrence meant
which. Either rewrite those sources to spell the value role separately (the route the fixtures
prove works), or build the linkage semantics above, which would need no rewrite. Choosing
between them is the open question.

### Do not re-derive these

Three claims in this area that were wrong and are now measured:

- **A sort alias does NOT pin against a model** — `alias-does-not-pin-against-model`;
  `std/function.b4m`'s header asserted otherwise and was corrected.
- **Composed models DO work** and are gated (`tests/cases/model/composed/composed_ok.b4m`).
  The narrow genuine failure is one SORT-INCOMPATIBLE chain, such as ℕ → ℤ's cut → ℚ's cut
  (`expected sort 'Int', got 'Rat'`). It is not a general ban on composition, and the middle
  theorem can be named in the outer model's block at an ALIAS (`IntRatsAreInt` does).
- **A theorem-schema DOES cross a model with explicit args**, `[using model(M) src.sch(args)]`
  (`tests/cases/model/schema/model_schema_at_a_chosen_predicate.b4m`).
  `std/rational/natural-wellordering.b4m` is built that way.

## 8. An abstract LINEARITY layer for continuity/differentiability — measured, DEFERRED

**Status: USER QUESTION 2026-12-10, measured and deliberately deferred. WAIT UNTIL WE HAVE
VECTORS before revisiting** (user's call, 2026-12-10) — linearity is a vector-space notion, and
abstracting it off a bare `Fn` would mean inventing the structure ad hoc here and then
reconciling it with the real thing later. The observation that raised the question is correct:
`tendsTo`, `continuousAt` and `isDerivativeAt` are all linear, so they share arithmetic
parameters and their sum/scaling theorems have a common shape. The question is whether to
abstract that shape. **Not yet — and the measurement says why.**

**The duplication is shallower than the statements suggest.** In
`std/real/continuity/arithmetic.b4m`:

| theorem | proof lines |
|---|---|
| `theSumTendsToTheSum` | 475 |
| `theScalingTendsToTheScaling` | 310 |
| `theSumIsContinuousWhereBothAre` | 123 |
| `theScalingIsContinuousWhereTheFunctionIs` | 96 |

The `continuousAt` pair is ALREADY thin, because each one unfolds `continuousAt` into `tendsTo`
and defers to the limit theorem above it — that duplication is factored out by ordinary
citation, not by an abstraction. The `tendsTo` pair is the bulk and is **not** a shared proof:
the sum splits ε as `ε/2 + ε/2` and fuses two deltas by `min`; the scaling divides by `|m|` and
must dodge `m = 0`. They share a skeleton (pick δ, bound, triangle-inequality) but no reusable
lemma. So a linearity layer would unify the STATEMENTS and leave both ε–δ arguments standing,
which is the expensive part.

**Two structural obstacles, either of which must be paid first.**

1. **`Fn` carries no algebraic structure.** `std/real/function.b4m` declares a bare `sort Fn`
   with `apply`; pointwise sum and scaling exist only as BUILDER theorems
   (`aPointwiseSumExists`, `aPointwiseScalingExists`) returning existentials, not as operations.
   There is no `add: Fn × Fn -> Fn` term to state a homomorphism law about, so `Fn` would have
   to become a genuine additive structure first — touching every existing builder-and-unpack
   proof.
2. **The predicates carry a value parameter.** The law is not "P is closed under +" but
   "P(f, L) and P(h, M) -> P(f+h, add(L, M))" — predicate and value move together, a GRAPH
   condition. That is the shape memory `normed-group-limit-transfer` already settled for
   convergence, and it went to an abstract METRIC layer with guarded transfer, NOT a linearity
   layer. The corpus has already abstracted limits once, along the axis where the ε–δ proofs
   actually live; linearity is a different axis.

There is no `linear` or `module` theory in `std/`, and no abstraction over FUNCTION carriers —
so an `Fn`-based linearity layer is still greenfield. But the ℝ-vector-space seed EXISTS and is
now named for it. **`std/real/vector.b4m`** (renamed from
`normed-integral.b4m` 2026-12-10) axiomatizes an abstract normed real vector space at its
`Value` carrier, and VERIFIED by reading the file it is the real thing rather than suggestive
vocabulary: `ZERO`, `add`, `scale(Real, Value)`, `sub`, `abs`, with `addingIsAssociative`,
`addingIsCommutative`, `addingZeroChangesNothing`, `aScalingDistributesOverASum` and the norm
laws — discharged TWICE already, by ℝ with `mul` and by ℂ with `mul(fromReal(r), z)`. So the
abstract-ℝ-vector-space shape is proven to work; "greenfield" was too strong.

**THE VECTOR SPACE IS PARTIAL, and these are the exact gaps.** It states only what a Riemann
argument reads (each axiom's comment names its consumer). Missing:

| absent law | why it matters |
|---|---|
| additive inverses | `sub` is a primitive `oper`, NOT `add(a, neg(b))` — there is no `neg` and no `add(a, neg(a)) = ZERO` |
| `scale(ONE, v) = v` | any "the derivative of `1·f` is `f'`" step |
| `scale(r, scale(s, v)) = scale(mul(r, s), v)` | composing two scalings |
| distribution over a SCALAR sum | `scale(add(r, s), v) = add(scale(r, v), scale(s, v))` |
| ungated norm-scaling | `aNonnegativeScalingMultipliesTheNorm` is guarded `0 <= r`, because subinterval widths are nonnegative; a scaling rule with a NEGATIVE constant needs `abs(scale(r, v)) = mul(abs(r), abs(v))` |

Those are what a derivative-linearity consumer needs, and they are recorded in `vector.b4m`'s
header too. They are absent ON PURPOSE: an axiom no theorem reads trips the unused-axiom gate,
so each arrives with its first consumer rather than up front.

**ℝⁿ GOES AT `std/real/vector/r_n.b4m`** (user's naming, 2026-12-10) — the CONCRETE instance
beside the ABSTRACT one, which is why `vector.b4m` is the parent of a `vector/` directory in the
usual corpus shape (`real/trig.b4m` + `real/trig/`). NOT STARTED, and nothing depends on it yet.
When it is built it should MODEL `vector.b4m`'s carrier rather than restate the laws, the way
ℂ's integral already does; expect the partial-axiom gaps above to be the first thing it wants,
since an ℝⁿ consumer has no reason to stay inside the nonnegative-scaling guard.

**What `vector.b4m` does NOT have, and this item needs, is `Fn` as a carrier.** `Fn` is a bare
sort whose pointwise sum/scaling exist only as builder theorems (see obstacle 1 above), so
modelling the vector space onto it means giving `Fn` genuine additive structure first. That is
the real cost, and it is why the gate is vectors rather than a quick abstraction here.

**ONE SPLIT DEFERRED.** `vector.b4m` is 2632 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Considered
extracting the carrier into its own file so `r_n.b4m` could import the axioms without 2600 lines
of integration, and DEFERRED (user's call 2026-12-10, rename only). Worth revisiting when
`r_n.b4m` is actually built — the open risk is that `std/complex/integral.b4m`'s model block
would then have to map across two source namespaces instead of one. Memory
`model-source-theory-only` says a multi-namespace overlay works, so this is expected to be fine,
but it is UNMEASURED.

**WHERE THE PATTERN STANDS.** `std/real/differentiable/arithmetic.b4m` has the sum and
scaling rules (`theSumsDerivativeIsTheSumOfTheDerivatives`,
`theScalingsDerivativeIsTheScaledDerivative`) beside the constant, identity, product and power
rules. So the sum/scale pattern exists in TRIPLICATE — limits, continuity, derivatives — plus
series' own (`pointwiseSumOfSeriesExists` / `aScaledSeriesExists`). That is where abstraction
normally starts to earn its cost, but it is the earliest sensible moment, not the trigger:
**the gate is vectors** (above). Abstracting now means paying for `Fn`'s restructuring to get
back mostly statement-shuffling, and paying again if a vector or module layer later wants
`Fn` shaped its own way.

**Related.** Item 1 asks the same "can we abstract the algebra?" question for ℂ convergence and
reaches a compatible answer: a ring alone is not enough, it needs a norm, and the one unknown is
whether `polynomial_quantified` canonicalizes over an abstract sort. If a normed-ring layer ever
lands, check whether it subsumes this item before building anything separate.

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

## 13. `check std --library` peak memory: the run arena is never reset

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

## 14. A certificate for `<=` goals over ℕ with a variable addend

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

**Proposed strategy, for the user's review (not started):**

1. **When it applies.** The decision says `s <= t` is valid, and the tower difference `t − s`,
   which `arithmetic`'s normal form already computes when it compares the sides, is a TERM `d`
   with no negative part: `g` for `n <= add(n, g)`.
2. **The certificate.**
   - Prove `add(s, d) = t` with the existing equation certifier.
   - `witness(d)` gives `exists d; add(s, d) = t`.
   - `equiv_converse` of `lessOrEqualIsGapExistential` at `(s, t)`, then `modus_ponens`, gives
     `s <= t`.
3. **Where it goes:** a new link in `arithmetic`'s certifier chain, ahead of `farkas`, so the "no
   certifier" diagnostic gains a `gap` line.
4. **Open questions:**
   - Cover ℤ too?
   - Is a `<=` between two sums with a common variable part (`add(n, 2) <= add(n, add(g, 3))`) in
     scope?
   - Should `lessOrEqualIsGapExistential` be resolved by well-known name in the selected theory,
     like the other laws?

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

## 16. A schema argument that carries a closure discharge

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

**Proposed strategy, for the user's review (not started):** let a schema argument carry a
closure discharge, as a model's symbol map does.

    [using instantiation indexed.mappedListExists((fun a: Perm => compose(f, a)) -| composeKeepsInvertible)]

- **The instance:** wherever the proof applies the function argument to an entry of the guarded
  sort and needs the result back in it, the instance receives the named fact
  (`invertible(a) -> invertible(compose(f, a))`) for that guard.
- **The payoff:** `mappedSequenceExists` (238 lines in `std/permutation/sequence.b4m`) becomes a
  one-step citation of `indexed.mappedListExists`.
- **Open questions:**
  - The syntax: `-|` inside the argument list, or after it?
  - Is the closure fact checked against the guard's shape up front, or only where the instance
    needs it, as a model's `-|` is?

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

## 18. The kernel-rule usage counter (the user is building this)

**The user's own item; not mine to start.**

- **What it is:** a bitmap with one bit per kernel rule (a `u16`, or wider if the rules outgrow
  it).
- **How it is set:** by an atomic OR wherever the kernel checks a rule, so concurrent proofs
  record without a lock.
- **What it is for:** for any given proof, report which kernel rules it uses.

The motivation is the ruling that kernel rules roughly correspond to the ZF axioms, with derived
logic kept in accelerants (which is why disequality symmetry is the accelerant
`disequality_symmetry` and not a case of the kernel's `symmetry`). Because of that ruling, a
report of the rules a proof uses reads as a report of the axioms it uses.

## 20. `arithmetic` decides strict-order facts over ℤ that no certifier proves

Over `arithmetic(integer)`, the decision accepts these and strict `check` refuses each with
"'arithmetic' is valid but no certifier could prove it here" (all four certifiers: form not
in certification scope):

- `M != ZERO` from a cited `lessThan(ZERO, M)`, at a declared `const M: Int`;
- the ground `not lessThan(ZERO, neg(ONE))`;
- the ground `lessThan(neg(ONE), ZERO)`;
- `forall n: Int; lessThan(ZERO, n) -> (not lessThan(n, ZERO))`.

`--fast` passes all four. The workarounds are std facts: `negOneLessThanZero` with
`lessThanAsymmetric` (both in `std/integer/ordering.b4m`), and for a disequation, an
`assume x = ZERO` block rewriting the order fact into `lessThan(ZERO, ZERO)` against
`lessThanIrreflexive` (`std/integer.b4m`). Theorem 9.21 in `aata/9.2-direct-products.md`
pays both.

What to settle: which certifier should own each shape. A disequation goal and a negated
order goal both reduce to an order contradiction, so the likely home is `farkas` (negate the
goal, refute the system), which certifies other linear order goals but declines these shapes.
`neg(ONE)` as a ground term may also need the numeral reader that the field-numeral
certifier uses.

## 19. Design a matrix theory (deferred pending a good design)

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
