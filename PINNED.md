# Pinned work

Open items, each independently startable. **Completed items are DELETED, not marked done** —
what a plan file is for is what remains; the commit history records what happened.

Every item below was re-probed against the tree when last touched, so none is kept on a stale
premise.

**This file is an unordered POOL.** For the ordered near-term sequence — what to do next, and
what blocks what — see `QUEUE.md`. An item can appear in both: QUEUE fixes *when*, and the
PINNED item remains the source of truth for *how*.

## 1. The convergence ALGEBRA on ℂ (and shared?)

**Status: NOT STARTED.** The question "can we model the algebra as a ring?" is OPEN and the
answer is *not quite* — measured below.

ℝ's `aPointwiseSumConvergesToTheSum` is ~274 lines, and needs exactly TWO value-side facts:

1. `sub(add(x, y), add(c, d)) = add(sub(x, c), sub(y, d))` — via `polynomial_quantified(real)`
2. `abs(add(x, y)) <= add(abs(x), abs(y))` — the plain triangle inequality

Everything else in it is ε-side (ε/2, `max` to fuse thresholds, transitivity). So the algebra
layer needs a RING **plus a norm** — `std/ring.b4m` has no `abs`, and cannot: `abs` needs an
order or a modulus. A ring alone is not enough.

Not yet tested: whether an abstract "normed ring" (ring + `abs: Ring -> Real` + triangle
inequality) lets `polynomial_quantified` canonicalize over the abstract sort. That is the one
unknown gating a shared algebra layer. If it fails, the six algebraic theorems stay local to ℝ
and ℂ (~400 lines duplicated, which is the status quo).

`std/complex/sequence.b4m`'s derived builders (pointwise sum/product/negation, constant) are
already in place waiting for this.

**The duplication it predicted has now HAPPENED, which raises the value of answering the
question rather than settling it.** ℂ's `aPointwiseSumOfSummableSeriesSumsToTheSum`
(`std/complex/sequence/series.b4m`) is a LOCAL proof with an ℝ twin — Euler's formula needed it
at ℂ, because the series it recombines are complex. So the ~400 lines are no longer a
hypothetical cost. The open question is unchanged: whether `polynomial_quantified` can
canonicalize over an abstract normed-ring sort.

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
- **A theorem-schema DOES cross a model with explicit args** — see PAINPOINTS entry 4.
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
