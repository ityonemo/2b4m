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

## 3. `ring.negAdd` is oriented against the corpus (and against `polynomial`)

**Found 2026-12-01 while adding `sub` to `ring`.** `std/ring.b4m:342` states

    negAdd: add(neg(a), neg(b)) = neg(add(a, b))

while `std/field.b4m`, `std/complex.b4m` and `std/integer.b4m` all state the SAME fact the other
way round — `neg(add(a, b)) = add(neg(a), neg(b))` — and that is the orientation
`polynomial`'s generated proof expects. So `polynomial_quantified(ring)` on a `sub`-shaped goal
fails with "step claims … but the theorem derives …" even with `definitionOfSubtraction` aliased
into scope.

`ring.b4m` is the ODD ONE OUT, so the fix is to flip it. Blast radius: five live callers
(`std/integer/order.b4m:57`, `std/integer/divides.b4m:262`, `std/ring/order.b4m:34` re-export it
as a `fact`; `std/ring/polynomial.b4m:2823,3093` cite it with `specialize`), plus `ring.b4m`'s
own use at line 631 which currently has to flip it with `symmetry`. Not a drive-by.

Workaround until then: at the ring layer, prove a `sub` identity by hand (unfold with
`definitionOfSubtraction`, then `polynomial` on the `add`/`neg` form) rather than letting
`polynomial` see the `sub`.

## 4. Remove `definitionOfSubtraction`: `polycanon` must cite the clause via `import(I)`

**Route established 2026-12-01; the surface is now settled, the accelerant work is not.**

The goal: delete the five `definitionOfSubtraction` theorems so `sub`'s definition block is the
only source of truth.

Pointing `polycanon.zig` at the published clause name `definition{sub}{0}` through
`RuleCite.global` makes a shim-free fixture certify — measured. It fails on files that reach
`sub` by ALIAS (33 of them), because the plain `definition` rule resolves in LOCAL scope, and
`polycanon` passes either no qualifier (bare `polynomial`) or the selector's.

I first concluded the clause was "reachable only in its declaring theory". That was WRONG:
`[using import(I) definition(N) sym]` resolves it cross-file and always did. The qualified form
`[by definition(N) ns.f]` is now REJECTED on purpose (user's call — one way to do it), with a
diagnostic naming the import form; see `tests/cases/definition/clause_cite_*`.

So what remains is: have the generated certificate cite the clause the way the import path
does, i.e. resolve it in the DECLARING theory's namespace. `polycanon` holds `ops.sub`'s
InternPool index, so the declaring file should be recoverable from it; the question is whether
`RuleCite.global`'s token can carry that namespace, or whether a new `RuleCite` variant is
wanted that emits the `import(I) definition(N)` shape.

Gotcha for any token-based approach: the plain-`definition` rule reads its arm from the token's
SOURCE SPAN (`Prove.zig:3163`, `self.text(a)`), so a synthetic token carries no numeral — that
path needs a real AST field (`definition_arm`), not a fabricated `.number` token.

Second gotcha, and it bites any NEW reader of a clause: the name is MANGLED
(`definition{sub}{0}`), and every path that resolves one has to re-derive it — the bare symbol
names the `oper`, whose decl states no formula. There are now four such re-derivations
(`RefScan`'s `.definition` and `.import` arms, `Prove.resolveFactIn`'s import path, and the two
admit readers `trustedCiteName`/`admitImport`). The last two were MISSING until 2026-12-10 and
made `[using import(I) definition(N) f]` pass strict while failing `--fast`; see PAINPOINTS 52b.
A fifth re-derivation in `polycanon` is what this item needs, so expect the same trap.

## 5. WATCH: `dist` is a `define` at the instances (measured 2026-12-01, kept)

The ABSTRACT theory is already right — `std/real/metric.b4m:45` declares
`oper dist(a: Point, b: Point) => Real`, a genuine primitive as a metric space requires. Only
the two instances abbreviate: `define dist(x, y) = abs(sub(x, y))`.

**Why it stays.** The two ε–N axioms are spelled DIFFERENTLY — ℝ's `convergesToMeaning` says
`abs(sub(at(s, i), el))` (it predates the metric layer), ℂ's `theMeaningOfConvergence` says
`dist(at(s, i), el)` — and both discharge the SAME obligation
`metric.theMeaningOfConvergence`. That works only because `dist` unfolds on contact.

**Cost of making it an `oper`, measured by doing it:** converting ℂ's to a definition block
breaks four proofs, each wanting an explicit unfold —
`step claims 'dist(z, w) = dist(w, z)' but symmetry derives 'abs(sub(z, w)) = abs(sub(w, z))'`
— and ℝ's axiom would need rewording. No benefit identified in exchange.

**What would change the calculus** (the reason this is a WATCH and not a closed question): a
`define` cannot be model-MAPPED or CITED. Neither is needed today — the mapping runs
abstract→concrete (`metric.dist: dist`), which is fine. If something later needs to cite an
instance's `dist` as a fact, or model THROUGH it, revisit.

## 6. ℂ has no `functionFromSpec`, so it can build no derived function at all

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

## 7. Model overload with DIFFERENT arm structures — what actually happens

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

## 8. `sort X = Y` should be a LINKAGE, so ε-like roles can be separated and ℝ lifted into ℂ

**THE GOAL: lift as much of ℝ into ℂ as possible.** The wall today is SORT CONFLATION, not
aliasing — in `std/real/sequence/limit.b4m` the one sort `Real` plays TWO roles, the sequence's
value sort AND the sort of epsilon (`forall ep: Real; less_than(ZERO, ep)`). A model maps a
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

### What is measured today

Both directions were probed this session:

- **An alias IS independently mappable.** `sort Scalar = Base`, then
  `model { src.Base: Carrier  src.Scalar: Other }` — both mappings are ACCEPTED. So the model
  surface already distinguishes the two names.
- **But the source's own axioms then break**, because they were written against the conflated
  reading: `expected sort 'Other', got 'Carrier'` fires INSIDE the source, at an axiom whose
  statement mixes the two roles (`combine(a: Scalar, b: Base)` with `combine(a, ZERO)`).

So the gap is not "a model cannot split an alias" — it is that a source written with one sort
in two roles has no way to say which role each occurrence meant. Whether the fix is the
linkage semantics above, or role-separated source theories (an abstract `Value` mapped and a
`Real` that stays ℝ, per `normed-group-limit-transfer`'s factoring), is the open design
question. The linkage is the cheaper one if it works, because it needs no corpus rewrite.

### Do not re-derive these

Three claims in this area that were wrong and are now measured:

- **A sort alias does NOT pin against a model** — `alias-does-not-pin-against-model`;
  `std/function.b4m`'s header asserted otherwise and was corrected.
- **Composed models DO work** and are gated (`tests/cases/model/composed/composed_ok.b4m`).
  The narrow genuine failure is one SORT-INCOMPATIBLE chain, ℕ → ℤ's cut → ℚ's cut
  (`std/peano.b4m:857: expected sort 'Int', got 'Q'`). `chapter17-painpoints` entry 2 records
  that this entry was mis-cited as a general ban twice in one day.
- **A theorem-schema DOES cross a model with explicit args** — see PAINPOINTS entry 4, now
  corrected. `std/rational/natural-wellordering.b4m`'s header still states the old flat
  impossibility plus "the nested-composition limit", and wants narrowing to the actual sort
  clash; its DECISION (prove on ℚ's own induction) stands either way.

## 9. An abstract LINEARITY layer for continuity/differentiability — measured, DEFERRED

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

**THE ACTUAL GAP, and the trigger to revisit.** `differentiable/arithmetic.b4m` has the
constant, identity, product and power rules but **no sum rule and no scaling rule**. Those are
missing, not abstracted. Build them as ordinary theorems citing `theSumTendsToTheSum` /
`theScalingTendsToTheScaling` — the same cheap corollary route the `continuousAt` pair already
uses. That makes the sum/scale pattern exist in TRIPLICATE (limits, continuity, derivatives;
series has its own in `pointwiseSumOfSeriesExists` / `aScaledSeriesExists`), which is where
abstraction normally starts to earn its cost. But that is the EARLIEST sensible moment, not the
trigger on its own: **the gate is vectors** (above). Abstracting from two instances when one
pair is already a thin corollary means paying for `Fn`'s restructuring and getting back mostly
statement-shuffling — and paying for it twice if a vector/module layer later wants `Fn` shaped
its own way.

**Related.** Item 1 asks the same "can we abstract the algebra?" question for ℂ convergence and
reaches a compatible answer: a ring alone is not enough, it needs a norm, and the one unknown is
whether `polynomial_quantified` canonicalizes over an abstract sort. If a normed-ring layer ever
lands, check whether it subsumes this item before building anything separate. Item 9 (the chain
rule) is the work that would naturally bring the derivative sum/scale rules in.

## 10. A SYSTEMATIC NAMING AUDIT — settle the conventions, then sweep

**Status: USER DIRECTION 2026-12-10, measured, NOT started.** Two related questions surfaced
together, and they must be SETTLED AS ONE before any editing, because the answer to the second
decides whether the first is even a violation. **The deliverable is a written convention in
`.claude/rules/std-guide.md` plus a sweep that makes the corpus match it** — not a sweep first.

### Question A — may a sub-topic file RENAME the sort it inherits?

**User ruling: no.** Do not change `Ring` to `R`, or `Field` to `F`, in any sub-topic `.b4m`
file; a sub-topic should spell its parent theory's sort the parent's way.

**Why it matters beyond tidiness.** A renamed sort reads as a DIFFERENT sort, and that mis-read
cost real time: `ring_poly.R` looked like an abstract parameter distinct from `ring.Ring`,
which is why a "true lift" of the evaluation theory was attempted at all. Verified while
measuring that `sort R = ring.Ring` is a TRUE alias — a fact stated over `ring_poly.R`
discharges a goal written `ring.Ring` — so the rename buys nothing semantically. It is pure
spelling. (The lift then failed for an unrelated and genuine reason: a concrete carrier MODELS
the ring rather than instantiating it, so `ring_poly.power` cannot be applied to a `Real` at
all — `expected sort 'Ring', got 'Real'`.)

**MEASURED: 24 single-letter sort aliases under `std/`, of which FIVE are genuine renames.**
The other 19 faithfully propagate an already-renamed sort downstream, or are
`sort Q = rational.Q` where `Q` is the origin's own name. Five root causes, each spawning a
chain:

| file | today | parent's spelling |
|---|---|---|
| `std/ring/polynomial.b4m:39` | `sort R = ring.Ring` | `Ring` |
| `std/ring/factor.b4m:26` | `sort R = ring.Ring` | `Ring` |
| `std/field/polynomial.b4m:30` | `sort F = field.Field` | `Field` |
| `std/field/units.b4m:19` | `sort F = field_order.OrderedField` | `OrderedField` |
| `std/subgroup/product.b4m:26` | `sort G = subgroup.Grp` | `Grp` |

Downstream propagators to follow once the roots change: `field/poly-units.b4m`,
`field/zero-count.b4m`, `ring/factor-examples.b4m`, `ring/first-isomorphism.b4m`,
`ring/polynomial/monomial.b4m`, `group/{correspondence,first-isomorphism,third-isomorphism}.b4m`
(all `= group_factor.G`). The ten `rational/*` files are already correct — leave them.

### Question B — should `Q`, `R`, `C` be ANOINTED, retiring `Real`/`Complex`/`Rational`?

**User's proposal, and it points the opposite way from A's letter-avoidance:** ℚ, ℝ, ℂ are
universally-read mathematical NAMES rather than abbreviations, so they may deserve to be the
canonical spellings — never `Real`, `Complex`, `Rational`.

**THE CORPUS IS ALREADY INCONSISTENT AT THE ORIGIN, which is the strongest argument that this
is drift rather than convention:** `std/rational.b4m:44` declares `sort Q`, while
`std/real.b4m:28` declares `sort Real` and `std/complex.b4m:17` declares `sort Complex`. ℚ is
already anointed; the other two are not.

Scale, measured: `Real` ~9599 occurrences, `Q` ~2414, `Complex` ~1144 across `std/` and
`aata/`.

**THE BLOCKER, and it is why A and B must be settled together: `R` and `C` are ALREADY TAKEN
for abstract structures.** `std/ring/isomorphism.b4m:129` declares `sort C` ("the third ring,
for transitivity"), and four files use `R` for an abstract ring. So anointing `R` = ℝ and
`C` = ℂ collides head-on with the very single-letter aliases Question A wants to remove —
which is tidy if A is done FIRST (it vacates `R` and `C`), and a hard conflict if B is done
first. **Order: settle both rules, apply A, then B.** Note `std/ring/isomorphism.b4m`'s `C` is
a BARE declaration, not an alias, so A as stated does not reach it; the audit must decide its
new name separately (`RingC`? `Third`?).

### What else the audit should cover, since it is opening the question anyway

- **The BINDER rule is a DIFFERENT question and should be stated as such.** `agents/style-guide.md`'s
  single-letter table reserves `a, b, c` for binders over an abstract structure and `x, y` for
  reals; `forall a: Ring` keeps its conventional one-letter binder under any answer above. The
  audit should say explicitly that the SORT rule and the BINDER rule are independent, because
  today a reader can mistake one for licence for the other.
- **No contradiction to undo in the existing rule text — checked.**
  `.claude/rules/std-guide.md:163` ("A POLYNOMIAL file is a root concept parameterized over its
  coefficients … the bare names go to the degree/index arithmetic") is about CONST and OPERATOR
  prefixing; its examples are `IZEROP` and `INT_ZERO`. It says nothing about sort names. So the
  sweep needs a NEW line stating the sort rule, not a rewrite of an opposing one.
- **The visitor-prefix rule is already written and already swept once** (`nat_`/`INT_`/`real_`,
  ~4770 uses cleared over eight commits ending `1009499`, plus ~1300 more in a second pass).
  Worth re-measuring for fresh drift while the audit is open rather than assuming it held.

### Mechanics, from the ℕ-power flip (`2e73809f`) and the ring-evaluation branch

Use `2b4m edit rename`: it refuses a taken name and leaves QUALIFIED names alone, since a
qualified name belongs to its source theory and is never the local file's to respell. Expect
theorem counts to stay IDENTICAL across the sweep — that is the signal it carried no
mathematics. Vacate outgoing bare names BEFORE the incoming ones arrive, or they collide
mid-rename. And grep `aata/` as well as `std/`: the ℕ flip missed three occurrences in
`aata/2.3-primes-exercises.md` plus two integration tests asserting on their output.
