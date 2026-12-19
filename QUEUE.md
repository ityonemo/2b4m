# Work queue

**The ORDERED near-term sequence.** This file answers "what next?" — one list, in order, with
the blocking relationships named. It is deliberately short.

**An item lives in exactly ONE file.** When work is queued it MOVES here from `PINNED.md` and
is deleted there, so entries below are self-contained — there is no "see PINNED for detail".
`PINNED.md` keeps what is *not* scheduled: an unordered pool of independently-startable items.
If something here gets deprioritised, move it back.

**Completed entries are DELETED, not ticked** — the commit history records what happened. Keep
each entry's "blocked by" accurate, because that is the part that rots fastest and the part a
reader actually needs.

---

## Next: a `--library` check for lawless vocabulary

Fail on a library-declared `oper` or `pred` that no axiom or definition constrains, and on a
`macro` nothing in the library uses. A lawless operation is mapped by a model and transfers nothing, and nothing says so: ℚ[x]'s
`mulRatPoly` was mapped but lawless, found only when `fieldpoly.convolution` rejected a
`QPoly`. Build it like the unused-model check (`collectUnusedModels` in `src/root.zig`, its
error block in `src/main.zig`). The six restated `convolution` blocks and the per-carrier
`Seq` sorts stay: the no-parameterized-sorts ruling forces them.

## Then: sweep std for predicate conjuncts nothing consumes

`isTheIntegerDecomposition`'s coprimality conjunct put both monomials at index ZERO, so the
polynomial's only nonzero coefficient was `r + s`: the condition was about the single number
`r+s`, not about `r` and `s` being coprime. It checked green, and would have forever, because
nothing downstream consumed it.

This is the *restated argument* failure mode: a type-correct encoding of a different claim
than the source makes. Building the consumer is what exposes it: it forced "what ARE this
polynomial's coefficients", and the probe answered `add(r, s)`.

**The sweep:** every std predicate whose definition is a conjunction, checked conjunct by
conjunct for a proof that USES that conjunct after unfolding the definition. A conjunct no
proof reads gets a consumer: a small `exercise` that derives the consequence the conjunct is
meant to carry, which fails if the encoding says something else. Open: how to find "a proof
reads this conjunct" mechanically (the `and_lhs`/`and_rhs` and `tautology` sites after a
`by definition` step), or whether a per-predicate read is the honest method.

## Then: two size bridges in std/group

An isomorphism preserves `size`, |G| = |H|: reuse
`std/set/self-map.b4m`'s "a bijection carries a size" along φ (Theorem 9.6 (4) and (5) have
the same shape). And a `size` form of Lagrange, |G| = [G:H]·|H|, derived from
`lagrangesTheorem`'s listing form in `std/group/lagrange.b4m`.

## Then: a short form of `definition`, beside the long form

The long form restates the symbol twice, in the head and again on the clause's left
(`definition double(n): double(n) = add(n, n)`). Consider a short form that writes the head
once, `definition double(n) = add(n, n)`, `definition TWO = add(ONE, ONE)`: explicit and
non-recursive by construction, so it needs none of the long form's shape checks. A one-clause
`pred` already has this shape (`pred isZero(n: Nat) iff n = ZERO`); the question is `oper` and
`const`. Decide whether the long form then stays for anything the short form cannot say.

## Then: a certificate for `<=` goals over ℕ with a variable addend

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

## Then: a schema argument that carries a closure discharge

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

## Then: `arithmetic` decides strict-order facts over ℤ that no certifier proves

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

## Then: one printer of 2b4m source

`2b4m fmt` prints a parsed file through the AST's `render` methods (`src/ast.zig`), which read
the tree as written, comments included. `debug accelerant` prints a GENERATED certificate through
its own `Renderer` (`src/debug/accelerant.zig`), because a synthetic declaration's tokens have no
source text: their names live in the interner, and no parentheses are recorded, so it has to work
out where they are needed. The same construct can therefore come out in two layouts.

Giving `Canvas` a way to spell a token that has no source, and the `render` methods a way to add
the parentheses a generated tree needs, would let the certificate printer go.

## Then: an abstract linearity layer for continuity and differentiability

**Scheduled ahead of the matrix design** (user, 2026-12-18). The earlier finding still governs
HOW: linearity is a vector-space notion, so the work starts from the vector space
(`std/real/vector.b4m`, and `Fn` given genuine additive structure), not from an abstraction
invented over a bare `Fn` and reconciled with the real thing later. The observation behind it:
`tendsTo`, `continuousAt` and `isDerivativeAt` are all linear, so they share arithmetic
parameters and their sum/scaling theorems have a common shape. What follows is the measurement
of what abstracting that shape would and would not save.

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
so an `Fn`-based linearity layer is still greenfield. But the ℝ-vector-space seed exists:
**`std/real/vector.b4m`** axiomatizes an abstract normed real vector space at its `Value`
carrier — `ZERO`, `add`, `scale(Real, Value)`, `sub`, `abs`, with `addingIsAssociative`,
`addingIsCommutative`, `addingZeroChangesNothing`, `aScalingDistributesOverASum` and the norm
laws — discharged twice, by ℝ with `mul` and by ℂ with `mul(fromReal(r), z)`. So the
abstract-ℝ-vector-space shape works.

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

**ONE SPLIT DEFERRED.** `vector.b4m` is 3224 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Extracting the
carrier into its own file, so `r_n.b4m` could import the axioms without 3000 lines of
integration, is deferred (user's call 2026-12-10). Worth revisiting when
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

## Then: design a matrix theory

§7.1's last construction encrypts PAIRS of letters with an invertible 2×2 matrix over ℤ_26,
and §9's `det : GL_2(R) -> R*` wants the same. There is no matrix theory in std; both aata
sites are recorded as prose meanwhile. The work is the DESIGN: matrices were deferred during
Chapter 4 because no good shape had been worked out (user, 2026-11-20), and settling that shape
comes before any file is written.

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

## Then: the Chinese Remainder Theorem, ring/ideal form with Judson's ℤ instance

- Judson proves it over the integers as simultaneous congruences in §16.5
  (`vendor/aata/src/rings.xml`, "Chinese Remainder Theorem").
- aata stops at §16.4, and `aata/7.2-public-key-cryptography.md` leaves RSA's non-unit case as
  prose because CRT is unavailable.
- Scheduled before GRH, which needs it: the GRH Lean reference (`examples/grh-lean`) uses CRT
  in 17 files, mostly in the ideal/ring form (comaximal ideals, places, adeles, polynomial
  jets).
- So a std version should be the ring/ideal CRT, with Judson's integer statement as its ℤ
  instance, transcribed into `aata/16.5-…` when the chapter is reached.

## Then, together: nonlinear real decision, and `polynomial(model(M))`

Two questions about what `polynomial`'s neighbourhood should decide, taken up at the same time.

### Nonlinear real decision beyond `polynomial`

`arithmetic` decides linear facts and `polynomial` ring identities; nothing certifies a
nonlinear INEQUALITY (an SOS / Positivstellensatz certificate) or entailment from polynomial
hypotheses (a Gröbner basis). Decide whether either is wanted, and find the first proof on the
way to GRH that would use it.

### Assess `polynomial(model(M))` across the corpus

- The idea: let `polynomial` read the ring structure through a model's own `:` map, so it runs
  over a polynomial carrier whose operations are `addP`/`mulP`. Today it binds
  `add`/`mul`/`ZERO`/`succ` by well-known name and reports `the goal has no add/mul structure`
  there.
- A misbound operator then becomes a model error, caught where models are checked, rather than
  a tactic normalizing nonsense.
- Before building, measure how much it would collapse:
  - the hand-written ring-algebra steps over polynomial carriers (each polynomial layer states
    its own distributivity, identity and negation lemmas because no tactic supplies them);
  - the explicit steps written where a proof moved down a layer and lost its scalar-layer
    `polynomial` step. For example, porting `theNegationIsTheMinusOneScaling` from ℚ[x] to the
    ring layer turned one `[using polynomial(rational)]` into `ring.mulNegLeft` plus
    `mulOneLeftR`.
- Open design questions:
  - can the canonical expansion run in the source theory and transfer, or must it run in the
    target?
  - how does it sit with the `--fast` boundary, where `model` already drops the per-axiom
    coverage check?

## Then: GRH

**Blocked by:** clearing out `PAINPOINTS.md`, this file and part of `PINNED.md` first.

The target is the five statements of `examples/grh-lean/grh/src/Statements.lean`. Steps 1-4 of
`examples/grh-lean/2b4m/README.md` are built: series and convergence, functions between two
sorts, Dirichlet characters, and the L-series converging for Re(s) > 1
(`std/theories/dirichlet/lseries.b4m`). Step 5, the analytic continuation that Mathlib's
`LFunction` is, is not. `examples/grh-lean/2b4m/GAPS.md` lists the open design questions, and
`ABSTRACT-INTEGRAL-PLAN.md` is scheduled within this work.

The user has a specific strategy for this; it is to be written here when the work starts.

## Then: a `//-` pretty-printed restatement of each formula, from `2b4m fmt`

Every line of a proof that holds a formula gets a `//-` comment that restates it in
pretty-printed mathematics, produced by `fmt` from the formula rather than written by hand:

    forall x: Real; lessThan(x, add(x, ONE))
    //- ∀ x ∈ ℝ, x < x + 1

Symbolic quantifiers and membership, infix operators, numerals instead of `succ` towers, `√`,
`∸` and the like. `//-` is its own comment kind, so it is never mistaken for a why-comment; it is
the one sanctioned restatement of a step, which an ordinary `//` comment must not be. Open: the
notation table (per theory, or one corpus-wide), where the comment sits relative to the step,
and whether `fmt --check` fails on a missing or stale `//-` line.

## Very last: the kernel-rule usage counter (the user is building this)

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
