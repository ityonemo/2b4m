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

## Next: GRH phase 2 — build out std

An opaque `…Holds(…)` predicate stands for a whole Lean or Mathlib statement; every one std can already
state is restated as a macro (`lib/`, `new/` and `mathlib-*.b4m`), so each one still opaque is a diagnostic
flag that std content is not built yet. `grep -rn 'Holds(' examples/grh-lean/2b4m` lists what is left (458 in
`lib/` and `new/`, 2,063 in `mathlib-*.b4m`), each with its missing construct on a `// opaque:` line.
Macros are inlined into their uses at the end (a qualifying inliner is still to build).

The triage's 1,513 `THEORY` and 179 `DESIGN` rows fall into about forty `need` clusters; the largest
are measure and integration (231 rows), ring theory including an ideals-as-objects layer (209),
matrices (198), number fields (140), valuations and p-adics (about 150), general topology (121),
big operators over an arbitrary finite set (about 70), and subgroup index (21). The `cites "std/…"`
holes (about 2500, listed in `examples/grh-lean/2b4m/GAPS.md` Part 2 and found by
`grep -rn 'cites "std/' examples/grh-lean/2b4m`) name the same content from the other side. Each
theory below has its own QUEUE entry, and each entry names the theories it depends on. They are built
bottom-up, in the order the entries appear: finite sums, general topology, group index, roots of unity, ring laws, real
analysis gaps, ideals, modules, polynomials, then the matrix design and matrices,
unconditional sums, measure (three entries), valuations, number fields, p-adics, Galois theory, inner
product spaces, and schemes last. The matrix and vector design goes at the point where a theory first
needs it (polynomials come first, so the characteristic polynomial can follow it), and no earlier. About 40
triage rows are GRH-specific (the Fock model, Hall algebras, the project's own Weil and adelic lemmas);
they are not std content and stay in the GRH tree as theory files.

**Every theory entry ends with the same step:** reread the triage rows whose `need` is that theory, or
that it touches, and restate every `Holds` the new std content makes expressible as a macro over the new vocabulary.
Move the finished rows' verdicts to `PRESENT` or delete the rows; regroup the rest. The `DESIGN`
rows wait on their language question (varying-size matrices, totalizing sums such as `finsum`,
a choice operator, submodules as objects, universe-polymorphic categories); settle each before the
theories that depend on it.

The Chinese Remainder Theorem goes at the point in that order where a theory first needs it, and no earlier. The two-ideal form is built
(`std/ring/commutative/chinese-remainder.b4m`, theorem schemas over the two ideals' membership predicates:
existence, and agreement modulo both ideals), with its ℤ instance `std/integer/chinese-remainder.b4m` (coprime nonzero
m and n, uniqueness modulo mn). Still open, each placed by its consumer:

- the ℕ form GRH's call sites cite (`Nat.chineseRemainder`, a natural solution), by reducing the ℤ solution modulo
  mn;
- finitely many pairwise-coprime moduli, by induction;
- R/(I∩J) ≅ R/I × R/J, which needs a product-ring theory first.

## Then: std: finite sums and products over a finite set

Depends on: `std/set/finite`, `std/monoid`, `std/peano/nested-sum`. Unlocks: about 75 rows (`finset/big-operator`, `finite/big-operator`, finite-type cardinality, set cardinality).

Files: `std/set/monoid.b4m`, a commutative monoid over a finite set predicate, with `std/set/monoid/{interval,reindex,exchange}.b4m`; the additive form by model.

A sum or product of a family indexed by a finite set, over a commutative monoid, with the interval, split-off-the-last-term, reindexing-by-a-bijection, and pairwise exchange laws. Std has only the ℕ-indexed `sumUpTo` and `productUpTo`. `finsum` and `finprod` (an infinite support totalized to 0) stay out: the no-totalizing-functions rule makes them a design question, handled by the unconditional-sum entry.

## Then: std: general topology and filters

Depends on: `std/set`, `std/real/metric` (as a model), finite sums. Unlocks: about 110 rows (`topology/space`, `topology/topological-group`, `topology/topological-ring`, `filter/filter-basics`, uniform and valued-field topology).

Files: `std/topology.b4m` with `std/topology/{filter,compact,product,quotient,uniform,group,ring}.b4m`; `std/real/metric` becomes a model of the root.

Topological spaces, closure, density, compactness, product, quotient and restricted-product topologies, topological groups and rings, filters with `Tendsto` and neighbourhood filters. `std/real/metric` becomes a model of the general layer. Std's compactness today is metric only.

## Then: refactor open and closed sets in ℝ and ℂ to model the topology

Depends on: general topology and filters. Unlocks: one topology for the whole tree, in place of the
metric-only open and closed sets std has today.

Files: `std/real/metric/open.b4m`, `std/real/metric.b4m`, `std/real/metric/compact.b4m`, `std/real/heine-borel.b4m`,
`std/complex/contour.b4m`, and the holomorphic and continuity files that cite them.

Once `std/topology.b4m` exists, ℝ and ℂ model it, and `isOpen`, `isClosed`, compactness and continuity
become the topology's notions at the metric topology, not separate definitions with their own laws. The
consumers (Heine–Borel, the extreme and intermediate value theorems, contour integration, holomorphic
functions) keep their statements and cite the topology's facts. The same rule as everywhere: the theorems
the refactor makes redundant are deleted, and `check std --library` stays green.

## Then: std: subgroup index and the remaining group-order facts

Depends on: `std/group/lagrange`, `std/group/coset`, finite sums. Unlocks: about 27 rows (`group/index`, `group/order`).

Files: `std/group/index.b4m`; order-of-power and the additive-order forms extend `std/group/order.b4m`.

Index of a subgroup (finite case), index multiplicativity, the order-of-a-power formula, the additive-order forms through the abelian model, and the small closure facts nobody stated (a subgroup is closed under finite sums, powers below the order are distinct, a homomorphism preserves finite order).

## Then: std: roots of unity

Depends on: `std/group/order`, `std/field/units`, `std/complex/exp`, `std/integer/mod-n-units`. Unlocks: about 13 rows (`field/roots-of-unity`).

Files: `std/field/root-of-unity.b4m` (abstract), `std/complex/root-of-unity.b4m` (the ℂ instance by model).

Primitive roots of unity in a field and in ℂ, the cyclic group they form, and their images under injective ring maps.

## Then: std: commutative-ring divisibility, units and ring-map laws

Depends on: `std/ring/commutative`, `std/ring/homomorphism`, `std/ring/binomial`. Unlocks: about 25 rows (`ring/elementary-algebra`, `ring/units`, `ring/divisibility-comm`, `ring/homomorphism-casts`).

Files: `std/ring/commutative/divisibility.b4m`, `std/ring/units.b4m`, `std/ring/homomorphism/preserves.b4m`, `std/ring/characteristic.b4m`.

x−y ∣ xⁿ−yⁿ, units and associates, preservation of mul, sub, one and ℕ-casts by a ring homomorphism, and characteristic.

## Then: std: real power order, infimum and the small real-analysis gaps

Depends on: `std/real`. Unlocks: about 40 rows (`real/power-order`, `real/infimum-indexed`, `real/sqrt-order`, `real/abs-*`, `metric/compact-image`).

Files: `std/real/power/order.b4m`, `std/real/infimum.b4m`, `std/real/abs/product.b4m`; the compact-image facts extend `std/real/metric/compact.b4m`.

Monotonicity and injectivity of powers on the nonnegative reals, Bernoulli's inequality, infimum beside the supremum, the finite-product absolute value, and the compact-image facts in `std/real/metric/compact`.

## Then: std: ideals as objects

Depends on: `std/ring/factor`, `std/ring/commutative`, finite sums. Unlocks: about 55 rows (`ring/ideal-objects`, `ring/ideal-lattice`, `ring/ideal-maximal-prime`).

Files: `std/ring/ideal.b4m` with `std/ring/ideal/{span,sum,product,power,comap,prime,maximal,quotient}.b4m`.

An ideal as a value, not a membership predicate over one fixed ring: span, sum, product, power, comap, prime and maximal ideals. A theory is stated for one ambient ring and reached at each instance through a model, as std does everywhere; a limit of that route is addressed when an entry hits it.

## Then: std: modules as objects (submodule lattice, quotient, direct sum, tensor product, length)

Depends on: `std/ring/module`, ideals as objects, finite sums. Unlocks: about 55 rows (`module/quotient`, `module/span-of-set`, `module/submodule-lattice`, `module/tensor-product`, `module/length`, `ring/tensor-product`).

Files: `std/ring/module/{submodule-lattice,quotient,direct-sum,tensor,length}.b4m`; algebras and the tensor product of rings in `std/ring/tensor.b4m`.

Submodules as values (std has only the `inSubmodule` predicate), set-indexed span, quotient modules, direct sums, tensor products, and composition length.

## Then: std: polynomials in several variables, evaluation and splitting

Depends on: `std/ring/polynomial`, `std/field/polynomial`, finite sums, ideals as objects. Unlocks: about 70 rows (`polynomial/multivariate`, `mvpolynomial/core`, `polynomial/algebra-eval`, `polynomial/splitting`, `polynomial/cyclotomic`, `polynomial/multiset-roots`).

Files: `std/ring/polynomial/multivariate.b4m` with `std/ring/polynomial/multivariate/{homogeneous,substitution,evaluation}.b4m`; splitting, cyclotomic and multiset roots in `std/field/polynomial/{splitting,cyclotomic,roots}.b4m`.

Multivariate polynomials, homogeneous pieces, substitution, evaluation at an element of an algebra, splitting fields, cyclotomic polynomials, and roots as a multiset.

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

**Concrete vectors, `Vec(sort, n)`.** `Vector` is the abstract vector space's sort (the
linearity entry above); `Vec(sort, n)` names a concrete one, and its shape is part of this
design, since a matrix acts on those vectors.

**ℝⁿ GOES AT `std/real/vector/r_n.b4m`** (user's naming, 2026-12-10) — the CONCRETE instance
beside the ABSTRACT one, which is why `vector.b4m` is the parent of a `vector/` directory in the
usual corpus shape (`real/trig.b4m` + `real/trig/`). NOT STARTED, and nothing depends on it yet.
When it is built it should MODEL `vector.b4m`'s carrier rather than restate the laws, the way
ℂ's integral already does; expect the partial-axiom gaps listed in the linearity entry to be the first thing it wants,
since an ℝⁿ consumer has no reason to stay inside the nonnegative-scaling guard.

The `Vec(sort, n)` naming puts that path in question: settle whether ℝⁿ is `Vec(Real, n)` at the
field-level vector layer or stays at `r_n.b4m` as part of this design.

**ONE SPLIT DEFERRED.** `vector.b4m` is 3224 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Extracting the
carrier into its own file, so `r_n.b4m` could import the axioms without 3000 lines of
integration, is deferred (user's call 2026-12-10). Worth revisiting when
`r_n.b4m` is actually built — the open risk is that `std/complex/integral.b4m`'s model block
would then have to map across two source namespaces instead of one. Memory
`model-source-theory-only` says a multi-namespace overlay works, so this is expected to be fine,
but it is UNMEASURED.

## Then: std: matrices, determinants, traces and characteristic polynomials

Depends on: the matrix design, finite sums, `std/permutation/parity`, polynomials, `std/field/vector`. Unlocks: about 200 rows (`matrix/*`).

Files: `std/mat.b4m` with `std/mat/{determinant,trace,adjugate,block,charpoly,conjugate,norm,positive}.b4m`, and `std/vec.b4m` for the concrete `Vec(sort, n)` it acts on (the matrix design settles both shapes).

Built after the matrix design above: matrices over a ring, the determinant by the Leibniz formula, trace, adjugate, block matrices, characteristic polynomial, conjugate transpose, and the matrix norms and positive-semidefinite order over ℝ and ℂ.

## Then: std: unconditional sums and the extended nonnegative reals

Depends on: general topology and filters, finite sums, `std/real/sequence/series`. Unlocks: about 30 rows (`series/unconditional-sum`, `real/extended-nonnegative`, `measure/ennreal`, `finsum/finprod`).

Files: `std/series/unconditional.b4m`, `std/real/extended-nonnegative.b4m`.

Sums over an arbitrary index with a convergence predicate (never a totalized `tsum`), reindexing invariance, dominated convergence for series, and ℝ≥0∞ with its order and arithmetic.

## Then: std: measure and the Lebesgue integral

Depends on: unconditional sums and ℝ≥0∞, general topology. Unlocks: about 90 rows (`measure/measure-basics`, `measure/lebesgue-integral`, `measure/lower-lebesgue-integral`, `measure/integrability`).

Files: `std/measure.b4m` with `std/measure/{basic,measurable,lebesgue,integrable,convergence}.b4m`.

σ-algebras, measures, measurable maps, the lower Lebesgue integral of a nonnegative function, integrability, and the monotone and dominated convergence theorems.

## Then: std: the Bochner integral, product measures and Lp spaces

Depends on: measure and the Lebesgue integral, modules as objects. Unlocks: about 85 rows (`measure/bochner-integral`, `measure/product-measure*`, `measure/lp-spaces`, `measure/gaussian-integral`).

Files: `std/measure/{bochner,product,fubini,lp,gaussian}.b4m`.

The integral of a function into a Banach space, Fubini and Tonelli, Lp spaces, and the Gaussian integral.

## Then: std: the abstract integral, modelled by every concrete integral

Depends on: the Bochner integral, product measures and Lp spaces; `std/real/vector/integral.b4m`,
`std/complex/segment/integral.b4m`. Unlocks: integration by parts, change of variables, the mean value
inequality, interval splitting and dominated bounds, each proved once.

Files: `std/integral.b4m`. The design is `ABSTRACT-INTEGRAL-PLAN.md`.

An axiomatic theory of what every integral satisfies (linearity, interval additivity, monotonicity, the
norm bound, uniqueness), which the Riemann–Darboux integral and the Bochner integral each model by
discharging those laws as obligations from their own construction. It proves nothing about integrability;
that stays per integral. The existing linearity proof in `std/real/vector/integral.b4m` is re-aimed at a
`<-` obligation, not rewritten. The plan's reason for scheduling it last (one integral gives the layer
nothing to earn) no longer holds once the Bochner integral exists.

## Then: std: the Riemann integral agrees with the Lebesgue and Bochner integrals

Depends on: the Bochner integral, product measures and Lp spaces; `std/real/vector/integral.b4m`,
`std/complex/integral.b4m`, `std/complex/segment/integral.b4m`. Unlocks: GRH statements about the
Lebesgue and Bochner integrals talking to the existing Riemann-based real and complex analysis.

Files: `std/measure/riemann.b4m`.

Comparison theorems, not a refactor: a Riemann-integrable function on an interval is Lebesgue-integrable
with the same value, and a contour integral is the Bochner integral of the pullback along the path. The
Riemann theory stays as it is, and a consumer moves off it only when it needs to.

## Then: std: Haar measure

Depends on: measure and the Lebesgue integral, topological groups. Unlocks: about 35 rows (`measure/haar-measure`).

Files: `std/measure/haar.b4m`.

Existence and uniqueness of Haar measure on a locally compact group, invariance, and the quotient and covolume statements.

## Then: std: valuations

Depends on: ideals as objects, localization, general topology, `std/ordering`. Unlocks: about 70 rows (`valuation/basic`, `valuation/valuation-ring`, `valuation/value-group*`, `valuation/local-gl`, `valuation/ultrametric`).

Files: `std/valuation.b4m` with `std/valuation/{ring,value-group,ultrametric,equivalence,discrete}.b4m`.

Valuations with values in an ordered group, valuation rings, the value group, ultrametric norms, equivalence of valuations, and discrete valuation rings.

## Then: std: number fields, places and Dedekind domains

Depends on: ideals as objects, valuations, polynomials, `std/field/vector/extension`, matrices (trace and norm). Unlocks: about 110 rows (`number-field/*`).

Files: `std/number-field.b4m` with `std/number-field/{ring-of-integers,dedekind,class-group,ideal-norm,norm-trace,different,place,cm-field}.b4m`; lattices in `std/number-field/zlattice.b4m` (names pending).

The ring of integers, Dedekind domains and the class group, ideal norm and absolute norm, trace and norm of an extension, different and discriminant, finite and infinite places, CM fields, and lattices in real vector spaces.

## Then: std: p-adic numbers, Witt vectors and period rings

Depends on: valuations, general topology, number fields, perfect rings. Unlocks: about 90 rows (`padic/*`, `padic-hodge/*`, `ring/p-adic-valuation-power-series`, `padic/witt-fontaine`).

Files: `std/padic.b4m` with `std/padic/{integers,completion,witt}.b4m` and `std/padic/period-ring/{fontaine,frobenius,hodge-tate}.b4m`.

ℚ_p and ℤ_p, adic completion, Witt vectors, the Fontaine period rings, linear Frobenius and Hodge–Tate jumps.

## Then: std: infinite Galois theory and profinite groups

Depends on: topological groups, number fields, `std/field/vector/extension`. Unlocks: about 15 rows (`galois/infinite-galois`, `profinite/*`, `galois/cyclotomic-character`).

Files: `std/field/galois/infinite.b4m`, `std/topology/profinite.b4m`, `std/field/cyclotomic-character.b4m`.

The Krull topology, profinite groups, the cyclotomic character, and the decomposition and inertia groups.

## Then: std: inner product spaces and normed analysis

Depends on: general topology, the matrix theory, `std/real/vector`. Unlocks: about 30 rows (`inner-product/space`, `normed/frechet-derivative`, operator norms, Hilbert bases).

Files: `std/inner-product.b4m` with `std/inner-product/{orthogonal,hilbert}.b4m`, and `std/normed/{frechet,operator-norm}.b4m`.

Inner product spaces, orthogonal projection and Gram–Schmidt, Hilbert bases, Fréchet derivatives and the operator norm.

## Then: std: schemes and abelian categories

Depends on: ideals as objects, localization, a category design. Unlocks: about 40 rows (`scheme/*`, `category/*`, `abelian categories`, `Ext`).

Files: `std/category.b4m` with `std/category/{abelian,ext}.b4m`, then `std/scheme.b4m` with `std/scheme/{spectrum,affine,morphism}.b4m`.

Last, and gated on a design question std has not faced: universe-polymorphic categories. Prime spectrum and affine schemes need only ideals and localization and can come earlier if a consumer asks.

## Then: GRH phase 3 — prove the internals, in parallel

Agents take the files phase 1 laid out, one each, and replace each `<headline>Internals` hole
with a proof. The phase-1 layout keeps agents out of each other's files, and every commit still
checks through the stack.

The phase-2 std entries replace the `cites` holes as they land. Phase 3 ends when a plain strict
`check` of the top statement file is fully verified.

Step 5 of `examples/grh-lean/2b4m/README.md` lands here: the analytic continuation that
Mathlib's `LFunction` is. `examples/grh-lean/2b4m/GAPS.md` lists the open design questions, and
`ABSTRACT-INTEGRAL-PLAN.md` is scheduled within this work.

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
