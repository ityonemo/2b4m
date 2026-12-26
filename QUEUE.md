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
`grep -rn 'cites "std/' examples/grh-lean/2b4m`) name the same content from the other side. Each theory below has its own QUEUE entry. An entry names a **wave** and the entries it depends on; it is
startable once every entry it depends on is done, so every entry in a wave is independent of the others in
that wave and the entries of a wave run as a swarm. The entries appear in wave order:

| wave | entries |
|---|---|
| 0 | finite sums and products; general topology; subgroup index; roots of unity; commutative-ring laws; real-analysis gaps; submodules as objects; the two-level sort table; the GRH reconciliation |
| 1 | the ℝ/ℂ topology refactor; the roots-of-unity and topology remnants; vectors that carry their length; residue classes that carry their modulus; ideals; direct sums and tensor products; multivariate polynomials; splitting fields and cyclotomic polynomials; unconditional sums and ℝ≥0∞; normed and Banach spaces; matrices; infinite Galois theory |
| 2 | measure and the Lebesgue integral; matrices acting on vectors; valuations; localization; inner products and the Fréchet derivative; matrix norms |
| 3 | the Bochner integral; Haar measure; p-adics; number fields; schemes and abelian categories |
| 4 | the abstract integral; the Riemann, Lebesgue and gauge integral bridge |

The settled matrix and vector convention gates the vector and matrices entries. A swarm of one wave
follows the coordination-file protocol in `examples/grh-lean/2b4m/WAVES.md`: an agent that needs a change
in a file another entry owns appends to an append-only coordination file and messages the owner. Every
entry owns its own files, and the finite-sum core (`std/set/monoid.b4m`, whose well-definedness theorem
every other law rests on) is built by one agent before its sub-files fan out.

**The tail of every wave is a GRH reconciliation pass.** Once a wave's entries are merged and the gates pass, one agent in `examples/grh-lean/2b4m/` (committed in the submodule, then the pointer bumped) takes each theorem and theory the wave added and: replaces every `cites "std/…"` hole and every opaque `…Holds(…)` macro whose content now exists with a std citation or a restated macro; re-runs `check --draft` on the files it touched; and updates `GAPS.md` (counts, and the rows no longer missing). A wave is closed when its pass is done. The next wave does not launch before it.

About 40 triage rows are GRH-specific (the Fock model, Hall algebras, the project's own Weil and adelic lemmas);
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

Wave 0. Built: `std/set/monoid.b4m` and `std/set/monoid/{interval,reindex,natural,exchange,cartesian,real}.b4m`, the sum over a finite set of a commutative monoid with its interval, reindexing, ℕ-valued and pairwise-exchange laws; the sum over a product of two finite sets (`cartesian`: a set is the product of two sets along two projections, with no pair sort, and its sum is the sum of the row sums); and the carrier ℝ under addition and under multiplication (`real`: `RealMapHasSetSums` and `RealMapHasSetProducts`, the sum over an initial segment equal to the series partial sum `sumUpTo` and the product over one equal to `productUpTo`). The sum and product at a general commutative ring (`ring`: `RingMapHasSetSums`, `RingMapHasSetProducts`, and the row laws of the sum and of the product over a product of sets); the sum over an initial segment of naturals equal to `peano.sumUpTo` (`natural/sum`); the integer carrier under addition and multiplication with the sum over a segment equal to ℤ`sumUpTo` and the product equal to ℤ`productUpTo` at the embedded length (`integer`). Unlocks: about 75 rows (`finset/big-operator`, `finite/big-operator`, finite-type cardinality, set cardinality).

Remaining: nothing. Built: `std/set/monoid/cartesian/relation-sum.b4m` (with `relation-sum/rows.b4m`, `carried.b4m` and `product.b4m`), the bridge from the pairs of a product relation to the points of its two factors. A row `{c} x B` over one fixed point carries a listing of a set of points to a listing of the row with the same fold (`aSumOverARowIsTheSumOverItsSet`), and the product of two sets of points is the product of two rows along two projections, so the pair-level `aSumOverAProductIsTheSumOfItsRows` gives `aSumOverAProductOfPointsIsTheSumOfItsRows`: the sum over `Product` of a summand on pairs equals the point-level sum over `A` of the point-level row sums over `B`. The multiplicative form is restated at `listingProduct` in `std/set/monoid/cartesian/relation-product.b4m` (with `relation-product/carried.b4m` and `relation-product/pair-rows.b4m`; `relation-sum/rows.b4m` and `product.b4m` are fold-independent and reused): `aProductOverARowIsTheProductOverItsSet` and `aProductOverAProductOfPointsIsTheProductOfItsRows`, since the row bridge is proved at the additive fold and `RingMapHasSetProducts` cannot carry it.

`finsum` and `finprod` (an infinite support totalized to 0) stay out: the no-totalizing-functions rule makes them a design question, handled by the unconditional-sum entry.

## Then: std: general topology and filters

Wave 0. Built: `std/topology.b4m` (open, closed and neighbourhoods, interior and closure, Hausdorff), `std/topology/filter.b4m` (filters, neighbourhood filters, `Tendsto`), `std/topology/compact.b4m` (compact sets), `std/topology/map.b4m` (continuous maps), `std/topology/compact/image.b4m` (the image of a compact set under a continuous map is compact), `std/topology/product.b4m` (the product of the ambient space with the map target space, its open rectangles and projections), `std/topology/group.b4m` (topological groups, continuous translations and inversion, neighbourhood transport), `std/topology/product/topology.b4m` (the pairs as a model of the root topology, with the set algebra on pairs and a basis of open rectangles), `std/topology/product/hausdorff.b4m` (the product of two Hausdorff spaces is Hausdorff), `std/topology/ring.b4m` (a topological ring: continuous addition, negation and multiplication, with continuous translations and multiplications by a fixed element), `std/topology/quotient.b4m` (the quotient topology: open and closed sets by preimage, the quotient map continuous, the universal property for maps out of a quotient into the ambient space), `std/topology/uniform.b4m` (uniform spaces by a base of entourages: the induced uniformly open sets satisfy the open-set laws, uniformly continuous maps pull uniformly open sets back) and `std/real/metric/topology.b4m` (a metric space as a model of the root). Unlocks: about 110 rows (`topology/space`, `topology/topological-group`, `topology/topological-ring`, `filter/filter-basics`, uniform and valued-field topology).

Remaining: see `std: the topology remnants`.

## Then: std: subgroup index and the remaining group-order facts

Wave 0. Built: `std/group/index.b4m`, the index of a subgroup and its multiplicativity, and the element-order facts it uses in `std/group/order.b4m`; `std/group/index-subgroup.b4m`, the index of one subgroup in another as the quotient of their sizes (existence, uniqueness, multiplicativity along a chain, index one is equality); `std/group/order-additive.b4m`, the additive order of a ring element through the ring's abelian group; `std/group/order-homomorphism.b4m`, a homomorphism carrying powers to powers and finite order to finite order, with the order of the image dividing the order. Unlocks: about 27 rows (`group/index`, `group/order`).

Also built: `std/group/index-cosets.b4m`, the index through coset representatives (`isACosetTransversal`, `hasCosetIndexIn`) proved equal to the size-based `hasIndexIn`; `std/group/order-injective.b4m`, an injective homomorphism sends an element of order n to one of order n.

Nothing remains.

## Then: std: roots of unity

Wave 0. Built: `std/field/root-of-unity.b4m` (primitive roots and the cyclic group they form), `std/complex/root-of-unity.b4m` (the ℂ instance by model), `std/complex/root-of-unity/geometric-sum.b4m` (the geometric sum over the powers of a root of unity, vanishing at every exponent the order does not divide), `std/complex/root-of-unity/divisible-sum.b4m` (the sum is n at an exponent the order divides) and `std/complex/root-of-unity/primitive.b4m` (cis θ is a primitive n-th root when n θ is a full turn, from `cos x ≠ 1` on (0, 2π) in `std/real/trig/pi.b4m`, which also exports `cos > 0` on [0, π/2)). Unlocks: about 13 rows (`field/roots-of-unity`).

Remaining: see `std: the roots-of-unity remnants`.

## Then: std: commutative-ring divisibility, units and ring-map laws

Wave 0. Built: `std/ring/commutative/divisibility.b4m`, `std/ring/units.b4m`, `std/ring/homomorphism/preserves.b4m`, `std/ring/characteristic.b4m`, `std/ring/characteristic/domain.b4m` (the characteristic of a domain is zero or prime, prime stated as `isPrime(toInt(n))`), `std/ring/frobenius/choose.b4m` (p divides C(p, k) for 0 < k < p) and `std/ring/frobenius.b4m` (x ↦ xᵖ is additive in prime characteristic, multiplicative and fixes 1). Unlocks: about 25 rows (`ring/elementary-algebra`, `ring/units`, `ring/divisibility-comm`, `ring/homomorphism-casts`).

Nothing remains.

## Then: std: real power order, infimum and the small real-analysis gaps

Wave 0: built. `std/real/power/order.b4m`, `std/real/infimum.b4m` and `std/real/abs/product.b4m` cover the monotonicity and injectivity of powers, Bernoulli's inequality, the infimum and the finite-product absolute value. Nothing remains.

## Then: std: submodules as objects, quotient modules and the span of a set

Wave 0. Built: `std/ring/module/{submodule-lattice,quotient,span}.b4m`. Unlocks: about 30 rows (`module/quotient`, `module/span-of-set`, `module/submodule-lattice`, `module/submodule-as-object`).

Built also: `std/ring/module/quotient/fixed.b4m`, the quotient module at the fixed submodule as a module (the model `FixedQuotientsAreAModule`, so the module theory transfers to the classes of `FIXED_SUBMODULE`), and the equality of spans in `span.b4m` (two spans coincide exactly when each set lies in the other's span). Nothing remains.

## Matrix convention (settled)

The design is settled; the convention below gates the matrix and vector entries.

**The convention.** A matrix is one sort `Mat` whose elements carry their shape: `rows(A)` and `cols(A)` are opers, entries are `entry(A, i, j) requires i < rows(A) and j < cols(A)`, and `add`, `mul`, `det` and `trace` are guarded on the shapes they need. `Vec` is the abstract vector space over a cartesian product, its own sort in `std/vec.b4m`: the n-tuples of scalars of an abstract ring `Scalar`, whose elements carry their length the way a matrix carries its shape: `len(v)` is an oper, `entry(v, i) requires i < len(v)`, and `add`, `scale` and the dot product are guarded on equal lengths. No dimension is a pinned constant. `Vec where len = n` is a model of the fully abstract `Vector` at each n, reached by a model per instance, and the fixed-size matrix ring M_n(R) is `Mat where rows = n and cols = n`. A matrix acts on a vector through `asColumn(v)`, the matrix with `cols = 1`, with `apply(A, v) requires cols(A) = len(v)`. The same convention gives `Residue` its modulus.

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

**`Vector` and `Vec`.** `Vector` is the fully abstract vector space (`std/field/vector.b4m`, a theory
over a field). `Vec` is the abstract vector space over a cartesian product: the n-tuples of scalars of an
abstract ring `Scalar`, whose elements carry their length (`len(v)` is an oper). `Vec where len = n` is
a model of `Vector` at each n. A matrix acts on `Vec` vectors, so the shape of `Vec` is part of this
design.

**`Tuple`, the container under `Vec` and `Mat`.** An abstract container over any sort `Scalar`: a sort `Tuple` whose elements carry their length (`len(t)` an oper), `entry(t, i) requires i < len(t)`, an existence axiom building a tuple from a count and a sequence, and extensionality. It asks nothing of `Scalar`, so exponent tuples over ℕ (the monomials of multivariate polynomials), pairs over ℤ_26 and tuples over sets all fit. The algebra is layered on it, each layer asking only for what its laws use: pointwise `add` needs a commutative monoid, `scale` a ring, the dot product a commutative ring and finite sums, and `Vec` (the vector space over a cartesian product) needs the structure `Vector` asserts, modelled at each `len = n`. `Mat` follows the same split.

`Tuple` is not built from `Pair`. `Pair` (`std/pair.b4m`) is a special case of `Tuple` at the diagonal, and stays privileged because relations and functions use it throughout; it is also the heterogeneous case, which a `Tuple` is not. A `Tuple` of length n built from pairs would need a sort per nesting depth, and 2b4m has no parameterized sorts, so `Tuple` is its own axiomatized sort. The one link now is the diagonal: `Tuple where len = 2` over a sort is a model of `Pair` at that sort twice, `fst` as entry 0 and `snd` as entry 1.

**ℝⁿ GOES AT `std/real/vector/r_n.b4m`** (user's naming, 2026-12-10) — the CONCRETE instance
beside the ABSTRACT one, which is why `vector.b4m` is the parent of a `vector/` directory in the
usual corpus shape (`real/trig.b4m` + `real/trig/`). NOT STARTED, and nothing depends on it yet.
When it is built it should MODEL `vector.b4m`'s carrier rather than restate the laws, the way
ℂ's integral already does; expect the partial-axiom gaps listed in the linearity entry to be the first thing it wants,
since an ℝⁿ consumer has no reason to stay inside the nonnegative-scaling guard.

`Vec` is the vector space over a cartesian product, so ℝⁿ is `Vec` over `Scalar = Real` at `len = n`,
reached by a model per instance. Settle whether that instance needs its own file `r_n.b4m`, or is only
the model of `Vec where len = n` over ℝ and the file is dropped.

**ONE SPLIT DEFERRED.** `vector.b4m` is 3224 lines, of which only the first ~45 are the vector
space; the rest is partitions, Riemann sums, the ML bound and integral linearity. Extracting the
carrier into its own file, so `r_n.b4m` could import the axioms without 3000 lines of
integration, is deferred (user's call 2026-12-10). Worth revisiting when
`r_n.b4m` is actually built — the open risk is that `std/complex/integral.b4m`'s model block
would then have to map across two source namespaces instead of one. Memory
`model-source-theory-only` says a multi-namespace overlay works, so this is expected to be fine,
but it is UNMEASURED.

## Then: restate the weakened GRH macros, and a Tychonoff theory

After the naming sweep. The wave-0 triage restatement left macros weaker than their Lean statement; each carries a `// lost:` line. Read every `// lost:` line in `examples/grh-lean/2b4m/mathlib-*.b4m` against the Mathlib statement it cites, one agent per group of files. The ones to settle first: T1 stated as Hausdorff (`mathlib-k3`), the dropped conjunct of `aLimitOfAFilterOnAHausdorffSpaceIsUnique` (the infimum of filters, `mathlib-d7`), the double-sum exchange dropped from the reindexing macro (`mathlib-d7`), the two-piece restriction of the disjoint-union sum (`mathlib-d7`), and every macro in `mathlib-e6`, `mathlib-g1`, `mathlib-k4` and `mathlib-m4`, whose author could not check against Mathlib. Restate each in full where std can, or leave it opaque with the missing construct named. A product topology goes into `std/topology/product.b4m`. The Tychonoff theory is `std/topology/tychonoff/`, which builds the separation axioms T0 to T5 one file each (`t0.b4m`, `t1.b4m`, up to `t5.b4m`), with the theorems that relate them, and the theorem that a product of compact spaces is compact, for the rows that need it (`mathlib-h3`).

## Then: an audit of every recursion system, then recursion as definition blocks

The audit: every way std and the engine express recursion, listed and compared. A recursive `oper` or `pred` as a definition block with `termination:`, a `…Zero` and `…Succ` pair of axioms, the long form `definition`, a recursive definition reached through a `model`, the `induction` and `strong_induction` tactics, schemas over a predicate (`prop(Nat)`), and the sequence-building postulates (`productUpTo`, `sumUpTo`, `at`). For each: how many uses std has, what `--axioms` reports, what the kernel and the consistency check owe, where the recursion argument sits, and whether a second route proves the same thing. Its output is one recommended form per case and the list of std files still on a weaker one.

The conversion it orders: about 160 axioms in 40 files state a recursion as a `…Zero` and `…Succ` pair (`productUpTo`, the integer and power laws, `binomialSum`, `nested-sum`, `cauchy-product`). Convert each pair to a definition block with `termination:` where the block form fits, and to the long form `definition f(x): clause` at the least, so `--axioms` reports a definition and not an assumption. A citation `[by cite fZero]` becomes `[by definition(0) f]` and `[by definition(1) f]`; a model line `src.fZero <- fZero` pairs the two blocks arm for arm. Take one file at a time, base theories first (`std/peano`, `std/integer`, `std/real`, `std/power`, `std/group/product`), the way the naming sweep does.

## Then: std: resolve the two-level sort table and the duplication it causes

Wave 0, last. Depends on: nothing. Unlocks: a settled shape for every theory that needs pairs, before the wave 1 entries add more.

A product of two sets is a set of pairs, and a pair is not an `Element`, so std has two levels of the same shapes:

| | the sort | what it is |
|---|---|---|
| things | `Element` | the universe that sets hold |
| | `Point` | another name for `Element`, used in the homogeneous files |
| collections of things | `Set` | a set of `Element`s |
| functions on things | `Fn` | a function `Point → Point` |
| pairs of things | `PointPair` | an ordered pair of two `Point`s |
| collections of pairs | `PointRelation` | a set of `PointPair`s (a relation on points) |
| functions on pairs | `PairFn` | a function `PointPair → PointPair` |
| outliers | `Pair`, `Relation` | the older two-sorted versions in `std/pair.b4m` and `std/relation.b4m`, with a Left sort and a Right sort |

| | level 1: things | level 2: pairs of things |
|---|---|---|
| the item | `Point` (= `Element`) | `PointPair` |
| a collection of items | `Set` | `PointRelation` |
| a function on items | `Fn` | `PairFn` |

Resolve the table, and the reduplication that follows from it:

- decide whether level 2 stays a copy of level 1 (a model of each theory at `PointPair`) or collapses into level 1 by an injective pairing `Element × Element → Element` (one axiom on every model of `std/set.b4m`);
- the reduplication to resolve: `PairFn`, `PointRelation` as a `Set`, `pair-finite` and `pair-sum` copy `Fn`, `Set`, the finite-set theory and the sum theory; the set algebra is restated at `PairSet` and `PlaceSet` and the six entourage laws at `PlaceCoupleSet`; the row-sum law stands over `Element`, over ring maps and over pairs;
- the bridge from a sum over the pairs of a product relation to the iterated sum over the points of its factors (a generic reindex of a set sum along an injective map, or the product as the image of its factors under `pair`);
- relate `Pair` and `Relation` to `PointPair` and `PointRelation`, or retire one pair.

The names are settled separately (`PINNED.md`, "Names of the sorts").

## Then: GRH reconciliation, wave 0

Wave 0, tail. Depends on: every wave-0 entry above merged, and the resolve-the-sort-table entry settled or deferred. Unlocks: wave 1.

One agent in `examples/grh-lean/2b4m/` (a submodule worktree: commit there, then bump the pointer). For each theorem and theory wave 0 added (finite sums and products over a set and over pairs, general topology and filters and its remnants, subgroup index, roots of unity and its remnants, commutative-ring laws, real-analysis gaps, submodules as objects), grep `cites "std/` and the `// opaque:` lines that name the construct, replace each hole whose content now exists, run `check --draft` on every touched file, and update `GAPS.md`. Report the statements that came out weaker than Lean's for the audit.

## Then: refactor open and closed sets in ℝ and ℂ to model the topology

Wave 1. Depends on: general topology and filters. Unlocks: one topology for the whole tree, in place of the
metric-only open and closed sets std has today.

Files: `std/real/metric/open.b4m`, `std/real/metric.b4m`, `std/real/metric/compact.b4m`, `std/real/heine-borel.b4m`, `std/complex/contour.b4m`, and the holomorphic and continuity files that cite them. The compact-image and bounded-range facts on compact sets join `std/real/metric/compact.b4m` here.

Once `std/topology.b4m` exists, ℝ and ℂ model it, and `isOpen`, `isClosed`, compactness and continuity
become the topology's notions at the metric topology, not separate definitions with their own laws. The
consumers (Heine–Borel, the extreme and intermediate value theorems, contour integration, holomorphic
functions) keep their statements and cite the topology's facts. The same rule as everywhere: the theorems
the refactor makes redundant are deleted, and `check std --library` stays green.

## Then: std: ideals as objects

Wave 1. Depends on: submodules as objects (an ideal is a submodule of the ring over itself). Unlocks: about 55 rows (`ring/ideal/objects`, `ring/ideal/lattice`, `ring/ideal/maximal-prime`).

Files: `std/ring/ideal.b4m` with `std/ring/ideal/{span,sum,product,power,comap,prime,maximal,quotient}.b4m`.

An ideal as a value, not a membership predicate over one fixed ring: span, sum, product, power, comap, prime and maximal ideals. A theory is stated for one ambient ring and reached at each instance through a model, as std does everywhere; a limit of that route is addressed when an entry hits it.

## Then: std: direct sums, tensor products and the length of modules

Wave 1. Depends on: submodules as objects, finite sums and products over a finite set. Unlocks: about 25 rows (`module/direct-sum`, `module/tensor-product`, `ring/tensor-product`, `module/length`).

Files: `std/ring/module/{direct-sum,tensor,length}.b4m`; algebras and the tensor product of rings in `std/ring/tensor.b4m`.

Direct sums of finite families, the tensor product by its universal property, algebras, and composition length.

## Then: std: multivariate polynomials, substitution and evaluation

Wave 1. Depends on: finite sums and products over a finite set (monomials are finitely supported). Unlocks: about 45 rows (`polynomial/multivariate`, `mvpolynomial/core`, `polynomial/algebra-eval`, `mvpolynomial/homogeneous`).

Files: `std/ring/polynomial/multivariate.b4m` with `std/ring/polynomial/multivariate/{homogeneous,substitution,evaluation}.b4m`.

Multivariate polynomials, homogeneous pieces, substitution, and evaluation at an element of an algebra.

## Then: std: splitting fields, cyclotomic polynomials and roots as a multiset

Wave 1. Depends on: roots of unity. Unlocks: about 25 rows (`polynomial/splitting`, `polynomial/cyclotomic`, `polynomial/multiset-roots`).

Files: `std/field/polynomial/{splitting,cyclotomic,roots}.b4m`.

Splitting fields, the cyclotomic polynomials, and the roots of a polynomial as a multiset with multiplicity.

## Then: std: the roots-of-unity remnants

Wave 1. Depends on: roots of unity. Unlocks: the cyclotomic and splitting-field entries' use of the roots of Xⁿ−1, and the ℤ_n side of the Dirichlet-character rows.

Built: `std/ring/homomorphism/power.b4m` (a ring map carries natural powers to powers) and `power-primitive-root.b4m` (an injective ring map carries a primitive root of order n to one of order n), `std/field/polynomial/root-count.b4m` (a nonzero polynomial of degree at most j with zeros at j distinct powers of one element has no other zero), `std/field/root-of-unity/{power-minus-one,roots}.b4m` (the zeros of Xⁿ−1 are exactly the powers of a primitive n-th root) and `cyclic.b4m` (ℤ_N ≅ the group of powers of a primitive root, stated as the four facts, at the fixed modulus of `std/integer/mod-n.b4m`).

Remaining:

- the integer-exponent form of the primitive-root preservation for the `FStar`/`Int` predicate of `std/field/root-of-unity.b4m` (the built form has natural exponents, which covers fields; integer powers need inverses);
- the isomorphism at a particular modulus n, by a model of the fixed-modulus template, where a consumer needs one;
- a bound on the number of zeros of a nonzero polynomial as a set of labelled elements without the power hypothesis (`std/field/polynomial/zero-count.b4m` bounds a labelled family through a non-injective `embedField`).

## Then: std: the topology remnants

Wave 1. Depends on: general topology and filters. Unlocks: the restricted-product topology rows (adelic groups) and the uniform and quotient rows that need the root `isOpen`.

Built: `std/topology/restricted-product.b4m` (the two-factor restricted product: its integral part, a rectangle of two open sets, and the basic rectangles inside it), `std/topology/uniform/topology.b4m` (the uniform topology as a model of the root over a fresh point sort, and a uniformly continuous self-map is continuous) and `std/topology/quotient/space.b4m` (the universal property of a quotient into a third space, which carries no topology laws of its own).

Remaining:

- the restricted product of a FAMILY of spaces over different point sorts: std has no vocabulary for such a family, so only the two-factor case is stated;
- a model of `std/topology/map.b4m`, so that the uniform topology's continuity is `map.isContinuousMap` itself and not the same clause restated at one sort. It needs the filter theory (`Filter` and `PointFilter`) at two sorts, which is the filter file's five-axiom group at a new sort plus existence lemmas;
- the third space of a quotient as a model of the root `std/topology.b4m`, if a consumer needs laws on it;
- std's compactness for metric spaces is still the separate metric one.

## Then: std: residue classes that carry their modulus

Wave 1. Depends on: the matrix convention (it fixes the convention), `std/integer/mod-n` (exists). Unlocks: the
residue, Dirichlet-character and unit-group rows that quantify over the modulus (`ZMod`, `MulChar`, the
Chinese remainder product), and Dirichlet characters at every modulus at once.

Files: `std/integer/residue.b4m` with `std/integer/residue/{units,chinese-remainder}.b4m`.

One sort of residues whose elements carry their modulus: `modulus(x)` is an oper, and `add(x, y)` and `mul(x, y)`
require `modulus(x) = modulus(y)`. `std/integer/mod-n.b4m` and everything built on it stay as they are, the
theory of ℤ_n at one fixed n. The fixed-n template is reached from the bag as the refined sort
`Residue where modulus = n`, by a model per instance, so each theory serves its own use: one modulus
at a time, or "for all n". The convention is the matrix convention's: a parameterized structure is a bag sort
whose elements carry the parameter, with guarded operations where parameters must agree.

## Then: std: unconditional sums and the extended nonnegative reals

Wave 1. Depends on: general topology and filters, finite sums and products over a finite set. Unlocks: about 30 rows (`series/unconditional-sum`, `real/extended-nonnegative`, `measure/ennreal`, `finsum/finprod`).

Files: `std/series/unconditional.b4m`, `std/real/extended-nonnegative.b4m`.

Sums over an arbitrary index with a convergence predicate (never a totalized `tsum`), reindexing invariance, dominated convergence for series, and ℝ≥0∞ with its order and arithmetic.

## Then: std: normed and Banach spaces

Wave 1. Depends on: general topology and filters (`std/field/vector` exists). Unlocks: about 20 rows (`normed/*`, `topology/complete-module`, Banach spaces).

Files: `std/normed.b4m` with `std/normed/{banach,bounded-linear}.b4m`.

Normed vector spaces over ℝ and ℂ, completeness, and bounded linear maps. The Bochner integral and the Fréchet derivative both need it.

## Then: std: vectors that carry their length

Wave 1. Depends on: the matrix convention, finite sums and products over a finite set (`std/ring/module` and `std/field/vector` exist). Unlocks: about 30 rows (`vector/*`, `module/linear-basics`, the dual-functional and subspace-dimension rows) and the vector half of every matrix statement.

Files: `std/tuple.b4m` (the container, over any sort) and `std/vec.b4m` (the abstract vector space over a cartesian product: the layer over `Tuple` where `Scalar` is an abstract ring, and the model of the fully abstract `Vector` at `Vec where len = n`) with `std/vec/dot.b4m` (the dot product and the sum of entries; it imports the commutative layer `std/ring/commutative.b4m` and the finite-sum theory).

`len(v)` is an oper, `entry(v, i) requires i < len(v)`, and `add`, `scale` and the dot product are guarded on equal lengths. Extensionality, and an existence axiom building a vector from a sequence of scalars and a count.

## Then: std: matrices, determinants, traces and characteristic polynomials

Wave 1. Depends on: the matrix convention, finite sums and products over a finite set (`std/permutation/parity`, `std/field/vector` and `std/ring/polynomial` exist). Unlocks: about 150 rows (`matrix/*`).

Files: `std/mat.b4m` with `std/mat/{determinant,trace,adjugate,block,charpoly,conjugate}.b4m`.

Built after the matrix convention above: matrices over a ring, the determinant by the Leibniz formula, trace, adjugate, block matrices, characteristic polynomial, conjugate transpose.

## Then: std: infinite Galois theory and profinite groups

Wave 1. Depends on: general topology and filters, roots of unity (`std/field/vector/extension` exists). Unlocks: about 15 rows (`galois/infinite-galois`, `profinite/*`, `galois/cyclotomic-character`).

Files: `std/field/galois/infinite.b4m`, `std/topology/profinite.b4m`, `std/field/cyclotomic-character.b4m`.

The Krull topology, profinite groups, the cyclotomic character, and the decomposition and inertia groups.

## Then: std: matrices acting on vectors

Wave 2. Depends on: vectors that carry their length, matrices, determinants, traces and characteristic polynomials. Unlocks: about 20 rows (`matrix/linear-algebra-over-rings`, `matrix/eigen`, the matrix action on a vector).

Files: `std/mat/column.b4m`.

`asColumn(v)` is the matrix with `cols = 1` whose entries are the vector's, and `apply(A, v) requires cols(A) = len(v)` is the column product. The matrix of a linear map between `Vec where len = n` instances, eigenvectors, and the matrix as a linear map of a free module.

## Then: std: a choice file, and the gauge, Haar and Riesz route beside Lebesgue

Direction (user, 2026-12-25): the Lebesgue entry below stays in the plan and is built. Alongside it,
go as far as possible with a choice-free route: a gauge (Henstock–Kurzweil) integral, Haar integrals
on second-countable groups, and a Riesz-style integral from a positive functional on compactly
supported continuous functions. If that route proves intractable the choiceful version carries the
load.

- `std/choice.b4m`: three axioms, the axiom of choice, the well-ordering theorem (every set
  carries a well-order; named apart from the well-ordering of ℕ already in std) and Zorn's lemma.
  They are equivalent, and all three are stated as axioms so a proof can cite whichever shape
  is easiest; proving the equivalences would leave one axiom and is optional. Only files that import `choice` carry it, and `--axioms` discloses the use. The
  Lebesgue theory imports it where it needs countable or dependent choice.
- The cycle of equivalences, as exercises in `std/choice/examples.b4m`: well-ordering gives choice (choose the least member), choice gives Zorn (a Bourbaki–Witt fixed-point argument built from `setFromPredicate`), and Zorn gives well-ordering (Zorn on the well-ordered subsets under end-extension). Each exercise is checked with `--axioms` to rest on its premise axiom alone. Once proved, two of the three can become theorems, leaving one axiom; settle which with the user first. The order is the one in this sentence. Stating the arrows needs a form of choice that is not the `choice` operator, since an exercise that assumes the operator already has choice: a theorem that says a family of nonempty sets has a choice function, as a set of pairs, is the target of well-ordering gives choice and the source of choice gives Zorn.
- The gauge integral is a second carrier of the abstract integral theory
  (`ABSTRACT-INTEGRAL-PLAN.md`), with its Fubini, dominated convergence and change of variables.
- The Haar and Riesz integrals, and a content on compact open sets for the p-adic and adelic
  statements.
- An `integrable` guard on every integral whose Lean form relies on Mathlib's total value 0.

The survey in `ABSTRACT-INTEGRAL-PLAN.md` gives the statement counts per class.

## Then: std: measure and the Lebesgue integral

Wave 2. Depends on: `std/choice.b4m` where choice is needed, unconditional sums and the extended nonnegative reals, general topology and filters. Unlocks: about 90 rows (`measure/measure-basics`, `measure/lebesgue-integral`, `measure/lower-lebesgue-integral`, `measure/integrability`).

Files: `std/measure.b4m` with `std/measure/{basic,measurable,lebesgue,integrable,convergence}.b4m`.

σ-algebras, measures, measurable maps, the lower Lebesgue integral of a nonnegative function, integrability, and the monotone and dominated convergence theorems.

## Then: std: valuations

Wave 2. Depends on: ideals as objects (`std/monoid/ordering` exists). Unlocks: about 70 rows (`valuation/basic`, `valuation/valuation-ring`, `valuation/value-group*`, `valuation/local-gl`, `valuation/ultrametric`).

Files: `std/valuation.b4m` with `std/valuation/{ring,value-group,ultrametric,equivalence,discrete}.b4m`.

Valuations with values in an ordered group, valuation rings, the value group, ultrametric norms, equivalence of valuations, and discrete valuation rings.

## Then: std: localization of a commutative ring

Wave 2. Depends on: ideals as objects. Unlocks: about 15 rows (`localization/universal-property`, `ring/localization`, `ring/local-ring`).

Files: `std/ring/localization.b4m`.

The localization at a multiplicative set by its universal property, local rings, and the residue field.

## Then: std: inner product spaces and the Fréchet derivative

Wave 2. Depends on: normed and Banach spaces, submodules as objects. Unlocks: about 30 rows (`inner-product/space`, `normed/frechet-derivative`, operator norms, Hilbert bases).

Files: `std/inner-product.b4m` with `std/inner-product/{orthogonal,hilbert}.b4m`, and `std/normed/{frechet,operator-norm}.b4m`.

Inner product spaces, orthogonal projection and Gram–Schmidt, Hilbert bases, Fréchet derivatives and the operator norm.

## Then: std: matrix norms and the positive-semidefinite order

Wave 2. Depends on: matrices and normed and Banach spaces. Unlocks: about 30 rows (`matrix/norm-positive`, `matrix/operator-norm`, `matrix/positive-definite`).

Files: `std/mat/{norm,positive}.b4m`.

The operator and Frobenius norms of a matrix and the Loewner order on Hermitian matrices over ℝ and ℂ.

## Then: std: the Bochner integral, product measures and Lp spaces

Wave 3. Depends on: measure and the Lebesgue integral, normed and Banach spaces. Unlocks: about 85 rows (`measure/bochner-integral`, `measure/product-measure*`, `measure/lp-spaces`, `measure/gaussian-integral`).

Files: `std/measure/{bochner,product,fubini,lp,gaussian}.b4m`.

The integral of a function into a Banach space, Fubini and Tonelli, Lp spaces, and the Gaussian integral.

## Then: std: Haar measure

Wave 3. Depends on: measure and the Lebesgue integral, general topology and filters (topological groups). Unlocks: about 35 rows (`measure/haar-measure`).

Files: `std/measure/haar.b4m`.

Existence and uniqueness of Haar measure on a locally compact group, invariance, and the quotient and covolume statements.

## Then: std: p-adic numbers, Witt vectors and period rings

Wave 3. Depends on: valuations, general topology and filters, commutative-ring laws (characteristic), infinite Galois theory. Unlocks: about 90 rows (`padic/*`, `padic-hodge/*`, `ring/p-adic-valuation-power-series`, `padic/witt-fontaine`).

Files: `std/padic.b4m` with `std/padic/{integers,completion,witt}.b4m` and `std/padic/period-ring/{fontaine,frobenius,hodge-tate}.b4m`.

ℚ_p and ℤ_p, adic completion, Witt vectors, the Fontaine period rings, linear Frobenius and Hodge–Tate jumps.

## Then: std: number fields, places and Dedekind domains

Wave 3. Depends on: ideals as objects, valuations, localization, field extensions (`std/field/vector/extension`), matrices (trace and norm), commutative-ring laws. Unlocks: about 110 rows (`number-field/*`).

Files: `std/number-field.b4m` with `std/number-field/{ring-of-integers,dedekind,class-group,ideal-norm,norm-trace,different,place,cm-field}.b4m`; lattices in `std/number-field/zlattice.b4m` (names pending).

The ring of integers, Dedekind domains and the class group, ideal norm and absolute norm, trace and norm of an extension, different and discriminant, finite and infinite places, CM fields, and lattices in real vector spaces.

## Then: std: schemes and abelian categories

Wave 3. Depends on: ideals as objects, localization, a category design. Unlocks: about 40 rows (`scheme/*`, `category/*`, `abelian categories`, `Ext`).

Files: `std/category.b4m` with `std/category/{abelian,ext}.b4m`, then `std/scheme.b4m` with `std/scheme/{spectrum,affine,morphism}.b4m`.

Last, and gated on a design question std has not faced: universe-polymorphic categories. Prime spectrum and affine schemes need only ideals and localization and can come earlier if a consumer asks.

## Then: std: the abstract integral, modelled by every concrete integral

Wave 4. Depends on: the Bochner integral, product measures and Lp spaces. Unlocks: integration by parts, change of variables, the mean value
inequality, interval splitting and dominated bounds, each proved once.

Files: `std/integral.b4m`. The design is `ABSTRACT-INTEGRAL-PLAN.md`.

An axiomatic theory of what every integral satisfies (linearity, interval additivity, monotonicity, the
norm bound, uniqueness), which the Riemann–Darboux integral and the Bochner integral each model by
discharging those laws as obligations from their own construction. It proves nothing about integrability;
that stays per integral. The existing linearity proof in `std/real/vector/integral.b4m` is re-aimed at a
`<-` obligation, not rewritten. The plan's reason for scheduling it last (one integral gives the layer
nothing to earn) no longer holds once the Bochner integral exists.

## Then: std: the Riemann, Lebesgue and gauge integrals agree

Wave 4. Depends on: the Bochner integral, product measures and Lp spaces, and the gauge integral of the choice-free
route (`std: a choice file, and the gauge, Haar and Riesz route beside Lebesgue`). Unlocks: GRH statements about the
Lebesgue, Bochner and gauge integrals talking to the existing Riemann-based real and complex analysis.

Files: `std/measure/riemann.b4m`.

Comparison theorems, not a refactor: a Riemann-integrable function on an interval is Lebesgue-integrable
with the same value, a Lebesgue-integrable function is gauge-integrable with the same value (the gauge integral is the more general of the two on an interval, and agrees with Lebesgue on absolutely integrable functions), and a contour integral is the Bochner integral of the pullback along the path. The
Riemann theory stays as it is, and a consumer moves off it only when it needs to.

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

## Very last: `--axioms-detail`

`--axioms-detail` is `--axioms` with each axiom's formula printed under its name, so a reader judges what a proof
rests on from the statements and not only from their names. `--axioms` already says to read the statements it lists,
not their names; this prints them.

- **What it prints:** every axiom, definition clause and `hole` the proof rests on, as `--axioms` lists them
  (including those reached through a model transfer, an `instantiation` or an accelerant's certificate), each with its
  origin site, its kind and its full formula in the surface syntax `2b4m fmt` produces.
- **Where it goes:** a flag beside `--axioms` on `check`, using the same demand-graph walk.
