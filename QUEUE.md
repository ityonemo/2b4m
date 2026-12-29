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
| 1 | the ℝ/ℂ topology and the topology remnants; ideals (maximal ideals built); direct sums, tensor products and length; multivariate polynomials (target ring built); cyclotomic polynomials, splitting fields and roots of unity; residue classes that carry their modulus; unconditional sums, ℝ≥0∞ and normed spaces; vectors that carry their length; matrices and determinants; measure foundations (σ-algebras, measures, measurable functions, outer measures; design: `MEASURE.md`) |
| 1→2 | engine: a model onto a sort refined twice discharges a guard premise (PAINPOINT 106); every entry that waits on it is in wave 2 |
| 1→2 | tooling: rework `agents/suffix-check.pl` so a domain root can forward suffixed names |
| 1→2 | review PINNED #26, the smallness axioms (a quick review; #26 stays in PINNED) |
| 1→2 | std: sweep the forwarding macros into aliases (689 lines, 341 files) |
| 2 | finite Galois theory (what remains: the finite-dimensionality of a finite group's fixed-field extension, inclusion reversal over varying subgroups and intermediate fields, and the normal-subgroup half; built: degree, Dedekind, the tower law, the linear-system lemma, the reverse Artin bound, [L:L^H] = |H|, a Galois extension has degree its group's order, Aut(L/L^H) = H); infinite Galois theory and profinite groups; the quotient sort K[x]/(g) and splitting-field existence; the Lebesgue integral and its convergence theorems and the gauge integral (in parallel); multivariate substitution and the homogeneous pieces (after the shared-structure survey); matrices acting on vectors; valuations; localization; inner products and the Fréchet derivative; matrix norms |
| 3 | the Bochner integral; Haar measure; the choice-free Haar and Riesz integrals; p-adics; number fields; schemes and abelian categories |
| 4 | the abstract integral; the Riemann, Lebesgue and gauge integral bridge |

Wave 0 is built (finite sums and products over a finite set, general topology and filters, subgroup index, roots of unity, commutative-ring laws, the real-analysis gaps, submodules as objects), so a dependency that names one of those is met.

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

Built (the Chinese remainder items): the natural-number form (`std/integer/chinese-remainder/natural.b4m`), finitely many pairwise coprime integer moduli (`chinese-remainder/{coprime,finite}.b4m`), the direct product of two rings with its projections and `R/(I∩J) ≅ R/I × R/J` for comaximal ideals (`std/ring/product{,/comaximal,/isomorphism}.b4m`).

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

Built: the separation axioms T0 to T5 (`std/topology/tychonoff/t{0..5}.b4m`, T2 being `isHausdorff` itself), ultrafilters with one theory axiom `ultrafilterLemma` (every proper filter lies in an ultrafilter; the Boolean prime ideal theorem, weaker than choice; a coding axiom as for ideals would be inconsistent for filters) and a set is compact exactly when every ultrafilter holding it has a limit in it (`std/choice/ultrafilter{,/compact}.b4m`, `std/topology/{ultrafilter,compact/ultrafilter}.b4m`). Left: compactness at an index, the bridge between the family topology and `std/topology.b4m`, and the product theorem.

## Then: an audit of every recursion system, then recursion as definition blocks

The audit: every way std and the engine express recursion, listed and compared. A recursive `oper` or `pred` as a definition block with `termination:`, a `…Zero` and `…Succ` pair of axioms, the long form `definition`, a recursive definition reached through a `model`, the `induction` and `strong_induction` tactics, schemas over a predicate (`prop(Nat)`), and the sequence-building postulates (`productUpTo`, `sumUpTo`, `at`). For each: how many uses std has, what `--axioms` reports, what the kernel and the consistency check owe, where the recursion argument sits, and whether a second route proves the same thing. Its output is one recommended form per case and the list of std files still on a weaker one.

The conversion it orders: about 160 axioms in 40 files state a recursion as a `…Zero` and `…Succ` pair (`productUpTo`, the integer and power laws, `binomialSum`, `nested-sum`, `cauchy-product`). Convert each pair to a definition block with `termination:` where the block form fits, and to the long form `definition f(x): clause` at the least, so `--axioms` reports a definition and not an assumption. A citation `[by cite fZero]` becomes `[by definition(0) f]` and `[by definition(1) f]`; a model line `src.fZero <- fZero` pairs the two blocks arm for arm. Take one file at a time, base theories first (`std/peano`, `std/integer`, `std/real`, `std/power`, `std/group/product`), the way the naming sweep does.

## Then: std: the ℝ/ℂ topology, and the topology remnants

Wave 1, partly built. Depends on: general topology and filters. Unlocks: one topology for the whole tree in place of the metric-only open and closed sets, the restricted-product topology rows (adelic groups), and the uniform and quotient rows that need the root `isOpen`.

Built: ℂ Heine–Borel (a closed set of bounded modulus is compact, `std/complex/{box,box/slice,heine-borel}.b4m`, by nested intervals with no product topology) and the ℂ quotient of continuous maps, pointwise where the divisor is nonzero and everywhere (`std/complex/continuity/topology/quotient.b4m`). Earlier: ℝ and ℂ model the topology, and compactness, the compact image, the extreme value and boundedness theorems, the intermediate value theorem and connectedness go through it; sum, product, scaling, composite and (for ℝ, with a denominator vanishing nowhere) quotient of continuous maps in topological form; ℂ compactness (closed subset, union of two compact sets) and the bridge from ℂ's limit-based continuity to the topology. The two-factor restricted product (`std/topology/restricted-product.b4m`), the uniform topology as a model of the root over a fresh point sort (`std/topology/uniform/topology.b4m`) and the universal property of a quotient into a third space (`std/topology/quotient/space.b4m`).

Remaining:

- the consumers (Heine–Borel, the extreme and intermediate value theorems, contour integration, holomorphic functions) citing the topology's facts, with the theorems the refactor makes redundant deleted (`std/real/metric/{open,compact}.b4m`, `std/complex/contour.b4m`);
- the root `std/real.b4m` forwarding `aFunctionWithPrescribedValuesExists` (`absOfAProduct` and `absOfOneIsOne` are forwarded), which would be an import cycle because `std/real/function.b4m` imports the root; moving the function theory into the root is a design decision, and `std/real/continuity/{negation,intermediate-value}.b4m` also import `std/real/function.b4m` directly;
- the restricted product of a FAMILY of spaces (built over the sort of families `FnSet`, see the decision entry): compactness of a profinite group by a product over a family and the closed subgroup of a profinite group being profinite, which need a Tychonoff-style theorem and a topological-group layer over `FnSet`; the maps `interior`, `closure`, `WHOLE_SPACE` and `isClosed` are not mapped by the model;
- a model of `std/topology/map.b4m`, so that the uniform topology's continuity is `map.isContinuousMap` itself (it needs the filter theory at two sorts);
- the third space of a quotient as a model of the root, if a consumer needs laws on it; std's compactness for metric spaces is still the separate metric one.

## Then: std: ideals as objects

Wave 1, partly built. Depends on: submodules as objects. Unlocks: about 55 rows (`ring/ideal/objects`, `ring/ideal/lattice`, `ring/ideal/maximal-prime`).

Files: `std/ring/ideal.b4m` with `std/ring/ideal/{span,sum,product,power,comap,prime,maximal,quotient}.b4m`, all built, with the quotient by an ideal a field exactly when the ideal is maximal (`quotient/field.b4m`).

Built: a proper ideal lies in a maximal ideal, a nonzero ring has a maximal ideal and a non-unit lies in one (`std/choice/ideal.b4m`, `std/choice/ideal-zorn.b4m`). The Zorn argument is a theorem schema over a coding of ideals by elements; the one axiom, `codeIsInjective` (the sort `Ideal` is no bigger than the universe, a smallness axiom and not choice), sits in its own file so only a consumer of the maximal-ideal theorems carries it, and a model of a file that cites those theorems must discharge it (for ideals of a concrete ring, by a proved embedding; PAINPOINT 103 describes the error a missing discharge gives). The same kind of injection, one small file per sort, is available to the set-size forms of zero sets if a consumer needs it.

Built since: the quotient by a maximal ideal is a field (`std/ring/ideal/quotient/{field,maximal}.b4m`, `std/choice/ideal/maximal-quotient.b4m`), and the cardinality of an ideal (`embedRingInjective` in `std/ring/ideal/embed.b4m`, the size of an ideal and of the ring as image sets in `cardinality.b4m`, the size of a class, and the product law `hasSize(R, k * m)` from `hasIndex(k)` and `hasSize(I, m)`), through the general size theorem of `std/peano/sized.b4m` (an injective map onto a subobject keeps the size of its image). Nothing remains.

Built since: the index of the quotient by an ideal (`std/ring/ideal/index.b4m`, one smallness axiom `embedClassInjective`, see PINNED 26). Still open: cardinality of an ideal.

## Then: std: direct sums, tensor products and the length of modules

Wave 1, partly built. Depends on: submodules as objects, finite sums and products over a finite set. Unlocks: about 25 rows (`module/direct-sum`, `module/tensor-product`, `ring/tensor-product`, `module/length`).

Files built: `std/ring/module/{direct-sum,tensor,length}.b4m`, `std/ring/tensor.b4m`. Built: the submodule correspondence (`std/ring/module/quotient/correspondence.b4m`, with the nine submodule-lattice axioms repeated for the quotient's submodules; `correspondence/lattice.b4m` carries meets and joins), the first isomorphism theorem for a linear map (`std/ring/module/linear/first-isomorphism.b4m`, the eight laws of the second module and the two linearity axioms of the map posited), the length of a quotient and `hasLength` as a relation with its uniqueness and additivity over a submodule and its quotient (`correspondence/length.b4m`, `length/has-length.b4m`). Built since: associativity of the three-module construction as an isomorphism (`std/ring/module/tensor/associative.b4m`) and the scaling of pure tensors (`tensor.b4m`, `associative.b4m`). Remaining: the length of an image (the first isomorphism theorem is built; the chains and `hasLength` over a second submodule lattice for the target module are not, by the nine-axiom pattern).

Built since: the length of the image of a linear map: the kernel and image lengths add to the length of the module (`std/ring/module/linear/{image-lattice,image-length}.b4m`, with seven axioms for the target module's submodule sort; no model onto the submodule lattice, nothing needs it).

## Then: std: multivariate polynomials, substitution and evaluation

Wave 1 for what is built (evaluation and the target-ring development); wave 2 for substitution and the homogeneous and general-variable pieces (user, 2026-12-29): no wave 2 entry depends on them, the polynomial-matrix foundation showed no generic recipe exists (an instance is a copy), and the shared-structure survey that follows wave 1 should settle the shape before a second copy is written. Partly built. Depends on: finite sums and products over a finite set. Unlocks: about 45 rows (`polynomial/multivariate`, `mvpolynomial/core`, `polynomial/algebra-eval`, `mvpolynomial/homogeneous`).

Built: the monomial and polynomial products and their laws, the quotient, decomposition, the finite set of a box of exponents (so a support and a divisor set are finite by proof), induction over the monomial polynomials, and evaluation at a point with its values on a sum, a monomial polynomial and a product, on zero, one, a variable, a negation, a difference, a scalar multiple and a power, and evaluation at a fixed point as a model of the ring homomorphism theory (`evaluation-homomorphism.b4m`, `evaluation-power.b4m`). The polynomial algebra over a target ring B (user direction 2026-12-27): the development is stated once over the coefficient ring and reached at B by a model, not re-proved. `target.b4m` declares B (its laws modelled onto `commutative.b4m`), the polynomial sort `BPoly` and the model of `multivariate.b4m`; `target-evaluation.b4m` transfers evaluation at a point of B, the power and the product; `target-map.b4m` gives the ring map `iota`, the coefficientwise image `mapPoly` (existence proved from the monomial-sum induction, no axiom) and `aeval(p, point) = evaluateBPoly(mapPoly(p), point)` with its sum and product laws. Every axiom repeats a statement an existing file already posits (the review required the recursion and one-sided laws to be definitions and theorems). The model recipe: map the root names, map a defined symbol with `<-` onto a definition block, two models where a transfer needs a prelude, `N@axiom <- fact` for a theorem the ring layer proves through its own models.

Remaining:

- substitution, the instance where B is the polynomial ring itself (the point's entries are polynomials; `iota` is the constant-polynomial map). The target-ring files declare their own `BPoly`, family sort and existence axioms, so they are not parametric in B: a second instance needs a polynomial-over-`Poly` sort and the same axioms again. Decide whether to state the theory once over an arbitrary commutative ring so one declaration serves every target, or accept a second copy (about 700 lines per ring, five models each repeating a 33-line block because a model cannot extend another); this is the first item of the survey for shared structure below;
- homogeneous pieces and the multivariate statements over a general variable type (renaming, homogeneous components, partial derivatives): std's multivariate files use natural-number variables.

## Then: std: cyclotomic polynomials, splitting fields, roots of unity and roots as a multiset

Wave 1, partly built. Depends on: roots of unity. Unlocks: about 25 rows (`polynomial/splitting`, `polynomial/cyclotomic`, `polynomial/multiset-roots`), the cyclotomic and splitting-field use of the roots of Xⁿ−1, and the ℤ_n side of the Dirichlet-character rows.

Built: the totient, the divisor sum of totients, the cyclotomic product and its degree, `X^n - 1` as the product of the cyclotomic polynomials of the divisors, the zeros of the cyclotomic product as the distinct powers at the coprime exponents (their count is a bijection and `totient(n) = coprimeCount(n, n)`), `Φ_p(1) = p` (`cyclotomic/prime.b4m`), the monic split form, the constant-multiple multiplicity theorem and the mapped-roots theorem (`std/field/polynomial/map*`). `std/ring/homomorphism/power.b4m` and `power-primitive-root.b4m` (a ring map carries natural powers to powers, and an injective ring map carries a primitive root of order n to one of order n), `std/field/polynomial/root-count.b4m`, `std/field/root-of-unity/{power-minus-one,roots}.b4m` (the zeros of Xⁿ−1 are exactly the powers of a primitive n-th root) and `cyclic.b4m` (ℤ_N ≅ the group of powers of a primitive root, at the fixed modulus of `std/integer/mod-n.b4m`).

Built since: the bridge between integer and natural exponents for primitive roots (`std/field/root-of-unity/{natural,coprime}.b4m`) and the zeros of the cyclotomic product being exactly the primitive roots of that order (`std/field/polynomial/cyclotomic/primitive.b4m`; the GRH cites `cyclotomic.b4m` for it), and the exponent-level cyclotomic character (`std/field/cyclotomic-character.b4m`; the map into the units modulo n needs uniqueness of the exponent modulo n and the existence of the exponent).

Remaining:

- the prime-power factorization of the cyclotomic polynomial: the composition with a power of X is built (`std/field/polynomial/power-composition.b4m` with its degree law, multiplicativity and the linear factor X^m minus a root, in `power-composition/`), the regrouping by residue class modulo p and the prime-power identity are built (`cyclotomic/{order-split,prime-power}.b4m`, `std/peano/divides/gcd-block.b4m`), stated under the hypothesis `hasTheCoprimes(p, mulNat(p, cofactor))`; what remains is the bridge from an integer prime and `p^k` to that hypothesis (std/peano has no primes; `std/primes.b4m` is over Int), which gives the literal `p^k` form; the set-size form `hasSize(zeroSet, totient)` and a bound on the zeros of a nonzero polynomial as a labelled set without the power hypothesis (`zero-count.b4m` bounds a labelled family through a non-injective `embedField`; both need the universe-injection decision above);
- the bridge from `std/field/root-of-unity.b4m` (`FStar`, Int exponents, `isPrimitiveRoot`) to `field_poly` (Nat exponents), which needs a sort-shape decision; the integer-exponent form of the primitive-root preservation;
- the isomorphism at a particular modulus n, by a model of the fixed-modulus template, where a consumer needs one;
- a cyclotomic root being primitive over a domain with a characteristic hypothesis, the monic split evaluation form, and the splitting-field and correspondence files (see finite Galois theory below).

Decided (user, 2026-12-29): substitution (the target ring B is the polynomial ring itself) waits for the polynomial-matrix foundation (matrices entry), to see whether a generic recipe exists before a second copy of about 700 lines is written.

## Then: std: residue classes that carry their modulus

Wave 1, partly built. Depends on: the matrix convention, `std/integer/mod-n`. Unlocks: the residue, Dirichlet-character and unit-group rows that quantify over the modulus (`ZMod`, `MulChar`, the Chinese remainder product), and Dirichlet characters at every modulus at once.

Files built: `std/integer/residue.b4m` with `residue/{units,chinese-remainder,modulus-two}.b4m`. One sort of residues whose elements carry their modulus: `modulus(x)` is an oper, and `add(x, y)` and `mul(x, y)` require `modulus(x) = modulus(y)`; the fixed-n template is reached from the bag as the refined sort `Residue where modulus = n`, by a model per instance. The convention is the matrix convention's: a parameterized structure is a bag sort whose elements carry the parameter, with guarded operations where parameters must agree.

Remaining: the units group model (a doubly refined sort fails with an unproved obligation).

Deferred to wave 2 (user, 2026-12-29), behind the engine entry between waves 1 and 2 (PAINPOINT 106): the units group model (a doubly refined sort fails with an unproved obligation).

## Then: std: unconditional sums, the extended nonnegative reals, and normed and Banach spaces

Wave 1, partly built. Depends on: general topology and filters, finite sums and products over a finite set. Unlocks: about 50 rows (`series/unconditional-sum`, `real/extended-nonnegative`, `measure/ennreal`, `finsum/finprod`, `normed/*`, `topology/complete-module`); the Bochner integral and the Fréchet derivative both need the normed layer.

Built: `std/series/unconditional.b4m` (sums over an arbitrary index with a convergence predicate, never a totalized `tsum`); ℝ≥0∞ with its order and arithmetic, division of a finite value by a finite nonzero one and the real power of a finite nonzero value, both guarded (`std/real/extended-nonnegative/{division,power}.b4m`); `std/normed.b4m` with `normed/{banach,bounded-linear}.b4m`, and ℝ and ℂ as Banach spaces over themselves by models of the normed and complete layers.

Built: closure of the order under limits for ℝ≥0∞ (`std/real/extended-nonnegative/sequence.b4m`, a new `ExtendedSequence` sort).

Remaining: division by zero or infinity and `0^b`, `∞^b` stay unstated because the literature writes no single total value.

Built since: the limit of a pointwise multiple by a finite constant and the sum of a termwise-scaled series (`std/real/extended-nonnegative/{limit,series}/multiple.b4m`, landing with the product theorems moved into the root), the supremum of a pointwise sum of monotone sequences (`supremum/sum.b4m`), countable choice for a `SetSeq`, the finite intersection of the first n sets and limit superior and inferior of a sequence of sets. Left: the generic series arithmetic model at ℝ≥0∞ (its multiple-limit axiom must be guarded by a finite constant first, since it is false at ∞ under `0 · ∞ = 0`) and the set form of the supremum of a sum.

## Then: std: vectors that carry their length

Wave 1, partly built. Depends on: the matrix convention, finite sums and products over a finite set. Unlocks: about 30 rows (`vector/*`, `module/linear-basics`, the dual-functional and subspace-dimension rows) and the vector half of every matrix statement.

Files built: `std/tuple.b4m` (the container, over any sort), `std/vec.b4m` (the abstract vector space over a cartesian product) with `std/vec/dot.b4m` (the dot product and the sum of entries) and `vec/dot/linearity.b4m` (scalar multiples, sums and zero). `len(v)` is an oper, `entry(v, i) requires i < len(v)`, and `add`, `scale` and the dot product are guarded on equal lengths.

Settled (user, 2026-12-28): a fixed length is a REFINED SORT of the bag, `VecN = Vec where len = N`, with `N` a `const` in a template file (`std/vec/scaling/laws/vec-n.b4m`, theory name `vec_n`); the module and field-level `Vector` models are written once over that `const N`. A concrete length is a model of the template that maps `N` to a numeral, and two lengths in one subtheory are two models of the same template, `VecM` modelling `vec_n.VecN` at `M` and `VecN` modelling `vec_n.VecN` at `N` (a model is module-level, so one block per length; the sort names follow the style guide pairs table). `len` is an oper and `isOfLength(v, N)` the test that refines; a guarded model nominates the closure dischargers (`add`, `scale`, `zero` and `neg` keep the length). The length-two instance in `std/vec/scaling/laws/length-two.b4m` becomes the first instance of the template. Built: the template with its closure theorems, module laws and module model (`Vector` is an alias of `Module`, so the field-level facts transfer through `VecNIsAModule`), and the instances at length two and length three (`length-two.b4m`, `length-three.b4m`). Remaining: a refinement inside a refinement (`Vec where len = cols` inside another refined sort), which fails to discharge a guard premise (PAINPOINT 106).

## Then: std: matrices, determinants, traces and characteristic polynomials

Determinant over the SET of all permutations (user 2026-12-29: reuse the Tychonoff coding): a permutation is a function `Fn`, and `setSum` sums over sets of `Element`, so the listing-free statement needs the injection `embedFn` (of the product-topology work; a smallness axiom, PINNED #26) applied to permutations, not a second coding. Build it after `embedFn` lands; the listing forms (`leibnizSum`, the column reading) stay as the usable statements meanwhile.

Wave 1, partly built. Depends on: the matrix convention, finite sums and products over a finite set. Unlocks: about 150 rows (`matrix/*`).

Built: the matrix product, trace, block matrices, the algebra laws and the commutative transpose (`std/mat.b4m`, `std/mat/{grid,block,algebra,commutative,trace}.b4m`); the permutation sign (`std/permutation/sign.b4m`); the Leibniz sum along a listing (`std/mat/determinant.b4m`), its independence of the listing and `determinant(matrix)` (`std/mat/determinant/{independence,value}.b4m`).

Built since: `det(identity) = 1` and the determinant of a diagonal matrix (`std/mat/determinant/diagonal.b4m`), the inverses of a listing as a listing and `det(transpose) = det` with the bridge `determinant(matrix) = leibnizSum(listing, transpose(matrix))` (`inverse-listing.b4m`, `transpose.b4m`), the composites of a listing with a fixed permutation as a listing, `aSumCancelsWhenHalfItsSetPairsWithTheRest` and a row swap negates the determinant (`cancelling.b4m`, `composite-listing.b4m`, `swap.b4m`; `hasTheRowsSwapped` is declared in `swap.b4m`, since `std/mat.b4m` has no row-operation constructors), the determinant additive and homogeneous in one row (`linear.b4m`, `scaled-row.b4m`; `hasTheRowSum`, `hasTheRowScaled`) and a matrix with two equal rows has determinant zero in any characteristic (`equal-rows.b4m`).

Built since: the determinant of a product is the product of the determinants for square matrices of one order (`std/mat/determinant/{zero-row,expansion,product,product-base,product-rule,swap-existence}.b4m`: a matrix with a zero row has determinant zero, a row that is a finite combination of rows of a source expands the determinant, the product rule grows by one unit row and holds when every row of the first factor is a unit row, then by induction up to the order).

Built since: the cofactor as a relation, the Laplace expansion along a row, the vanishing for a different row and the adjugate with `A adj(A) = det(A) I` (`std/mat/determinant/{cofactor,laplace,adjugate}.b4m`). The inverse of a square matrix as a relation, unique, with the determinant-is-a-unit criterion (`std/mat/scaling.b4m`, `std/mat/determinant/inverse.b4m`). Not built: `adj(A) A = det(A) I` (needs the cofactor of the transpose, about 1500 lines), the field case `det != 0`, the block-triangular determinant, and the characteristic polynomial (needs the matrix stack at polynomial scalars).

Remaining, in order: `adj(A) A = det(A) I` (it needs the cofactor of the transpose), a matrix inverse notion (std has none), the block-triangular case, the characteristic polynomial and the conjugate. The GRH determinant reads row σ(i), column i while the Leibniz sum reads row i, column σ(i), so the bridge by the inverse permutation and a determinant statement not tied to a listing are wanted. Reconcile the GAPS path `std/matrix.b4m` with the `std/mat*` files. Engine trap: a guarded oper applied inside a definition-clause body is not checked, so a clause using `setSum` carries `isFinite` as its leading conjunct. A `[using specialize ...]` or `[using tautology ...]` step whose conclusion contains a guarded `setSum`, `setProduct`, `leibnizSum` or `determinant` fails strictly with an unproved obligation (PAINPOINT 97): the working route is `cite`, `apply_at`, `and_lhs`/`and_rhs`, `modus_ponens`, and the review flags three consecutive `modus_ponens` steps, so state a lemma with one conjunction as its hypothesis and build the conjunction with `both`.

Built since: the inverse over a field (`determinant/field-inverse.b4m`), `adj(A) A = det(A) I` (`adjugate-left.b4m`, through the cofactor of the transpose and a unit column replaced by a unit row) and block multiplication (`std/mat/block/{product,multiplication}.b4m`). The block-triangular determinant, the determinant read down the columns and the determinant of a similar matrix are built too. The characteristic polynomial is built at polynomial scalars: the matrix stack is reached by models, and polynomial matrices are a model of every layer (`std/mat/polynomial/*.b4m`: product, grid, trace, scaling, commutativity, algebra, block, determinant, independence, value, transpose, diagonal, cancelling, linear, swap, equal rows, scaled row, zero row, expansion, the product rule, cofactor, Laplace, adjugate, inverse, and `characteristic-polynomial.b4m`, the determinant of the characteristic matrix). Remaining: the determinant over the set of all permutations (through `embedFn`, the injection of `Fn` into `Element` of PINNED #26), the degree and monic leading term of the characteristic polynomial, its value on a diagonal matrix, its invariance under similarity (a polynomial restatement of `similar.b4m`), and Cayley-Hamilton (evaluating a polynomial at a matrix, and the adjugate of `xI - A` as a polynomial with matrix coefficients).

## Then: std: the gaps the second GRH reconciliation found

The second GRH reconciliation (end of wave 1) turned 17 holes into theorems citing std; the std gaps it found, each a candidate for a later entry: a determinant statement not tied to a listing (the transpose law and the row-σ(i), column-i bridge are built); divides-equals-contains for Dedekind ideals; the monic split evaluation form; module length as a function; the integral of a difference over a general measure; unique coordinates for any independent family; multivariate statements over a general variable type (renaming, homogeneous components, partial derivatives); tensor and direct-sum statements; general compactness over a topological or uniform space; a cyclotomic root being primitive over a domain with a characteristic hypothesis; the bound of a continuous function on a compact set with a general codomain norm. A statement-level matcher over the 221 holes that already state a macro would likely find more.

## Then: std: finite Galois theory

Wave 2 (user, 2026-12-29: moved out of wave 1; built so far: the degree theory, Dedekind, the tower law, the linear-system lemma, the simple extension as a field with its powers basis, the reverse of Artin's bound, [L:L^H] = |H|, the degree of a Galois extension, Aut(L/L^H) = H on finite listed groups). The remainder runs first within the wave: the infinite Galois entry below starts after it, and the normal-subgroup half also waits for splitting-field existence (the quotient sort entry, same wave). Depends on: fields, polynomial divisibility and roots (`std/field/polynomial/{roots,splitting}` exist), vector spaces over a field (`std/field/vector`). Unlocks: the infinite Galois entry below (whose Krull topology is stated over hypothesis axioms until a real Galois group discharges them) and the finite-Galois rows of the GRH tree.

Files, in dependency order; each with an examples file, and each its own agent:

1. `std/field/extension.b4m` — an extension of a field as a field with a subfield; the degree as the dimension over the subfield; the tower law; algebraic elements and their minimal polynomials; the simple extension `F(a)`.
2. `std/field/automorphism.b4m` — the group of automorphisms of a field fixing a subfield; the fixed field of a set of automorphisms; independence of characters; Artin's theorem (the degree over a fixed field is bounded by the order of the group).
3. `std/field/splitting-field.b4m` — a splitting field of a polynomial, its existence by adjoining roots one at a time, its uniqueness up to isomorphism; normal and separable extensions.
4. `std/field/galois/correspondence.b4m` — a finite Galois extension, the order of its group equals its degree, the fundamental correspondence between subgroups and intermediate fields, normal subgroups and normal subextensions.

Built since: `std/field/linear-system.b4m` (more unknowns than equations gives a nontrivial solution, through the vector space of rows) and `std/field/extension/tower.b4m`. Built since: Artin's bound (`std/field/automorphism/{fixed-field,rows,artin}.b4m`: the fixed field is its own sort `K` with an embedding, and the degree of the points over it is at most the length of a listing of the group; the bridge from an abstract finite group to a listing is not built) and the splitting-field predicates (`std/field/splitting-field.b4m`: splits, irreducible, separable, normal, with the theorem that a split polynomial is separable exactly when its roots are distinct; the GRH cites `std/field/polynomial/separable.b4m` for those, so a thin re-export under that path is wanted). Built of item 3 since: `std/field/extension/algebraic.b4m` (algebraic elements, the minimal polynomial as a relation, and its uniqueness). Built of item 3 since: the guarded `degree` across the ring and field polynomial theories, division with remainder in A[x] (`std/field/polynomial/map/division.b4m`), the evaluation of a product and of a scalar multiple in B[x] (`product-evaluation.b4m`), root closure (`root-closure.b4m`), and existence of the minimal polynomial (`std/field/extension/minimal.b4m`). Remaining of item 3: the simple extension K(a) (blocked by three things: no model of the ring theory onto A[x] for the maximal-ideal quotient, one constant ideal per element, and `hasDegree` living on a different pair of fields than the polynomial map), then minimality of a splitting field, the degree bound n!, existence by adjoining roots, uniqueness up to isomorphism, and the derivative-based separability criterion (std has no formal derivative of a polynomial over a field). Only the first two are partly built. The extension file needs the subfield predicate and sort, the big field as a module over it, the degree as a relation `hasDegree(n)` (an infinite extension has none), the tower law (two-index bases), algebraic elements, and `F(a)`. The automorphism file needs the automorphism group (a model identifying the two sorts of a ring homomorphism; the inverse stays guarded), the group fixing a subfield, the fixed field, Dedekind independence, and Artin's bound (a vector-space structure of the field over a subfield, and a "more unknowns than equations" lemma).

Built so far: the subfield predicate and sort `SubFields` (`std/field/extension.b4m`) and the automorphism group, the fixed field and its subfield proof (`std/field/automorphism.b4m`). Sort shape, settled by fixtures (`/tmp/claude-1000/s/852857817044/scratchpad/wave1/galoisC/`): the degree layer declares the big field `L` and the small field `K` as separate sorts with their own field laws, joined by an injective ring map `embed(a: K) => L`; the scaling is `scale(a, v) = mul(embed(a), v)`, and the vector-space model sends scalars to `K` and vectors to `L` with no refined sort (`p3.b4m`, fully verified). The refined form `K = L where inSubfield` fails in transfers (an instantiation lambda returning a `K` value where `L` is expected, and an existential witness missing its `inSubfield` conjunct), so a subfield given as a predicate meets the degree layer through a hypothesis: a `K` whose image under `embed` is exactly the predicate. An unmapped ring-level `sub` also matters: `ring.sub <- sub` works when the target oper is itself named `sub`. Built since: `std/field/extension/degree.b4m` (the module laws proved from the embedding laws, `hasDegree` as a relation, uniqueness of degree, coordinates unique over a basis), Dedekind independence (`std/field/automorphism/dedekind.b4m`, with the entries as plain `Fn` and membership as the hypothesis `hasAutomorphismEntries`, because an application at an oper result of a refined sort cannot discharge its own guard). The tower law is built (`std/field/extension/tower.b4m`, about 5,900 lines: the degree multiplies in a tower, `towerLaw`, with the m = 1 corollary). Its method is the recipe for any second vector-space model over a different scalar field: a model OF `degree.b4m` per pair (the ring `sub` must be spelled `sub` only inside `degree.b4m`'s own model; `degree.sub <- subK` accepts any oper name), a Base model that omits the four `@module.*` obligations so those lemmas can be proved, then the full model, with the combination calculus forwarded as theorems from `degree.b4m` because a model of `degree.b4m` reaches only its own theorems. Remaining: Artin's bound as its own entry (a listing of the group that enumerates it and contains the identity, with the fixed-field hypothesis `forall x: L; fixedByAll(x) iff exists a: K; embed(a) = x`; the proof needs a nonzero solution of a homogeneous system with more unknowns than equations, for which std has nothing reusable: `std/field/vector/dimension.b4m` needs an n-element spanning list in `L^n` for varying n, which no sort gives, so prove it by Gaussian elimination in a new `std/field/linear-system.b4m` with a matrix sort and a from-spec axiom, possibly on the determinant layers of `std/mat/`); then the splitting-field and correspondence files.

The GRH reconciliation of wave 1 replaced 14 holes and matched only by name overlap: the GRH holes citing the subfield and automorphism-group files, the module-length laws, the monic split evaluation form and the multivariate, tensor and direct-sum holes were not matched against std and want a second sweep.

The finite theory is built before the infinite layer: the Krull topology is the topology generated by the finite Galois quotients, and the cyclotomic character needs field automorphisms and the group of roots of unity.

Decided (user, 2026-12-29): the simple extension K(a) is reached by re-basing `std/field/extension/degree.b4m` so its field pair is the polynomial pair of `std/field/polynomial/map.b4m` (one extension pair instead of two, one copy of the listing axioms); `tower.b4m`, `fixed-field.b4m` and the other consumers keep their models. If it cannot be done without disturbing in-flight work it moves to the start of wave 2. Built since: Artin's bound for a finite group of automorphisms that comes with a listing (`automorphism/finite-group.b4m`), the formal derivative with its sum, scalar and Leibniz rules, and that a polynomial divisible by the square of a linear factor vanishes with its derivative (`std/field/polynomial/derivative{,/repeated-root}.b4m`). In flight: the listing for a bare finite group (two approved axioms: a sequence-of-automorphisms builder and a smallness injection for automorphism functions, see PINNED 26), the derivative's power rule, the converse and the separability criterion.

## Then: engine: a model onto a sort refined twice discharges a guard premise (between waves 1 and 2)

Between wave 1 and wave 2 (user, 2026-12-29). The engine bug is PAINPOINT 106: with `sort Sub = Base where p` and `Base where p` itself a refinement, a model mapping a template's refined sort onto `Sub` fails to transfer a theorem whose proof needs a guard premise ("cannot discharge the guard premise ... at this call site"), even with the zero constant nominated by both guard facts; the same model onto a singly refined sort passes. First step (cheap, no engine change): probe the single conjoined refinement `Base where (p and q)`, which PAINPOINT 106 records as untried, since it may remove the need for a fix. Otherwise change `src/` so that a model transfer discharges a guard premise through a nested refinement (needs `zig build test`, and a fixture under `tests/cases/model/guarded/`).

Unblocks, all of them wave 2: the units group of ℤ_n at one modulus as a model of the group theory (the doubly refined sort `Residue where modulus = n and isUnit`; `std/integer/residue/units.b4m` has the closure facts), and the matrix-times-vector instance (`Vec where len = cols` inside a refined matrix sort) of the matrices acting on vectors entry. The Dirichlet-character rows that need the units group move with them.


## Then: tooling: rework `agents/suffix-check.pl` so a domain root can forward suffixed names (between waves 1 and 2)

Between wave 1 and wave 2 (user, 2026-12-29). The script counts a domain root's own alias lines as names the root declares, so a bare alias there reports MUST-SUFFIX and the suffixed form reports MUST-BE-BARE; the measure root therefore cannot forward the extended-nonnegative names (`ZERO_EXTENDED_NONNEGATIVE_REAL`, `termExtendedNonnegativeReal`, `addExtendedNonnegativeReal`, `hasSeriesSumExtendedNonnegativeReal`, `lessOrEqualExtendedNonnegativeReal`) and its consumers import the extended-reals file directly. A one-line change (skip alias lines when collecting a file's declared names) was tried and is wrong: it adds 170 MUST-BE-BARE findings, because the rule relies on a root's bare aliases claiming their names. The rework: decide the rule for a root that forwards a family from a lower file (the forwarded name keeps the lower file's spelling, and only names the root declares itself claim bare names), implement it, and run the sweep until it prints 0 and 0 on std. The same script lumps `real.mul` and `extended_nonnegative.mul` into one "Real" family inside a `std/measure` file, which forces agents to qualify one of them; the rework settles that too. Afterwards forward the five names from `std/measure.b4m` and drop the direct extended-reals imports from the measure examples.


## Then: review PINNED #26, the smallness axioms (between waves 1 and 2)

Between wave 1 and wave 2 (user, 2026-12-29). A quick review of PINNED #26: by the end of wave 1 there are six smallness axioms of one shape (`codeIsInjective`, `embedGroupInjective`, `embedClassInjective`, `embedAutomorphismInjective`, `embedRingInjective`, `embedFn`, each an injection of a sort into the counting theory's `Element`, each in its own small file). Decide whether one place should state the pattern and give a uniform way to reach it, or whether the right answer is to do nothing for now. #26 stays in PINNED either way, so a "do nothing" verdict leaves it there for later; a "do it" verdict turns it into its own entry here and the item is removed from PINNED when built.


## Then: std: sweep the forwarding macros into aliases (between waves 1 and 2)

Between wave 1 and wave 2 (user, 2026-12-29). A forwarded symbol is an alias (`agents/style-guide.md`, Imports), but 689 lines in 341 std files forward by redeclaring a macro, `macro subset(A, B) = set.subset(A, B)`. The commonest: `isFinite` (74), `lessOrEqual` (66), `subset` (51), `divides` (34), `hasSize` (33), `bijectsOnto`, `linear`, `enumerates` (about 20 each). Sweep them to `pred name = file.name` (or `oper` where the target is an operation), by script (perl; the lines match `^macro (\w+)\(([^)]*)\) = \w+\.\1\(\2\)$`). Probe first that an alias of a macro keeps proofs transparent (`pred subset = set.subset` was checked on a one-file fixture); sweep in directory-sized commits, each under the 1 MB review cap, each through the hook, and run `check std --library` and `check aata` after the last one. No statement or theorem changes.

A macro such as `sub` that is declared with its own expansion cannot be named by an alias (`pred sub = field_poly.sub` fails with "is a macro"); the sweep leaves those lines, or rewrites their uses to the expansion.


## Then: std: the quotient sort K[x]/(g), and splitting-field existence

Wave 2, with the quotient and units-group work and the engine fix for a model onto a sort refined twice (user, 2026-12-29: the quotient sort is the correct route; no hypothesis axiom per extension pair, which would be false at a pair with no root such as ℚ and x² − 2). Splitting-field existence needs a field built from K and an irreducible g, repeated once per root: K[x]/(g) as a sort whose elements are classes of polynomials, with the field laws proved on it and a model onto the field theory and onto the extension pair of the degree theory (`K = map.A`, `L = map.B`, `embed = phi`). That is a sort-shape departure (a sort built from a polynomial), so settle the shape first: what the sort is (the ideal-quotient sort `Quot` fixes its ideal per model; a bag sort whose elements carry the polynomial, as the residue sort carries its modulus, is the matrix convention's answer), and how an iteration over a number of steps that depends on deg f is stated (a theorem over any extension pair that already contains the adjoined root, applied to the quotient pair at each step). On main: the simple extension K(a) is a field inside an ambient B (`std/field/extension/simple*.b4m`). Layers after the shape is settled: the quotient field and its extension pair; a root of g in it; the step lemma (f = (x − a)·f₁ with f₁ one degree lower); the splitting field by induction on the degree with the n! bound on [L:K] from the tower law; uniqueness up to isomorphism; the correspondence files that need a splitting field.


## Then: std: infinite Galois theory and profinite groups

Wave 2. Depends on: general topology and filters, roots of unity, finite Galois theory (`std/field/vector/extension` exists). Unlocks: about 15 rows (`galois/infinite-galois`, `profinite/*`, `galois/cyclotomic-character`).

Files: `std/field/galois/infinite.b4m`, `std/topology/profinite.b4m`, `std/field/cyclotomic-character.b4m`.

The Krull topology, profinite groups, the cyclotomic character, and the decomposition and inertia groups.

## Built: the open sets of the restricted product of a family

Wave 1. Built: the sort of families `FnSet` (`std/embed/fn.b4m`: a set of families, with the 8 axioms of the set theory restated once, and the model `FnSetIsASet` sending `Element` to `Fn` and `Set` to `FnSet`), and the topology of the restricted product on it (`std/topology/restricted-product/family/topology.b4m`: `isOpenFn`, the model `FnSetIsASpace` onto `std/topology.b4m`, so every topology theorem transfers). A family that is not restricted lies in no basic box, so it is an isolated point and the restricted families form an open subspace. The three adelic GRH statements (`isOpen_forall_mem`, `isEmbedding_structureMap`, `continuous_eval`) are not yet matched to these theorems.

## Then: engine: a short-form oper is not checked for the guards of the opers it applies

Immediately after wave 1. Depends on: nothing. A short-form definition such as `oper bad(a: Residue, b: Residue) => Residue = add(a, b)`, where `add` requires `modulus(a) = modulus(b)`, checks without owing that guard, and the same holds for an oper applied inside the clause of a definition block, recursive calls included, so a wrapper is sound only when every argument happens to lie in a refined sort (as the wrappers of `std/integer/residue/modulus-two.b4m` do). Reproduce it with the residue file's guarded `add`, decide whether the definition owes the guard of each guarded application in its body (as a theorem statement does), and add a case under `tests/cases/`. Then log the finding in `PAINPOINTS.md` with the next free number.

## Then: engine: `--fast` and strict disagree on a model's shim lemma, and `by definition` on a parameterized definition

Immediately after wave 1. Depends on: nothing. Two quirks reported by the multivariate agent (`std/ring/polynomial/multivariate/evaluation-homomorphism.b4m`), each to be reproduced with a minimal fixture before it is treated as a limitation (a red and a green fixture differing in one line, with what was varied noted):

- A `using simplify` step inside a file-local lemma that discharges a model's `<-` obligation passes `--fast` and fails strict, because strict reaches the lemma only when the model is used. This breaks the `--fast`/strict agreement in the direction that `--fast` accepts and strict rejects; the cheatsheet allows that asymmetry only for a theorem checked by name that never reaches a broken law. Decide whether a model's discharging lemmas are demanded by a file check even when nothing uses the model.
- `[by definition X]` on a definition with parameters fails with "the axiom derives forall …". The working forms are `[using specialize definition(X)(args)]` for one clause, or `[by definition(k) X]` into a local step and then a specialize. Decide whether `by definition X` should accept the instantiated use or the error should say which form to write.

## Then: std: look through std for repeated structure to share by a model

Immediately after wave 1. Depends on: nothing. Direction (user, 2026-12-27): survey `std/` for places where the same development is stated more than once, at different carriers or rings, and share it the way ℂ takes ℝ's exponential development and the multivariate polynomials over a target ring take the coefficient-ring development: state it once over the root and reach each instance by a `model`, so a theorem is proved once and transferred.

Method. Look for (1) parallel families at several carriers (ℚ, ℝ, ℂ, ℤ_n, a polynomial ring, a field) whose proofs are the same argument, found by comparing theorem names and statement shapes across sibling directories (`std/rational`, `std/real`, `std/complex`, `std/integer`, `std/field/polynomial`, `std/ring/polynomial`, `std/complex/polynomial`, and so on) with `2b4m query`; (2) a block of definitions or uniqueness lemmas copied between two files, as the multivariate target-ring layers still copy about 700 lines per ring; (3) a source whose lemmas are file-local so that a second instance cannot transfer them (export or restate once at the root); (4) per-pair models that repeat one recipe (the degree and tower layers). The style guide's "Lift across carriers where the content is structurally the same" and `design/conventions.md` are the criteria: equational content can cross, content that compares values cannot. Output: a ranked list in this entry, each with the files, the estimated lines saved, the model that would carry it and the risk to citers, then one agent per accepted item. Do not convert anything before the list is ranked and reviewed. The totalization rule and the no-history rule apply to any file touched.

## Then: std: matrices acting on vectors

Wave 2. Depends on: vectors that carry their length, matrices, determinants, traces and characteristic polynomials. Unlocks: about 20 rows (`matrix/linear-algebra-over-rings`, `matrix/eigen`, the matrix action on a vector).

Files: `std/mat/column.b4m`.

`asColumn(v)` is the matrix with `cols = 1` whose entries are the vector's, and `apply(A, v) requires cols(A) = len(v)` is the column product. The matrix of a linear map between `Vec where len = n` instances, eigenvectors, and the matrix as a linear map of a free module.

## Then: std: the gauge, Haar and Riesz route beside Lebesgue

Direction (user, 2026-12-25): the Lebesgue entry below stays in the plan and is built. Alongside it,
go as far as possible with a choice-free route: a gauge (Henstock–Kurzweil) integral, Haar integrals
on second-countable groups, and a Riesz-style integral from a positive functional on compactly
supported continuous functions. If that route proves intractable the choiceful version carries the
load.

Waves: `std/choice.b4m` is built (the measure entry may use it where it needs choice). The gauge integral is wave 2, beside the Lebesgue integral, and depends on the real and complex topology refactor (compactness gives the tagged partitions subordinate to a gauge). The choice-free Haar and Riesz integrals are wave 3, beside Haar measure, and depend on general topology and filters (topological groups) and on normed and Banach spaces. The bridge entry of wave 4 waits on the gauge integral.

- The cycle of equivalences, as exercises in `std/choice/examples.b4m`: well-ordering gives choice (choose the least member), choice gives Zorn (a Bourbaki–Witt fixed-point argument built from `setFromPredicate`), and Zorn gives well-ordering (Zorn on the well-ordered subsets under end-extension). Each exercise is checked with `--axioms` to rest on its premise axiom alone. Once proved, two of the three can become theorems, leaving one axiom; settle which with the user first. The order is the one in this sentence. Stating the arrows needs a form of choice that is not the `choice` operator, since an exercise that assumes the operator already has choice: a theorem that says a family of nonempty sets has a choice function, as a set of pairs, is the target of well-ordering gives choice and the source of choice gives Zorn.
- The gauge integral is a second carrier of the abstract integral theory
  (`ABSTRACT-INTEGRAL-PLAN.md`), with its Fubini, dominated convergence and change of variables.
- The Haar and Riesz integrals, and a content on compact open sets for the p-adic and adelic
  statements.
- An `integrable` guard on every integral whose Lean form relies on Mathlib's total value 0.

The survey in `ABSTRACT-INTEGRAL-PLAN.md` gives the statement counts per class.

## Then: std: measure and the Lebesgue integral

Wave 1 for the foundations (σ-algebras, measures, measurable functions, outer measures and Carathéodory; the design is `MEASURE.md`); wave 2 for the Lebesgue integral and the monotone and dominated convergence theorems (user, 2026-12-29), built in parallel with the gauge integral, since nothing in wave 2 depends on them and wave 3 (Bochner, Haar) starts from them. Depends on: `std/choice.b4m` where choice is needed, unconditional sums and the extended nonnegative reals, general topology and filters. Unlocks: about 90 rows (`measure/measure-basics`, `measure/lebesgue-integral`, `measure/lower-lebesgue-integral`, `measure/integrability`).

Files: `std/measure.b4m` with `std/measure/{basic,measurable,lebesgue,integrable,convergence}.b4m`.

σ-algebras, measures, measurable maps, the lower Lebesgue integral of a nonnegative function, integrability, and the monotone and dominated convergence theorems.

Built for it (prerequisites of `MEASURE.md` §6): the total `mul` on ℝ≥0∞ with `0 · ∞ = 0`, the supremum and the limit of a monotone sequence, limits and series sums in ℝ≥0∞ (uniqueness, existence, order, termwise sum), countable choice as its own axiom (`std/choice/countable.b4m`), and the `SetSeq` builders with the countable union and disjointification. Built since: outer measures and the Carathéodory σ-algebra, measurable maps (scalar multiple, limit, infimum, supremum, limit superior and inferior with their existence, sum and product by dense rational thresholds), continuity from above and below, and the root forwards (the sum and the product are not yet forwarded by the root). Left of the foundations: nothing else; the Lebesgue integral is wave 2.

Built since: σ-algebras with their closure laws and the generated σ-algebra (`std/measure/{sigma-algebra,generated}.b4m`, the root `std/measure.b4m`), the π-system, Dynkin system and the π-λ theorem (`dynkin.b4m`, which imports the root, so the root does not forward it: consumers cite `dynkin` directly), a measure with the empty set null and countable additivity as the two theory axioms, with monotonicity, additivity for two disjoint sets, the measure of a union, binary subadditivity and null sets (`basic.b4m`), and measurable maps between σ-algebras with composition, preimages and measurability on a generating family (`map.b4m`; every space lives on the universe, because `isSigmaAlgebra` demands the whole space). In flight: n-ary additivity, countable subadditivity and continuity (`basic/`), measurable ℝ- and ℝ≥0∞-valued functions, outer measures and Carathéodory, the Borel algebra. Next: step representations (T10), the lower integral (T11), then the convergence theorems.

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
route (`std: the gauge, Haar and Riesz route beside Lebesgue`). Unlocks: GRH statements about the
Lebesgue, Bochner and gauge integrals talking to the existing Riemann-based real and complex analysis.

Files: `std/measure/riemann.b4m`.

Comparison theorems, not a refactor: a Riemann-integrable function on an interval is Lebesgue-integrable
with the same value, a Lebesgue-integrable function is gauge-integrable with the same value (the gauge integral is the more general of the two on an interval, and agrees with Lebesgue on absolutely integrable functions), and a contour integral is the Bochner integral of the pullback along the path. The
Riemann theory stays as it is, and a consumer moves off it only when it needs to.

## Then: revisit the two power primitives of `std/ring/homomorphism/power-integer.b4m`

After wave 1 settles. A ring map spans two carriers, so `power-integer.b4m` declares `integerPowerA` and `integerPowerB` with four axioms (a zero clause and a step clause each) instead of modelling `std/power.b4m` at both. Decide whether both carriers' powers can be models of `std/power.b4m` (a model fixes one ambient structure, so a two-carrier theory may need the second model through a shim), and if so delete the four axioms.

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
