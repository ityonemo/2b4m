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
| 1 | the ℝ/ℂ topology and the topology remnants; multivariate polynomials; cyclotomic polynomials, splitting fields and roots of unity; residue classes that carry their modulus; vectors that carry their length; matrices and determinants; measure foundations (σ-algebras, measures, measurable functions, outer measures; design: `MEASURE.md`) |
| 2 | finite Galois theory (what remains: the finite-dimensionality of a finite group's fixed-field extension, inclusion reversal over varying subgroups and intermediate fields, and the normal-subgroup half); infinite Galois theory and profinite groups; the quotient sort K[x]/(g) and splitting-field existence; the Lebesgue integral and its convergence theorems and the gauge integral (in parallel); multivariate substitution and the homogeneous pieces (after the shared-structure survey); matrices acting on vectors; valuations; localization; inner products and the Fréchet derivative; matrix norms |
| 3 | the Bochner integral; Haar measure; the choice-free Haar and Riesz integrals; p-adics; number fields; schemes and abelian categories |
| 4 | the abstract integral; the Riemann, Lebesgue and gauge integral bridge |

Wave 0 is built (finite sums and products over a finite set, general topology and filters, subgroup index, roots of unity, commutative-ring laws, the real-analysis gaps, submodules as objects, ideals as objects, unconditional sums, ℝ≥0∞ and normed spaces; division by zero or infinity and `0^b`, `∞^b` stay unstated because the literature writes no single total value), so a dependency that names one of those is met.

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

Left: see the profinite bullet of the topology entry; the `FnSet` bridge is built.

## Then: an audit of every recursion system, then recursion as definition blocks

The audit: every way std and the engine express recursion, listed and compared. A recursive `oper` or `pred` as a definition block with `termination:`, a `…Zero` and `…Succ` pair of axioms, the long form `definition`, a recursive definition reached through a `model`, the `induction` and `strong_induction` tactics, schemas over a predicate (`prop(Nat)`), and the sequence-building postulates (`productUpTo`, `sumUpTo`, `at`). For each: how many uses std has, what `--axioms` reports, what the kernel and the consistency check owe, where the recursion argument sits, and whether a second route proves the same thing. Its output is one recommended form per case and the list of std files still on a weaker one.

The conversion it orders: about 160 axioms in 40 files state a recursion as a `…Zero` and `…Succ` pair (`productUpTo`, the integer and power laws, `binomialSum`, `nested-sum`, `cauchy-product`). Convert each pair to a definition block with `termination:` where the block form fits, and to the long form `definition f(x): clause` at the least, so `--axioms` reports a definition and not an assumption. A citation `[by cite fZero]` becomes `[by definition(0) f]` and `[by definition(1) f]`; a model line `src.fZero <- fZero` pairs the two blocks arm for arm. Take one file at a time, base theories first (`std/peano`, `std/integer`, `std/real`, `std/power`, `std/group/product`), the way the naming sweep does.

## Then: std: the ℝ/ℂ topology, and the topology remnants

Wave 1 for what is built; wave 2 for the remainder below (user, 2026-12-31). Depends on: general topology and filters. Unlocks: one topology for the whole tree in place of the metric-only open and closed sets, the restricted-product topology rows (adelic groups), and the uniform and quotient rows that need the root `isOpen`.

Remaining:

- the consumers are done: Heine–Borel, compact sets of reals, connectedness, the extreme and intermediate value theorems and the ℝ/ℂ continuity files cite the root topology's facts, and `std/complex/contour.b4m` has no metric-layer citation. ℝ and ℂ reach the root topology through the abstract metric-space theory (`std/real/metric/{open,compact,topology}.b4m`), by design: their models map the metric layer's `Point` and `dist` onto ℝ and ℂ, and the metric layer is modelled onto the root. That layer stays, and `std/real/metric/holomorphic.b4m` is abstract over the metric field so that it serves both;
- profinite: the `FnSet` bridge is built (`std/topology/product/family/coded/families.b4m`: `codesOfFamilies`, a set of families is open or closed exactly when its codes are; `ProductFnSetIsASpace` maps interior, closure, `isClosed` and `WHOLE_SPACE`), and a closed set of families of compact factors is compact (`std/choice/ultrafilter/tychonoff/closed.b4m`). Built since: a finite set in an ultrafilter holds a singleton of one of its members (`std/topology/ultrafilter/finite.b4m`), a factor with a finite carrier is compact at its index (`hasFiniteCarrierAt`, `std/topology/product/family/coded/finite.b4m`; discreteness is not needed), and a closed set of families of finite factors is compact (`std/choice/ultrafilter/tychonoff/finite.b4m`). Built: the family of groups with the pointwise product, inverse and identity as relations on the indices (`std/topology/product/family/coded/group.b4m`, the group laws up to agreement), subgroups of the product and profinite groups on `FnSet` (`isSubgroupOfTheProduct`, `isProfiniteGroup`, `aClosedSubgroupOfAProfiniteGroupIsProfinite` in `coded/group/subgroup.b4m`), and `aProfiniteGroupIsCompact` (`std/choice/ultrafilter/tychonoff/profinite.b4m`). Remaining: the bridge to the ambient-group `isProfinite` in `std/topology/profinite.b4m`, which needs a design pass on the coding (a group structure on the codes of a subgroup, Hausdorffness of the coded subspace, and the kernels of the finite projections as open normal subgroups of finite index); the cheaper first piece is those projection kernels as open normal subgroups of finite index in `isSubgroupOfTheProduct`, stated on `FnSet`;
- a model of `std/topology/map.b4m`, so that the uniform topology's continuity is `map.isContinuousMap` itself (it needs the filter theory at two sorts);

## Then: std: multivariate polynomials, substitution and evaluation

Wave 1 for what is built (evaluation and the target-ring development); wave 2 for substitution and the homogeneous and general-variable pieces (user, 2026-12-29): no wave 2 entry depends on them, the polynomial-matrix foundation showed no generic recipe exists (an instance is a copy), and the shared-structure survey that follows wave 1 should settle the shape before a second copy is written. Partly built. Depends on: finite sums and products over a finite set. Unlocks: about 45 rows (`polynomial/multivariate`, `mvpolynomial/core`, `polynomial/algebra-eval`, `mvpolynomial/homogeneous`).

Remaining:

- substitution, the instance where B is the polynomial ring itself (the point's entries are polynomials; `iota` is the constant-polynomial map). The target-ring files declare their own `BPoly`, family sort and existence axioms, so they are not parametric in B: a second instance needs a polynomial-over-`Poly` sort and the same axioms again. Decide whether to state the theory once over an arbitrary commutative ring so one declaration serves every target, or accept a second copy (about 700 lines per ring, five models each repeating a 33-line block because a model cannot extend another); this is the first item of the survey for shared structure below;
- homogeneous pieces and the multivariate statements over a general variable type (renaming, homogeneous components, partial derivatives): std's multivariate files use natural-number variables.

## Then: std: cyclotomic polynomials, splitting fields, roots of unity and roots as a multiset

Wave 1 for what is built; wave 2 for the remainder (user, 2026-12-31). Depends on: roots of unity. Unlocks: about 25 rows (`polynomial/splitting`, `polynomial/cyclotomic`, `polynomial/multiset-roots`), the cyclotomic and splitting-field use of the roots of Xⁿ−1, and the ℤ_n side of the Dirichlet-character rows.

Left: the cyclotomic character at the exponent level is built (`std/theories/galois/cyclotomic-character/exponent.b4m`: existence of a coprime exponent, uniqueness modulo n by `peano.mod`, through `ElementPolyIsAFieldPoly` in `polynomial-field.b4m`). The converse (equal remainders give equal powers) is built (`equalRemaindersGiveEqualPowersOfAPrimitiveRoot`). The exponent as a unit class modulo n is built (`std/theories/galois/cyclotomic-character/exponent-class.b4m`, `theCyclotomicCharacterIsAUnitClass`, over `std/integer/residue.b4m`, whose residues carry their modulus; `aClassCoprimeToItsModulusIsAUnit` in `residue/units.b4m`). Remaining, wave 2: a cyclotomic root being primitive over a domain with a characteristic hypothesis. (The character as a homomorphism, and the splitting-field and correspondence files, are wave 2 too: see the residue-classes and finite-Galois entries.) The domain layer over the ring polynomials is built (`std/ring/polynomial/domain.b4m`: a product of nonzero polynomials keeps its leading coefficient, `degreeOfAProduct`, no zero divisors, cancellation, `PolyIsAnIntegralDomain`; ℤ[x] goes through it, and ℤ gained `noZeroDivisors` and `oneNotZero`). F[x] (so ℚ, ℝ, ℂ) and ℤ_n[x] (n prime) take their product facts from the layer too: the layer states them once with "no zero divisors" as an antecedent (`…GivenNoZeroDivisors`) and the axiom forms follow; `APolyIsAFieldPoly` and `ElementPolyIsAFieldPoly` carry the extra obligations. Left for it: root counting over a domain (needs the factor theorem, division by x−a, which the ring level lacks; the field version is `std/field/polynomial/{zero-count,roots}.b4m`), and with it the cyclotomic root being primitive over a domain with a characteristic hypothesis.

## Then: std: residue classes that carry their modulus

Wave 1, built (`std/integer/residue.b4m`: residues that carry their modulus, with the ring laws, the Chinese remainder theorem and the units). Depends on: the matrix convention, `std/integer/mod-n`. Unlocks: the residue, Dirichlet-character and unit-group rows that quantify over the modulus (`ZMod`, `MulChar`, the Chinese remainder product), and Dirichlet characters at every modulus at once.

Remaining, wave 2 (user, 2026-12-29): the units group model onto the doubly refined sort. A model onto a sort with several qualifiers (nested or conjoined) transfers a proof that cites one guard as a `specialize` ref (`tests/cases/model/guarded/model_guarded_conjunct_ref_nested.b4m`); the units group has not been tried since. The cyclotomic character as a homomorphism from the automorphisms to this units group (`theCyclotomicCharacterIsAUnitClass` in `std/theories/galois/cyclotomic-character/exponent-class.b4m` gives the exponent as a unit class) follows it, in this wave.

## Then: std: vectors that carry their length

Wave 1, built. Depends on: the matrix convention, finite sums and products over a finite set. Unlocks: about 30 rows (`vector/*`, `module/linear-basics`, the dual-functional and subspace-dimension rows) and the vector half of every matrix statement.

Remaining: none in this entry; the refinement inside a refinement is built (`std/vec/scaling/laws/orthogonal.b4m`: `OrthogonalVecNs = VecN where isOrthogonal`, one closure per layer in `OrthogonalVecNsAreAModule`).

## Then: std: matrices, determinants, traces and characteristic polynomials


Wave 1, built. Depends on: the matrix convention, finite sums and products over a finite set. Unlocks: about 150 rows (`matrix/*`).

Remaining, besides the items below: reconcile the GAPS path `std/matrix.b4m` with the `std/mat*` files. Engine trap: a guarded oper applied inside a definition-clause body is not checked, so a clause using `setSum` carries `isFinite` as its leading conjunct. A `[using specialize ...]` or `[using tautology ...]` step whose conclusion contains a guarded `setSum`, `setProduct`, `leibnizSum` or `determinant` fails strictly with an unproved obligation (PAINPOINT 97): the working route is `cite`, `apply_at`, `and_lhs`/`and_rhs`, `modus_ponens`, and the review flags three consecutive `modus_ponens` steps, so state a lemma with one conjunction as its hypothesis and build the conjunction with `both`.

Cayley-Hamilton is built both through the evaluation predicate (`std/mat/polynomial/cayley-hamilton.b4m`) and as `evaluate(characteristicPolynomial(A), A) = zeroMat(n, n)` (`std/mat/polynomial/evaluate.b4m`; `evaluate` and its theorem are not forwarded from the polynomial root, since `evaluate.b4m` imports the root). The GRH cites of the provisional `std/matrix.b4m` are reconciled on the submodule side.

## Then: std: measure and the Lebesgue integral

Wave 1 for the foundations (σ-algebras, measures, measurable functions, outer measures and Carathéodory; the design is `MEASURE.md`); wave 2 for the Lebesgue integral and the monotone and dominated convergence theorems (user, 2026-12-29), built in parallel with the gauge integral, since nothing in wave 2 depends on them and wave 3 (Bochner, Haar) starts from them. Depends on: `std/choice.b4m` where choice is needed, unconditional sums and the extended nonnegative reals, general topology and filters. Unlocks: about 90 rows (`measure/measure-basics`, `measure/lebesgue-integral`, `measure/lower-lebesgue-integral`, `measure/integrability`).

Files: `std/measure.b4m` with `std/measure/{basic,measurable,lebesgue,integrable,convergence}.b4m`.

Built (wave 1 foundations): σ-algebras with the generated σ-algebra and the π-λ theorem, measures with their basic laws and continuity, measurable maps (sum, product, indicator, supremum, infimum, limsup, liminf, the limit of a nondecreasing sequence), outer measures with Carathéodory, and the Borel σ-algebra of a topology with the Borel measurability of a continuous map (`std/measure/{sigma-algebra,generated,dynkin,basic,map,function,outer,caratheodory,borel}.b4m`, forwarded from `std/measure.b4m`). Real-valued measurable maps are built through the positive and negative parts (`std/measure/function/real-map.b4m`: `positivePart`, `negativePart`, `isMeasurableRealFunction`, negation and scalar multiples), and so is the measurability of the pointwise limit of measurable maps (`std/measure/function/limit/convergent.b4m`). Not stated: the sum of two measurable real maps (a part of a sum is not the sum of the parts), and a level-set characterisation of `isMeasurableRealFunction`; `RealMap` carries `realMapExtensionality` (`std/set/monoid/real.b4m`), so negation and scalar multiple are the opers `negateRealMap` and `scaleRealMap`. Wave 2: the lower Lebesgue integral, integrability and the convergence theorems.

Next: step representations (T10), the lower integral (T11), then the convergence theorems.

## Then: std: the gaps the second GRH reconciliation found

The second GRH reconciliation (end of wave 1) turned 17 holes into theorems citing std; the std gaps it found, each a candidate for a later entry: a determinant statement not tied to a listing (the transpose law and the row-σ(i), column-i bridge are built); divides-equals-contains for Dedekind ideals; the monic split evaluation form; module length as a function; the integral of a difference over a general measure; unique coordinates for any independent family; multivariate statements over a general variable type (renaming, homogeneous components, partial derivatives); tensor and direct-sum statements; general compactness over a topological or uniform space; a cyclotomic root being primitive over a domain with a characteristic hypothesis; the bound of a continuous function on a compact set with a general codomain norm. A statement-level matcher over the 221 holes that already state a macro would likely find more.

## Then: std: look through std for repeated structure to share by a model

Immediately after wave 1. Depends on: nothing. Direction (user, 2026-12-27): survey `std/` for places where the same development is stated more than once, at different carriers or rings, and share it the way ℂ takes ℝ's exponential development and the multivariate polynomials over a target ring take the coefficient-ring development: state it once over the root and reach each instance by a `model`, so a theorem is proved once and transferred.

Method. Look for (1) parallel families at several carriers (ℚ, ℝ, ℂ, ℤ_n, a polynomial ring, a field) whose proofs are the same argument, found by comparing theorem names and statement shapes across sibling directories (`std/rational`, `std/real`, `std/complex`, `std/integer`, `std/field/polynomial`, `std/ring/polynomial`, `std/complex/polynomial`, and so on) with `2b4m query`; (2) a block of definitions or uniqueness lemmas copied between two files, as the multivariate target-ring layers still copy about 700 lines per ring; (3) a source whose lemmas are file-local so that a second instance cannot transfer them (export or restate once at the root); (4) per-pair models that repeat one recipe (the degree and tower layers). The style guide's "Lift across carriers where the content is structurally the same" and `design/conventions.md` are the criteria: equational content can cross, content that compares values cannot. Output: a ranked list in this entry, each with the files, the estimated lines saved, the model that would carry it and the risk to citers, then one agent per accepted item. Do not convert anything before the list is ranked and reviewed. The totalization rule and the no-history rule apply to any file touched.

## Then: std: a sweep for definition-shaped axioms

Between wave 1 and wave 2 (user, 2026-12-31): it runs once wave 1 has merged and before wave 2 starts, because it touches many files. Depends on: nothing; the concrete polynomial carriers (ℚ, ℂ, ℝ, ℤ, ℤ_n, and the Galois `Element`) are already converted (zero, unit and degree are definitions). Known candidates: `aata/17.1-polynomial-rings.md` (`isIntegralDomainDef`, `powerZero`, `powerSucc`, `evalZero`, `evalSucc`, `convolutionZero`, `convolutionSucc`, `addPolyCoeff`, `negPolyCoeff`, `mulPolyCoeff`, and the zero/unit coefficient axioms) and the abstract interfaces `std/ring/polynomial.b4m` and `std/field/polynomial.b4m` (`degree`, `zeroPolyCoeff`, `onePolyCoeff*`, `monomialOneIsTheUnitMonomial`; these are what the carriers discharge, so converting them changes the models too). Direction (user, 2026-12-30): the style guide says a symbol is defined by a definition block, never by an axiom in new text, so every axiom in `std/` that in truth defines a symbol is converted: an axiom whose content is the value of a symbol at each argument (`coeff(ZERO, i) = ZERO_FIELD`), the leading-index and bound facts of a degree, a unit's coefficients, a recursion stated as axioms (`fZero`, `fSucc`) that a block fits. Keep as axioms the primitives of a theory, the builder axioms and extensionality, results cited from the literature, and schemas. Method: list every `axiom` in `std/` whose statement is an equation or biconditional with a single symbol applied to variables on the left, or a conjunction of such, group them by the symbol, and convert each group the way the polynomial carriers were converted (an implicit block with `existence:` and `uniqueness:` proved as theorems; the models that discharged the axiom map to the theorem). The floor (user, 2026-12-30): where the block form does not fit, the axiom becomes the long-form `definition f(x): clause` with a `//` comment above it saying why the block form was inappropriate, never an `axiom`. A candidate that cannot be converted even so is reported with a minimal red/green pair, not left as an axiom dressed as a definition. Each conversion is its own commit, and `check std --library` gates each.

## Then: revisit the two power primitives of `std/ring/homomorphism/power-integer.b4m`

After wave 1 settles. A ring map spans two carriers, so `power-integer.b4m` declares `integerPowerA` and `integerPowerB` with four axioms (a zero clause and a step clause each) instead of modelling `std/power.b4m` at both. Decide whether both carriers' powers can be models of `std/power.b4m` (a model fixes one ambient structure, so a two-carrier theory may need the second model through a shim), and if so delete the four axioms.

## Then: std: finite Galois theory

Wave 2 (user, 2026-12-29: moved out of wave 1). The remainder runs first within the wave: the infinite Galois entry below starts after it, and the normal-subgroup half also waits for splitting-field existence (the quotient sort entry, same wave). Depends on: fields, polynomial divisibility and roots (`std/field/polynomial/{roots,splitting}` exist), vector spaces over a field (`std/field/vector`). Unlocks: the infinite Galois entry below (whose Krull topology is stated over hypothesis axioms until a real Galois group discharges them) and the finite-Galois rows of the GRH tree.

Remaining: minimality of a splitting field, the degree bound n!, existence by adjoining roots and uniqueness up to isomorphism (these wait for the quotient sort below); the derivative's power rule, its converse and the derivative-based separability criterion; the listing for a bare finite group (two approved axioms: a sequence-of-automorphisms builder and a smallness injection for automorphism functions, see PINNED 26); the finite-dimensionality of a finite group's fixed-field extension, inclusion reversal over varying subgroups and intermediate fields, and the normal-subgroup half; a thin re-export of the separability predicates under `std/field/polynomial/separable.b4m`, which the GRH cites. The cyclotomic splitting-field and correspondence files (`std/theories/galois/cyclotomic-character/`) follow finite Galois theory, in this wave.

The GRH holes citing the subfield and automorphism-group files, the module-length laws, the monic split evaluation form and the multivariate, tensor and direct-sum holes were not matched against std and want a second sweep.

The finite theory is built before the infinite layer: the Krull topology is the topology generated by the finite Galois quotients, and the cyclotomic character needs field automorphisms and the group of roots of unity.

## Then: std: the quotient sort K[x]/(g), and splitting-field existence

Wave 2, with the quotient and units-group work (user, 2026-12-29: the quotient sort is the correct route; no hypothesis axiom per extension pair, which would be false at a pair with no root such as ℚ and x² − 2). Splitting-field existence needs a field built from K and an irreducible g, repeated once per root: K[x]/(g) as a sort whose elements are classes of polynomials, with the field laws proved on it and a model onto the field theory and onto the extension pair of the degree theory (`K = map.A`, `L = map.B`, `embed = phi`). That is a sort-shape departure (a sort built from a polynomial), so settle the shape first: what the sort is (the ideal-quotient sort `Quot` fixes its ideal per model; a bag sort whose elements carry the polynomial, as the residue sort carries its modulus, is the matrix convention's answer), and how an iteration over a number of steps that depends on deg f is stated (a theorem over any extension pair that already contains the adjoined root, applied to the quotient pair at each step). On main: the simple extension K(a) is a field inside an ambient B (`std/field/extension/simple*.b4m`). Layers after the shape is settled: the quotient field and its extension pair; a root of g in it; the step lemma (f = (x − a)·f₁ with f₁ one degree lower); the splitting field by induction on the degree with the n! bound on [L:K] from the tower law; uniqueness up to isomorphism; the correspondence files that need a splitting field.

Also in this wave (user, 2026-12-31: moved from wave 1): the third space of a quotient as a model of the root, if a consumer needs laws on it; std's compactness for metric spaces is still the separate metric one.


## Then: std: infinite Galois theory and profinite groups

Wave 2. Depends on: general topology and filters, roots of unity, finite Galois theory (`std/field/vector/extension` exists). Unlocks: about 15 rows (`galois/infinite-galois`, `profinite/*`, `galois/cyclotomic-character`).

Files: `std/theories/galois/infinite.b4m`, `std/topology/profinite.b4m`, `std/theories/galois/cyclotomic-character.b4m`.

The Krull topology, profinite groups, the cyclotomic character, and the decomposition and inertia groups.

## Then: std: matrices acting on vectors

Wave 2. Depends on: vectors that carry their length, matrices, determinants, traces and characteristic polynomials. Unlocks: about 20 rows (`matrix/linear-algebra-over-rings`, `matrix/eigen`, the matrix action on a vector).

Files: `std/mat/column.b4m`.

`asColumn(v)` is the matrix with `cols = 1` whose entries are the vector's, and `apply(A, v) requires cols(A) = len(v)` is the column product. The matrix of a linear map between `Vec where len = n` instances, eigenvectors, and the matrix as a linear map of a free module.

## Then: std: the gauge, Haar and Riesz route beside Lebesgue

Direction (user, 2026-12-25): the Lebesgue entry above stays in the plan and is built. Alongside it,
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

## Then: std: a review of the extensionality axioms

After wave 2, before wave 3 (user, 2026-12-31). Depends on: nothing. Survey every extensionality axiom in `std/` (`grep -rn "Extensionality" std`: `<sort>Extensionality` and the older spellings, per `agents/style-guide.md`, "Builder axioms") and report: which sorts have one and which do not (`RealMap` already has `realMapExtensionality`; others that state a map or object by its values may lack one), whether each is stated in the same form and handedness, whether two of them state the same thing at different sorts and could share a theory through a model, which theorems re-prove an extensionality fact that an axiom already gives, and which opers could be defined by a definition block instead of a relation once the sort has the axiom (relations that exist only because a sort lacked one; negation and scalar multiple of `RealMap` were such, and are now opers). Its output is one recommended form per case and the list of files to change; the changes follow as their own entries.

The review includes a review of the "Map" sorts: `RingMap`, `RealMap`, `ComplexMap`, `NatMap`, `ElementMap`, `IndexMap` and `ExtendedMap` (the sorts of whole functions into a carrier, declared in `std/set/monoid/*.b4m`, `std/set/sequence.b4m`, `std/measure/function.b4m` and `std/ring/homomorphism.b4m`, and aliased in about a hundred files). For each: what its elements are, which builder and extensionality axioms it carries, how it differs from the others and from `Fn`, whether the same development is repeated at several of them and could be stated once over a root and reached by a model, and whether the sort names follow the sort-name rules in `agents/style-guide.md`.

## Then: std: the Bochner integral, product measures and Lp spaces

Wave 3. Depends on: measure and the Lebesgue integral, normed and Banach spaces. Unlocks: about 85 rows (`measure/bochner-integral`, `measure/product-measure*`, `measure/lp-spaces`, `measure/gaussian-integral`).

Files: `std/measure/{bochner,product,fubini,lp,gaussian}.b4m`.

The integral of a function into a Banach space, Fubini and Tonelli, Lp spaces, and the Gaussian integral.

## Then: std: Haar measure

Wave 3. Depends on: measure and the Lebesgue integral, general topology and filters (topological groups). Unlocks: about 35 rows (`measure/haar-measure`).

Files: `std/measure/haar.b4m`.

Existence and uniqueness of Haar measure on a locally compact group, invariance, and the quotient and covolume statements.

## Then: std: p-adic numbers (`std/theories/padic`), Witt vectors and period rings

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
