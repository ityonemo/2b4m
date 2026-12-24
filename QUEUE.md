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

## Next: GRH — restate every `Holds()` the current std can express

An opaque `…Holds(…)` predicate stands for a whole Lean or Mathlib statement, and about a third of
them hide an implication (Lean's `Space.eq_zero_of_realVec (h : ∀ y, f (realVec y) = 0) : f = 0`
is `leanEqZeroOfRealVecHolds()`, so no consumer ever establishes the hypothesis). A statement the
tree can already express is restated in its own shape: `forall <objects>; <hypothesis> -> … ->
<conclusion>`, an equation stated as an equation, each consumer producing every hypothesis at its
call site. A predicate that stays opaque is a diagnostic flag: the std content it names is not
built yet, and `grep -rn 'Holds(' examples/grh-lean/2b4m` lists exactly what is left.

Done: the `lib/` and `new/` files (1,919 macros). About 460 predicates there stay opaque, each
with the construct it lacks. Still to do, in this order:

1. The `mathlib-*.b4m` predicates the triage marks `PRESENT` (61) or `BUILDABLE` (458). The triage
   is `examples/grh-lean/2b4m/MATHLIB-TRIAGE.tsv`: one row per opaque predicate with a verdict, the
   std fact or target file, the std content that unlocks it (`need`), a duplicate pointer, and an
   effort. It is a first pass, judged mostly from Lean names and predicate names; most agents read
   no quoted statement. Recheck each `PRESENT` and `BUILDABLE` row against std first (read the
   quote, cite the std theorem), correct the row, then restate it: a `PRESENT` row becomes a use of
   the std fact, a `BUILDABLE` row a macro over std's vocabulary, and a duplicate points at its twin.
2. The opaque `lib/` and `new/` predicates whose missing construct std now has.

`holes.pl` still finds 0 violations afterwards. The work runs as a wave
(`examples/grh-lean/2b4m/WAVES.md`). Macros are inlined into their uses at the end (a qualifying
inliner is still to build).

## Then: GRH phase 2 — build out std

The triage's 1,513 `THEORY` and 179 `DESIGN` rows fall into about forty `need` clusters; the largest
are measure and integration (231 rows), ring theory including an ideals-as-objects layer (209),
matrices (198), number fields (140), valuations and p-adics (about 150), general topology (121),
big operators over an arbitrary finite set (about 70), and subgroup index (21). The `cites "std/…"`
holes (about 2500, listed in `examples/grh-lean/2b4m/GAPS.md` Part 2 and found by
`grep -rn 'cites "std/' examples/grh-lean/2b4m`) name the same content from the other side. Each
theory gets its own QUEUE entry, and each entry names the theories it depends on. They are built
bottom-up: a theory is built only after the theories it depends on, so the entries sit in
dependency order, with the cheap, high-leverage ones low in the stack (big operators over a finite
set, subgroup index, roots of unity, ideal objects) and the foundations under the large ones
(general topology, filters and unconditional sums, then measure). The matrix and vector design
(its entry below) goes at the point in that order where a theory first needs it, and no earlier.

**Every theory entry ends with the same step:** reread the triage rows whose `need` is that theory, or
that it touches, and restate every `Holds` the new std content makes expressible, as in the entry
above.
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
