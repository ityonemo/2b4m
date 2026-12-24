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

## Next: GRH phase 1 — break the proof into parallel files

File structure, conventions and the wave cycle: `examples/grh-lean/2b4m/WAVES.md`.

GRH runs in three phases. This one makes the proof parallel. Phase 2 fills std with what Phase 1
borrows from Mathlib, and phase 3 proves the internals.

**The target** is the five statements of `examples/grh-lean/grh/src/Statements.lean`.

**Steps 1-4 of `examples/grh-lean/2b4m/README.md` are already built:**
- series and convergence;
- functions between two sorts;
- Dirichlet characters;
- the L-series converging for Re(s) > 1 (`std/theories/dirichlet/lseries.b4m`).

**What the phase produces.** The argument is broken into many files under
`examples/grh-lean/2b4m/`, largely paralleling `examples/grh-lean/grh-compact/` (796 Lean files)
but not bound to it.

That directory is inside the `examples/grh-lean` submodule. The user has authorized editing it
for this work: each change commits in the submodule, and 2b4m commits the pointer bump.

**Decided (user, 2026-12-21):**
- Each Lean definition becomes a declared but undefined symbol in the file that owns it, with a
  comment naming the Lean definition. Its defining facts are bare `hole`s for phase 3.
- One 2b4m file per `New/` file (219). `Lib/` is collapsed to one file per directory (about
  25), split later if phase 3 wants it finer. `Lib/` is the reference's own theory, not
  Mathlib, so its results are internals, not `cites "std/…"` holes.
- Top-down from the five statements and `New/Main.lean`, breadth-first through the imports,
  every layer committed `--draft`-green.

**The shape of each file:**
- Its headline result is a `theorem`, proved by citing `<headline>Internals`.
- `<headline>Internals` is a bare `hole` stating the argument's skeleton,
  `prerequisite1 -> prerequisite2 -> prerequisite3 -> headline`.
- Each prerequisite is a `theorem` in that file, proved
  `[using theory(other_file) prerequisiteTheorem]` from the file that owns it.

**What std lacks from Mathlib.** A Mathlib definition becomes an undefined symbol, and a Mathlib
result becomes `hole someTheorem cites "std/…:someTheorem"`, where the locator is the std file
and name the theorem should eventually have. Both live in `examples/grh-lean/2b4m/mathlib.b4m`,
and each is recorded in `examples/grh-lean/2b4m/GAPS.md` Part 2, the phase-2 worklist. Phase-2 entries in this file
are drawn from it, placed where their consumers make them reasonable, on either side of the
matrix design.

**The purpose is sharding.** Phase 3's agents each take a file and work alone, without merge
conflicts, and every commit still checks through the whole stack.

**Done when** `2b4m check --draft` of the top statement file is green and lists every
intermediate hole. It must be the strict `--draft` run, not `--fast`. The bare internals holes
fail a plain strict check by design, while the `cites` holes pass it.

## Then: a swarm scan of std for the new accelerants

An agent swarm reads std for proofs the recent accelerants now do in one step, and shortens them. Over an ordered
field (ℝ, ℚ, any `std/field/ordering.b4m` model) `arithmetic` certifies any linear consequence, reads
products as monomials, and adds products of hypotheses, squares and equations times atoms up to degree four
(`design/acceleration.md`, "Farkas over an ordered field" and "Products over an ordered field"); `polynomial` proves
ring identities and `linear_combination` an equation from equations. What to look for:

- chains of order lemmas (`additionPreservesOrder`, `lessThanTransitive`, the `…AddRight` and `…SubRight` families)
  leading to one linear fact;
- case splits over a `<=` or over `lessThanTrichotomy` whose arms are each linear;
- hand-built `positiveProduct`, `squareNonneg` or `mulNonneg` steps feeding an inequality;
- rewrite chains proving a ring identity, or an equation from cited equations.

The rules: std only (aata keeps the steps Judson shows); no statement changes, so every citer is untouched; a
replacement lands only if the file checks strict and `--fast` and the proof gets shorter; a step that would need a
fact PINNED #21 lists is reported, not forced. One agent per std directory, a verifier per batch, then the std gate.
Starting the swarm needs the user's go.

## Then: GRH — no `Holds()` predicates left

Phase 2 does not start while the GRH tree has an opaque `…Holds(…)` predicate. Each one stands
for a whole Lean or Mathlib statement, and about a third of them hide an implication: Lean's
`Space.eq_zero_of_realVec (h : ∀ y, f (realVec y) = 0) : f = 0` is
`leanEqZeroOfRealVecHolds()` in `lib/weil/entire-theta.b4m`, so no consumer ever establishes
the hypothesis. Restate each statement in its own shape:
`forall <objects>; <hypothesis> -> … -> <conclusion>`, an equation stated as an equation. Reuse
a predicate the tree already declares for a hypothesis or conclusion before minting one, and
make every consumer produce each hypothesis at its call site. `holes.pl` still finds 0
violations afterwards, and `grep -rn 'Holds(' examples/grh-lean/2b4m` finds nothing. The work
runs as a wave (`examples/grh-lean/2b4m/WAVES.md`).

## Then: organize the list of std facts the GRH needs

The GRH tree cites about 2500 std facts it does not have yet (`hole X cites "std/<file>:<name>"`), listed in
`examples/grh-lean/2b4m/GAPS.md` Part 2 and found by `grep -rn 'cites "std/' examples/grh-lean/2b4m`. Organize them
into a worklist std can be built from: group by target std file, merge facts that are the same statement under two
names, check each locator against the std file layout (a path that does not exist yet is a new file; a name that
already exists is a fact std has), and order the groups by what they depend on. The result is a set of QUEUE entries for
the phase-2 backfill, placed where their consumers make them reasonable, on either side of the matrix design.

The Chinese Remainder Theorem is interleaved here, as the worklist reaches it. The two-ideal form is built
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
