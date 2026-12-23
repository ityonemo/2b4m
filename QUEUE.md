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

## Next: a schema hole is disclosed like any other hole (PAINPOINTS 77)

A `hole` with a parameter list (`hole h(measure(Point) => Value): …`), used by
`[using instantiation h((fun p: Point => …))]`, passes strict `check` as "fully verified" and
`--axioms` lists it as a plain axiom with no HOLE marker. The same hole without the parameter list
is rejected by strict. Make a schema hole behave as a bare hole does: strict rejects it, `--draft`
allows it, `--axioms` marks it, and `hole h(…) cites "…"` passes as a cited hole. A fixture pair
(the schema hole, and the same statement without parameters) pins both modes. Delete PAINPOINTS 77
when it lands.

## Next: `fmt` keeps `[by cite name]` on one line (PAINPOINTS 70)

`2b4m fmt` breaks a long `[by cite name]` step across two lines, so a script that finds steps by
pattern has to allow a newline between `cite` and the name (`holes.pl` in
`examples/grh-lean/2b4m` does). Decide whether `fmt` should keep a justification whose only
argument is one name on one line; if so, change the renderer and re-`fmt` the corpus. Delete
PAINPOINTS 70 when it lands.

## Next: investigate a definition cited through a `pred` alias in a transferred proof (PAINPOINTS 66)

In a file with `pred nonzero = ring.nonzero`, `[by definition nonzero]` checks in that file but
fails with `unknown statement 'nonzero'` when a carrier transfers the proof through a model
(`ring.nonzero <- nonzero`); citing `definition(ring.nonzero)` passes in both. Find out why the
alias spelling does not resolve in the transfer (`std/field.b4m`'s `noZeroDivisors`, transferred by
`std/complex.b4m`, is the instance), fix it or record the boundary, and then `std/field.b4m` and
`std/field/commutative.b4m` may cite at the alias. Delete PAINPOINTS 66 when it lands.

## Next: linearity and vector spaces

Linearity sits on a module and vector-space layer. ℝ-valued limits, derivatives and integrals
are guarded linear maps on it, built in the layering below. Each is a `model` of
`std/ring/module/linear.b4m`, so its sum and scaling rules are read off once rather than
restated per operation. The ε–δ arguments underneath (`std/real/continuity/arithmetic.b4m`'s
`theSumTendsToTheSum`, `theScalingTendsToTheScaling`) stay separate proofs: the sum splits ε in
half and the scaling divides by |λ|, so no lemma is shared.

**A model is module-level, so each map sits at a DECLARED point or interval**
(`POINT`, `LEFT`/`RIGHT`). "For every p, the derivative at p is linear" is not a theorem in std;
a consumer that varies the point restates the closure facts with the point as a variable.

**THE LAYERING (user, 2026-12-20): modules, then linearity, then vector spaces, then the
carriers as models.** `Vector` names the abstract vector space's sort; concrete
vectors are under the matrix design.

1. **Modules — BUILT.** `std/ring/module.b4m` (a ring acting on an abelian group, its
   elementary laws, combinations by recursion, the span and its closure),
   `std/ring/module/submodule.b4m` (closure, combinations, a submodule holds the span of its
   elements) and `std/ring/module/linear.b4m` (a linear map M → N: homomorphism transfers,
   kernel and image as submodules, the kernel criterion for injectivity), with
   `linear/span.b4m` (a linear map carries combinations, and the image of a span is the span of
   the image listing) and `linear/composite.b4m` (a composite of linear maps is linear).
2. **Vector spaces — BUILT.** `std/field/vector.b4m` (sort `Vector` is the module's own, so every
   module theorem applies; αv = 0 ⇒ α = 0 or v = 0, independence, bases, unique coordinates) and
   `std/field/vector/dimension.b4m` (more vectors than a span has are dependent, an independent
   listing is no longer than a spanning one, all bases have one length).
3. **Linear maps of vector spaces — BUILT.** `std/field/vector/linear.b4m`: a map of the
   abstract `Vector` modeled onto `std/ring/module/linear.b4m`, so its laws transfer, and
   rank–nullity (a kernel basis of k vectors and m vectors mapping to an image basis give
   k + m = n).
4. **The carriers as models — BUILT.** F[x] over F (`std/field/polynomial/vector.b4m`),
   functions ℝ→ℝ (`std/real/function/vector.b4m`), real sequences
   (`std/real/sequence/vector.b4m`) and the integrand values (`std/real/vector.b4m`, which
   `std/complex/integral.b4m` discharges at ℂ), each a `model` of the module layer that also
   sends the scalars where they live. The analytic operations are guarded linear maps, each a
   model of `std/ring/module/linear.b4m` whose source is a refined sort:
   - the limit, on the convergent sequences (`std/real/sequence/vector/limit.b4m`);
   - the sum of a series, on the summable sequences (`std/real/sequence/vector/series.b4m`);
   - the derivative at a declared point, on the functions differentiable there
     (`std/real/function/vector/derivative.b4m`);
   - the integral over a declared nondegenerate interval, on the integrable integrands
     (`std/real/vector/integral.b4m`), with the scaling rule for integrals proved there.
5. **aata §20.1–§20.3 — BUILT** (`vendor/aata/src/vect.xml`), without the Chapter 20
   exercises. Results Judson leaves to the exercises (Proposition 20.11, Theorem 20.15) are
   proved in the running text of `aata/20.3-linear-independence.md`, with no import of
   `std/field/vector/`; std supplies only the module laws, finite choice and ℕ.

6. **The functions continuous at a point are a subspace — BUILT**
   (`std/real/function/vector/continuity.b4m`): a submodule model, so negation and difference
   transfer.
7. **Functions ℂ→ℂ are a vector space over ℂ — BUILT** (`std/complex/function/vector.b4m`), and
   the complex derivative at a point is a guarded linear map on it
   (`std/complex/function/vector/derivative.b4m`), by the rules of
   `std/complex/continuity/derivative-rules.b4m`.
8. **The linear functions x ↦ slope·x are a subspace — BUILT**, for ℝ→ℝ
   (`std/real/function/vector/linear.b4m`) and ℂ→ℂ (`std/complex/function/vector/linear.b4m`):
   every one is a multiple of the identity, which is not the zero function. The affine functions
   slope·x + offset, the subspace spanned by the identity and a constant, are not built.

## Next: the rest of the Chinese Remainder Theorem

- **BUILT:** the two-ideal form, `std/ring/commutative/chinese-remainder.b4m`. It consists of
  theorem schemas over the two ideals' membership predicates: existence, and agreement modulo
  both ideals. Its ℤ instance is `std/integer/chinese-remainder.b4m`, for coprime nonzero m and
  n with uniqueness modulo mn.
- **OPEN, when a consumer asks:**
  - the ℕ form GRH's call sites cite (`Nat.chineseRemainder`, a natural solution), by reducing
    the ℤ solution modulo mn;
  - finitely many pairwise-coprime moduli, by induction;
  - R/(I∩J) ≅ R/I × R/J, which needs a product-ring theory first.
- **OPEN, when aata reaches it:** `aata/16.5-…` transcribes Judson's integer statement
  (`vendor/aata/src/rings.xml`, "Chinese Remainder Theorem").
- `aata/7.2-public-key-cryptography.md` leaves RSA's non-unit case as prose; the ℤ form now
  covers it.

## Then: nonlinear real decision beyond `polynomial`

`arithmetic` decides linear facts and `polynomial` ring identities; nothing certifies a
nonlinear INEQUALITY (an SOS / Positivstellensatz certificate) or entailment from polynomial
hypotheses (a Gröbner basis). Decide whether either is wanted, and find the first proof on the
way to GRH that would use it.

## Then: GRH phase 1 — break the proof into parallel files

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

## Then: organize the list of std facts the GRH needs

The GRH tree cites about 2500 std facts it does not have yet (`hole X cites "std/<file>:<name>"`), listed in
`examples/grh-lean/2b4m/GAPS.md` Part 2 and found by `grep -rn 'cites "std/' examples/grh-lean/2b4m`. Organize them
into a worklist std can be built from: group by target std file, merge facts that are the same statement under two
names, check each locator against the std file layout (a path that does not exist yet is a new file; a name that
already exists is a fact std has), and order the groups by what they depend on. The result is a set of QUEUE entries for
the phase-2 backfill, placed where their consumers make them reasonable, on either side of the matrix design.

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
