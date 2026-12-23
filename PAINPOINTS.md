# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 83 or higher** (82 is the highest number ever used); bump this line
when you add one.

**Every defect and boundary entry was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

---

# TACTIC AND LANGUAGE BOUNDARIES

Not defects — real boundaries that cost a round each until known. Some are also documented
elsewhere; they stay here because the COST is the point.


# DEFECTS

**67. UNCONFIRMED, watch for it: instantiating a schema at a `fun` whose parameters share
names with a hypothesis's own binders may substitute sequentially.** Reported while building
`std/peano/indexed/equivalence-classes.b4m`: instantiating a schema at `(fun a: Item, b: Item =>
a = b)`, where the schema's symmetry antecedent binds its own `a, b` and applies the parameter
swapped (`related(b, a)`), failed with `step claims 'forall a: Item; forall b: Item; a = b -> b =
a' but the hypothesis derives '… a = b -> a = a'`. That is a sequential substitution capturing
a parameter, rather than a simultaneous one. Renaming the `fun` parameters (`first`, `second`)
avoided it. A minimal schema with that one symmetry antecedent, instantiated at `(fun a: Item,
b: Item => a = b)`, checks green, so the trigger needs more context than that: probably a deeper
nesting or the multi-antecedent shape of `everyFiniteEquivalenceHasAClassEquation`. Until it
is reproduced, name `fun` parameters apart from the schema's binders.

**66. A definition cited through a `pred` alias does not resolve in a transferred proof.** In a
file whose `pred nonzero = ring.nonzero` aliases a definition, `[by definition nonzero]` and
`definition(nonzero)` check in that file, but fail with `unknown statement 'nonzero'` when a
carrier transfers the proof through a model (`ring.nonzero <- nonzero`). Citing the definition at
its root, `definition(ring.nonzero)`, passes in both; that one spelling is the only difference
(`std/field.b4m`'s `noZeroDivisors`, transferred by `std/complex.b4m`). `std/field.b4m` and
`std/field/commutative.b4m` cite it at the root for this reason.

**69. A file-local `pred` and the `hole` or `theorem` that states it cannot share a name.** A file
that restates a Lean statement as an opaque `pred X()` and also needs a theorem or hole for it
must name the pred and the theorem apart, so every opaque-predicate mirror carries a second name
(`…Holds()` for the predicate). Where it matters: `lib/adelic/*`, `lib/weil/*` and
`new/seesaw/*` in `examples/grh-lean/2b4m`, where one hole per Lean lemma is stated over a
nullary pred.

**70. `2b4m fmt` breaks a long `[by cite name]` step across two lines.** A script that finds
proof steps by pattern must allow whitespace, including a newline, between `cite` and the name.
Where it matters: `holes.pl` in `examples/grh-lean/2b4m`, which classifies a hole by its
`by cite` or `specialize` step.

**71. The no-Python hook blocks any shell command that names both Python and a `.b4m` path.** The
block applies even when the file being edited is a helper script rather than a proof file. Where
it matters: the helper scripts the GRH agents keep in the scratchpad (`gen.pl`, `leaf.pl` and
others); editing them with perl avoids it.

**72. A `forall` antecedent in an `->` chain takes the rest of the chain into its body.** In
`hole H: forall x: S; P(x) -> Q() -> R()` the quantifier scopes over everything to its right, so a
hole whose antecedents include a quantified statement must parenthesise that antecedent:
`(forall x: S; P(x)) -> Q() -> R()`. Without the parentheses the check fails with "schema instance
... has no antecedent left for this premise". Where it matters: antecedents that restate a
quantified mirror theorem, such as `theFieldIsDenseInItsFiniteAdeles`, in `lib/class-field/places.b4m`
(`theAdeleExtensionOfAPlaceEmbeddingIsContinuous`).

**73. A mirrored Lean module directory with mutual imports forces citation cycles between holes.**
Mirroring `Lib/<Dir>` as one file per directory puts lemmas that the Lean source orders by module
into one `.b4m` file, where a theorem must precede its use and two theorems that cite each other
through their Internals holes fail as a citation cycle. Mechanically expanding every cross-lemma
use of a hole produces such cycles (for example `lib/weil/dual-pair.b4m` and
`lib/weil/mixed-model.b4m`); the fix is to drop the back edge by hand. The same basename in two Lean
namespaces (`norm_finMultiplier_sq`) also collides once the namespace is stripped.
The statements of `lib/class-field/hecke-l.b4m` live in the module that owns them (`hecke-character.b4m`, `adelic/unitary.b4m`), which lets `hecke-character` cite `places` directly. The need-holes that remain in `mathlib-d3.b4m` are those whose target mirror imports `mathlib-d3` and whose own Internals hole lists the need as an antecedent (`places`, `global`, `weil/unramified`, `gln/schur-module`, `weil/construction`).

**74. Lemma names with non-ASCII letters or primes have no stable `.b4m` identifier.** Lean names
such as `ϱ_swap`, `mem_Γ_iff_range` or `det_kronecker'` must be transliterated to a camelCase
theorem name by hand; a transliteration that drops the non-ASCII letters (`isOpen_Ô` becomes
`isOpen_`) silently collides with a different lemma.

**77. A `hole` with a schema parameter list passes strict `check` as "fully verified".** `hole h(measure(Point) => Value): forall p: Point; bounded(p)`, instantiated by `[using instantiation h((fun p: Point => measure(p)))]`, checks strict with no uncited-hole error, and `--axioms` lists it as a plain axiom with no HOLE marker. The same statement without the parameter list is rejected by strict as an uncited hole (`--draft` allows it); the parameter list is the one line that differs. So a bare hole can be hidden from the disclosure that every other bare hole gets. Where it matters: `holes.pl` in `examples/grh-lean/2b4m` reads only the hole's own text, so a schema hole there is invisible to both the checker and `holes.pl`; `TYPECLASSES-GUIDANCE.md` forbids them by convention.

**79. UNCONFIRMED, watch for it: a hole whose antecedent is proved through a theory import from a mirror whose own Internals hole lists that antecedent.** No minimal fixture yet. A hole is an axiom to the kernel, so the loop is a phase-3 ordering problem (each such hole must be filled before its consumer), not a checker unsoundness; what is missing is a tool that walks hole antecedents and reports the loop. Repointing `mathlib-d3.b4m`'s need-hole `theNormOfTheAdeleExtensionAtAnEmbeddingDeterminesTheValuationOfTheIdeleAtTheInducedPlaceStated` to `[using theory(places) …]` passed `check --draft` on every file, although the cited theorem's own `…Internals` hole (in `lib/class-field/places.b4m`) lists that need among its antecedents, so the Internals hole would be assumed to follow from itself. The engine accepts import cycles and reports no proof-graph cycle through holes. Where it matters: the need-holes of `mathlib-d3.b4m` and `mathlib-d7.b4m` that cite a mirror file; only a dependency walk of the hole antecedents (not `check`) shows the cycle.

**80. Two files that alias each other's nullary predicate deadlock the proof of every theorem that states it.** File A declares `pred P()`; file B has `pred P = a.P`; repointing A's need-hole to B's theorem by `pred P = b.P` closes an alias cycle. `check --draft` then fails on every file that cites the theorem with `'<theorem>' was never proved: its proof waited on another that never finished, and nothing reported why`, naming theorems far from the cycle and not the predicates. The alias chain has to end in one declaration (the other file's alias becomes the declaration). Where it matters: `mathlib-d7.b4m` and `lib/weil/unramified.b4m` (`theLemmaHeckeGLZeroHolds`, `theLemmaHeckePolyOpAdjointHolds`), found by relocation pass 7; the pass resolves each chain before it rewrites an alias. A diagnostic naming the cycle of aliases is what is missing.

**81. `[using X]` on a theorem declared later in the same file fails with "unsupported by the demand prover".** A step `[using X]` whose `X` is a theorem of the same file that appears below the proof is rejected; `[by cite X]` accepts it. The same step against a theorem declared above, or imported by `theory(...)`, passes. Where it matters: the GRH mirrors in `examples/grh-lean/2b4m`, where a theorem and the hole it rests on sit in one file and consumers are added in any order; they write `[by cite X]` for a same-file prerequisite. A diagnostic that names the ordering, or a `using` that resolves forward references as `cite` does, is what is missing.

**82. A `forall` antecedent in a `->` chain must be parenthesised.** `forall E: CMField; P(E) -> Q` is read as one `forall` whose body is the rest of the chain, so `(forall E: CMField; P(E)) -> Q -> R` and `forall E: CMField; P(E) -> Q -> R` are different formulas and neither parses as the other. Writing the first without parentheses yields a statement that quantifies over the whole chain, and a step restating the antecedent fails with a `step claims … but the axiom derives …` mismatch. Where it matters: every hole in `examples/grh-lean/2b4m` whose antecedent is a prerequisite stated at every object of a sort.
