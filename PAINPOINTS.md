# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 77 or higher** (76 is the highest number ever used); bump this line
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

**74. Lemma names with non-ASCII letters or primes have no stable `.b4m` identifier.** Lean names
such as `ϱ_swap`, `mem_Γ_iff_range` or `det_kronecker'` must be transliterated to a camelCase
theorem name by hand; a transliteration that drops the non-ASCII letters (`isOpen_Ô` becomes
`isOpen_`) silently collides with a different lemma.

**75. A nullary opaque predicate cannot carry a Lean instance hypothesis.** A statement mirrored as
`pred XHolds()` has no binder for `[StablyUnram E]` or `[IsCMField E]`, so the guard can only live in
the quoting comment. Restoring it means giving the predicate an `E: CMField` parameter and rewriting
the theorem, its Internals hole and every consumer's hole antecedent and step to
`forall E: CMField; isStablyUnramified(E) -> XHolds(E)` (for example
`lib/adelic/space-operations.b4m::theStarOfTheNormMinusOneAdeleTimesItselfIsMinusOne`, whose
consumers sit in `lib/weil/dual-pair.b4m`). A step must restate the derived statement exactly, so
each consumer breaks until it is rewritten.

**76. Mutually importing Lean modules in `lib/class-field` stay encoded as need-holes.** Lean's
`Places/AdeleNorm` imports `HeckeL/EulerProduct`, `HeckeL` imports `HeckeCharacter`, and
`HeckeCharacter` imports `Places`. With one `.b4m` per directory `places.b4m` imports
`hecke-l.b4m`, so `hecke-l.b4m` cannot cite `places.b4m` or `hecke-character.b4m`; the uses sit in
`mathlib-d3.b4m` as holes citing `grh-2b4m still needs lib/class-field/...`
(`theNormOfTheAdeleExtensionAtAnEmbeddingDeterminesTheValuationOfTheIdeleAtTheInducedPlaceStated`
among them) even though `places.b4m` states the lemma. Only a split of `hecke-l.b4m` along the Lean
module boundary removes them.
