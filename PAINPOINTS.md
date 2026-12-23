# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 84 or higher** (83 is the highest number ever used); bump this line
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

**79. UNCONFIRMED, watch for it: a hole whose antecedent is proved through a theory import from a mirror whose own Internals hole lists that antecedent.** No minimal fixture yet. A hole is an axiom to the kernel, so the loop is a phase-3 ordering problem (each such hole must be filled before its consumer), not a checker unsoundness; what is missing is a tool that walks hole antecedents and reports the loop. Repointing `mathlib-d3.b4m`'s need-hole `theNormOfTheAdeleExtensionAtAnEmbeddingDeterminesTheValuationOfTheIdeleAtTheInducedPlaceStated` to `[using theory(places) …]` passed `check --draft` on every file, although the cited theorem's own `…Internals` hole (in `lib/class-field/places.b4m`) lists that need among its antecedents, so the Internals hole would be assumed to follow from itself. The engine accepts import cycles and reports no proof-graph cycle through holes. Where it matters: the need-holes of `mathlib-d3.b4m` and `mathlib-d7.b4m` that cite a mirror file; only a dependency walk of the hole antecedents (not `check`) shows the cycle.


**83. UNCONFIRMED, watch for it: under heavy parallel load, a definition clause cited through
an alias can read as not yet proven.** Seen once in a `zig build test` run:
`std/field.b4m:202:43: error: cites 'definition(nonzero)', whose proof has not completed
(self-citation or a failed/cyclic dependency)`, from the `check std/complex.b4m` test. The
citation is `[using specialize definition(nonzero)(a)]`, where `nonzero` is an alias and
`Site.resolveFactIn` finds the alias's clause entry `in_flight` or `pending` instead of
suspending on it or falling through to `clauseOrigin`. It did not reproduce in 60 runs of
`check std/complex.b4m`, 16 of them in parallel. Where it matters: any proof that cites a
definition clause through an alias; a failing test that passes on rerun is the symptom.
