# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 72 or higher** (71 is the highest number ever used); bump this line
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
