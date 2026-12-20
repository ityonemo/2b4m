# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 67 or higher** (66 is the highest number ever used); bump this line
when you add one.

**Every defect and boundary entry was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

---

# TACTIC AND LANGUAGE BOUNDARIES

Not defects — real boundaries that cost a round each until known. Some are also documented
elsewhere; they stay here because the COST is the point.


# DEFECTS

**66. A definition cited through a `pred` alias does not resolve in a transferred proof.** In a
file whose `pred nonzero = ring.nonzero` aliases a definition, `[by definition nonzero]` and
`definition(nonzero)` check in that file, but fail with `unknown statement 'nonzero'` when a
carrier transfers the proof through a model (`ring.nonzero <- nonzero`). Citing the definition at
its root, `definition(ring.nonzero)`, passes in both; that one spelling is the only difference
(`std/field.b4m`'s `noZeroDivisors`, transferred by `std/complex.b4m`). `std/field.b4m` and
`std/field/commutative.b4m` cite it at the root for this reason.
