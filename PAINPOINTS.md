# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 66 or higher** (65 is the highest number ever used); bump this line
when you add one.

**Every defect and boundary entry was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

---

# TACTIC AND LANGUAGE BOUNDARIES

Not defects — real boundaries that cost a round each until known. Some are also documented
elsewhere; they stay here because the COST is the point.

# DEFECTS

## 65. `arithmetic` refutes a true `<=` between opaque ℕ-valued applications

`[using arithmetic(peano)]` on `peano.lessOrEqual(size(a), peano.add(size(a), size(b)))`, where
`size` is an `oper` from another sort into ℕ, fails in BOTH modes with
`arithmetic: the statement is false`. The goal is true: it is `theLeftSummandIsAtMostTheSum` at
`(size(a), size(b))`. A refutation fails before `fallback(…)` is read, so a fallback does not
carry it either; cite the theorem with `specialize` instead
(`std/field/polynomial.b4m` does, at `degree(divisor)`).

The decision gives each ℕ-sorted VARIABLE its `nonneg` guard; an opaque ℕ-valued application
appears to get none, so the decision ranges it over the negatives and finds `size(b) < 0`. The
message shows no countermodel values because the offending atom is an abstracted term.
Repro: the theorem above with `sort Thing`, `oper size(x: Thing) => Nat` and two `fix` blocks.
