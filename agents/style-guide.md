---
paths:
  - "**/*.b4m"
  - "aata/**/*.md"
  - "examples/**/*.md"
---

# Writing 2b4m proofs — the drift-prone conventions

`design/conventions.md` is canonical. This rule surfaces the parts that erode over a
long generation session — chiefly **proof labels**. When writing or reviewing a
`.b4m` proof (or a ```2b4m block in a literate `.md`), hold these in mind.

**Transcription exception.** When transcribing material from an external source
(e.g. an AATA textbook chapter into `aata/`), use discretion to match the
source's own formatting where it conflicts with a convention — the book's
notation is the point. This overrides the *naming* rules in particular: alias
to the source's symbols (`sort G = group.Group`, `oper inv = group.inverse`,
`const e = group.E`), keep its one-letter variables, and mirror its theorem
names. It does NOT excuse bad **labels** — the dump test still holds; a
transcribed proof's own `@labels` are yours to write well regardless of the
source. Note the deviation where it isn't obvious.

## Labels — the thing that drifts (get this right)

**The dump test.** The label column IS the proof outline: strip every formula
and justification line, and the remaining `@labels` must let a reader
reconstruct the argument. Every label is judged by what it contributes to that
skeleton. If the skeleton reads like noise, the labels are wrong.

`2b4m query outline <file> <theorem>` prints exactly this skeleton — the labels
plus block headers, nothing else. **Read the outline as the acceptance test:**
it should be *narrative* — reading it top to bottom should convey the shape and
flow of the proof (what is assumed, what is derived, how it concludes) to
someone who has not read the steps. A well-labeled proof outlines into prose;
a poorly-labeled one outlines into a list of opaque tokens. Run it on what you
write and check that it reads.

- **Every label is a mini-assertion of the fact it establishes** —
  `@six-is-nonzero`, `@quotients-are-equal`, `@inverse-cancels-on-the-left`.
  - NEVER bare counters (`eq2`, `s3`, `step1`).
  - NEVER abbreviations (`gen-a`, `mi-b`, `fwd`, `bwd`, `ca`, `ext`, `imp`,
    `concl`, `hyp` — write the words out).
  - NEVER a pure operation/provenance name (`mem-union`, `ax-union`,
    `forall-elim-1`) — the justification line already says what was cited; the
    label says what the step *asserts*.
- **Name the MOVE, not the proposition.** The formula line is right there — a
  label that re-narrates its syntax earns nothing. `@for-all-b-d` on a
  `forall b, d; …` line is dead weight; the step's real contribution is
  *discharging the `fix`* → `@discharge-b`. An `apply_at` step's content is
  the *specialization* → `@specialized-to-a-b` / `@lemma-at-a-b`, not that it is
  now quantifier-free. Ask: "what did this step DO?"
- **A specialized fact folds its instance into the name**:
  `@remainder-is-unique-nine-six`. Long names are fine — noise is
  meaninglessness, not length.
- **Steps that assert nothing should not exist.** Collapse specialization towers
  with multi-arg `apply_at(A, B, C)`; collapse modus-ponens ladders with
  `tautology` (the apply-a-lemma idiom). Only name what survives.

### Stock names for structural roles (use these exact spellings)

| role | name |
|---|---|
| final step of every proof | `@conclusion` (NOT `@done`, `@result`, `@qed`) |
| concluding step of a NESTED subproof block | `@conclusion-<what-it-concludes>` (`@conclusion-add-left-swaps`, `@conclusion-two-divides-p`) — the `@conclusion-` prefix marks a subproof's final step; the suffix says what it proved (NOT the bare `@conclusion-inner`) |
| `P(ZERO)` base premise | `@base-case` |
| base needing its own subproof | `@base-case-proof` (export → `@base-case`) |
| fix-block deriving the successor case | `@induction-step` |
| assume-block introducing `P(k)` | `@given-inductive-hypothesis` |
| restatement of `P(k)` inside it | `@inductive-hypothesis` |
| implication at fixed `k` | `@induction-step-at-k` |
| generalized step premise | `@induction-step-for-all-k` |
| fix-block generalizing a statement binder | `@generalize-<var>` (NOT `@gen-a`) |
| `generalize` closing such a block | `@discharge-<var>` (NOT `@close-a`, and NOT `@for-all-<var>` which just echoes the formula) |
| `apply_at` specializing a lemma | `@specialized-<to-what>` / `@<fact>-at-<args>` |
| assume-block (hypothesis intro) | `@given-<content>` (`@given-b-nonzero`) |
| `discharge` export | `@<cond>-implies-<result>` |
| existential feeding an unpack | `@<thing>-exists` (`@gap-exists`) |
| unpack-block naming a witness | `@with-<role>-<var>` (`@with-quotient-j`); fallback `@with-witness-<var>` |
| case / common_conclusion arms | `@when-<condition>` (`@when-zero`, `@when-successor`) |
| a flipped equation (`[by symmetry x]`) | `@<content>-flipped` |

(When a lemma's own name is already an assertion — `addIsCommutative` — its kebab
form is a fine content label: `@add-is-commutative`.)

## NO HISTORY IN FILE TEXT — absolute, corpus-wide

**A checked file documents WHAT IS, never what happened.** No comment, header or label in any
`.b4m` or literate `.md` narrates the corpus's past: not what a previous version did, not what
was tried and abandoned, not a finding as a story ("measured", "confirmed by probe", "turned
out to be", "I had assumed"), not dates or commit hashes or who decided what. A defect's
biography never appears — state the live constraint and stop.

Decisions go in the COMMIT MESSAGE. Live defects and traps go in `PAINPOINTS.md`. Rulings and
preferences go in memory. Unbuilt routes go in a plan doc. The file header carries only what a
caller must know to USE the file: its guards, its obligations, what is deliberately absent and
why that absence is mathematical rather than pending.

**The test for every comment you write:** would it still be worth reading in five years by
someone who never saw the change that produced it? If it only makes sense as a report of recent
work, it does not go in the file. `.claude/rules/std-guide.md` has the full rule and the
prohibited-forms list.

## The other conventions — quick reminders (design/conventions.md has the detail)

- **Strategy comment** before every theorem (one or two lines: the proof idea).
  In a literate `.md`, the prose paragraph above the block serves this role.
  **Phase comments** inside proofs mark structure (`// base case:`,
  `// inductive step:`). Comments say *why*; steps say *what* — don't paraphrase
  a step in its comment.
- **Naming** — ONLY VARIABLES AND THEORY IMPORTS ARE snake_case. Sorts and models
  `PascalCase`; consts `SCREAMING_CASE` (`ZERO_NAT`) — EXCEPT the named
  mathematical constants `pi`, `e`, `i` (circle constant, Euler's number,
  imaginary unit), written **lowercase** because their conventional notation is
  lowercase (`i*i = neg(one)`); the abstract group-identity `E` is a different
  constant and stays uppercase; opers/preds `camelCase` (`lessThan`,
  `addIntPoly`), never one letter (`succ` not `S`); axioms/theorems `camelCase` spelled
  out (`addZeroLeft`, not `addZ`; `addIsCommutative`, not `addComm`);
  equation-shaped names encode the argument position (`addZeroLeft` =
  `add(ZERO,b)=b`, `addZeroRight` = `add(n,ZERO)=n`); variables `snake_case`,
  one letter only for conventional scalars (`a,b,m,n` Nat; `i,j,k` indices). A
  theory's element-domain sort (the underlying individuals it quantifies over —
  set members, function points, relation relata) is preferably **`Element`**, not
  the structure's own sort (`Set`/`Group`/`Int` stay themselves); older
  `Universe` spellings are reconciled, don't retrofit.
- **Proof variables**: no shadowing (checker-enforced); when generalizing a
  statement binder, reuse the statement's own binder name; induction variable is
  `k`; re-fixing a conceptual var in a disjoint subproof appends an index
  (`a`, `a2`). No infix minus — ever (`sub(a, b)`).
- **SINGLE-LETTER BINDERS ARE RESERVED BY SORT.** A one-letter name is a claim
  about what the thing IS, so it is only available for the conventional reading
  below. Anything else takes a meaningful `snake_case` word — `tilt_base`,
  `quotient_func`, `divisor_leading` — never an arbitrary spare letter.

  | letters | what they may denote |
  |---|---|
  | `a`, `b`, (`c`) | elements of an abstract structure — group, ring, field |
  | `m`, `n` | generic naturals or integers |
  | `i`, `j`, `k` | naturals used for INDEXING (`k` also the induction variable) |
  | `x`, `y` | reals — and `z` ONLY in a genuinely 3-dimensional setting, `w` ONLY in a 4-dimensional one |
  | `z`, `w` | complex numbers |
  | `p`, `q` | PRIME integers — or the integer numerator/denominator pair of a quotient `p/q` |
  | `f`, `g`, `h` | generic functions |

  The reservations collide on purpose, and that is the point: `z` reads as
  "complex number" to any reader, so spending it on a real is a false signal
  unless the third coordinate is really what it is. `p` reads as "prime", so a
  `p: Fn` is actively misleading — it is not a spare letter for a function. Both
  of `p`'s readings are integer-shaped (a prime, or a quotient's numerator), so
  neither licenses it at a function or a real sort.

  **The table is a CLOSED LIST. Everything else trends toward longer names.** A
  letter not above is not "available"; a binder outside those readings gets a
  word that says what it is. When in doubt, longer. (A fuller variable-naming
  scheme is still to be settled — until then, err verbose and don't reach for a
  spare letter.)
- **Defining a symbol**: prefer a DEFINITION BLOCK (`pred p(x: T):` / `oper f(a:
  T) => U:` followed by its clauses) over declaring the symbol and writing a
  separately-named axiom. Same meaning, but the reader sees at the declaration
  what the symbol MEANS, `--axioms` reports it as a definition rather than as an
  assumption to weigh, and you do not invent a name like `pDef`. Keep the long
  form when the axiom genuinely IS an assumption about a primitive — `add` in a
  ring is constrained by its axioms, not defined by them. Use `define` only for
  an abbreviation you never need to cite, model-map, or name.
- **Imports**: name an import after its file's BASENAME, `-` written `_`
  (`std/real/sequence/series.b4m` → `series`, `std/real/heine-borel.b4m` →
  `heine_borel`). A namespace shares a declaration space with every symbol, so
  where the basename collides with a symbol or another import, prefix the parent
  directory (`function_invertible`), and only then more of the path. Alias a name
  used more than once, qualify inline (`peano.mulSuccLeft`) for a single use.
  Prefer `by arithmetic(<module>)` in files layered above the primitives. The
  polynomial files are the one fixed exception: they import as `int_poly`,
  `rat_poly`, `real_poly`, `cplx_poly`, `field_poly`, `ring_poly`, `mod_n_poly`.
- **Bare names in a subsidiary file.** A file under a domain (`real/bolzano`,
  `real/exp/…`) writes that domain's operations bare: `add`, not `addReal`. A
  file that CREATES a new sort gives the new sort the bare name and suffixes the
  domain's — `real/polynomial` defines `add` on polynomials, so `Real`'s is
  `addReal`.
- **The number carriers are `Nat`, `Int`, `Rat`, `Real`, `Complex`** — words,
  never `N`/`Z`/`Q`/`R`/`C`.
- **THE SUBSCRIPT RULE: a symbol specialized to a structure is its head word,
  then the structure's SORT** — as notation writes 0_R, +_ℕ, <_ℝ. The suffix is
  the sort's own name (SCREAMING on a constant, Pascal-joined on camelCase), so
  it is never a choice: `ZERO_NAT`, `ZERO_A`, `ONE_RING`, `ZERO_RAT_POLY`,
  `addNat`, `lessThanReal`, `addIntPoly`, `coeffRatPoly` — never
  `NAT_ZERO`/`natAdd`/`QZEROP`/`qcoeff`. An operation takes the sort it is
  defined over; a file that owns the sort writes the bare name; a fact name
  inherits its subject's spelling (`addRatPolyIsAssociative`). ℤ_n and ℝⁿ keep
  their conventional `Zn` and `Rn` — never `IntN`/`RealN` — so their suffix is
  `Zn`/`ZN` (`addZnPoly`, `ONE_ZN`).
- A one-letter SORT is reserved for several
  abstract structures side by side — the two sides of a homomorphism or
  isomorphism (`G`, `H`, `K`; `R` → `S`). A file about ONE structure names its
  sort after the structure (`Ring`, `Field`, `Group`) and keeps the name it
  inherits rather than renaming it to a letter.
- **Aliasing a name two theories both use** (`lessThan`, `add`, `ZERO`): the
  file's OWN SUBJECT takes the primary (bare) name and the visitor gets the
  subscript — `std/real/units.b4m` is about ℝ, so `add` is ℝ's and Peano's is
  `addNat` (`lessThanNat`, `ZERO_NAT`, `mulRat`) — never a bare letter: the corpus drifted into `NZERO`, `nadd`,
  `nmul` AND `lessThanNat` for the one idea, and a one-letter prefix breaks
  the full-word naming rule above. But never prefix a name NOTHING competes
  for — `lessThanNat` in a permutation file guarded against a `lessThan`
  that does not exist (permutations have no order), reading as a collision
  where there is none. Check first: if no local declaration claims the bare
  name, take it. A file whose aliases disagree about their own subject (`ZERO`
  and `add` from mod-n beside a bare Peano `lessThan`) is the real smell.
- **Layout**: three lines per step — `@label |`, then the formula, then
  `[by …]`, formula/justification indented two spaces under the label; two-space
  indent per block depth; blank line between phases; `2b4m fmt` normalizes
  whitespace only (never names).
