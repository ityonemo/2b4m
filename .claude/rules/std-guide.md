---
paths:
  - "std/**/*.b4m"
---

# Writing the standard library (`std/*.b4m`)

`std/` is reusable production infrastructure, not pedagogy. The demonstrative spellings
live in `examples/` and the `aata/*.md` transliterations; here the goal is the shortest
kernel-checked proof and a vocabulary a caller can trust. `agents/style-guide.md` governs labels, names
and model mappings corpus-wide, and `design/conventions.md` layout and the rest. This file is
what is specific to `std/`.

## NO HISTORY IN FILE TEXT — the other hard rule

**A `.b4m` file documents WHAT IS, never what happened.** Comments, headers and labels describe
the mathematics and the decisions a reader needs in order to use or extend the file. They do
NOT narrate the corpus's past. This is absolute: there is no instance where session history
belongs in `std/`.

**PROHIBITED in any `.b4m` file** — header, inline comment, or label:

- what a previous version did, or that there was one: "this used to be an axiom", "previously
  adjoined", "the old route needed", "formerly `cpowc`", "now that X landed"
- what was tried and abandoned: "an earlier attempt", "the first diagnosis was wrong",
  "two inductions failed before this shape"
- findings as narrative: "measured 2026-12-04", "confirmed by probe", "I had assumed X",
  "turned out to be", "it was discovered that"
- session or process residue: dates, commit hashes, "the user said", counts of how many
  attempts something took, who decided what and when
- a defect's biography. State the live constraint; say nothing about how it was found.

**WHERE EACH THING GOES INSTEAD:**

| what you want to record | where it belongs |
|---|---|
| why a decision was made, for the next reader of the diff | the COMMIT MESSAGE |
| a live defect, gap, or trap that will bite again | `PAINPOINTS.md` |
| a ruling, preference, or architectural decision to carry forward | memory |
| a planned-but-unbuilt route | the relevant plan doc, or `PAINPOINTS.md` |
| what a file assumes, provides, and requires of a caller | the file HEADER |

**THE TEST, applied to every comment line you write in `std/`:** would this sentence still be
worth reading in five years, to someone who has never seen the change that produced it? If it
only makes sense as a report of recent work, it does not go in the file. A header earns its
length by telling a reader what they must know to USE the file — the guards it carries, the
obligations it owes, what is deliberately absent and why that is a mathematical fact rather
than a to-do.

**The one legitimate forward-looking remark** is a stated limitation of the CURRENT content,
phrased as a property rather than a plan: "these identities do not determine `exp`, so growth
facts do not follow from them" is about the mathematics and belongs. "These are axioms until
the series construction lands" is a progress report and does not.

## NO TOTALIZATION — the hard rule

**A `std` `oper` that invents a value where the mathematics has none is forbidden.**
Declare the guard on the DECLARATION, with `requires`, so every application owes the
obligation at the call site:

```2b4m
oper div(a: Int, b: Int) => Int requires lessThan(ZERO, b)
oper recip(a: Field) => Field requires nonzero(a)
oper sqrt(x: Real) => Real requires lessOrEqual(ZERO, x)
oper inverse(f: Fn) => Fn requires invertible(f)
```

THE RULE IS ABOUT `oper`s, and that scope is the point rather than a loophole: `requires` is
an `oper`'s mechanism, so this is where a guard can be attached and therefore where the rule
bites. A theory that puts the obligation somewhere else — in a primitive SORT, or by stating
the thing as a RELATION — is making an architectural choice under the rule, not evading it;
both routes appear below.

**Why it is a safety property and not a style preference** (user, 2026-11-03): this software
may be used to verify software. Take pitot averages, let the sample count be zero, and a
TOTAL reciprocal divides by it — the proof discharges, the junk value propagates, and the
formal artifact flags nothing. You can crash an airplane with verified code. A guarded
operation turns "prove the count is nonzero" into an obligation where the division happens.

**THE ONE EXCEPTION is a convention that belongs to THAT operation** (user, 2026-12-27): an
`oper` or `pred` may be total where mathematicians themselves write the total value for this
very operation — `0! = 1`, `gcd(0, 0) = 0`, the empty sum and product. The test is the
literature on this operation, not convenience: a value that exists only so a total sort, a
graph or a lemma's hypothesis has something to say off the domain is invented, and no comment
excuses it. State the fact on the domain instead (a guarded operation, or an existence theorem
that constrains only the domain).
The one admitted construct is a graph built INSIDE A PROOF to extend a map to the total `Fn` that `hasSize` is defined through (`anInjectiveMapOntoASubobjectPreservesTheSize` in `std/peano/sized.b4m`): the bijection of a size is a function of the whole universe, so its off-image value exists, and no exported statement reads it. The header states the reason; every other graph for a total sort is still invented.

**The guarded-AXIOM dodge is the same violation.** A total `oper recip` plus
`axiom recipMulLeft: a != ZERO -> mul(recip(a), a) = ONE` makes `recip(ZERO)` unusable in a
proof but still WRITABLE in a statement, so a term can still mean nothing. **And there are no
"documented partial" exemptions** — a local alias to an unguarded operation is totalization
wearing a comment.

**PUTTING THE OBLIGATION IN THE SORT.** A primitive sort has no `requires` to carry, so a
theory can satisfy the rule by construction instead. `std/function.b4m` does this: `Fn` is
primitive and 2b4m's "from" sort is always an inverse image, so `apply` is total at every
argument with nothing invented. The obligation moves to whoever defines the `Fn`, who may have
to spell a complicated sort — that is the cost, and its header states it.

**THE TEST: does mathematics already have a universally accepted value there?** If it does,
the total operation is admissible — `0! = 1`, `gcd(0, 0) = 0`. If it does not, asserting one
is junk: `sub(0, 5)` on ℕ and `recip(0)` have no defensible value, so a total `sub` or `recip`
invents mathematics rather than recording it.

"Universally accepted" means the literature agrees, not that a value is convenient or that
one source picks it. `gcd(0, 0) = 0` qualifies because the standard definition is
ORDER-THEORETIC — greatest in the DIVISIBILITY order — under which it needs no special case,
and Bourbaki/Lang/Dummit–Foote, Knuth (TAOCP §4.5.2, explicitly), Concrete Mathematics and
every CAS agree. `0! = 1` qualifies because the empty product is 1 everywhere. When in doubt,
JUDGE it against sources rather than assuming — that judgement is what settled `gcd`.

An operation total and correct on its whole domain is likewise fine and needs no test:
`sub` on ℤ, `prev` on ℤ/ℚ/ℝ.

**A trap, paid for:**

- **A GUARD IS OWED PER SPELLING, not per value.** `factorial(add(n, g))`,
  `factorial(add(n, succ(g)))` and `factorial(succ(add(n, g)))` are one index written three
  ways, and each written form owes its own discharge — the obligation is matched on the TERM,
  so provably-equal spellings are separate debts. An induction whose step rewrites an index
  therefore needs a discharge for every shape the index takes along the way, which is why they
  are derived in a block together rather than one at a time as each error appears.
- **A `macro` whose body calls a guarded operation propagates the guard to EVERY use site.**
  `macro abs(z) = sqrt(normSq(z))` re-raised `0 <= normSq(z)` at all 84 uses. If the defined
  symbol is itself TOTAL, convert it to an `oper` with a definition so the obligation is
  met ONCE.

When a guarded operation cannot satisfy an existing interface, **restate the thing as a
RELATION** — do not totalize the function. `std/integer/family-gcd.b4m`'s `isFamilyGcd` is
built that way precisely because a gcd fold would need a total `gcd`.

## How names are picked

**The rule.** In `std/<theory>/*` or `std/<theory>.b4m`, THAT theory owns the unmodified
const and operator names. A visiting theory's symbol takes its SORT as a **subscript
suffix** (`agents/style-guide.md`, "the subscript rule") — never a bare letter:

```2b4m
// in std/integer/embedding.b4m — ℤ is the theory, ℕ is visiting
const ZERO      = integer.ZERO        oper add     = integer.add
const ZERO_NAT  = peano.ZERO          oper addNat  = peano.add
```

The suffix is the sort's own name — `Nat`, `Int`, `Rat`, `Real`, `Complex`, `Zn` —
Pascal-joined on an operation or predicate (`addNat`, `lessThanReal`) and SCREAMING on a
constant (`ZERO_NAT`, `ONE_COMPLEX`).

The corpus drifted into `NZERO`, `nadd`, `imul`, `rless_than` and more — about 4770 uses,
cleared over eight commits ending `1009499`, plus ~1300 more in the words that sweep missed
(`IONE`, `isub`, `ineg`, `iprev`, `RONE`, `rneg`, `rrecip`, `CONE`, `crecip`, `NONE`,
`NTWO`, `ITWO`, `nsub`, `zadd`, `zneg`) — because a one-letter prefix also breaks the
full-word naming rule.

**In `aata/`, follow the names the book uses.** Judson writes ℤ_n, so the ℤ_n visitor prefix
there is `zn_`/`ZN_` (matching the `ZN_ZERO` already in `4.1-cyclic-subgroups-exercises.md`),
not the import's module name. A prefix taken from the surrounding file's own convention beats
one derived from a path.

**Two exceptions, both discovered by auditing rather than assumed:**

- **A file about a DERIVED structure lets that structure own the bare names.** The mod-n
  family lives in `std/integer/` but is about ℤ_n, so `mod_n.ZERO` is bare and ℤ takes
  `ZERO_INT`.
- **A POLYNOMIAL file creates a new sort, and that sort owns the bare names.** In
  `std/integer/polynomial.b4m`, `ZERO` and `add` are the polynomials'; the coefficients' and the
  indices' take their suffix (`ZERO_INT`, `addNat`). The directory records WHICH COEFFICIENTS, not
  the subject.

**Never prefix a name nothing competes for.** `lessThanNat` in a permutation file guards
against a `lessThan` that does not exist (permutations have no order) and reads as a
collision where there is none. Check first: if no local declaration claims the bare name
and no other name of its sort is suffixed in the file, take it. A sort is suffixed as a whole: once one
of its names must take the suffix, all of them do, constants and predicates included (`mulInt` brings
`ONE_INT`).

**A file whose aliases disagree about their own subject is the real smell** — ℂ owning bare
`ZERO` and `mul` while its own addition is `cadd` was a genuine inconsistency in
`std/complex/polar.b4m`, not a convention.

**Renaming mechanics that bite:**

- **A rename must never touch a QUALIFIED name.** `integer.succ` is the SOURCE theory's name
  and is not yours to respell — rewriting alias right-hand sides broke three files mid-pass.
  Same class as a model block's LEFT-HAND keys, where a regex sweep once rewrote
  `sequence.ZERO` → `sequence.NAT_ZERO` and broke the block. A qualified name moves ONLY when
  its source is in the same rename set.
- **Order matters.** Vacate the outgoing bare names BEFORE the incoming ones arrive, or they
  collide mid-rename.
- **A comment that quotes a name being renamed cannot survive the rename.** One said "the
  spelling is the style guide's, not `NZERO`" and the sweep inverted its meaning.
- Keep theorem counts IDENTICAL across a naming commit — that is the signal it carried no
  mathematics. `check std --library` and `check aata` both report them.

## Exponents: `power`, `pow`, `exp` are THREE OPERATIONS, not three spellings

Settled by the user 2026-12-04, after the corpus had drifted into six spellings (`pow`,
`ipow`, `rpower`, `cpow`, `cpowc`, `power`) for what are really three distinct notions.

| name | exponent | domain | how it is defined |
|---|---|---|---|
| `power` | `Nat` or `Int` | total for `Nat`; `x != 0` for `Int` | ITERATION — recursion on the exponent (`Nat`), or three axioms zero/succ/prev (`Int`, where two-directional recursion has no honest termination story) |
| `pow` | `Real` or `Complex` | `0 < base` | ANALYTIC — `e^(b · log a)` |
| `exp` | — | total | `e^x` |

**The guards are the mathematics, not caution.** `power` reaches negative and zero bases
(`(-2)^3 = -8`, `0^3 = 0`, `0^0 = 1`); `pow` cannot, because a non-integer exponent of a
negative base has no canonical value — in ℂ it needs a branch of the log and no branch is
canonical, and even where a real root exists (`(-8)^(1/3) = -2`) it DISAGREES with the
principal complex one. Conversely `pow` reaches non-integer exponents, which `power` cannot.
Neither subsumes the other; both extend a common overlap.

**`pow` is NOT widened to `0 <= base`.** `0^b = 0` for `b > 0` is universally accepted, so a
total `pow` there would be admissible under the no-totalization test — but `e^(b · log 0)`
cannot produce it, so it would need a second clause, and then every downstream fact carries a
case split. Monotonicity in the exponent is simply false at base 0. The zero base is
`power`'s job; a caller who needs `0^b` case-splits where it knows the branch, as with `sub`
on ℕ and `recip`.

**Both bridges BETWEEN the operations are BUILT**, in `std/real/exp.b4m`:
`theAnalyticPowerAgreesWithIteration` is `pow(a, toReal(n)) = power(a, n)` for `0 < a`, and
`anAnalyticPowerOfEulersNumberIsTheExponential` is `pow(e, x) = exp(x)`. A proof CAN move
between `pow` and `power` — at a `Nat` exponent embedded with `toReal`, and only there.

**The slip to watch for.** `exp` is what most libraries call `e^x` and `pow` is what most call
iteration, so the names are convention-matching in isolation but the pair invites crossing.
The SORT SIGNATURE is the guard: a `Nat`/`Int` exponent means `power`, a `Real`/`Complex` one
means `pow`, and writing the wrong one is a type error rather than a silent rebind — except
where a bare numeral could satisfy either, which is the one place to read twice.

## Aliasing, not re-declaring

**A MODEL MAPS SPELLINGS — NAME THE ROOT.** A `model` block maps the `(namespace, name)`
pairs it writes; an alias follows the name it aliases, and nothing else moves. So a block that
models `group` names `group.Group`, `group.op`, `group.opIsAssociative` — not `group_power.Group` or
`subgroup.grpAssoc`, which move only that spelling and leave `group.b4m`'s own proofs, re-proved
under the model, at `Group`. Naming an alias ALONE is the two-roles trick: one
entity under two spellings in a source file, a model moving one of them (`std/real/exp.b4m`'s
value role versus its magnitude role). Reach for it only when that is what you mean.

**A MODEL SOURCE'S DEFINITION BLOCK CANNOT BE AN ALIAS.** Where a carrier discharges a symbol
arm-for-arm with `<-` (the definitional-discharge form), the source must hold a real definition
block: an alias is a symbol with no clauses, and there is nothing for `<-` to pair against —
`'X' is a symbol with no definition clauses, so there is nothing to discharge — map it with
`:`, not `<-``. Switching to `:` does not rescue it, because the transferred facts that prove
themselves `[by definition(N) X]` need exactly the clause correspondence that `<-` was
supplying.

So a definition block duplicated across model-source layers is FORCED, not sloppiness, and the
alias-not-redeclare rule below does not reach it. `monus` is the worked case: byte-identical in
`std/ring/polynomial.b4m` and `std/field/polynomial.b4m`, because three carriers
(`real`/`rational`/`complex` polynomial) discharge it arm-for-arm from each. Collapsing them
means redesigning those model blocks, not editing a declaration.

That is distinct from the same operation living in the theory that OWNS it, for consumers who
want the function rather than the model machinery — `std/peano/monus.b4m` holds `monus`
for ℕ's own arithmetic, and a caller with no model in sight should reach for that one.
Its laws that need no recursion are proved once in `std/monoid/monus.b4m`, for any ordered commutative
monoid with a monus, and ℕ reads them off.



**ALIAS what exists; declare bare only what is NEW.** 47 files declare a bare `sort X`
(61 declarations as of 2026-11-05). Most are legitimate — a root theory with nothing above it
(`peano`, `set`, `integer`, `real`, `group`, `function`, `field`, `ring`), a schema's opaque
parameter (`G`, `H`, `Value`), or a genuinely new sort (the `Seq`/`Poly`/`Quot` families).
What is NOT legitimate is re-declaring a sort another theory already owns:
`std/group/subgroup.b4m` used to declare its own abstract parent group and re-prove seven group
theorems verbatim, and aliasing `group.Group` instead removed 255 lines.

**Verify a dependency cycle before claiming one.** The subgroup/group "inversion" was
defended as cycle-avoidance; the cycle did not exist.

A FACT re-export is always `fact T = X.t`, whatever the target's kind — `axiom T = X.t` and
`theorem T = X.t` are hard errors. And an UNCITED `fact` alias is never resolved, so it
proves nothing; if the point is to verify something, write a theorem with a one-line import
proof.

## File boundaries

Split or merge by **CATEGORY and honest import names**, never by dependency weight — lazy
imports make over-importing free, so eval cost is not the criterion. Each file is one clean
concept.

The counter-example worth knowing: divisibility, the division algorithm, and gcd/Bézout were
initially three files per number system, then merged into ONE number-theory unit each
(`std/peano/divides.b4m`, `std/integer/divides.b4m`) by user re-decision. The module alias is
`peano_divides` / `int_divides`; **bare `divides` is ALWAYS the divisibility PREDICATE**,
never the module.

## Proof style

**Shortest kernel-checked proof.** Collapse hand rewrite/elimination ladders with accelerated
tactics wherever they verify AND kernel-check — `simplify` for recursion-unfold ladders,
`arithmetic` for linear ℕ/ℤ facts, `polynomial` for nonlinear identities. Zero trust cost
when the certificate is emitted. (`aata/` has the opposite rule: do not accelerate a step
Judson spells out.)

**`--library` means every axiom must be exercised.** `check std --library` fails on an axiom
declared under `std/` that no theorem there rests on, which is why 14 theories carry a
`<namespace>/examples.b4m` whose only job is to use their own axioms. If you add an axiom,
add the example that uses it. The same holds for a `model`: one nothing cites was never built, so
`--library` fails on it; add an `exercise` to `<theory>/examples.b4m` that transfers a theorem
through it (`[using model(file.Model) src.thm]`). Likewise a theorem-schema: its body is
checked only at an instance, so `--library` fails on one nothing instantiates; add an `exercise`
that instantiates it.

**Some uncited theorems are load-bearing.** A per-carrier interface file (`std/complex/polynomial.b4m`,
`std/ring/isomorphism.b4m`) restates a generic theory's laws at its carrier, and those theorems are
the only consumers of the carrier's own axioms and definition clauses; nothing cites them, by design.
Declare such a theorem an `exercise`, which no citation query lists. Before deleting anything a
citation query calls unreached, run BOTH `check std --library` (an orphaned axiom or clause) and
`zig build test` (a citer under `tests/`, outside every std-scoped query).

**One hole anywhere under `std/` poisons the whole gate** — it forces the sweep into
`--draft` and blinds it to every other file. Keep hole-bearing scaffolds outside `std/` and
move them in once filled.

## Before writing a new theorem: look for it

**At 2377 theorems across 151 files, nobody holds the inventory.** 90 lines of a
`powerSequenceExists` were written before discovering `std/group/counting.b4m`'s
`powersAreListed` was exactly that theorem, already proved — a grep on the chosen name found
nothing because the existing one is named differently.

**Search by the distinctive TERM, not a guessed name** (`exists v: Seq; … at(v, i) = power(…)`),
and use the `2b4m-query` tooling rather than grep for anything shape-related.

## Before porting a proof down a layer: survey it

**Ask `check --axioms <file> <theorem>` whether the proof is generic.** What a proof cites settles
it; the statement's vocabulary does not. A statement over `coeffRatPoly` and `rational.mul` looks
ℚ-specific and may rest on nothing but ring axioms. A proof that is already a transfer says so
with a `— by transfer through M` line, since its axiom list reads like a local proof's.

**Survey the dependency chain, not only the axiom list.** A proof can rest on generic axioms and
still sit on helpers that were never ported: `negationPreservesTheDegree` read as generic, and
porting it meant first porting a 75-line helper the axiom list never mentions.

**Grep the whole layer below, not the file you expect.** Generic lemmas already lived in
`std/ring/polynomial/leading.b4m` when a survey covered only `polynomial.b4m` and
`monomial.b4m`. Re-check immediately before acting, because your own work in the meantime can
change the count.

**When adding a directional lemma, add both directions.** A layer built to satisfy one consumer
gets that consumer's handedness, and the other forms stay unwritten until something blocks:
`std/ring.b4m` once had no `neg(ZERO) = ZERO`, so it had no nonzero-negation fact either.
