---
paths:
  - "**/*.b4m"
  - "aata/**/*.md"
  - "examples/**/*.md"
---

# Writing 2b4m proofs — labels, naming and model mappings

This file is canonical for proof labels, names, variables and model mappings.
`design/conventions.md` covers the rest: file layout, comments, binder order, left-handed
axioms. When writing or reviewing a `.b4m` proof (or a ```2b4m block in a literate `.md`),
hold these in mind.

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
| concluding step of a NESTED subproof block | `@conclusion-<what-it-concludes>` (`@conclusion-add-left-swaps`, `@conclusion-two-divides-p`) — the `@conclusion-` prefix marks a subproof's final step; the suffix says what it proved (NOT the bare `@conclusion-inner`). EXCEPTION: a step with a label of its own below (a `generalize` closer `@discharge-<var>`, a `discharge` export `@<cond>-implies-<result>`, a restatement `@inductive-hypothesis`) keeps that label even when it is the last step of its block; `@conclusion-` is for the other final steps of a nested block; the proof's own last step is always `@conclusion`, whatever step it is |
| `P(ZERO)` base premise | `@base-case` |
| base needing its own subproof | `@base-case-proof` (export → `@base-case`) |
| fix-block deriving the successor case | `@induction-step` |
| assume-block introducing `P(k)` | `@given-inductive-hypothesis` |
| restatement of `P(k)` inside it | `@inductive-hypothesis` |
| implication at fixed `k` | `@induction-step-at-k` |
| generalized step premise | `@induction-step-for-all-k` |
| fix-block generalizing a statement binder | `@generalize-<var>` (NOT `@gen-a`) |
| `generalize` closing such a block | `@discharge-<var>` (NOT `@close-a`, and NOT `@for-all-<var>` which just echoes the formula; it keeps this label when it is also the last step of its enclosing NESTED block, where `@discharge-<var>` takes the place of `@conclusion-<what>`; the last step of the whole proof is `@conclusion`) |
| `apply_at` specializing a lemma | `@specialized-<to-what>` / `@<fact>-at-<args>` |
| assume-block (hypothesis intro) | `@given-<content>` (`@given-b-nonzero`) |
| `discharge` export | `@<cond>-implies-<result>` |
| existential feeding an unpack | `@<thing>-exists` (`@gap-exists`) |
| unpack-block naming a witness | `@with-<role>-<var>` (`@with-quotient-j`); fallback `@with-witness-<var>` |
| case / common_conclusion arms | `@when-<condition>` (`@when-zero`, `@when-successor`) |
| a flipped equation (`[by symmetry x]`) | `@<content>-flipped` |
| a label naming a variable | spelled with the variable's exact name, underscores as hyphens, capitals kept (`A`, `UnionOfChain`): `@generalize-<var>`, `@discharge-<var>` and `@with-<role>-<var>` end in the variable they name (`fix second_i` is `@generalize-second-i`); a variable fixed or unpacked twice in one proof takes a role name (`second_i`, `later_index`), never a digit suffix, and an unpack witness never repeats a name bound earlier in the declaration, except the binder of the `exists` step that feeds that unpack, which the witness names |
| a base case with steps of its own | a block labelled `@base-case-proof` that exports `@base-case`, including an unpack or assume block that feeds it |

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

## Naming

### Casing

| kind | case | example |
|---|---|---|
| sorts, models | PascalCase | `Nat`, `RatPoly`, `HSubGroup` |
| constants | SCREAMING_CASE | `ZERO`, `ONE_NAT`, `ZERO_RAT_POLY`, `EMPTY_SET` |
| operations, predicates | camelCase | `lessThan`, `isPrime` |
| axioms, theorems, lemmas, exercises, facts | camelCase | `addIsCommutative` |
| proof labels | kebab-case; a segment that spells an actual identifier (a variable, theorem, operation or constant in scope) keeps that identifier's casing | `@induction-step`, `@with-chain-ideal-ProductIdeal`, `@lessThanIrreflexive-at-x` |
| variables | snake_case; sets and the threshold `N` capitalized | `high_word`, `A`, `N` |
| theory imports | snake_case | `heine_borel`, `rat_poly` |

Only variables and theory imports are snake_case; set variables and the threshold `N` are capitalized.

Every constant is SCREAMING_CASE. The exceptions are `pi`, `e` and `i`.

A single-letter operation takes a descriptive name, even where the letter is standard
notation: `lFunction`, not `L`.

A parameter that stands for an operation, predicate or schema is never one letter: `succ`, not `S`;
`prop(Nat)`, not `P`. An ordinary typed argument (`A: PointSet`, `a: Point`) is a variable and takes the
letters of the variables table. The group identity `E` is a constant like any other, and is not the `e` of the exceptions.

### Model names

A model is named as the sentence it asserts, with sorts spelled as they are (`Complex`,
`RatPoly`, `CStar`), so that a grep for a sort finds its models.

- `<X>IsA<Y>` when `X` is one specific sort, or a placeholder sort such as `H`:
  `RealIsAnOrderedCommutativeField`, `HIsAGroup`.
- `A<X>IsA<Y>` for any one of a kind: `AComplexSequenceIsASequence`.
- A plural sort takes `Are`: `NonNegIntsAreNat`, `IntRatsAreInt`.
- When `Y` is one specific sort it takes no article: `NonNegIntsAreNat`.
- `<X>Is<attribute>ed` (or `-able`, `-ive`) when the structure is a property:
  `FieldIsOrdered`, `PolyIsAccessed`.
- `<X>Has<things>` when the model gives `X` an operation and its laws: `RealHasPowers`,
  `ZnHasPowers`.

### Number carriers

The carriers are `Nat`, `Int`, `Rat`, `Real` and `Complex`, never `N`, `Z`, `Q`, `R`, `C`.

ℤ_n and ℝⁿ keep `Zn` and `Rn`, never `IntN` or `RealN`. ℤⁿ, if it arrives, is also `ZN`;
the clash with ℤ_n is settled then (`Z_SUB_N` for ℤ_n is the likely split).

### Sort names

A sort name is a noun phrase that ends in the noun saying what its elements are.

- **A word that narrows the noun goes in front:** `ZnUnits`, `HQuot`. The narrowing word may
  be a carrier or a structure.
- **A specification of a generic sort is a prefix:** `CommutativeRing`, `OrderedField`,
  `OrderedRing`. It does not narrow an existing sort; it says which kind of structure the
  sort is.
- **A carved-out sort (`sort X = Parent where …`) ends in its parent, pluralized:**
  `NonNegInts`, `IntRats`, `NatReals`, `RatReals`, `InvertibleFns`, `FiniteSupportPerms`,
  `NotMinusOneReals`, `HElements`. Every other sort is singular. The exception is `SubGroup`,
  the elements of a subgroup, since `SubGroups` would read as many subgroups. The other exception is the fixed-length vector sort: `Vec where len = N` is `VecN`, the bag sort followed by the name of its length constant (`VecN`, `VecM`; a template file `vec-n.b4m` is imported as `vec_n`).
- **The abstract sort a generic theory is stated over is `Sort`**, to be modeled onto a
  consumer's own: `accessed.Sort`, `sized.Sort`, `indexed.Sort`, `counted.Sort`,
  `ordering.Sort`.
- **A thing made of something is named after it, then what it is:** `RatPoly`, `RealSeq`,
  `ZnPair`.
- **A specialization keeps its parent's names.** A theory that is its parent under an extra
  assumption, or with two of the parent's sorts identified, invents no vocabulary for what the
  parent already names. `std/group/abelian.b4m` speaks of `Group` and `op`.
  `std/relation/homogeneous.b4m` models the two-sorted `std/relation.b4m` onto one sort, so it
  must declare sorts of its own, and it gives them the parent's names: `Pair` and `Relation`,
  with `pair`, `fst`, `snd`, `inRelation`, `relates` and the parent's fact names, so that its
  model reads `pair.Pair: Pair`. The made-of rule and the plural of a carved-out sort do not
  apply to a sort named this way. A new name is for what the specialization adds
  (`opIsCommutative`, `reflexive`), and for nothing else unless the new word is truly needed
  and precedented in the mathematical literature.
- **Notation stays as written**, after the carrier: `Zn`, `Rn`, `RStar`, `QStar`, `CStar`,
  `FStar`.
- **The individuals a theory quantifies over are `Element`**: set members, function points, relation
  relata, as in `std/element.b4m`. A structure keeps its own name (`Set`, `Group`, `Int`).

### Predicate names

A predicate reads as a statement about its first argument, and is generally `isX`, `hasX` or
`inX`:

- `isX` or `isAX`: `isNotMinusOne`, `isAGcd`, `isContinuousAt`.
- `hasX`: `hasCount`, `hasUnboundedPeaks`.
- `inX` for membership: `inKernel`, `inRelation`.
- A very well known word stays bare: `nonzero`, `nonneg`, `injective`, `reflexive`,
  `lessThan`, `member`, `converges`.
- With three or four parameters the name typically has an active verb (`straddles`,
  `coversInterval`, `tracesAlong`); `is`, `has` and `in` are fine too.
- A strange name generally belongs to a predicate used in one file (`cosIsPositiveUpTo`):
  its oddness is the sign not to use it elsewhere.

### Abbreviations

Names are spelled out: `diagonalUpTo`, `leftMultiplication`, `opIsAssociative`. A short form
stays where it is the established name of the thing: the carriers, `Fn`, `Seq`, `Perm`, `Poly`, `Quot`, `op`.

### One-letter sorts

A one-letter sort is reserved for several abstract structures side by side, as in the two
sides of a homomorphism or isomorphism (`G`, `H`; `A` → `B`). A file about one structure
names its sort after the structure (`Ring`, `Field`, `Group`), and this includes a file
about one structure and its quotients.
It keeps the name it inherits rather than renaming it to a letter.

The letters follow the literature's pairs:

| letters | the structures |
|---|---|
| `G`, `H` | two groups, the source and target of a homomorphism; a third is `K` |
| `A`, `B` | two rings, the source and target of a homomorphism; a third is `C` |
| `M`, `N` | two modules over one scalar ring; a third is `P`, and the target of a bilinear map is `X` |
| `L`, `K` | a field and a field embedded in it by an injective ring map, the extension L/K; a field between them is `M` |

The table is not closed: any other pair that is common, well accepted and conventional in the
literature for the structures at hand (`E`, `F` for an extension E/F; `V`, `W` for two vector
spaces) is accepted the same way.

Each such sort is DECLARED in the file and modelled onto its theory (`GIsAGroup`, `HIsAGroup`),
never an alias of the modelled theory's own sort: a model maps a root sort to one target, so
two roles that share a root cannot be sent to two places.

Exception: a pair that a lower theory already DECLARES (the extension pair of the polynomial map
theory, `A`, `B` with `phi`, is the pair `K`, `L` with `embed` of the degree theory) is aliased from
that theory (`sort K = map.A`, `sort L = map.B`) instead of declared a second time with a model
between them: one pair, one copy of the axioms stated over it, and no model to carry the
obligations. The alias is for the pair as a whole; a file that needs two roles of one root still
declares them.

### The subscript rule

A symbol specialized to a structure is its head word followed by the structure's sort, the
way notation writes 0_R, +_ℕ and <_ℝ. The suffix is the sort's own name, so there is
nothing to choose, with one exception: the suffix for `Group` is `Grp` (`opGrp`, `ONE_GRP`).
It applies to every symbol:

- constants: `ZERO_NAT`, `ONE_RING`, `ZERO_A`, `ZERO_RAT_POLY`
- operations and predicates: `addNat`, `lessThanReal`, `coeffRatPoly`
- facts, which follow their subject's spelling: `addRatPolyIsAssociative`

An operation's sort is the one it is defined over, meaning its principal argument. For a
container that is the container's sort: `atRealSeq`, not `atReal`.

The structure never comes first and is never shortened to a letter: not `NAT_ZERO`, `natAdd`, `NZERO` or
`nadd`. ℤ_n's suffix is `Zn` (`addZnPoly`, `ONE_ZN`).

### Bare names

A file writes its own subject's symbols bare.

- A file under a domain uses that domain's names unsuffixed: `add`, not `addReal`, in
  `std/real/bolzano-weierstrass.b4m` or `std/real/exp/analytic.b4m`.
- A file that creates a new sort gives the new sort the bare name and suffixes the
  domain's: `std/real/polynomial.b4m` defines `add` on polynomials, so `Real`'s is
  `addReal`.
- A name nothing competes for is never suffixed, unless its sort is already suffixed in this file (next rule).
- A sort is suffixed as a whole. If even one of a visiting sort's names collides with a name the file
  owns and must take the suffix (`mulInt` beside the field's `mul`), every name of that sort in the file
  takes the suffix (`addInt`, `subInt`, `ZERO_INT`), colliding or not. This holds across kinds of name:
  constants, operations, predicates, macros and fact aliases alike, so `mulInt` brings `ONE_INT` and
  `lessThanInt` even where no bare `ONE` or `lessThan` is claimed. A sort none of whose names collide
  stays bare.

A domain root that forwards a family from a lower file of its domain keeps the lower file's
spelling (`pred hasSeriesSumExtendedNonnegativeReal = basic.hasSeriesSumExtendedNonnegativeReal` in
`std/measure.b4m`): the forwarded name is neither suffixed nor made bare again, and claims no bare
name; only the names the root declares itself, and its bare aliases, do. The extended nonnegative
reals are a sort of their own, not part of `Real`: in one file `real.mul` and
`extended_nonnegative.mul` collide, so the `Real` one takes the suffix (`mulReal`).
The counting theory `std/peano/sized.b4m` states the size of a set of an abstract sort, so its
names (`hasSize`) are not `Nat` names and stay bare beside a suffixed `Nat` family.
`perl agents/suffix-check.pl` decides all of this.

Check that something does compete before suffixing a sort: `lessThanNat` in a permutation file guards
against a `lessThan` that does not exist, and no `Nat` name there collides. A file whose aliases disagree about their
own subject (a bare `ZERO` from one theory beside a bare `lessThan` from another, or `mulInt` beside a bare
`add` of the same sort) is the real smell.

### Imports

An import is named after its file's basename, with `-` written `_`:
`std/real/sequence/series.b4m` is `series`. Where that collides with a symbol or another
import, prefix the parent directory (`function_invertible`).

The polynomial files are fixed at `int_poly`, `rat_poly`, `real_poly`, `cplx_poly`,
`field_poly`, `ring_poly` and `mod_n_poly`.

In files layered above the primitives, prefer `[using arithmetic(<module>)]`.

A forwarded predicate or macro is an ALIAS, never a macro redeclaration: write
`pred subset = set.subset`, not `macro subset(A, B) = set.subset(A, B)`. The checker enforces it:
a macro whose body only applies another symbol to the macro's own parameters in order, or names
another symbol alone, is a parse error (`--draft` relaxes it). The alias keeps the
source's transparency, names the one symbol rather than a copy of it, and lets a model map or a
citation reach the original. A symbol forwarded as an operation is `oper name = file.name`.

Exception: a `model` maps exactly the spellings its block writes, so a file whose model keys on names must import the theory that DECLARES them, even when that theory is a sub-theory of another domain or a sibling in its own. That file imports it directly, and a comment beside the import says the model needs it. The same holds for a file that cites such a model with `[using model(...) ...]`. Every other import crosses through the domain root.

### One name per notion

A second spelling of an existing symbol takes that symbol's name: a `≤` predicate is
`lessOrEqual`.

### Builder axioms (an object with prescribed values exists)

A theory of finite or infinite data (sequences, series, matrices, ring maps, families, collections
of sets, submodules, ideals) posits one axiom saying an object of its sort exists with prescribed
values, and one saying two such objects agree when their entries do. The names:

- `<sort>FromSpec` when the specification assigns a value to each index: `sequenceFromSpec`,
  `matFromSpec`, `ringMapFromSpec`;
- `<sort>FromPredicate` when a predicate on members picks the object: `setFromPredicate`,
  `idealFromPredicate`, `submoduleFromPredicate`;
- `<sort>Extensionality` for the companion: `matExtensionality`, `setSeqExtensionality`.

The sort comes first (a law of a symbol names the symbol first), in the spelling of the sort's own
name (`setSeq`, `ringMap`, `scalarSeq`); a second sort in one file takes the subscript rule's suffix
as a whole (`scalarSeqKFromSpec`). Do not spell it `a…Exists`, `…WithAGivenSpecificationExists`,
`…FromSpecification` or `…OnADomainExists`; the older instances keep those spellings until their
file is next touched, and are renamed then. Each such axiom is stated once per theory and sort:
sorts are not parameterized, and a model discharges its theory's own copy, so the copies are not
shared code.

### Fact names

A definition has no fact name: it is cited by its symbol (`by definition isContinuousAt`).
No axiom, theorem, lemma, exercise or hole is named `definitionOf…`: what defines a symbol is
a definition, never a named fact. Every other fact takes one of three forms:

| the fact is | name | example |
|---|---|---|
| a law of a symbol | the symbol first | `addIsAssociative`, `addZeroLeft` |
| a well known theorem | its usual name, without `the` | `rollesTheorem`, `bezoutsIdentity` |
| anything else | a full sentence | `aConvergentSequenceIsBounded` |

- A well known named theorem is a `theorem` (exported), even if the literature
  calls it a lemma.
- It takes the famous name only if it states the whole result. One direction or one
  step keeps a sentence name: `eisensteinForcesTheFullDegree`, `cayleyIsInjective`.
- There is no `Intro` or `Elim`; say what the direction does:
  `aGapShowsLessThan`, `lessThanHasAGap`.
- Sides are `Left` and `Right`: `addZeroLeft`. If one side is a theorem, the other is
  too, even when nothing yet cites it.
- Conjugation is g h g⁻¹, written `op(op(g, h), inverse(g))`, as in Judson's chapter 10 and
  `subgroupIsNormal`. Every conjugation theorem has a g⁻¹ h g companion named
  `…ByAnInverse`: `conjugateHasSameOrder` beside `conjugateByAnInverseHasSameOrder`. A proof
  in either orientation then cites a fact directly, with no `inverse(inverse(g))` rewrite.
  An `aata/` transliteration keeps whichever orientation Judson writes at that spot, and
  cites the companion where his is g⁻¹ h g.
- A name that refers to a `pred` or `oper` uses its name:
  `notLessThanImpliesLessOrEqual`. Otherwise use the plain phrase: `atMost`,
  `atLeast`, `below`, `above`, as in `aSummandIsAtMostTheSum`.
- Names are spelled out: `addIsCommutative`, not `addComm`. A side says where the argument sits:
  `addZeroLeft` is `add(ZERO, n) = n`, and `addZeroRight` is `add(n, ZERO) = n`.

### Variables

Variables are snake_case, except sets (below) and the threshold `N`, which are capitalized.

A variable with a role is named for the role: `pivot`, `delta`, `epsilon`.

Single letters are reserved by what the variable is:

| letters | what they may denote |
|---|---|
| `n`, `m` (`n1`, `n2`, `n3`) | naturals and integers, in general laws too |
| `a`, `b`, `c`, `d`, `e` | integers in number theory only: gcd(a, b), a divisor `d`, an exponent `e` |
| `i`, `j`, `k` | naturals used for indexing (`k` also the induction variable) |
| `k`, `l` | exponents, integer or real |
| `N` | a threshold, as in "for all n ≥ N" |
| `x`, `y`, `z` | reals and rationals |
| `a`, `b` | the endpoints of an interval, [a, b] |
| `t` | a time-like real, such as the parameter of a curve (`x(t)`, `y(t)`); two are `t1` and `t2` |
| `d` | a distance; two distances are `d1` and `d2` |
| `r` | a radius |
| `z`, `w` | complex numbers |
| `s` | the complex variable of an L-function or Dirichlet series |
| `x`, `y` | the argument of a function, f(x), whatever its sort |
| `x`, `y`, `z`, `p` | points of a metric space |
| `p`, `q`, `r` | polynomials |
| `p`, `q` | primes, or a quotient's integer numerator and denominator |
| `f`, `g`, `h` | functions |
| `sigma`, `tau` | permutations |
| `g`, `h` | group elements |
| `a`, `b`, `c` | set elements; elements of an abstract structure (group, ring, field), of ℤ_n, of a quotient, or points of a topological space |
| `s`, `t` | sequences and listings |
| `v`, `w`, `u` | vectors |
| `A`, `B`, `X`, `Y` | sets |

Where a letter has several readings, context decides.

The list is closed: anything else takes a descriptive word, and when in doubt the longer
name wins.

**Sets are capitalized**, so a set reads like the sort it carves out. A generic set is `A`,
`B`, `X` or `Y`; a set with a role takes a PascalCase name (`UpperBounds`).

**Greek letters are spelled out, and only for very well-known uses**: `epsilon` and `delta`
for tolerances, `sigma` and `tau` for permutations, `rho` for a rotation, `phi` and `psi` for homomorphisms, `chi`
for characters, `theta` for angles, `lambda` for scalars. Outside such a use, take a word.

A truly generic list of variables, none of which has a role, may take the first allowed
letter with an index: `x1`, `x2`, `x3`, `x4`; `a1` … `a4`; `z1` … `z4`.

A descriptive name may take an index when the variables are interchangeable members of one
family, indistinguishable by any property the proof uses: `max1`, `max2`, `max3` for the three
components of a 3-vector. Never index a name for variables that the proof tells apart by a
property, such as one that is nearer or earlier or already fixed. Name each by that property
(`nearby_point`, `further_point`) rather than `other_point1` and `other_point2`.

When generic variables fall into meaningful groups, give each group its own allowed letter
and index within it: `x1`, `x2`, `y1`, `y2` for two pairs of reals. Group the way the
mathematics does: coordinates are grouped by point, (`x1`, `y1`), (`x2`, `y2`). If there
aren't enough allowed letters for the groups, use descriptive words.

Never merge separate ideas into one indexed list: `x1`, `x2`, `x3`, `scale` stays that way,
and does not become `x1`, `x2`, `x3`, `x4`.

- A `fix` reuses the statement's own binder name.
- No shadowing.
- A conceptual variable fixed again in a disjoint subproof takes an index (`a`, `a2`).
- The induction variable is `k`.
- There is no infix minus: write `sub(a, b)`.

## Sorts and models

**Lift with `model` aggressively.** When a theorem in one discipline is an instance of a theorem
in another, transfer it through a model rather than proving it again. A field's laws reach ℚ and
ℝ this way, a group's reach ℤ_n and permutations, a sequence's reach ℂ. Re-proving is the
exception, and needs a reason a model cannot carry (a model is module-level, so it transfers only
at fixed constants: check the consumer first).

**Lift across carriers where the content is structurally the same.** A model does not care that
the two sorts are different kinds of number. ℂ's `exp` is ℝ's, modelled directly
(`std/complex/exp.b4m`): the series, its convergence and the Cauchy product are the same
argument at both carriers. What can cross is EQUATIONAL: identities, algebraic laws, series
algebra, anything that reads no order on the values. What compares values cannot cross: ℂ has
no order, so a limit whose ε lives in the value sort, a monotonicity argument or a squeeze
stays per carrier, or goes through an abstract layer (`std/real/metric.b4m`, `field`). Before
modelling ℂ off an ℝ development, check that no step compares two values.

**Spell each role of a sort separately in a source that may be modelled.** A model maps
spellings, so a source that writes `Real` for both a sequence's values and its ε cannot send the
values to ℂ and keep ε in ℝ. Write the value role through an alias (`sort Value = real.Real`)
and map only that.

**Alias what exists; never redeclare a sort another theory owns.** A second `sort Fn` beside
`std/function.b4m`'s is a different sort that only shares the name, and gets none of that
theory's facts. Model the existing one instead.

**Refine a sort only when the definition gives a test, and callers need not mention it.**
`sort X = Parent where p` fits when the new thing's definition decides, for each member of the
parent, whether it qualifies: a geometric series does (its terms follow a fixed ratio), a series
does not (every sequence is one; being a series is extra structure, `sumUpTo` and its
convergence, not a property). Where there is no such test, declare a sort and model the
structure onto it. Where there is one, count where `p` would reach before refining:
every application, theorem antecedent and transferred conclusion owes it, and
`Relation where isFunction` was statable and still reached 196 obligations across 19 files.

## Model mappings

**Map a name where it is declared.** A line of a `model` names the theory that declares the sort,
symbol or axiom, not a theory that re-exports it:

```
group_power.power: power             // declared in std/group/power.b4m
ring_poly.power: power               // no: an alias, declared in std/ring/power.b4m
```

A mapping carries to every alias of the name it maps, so one line at the root reaches everything the
transferred proofs say, and a reader sees which theory is being modelled. A line at an alias moves that
spelling alone. One model may map names from several theories; each is named at its own root.

- **A theorem is discharged at its first alias.** A model cannot map a theorem where it is proved, so
  a laws file names the facts its carriers supply (`fact opIdentityRight = group.opIdentityRight`), and the
  model names that file: `group_power.opIdentityRight <- opIdentityRight`. Needing one is a sign that the abstract
  theory asks for more than its carriers assume.
- **If the root does not have the name, ask whether it should.** A sort, symbol or law that carriers
  keep supplying through a theory further up usually belongs in the lower one.
- **The exception is a source used in two roles**, where the root has two images and each alias takes
  its own: `std/complex/exp.b4m` sends ℝ as the values to ℂ and leaves ℝ as the magnitudes where it
  is. Say so in a comment on the model.
- **What only some carriers have is opt-in.** State it as an axiom of the abstract theory, and say there
  that it is optional: `std/power.b4m` has `opIdentityRight`, and `inverse` for negative powers. A law
  needs it precisely when its proof cites it, and a carrier without it leaves it out.
- **Commutativity is a layer, not an opt-in axiom.** It lives over its structure's sort in a file of
  its own (`std/monoid/commutative.b4m`, `std/power/commutative.b4m`, `std/group/abelian.b4m`), with the laws that need it, so a
  theorem of the structure itself holds without it. A commutative carrier discharges the layer's axiom
  in the same model block as the structure's (`design/conventions.md` has the import rule).
- **Ask carriers for what they assume.** An abstract axiom that a carrier also has as an axiom, in the
  same form and handedness, is discharged directly. One that is a theorem there has to be supplied again
  by every carrier further down. When carriers reach a fact from different axioms, prove the law with the
  fact as a premise and read it off for each: `std/power.b4m` proves its sum and product laws with
  `a · E = a` as a premise, which a monoid assumes and `std/power/commutative.b4m` reads off commutativity.

## The other conventions — quick reminders (design/conventions.md has the detail)

- **Strategy comment** before every theorem (one or two lines: the proof idea).
  In a literate `.md`, the prose paragraph above the block serves this role.
  **Phase comments** inside proofs mark structure (`// base case:`,
  `// inductive step:`). Comments say *why*; steps say *what* — don't paraphrase
  a step in its comment.
- **Defining a symbol**: write one explicit clause on the declaration — `pred p(x: T) iff …`,
  `oper f(a: T) => U = …`, `const C: T = …` — and anything else (several arms, recursion, an
  implicit clause, a `requires` guard) as a DEFINITION BLOCK (`pred p(x: T):` / `oper f(a:
  T) => U:` / `const C: T:` followed by its clauses and sections), never an `axiom` in new text. A recursion
  that already stands as axioms (`fZero`, `fSucc`) is converted to a block where the block fits, and to the
  long form where it does not; until it is converted it is tolerated, and a change that only renames or
  reorders around such an axiom does not owe its conversion. The long form
  `definition p(x): clause` is a fallback for when the block form was tried and does
  not fit, and every long form carries a `//` comment directly above it saying why
  the block form was inappropriate. Both report as a definition rather than an
  assumption to weigh, and both are cited `by definition p`. Keep an
  `axiom` for what genuinely IS an assumption about a primitive — `add` in a ring
  is constrained by its axioms, not defined by them.
- **Layout**: three lines per step — `@label |`, then the formula, then
  `[by …]`, formula/justification indented two spaces under the label; two-space
  indent per block depth; no blank lines inside a proof. `2b4m fmt` produces
  the layout (`design/conventions.md`) and never changes a name.
- **Comments** are `// text`, with a space after the slashes. There is no `///`
  or `//!` form.
