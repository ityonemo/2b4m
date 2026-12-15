# Naming conventions

## Casing

| kind | case | example |
|---|---|---|
| sorts, models | PascalCase | `Nat`, `RatPoly`, `HSubGroup` |
| constants | SCREAMING_CASE | `ZERO`, `ONE_NAT`, `ZERO_RAT_POLY`, `EMPTY_SET` |
| operations, predicates | camelCase | `lessThan`, `isPrime` |
| axioms, theorems, lemmas, exercises, facts | camelCase | `addIsCommutative` |
| proof labels | kebab-case | `@induction-step` |
| variables | snake_case; sets and the threshold `N` capitalized | `high_word`, `A`, `N` |
| theory imports | snake_case | `heine_borel`, `rat_poly` |

Only variables and theory imports are snake_case; set variables and the threshold `N` are capitalized.

Every constant is SCREAMING_CASE. The exceptions are `pi`, `e` and `i`.

A single-letter operation takes a descriptive name, even where the letter is standard
notation: `lFunction`, not `L`.

## Model names

A model is named as the sentence it asserts, with sorts spelled as they are (`Complex`,
`RatPoly`, `CStar`), so that a grep for a sort finds its models.

- `<X>IsA<Y>` when `X` is one specific sort, or a placeholder sort such as `H`:
  `FieldIsARing`, `HIsAGroup`.
- `A<X>IsA<Y>` for any one of a kind: `AComplexSequenceIsASequence`.
- A plural sort takes `Are`: `NonNegIntsAreNat`, `IntRatsAreInt`.
- When `Y` is one specific sort it takes no article: `NonNegIntsAreNat`.
- `<X>Is<attribute>ed` (or `-able`, `-ive`) when the structure is a property:
  `FieldIsOrdered`, `PolyIsAccessed`.
- `<X>Has<things>` when the model gives `X` an operation and its laws: `RealHasPowers`,
  `ZnHasPowers`.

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
  that it is optional: `std/power.b4m` has `opIsCommutative`, and `powerPrev` for negative powers. A law
  needs it precisely when its proof cites it, and a carrier without it leaves it out.
- **Ask carriers for what they assume.** An abstract axiom that a carrier also has as an axiom, in the
  same form and handedness, is discharged directly. One that is a theorem there has to be supplied again
  by every carrier further down.
  by every carrier further down. When carriers reach a fact from different axioms, prove the law with the
  fact as a premise and read it off for each: `std/power.b4m` has `a · E = a` from a monoid's axiom or from
  commutativity.
## Number carriers

The carriers are `Nat`, `Int`, `Rat`, `Real` and `Complex`, never `N`, `Z`, `Q`, `R`, `C`.

ℤ_n and ℝⁿ keep `Zn` and `Rn`, never `IntN` or `RealN`. ℤⁿ, if it arrives, is also `ZN`;
the clash with ℤ_n is settled then (`Z_SUB_N` for ℤ_n is the likely split).

## Sort names

A sort name is a noun phrase that ends in the noun saying what its elements are.

- **A word that narrows the noun goes in front:** `ZnUnits`, `HQuot`. The narrowing word may
  be a carrier or a structure.
- **A specification of a generic sort is a prefix:** `CommutativeRing`, `OrderedField`,
  `OrderedRing`. It does not narrow an existing sort; it says which kind of structure the
  sort is.
- **A carved-out sort (`sort X = Parent where …`) ends in its parent, pluralized:**
  `NonNegInts`, `IntRats`, `NatReals`, `RatReals`, `InvertibleFns`, `FiniteSupportPerms`,
  `NotMinusOneReals`, `HElements`. Every other sort is singular. The exception is `SubGroup`,
  the elements of a subgroup, since `SubGroups` would read as many subgroups.
- **The abstract sort a generic theory is stated over is `Sort`**, to be modeled onto a
  consumer's own: `accessed.Sort`, `sized.Sort`, `indexed.Sort`, `counted.Sort`,
  `ordering.Sort`.
- **A thing made of something is named after it, then what it is:** `RatPoly`, `RealSeq`,
  `ZnPair`, `PointRelation`.
- **Notation stays as written**, after the carrier: `Zn`, `Rn`, `RStar`, `QStar`, `CStar`,
  `FStar`.

## Predicate names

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

## Abbreviations

Names are spelled out: `diagonalUpTo`, `leftMultiplication`, `opIsAssociative`,
`PointRelation`. A short form stays where it is the established name of the thing: the
carriers, `Fn`, `Seq`, `Perm`, `Poly`, `Quot`, `op`.

## One-letter sorts

A one-letter sort is reserved for several abstract structures side by side, as in the two
sides of a homomorphism or isomorphism (`G`, `H`; `R` → `S`). A file about one structure
names its sort after the structure (`Ring`, `Field`, `Group`), and this includes a file
about one structure and its quotients.

## The subscript rule

A symbol specialized to a structure is its head word followed by the structure's sort, the
way notation writes 0_R, +_ℕ and <_ℝ. The suffix is the sort's own name, so there is
nothing to choose, with one exception: the suffix for `Group` is `Grp` (`opGrp`, `ONE_GRP`).
It applies to every symbol:

- constants: `ZERO_NAT`, `ONE_RING`, `ZERO_A`, `ZERO_RAT_POLY`
- operations and predicates: `addNat`, `lessThanReal`, `coeffRatPoly`
- facts, which follow their subject's spelling: `addRatPolyIsAssociative`

An operation's sort is the one it is defined over, meaning its principal argument. For a
container that is the container's sort: `atRealSeq`, not `atReal`.

## Bare names

A file writes its own subject's symbols bare.

- A file under a domain uses that domain's names unsuffixed: `add`, not `addReal`, in
  `std/real/bolzano-wierstrass.b4m` or `std/real/exp/analytic.b4m`.
- A file that creates a new sort gives the new sort the bare name and suffixes the
  domain's: `std/real/polynomial.b4m` defines `add` on polynomials, so `Real`'s is
  `addReal`.
- A name nothing competes for is never suffixed.

## Imports

An import is named after its file's basename, with `-` written `_`:
`std/real/sequence/series.b4m` is `series`. Where that collides with a symbol or another
import, prefix the parent directory (`function_invertible`).

The polynomial files are fixed at `int_poly`, `rat_poly`, `real_poly`, `cplx_poly`,
`field_poly`, `ring_poly` and `mod_n_poly`.

## One name per notion

A second spelling of an existing symbol takes that symbol's name: a `≤` predicate is
`lessOrEqual`.

## Fact names

One of four forms:

| the fact is | name | example |
|---|---|---|
| a definition | `definitionOf` + the symbol as spelled | `definitionOfIsContinuousAt` |
| a law of a symbol | the symbol first | `addIsAssociative`, `addZeroLeft` |
| a well known theorem | its usual name, without `the` | `rollesTheorem`, `bezoutsIdentity` |
| anything else | a full sentence | `aConvergentSequenceIsBounded` |

- A well known named theorem is a `theorem` (exported), even if the literature
  calls it a lemma.
- It takes the famous name only if it states the whole result. One direction or one
  step keeps a sentence name: `eisensteinForcesTheFullDegree`, `cayleyIsInjective`.
- There is no `Intro` or `Elim`; say what the direction does:
  `aGapShowsLessThan`, `lessThanHasAGap`.
- Sides are `Left` and `Right`: `addZeroLeft`.
- A name that refers to a `pred` or `oper` uses its name:
  `notLessThanImpliesLessOrEqual`. Otherwise use the plain phrase: `atMost`,
  `atLeast`, `below`, `above`, as in `aSummandIsAtMostTheSum`.

## Variables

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
| `a`, `b`, `c` | set elements; elements of an abstract structure (group, ring, field), of ℤ_n, or of a quotient |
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
letter with an index: `x1`, `x2`, `x3`, `x4`; `a1` … `a4`; `z1` … `z4`. Never use an indexed
name for a variable that has a role.

When generic variables fall into meaningful groups, give each group its own allowed letter
and index within it: `x1`, `x2`, `y1`, `y2` for two pairs of reals. Group the way the
mathematics does: coordinates are grouped by point, (`x1`, `y1`), (`x2`, `y2`). If there
aren't enough allowed letters for the groups, use descriptive words.

Never merge separate ideas into one indexed list: `x1`, `x2`, `x3`, `scale` stays that way,
and does not become `x1`, `x2`, `x3`, `x4`.

- A `fix` reuses the statement's own binder name.
- No shadowing.
- A conceptual variable fixed again in a disjoint subproof takes an index (`a`, `a2`).
