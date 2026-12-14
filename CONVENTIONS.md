# Naming conventions

## Casing

| kind | case | example |
|---|---|---|
| sorts, models | PascalCase | `Nat`, `RatPoly`, `HSubGroup` |
| constants | SCREAMING_CASE | `ZERO`, `ONE_NAT`, `ZERO_RAT_POLY`, `EMPTY_SET` |
| operations, predicates | camelCase | `lessThan`, `isPrime` |
| axioms, theorems, lemmas, exercises, facts | camelCase | `addIsCommutative` |
| proof labels | kebab-case | `@induction-step` |
| variables | snake_case | `high_word` |
| theory imports | snake_case | `heine_borel`, `rat_poly` |

Only variables and theory imports are snake_case.

Every constant is SCREAMING_CASE. The exceptions are `pi`, `e` and `i`.

A single-letter operation takes a descriptive name, even where the letter is standard
notation: `lFunction`, not `L`.

## Number carriers

The carriers are `Nat`, `Int`, `Rat`, `Real` and `Complex`, never `N`, `Z`, `Q`, `R`, `C`.

ℤ_n and ℝⁿ keep `Zn` and `Rn`, never `IntN` or `RealN`. ℤⁿ, if it arrives, is also `ZN`;
the clash with ℤ_n is settled then (`Z_SUB_N` for ℤ_n is the likely split).

A sort built on a carrier is a noun phrase, carrier first: `RatPoly`, `RealStar`,
`ComplexPoly`.

## One-letter sorts

A one-letter sort is reserved for several abstract structures side by side, as in the two
sides of a homomorphism or isomorphism (`G`, `H`; `R` → `S`). A file about one structure
names its sort after the structure (`Ring`, `Field`, `Grp`).

## The subscript rule

A symbol specialized to a structure is its head word followed by the structure's sort, the
way notation writes 0_R, +_ℕ and <_ℝ. The suffix is the sort's own name, so there is
nothing to choose. It applies to every symbol:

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

A second spelling of an existing symbol takes that symbol's name: what was `at_most` is
`lessOrEqual`.
