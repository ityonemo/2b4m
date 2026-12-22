# What the GRH breakup needs from Mathlib

GRH phase 1 (`QUEUE.md`) breaks the Lean reference into 2b4m files under
`examples/grh-lean/2b4m/`. Where the reference uses something from Mathlib that std does not
have, phase 1 puts a placeholder in `examples/grh-lean/2b4m/mathlib.b4m`:

- an undefined symbol for a Mathlib definition;
- a `hole … cites "std/<file>:<name>"` for a Mathlib result, naming the std file and theorem it
  should become.

This file is the record of those placeholders: the phase-2 worklist. Each entry says what the
Mathlib item is, where it should land in std, and which 2b4m files use it. When phase 2 builds
one in std, its placeholder becomes an alias and its entry here is deleted.

## Definitions

| Mathlib | placeholder | meaning | std target | used by |
|---|---|---|---|---|
| `DirichletCharacter ℂ N`, every N | `sort DirichletCharacter`, `modulus` | a Dirichlet character together with its modulus | `std/theories/dirichlet/character.b4m` fixes one modulus; needs every modulus at once | `statements.b4m` |
| `χ = 1` | `isPrincipal` | the principal character | `std/theories/dirichlet/character.b4m` | `statements.b4m` |
| `DirichletCharacter.IsPrimitive` | `isPrimitive` | a primitive character | `std/theories/dirichlet/character.b4m` | `statements.b4m` |
| `χ⁻¹` | `inverseCharacter` | the inverse character | `std/theories/dirichlet/character.b4m` | `new/main.b4m` |
| `DirichletCharacter.changeLevel` | `changeLevel` | the character mod factor·N induced by χ | `std/theories/dirichlet/character.b4m` | `new/main.b4m` |
| the trivial character mod 1 | `TRIVIAL_CHARACTER` | | `std/theories/dirichlet/character.b4m` | `new/main.b4m` |
| `DirichletCharacter.LFunction` | `lFunction` | the analytic continuation of the L-series | `std/theories/dirichlet/lfunction.b4m` | `statements.b4m` |
| `DirichletCharacter.gammaFactor` | `gammaFactor` | the gamma factor of the functional equation | `std/theories/dirichlet/lfunction.b4m` | `lib/general/number-theory.b4m` |
| `riemannZeta` | `riemannZeta` | ζ, continued | `std/complex/zeta.b4m` | `statements.b4m` |
| `Nat.Prime` | `isPrime` (a macro over std's ℤ primes) | | already expressible; listed for an ℕ form in std | `new/endgame/one-sided-criterion.b4m` |
| `analyticOrderNatAt` | `analyticOrderAt` | the order of vanishing of an analytic function at a point | `std/complex/analytic.b4m` | `lib/analytic/landau.b4m` |
| `logDeriv` | `logDerivative` | f′/f | `std/complex/derivative.b4m` | `lib/analytic/landau.b4m` |
| `Tendsto (fun z ↦ (z - s) * g z) (𝓝[≠] s) (𝓝 v)` | `hasResidue` | g has at most a simple pole at s, with residue v | `std/complex/residue.b4m` | `lib/analytic/landau.b4m` |
| `Int.cast : ℤ → ℝ` | `intToReal` | | `std/real.b4m` (an embedding of ℤ, beside `toReal` for ℕ) | `lib/analytic/landau.b4m` |
| `χ n` | `characterValue` | a character's value at an integer | `std/theories/dirichlet/character.b4m` | `lib/analytic/landau.b4m` |
| `legendreSym` | `legendreSymbol` | the Legendre symbol (n/d), d prime | `std/integer/legendre.b4m` | `lib/analytic/landau.b4m`, `lib/general/number-theory.b4m` |
| `ArithmeticFunction.vonMangoldt` | `vonMangoldt` | Λ | `std/primes/von-mangoldt.b4m` | `lib/analytic/landau.b4m` |
| `LSeriesHasSum` | `lSeriesHasSum` | ∑ f(n) n^(−s) converges to a value | `std/theories/dirichlet/lseries.b4m` | `lib/analytic/landau.b4m` |
| functions ℝ → ℂ | `sort RealToComplexFn`, `applyRealToComplex` | | `std/function.b4m` modelled at ℝ → ℂ | `lib/analytic/landau.b4m` |
| `∫ t in Ioi 0, f t` | `integralOverPositiveReals` | the integral over (0, ∞) | `std/real/integral.b4m` (a measure integral) | `lib/analytic/landau.b4m` |
| `IntegrableOn f (Ioi 0)` | `isIntegrableOnPositiveReals` | | `std/real/integral.b4m` | `lib/analytic/landau.b4m` |
| `Measurable` | `isMeasurable` | a measurable function ℝ → ℝ | `std/real/measure.b4m` | `lib/analytic/landau.b4m` |
| `LinearIndependent ℂ y` | `isLinearlyIndependent`, in `new/trace/good-idempotent.b4m` beside the reference's own sort of row families | | `std/ring/module.b4m` (linear independence of a family) | `new/endgame/long-forms.b4m` |

## Results

| Mathlib | placeholder hole | std target |
|---|---|---|
| `DirichletCharacter.LFunction_modOne_eq` | `theLFunctionOfTheTrivialCharacterIsZeta` | `std/theories/dirichlet/lfunction.b4m` |
| `riemannZeta_def_of_ne_zero`, `completedRiemannZeta_one_sub`, `riemannZeta_zero` | `zetaZerosAreSymmetric` | `std/complex/zeta.b4m` |
| `Complex.Gammaℝ_ne_zero_of_re_pos` | `theGammaFactorHasNoZeroRightOfZero` | `std/theories/dirichlet/lfunction.b4m` |
| inverse character's modulus | `theInverseCharacterHasTheSameModulus` | `std/theories/dirichlet/character.b4m` |
| `DirichletCharacter.LFunction_changeLevel` | `aZeroCarriesToTheInducedCharacter` | `std/theories/dirichlet/lfunction.b4m` |
| `DirichletCharacter.changeLevel_eq_one_iff` | `anInducedCharacterIsPrincipalExactlyWhenTheOriginalIs` | `std/theories/dirichlet/character.b4m` |

## Number fields and the data of the proof (`mathlib-dataexist.b4m`)

The parallel descent declared these as undefined symbols in `examples/grh-lean/2b4m/mathlib-dataexist.b4m`;
none has a std target yet. Number fields have no indexed sorts, so a field is a value of one sort
and every operation takes its field.

| Mathlib | placeholder | std target |
|---|---|---|
| `NumberField F`, `FinitePlace F`, `𝓞 F` | opaque sorts `NumberField`, `FinitePlace`, `RingInteger`, with `fieldOfPlace`, `fieldOfInteger` | `std/field/number-field.b4m` |
| `↑n ∈ w.1`, `w.q`, `(span {y}).absNorm` | `placeContainsNat`, `placeNorm`, `spanNorm` | `std/field/number-field.b4m` |
| ring operations on `𝓞 F` | `mulInteger`, `starInteger`, `natCastInteger` | `std/field/number-field.b4m` |
| ideal predicates, class number, families of places | `spanOfNatIsProduct`, `productOfPlacesIsPrincipal`, `classNumber`, `PlaceFamily`, `placeAt` | `std/field/number-field.b4m` |
| `Nat.ModEq`, `Nat.log`, `Int.natAbs`, `q ^ o ≡ 1 [mod m]`, `IsCoprime`, `(ν : ZMod m)` | `congruentMod`, `natLog`, `natAbs`, `intPowerIsOneMod`, `isCoprimeToNat`, `residueOfInt` | `std/integer`, `std/peano` |

The other files' placeholders (`Place`, `UnitClass`, `totient`, `chowlaSelbergConst`, `lambdaClass`,
`logDerivMean`, `weightedLambdaSum`, `bigOmega`, `ComplexFamily`, `Twist`, and the data accessors)
are not Mathlib items: they are the reference's own definitions, declared undefined in the file that
mirrors their Lean module.

## Algebraic number theory and theta functions (`mathlib-lib.b4m`)

Undefined symbols, no std target yet. Std target for all of them is a file under `std/field/` or `std/complex/`.

| Mathlib | placeholders |
|---|---|
| ideals of `𝓞 F`, different ideal | `IntegerIdeal`, `fieldOfIdeal`, `natInIdealSquare`, `idealDividesDifferent`, `spanDividesDifferent`, `differentIsSpanOf`, `adjoinIsAll`, `generatesOverRationals` |
| ℤ[X] and `aeval` | `IntPolynomial`, `aevalInteger`, `aevalDerivative`, `zeroInteger` |
| Gaussian theta series | `gaussianMonomial`, `gaussianTheta`, `gaussianThetaChar`, `gaussianThetaMobius`, `gaussianThetaIsSummable`, `thetaTailIntegral`, `thetaTailIntegralChar` |
| Mellin transforms, `LSeries` | `gaussianMellin`, `mellinOfGaussianTheta`, `mellinOfGaussianThetaChar`, `mellinTransform`, `lSeries`, and their differentiability and measurability predicates |
| Gauss sums | `gaussSumNorm`, `partialCharacterSumNorm` |
| compact sets in ℂ | `ComplexSet`, `isCompactSet`, `inComplexSet` |

## p-adic norms (`mathlib-seesaw.b4m`)

| Mathlib | placeholder | std target |
|---|---|---|
| `((q : ℚ) : ℝ)` | `ratToReal` | `std/rational` |
| `‖(q : ℂ_[l])‖` | `padicAbsOfRat` | none |
| `‖l‖ ^ g l`, `∑ g l * log l` | `padicAbsOfPrimePower`, `exponentLogSum` | none |
| finite sets of primes, exponent families | `NatSet`, `ExponentFamily`, `isInNatSet`, `vanishesOutside` | none |

## Matrices and CM fields (`mathlib-lib.b4m`)

| Mathlib | placeholder | std target |
|---|---|---|
| complex square matrices, `PosSemidef` | `ComplexMatrix`, `isPositiveSemidefinite` | `std/matrix` |
| `‖det z‖`, `∏ ‖z i i‖`, block-determinant products, `Θ + Θᴴ − H`, `2ⁿ‖det Θ‖` | `determinantNorm`, `diagonalNormProduct`, `diagonalBlocksNormProduct`, `offDiagonalBlockNormSquared`, `hermitianDefect`, `twoPowerSizeTimesDeterminantNorm` | `std/matrix` |
| CM fields, `IsCMField`, `rootDiscr` | `CMField`, `numberFieldOf`, `isCMField`, `rootDiscriminant` | `std/field/number-field.b4m` |

## Number-field places, further (`mathlib-dataexist.b4m`)

| Mathlib | placeholder | std target |
|---|---|---|
| `x ∈ w.1` for an integer x | `placeContainsInteger(w, y)` | `std/field/number-field.b4m` |
| `star w` | `starPlace(w)` | `std/field/number-field.b4m` |

## Rings and p-adic fields (`mathlib-lib.b4m`)

| Mathlib | placeholders | std target |
|---|---|---|
| commutative rings and ring maps, ℂ as a ring, `PadicAlgCl p` | `RingStructure`, `RingHomomorphism`, `sourceOfHomomorphism`, `targetOfHomomorphism`, `composeHomomorphisms`, `COMPLEX_RING`, `padicAlgebraicClosure` | `std/ring.b4m`, `std/padic.b4m` |
| `Injective`, `≃+*`, `Countable`, `IsAlgClosed`, `#ℂ = #L` | `isInjectiveHomomorphism`, `isIsomorphism`, `isCountableRing`, `isAlgebraicallyClosedField`, `hasTheCardinalityOfTheComplexNumbers` | `std/ring.b4m` |
| `ι : ℂ ≃+* PadicAlgCl p`, its prime, `‖complexToCp ι x‖` | `PadicEmbedding`, `primeOfEmbedding`, `embeddedNorm` | `std/padic.b4m` |
| `IsAlgebraic ℚ x` | `isAlgebraicOverTheRationals` | `std/field.b4m` |
| `ℚ_[p]`, its prime and norms | `PadicNumber`, `primeOfPadicNumber`, `padicNumberNorm`, `normInTheAlgebraicClosure` | `std/padic.b4m` |
| `PadicAlgCl.norm_extends` | hole `theNormOfAPadicNumberIsTheNormOfItsImageInTheAlgebraicClosure` | `std/padic.b4m` |

## Number-field place counts (`mathlib-auditA.b4m`)

| Mathlib | placeholder | std target |
|---|---|---|
| `numInfPlaces E` | `infinitePlaceCountOfField(E: CMField)` | `std/field/number-field.b4m` |
