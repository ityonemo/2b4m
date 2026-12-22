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
| `DirichletCharacter.gammaFactor` | `gammaFactor` | the gamma factor of the functional equation | `std/theories/dirichlet/lfunction.b4m` | `lib/general.b4m` |
| `riemannZeta` | `riemannZeta` | ζ, continued | `std/complex/zeta.b4m` | `statements.b4m` |
| `Nat.Prime` | `isPrime` (a macro over std's ℤ primes) | | already expressible; listed for an ℕ form in std | `new/endgame/one-sided-criterion.b4m` |

## Results

| Mathlib | placeholder hole | std target |
|---|---|---|
| `DirichletCharacter.LFunction_modOne_eq` | `theLFunctionOfTheTrivialCharacterIsZeta` | `std/theories/dirichlet/lfunction.b4m` |
| `riemannZeta_def_of_ne_zero`, `completedRiemannZeta_one_sub`, `riemannZeta_zero` | `zetaZerosAreSymmetric` | `std/complex/zeta.b4m` |
| `Complex.Gammaℝ_ne_zero_of_re_pos` | `theGammaFactorHasNoZeroRightOfZero` | `std/theories/dirichlet/lfunction.b4m` |
| inverse character's modulus | `theInverseCharacterHasTheSameModulus` | `std/theories/dirichlet/character.b4m` |
| `DirichletCharacter.LFunction_changeLevel` | `aZeroCarriesToTheInducedCharacter` | `std/theories/dirichlet/lfunction.b4m` |
| `DirichletCharacter.changeLevel_eq_one_iff` | `anInducedCharacterIsPrincipalExactlyWhenTheOriginalIs` | `std/theories/dirichlet/character.b4m` |
