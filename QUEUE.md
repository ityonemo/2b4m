# Work queue

**The ORDERED near-term sequence.** This file answers "what next?" — one list, in order, with
the blocking relationships named. It is deliberately short.

`PINNED.md` is the different thing: an unordered POOL of independently-startable items, each
re-probed against the tree. An entry here usually points at a PINNED item for the detail; when
it does, PINNED is the source of truth for *how* and this file only fixes *when*.

**Completed entries are DELETED, not ticked** — the commit history records what happened. Keep
each entry's "blocked by" accurate, because that is the part that rots fastest and the part a
reader actually needs.

---

## 1. Unify the polynomial `power` structure

**Blocked by: nothing. Next up.**

Four polynomial files declare their own `power`, all oriented `mul(a, power(a, prev n))` — the
opposite of every carrier-level power in the corpus. `d/dx xⁿ` therefore cannot be cited against
`revalUpTo`, which blocks entry 2.

| file | symbol | role |
|---|---|---|
| `std/field/polynomial.b4m:2738` | `power` | the model SOURCE |
| `std/real/polynomial.b4m:95` | `power` | discharges `fieldpoly.power <- power` |
| `std/complex/polynomial.b4m:103` | `cpower` | discharges `fieldpoly.power <- cpower` |
| `std/rational/polynomial.b4m:738` | `qpower` | discharges `fieldpoly.power <- qpower` |

**This is NOT duplication to delete, and that matters for how it is done.** The three concrete
files must each supply a definition block to discharge `fieldpoly.power` arm-for-arm
(memory `definitional-discharge-in-models`), so **all four change together or the model stops
discharging.** Not stageable.

Two measured constraints:

- **The ~106-line termination proof in each file STAYS.** A definitional axiom is overloadable
  only by a definition, so `power` cannot become an alias of the carrier's primitive — probed,
  and the error is explicit: *"'power' discharges the definition 'fieldpoly.power', so it must
  itself be a definition block"*. The win is correct orientation and citability, NOT line count.
- `revalUpTo`'s own termination machinery is INDEPENDENT of `power`'s — `power(a, prev k)`
  appears only as a value in its payload, not as a recursive call. So this change does not
  disturb it.

ℕ's `powerSucc` was the same defect one layer down and is already fixed (`2e73809f`); that flip
is the worked precedent, including the lesson that `aata/` needs grepping too — three
occurrences in `2.3-primes-exercises.md` and two integration tests asserted on the old output.

**Open sub-question, decide before editing:** whether `field/polynomial.b4m` should declare a
`power` at all, given it duplicates `field/units.power`. Adjacent to memory
`polynomial-layering-stops-at-ring` (user ruling: no abstract D[x]/UFD[x]).

## 2. Finish the polynomial work

**Blocked by: entry 1.**

`revalUpTo` by induction → all of polynomial differentiation; polynomial CONTINUITY is unblocked
by the same transfers. See `PINNED.md` item 8.

The ingredients are in place and should not be re-derived:

- Linearity of the derivative is PROVED — `theSumsDerivativeIsTheSumOfTheDerivatives` and
  `theScalingsDerivativeIsTheScaledDerivative` (`34cba476`, `f735997b`), with the two
  quotient lemmas they needed.
- `d/dx xⁿ⁺¹ = (n+1)xⁿ` is PROVED (`89b72119`).
- `rEvalZero` / `rEvalSucc` already exist, and `rEvalSucc` is a clean `succ`-form recursion with
  the `k != NAT_ZERO` guard discharged — so the `peano.prev` descent never reaches the proof.
- The USER DECIDED the bridge file is **`std/real/polynomial/function.b4m`**: `revalUpTo(p, a, k)`
  is a term in `a` while `isDerivativeAt` takes an `Fn`, and neither existing file can state the
  builder (`real/function.b4m` cannot know `RPoly`; `real/polynomial.b4m` does not import
  function theory). The builder itself was probed green there before being backed out.
- MEASURED: `functionFromSpec` IS citable cross-file as `function.functionFromSpec(...)`; only
  the BARE spelling fails to resolve (`f6145bc3`). An earlier claim that a schema "cannot be
  reached by alias" was wrong.

## 3. The refactor

**Blocked by: entry 2.**

Scope to be pinned down when it starts — the user named it as a queue entry without detail.
Candidates already recorded: `PINNED.md` items 3 and 4 (`ring.negAdd`'s orientation,
`definitionOfSubtraction` removal), and memory `architecture-refactor-roadmap`.

## 4. Carathéodory / the chain rule

**Blocked by: entry 3.** The user chose this route over the classical one; the design question
`PINNED.md` item 9 still presents as open is SETTLED.

Needs, in order: a pointwise COMPOSITION builder (now the TENTH — item 9 still says ninth, which
is stale since `aPowerFunctionExists` took that slot), the Carathéodory characterization ("there
is a CONTINUOUS φ with `f(z) − f(a) = φ(z)·(z − a)`"), the equivalence theorem, then the chain
rule as `φ_f(g(z))·φ_g(z)` with no case split anywhere.

---

## Queued behind the above, with no order fixed yet

- **Goursat/Cauchy** (`PINNED.md` item 6), then **Heine-Borel** (item 7). User noted "sets of
  sets are a thing", which reframes family unions as ordinary work rather than a blocker.
- **A cleanup pass** the user asked for: codebase, memory, `PAINPOINTS.md`, `PINNED.md`, and
  **an official `AGENTS.md`**. Known debt to fold in: `PINNED.md` items 8 and 9 carry stale
  details (the "ninth builder", the schema-alias claim, item 9's settled decision presented as
  open); the duplicate `intheory aPointwiseSumOfSummableSeriesSumsToTheSum` in
  `std/complex/sequence/series.b4m`; the `cexp` spelling collapse (59 sites, cosmetic); a marker
  for definition-in-long-form axioms, deferred to `definition-reform`.
- **`.git/hooks/pre-merge-commit`** is still not installed, so no merge has ever been
  strict-swept (`PAINPOINTS.md` 51). Left for the user deliberately — it is their tooling.
