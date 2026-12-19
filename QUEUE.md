# Work queue

**The ORDERED near-term sequence.** This file answers "what next?" — one list, in order, with
the blocking relationships named. It is deliberately short.

**An item lives in exactly ONE file.** When work is queued it MOVES here from `PINNED.md` and
is deleted there, so entries below are self-contained — there is no "see PINNED for detail".
`PINNED.md` keeps what is *not* scheduled: an unordered pool of independently-startable items.
If something here gets deprioritised, move it back.

**Completed entries are DELETED, not ticked** — the commit history records what happened. Keep
each entry's "blocked by" accurate, because that is the part that rots fastest and the part a
reader actually needs.

---

## Next: one printer of 2b4m source

`2b4m fmt` prints a parsed file through the AST's `render` methods (`src/ast.zig`), which read
the tree as written, comments included. `debug accelerant` prints a GENERATED certificate through
its own `Renderer` (`src/debug/accelerant.zig`), because a synthetic declaration's tokens have no
source text: their names live in the interner, and no parentheses are recorded, so it has to work
out where they are needed. The same construct can therefore come out in two layouts.

Giving `Canvas` a way to spell a token that has no source, and the `render` methods a way to add
the parentheses a generated tree needs, would let the certificate printer go.

### Other, unordered

- **A `--library` check for lawless vocabulary.** Fail on a library-declared `oper` or `pred`
  that no axiom or definition constrains, and on a `macro` nothing in the library uses. A
  lawless operation is mapped by a model and transfers nothing, and nothing says so: ℚ[x]'s
  `mulRatPoly` was mapped but lawless, found only when `fieldpoly.convolution` rejected a
  `QPoly`. Build it like the unused-model check (`collectUnusedModels` in `src/root.zig`, its
  error block in `src/main.zig`). The six restated `convolution` blocks and the per-carrier
  `Seq` sorts stay: the no-parameterized-sorts ruling forces them.

- **Two size bridges in std/group.** An isomorphism preserves `size`, |G| = |H|: reuse
  `std/set/self-map.b4m`'s "a bijection carries a size" along φ (Theorem 9.6 (4) and (5) have
  the same shape). And a `size` form of Lagrange, |G| = [G:H]·|H|, derived from
  `lagrangesTheorem`'s listing form in `std/group/lagrange.b4m`.

- **A short form of `definition`, beside the long form.** The long form restates the symbol
  twice, in the head and again on the clause's left (`definition double(n): double(n) = add(n, n)`).
  Consider a short form that writes the head once, `definition double(n) = add(n, n)`,
  `definition TWO = add(ONE, ONE)`: explicit and
  non-recursive by construction, so it needs none of the long form's shape checks. Decide whether
  A one-clause `pred` already has this shape (`pred isZero(n: Nat) iff n = ZERO`); the question
  is `oper` and `const`. the long form then stays for anything the short form cannot say.

- **Nonlinear real decision beyond `polynomial`.** `arithmetic` decides linear facts and
  `polynomial` ring identities; nothing certifies a nonlinear INEQUALITY (an SOS /
  Positivstellensatz certificate) or entailment from polynomial hypotheses (a Gröbner basis).
  Decide whether either is wanted, once a concrete proof needs it.

- **Judson's Chinese Remainder Theorem.**
  - Judson proves it over the integers as simultaneous congruences in §16.5
    (`vendor/aata/src/rings.xml`, "Chinese Remainder Theorem").
  - aata stops at §16.4, and `aata/7.2-public-key-cryptography.md` leaves RSA's non-unit case as
    prose because CRT is unavailable.
  - Not urgent unless the GRH work needs it. The GRH Lean reference (`examples/grh-lean`) uses
    CRT in 17 files, mostly in the ideal/ring form (comaximal ideals, places, adeles, polynomial
    jets).
  - So a std version should be the ring/ideal CRT, with Judson's integer statement as its ℤ
    instance, transcribed into `aata/16.5-…` when the chapter is reached.

- **Assess `polynomial(model(M))` across the corpus.**
  - The idea: let `polynomial` read the ring structure through a model's own `:` map, so it runs
    over a polynomial carrier whose operations are `addP`/`mulP`. Today it binds
    `add`/`mul`/`ZERO`/`succ` by well-known name and reports `the goal has no add/mul structure`
    there.
  - A misbound operator then becomes a model error, caught where models are checked, rather than
    a tactic normalizing nonsense.
  - Before building, measure how much it would collapse:
    - the hand-written ring-algebra steps over polynomial carriers (each polynomial layer states
      its own distributivity, identity and negation lemmas because no tactic supplies them);
    - the explicit steps written where a proof moved down a layer and lost its scalar-layer
      `polynomial` step. For example, porting `theNegationIsTheMinusOneScaling` from ℚ[x] to the
      ring layer turned one `[using polynomial(rational)]` into `ring.mulNegLeft` plus
      `mulOneLeftR`.
  - Open design questions:
    - can the canonical expansion run in the source theory and transfer, or must it run in the
      target?
    - how does it sit with the `--fast` boundary, where `model` already drops the per-axiom
      coverage check?

## Last: GRH

**Blocked by:** clearing out `PAINPOINTS.md`, this file and part of `PINNED.md` first.

The target is the five statements of `examples/grh-lean/grh/src/Statements.lean`. Steps 1-4 of
`examples/grh-lean/2b4m/README.md` are built: series and convergence, functions between two
sorts, Dirichlet characters, and the L-series converging for Re(s) > 1
(`std/theories/dirichlet/lseries.b4m`). Step 5, the analytic continuation that Mathlib's
`LFunction` is, is not. `examples/grh-lean/2b4m/GAPS.md` lists the open design questions, and
`ABSTRACT-INTEGRAL-PLAN.md` is scheduled within this work.

The user has a specific strategy for this; it is to be written here when the work starts.
