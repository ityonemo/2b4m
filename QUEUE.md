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

