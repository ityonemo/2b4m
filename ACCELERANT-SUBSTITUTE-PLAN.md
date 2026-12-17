# `arithmetic(A <- B)` on a model citation — where a transferred accelerant step draws its laws

**Status: built.** User design 2026-12-16, on the branch `accelerant-substitute`.

## The idea

`[using model(M) src.thm]` re-proves `thm` through `M`. An accelerant step inside it states its laws
as the source theory does, while the model hands back those laws as it transfers them. When `M`'s
target sort is guarded, each transferred law gains a guard (`isInteger(n) -> …`) and no longer
matches the unguarded law the certificate states, so the step fails (PAINPOINTS 14).

The citation may say where such steps take their operations and laws from instead:

```
[using model(IntRatsAreInt) integer.euclidFromBezout arithmetic(integer <- rational)]
[using model(M) src.thm arithmetic(integer <- rational) polynomial(ring <- complex)]
```

`M`'s `:` lines already say what each symbol means. The substitution says only who supplies the
laws, which is what `<-` says in a `model` block.

## The rules

1. `acc(A <- B)`, written after the cited theorem, selects the `acc` steps of `thm`, and of every lemma re-proved for it
   under `M`, whose operations ORIGINATE in `A`. Origin decides, not spelling: a step written bare
   (`[using arithmetic gap]`) is selected when its operations are `A`'s. A step about another system
   is untouched at any depth, so ℕ indices inside a theorem about sequences stay ℕ's.
2. A selected step takes its well-known operations and laws from `B`, a theory or a model.
3. These are errors: `M` does not send `A`'s sort to `B`'s; `A` is listed twice for one accelerant;
   no step in the whole set is selected.
4. `acc` is `arithmetic`, `polynomial` or `assoc_commut`, each covering its `_quantified` form where
   it has one. No other accelerant reads a vocabulary by name.
5. `<-` is legal in a justification only after a model citation's theorem. `[using arithmetic(integer)]` means what it did.
6. The substitution is part of the transfer's identity, for `thm` and for each lemma re-proved under
   it. What `M` discharges with a fact of its own is left alone.

## The steps

1. **BUILT. `arithmetic` reasons over one sort.** The step's carrier is the sort its conclusion is
   about. Operations, equations, relations and quantifiers over another sort are opaque, a
   `(theory)` selector must name a theory of the carrier, and it supplies missing vocabulary as well
   as laws. Without this, "a step whose operations originate in `A`" has no definite meaning.
2. **BUILT. Substitution for `arithmetic` and `polynomial`**, with each error case as a fixture in
   `tests/cases/model/substitute/`. A model on the right of `<-` is resolved and checked, but no
   test has a model whose laws a certificate can use, so only its failing path is exercised.
3. **BUILT. `IntRatsAreInt` (`std/rational.b4m`) holds no laws for `arithmetic` or `polynomial`.**
   Its citations write `arithmetic(integer <- rational) polynomial(integer <- rational)` instead,
   and ℚ states `addSuccRight`, `addPrevRight` and `mulSuccRight` as theorems for the certificates
   to cite. The theorem of `tests/cases/model/substitute/two_systems.b4m` has a ℕ step beside a
   ℤ step, and the ℕ step keeps ℕ's laws. No std theorem about sequences is transferred this way yet.
4. **BUILT. `assoc_commut` names no laws.** It cites `<op>IsAssociative`, `<op>IsCommutative` and
   `<op>LeftSwap` named after the operator it reorders, found from the spelling the step writes:
   in the proving file, else down the spelling's alias chain. Its explicit triple is gone; the
   theories whose laws had other names state them under these (`std/real/vector.b4m`, and
   `std/group.b4m`'s `opLeftSwap`). `assoc_commut(A <- B)` is accepted.

## Left out until a case needs it

- A model discharging a THEOREM at its own declaration (`src.L <- localL`); only an alias of one can
  be discharged.
- `[using polynomial(SomeModel)]` in an ordinary proof, where a model supplies the ring.
