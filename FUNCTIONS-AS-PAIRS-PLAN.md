# Functions as sets of pairs — the payoff plan

**Status: steps 1-2 DONE, step 3 next.** `std/pair.b4m` and `std/relation-pairs.b4m` are
committed (`d1dc41e`), and the model stratum is **measured, not assumed** — see "What the
probes settled" below. The pair theory is HETEROGENEOUS, which this plan was not written for
and which is strictly more useful.

## What the probes settled (2026-11-26) — both named risks are GONE

The plan's §"Risk assessment" called the model stratum find-out-by-trying. It was tried:

1. **A function theorem TRANSFERS onto a pair carrier.** `model { function.Element: Pair,
   function.Fn: PairFn, … }` carried `function/invertible.b4m`'s `composeAssoc` across in one
   `[using model(M) function_invertible.composeAssoc]` step. `--axioms` reported it resting on
   the TARGET's axioms, and deleting one `<-` obligation failed with a sort-mismatch error —
   so the transfer is real, not vacuous.

2. **`std/function.b4m`'s header was WRONG about aliasing.** It claimed `sort Element =
   element.Element` pinned the sort against modelling, and that a second domain needed the file
   re-parameterized. False — an alias is identity-by-origin, which does not constrain what a
   model re-interprets. The header is corrected. Had it been believed, this step would have
   started with an unnecessary refactor of `function.b4m`.

3. **Two models over one source theory coexist.** `set.Element: Pair` (from imported
   `relation-pairs.b4m`) and a local `set.Element: Left` live in one file with no collision, and
   one theorem may mention both carriers.

4. **Stacked models are NOT a wall.** I twice claimed PAINPOINTS says chaining doesn't compose.
   It does not say that: `tests/cases/model/composed/composed_ok.b4m` chains `Top` →
   `middle.Mid` where `middle` models `inner`, and transfers through. The real recorded failure
   is one SORT-INCOMPATIBLE chain (ℕ→ℤ's cut→ℚ's cut). So the diagonal route — a diagonal `pair`
   model, composition defined over it, then a model onto `function.b4m`, each crossing ONE
   boundary — is the supported shape.

What is NOT yet probed: the **guarded** model (`sort Relation where isFunction`), which is
step 4's actual shape. Probe 1 used an unguarded stand-in sort. Guard relativization at scale
remains the one open question.

## The layering (corrected)

A function is not a kind of pair — it is a RELATION that is single-valued and total:

```
Pair  (std/pair.b4m)                               ✓ committed
  └─ Relation  (std/relation-pairs.b4m)            ✓ committed, 7 theorems
       └─ isFunction(r) = single-valued ∧ total    ← std/function-pairs.b4m, NEXT
            └─ model onto std/function.b4m         (guarded; transfers 17 theorems)
```

## The heterogeneous upgrade (user, 2026-11-26)

An abstract pair theory over TWO OPAQUE SORTS, instantiated per sort-pair by a `model` — the
same shape as `ring` → ℚ/ℝ/ℂ. No parameterized sorts needed, and I was wrong to think they
were: probed and verified, an abstract `aPairIsItsProjections` transfers onto a concrete
`(Complex, Real)` instance through a model block, strict check.

```2b4m
sort Left   sort Right   sort Pair
oper pair(a: Left, b: Right) => Pair
oper fst(p: Pair) => Left        oper snd(p: Pair) => Right
// + fstOfPair, sndOfPair, pairExtensionality
```

Cost per instance: ~15 lines of declarations plus a model block. The corpus is proved once over
the abstract theory.

**Why this matters more than the homogeneous version.** Step 2 below aliases
`set.Element = pair.Pair`, so a function ℂ → ℝ becomes a set of `(Complex, Real)` pairs — a
genuine CROSS-SORT function object. That is what PAINPOINTS #2 says `std` lacks, and what both
ε–δ limits and Dirichlet characters need (`examples/grh-lean/2b4m/GAPS.md`). The original plan
modelled pair-sets onto the existing single-sorted `Fn`, which cannot express that.

Note also that `std/real.b4m:9` records a standing decision to carry cross-sort structure by
carving a predicated subsort plus a guarded model rather than by a homomorphism. That decision
is about EMBEDDINGS between number systems; it is not an argument against function objects,
and the two can coexist.

The prerequisites are in place: `std/collection.b4m` handles collections/sets-of-sets, and
`functionFromGraph` (the tame ι) in `std/function.b4m` handles definite description. What
remains is the payoff those unlock.

## The plan

The textbook-faithful move is: a function IS a set of pairs, and that CONCRETE
construction is a `model` OF the abstract opaque `Fn` theory — so the whole `Fn`
corpus (composition-associativity, invertible⇒bijective, …) transfers onto the
pair representation for free. Same shape as group→ring→ℤ, applied to functions.
Direction matters: the model maps the abstract `Fn` theory's sort onto the
concrete pair-set sort, and the abstract corpus flows DOWN onto the concrete
objects.

Build order (each layer additive, no kernel change):
1. **`std/pair.b4m`** — a `Pair` sort, `pair(a, b)`, `fst`/`snd`, projection axioms.
2. **Sets of pairs** — alias `set.Element = pair.Pair`; `std/set.b4m` then gives
   `member(Pair, Set)` for free (the shared-`Element` design paying off exactly as
   intended).
3. **`std/function-pairs.b4m`** — the concrete pair-set layer the model maps onto:
   `isFunction(S)` (single-valued guard), `applyPair(S, a)` = the unique `b` with
   `pair(a, b) ∈ S` (an ι-term — uses `functionFromGraph`), `composePair`,
   `identityPair`. Prove each `Fn` axiom as a LOCAL theorem over pair-sets — notably
   `funcExtensionality` flips from axiom to *theorem*, discharged by set
   extensionality.
4. **The model** — `sort FunctionSubset = Set where isFunction`, then
   `model FunctionAsPairs { function.Fn: FunctionSubset, function.apply: applyPair,
   … }`. Guarded because the sort-mapping targets the predicated `FunctionSubset`:
   the relativization threads `isFunction(bound) ->` through every binder over the
   mapped sort, so transferred theorems come back relativized, and you discharge the
   guards at each cite (needs lemmas like `isFunction(f) ∧ isFunction(g) →
   isFunction(compose)`).

## Risk assessment (honest)

- **The `model` stratum is REVERSIBLE.** The pair theory + the `model` block + the
  transferred cites are an additive layer over untouched foundations. If the
  guard-discharge burden gets ugly or a transfer won't go through, delete the
  `model` block — the pair-set theory still stands on its own, and nothing
  downstream of the opaque `Fn` theory breaks (it is never modified). So concerns
  about guard relativization at scale and "is the transfer worth it" are
  *find-out-by-trying*, not *de-risk-first*: build it, roll back if it doesn't earn
  its keep.

- **The load-bearing foundation (definite description) is already in place.**
  `applyPair` is an ι-term, and `functionFromGraph` provides exactly that — so the
  non-reversible prerequisite that would otherwise need a spike is done. The
  element-extraction form (`theElement(pred)` = the unique `x` with `pred(x)`) is a narrow
  variant of the same schema shape; confirm it states cleanly against the N-ary schema
  machinery when §3 needs it. Not a gating unknown.

Net: architecturally sound and worth doing; the model layer needs no up-front
proof (roll back if it fails). Pick it up when a chapter makes functions-as-pairs
the natural next step.
