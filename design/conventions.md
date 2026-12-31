# 2b4m proof-writing conventions

Proof labels, names, variables, import names and model mappings are in `../agents/style-guide.md`, which
is canonical for them. This file covers everything else.

These optimize for the two audiences of a `.b4m` file: an LLM writing it and a human
reviewing it. Most are style, normalized by `2b4m fmt`; a few are checker-enforced where
noted. `examples/peano.b4m` is the living exemplar. For the language itself — every keyword,
every tactic's surface and errors — see `../GUIDE.md`.

## File layout

Order: header comment → imports → aliases → sorts → constants → functions → predicates →
axioms → theorems. In larger files, section comments
(`// -- axioms ----`). The header comment states what the file is and what it proves.

**A theory and its sub-theories.** A theory that grows past one file becomes a ROOT
`std/X.b4m` beside a directory `std/X/` holding its sub-theories (`std/integer.b4m` +
`std/integer/ordering.b4m`, `std/integer/divides.b4m`, …). The root forwards its
sub-theories' results with `fact` exports (`fact gcdGreatest = integer_divides.gcdGreatest`),
so a consumer writes `theory integer` and reaches the order, the division algorithm and gcd
without knowing which file proved which. Forward the **takeaway results** — what someone
reasoning about the theory reaches for; a `lemma` is not exported, so it is never forwarded.

**Import the root or a sub-theory?** The root is the default route into a domain, from
outside it and between its own sub-theories:

- **From outside a domain, import its root:** `std/peano.b4m`, not `std/peano/ordering.b4m`.
- **Exception — a PARALLEL sub-theory.** A sub-theory may import the corresponding sub-theory
  of another domain directly, whether or not the two share a name: `std/real/power.b4m` imports
  `std/peano/power.b4m`; a vector space is a module over a field, so `std/real/vector.b4m`
  imports `std/ring/module.b4m`; and a module is a ring acting as a group acts, so
  `std/group/action.b4m` and `std/ring/module.b4m` correspond.
- **Exception — a COMMUTATIVE layer.** Commutativity is a layer of its own over its
  structure (`std/monoid/commutative.b4m`, `std/group/abelian.b4m`, `std/ring/commutative.b4m`), and the root states
  none of it, so that a theorem of the root holds without it. Import the layer directly,
  from inside the domain or outside it: a model discharges its axiom where the layer
  declares it, in the same block as the root's (`monoid_commutative.opIsCommutative <- …`
  beside `monoid.opIsAssociative <- …`), and a proof that needs it cites the layer.
  A sub-theory's theorem that needs commutativity as well stays in the sub-theory, which
  imports the layer: an order (`std/monoid/ordering.b4m`'s `lessThanCancelRight`), a power, an
  element's order, a Klein four-group. The layer holds what needs commutativity alone.
- **Exception — a SPECIALIZATION of the root.** A sub-theory that is the root under an extra
  assumption, or with two of its sorts identified, is not forwarded: the root states none of
  it, and a consumer imports the sub-theory directly, from inside the domain or outside it.
  The commutative layers above are the first kind. `std/relation/homogeneous.b4m` is the
  second: relations on one sort, a model of the two-sorted `std/relation.b4m`, which would
  import its own model to forward it.
  A theory built on a specialization goes the same way: `std/function/invertible.b4m` and
  `std/function/iterate.b4m` stand on the one-sorted `std/function/homogeneous.b4m`, so the
  two-sorted `std/function.b4m` forwards none of the three and a consumer imports each directly.
- **Exception — what is not the root's EVERYDAY VOCABULARY.** A root speaks for one sort, and
  forwards what anyone reasoning about that sort reaches for: for ℤ, the order, divisibility
  and gcd. Two kinds of sub-theory fall outside that. The root need not forward them, and a
  consumer imports them directly, from inside the domain or outside it:
  - **A derived structure**, which creates a new sort: ℤ[x] (`std/integer/polynomial.b4m`), ℤ_n
    (`std/integer/mod-n.b4m`), sequences, functions, a factor group. It is a root in its own
    right, and its own sub-theories are reached through it by these same rules.
  - **A detailed corner**, which stays on the root's sort but is about one specific result or
    construction: the Chinese Remainder Theorem (`std/integer/chinese-remainder.b4m`).
- **Exception — an EXAMPLES file.** `<name>-examples.b4m` exists to exercise the theorems of
  `<name>.b4m` by name, so it imports that one file directly (`std/mat/power-examples.b4m`
  imports `std/mat/power.b4m`), whether or not the root forwards its names.
- **Within a domain, cross between sub-theories through the root.** If
  `std/real/polynomial.b4m` needs a result from `std/real/units.b4m`, it imports
  `std/real.b4m` and cites the root's export. (A sub-theory importing its own root is fine:
  files may import each other cyclically; only proofs may not cycle.)
- **If the root does not forward what you need, and it is everyday vocabulary, add the
  export to the root** rather than importing the sub-theory around it.

## Writing `std`

Three rules make `std` `std`.

**1. Well-known constants and operations take the name of the domain of discourse**, which
is usually the subdirectory — but some domains are rooted differently (a polynomial file is
about `R[x]` parameterized over its coefficients, so the directory records WHICH
coefficients, not the subject).

In `std/<theory>/*` or `std/<theory>.b4m`, that theory owns the unmodified names. A
**visiting** theory's symbol takes its sort as a SUBSCRIPT SUFFIX (the subscript rule in
`../agents/style-guide.md`) — never a bare letter:

```2b4m
// in std/integer/embedding.b4m — ℤ is the theory, ℕ is visiting
const ZERO      = integer.ZERO        oper add     = integer.add
const ZERO_NAT  = peano.ZERO          oper addNat  = peano.add
```

**Never qualify a name nothing competes for.** `lessThanNat` in a permutation file guards
against a `lessThan` that does not exist and reads as a collision where there is none. If
no local declaration claims the bare name, take it.

**2. No totalizing functions** — unless the standard mathematical convention for THAT
function or predicate *is* total (`gcd(0,0) = 0`, `0! = 1`): the test is whether mathematicians
themselves write the value for this very operation, not whether a total form would be
convenient. A function that is undefined somewhere gets a `requires` guard; inventing a value
at the gap makes every downstream theorem quietly weaker than it reads. A value supplied only
to satisfy the engine (a graph for a total sort, a helper arm off the domain) is invented, and
is not excused by a comment; state the fact on the domain instead.
The one admitted construct is a graph built INSIDE A PROOF to extend a map to the total `Fn` that `hasSize` is defined through (`anInjectiveMapOntoASubobjectPreservesTheSize` in `std/peano/sized.b4m`): the bijection of a size is a function of the whole universe, so its off-image value exists, and no exported statement reads it. A file states its reason in the header.

**3. Alias what exists; declare bare only what is new.** A file that re-declares a symbol
its import already provides creates a second entity that merely looks like the first.

## Choice is a last resort

`std/choice.b4m` states the axiom of choice, the well-ordering theorem and Zorn's lemma as
axioms. A proof does not use one unless it absolutely must.

- **Look for a choice-free route first.** Most uses of choice have one: well-order the
  degrees instead of picking a point for each, take the least element of a nonempty set of
  naturals, use a countable construction that names its choices.
  `std/real/continuity/extreme-value.b4m` is the model.
- **A file that imports `std/choice.b4m`, or cites one of its three axioms, says why in its
  header**: which theorem needs choice, and the known mathematics that shows it (the theorem is
  equivalent to choice or to a weaker form of it, or is known to fail without it). Necessity is
  judged against that known mathematics and nothing else. If the theorem is frontier mathematics,
  so that nothing is known about whether it needs choice, the header says so and necessity is
  not assessed. A diff that adds such an import or citation without that header is a defect.
- **The weakest form wins.** If countable or dependent choice, or a choice from a family
  with a canonical member, is enough, state and use that, and leave the full axioms to a proof
  that cannot do without them.
- **Never in `std/` by convenience.** The case this rule is for is a proof that reaches for
  choice because that is short, not because it is needed. `--axioms` lists exactly which theorems
  rest on choice; a growing list is a signal to look for the route that avoids it.

## Literate `.md` structure

In a literate transliteration, introduce each component where the prose reaches it, rather
than hoisting every declaration to the top. The file reads as exposition, so a sort appears
where the text introduces the concept and an axiom where the text states it. The test is
whether it reads naturally as prose, not a mechanical rule.

Imports still come first — they are not exposition.

## Comments carry the "why"

Not required, but expect an LLM to be prompted with a comment block and asked whether the
theorem below it is correct.

- A theorem whose proof idea is not plain from its steps gets a **strategy comment**: the idea
  in a line or two (`// Strategy: induction on b with prop(k) := forall a. ...`). A reviewer,
  or a future session with cold context, should never reverse-engineer intent from the steps.
  A proof that says it all — one step reading the fact off a model, a definition or an import,
  or a short direct argument — needs none.
- Inside proofs, **phase comments** mark structure: `// base case: ...`.
- Comments explain *why*; steps state *what*. Don't paraphrase a step in its comment.
- Statement-level quirks get a comment (why a quantifier order was chosen, say).

## The orientation of a `neg` fact

**A `neg` fact's ORIENTATION is fixed: `neg(...)` on the LEFT, pushed inward on the RIGHT.**
Every one of them has this shape — `neg(add(a, b)) = add(neg(a), neg(b))`,
`neg(neg(a)) = a`, `neg(sub(a, b)) = sub(b, a)`, `neg(succ(n)) = prev(neg(n))`,
`neg(prev(n)) = succ(neg(n))`, `neg(ZERO) = ZERO`, `neg(cls(a)) = cls(negInt(a))`. The
left-hand side is a `neg` applied to a compound term; the right-hand side is that negation
distributed to the parts.

`mulNegLeft` / `mulNegRight` / `negMulNeg` are a DIFFERENT family and not covered by this:
their subject is the product, so `mul(…)` leads and the `neg` factors sit inside it
(`mul(neg(a), b) = neg(mul(a, b))`).

This is also the orientation `polynomial`'s generated proofs expect, so a `neg*` fact stated
backwards makes `polynomial(<theory>)` fail with "step claims … but the theorem derives …".
Where a proof needs the other direction, add a `symmetry` step at the site; do NOT add a
second theorem for it.

## Binder order

The order of a statement's `forall` binders is free: a permuted universal says the same thing. A
model's `<-` discharge compares binders in order, so a discharger listed in a different order
than its axiom fails `check`, and is fixed by restating it in the axiom's order.

## Left-axiomatic — pick the LEFT law as the primitive

When a symmetric operation has a Left/Right pair of laws and one side is **derivable from
the other**, axiomatize the LEFT and prove the RIGHT. It is the foundational choice
(`peano.b4m` sets it, everything above inherits), it matches the textbook statements, and
one primitive side keeps the axiom set minimal — a `model` then supplies only the LEFT laws
and the RIGHT ones materialize for free.

For a recursive `oper` this means the recursion equations are left-recursive: `ZERO`/`succ`/
`prev` sit in the first slot. (For `mul`, note the extra summand flips with the side: left
`mul(succ(a), b) = add(mul(a, b), b)` adds the *second* factor, where the right mirror adds
the first.)

**Exception — genuinely independent sides stay axioms.** `std/function/homogeneous.b4m`'s
`inverseLeft`/`inverseRight` (a map can have one one-sided inverse without the other) are
correctly a two-axiom pair. Don't collapse a pair you cannot derive.

## Proof variables

- **No shadowing — checker-enforced.** No introduced name (quantifier or lambda binder,
  parameter, fix/unpack variable) may reuse a visible one.
- When generalizing a statement variable with `fix`, reuse the statement's own binder name.
  Binder hints and fix-variables don't collide — hints carry no identity.
- Induction variables are named `k`, matching the schema's conventional parameter.
- Names must be fresh per proof (checker-enforced). When a conceptual variable is re-fixed
  in a disjoint subproof, index it: `a`, then `a2`.
- When restating a fact whose binders would shadow, rename them freely — alpha-equivalence
  ignores hints.

## Imports

- Imports come first. Everything imported is referenced **qualified** (`peano.Nat`) or via
  an explicit alias (`sort Nat = peano.Nat`). There is no wildcard `open`.

## Layout of steps

Each step is three lines — the `@`-sigiled label alone, then the formula, then the bracketed
justification, the latter two aligned two spaces under the label:

```
@conclusion |
  forall n: Nat; add(n, ZERO) = n
  [using instantiation induction((fun k: Nat => add(k, ZERO) = k)) base step]
```

The `@` marks a definition and sits at the left margin, so labels form a scannable gutter
column; citations of a label stay bare.

- Two-space indent per block depth; no blank lines inside a proof. A phase comment marks a
  phase.
- **Layout tokens are not overhead**: structure gives both the reviewer and a generating LLM
  room to think. Do not compress for token frugality.

## Canonical layout

`2b4m fmt` prints a file from its parsed tree, so layout is a function of what the file says,
never of how it was typed.

**Blank lines** appear only between top-level items, and never two together:

- on each side of a fact (`axiom`, `hole`, `theorem`, `lemma`, `exercise`) and of a `model`;
- on each side of a comment block, except that the block directly above a fact or a `model`
  belongs to it and touches it;
- where a train of declarations changes kind (`sort` to `const`, say). Within a train there are
  none. `fact X = ns.y` aliases are a train like any other.

A blank line between two comment blocks is the one the author decides: it is what keeps them two.

**Line breaks** depend on width. A construct that fits in 100 columns is one line. One that does
not breaks at its outermost operator: a quantifier's body goes to the next line two columns in (four, in the implicit clause of a definition block, as `fmt` lays it out),
each operand of a `->`/`and`/`or` chain takes a line with the operator at its end, the right side
of an `=` goes below it, and a call's arguments or a justification's words fill the lines they
need. A line indented past 40 columns gets 60 columns of its own instead of the 100 limit.
One break is never taken: between a justification's rule word and its head, so `[by cite X]`,
`[using theory(m) X]` and `[using model(M) src.X]` keep the cited name on the rule's line however long
the line runs, and a grep for the rule and the name finds every citation. Arguments and words after the
head wrap as usual.

**Comments** are `// text`. Their text is never rewrapped. `fmt` also leaves a `///` or `//!`
marker as it finds it; neither is a form this corpus uses.

**Parentheses** are kept as written, except around a lone name or call, or doubled.
