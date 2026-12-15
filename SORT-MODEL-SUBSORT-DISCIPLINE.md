# When to refine a sort, and when to declare your own

**Status: QUESTION PINNED, not answered.** Raised by the user 2026-11-30 after four
sort-shape decisions in one session, each measured rather than guessed. The criterion below is
a candidate, grounded in those four plus a survey of `std`'s refined sorts (eighteen today). It wants
testing against the whole corpus before it becomes a rule.

## The question

Three ways to introduce a sort that stands in some relation to an existing one:

```2b4m
sort FStar = Field where nonzero // REFINE: carve a subset by a predicate
sort Series // DECLARE, then model the other theory
sort Rat = rational.Rat // ALIAS: the same sort under a local name
```

When is each right? Getting it wrong is expensive in both directions — a refinement puts its
carving predicate in every caller's hands, and a declared sort needs conversions at every
boundary it crosses.

## The candidate criterion

**First ask: can you state the membership predicate at all?**

If there is no predicate — if the new thing is not a *selection* from the old one but the old
one *with more structure* — refinement is not merely costly, it is unstatable. Declare the sort
and relate the two with a `model`.

**If you can state it, ask second: should a caller ever have to mention it?**

A predicate every call site owes is a tax on every consumer. That question is answered by
measurement, not taste: count the obligations.

| case | criterion statable? | refine? | why |
|---|---|---|---|
| nonzeros of a field (`RStar = Real where nonzero`) | yes, `nonzero(x)` | **yes** | a genuine subset of a fixed carrier; callers already reason about nonzeroness |
| the integers inside ℚ (`IntRats = Rat where isInteger`) | yes | **yes** | same shape |
| a geometric series | yes — `exists r; forall i; term(g, i) = pow(r, i)` | **legitimate, but not taken** | well-formed, and the predicate is decidable in the sense that matters. Skipped on cost: conversions at every boundary, and the ratio would have to live on the sort |
| a series vs a sequence | **no** | **no** | EVERY sequence is a series, so the predicate is vacuous. Seriesness is not a property of the sequence — it is the extra structure (`sumUpTo`, `summableTo`) layered on top. Nothing to select |
| a function vs a relation | yes, `isFunction(r)` | **no, and measured** | the criterion is perfectly statable; refinement was still wrong. ~196 obligations across 19 files, because every application, every theorem antecedent and every file above it had to mention the predicate |

The last two rows are what make this a real question rather than a slogan. "Can you state the
criterion" is NECESSARY but not SUFFICIENT: the function case passes the first test and fails
the second.

## What the corpus does today

Eighteen refined sorts, and they are strikingly uniform — every one carves a genuine subset of
a fixed carrier:

```
RStar = Real where nonzero              QStar = Rat where nonzero
FStar = Field where nonzero             CStar = Complex where nonzero
NonNegInts = Int where nonneg           IntRats = Rat where isInteger
IntReals = Real where isInteger         NatRats = Rat where isNatural
NatReals = Real where isNatural         RatReals = Real where isRational
NotMinusOneReals = Real where isNotMinusOne
SubGroup = Group where inSubgroup       ZnUnits = Zn where isUnit
InvertibleFns = Fn where invertible     FiniteSupportPerms = Perm where hasFiniteSupport
AElements / HElements / KElements = Element where inA / inH / inK
```

The predicate always answers "which of these?" about things that already exist. None of them
adds structure.

Against that, the declare-and-model cases from this session — `Fn` (primitive, two-sorted),
`Series`, `Seq`, `IndexMap` — are all relations BETWEEN structures rather than selections from
one.

## What the investigation needs

1. **Audit the eighteen.** Does each actually want refinement, or are some paying the
   obligation tax unnoticed? `InvertibleFns = Fn where invertible` is the one to look at first: it is a
   refinement OF a sort that was itself just de-refined for exactly this reason.
2. **Count the tax.** For each refined sort, how many call sites mention its predicate? The
   function re-root measured ~196; nobody has measured the others.
3. **Test the criterion's edges.** `FiniteSupportPerms = Perm where hasFiniteSupport` and
   `ZnUnits = Zn where isUnit` are selections, so the criterion says refine — but both are also
   group structures in their own right, which is a declare-and-model smell.
   `std/group/factor.b4m:18-19` already notes the distinction mod-n draws (`sort Zn` bare beside
   `ZnUnits = Zn where isUnit`), so there is prior reasoning to recover rather than invent.
4. **Settle the alias case.** `sort Seq = <some>.Seq` appears 52 times across `std` rather than
   modelling. When is an alias right, given it binds a FIXED-SORT symbol and so cannot be
   retyped? `std/integer/sum.b4m` and `std/integer/product.b4m` are the instructive pair: both
   alias ONE `Seq` and model the abstract fold differently, which is the case an alias serves
   well.
5. **Write the rule into `.claude/rules/std-guide.md`** once it survives all that.

## Mechanics worth knowing before deciding

- **A model retypes a TRANSFERRED PROOF, not a locally-written statement.** A file that must
  write statements in its own vocabulary has to DECLARE its sort; aliasing the generic one is a
  sort error however the model maps. What DOES cross is a theorem — which is why separating
  `Series` from `Seq` cost nothing: the sequence theory's pointwise builders are theorems, so
  they lift one line each.
- **A schema argument does not cross a model either.** Instantiate the LOCAL schema, which the
  model discharges into the generic one.
- **A refined sort's predicate reaches the DISCHARGED CONCLUSION.** A conclusion is elaborated
  outside any `assume`, so a guard there must come from the antecedent and threads through
  every `generalize`/`discharge` restatement. This is most of the obligation tax.
