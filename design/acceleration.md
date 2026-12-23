# Accelerated-tactic registry

An **accelerated tactic** is a decision procedure whose verdict can be provisionally
accepted without a kernel derivation.  This primarily serves to prune the evaluation
tree in `--fast` mode.  In strict mode, an accelerated tactic should be able to
generate a "certificate", which is a inspectable, machine generated theorem that
gets checked and placed in the internal pool of facts.

For each tactic's surface syntax, examples and errors, see `../GUIDE.md`. This file is
about the trust boundary.

The trust is disclosed, never silent:

- the summary's second line is the run's verdict, `— fully verified` for a strict run (`— fully verified with
  citations` when it rests on a cited `hole`) and `— fast-checked` for any run that trusts a
  word, whether or not a step used it:

      OK: 9 declarations, 5 facts proved
        — fast-checked

  The verdict is the run's, not a theorem's: an admitted step may sit in any proof the run
  reached, including one in another file or one re-proved under a model;
- by default `2b4m check` **accepts no accelerated verdict**: every accelerated step must
  produce a certificate the kernel checks, and one that cannot is a located error. The
  verdict alone is accepted only under `--fast`.

A cross-file `theory` citation is itself a `using` word: under `--fast` (or
`--fast-only theory`) the citation is *admitted* by matching the cited
statement, disclosed alongside any accelerant admissions. This trusts the cited
STATEMENT: the citation does not demand the proof behind it, so a broken proof in the
imported file passes until a strict run, or that file's own check, demands it.

Tactics are **certificate-first**: an invocation that can emit ordinary kernel steps does
so and stays kernel-checked. `arithmetic`'s certificates come from an ordered
**certifier chain** (equation/order/exists → Farkas → Cooper-replay → mixed-skeleton),
walked first-success-wins; each link either emits kernel steps or **declines with a
reason**. When every link declines, the default is a hard error listing each reason, so a
valid goal on a thin theory names the missing symbol or lemma to add:

    error: 'arithmetic' is valid but no certifier could prove it here:
      - equation/order/exists: form not in certification scope
      - mixed-skeleton: form not in certification scope
      - farkas: theory lacks symbol 'lessThan'
      - cooper: form not in certification scope
    use --fast to accept the accelerated verdict

A tactic is acceleration-shaped precisely when it depends on a well-known stdlib
function and presumes its behavior — the acceleration discloses that
presumption; the theory argument (`polynomial(peano)`, `arithmetic(peano)`)
pins it to a vetted theory.

## Rules for `--fast` evaluation truncation

`--fast` may succeed where strict fails in exactly these cases:

- **No certifier covers the goal.** The decision procedure determines the goal is true but
  no certifier can build a proof of it. (Resolved by naming a manual `fallback(thm)`.)
- **A trusted fact of ANOTHER file is incorrect.** A cited, well-known, or `fallback` fact
  from another file is trusted on its STATEMENT but not checked; strict demands the proof
  behind it and may find it does not hold. A directory sweep proves that fact as a root of its
  own file, so this gap closes there.

**A fact of the proving file is not trusted.** A theorem or lemma this file declares, taken
by an accelerant as an input (a `specialize` head, `tautology`/`chain`/`simplify`/
`quantifier_negation`/`disequality_symmetry`/`linear_combination` refs, `assoc(lemma)`, `extensionality`'s lemmas, `arithmetic`'s refs and
`fallback`), has its proof demanded in the read pass, exactly as a kernel `by cite` does
(`Prove.trustedReadPass`). A lemma is proved only when something demands it, so trusting one
would leave a broken lemma reached only through an accelerant unproved in `--fast` alone.

The same holds for the laws `arithmetic` and `polynomial` cite by WELL-KNOWN NAME
(`Tactic.wellKnownFacts`) when no theory selector sends them elsewhere: every one this file
declares is demanded, except one already being proved, which is skipped so that a file proving
its own laws with these tactics does not make them wait on each other. **This is the one place
`--fast` may fail where strict passes:** a strict check of ONE named theorem does not reach a
broken law its certificate never cites, while `--fast` demands every law. A file or `--library`
check proves every theorem, so the two modes agree there.

A decision's "no" must be read for WHAT IT ESTABLISHED. A genuine countermodel adjudicated
the statement and found it false — both modes reject. A refutation resting on an **abstracted
opaque subterm** (`sumTo(succ(k))`, `mul(a, b)`) adjudicated *nothing*: the decision replaced
the subterm with a fresh variable free to range, so the "countermodel" is an artifact of that
abstraction, and a cited premise may well pin the subterm's value. That is an **abstention**,
and it is neither a rejection nor an admission. Both modes proceed to the certifier: a
certificate, or a matching `fallback(thm)`, carries the step, and `--fast` then admits it
without emitting the proof; otherwise the step fails in both modes, naming the unknown term.

Rejecting an abstention outright would lower strict to the decision's reach and fail goals that
are true and certifiable; `examples/gauss.b4m` is the gate for that. Admitting one would let
`--fast` accept a false goal, `lessThan(mul(a, b), ZERO)` for instance. A defined constant read
through its clause is not an unknown: a countermodel assigning it is a real refutation.

## Where the boundary falls, per word

`--fast` runs the proof's shape checks and each accelerant's own interface — including its
DECISION — and declines only to EMIT and kernel-check the certificate.

**The one-line rule: the decision is a FILTER, the certificate is the AUTHORITY, and
`--fast` keeps every filter and drops the authority.**

| word | KEPT under `--fast` | DROPPED |
|---|---|---|
| `arithmetic` (+`_q`) | premise resolution; well-known symbol binding (incl. `nonneg`, which picks the ℕ-vs-ℤ fragment only when its theory's `nonnegAll` licenses it); the Presburger/mixed **decision** — admits on `.valid`; on an ABSTENTION (a countermodel resting on an abstracted opaque subterm, above) runs the certifier chain or `fallback(thm)` and admits only what they carry; fails on a genuine countermodel or an over-limit shape (atom cap, work budget, overflow) | the kernel certificate; `fallback(thm)` is consulted only after an abstention |
| `simplify` (+`_q`) | cited rule STATEMENTS (via `elaborateFactStatement`, no ProveTask); rule orientation; **both sides normalized to a shared normal form** | the `EqCert` join certificate |
| `polynomial` (+`_q`) | goal has add/mul structure; ring vocabulary completion (`completePolyOps`, demanded in the read pass); **both sides canonicalized to one form** | `finishReorder`'s certificate |
| `assoc` (+`_q`) | the lemma ARGUMENT's statement and its `f(f(a,b),c) = f(a,f(b,c))` shape; **both sides right-nested to one normal form** | `finishReorder`'s certificate |
| `assoc_commut` (+`_q`) | no arguments; where its laws are; cited rule statements; distribution pre-pass; **both sides sorted to the same summand multiset** | `finishReorder`'s certificate |
| `tautology` | premise step resolution; **`smt.tautology` — the goal is a propositional consequence** | the `TautAst` certificate |
| `quantifier_negation` | premise step resolution; **the whole check — the premise is one of the four De Morgan shapes AND the goal is the dual that shape licenses** (a term-id comparison, so alpha) | emitting the move's skeleton. The decision is TOTAL, so nothing a strict run would reject is admitted here: both modes refuse with the same diagnostic |
| `disequality_symmetry` | premise step resolution; **the whole check: the premise is a disequation AND the goal is its flip** (a term-id comparison) | emitting the three-step certificate. The decision is TOTAL: both modes refuse with the same diagnostic |
| `linear_combination` | the cited equations resolve, each an equation in the goal's sort; **the coefficient search finds the goal in the ideal the equations span, with integer coefficients** | emitting the two `polynomial` identities and the rewrites between them |
| `chain` | goal is an equation; ≥1 cited equation; each equation's statement and eq-shape; **the BFS connects the goal's two sides** | the path's rewrite-step certificate |
| `extensionality` (+`_q`) | the ext lemma and every unfold lemma resolve; **`emitExtSetResidue`'s `smt.tautology` closes the pointwise obligation** — reached by running the emitter and discarding its steps, since the decision lives inside it | packaging the emitted steps as the synthetic schema |
| `model` | the model name resolves and is a model; exactly one cited fact; **the transferred statement α-matches the claim** | re-proving the source theorem under the mapping, and with it the per-axiom OBLIGATION COVERAGE check (below) |
| `theory` | the theory resolves; exactly one cited fact; **the imported statement α-matches the claim** | demanding the cited fact's proof — strict proves it (in its own file's namespace) before the citation stands |
| `specialize` | the head resolves; its args elaborate in the caller's scope; **the instance's conclusion α-matches the claim** — one ∀ opened per arg at the elaborated argument, then some suffix of the `->` chain equals the goal (the antecedents before it are the refs' discharges plus refined-binder guards) | proving the instance, and discharging those guards from the caller's context (`withGuardPremises`) |
| `definition_consistency` | the theory selector resolves; the clause pair's overlap is vacuous | nothing of substance: the certificate is a kernel `instantiation` of the sort's shared vacuity schema and is always producible, so trusting the word buys only the emission |
| `instantiation` | — | **nothing. Never trustable at all**: an instantiation's content IS the body's proof at the args, which is the only soundness gate |

## `model` — unchecked obligation coverage

Strict rejects a partial model whose cited theorem needs an unmapped axiom (the read-pass
guard in `Engine/ProveTask/Demand.zig`: only a THEOREM gets a transferred re-proof, since
"giving an axiom a free transferred leaf would let an unmapped axiom through"). `--fast`
does not reach that check, so a consumer can be handed, say, an equivalence relation whose
transitivity nothing supplied.

## The three phases, and the tactic union

Every tactic is one file under `src/Accelerants/` — a struct that is one variant of
`Accelerants.Tactic`, a `union(enum)` with a variant per trustable word (a `_quantified`
variant shares its base tactic's file; most carry a `quantified` field, while `arithmetic`
lets the goal's shape drive the ∀-peel). A tactic never sees the proof driver
(`Engine/ProveTask/Prove.zig`): each hook is handed a `*Site` (`Accelerants/Site.zig`) — the
proof's pool, context, namespace, model, and a small result channel (`producer_blocker`,
`admit_mode`/`admit_ok`, `producer_premise_refs`, `quant_guards`) the driver reads back
after the hook returns. The driver builds the Site as a view over its own state per hook
and dispatches once per phase with `switch (tactic) { inline else => |a| a.<phase>(…) }`:

| phase | hook | may park? | who runs it |
|---|---|---|---|
| READ — demand what later phases will read | `read` | **yes** — the only phase with the suspend channel | both modes |
| DECIDE — accept or reject from what phase 1 fetched | `decide` | no | both; `--fast` admits on accept and stops |
| CERTIFY — build the synthetic schema the kernel checks | `certify` | no | strict only |

The directory also holds the ENGINE modules the tactics share, layered so that no
engine imports a tactic: `symbols.zig` (the arithmetic vocabulary table), `rewrite.zig`
(matching + innermost rewriting) and `farkas.zig` (refutation search) are leaves;
`presburger.zig` (the ℤ decision) sits on `symbols`, and `smt.zig` (the propositional decision
and the mixed DPLL skeleton) on `presburger` + `symbols`; `EqCert.zig` (the equational join
certificate) sits on `rewrite`; `ac.zig` (the AC / succ-tower substrate) on `rewrite` +
`symbols` + `EqCert`; `polycanon.zig` (the ring canonicalizer) on `ac`. `common.zig` is the
tactic-side toolbox (goal abstraction, premise bookkeeping, the fused decide) and
`testrig.zig` the unit-test rig.

Phase 1's standard citations — the head, lemma args, refs — are not written per tactic: the
scaffolding derives them from three consts each tactic declares (`schema_slot`,
`premise_shape`, `lemma_args`) and demands them mode-appropriately, PROOFS under strict and
STATEMENTS under `--fast`. `read` is for whatever else a decision needs (`arithmetic`'s
well-known operator symbols, `polynomial`'s ring vocabulary in the selector's file).

**The scaffolding rule: no tactic-specific logic outside the union.** The read passes,
`admit`, `demandUsing`/`lowerUsing`, `accelerantPremises`, root seeding and `RefScan` contain
no rule-name comparison, no word list, no `switch (word)` arm naming a tactic. A behaviour
that must vary per tactic becomes a const or a phase hook on the tactic. The converse holds
too: a tactic file holds no scaffolding.

Every tactic but `specialize` has its `decide` FUSED with `certify` — `common.decideFused`
runs the producer in admit mode and reads whether it reached its accept point; the
three-phase contract is honoured at the scaffolding. `specialize` is unfused: its
decide needs something certify never computes (the α-match against the elaborated instance).

## Building a tactic's decide

A decision admits on exactly ONE outcome: **the goal is TRUE.** A refutation fails, and a
shape the procedure cannot handle also fails — "I can't decide this" is not a verdict.
(`arithmetic`'s ABSTENTION, above, is not a refutation: a countermodel resting on an
abstracted subterm adjudicated nothing.) The decision tactics carry a regression fixture
named `*_false_fast.b4m` beside them (`specialize_claim_mismatch_fast.b4m` for
`specialize`), asserting a false goal is still refused.

Four rules, for a fused producer:

1. **Admit AFTER the decision, not before.** Clear `producer_premise_refs` when you do, or
   the admitted path resolves global rule names as step labels.
2. **But admit BEFORE a `fallback(thm)` resolves.** Resolving it needs that fact DEMANDED,
   which admit mode has not done. What adjudicates the goal is the cited theorem, whose own
   proof the strict pass checks.
3. **Demand in phase 1, never from inside decide or certify.** Parking from a producer via
   `error.Recover` reads as a diagnosed REJECTION, and rejecting a step DROPS ITS LABEL from
   the walk — surfacing later as "unknown reference" at the next step that cited it.
4. **Read a statement with the right-weight tool.** `elaborateFactStatement` reads a fact's
   STATEMENT and racks NO ProveTask, which is what a decision needs. Do NOT use it to PROBE
   readability: it writes diagnostics on failure, so `--fast` would report errors strict
   never gives. A name the file does not declare is a typo — leave it to the process pass,
   which diagnoses it with position (`Prove.citationDeclared`).

Some decisions hide INSIDE the emitter — `extensionality`'s pointwise obligation is closed
by an `smt.tautology` call inside `emitExtSetResidue`. There, admit means running the
emitter and discarding its steps.

The decision is far cheaper than the certificate it replaces, which is what `--fast` buys.

## Naming couplings — hardcoded defaults are fine, but MUST be overridable

Accelerators routinely *expect* conventional names: `arithmetic`/`polynomial` presume a
well-known `add`/`mul`/`succ`/`ZERO` vocabulary. **Hardcoding such a default name is fine** —
it keeps the common case terse. The invariant is not "no hardcoded strings"; it is:

> **Every name an accelerator expects MUST be overridable — the user must be able to satisfy
> the expectation from a 2b4m file, never from editing the checker.** A hardcoded name that
> is *neither* overridable *nor* structurally derivable is a silent, unescapable coupling,
> and is forbidden.

The override mechanism is **the language's own remapping**, not a bespoke argument on each
tactic:

- **an alias** overrides a single name. Your theory proves `add(ZERO, n) = n` as `zeroPlus`?
  `fact addZeroLeft = mytheory.zeroPlus` and `arithmetic` finds it. (This is exactly what
  the `aata/*.md` files do — aliasing the book's notation onto the std names.)
- **`model`** overrides a whole signature at once — the industrial-strength version of the
  same idea (see `model-design.md`). Aliasing remaps one name; a `model` remaps an entire
  structure's worth, so a structure that spells everything its own way can satisfy an
  accelerator's expectations wholesale.
- the **theory argument** (`arithmetic(peano)`) pins *which* vetted theory's names to use —
  itself a form of override.

**Prefer structural derivation when the entity is recoverable from a cited lemma's shape**,
and prefer **explicit citation** when the entity is a lemma the proof can name.
`extensionality` takes its extensionality lemma and per-operator unfold lemmas as EXPLICIT
args, and reads the element sort off the cited lemma's obligation binder — so there is no
expected name to override at all (the strongest form: zero coupling). A
hardcoded-but-overridable default is the acceptable fallback.

Two shapes this rule forbids, both of which `extensionality` is built to avoid: looking a
sort up by a LITERAL NAME (a rename then breaks the tactic), and ENUMERATING a theory scope
to find unfold lemmas by shape (a scope scan cannot survive the fetch-only demand engine,
and derives wrong names for irregular symbols — `identityFn` would want `identityFnApply`,
not `identityApply`).

## Inputs are named; guard obligations are searched for

**An accelerant NEVER searches for its logical inputs.** Whatever the inference consumes is
a named ref in the claim: `[using <tactic> <tactic_args>(…) input1 input2 …]`. The tactic
reads that list and nothing else — no scanning the proof for a premise of the right shape,
no scanning the scope for a usable lemma. (A tactic may resolve *well-known names* from
scope — `arithmetic`'s `addZeroRight` and friends — which is name resolution, not search,
and is governed by the naming-couplings rule above.)

**A GUARD OBLIGATION, by contrast, is searched for, and should be.** When an accelerant
restates a term that owes a side condition — a `requires` guard, or a refined-sort qualifier
at an argument — the obligation is hoisted onto the generated synthetic as a leading
antecedent (`wrapObligations`), and the citing site discharges it from what the proof knows
in scope (`withGuardPremises` → `dischargeGoal` → `refForKnown`, which consults the `known`
table of propositions established so far). That is correct: the proposition is fully
determined by the term plus its declaration, so the only question is whether it holds here,
and that is the same question whether the term was hand-written or restated by a tactic.
There is exactly ONE search primitive in the engine (`Elab.Known.lookup`) and every path
into it is a guard obligation.

A guard could not simply join the input list, because it is not an antecedent of the cited
fact. A step can owe several guards AND supply hypothesis refs, so one list could not
separate the two roles without a positional convention the reader would have to know.

**Consequence for admitted steps.** The search's hit is what records that the supplying step
was consumed. An admitted step builds no certificate and never computes its obligations, so
it contributes no such record — which is why the dead-step lint is gated on the file's TRUST
SET (`verify.trusted.count() == 0`), not on whether a particular step was admitted. The rule
is one sentence: **`--fast` does not dead-check.** The standing invariant it protects:
`--fast` never reports an error strict does not.

## What no word checks, in either mode's decision

A decision binds its vocabulary by well-known NAME — `add`, `mul`, `ZERO`, `succ`,
`lessThan`, `nonneg`, the ext lemma, the associativity lemma — and never verifies the bound
symbol OBEYS the laws it assumes. Over a theory whose `add` is not associative, Presburger
can return `.valid`.

**Strict still rejects such a goal**, because its certificate must discharge against the
theory's DECLARED AXIOMS and a misbound operator has no axiom to license the rewrite. That
is the certificate earning its keep. But from inside `--fast` this is indistinguishable from
the benign "decided true, no certifier covers the shape" case — both are a true verdict with
no certificate — so **naming things strangely is how shenanigans escape the boundary**, and
only strict notices.

## Registered tactics

| word | module | default (kernel-checked) path | what `--fast` presumes |
|---|---|---|---|
| `tautology` | `Accelerants/Tautology.zig` (decision in `smt.zig`) | replay as kernel steps — an inline excluded middle plus `common_conclusion` per split atom, structural derivation at the leaves | nothing: the decision runs in both modes, and past the 16-atom cap it is a hard error in both. `--fast` skips only emitting the replay |
| `arithmetic` | `Accelerants/Arithmetic.zig` (decision in `Accelerants/presburger.zig`, refutation search in `Accelerants/farkas.zig`) | the certifier chain below | the peano lemmas it would otherwise cite |
| `polynomial` | `Accelerants/Polynomial.zig` | distribute, right-nest and bubble-sort each monomial, sort the outer sum, fold identities — emitting rewrites that cite the theory's ring lemmas | the vocabulary's ring algebra, structurally |
| `extensionality` | `Accelerants/Extensionality.zig` | reduce to a pointwise residue, closed by `smt.tautology` inside `emitExtSetResidue` | packaging only — the decision still runs |
| `assoc_commut` | `Accelerants/Assoc.zig` | sort both sides to the same summand multiset, emit the rewrite chain | the operator is associative *and* commutative |
| `assoc` | `Accelerants/Assoc.zig` | right-nest both sides by the cited lemma (confluent + terminating, so right-nesting is canonical), emit the chain | the operator is associative. The lemma is still resolved, since it identifies the operator |
| `simplify` | `Accelerants/Simplify.zig` | normalize both sides by the cited rules to a shared form, emit the `EqCert` join | the cited rules hold — statements are read, proofs are not |
| `chain` | `Accelerants/Chain.zig` | BFS a rewrite path between the goal's two sides, emit it | as `simplify` |
| `quantifier_negation` | `Accelerants/QuantifierNegation.zig` | one of four skeletons, picked by the premise's shape: three constructive (`witness`/`apply_at` into a `contradiction`), and the classical `not (forall …)` via a double-negation detour | nothing beyond the emission. The premise-and-goal match IS the check, so the word buys `--fast` only the skeleton it skips |
| `disequality_symmetry` | `Accelerants/DisequalitySymmetry.zig` | assume the flipped equation, `symmetry` back, `contradiction` against the premise | nothing beyond the emission: the premise-and-goal match IS the check |
| `linear_combination` | `Accelerants/LinearCombination.zig` (search: `Accelerants/groebner.zig`) | search the coefficients (ideal membership over ℚ, a Gröbner basis with cofactors), emit `s = t + Σ cᵢ·(aᵢ − bᵢ)` by `polynomial`, a `rewrite` per equation, and the vanishing sum by `polynomial` | as `polynomial` |
| `specialize` | `Accelerants/Specialize.zig` | instantiate the head at the args, emit `cite_ref → apply_at → modus_ponens` | the head's statement (the claim is still α-matched) |
| `definition_consistency` | `Accelerants/DefinitionConsistency.zig` | instantiate the sort's shared vacuity schema at the clause pair — a kernel `instantiation` step | nothing: the certificate is always producible |
| `model` / `theory` | engine words, not term builders | re-prove the source under the mapping / cite the imported fact | the α-match only |

### `arithmetic` — the fragment, and `fallback`

**Fragment**: terms over `ZERO`, `ONE`, `succ`, `add`, and `mul` where one side folds to a
literal; atoms `=`, `!=`, `lessThan`; the propositional connectives; `forall`/`exists`.
Anything else — foreign predicates, nonlinear terms, quantified subformulas that are not
wholly arithmetic — becomes an **opaque propositional atom** in an SMT combination (DPLL
over the mixed skeleton, with Presburger as the theory solver). Opaque atoms are never
instantiated: a goal needing one's internals reports a countermodel naming it.

**`nonneg` is opt-in, and licensed.** Declaring a well-known `nonneg(x)` predicate is a
theory's request to constrain its variables: the decision then reads `nonneg(x)` hypotheses as
`x >= 0`, and injects one per variable of the theory's ℕ sort. It is looked up in the proving
file, then the theory the step takes its laws from, then the `(theory)` selector's, so
`arithmetic(peano)` reads ℕ as ℕ in a file that aliases nothing of peano's. The name only says
where to look. The injection happens only when the theory that DECLARES the resolved symbol proves
`nonnegAll: forall x: <carrier>; nonneg(x)`, compared term for term (`read` demands it), so
ℤ's `nonneg`, a sign test, aliased under the well-known name licenses nothing.
**Unlicensed or absent, the fragment is pure ℤ**: no nonnegativity is assumed anywhere. This is
what picks the ℕ-vs-ℤ reading of one goal.

**Decision**: Cooper's quantifier elimination, complete for Presburger arithmetic.
Divisibility atoms carry the periodicity, i128 arithmetic is overflow-checked, and
elimination blowup hits an explicit work budget — both limits are honest located errors,
never verdicts. A satisfiable negation reports countermodel values for the fixed variables
when a small witness exists.

**A field is read over ℚ.** When the theory the step takes its laws from, or the `(theory)`
selector's, declares a `recip` of the carrier, the carrier is a field and its order is dense:
the decision reads its variables over ℚ, where `a < b` is `b - a > 0` rather than
`b - a - 1 >= 0`. Quantifiers are eliminated by Ferrante–Rackoff (each atom's boundary point,
the midpoint of each pair, and the two rays), and a satisfiable negation reports fractional
values found by back-substitution through the eliminated stages (`false at a := -1/2, b := 0`).
Read over ℤ, `a < b -> b < a + 1 -> false` would hold of ℝ. The Cooper certificate replay is
ℤ's, so it declines over a field. Each carrier term with a product is first put in polynomial
normal form (`Normalizer`, over `LinearCombination.Convert`): products expanded, like monomials
gathered, each monomial written in one atom order. A monomial is then one opaque value free to
take any value, which only strengthens the statement decided.

**`fallback(<thm>)`** names a manually-proven theorem to cite when the chain declines a
valid goal — instead of the hard error (default) or the accelerated verdict (`--fast`). The
step stays **kernel-checked**, inheriting any accelerated names `<thm>` itself carries. It
is for goals Presburger *decides* but no certifier can *emit*, e.g. multi-fixed-variable
`∀∀∃`. Two accepted forms, so **every goal `arithmetic` can decide is fallback-supportable**:

1. **α-equal** — `<thm>`'s statement IS the goal; cite it directly.
2. **specialized instance** — `<thm> = ∀x⃗; A₁ -> … -> Aₘ -> C`, and `C` at some witnesses
   `x⃗` α-equals the goal. The matcher infers `x⃗` by first-order-matching `C` against the
   goal, discharges each antecedent `Aᵢ(x⃗)` from a supplied ref whose formula matches it
   (order-independent; the step's other refs are the decision premises), and emits a
   `cite_ref → apply_at(x⃗) → modus_ponens(refs)` chain the KERNEL re-checks — so a
   mis-inferred witness can never pass.
   (`tests/cases/tactics/arithmetic/arithmetic_fallback_specialize.b4m`.)

`fallback` is a contextual modifier on `arithmetic` only — elsewhere it is an ordinary
identifier. It is the decision-vs-certification escape hatch for a decision-backed
procedure, so the structural presumers (`assoc`/`assoc_commut`) will never carry one.

**The certifier chain**, in order, each link declining with a reason:

- **equation/order/exists** — linear equations normalize to succ-towers over sorted sums
  (recursion axioms plus `addZeroRight`/`addSuccRight`/`addIsAssociative`, with the residual
  permutation a chain of `addIsCommutative`/`addLeftSwap` rewrites); order goals synthesize
  the difference witness `d`, certify `add(a, succ(d)) = b`, and close with `aGapShowsLessThan`;
  existentials search a constant witness tower. Cited `lessThan`/`=` steps enter by witness
  substitution — each order premise is `lessThanHasAGap`-unpacked and its flipped witness
  equation becomes a ground rewrite rule — so difference-logic chains including transitivity
  certify.
  Its last resort is **premise combination** (`arithPremiseCombination`): when an equation
  goal follows by CANCELLING an equality premise whose sides do not occur literally in the
  goal (`sub(a, r) = mul(b, q)` from `add(mul(b,q), r) = a`), prove the pure identity
  `add(P_l, G_l) = add(P_r, G_r)` by the ordinary join, rewrite `P_l→P_r` with the premise,
  and close with `addCancelLeft`. Needs `addIsCommutative`/`addLeftSwap`/`addCancelLeft` in
  scope.
- **Farkas** — combines SEVERAL hypotheses, which the single-atom order cert cannot: an
  infeasible cycle `x < … < x` (folded with `lessThanTransitive`), order composition,
  coefficient scaling (`mul`-by-literal bounds via `multiplicationPreservesOrder`), sums of
  bounds (via `additionPreservesOrder` plus transitivity; one bound may serve both summands),
  and translation by a common addend (`additionPreservesOrder`, commuted for a right addend,
  after composing a chain). A cited `lessThan` premise, local or global, is a hypothesis like
  an antecedent. These steps hold in any ordered field, so they certify over ℝ as over ℕ and
  ℤ, given the laws under those names in the selected theory. A NEGATED conclusion, `not
  lessThan(s, t)` or `s != t`, is proved by refutation: the certificate assumes its opposite
  (an order atom is one more edge; an equation rewrites every edge across it, both ways),
  folds a cycle to `x < x`, and closes with `contradiction` against `lessThanIrreflexive`.
  An assumed equation whose sides differ by a positive gap (`succ(succ(k)) = k`) supplies that
  gap as an edge first, so the rewrite closes it into a self-loop.
  When the edges reach neither the conclusion nor a cycle, two terms whose difference is a
  positive constant (`neg(ONE)` and `ZERO`, `n` and `succ(n)`) contribute an edge of their
  own, proved by the gap route above. That route needs a successor gap, so it applies only
  where the selected theory states `aGapShowsLessThan` (ℕ, ℤ); over ℤ the gap's
  `nonneg` comes from `nonnegZero` and `nonnegSucc`.
- **Farkas over an ordered field** — inside the mixed skeleton, a fully decided branch over a
  dense carrier is refuted as a whole. Its true order literals are rows `y − x > 0`, its true
  equations rows `l − r = 0`, and `ZERO < ONE` one more strict row; each distinct monomial is
  one opaque variable. `fourier.refute` (Fourier–Motzkin over ℚ, multipliers tracked) finds
  integers summing the rows to 0. The certificate sums each strict row that many times into
  `X < Y` (`additionPreservesOrder`, `addIsCommutative`, `lessThanTransitive`), proves `Y = X`
  from the equations by `LinearCombination.emitCombination`, rewrites to `X < X`, and closes
  with `lessThanIrreflexive` and `ex_falso`. A false order literal `not (a < b)` is first a row `a − b ≥ 0`
  in one search that picks out the literals a certificate uses; each of those (at most four) is
  split by `lessThanTrichotomy(a, b)`: one arm contradicts it, the other two add the row `a = b`
  or `b < a`. The multipliers are never trusted.
- **Products over an ordered field** — when the rows above are satisfiable, the same search runs
  again with facts about products added, chosen by a loop between the search and its
  countermodel (`fourier.model`, a point of the satisfiable rows read back through the
  elimination). The candidates are `0 < dᵢ·dⱼ` for the strict rows `dᵢ > 0`, `dⱼ > 0`
  (`positiveProduct`) and `0 ≤ t·t` for each atom and each sum and difference of two
  (`squareNonneg`), and `x·(l − r) = 0` for each equation and atom; a product added is itself a
  factor of the next round's candidates, up to degree four. Each round adds the candidates the
  current point violates, so each round cuts that point off. The search stops at a refutation,
  at a round that adds nothing, or at its bounds (six literals, six atoms, ten factors, six
  rounds, twelve facts). The certificate proves the product facts its multipliers use: a gap
  `0 < hi − lo` by translation, the product by `positiveProduct`, a square as
  `0 < t·t or 0 = t·t` split like a false literal. A scaled
  equation needs no proof: `farkas` searches again with the same rows, and each equation's
  multipliers become one polynomial coefficient for `emitCombination`. A false equation
  `not (a = b)` (at most two) is split by `lessThanTrichotomy` before the search: its `a = b` arm
  contradicts it, and each strict arm runs the search with one more row. Both modes
  run the search, since the decision abstains on an opaque monomial.
- **Ground numerals over an ordered field** — `lessThan(s, t)` between sums of `ONE`, where `t`
  exceeds `s` by a whole number `k`: `ZERO < ONE + … + ONE` from `zeroLessThanOne`, translation
  and transitivity, then `s` added to both sides and the equation certifier closing the sum. A
  dense order has no successor gap, so the discrete route does not apply.
- **Defined constants** — every certifier reads a `const` with a definition block through its
  clause, added as a cited premise; a countermodel assigning such a constant is a real one.
- **Cooper-replay** — the quantifier-alternation tail. A `forall x…; exists y; body` goal
  replays its Cooper elimination as kernel steps: for a period-1 trace, a boundary witness
  under `either_lhs`/`either_rhs`; for a period-D trace (the parity
  `forall x; exists y; x=2y ∨ x=2y+1`), a SYNTHESIZED induction on the fixed variable.
  Multi-variable and nested (`∀∃∀`) alternation decline, and fall to `--fast`.
- **mixed-skeleton** — tautology-style case splits whose boolean dead ends close by deriving
  the conflicting arithmetic literal from the branch's assumptions, then `ex_falso`.

### `polynomial` — honest limits

Identities only (`=`), not inequalities. Whole-number coefficients. **No cancellation** —
`x·a = x·b ⊢ a = b` is not an identity; that stays with `arithmetic`/`mulCancel`. In a ring
theory (`neg`/`sub` in its vocabulary) `sub` expands through `neg` and an inverse pair
cancels to `ZERO`; a division-like shape is out of fragment and gives a located error rather
than a false countermodel. **`succ` is kept opaque**, a deliberate non-privileging decision,
except as a `mul` factor, where it expands through `add` to fold a numeral coefficient
(`mul(succ(a), b)`).

It binds `add`/`mul`/`ZERO`/`succ` and the ring laws by well-known name in the theory its
selector names, so it runs over any carrier whose theory states them, a polynomial ring
included: `polynomial(field_poly)` proves distributivity over F[x], whatever the citing file
calls the operations. A law that theory does not state under its well-known name is a located
error naming the missing law.

