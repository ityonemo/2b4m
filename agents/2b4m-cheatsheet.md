---
paths:
  - "**/*.b4m"
  - "aata/**/*.md"
  - "examples/**/*.md"
---

# 2b4m cheat-sheet (dense)

Load-bearing mechanics and gotchas for writing `.b4m` proofs. `GUIDE.md` is the full
reference; extract one leaf section with
`awk '/^#+ /{p=0} /^### TACTIC: tautology$/{p=1} p' GUIDE.md`. Naming and label conventions
are in `agents/style-guide.md`.

## Checking workflow

- **Iterate** with `2b4m check --fast <file> [theorem]` — trusts accelerated verdicts, skips
  certificate generation. Naming a theorem proves only it and what it cites.
- **Finalize** with plain `2b4m check <file>`, which is the real guarantee. Not done until it
  reads `— fully verified` (`— fully verified with citations` when it rests on a cited `hole`);
  a `--fast` run reads `— fast-checked`.
- `2b4m check <dir>` sweeps every `.b4m` and `.md` under it in one pass, proving a shared fact
  once. Check the file you changed; the directory sweep belongs at the commit (the pre-commit
  hook does it, filtered by path).
- **Expected cost, release build, warm cache**: one std or `aata` file well under a second,
  `check std --library` ~5 s for 363 files. A check taking MINUTES means a Debug
  binary (~35x slower) — `2b4m --help` prints the build, plain `zig build` gives ReleaseFast.

### `--fast` IS A STRUCTURAL CHECK UP TO A TRUST BOUNDARY — that is the whole of what it promises

`--fast` tells you the proof's SHAPE is sound (the steps compose, the rules take the arity
they take, the blocks discharge) AND that each accelerant's own interface holds: its
DECISION runs — both sides really normalize alike, the arithmetic really is valid, the BFS
really connects — and the vocabulary and cited statements that decision reads really
resolve. **A goal an accelerant's decision REFUTES fails in both modes, with the same
diagnostic.** (Swept across every trustable word; `specialize` is the one gated exception,
where `--fast` still accepts a claim the specialization cannot produce.)

What `--fast` does NOT do is drill into the CERTIFICATE. That is where the trust boundary
falls, and two failures live beyond it — the second is the one that surprises people:

1. **An accelerant decided "true" but no kernel certificate exists.** `--fast` admitted the
   verdict; strict demands the proof. Sometimes benign (the goal IS true, no certifier
   covers its shape — `arithmetic` says "valid but no certifier could prove it here").
   Sometimes the decision was reasoning over a vocabulary that does not mean what it
   assumes: `add`, `mul`, `ZERO`, `succ`, `lessThan` are bound by well-known
   NAME, with no check the symbol obeys the laws the decision needs. Strict still rejects
   that — its certificate must discharge against DECLARED AXIOMS — but from inside `--fast`
   the two look identical, since both are a true verdict with no certificate. **The decision
   is a FILTER; the certificate is the AUTHORITY.**
2. **A reference bound to the WRONG declaration of the RIGHT SHAPE.** Binding identity is
   not a structural property, so a shape-only check cannot see this — and it is not a
   `--fast` bug, it is `--fast` doing exactly what it says.

Both escape the same way: through **what a name denotes**. Name things strangely — an
operator that does not obey its namesake's laws, a local alias colliding with a sibling
theory's — and `--fast` cannot notice, because noticing is the certificate's job.

**Where the boundary falls for each word is catalogued in `design/acceleration.md`** — "Where the
`--fast` trust boundary falls, per word" (kept vs dropped, per `using` word). Two residuals worth carrying in head: `theory` under `--fast` never demands the cited
proof, so a broken imported proof passes `--fast`; and `model` keeps the statement α-match but drops the
per-axiom obligation-coverage check, so a partial model passes `--fast` and fails strict.

A theorem or lemma of the PROVING FILE that an accelerant takes as an input is not trusted: its
proof is demanded as for a kernel `by cite`, so a broken lemma fails both modes. With no
theory selector, `arithmetic` and `polynomial` also demand every law of the file they cite by
well-known name. That makes the one sanctioned asymmetry: `--fast` may fail where a strict check
of ONE named theorem, which never reaches the broken law, passes. File and `--library` checks agree.

Measured instances of (2), both from lifting proofs across several `std` theories:

- `std/group/correspondence.b4m:63` `axiom hHasIdentity: inHsub(E_G)` versus
  `std/group/subgroup.b4m:49` `axiom subgroupHasIdentity: inSubgroup(E)`, re-exported by
  `std/group/subgroup/product.b4m:37` as `hHasIdentity`. **Structurally identical** — a
  predicate applied to a group identity — but a different predicate over a different
  sort. A chapter aliasing the wrong one passed `--fast` and failed strict with
  `step claims 'inHsub(E_G)' but the axiom derives 'inSubgroup(E)'`.
- `std/complex/polar.b4m` has BOTH `deMoivresTheorem` (the cis form, 2 args) and
  `deMoivrePolar` (the general form, 3 args). A chapter that named the general one
  `deMoivresTheorem` silently rebound a lifted body's citation of the cis form; strict caught it
  as `expected sort 'Real', got 'Nat'`.

**The rule this implies:** the more theories a proof cites across, the more the strict
pass is load-bearing — because sibling theories reuse names for the same *idea* at
different sorts. When you rename a `std` theorem locally, check whether a SIBLING `std`
name now collides with your choice. And never close a site on `--fast` alone.

(Related but different in kind: `instantiation` is never `--fast`-trustable at all,
because admitting it shape-only would skip the per-instance proof that IS the soundness
gate — see `### KEYWORD: instantiation`. Its strict failures read
`schema instance '…' has no antecedent left for this premise`.)

(Flags: `--fast` trusts ALL `using` words; `--fast-only W…` only the listed;
`--fast-except W…` all but the listed; `--draft` allows `hole`s. `instantiation`
is never trustable. Use `--fast` for the loop; plain check to finalize.)

**`--axioms`** reports what a proof bottoms out in — every axiom it transitively
rests on, with the site each was declared at. It follows the demand graph, so it
sees what `query uses` cannot: axioms pulled in by an accelerant's certificate, an
`instantiation`, or a model transfer. A `hole` is an axiom to the kernel, so it is
listed and marked `— HOLE` (visible only under `--draft`, since default mode
rejects holes first). **`--library`** (on a directory) additionally FAILS on any
axiom declared there that no theorem there rests on — which is why `std/` carries a
`<namespace>/examples.b4m` per theory: a library demonstrates its own axioms rather
than leaving a caller to be the first to exercise one. If you add an axiom to
`std/`, add the example that uses it. It fails likewise on a `model` nothing there
cites, which was never even built: give a new model an `exercise` in `examples.b4m` that
transfers through it. And it fails on a theorem-schema nothing instantiates, whose body is checked only at an
instance: give it an `exercise` that instantiates it. And it fails on an `oper` or `pred` no fact
there mentions, or a `macro` nothing expands: use it in a law or a theorem, or delete it (one a
theorem mentions is a parameter and passes).

## `2b4m edit` — USE THIS INSTEAD OF A PYTHON SPLICE

**Reach for `2b4m edit` before writing a script to edit a `.b4m` file.** Measured over a
session's operations log, ad-hoc python edits broke the file structurally 9.5% of the time, and
89% of those breaks were reference-graph damage (a dangling reference, an orphaned
declaration) — not brace depth. Every operation below refuses an ambiguous or unresolvable
request and then CHECKS the result, which is the property a script does not have.

| want | command |
|---|---|
| rename an identifier | `2b4m edit rename <file> <old> <new>` |
| rename a bound variable in one declaration | `2b4m edit rename-binder <file> <declaration> <old> <new>` |
| drop uncited aliases | `2b4m edit prune <file>` |
| replace exact text | `printf '<old>\n@@@\n<new>\n' \| 2b4m edit replace <file>` |
| add a step | `… \| 2b4m edit insert-step <file> <theorem> <before-label>` |
| add a nested block | `… \| 2b4m edit insert-block <file> <theorem> <before-label>` |
| add a theorem/lemma/exercise/axiom/hole/model | `… \| 2b4m edit new-fact <file> [before-name] [--after <ident>]` |
| remove a dead step | `2b4m edit delete-step <file> <theorem> <label>` |
| remove a dead lemma | `2b4m edit delete-lemma <file> <name>` |
| lemma → theorem + `intheory` | `2b4m edit export <file> <name>` |
| theorem → lemma, drop `intheory` | `2b4m edit local <file> <name>` |
| theorem → exercise, drop `intheory` | `2b4m edit exercise <file> <name>` |
| relocate a proof between files | `2b4m edit move <from> <name> <to>` |

Flags: `--dry-run` (print, write nothing), `--into <path>`, `--revert`/`--norevert`;
`--closer <label>` names the block an `insert-block` discharge step cites (default: the opening's own label).

- **`rename` is an IDENTIFIER rename.** It rewrites tokens spelled exactly `old`, so
  `peano.<old>` (one token) is left alone — a qualified name belongs to its source theory and
  is never yours to respell. Renaming a `theory` IMPORT is the exception: it is a
  namespace, so its `old.X` qualifiers move with it (only the head segment). A QUALIFIED
  `rename <file> ns.Old ns.New` rewrites an importer's uses after the origin was renamed. In comments it rewrites a **backticked** `` `old` `` and merely
  REPORTS bare prose mentions. Refuses an undeclared `old` or a taken `new`.
- **`replace` refuses an AMBIGUOUS match.** This is the one that prevents the classic
  disaster: in a file holding a lemma and its mirror, `s.index(anchor)` finds the first, the
  splice lands in the wrong proof, and the error surfaces hundreds of lines away.
- **`insert-step`/`insert-block` locate the anchor WITHIN the named theorem**, so two proofs
  sharing a label spelling cannot be confused.
- **JUST BLAT THE BODY OUT.** 2b4m is whitespace-insensitive, so do not hand-indent what you
  pipe in: write every line flush left, newline-separated, and let the tool place it.
  `insert-step` strips the body's own margin and re-adds the anchor's, so the absolute margin
  never matters and relative structure (if you bother with any) is preserved.

  **The edit normalizes it for you** — `insert-step`, `insert-block`, `delete-step`,
  `new-fact` and `move` run `fmt` over the ONE declaration they touched, so there is no
  second step and nothing to hand-align. Scoped to that declaration, never the file: the
  rest stays byte-identical. `2b4m fmt <file>` is the whole-file pass. Either way the layout
  is canonical: your line breaks are not kept, and a long formula is broken for you.
- **THE TWO INSERTS PARTITION ON THE BRACE.** `insert-step` takes FLAT steps only and refuses
  a body containing a block; `insert-block` takes a block opening and refuses one with no
  brace. Each names the other in its refusal. (Tested on lexed tokens, so a brace in a comment
  is not a block.) A balanced block would splice fine through `insert-step` — the point of
  refusing is that writing it there means hand-writing the closing brace and discharge step.
- **`insert-block`: write the opening UNCLOSED.** Which binder to fix and which hypothesis to
  assume is content; the closing brace and the discharge step are bookkeeping, and the tool
  supplies them — `fix` → `generalize` under a `forall` prefix, `assume` → `discharge` behind
  the antecedent, `unpack` → `unpacked`. A balanced body is refused — drop the closing `}` and
  the discharge step you wrote and send just the opening.
- **`new-fact` takes whichever top-level fact the stdin keyword names** — `theorem`, `lemma`,
  `exercise`, `axiom`, `hole`, `model` — and the kind decides two things. It writes the
  `intheory` entry for a `theorem` and only a theorem (a lemma isn't published; an exercise
  exports nothing to list; an axiom/hole is an assumption, not a promise; a model proves
  nothing of its own). And it places an `axiom`/`hole`/`model` in
  the **header**, because `--library` rejects one that follows the first proof — appending it
  would pass a plain `check` and fail `check std --library`. `--after <ident>` overrides
  placement to just after a VOCABULARY declaration (an alias, `oper`, `pred`, `fact`,
  `theory`), which is how a `model` lands right after the `fact` aliases it discharges.
- **A standing `intheory` entry is a PROMISE, not a collision.** Declaring what a file will
  prove and then proving it is the normal order, so `new-fact` on a forwarded name FULFILLS
  the promise — writes the theorem, reuses the entry instead of adding a second, and reports
  "keeping a promise already in the manifest". A real collision (an existing declaration of
  that name) is still refused with its line.

**The gate is `check --fast`, so `check --fast: OK` is not a finished proof** — it says the
structure holds (steps compose, blocks discharge, references resolve), which is the damage
class a structural edit does. Plain `2b4m check` is still the finish line.
**Except `prune`, whose gate is STRICT within the file**: an accelerant's generated proof can
cite a `fact` alias no token spells, which `--fast` would miss. If the full prune breaks that
check, prune retries keeping every `fact` alias and lists the ones it kept.

**THREE check policies, sorted by "do you expect this to check?"** `rename`/`prune`/`replace`
REVERT on failure (a broken transformation is never wanted).
`delete-step`/`delete-lemma`/`insert-step`/`insert-block`/`new-fact` KEEP it — you expect it may not check,
and what depended on the thing you changed IS the answer, so reverting discards it.
`export`/`local` run NO CHECK: `export` only widens visibility so nothing can break, and
`local` can only break a LIBRARY (an orphaned axiom), which a per-file `--fast` run would
paper over with a green line. Both say "no check run" so silence isn't read as a pass.

- **`delete-lemma` is LEMMAS ONLY, and that is a soundness property.** A lemma is file-local by
  language rule, so a single-file search is COMPLETE; a `theorem` is reachable by qualified name,
  `using theory`, a `fact` re-export, a model's `<-`, and by WELL-KNOWN NAME from an accelerant's
  generated proof (spelled by no source token), so one is refused outright with `edit local` named
  as the first step. The search reads the AST's CITATION SLOTS, so a step label or `fix` binder
  spelled like the lemma is not a citer.
- **`delete-step` refuses a step anything cites**, naming the citers — the value over
  `sed -i '/@label/,+2d'`. It mechanizes the engine's own `unused fact: step 'X' is never
  used`, so the input is a diagnostic you already have. Block steps are refused by the same
  check (a discharge always cites its block).
- **`move` is for the probe-then-relocate workflow** — work a theorem out in a scratch file, then
  move it into the `std` file that owns it. It carries the leading comment and the `intheory`
  entry, and rewrites `theory(destination) f` into `by cite f` since that fact is local on
  arrival. It REFUSES when something staying behind cites the mover (that needs a new import,
  which is a judgement call), checks BOTH files, and reverts BOTH on failure.
- **`export`/`local` are idempotent and have ONE failure: a name that isn't declared.** So
  `export` doesn't care whether the declaration says `lemma` or `theorem` — it makes it a
  theorem and ensures the entry, which covers the "theorem whose `intheory` line is missing"
  case that `new-fact` can't reach (it writes an entry only alongside a declaration).

## THE AXIOMATIZATION RULE — write `hole` FIRST

Three legitimate uses of `axiom`, and nothing else:

1. **A theory's PRIMITIVES.** `peano.add`'s two axioms ARE its theory — nothing defines `add`
   in terms of something prior. Same for a ring's `mul`, a group's `op`. These cite nothing
   and need not.
2. **A result you can point to in the literature**, with the source named.
3. **A schema** (an axiom family, parameterized, by construction unprovable).

Everything else — a source's own mathematics, your modelling decisions, your reconstruction of
an argument, anything you believe but cannot cite — is a `hole`.

**Write it as `hole` from the start, not `axiom`-then-audit.** Self-audit does not converge: a
plausible name plus a confident comment survives self-review almost every time. `hole` inverts
the default — strict `check` refuses the tree until the thing is proved or the citation is
found, so no interval exists in which a bogus axiom sits there looking settled.

If the symbol is being DEFINED rather than constrained, prefer a definition block: it owes
real obligations (above), and `--axioms` then reports a definition rather than an assumption.

### `hole` vs `hole … cites` — decided by WHICH TASK you are doing

`hole X cites "<locator>": <statement>` passes strict `check`: disclosed rather than silent, so
`--axioms` lists it. A BARE `hole` fails strict (`--draft` allows it) and is ALWAYS a pin for
later — something you have taken on and owe.

So the choice is three-way, and which to reach for depends on the job:

| form | strict | means |
|---|---|---|
| `theorem` | passes | proved |
| `hole X cites "…"` | passes | assumed on a named authority |
| `hole X` | fails | yours to prove — a worklist entry |

- **A LOGICAL CHECK** ("do these steps compose?") grants the author's own claims with `cites`.
  They are premises of the question, not things you set out to prove; a bare hole would assert
  a debt you deliberately did not take on.
- **A FULL FORMALIZATION** ("is this true from foundations?") makes an author's assertion a
  BARE hole — it is exactly what you owe. `cites` narrows to genuine literature.

The same statement therefore gets opposite treatment in the two tasks, and a
`cites "assertion: …"` becomes a bare hole the moment the task shifts from checking to
formalizing.

Tier the locator so the report reads — the convention the corpus uses: `standard:` (classical,
textbook source), `assertion:` (the author asserts without proving), `gap:` (absent from the
source), `refuted:` (false, counterexample checked).

**`cites` records WHERE a claim came from, never that it is true.** A bogus locator checks
green forever — see the four disguises below.

### Closing a hole means PROVING it

Never relabelling. All prohibited:

- `hole X` → `axiom X`
- `hole X` → `axiom X2`, i.e. `X` renamed or with a premise bolted on
- `hole X` → `theorem X` proved from `axiom Y` where `Y` is `X`'s content renamed

A hole is closed when it is a `theorem` whose leaves are all genuine citations. Expect the
axiom count to **rise** — one large assumption becomes several small cited ones. A flat count
while holes vanish is the signature of relabelling.

### The four ways a bogus axiom disguises itself

1. **The swallow.** Its statement produces the goal's whole existential, named like a lemma.
   Test: does its conclusion look like what you set out to prove?
2. **The invented hypothesis.** A guard attributed to the source that the source does not
   state — from reading a lemma's STATEMENT and never its PROOF, where the real conditions are.
3. **The textbook-sounding assumption about your own symbols.** "A group is cancellative" is
   true of groups, but your symbol is an opaque `oper` with no theory attached, so nothing
   makes it true. Test: is the structure the claim relies on actually declared?
4. **The restated argument.** A *determination* argument formalized as a *vanishing* one, or a
   ground equation where the source gives a per-index identity. Type-checks; not the source's
   reasoning. Test: can you map each axiom to a specific sentence, quantifiers intact?

### Verification hygiene

- **Never write "verified against the source" unless you read the source**, in this session,
  and can quote it. A false axiom with a confident comment checks green forever.
- **Axiomatize a reference from the REFERENCE, not from the paper citing it.** A convention
  mismatch between source and citer is invisible to a formalization built the other way — it
  inherits exactly the error it was meant to detect. "Does the paper quote [6] correctly" and
  "does [6]'s claim mean the same thing in the paper's convention" are different questions.
- **An orphaned proof is a silent failure.** If you prove a lemma and then `axiom` the
  conclusion it was meant to feed, the proof carries no weight and nothing reports it. Check
  that each theorem you prove is actually cited by something above it.
- **An UNCITED hole is invisible** (see the gotcha list). Delete dead stubs; don't leave them.
- `--axioms` is the deliverable, not the green checkmark. Read the statements it lists, not
  their names.

## STRATEGY: build DOWN from the goal, or UP from the primitives?

Both work. Picking wrong costs rework, so decide deliberately. The rule of thumb:

> **Bottom-up when the statement is GIVEN. Top-down when the statement is YOURS to invent.**

A textbook hands you its lemmas verbatim — transcribe those bottom-up, their shape is not
in question. The *plumbing between them* (what your loop body consumes, what your
induction hypothesis carries, what an internal helper must report) is yours to design,
and that is exactly where guessing an interface costs a rewrite.

**TOP-DOWN, with `hole` (see `### KEYWORD: hole` in GUIDE.md):**

1. State the goal as a `theorem` and every missing piece as a `hole`.
2. Write the goal's proof. `check --draft` — the checker names each unresolved
   reference, so it becomes your worklist. Stub each as another `hole`.
3. Discharge holes leaf-first, turning each into a `theorem`.
4. Plain `check` (no `--draft`) is the finish line: default mode REJECTS holes and prints
   each one with the theorems resting on it.

**What this buys you (on Judson's parity lemma):** the consumer
*settles* the interface instead of you guessing it. Two bottom-up attempts at a loop-body
statement were subtly wrong; written against the caller it was right immediately, and
turned out to need none of the letter/position/invariant parameters I had been threading.
Writing the ENDPOINT also exposed a missing invariant half that bottom-up had hidden — the
loop needed "entry j MOVES the letter", not just "entries above j fix it", because the
first alone is not contradictory at position 0.

**What it does NOT buy you:** the hard proof stays exactly as hard. Top-down makes you
right about interfaces sooner; it does not shrink the mountain.

**Costs, all real:**
- **A hole in `std/` poisons the library gate.** One hole anywhere under `std/` forces the
  whole `check std --library` sweep into `--draft`, blinding it to every other file. Keep
  hole-bearing scaffolds OUTSIDE the library, and move them in once filled. Bottom-up never pays this.
- **An UNCITED hole is invisible, not flagged.** Holes are disclosed by what *depends* on
  them, so a stub you never wire up is dead weight rather than a tracked to-do. Don't use
  holes as a task list; use them as load-bearing stubs.
- **You cannot stub mid-proof.** `hole` is a top-level declaration, never a step
  justification (`[by hole]` is a parse error). To sketch a proof with a gap, the gap must
  be its own NAMED hole with a fully written statement — which is most of the design work.

**Practical hybrid, and what I would do again:** transcribe the source's own lemmas
bottom-up; the moment you are inventing a signature, stop and write its consumer first.

## Habits that catch real defects

- **Read the source's PROOF before scoping.** "We lack the machinery" is a claim about the
  source's argument, so read the argument, not only the statement. It is usually ordinary
  induction over what the library already has.
- **Probe before forming a view.** A scratch file, an `--axioms` run or a minimal fixture
  settles in minutes what reasoning from a declaration's shape gets wrong. An uninterpreted
  `oper` with no defining axiom, for instance, is a model PARAMETER, not a blocker.
- **A conclusion weaker than you meant checks green.** The checker proves the stated formula;
  it cannot tell you the formula is weaker than intended or that the name oversells it. Ask
  what the conclusion rules out before naming it. An `unused fact` on a hypothesis, and two
  constants in `--axioms` where one was meant, are the signals.
- **A hypothesis nothing can discharge checks green too**, and neither `--library` nor
  `--axioms` sees it. Before writing a theorem's consumer, answer for each hypothesis "which
  upstream theorem produces this?" with a name. The usual shapes: a representation mismatch (an
  `oper` on a stage index where the consumer wants a `Seq`), a strict bound that no
  non-degenerate instance satisfies, and a property of a whole interval that does not descend to
  its subintervals.
- **Audit the chain, not the conjuncts.** A predicate whose conjuncts are each provable can
  still be unreachable, because the proving theorems' hypotheses do not match the producing
  theorems' conclusions. Match each demanded premise against what the chain supplies. When a
  producer gives a BOUNDED fact and the consumer wants the unbounded one, the missing premise is
  usually a degree bound already in the producer's own equation.
- **An assumed axiom is never exercised by a proof.** Check it against the degenerate instances
  of everything it quantifies over: the trivial transposition `(a a) = id` makes a parity
  axiom yield `2 | 1`. `--axioms` shows what is assumed; nothing shows what is inconsistent.

## Proof skeleton

```2b4m
theorem foo: forall a: Nat; P(a)
proof
  @generalize-a |
    fix a: Nat {
      @some-fact | <formula> [by cite someAxiom]
      @conclusion-inner | P(a) [by ...]
    }
  @conclusion | forall a: Nat; P(a) [by generalize generalize-a]
qed
```

- Every step is `@label | <formula> [<keyword> <rule> <refs>]` (label, formula, justification — the formula and `[…]` indented two spaces under the label). Blocks nest two spaces.
- **TWO justification keywords**: `[by <rule> …]` for KERNEL PRIMITIVES (pure inference, always kernel-checked — the whole proof-rule table below); `[using <name> …]` for ACCELERANTS + `instantiation` + `model`/`theory` (engine proof-generation). The parser ENFORCES the split: `by` on an accelerant, or `using` on a primitive, is a hard parse error. `--fast` can trust MOST `using` words (accelerants + `model`/`theory`), but NOT `instantiation`: an instantiation's content is the schema body's proof at the args — the per-instance proof is the only soundness gate, so it is ALWAYS kernel-checked even under `--fast` (#93).
- A `fix x: S { … }` block generalizes; a SEPARATE `generalize <block-label>` step discharges it (the block is not itself the universal). Same for `assume F { … }` + `discharge`.
- Inside an `assume F { … }` block, restate the assumption with `[by hypothesis <block-label>]`. Inside a `fix h: H` (refined sort), get its guard `inH(h)` with `[by predicate <block-label>]`.
- **THERE IS NO STEP-LEVEL PLACEHOLDER — no `sorry`, and `[by hole]` is a parse error.**
  `hole` is a TOP-LEVEL declaration (`hole name: <formula>`), disclosed by `--axioms` and gated
  by `--draft`. A step either names a rule that discharges it or the proof is not written yet,
  so a step that will not close is information about the PROOF — usually a statement missing a
  hypothesis. Fix the statement or say so; to stub unfinished work, declare a top-level `hole`
  for the fact and cite it, which is disclosed where a step placeholder would not be.
- Refs are SPACE-separated: `[by both a b]` NOT `a, b`.
- Term arguments go in parens on the rule: `[by apply_at(succ(b)) some-step]`.

## Proof rules — EXACT ref counts (the drift-prone part)

| rule | refs | notes |
|---|---|---|
| `cite NAME` | 0 (names a stmt) | kind-agnostic fact citation (cites an axiom OR a theorem; the kernel picks the arm by resolved kind). Must introduce a cited fact AS A STEP before a later `apply_at` references it — `@a \| forall …; … [by cite foo]` then `apply_at(t) a`. (`axiom`/`theorem` are no longer rule words.) |
| `hypothesis BLOCK` | 1 block | restate an enclosing assume/unpack assumption |
| `predicate FIXBLOCK` | 1 block | guard `inH(h)` of a refined `fix h: H` |
| `modus_ponens IMP ANT` | 2 | order: implication FIRST, antecedent second |
| `discharge BLOCK` | 1 block | discharge `assume` → implication |
| `generalize BLOCK` | 1 block | discharge `fix` → universal |
| `apply_at(t, …) STEP` | 1 step (+ term args) | multi-arg peels several binders in one step |
| `witness(t) STEP` | 1 step (+ witness term) | |
| `unpacked BLOCK` | 1 block | export an `unpack` block's witness-free conclusion |
| `both L R` | 2 | REJECTS a biconditional-shape goal `(X->Y) and (Y->X)` — use `make_equivalence` |
| `and_lhs STEP` / `and_rhs STEP` | 1 | |
| `make_equivalence FWD BWD` | 2 | forward `P->Q` then backward `Q->P`; goal must be `P iff Q` shape |
| `equiv_forward STEP` / `equiv_converse STEP` | 1 | recover `P->Q` / `Q->P` from `P iff Q` |
| `either_lhs STEP` / `either_rhs STEP` | 1 | |
| **`common_conclusion DISJ LBLOCK RBLOCK`** | **3 (1 step + 2 blocks)** | **BINARY only.** A 3-way split needs `case <disj> { … }` (see below), NOT a 3-ref common_conclusion |
| `contradiction BLOCK S1 S2` | 3 (1 block + 2 steps) | the block's assumption yielded contradiction S1/S2 |
| `ex_falso S1 S2` | 2 | from a contradiction, conclude anything |
| `double_negation STEP` | 1 | `not not P` → `P` |
| `reflexivity` | 0 | `t = t` |
| `symmetry STEP` | 1 | `x=y` → `y=x` |
| `rewrite EQ TARGET` | 2 | replace EQ's lhs by rhs (or rhs by lhs) in TARGET — **bidirectional**, no `symmetry` needed to reorient |
| `equiv_rewrite BICOND TARGET` | 2 | from `P iff Q`, replace sub-prop P by Q (or Q by P) in TARGET (any position). Bidirectional, kernel-checked, no taint |

(`instantiation`/`model` are NOT in this table — they are `using` accelerants, below.)

`case <disj-step> { @when-left| assume A { … } @when-right| assume B { … } }` — the 3-way (or N-way) disjunction eliminator. Use this instead of trying to give `common_conclusion` more than 2 arms.

## Formula syntax edges

- Connectives are WORDS: `and`, `or`, `not`, `->` (right-assoc), `iff` (lowest precedence). No `<->` symbol — it's the keyword `iff`.
- **Mixed boolean operators need explicit parens.** Same-op chains are fine (`a or b or c`, `a -> b -> c`); DIFFERENT ops must be parenthesized: `a and b or c` is a parse error → `(a and b) or c`. This includes `not` as an operand (`(not p) and q`, `a -> (not b)`) and `iff` (`(a and b) iff c`, `a -> (P iff Q)` — an iff under `->` needs parens).
- **A quantifier extends as far right as it can.** `forall x: S; p(x) -> q()` is `forall x: S; (p(x) -> q())`, a different formula from `(forall x: S; p(x)) -> q()`; parenthesize a quantified antecedent, conjunct or disjunct (`(forall x: S; p(x)) -> q()`). A step claiming one where the other is derived fails with `step claims … but the axiom derives …`.
- **Same-operator `or`/`and` chains group LEFT**: `a or b or c` is `(a or b) or c`, so trichotomy is
  `(lessThan(k, ZERO) or k = ZERO) or lessThan(ZERO, k)`. A `case` takes one arm per disjunct of the
  whole chain; `common_conclusion` splits only the outer `or`, so its left arm is itself an `or`.
- `=` / `!=` are term comparisons, NOT boolean ops — never need parens against a connective (`x = y and p` parses as `(x = y) and p`).
- Quantifier binders end with `;`: `forall a, b: Nat; …`, `exists w: Nat; …`.
- No infix minus, ever — write `sub(a, b)`. On ℕ `sub` is GUARDED
  (`requires lessOrEqual(b, a)`), so each use owes that from a proved step in scope; for
  stepping back by one prefer `prev(n)` (`requires n != ZERO`), whose disequation guard is
  usually already in hand. `monus` (truncated subtraction, floors at zero) is the total option
  where the index genuinely runs past.

## iff (surface sugar)

`P iff Q` desugars to `(P -> Q) and (Q -> P)`; the kernel never sees `iff`. Therefore:
- Prove with `make_equivalence fwd bwd`; eliminate with `equiv_forward` / `equiv_converse`.
- `tautology` DECIDES `iff` goals and CONSUMES `iff` hypotheses for free (it sees the desugared conjunction).
- `equiv_rewrite BICOND TARGET` substitutes P↔Q across a goal (subformula congruence).
- The shape `(X -> Y) and (Y -> X)` is CANONICALLY an iff: `both` refuses it (use `make_equivalence`), `make_equivalence` requires it. So write biconditionals as `iff`, not hand-rolled conjunctions.

## Accelerants (tactics) — cited with `using`, NOT `by` — one-liners; detail at `### TACTIC: <name>` in GUIDE.md

All of these take the `using` keyword: `[using simplify …]`, `[using specialize HEAD(args) …]`,
`[using instantiation NAME(args) refs…]` (monomorphize a schema; refs discharge its leading
antecedents), `[using model(M) src.thm]` (transfer a source theorem through model M),
`[using theory(I) thm]` (cite a fact — axiom or theorem — from import I's file, cited whole; a qualified `[by cite I.thm]` is an error, since the kernel
`by cite` names a same-file fact. Inside an accelerant, a qualified `I.thm` in the head or a ref
slot is the cross-file citation: `[using specialize I.thm(args) h]`).

- `simplify` — equational rewriting to a shared normal form (always emits kernel steps). It proves IDENTITIES, not consequences: `0 = X + r·t ⟹ X = r·(−t)` is no `simplify` goal. When it fails, write the `rewrite` chain (each one substitution, bidirectional).
- `assoc_commut` / `assoc_commut_quantified` — reorder an A/C sum by the laws named after its operator, `<op>IsAssociative`/`<op>IsCommutative`/`<op>LeftSwap`, in the file the step spells it in or down that spelling's alias chain; it takes no arguments, so a custom operator states its laws under those names; `_quantified` peels a `forall` prefix.
- `assoc(assocLemma)` — associativity-ONLY equality (required lemma arg; no commutativity).
- `polynomial(theory)` — nonlinear `add`/`mul` identity by canonical expansion. In a **ring theory** (`neg`/`sub` in scope) it also expands `sub`/`neg`, cancels inverses (`t+neg(t)→0`), and folds numeral coefficients by expansion (`2q+2q=4q`, `(2q+1)²=4q²+4q+1`); pure-ℕ (`peano`) unaffected. It unfolds `power` at a natural exponent by the theory's `powerZero`/`powerSucc`, so `power(x, 2) = x·x`; a symbolic exponent stays a factor.
- `linear_combination(theory) eqs…` — `s = t` from cited equations `aᵢ = bᵢ` when `s − t = Σ cᵢ·(aᵢ − bᵢ)` with polynomial `cᵢ` (a commutative ring). The tactic FINDS the coefficients (Gröbner, over ℚ); the certificate is two `polynomial` steps and a kernel `rewrite` per equation, so the theory needs `polynomial`'s laws plus `neg` and `ONE`. Refuses a non-member and a combination needing a fraction (`x+x = y+y ⊬ x = y`). Equations only, no inequalities.
- `specialize HEAD(args) hyps…` — apply a `forall`-quantified fact in one step (∀-elim at args + modus_ponens each hyp; emits the kernel chain). The claim may KEEP antecedents no hyp discharges, in the instance's order: `p(C) -> r(C)` from `forall x; p(x) -> q(x) -> r(x)` and a `q(C)` step. `HEAD` may be a declared THEOREM/AXIOM name **or a LOCAL STEP LABEL** (a `forall`-shaped assumed/derived step) — no need to hand-roll `apply_at`+`modus_ponens` for a local universal.
  - **EXCEPTION: a GUARDED application in the instantiated CONCLUSION.** A `specialize` instance re-elaborates with the knowledge table DETACHED, so a guard there (`pow(TWO, e)`, `recip(x)`, `sum(s)`) is owed where NOTHING has been taught and no step can discharge it. The diagnostic points at the REFERENCE and names a guard the proof visibly proves above; moving that guard never helps. Use the kernel `[by apply_at(args) <fact>]` instead — same instance, elaborated in the step context. To confirm in one run, set `guard_trace = true` in `src/Engine/ProveTask/Elab.zig`: the miss reads `entries=0`, an empty knowledge table.
- `extensionality` — extensionality reduction (sets/functions) → propositional residue.
- `tautology refs…` — propositional consequence (decides iff goals; consumes iff/`and`/`or`/`->` hyps). Atom cap 16. **Every non-propositional subformula is an OPAQUE ATOM** — see the gotcha below.
- `quantifier_negation premise` — move a negation across a quantifier (De Morgan). ONE cited
  premise (a local step or a global fact), whose shape picks the direction:
  `not (forall x; B)`→`exists x; not B`, `not (exists x; B)`→`forall x; not B`, and both
  converses (rows 3/4 need the body headed by
  `not`). Blind to the body, so a bounded quantifier works — this is how every "not a peak" /
  "not bounded" / "not continuous" hypothesis unfolds. `tautology` cannot do it: a quantifier
  is one opaque atom to it.
- `disequality_symmetry premise` — flip `x != y` to `y != x`, at any sort, from a local step or
  a global fact. (The kernel's `symmetry` takes an equation only.)
- `arithmetic refs…` — linear arithmetic over Nat (Presburger). `arithmetic(module)` / `fallback(thm)` variants. `fallback(thm)` cites a proven theorem for a decide-but-can't-certify goal; the goal may be `thm` VERBATIM or a SPECIALIZED INSTANCE (the matcher infers the ∀-witnesses and discharges `thm`'s `->` antecedents from the step's refs, emitting a kernel-checked apply_at+mp chain).
- **Inputs are NAMED; guard obligations are FOUND.** The list after a tactic is exactly
  what the inference consumes — `[using <tactic> <args>(…) input1 input2 …]`: the hyps
  `specialize` modus-ponenses (in the cited lemma's antecedent order), `chain`'s equations
  (in the order they must meet), `simplify`'s rewrites / `tautology`'s premises /
  `arithmetic`'s facts (a SET — order carries nothing). A tactic never searches for these.
  **A ref slot takes a LOCAL STEP LABEL or a GLOBAL FACT NAME, interchangeably, for every
  accelerated word** — a local step becomes an antecedent the call site discharges, a global
  axiom/theorem is cited inside the generated certificate. (Unlike `by apply_at`, which needs
  the fact introduced as a step first.)
  What it DOES search for is a guard obligation a written term owes — a `requires` guard
  (`div(a,b)` owes `b != ZERO`), or a refined-sort qualifier (applying `forall f: Perm` at a
  plain `Fn` owes `invertible(f)`) — met from `fix`-block guards, enclosing `assume`
  hypotheses, or proved steps in scope. Never name those; an undischargeable one is an
  `unproved obligation` error. Detail: `### WHAT A TACTIC IS GIVEN vs WHAT IT FINDS` in GUIDE.md.
- Discipline: in `std/*.b4m` use accelerants freely (shortest kernel-checked proof). In `aata/*.md` do NOT accelerate a step Judson spells out — transcribe it; accelerants only for algebra the book elides. (See `.claude/rules/aata-guide.md`.)

## DEFINITION BLOCKS — clauses plus well-formedness sections

A `pred`/`oper` declaration followed by `:` takes its clauses, `;`-separated, then the
well-formedness sections after the clause list's `.`.

```2b4m
pred isZero(n: Nat) iff n = ZERO  // one-clause pred: the short form, owes nothing

oper add(a: Nat, b: Nat) => Nat:
  add(ZERO, b) = b;
  add(succ(k), b) = succ(add(k, b))
  consistency(peano): _
```

| section | owed when | asks |
|---|---|---|
| `consistency(<theory>):` | 2+ explicit arms, two of whose conditions may hold at once (propositionally); never on an implicit block | do the arms AGREE where they overlap? |
| `totality(<theory>):` | 2+ explicit arms whose conditions are not propositionally exhaustive | do the arms COVER the domain? |
| `termination(<theory>):` | any clause recurses | does the recursion REACH A BASE? |
| `existence:` + `uniqueness:` | the clause is IMPLICIT (left side not headed by the symbol) | does the value EXIST, uniquely? |

Any order — they are independent obligations and the parser imposes no sequence. `2b4m fmt`
reorders them into the table's order.

- **The checker SYNTHESIZES each obligation's statement** — never write it. A named theorem
  stating something else fails at its entry with both sides printed (`step claims <obligation>
  but the theorem derives <yours>`); read the claimed side to learn the shape.
- `consistency:` — one entry per unordered clause PAIR, order `(0,1)`, `(0,2)`, … `(1,2)`.
  `_` discharges with `definition_consistency`, which closes a constructor split or a
  condition beside its negation; any other overlap (`n = ZERO` beside `lessThan(ZERO, n)`) needs
  a named theorem. The statement binds the parameters in order, a pattern-matched one as its
  slot `argN` in BOTH arms, and puts the `requires` guard first.
- `termination:` — one entry per CLAUSE: `_` for a terminating arm, `{theorem, predicate}`
  for a recursive one. The predicate is GENERATED and citable with `by definition`; several
  recursive arms SHARE one predicate (a call may cross arms), so every entry names it. The
  obligation is the arm's own guard; it names no induction principle. A recursion on `prev(n)` is `peano.aDescentByOneIsGrounded`, whose
  hypothesis is the generated clause as `by definition` states it.
- `totality:` — usually AUTODETECTED (complementary conditions, a `p(x)`/`not p(x)` split, or
  a three-way partition owe nothing, and declaring one is rejected as unowed). A `ZERO`/`succ(k)`
  split is NOT propositionally exhaustive and owes one, via `peano.zeroOrSucc`.

**A recursive block** additionally needs every arm EXPLICIT, a `termination:` list, and no
clause renaming a declared parameter. Write the descent on the RIGHT (`f(n) = … f(prev(n)) …
when n != ZERO`), not as `f(succ(n))` on the left: every left-hand argument is a parameter or a
closed term, and a destructuring one is rejected because it hides the descent from the
termination check.

- **Every clause states its own condition IN FULL** — clauses are unordered, no
  first-match-wins, and axioms have no precedence.
- **Cite with `by definition`** — `[by definition isZero]` for a pred, `[by definition(0) add]`
  for a function clause (ZERO-indexed).
  The step claims the clause as stated (quantified over its parameters) or the clause AT ARGUMENTS:
  `double(succ(m)) = add(succ(m), succ(m)) [by definition double]` reads `succ(m)` off the claim. A guard the claim
  does not restate (a refined parameter, a `requires`, a `when`) is met from a step or hypothesis
  in scope, as for `specialize`.
- **One clause, on the declaration**: `pred isZero(n: Nat) iff n = ZERO`,
  `oper double(n: Nat) => Nat = add(n, n)`, `const TWO: Real = add(ONE, ONE)` (no colon, no
  repeated head). It owes nothing and cannot recurse. An oper with `requires` takes a block: the
  `=` would be read as part of the guard. A block holding only such a clause is an error
  (`--draft` relaxes it). Several arms or recursion take a block, every pred arm `p(…) iff …`;
  anything else is a `definition`.
- A `const` block is for an IMPLICIT clause (it owes `existence:` and `uniqueness:`). A const
  cannot recurse.
- **The long form** `definition isZero(m): isZero(m) iff m = ZERO` is a FALLBACK for when the
  block form was tried and does not fit; a `//` comment above it says why. Same fact, same citation
  (`by definition isZero`, never `by cite`); in a fact slot it is `definition(isZero)`, as in
  `[using specialize definition(isZero)(ZERO)]` or a model's `src.ax <- definition(f)`.
  It must be non-recursive (a recursive clause owes `termination:`, which only a block declares).
  An IMPLICIT one (`tendsTo(f, p, limitAt(f, p))`, not `limitAt(f, p) = …`) declares
  `existence: thm, uniqueness: thm` after its clause, synthesized and checked as for a block.
- **NOT `macro`**, which is a macro: invisible to the kernel, so uncitable, un-model-mappable,
  and unusable where a symbol is required.
- `--axioms` marks a clause `— DEFINITION`; `--library` still fails on an unused one.
- The obligations see one definition at a time: a cycle through several is unchecked and can be
  inconsistent; `--axioms` discloses the definitions for the reader to judge.
- On its own, an `oper`/`const` block meeting all four cannot be unsound. A `pred` can:
  `pred q(n): q(n) iff (not q(n)).` proves `q(c) and not q(c)`; nothing checks for it, so read
  the definitions `--axioms` lists.

## Declaration keywords — one-liners; detail at `### KEYWORD: <name>` in GUIDE.md

`sort` (a type; `sort H = G where inH` is a refined subsort; `where inH and inK` conjoins guards), `const` (0-ary), `oper` (an operation; RESULT SORT AFTER `=>`: `oper f(a: T) => U`), `pred` (opaque predicate; ALWAYS writes its parens — a nullary one is `pred q()`, used/parameterized/passed as `q()`, never bare; a nullary `oper` stays bare where merely DECLARED, being `const`-shaped, but a DEFINED one writes its parens — `oper halfPi() => Real:` + clause; a `const` carries a definition block too), `axiom`, `theorem`, `lemma` (a theorem the file does NOT export — same syntax, same kernel treatment; proof is DEMAND-DRIVEN, proved only where cited. Citable within its own file only, and ENFORCED: neither a qualified citation nor a `fact` re-export reaches one from another file. Needs no `intheory` entry; one NOTHING CITES is an error. That check reads the DEMAND GRAPH, so a single-theorem check reports none of it. A lemma named in a definition block's sections (`consistency:`, `totality:`, `termination:`, `existence:`, `uniqueness:`) is cited BY the block and proved like any citation; one named in a model block (`<-`, `-|`, `(…)`) is proved when the model is used and excused when it is not, as is one reached only from a schema body), `exercise` (the third proof-carrying declaration: a root of demand like a `theorem`, so a file check runs it, but citable by NOTHING — including its own file, where a `lemma` is fine. Owes no `intheory` entry. For an `examples.b4m` demonstrating its theory: nothing should depend on a demonstration), `hole` (aspirational placeholder — a top-level DECLARATION, NOT a `[by hole]` step; default rejects, `--draft` allows), `intheory <name>` (forward-declare a theorem — "in theory it holds; you owe the proof later". REQUIRED for every `theorem`: the header is a verified table of contents. A `lemma` is exempt; `--draft` relaxes it), `theory X <<< "path"`, aliases (`sort A = X.B`, `oper f = X.g`; a FACT re-export is always `fact T = X.t` — one keyword whatever the target's kind, since an alias cannot know it and `--axioms` reports the origin's true kind anyway. `axiom T = X.t` / `theorem T = X.t` are hard errors, and `fact` has no local form), `model NAME { src: tgt … ; srcAxiom <- localFact … }` (interpret an abstract theory's primitives with `:` + discharge its axioms with `<-`, so its theorems transfer; cite `[using model(NAME) src.thm]`. `:` on an axiom or `<-` on a symbol is a hard error; a source theorem isn't mappable; to discharge with a theorem transferred through another model, forward it with a one-line `lemma t: … [using model(Other) src.thm]` and write `src.ax <- t`). GUARDED model (sort mapped onto `G where inH`): NOMINATE membership dischargers on the `:` map — a CONST `src.C: TGT(baseFact…)` (parens; one ground fact per guard pred), an OPER `src.op: F -| closureFact…` (`-|`; closure preserves membership). Transferred theorems relativize (`inH(x) ->` per binder); an unconditional axiom mapped to itself auto-weakens.

## `theory` and `model` — unlearn the Python prior (these are two different axes)

A recurring wrong assumption, imported from Python, is that `theory` dumps names into your namespace and that `model` is some flavor of import. Neither is true.

- **`theory` is LIKE a Zig import, not a Python one.** `theory peano <<< "std/peano.b4m"` binds a namespace VALUE (the mental model is `const peano = @import("...")`, not `from peano import *`). You reach members fully-qualified: `peano.mulDistributesOverAddLeft`. There is NO bulk open, no bare re-export. Importing `field` never gives you a bare `mulDistributesOverAddLeft` in scope; only `field.mulDistributesOverAddLeft`. To get a bare local name you must ALIAS (`oper add = field.add`) or DECLARE a local theorem.
- **`model` is NOT `theory` — it is structure interpretation.** A `model` maps an abstract theory's symbols to YOUR local symbols and discharges its axioms; in return its THEOREMS become true of your symbols and citable via `[using model(NAME) src.thm]`. It does **not** put any name into your scope. The theorem is a fact about your symbols; it has no bare local name until you write one.
- **A theorem that pays another model's axiom is named by the obligation it pays.** If `b.BIsA` discharges `a.axiom` with a THEOREM of `b`, a model of `b` cannot map the theorem; it writes `b.BIsA@a.axiom <- fact`, with the part after `@` spelled as `BIsA`'s own block spells it. The path nests.
- **A transfer through a GUARDED model fails at an `arithmetic`/`polynomial`/`assoc_commut` step ("step claims '…' but the theorem derives 'forall n1: Rat; isInteger(n1) -> …'")**: the source's steps cite their own theory's laws, which come back guarded. Write `[using model(M) src.thm arithmetic(integer <- rational) polynomial(integer <- rational)]` (and `assoc_commut(integer <- rational)` where it has such steps) so steps about ℤ cite ℚ's unguarded laws instead; steps about other systems (ℕ) are untouched. Drop an entry no step uses (strict reports it). Don't add `src.law <- law` lines to the model for this.
- **Consequence — the shim idiom.** When an accelerant (`polynomial(myTheory)`, `arithmetic`) resolves a lemma by BARE name in your file's scope (self-theory), a model-transferred fact won't resolve — it has no bare name. Bridge the two axes with a one-line SHIM theorem: `theorem barelyNamedLemma: <stmt in your symbols> [using model(NAME) src.thm]` (a THEOREM with a proof, not a `fact` — `fact` only re-exports an existing name). Every model-based concrete sort (e.g. ℚ/ℝ/ℂ modeling `field`) pays this shim cost to use bare-name accelerants; the aliased case does not. This is the price of the model system, not a bug.

## Gotchas that bite (memorize)

- **A theory declaration nothing cites is a hard ERROR.** `check` fails with
  `theory 'X' (path) is never used — cite it, or remove it if the path is wrong`. The check is PARSE-TIME and purely
  syntactic: an import counts as used iff some token writes it as a qualifier (`X.name`) or
  names it as a theory/citation argument (`using theory(X) thm`, `using model(X) …`,
  `arithmetic(X)`). Nothing else marks it — a mention in PROSE or a comment does not, and in
  a literate `.md` a sentence ending "…is a group." is not a use of `theory group`.
  **Why it exists:** resolution is DEMAND-DRIVEN, so an import nothing happens to cite was
  never resolved at all — a MISSPELLED path (`std/group/group_lagrange.b4m` for
  `std/group/lagrange.b4m`) used to pass `check` in silence while a whole chapter rested on
  it. The syntactic check cannot miss one, where instrumenting the six engine sites that
  resolve a qualifier could. Dead imports are also how duplicate aliases of one file
  accumulate (`6.2` had `group_lagrange` and `lagrange_theory` for the same path).
- **`fix` takes ONE binder.** `fix a, b: Nat {` is a PARSE ERROR — nest them: `fix a: Nat { fix b: Nat { … } }`, discharging with one `generalize` per level (inner discharges `forall b; …`, outer `forall a, b; …`).
- **Literate `.md` fence discipline**: 2b4m code lives in ` ```2b4m … ``` ` blocks; every block must be CLOSED before prose. A missing/misplaced ``` fence makes the checker try to parse prose as 2b4m ("expected a declaration, got 'The'"). When inserting a new theorem in an `.md`, keep it inside one fenced block (or open+close its own).
- **Gates don't pin counts**: `tests/test_*.zig` uses `ctx.okSilent(&.{"check", FILE})` (asserts "checks OK, exit 0") — NOT a `"OK: N declarations, …"` golden. So an edit that changes decl/theorem counts needs NO gate update; just make sure the file still checks. (A few `--fast`/accelerated gates keep a full banner golden with counts — leave those.) Run `2b4m fmt <file>` before `fmt --check` gates.
- `[by hole]` is INVALID — `hole` is a top-level declaration, not a justification. Every obligation must really be proved (or the theorem itself is a `hole`).
- **When `hole` is OK**: for RESEARCH / EXPLORATION (spiking a new construction, sketching a skeleton before filling details) `hole` is a legitimate "assume for now, come back" placeholder. For WELL-KNOWN proofs — the AATA transliterations, std lemmas, anything where the proof is known and the job is to transcribe it — do NOT use `hole`: a hole there is unfinished work dressed up as done. Finish the proof.
- **`tautology` sees ATOMS, not their content.** An equation and a disequation are two
  unrelated atoms: `power(g,m) = g` + `g != E` does NOT give `power(g,m) != E` (it prints a
  countermodel setting all three independently). A `forall` is one atom, so it yields no
  instance. Fix: do the non-propositional step yourself (assume the negation, `chain` to
  the contradiction, `discharge`), then let `tautology` close it. If the countermodel
  names atoms you believe are linked, that link is the step you still owe. The commonest such
  link, `x != y` against `y != x`, is one step: `[using disequality_symmetry ref]`.
- `common_conclusion` is BINARY. 3-way → `case`.
- **A `case` arm's label names a SUBPROOF**, so `[using tautology <arm-label>]` fails ("names a subproof; a step reference is required"): restate the assumption with `[by hypothesis <arm-label>]` and cite that step.
- **A schema citing a schema instantiates the inner one AT ITS OWN PARAMETER**: `[using instantiation innerSchema((fun g: Fn => inQ(g))) refs]`.
- **`specialize` takes EVERY term in its parens, wherever the binder sits**: for `forall sigma; invertible(sigma) -> forall f, g; …` write `law(sigma, f, g)`. With `sigma` alone the remainder prints as `forall b1: Fn; forall b2: Fn`, which reads like a shape mismatch.
- Cite a theorem/axiom as a `[by cite X]` STEP before a later `apply_at` refs that step.
- No `<->`; use `iff`. No `<->`-style iff intro/elim beyond `make_equivalence`/`equiv_forward`/`equiv_converse`.
- An `oper` cannot take a `-> Prop` parameter; predicates are opaque (no body). (`Prop` is not a nameable sort, so `=> Prop` fails as `reference not found: 'Prop'` — there is no term-sort-vs-Prop rule to remember.)
- No variable shadowing (checker-enforced). When generalizing a statement binder, reuse the statement's binder name.
- A declarations-only file (no `theorem`s) checks with an informational note + exit 0 — that's fine, it's a dependency. A file that declares theorems but a proof fails is a hard error.
