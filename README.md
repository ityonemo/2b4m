# 2b4m (too big for margin) - a proof assistant

*2b4m* is named for Fermat's note that his proof was too big for the margin.  
2b4m proofs are unapologetically large, and not expected to be written by humans.
At the same time, they are expected to be extremely easy for humans to check.

A proof checker written in Zig. It consumes `.b4m` files containing
declarations and proofs, verifies every step, and reports either a summary
line or precise `file:line:col` diagnostics.

The language design optimizes for clarity under constrained (human and llm)
context: proofs are explicit named steps, every name is greppable, diagnostics are
copy-pasteable surface syntax, and checking is fully deterministic.

## Design

**Explicit.** A proof is a sequence of named steps; every step states its
formula in full and names the rule and references that justify it. There is
no proof search, no hidden state, and no implicit context: what you read is
exactly what the checker checks. Where automation exists, it is a rule you
invoke explicitly, and its work is either replayed as ordinary checked
steps or disclosed.

**Optimized for LLMs and humans alike.** Both audiences read the same
surface: names are greppable (`2b4m query uses` lists every fact a proof cites),
diagnostics re-parse verbatim as source, connectives are words rather than
symbol soup, and libraries of schematic statements cost nothing until used
— so context stays small and feedback stays precise. Layout is generous on
purpose; the tokens are thinking room.

**Inspired by Zig.** Beyond being the implementation language, the core
idea is borrowed from Zig's `comptime`:

```
axiom induction(prop(Nat)):
  prop(ZERO) -> (forall k: Nat; prop(k) -> prop(succ(k))) -> forall n: Nat; prop(n)
```

behaves like `fn List(comptime T: type)`: in the case of 2b4m it is a **stored
form**, not a theorem. It does nothing until instantiated with a concrete,
written-out argument, at which point it is monomorphized into plain
first-order logic.  A theorem schema's proof is re-checked at each
instance, just as Zig re-analyzes a generic function per instantiation.

**Why schematics instead of higher-order logic.** Quantifying over
predicates is what makes proof assistants heavy: higher-order unification,
undecidable matching, large trusted cores. But almost every practical use
of that power is *instantiating* a general rule with a predicate you
supply. 2b4m keeps exactly that half: schemas are instantiated only with
formulas you have actually written down, so instantiation is decidable
substitution rather than search, no quantifier over predicates ever exists
in the object logic, and the trusted kernel stays a small body of concrete
first-order checking.

**Mistakes fail loud, never silent.** You can still write a *bad proof* —
an awkward detour, a cited step that doesn't apply, a tactic pointed at the
wrong goal. What you cannot do is have such a mistake yield a false theorem.
The worst case for a usage footgun is a located `file:line:col` error, not a
wrongly-accepted result. This is a structural property, not a promise of
care: the kernel re-derives every rule application itself and trusts nothing
the elaborator, parser, or a tactic asserts. There are exactly two claims
the kernel accepts without re-deriving — a schema *instance* (and it still
checks the premise-matching) and a named *accelerated* verdict — and both are
made visible rather than hidden: an accelerated step marks its theorem accelerated, the summary
line discloses it, and by default `2b4m check` rejects it outright (only the
opt-in `--fast` accepts an accelerated verdict). Ambiguity is
squeezed out of the surface for the same reason: `:` is only ever sort
ascription, `|` only ever a step label, connectives are words not symbols,
and no-shadowing is enforced — so a proof reads one way, and the way it
reads is the way it is checked.

## Quick start

```
zig build
./zig-out/bin/2b4m check examples/peano.b4m
```

`zig build` defaults to **ReleaseFast**. That default matters: a Debug build of the checker is
roughly 35x slower, enough that the corpus looks inherently slow rather than
badly built. `zig build -Doptimize=Debug` is the opt-in when you want the
leak-detecting allocator or the runtime safety checks. `2b4m --help` prints which build you
are running.

```
OK: 18 declarations, 6 facts proved (1 accelerated: arithmetic)
```

A proof is a sequence of labeled steps, each justified by a rule:

```
sort Nat
const ZERO: Nat
oper succ(n: Nat) => Nat
oper add(a: Nat, b: Nat) => Nat
axiom addZeroLeft: forall b: Nat; add(ZERO, b) = b
axiom addSuccLeft: forall a, b: Nat; add(succ(a), b) = succ(add(a, b))

define TWO = succ(succ(ZERO))
define FOUR = succ(succ(TWO))

theorem twoPlusTwo: add(TWO, TWO) = FOUR
proof
  @conclusion |
    add(TWO, TWO) = FOUR
    [using arithmetic]
qed
```

Failures are located and exact:

```
$ ./zig-out/bin/2b4m check examples/incorrect.b4m
examples/incorrect.b4m:39:41: error: modus_ponens: expected antecedent 'raining', got 'wet'
```

## Commands

```
2b4m check [--fast | --fast-only W… | --fast-except W…] [--draft] [--axioms] [--library] <file.b4m | file.md | dir> [theorem]
2b4m fmt [--check] <file.b4m>
2b4m debug accelerant <file> <line | theorem step-label>
2b4m query outline  <file> [theorem]
2b4m query fact     <file> <name> [--sig]
2b4m query whereis  <file> <identifier>
2b4m query search   <file|dir> <query>
```

`check` verifies a file and everything it imports. By default it verifies
everything; `--fast` defers per-`using`-word verification during development
and says so loudly (`--fast` trusts all `using` words, `--fast-only W…` only
the listed words, `--fast-except W…` all but the listed). Re-run plain
`2b4m check` to finalize. `fmt` normalizes whitespace and indentation in place
(`--check` reports instead of rewriting).

### Literate proofs (`.md`)

`check` also runs on **Markdown**: give it a `.md` file and it verifies the
proofs inside ` ```2b4m ` fenced code blocks, ignoring the prose. All the code
blocks in a document share one scope (a later block may cite a theorem from an
earlier one), and errors report the line number **in the `.md` itself** — so a
literate proof document is a first-class, checkable artifact. See
`examples/literate.md`.

```
$ 2b4m check examples/literate.md
OK: 6 declarations, 1 facts proved
```

The `2b4m query` commands (below) also understand `.md` — they extract the same
`2b4m` blocks — so you can outline, look up, or search proofs written literately.

### Query (read-only inspection)

For most simple searches (label audits, tactic-usage sites, counts), using `grep`
or similar is encouraged!

`2b4m query` navigates a proof corpus without checking it — for the cases plain
text searching, especially `grep`, handles poorly: a proof's *structure*, a
theorem's *exact statement* (which may wrap across lines), *following an alias
across files*, or *finding a lemma by concept* when the name is fuzzy.

- `query outline <file> [theorem]` — the proof **skeleton** (one line per step,
  with headers on `fix`/`assume`/`unpack`/`case`).
- `query fact <file> <name> [--sig]` — a fact's full source (theorem, lemma, exercise,
  axiom or hole), aliases followed to the origin; `--sig` prints just the one-line statement (handy for
  reading binder order before a `apply_at`).
- `query whereis <file> <identifier>` — trace an identifier through every
  alias/import hop to its **origin**.
- `query search <file|dir> <query>` — fuzzy-search fact names +
  statements (theorems, lemmas, exercises, axioms, holes) and definition clauses (a directory searches the whole corpus; a file searches its
  transitive-import scope).
- `query uses <file> [theorem]` — the **dependency audit**: per proof, the
  rules/tactics it invokes (with counts) and the axioms/theorems/schemas it
  cites (its own step labels excluded). Answers "which proofs use `assoc`?" and
  "what does theorem X depend on?" — semantic and alias-aware, where a
  multi-line `[by …]` defeats `grep`.

(The **acceleration audit** — where trust enters a proof — is `2b4m debug taint`,
below, not a query.)

Query may support semantic searching in the future.

### Debug (see what an accelerant proved)

An accelerated tactic like `[using simplify …]` or `[using arithmetic]` stands in for a
chunk of proof the tactic generates and the kernel checks. In default (strict)
mode that generated proof is a real, suppressed **synthetic theorem** — nothing is
trusted, everything is kernel-checked. `2b4m debug accelerant` reprints it, as the
2b4m a person would have written:

```
$ 2b4m debug accelerant tests/cases/tactics/farkas/farkas.b4m belowBothWaysIsAbsurd conclusion
theorem arithmetic: forall a: Nat; forall b: Nat; lessThan(a, b) -> lessThan(b, a) -> lessThan(a, a)
proof
  @b2 |
    fix a: Nat {
    ...
      @s8 |
        lessThan(a, a)
        [by modus_ponens s7 s2]
    ...
qed
```

Point it at a step by line number (`… <file> 23`) or by enclosing theorem + step
label (`… <file> <theorem> <label>`). The output is valid 2b4m — fed back through
`2b4m check` it re-verifies from scratch. Useful for reviewing exactly what a
tactic discharged, and (as the underlying named-theorem chain) the export IR for a
future Lean/Isabelle/Rocq backend.

`2b4m debug taint <file> [theorem]` is the companion audit: per proof, every step
whose rule is a decision tactic (`arithmetic`, `tautology`, `polynomial`, the `assoc` family,
`extensionality`), flagged at its `file:line:col`. It does not cover every `using` word
`--fast` trusts (see `design/acceleration.md`), so plain `check` remains the guarantee.

## How it works

- A **tiny trusted kernel** checks concrete first-order logic: every proof
  step names a rule and the steps it depends on, and the kernel verifies
  each one. Everything outside the kernel — parsing, name resolution,
  tactics — is untrusted machinery that can only ever *prepare* work for
  it.
- **Schematic statements** are stored forms, monomorphized per
  instantiation (see Design above); the kernel only ever sees the concrete
  first-order instances.
- **Automation is certificate-first.** An accelerated tactic — `simplify`,
  `tautology`, `arithmetic`, `quantifier_negation` and the rest — discharges a
  goal in one step. Whenever possible they
  emit ordinary kernel steps (a *certificate*), so the result is exactly as
  trustworthy as a hand proof. When a decidable goal falls outside the
  certificate fragment, checking fails with a located error by default; the
  opt-in `--fast` flag instead lets a built-in decision procedure (an
  *accelerated tactic*) accept the goal, marks the theorem, and discloses it on the
  summary line. In other words, the default is certificate-or-error; accelerated
  verdicts are never accepted unless you ask for `--fast`.
- **Imports** (`theory peano <<< "std/peano.b4m"`) bring in namespaced
  declarations. A cross-file citation is an `import` `using` step; under
  `--fast` (or `--fast-only import`) that step is *admitted* — accepted by
  matching the cited statement rather than re-deriving it — and the summary
  announces it. (A demanded imported theorem is still re-checked in its own
  file: trust admits the citation, not the imported proof's content.)

## Compared to other proof assistants

2b4m is young and deliberately narrow; the mature systems below are vastly
more capable and have decades of libraries. These sections are about
*design differences*, not a claim that 2b4m competes on power. The recurring
theme: 2b4m trades expressive foundations for a tiny kernel, decidable
elaboration, and an explicit surface — a trade that suits a proof *checker*
whose proofs are written to be read (by humans and LLMs) and grepped.

2b4m is designed to rule these footguns out by construction. Each is a genuine
trade-off the mature systems made knowingly, for good reasons — but we think
it's better not to have them at all.

One footgun is shared by all three, so it goes here: **division (and other
partial functions) is made *total* by fiat.** Lean, Isabelle/HOL, and Rocq
all define `n / 0 = 0` (and `head []`, etc.) so the term is well-typed —
which means `n / 0` silently denotes a meaningless value and a proof can pass
through it without anyone noticing the degenerate case. 2b4m instead guards
such functions (`oper div(a, b) requires b != ZERO`), turning every use into
a proof obligation: you must *prove* the divisor is nonzero, or the check
fails with a located error. The cost is that you carry the obligation; the
benefit is that the `n / 0` case cannot silently slip into a proof.

In general, 2b4m inverts the usual relationship with accelerated tactics:

- **Certificate-by-default.** `by arithmetic` *produces a full kernel-checked
  proof* whenever it can, and the default mode is certificate-or-error — a
  goal it cannot certify is a located error, never a silently trusted step.
  The linear fragment is certificated, including a **Farkas certificate** for
  linear infeasibility (a fixed no-search recipe), so the bulk of arithmetic
  goals check with every step kernel-checked and no accelerated step at all.
- **A loud, opt-in fast mode for development.** The `--fast` flag *skips*
  certificate generation and takes the accelerated verdict, for quick iteration
  while a proof is still being worked out.

Anything that 2b4m trusts beyond the kernel is **named, transitively propagated,
printed on every summary line, and rejected by default**.

### Lean vs 2b4m

Lean is a dependently-typed proof assistant and a full programming language
(the Calculus of Inductive Constructions; proofs *are* programs). It is vastly
more expressive than 2b4m's many-sorted first-order logic. For example, in Lean
you can index a type by a value, which 2b4m cannot, at the cost of a kernel that
implements definitional equality, universe checking, and inductive families. That
Lean is a full programming language makes it harder to reason about without deeper
knowledge of the underlying language; 2b4m is on the surface easier to reason about
at the expense of having longer proofs. This tradeoff is taken for two reasons:

- modulo context windows, LLMs seem to have more patience walking through steppy
  problems

- simplifying human review to a less specialized (more general-math) audience is
  desirable.

*The footgun:* `native_decide` expands the trust surface silently, to include
the compiler and FFI, both places where bugs have been found that enable deriving
`False`.  These are only visible via `#print axioms`, versus 2b4m, which always
discloses accelerated-tactic use.

### Isabelle/HOL vs 2b4m

Isabelle/HOL is higher-order logic under the **LCF architecture**: theorems are
an abstract type only the small kernel can mint, so even `sledgehammer` and the
classical reasoner factor through kernel inferences. 2b4m shares the tiny-trusted-core
instinct — its certificate-first tactics replay as kernel steps the same way —
but is first-order (the schema mechanism covers only *instantiation*, not real
quantification over predicates).

*The footgun:* the `eval` method / `value` prove by emitting ML, compiling, and
running it — expanding the trust surface to the code generator, the ML compiler,
and the runtime, outside the LCF kernel. 2b4m's accelerated tactic is the same shape, but
rejected in the default mode and disclosed under `--fast` rather than trusted silently.

### Rocq (Coq) vs 2b4m

Rocq, like Lean, is founded on the Calculus of Inductive Constructions with
dependent types and proofs-as-programs (and pioneered much of that tradition —
`Ltac`, extraction, CompCert). Its `Ltac` is a Turing-complete *untrusted*
metaprogramming layer emitting proof terms the kernel re-checks; 2b4m's tactics
fill the same role but are fixed built-ins, not a metalanguage.

*The footgun:* `native_compute` (to OCaml) and `vm_compute` (a bytecode VM)
close goals by computation, folding the compiler or VM into the trusted base —
discoverable only via `Print Assumptions`. 2b4m's accelerated tactics are the analogue, but
disclosed and `--fast`-gated, so the trusted surface is always disclosed.

## Layout

| Path | Contents |
|---|---|
| `examples/peano.b4m` | the living demo: automation-assisted Peano arithmetic |
| `examples/peano-pure.b4m` | the same theory proved entirely by hand |
| `examples/gauss.b4m` | Gauss's summation formula (with the `assoc_commut` tactic) |
| `examples/euclid.b4m` | Euclid's gcd, consuming the verified `std/peano/divides` library |
| `examples/euclid-compute.b4m` | gcd *run* on concrete numbers: `gcd(9, 6) = 3`, unfolded step by step |
| `examples/incorrect.b4m` | three classic wrong proofs and their diagnostics |
| `examples/sqrt2.b4m` | **√2 is irrational** (stated over ℕ), proven |
| `examples/literate.md` | a **literate** proof: prose + checkable ` ```2b4m ` blocks |
| `examples/openai-wiles/` | **a real audit** ([own repo](https://github.com/ityonemo/openai-wiles), submodule): OpenAI's withdrawn *"Algebraicity of Weil classes on split abelian eightfolds"*, formalized as two chains differing in one sign — one passing, one failing at the step the withdrawal notice names. Shows `hole … cites` carrying 36 borrowed results, and doubles as the LLM-ergonomics exercise the citation mechanism came out of. Needs `git submodule update --init` |
| `std/` | the standard library: arithmetic (`peano`), the integers (`integer`), abstract group theory (`group`), set algebra over a universe (`set`), the theory of mappings (`function`), and the number tower above them. A theory that outgrows one file becomes `std/X.b4m` beside a directory `std/X/` of sub-theories (`std/integer/divides.b4m`), and the parent forwards their headline results — so `theory integer` reaches the order, the division algorithm and gcd/Bézout directly |
| `aata/` | **literate transliterations of an abstract-algebra textbook** (Judson's AATA, GFDL) verified in 2b4m — the book's prose reproduced in order, each stated result followed by a checked proof; see `aata/README` |
| `AGENTS.md` | the entry point for coding agents: build and gate commands, and where each instruction file lives |
| `agents/` | agent-facing assets. `2b4m-query-skill/` (a Skill teaching when to reach for `2b4m query` over `grep`) is linked into `.claude/skills/`; `2b4m-cheatsheet.md` and `style-guide.md` (the proof-label, naming and model-mapping conventions) into `.claude/rules/`, loaded when a `.b4m`/proof `.md` is edited; `no-python-edits.sh` into `.claude/hooks/`. `debug-guide.md` (the diagnostic flags — `--trace-facts`, `--axioms`, `debug accelerant`/`taint`/`model` — and which symptom calls for which) is not linked; read it directly |
| `tests/` | the integration suite: `zig build test` spawns the built `2b4m` on each corpus file and asserts its exact stdout/stderr/exit. Gates live in subject-grouped `tests/test_*.zig` (cli, tactics, std, aata, examples, query, imports), each a one-line `ctx.ok`/`ctx.fail` (see `tests/Ctx.zig`); fixtures are grouped by what they test under `tests/cases/` (see its README); `build.zig` stays build configuration |
| `GUIDE.md` | every keyword, the kernel design, the built-in accelerated tactics |
| `DEBUG.md` | engine-developer tooling: `--perf` counters, `--perf-memory` allocation report, `--audit-task-arenas`, `--chaos` |
| `design/` | how the mechanisms work, described as they are: `model-design.md` (the `model` universe-of-discourse mechanism), `namespaces.md` (the `{model, file}` pair), `lazy-eval.md` (the demand-driven engine), `acceleration.md` (the accelerated-tactic registry and trust disclosure), `conventions.md` (file layout and proof-writing style; names are in `agents/style-guide.md`) |
