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

## 1. Cleanup

**Blocked by: nothing. In progress.** The user's "refactor" in this queue means CLEANUP — recorded because
the word invites the wrong reading, and memory `architecture-refactor-roadmap` describes a
different, much larger effort that is NOT this entry.

**ORDER:** the mechanism parts (a)-(b), then the audit surfaces (e)-(g), then (h) the diff
lint, then (i) LAST — it is the one piece that touches an accelerant's generated certificate,
so it wants a quiet tree. The
user's framing: the lemma/exercise work and the export sweep are implicitly part of this
cleanup, not separate queue entries.

The audit surfaces:

**(e) Audit the top-level docs.** Nine files at root, and the plan docs are the suspect ones —
a delivered plan is worse than no plan, because it reads as outstanding work.

| file | size | status to establish |
|---|---|---|
| `GUIDE.md` | 138K | the language reference; audit for drift, not deletion |
| `PAINPOINTS.md` | 138K | append-only log; check nothing live is buried |
| `README.md` | 20K | |
| `QUEUE.md` / `PINNED.md` | 18K / 21K | keep in sync, one home per item |
| `EXP-SERIES-SHARED-PLAN.md` | 43K | **DELIVERED** — verified: all 7 trig axioms retired, `cexp` survives only as a deliberate alias. Delete it. |
| `ABSTRACT-INTEGRAL-PLAN.md` | 6K | re-probe; step 1 is done, later steps are entry A |
| `LOCAL-KEYWORD-PLAN.md` | 4K | memory `keyword-renames` says `local` is NOT started |
| `SORT-MODEL-SUBSORT-DISCIPLINE.md` | 6K | parked by the user 2026-11-30, still open |

**(f) Create `AGENTS.md`** — it does not exist yet. NOTE THE EXISTING LAYOUT before adding a
fourth place for instructions: `agents/` holds the canonical files (`2b4m-cheatsheet.md`,
`style-guide.md`, `debug-guide.md`, `no-python-edits.sh`), and `.claude/rules/` +
`.claude/hooks/` SYMLINK into it, plus three rules of their own (`aata-guide.md`,
`editing-proofs.md`, `std-guide.md`). That arrangement is deliberate and consistent — verified,
not duplication. `AGENTS.md` should be the entry point that points AT these, not a copy of them.

**(g) Delete stale memories.** 154 files in
`~/.claude/projects/-home-ityonemo-code-2b4m/memory/`. Known rot: items recorded as pending that
have since landed, and anything naming a file or flag that no longer exists — memory is explicit
that a recalled fact reflects what was true when written. `MEMORY.md` is the loaded index, so
every deletion needs its pointer line removed too.

Known content debt to fold in, each verified today:

- **The duplicate `intheory aPointwiseSumOfSummableSeriesSumsToTheSum`** in
  `std/complex/sequence/series.b4m` — confirmed, 2 entries. The manifest accepts a repeated
  entry without complaint, which is itself worth a PAINPOINTS note.
- **The `cexp` spelling collapse** — confirmed, 59 sites, purely cosmetic.
- **A marker for definition-in-long-form axioms.** The user confirmed these are "definition"
  axioms to be renamed under a future `definition-reform`; until then nothing distinguishes one
  from an ordinary axiom. Leave the definitions alone, add the marker.

**NOT in scope unless chosen deliberately:** `PINNED.md` item 3 (`ring.negAdd` is oriented
against the corpus) is a real cleanup but a multi-file change with its own blast radius, so it
stays pinned rather than being swept in. Removing `definitionOfSubtraction` WAS in that
category and is now (d) below, scheduled last of the mechanism parts.

### 1(a). The EXPORT-HYGIENE sweep: headlines into examples, scaffolding into lemmas

**Blocked by: nothing.** The examples files are converted to `exercise` (`d2c2d56b`), so they
no longer appear in the report at all — an exercise is not an askable node.

**THE UNCITED SIDE IS DONE.** Every uncited `std/` theorem is now exercised, deleted as a
restatement or scaffolding, or sits in one of the three PAINPOINTS 55 exerciser files
(`complex/polynomial`, `real/polynomial`, `ring/isomorphism`). Rulings that governed it: an AATA
citer means keep AND exercise; no AATA citer is NOT grounds for deletion — judge headline status
on its merits. **What remains is the OVER-EXPORT side** — facts cited only from their own file,
which want `lemma` — still to do. The figures below are the pre-sweep measurement.

**THE TOOL FOR THIS IS BUILT:** `2b4m query cites` (rebuilt `10093843` on a parse-once citation
index) reports, per fact, every citer at its step — so headline-vs-scaffolding is a read rather
than a grep. `query cites <file>` is the per-file working view; a name whose citers are all its
own file is over-exported.

**PASS NO SCOPE ARGUMENT.** The citer scope defaults to the target's directory, which is the
hygiene question. `query cites std .` widens it to the whole repo and counts `tests/` fixtures,
`scratch-*/`, a stale `zig-out/` copy and GUIDE's worked examples as citers of std — 126
spurious edges, measured.

**THE USER'S RESOLUTION for the headline tension:** a theory's top result is exported because it
IS the point of the theory, not because a downstream file needs it — so cite it in the theory's
examples file, the same job `<namespace>/examples.b4m` already does for AXIOMS under
`--library`. Once headlines are cited, a genuinely-uncited export becomes a real signal instead
of noise.

**MEASURED with `2b4m query cites std` (1.4s over the whole library). Supersedes every earlier
figure in this entry** — a grep estimate of ~700, then 1014/448/1197 from the spelling-matching
first version of the tool, which could not resolve a qualified name to the file it actually
names and so mis-attributed anything declared in two files at once (259 of std's names are).

**A NODE IS NOT AN EXPORT.** The report asks about every citable fact — `theorem`, `axiom`,
`hole` and `fact` alias — so its denominator is larger than the old "exports" count and the two
are not comparable. Aliases are split out below because an alias cited only in its own file is
what an alias is FOR, not over-export.

**5387 nodes, 16682 citation edges.** Of the 3508 `theorem`/`axiom`/`hole` nodes:

| category | count | what it means |
|---|---|---|
| **uncited** | **713** | nothing cites them at all — the sweep's judgement surface |
| **own-file-only citers** | **928** | OVER-EXPORTED: cited, but only from inside their own file, so `lemma` is the right keyword |
| cross-file citers | 1867 | genuinely exported and genuinely used — leave alone |

Of the 1879 `fact` aliases: **349 uncited**, 1530 cited.

**AN UNCITED ALIAS IS STILL A JUDGEMENT, NOT A PRUNE.** Three reasons, and each bites:

- **`2b4m edit prune` does not implement this list.** It drops an alias no other token in THAT
  FILE spells; the report's "uncited" means no citer anywhere in `std/`. An alias can be
  spelled in its own file and still be uncited by std, and vice versa.
- **The alias may be the convenience surface a caller is meant to use.** `std/complex.b4m`
  re-exports a block of `std/complex/modulus.b4m` facts that nothing in std takes, because
  `aata/` imports `complex_modulus` directly. Deleting them decides whether `complex.b4m`
  presents modulus facts at all — a design question about the file's interface.
- **An accelerant's generated proof cites by WELL-KNOWN NAME**, so a load-bearing alias can
  read as uncited. See the blind-spot note below; strict `check <file>` is what settles one.

ZERO uncited nodes sit in an examples file, because those are now `exercise` and an exercise is
not an askable node. Concentration is in the number tower, where each carrier re-proves an
order/arithmetic fact under its own name and only some copies have a consumer:

```
45  std/rational.b4m                 33  std/real.b4m
41  std/permutation/alternating-identities.b4m
38  std/peano.b4m                    33  std/complex/polynomial.b4m
38  std/integer.b4m                  31  std/integer/order.b4m
34  std/group.b4m                    29  std/real/polynomial.b4m
```

**RE-RUN THE QUERY RATHER THAN TRUSTING THESE NUMBERS** — they move with every commit, and
`query cites <file>` gives the per-file answer with each citer's step, which is what a
headline-vs-scaffolding judgement actually needs.

**THE FAMILY PATTERN IS NOT DEAD CODE.** A per-sort family (`notLessOrEqualImpliesLessThan`
exists six times — real, rational, peano, integer, ring, abstract order) and a model shim
(`aSequenceWithALimitConverges`, three times) exist so each carrier has the fact under its own
name and so bare-name accelerants resolve. "Uncited" there means "no consumer yet", not
"delete". Decide a family as a CLASS, not name by name.

**THE SWEEP IS TWO-SIDED AND CANNOT BE MECHANICAL.** The pilot proved this on
`real/differentiable/mean-value.b4m`: `theMeanValueTheorem` and `rollesTheorem` are genuine
headlines, but `theTiltsEndpointsAgree`, `aPointStrictlyInsideHasARadius`,
`theTiltsQuotientIsTheShiftedQuotient` and five more are internal scaffolding that should be
`lemma` and not exported at all. Every one of them IS cited within its own file, so nothing is
dead — they are OVER-EXPORTED. So each name needs a judgement: headline → cite in examples,
scaffolding → demote. Memory `intheory-overused-vs-lemma` is the same observation from the
other direction.

**THE PILOT'S SHAPE, to copy:** `std/real/differentiable/examples.b4m` restates each headline
verbatim and closes it with one `[using import(...) <name>]`, as an `exercise`. Reachability is
the point; a contrived instance would prove less and rot faster.

### BATCH 1 RESULT: the eight PROTECTED files, and why their ring axioms are not deletable

A file named as a canonicalizer's THEORY has its well-known fact names cited by every generated
proof that runs the tactic against it — cross-file, with no source token spelling them. The
theories in use, and the file each resolves to:

| theory | file |
|---|---|
| `real` | `std/real.b4m` |
| `integer` | `std/integer.b4m` |
| `rational` | `std/rational.b4m` |
| `complex` | `std/complex.b4m` |
| `ring_commutative` | `std/ring/commutative.b4m` |
| `absolute` | `std/real/sequence/series/absolute.b4m` |
| `peano` | `std/peano.b4m` |
| `field` | `std/field.b4m` |
| `ordering` | `std/peano/order.b4m` |
| `parity` | `std/peano/parity.b4m` |
| `int_divides` | `std/integer/divides.b4m` |

**DERIVE THIS LIST FROM THE WHOLE REPO, NOT FROM `std/`.** The last three are protected only by
citers under `tests/`, which no std-scoped query can see — batch 1 deleted
`std/peano/order.b4m`'s `addIsCommutative` on a green library sweep and broke
`tests/cases/tactics/farkas/farkas_sum.b4m`, whose `[using arithmetic(ordering)]` needs it. The
command that produces the list:

```
grep -rhoE "using (polynomial|polynomial_quantified|arithmetic|definition_consistency)\([a-z_]+\)" \
  --include=*.b4m --include=*.md std/ aata/ examples/ tests/ | sed -E 's/.*\(//; s/\)//' | sort -u
```

**So the batch gate is `check std --library` AND `zig build test`.** The library sweep alone is
not enough.

**Do not demote or delete a ring/order axiom name in one of these.** Batch 1 tried it on 28 such
theorems (`negAdd`, `negNeg`, `mulZeroLeft`, `addZeroRight`, … in `ring/commutative.b4m`,
`domain.b4m`, `field/order.b4m`, `rational.b4m`, `peano.b4m`) and strict `check std` failed in
`std/ring/binomial.b4m`, whose `[using polynomial(ring_commutative)]` step cites
`addZeroRight` through its generated proof. The diagnostic cannot even name the fact — it prints
`'' is a `lemma`` — because no token in the source spells it. Restored; the gate is green.

The `(uncited)` reading for these is an artifact of the blind spot, not a finding.

### THE METHOD, per batch (user's, 2026-12-11)

Work the list in batches. For each name in a batch:

0. **If it is obviously a headliner, build its `examples.b4m` entry** and stop — the name stays
   a `theorem`, now reached.
1. **Confirm nothing outside std wants it.** `2b4m query cites <file>:<name> aata` and
   `2b4m query cites <file>:<name> examples` must both report `(uncited)`. A hit means it is a
   genuine export of the library and the question is closed.
2. **Delete it.** Then, *if any name in the batch could be reached by a well-known-name citation*
   — the file runs `[using polynomial(T)]` / `[using arithmetic(T)]`, or the name is one of the
   ring-axiom spellings in `src/Accelerants/` — run `2b4m check std` (STRICT, not `--fast`: the
   generated cite only has to resolve when the certificate is built).
3. **If that check fails, restore and build an example instead.** The failure is the proof it
   was load-bearing, and the only way the blind spot below surfaces.

**TWO CORRECTIONS TO THE METHOD, both from batch 1:**

- **A per-file `check` is NOT sufficient; the batch gate is `check std --library` AND
  `zig build test`.**
  `std/integer/sum.b4m` passed its own check with an alias removed and failed the library sweep,
  because the generated proof that needed it only materializes in a whole-library run.
- **A canonicalizer resolves its well-known names in the THEORY's scope, not the citing file's.**
  Deleting `mulNegLeft` from `std/integer.b4m` broke `std/integer/sum.b4m`, which has its own
  `fact mulNegLeft` — intact and irrelevant, because `[using polynomial(integer)]` looks in
  `integer`. So a name in one of the eight protected files is load-bearing even where every
  citing file aliases it independently.

**Bisect per FILE, not per batch.** Deleting all of a batch at once produced 95 errors across 26
files, including files never touched — the demand engine propagates a failure, so the output does
not say which deletion caused it. Delete one file's worth, check, revert, move on; then apply the
clean set together and run the library gate once.

### The separate finding: `std/` files no `std/` file imports

**66 of them; 24 are `*examples.b4m`, which is by design** — nothing ever imports an examples
file. Of the other 42, twenty are reached from `aata/` or `examples/` and so are leaves of the
library rather than dead (`field/gcd`, `field/ideal`, `group/isomorphism`, `permutation/listing`,
`set/subsets`, `integer/polynomial`, …). That leaves **22 reached by nothing in the repo at all**:

```
complex/continuity          group/sized-group        real/continuity/boundedness
complex/contour             group/third-isomorphism  real/heine-borel
complex/polynomial          integer/family-gcd       real/metric/holomorphic
cyclic                      permutation/group        real/polynomial/function
group/counted-listings      permutation/symmetric    ring/first-isomorphism
primes/classes              primes/divisibility-parity  ring/isomorphism
rational/abs                set/counted-sets         subgroup/products
theories/dirichlet/lseries
```

Several are expected in-progress leaves — `real/heine-borel.b4m` is entry B;
`real/metric/holomorphic.b4m` and `complex/contour.b4m` are entry A's machinery;
`real/polynomial/function.b4m` and `theories/dirichlet/lseries.b4m` are recent work whose
consumers are not written yet.

**But `std/complex/polynomial.b4m` has 51 exports and no reader anywhere** — an entire parallel
ℂ polynomial tower nothing uses. That is not export hygiene; it is a "why does this file exist"
question, and it needs a decision before anyone touches its exports.

(The earlier "30 files / 12 non-examples" figure here was repo-wide, counting an `aata/` import
as enough. Under the std-only scoping these numbers replace it.)

### What the measurement does and does not see

- **"Uncited" means uncited BY `std/`** — the user's scoping ruling. `aata/` and `examples/`
  citations do not count, so a std headline only a transliteration reaches reads as uncited, and
  that is deliberate: std should stand on its own.
- **A `model(M) src.thm` transfer IS counted**, resolved through the citing file's own import of
  the source — the substring matcher this entry used to describe could not do that.
- **BLIND SPOT 1, the one that matters for this sweep: an accelerant's GENERATED PROOF cites by
  WELL-KNOWN NAME.** `polynomial`, `arithmetic` and the assoc family reach for
  `addIsCommutative`, `mulLeftSwap`, `negNeg`, `induction` and some forty more by name in the
  citing file's scope. No source token spells them, so a fact whose only consumer is a generated
  certificate reads as `(uncited)`. Forty-one of the uncited names below are exactly these
  spellings. The tell is a file that runs `[using polynomial(T)]` / `[using arithmetic(T)]` and
  carries a block of ring-axiom aliases; STRICT `check` is what settles one, which is why step 2
  of the method exists.
- **BLIND SPOT 2:** a fact reached through a model's SOURCE namespace without importing the
  source directly. `check --trace-facts` is the authority for both — it reports what each
  citation resolved to after elaboration.

### 1(b). CATALOG AND SETTLE THE NAMING CONVENTIONS, then sweep

**Status: USER DIRECTION 2026-12-10, measured, NOT started.** Moved here from PINNED: this
is cleanup, and it wants doing while the docs are open in (e). Two related questions surfaced
together, and they must be SETTLED AS ONE before any editing, because the answer to the second
decides whether the first is even a violation. **The deliverable is a written convention in
`.claude/rules/std-guide.md` plus a sweep that makes the corpus match it** — not a sweep first.

### Question A — may a sub-topic file RENAME the sort it inherits?

**User ruling: no.** Do not change `Ring` to `R`, or `Field` to `F`, in any sub-topic `.b4m`
file; a sub-topic should spell its parent theory's sort the parent's way.

**Why it matters beyond tidiness.** A renamed sort reads as a DIFFERENT sort, and that mis-read
cost real time: `ring_poly.R` looked like an abstract parameter distinct from `ring.Ring`,
which is why a "true lift" of the evaluation theory was attempted at all. Verified while
measuring that `sort R = ring.Ring` is a TRUE alias — a fact stated over `ring_poly.R`
discharges a goal written `ring.Ring` — so the rename buys nothing semantically. It is pure
spelling. (The lift then failed for an unrelated and genuine reason: a concrete carrier MODELS
the ring rather than instantiating it, so `ring_poly.power` cannot be applied to a `Real` at
all — `expected sort 'Ring', got 'Real'`.)

**MEASURED: 24 single-letter sort aliases under `std/`, of which FIVE are genuine renames.**
The other 19 faithfully propagate an already-renamed sort downstream, or are
`sort Q = rational.Q` where `Q` is the origin's own name. Five root causes, each spawning a
chain:

| file | today | parent's spelling |
|---|---|---|
| `std/ring/polynomial.b4m:39` | `sort R = ring.Ring` | `Ring` |
| `std/ring/factor.b4m:26` | `sort R = ring.Ring` | `Ring` |
| `std/field/polynomial.b4m:30` | `sort F = field.Field` | `Field` |
| `std/field/units.b4m:19` | `sort F = field_order.OrderedField` | `OrderedField` |
| `std/subgroup/product.b4m:26` | `sort G = subgroup.Grp` | `Grp` |

Downstream propagators to follow once the roots change: `field/poly-units.b4m`,
`field/zero-count.b4m`, `ring/factor-examples.b4m`, `ring/first-isomorphism.b4m`,
`ring/polynomial/monomial.b4m`, `group/{correspondence,first-isomorphism,third-isomorphism}.b4m`
(all `= group_factor.G`). The ten `rational/*` files are already correct — leave them.

### Question B — should `Q`, `R`, `C` be ANOINTED, retiring `Real`/`Complex`/`Rational`?

**User's proposal, and it points the opposite way from A's letter-avoidance:** ℚ, ℝ, ℂ are
universally-read mathematical NAMES rather than abbreviations, so they may deserve to be the
canonical spellings — never `Real`, `Complex`, `Rational`.

**THE CORPUS IS ALREADY INCONSISTENT AT THE ORIGIN, which is the strongest argument that this
is drift rather than convention:** `std/rational.b4m:44` declares `sort Q`, while
`std/real.b4m:28` declares `sort Real` and `std/complex.b4m:17` declares `sort Complex`. ℚ is
already anointed; the other two are not.

Scale, measured: `Real` ~9599 occurrences, `Q` ~2414, `Complex` ~1144 across `std/` and
`aata/`.

**THE BLOCKER, and it is why A and B must be settled together: `R` and `C` are ALREADY TAKEN
for abstract structures.** `std/ring/isomorphism.b4m:129` declares `sort C` ("the third ring,
for transitivity"), and four files use `R` for an abstract ring. So anointing `R` = ℝ and
`C` = ℂ collides head-on with the very single-letter aliases Question A wants to remove —
which is tidy if A is done FIRST (it vacates `R` and `C`), and a hard conflict if B is done
first. **Order: settle both rules, apply A, then B.** Note `std/ring/isomorphism.b4m`'s `C` is
a BARE declaration, not an alias, so A as stated does not reach it; the audit must decide its
new name separately (`RingC`? `Third`?).

### What else the audit should cover, since it is opening the question anyway

- **The BINDER rule is a DIFFERENT question and should be stated as such.** `agents/style-guide.md`'s
  single-letter table reserves `a, b, c` for binders over an abstract structure and `x, y` for
  reals; `forall a: Ring` keeps its conventional one-letter binder under any answer above. The
  audit should say explicitly that the SORT rule and the BINDER rule are independent, because
  today a reader can mistake one for licence for the other.
- **No contradiction to undo in the existing rule text — checked.**
  `.claude/rules/std-guide.md:163` ("A POLYNOMIAL file is a root concept parameterized over its
  coefficients … the bare names go to the degree/index arithmetic") is about CONST and OPERATOR
  prefixing; its examples are `IZEROP` and `INT_ZERO`. It says nothing about sort names. So the
  sweep needs a NEW line stating the sort rule, not a rewrite of an opposing one.
- **The visitor-prefix rule is already written and already swept once** (`nat_`/`INT_`/`real_`,
  ~4770 uses cleared over eight commits ending `1009499`, plus ~1300 more in a second pass).
  Worth re-measuring for fresh drift while the audit is open rather than assuming it held.

### Mechanics, from the ℕ-power flip (`2e73809f`) and the ring-evaluation branch

Use `2b4m edit rename`: it refuses a taken name and leaves QUALIFIED names alone, since a
qualified name belongs to its source theory and is never the local file's to respell. Expect
theorem counts to stay IDENTICAL across the sweep — that is the signal it carried no
mathematics. Vacate outgoing bare names BEFORE the incoming ones arrive, or they collide
mid-rename. And grep `aata/` as well as `std/`: the ℕ flip missed three occurrences in
`aata/2.3-primes-exercises.md` plus two integration tests asserting on their output.

### 1(h). A DIFF-AUDITING SCRIPT for commit time

**Status: USER REQUEST 2026-12-10, NOT started, NOT scoped.** Wanted: something that audits the
staged diff when a commit is made, catching the classes of mistake this session produced
repeatedly. It is NOT the strict gate — `pre-commit` already sweeps `std --library` and the
changed `aata/` files — it is the LINT above that, on the diff itself.

**WHAT IT SHOULD CATCH, drawn from what actually went wrong rather than invented:**

- **A `.b4m` comment narrating history.** `.claude/rules/std-guide.md` forbids it absolutely
  ("measured 2026-12-04", "this used to be", "turned out to be", dates, commit hashes) and the
  rule is easy to violate while writing a header that explains a change. A regex over ADDED
  comment lines in `.b4m`/`.md` would catch most of it.
- **A doc claim the diff falsifies.** Twice this session a file header asserted something the
  same commit made untrue — `real/function.b4m` said a schema "cannot be reached by alias", and
  `pre-commit`'s own header said it fires on a merge. Hard to automate in general; a cheap
  version flags an added/changed `.md` or header line containing "cannot", "never", "always",
  "only" for a human read.
- **A keyword or enum added without its companion lists.** Adding `exercise` needed `lexer`,
  `parser`, `ast`, `fmt`, `edit` and two query modules; the ENUM sites were compiler errors but
  the STRING-TAG lists were not, and `fmt` shipped broken until a fixture caught it. A check
  for "a new `keyword_*` tag added but some `.keyword_` list unchanged" would have flagged it.
- **An asserted fixture message changed without its test.** Several times a diagnostic's wording
  moved and the `tests/` golden had to follow; a diff touching a `sink.add(` format string
  without touching `tests/` is worth a prompt.
- **A theorem-count change in a commit claiming to carry no mathematics.** A naming or docs
  commit should leave `std --library`'s count IDENTICAL; that is the stated signal in the
  naming-sweep notes, and a script can assert it from the pre- and post-commit counts.

**DESIGN NOTES.** Run it from `pre-commit` after the strict sweeps, so a red tree fails on
mathematics first. It should WARN by default rather than abort — these are heuristics, and a
false positive that blocks a commit will get the whole thing disabled. Live in `.git/hooks/`
beside the other two (untracked, per the user's call on hooks, revisitable).

**NOT A SUBSTITUTE for `--fast`.** The invariant that `--fast` and strict agree BOTH ways broke
this session because I ran only strict gates; the fix for that is running both, not a diff lint.
Worth a line in the script that reminds, or a cheap `--fast` run when `src/` is touched.

### 1(i). Remove `definitionOfSubtraction`: `polycanon` must cite the clause via `import(I)`

**Route established 2026-12-01; the surface is now settled, the accelerant work is not.**

The goal: delete the five `definitionOfSubtraction` theorems so `sub`'s definition block is the
only source of truth.

Pointing `polycanon.zig` at the published clause name `definition{sub}{0}` through
`RuleCite.global` makes a shim-free fixture certify — measured. It fails on files that reach
`sub` by ALIAS (33 of them), because the plain `definition` rule resolves in LOCAL scope, and
`polycanon` passes either no qualifier (bare `polynomial`) or the selector's.

I first concluded the clause was "reachable only in its declaring theory". That was WRONG:
`[using import(I) definition(N) sym]` resolves it cross-file and always did. The qualified form
`[by definition(N) ns.f]` is now REJECTED on purpose (user's call — one way to do it), with a
diagnostic naming the import form; see `tests/cases/definition/clause_cite_*`.

So what remains is: have the generated certificate cite the clause the way the import path
does, i.e. resolve it in the DECLARING theory's namespace. `polycanon` holds `ops.sub`'s
InternPool index, so the declaring file should be recoverable from it; the question is whether
`RuleCite.global`'s token can carry that namespace, or whether a new `RuleCite` variant is
wanted that emits the `import(I) definition(N)` shape.

Gotcha for any token-based approach: the plain-`definition` rule reads its arm from the token's
SOURCE SPAN (`Prove.zig:3163`, `self.text(a)`), so a synthetic token carries no numeral — that
path needs a real AST field (`definition_arm`), not a fabricated `.number` token.

Second gotcha, and it bites any NEW reader of a clause: the name is MANGLED
(`definition{sub}{0}`), and every path that resolves one has to re-derive it — the bare symbol
names the `oper`, whose decl states no formula. There are now four such re-derivations
(`RefScan`'s `.definition` and `.import` arms, `Prove.resolveFactIn`'s import path, and the two
admit readers `trustedCiteName`/`admitImport`). The last two were MISSING until 2026-12-10 and
made `[using import(I) definition(N) f]` pass strict while failing `--fast`; see PAINPOINTS 52b.
A fifth re-derivation in `polycanon` is what this item needs, so expect the same trap.

### 1(j). Route the scope-walking queries through the Loader

**Blocked by: nothing. Small.** `query cites`, `query search` and the other corpus walks read
every file in scope through `collectSearchFiles` — a synchronous `readSource` per file, serially,
before any parsing starts. The engine's `Loader` already does these reads asynchronously
(io_uring ring thread) and the queries bypass it. The WALK itself needs no scheduling — a parse
depends on nothing but its own bytes, and the citation index is built from tables complete
before any lookup — so this is a reads-only change: feed parses from the Loader, keep the pass
sequential. Not the task engine; nothing in a query ever waits on another task's result.

### 1(k). Delete the `<- Model@thm` projection form

**Blocked by: nothing. Moderate.** A model obligation may be discharged as
`src.ax <- OtherModel@src.thm`, transferring `src.thm` through `OtherModel` inline. Nothing in
`std/` uses it. The house pattern is to forward the theorem by hand, with a one-line shim
`theorem t: <stmt> [using model(OtherModel) src.thm]` and `src.ax <- t`. That keeps the transfer
visible, citable and greppable rather than hidden inside the model block. User ruling: delete
the feature.

What it touches:
- the parser's `@`-tail on `<-` and its `:`-map rejection (`parser.zig` ~2064-2130);
- the lexer's `@` projection tail (`lexer.zig` ~296);
- `ast.Mapping.projection`;
- `ModelTask.resolveProjection` and its call;
- the projection arms in `query/cites.zig` and `debug/model.zig`;
- comments in `Context.zig` and `InternPool.zig`;
- the fixture `tests/cases/model/model_subgroup_transfer.b4m` and its tests, rewritten to the
  shim form if what they cover is still worth covering;
- GUIDE.md (lines ~142, ~1130, ~1199) and the cheatsheet's "`@`-projection is `<-`-only".

The `Model@theorem` prefix in transferred-step LABELS is a different thing (a synthetic name in
diagnostics) and stays.

## 2. Carathéodory / the chain rule

**Blocked by: entry 1.** `(f∘g)'(a) = f'(g(a))·g'(a)`.

**THE ROUTE IS DECIDED: Carathéodory** (user, 2026-12-10 — "caratheodory, please"). The
alternative was the classical quotient-of-quotients argument, which needs a case split where
`g(z) = g(a)` near `a`; that split is genuinely fiddly formally, and the standard textbook proof
is subtly wrong without it. Carathéodory characterizes differentiability as "there is a
CONTINUOUS `φ` with `f(z) − f(a) = φ(z)·(z − a)`", after which the chain rule is
`φ_f(g(z))·φ_g(z)` with **no split anywhere**. The price, accepted: a second characterization
plus the theorem that the two agree, so every existing derivative theorem then has two front
doors.

Needs, in order:

1. **A pointwise COMPOSITION builder — the TENTH.** `std/real/function.b4m` has nine
   (negation, sum, product, scaling, shift, tilt, identity, constant, power); composition is
   missing, on the same `functionFromSpec` template as the rest.
2. **The Carathéodory characterization** stated, and the equivalence theorem against
   `isDerivativeAt`.
3. **The chain rule** as `φ_f(g(z))·φ_g(z)`.

---

## Queued behind the above, with no order fixed yet

Order between these two is fixed (Goursat first), but they are not scheduled against entries
1-4 above.

## A. Goursat/Cauchy — the chain, and where it stands (started 2026-12-02)

GOAL: `holomorphic => analytic`, which is what the IDENTITY THEOREM needs and therefore what
GRH gap #7 (analytic continuation) needs. The identity theorem's "zero set of f-g is open" half
is FALSE from differentiability alone — real counterexamples exist — and holds for holomorphic
functions precisely because they are locally power series. So that half IS this theorem.

THE CHAIN:

  1. Riemann integral of a `Value`-valued function over a real interval   DONE
  2. C instance (model it)                                                DONE
  2b. the ML BOUND, |int| <= M(b-a)                                       DONE
  3. paths [0,1] -> C and their derivatives                               DONE
  4. the contour integral, int f(gamma(t)) gamma'(t) dt                   DONE
  5. GOURSAT: int over a triangle boundary = 0                            not started
  6. Cauchy integral theorem, then the formula                            not started
  7. geometric expansion of 1/(z-a) inside the formula => analytic        not started

R's integral instance is still unbuilt — only C was needed, and building R's would be an
unexercised instance.

STEPS 3-4 ARE DONE: `std/complex/contour.b4m`, 5 theorems, 3 axioms. A CONTOUR CARRIES ITS
VELOCITY — `position(c, t)` is gamma(t), `velocity(c, t)` is gamma'(t), given together rather
than the second derived from the first. A path is `Real -> Complex`, so its derivative divides a
complex difference by a REAL step: a third notion, distinct from both the self-map derivative
and the complex one. "A smooth path" is a hypothesis in every contour argument, and carrying the
velocity is what that amounts to.

The parameter runs 0 to 1, which fixes the endpoints and supplies the nondegeneracy `0 < 1` that
integral uniqueness asks for, once.

`aTracedIntegrandExists` is what makes the contour integral FORMABLE: the velocity is an
integrand by `integrandFromSpec`, and its pointwise product with `f` is one by
`aPointwiseProductIntegrandExists`.

STEP 2b IS DONE: the ML bound, in three layers.

`std/real/approximation.b4m` (NEW) proves the principle every epsilon argument ends on: a bound
every approximation respects is respected by the thing approximated. The separating epsilon is
the mechanism, with a HALVING, because the integral's approximations give a weak bound
(`|int| - |sum| <= eps`) and the separation reads a strict one.

`std/real/vector.b4m` gained the norm laws proper — `theZeroHasNoSize`,
`theNormOfASumIsAtMostTheSumOfNorms`, `aNonnegativeScalingMultipliesTheNorm`, and
`theNormIsTheDistanceFromZero`, which ties the size family to the difference family the epsilon
machinery reads. Then the Riemann-sum bound by induction, the reverse triangle inequality, and
`theIntegralIsBoundedByTheBoundTimesTheWidth`.

THE INDUCTION CARRIES A `k <= n` GUARD. `isPartitionOf` orders the ticks only BELOW n; past the
count the sequence is unconstrained, so an unguarded induction would claim what the partition
does not give. That turned a plain induction into a bounded one and wanted
`std/peano/order.b4m`'s new `aSuccessorBoundIsAStrictBound` (`succ(a) <= b` is `a < b`).

WHAT STEP 5 STILL NEEDS, measured rather than guessed. Goursat subdivides a triangle into 4,
keeps the one whose boundary integral is at least a quarter of the whole, and iterates; the
nested triangles shrink to a point where differentiability makes `f` affine, and an affine
function's integral over a closed contour vanishes, forcing the whole to be zero. Three pieces
are absent:

  - the integral of an AFFINE function over a closed contour is zero (needs integral linearity,
    which `std/real/vector.b4m` does not yet have — sums and scalings of integrands)
  - NESTED INTERVALS / shrinking sets converge to a point (nothing in std does this)
  - the triangle SUBDIVISION geometry itself, and the 4-way split of the boundary integral

Integral linearity is the one to build next: Goursat needs it, and so does every other
integration argument.

STEP 1 IS DONE: `std/real/vector.b4m`, 8 theorems, 11 axioms all exercised, no holes.

The parameter is REAL and the integrand is NOT, which is the shape of the whole file:
partitions, widths and the mesh are real; summands and the integral are `Value`s. The carrier
supplies a normed real vector space — `ZERO`, `add`, `scale(Real, Value)`, `abs` — which R
discharges with `mul` and C with `mul(fromReal(r), z)`.

`thePartitionsAtAnyMeshExist` is the key obligation, and not derivable: the interval must be
subdividable as finely as wanted. Without it `integratesTo` is VACUOUS — no partition meets the
mesh, so every value is an integral — the same vacuity `noPointIsIsolated` guards for limits.
`theIntegralIsUnique` needs `a < b` for exactly that reason.

Four carrier axioms were written and REMOVED because nothing rested on them: a plain triangle
inequality (superseded by the midpoint form over differences), `scalingByZero`, a
vanishing-difference law, and the norm of a nonnegative scaling. The last will likely return
when a sum BOUND is proved; `--library` is right to refuse it until then.

STEP 5'S RECURSION IS NOT A BLOCKER — FIRETESTED 2026-12-02, and I had called it the expected
trouble spot twice without checking.

`std/function/iterate.b4m` ALREADY EXISTS: `iterate(f, n, x)` with `iterateZero` and
`iterateSucc`. That turns primitive recursion into a CLOSED FORM, which is exactly what
`sequenceFromSpec` accepts. Measured on a toy system with `Triangle` opaque and `pick` an
arbitrary choice map (`/tmp` scratch, both theorems green):

  theBisectionSequenceExists           at(s, i) = iterate(pick, i, t0), via sequenceFromSpec
  theBisectionSequenceObeysTheRecursion  at(s, 0) = t0 and at(s, n+1) = pick(at(s, n))

The second is the one that matters — the recursion LAW, which is what a bisection argument
consumes — and it falls straight out of `iterateZero`/`iterateSucc` read through the sequence.

So NO recursive-construction schema is needed. The same route would have shortened the
Bolzano-Weierstrass approach to Cauchy-completeness, had `completeness` not offered a better
one. GENERAL LESSON: before concluding that recursion blocks a construction, check for an
iterate operator — a closed form through `iterate` satisfies a spec-based builder.

The normed layer is `std/real/normed-series.b4m` (absolute convergence) and
`std/real/vector.b4m` (an abstract normed real vector space, plus the Riemann integral of a
`Value`-valued function over it — RENAMED from `normed-integral.b4m` 2026-12-10, since the
carrier is the part other files will want; see `PINNED.md` item 8). It sits under `std/real/` because `abs`
and `dist` map into `Real` — a theory ABOUT ℝ parameterized over a carrier, the same reason
`std/real/metric.b4m` sits where it does. The `normed-` prefix on the series file rather than a
`sequence/series/` path: these are the abstractions ℝ and ℂ both MODEL, not members of either
carrier's own development, and `std/real/integral.b4m` stays free for the ℝ instance (which
needs the order on values the abstract theory lacks).

## B. Heine-Borel is blocked on FAMILY UNIONS, not on its proof (measured 2026-12-03)

`std/real/heine-borel.b4m` carries the cover vocabulary and two monotonicity facts; the theorem
is not proved and should NOT be proved in its current form.

THE PROOF IS UNBLOCKED, and each part was checked rather than assumed: the midpoint ordering is
ℝ arithmetic; the recursive interval choice is two mutually recursive `oper`s (firetested — the
state is a PAIR of reals, so Bolzano-Weierstrass's single-`Nat`-state `chain` does not transfer);
the widths vanish by `aLimitFixedByAFactorIsZero`, since halving fixes the limit by a factor; the
contradiction at the shared point reads `isOpen` once, for a ball, which
`std/real/metric/open.b4m` has.

THE STATEMENT IS THE BLOCKER. A cover is a SET of open sets. `std/set.b4m` carries only BINARY
union — no union over a family — and there is no sort of sets of sets, so "every open cover" is
unwritable. The file's `Family` + `inMember` encoding (an ℕ-indexed family given by its
membership relation) is a workaround that does not recover the uncountable case.

ORDER OF WORK: family unions in `std/set.b4m`, then the theorem stated generally. Proving the
indexed version first would mean writing the bisection twice.

WHAT DOES NOT NEED THIS: the EXTREME VALUE THEOREM, which is what the FTC chain wants, follows
from Bolzano-Weierstrass with no cover machinery at all.

**On Heine-Borel's blocker:** the user noted "sets of sets are a thing", which reframes family
unions as ordinary work rather than a blocker.

### Other, unordered

- **IMPORT HYGIENE: confirm the transitive-namespace leak is gone, then retire the memory.**
  Memory `import-no-transitive-namespace` records a DEFERRED want: importing `X` should expose
  `X.*` only, never `X`'s own imports as bare namespaces, with transitive access spelled
  `X.import.*`. **PROBED 2026-12-10 and it appears ALREADY CLOSED** — a file importing only
  `std/subgroup.b4m` and writing `group.Grp` or `group.E` fails with
  `reference not found: 'group'`, for both a sort and a const. The memory's premise ("today
  imports ARE transitively visible as bare namespaces") is therefore stale, presumably fixed by
  the namespace refactor.

  What remains is narrow: probe the other reachable kinds (`oper`, `pred`, a `fact` citation, a
  `model` source name) to be sure none leaks, then either retire the memory or record the one
  surface that still does. Cheap, and it removes a deferred item that is no longer real. Do NOT
  "implement" the change before checking — the probe says there may be nothing to implement.

- **A PAINPOINTS renumbering pass**, to run with the docs audit in entry 3 rather than
  piecemeal. Addressed entries are deleted and not renumbered, so the sequence has gaps; the
  numbers are stable ledger identifiers and nothing outside that file should cite them.
