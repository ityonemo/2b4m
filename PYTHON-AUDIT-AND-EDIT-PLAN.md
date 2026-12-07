# `2b4m edit` — a checked edit command, and the audit that motivates it

**Status: DESIGNED, not built.** User direction 2026-12-06, from an audit of one session's
28,557 tool calls.

## The measurement

One session, `~/.claude/projects/-home-ityonemo-code-2b4m/<id>.jsonl`, 179k transcript lines.

### Tool mix

| tool | calls | share |
|---|---:|---:|
| Bash | 27,833 | **97.5%** |
| Edit | 159 | 0.6% |
| Write | 126 | 0.4% |
| everything else | 439 | 1.5% |

Within Bash: **7,640 python3 invocations**, of which **5,076 write a file**. Plus 713 `sed -i`.

**So file editing happens through Python, not through the editing tools: 1% Edit/Write.**

### What those Python writes actually are

| shape | n | share |
|---|---:|---:|
| ONE exact string replacement — i.e. an `Edit` call | 2,006 | **39.5%** |
| several replacements in one script — i.e. N `Edit` calls | 1,429 | 28.2% |
| genuinely programmatic (loops, line arithmetic, scanning) | 1,531 | 30.2% |

**~68% are `Edit` wearing a costume.** The typical one is eight lines to open a file, assert a
substring is present, replace it, and write it back — which is one `Edit` call, done better:
`Edit` refuses an AMBIGUOUS match, where `assert old in s` only checks PRESENCE and silently
takes the first of several. That exact bug destroyed a green proof twice in this session.

### Failure rate, measured two ways

Exit code says 2.1% (163 of 7,640 crashed). **That number is misleading** — a Python edit exits
0 having written wrong content, and the failure surfaces at the next `check`.

Measured by what the next `2b4m check` said, over 4,949 clean-exit writes:

| outcome | n | share |
|---|---:|---:|
| check passed | 2,027 | 41.0% |
| semantic — proof genuinely unfinished | 1,314 | 26.6% |
| no check followed | 1,140 | 23.0% |
| **STRUCTURAL break the edit caused** | **468** | **9.5%** |

### What the structural breaks are

| kind | n | share |
|---|---:|---:|
| dangling reference (`reference not found`, `is never defined`, `not accessible`) | 271 | **57.9%** |
| now-unused declaration (`is never used`, `unused fact`) | 145 | **31.0%** |
| brace/step structure | 34 | 7.3% |
| binder shadowing | 18 | 3.8% |

**89% is reference-graph damage**: a rename that left a citation behind, or a deletion that
orphaned a declaration. Each is caught instantly with an exact diagnostic and clears in ~1.2
rounds — individually cheap, but 468 of them is the loop that makes editing feel like wading.

### What the asserts bought

| | n |
|---|---:|
| Python writes carrying an `assert` | 1,932 (38% of writes) |
| … that fired, stopping a bad edit | **74** |
| Python writes with NO assert | 3,144 (62%) |

An assert converts a silent wrong edit into a loud no-op. 62% of writes had none.

## The design (user's, 2026-12-06)

> a "2b4m edit" command that lets you laser in certain changes, like "substitute identifier x
> for y" and will quickly run a `2b4m check --fast` after, and fail if it causes a failure.

**The loop closes.** Every edit is atomic against the checker: apply, `check --fast`, and on
failure ROLL BACK and report. A broken intermediate state never exists, so the
edit-check-diagnose-repair cycle collapses into one command that either lands or does not.

That is what the 468 structural breaks really cost — not the repair, but that each one requires
noticing, reading a diagnostic, and composing a fix.

### Operations, ranked by the audit

| operation | attacks | share of breaks |
|---|---|---|
| `2b4m edit rename <file> <old> <new>` — an identifier, with every citation in the dependency closure | dangling reference | 58% |
| `2b4m edit prune <file>` — declarations and steps nothing cites, transitively | now-unused declaration | 31% |
| `2b4m edit replace <file> --unique <old> <new>` — refuses an ambiguous match | the 68% that are `Edit` calls | — |
| `2b4m edit step <file> <theorem> <label> ...` — insert/delete a step, closers and depth maintained | brace/step | 7% |

`rename` and `prune` need the reference graph, which the engine already computes — `query
whereis` resolves an identifier and the `--library` unused-axiom lint walks the graph, so the
information is in hand.

### `rename` IS NOT A TEXTUAL SUBSTITUTION — it is content-aware

An identifier rename transforms the declaration graph: the ENTITY is renamed and every parsed
REFERENCE to it rewritten. A token that merely spells the same letters is not a reference and
must not be touched. Three tiers, and the middle one is the refinement that makes the command
usable on this corpus (user, 2026-12-06):

| where the spelling appears | action |
|---|---|
| a parsed reference — a citation, a model key, an alias target | **RENAME.** The primary job. |
| inside BACKTICKS in a comment — ``` `UnitsGroup` ``` | **RENAME.** Backticks mark the token as the identifier being referred to, not prose. |
| bare in prose — "the units group is…" | **LEAVE, and REPORT.** Prose may need rewording rather than substituting, and only a human (or a model reading for sense) can tell. |

**Both halves of that are load-bearing, measured on this session's own `UnitsGroup` rename.**
The comment `// … models \`group.b4m\` onto THAT with \`UnitsGroup\`, whose` HAD to change — a
rename that skipped comments would have left a stale cross-reference pointing at a name that no
longer exists. And in the same commit the phrase "the units group" appearing as ENGLISH had to
be REWRITTEN, not substituted, because the sentence's content was "F* is not the units group" —
a claim about two different objects, which no substitution produces.

So: never a blind `sed`, never a comment-blind AST rename. Backticks are the corpus's own
marker for "this is code", and the command should honour it.

The report must therefore list the bare-prose hits separately — "3 sites renamed, 2 comment
references updated, 4 prose mentions NOT touched (listed)" — so the author knows where prose
still needs attention. Without that line a rename looks complete when it is not.

### The generative half: `new-theorem` and `insert-step`

`rename` and `prune` repair the reference graph. These two write NEW structure, and they attack
the failures the audit's counters could not see — the handful of 4-to-8-round episodes where
each repair produced a DIFFERENT error, so no same-kind streak existed to count. Every one of
them was a step or block inserted into a nesting whose surrounding closers and statements then
had to be adjusted consistently:

| incident | what went wrong |
|---|---|
| Rolle's closers | `fix g` never closed; `discharge-g` at depth 1 instead of 2; a doubled brace |
| a `fix m` insertion | placed AFTER the `assume`, so the binder never opened |
| a `fix tilt_base` insertion | closer depth wrong, a discharged conclusion mentioned a free binder, and 5 outer closer statements each needed the new binder added |
| removing a `fix c` level | the level went, its closers survived |

**`2b4m edit insert-step <file> <theorem> <before-label>`, body on STDIN** — insert a step, or
an `assume`/`fix`/`unpack` BLOCK, immediately BEFORE the named step.

```
2b4m edit insert-step std/real/differentiable/mean-value.b4m theMeanValueTheorem the-answer <<'STEP'
@the-width-is-nonzero |
  real.nonzero(sub(b, a))
  [using specialize a-positive-is-nonzero(sub(b, a)) the-width-is-positive]
STEP
```

**Body on stdin, not as an argument.** Proof text is multi-line with load-bearing indentation
and contains backticks, braces, quotes and `[by …]` brackets — everything a shell mangles.
Stdin takes it verbatim, and the command re-indents to the insertion depth, so the author writes
the step at ANY indentation and the tool places it correctly. That alone removes the
indentation class of failure.

**Anchored BEFORE, not after.** "Before `<label>`" is unambiguous; "after" is not, because at a
block's last step "after" could mean inside the block or past its closing brace — which is
exactly the `fix m` failure, where the insertion landed after the `assume` instead of before it.

The command owns what a hand edit keeps getting wrong:

* the opening brace and its matching close;
* the block's own concluding step (`discharge`/`generalize`/`unpacked`), named per the stock
  convention in `agents/style-guide.md`;
* every ENCLOSING closer's statement, since a new binder must be added to each `forall` prefix
  outward — the `tilt_base` case needed five;
* indentation, which is two spaces per depth and nothing else.

**`2b4m edit insert-block <file> <theorem> <before-label>`, the block's CONTENTS on stdin** —
a separate operation from `insert-step`, because placing a block is easy and CLOSING it is not.

A block does occupy a step slot — `query outline` lists `generalize-f  fix f` in the same list
as a plain step — so `insert-step` could place the text. But a block owes a matching DISCHARGE
step, and its shape is mechanical:

| block opened | the closer the tool writes |
|---|---|
| `fix x: T {` | `@discharge-x` — the statement with a `forall x` prefix, `[by generalize <block-label>]` |
| `assume P {` | `@conclusion-at-<x>` — the statement with `P ->` prefixed, `[by discharge <block-label>]` |
| `unpack w from E {` | `@<thing>-exported` — the witness-free statement, `[by unpacked <block-label>]` |

So `insert-block` synthesizes:

* the matching brace at the right depth;
* **the default discharge step** — correct rule, stock label per `agents/style-guide.md`, and
  the statement with the binder or antecedent correctly prefixed;
* **every ENCLOSING closer's statement**, since a new `fix` adds a binder to each `forall`
  prefix outward. That is the five-site `tilt_base` case, and it is the part no hand edit gets
  right first time.

The author writes the block's CONTENTS; the tool writes the bookkeeping.

**`--closer <label>`** overrides which step the discharge cites. The default — the block's last
step — is right in the common case, but a block whose conclusion is assembled from several steps
needs to name it. (This session's `@conclusion-at-d` versus `@conclusion-at-tilt-base` is the
shape: two discharges at adjacent depths, each citing a different step.)

Defaults to `--norevert`, with `insert-step` and `new-theorem`, for the same reason: it adds
unproved structure.

**`2b4m edit new-theorem <file> [before-theorem]`, the WHOLE theorem on STDIN** — the author
supplies the complete text, `theorem … proof … qed`, and the command places it and does the
bookkeeping around it:

* adds the **`intheory` manifest entry** in the right place — required for every `theorem`, and
  the single easiest thing to forget;
* places the theorem before the named one, or at the end of the file;
* runs `check --fast` and reports (keeping the edit — see the revert defaults above).

It does NOT generate a skeleton. An earlier draft of this plan proposed deriving the `fix`/
`assume` scaffold from the statement's binders; the author writes the whole body instead,
because a proof's scaffold is not determined by its statement — the binder ORDER is a design
choice (this session moved `tilt_base` to innermost precisely so a body needed no reindenting),
and a `hole`-first draft, a `model` one-liner and an induction all want different shapes.

**Why this is tractable:** `2b4m query outline <file> <theorem>` ALREADY prints the block
structure with its nesting, binders and block kinds. The engine therefore holds exactly the
model these commands need to write into — this is exposing a transformation over a structure the
tool already understands, not building a new parser.

### What it must guarantee

1. **Atomic by default.** Either the file is edited AND `check --fast` passes, or the file is
   untouched.

   **`--norevert` runs the check, REPORTS, and keeps the edit.** This is not a convenience
   escape hatch — it is the mode most of the work happens in. A proof under construction is
   SUPPOSED to be red: the audit measured **26.6% of clean-exit writes** followed by a semantic
   failure that was legitimate unfinished work (an unproved obligation, a step not yet
   justified), against 9.5% that were structural breakage. Auto-reverting the former would
   discard correct edits and make the command unusable mid-proof.

   **THE DEFAULT FOLLOWS THE OPERATION, not a global preference** — because whether a check
   failure means "I broke something" depends entirely on which operation ran:

   | operation | default | why |
   |---|---|---|
   | `rename`, `prune`, `replace` | **revert** | a mechanical edit over existing, proved content: a failure means the edit was wrong, and the file was green a moment ago |
   | `insert-step`, `new-theorem` | **`--norevert`** | these ADD an unproved step or theorem, so the check is EXPECTED to fail; reverting would delete the scaffold the author just asked for, every time |

   Both are overridable (`--revert` / `--norevert`), and both report, and both exit nonzero —
   what `--norevert` suppresses is the REVERT, not the rejection. The author still learns what
   the check said; the file just keeps the edit.

   Getting this default wrong in either direction makes the command unusable: a reverting
   `insert-step` can never succeed, and a non-reverting `rename` leaves exactly the broken
   intermediate state the whole design exists to prevent.
2. **Ambiguity is an error, never a silent choice.** The property `Edit` has and `assert old in
   s` does not.
3. **Reports what it did** — which sites changed, which declarations were pruned — so a
   `rename` across 18 citation sites is reviewable without re-reading the file.
4. **`--dry-run`**, so a sweep can be measured before it is run. The 125-line model sweep in
   this session wanted exactly this.

### Not in scope

Anything needing a program stays a program — the 30% with loops and scanning is legitimate.
This command is for the 68% that are not.

### Parked: auto-rehoming a cross-alias import on `move`

`move` localizes everything naming the DESTINATION — `[using import(D) f]` becomes
`[by cite f]`, and a theory selector `[using polynomial(D)]` loses its parenthetical, since a
file spells its own theory bare and cannot import itself.

What it does NOT do is rehome an `import(X)` for a theory the destination aliases
differently, or does not import at all. Both are left as written, and the gate catches the
result loudly: the move reverts both files with the checker's own diagnostic, and a second
mechanical pass fixes it.

Deliberate, for the same reason the orphaned-citation case is REFUSED rather than guessed:

- where the destination imports `X` under another name, the fix is a rename to that alias;
- where it does not import `X` at all, the fix is to ADD an import — a decision about the
  destination file's vocabulary, not a substitution.

The second is the one that makes this a design question rather than a missing rewrite: which
alias to introduce is the author's call, and `std/`'s naming rules make it a real choice (the
file's own subject takes the bare name, a visitor takes a full-word prefix). A tool that
picked one would be guessing at exactly the point the command is supposed to stop.

Worth exploring, but the current behaviour is safe — a loud revert, never silent damage — so
there is no bug pressure here. If it is built, the shape to aim for is probably REPORTING the
rehoming a caller would have to do (which aliases differ, which imports are missing) rather
than performing it.

## The discipline half, which needs no code

Even unbuilt, two rules follow from the numbers:

- **Reach for `Edit` for a single textual change.** It refuses ambiguity; the Python equivalent
  does not. 2,006 sites in one session.
- **Every Python write asserts its match, and asserts the COUNT, not just presence**
  (`assert s.count(old) == 1`). 62% of writes carried no assert at all.
