---
paths:
  - "**/*.b4m"
  - "aata/**/*.md"
  - "examples/**/*.md"
---

# Editing a proof file without destroying it

A `.b4m` proof is a 3-space-indented block structure, often several hundred lines, and a file
commonly holds two or more NEAR-IDENTICAL proofs (a forward lemma and its mirror; a theorem and
its variant at another sort). That combination defeats text-level editing in a specific, repeatable
way. These rules exist because working proofs have been destroyed by it — twice in one session,
each time a proof that had already printed `facts proved`.

## COMMIT A GREEN PROOF BEFORE TOUCHING IT AGAIN

**The moment `check` reports a theorem proven, commit it.** Not after tidying the unused-fact
warnings, not after formatting, not after "one more cleanup". Those are separate commits.

This is the single highest-value rule here. A green-but-uncommitted proof has no recovery point:
a mis-aimed edit costs the whole proof, where the same edit after committing costs a
`git checkout` of the tidy-up. Both losses that motivated this file were of green, uncommitted
work.

Branch commits are cheap — the pre-commit hook skips the strict sweep off `main`, so committing
mid-proof costs seconds.

## REACH FOR `2b4m edit` FIRST — it refuses what a script does silently

Every rule below describes a way text-level editing destroys a proof. `2b4m edit` is the
mechanized form of avoiding them: it addresses by STRUCTURE (a theorem, a step label, a
declaration), REFUSES an ambiguous or unresolvable request, and CHECKS the result, reverting a
transformation that broke the file.

| instead of | use |
|---|---|
| a sed/python identifier substitution | `2b4m edit rename <file> <old> <new>` |
| a sed/python rename of a bound variable | `2b4m edit rename-binder <file> <declaration> <old> <new>` |
| `s.replace(old, new)` | `printf '<old>\n@@@\n<new>\n' \| 2b4m edit replace <file>` |
| splicing a flat step at a computed line | `… \| 2b4m edit insert-step <file> <theorem> <before-label>` |
| hand-balancing a new nested block | `… \| 2b4m edit insert-block <file> <theorem> <before-label>` |
| appending a theorem + its `intheory`, or an axiom/hole/model into the header | `… \| 2b4m edit new-fact <file> [before-name] [--after <ident>]` |
| deleting an orphaned alias by hand | `2b4m edit prune <file>` |
| deleting a dead step by line number | `2b4m edit delete-step <file> <theorem> <label>` |
| deleting a dead lemma and its comment | `2b4m edit delete-lemma <file> <name>` (lemmas only) |
| flipping `lemma`/`theorem` and its `intheory` line | `2b4m edit export` / `2b4m edit local <file> <name>` |
| extracting a proof from a probe file and splicing it into `std/` | `2b4m edit move <from> <name> <to>` |

`GUIDE.md` "## Edit" has the detail. The rules below still govern everything the command does
not cover — a mirror proof, a bulk restructuring, a deletion range.

**JUST BLAT PIPED BODIES OUT — do not hand-indent stdin.** 2b4m is whitespace-insensitive, and
the generative operations run `fmt` over the one declaration they touched, so write every line
flush left and let the tool place and normalize it. Hand-aligning a heredoc to a 40-column
destination depth is wasted effort and its own source of error.

**The two inserts partition on the brace:** `insert-step` is FLAT steps only and refuses a
body containing a block, `insert-block` wants exactly one brace left open. Each refusal names
the other command.

**`python` ON A `.b4m` FILE IS BLOCKED, WITH NO OVERRIDE**
(`agents/no-python-edits.sh`, symlinked into `.claude/hooks/`). Having the tool turned out not
to be enough: it sat
available and unused while python got reached for anyway.

**The block is scoped to `.b4m` only.** `2b4m edit` parses its input, so it cannot act on a
`.zig` or `.md` file — python there is ordinary work needing no ceremony, and `sed`/`awk`/`perl`
run untouched everywhere. Those were measured and cost nothing; the failure mode is specific to
composing several edits into one opaque pass, which is what python got used for.

**`PYTHON_OK=1` is a dead token and the hook rejects it.** An override used to exist for `.b4m`
and was spent on convenience until a `re.sub` wildcard deleted a proof step and a closing brace
that were never meant to match, surfacing two steps later as an unrelated-looking error. The
hatch was not too weak — it was too easy to reach. It is gone, and writing the token anywhere
(it also got stapled onto `sed`, `awk`, even `head`, where it did nothing) is an error rather
than being ignored.

**ACCURACY BEATS TOOL-CALL PARSIMONY.** The tempting trade is "three `edit replace` calls, or
one python block that does all three." Taking it is wrong every time, and not for discipline's
sake: each `edit replace` REFUSES an ambiguous match and checks the file afterwards, where the
block silently applies whatever its patterns happen to hit. **Many small `2b4m edit` calls is
the correct shape of the work, not a failure to optimize.**

**IF `2b4m edit` CANNOT EXPRESS THE EDIT, STOP AND SAY SO IN ONE SENTENCE.** Do not look for
another way through. A stall is the correct outcome, and the gap is worth a minute of the
user's time — `delete-step`, `delete-lemma`, `export`, `local`, `new-fact` and `move` were all found exactly
that way, each after a scripted edit that should have been a report instead.

**THE DISCIPLINE APPLIES TO AUTHORING, NOT JUST REPAIR.** The measured relapse was not
careless repair — it was building a new file in pieces: heredoc the skeleton, then patch, then
patch again. `edit`'s operations assume an existing green file, so that workflow feels outside
their scope and is not. Write the file once with `Write`, then use `edit replace` /
`edit insert-step` for every subsequent change, so each one is anchored and checked.

## NEVER SLICE BY `str.index` IN A FILE WITH SIMILAR PROOFS

`s.index("[by generalize generalize-q]")` finds the FIRST occurrence. In a file with a forward
lemma and its mirror, that is almost never the one you mean, and it fails SILENTLY — the splice
lands mid-statement and the error surfaces hundreds of lines away.

Instead:

- **Address by LINE INDEX**, computed from a structural scan (find the `theorem <name>:` line,
  then scan forward for its matching `qed`).
- Or use **`Edit` with a `unique` old_string**: it ERRORS on an ambiguous match, which is the
  property text-slicing lacks. The general preference for shell/scripted edits does not apply
  here — ambiguity-detection is worth more than brevity.

## AFTER ANY BULK SUBSTITUTION, RUN THE DEPTH CHECKER BEFORE `check`

(`2b4m edit insert-block` writes its own closing brace, so this is for the edits it does not
cover — a bulk substitution, a hand restructuring.)

The parser reports where it *choked*, not which block is unclosed — so repairing braces from its
message is trial and error (fourteen attempts, once). Compute it instead:

```python
lines = open(path).read().split("\n")
start = next(i for i,l in enumerate(lines) if l.startswith("theorem <name>"))
qed   = next(i for i in range(start, len(lines)) if lines[i].strip() == "qed")
stack = []
for i in range(start, qed):
    for ch in lines[i]:
        if ch == "{": stack.append(i+1)
        elif ch == "}":
            if stack: stack.pop()
            else: print("UNMATCHED CLOSE at", i+1)
print("still open, opened at:", [(n, lines[n-1].strip()[:40]) for n in stack])
```

It names the exact line of the offending brace. Run it after every structural edit.

## DERIVING A MIRROR PROOF: WRITE IT, DON'T TRANSFORM IT

A mirror lemma (same argument, flipped side or sign) looks like a rename-and-substitute job and
is not. Measured on the one-sided limit lemma:

- ~15 substitutions were needed, and three of them matched the wrong number of sites;
- the ENDING differed in substance, not spelling — the forward proof closed with
  `beatenByEveryPositiveMeansNonpositive` on `d`, the mirror needs it on `neg(d)` plus a
  sign-flip bridge. No substitution produces that.

So: work out the ending FIRST, commit any new supporting fact it needs as its own step, then
write the mirror by hand at the right indentation. The transform route cost more than writing it
twice would have.

## NEVER DELETE A RANGE WHOSE END YOU DID NOT COMPUTE

A loop that deletes "while the lines match" runs until the two proofs DIVERGE, which in a
mirror-pair file is hundreds of lines. If a deletion's extent is not a number you printed and
checked first, do not run it.

## 2b4m IS NOT LEAN: THE SLOG IS THE JOB, NOT A DEFECT SIGNAL

There is no `simp`, no typeclass inference, no `omega`. Guards (`requires`), totality,
sort-side conditions and index arithmetic are all EXPLICIT work here that a tactic elsewhere
discharges invisibly. A lemma that "should" be two lines is routinely two hundred, and several
hundred lines of obligation-shuffling that feel unnecessary is the normal cost of a kernel
proof — not evidence that the engine cannot do it.

**AND THERE IS NO `sorry`. `[by hole]` DOES NOT EXIST.** `hole` is a TOP-LEVEL declaration —
`hole name: <formula>`, an aspirational fact, disclosed by `--axioms` and gated by `--draft`.
It is not a step rule, and 2b4m has no step-level placeholder at all: a step either names a
rule that discharges it, or the proof is not written yet.

**The reason this matters is not syntax.** Reaching for `[by hole]` means a step whose
mathematics you have not worked out, and writing it hides that from you. Measured, three times
in one session: each `[by hole]` sat on a step that genuinely did not follow — once on
`at(v,i) = at(w,i)` from two `spec` facts, which needs a single-valuedness hypothesis the
statement did not have. The parse error was the only thing that surfaced the real gap, and it
surfaced it late.

So when a step will not close: that is INFORMATION ABOUT THE PROOF, usually that the
STATEMENT is wrong or missing a hypothesis. Say so, fix the statement, or stop and ask — do
not reach for a placeholder. (To stub genuinely unfinished WORK, declare a top-level `hole`
for the fact you have not proved and cite it; that is disclosed, which a step placeholder
would not be.)

**So do not promote "I could not find the move" to "there is no move".** This has already cost
a theorem: three attempts at one shape failed with the same error, and the conclusion written
into `PAINPOINTS.md` was a flat impossibility claim plus proposed engine changes. Four probes
later the workaround was a one-level hoist of a hypothesis. The entry was false, Rolle's
theorem was abandoned for nothing, and the project record carried a fabricated limitation
until the user challenged it.

Before recording ANY limitation:

1. **Vary the shape and re-probe.** Move a hypothesis to a different nesting level. State it
   verbatim instead of deriving it. Shrink the goal to a tautology `P -> P` — if THAT fails,
   the problem is the shape, not the mathematics.
2. **Read a repeated identical error as evidence about one check**, not about the domain. Three
   routes failing with the same message is one obstacle, probably syntactic.
3. **Record only with a minimal fixture AND a note of what was varied.** "I tried three things"
   is not a measurement; a red fixture next to a green one differing in a single line is.

Honest reporting cuts both ways: say plainly when something is unproven, and do not dress a
dead end up as a theorem about the tool.
