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
each time a proof that had already printed `theorems proven`.

## COMMIT A GREEN PROOF BEFORE TOUCHING IT AGAIN

**The moment `check` reports a theorem proven, commit it.** Not after tidying the unused-fact
warnings, not after formatting, not after "one more cleanup". Those are separate commits.

This is the single highest-value rule here. A green-but-uncommitted proof has no recovery point:
a mis-aimed edit costs the whole proof, where the same edit after committing costs a
`git checkout` of the tidy-up. Both losses that motivated this file were of green, uncommitted
work.

Branch commits are cheap — the pre-commit hook skips the strict sweep off `main`, so committing
mid-proof costs seconds.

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
