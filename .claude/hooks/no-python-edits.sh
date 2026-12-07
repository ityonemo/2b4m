#!/usr/bin/env bash
# PreToolUse hook: block `python3` in Bash, pointing at `2b4m edit` instead.
#
# WHY: a measured 9.5% of ad-hoc scripted edits to .b4m files broke the file
# structurally — 89% of those reference-graph damage (a dangling reference, an
# orphaned declaration) rather than brace depth. `2b4m edit` does these edits
# structurally and refuses the ambiguous ones. The block exists because having the
# tool was not enough: it sat available and unused while python got reached for.
#
# OVERRIDE: prefix the command with `PYTHON_OK=1`. For genuine computation — a
# measurement, a probe, a one-off calculation — that is the intended escape hatch.
# It is NOT for editing a proof file; if `2b4m edit` cannot express that change,
# say so and ask.
#
# Exit 2 BLOCKS and shows stderr to Claude; exit 0 allows.
set -uo pipefail

command=$(cat | jq -r '.tool_input.command // ""' 2>/dev/null) || exit 0
[ -z "$command" ] && exit 0

# the override, anywhere in the command
printf '%s' "$command" | grep -qE '(^|[;&|[:space:]])PYTHON_OK=1' && exit 0

# ONLY .b4m FILES ARE GUARDED. `2b4m edit` understands 2b4m and nothing else — it
# parses its input, so pointing it at a .zig or .md file is an error, not an
# alternative. Scripted edits to those are ordinary work; the measured 9.5% breakage
# this block exists for was in proof files, where a structural editor exists to be
# used instead.
printf '%s' "$command" | grep -q '\.b4m' || exit 0

# Does it INVOKE python — as opposed to merely naming it? A command position is the
# start, or just after a pipe / `&&` / `;` / `(`. Deliberately NOT a bare space
# before the word, which fires on any prose that mentions python: a commit message
# or a heredoc body talking about this very hook is not an invocation. The cost of
# that precision is that `env python3 x.py` and the like slip through; the override
# exists anyway, so a block that cries wolf is the worse failure.
printf '%s' "$command" | grep -qE '(^|[|;&(]|&&|\|\|)[[:space:]]*(python3?)([[:space:]]|$)' || exit 0

cat >&2 <<'MSG'
BLOCKED: python. Did you try `2b4m edit`?

  rename an identifier   2b4m edit rename <file> <old> <new>
  replace exact text     printf '<old>\n@@@\n<new>\n' | 2b4m edit replace <file>
  drop uncited aliases   2b4m edit prune <file>
  add a step             ... | 2b4m edit insert-step <file> <theorem> <before-label>
  add a nested block     ... | 2b4m edit insert-block <file> <theorem> <before-label>
  add a declaration      ... | 2b4m edit new-fact <file> [before-name] [--after <ident>]

Each addresses by STRUCTURE, REFUSES an ambiguous request, and CHECKS the result.
A script does none of those. See GUIDE.md "## Edit".

`PYTHON_OK=1` IS NOT FOR CONVENIENCE. The tempting trade is "five `edit replace`
calls, or one python block that does all five" -- and taking it is wrong every
time. ACCURACY BEATS TOOL-CALL PARSIMONY. The five calls each refuse an ambiguous
match and check the file after; the one block silently applies whatever its
patterns happen to hit. Measured cost of taking that trade: a `re.sub` wildcard
deleted a proof step and a closing brace that were never meant to match, and the
breakage surfaced two steps later.

So: MANY SMALL `2b4m edit` CALLS IS THE CORRECT SHAPE, not a failure to optimize.
Use the override only for genuine computation -- a measurement, a probe, a
calculation over data. Never for editing a proof. If `2b4m edit` cannot express an
edit you need, say so and ask: that is a tooling gap worth fixing, not a reason to
reach past the tool.
MSG
exit 2
