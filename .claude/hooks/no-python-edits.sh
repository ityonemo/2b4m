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

For genuine computation (a measurement, a probe), re-run with `PYTHON_OK=1` in
front. If `2b4m edit` cannot express an edit you need, say so and ask -- that is a
tooling gap worth fixing, not a reason to reach past it.
MSG
exit 2
