#!/usr/bin/env bash
# PreToolUse hook: block the python interpreter from touching a .b4m file.
#
# LIVES IN `agents/` beside the guidance it enforces, and is SYMLINKED into
# `.claude/hooks/` where the runtime looks for it (`.claude/settings.json` names
# that path). The rules here and the ones in `agents/2b4m-cheatsheet.md` /
# `.claude/rules/editing-proofs.md` have to agree, and they drift when they sit
# in different trees.
#
# WHY: a measured 9.5% of ad-hoc scripted edits to .b4m files broke the file
# structurally — 89% of those reference-graph damage (a dangling reference, an
# orphaned declaration) rather than brace depth. `2b4m edit` does these edits
# structurally and refuses the ambiguous ones. The block exists because having the
# tool was not enough: it sat available and unused while python got reached for.
#
# TWO RULES, AND NO OVERRIDE AT ALL:
#
#  1. PYTHON TOUCHING A .b4m FILE IS BLOCKED. There is no escape hatch. One used to
#     exist and was spent on convenience — on edits `2b4m edit` could express in two
#     or three calls — until a `re.sub` wildcard deleted a proof step and a closing
#     brace that were never meant to match. The hatch was not too weak; it was too
#     easy to reach. If `2b4m edit` cannot express an edit, SAY SO AND ASK: a stall
#     is the correct outcome, and the tool gap is worth a minute of the user's time.
#
#  2. `PYTHON_OK=1` IS ITSELF AN ERROR, anywhere. It is a dead token: the guard is
#     scoped to .b4m files, so python on a .zig, .md or data file is ordinary work
#     needing no ceremony, and on a .b4m file nothing lifts the block. Writing it
#     was a habit — stapled onto `sed`, `awk`, even `head` — that read as deliberate
#     while doing nothing, so it is reported rather than ignored.
#
# Everything else runs untouched: python on non-proof files, and sed/awk/perl
# anywhere. Those were measured and cost nothing — the failure mode is specific to
# composing several edits into one opaque pass, which is what python got used for.
#
# Exit 2 BLOCKS and shows stderr to Claude; exit 0 allows.
set -uo pipefail

command=$(cat | jq -r '.tool_input.command // ""' 2>/dev/null) || exit 0
[ -z "$command" ] && exit 0

# BOTH RULES READ THE COMMAND WITH HEREDOC BODIES STRIPPED. A heredoc body is data,
# not shell, and the rules below match shell. Without the strip, a commit message
# that merely DESCRIBES these rules trips them: a line reading `python on a .b4m
# file is blocked` sits in the same textual position as a command, and a subject
# line naming `PYTHON_OK=1` matches the token search. Both false positives blocked
# the commit that introduced this file.
#
# The strip is deliberately crude — one body at a time, closing on its delimiter at
# the start of a line. A nested heredoc (`git commit -m "$(cat <<'EOF' … )"`) closes
# at the inner delimiter and resumes scanning, which is correct for this purpose:
# what follows is the real command text again.
visible=$(printf '%s\n' "$command" | awk '
    !inbody && match($0, /<<-?[ \t]*'\''?[A-Za-z_][A-Za-z0-9_]*'\''?/) {
        tag = substr($0, RSTART, RLENGTH)
        gsub(/^<<-?[ \t]*|'\''/, "", tag)
        delim = tag; inbody = 1
        print substr($0, 1, RSTART - 1)
        next
    }
    inbody {
        if ($0 ~ "^[ \t]*" delim "[ \t]*$") inbody = 0
        next
    }
    { print }
')

# RULE 2 first, so a stray override is reported as itself rather than as rule 1.
if printf '%s' "$visible" | grep -qE '(^|[;&|[:space:]])PYTHON_OK=1'; then
    cat >&2 <<'MSG'
BLOCKED: `PYTHON_OK=1` is a dead token — drop it and run the command as itself.

There is no override. The guard covers python on .b4m files ONLY, and nothing
lifts it; python on a .zig, .md or data file is ordinary work and never needed a
prefix. Writing it where it has no effect reads as a deliberate exemption while
doing nothing.
MSG
    exit 2
fi

# Does it INVOKE python — as opposed to merely naming it? A command position is the
# string's start, or just after a pipe / `&&` / `||` / `;` / `(`. Deliberately NOT a
# bare space before the word, which fires on any prose that mentions python.
printf '%s' "$visible" |
    grep -qE '(^|[|;&(]|&&|\|\|)[[:space:]]*(python3?)([[:space:]]|$)' || exit 0

# ONLY .b4m FILES ARE GUARDED. `2b4m edit` parses its input, so it cannot act on a
# .zig or .md file — scripted edits to those are ordinary work, and the measured
# breakage this block exists for was in proof files.
printf '%s' "$visible" | grep -q '\.b4m' || exit 0

cat >&2 <<'MSG'
BLOCKED: python on a .b4m file. There is NO override.

  rename an identifier   2b4m edit rename <file> <old> <new>
  replace exact text     printf '<old>\n@@@\n<new>\n' | 2b4m edit replace <file>
  drop uncited aliases   2b4m edit prune <file>
  add a step             ... | 2b4m edit insert-step <file> <theorem> <before-label>
  add a nested block     ... | 2b4m edit insert-block <file> <theorem> <before-label>
  add a declaration      ... | 2b4m edit new-fact <file> [before-name] [--after <ident>]
  remove a dead step     2b4m edit delete-step <file> <theorem> <label>
  lemma <-> theorem      2b4m edit export / local <file> <name>
  relocate between files 2b4m edit move <from> <name> <to>

Each addresses by STRUCTURE, REFUSES an ambiguous request, and CHECKS the result.
A script does none of those. See GUIDE.md "## Edit".

ACCURACY BEATS TOOL-CALL PARSIMONY. The tempting trade is "three `edit replace`
calls, or one python block that does all three" — and taking it is wrong every
time. Each call refuses an ambiguous match and checks the file afterwards; the
block silently applies whatever its patterns happen to hit.

IF `2b4m edit` CANNOT EXPRESS THE EDIT, STOP AND SAY SO IN ONE SENTENCE. Do not
look for another way through. A stall is the correct outcome, and the tool gap is
worth a minute of the user's time — several have been found and built that way.
MSG
exit 2
