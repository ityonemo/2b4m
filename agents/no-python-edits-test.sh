#!/usr/bin/env bash
# Exercise the no-python hook. Feeds each case via a FILE, not a pipe: a pipe puts
# the hook itself in a command position, which the hook would then match.
H="$(dirname "$0")/no-python-edits.sh"
d=$(mktemp -d)
fail=0
t() { # t <expected-exit> <command>
  want=$1; shift
  jq -Rn --arg c "$1" '{tool_input:{command:$c}}' > "$d/in.json"
  $H < "$d/in.json" >/dev/null 2>&1
  got=$?
  if [ "$got" = "$want" ]; then mark="ok  "; else mark="FAIL"; fail=1; fi
  echo "$mark want=$want got=$got :: $(printf '%s' "$1" | head -1 | cut -c1-62)"
}
echo "=== RULE 1: python on .b4m — BLOCKED (2), no override exists ==="
t 2 'python3 patch.py std/real.b4m'
t 2 'cat f | python3 -c x std/peano.b4m'
t 2 'cd /tmp && python3 run.py std/real/power.b4m'
t 2 'python -c legacy std/peano.b4m'
t 2 'python3 - std/real.b4m <<EOF
print("edit")
EOF'

echo "=== RULE 2: PYTHON_OK=1 anywhere — BLOCKED (2), it is a dead token ==="
t 2 'PYTHON_OK=1 python3 -c "print(2+2)"'
t 2 'PYTHON_OK=1 python3 patch.py std/real.b4m'
t 2 'PYTHON_OK=1 sed -i s/a/b/ src/edit.zig'
t 2 'PYTHON_OK=1 head -3 notes.md'

echo "=== ALLOWED (0): python on NON-proof files, no ceremony ==="
t 0 'python3 -c "print(2+2)"'
t 0 'python3 fix.py src/edit.zig'
t 0 'python3 analyze.py data.json'

echo "=== ALLOWED (0): other tools anywhere, and prose naming python ==="
t 0 'sed -i s/a/b/ std/real.b4m'
t 0 'awk "NR<5" std/real.b4m'
t 0 './2b4m edit prune std/real.b4m'
t 0 "git commit -m 'stop reaching for python3 on std/real.b4m'"
t 0 'grep -rn python3 .claude/'
t 0 'echo plain'

echo "=== ALLOWED (0): a HEREDOC BODY is prose, not shell ==="
# the exact commit message that blocked this hook's own commit, twice
t 0 'git commit -m "$(cat <<'"'"'EOF'"'"'
hooks: remove the .b4m override; PYTHON_OK=1 is now a dead token

python on a .b4m file is blocked with no escape hatch. The hatch was spent
on convenience until a re.sub wildcard deleted a proof step.

python3 on a .zig or .md file is ordinary work and needs no ceremony.
EOF
)"'
t 0 'cat >> PAINPOINTS.md <<'"'"'MSG'"'"'
python3 edits to std/real.b4m broke the reference graph.
PYTHON_OK=1 was stapled onto sed and did nothing.
MSG'
# the strip must not blind the hook: a real invocation AFTER a heredoc still blocks
t 2 'cat > notes.md <<'"'"'EOF'"'"'
python is discussed here
EOF
python3 patch.py std/real.b4m'
rm -rf "$d"
[ $fail = 0 ] && echo "=== ALL PASS ===" || echo "=== FAILURES ==="
exit $fail
