# Agent entry point

2b4m is a proof checker: `.b4m` proofs in `std/` (the library), `aata/` (literate
transliterations of Judson's *Abstract Algebra*) and `examples/`, and a Zig 0.16 engine in
`src/`. This file says where the instructions live; it does not repeat them.

## Build and check

- `zig build` produces `./zig-out/bin/2b4m`, ReleaseFast by default. A check that takes minutes
  is a Debug binary; `2b4m --help` prints the build.
- Check the file you changed: `2b4m check <file>` (strict) or `--fast` while iterating.
- The gates: `2b4m check std --library`, `2b4m check aata`, `zig build test`.
- The pre-commit hook runs the strict std sweep, strict `check` on changed `aata/` files, a
  conventions review of the std proof text a commit adds, and a transliteration review of the
  `aata/` text it adds or removes, against the Judson source each file names, under
  `.claude/rules/aata-guide.md`. Do not bypass it.

## Where the instructions are

| file | what it holds | loaded by Claude Code |
|---|---|---|
| `agents/2b4m-cheatsheet.md` | the language, the rules and tactics, the traps | `.claude/rules/`, on proof files |
| `agents/style-guide.md` | labels, names, variables, model mappings | `.claude/rules/`, on proof files |
| `.claude/rules/editing-proofs.md` | editing a proof file without breaking it; `2b4m edit` | on proof files |
| `.claude/rules/std-guide.md` | writing `std/` | on `std/**/*.b4m` |
| `.claude/rules/aata-guide.md` | writing `aata/` transliterations | on `aata/**/*.md` |
| `agents/2b4m-query-skill/` | navigating the corpus with `2b4m query` | `.claude/skills/` |
| `agents/debug-guide.md` | `--trace-facts`, `--axioms`, `2b4m debug …` | no; read it directly |
| `agents/no-python-edits.sh` | blocks Python edits of `.b4m` files | `.claude/hooks/` |
| `agents/suffix-check.pl` | the bare-names rule, decided from a file's declarations | the pre-commit hook; `perl agents/suffix-check.pl` sweeps std |
| `design/conventions.md` | sub-theories, import roots, file layout | no |

An agent that does not load `.claude/` should read the cheatsheet and the style guide before
editing any proof, and the std or aata guide for those directories.

## Reference

- `GUIDE.md` — the language reference.
- `design/` — how the engine works, as built.
- `DEBUG.md` — engine-developer flags.

## The work

- `QUEUE.md` — what to do next, in order.
- `PINNED.md` — unscheduled items, each independently startable.
- `PAINPOINTS.md` — known rough edges and bugs; numbers are stable and citable.
- `examples/grh-lean/2b4m/GAPS.md` — what std needs for the GRH: Part 1 the design gaps, Part 2 the Mathlib phase-2 worklist.
- `examples/grh-lean/2b4m/WAVES.md` — the GRH breakup: file structure, conventions, and the wave cycle (read before touching `examples/grh-lean/2b4m/`).

## Rules that are easy to break

- Never edit a `.b4m` file with Python; the hook rejects it. Use `2b4m edit`, or sed/awk/perl.
- File text states what IS: no history, dates or "measured"/"used to" narration.
- `design/` holds only docs describing what is built; plans live at the root or in `QUEUE.md`.
- `drafts/` is a git-ignored scratch space; committed text never points into it.
- Do not modify the submodules `examples/grh-lean`, `examples/music-of-primes`,
  `examples/openai-wiles` or `vendor/aata`. The one exception is `examples/grh-lean/2b4m/`, where
  the GRH work lives (`QUEUE.md`): commit there in the submodule, then commit the pointer bump.
