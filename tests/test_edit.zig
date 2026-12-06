//! Integration gates — `2b4m edit`, the checked structural-edit command.
//!
//! Every operation EDITS A FILE, so each gate works on a COPY: the command takes
//! `--into <path>` (write the result there, leave the subject alone), which is
//! what makes these gates order-independent and the fixtures reusable. The
//! `--dry-run` form prints the result and writes nothing at all.
//!
//! The contract under test, per operation:
//!   rename       — content-aware; parsed refs AND backticked comment mentions; bare prose reported, untouched
//!   prune        — declarations nothing cites
//!   replace      — refuses an AMBIGUOUS match (the property `assert old in s` lacks)
//!   insert-step  — stdin verbatim, re-indented, placed BEFORE the named step
//!   insert-block — stdin carries an UNCLOSED opening; the tool writes brace + discharge
//!   new-theorem  — stdin carries the whole theorem; the tool adds the `intheory` entry
//!
//! Revert policy is per-operation: rename/prune/replace revert on a failing
//! check, the three generative ones keep the edit (`--norevert` is their default).

const std = @import("std");
const Ctx = @import("Ctx.zig");

const subject = "tests/cases/edit/subject.b4m";
const prunable = "tests/cases/edit/prunable.b4m";

pub fn addTests(
    b: *std.Build,
    exe: *std.Build.Step.Compile,
    test_step: *std.Build.Step,
) void {
    const ctx = Ctx.init(b, exe, test_step);

    // -- usage ------------------------------------------------------------------
    ctx.failContains(&.{"edit"}, "usage: 2b4m edit");
    ctx.failContains(&.{ "edit", "frobnicate", subject }, "unknown edit operation");

    // -- rename -----------------------------------------------------------------
    // `zeroIsLeftNeutral` appears in four places: the `intheory` entry, the
    // `theorem` declaration, the `by cite` in the other theorem, and a BACKTICKED
    // mention in the comment above it. All four are references; all four move.
    // (The ...Twice name must NOT be caught — a prefix match would hit it.)
    ctx.okContains(
        &.{ "edit", "rename", subject, "zeroIsLeftNeutral", "addZeroOnTheLeft", "--dry-run" },
        "4 reference(s)",
    );

    // renaming to a name the file already declares must refuse
    ctx.failContains(
        &.{ "edit", "rename", subject, "zeroIsLeftNeutral", "zeroIsLeftNeutralTwice" },
        "already declared",
    );

    // an identifier the file does not declare is an error, not a silent no-op
    ctx.failContains(
        &.{ "edit", "rename", subject, "notAThing", "whatever" },
        "not declared",
    );

    // -- prune ------------------------------------------------------------------
    // `prunable.b4m` has two alias declarations nothing cites; both go, and the
    // result checks. (The subject has none, so pruning it is a no-op.)
    ctx.okContains(&.{ "edit", "prune", prunable, "--dry-run" }, "ZERO");
    ctx.okContains(&.{ "edit", "prune", prunable, "--dry-run" }, "ONE");
    ctx.okContains(&.{ "edit", "prune", subject, "--dry-run" }, "nothing to prune");

    // -- replace ----------------------------------------------------------------
    // AMBIGUITY IS AN ERROR — the whole point over `s.replace(old, new)`.
    // `inner` occurs four times in the subject, so this must refuse.
    ctx.failContainsStdin(
        &.{ "edit", "replace", subject },
        "inner\n@@@\nouter\n",
        "ambiguous",
    );

    // a unique match goes through
    ctx.okContainsStdin(
        &.{ "edit", "replace", subject, "--dry-run" },
        "[by rewrite inner inner]\n@@@\n[using simplify inner]\n",
        "using simplify inner",
    );

    // no match at all is an error (a no-op replace is a silent failure otherwise)
    ctx.failContainsStdin(
        &.{ "edit", "replace", subject },
        "no_such_text_anywhere\n@@@\nx\n",
        "no match",
    );

    // -- insert-step ------------------------------------------------------------
    // placed BEFORE the named step, re-indented from stdin's own margin to the
    // anchor's depth (the anchor `conclusion-at-n` sits two blocks deep).
    ctx.okContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion-at-n", "--dry-run" },
        "@restated |\n  add(ZERO, n) = n\n  [using specialize the-neutral-law(n)]\n",
        "      @restated |",
    );

    // an unknown anchor is an error
    ctx.failContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "no-such-step" },
        "@trivial |\n  add(ZERO, n) = n\n  [by reflexivity]\n",
        "no step labeled",
    );

    // an unknown theorem is an error
    ctx.failContainsStdin(
        &.{ "edit", "insert-step", subject, "noSuchTheorem", "conclusion" },
        "@trivial | ZERO = ZERO [by reflexivity]\n",
        "no theorem",
    );

    // -- insert-block -----------------------------------------------------------
    // stdin carries an UNCLOSED opening; the command writes the closing brace AND
    // the discharge step. A `fix` block's default discharge is `generalize`, and
    // its statement is the block's last step under a `forall` prefix.
    ctx.okContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion", "--dry-run" },
        "@generalize-m |\n  fix m: Nat {\n    @conclusion-at-m |\n      add(ZERO, m) = m\n      [using specialize the-neutral-law(m)]\n",
        "[by generalize generalize-m]",
    );

    // the generated discharge's statement carries the block's binder as a `forall`
    ctx.okContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion", "--dry-run" },
        "@generalize-m |\n  fix m: Nat {\n    @conclusion-at-m |\n      add(ZERO, m) = m\n      [using specialize the-neutral-law(m)]\n",
        "forall m: Nat; add(ZERO, m) = m",
    );

    // an `assume` block's default discharge is `discharge`, and its statement is
    // the antecedent implying the block's last step.
    ctx.okContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion", "--dry-run" },
        "@given-zero-is-neutral |\n  assume add(ZERO, ZERO) = ZERO {\n    @conclusion-restated |\n      add(ZERO, ZERO) = ZERO\n      [by hypothesis given-zero-is-neutral]\n",
        "[by discharge given-zero-is-neutral]",
    );

    // a CLOSED block on stdin is an error: `insert-block` exists to close one, and
    // an already-closed body means the author wanted `insert-step`.
    ctx.failContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@generalize-m |\n  fix m: Nat {\n    @trivial | add(ZERO, m) = m [by reflexivity]\n  }\n",
        "already closed",
    );

    // -- new-theorem ------------------------------------------------------------
    // the whole theorem on stdin; the command adds the `intheory` manifest entry.
    ctx.okContainsStdin(
        &.{ "edit", "new-theorem", subject, "--dry-run" },
        "theorem zeroTwiceIsZero: add(ZERO, add(ZERO, ZERO)) = ZERO\nproof\n  @conclusion |\n    add(ZERO, add(ZERO, ZERO)) = ZERO\n    [using specialize zeroIsLeftNeutralTwice(ZERO)]\nqed\n",
        "intheory zeroTwiceIsZero",
    );

    // placed BEFORE a named theorem when one is given
    ctx.okContainsStdin(
        &.{ "edit", "new-theorem", subject, "zeroIsLeftNeutralTwice", "--dry-run" },
        "theorem zeroTwiceIsZero: add(ZERO, add(ZERO, ZERO)) = ZERO\nproof\n  @conclusion |\n    add(ZERO, add(ZERO, ZERO)) = ZERO\n    [using specialize zeroIsLeftNeutralTwice(ZERO)]\nqed\n",
        "before `zeroIsLeftNeutralTwice`",
    );

    // a name the file already declares must refuse
    ctx.failContainsStdin(
        &.{ "edit", "new-theorem", subject },
        "theorem zeroIsLeftNeutral: add(ZERO, ZERO) = ZERO\nproof\n  @conclusion | add(ZERO, ZERO) = ZERO [by reflexivity]\nqed\n",
        "already declared",
    );

    // stdin that is not a theorem at all is an error
    ctx.failContainsStdin(
        &.{ "edit", "new-theorem", subject },
        "const TWO = peano.TWO\n",
        "expected a `theorem`",
    );

    // -- the check gate ---------------------------------------------------------
    // THE POINT OF THE COMMAND: an edit whose result does not check is reported
    // and, for a transforming operation, REVERTED. `--into` sends the result to a
    // scratch copy, so the fixture itself is never written.
    //
    // (`--into` names a path that need not exist; the gate below replaces a
    // justification with one the kernel refuses, so the check must fail.)
    const broken_justification = "[by rewrite inner inner]\n@@@\n[by reflexivity]\n";
    ctx.failContainsStdin(
        &.{ "edit", "replace", subject, "--into", "zig-out/edit-revert.b4m" },
        broken_justification,
        "reverted",
    );
    // the kernel's own diagnostic is reported, not swallowed
    ctx.failContainsStdin(
        &.{ "edit", "replace", subject, "--into", "zig-out/edit-revert2.b4m" },
        broken_justification,
        "reflexivity requires a claim of the form",
    );
    // `--norevert` keeps the broken edit and says so — still exit 1
    ctx.failContainsStdin(
        &.{ "edit", "replace", subject, "--into", "zig-out/edit-keep.b4m", "--norevert" },
        broken_justification,
        "kept",
    );
    // a SUCCEEDING edit reports the check it passed
    ctx.okContains(
        &.{ "edit", "rename", subject, "zeroIsLeftNeutral", "addZeroOnTheLeft", "--into", "zig-out/edit-ok.b4m" },
        "check --fast: OK",
    );
}
