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
//!   new-fact     — stdin carries any top-level fact; kind-aware placement, `intheory` for a theorem
//!   move         — relocate a declaration between files, rewriting citations that cross
//!
//! Revert policy is per-operation: rename/prune/replace revert on a failing
//! check, the three generative ones keep the edit (`--norevert` is their default).

const std = @import("std");
const Ctx = @import("Ctx.zig");

const subject = "tests/cases/edit/subject.b4m";
const prunable = "tests/cases/edit/prunable.b4m";
/// three `fact` aliases cited only by an accelerant's generated proof, and one dead `const`.
const accelerant_alias = "tests/cases/edit/accelerant-alias.b4m";
/// models `std/ordering.b4m` over ℕ. Its `model` block is LOAD-BEARING — the theorem below it
/// transfers through the block — so an edit that disturbs the block fails the check rather
/// than merely reformatting it.
const modelled = "tests/cases/edit/modelled.b4m";
/// has a LEMMA to export, a theorem to localize, a DEAD step to delete, and a cited step
/// `delete-step` must refuse. Deliberately red in exactly one way: the dead step.
const exportable = "tests/cases/edit/exportable.b4m";
/// the MOVE pair: `movable.b4m` holds a theorem citing the destination by import (so the
/// citation becomes local on arrival) and a second theorem citing the mover (so moving THAT one
/// must be refused); `moved-to.b4m` holds the fact being cited.
const movable = "tests/cases/edit/movable.b4m";
const moved_to = "tests/cases/edit/moved-to.b4m";
/// an `intheory` entry whose theorem is NOT yet written — the state a file is in between
/// declaring what it will prove and proving it. Deliberately red in exactly one way
/// (`forwarded theorem … is never defined`), so `new-fact` fulfilling the promise is testable.
const promised = "tests/cases/edit/promised.b4m";
/// the DELETE-LEMMA fixture: a dead lemma whose name is also a step label's spelling (the
/// case that separates an AST walk from a token scan), a cited lemma deletion must refuse,
/// and a theorem it must refuse outright. Deliberately red in exactly one way: the dead lemma.
const deletable = "tests/cases/edit/deletable-lemma.b4m";
/// `delete-lemma` where the lemma's only justification is `[using model(M) src.thm]`. `model` is
/// both a declaration keyword and a justification word, so a span that breaks on the keyword
/// ANYWHERE ends before the `qed` and leaves it stranded. Deliberately red in exactly one way.
const deletable_lift = "tests/cases/edit/deletable-model-lift.b4m";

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

    // A `fact` alias whose only citer is an accelerant's GENERATED proof reads as uncited, and
    // a `--fast` gate never generates that proof, so it would wave the removal through. Prune's
    // gate is strict (within the file), so it sees the break, keeps the `fact` aliases, and
    // still takes the alias that really is dead. Exit 0 means the kept result checked.
    ctx.okContains(
        &.{ "edit", "prune", accelerant_alias, "--into", "zig-out/edit-accelerant-pruned.b4m" },
        "const ZERO",
    );
    ctx.okContains(
        &.{ "edit", "prune", accelerant_alias, "--into", "zig-out/edit-accelerant-pruned-2.b4m" },
        "kept 3 uncited `fact` alias(es)",
    );

    // The strict gate takes other files' theorems at their statements, but a theorem a MODEL
    // TRANSFER cites is still re-proved under the model. Taken as a leaf in source space, the
    // transfer reported an obligation the model never owed and prune reverted a good edit.
    // The pruned copy lands beside the fixture (git-ignored) so its relative imports resolve.
    ctx.okContains(
        &.{ "edit", "prune", "tests/cases/edit/prune-through-model/consumer.b4m", "--into", "tests/cases/edit/prune-through-model/pruned.b4m" },
        "check (strict, within the file): OK",
    );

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

    // A BODY CONTAINING A BLOCK IS REFUSED, and the diagnostic names
    // `insert-block`. Nothing stops the splice from working — the parser is
    // whitespace-insensitive and a balanced block re-indents fine — but then the
    // author hand-writes the closing brace and the discharge step, which is
    // exactly the bookkeeping `insert-block` exists to supply.
    ctx.failContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@generalize-m |\n  fix m: Nat {\n    @neutral-at-m |\n      add(ZERO, m) = m\n      [using specialize the-neutral-law(m)]\n  }\n@discharge-m |\n  forall m: Nat; add(ZERO, m) = m\n  [by generalize generalize-m]\n",
        "insert-block",
    );
    // refused for an UNCLOSED opening too — that is `insert-block`'s input shape,
    // and sending it here would splice an unbalanced body
    ctx.failContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@generalize-m |\n  fix m: Nat {\n    @neutral-at-m |\n      add(ZERO, m) = m\n      [using specialize the-neutral-law(m)]\n",
        "insert-block",
    );
    // a plain step mentioning a brace-free `fix`-like WORD is still fine — the
    // test is a BRACE, not a keyword, so an ordinary step never trips it
    ctx.okContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion-at-n", "--dry-run" },
        "@fixed-point |\n  add(ZERO, n) = n\n  [using specialize the-neutral-law(n)]\n",
        "      @fixed-point |",
    );

    // BLAT IT OUT: a body written flush left, with NO internal indentation, comes
    // back in canonical shape — label at the anchor's depth, formula and
    // justification two past it. 2b4m is whitespace-insensitive, so the splice
    // always worked; what the scoped `fmt` adds is not having to hand-indent.
    ctx.okContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion-at-n", "--dry-run" },
        "@blatted |\nadd(ZERO, n) = n\n[using specialize the-neutral-law(n)]\n",
        "      @blatted |\n        add(ZERO, n) = n\n        [using specialize the-neutral-law(n)]",
    );
    // ONLY the named theorem is formatted. `subject.b4m`'s FIRST theorem is left
    // exactly as written, so a file that is not wholly fmt-clean does not get
    // rewritten by an edit that had nothing to do with the rest of it.
    ctx.okContainsStdin(
        &.{ "edit", "insert-step", subject, "zeroIsLeftNeutralTwice", "conclusion-at-n", "--dry-run" },
        "@blatted |\nadd(ZERO, n) = n\n[using specialize the-neutral-law(n)]\n",
        "theorem zeroIsLeftNeutral: forall n: Nat; add(ZERO, n) = n",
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

    // a CLOSED block on stdin is an error: `insert-block` exists to close one, so
    // a closed body means the brace and discharge were written by hand.
    ctx.failContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@generalize-m |\n  fix m: Nat {\n    @trivial | add(ZERO, m) = m [by reflexivity]\n  }\n",
        "already closed",
    );

    // BLAT A BLOCK OPENING TOO: flush left, and the whole nest comes back
    // canonical — `fix` two past its label, inner steps two past that, the
    // closing brace aligned with the header the tool wrote it for.
    ctx.okContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion", "--dry-run" },
        "@generalize-m |\nfix m: Nat {\n@neutral-at-m |\nadd(ZERO, m) = m\n[using specialize the-neutral-law(m)]\n",
        "  @generalize-m |\n    fix m: Nat {\n      @neutral-at-m |\n        add(ZERO, m) = m",
    );

    // NO BRACE AT ALL is a DIFFERENT mistake, and gets its own diagnostic: a body
    // that was never opened cannot be "already closed", and the author should be
    // sent to `insert-step` rather than hunting for a brace that isn't there.
    ctx.failContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@a-plain-step |\n  add(ZERO, ZERO) = ZERO\n  [by reflexivity]\n",
        "insert-step",
    );
    // and the two commands PARTITION on the brace: a brace inside a COMMENT is
    // not a block, so it reaches the no-block refusal rather than being nested
    ctx.failContainsStdin(
        &.{ "edit", "insert-block", subject, "zeroIsLeftNeutralTwice", "conclusion" },
        "@a-plain-step |\n  add(ZERO, ZERO) = ZERO\n  // shaped { like so }\n  [by reflexivity]\n",
        "has no block in it",
    );

    // -- new-fact ---------------------------------------------------------------
    // `new-fact` takes WHICHEVER top-level fact the stdin keyword names. Only a
    // `theorem` owes an `intheory` manifest entry; the kind also fixes WHERE the
    // declaration may go, because under `--library` an `axiom`/`hole`/`model`
    // must sit in the HEADER, before the first proof.
    const new_theorem =
        "theorem zeroTwiceIsZero: add(ZERO, add(ZERO, ZERO)) = ZERO\nproof\n  @conclusion |\n    add(ZERO, add(ZERO, ZERO)) = ZERO\n    [using specialize zeroIsLeftNeutralTwice(ZERO)]\nqed\n";

    // a theorem: appended, and its manifest entry written
    ctx.okContainsStdin(&.{ "edit", "new-fact", subject, "--dry-run" }, new_theorem, "intheory zeroTwiceIsZero");
    // placed BEFORE a named declaration when one is given
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "zeroIsLeftNeutralTwice", "--dry-run" },
        new_theorem,
        "before `zeroIsLeftNeutralTwice`",
    );

    // A LEMMA is exempt from the manifest — it is the file's working step, not
    // part of what the file publishes.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        "lemma zeroTwiceIsZero: add(ZERO, add(ZERO, ZERO)) = ZERO\nproof\n  @conclusion |\n    add(ZERO, add(ZERO, ZERO)) = ZERO\n    [using specialize zeroIsLeftNeutralTwice(ZERO)]\nqed\n",
        "needs no manifest entry",
    );

    // AN AXIOM owes no manifest entry either, but under `--library` it must
    // precede the first proof — so it is placed in the HEADER, not appended.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        "axiom addZeroIsReflexive: forall n: Nat; add(ZERO, n) = add(ZERO, n)\n",
        "in the header",
    );
    // A HOLE is placed the same way, for the same reason.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        "hole someUnprovedThing: forall n: Nat; add(n, ZERO) = n\n",
        "in the header",
    );

    // A MODEL: header-placed, no manifest entry. Its name follows the keyword
    // like any other declaration, but its span ends at the matching BRACE rather
    // than at `qed` — so the scanner must close it on braces, not on `qed`.
    const new_model =
        "model NatIsOrderedAgain {\n  ordering.Sort: Nat\n  ordering.lessThan: lessThan\n  ordering.lessThanTransitive <- lessThanTransitive\n  ordering.lessThanIrreflexive <- lessThanIrreflexive\n  ordering.trichotomy <- trichotomy\n}\n";
    ctx.okContainsStdin(&.{ "edit", "new-fact", modelled, "--dry-run" }, new_model, "model 'NatIsOrderedAgain'");
    ctx.okContainsStdin(&.{ "edit", "new-fact", modelled, "--dry-run" }, new_model, "in the header");
    // and it really CHECKS — a second model of the same theory is legitimate, so
    // the gate must pass rather than the edit merely parsing
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", modelled, "--into", "zig-out/edit-model.b4m" },
        new_model,
        "check --fast: OK",
    );
    // a model whose NAME is taken is refused like any other declaration
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", modelled },
        "model NatIsOrdered {\n  ordering.Sort: Nat\n}\n",
        "already declared",
    );

    // a name the file already declares must refuse
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", subject },
        "theorem zeroIsLeftNeutral: add(ZERO, ZERO) = ZERO\nproof\n  @conclusion | add(ZERO, ZERO) = ZERO [by reflexivity]\nqed\n",
        "already declared",
    );

    // stdin that is not a top-level FACT is an error, and the diagnostic names
    // what IS accepted — the keyword is what selects the kind, so the list is
    // the actionable part.
    ctx.failContainsStdin(&.{ "edit", "new-fact", subject }, "const TWO = peano.TWO\n", "theorem");
    ctx.failContainsStdin(&.{ "edit", "new-fact", subject }, "const TWO = peano.TWO\n", "model");

    // A LEADING COMMENT BLOCK IS PART OF THE FACT, and the house style separates
    // a section banner from the strategy comment with a BLANK LINE — so the
    // keyword search must run on what is left after the comment is split off,
    // not on the raw stdin.
    const banner_then_theorem =
        "// -- a section banner ------------------------------------------------\n\n// the strategy, two lines below the banner\ntheorem zeroTwiceIsZero: add(ZERO, add(ZERO, ZERO)) = ZERO\nproof\n  @conclusion |\n    add(ZERO, add(ZERO, ZERO)) = ZERO\n    [using specialize zeroIsLeftNeutralTwice(ZERO)]\nqed\n";
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        banner_then_theorem,
        "intheory zeroTwiceIsZero",
    );
    // the comment survives into the file rather than being dropped on the floor
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--into", "zig-out/edit-banner.b4m" },
        banner_then_theorem,
        "check --fast: OK",
    );
    // an AXIOM behind a banner is still recognised as an axiom, so it is
    // header-placed — the kind comes from the declaration, not from line one
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        "// -- the new assumption ---------------------------------------------\n\n// why it is assumed\naxiom addZeroIsReflexive: forall n: Nat; add(ZERO, n) = add(ZERO, n)\n",
        "in the header",
    );
    // COMMENT WITH NO DECLARATION is still an error — a comment is not a fact
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", subject },
        "// just a comment, no declaration\n\n// and another\n",
        "theorem",
    );

    // AN `intheory` ENTRY IS A PROMISE, NOT A CLAIM ON THE NAME — so FULFILLING a
    // standing promise is exactly what `new-fact` is for, and refusing it blocked
    // the natural "declare in the manifest, then write the proof" order.
    // (`rename` already excluded `intheory` for the same reason.)
    //
    // `promised.b4m` carries an entry whose theorem is missing, which is a hard
    // error on its own — so the gate reads the REPORT rather than a passing
    // check: `new-fact` is an INFORMATION-policy operation that keeps the edit
    // and prints what the checker said.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", promised, "--dry-run" },
        "theorem thePromisedLaw: forall n: Nat; add(ZERO, n) = n\nproof\n@conclusion |\nforall n: Nat; add(ZERO, n) = n\n[using theory(peano) addZeroLeft]\nqed\n",
        "added theorem 'thePromisedLaw'",
    );
    // THE ENTRY IS NOT DUPLICATED: one already stands, so the report says it was
    // reused rather than written, and the result still holds exactly one
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", promised, "--dry-run" },
        "theorem thePromisedLaw: forall n: Nat; add(ZERO, n) = n\nproof\n@conclusion |\nforall n: Nat; add(ZERO, n) = n\n[using theory(peano) addZeroLeft]\nqed\n",
        "already in the manifest",
    );
    // and the whole file checks once the promise is kept
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", promised, "--into", "zig-out/edit-promised.b4m" },
        "theorem thePromisedLaw: forall n: Nat; add(ZERO, n) = n\nproof\n@conclusion |\nforall n: Nat; add(ZERO, n) = n\n[using theory(peano) addZeroLeft]\nqed\n",
        "check --fast: OK",
    );
    // ONLY A `theorem` CAN KEEP THE PROMISE. A `lemma` of the forwarded name
    // leaves the forward unfulfilled and is uncitable from outside, so reporting
    // it as "keeping a promise" would be a lie the engine then contradicts.
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", promised },
        "lemma thePromisedLaw: forall n: Nat; add(ZERO, n) = n\nproof\n@conclusion |\nforall n: Nat; add(ZERO, n) = n\n[using theory(peano) addZeroLeft]\nqed\n",
        "only a `theorem` can keep that promise",
    );

    // BLAT A WHOLE FACT: `new-fact` authors a declaration, so the DECLARATION is
    // the unit it normalizes — a theorem piped in flush left arrives canonical.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--dry-run" },
        "theorem aBlattedTheorem: add(ZERO, ZERO) = ZERO\nproof\n@conclusion |\nadd(ZERO, ZERO) = ZERO\n[using specialize the-neutral-law(ZERO)]\nqed\n",
        "proof\n  @conclusion |\n    add(ZERO, ZERO) = ZERO\n    [using specialize the-neutral-law(ZERO)]\nqed",
    );

    // -- new-fact --after -------------------------------------------------------
    // `--after <identifier>` places the declaration immediately after a named
    // VOCABULARY declaration (a sort/const/oper/pred alias, or a `fact`) — the
    // placement the positional before-a-theorem form cannot express.
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", subject, "--after", "add", "--dry-run" },
        new_theorem,
        "after `add`",
    );
    // a model placed after the `fact` aliases it discharges its obligations from
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", modelled, "--after", "trichotomy", "--dry-run" },
        new_model,
        "after `trichotomy`",
    );
    // and THAT result checks — placement after the obligations is what makes the
    // block legal where it lands
    ctx.okContainsStdin(
        &.{ "edit", "new-fact", modelled, "--after", "trichotomy", "--into", "zig-out/edit-after.b4m" },
        new_model,
        "check --fast: OK",
    );
    // an unknown identifier is an error
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", subject, "--after", "notAThing" },
        new_theorem,
        "no declaration named",
    );
    // `--after` a THEOREM is refused: it names VOCABULARY, and placing a fact
    // relative to a proof is what the positional form is for
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", subject, "--after", "zeroIsLeftNeutral" },
        new_theorem,
        "VOCABULARY",
    );
    // `--after` and the positional before-name are mutually exclusive
    ctx.failContainsStdin(
        &.{ "edit", "new-fact", subject, "zeroIsLeftNeutralTwice", "--after", "add" },
        new_theorem,
        "at most one",
    );

    // -- delete-lemma -----------------------------------------------------------
    // LEMMAS ONLY, and the restriction is the soundness argument: a lemma is
    // file-local by language rule, so a single-file search is COMPLETE. The
    // fixture's dead lemma shares its spelling with a step label, which a token
    // scan would miscount as a citer and refuse.
    ctx.okContains(
        &.{ "edit", "delete-lemma", deletable, "theDeadLemma", "--dry-run" },
        "deleted lemma `theDeadLemma`",
    );
    // the comment goes with it
    ctx.okContains(
        &.{ "edit", "delete-lemma", deletable, "theDeadLemma", "--dry-run" },
        "its comment included",
    );
    // deleting the dead lemma makes the file CHECK — the repair really is a repair
    ctx.okContains(
        &.{ "edit", "delete-lemma", deletable, "theDeadLemma", "--into", "zig-out/edit-lemma-deleted.b4m" },
        "check",
    );
    // a CITED lemma is refused, named
    ctx.failContains(
        &.{ "edit", "delete-lemma", deletable, "theCitedLemma" },
        "theExportedLaw",
    );
    // a THEOREM is refused outright: no local search can prove one unreached
    ctx.failContains(
        &.{ "edit", "delete-lemma", deletable, "theExportedLaw" },
        "not a `lemma`",
    );
    // and it names the repair
    ctx.failContains(
        &.{ "edit", "delete-lemma", deletable, "theExportedLaw" },
        "edit local",
    );
    ctx.failContains(
        &.{ "edit", "delete-lemma", deletable, "noSuchThing" },
        "not declared in this file",
    );
    // THE SPAN MUST REACH THE `qed`. A `model` keyword inside a justification is not the next
    // declaration; counting it as one removed five of six lines and left a stray `qed`.
    ctx.okContains(
        &.{ "edit", "delete-lemma", deletable_lift, "theDeadModelLift", "--dry-run" },
        "6 line(s)",
    );
    // and the result CHECKS — the stray `qed` would have failed to parse
    ctx.okContains(
        &.{ "edit", "delete-lemma", deletable_lift, "theDeadModelLift", "--into", "zig-out/edit-model-lift-deleted.b4m" },
        "check",
    );

    // -- delete-step ------------------------------------------------------------
    // Mechanizes the engine's own `unused fact: step 'X' is never used`. The
    // fixture is deliberately red in exactly that one way, like `prunable.b4m`.
    ctx.okContains(
        &.{ "edit", "delete-step", exportable, "theTripledNeutralLaw", "unused-reflexivity", "--dry-run" },
        "deleted step `unused-reflexivity`",
    );
    // removing the dead step makes the file CHECK — the repair really is a repair
    ctx.okContains(
        &.{ "edit", "delete-step", exportable, "theTripledNeutralLaw", "unused-reflexivity", "--into", "zig-out/edit-deleted.b4m" },
        "check --fast: OK",
    );

    // REFUSES a step something cites, and names the citer. This is the whole value
    // over `sed -i '/@label/,+2d'`, which breaks the proof silently.
    ctx.failContains(
        &.{ "edit", "delete-step", exportable, "theTripledNeutralLaw", "doubled" },
        "cited by",
    );
    // unknown theorem / unknown label are errors
    ctx.failContains(
        &.{ "edit", "delete-step", exportable, "noSuchTheorem", "doubled" },
        "no theorem",
    );
    ctx.failContains(
        &.{ "edit", "delete-step", exportable, "theTripledNeutralLaw", "no-such-step" },
        "no step labeled",
    );
    // A BLOCK STEP IS REFUSED BY THE SAME CHECK, with no special case: the step
    // that discharges a block always cites it, so the citation refusal catches
    // every one of them and names the discharge. (A dedicated block check was
    // written, measured unreachable, and removed.)
    ctx.failContains(
        &.{ "edit", "delete-step", exportable, "theTripledNeutralLaw", "generalize-n" },
        "cited by",
    );

    // -- export -----------------------------------------------------------------
    // `lemma` -> `theorem` plus the manifest entry. The engine's own diagnostic
    // prescribes exactly this: "Make it a theorem where it is declared (and add
    // its intheory entry)".
    ctx.okContains(
        &.{ "edit", "export", exportable, "theDoubledNeutralLaw", "--dry-run" },
        "intheory theDoubledNeutralLaw",
    );
    ctx.okContains(
        &.{ "edit", "export", exportable, "theDoubledNeutralLaw", "--dry-run" },
        "theorem theDoubledNeutralLaw",
    );
    // IDEMPOTENT: a theorem that already has its entry is a reported no-op, not an
    // error — `export` cares only that the fact exists.
    ctx.okContains(
        &.{ "edit", "export", exportable, "theTripledNeutralLaw", "--dry-run" },
        "already exported",
    );
    // THE ONLY FAILURE is a name that is not there.
    ctx.failContains(
        &.{ "edit", "export", exportable, "noSuchFact" },
        "not declared",
    );
    // NO POST-CHECK: `export` strictly widens visibility, so nothing that checked
    // can stop checking. The output says so rather than printing a check line that
    // would read as a gate.
    ctx.okContains(
        &.{ "edit", "export", exportable, "theDoubledNeutralLaw", "--into", "zig-out/edit-exported.b4m" },
        "no check run",
    );

    // -- local ------------------------------------------------------------------
    // `theorem` -> `lemma`, dropping the manifest entry.
    ctx.okContains(
        &.{ "edit", "local", exportable, "theTripledNeutralLaw", "--dry-run" },
        "lemma theTripledNeutralLaw",
    );
    // the manifest entry goes with it
    ctx.okContains(
        &.{ "edit", "local", exportable, "theTripledNeutralLaw", "--dry-run" },
        "dropped `intheory theTripledNeutralLaw`",
    );
    // a lemma is already local: reported no-op
    ctx.okContains(
        &.{ "edit", "local", exportable, "theDoubledNeutralLaw", "--dry-run" },
        "already a `lemma` with no manifest entry",
    );
    ctx.failContains(
        &.{ "edit", "local", exportable, "noSuchFact" },
        "not declared",
    );

    // `edit exercise` — the OTHER way out of the manifest. `local` says "this file still
    // works with it"; `exercise` says "nothing should, including this file", which is what an
    // `examples.b4m` means by its own declarations. Shares `local`'s body, so it shares the
    // offset bookkeeping that emits the keyword rewrite and the dropped entry in source order.
    ctx.okContains(
        &.{ "edit", "exercise", exportable, "theTripledNeutralLaw", "--dry-run" },
        "is now `exercise theTripledNeutralLaw`",
    );
    ctx.okContains(
        &.{ "edit", "exercise", exportable, "theTripledNeutralLaw", "--dry-run" },
        "dropped `intheory theTripledNeutralLaw`",
    );
    // NO POST-CHECK, and for a sharper reason than `export`'s: `local` CAN break a
    // library, by orphaning an axiom nothing reaches any more — but only
    // `check --library` sees that, and a passing per-file check would falsely
    // reassure. So it reports that no check was run and leaves it to the gate.
    ctx.okContains(
        &.{ "edit", "local", exportable, "theTripledNeutralLaw", "--into", "zig-out/edit-localized.b4m" },
        "no check run",
    );

    // -- move --------------------------------------------------------------------
    // RELOCATING A DECLARATION BETWEEN FILES, which is the workflow this whole
    // command set was missing: a theorem is worked out in a probe file, then moved
    // into the library file that owns it. Doing that by hand means extracting a
    // range, splicing it at a chosen position, and rewriting the citations whose
    // RESOLUTION changed — three scripted steps, and the only ones left with no
    // tool.

    // REFUSES when something left behind cites the mover: relocating it would
    // orphan that citation across a boundary, and which import to introduce is the
    // caller's decision, not the tool's. `theDependentLaw` cites `theMovableLaw`.
    ctx.failContains(
        &.{ "edit", "move", movable, "theMovableLaw", moved_to },
        "cited by",
    );
    ctx.failContains(
        &.{ "edit", "move", movable, "theMovableLaw", moved_to },
        "theDependentLaw",
    );

    // THE SUCCESSFUL PATH, with the citation rewrite: moving `theDependentLaw`
    // (which nothing cites) into the destination. Its `theory(destination)
    // theNeutralLaw` resolves across a boundary in the source and is LOCAL on
    // arrival, so it must become `by cite`.
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "moved `theDependentLaw`",
    );
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "citation(s) became local",
    );
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "by cite theNeutralLaw",
    );

    // THE SAME CONDITION, A SECOND CONSEQUENCE: a THEORY SELECTOR naming the
    // destination must lose its parenthetical, because a file spells its own
    // theory bare and cannot import itself — a stale `polynomial(dest)` arrives
    // as `reference not found`, which is how this gap was found.
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "theory selector(s) dropped",
    );
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "[using polynomial_quantified]",
    );
    // ONLY the destination's own alias is dropped: a citation naming any OTHER
    // theory still resolves across the boundary and must survive untouched. The
    // destination keeps importing `peano`, so `theory(peano)` stays as written.
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "theory(peano)",
    );

    // unknown declaration / unknown destination are errors
    ctx.failContains(
        &.{ "edit", "move", movable, "noSuchLaw", moved_to },
        "not declared",
    );
    ctx.failContains(
        &.{ "edit", "move", movable, "theDependentLaw", "tests/cases/edit/no-such-file.b4m" },
        "cannot open",
    );
    // moving to the file it already lives in is refused rather than silently churning
    ctx.failContains(
        &.{ "edit", "move", movable, "theDependentLaw", movable },
        "same file",
    );

    // `--dry-run` prints BOTH resulting files, since a move writes two.
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "--- source",
    );
    ctx.okContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--dry-run" },
        "--- destination",
    );
    // `--into` is refused: a move writes two files, so redirecting one is meaningless.
    ctx.failContains(
        &.{ "edit", "move", movable, "theDependentLaw", moved_to, "--into", "zig-out/x.b4m" },
        "--into",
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
