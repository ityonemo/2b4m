//! Integration gates — the `2b4m query` subcommands (outline, theorem, whereis, search, uses, accelerated).
//!
//! Each gate spawns the built `2b4m` binary and asserts its stdout / stderr /
//! exit code; wired into the `test` step via `test_step.dependOn`.

const std = @import("std");
const Ctx = @import("Ctx.zig");

pub fn addTests(
    b: *std.Build,
    exe: *std.Build.Step.Compile,
    test_step: *std.Build.Step,
) void {
    const ctx = Ctx.init(b, exe, test_step);
    // `query outline <file> <theorem>`: the proof skeleton — bare labels,
    // with a header on each block opener (fix / assume / unpack / case).
    ctx.ok(&.{ "query", "outline", "tests/cases/cli/outline.b4m", "everyoneIsQ" },
        \\theorem everyoneIsQ
        \\  generalize-n  fix n
        \\    cases
        \\    p-or-q
        \\    conclusion-inner  case p-or-q
        \\      from-p  assume p(n)
        \\        p-holds
        \\        p-gives-q
        \\        p-gives-q-at-n
        \\        q-from-p
        \\      from-q  assume q(n)
        \\        q-holds
        \\  conclusion
        \\
    );

    // no theorem argument: outline every proof in the file (here, the one)
    ctx.ok(&.{ "query", "outline", "tests/cases/cli/outline.b4m" },
        \\theorem everyoneIsQ
        \\  generalize-n  fix n
        \\    cases
        \\    p-or-q
        \\    conclusion-inner  case p-or-q
        \\      from-p  assume p(n)
        \\        p-holds
        \\        p-gives-q
        \\        p-gives-q-at-n
        \\        q-from-p
        \\      from-q  assume q(n)
        \\        q-holds
        \\  conclusion
        \\
    );

    // a missing theorem is a located error on stderr (exit 1)
    ctx.fail(&.{ "query", "outline", "tests/cases/cli/outline.b4m", "noSuchThing" }, "error: no theorem 'noSuchThing' in this file\n");

    // `query claims <file> <theorem>`: the SAME skeleton as outline, but each
    // step shows its CLAIM FORMULA instead of its label (block openers keep their
    // fix / assume / case headers). Same proof as the outline gate above.
    ctx.ok(&.{ "query", "claims", "tests/cases/cli/outline.b4m", "everyoneIsQ" },
        \\theorem everyoneIsQ
        \\  fix n
        \\    forall m: Nat; p(m) or q(m)
        \\    p(n) or q(n)
        \\    case p-or-q
        \\      assume p(n)
        \\        p(n)
        \\        forall m: Nat; p(m) -> q(m)
        \\        p(n) -> q(n)
        \\        q(n)
        \\      assume q(n)
        \\        q(n)
        \\  forall n: Nat; q(n)
        \\
    );

    // `query claims` on a proof-carrying SCHEMA (`theorem name(param): …`): it is
    // rendered like any proof (labeled `schema`), with the claim formulas of the
    // steps inside its `fix` block — proving `claims` handles schematic theorems.
    ctx.ok(&.{ "query", "claims", "tests/cases/cli/query_claims_schema.b4m", "everythingP" },
        \\schema everythingP
        \\  fix n
        \\    forall m: Nat; P(m)
        \\    P(n)
        \\  forall n: Nat; P(n)
        \\
    );

    // a NULLARY predicate renders with its parens on BOTH sides of a connective —
    // `claims` reproduces the source token span, and a zero-argument call spans only
    // its callee, so the `()` must be taken explicitly (a paren-balance count cannot
    // see them: they sit outside the span).
    ctx.ok(&.{ "query", "claims", "tests/cases/syntax/nullary_pred_parens.b4m", "aNullaryPredChainsThroughModusPonens" },
        \\theorem aNullaryPredChainsThroughModusPonens
        \\  base() -> other()
        \\
    );

    // a missing theorem is the same located error as outline (exit 1).
    ctx.fail(&.{ "query", "claims", "tests/cases/cli/outline.b4m", "noSuchThing" }, "error: no theorem 'noSuchThing' in this file\n");

    // `query uses <file>`: per-proof rule tally + external citations. The
    // refs that are the proof's OWN labels are excluded from `cites`; the
    // axioms/theorems it pulls in are listed.
    ctx.ok(&.{ "query", "uses", "tests/cases/cli/outline.b4m" },
        \\theorem everyoneIsQ
        \\  rules: cite×2 apply_at×2 hypothesis×2 modus_ponens generalize
        \\  cites: either pImpliesQ
        \\
    );

    // REGRESSION: `query uses` on a file carrying definition-block well-formedness sections.
    // `query` parses without an interner, so every `StrId` is `.none` and every name compares
    // EQUAL — which made the section checks (built on name identity) read every call as a
    // self-call and report valid declarations as malformed recursions. `g` here is NOT
    // recursive, so any recursion complaint is the bug returning.
    ctx.ok(&.{ "query", "uses", "tests/cases/cli/query_definition_sections.b4m" },
        \\theorem gAtZero
        \\  rules: definition
        \\  cites: 0 g
        \\
    );

    // `--trace-facts` EXPANDS a schema instance's arguments beneath its hash. The name is a
    // hash of the arguments, so without this a reader can tell two instantiations apart but
    // cannot tell what either one IS. The preimage is in hand at the naming site, so it is
    // printed there — the cheap half of decoding `Schema{hash}`.
    {
        const r = ctx.run(&.{ "check", "--trace-facts", "std/peano.b4m", "addZeroRight" });
        r.expectStdErrMatch("prop := fun k => add(k, ZERO) = k");
        r.expectExitCode(0);
    }

    // `query instance <file> <hash>` — decode a `Schema{hash}` back into the instantiation it
    // names. ONE schema instantiated at TWO arguments gets two distinct hashes; each must
    // recover the argument actually written. That is the whole claim of the subcommand, and it
    // is the test the hash-decode design asks for.
    //
    // The fixture's hashes are STABLE across runs (verified): a declared schema's hash covers
    // only its arguments, where an accelerant-minted name also covers the prover's hygienic
    // fvars and so varies with worker interleaving on a multi-theorem run.
    ctx.ok(&.{ "query", "instance", "tests/cases/schema/query_instance_twice.b4m", "7e823c3f835aa0a3" },
        \\atBoth{7e823c3f835aa0a3}
        \\  schema: atBoth
        \\  in:     ns#46
        \\  t := A
        \\
    );
    ctx.ok(&.{ "query", "instance", "tests/cases/schema/query_instance_twice.b4m", "8740d0f6455bceca" },
        \\atBoth{8740d0f6455bceca}
        \\  schema: atBoth
        \\  in:     ns#46
        \\  t := B
        \\
    );

    // The FULL `Schema{hash}` spelling, as a trace line prints it, resolves identically — a
    // reader pastes what they have rather than editing the braces off.
    ctx.ok(&.{ "query", "instance", "tests/cases/schema/query_instance_twice.b4m", "atBoth{7e823c3f835aa0a3}" },
        \\atBoth{7e823c3f835aa0a3}
        \\  schema: atBoth
        \\  in:     ns#46
        \\  t := A
        \\
    );

    // A hash from a DIFFERENT argument set does not resolve, and says so rather than guessing.
    // Honest degradation is the point: "no match" is itself information (a stale hash, or an
    // instance this run never demanded).
    {
        const r = ctx.run(&.{ "query", "instance", "tests/cases/schema/query_instance_twice.b4m", "deadbeefdeadbeef" });
        r.expectStdErrMatch("no instantiation in this run hashes to 'deadbeefdeadbeef'");
        r.expectExitCode(1);
    }

    // `debug taint <file>`: a proof with no accelerated tactic reports that
    // every step is kernel-checked.
    ctx.ok(&.{ "debug", "taint", "tests/cases/cli/outline.b4m" }, "no accelerated tactics — every step is kernel-checked\n");

    // `debug taint <file>`: accelerated tactics flagged at file:line:col with
    // the rule name — here both `assoc_quantified` and `assoc` (the quantified
    // variant runs the same accelerated core).
    ctx.ok(&.{ "debug", "taint", "tests/cases/tactics/assoc/assoc.b4m" },
        \\theorem reassoc1
        \\  tests/cases/tactics/assoc/assoc.b4m:24:12: assoc_quantified
        \\
        \\theorem reassoc2
        \\  tests/cases/tactics/assoc/assoc.b4m:33:12: assoc_quantified
        \\
        \\theorem reassoc3
        \\  tests/cases/tactics/assoc/assoc.b4m:50:28: assoc
        \\
    );

    // `query fact <file> <name>`: the full source of the declaration,
    // verbatim — leading doc-comment through `qed`. Pinned to real std
    // (brittle by design: a std edit to this theorem should break here).
    const std_theorem_text =
        \\// Strategy: induction on n with prop(k) := add(k, ZERO) = k.
        \\// (addZeroLeft reduces ZERO on the LEFT; this is the mirror-image fact.)
        \\theorem addZeroRight: forall n: Nat; add(n, ZERO) = n
        \\proof
        \\  // base case: addZeroLeft specialized at b := ZERO
        \\  @base-case |
        \\    add(ZERO, ZERO) = ZERO
        \\    [using simplify addZeroLeft]
        \\
        \\  // inductive step: unfold add on succ(k), then rewrite with the IH
        \\  @induction-step |
        \\    fix k: Nat {
        \\      @given-inductive-hypothesis |
        \\        assume add(k, ZERO) = k {
        \\          @inductive-hypothesis |
        \\            add(k, ZERO) = k
        \\            [by hypothesis given-inductive-hypothesis]
        \\          @succ-case |
        \\            add(succ(k), ZERO) = succ(k)
        \\            [using simplify addSuccLeft inductive-hypothesis]
        \\        }
        \\      @induction-step-at-k |
        \\        add(k, ZERO) = k -> add(succ(k), ZERO) = succ(k)
        \\        [by discharge given-inductive-hypothesis]
        \\    }
        \\  @induction-step-for-all-k |
        \\    forall k: Nat; add(k, ZERO) = k -> add(succ(k), ZERO) = succ(k)
        \\    [by generalize induction-step]
        \\
        \\  @conclusion |
        \\    forall n: Nat; add(n, ZERO) = n
        \\    [using instantiation induction((fun k: Nat => add(k, ZERO) = k)) base-case induction-step-for-all-k]
        \\qed
        \\
    ;

    // The synthetic theorem `simplify` produced for the ground `[using simplify
    // addSuccLeft addZeroLeft]`, reprinted from the very ast.Decl the producer
    // registered: the cited axioms are `cite`d (not hoisted as premises), the
    // producer's own `freshNamed` labels render as kebab labels (`simplify-4`), the
    // `{hash}` name mangle is trimmed. Re-parseable 2b4m.
    const debug_accelerant_text =
        \\theorem simplify: add(succ(ZERO), succ(ZERO)) = succ(succ(ZERO))
        \\proof
        \\  @simplify-4 |
        \\    add(succ(ZERO), succ(ZERO)) = add(succ(ZERO), succ(ZERO))
        \\    [by reflexivity]
        \\  @simplify-5 |
        \\    forall b1: Nat; forall b2: Nat; add(succ(b1), b2) = succ(add(b1, b2))
        \\    [by cite addSuccLeft]
        \\  @simplify-6 |
        \\    forall b1: Nat; add(succ(ZERO), b1) = succ(add(ZERO, b1))
        \\    [by apply_at(ZERO) simplify-5]
        \\  @simplify-7 |
        \\    add(succ(ZERO), succ(ZERO)) = succ(add(ZERO, succ(ZERO)))
        \\    [by apply_at(succ(ZERO)) simplify-6]
        \\  @simplify-8 |
        \\    add(succ(ZERO), succ(ZERO)) = succ(add(ZERO, succ(ZERO)))
        \\    [by rewrite simplify-7 simplify-4]
        \\  @simplify-9 |
        \\    forall b1: Nat; add(ZERO, b1) = b1
        \\    [by cite addZeroLeft]
        \\  @simplify-10 |
        \\    add(ZERO, succ(ZERO)) = succ(ZERO)
        \\    [by apply_at(succ(ZERO)) simplify-9]
        \\  @simplify-11 |
        \\    add(succ(ZERO), succ(ZERO)) = succ(succ(ZERO))
        \\    [by rewrite simplify-10 simplify-8]
        \\qed
        \\
    ;

    ctx.ok(&.{ "query", "fact", "std/peano.b4m", "addZeroRight" }, std_theorem_text);

    // `debug model <file> <Name>`: a model's mapping surface grouped by source theory, and
    // the CHECKLIST — what that theory declares which this model never mentions. This is the
    // up-front half of the PAINPOINTS.md model-discharge entry: an omitted discharge otherwise
    // surfaces as a sort mismatch inside the source theory's own proof, two files away.
    // The `_ok` fixture's surface is complete, so there is no unmapped/undischarged line.
    ctx.ok(&.{ "debug", "model", "tests/cases/model/composed/composed_ok.b4m" },
        \\model TopIsMid  (tests/cases/model/composed/composed_ok.b4m:18)
        \\
        \\  from middle  <<< tests/cases/model/composed/middle.b4m
        \\    Mid: Top
        \\    MZ: TZ
        \\    mop: top_op
        \\    mopUnitLeft <- topUnitLeft
        \\    mopAssoc <- topAssoc
        \\
    );

    // the same model with its `mopAssoc` discharge REMOVED — the omission the check reports
    // two layers down is named here as a one-line obligation.
    ctx.ok(&.{ "debug", "model", "tests/cases/model/composed/composed_missing_axiom_bad.b4m" },
        \\model TopIsMid  (tests/cases/model/composed/composed_missing_axiom_bad.b4m:14)
        \\
        \\  from middle  <<< tests/cases/model/composed/middle.b4m
        \\    Mid: Top
        \\    MZ: TZ
        \\    mop: top_op
        \\    mopUnitLeft <- topUnitLeft
        \\    — 1 undischarged (<-): mopAssoc
        \\
    );

    // the SYMBOL half of the same defect: an unmapped `:` entry, reported under its own
    // heading because the fix differs (a `:` mapping, not a `<-` discharge).
    ctx.ok(&.{ "debug", "model", "tests/cases/model/composed/composed_missing_symbol_bad.b4m" },
        \\model TopIsMid  (tests/cases/model/composed/composed_missing_symbol_bad.b4m:15)
        \\
        \\  from middle  <<< tests/cases/model/composed/middle.b4m
        \\    Mid: Top
        \\    MZ: TZ
        \\    mopUnitLeft <- topUnitLeft
        \\    mopAssoc <- topAssoc
        \\    — 1 unmapped (:): mop
        \\
    );

    // a GUARDED mapping prints the dischargers it nominates on the `:` line (a refined-sort
    // target takes `TGT(baseFact…)`, a closed operation `F -| closureFact…`) — those facts
    // are part of what the model owes, so a bare "[guarded]" flag would hide them. This
    // model's sources are UNQUALIFIED: it models a theory declared in its own file, so there
    // is no namespace to resolve and the surface is the file already parsed.
    ctx.ok(&.{ "debug", "model", "tests/cases/model/model_overlap_refinement.b4m" },
        \\model PartIsThing  (tests/cases/model/model_overlap_refinement.b4m:87)
        \\
        \\  from this file  (tests/cases/model/model_overlap_refinement.b4m)
        \\    Thing: Part
        \\    UNIT: UNIT   [guarded refined sort: punitIsInPart]
        \\    op: op   [guarded closed operation: partClosedUnderOp]
        \\    opUnitLeft <- opUnitLeft
        \\    opComm <- opComm
        \\
    );

    // a file with no model at all, and a name that is not a model in the file.
    ctx.ok(&.{ "debug", "model", "tests/cases/cli/outline.b4m" }, "tests/cases/cli/outline.b4m: no models\n");
    ctx.fail(&.{ "debug", "model", "tests/cases/model/composed/composed_ok.b4m", "NoSuchModel" }, "error: no model 'NoSuchModel' in tests/cases/model/composed/composed_ok.b4m\n");

    // `debug accelerant <file> <line>`: reprint, as valid 2b4m source, the
    // synthetic theorem the accelerant step on that line produced (statement +
    // proof). The ground `simplify` on line 15 of the fixture has no
    // eigenvariables or premises, so its synthetic theorem's statement is the
    // bare equation; the proof is the reflexivity+rewrite chain simplify built.
    // The reprint is re-parseable: appending it to the fixture's declarations checks clean.
    ctx.ok(&.{ "debug", "accelerant", "tests/cases/cli/debug_accelerant.b4m", "20" }, debug_accelerant_text);

    // `debug accelerant --model <Name>`: a step inside a theorem that is TRANSFERRED produces
    // one synthetic PER SPACE, and the model-space one is what the kernel actually re-checked.
    // Same step, same line, two different reprints: the universe space is in the SOURCE
    // vocabulary (`plus`/`Z`), the model space in the TARGET's (`tplus`/`TZ`). Before the
    // registry was keyed by space, only whichever was scheduled first was reachable.
    ctx.ok(&.{ "debug", "accelerant", "tests/cases/model/accel/model_accel_simplify.b4m", "29" },
        \\theorem simplify: plus(Z, Z) = Z
        \\proof
        \\  @simplify-3 |
        \\    plus(Z, Z) = plus(Z, Z)
        \\    [by reflexivity]
        \\  @simplify-4 |
        \\    forall b1: Src; plus(Z, b1) = b1
        \\    [by cite plusZeroLeft]
        \\  @simplify-5 |
        \\    plus(Z, Z) = Z
        \\    [by apply_at(Z) simplify-4]
        \\  @simplify-6 |
        \\    plus(Z, Z) = Z
        \\    [by rewrite simplify-5 simplify-3]
        \\qed
        \\
    );
    ctx.ok(&.{ "debug", "accelerant", "tests/cases/model/accel/model_accel_simplify.b4m", "29", "--model", "SrcIsGood" },
        \\theorem simplify: tplus(TZ, TZ) = TZ
        \\proof
        \\  @simplify-3 |
        \\    tplus(TZ, TZ) = tplus(TZ, TZ)
        \\    [by reflexivity]
        \\  @simplify-4 |
        \\    forall b1: Tgt; tplus(TZ, b1) = b1
        \\    [by cite plusZeroLeft]
        \\  @simplify-5 |
        \\    tplus(TZ, TZ) = TZ
        \\    [by apply_at(TZ) simplify-4]
        \\  @simplify-6 |
        \\    tplus(TZ, TZ) = TZ
        \\    [by rewrite simplify-5 simplify-3]
        \\qed
        \\
    );

    // the GUARDED half: a transfer onto a refined sort RELATIVIZES, so the model-space
    // synthetic carries a guard premise per binder (`good(p1) ->`). An inspection that
    // printed the unrelativized statement would misreport what was checked.
    ctx.okSilent(&.{ "debug", "accelerant", "tests/cases/model/accel/model_accel_simplify.b4m", "41", "--model", "SrcIsGood" });

    // asking for a space the step did not produce LISTS the ones it did — a reader who gets
    // the tower wrong cannot otherwise discover the right one.
    ctx.fail(&.{ "debug", "accelerant", "tests/cases/cli/debug_accelerant.b4m", "20", "--model", "NoSuchModel" }, "error: no model 'NoSuchModel' in this file\n");

    // `debug accelerant` resolves a step inside a proof-carrying SCHEMA (not just plain
    // theorems) and reprints its accelerant synthetic — the schema's INSTANCE proof (the
    // only gate; there is no decl-time self-check) produced it. Exit 0 = the selector
    // found the schema step and reprinted.
    ctx.okSilent(&.{ "debug", "accelerant", "tests/cases/schema/schema_accelerant_polynomial.b4m", "polySchema", "poly-step" });

    // A FAILING step still reprints its synthetic. That is exactly when a reader most needs
    // it — the producer already ran and recorded the decl, so withholding it on account of a
    // diagnostic hides the one thing being asked for. Exit stays nonzero. (Diagnostics alone
    // only when NO synthetic was recorded: the step never reached a producer.)
    // A chained-refinement `specialize` was the case this was built for: reading its output
    // is what located that defect.
    ctx.fail(&.{ "debug", "accelerant", "tests/cases/cli/debug_accelerant_failing.b4m", "wrongClaim", "conclusion" },
        \\tests/cases/cli/debug_accelerant_failing.b4m:19:4: error: step claims 'f(A) = B' but instantiate derives 'f(A) = A'
        \\
        \\// THE STEP ABOVE FAILED. The synthetic below is what the producer generated and the
        \\// pipeline rejected — read it to see what was actually checked.
        \\theorem specialize(p1: T): (forall b1: T; f(b1) = b1) -> f(p1) = p1
        \\proof
        \\  @assume-ant0 |
        \\    assume forall b1: T; f(b1) = b1 {
        \\    @the-head-law |
        \\      forall b1: T; f(b1) = b1
        \\      [by hypothesis assume-ant0]
        \\    @elim0 |
        \\      f(p1) = p1
        \\      [by apply_at(p1) the-head-law]
        \\    }
        \\  @conclusion |
        \\    (forall b1: T; f(b1) = b1) -> f(p1) = p1
        \\    [by discharge assume-ant0]
        \\qed
        \\
    );

    // `debug accelerant` on an `arithmetic … fallback(<thm>)` step (certifiers
    // DECLINED, so the manual theorem is the proof): there is no synthetic to
    // reprint — say so and NAME the fallback, not the generic "no accelerant here".
    ctx.fail(&.{ "debug", "accelerant", "tests/cases/tactics/cooper/cooper_gap.b4m", "sumParity", "conclusion" }, "error: proof by fallback: this `arithmetic` step is discharged by the manual theorem 'provedHere' (the certifiers declined), so there is no accelerant synthetic to reprint\n");

    // `debug accelerant` on a file whose check FAILS passes the check's own located
    // diagnostic through (root path as given on the command line), rather than reprinting
    // anything — here a redundant `fallback(...)` the certifier didn't need.
    ctx.fail(&.{ "debug", "accelerant", "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m", "twoTimesTwoRedundant", "conclusion" }, "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m:35:32: error: 'arithmetic' certifies this goal on its own — the fallback 'twoTimesTwoManual' is unnecessary; drop `fallback(twoTimesTwoManual)`\n");

    // an ALIAS (`theorem addZeroRight = peano.addZeroRight` in subtraction)
    // resolves across files to the real proof — identical output.
    ctx.ok(&.{ "query", "fact", "std/peano/subtraction.b4m", "addZeroRight" }, std_theorem_text);

    // a missing theorem: located error, exit 1
    ctx.fail(&.{ "query", "fact", "std/peano.b4m", "noSuchThing" }, "error: no fact 'noSuchThing' in this file\n");

    // `--sig`: just the statement, wrap-collapsed to one line, alias-
    // followed. `induction` wraps across two lines in the source.
    ctx.ok(&.{ "query", "fact", "std/peano.b4m", "induction", "--sig" }, "axiom induction(prop(Nat)): prop(ZERO) -> (forall k: Nat; prop(k) -> prop(succ(k))) -> forall n: Nat; prop(n)\n");

    // a HOLE prints under a marker saying it is assumed, a cited hole under its own; a `lemma` and
    // an `exercise` print like a theorem; an alias to a hole follows to it; `search` lists holes.
    const hole_text = "// hole — assumed, not yet proved\n// A placeholder for something unproved.\nhole aBareHole: p()\n";
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/holes.b4m", "aBareHole" }, hole_text);
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/holes.b4m", "aCitedHole" }, "// cited hole — assumed on the cited source's authority, no proof\nhole aCitedHole cites \"test: an external authority\": p()\n");
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/holes.b4m", "aCitedHole", "--sig" }, "hole aCitedHole cites \"test: an external authority\": p()\n");
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/holes.b4m", "aLemma" }, "// A theorem kept out of other files' reach.\nlemma aLemma: p()\nproof\n  @conclusion |\n    p()\n    [by cite aBareHole]\nqed\n");
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/holes.b4m", "anExercise", "--sig" }, "exercise anExercise: p()\n");
    ctx.ok(&.{ "query", "fact", "tests/cases/cli/query-fact/alias.b4m", "aliasedHole" }, hole_text);
    ctx.ok(&.{ "query", "search", "tests/cases/cli/query-fact", "Hole" }, "tests/cases/cli/query-fact/holes.b4m:4:  hole aBareHole: p()\ntests/cases/cli/query-fact/holes.b4m:6:  hole aCitedHole cites \"test: an external authority\": p()\n");

    // `query whereis <file> <ident>`: trace an alias across files to its
    // origin. Pinned to real std (brittle by design). `sub` is a oper
    // aliased in parity from subtraction.
    ctx.ok(&.{ "query", "whereis", "std/peano/parity.b4m", "sub" },
        \\sub
        \\  std/peano/parity.b4m:16:  oper sub = peano.sub
        \\  std/peano.b4m:1334:  oper sub = subtraction.sub
        \\  std/peano/subtraction.b4m:50:  oper sub(n: Nat, m: Nat) => Nat requires peano.lessOrEqual(m, n)  [origin]
        \\
    );

    // an import namespace resolves to the imported file as its origin.
    ctx.ok(&.{ "query", "whereis", "std/peano/parity.b4m", "peano" },
        \\peano
        \\  std/peano/parity.b4m:8:  theory peano <<< "std/peano.b4m"
        \\  std/peano.b4m  [origin: imported file]
        \\
    );

    // an unknown identifier: located error, exit 1
    ctx.fail(&.{ "query", "whereis", "std/peano.b4m", "noSuchName" },
        \\noSuchName
        \\  error: no declaration named 'noSuchName' in std/peano.b4m
        \\
    );

    // `query search <file> <query>`: fuzzy match over theorem/axiom names +
    // statements. Both "cancel"-named decls match; ranked, one-line sigs.
    ctx.ok(&.{ "query", "search", "tests/cases/cli/search_target.b4m", "cancel" },
        \\tests/cases/cli/search_target.b4m:13:  axiom cancelAxiom: forall c, a, b: Nat; add(c, a) = add(c, b) -> a = b
        \\tests/cases/cli/search_target.b4m:19:  theorem addCancelLeft: forall c, a, b: Nat; add(c, a) = add(c, b) -> a = b
        \\
    );

    // no match: message + exit 1
    ctx.fail(&.{ "query", "search", "tests/cases/cli/search_target.b4m", "zzznope" }, "no fact matching 'zzznope'\n");

    // `query search <dir>` RECURSES. `sub/uses_base.b4m` appears only if the walk
    // descends — a single-level `iterate()` saw just the top-level files, which made
    // `query search std <term>` blind to `std/group/`, `std/permutation/`, … (most of the
    // library) while the same term found hits in those subdirectories directly. GUIDE
    // advertises "every `.b4m` under it — corpus discovery", so that scope was the one
    // scope that could not see the corpus.
    ctx.ok(&.{ "query", "search", "tests/cases/cli/directory-mode/ok", "even" },
        \\tests/cases/cli/directory-mode/ok/base.b4m:5:  axiom zeroEven: even(ZERO)
        \\tests/cases/cli/directory-mode/ok/base.b4m:10:  theorem zeroIsEven: even(ZERO)
        \\tests/cases/cli/directory-mode/ok/sub/uses_base.b4m:10:  theorem stillEven: even(ZERO)
        \\
    );

    // `query cites` counts A DEFINITION BLOCK'S OBLIGATIONS as citations. An implicit `oper`'s
    // `existence:`/`uniqueness:` theorems are named by the DECLARATION and by no proof step, so
    // a walk over steps alone calls them uncited — the one reading under which deleting the
    // fact looks safe and breaks the definition resting on it. (It reported 37 such names
    // across std.) The parse must carry the obligation NAMES without an interner, which is how
    // every query parses.
    ctx.ok(&.{ "query", "cites", "tests/cases/cli/cites_definition.b4m", "tests/cases/cli" },
        \\aZeroSumExists:
        \\  tests/cases/cli/cites_definition.b4m:46 definition theZeroSum:@existence
        \\
        \\aZeroSumIsUnique:
        \\  tests/cases/cli/cites_definition.b4m:47 definition theZeroSum:@uniqueness
        \\
    );

    // A GUARDED MODEL'S `:` MAP CITES TOO. A const nominates the ground facts witnessing its
    // membership in the cut (`src.C: TGT(fact…)`) and an operation the closure facts preserving
    // it (`src.op: F -| fact…`). Both are citations in the same sense `<-` is — the model does
    // not type-check without them — and counting only `<-` called 12 load-bearing std facts
    // uncited, `std/real/affine-group.b4m`'s `starClosed` among them.
    ctx.ok(&.{ "query", "cites", "tests/cases/cli/cites_model_nomination.b4m", "tests/cases/cli" },
        \\combineZedLeftGuarded:
        \\  tests/cases/cli/cites_model_nomination.b4m:47 model Guarded source.opUnitLeft
        \\
        \\zedIsGood:
        \\  tests/cases/cli/cites_model_nomination.b4m:32 theorem theBaseIsGood:@conclusion
        \\
        \\combineStaysGood:
        \\  tests/cases/cli/cites_model_nomination.b4m:40 theorem combiningStaysGood:@conclusion
        \\
        \\theBaseIsGood:
        \\  tests/cases/cli/cites_model_nomination.b4m:45 model Guarded source.UNIT
        \\
        \\combiningStaysGood:
        \\  tests/cases/cli/cites_model_nomination.b4m:46 model Guarded source.op
        \\
    );

    // A DIRECTORY TARGET AND THE CITER SCOPE ARE INDEPENDENT. Asking "which of `sub/`'s
    // exports does nothing cite" must search the WIDER `ok/` for citers while still asking
    // only about `sub/` — so `base.b4m`'s own export is not a target here, even though the
    // scope walk reads that file in order to find citers in it. Conflating the two is what
    // made `query cites std .` report `tests/` fixtures as std hygiene findings.
    ctx.ok(
        &.{ "query", "cites", "tests/cases/cli/directory-mode/ok/sub", "tests/cases/cli/directory-mode/ok" },
        \\tests/cases/cli/directory-mode/ok/sub/uses_base.b4m:stillEven: (uncited)
        \\
    );

    // the same walk, targeted at the PARENT: now `base.b4m`'s export IS a target, and its
    // citer is the file one level down — the citer scope reaching into `sub/` is what the
    // directory form has always done.
    ctx.ok(
        &.{ "query", "cites", "tests/cases/cli/directory-mode/ok/base.b4m", "tests/cases/cli/directory-mode/ok" },
        \\zeroEven:
        \\  tests/cases/cli/directory-mode/ok/base.b4m:14 theorem zeroIsEven:@conclusion
        \\
        \\zeroIsEven:
        \\  tests/cases/cli/directory-mode/ok/sub/uses_base.b4m:14 theorem stillEven:@conclusion
        \\
    );

    // A CROSS-FILE CITATION COUNTS, from another directory. (A qualified ref, as in
    // `using model(M) ns.thm`, lexes the dotted name as ONE token, so matching a ref's raw
    // spelling against a target held under its bare name would find nothing.)
    ctx.ok(
        &.{ "query", "cites", "tests/cases/cli/qualified-cite/base.b4m", "tests/cases/cli/qualified-cite" },
        \\zeroEven:
        \\  tests/cases/cli/qualified-cite/base.b4m:14 theorem zeroIsEven:@conclusion
        \\
        \\zeroIsEven:
        \\  tests/cases/cli/qualified-cite/sub/qualified_cite.b4m:16 theorem evenByQualifiedCite:@conclusion
        \\
    );

    // THE GRAMMAR COVERAGE TABLE. `tests/cases/cli/cites/` holds one provider export per position
    // of the grammar where a fact name can stand, each cited from a sibling file through exactly
    // that position, plus the shapes that must NOT count: a step labelled like an export, a
    // backticked mention in a comment, a same-named export in another file, and a `fact` alias
    // whose own citer must not be credited to the alias's target. Every line below was checked
    // by hand against the spec in cites.zig's header; a position the index stops reading shows
    // up here as its fact going `(uncited)`.
    ctx.ok(&.{ "query", "cites", "tests/cases/cli/cites", "tests/cases/cli/cites" },
        \\tests/cases/cli/cites/arith_provider.b4m:lessThanSucc:
        \\  tests/cases/cli/cites/arith_provider.b4m:20 theorem viaFallback:@conclusion
        \\
        \\tests/cases/cli/cites/arith_provider.b4m:viaFallback:
        \\  tests/cases/cli/cites/consumer.b4m:72 theorem fallbackForm:@conclusion
        \\
        \\tests/cases/cli/cites/consumer.b4m:aliasedComm (fact):
        \\  tests/cases/cli/cites/consumer.b4m:92 theorem aliasIsCited:@conclusion
        \\
        \\tests/cases/cli/cites/consumer.b4m:stepRefBare: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:stepRefQualified: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:instantiationForm: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:specializeHeadForm: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:fallbackForm: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:tacticArgsForm: (uncited)
        \\
        \\tests/cases/cli/cites/consumer.b4m:aliasIsCited: (uncited)
        \\
        \\tests/cases/cli/cites/consumer_of_sibling.b4m:siblingNameIsReached: (uncited)
        \\
        \\tests/cases/cli/cites/declaration_consumer.b4m:aChosenPartnerExists: (uncited)
        \\
        \\tests/cases/cli/cites/decoy.b4m:zedGood:
        \\  tests/cases/cli/cites/decoy.b4m:27 theorem theDecoyProvesNothingOfTheProvider:@zed-good
        \\
        \\tests/cases/cli/cites/decoy.b4m:theDecoyProvesNothingOfTheProvider: (uncited)
        \\
        \\tests/cases/cli/cites/obligations.b4m:nrepConsistent:
        \\  tests/cases/cli/cites/obligations.b4m:24 definition nrep:@consistency
        \\
        \\tests/cases/cli/cites/obligations.b4m:nrepCovers:
        \\  tests/cases/cli/cites/obligations.b4m:25 definition nrep:@totality
        \\
        \\tests/cases/cli/cites/obligations.b4m:nrepAtZero: (uncited)
        \\
        \\tests/cases/cli/cites/provider.b4m:combineZedLeft:
        \\  tests/cases/cli/cites/provider.b4m:52 theorem viaStepRefBare:@unit
        \\  tests/cases/cli/cites/provider.b4m:63 theorem viaStepRefQualified:@unit
        \\  tests/cases/cli/cites/provider.b4m:75 theorem viaInstantiation:@conclusion
        \\  tests/cases/cli/cites/provider.b4m:83 theorem viaSpecializeHead:@conclusion
        \\  tests/cases/cli/cites/provider.b4m:137 theorem viaModelDischargeRight:@unit-at-a
        \\  tests/cases/cli/cites/provider.b4m:154 theorem viaModelDischargeLeft:@unit
        \\  tests/cases/cli/cites/provider.b4m:183 theorem viaDefinitionExistence:@unit-at-a
        \\  tests/cases/cli/cites/provider.b4m:215 theorem viaDefinitionUniqueness:@unit-at-b
        \\  tests/cases/cli/cites/provider.b4m:218 theorem viaDefinitionUniqueness:@unit-at-c
        \\
        \\tests/cases/cli/cites/provider.b4m:combineAssoc:
        \\  tests/cases/cli/cites/provider.b4m:93 theorem viaTacticArgAssoc:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:combineComm:
        \\  tests/cases/cli/cites/provider.b4m:100 theorem viaTacticArgCommut:@conclusion
        \\  tests/cases/cli/cites/provider.b4m:116 theorem viaFactAlias:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:combineSwap:
        \\  tests/cases/cli/cites/provider.b4m:108 theorem viaTacticArgSwap:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:zedGood:
        \\  tests/cases/cli/cites/provider.b4m:125 theorem viaReexport:@conclusion
        \\  tests/cases/cli/cites/provider.b4m:165 theorem viaModelConstGuard:@conclusion
        \\  tests/cases/cli/cites/provider.b4m:250 theorem viaDecoy:@it-is-good
        \\  tests/cases/cli/cites/provider.b4m:262 theorem viaSiblingName:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:combineGood:
        \\  tests/cases/cli/cites/provider.b4m:173 theorem viaModelClosure:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaStepRefBare:
        \\  tests/cases/cli/cites/consumer.b4m:39 theorem stepRefBare:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaStepRefQualified:
        \\  tests/cases/cli/cites/consumer.b4m:47 theorem stepRefQualified:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaInstantiation:
        \\  tests/cases/cli/cites/consumer.b4m:55 theorem instantiationForm:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaSpecializeHead:
        \\  tests/cases/cli/cites/consumer.b4m:63 theorem specializeHeadForm:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaTacticArgAssoc:
        \\  tests/cases/cli/cites/consumer.b4m:82 theorem tacticArgsForm:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaTacticArgCommut:
        \\  tests/cases/cli/cites/consumer.b4m:82 theorem tacticArgsForm:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaTacticArgSwap:
        \\  tests/cases/cli/cites/consumer.b4m:82 theorem tacticArgsForm:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaFactAlias:
        \\  tests/cases/cli/cites/consumer.b4m:23 fact aliasedComm
        \\
        \\tests/cases/cli/cites/provider.b4m:viaReexport:
        \\  tests/cases/cli/cites/reexporter.b4m:7 fact reexported
        \\
        \\tests/cases/cli/cites/provider.b4m:viaModelDischargeRight:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:47 model GuardedModel source.opUnitLeft
        \\
        \\tests/cases/cli/cites/provider.b4m:viaModelDischargeLeft:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:48 model GuardedModel source.opUnitAtUnit
        \\
        \\tests/cases/cli/cites/provider.b4m:viaModelConstGuard:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:45 model GuardedModel source.UNIT
        \\
        \\tests/cases/cli/cites/provider.b4m:viaModelClosure:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:46 model GuardedModel source.op
        \\
        \\tests/cases/cli/cites/provider.b4m:viaDefinitionExistence:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:25 definition chosen:@existence
        \\  tests/cases/cli/cites/declaration_consumer.b4m:33 theorem aChosenPartnerExists:@conclusion
        \\
        \\tests/cases/cli/cites/provider.b4m:viaDefinitionUniqueness:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:26 definition chosen:@uniqueness
        \\
        \\tests/cases/cli/cites/provider.b4m:viaDecoy: (uncited)
        \\
        \\tests/cases/cli/cites/provider.b4m:viaSiblingName:
        \\  tests/cases/cli/cites/sibling_decoy_consumer.b4m:14 theorem providerNameIsReached:@conclusion
        \\
        \\tests/cases/cli/cites/reexporter.b4m:reexported (fact):
        \\  tests/cases/cli/cites/via_reexport.b4m:15 theorem zedIsGoodViaTheAlias:@conclusion
        \\
        \\tests/cases/cli/cites/sibling.b4m:zedGood:
        \\  tests/cases/cli/cites/sibling.b4m:17 theorem viaSiblingName:@conclusion
        \\
        \\tests/cases/cli/cites/sibling.b4m:viaSiblingName:
        \\  tests/cases/cli/cites/consumer_of_sibling.b4m:13 theorem siblingNameIsReached:@conclusion
        \\
        \\tests/cases/cli/cites/sibling_decoy_consumer.b4m:providerNameIsReached: (uncited)
        \\
        \\tests/cases/cli/cites/source_theory.b4m:opUnitLeft:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:47 model GuardedModel source.opUnitLeft
        \\  tests/cases/cli/cites/source_theory.b4m:17 theorem opUnitAtUnit:@unit
        \\
        \\tests/cases/cli/cites/source_theory.b4m:opUnitAtUnit:
        \\  tests/cases/cli/cites/declaration_consumer.b4m:48 model GuardedModel source.opUnitAtUnit
        \\
        \\tests/cases/cli/cites/termination_parse_only.b4m:theGroundingArgument:
        \\  tests/cases/cli/cites/termination_parse_only.b4m:31 theorem downIsGroundedOffZero:@conclusion
        \\
        \\tests/cases/cli/cites/termination_parse_only.b4m:downIsGroundedOffZero:
        \\  tests/cases/cli/cites/termination_parse_only.b4m:23 definition down:@termination
        \\
        \\tests/cases/cli/cites/via_reexport.b4m:zedIsGoodViaTheAlias: (uncited)
        \\
    );
}
