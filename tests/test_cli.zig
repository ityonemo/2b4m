//! Integration gates — command-line contract: usage, flags, error diagnostics, and the fmt --check exemplars, plus kernel-mechanic fixtures (macro, div guards, contradiction, forward refs, case/shadow rules).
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

    // No arguments -> usage on stderr, exit 1.
    const no_args = b.addRunArtifact(exe);
    no_args.has_side_effects = true;
    no_args.expectStdErrEqual(
        "usage: 2b4m check [--fast | --fast-only W… | --fast-except W…] [--draft] [--axioms] [--library] [--trace-facts] [--schema-repeats=<n>] [-j<n>] [--io-threads=<n>] [--sync-io] [--io-delay=<us>] <file.b4m | dir> [theorem]\n" ++
            "       2b4m fmt [--check] <file.b4m|.md>\n" ++
            "       2b4m index <file.b4m>\n" ++
            "       2b4m edit rename|prune|replace|insert-step|insert-block|new-fact …\n" ++
            "       2b4m debug accelerant <file> <line | theorem step-label> [--model <Name>]…\n" ++
            "       2b4m debug taint <file> [theorem]\n" ++
            "       2b4m debug model <file> [Name]\n" ++
            "       2b4m query outline <file.b4m> [theorem]\n" ++
            "       2b4m query claims <file.b4m> [theorem]\n" ++
            "       2b4m query fact <file.b4m> <name> [--sig]\n" ++
            "       2b4m query whereis <file.b4m> <identifier>\n" ++
            "       2b4m query search <file.b4m|dir> <query>\n" ++
            "       2b4m query uses <file.b4m> [theorem]\n" ++
            "       2b4m query instance <file.b4m> <hash> [theorem]\n",
    );
    no_args.expectExitCode(1);
    test_step.dependOn(&no_args.step);

    // fmt --check: the exemplars are canonically formatted. The `.md` entries
    // exercise the literate path (formatLiterate reflows the ```2b4m blocks and
    // leaves prose verbatim); the rest are plain `.b4m` sources.
    for ([_][]const u8{ "examples/peano.b4m", "examples/peano-pure.b4m", "examples/peano-imports.b4m", "examples/gauss.b4m", "examples/gauss-pure.b4m", "examples/euclid.b4m", "examples/euclid-compute.b4m", "examples/incorrect.b4m", "examples/sqrt2.b4m", "std/peano.b4m", "std/peano/ordering.b4m", "std/peano/subtraction.b4m", "std/peano/divides.b4m", "std/peano/parity.b4m", "std/group.b4m", "std/group/power.b4m", "std/group/sequence.b4m", "std/ring.b4m", "std/field.b4m", "std/field/ordering.b4m", "std/rational.b4m", "std/real.b4m", "std/complex.b4m", "std/set.b4m", "std/collection.b4m", "std/function.b4m", "std/function/invertible.b4m", "std/set/finite.b4m", "std/permutation.b4m", "std/permutation/sequence.b4m", "std/permutation/sequence/examples.b4m", "std/permutation/cycle.b4m", "std/permutation/orbit.b4m", "std/permutation/period.b4m", "std/permutation/orbit-cycle.b4m", "std/permutation/decomposition.b4m", "std/permutation/transpositions.b4m", "std/function/iterate.b4m", "std/integer.b4m", "std/integer/ordering.b4m", "std/integer/wellordering.b4m", "std/integer/divides.b4m", "std/function/sequence.b4m", "std/integer/sequence.b4m", "std/integer/product.b4m", "std/integer/sum.b4m", "std/primes.b4m", "std/integer/examples.b4m", "std/real/examples.b4m", "std/rational/examples.b4m", "std/function/sequence/examples.b4m", "std/collection/examples.b4m", "std/equivalence/examples.b4m", "std/function/examples.b4m", "std/complex/examples.b4m", "std/ring/examples.b4m", "std/field/examples.b4m", "std/peano/examples.b4m", "std/divisibility.b4m", "std/element.b4m", "std/relation.b4m", "std/equivalence.b4m", "aata/3.1-integers-mod-n.md", "aata/3.1-integers-mod-n-exercises.md", "aata/3.2-groups.md", "aata/3.2-groups-exercises.md", "aata/3.3-subgroups.md", "aata/3.3-subgroups-exercises.md", "aata/1.2.1-sets.md", "aata/1.2.1-sets-exercises.md", "aata/1.2.2-functions.md", "aata/1.2.2-functions-exercises.md", "aata/1.2.3-relations.md", "aata/1.2.3-relations-exercises.md", "aata/1.2.3-partitions.md", "aata/2.1-induction.md", "aata/2.1-induction-exercises.md", "aata/2.2-division-algorithm.md", "aata/2.2-division-algorithm-exercises.md", "aata/2.3-primes.md", "aata/2.3-primes-exercises.md", "tests/cases/syntax/kebab_label_ok.b4m", "tests/cases/fast/fast_specialize_head_root.b4m", "tests/cases/fast/fast_unknown_ref_bad.b4m", "tests/cases/fast/fast_alias_ref_ok.b4m", "tests/cases/sorts/guarded_sort_obligation_root.b4m", "tests/cases/syntax/nullary_pred_parens.b4m", "tests/cases/schema/schema_eta.b4m", "tests/cases/schema/schema_binary_param.b4m", "tests/cases/schema/schema_wellformed_ok.b4m", "tests/cases/schema/schema_wellformed_bad.b4m", "tests/cases/sorts/choice_description.b4m", "tests/cases/model/accel/model_accel_simplify.b4m", "tests/cases/model/accel/model_accel_assoc.b4m", "tests/cases/model/accel/model_accel_assoc_commut.b4m", "tests/cases/model/accel/model_accel_tautology.b4m", "tests/cases/model/accel/model_accel_polynomial.b4m", "tests/cases/model/accel/model_accel_arithmetic.b4m", "tests/cases/model/accel/model_accel_extensionality.b4m", "tests/cases/model/schema/model_schema_source.b4m", "tests/cases/model/schema/model_schema.b4m", "tests/cases/model/schema/model_schema_bad.b4m", "tests/cases/model/schema/model_schema_claim_bad.b4m", "tests/cases/kernel/case_split.b4m", "tests/cases/syntax/fix_sibling_reuse.b4m", "tests/cases/cli/outline.b4m", "tests/cases/cli/query_claims_schema.b4m", "tests/cases/model/model_obligation_arrow.b4m", "tests/cases/model/model_axiom_colon_bad.b4m", "tests/cases/model/model_symbol_arrow_bad.b4m", "tests/cases/model/definition/model_definition_source.b4m", "tests/cases/model/definition/model_definition_discharge.b4m", "tests/cases/model/definition/model_definition_bad.b4m", "tests/cases/model/definition/model_definition_arity_bad.b4m", "tests/cases/model/definition/model_definition_cite.b4m", "tests/cases/schema/schema_accelerant_polynomial.b4m", "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m", "tests/cases/tactics/arithmetic/arithmetic_fallback_specialize.b4m", "tests/cases/tactics/arithmetic/arithmetic_linear_equation_premise.b4m", "tests/cases/tactics/specialize/specialize_local.b4m", "tests/cases/tactics/specialize/specialize_local_bad.b4m", "tests/cases/syntax/binder_name_is_source_fixed.b4m", "tests/cases/schema/schema_arithmetic_fallback_bad.b4m", "tests/cases/schema/schema_arithmetic_param_bad.b4m", "tests/cases/tactics/assoc/assoc_commut_custom.b4m", "tests/cases/tactics/assoc/assoc_commut_args_bad.b4m", "tests/cases/tactics/assoc/assoc_commut_oracle.b4m", "tests/cases/tactics/polynomial/polynomial_oracle.b4m", "tests/cases/tactics/polynomial/polynomial_neg.b4m", "tests/cases/tactics/polynomial/polynomial_inverse.b4m", "tests/cases/tactics/polynomial/polynomial_coeff.b4m", "tests/cases/tactics/polynomial/polynomial_coeff_bad.b4m", "tests/cases/tactics/polynomial/polynomial_field.b4m", "tests/cases/cli/search_target.b4m", "tests/cases/tactics/assoc/assoc.b4m", "tests/cases/tactics/assoc/assoc_bad.b4m", "tests/cases/tactics/assoc/assoc_missing_arg.b4m", "tests/cases/tactics/assoc/assoc_oracle.b4m", "tests/cases/syntax/axiom_as_step_bad.b4m", "tests/cases/cli/single_theorem.b4m", "tests/cases/cli/axioms_report.b4m", "tests/cases/cli/integer_seq_both_folds.b4m", "tests/cases/cli/directory-mode/ok/base.b4m", "tests/cases/cli/directory-mode/ok/sub/uses_base.b4m", "tests/cases/cli/directory-mode/ok/literate.md", "tests/cases/cli/directory-mode/broken/fine.b4m", "tests/cases/cli/directory-mode/broken/broken.b4m", "tests/cases/cli/directory-mode/unused-axiom/spare.b4m", "tests/cases/namespaces/import_axiom_taint/lib.b4m", "tests/cases/namespaces/import_axiom_taint/user.b4m" }) |path| {
        const fmt_check = b.addRunArtifact(exe);
        fmt_check.has_side_effects = true;
        fmt_check.setCwd(b.path("."));
        fmt_check.addArgs(&.{ "fmt", "--check", path });
        fmt_check.expectStdErrEqual("");
        fmt_check.expectExitCode(0);
        test_step.dependOn(&fmt_check.step);
    }

    // Nonexistent file -> clean diagnostic on stderr, exit 1.
    ctx.fail(&.{ "check", "nosuchfile.b4m" }, "error: cannot open 'nosuchfile.b4m': file not found\n");

    // Existing, valid file -> parses and checks with no diagnostics. It is
    // comments-only (no theorem declarations), so it has nothing to prove —
    // exit 0 (a file that proves zero theorems is a clean success).
    const ok = b.addRunArtifact(exe);
    ok.has_side_effects = true;
    ok.addArg("check");
    ok.addFileArg(b.path("tests/cases/cli/smoke.b4m"));
    ok.expectStdErrEqual("");
    ok.expectExitCode(0);
    test_step.dependOn(&ok.step);

    // Syntax error -> exact diagnostic with line:col on stderr, exit 1.
    // cwd pinned to build root so the relative path in the diagnostic is stable.
    ctx.fail(&.{ "check", "tests/cases/syntax/syntax_err.b4m" }, "tests/cases/syntax/syntax_err.b4m:4:11: error: expected ':', got 'forall'\n");

    // M2: full declaration surface elaborates cleanly. A decls-only file has no
    // theorem declarations, so it has nothing to prove — exit 0 (a file that
    // proves zero theorems is a clean success).
    const decls = b.addRunArtifact(exe);
    decls.has_side_effects = true;
    decls.setCwd(b.path("."));
    decls.addArgs(&.{ "check", "tests/cases/cli/pa_decls.b4m" });
    decls.expectStdErrEqual("");
    decls.expectExitCode(0);
    test_step.dependOn(&decls.step);

    // M2: sort errors are caught at elaboration with a precise location. A root-file AXIOM is
    // now elaborated for well-formedness too (its statement's guard/refined obligations are the
    // point — see div_nested), so the ill-typed `bad` axiom reports at its OWN site (7:17) in
    // addition to the theorem that also cites the shape (9:35). Both are genuine, at the right
    // locations; errors print sorted by source position.
    ctx.fail(&.{ "check", "tests/cases/sorts/sort_mismatch.b4m" },
        \\tests/cases/sorts/sort_mismatch.b4m:7:17: error: expected sort 'Nat', got 'Prop'
        \\tests/cases/sorts/sort_mismatch.b4m:12:35: error: expected sort 'Nat', got 'Prop'
        \\
    );
    // two sorts with one name, from different files: each is named with its file
    ctx.fail(&.{ "check", "tests/cases/sorts/same_named_sort/user_bad.b4m" }, "tests/cases/sorts/same_named_sort/user_bad.b4m:9:38: error: expected sort 'Fn' (from tests/cases/sorts/same_named_sort/source.b4m), got 'Fn' (from tests/cases/sorts/same_named_sort/user_bad.b4m)\n");

    // M3: proofs that must check
    ctx.okSilent(&.{ "check", "tests/cases/kernel/modus_ponens.b4m" });
    // DEFINITION BLOCKS: a pred/oper declaration carrying its defining clauses. Pins all
    // three forms — a predicate (one clause, cited bare), a multi-clause function (cited by
    // zero-indexed arm), and Erlang-style `when` guards — plus that the emitted axioms are
    // real, kernel-checked facts (the theorems instantiate them).
    ctx.okSilent(&.{ "check", "tests/cases/define/definition_blocks.b4m" });
    ctx.okSilent(&.{ "fmt", "--check", "tests/cases/define/definition_blocks.b4m" });
    // CLAUSE VARIABLES are settled by the elaborator: sort from USE (`x` in `member(x, …)` is
    // an Element, not the first param's Set), a DECLARED lower-case name is that global (the
    // quantifier dissolves), mixed-sort params each keep their own, unmentioned params are not
    // quantified. A variable filling no declared argument is diagnosed, not guessed.
    ctx.okSilent(&.{ "check", "tests/cases/define/definition_clause_variables.b4m" });
    ctx.okSilent(&.{ "fmt", "--check", "tests/cases/define/definition_clause_variables.b4m" });
    ctx.fail(&.{ "check", "tests/cases/define/definition_clause_uninferable_bad.b4m" },
        \\tests/cases/define/definition_clause_uninferable_bad.b4m:6:20: error: cannot infer the sort of 'y': it fills no argument of a declared symbol in this clause (declare it, or use it where its sort is determined)
        \\
    );
    // `--axioms` discloses a definition clause DIFFERENTLY from an assumption: a definition
    // introduces a symbol (doubting it is not coherent), an assumption constrains a
    // primitive, and only the second is something a reader should weigh. Reported under the
    // SYMBOL and its clause — never the mangled publication name.
    ctx.ok(&.{ "check", "tests/cases/define/definition_blocks.b4m", "--axioms" },
        \\OK: 29 declarations, 5 facts proved
        \\  — fully verified
        \\  — rests on 7 axiom(s):
        \\      pOfS  (tests/cases/define/definition_blocks.b4m:17)
        \\      sNotZero  (tests/cases/define/definition_blocks.b4m:19)
        \\      tInduction  (tests/cases/define/definition_blocks.b4m:21)
        \\      isZero (clause 0)  (tests/cases/define/definition_blocks.b4m:25)  — DEFINITION
        \\      add (clause 0)  (tests/cases/define/definition_blocks.b4m:34)  — DEFINITION
        \\      add (clause 1)  (tests/cases/define/definition_blocks.b4m:34)  — DEFINITION
        \\      addGrounded (clause 0)  (tests/cases/define/definition_blocks.b4m:37)  — DEFINITION
        \\
    );
    // a `definition f(…): clause` declaration: cited `by definition`, specialized through
    // `definition(f)`, paired by a model, listed as a DEFINITION; each misuse is refused.
    ctx.okSilent(&.{ "check", "tests/cases/definition/long-form/ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/long-form/model.b4m" });
    // `--fast` and strict both follow a forwarding alias to the definition it carries
    ctx.okSilent(&.{ "check", "tests/cases/definition/long-form/through-forward.b4m" });
    ctx.okSilent(&.{ "check", "--fast-only", "theory", "specialize", "tests/cases/definition/long-form/through-forward.b4m" });
    ctx.ok(&.{ "check", "--axioms", "tests/cases/definition/long-form/ok.b4m" },
        \\OK: 17 declarations, 3 facts proved
        \\  — fully verified
        \\  — rests on 4 axiom(s):
        \\      addZero  (tests/cases/definition/long-form/ok.b4m:15)
        \\      double (clause 0)  (tests/cases/definition/long-form/ok.b4m:16)  — DEFINITION
        \\      isZero (clause 0)  (tests/cases/definition/long-form/ok.b4m:17)  — DEFINITION
        \\      TWO (clause 0)  (tests/cases/definition/long-form/ok.b4m:18)  — DEFINITION
        \\
    );
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-undeclared.b4m" }, "tests/cases/definition/long-form/bad-undeclared.b4m:6:12: error: 'nope' is not a pred, oper or const declared in this file; a definition defines one\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-arity.b4m" }, "tests/cases/definition/long-form/bad-arity.b4m:6:12: error: 'double' is declared with 1 parameter(s); its definition's head binds 2\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-pattern.b4m" }, "tests/cases/definition/long-form/bad-pattern.b4m:6:19: error: 'ZERO' names a declared symbol; a definition's head binds a fresh variable for each parameter\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-unmentioned.b4m" }, "tests/cases/definition/long-form/bad-unmentioned.b4m:6:23: error: a definition of 'double' states what 'double' is, so its clause mentions 'double'\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-block-defined.b4m" }, "tests/cases/definition/long-form/bad-block-defined.b4m:6:12: error: 'add' is already defined in this file; a symbol has one definition\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-twice.b4m" }, "tests/cases/definition/long-form/bad-twice.b4m:7:12: error: 'double' is already defined in this file; a symbol has one definition\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-cite.b4m" }, "tests/cases/definition/long-form/bad-cite.b4m:9:4: error: step claims 'double(ZERO) = add(ZERO, ZERO)' but the axiom derives 'forall m: Nat; double(m) = add(m, m)'\ntests/cases/definition/long-form/bad-cite.b4m:9:57: error: a definition is cited with `[by definition double]`, not `cite`\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-implicit.b4m" }, "tests/cases/definition/long-form/bad-implicit.b4m:7:12: error: the definition of \x27bad\x27 is IMPLICIT (its clause characterizes `bad` rather than stating `bad = …`), so it must declare both `existence:` and `uniqueness:` after its clause\n");
    // `[by definition X]` on the clause AT ARGUMENTS: the arguments are read off the claim and the
    // guards met from scope; a claim that is no instance, or whose guard nothing states, is refused
    // with the form to write. It transfers through a guarded model.
    // a definition owes the guard of each guarded application in its clause
    ctx.okSilent(&.{ "check", "tests/cases/definition/guards/ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/guards/totality-under-requires.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/guards/bad-missing-guard.b4m" }, "tests/cases/definition/guards/bad-missing-guard.b4m:12:33: error: the definition of 'unguarded' owes 'pos(n)', which its clause does not state; state it as a `when` condition on the clause (or a `requires` on 'unguarded', which every caller then owes)\n");
    ctx.fail(&.{ "check", "tests/cases/definition/guards/bad-refined-argument.b4m" }, "tests/cases/definition/guards/bad-refined-argument.b4m:14:42: error: the definition of 'passesNat' owes 'pos(n)', which its clause does not state; state it as a `when` condition on the clause (or a `requires` on 'passesNat', which every caller then owes)\n");
    ctx.fail(&.{ "check", "tests/cases/definition/guards/bad-theorem-guard.b4m" }, "tests/cases/definition/guards/bad-theorem-guard.b4m:12:33: error: the definition of 'byTheorem' owes 'pos(sq(n))', which its clause does not state; state it as a `when` condition on the clause (or a `requires` on 'byTheorem', which every caller then owes)\n");
    ctx.okSilent(&.{ "check", "tests/cases/definition/instance/ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/instance/guard-step-at-constant.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/instance/model-target.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/instance/bad-not-an-instance.b4m" }, "tests/cases/definition/instance/bad-not-an-instance.b4m:12:20: error: step claims '(isZero(ZERO) -> succ(ZERO) = ZERO) and (succ(ZERO) = ZERO -> isZero(ZERO))', which is neither clause 0 of 'isZero' nor that clause at arguments; the clause is 'forall n: Nat; (isZero(n) -> n = ZERO) and (n = ZERO -> isZero(n))' (write it as stated, or with a term in place of each parameter)\n");
    ctx.fail(&.{ "check", "tests/cases/definition/instance/bad-guard-unmet.b4m" }, "tests/cases/definition/instance/bad-guard-unmet.b4m:17:27: error: clause 1 of 'clamp' at these arguments holds under 'not pos(n)', which no step in scope states; state it before this step, or claim '(not pos(n)) -> clamp(n) = ZERO'\n");
    ctx.okSilent(&.{ "check", "tests/cases/definition/long-form/implicit.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-implicit-wrong-obligation.b4m" }, "tests/cases/definition/long-form/bad-implicit-wrong-obligation.b4m:11:14: error: step claims 'exists v: Real; v != v' but the axiom derives 'ZERO = ZERO'\ntests/cases/definition/long-form/bad-implicit-wrong-obligation.b4m:12:15: error: step claims 'forall v: Real; forall w: Real; v != v -> w != w -> v = w' but the axiom derives 'ZERO = ZERO'\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-explicit-sections.b4m" }, "tests/cases/definition/long-form/bad-explicit-sections.b4m:9:12: error: \x27double\x27 is defined explicitly, so it owes no `existence:` or `uniqueness:`\n");
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-implicit-pred.b4m" }, "tests/cases/definition/long-form/bad-implicit-pred.b4m:8:12: error: a predicate is defined explicitly, `isZero(m) iff …`\n");
    ctx.okSilent(&.{ "check", "tests/cases/definition/const/ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/const/implicit.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/const/bad-recursive.b4m" }, "tests/cases/definition/const/bad-recursive.b4m:12:14: error: \x27C\x27 appears in its own definition beyond the head; a const cannot recurse\n");
    ctx.okSilent(&.{ "check", "tests/cases/definition/short/ok.b4m" });
    ctx.okSilent(&.{ "fmt", "--check", "tests/cases/definition/short/ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-recursive.b4m" }, "tests/cases/definition/short/bad-recursive.b4m:5:6: error: \x27odd\x27 appears in its own definition; a recursive definition needs a block with `termination:`\n");
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-free-name.b4m" }, "tests/cases/definition/short/bad-free-name.b4m:5:31: error: \x27other\x27 is neither a parameter of \x27lonely\x27 nor declared above it\n");
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-arm.b4m" }, "tests/cases/definition/short/bad-arm.b4m:7:11: error: each arm of predicate \x27wraps\x27 reads `wraps(…) iff …`; anything else is written as a `definition`\n");
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-one-arm-block.b4m" }, "tests/cases/definition/short/bad-one-arm-block.b4m:7:6: error: a one-arm predicate is written `pred isBase(…) iff …`; a block is for several arms or a recursive one (--draft relaxes this)\n");
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/definition/short/bad-one-arm-block.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/short/multi-arm.b4m" });
    // the same short form on an `oper` (`= body` after the result sort) and a `const`
    ctx.okSilent(&.{ "check", "tests/cases/definition/short/oper-const-ok.b4m" });
    ctx.okSilent(&.{ "fmt", "--check", "tests/cases/definition/short/oper-const-ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-recursive-oper.b4m" }, "tests/cases/definition/short/bad-recursive-oper.b4m:5:6: error: \x27again\x27 appears in its own definition; a recursive definition needs a block with `termination:`\n");
    ctx.okSilent(&.{ "check", "tests/cases/definition/short/model-carrier.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/short/bad-one-arm-oper-block.b4m" }, "tests/cases/definition/short/bad-one-arm-oper-block.b4m:9:6: error: a one-arm operation is written `oper doubled(…) => … = …`; a block is for several arms, a recursive one, an implicit clause or a `requires` guard (--draft relaxes this)\ntests/cases/definition/short/bad-one-arm-oper-block.b4m:12:7: error: a one-arm const is written `const DOUBLE_BASE: … = …`; a block is for an implicit clause (--draft relaxes this)\n");
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/definition/short/bad-one-arm-oper-block.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/long-form/bad-recursive.b4m" }, "tests/cases/definition/long-form/bad-recursive.b4m:7:12: error: \x27grow\x27 appears in its own definition beyond the head; a recursive definition needs a definition block, which declares `termination:`\n");
    ctx.okSilent(&.{ "check", "tests/cases/kernel/imp_chain.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/kernel/forall_swap.b4m" });

    // M3: broken siblings with exact diagnostics
    ctx.fail(&.{ "check", "tests/cases/kernel/modus_ponens_bad.b4m" }, "tests/cases/kernel/modus_ponens_bad.b4m:20:22: error: modus_ponens expects an implication, got 'p()'\n");

    // citing an axiom where a proof STEP is required: the diagnostic must
    // point at the fix (materialize it as a step first), not report a bare
    // "unknown reference".
    ctx.fail(&.{ "check", "tests/cases/syntax/axiom_as_step_bad.b4m" }, "tests/cases/syntax/axiom_as_step_bad.b4m:21:21: error: 'pall' is a fact, not a proof step; introduce it as a step first with `[by cite pall]`, then reference that step\n");

    // one error at the step; the abandoned theorem's `intheory` promise does not cascade
    ctx.fail(&.{ "check", "tests/cases/syntax/step_with_its_own_proof_bad.b4m" }, "tests/cases/syntax/step_with_its_own_proof_bad.b4m:18:5: error: a step cannot carry its own proof; state it as a top-level `lemma` and cite it\n");
    ctx.fail(&.{ "check", "tests/cases/syntax/fix_shadow_bad.b4m" }, "tests/cases/syntax/fix_shadow_bad.b4m:14:13: error: 'a' shadows an enclosing variable; choose a fresh name\n");

    // M6: --help
    const help = b.addRunArtifact(exe);
    help.has_side_effects = true;
    help.addArg("--help");
    help.expectExitCode(0);
    test_step.dependOn(&help.step);

    // M4: ill-sorted schema argument dies at the use site
    ctx.fail(&.{ "check", "tests/cases/kernel/induction_bad_sort.b4m" }, "tests/cases/kernel/induction_bad_sort.b4m:17:51: error: expected sort 'Prop', got 'Nat'\n");

    // proof-carrying schema `zeroLike(t): t = ZERO` whose body only survives the t := ZERO
    // instance. A schema NEED NOT be a true universal (a narrow one is bad form, not wrong, #93);
    // there is NO decl-time check. Soundness is the PER-INSTANCE proof: the bad instantiation
    // `zeroLike(succ ZERO)` is proved and FAILS at the body's reflexivity step (`succ(ZERO)=ZERO`).
    // `instantiation` is NOT admit-trustable, so `--fast` behaves IDENTICALLY to strict here (the
    // bad instance is always proved — admitting it shape-only would be unsound).
    ctx.fail(&.{ "check", "tests/cases/schema/schema_per_instance.b4m" },
        \\tests/cases/schema/schema_per_instance.b4m:15:4: error: reflexivity requires a claim of the form 't = t', got 'succ(ZERO) = ZERO'
        \\
    );
    ctx.fail(&.{ "check", "--fast", "tests/cases/schema/schema_per_instance.b4m" },
        \\tests/cases/schema/schema_per_instance.b4m:15:4: error: reflexivity requires a claim of the form 't = t', got 'succ(ZERO) = ZERO'
        \\
    );

    // forward label references: a step may cite a later-defined label
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/forward_ref.b4m" });

    // mutually-citing steps form a justification cycle, reported by name
    ctx.fail(&.{ "check", "tests/cases/namespaces/forward_ref_cycle.b4m" }, "tests/cases/namespaces/forward_ref_cycle.b4m:13:4: error: cyclic justification: a -> b -> a\n");

    // a self-instantiating schema is a named cycle, not a blunt depth cap. The
    // strict declaration-time opaque check catches it first (its body instantiates
    // itself); the later real instantiation site reports it again.
    ctx.fail(&.{ "check", "tests/cases/schema/schema_cycle.b4m" },
        \\tests/cases/schema/schema_cycle.b4m:15:26: error: cyclic schema instantiation of 'loopy'
        \\
    );

    // two schemas instantiating each other: the instance in progress up the chain is a cycle,
    // so the pair fails rather than stalling, and nothing resting on it passes
    ctx.fail(&.{ "check", "tests/cases/schema/schema_mutual_cycle_bad.b4m" }, "tests/cases/schema/schema_mutual_cycle_bad.b4m:22:26: error: cyclic schema instantiation of 'ping'\n");
    // a schema instantiating itself at a growing argument: cut off at the repeat limit, both
    // at a given limit and at the default, rather than running out of memory
    ctx.fail(&.{ "check", "--schema-repeats=50", "tests/cases/schema/schema_growing_bad.b4m" }, "tests/cases/schema/schema_growing_bad.b4m:14:26: error: schema 'grows' would appear 51 times in one chain of instances, past the limit of 50 (`--schema-repeats`); a schema's proof is the same at every instance, so a schema that instantiates itself never finishes\n");
    ctx.fail(&.{ "check", "tests/cases/schema/schema_growing_bad.b4m" }, "tests/cases/schema/schema_growing_bad.b4m:14:26: error: schema 'grows' would appear 1001 times in one chain of instances, past the limit of 1000 (`--schema-repeats`); a schema's proof is the same at every instance, so a schema that instantiates itself never finishes\n");
    ctx.fail(&.{ "check", "--schema-repeats=0", "tests/cases/schema/schema_growing_bad.b4m" }, "error: --schema-repeats needs at least 1 (every schema appears once in its own chain)\n");

    // a deep but terminating instantiation chain (10 distinct schemas) is
    // accepted — the old inst_depth cap wrongly rejected it
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_deep_ok.b4m" });

    // kebab-case is rejected in a declaration-name position (parser)
    ctx.fail(&.{ "check", "tests/cases/syntax/kebab_decl_bad.b4m" }, "tests/cases/syntax/kebab_decl_bad.b4m:6:6: error: expected 'identifier', got 'foo-bar'\n");

    // kebab-case IS allowed for proof labels and [by ...] references
    ctx.okSilent(&.{ "check", "tests/cases/syntax/kebab_label_ok.b4m" });

    // eta-sugar: a schema Nat->Prop param accepts a bare predicate name
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_eta.b4m" });

    // `--fast` must never report an error strict does not. A step consumed ONLY as a
    // `specialize` HEAD (carried in the claim's `schema`, not `refs`) is a use-all-facts
    // root the admit path has to seed, or an admitted accelerant leaves it looking dead.
    ctx.okSilent(&.{ "check", "tests/cases/fast/fast_specialize_head_root.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/fast_specialize_head_root.b4m" });

    // ... and a step discharging a GUARDED-SORT obligation is found by `requireKnown`'s
    // search only while strict builds the certificate; an admitted step contributes no such
    // edge. The use-all-facts lint therefore runs only on a proof with no admitted step —
    // under `--fast` it could only false-positive. Gated BOTH ways.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/guarded_sort_obligation_root.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/sorts/guarded_sort_obligation_root.b4m" });

    // ... and the OTHER direction of the same invariant: `--fast` must never ACCEPT what
    // strict rejects. An admitted accelerant builds no certificate, so nothing re-checks its
    // refs; the admit path walks them only to seed use-all-facts roots, and that walk used to
    // skip every name that did not resolve to a local step. A ref naming neither a local step
    // nor a global fact is a typo, so skipping it let `--fast` pass a proof strict rejects.
    // Both modes must reject; the wording differs, so assert each.
    ctx.fail(&.{ "check", "tests/cases/fast/fast_unknown_ref_bad.b4m" }, "tests/cases/fast/fast_unknown_ref_bad.b4m:52:27: error: reference not found: 'p-holds-everywhere'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/fast/fast_unknown_ref_bad.b4m" }, "tests/cases/fast/fast_unknown_ref_bad.b4m:52:27: error: unknown reference 'p-holds-everywhere'\n");

    // the QUALIFIED twin of the above, and a second escape on the same walk: a `ns.`-qualified
    // name is never a local step, so `seedAndCheckLocalRoot` returned on sight of a qualifier
    // and nothing resolved it at all. `--fast` printed "fully verified" where strict reported
    // "reference not found". The fix needs BOTH halves: `demandQualifiedCiteFiles` parses the
    // cited file in the trusted read pass (without it `Context.fileOf` is null in the process
    // pass and every valid cross-file qualified citation in std becomes a false positive), and
    // the check is then existence-only — NOT `.proven`, since under `--fast` the cited fact's
    // own proof may not have run.
    ctx.fail(&.{ "check", "tests/cases/fast/fast_qualified_ref_rejected.b4m" }, "tests/cases/fast/fast_qualified_ref_rejected.b4m:33:23: error: reference not found: 'thereIsNoSuchTheorem'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/fast/fast_qualified_ref_rejected.b4m" }, "tests/cases/fast/fast_qualified_ref_rejected.b4m:33:23: error: unknown reference 'peano.thereIsNoSuchTheorem'\n");

    // the other direction: `--fast` must not REJECT what strict ACCEPTS. An aliased lemma
    // (`fact X = ns.y`) cited by its bare name is the ordinary way a file names an imported
    // fact; `namesAFact` used to omit `.fact` and so treated every alias as a typo.
    ctx.okSilent(&.{ "check", "tests/cases/fast/fast_alias_ref_ok.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/fast_alias_ref_ok.b4m" });

    // ... and the cited fact may be a re-export ALIAS, whose statement lives in the ORIGIN's
    // file: admission has to follow the chain (strict does, via factAlias), and the read pass
    // has to settle every demand that elaborating the origin's formula raises.
    ctx.okSilent(&.{ "check", "tests/cases/fast/import_alias/user.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/import_alias/user.b4m" });
    // `--fast` reads a cited statement as strict does, inside a model transfer too: a schema
    // through a re-export, a `theory(…)` step, and a spelling the model discharges.
    ctx.okSilent(&.{ "check", "tests/cases/fast/transfer/user.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/transfer/user.b4m" });
    ctx.okSilent(&.{ "check", "--fast-except", "model", "tests/cases/fast/transfer/user.b4m" });

    // a PREDICATE always writes its parens, a nullary one included: one spelling in all
    // four positions (declaration, formula use, schema parameter, schema argument). The
    // nullary OPER stays bare — its zero-arity form is `const`.
    ctx.okSilent(&.{ "check", "tests/cases/syntax/nullary_pred_parens.b4m" });
    ctx.fail(&.{ "check", "tests/cases/syntax/nullary_pred_bare_bad.b4m" }, "tests/cases/syntax/nullary_pred_bare_bad.b4m:14:1: error: a predicate writes its parameter list — a zero-argument predicate is 'name()', not a bare name\n");

    // N-ary schema params: a RELATIONAL (2-arg) `Element -> Element -> Prop` param,
    // instantiated by a bare binary predicate (eta) and a 2-binder lambda, applied
    // to two args in the body (each application beta-reduces both binders).
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_binary_param.b4m" });

    // definite description (the tame ι) as an axiom-schema over a relational param:
    // a proven total+single-valued graph is realized by a function (`exists g`).
    ctx.okSilent(&.{ "check", "tests/cases/sorts/choice_description.b4m" });

    // the `case` construct: a 3-way disjunction split checks with every step kernel-checked
    ctx.okSilent(&.{ "check", "tests/cases/kernel/case_split.b4m" });

    // a `case` arm assuming the wrong disjunct is a located error
    ctx.fail(&.{ "check", "tests/cases/kernel/case_bad_arm.b4m" }, "tests/cases/kernel/case_bad_arm.b4m:22:8: error: common_conclusion: subproof must assume 'p(Z)'\n");

    // apply_at at several arguments emits the chain in one written step
    ctx.okSilent(&.{ "check", "tests/cases/kernel/forall_elim_multi.b4m" });

    // no-shadowing rule: disjoint sibling subproofs may reuse a fix var
    ctx.okSilent(&.{ "check", "tests/cases/syntax/fix_sibling_reuse.b4m" });

    // no-shadowing rule for labels: an inner label shadowing an enclosing
    // one is an error (disjoint sibling reuse stays fine)
    ctx.fail(&.{ "check", "tests/cases/syntax/label_shadow_bad.b4m" }, "tests/cases/syntax/label_shadow_bad.b4m:20:8: error: label 'base' shadows an enclosing label; choose a fresh name\n");

    // the forward manifest is checked: promised theorems must exist
    ctx.fail(&.{ "check", "tests/cases/namespaces/forward_bad.b4m" },
        \\tests/cases/namespaces/forward_bad.b4m:3:10: error: forwarded theorem 'missingTheorem' is never defined
        \\tests/cases/namespaces/forward_bad.b4m:4:10: error: 'onlyAxiom' is forwarded as a theorem but defined as an axiom
        \\
    );

    // `macro` abbreviations expand transparently; certificates unaffected
    ctx.okSilent(&.{ "check", "tests/cases/define/define.b4m" });

    // `macro` expansion is CAPTURE-AVOIDING: a nested macro call whose inner
    // formal name collides with an outer macro's argument must not capture it
    // (`outer(n, x)` = `mul(n, x)`, NOT `mul(x, x)`).
    ctx.okSilent(&.{ "check", "tests/cases/define/define_no_capture.b4m" });

    // a PARAMETERIZED, Prop-valued `macro` — a transparent (macro) predicate.
    // `even(n)` expands to its body at elaboration (the kernel never sees `even`),
    // so a proof that needs the body gets it for free — no unfold/cite step.
    ctx.okSilent(&.{ "check", "tests/cases/define/define_pred.b4m" });

    // a `macro` pred is ACCEPTED as a `where` guard: the sort decl's walk EXPANDS it
    // (macro lifecycle) into an anonymous guard TERM qualifier. Both the named-sort
    // `sort H = G where D` site (a `fix x: H` carries the expanded guard) …
    ctx.okSilent(&.{ "check", "tests/cases/define/define_where_guard.b4m" });

    // … and the anonymous inline-`where` site (`x: G where D` in a binder), which the
    // expansion pass desugars to `forall x: G; D(x) -> …` with the call expanded.
    ctx.okSilent(&.{ "check", "tests/cases/define/define_where_guard_inline.b4m" });

    // defines share the declaration namespace
    ctx.fail(&.{ "check", "tests/cases/define/define_bad.b4m" }, "tests/cases/define/define_bad.b4m:5:7: error: duplicate declaration of 'TWO'\n");

    // a macro's PARAMS TAKE NO SORT: a macro is a macro whose args arrive already
    // elaborated, so the body's own elaboration types every use of them — a declared param
    // sort is a second, redundant source that can only agree or spuriously disagree. A parse
    // error, so --draft does not relax it.
    ctx.fail(&.{ "check", "tests/cases/define/define_param_sort_bad.b4m" }, "tests/cases/define/define_param_sort_bad.b4m:7:15: error: macro parameters take no sort — a macro's sorts are inferred from its body\n");

    // a macro that ONLY FORWARDS another symbol (`macro below(a, b) = lessThan(a, b)`, or
    // `macro NOUGHT = ZERO`) is an alias written as a macro: a parse error naming the alias form,
    // whatever the target is (local or imported, a declared symbol or a macro). A reordered,
    // partial or repeated argument list is a genuine macro, and an alias reaches a macro.
    ctx.fail(&.{ "check", "tests/cases/define/forward/bad.b4m" }, "tests/cases/define/forward/bad.b4m:10:7: error: macro 'below' only forwards 'lessThan'; write the alias `pred below = lessThan` (the keyword is that of what 'lessThan' is: `pred`, `oper` or `const`; --draft relaxes this)\n" ++
        "tests/cases/define/forward/bad.b4m:11:7: error: macro 'NOUGHT' only forwards 'ZERO'; write the alias `const NOUGHT = ZERO` (the keyword is that of what 'ZERO' is: `pred`, `oper` or `const`; --draft relaxes this)\n" ++
        "tests/cases/define/forward/bad.b4m:12:7: error: macro 'huge' only forwards 'source.huge'; write the alias `pred huge = source.huge` (the keyword is that of what 'source.huge' is: `pred`, `oper` or `const`; --draft relaxes this)\n" ++
        "tests/cases/define/forward/bad.b4m:13:7: error: macro 'alsoHuge' only forwards 'source.huge'; write the alias `const alsoHuge = source.huge` (the keyword is that of what 'source.huge' is: `pred`, `oper` or `const`; --draft relaxes this)\n");
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/define/forward/bad.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/define/forward/ok.b4m" });
    // `define` is not a keyword: the parser names `macro` instead.
    ctx.fail(&.{ "check", "tests/cases/define/define_keyword_bad.b4m" }, "tests/cases/define/define_keyword_bad.b4m:4:1: error: 'define' is not a keyword; declare a transparent abbreviation with `macro`\n");
    ctx.okSilent(&.{ "check", "tests/cases/define/define_forward_permuted_ok.b4m" });

    // a macro whose body calls an ALIAS to a REMOTE macro: expanding the outer macro
    // resolves the callee in the outer macro's home file, where it is an alias, and
    // following that alias needs the alias's own import fetched. While that demand is
    // outstanding the pass must report PENDING (suspend + retry), not fall through and
    // demand the name as an IDENTIFIER — a macro is never one, so the demand would hit
    // FetchTask's misuse arm against another file's offsets (it crashed, pre-fix).
    ctx.okSilent(&.{ "check", "tests/cases/define/define_alias_nested.b4m" });

    // the same PENDING window at a binder GUARD: an inline `where` whose guard aliases a
    // remote define, inside another macro's body. A pending guard must be left as written
    // (the pass re-runs), never symbolized — symbolizing demands a macro as an identifier.
    ctx.okSilent(&.{ "check", "tests/cases/define/define_guard_nested.b4m" });

    // ALIAS-COLLAPSE (Foundation C): an IDENT alias (sort/const/oper/pred) binds to the
    // target's origin Index, so a local proof matches a source axiom cited across the alias
    // boundary (the collapsed sorts are one Index — no mismatch).
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/alias_ident.b4m" });
    // a FACT alias re-exports a proven fact by origin; citing the local name resolves to it.
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/alias_fact.b4m" });

    // `specialize THM(args) hyps…` applies a forall-theorem (∀-elim + modus_ponens
    // chain, emitted + kernel-checked) in one step. Positive: single/multi-arg,
    // multi-hyp, no-hyp all check strict.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/specialize/specialize.b4m" });
    // args + hyps interleave by formula structure (the guarded-induction shape
    // `forall k; guard(k) -> forall s,t; …` applied in one step).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/specialize/specialize_interleave.b4m" });
    // the head may be a LOCAL STEP LABEL (a `forall`-shaped assumed/derived fact),
    // not only a declared theorem/axiom — applied with no cite step + no taint.
    // A PROOF BINDER'S NAME IS KEYED TO ITS SOURCE SITE, not the mint counter. Both theorems
    // instantiate one schema at a `fix`-bound eigenvar, and the second has a binder-minting
    // block above its `fix` — which under the old `freshNamed` scheme renamed that eigenvar
    // (measured `a#2` vs `a#4`), changing the instance's address and proving one fact twice.
    // This fixture guards the eigenvar-argument path, which BOTH reverted attempts at the fix
    // broke (std/group/subgroup.b4m, std/set/finite.b4m). The
    // naming invariant itself is pinned by the `freshNamedAt` unit test in Prove.zig, since a
    // `.b4m` file cannot observe a hash.
    ctx.okSilent(&.{ "check", "tests/cases/syntax/binder_name_is_source_fixed.b4m" });

    ctx.okSilent(&.{ "check", "tests/cases/tactics/specialize/specialize_local.b4m" });
    // …but a local head whose formula is NOT universally quantified is rejected
    // with the same "not universally quantified" diagnostic (now via a step head).
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_local_bad.b4m" }, "tests/cases/tactics/specialize/specialize_local_bad.b4m:26:16: error: specialize: head is not universally quantified enough for 1 argument(s)\n");
    // a step among the TERM arguments, and a term among the REFERENCES: each error names the
    // slip, in both modes
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_step_in_terms_bad.b4m" }, "tests/cases/tactics/specialize/specialize_step_in_terms_bad.b4m:20:32: error: 'p-at-zero' is a step label, not a term; cite a step in the reference list, after the parenthesized terms\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/specialize/specialize_step_in_terms_bad.b4m" }, "tests/cases/tactics/specialize/specialize_step_in_terms_bad.b4m:20:32: error: 'p-at-zero' is a step label, not a term; cite a step in the reference list, after the parenthesized terms\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_term_in_refs_bad.b4m" }, "tests/cases/tactics/specialize/specialize_term_in_refs_bad.b4m:20:26: error: 'ZERO' names a symbol, not an axiom or theorem; a term argument goes inside the parentheses after the cited name, as in `specialize law(ZERO)`\n");
    ctx.failContains(&.{ "check", "--fast", "tests/cases/tactics/specialize/specialize_term_in_refs_bad.b4m" }, "'ZERO' names a symbol, not an axiom or theorem; a term argument goes inside the parentheses");

    // `chain`: prove A = Z from cited equations used in any direction +
    // congruence (union-find + BFS, emits a rewrite/symmetry certificate).
    // Positive (transitivity, congruence, combined); negative (no path).
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/chain.b4m" });
    ctx.fail(&.{ "check", "tests/cases/tactics/chain/chain_bad.b4m" }, "tests/cases/tactics/chain/chain_bad.b4m:19:12: error: chain: cannot connect 'a' to 'z' from the cited equations\n");
    // over-args (∀ prefix exhausted), extra hyp with no antecedent, and a schema
    // (redirect to instantiate) each fail cleanly.
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_overargs_bad.b4m" }, "tests/cases/tactics/specialize/specialize_overargs_bad.b4m:13:12: error: specialize: head is not universally quantified enough for 2 argument(s)\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_nohyp_bad.b4m" }, "tests/cases/tactics/specialize/specialize_nohyp_bad.b4m:20:39: error: schema instance 'p(ZERO)' has no antecedent left for this premise\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/specialize/specialize_schema_bad.b4m" }, "tests/cases/tactics/specialize/specialize_schema_bad.b4m:13:23: error: 'sch' is a schema; use `[using instantiation sch(...)]`, not a fact citation\n");

    // the outline fixture is itself a valid proof
    ctx.okSilent(&.{ "check", "tests/cases/cli/outline.b4m" });

    // the search fixture is itself a valid proof
    ctx.okSilent(&.{ "check", "tests/cases/cli/search_target.b4m" });

    // an error in an embedded proof maps to the .md's OWN line number
    // (prose-masking preserves line offsets).
    ctx.fail(&.{ "check", "tests/cases/cli/literate_bad.md" }, "tests/cases/cli/literate_bad.md:16:4: error: reflexivity requires a claim of the form 't = t', got 'A = B'\n");

    // M5: guards discharged by hypothesis and by matching lemma
    ctx.okSilent(&.{ "check", "tests/cases/sorts/div_ok.b4m" });

    // M5: unguarded division is rejected with the exact obligation — at the PROOF STEP that
    // writes the term (a statement is a claim and owes nothing; user ruling 2026-09-13).
    ctx.fail(&.{ "check", "tests/cases/sorts/div_bad.b4m" },
        \\tests/cases/sorts/div_bad.b4m:14:5: error: unproved obligation: 'ZERO != ZERO'
        \\tests/cases/sorts/div_bad.b4m:14:22: error: unproved obligation: 'ZERO != ZERO'
        \\
    );

    // M5: nested guarded applications report every obligation (at the step citing the axiom).
    ctx.fail(&.{ "check", "tests/cases/sorts/div_nested.b4m" },
        \\tests/cases/sorts/div_nested.b4m:15:5: error: unproved obligation: 'div(ZERO, ZERO) != ZERO'
        \\tests/cases/sorts/div_nested.b4m:15:15: error: unproved obligation: 'ZERO != ZERO'
        \\
    );

    // Review fix: contradiction may only cite steps available at the END of
    // the cited subproof, not inside deeper nested assumptions
    ctx.fail(&.{ "check", "tests/cases/kernel/not_intro_nested_bad.b4m" }, "tests/cases/kernel/not_intro_nested_bad.b4m:28:25: error: contradiction: 's1' is not accessible at the conclusion of the cited subproof\n");

    // Review fix: a block whose only content is a nested subproof has no
    // conclusion to discharge (was: kernel panic)
    ctx.fail(&.{ "check", "tests/cases/syntax/no_conclusion_bad.b4m" }, "tests/cases/syntax/no_conclusion_bad.b4m:22:19: error: subproof 'b' has no concluding step of its own\n");

    // `hole`: an aspirational axiom-shaped placeholder. Default mode REJECTS a
    // file that rests on one, enumerating each hole with its location and the
    // theorems that depend on it.
    ctx.fail(&.{ "check", "tests/cases/namespaces/hole.b4m" },
        \\error: 1 uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites "<source>"` if an external source vouches for one):
        \\  - zeroIsEven  (tests/cases/namespaces/hole.b4m:10)  — rested on by: restsOnHole
        \\
    );
    // --draft allows holes (exit 0) with a loud disclosure banner naming them.
    ctx.ok(&.{ "check", "--draft", "tests/cases/namespaces/hole.b4m" },
        \\OK: 7 declarations, 1 facts proved
        \\  — DRAFT — 1 hole(s) unfilled (aspirational; the result is conditional on them): zeroIsEven; re-run `2b4m check` (no --draft) once filled.
        \\
    );
    // `fact X = ns.y` — one keyword for a re-export, whatever the target's kind. All three
    // origin kinds (axiom, theorem, cited hole) alias through it; the old spellings
    // `axiom X = …` / `theorem X = …` are hard errors naming `fact`.
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/fact_alias.b4m" });
    ctx.fail(&.{ "check", "tests/cases/namespaces/fact_local_bad.b4m" }, "tests/cases/namespaces/fact_local_bad.b4m:3:9: error: a 'fact' is a re-export and must name a target: `fact <name> = <namespace>.<name>`. A local claim has a kind — use `axiom` for this theory's own primitive, `theorem` for a proved result, or `hole` (optionally `cites \"...\"`) for an unproved one\n");
    ctx.fail(&.{ "check", "tests/cases/namespaces/fact_old_spelling_bad.b4m" }, "tests/cases/namespaces/fact_old_spelling_bad.b4m:2:11: error: a re-export is spelled `fact`, not `axiom`: write `fact <name> = <namespace>.<name>`. The alias cannot know its target's kind, so restating it was redundant and went stale\n");
    // An alias whose unqualified target leads back to itself can never resolve; without the
    // parse-time check every proof reaching it stalled with a message naming nothing.
    ctx.fail(&.{ "check", "tests/cases/namespaces/alias_self_bad.b4m" }, "tests/cases/namespaces/alias_self_bad.b4m:1:6: error: alias 'Item' names itself, so it can never resolve — qualify its target with the theory that owns it (`= <namespace>.Item`)\n");
    ctx.fail(&.{ "check", "tests/cases/namespaces/alias_cycle_bad.b4m" },
        \\tests/cases/namespaces/alias_cycle_bad.b4m:1:6: error: alias 'Item' resolves back to itself through 'Element', so it can never resolve — qualify a target in the cycle with the theory that owns it
        \\tests/cases/namespaces/alias_cycle_bad.b4m:2:6: error: alias 'Element' resolves back to itself through 'Item', so it can never resolve — qualify a target in the cycle with the theory that owns it
        \\
    );

    // A CITED hole PASSES a strict check — the citation names an external authority this
    // checker cannot verify, so the run discloses it rather than rejecting. Still a hole:
    // `--axioms` marks it `— CITED HOLE`, so it is never mistaken for a proved step.
    ctx.ok(&.{ "check", "tests/cases/namespaces/hole_cited.b4m" },
        \\OK: 7 declarations, 1 facts proved
        \\  — fully verified with citations
        \\  — 1 CITED hole(s) — assumed on external authority, NOT verified here; check each citation:
        \\      zeroIsEven  (tests/cases/namespaces/hole_cited.b4m:17)
        \\          cites Hardy & Wright, Thm 1 (parity of zero)
        \\
    );
    // A hole SCHEMA (a hole with a parameter list) is disclosed like a ground hole: strict
    // rejects a bare one, once however many instances reach it; `--axioms` marks it; a cited
    // one passes as a cited hole. Without this, the parameter list hid a bare hole behind
    // "fully verified".
    ctx.fail(&.{ "check", "tests/cases/namespaces/hole_schema.b4m" },
        \\error: 1 uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites "<source>"` if an external source vouches for one):
        \\  - everyPointIsBounded  (tests/cases/namespaces/hole_schema.b4m:12)  — rested on by: restsOnTheHoleSchema
        \\
    );
    ctx.ok(&.{ "check", "--draft", "--axioms", "tests/cases/namespaces/hole_schema.b4m" },
        \\OK: 8 declarations, 1 facts proved
        \\  — rests on 1 axiom(s):
        \\      everyPointIsBounded  (tests/cases/namespaces/hole_schema.b4m:12)  — HOLE
        \\  — DRAFT — 1 hole(s) unfilled (aspirational; the result is conditional on them): everyPointIsBounded; re-run `2b4m check` (no --draft) once filled.
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/namespaces/hole_schema_cited.b4m" },
        \\OK: 7 declarations, 1 facts proved
        \\  — fully verified with citations
        \\  — 1 CITED hole(s) — assumed on external authority, NOT verified here; check each citation:
        \\      everyPointIsBounded  (tests/cases/namespaces/hole_schema_cited.b4m:11)
        \\          cites standard: boundedness of every point
        \\
    );
    for ([_][]const u8{ "tests/cases/namespaces/hole_schema.b4m", "tests/cases/namespaces/hole_schema_cited.b4m" }) |path| {
        ctx.okSilent(&.{ "fmt", "--check", path });
    }
    // `cites` on an AXIOM is a hard error: an axiom is a theory's own primitive, so a
    // borrowed result must stay visible as a hole. Without this, the citation field would
    // become a way to launder an unproved step into an axiom — the exact failure it exists
    // to prevent.
    ctx.fail(&.{ "check", "tests/cases/namespaces/axiom_cites_bad.b4m" }, "tests/cases/namespaces/axiom_cites_bad.b4m:2:11: error: 'cites' belongs on a hole, not an axiom: an axiom is a theory's own primitive, while a result borrowed from a source is assumed on external authority — write it as a cited hole, which stays disclosed but passes a strict check\n");

    // holes are ORTHOGONAL to acceleration: --fast alone still rejects them.
    ctx.fail(&.{ "check", "--fast", "tests/cases/namespaces/hole.b4m" },
        \\error: 1 uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites "<source>"` if an external source vouches for one):
        \\  - zeroIsEven  (tests/cases/namespaces/hole.b4m:10)  — rested on by: restsOnHole
        \\
    );
    // holes propagate transitively across imports: a theorem citing a
    // hole-tainted theorem inherits the hole. The blast radius names the PROVED
    // dependent only: `restsOnHole` reaches this file as a `fact` re-export, and a
    // re-export does not itself rest on anything — its origin in hole.b4m does, and
    // that is where the report points.
    ctx.fail(&.{ "check", "tests/cases/namespaces/hole_transitive.b4m" },
        \\error: 1 uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites "<source>"` if an external source vouches for one):
        \\  - zeroIsEven  (tests/cases/namespaces/hole.b4m:10)  — rested on by: transitiveHole
        \\
    );

    // USE-ALL-FACTS: a proof with a DEAD step — one whose result is never cited by
    // any later step nor the conclusion — is rejected (a proof must use every fact
    // it introduces).
    ctx.fail(&.{ "check", "tests/cases/fast/use_all_facts_bad.b4m" },
        \\tests/cases/fast/use_all_facts_bad.b4m:15:4: error: unused fact: step 'unused' is never used — no later step or the conclusion cites it (a proof must use every fact it introduces; use --draft while filling in a proof)
        \\
    );
    // --draft disables the check (a WIP proof may have not-yet-wired facts).
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/fast/use_all_facts_bad.b4m" });
    // ...and so does `--fast`, because the lint needs a COMPLETE citation graph. Some steps
    // are used only when a CERTIFICATE is generated: a proved step teaches its formula to its
    // block, and a later guard obligation can be discharged from it with no citation in the
    // source — the edge is appended while building the certificate. Skip the certificate and
    // a correctly-wired step looks dead, so `--fast` must not dead-check. (This fixture is
    // pure `by`-rules, which is exactly the case the old `admitted.count() == 0` guard let
    // through to a false error.)
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/use_all_facts_bad.b4m" });
    // a proof that USES every fact passes — including facts consumed through
    // non-citation edges: an `unpack` block's existential source, a step that
    // discharges a guarded application's proof obligation (a TCC), and a step fed
    // only as an accelerant (`tautology`) premise.
    ctx.okSilent(&.{ "check", "tests/cases/fast/use_all_facts_ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/fast/use_all_facts_unpack_ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/fast/use_all_facts_tcc_ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/fast/use_all_facts_accel_chain_ok.b4m" });

    // OBLIGATION DISCHARGE BY IDENTITY (no content search): a guarded application's required
    // proposition must be KNOWN where it is used — taught by an enclosing assume, a prior step,
    // a binder at the refined sort, or a refined result — and is looked up by identity (a
    // compound subject written twice is one term in the hash-consed pool).
    ctx.okSilent(&.{ "check", "tests/cases/sorts/tcc_teach.b4m" });
    // a macro'd guard and the same guard spelled out as `requires` are ONE proposition; a
    // teaching written either way discharges either.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/tcc_teach_define_vs_spelled.b4m" });
    // a GENERATED theorem states its preconditions: an accelerant's synthetic restates the
    // caller's guarded terms, so their obligations become its leading antecedents, discharged
    // at the call site from what the citing proof knows (consuming the teaching step).
    ctx.okSilent(&.{ "check", "tests/cases/sorts/tcc_synthetic.b4m" });
    // a schema instantiated at a lambda capturing the caller's `n` while its own proof fixes an
    // `n`: an accelerant step inside mentions both; the synthetic's args name each fvar by its
    // exact hygienic name, so two eigenvariables that display alike are never confused.
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_lambda_capture.b4m" });
    // the same capture THROUGH A MODEL, which did not work: the model-citation path built a
    // fresh empty `Walk` for the argument elaboration, so a predicate argument mentioning the
    // proof's own `fix` or `unpack` binder died as `unknown identifier` while a closed argument
    // passed. Both binder kinds are exercised, with a top-level constant as the control.
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema_lambda_capture.b4m" });
    // SINGLE-THEOREM CHECK: `2b4m check <file> <theorem>` proves only the named theorem (and
    // what it cites) — `good` alone is clean while `broken` (and so the whole file) fails;
    // the theorem follows the file, after any trust words. The entry racks the ParseTask and
    // ONE ProveTask for the name, so a wrong name is that task's own diagnostic.
    ctx.ok(&.{ "check", "tests/cases/cli/single_theorem.b4m", "good" }, "OK: 7 declarations, 1 facts proved\n  \xe2\x80\x94 fully verified\n");
    ctx.fail(&.{ "check", "tests/cases/cli/single_theorem.b4m", "broken" }, "tests/cases/cli/single_theorem.b4m:23:4: error: step claims 'q()' but the axiom derives 'p()'\n");
    ctx.fail(&.{ "check", "tests/cases/cli/single_theorem.b4m" }, "tests/cases/cli/single_theorem.b4m:23:4: error: step claims 'q()' but the axiom derives 'p()'\n");
    ctx.fail(&.{ "check", "tests/cases/cli/single_theorem.b4m", "nosuch" }, "tests/cases/cli/single_theorem.b4m:1:1: error: reference not found: 'nosuch'\n");
    // naming an AXIOM racks its (statement-elaborating) task: nothing is proved, nothing fails.
    ctx.ok(&.{ "check", "tests/cases/cli/single_theorem.b4m", "pq" }, "OK: 7 declarations, 0 facts proved\n  \xe2\x80\x94 fully verified\n");
    ctx.ok(&.{ "check", "--fast-only", "tautology", "tests/cases/cli/single_theorem.b4m", "good" },
        \\OK: 7 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );
    // (the count tracks std/peano.b4m's declarations, forwarding section included — a
    // single-theorem check still reads the whole imported file's decls.)
    // 119, not 120: an `arithmetic` step whose decision ABSTAINS (its refutation rested on the
    // opaque `sumTo(succ(k))`) now falls straight through to the certifier, so strict no longer
    // demands the one extra declaration the old diagnostic path pulled in. Same 6 axioms.
    // 127, not 128: `std/peano.b4m`'s `noNatIsZeroAndSucc` is cited only within peano.b4m
    // itself (one `specialize` call), so it moved to `lemma` and dropped its `intheory`
    // manifest line -- one fewer declaration in the forwarded count, no mathematics changed.
    ctx.ok(&.{ "check", "examples/gauss.b4m", "gaussSum" }, "OK: 343 declarations, 1 facts proved\n  \xe2\x80\x94 fully verified\n");
    // `--axioms`: what a proof BOTTOMS OUT IN, per theorem — `direct` cites one axiom,
    // `viaLemma` inherits a second through the theorem it cites. A HOLE is an axiom to the
    // kernel, so it is listed and MARKED — and only reachable under --draft, since default
    // mode rejects a hole-bearing run before the report.
    ctx.ok(&.{ "check", "tests/cases/cli/axioms_report.b4m", "direct", "--axioms" },
        \\OK: 11 declarations, 1 facts proved
        \\  — fully verified
        \\  — rests on 1 axiom(s):
        \\      pZero  (tests/cases/cli/axioms_report.b4m:14)
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/cli/axioms_report.b4m", "viaLemma", "--axioms" },
        \\OK: 11 declarations, 1 facts proved
        \\  — fully verified
        \\  — rests on 2 axiom(s):
        \\      pZero  (tests/cases/cli/axioms_report.b4m:14)
        \\      pImpliesQ  (tests/cases/cli/axioms_report.b4m:16)
        \\
    );
    // A MODEL TRANSFER rests on the target's axioms just as a local proof does, so the two
    // lists read alike; the report names the transfer, and only the transfer.
    ctx.ok(&.{ "check", "tests/cases/cli/axioms_report_transfer.b4m", "markedHasAWitness", "--axioms" },
        \\OK: 15 declarations, 1 facts proved
        \\  — fully verified
        \\  — rests on 1 axiom(s):
        \\      redIsWarm  (tests/cases/cli/axioms_report_transfer.b4m:26)
        \\  — by transfer through ColorMarks (tests/cases/cli/axioms_report_transfer.b4m) from tests/cases/cli/axioms_report_transfer.b4m
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/cli/axioms_report_transfer.b4m", "localWitness", "--axioms" },
        \\OK: 15 declarations, 1 facts proved
        \\  — fully verified
        \\  — rests on 1 axiom(s):
        \\      redIsWarm  (tests/cases/cli/axioms_report_transfer.b4m:26)
        \\
    );
    ctx.fail(&.{ "check", "tests/cases/namespaces/hole.b4m", "restsOnHole", "--axioms" },
        \\error: 1 uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites "<source>"` if an external source vouches for one):
        \\  - zeroIsEven  (tests/cases/namespaces/hole.b4m:10)  — rested on by: restsOnHole
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/namespaces/hole.b4m", "restsOnHole", "--axioms", "--draft" },
        \\OK: 7 declarations, 1 facts proved
        \\  — rests on 1 axiom(s):
        \\      zeroIsEven  (tests/cases/namespaces/hole.b4m:10)  — HOLE
        \\  — DRAFT — 1 hole(s) unfilled (aspirational; the result is conditional on them): zeroIsEven; re-run `2b4m check` (no --draft) once filled.
        \\
    );
    // DIRECTORY CHECK: every .b4m and .md under the directory, recursively, in ONE engine pass
    // (base.b4m is both a root and sub/uses_base.b4m's import — proved once); a prose .md is a
    // root that parses to nothing; a literate .md counts like any file; one aggregate line.
    ctx.ok(&.{ "check", "tests/cases/cli/directory-mode/ok" }, "OK: 4 files, 15 declarations, 3 facts proved\n  \xe2\x80\x94 fully verified\n");
    ctx.ok(&.{ "check", "tests/cases/cli/directory-mode/ok", "--axioms" },
        \\OK: 4 files, 15 declarations, 3 facts proved
        \\  — fully verified
        \\  — rests on 2 axiom(s):
        \\      zeroEven  (tests/cases/cli/directory-mode/ok/base.b4m:9)
        \\      pHolds  (tests/cases/cli/directory-mode/ok/literate.md:8)
        \\
    );
    ctx.fail(&.{ "check", "tests/cases/cli/directory-mode/broken" }, "tests/cases/cli/directory-mode/broken/broken.b4m:14:4: error: step claims 'q()' but the axiom derives 'p()'\n");
    ctx.fail(&.{ "check", "tests/cases/cli/directory-mode/ok", "zeroIsEven" }, "error: a theorem selects within one file; 'tests/cases/cli/directory-mode/ok' is a directory\n");
    // `--library` (a directory): an axiom declared in the directory that no theorem in it
    // rests on FAILS the check; a directory whose every axiom is reached passes; a file is
    // not a library.
    ctx.ok(&.{ "check", "tests/cases/cli/directory-mode/ok", "--library" }, "OK: 4 files, 15 declarations, 3 facts proved\n  \xe2\x80\x94 fully verified\n");
    ctx.fail(&.{ "check", "tests/cases/cli/directory-mode/unused-axiom", "--library" },
        \\error: 1 unused axiom(s) — no theorem in the library rests on them:
        \\  - spare  (tests/cases/cli/directory-mode/unused-axiom/spare.b4m:9)
        \\
    );
    // Vocabulary nothing uses fails `--library` too: an operation or predicate no fact mentions,
    // and a macro nothing expands. One a theorem mentions is a parameter and passes, and so is
    // one a law in ANOTHER file of the library constrains. Without `--library` the same
    // directory checks clean.
    ctx.fail(&.{ "check", "tests/cases/cli/directory-mode/unused-vocabulary", "--library" },
        \\error: 3 unused operation(s), predicate(s) or macro(s) — no fact in the library mentions them, so a model mapping one transfers nothing; use each in a law or a theorem, or delete it:
        \\  - orphan  (tests/cases/cli/directory-mode/unused-vocabulary/base.b4m:9)
        \\  - stray  (tests/cases/cli/directory-mode/unused-vocabulary/base.b4m:10)
        \\  - spareMacro  (tests/cases/cli/directory-mode/unused-vocabulary/base.b4m:13)
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/cli/directory-mode/unused-vocabulary" }, "OK: 2 files, 16 declarations, 2 facts proved\n  \xe2\x80\x94 fully verified\n");
    // An import whose ONLY use is inside a `model` block counts as USED. Six corpus imports
    // are used exactly this way (4 under std/), so a regression here would break the library.
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/unused_import_model/consumer.b4m" });

    // THE LIBRARY HEADER RULE: under `--library`, a `.b4m` file declares everything it
    // ASSUMES (`axiom`, `hole`) and PROMISES (`intheory`) before the first
    // theorem/lemma/model, so a reader learns both without reading a proof. Vocabulary
    // (sorts, opers, consts, preds, macros, `fact` aliases) stays legal anywhere.
    //
    // Three boundaries, each gated: it fires under `--library`; it is SILENT without it (a
    // working directory is not a published library); and it is silent for a literate `.md`,
    // whose prose drives its declaration order.
    ctx.fail(&.{ "check", "--library", "tests/cases/library/bad" }, "tests/cases/library/bad/axiom_after_proof_bad.b4m:23:1: error: `axiom` after the first proof: a library file's header declares everything it assumes and promises before any of it is used — move this above the first theorem/lemma/model (--library only)\n");
    ctx.okSilent(&.{ "check", "tests/cases/library/bad" });
    ctx.okSilent(&.{ "check", "--library", "tests/cases/library/ok" });

    // `2b4m index <file.b4m>` prints the file's HEADER — every line before the first
    // `theorem`/`lemma`/`model`, trailing newline stripped. That boundary is the one
    // `--library` enforces, so the header IS the file's interface: what it assumes and what
    // it promises, readable without opening a proof.
    ctx.ok(&.{ "index", "tests/cases/cli/index_target.b4m" },
        \\// Fixture for `2b4m index`: the header is everything above the first theorem.
        \\sort Nat
        \\const ZERO: Nat
        \\oper succ(n: Nat) => Nat
        \\axiom succNotZero: forall n: Nat; succ(n) != ZERO
        \\
        \\intheory indexed
        \\
    );
    // `.b4m` only: a literate `.md` has no enforced header.
    ctx.fail(&.{ "index", "tests/cases/cli/literate_bad.md" }, "error: index takes a .b4m file; 'tests/cases/cli/literate_bad.md' is a literate document, whose prose drives its declaration order\n");
    ctx.fail(&.{ "check", "tests/cases/cli/single_theorem.b4m", "--library" }, "error: --library checks a directory (a library is its whole file set); 'tests/cases/cli/single_theorem.b4m' is a file\n");
    // an axiom cited through `[using theory(I) ax]` is rested on exactly as a same-file
    // `[by cite ax]`: it appears in the citer's `--axioms` report and counts as used for
    // `--library` (regression: the import path once skipped the taint bookkeeping).
    ctx.ok(&.{ "check", "tests/cases/namespaces/import_axiom_taint/user.b4m", "--axioms" },
        \\OK: 9 declarations, 1 facts proved
        \\  — fully verified
        \\  — rests on 1 axiom(s):
        \\      pZero  (tests/cases/namespaces/import_axiom_taint/lib.b4m:12)
        \\
    );
    ctx.ok(&.{ "check", "tests/cases/namespaces/import_axiom_taint", "--library" }, "OK: 2 files, 9 declarations, 1 facts proved\n  \xe2\x80\x94 fully verified\n");
    // an UNCITED axiom never discharges — the author states it as a step first.
    ctx.fail(&.{ "check", "tests/cases/sorts/tcc_uncited_bad.b4m" },
        \\tests/cases/sorts/tcc_uncited_bad.b4m:18:11: error: unproved obligation: 'inH(UNIT)'
        \\tests/cases/sorts/tcc_uncited_bad.b4m:18:25: error: unproved obligation: 'inH(UNIT)'
        \\
    );
    // knowledge is block-scoped: taught inside an assume, gone after it closes.
    ctx.fail(&.{ "check", "tests/cases/sorts/tcc_scope_bad.b4m" },
        \\tests/cases/sorts/tcc_scope_bad.b4m:25:11: error: unproved obligation: 'inH(UNIT)'
        \\tests/cases/sorts/tcc_scope_bad.b4m:25:25: error: unproved obligation: 'inH(UNIT)'
        \\
    );
    // REGRESSION: a schema `instantiate` step re-enters checkProofSteps (to
    // re-verify the schema body under recheck_schemas), which must NOT wipe the
    // outer proof's accelerant-premise reachability roots. Under --fast the
    // accelerant emits no kernel citation edge, so the root is the only record of
    // an accelerant premise's use; clobbering it falsely flags the premise dead.
    // Must pass under BOTH strict and --fast.
    ctx.okSilent(&.{ "check", "tests/cases/fast/use_all_facts_fast_schema_ok.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/fast/use_all_facts_fast_schema_ok.b4m" });
}
