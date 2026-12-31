//! Integration gates — the automation tactics and their fixtures: simplify, ac / assoc / distribute, polynomial, tautology, arithmetic / Presburger, Farkas, and their `_bad` diagnostics.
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
    // `by cite`: the KIND-AGNOSTIC fact citation (cites an axiom OR a theorem; the kernel
    // picks its arm by the resolved kind). The word generated accelerant certs emit.
    ctx.okSilent(&.{ "check", "tests/cases/kernel/cite.b4m" });

    // Milestone A: simplify — certificate-producing rewrite tactic
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/simplify.b4m" });

    // simplify always emits kernel steps (never accelerates): the default check accepts it
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/simplify.b4m" });

    // `chad` is another name for `simplify`, in both modes
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/chad.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/simplify/chad.b4m" });

    // unjoinable normal forms: the diagnostic shows both, copy-pasteable
    ctx.fail(&.{ "check", "tests/cases/tactics/simplify/simplify_bad.b4m" }, "tests/cases/tactics/simplify/simplify_bad.b4m:18:16: error: simplify: normal forms differ: 'add(n, ZERO)' vs 'n'\n");

    // cycling rules hit the hard rewrite cap instead of hanging
    ctx.fail(&.{ "check", "tests/cases/tactics/simplify/simplify_loop.b4m" }, "tests/cases/tactics/simplify/simplify_loop.b4m:17:12: error: simplify: rewrite limit reached (looping rule set?)\n");

    // ac: associative-commutative sum reordering over opaque atoms, emits kernel steps
    ctx.okSilent(&.{ "check", "tests/cases/tactics/ac/ac.b4m" });

    // ac over multiplication: same bubble-sort machinery, mul lemma triple
    // (mulIsAssociative/mulIsCommutative/mulLeftSwap), emits kernel steps
    ctx.okSilent(&.{ "check", "tests/cases/tactics/ac/ac_mul.b4m" });

    // ac_quantified: peel the forall prefix then run the ac core (add + mul)
    ctx.okSilent(&.{ "check", "tests/cases/tactics/ac/ac_quantified.b4m" });

    // distributivity: ac_quantified with a cited distributivity lemma
    // pre-normalizes (distributes) each side before the AC bubble-sort
    ctx.okSilent(&.{ "check", "tests/cases/kernel/distribute.b4m" });

    // `polynomial(theory)`: nonlinear identities canonicalize, emitting kernel
    // steps (no accelerated tactic) via distribute → sort monomials → sort sum → fold.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial.b4m" });

    // sides with different expansions → located error, exit 1 (not accelerated)
    ctx.fail(&.{ "check", "tests/cases/tactics/polynomial/polynomial_bad.b4m" }, "tests/cases/tactics/polynomial/polynomial_bad.b4m:21:12: error: polynomial: sides expand differently: 'add(mul(a, a), add(mul(a, b), add(mul(a, b), mul(b, b))))' vs 'add(mul(a, a), mul(b, b))'\n");

    // `polynomial` expands sub/neg (`sub`'s clause + neg-folds push neg
    // to the leaves), cancels additive inverses (t + neg(t) → 0), and folds
    // numeral coefficients (q+q → 2·q, 2q+2q → 4q) — strict cert + --fast parity.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_neg.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_other_sort_leaf.b4m" });
    // an opaque operand with a ℕ subterm, bare or a sum, is an atom to polynomial(real), in both modes
    ctx.okSilent(&.{ "check", "tests/cases/accel/polynomial_nat_subterm_in_opaque_operand.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/polynomial_nat_subterm_in_opaque_operand.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_inverse.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_coeff.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_neg.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_inverse.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_coeff.b4m" });
    // a ring identity in ONE operator is still a polynomial identity: an ADD-ONLY goal
    // (neg-push, regroup, cancellation to ZERO — no mul anywhere) and a MUL-ONLY goal (a
    // single monomial: neg-push through mul, regroup — no add anywhere). The op reader must
    // not demand both operators be present; the rules/phases needing the absent one are
    // simply not applicable.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_add_only.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_mul_only.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_add_only.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_mul_only.b4m" });
    // a CROSS-TERM inverse pair (`a·b + neg(b·a)`) cancels: the monomial inside `neg(…)` is
    // factor-sorted like any other (its sort trace lifted through the neg context).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_cross_term.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_cross_term.b4m" });

    // a cited premise the CERTIFIER never uses (its rewrite rule never fires) must not become
    // a schema antecedent: the generated schema would carry a restated hypothesis nothing
    // cites, tripping its own use-all-facts pass ("unused fact: step 'prem-N'"). The producer
    // drops it from the antecedents AND from the call-site discharge list, in lockstep.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_unused_premise.b4m" });
    // the additive canonicalizer sorts + inverse-cancels UNDER a succ tower (premise combination).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_sub_from_add.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/simplify_unused_premise.b4m" });

    // An accelerant's generated terms may REQUIRE a guard; the synthetic states it as a
    // leading antecedent and the call site discharges it from a step in scope. Regression for
    // both halves: the obligation must not be dropped as "internal" merely because the
    // producer delaborated the same proposition, and the antecedents must be ordered so a
    // dependent guard follows the one it needs. Strict only — `--fast` emits no certificate,
    // so it never built the terms that owe these.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/guard/simplify_generated_guard.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/guard/chain_generated_guard.b4m" });

    // `[using theory(I) definition(N) I.sym]` — a definition CLAUSE cited across an import.
    // Regression: the parser accepted this but neither the read pass nor the process phase
    // mangled the name to the clause's publication name, so it resolved to the predicate and
    // reported "names an identifier, not an axiom/theorem".
    ctx.okSilent(&.{ "check", "tests/cases/define/cross_file_definition.b4m" });

    // the shared definition-consistency schema (std/peano.b4m) discharges a REAL corpus
    // obligation: cpower splits on ZERO/succ, so its arms owe "where both conditions hold,
    // the results agree", and one `instantiation` of `zeroSuccSplitIsVacuous` closes it.
    // Gates the reuse design in design/definition-wellformedness.md — notably that `prop` takes
    // BOTH variables, since every recursive step arm mentions the predecessor.
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency_schema.b4m" });

    // the one-line form: `[using definition_consistency(<theory>)]` emits that same proof.
    // Two obligations, 1 and 3 non-matched binders — the word reads everything off the goal,
    // so the clause structure never has to be passed in, and it must open those binders
    // itself (they are bound by the goal's own `forall`, out of scope at a bare step).
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency_tactic.b4m" });

    // the SECOND triviality route: conditions holding a proposition and its own negation.
    // A different mechanism from a constructor split — it rests on NO axioms (no schema to
    // find, hence no `(theory)` selector), and `tautology` declines on it with a
    // countermodel. This is `swap`'s two trivial pairs.
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency_complementary.b4m" });

    // THE `--fast` HALF, which strict-only assertions cannot see. `design/acceleration.md`
    // lists `definition_consistency` as trustable, and argues the word buys only the emission
    // because its certificate — a kernel `instantiation` of the sort's vacuity schema — is
    // always producible. So `--fast` must ACCEPT every fixture above that strict accepts;
    // `--fast` and strict are required to agree in both directions.
    //
    // The schema route goes through `instantiation`, which is never `--fast`-trustable and so
    // is checked either way; the `_` and tactic routes are the ones the trust set covers.
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/definition/consistency_schema.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/definition/consistency_tactic.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/definition/consistency_complementary.b4m" });

    // `consistency(<theory>):` on the DECLARATION. The theory a `_` entry's staged proof
    // cites was previously SNIFFED from whether a clause token happened to carry a qualifier
    // (`constructorTheory`), so the SAME definition written through local aliases found no
    // theory and staged a proof that could not reach the vacuity schema. These two fixtures
    // are that pair: `aliased.b4m` is `nrep` with local `ZERO`/`succ` aliases, which fails
    // without the declared selector and passes with it.
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency-selector/aliased.b4m" });

    // and the selector is OPTIONAL: a file owning its own constructors, and stating its own
    // vacuity schema, needs no theory named — local resolution is right.
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency-selector/local.b4m" });

    // CITING A CLAUSE: a definition block's clause has no user-facing theorem name (it is
    // published mangled), so there is exactly ONE cross-file form — `using theory(I)
    // definition(N) sym`. The qualified `definition` rule LOOKS like a second route and is
    // not one: the plain rule resolves in local scope, so `ns.f` would need the clause aliased
    // in, which source cannot write (`{`/`}` are not identifier characters). The triple pins
    // the same-file form, the cross-file form, and that the qualified form is refused with a
    // message naming the form that works.
    ctx.okSilent(&.{ "check", "tests/cases/definition/clause_cite_base.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/definition/clause_cite_import_ok.b4m" });

    // THE SAME-FILE FORM UNDER `--fast`. `--fast` and strict are required to agree in both
    // directions, so every form strict accepts must be accepted here too.
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/definition/clause_cite_base.b4m" });

    // THE CROSS-FILE FORM UNDER `--fast`. `import` is a trusted word, so its admission reads the
    // cited STATEMENT instead of racking a ProveTask — and a clause is published under the
    // mangled name `definition{sub}{0}`, where the bare symbol names an `oper` that states no
    // formula of its own. Both admit-path readers (`trustedCiteName` in the read pass and
    // `admitImport` at process) re-mangle, matching what the strict path already did.
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/definition/clause_cite_import_ok.b4m" });
    // (the follow-on lines are the qualified citation then failing to resolve: `sub` IS aliased
    // here, so the local clause now exists, and what is missing is the spelling `base.sub`.)
    ctx.fail(&.{ "check", "tests/cases/definition/clause_cite_qualified_bad.b4m" }, "tests/cases/definition/clause_cite_qualified_bad.b4m:16:23: error: a definition clause is cited across a file with `[using theory(base) definition(0) sub]`, not with a qualified `definition` rule\ntests/cases/definition/clause_cite_qualified_bad.b4m:16:23: error: unknown statement 'base.sub'\ntests/cases/definition/clause_cite_qualified_bad.b4m:16:23: error: 'base.sub' has no definition clause 0 (a definition block publishes one clause per arm, numbered from 0)\n");

    // THE soundness property: the tactic proves nothing itself, so it cannot be unsound.
    // Conditions that CAN both hold do not match the vacuity schema's shape, so the kernel's
    // statement match rejects them — here with a FALSE consequent, which must not go through.
    ctx.fail(&.{ "check", "tests/cases/definition/consistency_satisfiable_bad.b4m" }, "tests/cases/definition/consistency_satisfiable_bad.b4m:20:12: error: step claims 'forall b1: Nat; forall b2: Nat; (b1 = ZERO and b1 = ZERO) -> ZERO = succ(ZERO)' but instantiate derives 'forall k: Nat; forall n: Nat; (k = ZERO and k = succ(n)) -> ZERO = succ(ZERO)'\n");

    // the three shape diagnostics, each located at the step.
    // `--library` only: a `consistency:` declaration naming a theorem that does not exist
    // settles nothing, so a library must not ship one. The SIBLING half (a multi-clause block
    // with no declaration at all) is deliberately not enforced yet — see the fixture header.
    // THE WHOLE PIPELINE under --library: a block whose `consistency:` theorem states exactly
    // the synthesized obligation, discharged by one `definition_consistency` step.
    ctx.okSilent(&.{ "check", "--library", "tests/cases/definition/library-ok" });

    // The obligation matcher runs AFTER the engine drains, so it holds no Engine.Handle and
    // once elaborated raw AST — which Elab cannot read a `macro` out of. A `consistency:`/
    // `totality:` theorem stating its obligation with a macro therefore died as
    // `unknown identifier` under `--library` while the plain check passed.
    ctx.okSilent(&.{ "check", "--library", "tests/cases/definition/library-define-stated" });

    // a named theorem that RESOLVES and is TRUE but states something else settles nothing.
    // Both sides are shown, because the author never wrote the obligation.
    ctx.fail(&.{ "check", "--library", "tests/cases/definition/library-consistency-mismatch" }, "tests/cases/definition/library-consistency-mismatch/wrong.b4m:23:16: error: step claims 'forall a: Nat; forall arg2: Nat; forall n: Nat; (arg2 = ZERO and arg2 = succ(n)) -> a = succ(a)' but the theorem derives 'ZERO = ZERO'\n");

    ctx.fail(&.{ "check", "--library", "tests/cases/definition/library-consistency" }, "tests/cases/definition/library-consistency/bad.b4m:28:16: error: reference not found: 'noSuchTheorem'\n");

    // Arms whose conditions may hold at once OWE `consistency:`: undeclared, this block would
    // prove `A = B` wherever `p` holds.
    ctx.fail(&.{ "check", "tests/cases/definition/consistency_owed_bad.b4m" }, "tests/cases/definition/consistency_owed_bad.b4m:8:6: error: definition 'f' has arms 0 and 1 whose conditions may hold at once, so they must agree there — declare `consistency(<theory>):` with one entry per clause pair (`_` for a pair `definition_consistency` closes)\n");

    // each `_` entry proves its own pair; one shared certificate failed the second
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency_pairs_distinct.b4m" });

    // a pattern arm beside a guarded one speaks of one slot, and a vacuous pair meets every guard
    ctx.okSilent(&.{ "check", "tests/cases/definition/consistency_mixed_pair.b4m" });

    // a `discharge` restates its block's concluding step, so a guard that step met is met again
    ctx.okSilent(&.{ "check", "tests/cases/accel/guard_in_discharged_conclusion_from_antecedent.b4m" });

    // A same-file theorem an accelerant takes as an input has its proof demanded under `--fast`
    // too, so a broken lemma reached only through the accelerant fails both modes, at the lemma.
    // `polynomial` reaches its lemma by well-known name, with no theory selector.
    inline for (.{
        .{ "specialize", "12" },       .{ "tautology", "13" }, .{ "quantifier_negation", "13" },
        .{ "chain", "13" },            .{ "simplify", "13" },  .{ "assoc", "13" },
        .{ "extensionality", "14" },   .{ "arithmetic", "15" }, .{ "polynomial", "18" },
        .{ "disequality_symmetry", "12" }, .{ "linear_combination", "17" },
    }) |case| {
        const path = "tests/cases/accel/fast_demands/" ++ case[0] ++ ".b4m";
        const at = path ++ ":" ++ case[1] ++ ":4: error: step claims";
        ctx.failContains(&.{ "check", "--fast", path }, at);
        ctx.failContains(&.{ "check", path }, at);
    }
    // The boundary: another file's theorem is not demanded by a `--fast` check of the citer alone;
    // a sweep of both files proves it as a root of its own.
    ctx.okContains(&.{ "check", "--fast", "tests/cases/accel/fast_demands/cross-file/citer.b4m" }, "fast-checked");
    ctx.failContains(&.{ "check", "--fast", "tests/cases/accel/fast_demands/cross-file" }, "cross-file/library.b4m:9:4: error: step claims");

    // `arithmetic` assumes every variable nonneg only where the predicate's own theory proves
    // `forall x; nonneg(x)` as `nonnegAll`; ℤ's sign test under the well-known name licenses
    // nothing (`tactics/arithmetic/arithmetic.b4m` is the licensed control).
    inline for (.{ &.{ "check", "--fast", "tests/cases/accel/nonneg_without_licence.b4m" }, &.{ "check", "tests/cases/accel/nonneg_without_licence.b4m" } }) |args| ctx.failContains(args, "nonneg_without_licence.b4m:16:12: error: arithmetic: false at nonneg(a) := false");
    // `arithmetic(peano)` reads `nonneg` from the selected theory, so a variable addend stays ℕ:
    // `n < n + succ(g)` certifies through `aGapShowsLessThan`, `n <= n + g` through
    // `lessOrEqualIsGapExistential`; a shared variable part cancels and the gap may be zero
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_variable_addend.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_variable_addend.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_variable_addend_or_equal.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_variable_addend_or_equal.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_or_equal_gap.b4m" });
    // a `<=` whose difference has a negative part (it rests on a premise) has no gap certificate
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_or_equal_premise_bad.b4m" });
    ctx.failContains(&.{ "check", "tests/cases/accel/arithmetic_or_equal_premise_bad.b4m" }, "error: 'arithmetic' is valid but no certifier could prove it here");
    // an `arithmetic` premise that is a same-file AXIOM, cited in the ref slot: under `--fast` the
    // decision reads its statement without a proof of it, so a one-theorem check passes too.
    // Regression: "unknown statement 'mIsOne'" (and, in a whole-file run, an intermittent
    // "whose proof has not completed").
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_cited_axiom.b4m" });
    // strict certifies a disequation or negated order by refuting its opposite, with cited global
    // premises as edges and ground constant gaps (`neg(ONE) < ZERO`) as edges of their own.
    // Regression: each step read "'arithmetic' is valid but no certifier could prove it here".
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_refutes_order.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_refutes_order.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_cited_axiom.b4m", "mDoubledIsTwo" });
    ctx.okSilent(&.{ "check", "tests/cases/accel/arithmetic_opaque_leaf_nonneg.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/accel/arithmetic_opaque_leaf_nonneg.b4m" });
    ctx.failContains(&.{ "check", "tests/cases/accel/arithmetic_opaque_leaf_nonneg_bad.b4m" }, "is outside linear arithmetic, so the decision cannot settle this step");
    ctx.failContains(&.{ "check", "--fast", "tests/cases/accel/arithmetic_opaque_leaf_nonneg_bad.b4m" }, "is outside linear arithmetic, so the decision cannot settle this step");

    // an implicit block's existence obligation already rules out disagreeing arms
    ctx.fail(&.{ "check", "tests/cases/definition/implicit/consistency_rejected.b4m" }, "tests/cases/definition/implicit/consistency_rejected.b4m:17:3: error: definition 'swap' is IMPLICIT, so it does not owe `consistency:` — its `existence:` obligation already asks for one value satisfying every arm at once, which arms that disagree cannot have\n");

    // -- `termination(<theory>):` on a RECURSIVE definition block ----------------------------
    //
    // What the checker GENERATES: `<f>Grounded`, a transcription of the recursive arm's call
    // sites — one conjunct per call site, each a DISJUNCTION of that call grounded with its
    // argument hitting a terminating arm's pattern. The base alternatives are what make the
    // recursion bottom out; an earlier form conjoined the bare calls, had no base, and made the
    // obligation unprovable. Emitted as a DEFINITION (eliminable, citable with
    // `by definition`), never an axiom.
    //
    // And what it DEMANDS: the recursive arm's own guard, at the declaration's parameters —
    // `less_than(ONE, n) -> fibGrounded(n)`. The fixture states both and confirms them.
    //
    // The declaration is not yet REQUIRED on a recursive block, nor is the l-value rule
    // enforced: all 61 recursive `std` blocks violate both (every one is written
    // `convolution(p, q, j, succ(m))`), so the two flips go together after that migration.
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/definition/termination/generated-predicate.b4m" });

    // THE FOURTH OBLIGATION: a multi-arm block whose conditions leave a GAP must name the proof
    // that they cover. Here `n = ZERO` beside `less_than(ONE, n)` says nothing about `n = ONE`,
    // so `f(ONE)` is undetermined — and `consistency:` cannot see it, the two conditions being
    // disjoint and every pair therefore vacuous. `monus`'s missing floor clause was exactly
    // this shape and hid for sessions. Autodetection handles the 56 of 62 corpus blocks that
    // are a base pattern beside its exact negation, so only genuine gaps reach the author.
    ctx.fail(&.{ "check", "tests/cases/definition/totality-gap.b4m" }, "tests/cases/definition/totality-gap.b4m:27:1: error: definition 'f' has 2 arms whose conditions do not provably cover its domain, so it may leave the symbol UNDETERMINED somewhere — declare `totality(<theory>): <theorem>` naming the proof that they do cover, or widen an arm's condition\n");

    // The well-formedness sections parse in ANY ORDER. They were four sequential `while`
    // loops, so each matched only at its own position and `termination:` before `totality:`
    // was a parse error naming the wrong thing. This fixture writes them reversed.
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/definition/section-order.b4m" });

    // A SOUNDNESS GATE: a recursive block whose clauses RENAME the declared parameters makes
    // the generated predicate's base branch reflexive (`j = j`), which fires unconditionally
    // and lets the termination obligation be discharged with no induction at all — verified
    // before the fix. The generator reads base patterns by SLOT and cannot tell a renamed
    // variable from a constant, so the agreement it depends on is enforced, not assumed.
    // Found a fourth `std` instance (`qtailConvolution`) the migration had missed.
    ctx.fail(&.{ "check", "tests/cases/definition/termination/binder-mismatch.b4m" }, "tests/cases/definition/termination/binder-mismatch.b4m:23:1: error: definition 'f' is RECURSIVE and its recursive clause writes argument 1 as 'j' where the declaration names that parameter 'i' — a recursive block's clauses must use the declared parameter names, because the termination check reads each base pattern by slot and a rename makes the generated predicate's base branch reflexive (provable by reflexivity, so the obligation would be vacuous)\n");

    // THE L-VALUE RULE: a recursive block's left-hand arguments are parameters or closed terms.
    // A destructuring `g(s(n))` hides the descent from the generated predicate, which reads it
    // from the calls on the right.
    ctx.fail(&.{ "check", "tests/cases/definition/termination/destructuring-lvalue.b4m" }, "tests/cases/definition/termination/destructuring-lvalue.b4m:13:1: error: definition 'g' is RECURSIVE, so every argument on the left of every clause must be a parameter or a term with no free variables — this one destructures, which puts the descent where the termination check cannot read it. Write the pattern's descent on the RIGHT instead\n");

    // The same rename in a TERMINATING arm: `j` is no parameter and no declared symbol, so the
    // l-value rule rejects it, and names it as the rename it is.
    ctx.fail(&.{ "check", "tests/cases/definition/termination/base-arm-rename.b4m" }, "tests/cases/definition/termination/base-arm-rename.b4m:14:1: error: definition 'f' is RECURSIVE and a clause writes argument 1 as 'j' where the declaration names that parameter 'i' — a recursive block's clauses must use the declared parameter names, because the termination check reads each base pattern by slot and a rename makes the generated predicate's base branch reflexive (provable by reflexivity, so the obligation would be vacuous)\n");

    // An entry must MATCH its arm, both ways. Positional declarations drift silently
    // otherwise: reorder the clauses and the recursive arm's obligation is quietly stated
    // about a terminating one.
    ctx.fail(&.{ "check", "tests/cases/definition/termination/arm-mismatch.b4m" }, "tests/cases/definition/termination/arm-mismatch.b4m:17:1: error: `termination:` entry 3 is `_`, but clause 2 of 'fib' RECURSES — a recursive arm needs `{theorem, predicate}`\n");
    ctx.fail(&.{ "check", "tests/cases/definition/termination/not-recursive.b4m" }, "tests/cases/definition/termination/not-recursive.b4m:15:1: error: `termination:` entry 2 names a theorem, but clause 1 of 'twice' does not recurse — a terminating arm takes `_`\n");

    // CROSS-ARM recursion: a call from one recursive arm landing in another. The recursive
    // arms share ONE generated predicate, each arm's calls guarded by its own condition, so
    // the negative arm's obligation follows from the positive arm's. Naming two predicates
    // is refused, since a per-arm predicate is circular across the arms.
    ctx.okSilent(&.{ "check", "tests/cases/definition/termination/cross-arm.b4m" });
    ctx.fail(&.{ "check", "tests/cases/definition/termination/two-predicates-bad.b4m" }, "tests/cases/definition/termination/two-predicates-bad.b4m:19:1: error: `termination:` entries 2 and 3 name different predicates, but 'twice' has several recursive arms, which share ONE grounded predicate (a call from one arm may land in another) — name the same predicate in every entry\n");

    // A HOLE named as the obligation is cited like any fact, so one stating the WRONG
    // obligation is reported with both sides, located at the `termination:` entry.
    ctx.fail(&.{ "check", "--draft", "--library", "tests/cases/definition/library-termination-hole" }, "tests/cases/definition/library-termination-hole/wrong.b4m:21:3: error: step claims 'forall n: N; n != Z -> gGrounded(n)' but the axiom derives 'forall n: N; gGrounded(n)'\n");

    // The named theorem must STATE the obligation. A theorem that resolves and is true but says
    // something else settles nothing — and both sides are shown, since the author never wrote
    // the obligation. The block stages a citation of the entry, so plain `check` catches it.
    ctx.fail(&.{ "check", "--library", "tests/cases/definition/library-termination-mismatch" }, "tests/cases/definition/library-termination-mismatch/wrong.b4m:25:27: error: step claims 'forall n: N; positive(n) -> gGrounded(n)' but the theorem derives 'forall a: N; unrelated(a)'\n");

    // A `lemma` may be named in `termination:`/`totality:` or on the right of a model's `<-`:
    // the block stages a citation of it (the model demands it), so it is PROVED, not excused —
    // a broken proof fails where it is written.
    ctx.okSilent(&.{ "check", "tests/cases/lemma-dischargers/termination_lemma_ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/lemma-dischargers/termination_lemma_bad.b4m" }, "tests/cases/lemma-dischargers/termination_lemma_bad.b4m:31:4: error: step claims 'forall n: N; positive(n) -> gGrounded(n)' but the axiom derives 'forall a: N; unrelated(a)'\n");
    ctx.okSilent(&.{ "check", "tests/cases/lemma-dischargers/model_lemma_ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/lemma-dischargers/model_lemma_bad.b4m" }, "tests/cases/lemma-dischargers/model_lemma_bad.b4m:23:4: error: step claims 'forall a: Thing; combine(ZED, a) = a' but the axiom derives 'forall a: Thing; forall b: Thing; combine(a, b) = combine(b, a)'\n");

    ctx.fail(&.{ "check", "tests/cases/definition/consistency_arity_bad.b4m" }, "tests/cases/definition/consistency_arity_bad.b4m:9:12: error: definition_consistency expects either a constructor split (`forall …; (k = <base> and k = <step>(n)) -> …`) or conditions containing a proposition and its negation; this goal is neither\n");

    // a schema instantiated at a lambda CAPTURING an enclosing `fix b`: the schema's own
    // accelerant steps then run over a body mentioning a free `b` belonging to the
    // INSTANTIATING file. Every accelerant that abstracts free fvars must carry the
    // caller-scope binding (Synthetic.fvar_binds — only `specialize` did), or the
    // re-elaborated synthetic fails "unknown identifier 'b'" against the schema's file.
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_inherited_fvar.b4m" });

    // polynomial(field): the accelerant over a FIELD theory (bare ONE constant,
    // not the ℤ succ-tower). Guards field.b4m's ring-lemma shims + swaps resolving
    // by bare name in field's scope, and the additive-inverse cancellation of the
    // bare ONE atom (ONE + neg(ONE) → 0). Strict cert + --fast parity.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/polynomial_field.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_field.b4m" });
    // a wrong coefficient (q+q claimed = 3·q) is still rejected: q+q expands to
    // add(q, q), 3·q to add(q, add(q, q)) — real repeated-addition arithmetic.
    ctx.fail(&.{ "check", "tests/cases/tactics/polynomial/polynomial_coeff_bad.b4m" }, "tests/cases/tactics/polynomial/polynomial_coeff_bad.b4m:21:12: error: polynomial: sides expand differently: 'add(q, q)' vs 'add(q, add(q, q))'\n");

    // `ext(theory)`: the extensionality tactic, one tactic over two models —
    // reduce an equation to its pointwise obligation via the theory's
    // extensionality lemma, unfold the operators, close the residue. SET model
    // (propositional residue → tautology); emits kernel steps.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/extensionality/extensionality_set.b4m" });
    // FUNCTION model (equational residue → rewrite join) — same `ext` tactic.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/extensionality/extensionality_function.b4m" });
    // a FALSE set identity: the pointwise residue has a countermodel, so ext
    // declines with a located error (exit 1) — never accepts a false equation.
    ctx.fail(&.{ "check", "tests/cases/tactics/extensionality/extensionality_bad.b4m" }, "tests/cases/tactics/extensionality/extensionality_bad.b4m:21:12: error: extensionality: could not close the pointwise obligation propositionally (is the identity true?)\n");

    // `model`: structure reuse. The source theory (a carrier + op + left-unit +
    // one proven theorem) is modeled by a concrete sort, and its theorem
    // transfers, remapped through the model.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_source.b4m" });

    // --fast trusts the transfer wholesale (remap the source theorem, α-match the
    // goal, taint accelerated: model) — checks nothing about the source proof.
    ctx.ok(&.{ "check", "--fast", "tests/cases/model/model_transfer.b4m" },
        \\OK: 17 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );
    // default (strict) MATERIALIZES the remapped source proof as a synthetic
    // kernel-checked theorem (suppressed from the count) and cites it — so it
    // passes with NO taint. The transfer is genuinely kernel-verified.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_transfer.b4m" });

    // DEPENDENCY WALK: transferring a source theorem whose proof cites ANOTHER
    // source theorem forces strict materialization to recurse into it (memoized —
    // the shared dependency materializes once across both cites). Kernel-checked.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_recurse.b4m" });
    // `--fast-only model` ADMITS the transfer (its statement α-matches the claim; the source
    // proof is NOT re-materialized), disclosed via the NOT-FULLY-VERIFIED banner. Scoped to
    // `model` so the banner lists just that word.
    ctx.ok(&.{ "check", "--fast-only", "model", "tests/cases/model/model_recurse.b4m" },
        \\OK: 19 declarations, 2 facts proved
        \\  — fast-checked
        \\
    );

    // MATERIALIZATION CITATION RULE: a materialized model proof may cite another
    // materialized theorem; a substitution-INVARIANT theorem/axiom (as-is, walk
    // ends); or a substituted axiom mapped (to a theorem OR an axiom). It may NOT
    // cite a fact the substitution AFFECTS but the model doesn't map.
    // OK exercises invariant-theorem + invariant-axiom + axiom→theorem + axiom→axiom:
    ctx.okSilent(&.{ "check", "tests/cases/model/model_cite_ok.b4m" });
    // BAD leaves an affected axiom (opUnitRight, cited by the transferred proof) unmapped →
    // rejected. In the demand path an unmapped source axiom stays the SOURCE axiom under the
    // transfer (applyModel = identity), so its formula fails to match the transferred step's
    // relativized claim — the rejection surfaces at that source citation.
    ctx.fail(&.{ "check", "tests/cases/model/model_cite_bad.b4m" }, "tests/cases/model/model_cite_source.b4m:47:8: error: ThingModel@unitCollapsesAndMarks: step claims 'forall b: Thing; combine(b, NEUTRAL) = b' but the axiom derives 'forall a: Sort; op(a, UNIT) = a'\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:\n    model ThingModel, declared in tests/cases/model/model_cite_bad.b4m\n");
    // a model maps only the source theory's AXIOMS; mapping a source THEOREM (which
    // materializes through the mapped axioms) is misuse and rejected at that mapping.
    ctx.fail(&.{ "check", "tests/cases/model/model_maps_theorem_bad.b4m" }, "tests/cases/model/model_maps_theorem_bad.b4m:22:3: error: model maps only axioms; 'src.leftUnit' is a theorem — it materializes through the mapped axioms, so drop this mapping\n");

    // a transparent (`macro`) symbol cannot be a model mapping source/target — it
    // rides along on the primitives in its body (which the model maps); nominally
    // remapping its NAME would ignore the definition (definition-blind, unsound).
    ctx.fail(&.{ "check", "tests/cases/model/model_define_source_bad.b4m" }, "tests/cases/model/model_define_source_bad.b4m:19:3: error: 'source.TWICE' is a transparent `macro` symbol — it rides along on the primitives in its body and cannot be a model mapping source; map those primitives instead\n");

    // …but a macro'd TARGET is legitimate: mapping a source symbol ONTO a defined
    // target EXPRESSION works — the target expands to its body during transfer, so
    // `source.UNIT: DOUBLED` yields combine(ZED, ZED) in the materialized theorem.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_define_target.b4m" });

    // GUARDED model (`model … where <pred>`): the transfer is RELATIVIZED — every
    // carrier ∀ gains `guard(x) ->` — and strict materialization discharges the
    // guard obligation at each apply_at over a guarded universal (recursing on
    // the instantiation term: constant → base closure fact; eigenvariable → the
    // in-scope `assume guard(a)`; composite → a closure fact + recursion). Fully
    // kernel-checked, no taint.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_source.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded.b4m" });

    // `arithmetic(A <- B)` on a model citation: steps about A's sort cite B's laws, at any depth;
    // a step about another sort keeps its own.
    ctx.okSilent(&.{ "check", "tests/cases/model/substitute/substitute.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/substitute/substitute_assoc_commut.b4m" });
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_assoc_commut_missing_bad.b4m" }, "IntRatsAreInt@assoc_commut");
    // a substituted theory that lacks a law the step cites is named as the theory to complete
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_law_missing_bad.b4m" }, "cites 'addLeftSwap', but 'tests/cases/model/substitute/partial_laws.b4m', the theory this step takes its laws from, does not state it");
    // strict only: `--fast` admits the transfer by its statement, which is true
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_missing_bad.b4m" }, "step claims 'forall b1: Rat; forall b2: Rat; forall b3: Rat; add(add(b1, b2), b3) = add(b1, add(b2, b3))' but the theorem derives 'forall n1: Rat; isInteger(n1) ->");
    for ([_][2][]const u8{
        .{ "tests/cases/model/substitute/substitute_wrong_sort_bad.b4m", "the model sends 'Int' to 'Rat', but 'peano' is about 'Nat'" },
        .{ "tests/cases/model/substitute/substitute_twice_bad.b4m", "`arithmetic` steps about 'Int' are already substituted in this citation" },
        .{ "tests/cases/model/substitute/substitute_other_tactic_bad.b4m", "a model citation ends in `arithmetic(A <- B)`, `polynomial(A <- B)` or `assoc_commut(A <- B)` entries; 'simplify' is none of them" },
    }) |case| {
        ctx.failContains(&.{ "check", case[0] }, case[1]);
        ctx.failContains(&.{ "check", "--fast", case[0] }, case[1]);
    }
    // strict only: `--fast` admits the transfer without walking it, so no step is seen at all
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_unused_bad.b4m" }, "no `polynomial` step of this transfer is about the sort of 'integer'; drop the substitution");
    // two citations writing the same entries share a substituted model; each is judged by its own
    // theorem's proof, so one transfer's use does not cover the other's unused entry
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_unused_shared_bad.b4m" }, "substitute_unused_shared_bad.b4m:30:39: error: no `assoc_commut` step of this transfer is about the sort of 'integer'");
    ctx.failContains(&.{ "check", "tests/cases/model/substitute/substitute_unused_shared_bad.b4m" }, "substitute_unused_shared_bad.b4m:39:7: error: no `arithmetic` step of this transfer is about the sort of 'integer'");
    // A guarded transfer that applies an axiom at a mapped constant or operation owes the target
    // sort's guard of it, and only a nomination on the mapping can supply it. With none, the
    // rejection lands on the mapping in the model's own file and names the form to add.
    ctx.fail(&.{ "check", "tests/cases/model/guarded/model_guarded_noclose.b4m" }, "tests/cases/model/guarded/model_guarded_noclose.b4m:20:3: error: model 'ThingModel' maps `source.UNIT` onto 'ZED', a value of a refined sort, but nominates no fact proving its guard 'good(ZED)', which the transfer ThingModel@opUnitAtUnit needs. Name the fact on the mapping: `source.UNIT: ZED(<fact>)`\n");
    ctx.fail(&.{ "check", "tests/cases/model/guarded/model_guarded_noclose_operation.b4m" }, "tests/cases/model/guarded/model_guarded_noclose_operation.b4m:20:3: error: model 'ThingModel' maps `source.op` onto 'combine', into a refined sort, but nominates no closure fact proving its guard 'good(combine(ZED, a))', which the transfer ThingModel@opUnitLeftTwice needs. Name the fact on the mapping: `source.op: combine -| <fact>`\n");
    // BOUNDARY fixtures (all now handled): a guarded transfer of a proof that
    // unpacks an existential witness surfaces `guard(w)` from the relativized
    // `∃x; guard(x) and P(x)` conjunct (and re-guards a matching `witness`);
    // a case split re-emits common_conclusion + arm hypotheses. (Sources check fine too.)
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_witness_source.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_witness.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_case_source.b4m" });
    // case split (common_conclusion + hypothesis) now materializes guardedly.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_case.b4m" });
    // SAME-FILE guarded model: the source theory and the model share one file (the
    // paradigm subgroup case — H ⊆ G on one carrier). Mapping sources are bare
    // (unqualified) names resolved locally; no import/two-file split required.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_samefile.b4m" });
    // AUTO-WEAKENING: a source axiom that holds unconditionally on the carrier,
    // mapped to ITSELF, has its relativized obligation (`inH(a) -> P(a)`)
    // synthesized by the materializer as a free weakening — no hand-written
    // relativized copy. (∀a;P(a) ⊢ ∀a; guard(a)->P(a).)
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_weaken_source.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_weaken.b4m" });
    // MULTI-BINDER auto-weakening: an unconditional axiom over N carrier binders
    // (here 2), mapped to itself, weakened by nested fix/assume with one chained
    // apply_at at the core. Needed for group axioms like opAssoc (3 binders).
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_weaken_multi_source.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_weaken_multi.b4m" });
    // the paradigm case end to end: a SUBGROUP modeling its own group's carrier —
    // same-file guarded model + auto-weakening (opIdentityLeft mapped to itself) +
    // inH(E) proved by contradiction from the definitional subgroup axioms.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_subgroup.b4m" });
    // THE MODEL STACK end to end over std/group + std/group/subgroup:
    //  - a subgroup inH of a group; the 8-theorem group corpus transfers onto H
    //    through HSubGroup→HGroup (each `group.X` discharged by a lemma transferring
    //    `subgroup.X` through HSubGroup).
    //  - K < H < G: a subgroup inK OF the subgroup H; the same stack (KSubGroup→
    //    KGroup) transfers three group theorems onto the sub-subgroup K. Composes
    //    on existing machinery (flattened single-guard K = Grp where inK, inK ⊆ inH).
    // Exercises the DIRECT-MAPPED-axiom transfer (group.opAssoc, an axiom, discharged
    // by a model-transferred lemma → cite the mapped discharge, not materialize a proof).
    ctx.okSilent(&.{ "check", "tests/cases/model/model_subgroup_transfer.b4m" });
    // GUARD-ARITY PROJECTION: the same subgroup theory modeled onto a target whose BASE SORT
    // IS ITSELF REFINED. `Sub = Grp where inSubgroup` has one qualifier and its proofs claim
    // that one guard; `EvenPerm = Perm where inAlternating` over `Perm = Fn where invertible`
    // has two, so each transferred binder relativizes to their conjunction. Before
    // `Prove.projectBlockGuard` this failed INSIDE subgroup.b4m's own proof ("step claims
    // 'inAlternating(g)' but the hypothesis derives 'inAlternating(g) and invertible(g)'"), so
    // a source theory could only be modeled onto a universal base. Complements the fixture
    // above, which works precisely BECAUSE its base sort is universal.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_refined_base.b4m" });
    // A CITED REF THAT IS ONE CONJUNCT OF ITS ANTECEDENT. The source proof discharges a law over
    // its single-qualifier sort with that one guard as a `specialize` ref; onto a target with two
    // qualifiers (nested or conjoined) the transferred antecedent is their conjunction, discharged
    // whole at the call site. With a qualifier of the constant not nominated it stays unproved.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_conjunct_ref_nested.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_conjunct_ref_conjoined.b4m" });
    ctx.fail(&.{ "check", "tests/cases/model/guarded/model_guarded_conjunct_ref_bad.b4m" },
        "tests/cases/model/guarded/model_guarded_conjunct_ref_source.b4m:28:44: error: M@keepAtTheConstant: instantiate: expected premise 'p(D) and q(D)', got 'p(D)'\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:\n    model M, declared in tests/cases/model/guarded/model_guarded_conjunct_ref_bad.b4m\n");
    // facts stated over the middle sort of a refinement of a refinement keep their premises
    // between their binders: a discharger is weakened, and a closure applied at a composite term,
    // with each premise met as its binder is applied.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_interleaved.b4m" });
    // a DEFINITION paired (`<-`) under a guarded model: the clause is cited weakened to the guard.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_definition.b4m" });
    // a DISJUNCTIVE guard the transfer owes: one side from the refined sort is enough, and with neither
    // it stays unproved.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_or_guard.b4m" });
    ctx.fail(&.{ "check", "tests/cases/model/guarded/model_guarded_or_guard_bad.b4m" },
        "tests/cases/model/guarded/model_guarded_or_guard_source.b4m:21:20: error: cannot discharge the guard premise 'flagged(a) or flagged(b)' at this call site\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:\n    model BigIsBase, declared in tests/cases/model/guarded/model_guarded_or_guard_bad.b4m\n");
    // THE SUBSUMED-ANTECEDENT ARM of auto-weakening, the converse of the transfer above.
    // `std/permutation/symmetric.b4m` models the normal-subgroup theory onto A_n with the
    // ambient sort `SymPerm = Perm where hasFiniteSupport` over `Perm = Fn where invertible`.
    // Group theory's `opInverseLeft` is UNCONDITIONAL, but its permutation discharger
    // (`function.inverseLeft`) needs `invertible(f)` — which the two-qualifier guard chain
    // already carries as a conjunct. Before the fix emitWeakening classified the goal's
    // conjunction as an injected guard, stripped it, and then found the cores differed
    // (the source still led with `invertible(f) ->`), so it bailed. Now it consumes both and
    // projects the antecedent back out of the guard to modus_ponens it.
    ctx.okSilent(&.{ "check", "std/permutation/symmetric.b4m" });
    // A FIXED-CONSTANT DEVELOPMENT REACHED AT A VARIABLE ELEMENT. std/group/order.b4m proves a
    // corpus about a fixed element A of fixed order N (three order axioms); the model maps A/N
    // onto a local element and its order and discharges those axioms from a `hasOrder`
    // hypothesis, so the corpus transfers. This fixture IS the entry point — without it the
    // section looks like dead code (nothing in std cites it) and gets re-proved by hand.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_element_order.b4m" });
    // A TRANSFERRED PROOF'S BINDERS ARE CHECKED FOR SHADOWING IN THEIR OWN FILE: a source binder
    // `e` is no shadow of the target file's constant `e`.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_binder_spelled_like_a_target_name.b4m" });
    // LAGRANGE AT AN ARBITRARY SUBGROUP. std/group/coset.b4m and std/group/lagrange.b4m are
    // written over ONE predicate `inSubgroup` with the three criteria as axioms — which is a
    // MODEL SOURCE, not a restriction to one subgroup. Mapping it onto the CYCLIC subgroup
    // (criteria from std/group/generated.b4m) transfers the coset algebra AND the counting
    // theorem in one line each. The fixture is the entry point the chapter lacked.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_lagrange_at_a_subgroup.b4m" });
    // A SOURCE SCHEMA AT THE CITER'S OWN PREDICATE. `[using model(M) src.sch(args)]` now parses
    // (a model-cited schema takes its instantiation args after the cited name, the same slot
    // `instantiation NAME(args)` uses), and a PROVEN source schema may be discharged with `<-`
    // (a plain theorem materializes through the mapped axioms; a theorem SCHEMA cannot, since an
    // instantiation is per-instance proof). What the citer gets is the DISCHARGING schema's
    // statement instantiated — the claim is matched against the instance, so a weaker discharge
    // yields only the weaker fact, and --axioms names the discharge, never the source schema.
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema_at_a_chosen_predicate.b4m" });
    // `instantiation` written inside a model citation: ONE error, at the word, saying to drop it
    // (exact stderr, so a cascade into the substitutions list fails the gate). Both modes.
    inline for (.{ &[_][]const u8{ "check", "tests/cases/model/schema/model_schema_with_instantiation_bad.b4m" }, &[_][]const u8{ "check", "--fast", "tests/cases/model/schema/model_schema_with_instantiation_bad.b4m" } }) |args| {
        ctx.fail(args, "tests/cases/model/schema/model_schema_with_instantiation_bad.b4m:64:31: error: drop `instantiation`: a `model(…)` citation takes a schema's arguments right after its name, `[using model(…) src.sch(args)]`\n");
    }
    // A schema instantiated at another sort without its model: the mismatch names the model in
    // the file that maps the parameter's sort onto the argument's. Both modes.
    ctx.failContains(&.{ "check", "tests/cases/model/schema/schema_at_another_sort_without_model_bad.b4m" }, "cite it through the model that maps one onto the other, `[using model(WidgetThing) src.sch(args)]`");
    ctx.failContains(&.{ "check", "--fast", "tests/cases/model/schema/schema_at_another_sort_without_model_bad.b4m" }, "cite it through the model that maps one onto the other, `[using model(WidgetThing) src.sch(args)]`");
    // A MODEL CITED FROM ANOTHER FILE. A qualified model name (`I.M`) resolves the qualifier to
    // an import and looks M up in THAT file's namespace. The owner file deliberately proves
    // NOTHING off its model, so the user's theorem exists only because the model itself crossed
    // the boundary — not because a named theorem was aliased (the pattern that had masked the
    // limitation: std/ring.b4m proves off `AdditiveGroup`, and consumers alias those theorems).
    ctx.okSilent(&.{ "check", "tests/cases/model/model_cited_across_files_user.b4m" });
    // ONE-REF `rewrite` = CONGRUENCE: `[by rewrite EQ]` takes the claim's own reflexive
    // instance as its target, so `f(A) = f(B)` from `A = B` is ONE step instead of two. The
    // two-ref form is unchanged — rewriting inside an already-proved fact is a different move.
    ctx.okSilent(&.{ "check", "tests/cases/kernel/rewrite/one-ref-congruence.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/kernel/rewrite/two-ref-still-works.b4m" });
    // A SCHEMA TRANSFERRED THROUGH A MODEL, at a predicate of the citer's own. Two theorems over
    // one model differing ONLY in whether the cited theorem takes a predicate parameter: the
    // plain one always transferred, the schema did not. A schema instance runs passes in BOTH
    // spaces (statement in target terms, a source-space pass over its body), so its args must be
    // bound TWICE — once per space. Binding once and reusing that map made a generator param's
    // `arg_sorts` say `Thing` while the body's binder said `Elem`, and the rejection landed
    // inside the SOURCE file.
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema_transfer.b4m" });
    // the schema's parameter sort is an ALIAS in its own file, fetched by the citation alone.
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema_aliased_sort.b4m" });
    // WHAT IS NOT A SORT. `Prop` was demoted from a sort (a sort is a domain of individuals;
    // propositions are not), and `pred`/`oper` declare CALLABLES, which have signatures rather
    // than sorts. All three are rejected in binder position, each naming the actual rule —
    // first-orderness is exactly "a binder's sort must be a term sort", which is why schemas
    // exist. `Prop` stays legal as a schema parameter's RESULT.
    ctx.fail(
        &.{ "check", "tests/cases/sorts/sorts_reject_prop_binder.b4m" },
        "tests/cases/sorts/sorts_reject_prop_binder.b4m:19:44: error: a binder cannot range over 'Prop': propositions are asserted about individuals, not quantified over (only a schema PARAMETER may be predicate-shaped)\n",
    );
    ctx.fail(
        &.{ "check", "tests/cases/sorts/sorts_reject_callable_as_sort.b4m" },
        "tests/cases/sorts/sorts_reject_callable_as_sort.b4m:16:36: error: 'marks' is not a sort\n",
    );
    ctx.fail(
        &.{ "check", "tests/cases/sorts/sorts_reject_func_as_sort.b4m" },
        "tests/cases/sorts/sorts_reject_func_as_sort.b4m:12:36: error: 'f' is not a sort\n",
    );
    // ...and the bare form, OUTSIDE a schema body, is an authoring error: there is nothing to
    // instantiate at. Diagnosed with both fixes named.
    ctx.fail(
        &.{ "check", "tests/cases/model/schema/model_schema_bare_cite_rejected.b4m" },
        "tests/cases/model/schema/model_schema_bare_cite_rejected.b4m:33:31: error: 'specialIsWitnessed' transfers as a SCHEMA, so it must be instantiated: either name the arguments at the cite (`[using model(M) specialIsWitnessed(<arg>…)]`) or cite it from inside a schema body whose own parameters stand in for its\n",
    );
    // A MODEL IS AN OVERLAY OVER THE WHOLE UNIVERSE, not scoped to one file (user ruling
    // 2026-09-26): the block names entities from THREE namespaces (top's, mid's and base's
    // aliases — the same entities by origin), and transferring top.unitFourth remaps the
    // BORROWED theorems down a two-hop alias chain (top.unitThrice → mid, whose proof cites
    // mid.unitTwice → base): each alias binds, under the model, to the transferred copy
    // keyed on the ORIGIN file, re-proved there. Regression: an alias used to bind to the
    // universe origin, handing the transferred proof base's untransferred `op(U, U) = U`
    // against a target-sort claim (found modeling std/group/sequence onto Perm).
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_borrowed.b4m" });
    // ... and a cite whose namespace is otherwise UNTOUCHED: `[using model(M) mid.unitThrice]`
    // where `mid` re-exports base by alias only, so the model block never names it. The cite
    // DEMANDS the import (racked FetchTask, suspend), like every other qualified reference.
    // Regression: a passive ident lookup → "unknown namespace 'mid'" (found citing
    // std/group/listing.b4m, an alias-only re-export, from std/integer/mod-n-listing.b4m).
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_cite_untouched_namespace.b4m" });
    // a mapping onto a MACRO, written at the root, carries to the aliases of the name it maps.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_define_target_alias.b4m" });
    // ... a GUARDED transfer of a theorem proved by integer induction whose predicate mentions
    // the fixed element: the induction instance's lambda arg carries the guarded variable, so the
    // instance gets `assume good(x)` wrappers for the args' free variables too (freeFvarParams) —
    // its body's inner `specialize` needs that guard. Regression: "cannot discharge the guard
    // premise 'good(x)'" inside std/integer.b4m's induction body.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_instance_free_var.b4m" });
    // ... and a `model(M) schema(args)` citation whose lambda captures a variable bound at a
    // refined sort: the captured variable becomes a guarded instance parameter, its guard
    // discharged at the citing step, in both modes. Regression: "cannot discharge the guard
    // premise 'invertible(compose(g, at(s, ZERO)))'".
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_captured_refined.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/model/guarded/model_guarded_captured_refined.b4m" });
    // ... and a transferred proof whose step cites another file's theorem with
    // `[using theory(I) thm]`: the import cite resolves to the TRANSFERRED copy, as `by cite` does.
    // Regression: it handed the kernel the untransferred source statement.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_import_cite.b4m" });
    // a schema instantiated by QUALIFIED name from another file: its parameter sorts are
    // demanded in the SCHEMA's namespace first. Regression: "unknown sort" at the declaration.
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_qualified_instantiation.b4m" });
    // ... and the overlay's CONSISTENCY condition: a model that maps the symbols but leaves
    // base's axiom undischarged is REJECTED when the transfer reaches it two hops down —
    // the unmapped axiom stays in source terms and fails to match the relativized claim.
    ctx.fail(&.{ "check", "tests/cases/model/alias/model_alias_borrowed_bad.b4m" }, "tests/cases/model/alias/model_alias_borrowed_base.b4m:12:4: error: Undischarged@unitTwice: step claims 'forall a: T; add(Z, a) = a' but the axiom derives 'forall a: S; op(U, a) = a'\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:\n    model Undischarged, declared in tests/cases/model/alias/model_alias_borrowed_bad.b4m\n");

    // TWO ALIASES OF ONE ORIGIN, PLAYING TWO ROLES — a model maps one and must leave the other
    // alone. `model_alias_two_roles_source.b4m` declares `sort Value = b.Thing` and
    // `sort Tag = b.Thing`; the model sends the VALUE role to `Target` and leaves the TAG role at
    // `Thing`. THE INTENDED READING (user ruling 2026-12-08) is that a `:` mapping binds the NAME
    // it is given, lexically — alias collapse at DECLARATION is correct and stays, but `model`
    // should not re-interpret the alias's TARGET and so drag every other alias of that origin
    // along.
    //
    // HOW: alias-collapse gives `Value` and `Tag` ONE Index, so the Index-keyed overlay alone
    // has one key for both names and `applyModel` had to answer the same for each — mapping
    // `Value` moved `Tag`, and `tag_below` read as taking the mapped sort. A model now also
    // maps the `(namespace, name)` pairs its block writes and nothing else — `IdentKV.modelImage`
    // and `FactKV.modelImage` resolve by that key, climbing an alias one hop at a time.
    // Regression: the minimal trigger was a `forall` binder at the UNMAPPED role, failing at
    // the transferred STATEMENT rather than at any proof step.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_two_roles.b4m" });

    // ... and the full spec at the integration level: a root with TWO sibling aliases plus a
    // THIRD aliasing one of them, and a model mapping exactly one name. The three transfers
    // in `model_alias_lexical_chain_user.b4m` land in two places — the mapped name AND the
    // one chained off it arrive over `NewSort` (the chain follows one `IdentKV.Done.via` hop
    // at a time), the SIBLING arrives unchanged over `BaseSort`. Regression: the sibling used
    // to arrive over `NewSort` too, and the chained one could not follow at all because the
    // alias edge was consumed by collapse and recorded nowhere.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_lexical_chain_user.b4m" });

    // ... and the two-roles trick at the shape it was built for: a Cauchy-product theorem —
    // `polynomial(real)` steps included — over `sort Value = real.Real`, transferred to ℂ by
    // mapping only that alias. The model block spans `src`, `real` AND `series`: a transfer
    // re-proves the source body, so every namespace that body reaches (a tactic certificate
    // citing `real.mulZeroRight`; an `theory(series)` cite) needs its `<-`s, not only the one
    // the mapped alias lives in. Pins that a cross-namespace block of this shape transfers and
    // rests on ℂ's axioms.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_two_roles_series.b4m" });
    // ... and with one `series` `<-` missing, the rejection names WHICH `Series` each side
    // means: the same name for two sorts is qualified by the import that declares it.
    ctx.failContains(
        &.{ "check", "tests/cases/model/alias/model_alias_two_roles_series_unmapped.b4m" },
        "step claims 'forall s: cseries.Series; forall k: Nat; cseries.sumUpTo(s, succ(k)) = complex.add(cseries.sumUpTo(s, k), cseries.term(s, k))' but the axiom derives 'forall s: series.Series; forall k: Nat; series.sumUpTo(s, succ(k)) = real.add(series.sumUpTo(s, k), series.term(s, k))'",
    );

    // ... and the two roles spelled in DIFFERENT FILES: the value role through `value`'s aliases
    // (sort, operation AND axiom), the bound role through the base's own names, one source
    // theorem reaching both. The model names only `value.*`, so the transferred theorem lands
    // with the value role on `T`/`tadd` and the bound role untouched — including every citation
    // of `base.addComm` inside the source proof, though `value.vaddComm` collapses to that fact.
    // Regression: a `<-` keyed by Index redirected the bound role's citation too, and the
    // Index-keyed fallback moved `base.R` because no mapped name shared its namespace.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_two_roles_cross.b4m" });

    // AN ALIAS OF A DEFINITION SYMBOL CARRIES ITS CLAUSES. `oper sub = base.sub` lets the aliasing
    // file cite `[by definition(0) sub]` — the clause `definition{sub}{0}` it never declared resolves
    // as an alias of the base's — and lets a model discharge `value.sub <- tsub` arm for arm at the
    // alias's spelling. A two-role ℝ file leans on this to speak of `real.sub` in its own spelling.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_definition_clauses_value.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_definition_clauses.b4m" });

    // A SCHEMA DISCHARGED AT AN ALIAS: `value.every` aliases the base's axiom schema (over the
    // root sort `R`); the model discharges it with a local schema over `T`, and the transferred
    // proof's `instantiation every(fun x: Value => …)` must instantiate the DISCHARGING schema as an
    // ordinary universe instance — monomorphizing the base's schema under the model would leave
    // its root-spelled `R` in place against the lambda's `T`.
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_schema_discharge_value.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/alias/model_alias_schema_discharge.b4m" });

    // SCHEMA TRANSFER through a guarded model: a source induction SCHEMA (elemInduction) is
    // discharged by a local guard-relativized schema (goodInduction); a local schema cites it
    // `[using model(...) source.elemInduction]`, and INSTANTIATING that schema makes the step
    // the discharging schema's instance at the same argument (kernel-checked against the
    // claim). A transferred schema is an instantiation in disguise, so it stays strict under
    // `--fast model` (the summary reports no trusted word used).
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema_source.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/schema/model_schema.b4m" });
    ctx.ok(&.{ "check", "--fast-only", "model", "tests/cases/model/schema/model_schema.b4m" },
        \\OK: 16 declarations, 2 facts proved
        \\  — fast-checked
        \\
    );
    // RED: the transferring schema claims MORE than the discharging schema's instance gives
    // (the unguarded conclusion) — rejected as a claim/instance mismatch at the transfer step.
    ctx.fail(&.{ "check", "tests/cases/model/schema/model_schema_claim_bad.b4m" },
        \\tests/cases/model/schema/model_schema_claim_bad.b4m:49:12: error: the claim does not match the instance's conclusion:
        \\  claim:      good(ZED) -> (forall k: Number; good(k) -> good(k) -> good(next(k))) -> forall n: Number; good(n)
        \\  instance:   good(ZED) -> (forall k: Number; good(k) -> good(k) -> good(next(k))) -> forall n: Number; good(n) -> good(n)
        \\
    );
    // RED: a schema source must be discharged by a SCHEMA (matching predicate
    // parameter); a plain axiom cannot, and the model decl rejects it.
    ctx.fail(&.{ "check", "tests/cases/model/schema/model_schema_bad.b4m" }, "tests/cases/model/schema/model_schema_bad.b4m:24:27: error: 'notASchema' discharges a schema, so it must itself be a schema (with a matching predicate parameter)\n");

    // MODEL SYNTAX: `:` interprets a sort/symbol, `<-` discharges an axiom
    // obligation. The happy path uses both; the two rejection paths are hard errors.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_obligation_arrow.b4m" });
    // `:` on an axiom obligation → error, directing to `<-`.
    ctx.fail(&.{ "check", "tests/cases/model/model_axiom_colon_bad.b4m" }, "tests/cases/model/model_axiom_colon_bad.b4m:24:3: error: 'source.opUnitLeft' is an axiom obligation, not a sort/symbol — discharge it with `<-` (`source.opUnitLeft <- <local fact>`), not `:`\n");
    // `<-` on a sort/symbol → error, directing to `:`.
    ctx.fail(&.{ "check", "tests/cases/model/model_symbol_arrow_bad.b4m" }, "tests/cases/model/model_symbol_arrow_bad.b4m:22:3: error: 'source.op' is a symbol with no definition clauses, so there is nothing to discharge — map it with `:` (`source.op: <target>`), not `<-`\n");

    // DEFINITIONAL DISCHARGE: a definition block's clauses have no user-facing name, so a
    // `<-` whose SOURCE is a definition symbol discharges the whole clause set arm for arm
    // (`base.nadd <- madd`). This is what lets a concrete layer state its operations as
    // definitions — `--axioms` then reports them as DEFINITION rather than as assumptions —
    // while still modelling an abstract theory whose operations are likewise definitions.
    // The fixture transfers a theorem resting on EACH arm, so a mis-paired discharge fails.
    ctx.okSilent(&.{ "check", "tests/cases/model/definition/model_definition_discharge.b4m" });
    // A definitional axiom is overloadable ONLY by a definition: a bare `oper` plus a named
    // axiom has no arms to pair.
    ctx.fail(&.{ "check", "tests/cases/model/definition/model_definition_bad.b4m" }, "tests/cases/model/definition/model_definition_bad.b4m:23:16: error: 'madd' discharges the definition 'base.nadd', so it must itself be a definition block (a definitional axiom is overloadable only by a definition)\n");
    // ...and the two clause sets must be the same size, since the pairing is positional.
    ctx.fail(&.{ "check", "tests/cases/model/definition/model_definition_arity_bad.b4m" }, "tests/cases/model/definition/model_definition_arity_bad.b4m:20:16: error: 'madd' has 1 definition clause(s) but 'base.nadd' has 2 — a definitional discharge pairs them arm for arm\n");
    // The CITATION direction: `[using model(M) definition(N) src.f]` cites one clause of a
    // source definition, for a target that does NOT overload it (an opaque local oper). The
    // clause is then an assumption this file inherits, and `--axioms` says so.
    ctx.okSilent(&.{ "check", "tests/cases/model/definition/model_definition_cite.b4m" });
    // A source that cites a definition through an ALIAS of its symbol (`pred nonzero =
    // base.nonzero`), in the kernel spelling and as an accelerant head, transfers through a model
    // that discharges the definition at its root.
    ctx.okSilent(&.{ "check", "tests/cases/model/definition/definition_alias_transfer.b4m" });

    // ACCELERANT-THROUGH-GUARDED-MODEL boundary (RED characterization, one per
    // accelerant). Transferring a source theorem whose proof USES an accelerant
    // through a GUARDED model currently fails: the accelerant builds its synthetic
    // theorem at elaboration in the SOURCE space, blind to the model, so guarded
    // re-emission (which inserts `assume guard(a)` blocks) escapes an eigenvariable
    // from the synthetic theorem's citation. These pin the current failure; each
    // flips to a passing check once accelerants emit model-mangled synthetics.
    // (Counters #NN/$NN are stable per-file elaboration-order IDs.)
    // UNINSTANTIATED SCHEMA IS UNCHECKED (#93): this schema's body has a malformed step (a 4-ref
    // common_conclusion — the kernel's common_conclusion is binary), but the schema is NEVER instantiated. There is no
    // decl-time check anymore (a schema needn't be a universal; the per-instance proof is the only
    // gate), so the demand engine never checks this dead schema — the file passes. Consistent with
    // "uncited code isn't checked"; a future --library mode would catch it. Both modes pass (no
    // step is admitted → --fast adds only the "no trusted word used" note).
    ctx.ok(&.{ "check", "tests/cases/schema/schema_wellformed_bad.b4m" },
        \\OK: 13 declarations, 1 facts proved
        \\  — fully verified
        \\
    );
    ctx.ok(&.{ "check", "--fast", "tests/cases/schema/schema_wellformed_bad.b4m" },
        \\OK: 13 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );
    // the positive counterpart: a WELL-FORMED schema (proper `case` split)
    // passes the strict declaration-time check — the new pass must not reject
    // legitimate schemas.
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_wellformed_ok.b4m" });

    // ACCELERANT-SYNTHETIC transfer through a GUARDED model: the accelerant emits a
    // CONTEXT-FREE synthetic theorem in source space; the guarded materializer now
    // re-emits its citation cluster GUARD-BLIND (matching the unguarded synthetic)
    // and, when the whole proof is one such cluster concluding a carrier universal,
    // weakens that conclusion to the relativized statement. All seven transfer GREEN.
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_simplify.b4m" });

    // WHAT A MODEL CHECKS, and where its boundary falls. A transfer RE-PROVES the source
    // theorem under the mapping, and an un-overloaded entity maps to ITSELF — so a theorem
    // whose proof cites an UNDISCHARGED axiom fails by statement mismatch (the citation
    // stays in source space while the goal is in target space). The four fixtures differ
    // only in what the model maps:
    // the diagnostic names a line in std/ring.b4m, the SOURCE theory — match the message
    // without its location so an unrelated edit there does not break this test.
    ctx.failContains(&.{ "check", "tests/cases/model/discharge/omits_axiom_bad.b4m" }, "error: this step cites a fact the model does not discharge: it arrives over 'Ring', the model's SOURCE sort, while the proof is in 'T'. Add that fact's `<-` obligation to the model block — a transferred theorem may only cite source axioms the model discharges.");
    ctx.okSilent(&.{ "check", "tests/cases/model/discharge/omits_axiom_ok.b4m" });
    // …and a model is a FULL OVERLAY, not a filter scoped to its source theory: citing a
    // theorem from a theory the model does not touch is sound (identity on it), and citing
    // one it DOES map yields the mapped statement.
    ctx.okSilent(&.{ "check", "tests/cases/model/discharge/unrelated_theory_ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/discharge/overlay_applies_ok.b4m" });
    // The `--fast` boundary the warning in design/model-design.md names: a partial model
    // passes `--fast` and fails strict, because `--fast` never inspects which source axioms
    // the transferred proof reached.
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/model/discharge/omits_axiom_bad.b4m" });

    // COMPOSITION: inner (abstract) <- middle (models inner, re-exports as a transfer) <-
    // top (models middle, cites the transfer). The outer model owes every axiom the INNER
    // proof reaches. std does this in 40 places and had no test for it. Both failure shapes
    // name their cause and their FIX — a `<-` discharge for an axiom, a `:` mapping for a
    // symbol — rather than falling through to a bare sort mismatch in a file the author
    // never opened (PAINPOINTS.md).
    ctx.okSilent(&.{ "check", "tests/cases/model/composed/composed_ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/model/composed/composed_missing_axiom_bad.b4m" }, "tests/cases/model/composed/inner.b4m:19:39: error: this step cites a fact the model does not discharge: it arrives over 'Mid', the model's SOURCE sort, while the proof is in 'Top'. Add that fact's `<-` obligation to the model block — a transferred theorem may only cite source axioms the model discharges. If it is a THEOREM that another model `N` discharges an axiom with, the obligation is `N@<that axiom> <- <local fact>`.\n  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:\n    model MidIsBase, declared in tests/cases/model/composed/middle.b4m\n    model TopIsMid, declared in tests/cases/model/composed/composed_missing_axiom_bad.b4m\n");
    ctx.fail(&.{ "check", "tests/cases/model/composed/composed_missing_symbol_bad.b4m" }, "tests/cases/model/composed/middle.b4m:22:50: error: 'mop' is not mapped by the model: it still takes 'Mid', the model's SOURCE sort, while the proof is in 'Top'. Add its `:` mapping to the model block — a transferred proof may only mention symbols the model interprets.\n");
    // AN OBLIGATION NAMED THROUGH THE MODEL THAT OWES IT (`Model@axiom <- fact`): a middle layer
    // that discharges an axiom with a THEOREM leaves the outer model nothing to map, so the outer
    // block names the obligation. One model deep, then nested two and three deep.
    ctx.okSilent(&.{ "check", "tests/cases/model/through/one.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/through/two.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/through/three.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/through/four.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/through/schema_one.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/through/schema_two.b4m" });
    ctx.fail(&.{ "check", "tests/cases/model/through/three_missing_bad.b4m" },
        \\tests/cases/model/through/three_missing_bad.b4m:16:7: error: lemma 'threeOpAssoc' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)
        \\tests/cases/model/through/base.b4m:25:47: error: this step cites a fact the model does not discharge: it arrives over 'Two', the model's SOURCE sort, while the proof is in 'Three'. Add that fact's `<-` obligation to the model block — a transferred theorem may only cite source axioms the model discharges. If it is a THEOREM that another model `N` discharges an axiom with, the obligation is `N@<that axiom> <- <local fact>`.
        \\  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:
        \\    model OneIsBase, declared in tests/cases/model/through/one.b4m
        \\    model TwoIsOne, declared in tests/cases/model/through/two.b4m
        \\    model ThreeIsTwo, declared in tests/cases/model/through/three_missing_bad.b4m

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/three_skips_a_model_bad.b4m" },
        \\tests/cases/model/through/three_skips_a_model_bad.b4m:47:16: error: 'base' is not a theory imported by tests/cases/model/through/two.b4m

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/three_wrong_fact_bad.b4m" },
        \\tests/cases/model/through/three_wrong_fact_bad.b4m:15:7: error: lemma 'threeOpAssoc' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)
        \\tests/cases/model/through/base.b4m:23:20: error: regroupFour: step claims 'threeOp(threeOp(threeOp(a, b), c), d) = threeOp(threeOp(a, b), threeOp(c, d))' but instantiate derives 'threeOp(threeOp(a, b), threeOp(c, d)) = threeOp(threeOp(threeOp(a, b), c), d)'
        \\  note: re-checked through a model transfer; model stack, the source's side first and the consuming file last:
        \\    model OneIsBase, declared in tests/cases/model/through/one.b4m
        \\    model TwoIsOne, declared in tests/cases/model/through/two.b4m
        \\    model ThreeIsTwo, declared in tests/cases/model/through/three_wrong_fact_bad.b4m

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/two_colon_bad.b4m" },
        \\tests/cases/model/through/two_colon_bad.b4m:11:7: error: lemma 'twoOpAssoc' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)
        \\tests/cases/model/through/two_colon_bad.b4m:45:29: error: a 'Model@axiom' names an obligation, so it is discharged with '<-', not mapped with ':'
        \\tests/cases/model/through/two_colon_bad.b4m:52:18: error: reference not found: model 'TwoIsOne'

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/two_not_a_model_bad.b4m" },
        \\tests/cases/model/through/two_not_a_model_bad.b4m:46:3: error: 'one.oneOpRegroupFour' is not a model, so it owes no obligation

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/two_symbol_bad.b4m" },
        \\tests/cases/model/through/two_symbol_bad.b4m:46:17: error: the model 'one.OneIsBase' discharges no 'base.op' — after the '@', write an obligation as the left side of a `<-` in that model's block spells it

        \\
    );
    ctx.fail(&.{ "check", "tests/cases/model/through/schema_two_bad.b4m" },
        \\tests/cases/model/through/schema_two_bad.b4m:31:53: error: 'twoStartIsMarked' discharges a schema, so it must itself be a schema (with a matching predicate parameter)

        \\
    );
    // ...and the case the above does NOT cover: the leaked guard sits on the accelerant's own
    // ABSTRACTED PARAM, not on a composite term, so closure recursion dead-ends. `paramGuards`
    // must emit it as an outermost antecedent — and must decide that by the param's sort UNDER
    // THE MODEL, since the source sort is unrefined when the model introduces the refinement.
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_simplify_param_guard.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_assoc.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_assoc_commut.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_tautology.b4m" });
    // SOURCE/TARGET OVERLAP: a model whose target is also one of its sources. A synthetic is
    // built from TARGET-space terms, so its stamped symbols must be FINAL — re-interpreting
    // them doubles the mapping (`Thing: Part` with `Part = Thing where inPart` re-refines a
    // binder and doubles its guard; `Item: Bag`, `Bag: Box` carries a shifted `Bag` on to
    // `Box`). Both failed before `Accelerant.Builder` stamped `.universe`.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_overlap_refinement.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/model_overlap_shift.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_polynomial.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_arithmetic.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/model/accel/model_accel_extensionality.b4m" });

    // A GUARDED model transferring a theorem whose proof `specialize`s a LOCAL universal step.
    // The instance's param guards are injected in PARAM order and the args' free variables are
    // APPENDED after the schema's own params, so the chain is `head -> guard(freevar) -> hyp`
    // with the guard in position 1 — not a leading run. Discharging the first
    // (total - prems.len) antecedents as guards tried to discharge the HEAD, and NO guarded
    // model in the corpus could transfer such a theorem (which is nearly every inductive ℤ
    // proof). `withGuardPremises` now matches each antecedent by POSITION: take the next cited
    // ref when it matches, else synthesize a discharge.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_local_head_specialize.b4m" });

    // And a guarded model transferring a proof that restates an UNPACK block's opened body with
    // `[by hypothesis]`. A relativized `∃x: H` opens as `inH(w) and <body>`, so the restatement
    // must and_elim past the guard conjunct — `projectBlockGuard` handled `.fix`/`.assume` but
    // returned null for `.unpack`, breaking every ℤ-order theorem citing `lessThanHasAGap`.
    ctx.okSilent(&.{ "check", "tests/cases/model/guarded/model_guarded_unpack_hypothesis.b4m" });

    // A schema-arg lambda binding two DIFFERENT sorts (`fun i: Nat, v: Q => …`). The binder
    // grammar forced one sort for the whole list, so a spec over two sorts had no lambda form
    // — only instantiation at a bare predicate name, which forces pinning the varying
    // arguments as file-scope nullary opers.
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_lambda_mixed_sorts.b4m" });

    // PREDICATED SORT `sort H = G where inH` — binder positions: ∀/∃
    // inject the guard (implies/and), `fix h: H` carries it on the block (surfaced
    // by `[by predicate <lbl>]`, made the generalize antecedent), `unpack h: H`
    // gets it from the ∃'s conjunct. Pure sugar over the carrier; kernel-checked.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_binders.b4m" });
    // PREDICATED SORT — oper RESULT closure: `oper op2(a: H, b: H): H`
    // surfaces `inH(op2(x,y))` at each use, so `f(op2(h,h))` composes (the
    // subgroup-closure pattern). Gated by the arg-obligations; equivalent to an
    // explicit closure axiom. Kernel-checked.
    // Covers the surfacing from BOTH a `by cite` step and a `using specialize` one —
    // the latter regressed once, where `produceSpecialize`'s synthetic schema was
    // elaborated without the caller's `known` table and so could not see the surfaced
    // closure fact ("cannot discharge the guard premise 'inH(op2(h, h))'").
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_closure.b4m" });
    // ... and the two NEGATIVE controls that keep that fix honest: the surfacing applies ONLY
    // when the argument's own declared result sort carries the very qualifier the parameter
    // demands. A base-sorted result asserts nothing; a DIFFERENT refinement asserts nothing
    // about this one. Both must still owe the guard.
    ctx.fail(&.{ "check", "tests/cases/sorts/predicated_sort_closure_bad.b4m" },
        "tests/cases/sorts/predicated_sort_closure_bad.b4m:29:16: error: cannot discharge the guard premise 'inH(unrefined(h, h))' at this call site\n");
    ctx.fail(&.{ "check", "tests/cases/sorts/predicated_sort_wrong_qualifier_bad.b4m" },
        "tests/cases/sorts/predicated_sort_wrong_qualifier_bad.b4m:32:16: error: cannot discharge the guard premise 'inH(wrongRefinement(k, k))' at this call site\n");
    // PREDICATED SORT — EQUATION positions. A refined sort and its carrier denote the SAME
    // individuals, so an equation may compare an `H`-sorted term with a `G`-sorted one. The
    // live case is a refined-RESULT application against a refined BINDER's variable: the
    // binder desugars to a carrier-sorted variable plus a guard, the application keeps the
    // refined sort. `finish_eq` compared sorts by IDENTITY and rejected it. The negative keeps
    // it honest — unrelated sorts differ at the CARRIER and are still rejected.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_equation.b4m" });
    // ... and a REFINED-RESULT term as an `apply_at`/`specialize` WITNESS. Kernel terms are
    // carrier-level, but `sortOfTerm` read a oper's declared result sort raw — the one place
    // that invariant did not hold — so `forall y: G` could not be eliminated at `mkH(x): H`.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_apply_at_refined.b4m" });
    // A REFINED-BINDER equation is usable as a `simplify` rewrite RULE. Its equation sits
    // behind guard antecedents (`∀s: Rel; isFn(s) -> …`), the same shape a model transfer's
    // relativization produces — the rule-shape walk skipped those only under a model, so the
    // universe case reported "not an equation". The guards are not dropped: the negative twin
    // is a conditional equation whose condition is unprovable, and the kernel still rejects it
    // naming the real obligation.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/simplify_guarded_rule.b4m" });
    // ... and the control that keeps the witness-guard discharge honest: a BARE carrier
    // constant has no sort asserting its qualifier, so the rewrite stays rejected. If this
    // ever passes, `simplify` is inventing a guard rather than discharging one.
    ctx.fail(&.{ "check", "tests/cases/sorts/simplify_bare_witness_bad.b4m" },
        "tests/cases/sorts/simplify_bare_witness_bad.b4m:20:57: error: cannot discharge the guard premise 'isFn(k)' at this call site\n");
    // The REMAINING half, gated as failing so its diagnostic cannot drift: the pattern now
    // MATCHES a refined-RESULT argument (termSort lowers to the carrier), but
    // `EqCert.emitInstance` claims the guard-stripped opened form while the kernel's `apply_at`
    // derives the unstripped one. Each leaked guard needs discharging INLINE as it is opened.
    ctx.fail(&.{ "check", "tests/cases/sorts/simplify_refined_result_arg.b4m" },
        "tests/cases/sorts/simplify_refined_result_arg.b4m:33:16: error: cannot discharge the guard premise 'isFn(tr(i, j))' at this call site\n");
    ctx.fail(&.{ "check", "tests/cases/sorts/simplify_guarded_rule_bad.b4m" },
        "tests/cases/sorts/simplify_guarded_rule_bad.b4m:15:12: error: cannot discharge the guard premise 'bad(a)' at this call site\n");
    ctx.fail(&.{ "check", "tests/cases/sorts/predicated_sort_equation_bad.b4m" },
        "tests/cases/sorts/predicated_sort_equation_bad.b4m:16:64: error: expected sort 'H', got 'Other'\n");
    // PREDICATED SORT chain through `specialize`. The inner qualifier takes
    // the REFINED parent as its parameter (`pred inC(b: B)`), so `inC(c)` owes `inB(c)` by
    // itself; the canonical guard must list the parent first or the instance — which
    // re-elaborates that guard with `c` FREE and nothing taught — fails on a guard the formula
    // itself asserts. Fixed by making `qualifiersOf` dependency-ordered.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_chain_specialize.b4m" });
    // PREDICATED SORT chain: C = B where inC over B = A where inB — carrierOf walks
    // to the root A, qualifiers accumulate into the CANONICAL conjoined guard, so
    // ∀c: C desugars to ∀c: A; (inB(c) and inC(c)) -> … (parent first: dependency order).
    ctx.okSilent(&.{ "check", "tests/cases/sorts/predicated_sort_chain.b4m" });
    // REFINED-SORT GUARD DISCHARGE at an `apply_at` witness, model-free. The guard
    // `good(t)` an elim over `forall h: H` owes is discharged from a PRIOR STEP or a
    // `fix` eigenvariable's block guard (local), from an axiom at a CONSTANT witness,
    // or RECURSIVELY at a COMPOSITE witness whose closure axiom is itself refined.
    // These landed as a set in `8bd72be` and were never wired to a gate; the negative
    // is the one that matters — an undischarged guard must stay rejected, since
    // `forall h: H` may not be eliminated at a witness not shown to be in H.
    ctx.okSilent(&.{ "check", "tests/cases/sorts/refined_discharge_local.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/sorts/refined_discharge_const.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/sorts/refined_discharge_composite.b4m" });
    ctx.fail(&.{ "check", "tests/cases/sorts/refined_discharge_bad.b4m" }, "tests/cases/sorts/refined_discharge_bad.b4m:24:4: error: step claims 'f(c) = c' but apply_at derives 'good(c) -> f(c) = c'\n");
    // H ∩ K ≤ G (the 13e acceptance stress test): a MULTI-GUARD model — the intersection
    // as `Grp where inH and inK`, base facts via the parens list, per-predicate closures
    // via the `-|` comma list, auto-weakening over the conjoined guard, and composite-
    // witness discharge recursing through BOTH closures to the fix guard's conjuncts.
    ctx.okSilent(&.{ "check", "tests/cases/model/model_intersection.b4m" });

    // SOUNDNESS: even under --fast, the remapped source theorem must α-match the
    // goal — a flipped-equation goal is rejected (you can't prove what the source
    // theorem doesn't say).
    ctx.fail(&.{ "check", "--fast", "tests/cases/model/model_bad.b4m" },
        \\tests/cases/model/model_bad.b4m:27:12: error: the claim does not match the model transfer of 'source.opUnitLeftTwice':
        \\  claim:      forall a: Thing; combine(ZED, a) = combine(ZED, combine(ZED, a))
        \\  transfer:   forall a: Thing; combine(ZED, combine(ZED, a)) = combine(ZED, a)
        \\
    );

    // the polynomial tactic on a thin theory (no ring lemmas): it EMITS the certificate citing
    // the well-known lemmas by name (no produce-time lookup); the generated schema's ProveTask
    // then can't resolve them, failing "reference not found" at the `polynomial` step.
    ctx.fail(&.{ "check", "tests/cases/tactics/polynomial/polynomial_oracle.b4m" }, "tests/cases/tactics/polynomial/polynomial_oracle.b4m:28:12: error: the generated proof of this step cites 'mulDistributesOverAddRight', which is not in scope here; alias it from the theory that states it (`fact mulDistributesOverAddRight = <module>.mulDistributesOverAddRight`)\n");

    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_oracle.b4m" },
        \\OK: 7 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );

    // Regression: the lemma-free accelerated tactic normalizer distributes a wide-sum 4th
    // power (256 monomials); building each product reallocates the term pool,
    // which pool.args aliases — the old code read a dangling arg slice and
    // panicked. Must check clean under --fast (never crash).
    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_oob.b4m" },
        \\OK: 7 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );

    // ac on different multisets reports the mismatch (emits kernel steps, not accelerated)
    ctx.fail(&.{ "check", "tests/cases/tactics/ac/ac_bad.b4m" }, "tests/cases/tactics/ac/ac_bad.b4m:21:20: error: assoc_commut: sides have different summands: 'add(b, add(a, a))' vs 'add(b, a)'\n");

    // `assoc_commut` on a CUSTOM operator cites the laws named after it (emits kernel steps; the
    // laws are kernel-checked).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/assoc/assoc_commut_custom.b4m" });

    // `assoc_commut` names no laws: an argument is a located error. (Column 12: the rule word sits
    // after `[using `.)
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_commut_args_bad.b4m" }, "tests/cases/tactics/assoc/assoc_commut_args_bad.b4m:20:12: error: assoc_commut takes no arguments: it cites the laws named after the operator it reorders\n");

    // the bare assoc_commut form on a thin theory (no AC lemmas): it EMITS the certificate
    // citing the well-known AC triple by name (no produce-time lookup); the generated schema's
    // ProveTask can't resolve them, failing "reference not found" at the `assoc_commut` step.
    // (--fast is SUSPENDED during the demand rebuild — strict-only, so it errors identically.)
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_commut_oracle.b4m" }, "tests/cases/tactics/assoc/assoc_commut_oracle.b4m:22:12: error: the generated proof of this step cites 'addIsAssociative', which is not in scope here; alias it from the theory that states it (`fact addIsAssociative = <module>.addIsAssociative`)\n");
    // `--fast-only assoc_commut_all` ADMITS the step: `assoc_commut` accepts it on its own fast
    // check and never RESOLVES the cited lemma, so the strict-only "reference not found" is not
    // raised. Trusting the accelerant means accepting its steps unproved — the missing lemma
    // surfaces only in a strict run. Disclosed via the banner.
    ctx.ok(&.{ "check", "--fast-only", "assoc_commut_all", "tests/cases/tactics/assoc/assoc_commut_oracle.b4m" },
        \\OK: 5 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );

    // `assoc(assocLemma)`: associativity-only reorder on a CUSTOM operator
    // (no add/mul assumption). Emits kernel steps.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/assoc/assoc.b4m" });

    // sides differ by more than associativity (operands permuted) → error
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_bad.b4m" }, "tests/cases/tactics/assoc/assoc_bad.b4m:18:12: error: assoc: sides differ by more than associativity: 'op(a, b)' vs 'op(b, a)'\n");

    // the required-arg contract: bare `assoc` is an error
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_missing_arg.b4m" }, "tests/cases/tactics/assoc/assoc_missing_arg.b4m:17:12: error: assoc requires an associativity lemma: assoc(<assocLemma>); got 0 argument(s)\n");

    // the assoc tactic certifies by default. (The --fast accelerated verdict is SUSPENDED —
    // strict-only during the rebuild — so --fast just re-certifies, no acceleration banner.)
    ctx.okSilent(&.{ "check", "tests/cases/tactics/assoc/assoc_oracle.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/assoc/assoc_oracle.b4m" });

    // simplify_quantified: peel forall over an equation, emits kernel steps
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/simplify_quantified.b4m" });

    // simplify_quantified on a bare equation redirects to simplify
    ctx.fail(&.{ "check", "tests/cases/tactics/simplify/simplify_quantified_bad.b4m" }, "tests/cases/tactics/simplify/simplify_quantified_bad.b4m:15:12: error: simplify_quantified expects a quantified goal; did you mean simplify?\n");

    // plain simplify on a quantified goal redirects to simplify_quantified
    ctx.fail(&.{ "check", "tests/cases/tactics/simplify/simplify_on_quantified.b4m" }, "tests/cases/tactics/simplify/simplify_on_quantified.b4m:15:12: error: simplify proves equations; did you mean simplify_quantified?\n");

    // symmetry: y = x from x = y in one step, emits kernel steps
    ctx.okSilent(&.{ "check", "tests/cases/kernel/symmetry.b4m" });

    // Milestone B2: tautology emits certificates — kernel-checked steps,
    // emits kernel steps, not accelerated (the accelerated path remains as the over-budget fallback)
    ctx.okSilent(&.{ "check", "tests/cases/tactics/tautology/tautology.b4m" });

    // certificates check with every step kernel-checked by default (no accelerated tactic)
    ctx.okSilent(&.{ "check", "tests/cases/tactics/tautology/tautology.b4m" });

    // non-consequence: the diagnostic carries the countermodel
    // A goal that merely RECOMBINES its premises is proved by citing them, with no case
    // split. The fixture's right conjunct is guarded by its left one, and the certificate
    // states that conjunct alone at its root — the guard must still be discharged there.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/tautology/tautology_guarded_conjunct.b4m" });
    ctx.fail(&.{ "check", "tests/cases/tactics/tautology/tautology_bad.b4m" }, "tests/cases/tactics/tautology/tautology_bad.b4m:13:12: error: tautology: not a propositional consequence; countermodel: p() := true, q() := false\n");

    // the atom cap is a hard, honest limit
    ctx.fail(&.{ "check", "tests/cases/tactics/tautology/tautology_cap.b4m" }, "tests/cases/tactics/tautology/tautology_cap.b4m:28:12: error: tautology: 17 distinct atoms exceeds the limit of 16\n");

    // `quantifier_negation`: De Morgan across a quantifier. THE CITED STEP'S FORM PICKS THE
    // DIRECTION — one word, four moves (not-forall→exists-not, not-exists→forall-not, and both
    // converses). The tactic reads the PREMISE, not the goal, so a consumer writes the
    // conclusion it wants and cites the hypothesis it has. `tautology` cannot make any of these
    // moves: a quantified formula is one opaque atom to it.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/quantifier-negation/all_four_directions.b4m" });
    // the shape EVERY real use has: a bounded quantifier, whose body is an implication the
    // tactic cannot look inside. It moves the negation across the BINDER and negates whatever
    // body it finds; the consumer takes the implication apart itself.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/quantifier-negation/bounded_body.b4m" });
    // THE DECISION IS THE WHOLE CHECK, so each refusal is identical in `--fast` and strict: the
    // structural match (premise recognised AND goal equal to its dual) is all the word ever
    // verifies, and it never admits a move it could not certify.
    // a premise that is none of the four shapes — the author cited the wrong step
    ctx.fail(&.{ "check", "tests/cases/tactics/quantifier-negation/not_a_quantifier_bad.b4m" }, "tests/cases/tactics/quantifier-negation/not_a_quantifier_bad.b4m:19:16: error: quantifier_negation: the cited premise 'flat()' is not a negated quantifier (`not (forall …)` / `not (exists …)`) nor a quantified negation (`forall …; not …` / `exists …; not …`)\n");
    // a recognised premise whose dual is not what the step claims — both printed, so the
    // mismatch is visible
    ctx.fail(&.{ "check", "tests/cases/tactics/quantifier-negation/wrong_goal_bad.b4m" }, "tests/cases/tactics/quantifier-negation/wrong_goal_bad.b4m:20:16: error: quantifier_negation: the premise 'not (forall x: Thing; isTagged(x))' gives 'exists x: Thing; not isTagged(x)', but the step claims 'exists x: Thing; not other(x)'\n");
    // exactly one premise: zero leaves nothing to read, two is ambiguous about which decides
    ctx.fail(&.{ "check", "tests/cases/tactics/quantifier-negation/arity_bad.b4m" }, "tests/cases/tactics/quantifier-negation/arity_bad.b4m:15:16: error: quantifier_negation takes exactly one cited premise — the negated-or-plain quantifier whose shape picks the direction; got 0\n");

    // `disequality_symmetry`: flips `x != y` to `y != x`, from a local step or a global fact, at
    // any sort. Symmetry of equality is the kernel's; this derived form is a word, and its
    // certificate is the hand proof (assume `y = x`, `symmetry`, `contradiction`).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/disequality-symmetry/flips.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/disequality-symmetry/flips.b4m" });
    // THE DECISION IS THE WHOLE CHECK, so each refusal is identical in both modes.
    inline for (.{ &[_][]const u8{"check"}, &[_][]const u8{ "check", "--fast" } }) |mode| {
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/disequality-symmetry/not_a_disequation_bad.b4m"}, "tests/cases/tactics/disequality-symmetry/not_a_disequation_bad.b4m:14:12: error: disequality_symmetry: the cited premise 'FIRST = SECOND' is not a disequation `x != y`\n");
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/disequality-symmetry/wrong_goal_bad.b4m"}, "tests/cases/tactics/disequality-symmetry/wrong_goal_bad.b4m:14:12: error: disequality_symmetry: the premise 'FIRST != SECOND' gives 'SECOND != FIRST', but the step claims 'FIRST != SECOND'\n");
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/disequality-symmetry/arity_bad.b4m"}, "tests/cases/tactics/disequality-symmetry/arity_bad.b4m:13:12: error: disequality_symmetry takes exactly one cited premise, the disequation to flip; got 0\n");
    }

    // `linear_combination`: an equation from cited equations when the difference of its sides is
    // a combination of theirs with polynomial coefficients. The coefficients are searched for, and
    // the certificate is two `polynomial` identities and the rewrites between them.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/linear-combination/combinations.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/linear-combination/combinations.b4m" });
    // THE SEARCH RUNS IN BOTH MODES, so each refusal is identical in both.
    inline for (.{ &[_][]const u8{"check"}, &[_][]const u8{ "check", "--fast" } }) |mode| {
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/linear-combination/not_a_combination_bad.b4m"}, "tests/cases/tactics/linear-combination/not_a_combination_bad.b4m:20:12: error: linear_combination: 'X = Y' is not a combination of the cited equations\n");
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/linear-combination/fractional_bad.b4m"}, "tests/cases/tactics/linear-combination/fractional_bad.b4m:20:12: error: linear_combination: the goal is a combination of the cited equations only with fractional coefficients (2 times it is one)\n");
        ctx.fail(mode ++ &[_][]const u8{"tests/cases/tactics/linear-combination/not_an_equation_bad.b4m"}, "tests/cases/tactics/linear-combination/not_an_equation_bad.b4m:18:49: error: linear_combination: 'different' is not an equation\n");
    }

    // `iff` surface sugar: `P iff Q` desugars to `(P -> Q) and (Q -> P)` (never
    // reaches the kernel). make_equivalence/equiv_forward/equiv_converse are thin
    // renames of the `and` rules; crucially `tautology` DECIDES iff goals and
    // CONSUMES iff hypotheses for free (it sees the desugared conjunction) — the
    // property the set/collection membership-axiom corpus relies on.
    ctx.okSilent(&.{ "check", "tests/cases/kernel/iff.b4m" });

    // `lemma` declares a THEOREM that does not export: same proof obligation, same kernel
    // treatment (the fact kind stays `theorem`), and citable WITHIN its own file exactly like
    // one. Push 1 only has to parse and prove it — the non-export rule and "every lemma must
    // be cited" are the next push.
    // EVERY THEOREM MUST BE IN ITS FILE'S `intheory` MANIFEST — the two directions
    // together (a forward promises a theorem; a theorem owes a forward) make the header a
    // VERIFIED TABLE OF CONTENTS that cannot drift from the body. A `lemma` is exempt: it is
    // the file's own working step, not part of what it publishes. Author hygiene, so
    // `--draft` relaxes it.
    ctx.fail(&.{ "check", "tests/cases/intheory/undeclared_theorem_bad.b4m" }, "tests/cases/intheory/undeclared_theorem_bad.b4m:11:9: error: theorem 'provedButNotDeclared' is not in this file's `intheory` manifest — add `intheory provedButNotDeclared` above, or make it a `lemma` if the file should not export it\n");
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/intheory/undeclared_theorem_bad.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/intheory/declared_theorem_ok.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/lemma/lemma_proves.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/lemma/lemma_cross_file_provider.b4m" });
    // A LEMMA DOES NOT LEAVE ITS FILE, by either route: a citation naming it through another
    // file's namespace (checked at the citation, `Site.requireExported`), and a `fact` alias
    // RE-EXPORTING it (checked where the alias resolves to its origin — the citation that
    // reads such an alias is local, so only the alias itself crosses the boundary).
    ctx.fail(&.{ "check", "tests/cases/lemma/lemma_cross_file_bad.b4m" }, "tests/cases/lemma/lemma_cross_file_bad.b4m:13:29: error: 'helper' is a `lemma`: it is not exported, so another file cannot cite it. Make it a `theorem` where it is declared (and add its `intheory` entry), or prove what you need locally.\n");
    // AND A LEMMA NOTHING CITES IS DEAD WEIGHT: it cannot be reached from another file, so an
    // uncited one is reachable by nobody. A DEMAND-GRAPH query — whatever is still `pending`
    // once the engine goes quiescent was never demanded — and `--draft` relaxes it.
    ctx.fail(&.{ "check", "tests/cases/lemma/lemma_uncited_bad.b4m" }, "tests/cases/lemma/lemma_uncited_bad.b4m:13:7: error: lemma 'nobodyCitesThis' is never cited in this file — a lemma is not exported, so nothing can reach it; cite it, make it a `theorem` (and add its `intheory` entry), or delete it (--draft relaxes this)\n");
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/lemma/lemma_uncited_bad.b4m" });
    // AND NOT UNDER `--fast`: a trusted word is admitted from its cited statement rather than
    // racking a ProveTask, so the citation never flips its target off the pending list and
    // every lemma reached that way would read as uncited. The check is a demand-graph query and
    // --fast builds no demand graph, so it reports nothing — which is what keeps the two modes
    // agreeing BOTH ways. Measured when this was wrong: 763 false reports
    // across std/ against zero in strict.
    ctx.ok(&.{ "check", "--fast", "tests/cases/lemma/lemma_uncited_bad.b4m" }, "OK: 7 declarations, 1 facts proved\n  \xe2\x80\x94 fast-checked\n");
    // TWO LAZY CONSTRUCTS ARE SUBTRACTED FROM THAT REPORT, because neither is elaborated unless
    // used, so a lemma reachable only through one is never demanded while still being reachable
    // by a future caller. A theorem-SCHEMA's body (instantiated on demand)…
    ctx.okSilent(&.{ "check", "tests/cases/lemma/lemma_cited_from_schema_ok.b4m" });
    // …and a `model`'s `<-` dischargers (a model is validated only when cited).
    ctx.okSilent(&.{ "check", "tests/cases/lemma/lemma_discharges_model_ok.b4m" });
    ctx.fail(&.{ "check", "tests/cases/lemma/lemma_realias_bad.b4m" }, "tests/cases/lemma/lemma_realias_bad.b4m:6:17: error: 'helper' is a `lemma`: it is not exported, so another file cannot re-export it either. Make it a `theorem` where it is declared (and add its `intheory` entry).\n");

    // `exercise` — the THIRD proof-carrying declaration: seeded as a root of demand like a
    // theorem (so a plain file check runs it) but citable by NOTHING, and owing no `intheory`
    // entry since the manifest lists exports.
    ctx.okSilent(&.{ "check", "tests/cases/exercise/exercise_provider.b4m" });
    // STRICTER THAN `lemma` IN ONE PLACE: its own file may not cite it either.
    ctx.fail(&.{ "check", "tests/cases/exercise/exercise_same_file_bad.b4m" }, "tests/cases/exercise/exercise_same_file_bad.b4m:25:14: error: 'theExercise' is an `exercise`: nothing may cite it, from any file. An exercise demonstrates what another declaration already provides — cite that instead, or make this a `theorem` where it is declared (and add its `intheory` entry).\n");
    ctx.fail(&.{ "check", "tests/cases/exercise/exercise_cross_file_bad.b4m" }, "tests/cases/exercise/exercise_cross_file_bad.b4m:13:29: error: 'theAxiomIsExercised' is an `exercise`: nothing may cite it, from any file. An exercise demonstrates what another declaration already provides — cite that instead, or make this a `theorem` where it is declared (and add its `intheory` entry).\n");
    ctx.fail(&.{ "check", "tests/cases/exercise/exercise_realias_bad.b4m" }, "tests/cases/exercise/exercise_realias_bad.b4m:12:19: error: 'theAxiomIsExercised' is an `exercise`: nothing may cite or re-export it, from any file. Make it a `theorem` where it is declared (and add its `intheory` entry).\n");

    // SOUNDNESS negative: an iff must not license an unrelated conclusion —
    // tautology rejects `A iff B, A ⊢ C` with a countermodel that respects the iff.
    ctx.fail(&.{ "check", "tests/cases/kernel/iff_bad.b4m" }, "tests/cases/kernel/iff_bad.b4m:28:20: error: tautology: not a propositional consequence; countermodel: A() := true, B() := true, C() := false\n");

    // GUARD: the biconditional shape `(X -> Y) and (Y -> X)` is canonically an
    // iff — `both` is forbidden from producing it (must use `make_equivalence`)…
    ctx.fail(&.{ "check", "tests/cases/kernel/iff_and_intro_bad.b4m" }, "tests/cases/kernel/iff_and_intro_bad.b4m:24:9: error: this goal is a biconditional '(X -> Y) and (Y -> X)' — use `make_equivalence` (which is the same rule, named for what it proves)\n");

    // …and conversely `make_equivalence` requires that shape — a plain conjunction is rejected.
    ctx.fail(&.{ "check", "tests/cases/kernel/iff_intro_bad.b4m" }, "tests/cases/kernel/iff_intro_bad.b4m:23:9: error: make_equivalence's goal must be a biconditional (from `P iff Q`); this goal is not of the form '(X -> Y) and (Y -> X)' — did you mean `both`?\n");

    // `equiv_rewrite`: the propositional analogue of `=`-rewrite. From `P iff Q`,
    // replace the sub-proposition P by Q at any position (subformula congruence,
    // under connectives AND quantifiers), reusing the `=`-rewrite walker. A
    // kernel-checked rule (no --fast taint), sound because iff is a congruence.
    ctx.okSilent(&.{ "check", "tests/cases/kernel/iff_rewrite.b4m" });

    // it is SOUND: the claim must be reachable by replacing P with Q (or Q with P
    // — equiv_rewrite is bidirectional) — an unrelated claim is rejected in BOTH.
    ctx.fail(&.{ "check", "tests/cases/kernel/iff_rewrite_bad.b4m" }, "tests/cases/kernel/iff_rewrite_bad.b4m:24:12: error: equiv_rewrite cannot derive 'R()' from 'P()' using '(P() -> Q()) and (Q() -> P())' (tried both orientations)\n");

    // …and its first argument must be a biconditional, not a plain implication.
    ctx.fail(&.{ "check", "tests/cases/kernel/iff_rewrite_notbicond.b4m" }, "tests/cases/kernel/iff_rewrite_notbicond.b4m:23:23: error: equiv_rewrite expects a biconditional '(P -> Q) and (Q -> P)', got 'P() -> Q()'\n");

    // BIDIRECTIONAL rewrite: an equation / biconditional cited in the "wrong"
    // orientation for the goal still rewrites — no preceding `symmetry` needed.
    // The kernel tries lhs->rhs then rhs->lhs (sound: equality/iff are symmetric).
    ctx.okSilent(&.{ "check", "tests/cases/kernel/rewrite_reverse.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/kernel/iff_rewrite_reverse.b4m" });
    // …but a claim reachable in NEITHER orientation is still rejected (the change
    // is a superset of acceptance, not a hole).
    ctx.fail(&.{ "check", "tests/cases/kernel/rewrite_bad.b4m" }, "tests/cases/kernel/rewrite_bad.b4m:26:4: error: rewrite cannot derive 'B = D' from 'A = C' using 'A = B' (tried both orientations)\n");

    // Milestone C: arithmetic accelerated tactic — Presburger quantifier elimination
    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic.b4m" },
        \\OK: 15 declarations, 4 facts proved
        \\  — fast-checked
        \\
    );

    // pure-ℤ: the engine ranges over all integers (no implicit nonnegativity)
    // and recognizes neg/sub/prev, so ℤ linear identities — including sub/neg
    // cancellations outside a ℕ fragment — decide. (--fast gate: the bare
    // fixture has no ring lemmas in scope to certify with; strict certification
    // is exercised over the real integer theory in the std corpus.)
    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_integer.b4m" },
        \\OK: 25 declarations, 8 facts proved
        \\  — fast-checked
        \\
    );

    // false statement: the diagnostic carries countermodel values
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_bad.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_bad.b4m:20:20: error: arithmetic: false at a := 0, b := 0\n");

    // a relation opaque only because it hides a nonlinear term is
    // reported honestly as outside the fragment, not as a false countermodel
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_frag.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_frag.b4m:18:12: error: the generated proof of this step cites 'mulIsCommutative', which is not in scope here; alias it from the theory that states it (`fact mulIsCommutative = <module>.mulIsCommutative`)\n");

    // Milestone D: the SMT combination — mixed goals, one accelerated-tactic name
    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/smt/smt.b4m" },
        \\OK: 11 declarations, 2 facts proved
        \\  — fast-checked
        \\
    );

    // Milestone C2b: universal linear goals replay as kernel-checked certificates
    // (sorted-sum normalization + synthesized order witnesses)
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_cert2.b4m" });

    // Farkas: difference-logic infeasibility (combine several order
    // hypotheses into a transitivity cycle) certifies purely under the
    // DEFAULT, via `arithmetic(<theory>)` resolving the order lemmas
    // against the named module — no local aliasing of the vocabulary.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas.b4m" });

    // Farkas extensions: order composition (a<b -> b<c -> a<c, no cycle)
    // and the infeasibility cap (contradictory order hyps prove an
    // arbitrary conclusion via lessThanIrreflexive + ex_falso).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_ext.b4m" });

    // Farkas coefficient scaling: a hypothesis scaled by a literal
    // via multiplicationPreservesOrder before the infeasibility fold.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_scale.b4m" });

    // Farkas sum path: sum two order hypotheses over distinct
    // variables via additionPreservesOrder + commutativity + transitivity.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_sum.b4m" });

    // Farkas over an ordered field (ℝ): translation by a common addend, a chain then a
    // translation, a doubled sum, a cited local premise. A false goal refuses in both modes.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field.b4m" });
    // general combinations: a halved bound, a negation, a constant, a trichotomy split, an equation
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_combination.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_combination.b4m" });
    // monomials as atoms, in normal form
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_monomials.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_monomials.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_products.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_products.b4m" });
    ctx.fail(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_square_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_square_bad.b4m:19:12: error: arithmetic: 'mul(a, a)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_square_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_square_bad.b4m:19:12: error: arithmetic: 'mul(a, a)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_root_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_root_bad.b4m:17:12: error: arithmetic: 'mul(x, x)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_root_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_root_bad.b4m:17:12: error: arithmetic: 'mul(x, x)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_false_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_false_bad.b4m:19:12: error: arithmetic: false at a := -1, b := 0, c := 0\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_false_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_false_bad.b4m:19:12: error: arithmetic: false at a := -1, b := 0, c := 0\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/farkas/farkas_ordered_field_dense_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_dense_bad.b4m:22:12: error: arithmetic: false at a := -1/2, b := 0\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/farkas/farkas_ordered_field_dense_bad.b4m" }, "tests/cases/tactics/farkas/farkas_ordered_field_dense_bad.b4m:22:12: error: arithmetic: false at a := -1/2, b := 0\n");

    // A ground numeral order over ℝ, a defined constant read through its clause. A false one
    // is refused in both modes, the clause pinning the constant's value.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/numeral_order_over_a_field.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/numeral_order_over_a_field.b4m" });
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/numeral_order_over_a_field_false_bad.b4m" }, "tests/cases/tactics/arithmetic/numeral_order_over_a_field_false_bad.b4m:18:12: error: arithmetic: the statement is false\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/numeral_order_over_a_field_false_bad.b4m" }, "tests/cases/tactics/arithmetic/numeral_order_over_a_field_false_bad.b4m:18:12: error: arithmetic: the statement is false\n");

    // A goal resting on an unknown term is not settled by the decision, so --fast does not admit
    // it: with no certificate and no fallback it fails in both modes.
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/outside_linear_arithmetic_false_bad.b4m" }, "tests/cases/tactics/arithmetic/outside_linear_arithmetic_false_bad.b4m:22:12: error: arithmetic: 'mul(a, b)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/outside_linear_arithmetic_false_bad.b4m" }, "tests/cases/tactics/arithmetic/outside_linear_arithmetic_false_bad.b4m:22:12: error: arithmetic: 'mul(a, b)' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`\n");

    // Milestone C2a: ground goals replay as kernel-checked simplify certificates
    // over the well-known peano axioms — the default check accepts them
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_cert.b4m" });

    // additive-inverse cancellation across a separated summand: `add(a, sub(b,a))
    // = b` normalizes to a {a, b, neg(a)} multiset that reduces to {b} — the
    // equation certifier must cancel a with neg(a) (a `neg`-leaf tower).
    // Its `sub` is an alias of an alias, and the certificate cites the clause through both.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_cert_neg_cancel.b4m" });
    // ...and a `sub` with no definition clause leaves no rule to cite: an ordinary refusal.
    ctx.failContains(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_sub_without_clause_bad.b4m" }, "error: 'arithmetic' is valid but no certifier could prove it here:");

    // numeral summand: `add(ONE, sub(b, ONE)) = b` — the ONE / neg(ONE) inverse
    // pair must cancel even though ONE is a `succ(ZERO)` tower sitting as an inner
    // summand (not the top-level succ prefix). parseTower folds the numeral into
    // the tower's constant offset so the pair meets and cancels.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_cert_numeral_leaf.b4m" });

    // diagnostic: the SAME goal with `addLeftSwap` omitted from scope must report
    // the specific missing rewrite lemma ("theory lacks lemma 'addLeftSwap'"), not
    // the generic "form not in certification scope" (which reads as "wrong shape"
    // and hides the one-alias fix). Guards the equation certifier's decline reason.
    ctx.fail(
        &.{ "check", "tests/cases/tactics/arithmetic/arithmetic_missing_lemma_diagnostic.b4m" },
        "tests/cases/tactics/arithmetic/arithmetic_missing_lemma_diagnostic.b4m:45:20: error: the generated proof of this step cites 'addLeftSwap', which is not in scope here; alias it from the theory that states it (`fact addLeftSwap = <module>.addLeftSwap`)\n",
    );

    // opaque compound leaves: `add(f(x), sub(g(y), f(x))) = g(y)` — foreign
    // apps f(x)/g(y) ride the sorted-tower join as atoms and the f(x)/neg(f(x))
    // pair cancels (bubbled to the tail so addNeg matches an innermost subterm).
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_cert_opaque_leaf.b4m" });

    // Two carriers sharing operator names: the step reasons over the sort its conclusion is about.
    // Another sort's namesakes are opaque, and a claim about that sort is never read as one about ℤ.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_other_sort_leaf.b4m" });
    for ([_][]const []const u8{
        &.{ "check", "tests/cases/tactics/arithmetic/arithmetic_other_sort_quantifier_bad.b4m" },
        &.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_other_sort_quantifier_bad.b4m" },
    }) |args| ctx.failContains(args, "arithmetic: false at a := 0, exists v: Other; v != u := false");
    for ([_][]const []const u8{
        &.{ "check", "tests/cases/tactics/arithmetic/arithmetic_other_sort_order_bad.b4m" },
        &.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_other_sort_order_bad.b4m" },
    }) |args| ctx.failContains(args, "arithmetic: the goal is about 'Other', but 'integer' is a theory of 'Int'");

    // Cooper-replay layer 2 (witness direction): a `forall x; exists y; …`
    // goal with a period-1 Cooper trace elaborates fully — the cooper link
    // picks a boundary witness and emits witness over an or-intro arm.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/cooper/cooper_witness.b4m" });

    // Cooper-replay layer 3 (periodicity direction): a period-2 (parity) ∀∃
    // goal elaborates fully via a SYNTHESIZED induction — the cooper link builds
    // predicate P(k), proves base P(ZERO) and step P(k)->P(succ(k)) (unpacking
    // the IH witness and shifting it per parity arm), then instantiates the
    // `induction` schema. This is `evenOrOdd` (add-form), fully accelerated-free.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/cooper/cooper_parity.b4m" });

    // The cooper link's DECLARED BOUNDARY: a multi-fixed-variable ∀∀∃
    // (`forall a, b; exists c; …`) is decided valid by Presburger but declines
    // — cooperInduction synthesizes an induction on a SINGLE variable. Without
    // a fallback, default mode is a hard error listing every link's decline
    // (the "solvable by arithmetic, not yet certifiable" gap)...
    ctx.fail(&.{ "check", "tests/cases/tactics/cooper/cooper_gap_raw.b4m" },
        \\tests/cases/tactics/cooper/cooper_gap_raw.b4m:28:12: error: 'arithmetic' is valid but no certifier could prove it here:
        \\  - equation/order/exists: form not in certification scope
        \\  - mixed-skeleton: form not in certification scope
        \\  - farkas: theory lacks symbol 'lessThan'
        \\  - cooper: form not in certification scope
        \\use --fast to accept the accelerated verdict
        \\
    );
    // ...and --fast accepts the accelerated verdict, marking the theorem accelerated.
    ctx.ok(&.{ "check", "--fast", "tests/cases/tactics/cooper/cooper_gap_raw.b4m" },
        \\OK: 16 declarations, 1 facts proved
        \\  — fast-checked
        \\
    );
    // ...and `[using arithmetic fallback(<thm>)]` closes the gap fully proven in default
    // mode: the chain declines, so the cited manual theorem (which reduces the
    // ∀∀∃ to the cooper-certified single-variable evenOrOddArith) stands as the
    // certificate — no --fast, no acceleration.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/cooper/cooper_gap.b4m" });

    // negative ℤ witness: `exists y; x = succ(y)` certifies STRICT with y = prev(x)
    // (built as a prev-tower, discharged via succOfPrevIsIdentity) — a witness the ℕ-only
    // succ-tower builder could not construct.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/cooper/cooper_negative_witness.b4m" });

    // Case D: a `fallback(<thm>)` on a goal the arithmetic CERTIFIER CHAIN can
    // discharge itself is REDUNDANT — strict `check` rejects it. (Distinct from
    // cooper_gap, where the certifier DECLINES so the fallback is legitimate.)
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m:44:32: error: 'arithmetic' certifies this goal on its own — the fallback 'twoTimesTwoManual' is unnecessary; drop `fallback(twoTimesTwoManual)`\n");
    // `--fast` suppresses it structurally (the certifier chain never runs).
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m" });
    // `--draft` suppresses it (WIP: don't nag about redundant fallbacks yet).
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/tactics/arithmetic/arithmetic_fallback_redundant_bad.b4m" });

    // a `fallback(<axiom-or-hole>)` is accepted (not only theorems): the goal has
    // an opaque subterm the certifier can't discharge, so the arithmetic step
    // falls back to a `hole` (an axiom-kind statement). The proof rests on the
    // hole → rejected strict, accepted under --draft with the hole disclosed.
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/tactics/arithmetic/arithmetic_fallback_axiom.b4m" });

    // a `fallback(<forall-theorem>)` on a SPECIALIZED goal (an instance of the
    // theorem, not alpha-equal): the matcher peels the ∀ prefix (inferring the
    // witnesses by matching the conclusion against the goal) and discharges any
    // leading `->` antecedents from the step's refs, emitting a kernel-certified
    // apply_at+modus_ponens chain. Verifies STRICT (the fallback targets are
    // axiom-proven, no holes) — so the emitted specialization really re-checks.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_fallback_specialize.b4m" });

    // `--fast` RUNS THE DECISION — it declines only to EMIT the certificate. A FALSE goal is
    // therefore rejected in BOTH modes, with the same diagnostic. This regressed when
    // `4d84393` restored per-word admit and inserted an early return at the top of
    // `buildArithmetic`, collapsing the decision away: `--fast` reported `OK: 1 theorems
    // proven` for `succ(ZERO) = succ(succ(ZERO))` while strict said "the statement is false".
    //
    // The decision admits on exactly ONE outcome (the goal is TRUE, whether or not any
    // certifier can certify it); FALSE and cannot-handle-the-shape both fail. Getting the
    // verdict right needs the theory's well-known idents RESOLVED — `nonneg` picks the ℕ-vs-ℤ
    // fragment, and without it `less_than(a, add(a, succ(b)))` decides false over ℤ — so
    // `trustedReadPass` demands them too, not just the untrusted read pass.
    // See design/acceleration.md.
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_false_fast.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_false_fast.b4m:15:12: error: arithmetic: the statement is false\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_false_fast.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_false_fast.b4m:15:12: error: arithmetic: the statement is false\n");
    // and a TRUE goal no certifier can certify is ADMITTED under `--fast` (strict reports the
    // certification gap) — the `arithmetic.b4m` fixture above covers exactly that pair.

    // STRICT RUNS THE DECISION GATE TOO, not just `--fast`. The gate used to sit inside
    // `if (self.admit_mode)`, so strict skipped it and went straight to the certifier — and
    // `--fast` could then REJECT a step strict accepted, which is the invariant's forbidden
    // direction (the 2026-10-26 sweep only probed the other one). The fixture's goal is true
    // over ℕ and false over ℤ, and the certifier can prove it from ℕ lemmas while the
    // sort-agnostic decision refutes it, so it separates the two paths exactly.
    ctx.fail(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_strict_runs_the_gate.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_strict_runs_the_gate.b4m:35:12: error: arithmetic: the statement is false\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/arithmetic/arithmetic_strict_runs_the_gate.b4m" }, "tests/cases/tactics/arithmetic/arithmetic_strict_runs_the_gate.b4m:35:12: error: arithmetic: the statement is false\n");

    // `simplify` runs its decision under `--fast` too — the normal-form comparison — and
    // declines only to EMIT the join certificate. A FALSE equation is rejected in both modes
    // with the same diagnostic. (It used to admit before normalizing, so `--fast` reported
    // `OK` for `add(ZERO, succ(ZERO)) = succ(succ(ZERO))`.)
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/simplify/simplify_false_fast.b4m" }, "tests/cases/tactics/simplify/simplify_false_fast.b4m:14:12: error: simplify: normal forms differ: 'succ(ZERO)' vs 'succ(succ(ZERO))'\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/simplify/simplify_false_fast.b4m" }, "tests/cases/tactics/simplify/simplify_false_fast.b4m:14:12: error: simplify: normal forms differ: 'succ(ZERO)' vs 'succ(succ(ZERO))'\n");
    // The decision reads each cited rule's STATEMENT (no proof demand). For a `fact X = ns.y`
    // RE-EXPORT that means the alias chase must resolve the import name; `factOrigin` used to
    // give up when it was not fetched yet, and `--fast` then failed with "'X' has no stated
    // formula" where strict passed. Both modes must agree on a re-exported rule.
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/simplify/simplify_alias_fast.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/tactics/simplify/simplify_alias_fast.b4m" });

    // The same contract for the rest of the decision accelerants: each runs its OWN decision
    // under `--fast` and declines only to emit the certificate, so a goal its decision refutes
    // fails in BOTH modes with the same diagnostic. Before this they admitted on arity and goal
    // SHAPE alone — `polynomial` accepted any add/mul-shaped equation, `tautology` any goal with
    // premises (its own comment said "no --fast escape", which the early admit undid), `chain`
    // any equation goal with a cited equation. See design/acceleration.md.
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/polynomial/polynomial_false_fast.b4m" }, "tests/cases/tactics/polynomial/polynomial_false_fast.b4m:13:12: error: polynomial: sides expand differently: 'add(mul(a, a), add(mul(a, b), add(mul(a, b), mul(b, b))))' vs 'add(mul(a, a), mul(b, b))'\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/polynomial/polynomial_false_fast.b4m" }, "tests/cases/tactics/polynomial/polynomial_false_fast.b4m:13:12: error: polynomial: sides expand differently: 'add(mul(a, a), add(mul(a, b), add(mul(a, b), mul(b, b))))' vs 'add(mul(a, a), mul(b, b))'\n");
    // `power` at a numeral exponent unfolds by `powerZero`/`powerSucc` into a product, at ℝ, ℕ
    // and ℂ; a successor over a symbolic exponent unfolds once. A symbolic exponent alone stays
    // an opaque factor, refused identically in both modes.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/polynomial/power_at_a_numeral.b4m" });
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/tactics/polynomial/power_at_a_numeral.b4m" });
    ctx.fail(&.{ "check", "tests/cases/tactics/polynomial/power_at_a_symbolic_exponent_bad.b4m" }, "tests/cases/tactics/polynomial/power_at_a_symbolic_exponent_bad.b4m:14:12: error: polynomial: sides expand differently: 'powerAtNatural(x, k)' vs 'mul(x, x)'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/polynomial/power_at_a_symbolic_exponent_bad.b4m" }, "tests/cases/tactics/polynomial/power_at_a_symbolic_exponent_bad.b4m:14:12: error: polynomial: sides expand differently: 'powerAtNatural(x, k)' vs 'mul(x, x)'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/tautology/tautology_false_fast.b4m" }, "tests/cases/tactics/tautology/tautology_false_fast.b4m:17:12: error: tautology: not a propositional consequence; countermodel: p(ZERO) := true\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/tautology/tautology_false_fast.b4m" }, "tests/cases/tactics/tautology/tautology_false_fast.b4m:17:12: error: tautology: not a propositional consequence; countermodel: p(ZERO) := true\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/chain/chain_false_fast.b4m" }, "tests/cases/tactics/chain/chain_false_fast.b4m:27:12: error: chain: cannot connect 'succ(ZERO)' to 'add(succ(ZERO), succ(ZERO))' from the cited equations\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/chain/chain_false_fast.b4m" }, "tests/cases/tactics/chain/chain_false_fast.b4m:27:12: error: chain: cannot connect 'succ(ZERO)' to 'add(succ(ZERO), succ(ZERO))' from the cited equations\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/assoc/assoc_false_fast.b4m" }, "tests/cases/tactics/assoc/assoc_false_fast.b4m:15:12: error: assoc: sides differ by more than associativity: 'add(a, b)' vs 'add(b, succ(a))'\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_false_fast.b4m" }, "tests/cases/tactics/assoc/assoc_false_fast.b4m:15:12: error: assoc: sides differ by more than associativity: 'add(a, b)' vs 'add(b, succ(a))'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/assoc/assoc_commut_false_fast.b4m" }, "tests/cases/tactics/assoc/assoc_commut_false_fast.b4m:13:12: error: assoc_commut: sides have different summands: 'add(a, b)' vs 'add(a, succ(b))'\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/assoc/assoc_commut_false_fast.b4m" }, "tests/cases/tactics/assoc/assoc_commut_false_fast.b4m:13:12: error: assoc_commut: sides have different summands: 'add(a, b)' vs 'add(a, succ(b))'\n");
    ctx.fail(&.{ "check", "--fast", "tests/cases/tactics/extensionality/extensionality_false_fast.b4m" }, "tests/cases/tactics/extensionality/extensionality_false_fast.b4m:18:12: error: extensionality: could not close the pointwise obligation propositionally (is the identity true?)\n");
    ctx.fail(&.{ "check", "tests/cases/tactics/extensionality/extensionality_false_fast.b4m" }, "tests/cases/tactics/extensionality/extensionality_false_fast.b4m:18:12: error: extensionality: could not close the pointwise obligation propositionally (is the identity true?)\n");

    // Swept across all 17 trustable words: a word must not
    // ADMIT a goal the strict path REFUTES. (Distinct from the legitimate case where strict
    // decides the goal TRUE but can build no certificate — `--fast` admits that, by design.)
    //
    // A `specialize` whose head cannot yield the claim at those args must fail in BOTH modes.
    // Admitting the head on its STATEMENT is fine (a trusted fact may turn out false — that is
    // one of the two sanctioned ways `--fast` outruns strict); admitting a claim the head does
    // not YIELD is not, so the claim-vs-instance α-match runs in admit mode too.
    //
    // Two shapes, caught at two different strict sites:
    //   - an instance WITH antecedents, where the claim is not reachable by stripping them
    //     (`withGuardPremises` runs out of antecedents);
    //   - an antecedent-FREE instance whose conclusion is simply a different formula (the
    //     kernel's instantiation check).
    const mismatch = "tests/cases/tactics/specialize/specialize_claim_mismatch_fast.b4m";
    const mismatch_diag = "tests/cases/tactics/specialize/specialize_claim_mismatch_fast.b4m:14:12: error: the claim does not match the instance's conclusion:\n  claim:      succ(ZERO) = ZERO\n  instance:   succ(ZERO) = succ(ZERO) -> ZERO = ZERO\n";
    ctx.fail(&.{ "check", mismatch }, mismatch_diag);
    ctx.fail(&.{ "check", "--fast", mismatch }, mismatch_diag);

    // Strict reports the antecedent-free shape from the KERNEL, at the step label; --fast
    // reports it from the tactic's decide, at the justification. Same rejection, two sites.
    const unrelated = "tests/cases/tactics/specialize/specialize_claim_unrelated_bad.b4m";
    ctx.fail(&.{ "check", unrelated }, "tests/cases/tactics/specialize/specialize_claim_unrelated_bad.b4m:25:4: error: step claims 'q(ZERO)' but instantiate derives 'p(ZERO)'\n");
    ctx.fail(&.{ "check", "--fast", unrelated }, "tests/cases/tactics/specialize/specialize_claim_unrelated_bad.b4m:27:12: error: the claim does not match the instance's conclusion:\n  claim:      q(ZERO)\n  instance:   p(ZERO)\n");

    // `specialize` keeps the antecedents its premises do not name, in the instance's order;
    // the kept ones must be the instance's own, in that order, in both modes.
    const skips = "tests/cases/tactics/specialize/specialize_skips_an_antecedent.b4m";
    ctx.okSilent(&.{ "check", skips });
    ctx.okSilent(&.{ "check", "--fast", skips });
    const skips_bad = "tests/cases/tactics/specialize/specialize_skips_an_antecedent_bad.b4m";
    inline for (.{ &.{ "check", skips_bad }, &.{ "check", "--fast", skips_bad } }) |args| {
        ctx.failContains(args, "specialize_skips_an_antecedent_bad.b4m:24:12: error: the claim does not match the instance's conclusion");
        ctx.failContains(args, "specialize_skips_an_antecedent_bad.b4m:38:12: error: the claim does not match the instance's conclusion");
    }

    // Two theorems `specialize` ONE shared fact by DIFFERENT access paths — one by its
    // declared name, the other via a local step that `[by cite]`s it. The synthetic
    // schemas differ (a local head's body carries the head formula as antecedent #0; a
    // declared head's does not) but their head FORMULA is identical, and the synthetic's
    // hash-name once covered only the formula + arg count — so both flavours hashed alike
    // and keep-first registration let whichever theorem ran second instantiate the other
    // flavour's body against its own premise list. Scheduling-dependent: each theorem
    // passed alone, and which one failed in the same pass varied run to run. The two
    // uniform-access files are the controls that always passed.
    ctx.okSilent(&.{ "check", "tests/cases/schema/instance_crosstalk/mixed_access_paths.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/schema/instance_crosstalk/both_declared_names.b4m" });
    ctx.okSilent(&.{ "check", "tests/cases/schema/instance_crosstalk/both_local_labels.b4m" });

    // linear-equation-combination certifier: an equation goal that follows by
    // CANCELLING an equality PREMISE (sub(a,r) = mul(b,q) from the premise
    // add(mul(b,q),r) = a) over opaque leaves. The rewrite-normalizer can't fire
    // the premise as a rewrite, but the goal is a linear combination of it: the
    // certifier proves the identity add(P_l,G_l)=add(P_r,G_r), rewrites the
    // premise, and cancels — a kernel-checked chain. Verifies STRICT.
    ctx.okSilent(&.{ "check", "tests/cases/tactics/arithmetic/arithmetic_linear_equation_premise.b4m" });

    // arithmetic × SCHEMA: Case D fires from inside a schema body too — the
    // declaration-time wellformedness self-check (instantiate at opaque params,
    // run the proof) exercises arithmeticJustification, so a redundant `fallback`
    // in a schema's proof is rejected. `--fast`/`--draft` suppress it as usual.
    ctx.fail(&.{ "check", "tests/cases/schema/schema_arithmetic_fallback_bad.b4m" }, "tests/cases/schema/schema_arithmetic_fallback_bad.b4m:44:32: error: 'arithmetic' certifies this goal on its own — the fallback 'twoTwo' is unnecessary; drop `fallback(twoTwo)`\n");
    ctx.okSilent(&.{ "check", "--fast", "tests/cases/schema/schema_arithmetic_fallback_bad.b4m" });
    ctx.okSilent(&.{ "check", "--draft", "tests/cases/schema/schema_arithmetic_fallback_bad.b4m" });

    // arithmetic over a SCHEMA VALUE PARAMETER: the demand engine checks a schema per
    // instance at the citer's actual arguments (no opaque-param self-check), so `k` is an
    // ordinary term there and the step certifies. (The eager engine rejected this — "cannot
    // yet decide this goal over the schema parameter 'k'" — an artifact of its opaque
    // reification; the fixture keeps its historical name.)
    ctx.okSilent(&.{ "check", "tests/cases/schema/schema_arithmetic_param_bad.b4m" });

    // Milestone D2: mixed skeletons replay as kernel-checked certificates
    ctx.okSilent(&.{ "check", "tests/cases/tactics/smt/smt_cert.b4m" });

    // mixed countermodel: arithmetic values plus opaque truth values
    ctx.fail(&.{ "check", "tests/cases/tactics/smt/smt_bad.b4m" }, "tests/cases/tactics/smt/smt_bad.b4m:15:12: error: arithmetic: false at a := 0, p() := false\n");

    // instantiating strongInduction re-checks its full stored proof
    ctx.okSilent(&.{ "check", "tests/cases/kernel/strong_induction.b4m" });
}
