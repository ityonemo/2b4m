//! Integration gates — multi-file checking: import resolution, the trust model, and the --fast trust flags (--fast / --fast-only / --fast-except).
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

    // directory boundaries: subdir import chaining to a parent-dir import
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/chain.b4m" });

    // diamond imports + re-export: one lib, two hops, same entities
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/diamond.b4m" });

    // one file imported under a relative and an absolute spelling is one file: checked by its
    // absolute path, the fixture reaches peano both through the relative std root and through
    // its own absolute directory
    ctx.okSilent(&.{ "check", b.pathFromRoot("tests/cases/namespaces/imports/two_spellings.b4m") });

    // guards travel across imports
    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/guarded_bad.b4m" }, "tests/cases/namespaces/imports/guarded_bad.b4m:11:5: error: unproved obligation: 'Z != Z'\n");
    // a cross-file citation is `using theory(T)`; the parser names it when `import` is written.
    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/import_rule_bad.b4m" }, "tests/cases/namespaces/imports/import_rule_bad.b4m:6:74: error: 'import' is not a citation rule; cite across a file with `using theory(<name>) <fact>`\n");

    // a missing import file is a clean diagnostic at the import site
    // an import is READ by its own ParseTask when first cited into: the missing file is
    // reported at the import token that named it, and the citation then misses its fact.
    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/missing_import.b4m" },
        \\tests/cases/namespaces/imports/missing_import.b4m:4:18: error: cannot open 'tests/cases/namespaces/imports/nope.b4m': file not found
        \\tests/cases/namespaces/imports/missing_import.b4m:14:26: error: reference not found: 'reflexive'
        \\
    );

    // a namespace name collides with a local declaration. BOTH errors are true of this file:
    // the collision, and the import being uncited — a qualified `lib.x` here would bind to the
    // local `sort lib`, so nothing can cite the namespace at all.
    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/collide.b4m" },
        \\tests/cases/namespaces/imports/collide.b4m:3:8: error: theory 'lib' (lib.b4m) is never used — cite it, or remove it if the path is wrong
        \\tests/cases/namespaces/imports/collide.b4m:3:8: error: duplicate declaration of 'lib'
        \\
    );

    // `--fast-only theory` trusts the theory CITATION (admits the cross-file `using theory`
    // step by α-matching the cited statement, no re-derivation here). peano-imports declares
    // ONE theorem (addStillCommutes); the demand engine counts only THIS file's theorems (the
    // 6 in the imported peano.b4m are dependencies, not this file's — the old eager engine's
    // transitive "7" was the whole dependency closure).
    ctx.ok(&.{ "check", "--fast-only", "theory", "examples/peano-imports.b4m" },
        \\OK: 26 declarations, 1 facts proved
        \\  — NOT FULLY VERIFIED: 1 theorem(s) accelerated (admitted, not proved): theory
        \\
    );

    // --fast (trust everything) admits the same import step; the disclosure names the word.
    ctx.ok(&.{ "check", "--fast", "examples/peano-imports.b4m" },
        \\OK: 26 declarations, 1 facts proved
        \\  — NOT FULLY VERIFIED: 1 theorem(s) accelerated (admitted, not proved): theory
        \\
    );

    // trust semantics: trusting `import` admits a cross-file citation by matching the cited
    // STATEMENT against the claim; it does not demand the imported proof. So a library whose
    // proof is wrong (`A = A` claimed as `A = B`) is NOT caught under `--fast-only theory` — and
    // the summary says so: the citing theorem is reported admitted, not proved.
    ctx.ok(&.{ "check", "--fast-only", "theory", "tests/cases/namespaces/imports/trusts_broken.b4m" },
        \\OK: 9 declarations, 1 facts proved
        \\  — NOT FULLY VERIFIED: 1 theorem(s) accelerated (admitted, not proved): theory
        \\
    );

    // ...and the DEFAULT (strict) demands the imported proof, which catches it.
    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/trusts_broken.b4m" },
        \\tests/cases/namespaces/imports/broken_lib.b4m:13:4: error: proof concludes 'A = A' but the theorem states 'A = B'
        \\
    );

    // the three --fast modes are mutually exclusive.
    ctx.fail(&.{ "check", "--fast", "--fast-except", "theory", "examples/peano-imports.b4m" }, "error: at most one of --fast / --fast-only / --fast-except\n");

    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/uses.b4m" });

    // `using theory(I) thm` — cite an imported theorem across the file boundary via the
    // import accelerant (the explicit cross-file citation seam, mirroring `using model(M)`).
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/import_accel.b4m" });

    // CYCLIC FILE IMPORTS are now allowed (architecture refactor: file graph may
    // cycle; proof-graph acyclicity is the separate, proof-time concern). cycle_a and
    // cycle_b mutually import each other and declare sorts A/B — no proof cycle, so it
    // checks green. The engine-driven loader assigns each file its FileId at DISCOVERY
    // (before parse), so a back-reference resolves to the existing id — cycles just work.
    ctx.okSilent(&.{ "check", "tests/cases/namespaces/imports/cycle_a.b4m" });

    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/bad_alias.b4m" }, "tests/cases/namespaces/imports/bad_alias.b4m:4:14: error: 'lib.NIL' is not a sort\n");

    ctx.fail(&.{ "check", "tests/cases/namespaces/imports/unknown_ns.b4m" }, "tests/cases/namespaces/imports/unknown_ns.b4m:4:10: error: reference not found: 'ghost'\n");
}
