# Pain points — what the language and library still lack

Organized by KIND rather than by chapter, because the chapter a thing was hit in stops
mattering once two chapters hit it.

**The standing rule: an ADDRESSED entry is DELETED, not annotated.** What is here is what is
still missing — traps that will bite again. An entry whose mechanism is now documented elsewhere
(`GUIDE.md`, a rule file, memory) is duplication and goes too; git history keeps what was
removed.

**Entry numbers are STABLE IDENTIFIERS and may be cited** from commits, comments and other
docs. A number is never reused and never shifted, so the sequence has gaps: a gap is a resolved
entry. **A new entry takes 120 or higher** (119 is the highest number ever used); bump this line
when you add one.

**Every defect and boundary entry was re-probed 2026-12-15** against the
current engine and corpus; the probe is named where it is not obvious, and an entry that could
not be re-probed says so.

---

# TACTIC AND LANGUAGE BOUNDARIES

Not defects — real boundaries that cost a round each until known. Some are also documented
elsewhere; they stay here because the COST is the point.

# DEFECTS

**67. UNCONFIRMED, watch for it: instantiating a schema at a `fun` whose parameters share
names with a hypothesis's own binders may substitute sequentially.** Reported while building
`std/peano/indexed/equivalence-classes.b4m`: instantiating a schema at `(fun a: Item, b: Item =>
a = b)`, where the schema's symmetry antecedent binds its own `a, b` and applies the parameter
swapped (`related(b, a)`), failed with `step claims 'forall a: Item; forall b: Item; a = b -> b =
a' but the hypothesis derives '… a = b -> a = a'`. That is a sequential substitution capturing
a parameter, rather than a simultaneous one. Renaming the `fun` parameters (`first`, `second`)
avoided it. A minimal schema with that one symmetry antecedent, instantiated at `(fun a: Item,
b: Item => a = b)`, checks green, so the trigger needs more context than that: probably a deeper
nesting or the multi-antecedent shape of `everyFiniteEquivalenceHasAClassEquation`. Until it
is reproduced, name `fun` parameters apart from the schema's binders.

**79. UNCONFIRMED, watch for it: a hole whose antecedent is proved through a theory import from a mirror whose own Internals hole lists that antecedent.** No minimal fixture yet. A hole is an axiom to the kernel, so the loop is a phase-3 ordering problem (each such hole must be filled before its consumer), not a checker unsoundness; what is missing is a tool that walks hole antecedents and reports the loop. Repointing `mathlib-d3.b4m`'s need-hole `theNormOfTheAdeleExtensionAtAnEmbeddingDeterminesTheValuationOfTheIdeleAtTheInducedPlaceStated` to `[using theory(places) …]` passed `check --draft` on every file, although the cited theorem's own `…Internals` hole (in `lib/class-field/places.b4m`) lists that need among its antecedents, so the Internals hole would be assumed to follow from itself. The engine accepts import cycles and reports no proof-graph cycle through holes. Where it matters: the need-holes of `mathlib-d3.b4m` and `mathlib-d7.b4m` that cite a mirror file; only a dependency walk of the hole antecedents (not `check`) shows the cycle.


**83. UNCONFIRMED, watch for it: under heavy parallel load, a definition clause cited through
an alias can read as not yet proven.** Seen once in a `zig build test` run:
`std/field.b4m:202:43: error: cites 'definition(nonzero)', whose proof has not completed
(self-citation or a failed/cyclic dependency)`, from the `check std/complex.b4m` test. The
citation is `[using specialize definition(nonzero)(a)]`, where `nonzero` is an alias and
`Site.resolveFactIn` finds the alias's clause entry `in_flight` or `pending` instead of
suspending on it or falling through to `clauseOrigin`. It did not reproduce in 60 runs of
`check std/complex.b4m`, 16 of them in parallel. Where it matters: any proof that cites a
definition clause through an alias; a failing test that passes on rerun is the symptom.

**84. A guarded oper applied inside a definition-clause body (the short form) is not checked
for its guard.** A clause that uses `setSum` must carry `set.isFinite(...)` as its leading
conjunct by hand, or `specialize definition(op)` later raises unproved guard obligations
instead of the definition being rejected. Fixture:
`/tmp/claude-1000/s/852857817044/scratchpad/wave1/matrices/guard-unchecked-in-definition-clause.b4m`.
Inside a proof, a step that mentions a guarded term needs its guard as an earlier conjunction step.

**85. A recursive oper with two guarded recursive arms generates a guard-split grounded
predicate** that does not match the `aDescentByOneIsGrounded` hypothesis shape, so the
termination obligation cannot be discharged; a `termination(peano)` block with two guarded
recursive arms also needs a third entry or a shared predicate. Work around it with one recursive
arm and a characteristic-function exponent. Fixture:
`/tmp/claude-1000/s/852857817044/scratchpad/wave1/splitting/two-arm-recursion-trap.b4m`.

**86. A model cannot send one root's scalar ring to a refined sort and the module's vectors to
the whole sort when the two share a root** (`field.Field = ring.Ring`): mapping the root
rewrites both sides. Symptom: `cannot discharge the guard premise 'inSubfield(a)'`. It blocks
the degree of a field extension as a dimension. Fixtures in
`/tmp/claude-1000/s/852857817044/scratchpad/wave1/galoisA/`; the cause is not yet confirmed in
the engine source.

**87. `2b4m edit delete-step` on a block's last duplicate step also drops the block's closing
brace.** The file needs a manual repair. `2b4m edit rename` cannot rename step labels, and
`2b4m edit prune` removes no lemma, so dead lemmas go through `edit local` then `edit
delete-lemma`, one at a time.

**88. The `--draft` check does not verify the body of an uncited lemma, and a single-theorem
`--draft` run reports unused-theory parse errors before proof errors.** A lemma or schema proof
is only checked when cited or instantiated; test it through its examples file or a temporary
copy that cites it.

**89. `simplify` loops on a commutativity rule or on `z = addX(z, z)` ("rewrite limit reached");
strict-mode `tautology` re-raises guard obligations and `specialize` re-elaborates guarded
applications without the antecedent context.** Derive right-handed laws from commutativity with
explicit `chain` steps.

**90. `std/ring/homomorphism`-style models cannot map a ring-level `sub` definition
(`unknown statement 'definition{subA}{0}'`).** No minimal fixture yet.

**91. The suffix-check loops on a root file with an alias such as `pred lessThan =
peano.lessThan`.**

**92. The conventions review is nondeterministic and slow (3 to 4 minutes a pass), and it flips on
unchanged text.** Label shapes (`@conclusion-` only on a nested block's final step,
`@base-case-proof` for the assume block feeding `@base-case`, `if-and-only-if` spelled out),
single-letter variables and import naming recur. The library gate also rejects an `intheory`
line after the first proof in a file, which a file-level check does not.

**93. An implicit `definition` clause is classified by its shape, and two natural shapes are
refused.** A clause `guards -> f(p, x) = g(S, h)` with `S` and `h` free of the left side is
classed explicit, so `existence:` and `uniqueness:` are refused; flipped to `g(S, h) = f(p, x)`
it is classed recursive and demands `termination:`. The form that works wraps the clause in a
predicate, `isValueOf(f(p, x), p, x)` (`std/ring/polynomial/multivariate/evaluation.b4m`). The
classifier is `clauseIsExplicit` and the right-hand-side recursion scan in `src/parser.zig`.

**94. `arithmetic(peano)` abstains on negated order goals and on goals with opaque terms.** A
goal such as `not lessThan(exponent(term, i), n)` gives "no certifier" or "decision exceeded the
work limit". Named peano order facts with `tautology` carry it.

**95. `2b4m edit prune` deletes a pass-through alias that another file reaches.** Its check is
file-local, so `sort Nat = …` or `oper exponent = …` that only downstream files use as
`product.Nat` is removed, and the downstream file then fails.

**96. A step can owe two label shapes at once.** A block's final step is `@conclusion-…`, a
`symmetry` step ends `-flipped`, and a `discharge` reads `-implies-`; a step that is two of these
is rejected for whichever rule the review picks. `@conclusion-…-flipped` passes.

**97. A `[using specialize ...]` or `[using tautology ...]` step whose conclusion contains a guarded
`setSum`, `setProduct`, `leibnizSum` or `determinant` fails strictly with "unproved obligation".**
It passes under `--fast`, even with the finiteness step in scope. The working route is `cite`
with fresh binder names, `apply_at`, `and_lhs`/`and_rhs`, `modus_ponens`, but the review flags a
chain of three `modus_ponens` steps ("collapse with `tautology`"). The way through is a lemma with
one conjunction as its hypothesis, built with `both`. Repro: swap the `modus_ponens` ladders in
`std/mat/determinant/independence.b4m` for `tautology`.

**98. A model discharges a definition only with a definition, and an oper with a definition clause
breaks nested-model discharge.** Each Banach model (`std/real/banach.b4m`, `std/complex/banach.b4m`)
declares local `converges` and Cauchy definitions to discharge the source's, and `dist` had to be a
`macro`. The repeated block is also why the five target-ring models each repeat a 33-line ring and
polynomial block: a model cannot extend another.

**99. A missing theorem-discharge obligation is reported only inside the transferred file.** The
error (`std/set/monoid.b4m:4331: this step cites a fact the model does not discharge: it arrives
over 'Ring', the model's SOURCE sort`) names a line in the source theory, not the model that lacks
the `N@axiom <- fact` line. Fixture pair: `e2_red_no_theorem_obligation.b4m` against `e2_green.b4m`.

**100. A model of `degree.b4m` reaches only `degree.b4m`'s own theorems.** `module.*` is a different
namespace, so a proof over a second vector-space model needs each combination law forwarded as a
theorem from `degree.b4m` first. Combined with PAINPOINT 90 (a scalar ring's `sub` spelling), a
file can hold a module-level vector-space model over exactly one scalar field; the way round is a
model of `degree.b4m` per pair with a Base model that omits the four `@module.*` obligations.

**101. The conventions review is nondeterministic and its label rules collide.** It reports a fresh
batch of label findings on each run, and some on unchanged text (`v` flagged as a vector, then as a
sequence). Two collisions: a `generalize` closer that is also a block's final step is owed both
`@discharge-<var>` and `@conclusion-<what>`; a label for `fix X2` is paired with the binder `X` of a
disjoint twin block. A 5,900-line generated file took six commit rounds. Numbered twins removed the
second; the first is open.

**102. `arithmetic(peano)` exceeds the work limit with four variables and an equation hypothesis,
and plain `arithmetic` segfaulted once.** The peano lemmas (`mulSuccRight`,
`lessThanAddCancelLeft`, `lessOrEqualIsGapExistential`, `multiplicationPreservesAtMost`) carry the
goal. `lessOrEqualIsGapExistential` is an `iff`, so cite it through `tautology`, not `specialize`.

**103. A model transfer that cannot discharge an axiom of the cited source theorem reports an
unrelated step mismatch.** Citing `[using model(M) source.theorem]` when the model leaves an axiom
the theorem depends on undischarged fails with "step claims 'forall x: T …' but instantiate derives
'forall x: S …'", naming the unmapped sort and never the axiom. The cause is found by reading which
of the source file's axioms the theorem cites and checking the model discharges each.

**104. `witness(...)` with two reference arguments fails when the first conjunct is a predicate
(`'witness' expects 1 reference(s), got 2`).** Build the conjunction as its own step with `both` and
pass that one step. Related: a `tautology` step cannot cite an `assume` block label (restate the
hypothesis with `[by hypothesis …]`), and the result of a `specialize` cannot be an argument of
`rewrite` or `tautology` (give it its own step).

**105. `tautology` has an atom cap of 16.** A step that extracts from a macro such as
`hasTheRowsSwapped` together with other facts exceeds it; use `and_lhs`/`and_rhs` chains or `both`.
`[using specialize local-label(args)]` on a macro-expanded `forall` whose body holds a guarded
`setProduct` fails strictly with an unproved `isFinite(segment(...))` obligation even with the flat
`isFinite` step in scope (a case of 97): use `[by apply_at(args) label]` and one `modus_ponens`.

**106. A model onto a sort refined twice cannot discharge a guard premise.** With
`sort Sub = LengthTwoVecs where isAny` (a refinement of a refinement) and a model mapping the
template's `VecN` onto `Sub`, with the zero constant nominated by both guard facts, the transfer of
`theZeroHasLengthN` fails with "cannot discharge the guard premise 'hasLengthTwo(ZERO_SUB)' at this
call site". The same model onto the singly refined `LengthTwoVecs` passes, and so does the two-length
pattern (two models of one template). A refinement inside another refinement, as a matrix-times-vector
instance needs (`Vec where len = cols` inside a refined matrix sort), is what fails. The conjoined
single refinement `Vec where hasLengthTwo and isAny` was not carried to a verdict.

**107. A `chain` step over two equations that share an atom hangs.** In
`coeff(p, i) = coeff(monomial(coeff(p, ZERO_NAT), ZERO_NAT), i)` with `i-is-zero : i = ZERO_NAT` and
`the-constant-term : coeff(monomial(coeff(p, ZERO_NAT), ZERO_NAT), ZERO_NAT) = coeff(p, ZERO_NAT)`,
`[using chain i-is-zero the-constant-term]` runs at full CPU past two minutes with no verdict.
`simplify` proves the same step.

**108. `arithmetic` fails on naturals about opaque atoms.** A fact such as `m = n` from `m = a + n`
and `n = b + m`, where `m` and `n` are applications like `degree(mapPoly(r))`, is reported false or
hits the work limit, because nonnegativity is injected per variable only. Prove it with
`aSummandIsAtMostTheSum` and `lessOrEqualAntisymmetric`.

**109. `simplify` over two equations with the same left side reports "normal forms differ".**
`degree(X) = m` and `degree(X) = add(…)` are not combined; a `rewrite` chain works.

**110. A `model` onto an unguarded `oper` fails strictly where `--fast` passes.** The mapped
oper's guard has nothing to discharge, and the strict check reports an unproved obligation that
the fast mode admits. Workaround: model onto a local guarded oper. Found in the polynomial
matrix and the simple-extension work.

**111. `arithmetic` strict certification has gaps.** `arithmetic(peano)` fails on goals with
`exists` and on `lessThan(0, succ 0)`, `lessOrEqual(k, k)` and `lessOrEqual(succ k, i) ->
lessOrEqual(k, i)` unless the matching peano facts are aliased under their bare names;
`arithmetic(real)` cannot certify steps that mix a sign with a sum. Workaround: explicit
`specialize` steps over the peano and real facts.

**112. A macro cannot be aliased when it carries its own expansion, cannot be forwarded through a
root, and cannot be redeclared.** `pred X = ns.X` aliases a forwarding macro, but a macro
declared with a body (`sub`, the block and row macros of `std/mat`) has no alias form, and the
review rejects a local copy as a duplicate. A file that restates theorems over such a macro
keeps a full-body copy per file (`agreesOffTheRow` has three) or imports the source theory
directly with a comment. A way to alias or forward a bodied macro would remove the copies.

**113. A restated theorem schema must be instantiated by an exercise.** A schema theorem cited
through a model, `[using model(M) source.theorem(<predicate argument>)]`, is only checked at an
instance, so the library sweep reports "uninstantiated schema" until an exercise instantiates it.

**114. `simplify` and `tautology` quirks.** `simplify` orients equations, so a chain needs
`by rewrite`; a `simplify` with `mulIsCommutative` as a general law loops; over
`rows(A) = rows(B)` fact sets it normalises argument positions. `tautology` treats a `forall`
as one atom, so a conjunction of two `forall` statements cannot be split by it.

**115. `[using model(APolyIsAFieldPoly) field_poly.mulOneLeft]` fails with a step/instantiate
mismatch.** It reproduces with only the division model; the polynomial files prove the law
directly instead.

**116. A model of a model-carrying file fails in `std/group/factor.b4m:408`.**

**117. An `entry`-typed `oper` result as an argument of a `VecN` statement needs `apply_at`**
to reach the entry's value, where a plain `specialize` conclusion does not.

**118. `agents/suffix-check.pl` lumps `real.mul` and `extended_nonnegative.mul` into one family
inside `std/measure` files.** A file aliasing the extended name bare must qualify the real one
(`real.mul(..)`).

**119. The conventions review is nondeterministic, and one rule conflicts with itself.** The
quick pass in a worktree passes text that the strong pass on main rejects, and each run can
surface a different finding on unchanged text. The style guide says a re-fixed variable takes a
role name and never a digit suffix, while a review finding asks to index it (`a`, then `a2`) and
then demands the label spell the exact name. One of the two should win.
