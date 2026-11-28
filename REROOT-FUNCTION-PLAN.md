# Re-rooting `std/function.b4m` onto the pairs carrier

**Status: idiom settled, reference case converted, NOT merged.** The diff below re-applies the
starting point. `main` stays green; this lands as ONE branch when complete, because the error
count rises through the middle (see "Why not incrementally").

## Why

`Fn` is opaque today, so every `Fn` IS a function and `apply` can be total. That opacity is
also what lets ~194 theorems quantify over "a function" without saying so. Re-rooting
`Fn = SelfRelation` makes a non-function relation writable, which forces each of those claims
to state the hypothesis it was already assuming. Every added `isFunction(f) ->` is a claim the
corpus was making silently.

## The shape

- `Fn` aliases the UNREFINED `SelfRelation`, not the refined `SelfMap`. The refined sort would
  absorb the guard into sort membership, but then the pointwise laws cannot be the bare
  equations `simplify`/`rewrite` need (PAINPOINTS 23c). The two framings trade relativization
  against rule shape; there is no framing that avoids both.
- `apply` must be GUARDED. A total application over the carrier is writable at a non-function,
  which is the junk value the no-totalization rule forbids — probed:
  `forall r: SelfRelation; applyMap(r, a) = applyMap(r, a)` checks clean without the guard.
- `applyMap` collapses into `applySelf` (identical declarations once `Fn` is unrefined).
- `composeApply`/`identityApply`/`funcExtensionality` become `fact` aliases to carrier
  theorems. `funcExtensionality` is necessarily guarded: its own statement writes `apply(f, x)`.

## The idiom, per theorem

Each point below was learned by getting it wrong first, on `composeAssoc`:

1. hypotheses go on the STATEMENT and thread through **every** outer `generalize` — three
   restatements for a three-binder theorem, not just the conclusion.
2. every composite the proof writes owes a closure derivation, **including** the triple
   composites `funcExtensionality` applies `apply` to (`compose(compose(h, g), f)`). These
   surface only at the extensionality cite and are easy to miss.
3. premises follow the CARRIER's antecedent order. `composeOfFunctionsIsAFunction` is stated
   `isFunctionSelf(r) -> isFunctionSelf(s) -> …`, so a cite at `(h, g)` passes `g`'s guard
   first. Reversed, it reports a premise mismatch rather than an order error.
4. judge each statement for whether the unrestricted claim is still TRUE. Relational
   composition is associative for ALL relations, so `composeAssoc` needs no hypothesis in
   principle — but its `apply`-based proof does, and re-proving it relationally is a different
   job. Converting the proof is the cheap choice; note it in a comment.

Cost of the reference case: **67 lines for one theorem.**

## Scope

| | count |
|---|---|
| theorem statements over bare `Fn`/`Perm` | **194** (of 530 in the affected files) |
| citation sites of the four re-exported laws | **154** across **27** files |
| errors at the starting point | 169 |

Concentration: `std/set/finite.b4m` (45), `std/permutation/dihedral.b4m` (26),
`std/permutation.b4m` (14), `std/permutation/alternating-identities.b4m` (14).

## Why not incrementally

Guarding `composeAssoc` pushed the total **169 → 177**: each converted theorem hands its
hypotheses to every consumer, so the count RISES through the middle and only falls at the end.
The usual "gate green at each commit" discipline cannot apply. The pre-commit hook refuses a
red `std` — correctly — so the whole conversion lands as one branch.

## Order of work

1. `std/function.b4m` + the carrier (in the diff below).
2. `std/function/invertible.b4m` — 12 theorems, settles the idiom. `composeAssoc` done.
3. `std/set/self-map.b4m`, `std/set/finite.b4m`.
4. the permutation family, `std/permutation.b4m` first (it declares `Perm`).
5. `aata/` last — transliterations follow Judson, so check each against the book's own
   hypotheses rather than adding ours.

## Queued separately: strip Judson references from `std/`

**User ruling 2026-11-28:** `std` must not reference Judson — it is reusable infrastructure,
and pointing at a textbook makes the library's own vocabulary depend on a source it does not
import. (`aata/` is the transliteration and keeps its references; that is what it is for.)

Measured: **603 occurrences of `Judson`/`AATA`** across 20+ `std` files, all in COMMENTS —
`std/permutation.b4m:296` ("This is Judson's 'disjoint cycles commute'"),
`std/permutation.b4m:676` ("the first of Judson's four rewrite identities"), and so on. They
explain a `std` theorem by naming its textbook counterpart rather than stating the
mathematics. The repair is to say what the theorem means on its own terms, not to delete the
sentence — a comment that only pointed elsewhere was carrying real information badly.

Deliberately NOT bundled with the re-root: that diff is already ~194 theorem statements, and
mixing a comment sweep into it would make both unreviewable.

## The starting diff

```diff
diff --git a/std/function-pairs/homogeneous.b4m b/std/function-pairs/homogeneous.b4m
index 8cc2c29..571c7b2 100644
--- a/std/function-pairs/homogeneous.b4m
+++ b/std/function-pairs/homogeneous.b4m
@@ -17,12 +17,17 @@
 // `relates` and `holds` into `std/pair.b4m`'s projections, so the block maps `pair`,
 // `relation` and `function_pairs`. Each missing piece was named by the engine's diagnostic in
 // turn rather than guessed.
+theory element <<< "std/element.b4m"
 theory pair <<< "std/pair.b4m"
 theory relation <<< "std/relation.b4m"
 theory function_pairs <<< "std/function-pairs.b4m"
 
 // -- the single-sorted carrier ----------------------------------------------------------------
-sort Point
+//
+// The point sort is the SHARED element sort (`std/element.b4m`), so a function's points ARE a
+// set's elements and the theories compose — and it is what lets `std/function.b4m` re-root
+// onto this carrier by sort identity rather than through a model.
+sort Point = element.Element
 sort SelfPair
 sort SelfRelation
 
@@ -114,7 +119,6 @@ intheory composeAppliesOverTheRefinedSort
 intheory theConverseOfTheConverseIsTheRelation
 intheory theConverseUndoesTheRelationOnTheLeft
 intheory theConverseUndoesTheRelationOnTheRight
-intheory applyMapIsTheGuardedApplication
 
 // THE REFINED SORT: only the single-valued, total relations. Membership IS the function
 // guard, so statements over it need no `isFunctionSelf(...)` antecedent — which is the shape
@@ -125,9 +129,24 @@ sort SelfMap = SelfRelation where isFunctionSelf
 // non-function has no value. But on `SelfMap` the guard is FREE: membership IS
 // `isFunctionSelf`, so there is nothing to discharge and nothing is totalized. That is what
 // lets `std/function.b4m`'s total `apply(f: Fn, x: Element) => Element` be this symbol.
-oper applyMap(f: SelfMap, a: Point) => Point
-axiom applyMapRelates: forall f: SelfMap; forall a: Point;
-  relatesSelf(f, a, applyMap(f, a))
+// THE POINTWISE LAWS over the carrier. Bare-ish equations: the guard rides as an ANTECEDENT
+// rather than on the binders, because a refined binder relativizes the whole body and
+// `simplify`/`rewrite` then reject the rule as an implication.
+// THE POINTWISE LAWS. `composeAppliesInTurn` and `theIdentityAppliesAsItself` below prove
+// these; these are the forms `std/function.b4m` re-exports, stated over the carrier with the
+// guard as an ANTECEDENT so `simplify`/`rewrite` accept them as rules (a refined binder would
+// relativize the whole body and they would reject it as an implication).
+axiom composeMapApplies: forall s, r: SelfRelation; forall a: Point;
+  isFunctionSelf(s) -> isFunctionSelf(r) ->
+  applySelf(composeSelf(s, r), a) = applySelf(s, applySelf(r, a))
+axiom identityMapApplies: forall a: Point; applySelf(identitySelf, a) = a
+
+// INVERTIBILITY and the inverse over the carrier.
+pred invertibleMap(f: SelfRelation)
+axiom invertibleMapMeaning: forall f: SelfRelation; invertibleMap(f) iff invertibleSelf(f)
+oper inverseMap(f: SelfRelation) => SelfRelation requires invertibleMap(f)
+axiom inverseMapIsAFunction: forall f: SelfRelation;
+  invertibleMap(f) -> isFunctionSelf(inverseMap(f))
 
 model HomogeneousFunction {
   pair.Left: Point
@@ -1337,37 +1356,3 @@ proof
     [by generalize generalize-r]
 qed
 
-// Does it agree with the guarded application? That is what lets every theorem above transfer.
-theorem applyMapIsTheGuardedApplication: forall f: SelfMap; forall a: Point;
-  applyMap(f, a) = applySelf(f, a)
-proof
-  @only-the-application-is-related |
-    forall r: SelfRelation; forall a2: Point; forall b: Point;
-      isFunctionSelf(r) -> relatesSelf(r, a2, b) -> applySelf(r, a2) = b
-    [using model(HomogeneousFunction) function_pairs.theApplicationIsTheOnlyRelatedValue]
-  @generalize-f |
-    fix f: SelfMap {
-      @f-is-a-function |
-        isFunctionSelf(f)
-        [by predicate generalize-f]
-      @generalize-a |
-        fix a: Point {
-          @f-relates-its-total-application |
-            relatesSelf(f, a, applyMap(f, a))
-            [using specialize applyMapRelates(f, a)]
-          @the-guarded-one-is-it |
-            applySelf(f, a) = applyMap(f, a)
-            [using specialize only-the-application-is-related(f, a, applyMap(f, a))
-              f-is-a-function f-relates-its-total-application]
-          @conclusion-at-a |
-            applyMap(f, a) = applySelf(f, a)
-            [by symmetry the-guarded-one-is-it]
-        }
-      @discharge-a |
-        forall a: Point; applyMap(f, a) = applySelf(f, a)
-        [by generalize generalize-a]
-    }
-  @conclusion |
-    forall f: SelfMap; forall a: Point; applyMap(f, a) = applySelf(f, a)
-    [by generalize generalize-f]
-qed
diff --git a/std/function.b4m b/std/function.b4m
index 6a44ad5..90ddd2d 100644
--- a/std/function.b4m
+++ b/std/function.b4m
@@ -16,6 +16,7 @@
 // sort `Fn where invertible` in std/function/invertible.b4m.
 
 theory element <<< "std/element.b4m"
+theory function_hom <<< "std/function-pairs/homogeneous.b4m"
 
 // The SHARED element sort (std/element.b4m), the same one std/set.b4m and
 // std/relation.b4m range over — so a function's points ARE a set's elements and the
@@ -31,22 +32,36 @@ theory element <<< "std/element.b4m"
 // An alias is identity-by-origin, which is about name resolution, not about what a model may
 // re-interpret. So a second domain costs a model block, not a refactor.
 sort Element = element.Element
-sort Fn
-const identityFn: Fn
-oper apply(f: Fn, x: Element) => Element
-oper compose(g: Fn, f: Fn) => Fn
-pred invertible(f: Fn)
+
+// `Fn` IS THE PAIRS CONSTRUCTION. These were primitives characterized by the axioms below;
+// they now alias `std/function-pairs/homogeneous.b4m`, where a function is a single-valued
+// total relation on pairs and each law below is a THEOREM. Sort aliasing is identity-by-origin.
+//
+// `Fn` is the UNREFINED carrier, deliberately. The refined `SelfMap` would absorb the function
+// guard into sort membership, but then the pointwise laws cannot be stated as the bare
+// equations `simplify`/`rewrite` need. The price is that a non-function relation IS an `Fn`,
+// so `apply` is guarded and every claim about "a function" says `isFunction(f) ->` — which is
+// a hypothesis the opaque-`Fn` version was ASSUMING silently rather than stating.
+sort Fn = function_hom.SelfRelation
+const identityFn = function_hom.identitySelf
+oper apply = function_hom.applySelf
+oper compose = function_hom.composeSelf
+pred invertible = function_hom.invertibleMap
+pred isFunction = function_hom.isFunctionSelf
+fact composeIsAFunction = function_hom.composeOfFunctionsIsAFunction
+fact identityIsAFunction = function_hom.theIdentityIsAFunction
+fact inverseIsAFunction = function_hom.inverseMapIsAFunction
 
 // (g ∘ f)(x) = g(f(x)) — the defining law of composition.
-axiom composeApply: forall g, f: Fn; forall x: Element;
-  apply(compose(g, f), x) = apply(g, apply(f, x))
+fact composeApply = function_hom.composeMapApplies
 
 // id(x) = x — the identity map does nothing.
-axiom identityApply: forall x: Element; apply(identityFn, x) = x
+fact identityApply = function_hom.identityMapApplies
 
-// function extensionality: maps agreeing at every point are equal.
-axiom funcExtensionality: forall f, g: Fn;
-  (forall x: Element; apply(f, x) = apply(g, x)) -> f = g
+// function extensionality: maps agreeing at every point are equal. The hypotheses are not
+// bureaucracy — the statement WRITES `apply(f, x)`, which is guarded, and two non-function
+// relations agreeing nowhere-meaningful are not thereby equal.
+fact funcExtensionality = function_hom.selfMapsAgreeingEverywhereAreEqual
 
 // injective (one-to-one): f(a) = f(b) implies a = b. Transparent (macro):
 // injective(f) IS this body, so a proof gets it for free (no injectiveDef unfold).
@@ -74,7 +89,7 @@ axiom invertibleDef: forall f: Fn;
 //
 // Naming f⁻¹ without choice does not require totality — the guard supplies exactly the
 // hypothesis a choice operator would have needed, at the site that needs it.
-oper inverse(f: Fn) => Fn requires invertible(f)
+oper inverse = function_hom.inverseMap
 
 // f invertible ⇒ inverse(f) ∘ f = id
 axiom inverseLeft: forall f: Fn; invertible(f) -> compose(inverse(f), f) = identityFn
diff --git a/std/function/invertible.b4m b/std/function/invertible.b4m
index 0b586c1..b7c8521 100644
--- a/std/function/invertible.b4m
+++ b/std/function/invertible.b4m
@@ -18,6 +18,9 @@ const identityFn = function.identityFn
 oper apply = function.apply
 oper compose = function.compose
 pred invertible = function.invertible
+pred isFunction = function.isFunction
+fact composeIsAFunction = function.composeIsAFunction
+fact identityIsAFunction = function.identityIsAFunction
 oper inverse = function.inverse
 fact composeApply = function.composeApply
 fact identityApply = function.identityApply
@@ -47,30 +50,68 @@ intheory invCancelRight
 
 // associativity of composition (holds for ALL functions; funcExt from the
 // pointwise (h∘g)∘f = h∘(g∘f), both = h(g(f(x)))).
-theorem composeAssoc: forall h, g, f: Fn; compose(compose(h, g), f) = compose(h, compose(g, f))
+// ASSOCIATIVITY. The claim holds for ALL relations — relational composition is associative
+// unconditionally — but this proof routes through `apply`, which is guarded, so it is stated
+// for functions. A hypothesis-free relational proof is possible and is not what this file is
+// for; see `composeSelfRelates` in the carrier.
+theorem composeAssoc: forall h, g, f: Fn;
+  isFunction(h) -> isFunction(g) -> isFunction(f) ->
+  compose(compose(h, g), f) = compose(h, compose(g, f))
 proof
+  @closure |
+    forall s, r: Fn; isFunction(r) -> isFunction(s) -> isFunction(compose(s, r))
+    [by cite composeIsAFunction]
   @generalize-h |
     fix h: Fn {
       @generalize-g |
         fix g: Fn {
           @generalize-f |
             fix f: Fn {
+              @given-h |
+                assume isFunction(h) {
+              @given-g |
+                assume isFunction(g) {
+              @given-f |
+                assume isFunction(f) {
+              @h-is-fn |
+                isFunction(h)
+                [by hypothesis given-h]
+              @g-is-fn |
+                isFunction(g)
+                [by hypothesis given-g]
+              @f-is-fn |
+                isFunction(f)
+                [by hypothesis given-f]
+              @hg-is-fn |
+                isFunction(compose(h, g))
+                [using specialize closure(h, g) g-is-fn h-is-fn]
+              @gf-is-fn |
+                isFunction(compose(g, f))
+                [using specialize closure(g, f) f-is-fn g-is-fn]
+              // the two TRIPLE composites the statement names: funcExtensionality applies
+              // `apply` to each, so each owes its own closure.
+              @hg-f-is-fn |
+                isFunction(compose(compose(h, g), f))
+                [using specialize closure(compose(h, g), f) f-is-fn hg-is-fn]
+              @h-gf-is-fn |
+                isFunction(compose(h, compose(g, f)))
+                [using specialize closure(h, compose(g, f)) gf-is-fn h-is-fn]
               @pointwise |
                 fix x: Element {
                   // LHS: ((h∘g)∘f)(x) = (h∘g)(f(x)) = h(g(f(x)))
                   @lhs-outer |
                     apply(compose(compose(h, g), f), x) = apply(compose(h, g), apply(f, x))
-                    [using specialize composeApply(compose(h, g), f, x)]
+                    [using specialize composeApply(compose(h, g), f, x) hg-is-fn f-is-fn]
                   @lhs-inner |
                     apply(compose(h, g), apply(f, x)) = apply(h, apply(g, apply(f, x)))
-                    [using specialize composeApply(h, g, apply(f, x))]
+                    [using specialize composeApply(h, g, apply(f, x)) h-is-fn g-is-fn]
                   // RHS: (h∘(g∘f))(x) = h((g∘f)(x)) = h(g(f(x)))
                   @rhs-outer |
                     apply(compose(h, compose(g, f)), x) = apply(h, apply(compose(g, f), x))
-                    [using specialize composeApply(h, compose(g, f), x)]
+                    [using specialize composeApply(h, compose(g, f), x) h-is-fn gf-is-fn]
                   @rhs-inner |
                     apply(compose(g, f), x) = apply(g, apply(f, x))
-                    [using specialize composeApply(g, f, x)]
+                    [using specialize composeApply(g, f, x) g-is-fn f-is-fn]
                   // ((h∘g)∘f)(x) = (h∘g)(f(x)) = h(g(f(x))) = h((g∘f)(x)) = (h∘(g∘f))(x)
                   @agree-at-x |
                     apply(compose(compose(h, g), f), x) = apply(compose(h, compose(g, f)), x)
@@ -79,20 +120,37 @@ proof
               @agree |
                 forall x: Element; apply(compose(compose(h, g), f), x) = apply(compose(h, compose(g, f)), x)
                 [by generalize pointwise]
+              @equal |
+                compose(compose(h, g), f) = compose(h, compose(g, f))
+                [using specialize funcExtensionality(compose(compose(h, g), f), compose(h, compose(g, f))) hg-f-is-fn h-gf-is-fn agree]
+                }
+              @discharge-f |
+                isFunction(f) -> compose(compose(h, g), f) = compose(h, compose(g, f))
+                [by discharge given-f]
+                }
+              @discharge-g |
+                isFunction(g) -> isFunction(f) ->
+                compose(compose(h, g), f) = compose(h, compose(g, f))
+                [by discharge given-g]
+                }
               @conclusion-f |
+                isFunction(h) -> isFunction(g) -> isFunction(f) ->
                 compose(compose(h, g), f) = compose(h, compose(g, f))
-                [using specialize funcExtensionality(compose(compose(h, g), f), compose(h, compose(g, f))) agree]
+                [by discharge given-h]
             }
           @discharge-f |
-            forall f: Fn; compose(compose(h, g), f) = compose(h, compose(g, f))
+            forall f: Fn; isFunction(h) -> isFunction(g) -> isFunction(f) ->
+            compose(compose(h, g), f) = compose(h, compose(g, f))
             [by generalize generalize-f]
         }
       @discharge-g |
-        forall g, f: Fn; compose(compose(h, g), f) = compose(h, compose(g, f))
+        forall g, f: Fn; isFunction(h) -> isFunction(g) -> isFunction(f) ->
+        compose(compose(h, g), f) = compose(h, compose(g, f))
         [by generalize generalize-g]
     }
   @conclusion |
-    forall h, g, f: Fn; compose(compose(h, g), f) = compose(h, compose(g, f))
+    forall h, g, f: Fn; isFunction(h) -> isFunction(g) -> isFunction(f) ->
+    compose(compose(h, g), f) = compose(h, compose(g, f))
     [by generalize generalize-h]
 qed
 
```
