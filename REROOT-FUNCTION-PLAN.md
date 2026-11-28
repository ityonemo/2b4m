# Re-rooting `std/function.b4m` onto the pairs carrier

**Status: 2 of 19 files converted; 169 obligations remain.** The diff below re-applies the
current progress. `main` stays green at 2605; the conversion lands as ONE branch when
complete.

### Progress

| file | state |
|---|---|
| carrier (`function-pairs/homogeneous.b4m`) | **DONE and merged** (`1a440a1`) — shares the element sort, four redundant axioms removed |
| `std/function.b4m` | **DONE** — `Fn = SelfRelation`, the three laws are `fact` aliases to carrier THEOREMS |
| `std/function/iterate.b4m` | **DONE** — 4 theorems, 63 lines added |
| `std/function/invertible.b4m` | partial — `composeAssoc` converted, 6 left |
| 15 others | not started |

### Measured per-file cost

`iterate.b4m`: 4 theorems, **63 insertions**, ~16 lines per theorem. Each theorem needs the
`assume isFunction(f)` opened after the `fix f: Fn`, the hypothesis restated, a premise added
to every cite that writes `apply`, the block closed, and the hypothesis threaded through the
outer `generalize` chain.

**Compounding is NOT uniform.** Converting `iterate.b4m` moved the total 172 -> 169: its
consumers absorbed the new hypotheses without new breakage. Earlier, `composeAssoc` pushed
169 -> 177. So the rise depends on how widely a theorem is cited — `funcExtensionality` and
`composeAssoc` are cited 154 times and hurt; a leaf file does not.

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

## The target layout (user, 2026-11-28)

`function` is the GENERIC two-sorted theory; the single-sorted case is a PARALLEL construction
beside it. This mirrors `relation`, which is already laid out that way:

```
std/relation.b4m              Left, Right, Relation, relates     (generic)
std/relation/homogeneous.b4m  Point, HomRelation, relatesHom      (parallel)

std/function.b4m              Left, Right, isFunction, applyPair  (generic)
std/function/homogeneous.b4m  Fn, apply, compose, identityFn, …   (parallel)
```

So `std/function-pairs.b4m` becomes `std/function.b4m`, and
`std/function-pairs/homogeneous.b4m` becomes `std/function/homogeneous.b4m`. The name
`function-pairs` disappears — the construction is not a variant of functions, it IS functions.

**`std/function-pairs/self-map.b4m` is deleted.** It was the `model` adapter mapping the opaque
`Fn` theory onto the carrier; with `Fn` aliasing the carrier directly there is nothing to
adapt. Nothing cites its three theorems — checked.

**The merge this requires.** Today's single-sorted `function.b4m` carries vocabulary the
carrier lacks and the 34 importers use: `invertibleDef`, `inverse`, `injective`/`surjective`,
`functionFromGraph`, and the re-exported `InvFn`. These fold into
`std/function/homogeneous.b4m`, so that one file is the whole single-sorted surface.

**Importer impact: 29 files take `sort Fn = function.Fn` and 34 use
`function.apply`/`compose`/`identityFn`.** Each re-points at `function/homogeneous.b4m`. That
is mechanical (a namespace rename, no proof changes) but it is 34 files, and it is ON TOP OF
the ~194 statement conversions — so it belongs in the same branch, done first, since every
conversion afterwards references the final names.

## Order of work

1. **The rename first**, since everything after it references the final names: move
   `function-pairs.b4m` -> `function.b4m`, `function-pairs/homogeneous.b4m` ->
   `function/homogeneous.b4m`, delete `self-map.b4m`, fold the single-sorted vocabulary into
   `homogeneous.b4m`, re-point the 34 importers.
2. the carrier + `std/function.b4m` re-root (in the diff below).
3. `std/function/invertible.b4m` — 12 theorems, settles the idiom.
4. `std/set/self-map.b4m`, `std/set/finite.b4m`.
5. the permutation family, `std/permutation.b4m` first (it declares `Perm`).
6. `aata/` last — transliterations follow Judson, so check each against the book's own
   hypotheses rather than adding ours.

Leaves-first within each step: a widely-cited theorem's conversion raises the error count
(`composeAssoc` and `funcExtensionality` are cited 154 times between them), a leaf's lowers it.

## Queued separately: a comment-hygiene pass over `std/`

Two defects, one job, both the same rule: **a comment says what the code means, not where it
came from.** Do them together, after the re-root — bundling a comment sweep into a
~194-theorem conversion makes both unreviewable.

### (a) History-narrating comments — 27 sites across 13 files

A comment that records its own revision history instead of describing the code:

- `std/function.b4m:26` — "This comment used to claim that aliasing `Element` made it unusable
  as a model parameter… That is WRONG, and measured so" followed by the evidence.
- `std/function.b4m:81` — "Before this the symbol was TOTAL with only its axioms guarded, and
  the comment here defended…"
- `std/rational/polynomial.b4m:545` — "CORRECTION (2026-10-31): this conjunct previously read"
- `std/rational/integer-order.b4m:1010` — "UPDATE 2026-11-01: this no longer blocks anything"
- `std/ring/polynomial.b4m:1469` — "Two routes were measured and rejected before this one"

The repair keeps the FACT and drops the narrative. `function.b4m:26` should state "an alias is
identity-by-origin, so a `model` may still map this sort" — the reader needs the rule, not the
story of a corrected belief. Where the rejected alternative is genuinely load-bearing (it stops
someone re-attempting a dead end) it belongs in PAINPOINTS, which is the file for history.

Search: `used to (claim|say|read|be)`, `This comment`, `Before this`, `no longer (an|a)`,
`That was WRONG`, `CORRECTION (`, `UPDATE <date>`, `previously read`,
`were measured and rejected`.

### (b) Judson references — 427 occurrences

**User ruling 2026-11-28:** `std` must not reference Judson — it is reusable infrastructure,
and pointing at a textbook makes the library's own vocabulary depend on a source it does not
import. (`aata/` is the transliteration and keeps its references; that is what it is for.)

All in COMMENTS —
`std/permutation.b4m:296` ("This is Judson's 'disjoint cycles commute'"),
`std/permutation.b4m:676` ("the first of Judson's four rewrite identities"), and so on. They
explain a `std` theorem by naming its textbook counterpart rather than stating the
mathematics. The repair is to say what the theorem means on its own terms, not to delete the
sentence — a comment that only pointed elsewhere was carrying real information badly.



## The current diff

```diff
diff --git a/examples/grh-lean b/examples/grh-lean
index 72fead1..bbc51a8 160000
--- a/examples/grh-lean
+++ b/examples/grh-lean
@@ -1 +1 @@
-Subproject commit 72fead102f663d5c7a407964a13dc0cf9d977207
+Subproject commit bbc51a8788e59f5a32d057aad8bd03f3386c89e1
diff --git a/std/function.b4m b/std/function.b4m
index 6a44ad5..1fd5d23 100644
--- a/std/function.b4m
+++ b/std/function.b4m
@@ -16,6 +16,7 @@
 // sort `Fn where invertible` in std/function/invertible.b4m.
 
 theory element <<< "std/element.b4m"
+theory function_hom <<< "std/function-pairs/homogeneous.b4m"
 
 // The SHARED element sort (std/element.b4m), the same one std/set.b4m and
 // std/relation.b4m range over — so a function's points ARE a set's elements and the
@@ -31,22 +32,34 @@ theory element <<< "std/element.b4m"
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
+// total relation on pairs and each law below is a THEOREM.
+//
+// `Fn` is the UNREFINED carrier, deliberately. The refined `SelfMap` absorbs the function
+// guard into sort membership, but then the pointwise laws cannot be stated as the bare
+// equations `simplify`/`rewrite` need. The price is that a non-function relation IS an `Fn`,
+// so `apply` is guarded and every claim about "a function" says `isFunction(f) ->` — a
+// hypothesis the opaque-`Fn` version was ASSUMING silently rather than stating.
+sort Fn = function_hom.SelfRelation
+const identityFn = function_hom.identitySelf
+oper apply = function_hom.applySelf
+oper compose = function_hom.composeSelf
+pred invertible = function_hom.invertibleSelf
+pred isFunction = function_hom.isFunctionSelf
+fact composeIsAFunction = function_hom.composeOfFunctionsIsAFunction
+fact identityIsAFunction = function_hom.theIdentityIsAFunction
 
 // (g ∘ f)(x) = g(f(x)) — the defining law of composition.
-axiom composeApply: forall g, f: Fn; forall x: Element;
-  apply(compose(g, f), x) = apply(g, apply(f, x))
+fact composeApply = function_hom.composeAppliesInTurn
 
 // id(x) = x — the identity map does nothing.
-axiom identityApply: forall x: Element; apply(identityFn, x) = x
+fact identityApply = function_hom.theIdentityAppliesAsItself
 
-// function extensionality: maps agreeing at every point are equal.
-axiom funcExtensionality: forall f, g: Fn;
-  (forall x: Element; apply(f, x) = apply(g, x)) -> f = g
+// function extensionality: maps agreeing at every point are equal. The hypotheses are not
+// bureaucracy — the statement WRITES `apply(f, x)`, which is guarded.
+fact funcExtensionality = function_hom.selfMapsAgreeingEverywhereAreEqual
 
 // injective (one-to-one): f(a) = f(b) implies a = b. Transparent (macro):
 // injective(f) IS this body, so a proof gets it for free (no injectiveDef unfold).
diff --git a/std/function/iterate.b4m b/std/function/iterate.b4m
index 31de22b..b665439 100644
--- a/std/function/iterate.b4m
+++ b/std/function/iterate.b4m
@@ -16,6 +16,7 @@ sort Element = element.Element
 sort Fn = function.Fn
 oper apply = function.apply
 define injective(f) = function.injective(f)
+pred isFunction = function.isFunction
 
 sort Nat = peano.Nat
 const ZERO = peano.ZERO
@@ -27,8 +28,10 @@ fact addSuccLeft = peano.addSuccLeft
 
 oper iterate(f: Fn, n: Nat, x: Element) => Element
 axiom iterateZero: forall f: Fn; forall x: Element; iterate(f, ZERO, x) = x
+// GUARDED: the statement writes `apply(f, …)`, which has no value at a non-function. (`Fn` is
+// the unrefined relational carrier, so a non-function relation is an `Fn`.)
 axiom iterateSucc: forall f: Fn; forall n: Nat; forall x: Element;
-  iterate(f, succ(n), x) = apply(f, iterate(f, n, x))
+  isFunction(f) -> iterate(f, succ(n), x) = apply(f, iterate(f, n, x))
 
 // What this file proves (verified manifest):
 intheory iterateOnce
@@ -37,279 +40,327 @@ intheory iterateAdd
 intheory iterateIsInjective
 
 // One iterate is one application.
-theorem iterateOnce: forall f: Fn; forall x: Element; iterate(f, succ(ZERO), x) = apply(f, x)
+theorem iterateOnce: forall f: Fn; isFunction(f) -> forall x: Element;
+  iterate(f, succ(ZERO), x) = apply(f, x)
 proof
   @generalize-f |
     fix f: Fn {
-      @generalize-x |
-        fix x: Element {
-          @one-unfolds |
-            iterate(f, succ(ZERO), x) = apply(f, iterate(f, ZERO, x))
-            [using specialize iterateSucc(f, ZERO, x)]
-          @zero-is-the-point |
-            iterate(f, ZERO, x) = x
-            [using specialize iterateZero(f, x)]
-          @conclusion-once |
-            iterate(f, succ(ZERO), x) = apply(f, x)
-            [by rewrite zero-is-the-point one-unfolds]
+      @given-f-is-a-function |
+        assume isFunction(f) {
+          @f-is-a-function |
+            isFunction(f)
+            [by hypothesis given-f-is-a-function]
+          @generalize-x |
+            fix x: Element {
+              @one-unfolds |
+                iterate(f, succ(ZERO), x) = apply(f, iterate(f, ZERO, x))
+                [using specialize iterateSucc(f, ZERO, x) f-is-a-function]
+              @zero-is-the-point |
+                iterate(f, ZERO, x) = x
+                [using specialize iterateZero(f, x)]
+              @conclusion-once |
+                iterate(f, succ(ZERO), x) = apply(f, x)
+                [by rewrite zero-is-the-point one-unfolds]
+            }
+          @discharge-x |
+            forall x: Element; iterate(f, succ(ZERO), x) = apply(f, x)
+            [by generalize generalize-x]
         }
-      @discharge-x |
-        forall x: Element; iterate(f, succ(ZERO), x) = apply(f, x)
-        [by generalize generalize-x]
+      @discharge-f-is-a-function |
+        isFunction(f) -> forall x: Element; iterate(f, succ(ZERO), x) = apply(f, x)
+        [by discharge given-f-is-a-function]
     }
   @conclusion |
-    forall f: Fn; forall x: Element; iterate(f, succ(ZERO), x) = apply(f, x)
+    forall f: Fn; isFunction(f) -> forall x: Element;
+      iterate(f, succ(ZERO), x) = apply(f, x)
     [by generalize generalize-f]
 qed
 
 // The successor can be applied FIRST as well as last: f^(n+1)(x) = f^n(f(x)). Induction on n.
-theorem iterateSuccInside: forall f: Fn; forall x: Element; forall n: Nat;
+theorem iterateSuccInside: forall f: Fn; isFunction(f) -> forall x: Element; forall n: Nat;
   iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
 proof
   @generalize-f |
     fix f: Fn {
-      @generalize-x |
-        fix x: Element {
-          @one-is-the-application |
-            iterate(f, succ(ZERO), x) = apply(f, x)
-            [using specialize iterateOnce(f, x)]
-          @zero-inside-is-the-application |
-            iterate(f, ZERO, apply(f, x)) = apply(f, x)
-            [using specialize iterateZero(f, apply(f, x))]
-          @application-is-zero-inside |
-            apply(f, x) = iterate(f, ZERO, apply(f, x))
-            [by symmetry zero-inside-is-the-application]
-          @base-case |
-            iterate(f, succ(ZERO), x) = iterate(f, ZERO, apply(f, x))
-            [using chain one-is-the-application application-is-zero-inside]
-          @induction-step |
-            fix k: Nat {
-              @given-inductive-hypothesis |
-                assume iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) {
-                  @inductive-hypothesis |
-                    iterate(f, succ(k), x) = iterate(f, k, apply(f, x))
-                    [by hypothesis given-inductive-hypothesis]
-                  @outer-unfolds |
-                    iterate(f, succ(succ(k)), x) = apply(f, iterate(f, succ(k), x))
-                    [using specialize iterateSucc(f, succ(k), x)]
-                  @outer-through-hypothesis |
-                    iterate(f, succ(succ(k)), x) = apply(f, iterate(f, k, apply(f, x)))
-                    [by rewrite inductive-hypothesis outer-unfolds]
-                  @inner-unfolds |
-                    iterate(f, succ(k), apply(f, x)) = apply(f, iterate(f, k, apply(f, x)))
-                    [using specialize iterateSucc(f, k, apply(f, x))]
-                  @inner-unfolds-flipped |
-                    apply(f, iterate(f, k, apply(f, x))) = iterate(f, succ(k), apply(f, x))
-                    [by symmetry inner-unfolds]
-                  @conclusion-successor |
-                    iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
-                    [using chain outer-through-hypothesis inner-unfolds-flipped]
+      @given-f-is-a-function |
+        assume isFunction(f) {
+          @f-is-a-function |
+            isFunction(f)
+            [by hypothesis given-f-is-a-function]
+          @generalize-x |
+            fix x: Element {
+              @one-is-the-application |
+                iterate(f, succ(ZERO), x) = apply(f, x)
+                [using specialize iterateOnce(f, x) f-is-a-function]
+              @zero-inside-is-the-application |
+                iterate(f, ZERO, apply(f, x)) = apply(f, x)
+                [using specialize iterateZero(f, apply(f, x))]
+              @application-is-zero-inside |
+                apply(f, x) = iterate(f, ZERO, apply(f, x))
+                [by symmetry zero-inside-is-the-application]
+              @base-case |
+                iterate(f, succ(ZERO), x) = iterate(f, ZERO, apply(f, x))
+                [using chain one-is-the-application application-is-zero-inside]
+              @induction-step |
+                fix k: Nat {
+                  @given-inductive-hypothesis |
+                    assume iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) {
+                      @inductive-hypothesis |
+                        iterate(f, succ(k), x) = iterate(f, k, apply(f, x))
+                        [by hypothesis given-inductive-hypothesis]
+                      @outer-unfolds |
+                        iterate(f, succ(succ(k)), x) = apply(f, iterate(f, succ(k), x))
+                        [using specialize iterateSucc(f, succ(k), x)]
+                      @outer-through-hypothesis |
+                        iterate(f, succ(succ(k)), x) = apply(f, iterate(f, k, apply(f, x)))
+                        [by rewrite inductive-hypothesis outer-unfolds]
+                      @inner-unfolds |
+                        iterate(f, succ(k), apply(f, x)) = apply(f, iterate(f, k, apply(f, x)))
+                        [using specialize iterateSucc(f, k, apply(f, x))]
+                      @inner-unfolds-flipped |
+                        apply(f, iterate(f, k, apply(f, x))) = iterate(f, succ(k), apply(f, x))
+                        [by symmetry inner-unfolds]
+                      @conclusion-successor |
+                        iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
+                        [using chain outer-through-hypothesis inner-unfolds-flipped]
+                    }
+                  @induction-step-at-k |
+                    iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) -> iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
+                    [by discharge given-inductive-hypothesis]
                 }
-              @induction-step-at-k |
-                iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) -> iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
-                [by discharge given-inductive-hypothesis]
+              @induction-step-for-all-k |
+                forall k: Nat; iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) -> iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
+                [by generalize induction-step]
+              @conclusion-for-all-n |
+                forall n: Nat; iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
+                [using instantiation induction((fun k: Nat => iterate(f, succ(k), x) = iterate(f, k, apply(f, x)))) base-case induction-step-for-all-k]
             }
-          @induction-step-for-all-k |
-            forall k: Nat; iterate(f, succ(k), x) = iterate(f, k, apply(f, x)) -> iterate(f, succ(succ(k)), x) = iterate(f, succ(k), apply(f, x))
-            [by generalize induction-step]
-          @conclusion-for-all-n |
-            forall n: Nat; iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
-            [using instantiation induction((fun k: Nat => iterate(f, succ(k), x) = iterate(f, k, apply(f, x)))) base-case induction-step-for-all-k]
+          @discharge-x |
+            forall x: Element; forall n: Nat; iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
+            [by generalize generalize-x]
         }
-      @discharge-x |
-        forall x: Element; forall n: Nat; iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
-        [by generalize generalize-x]
+      @discharge-f-is-a-function |
+        isFunction(f) -> forall x: Element; forall n: Nat;
+          iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
+        [by discharge given-f-is-a-function]
     }
   @conclusion |
-    forall f: Fn; forall x: Element; forall n: Nat; iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
+    forall f: Fn; isFunction(f) -> forall x: Element; forall n: Nat;
+      iterate(f, succ(n), x) = iterate(f, n, apply(f, x))
     [by generalize generalize-f]
 qed
 
 // Iterating m+n times is iterating n times, then m: f^(m+n)(x) = f^m(f^n(x)). Induction on m.
-theorem iterateAdd: forall f: Fn; forall x: Element; forall n: Nat; forall m: Nat;
+theorem iterateAdd: forall f: Fn; isFunction(f) ->
+  forall x: Element; forall n: Nat; forall m: Nat;
   iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
 proof
   @generalize-f |
     fix f: Fn {
-      @generalize-x |
-        fix x: Element {
-          @generalize-n |
-            fix n: Nat {
-              @zero-plus-n |
-                add(ZERO, n) = n
-                [using specialize addZeroLeft(n)]
-              @zero-iterates-of-the-n-th |
-                iterate(f, ZERO, iterate(f, n, x)) = iterate(f, n, x)
-                [using specialize iterateZero(f, iterate(f, n, x))]
-              @n-th-is-zero-iterates-of-it |
-                iterate(f, n, x) = iterate(f, ZERO, iterate(f, n, x))
-                [by symmetry zero-iterates-of-the-n-th]
-              @base-case |
-                iterate(f, add(ZERO, n), x) = iterate(f, ZERO, iterate(f, n, x))
-                [by rewrite zero-plus-n n-th-is-zero-iterates-of-it]
-              @induction-step |
-                fix k: Nat {
-                  @given-inductive-hypothesis |
-                    assume iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) {
-                      @inductive-hypothesis |
-                        iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x))
-                        [by hypothesis given-inductive-hypothesis]
-                      @sum-steps |
-                        add(succ(k), n) = succ(add(k, n))
-                        [using specialize addSuccLeft(k, n)]
-                      @sum-iterate-unfolds |
-                        iterate(f, succ(add(k, n)), x) = apply(f, iterate(f, add(k, n), x))
-                        [using specialize iterateSucc(f, add(k, n), x)]
-                      @sum-iterate-through-hypothesis |
-                        iterate(f, succ(add(k, n)), x) = apply(f, iterate(f, k, iterate(f, n, x)))
-                        [by rewrite inductive-hypothesis sum-iterate-unfolds]
-                      @outer-unfolds |
-                        iterate(f, succ(k), iterate(f, n, x)) = apply(f, iterate(f, k, iterate(f, n, x)))
-                        [using specialize iterateSucc(f, k, iterate(f, n, x))]
-                      @outer-unfolds-flipped |
-                        apply(f, iterate(f, k, iterate(f, n, x))) = iterate(f, succ(k), iterate(f, n, x))
-                        [by symmetry outer-unfolds]
-                      @at-the-successor-sum |
-                        iterate(f, succ(add(k, n)), x) = iterate(f, succ(k), iterate(f, n, x))
-                        [using chain sum-iterate-through-hypothesis outer-unfolds-flipped]
-                      @conclusion-successor |
-                        iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
-                        [by rewrite sum-steps at-the-successor-sum]
+      @given-f-is-a-function |
+        assume isFunction(f) {
+          @f-is-a-function |
+            isFunction(f)
+            [by hypothesis given-f-is-a-function]
+          @generalize-x |
+            fix x: Element {
+              @generalize-n |
+                fix n: Nat {
+                  @zero-plus-n |
+                    add(ZERO, n) = n
+                    [using specialize addZeroLeft(n)]
+                  @zero-iterates-of-the-n-th |
+                    iterate(f, ZERO, iterate(f, n, x)) = iterate(f, n, x)
+                    [using specialize iterateZero(f, iterate(f, n, x))]
+                  @n-th-is-zero-iterates-of-it |
+                    iterate(f, n, x) = iterate(f, ZERO, iterate(f, n, x))
+                    [by symmetry zero-iterates-of-the-n-th]
+                  @base-case |
+                    iterate(f, add(ZERO, n), x) = iterate(f, ZERO, iterate(f, n, x))
+                    [by rewrite zero-plus-n n-th-is-zero-iterates-of-it]
+                  @induction-step |
+                    fix k: Nat {
+                      @given-inductive-hypothesis |
+                        assume iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) {
+                          @inductive-hypothesis |
+                            iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x))
+                            [by hypothesis given-inductive-hypothesis]
+                          @sum-steps |
+                            add(succ(k), n) = succ(add(k, n))
+                            [using specialize addSuccLeft(k, n)]
+                          @sum-iterate-unfolds |
+                            iterate(f, succ(add(k, n)), x) = apply(f, iterate(f, add(k, n), x))
+                            [using specialize iterateSucc(f, add(k, n), x) f-is-a-function]
+                          @sum-iterate-through-hypothesis |
+                            iterate(f, succ(add(k, n)), x) = apply(f, iterate(f, k, iterate(f, n, x)))
+                            [by rewrite inductive-hypothesis sum-iterate-unfolds]
+                          @outer-unfolds |
+                            iterate(f, succ(k), iterate(f, n, x)) = apply(f, iterate(f, k, iterate(f, n, x)))
+                            [using specialize iterateSucc(f, k, iterate(f, n, x))]
+                          @outer-unfolds-flipped |
+                            apply(f, iterate(f, k, iterate(f, n, x))) = iterate(f, succ(k), iterate(f, n, x))
+                            [by symmetry outer-unfolds]
+                          @at-the-successor-sum |
+                            iterate(f, succ(add(k, n)), x) = iterate(f, succ(k), iterate(f, n, x))
+                            [using chain sum-iterate-through-hypothesis outer-unfolds-flipped]
+                          @conclusion-successor |
+                            iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
+                            [by rewrite sum-steps at-the-successor-sum]
+                        }
+                      @induction-step-at-k |
+                        iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) -> iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
+                        [by discharge given-inductive-hypothesis]
                     }
-                  @induction-step-at-k |
-                    iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) -> iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
-                    [by discharge given-inductive-hypothesis]
+                  @induction-step-for-all-k |
+                    forall k: Nat; iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) -> iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
+                    [by generalize induction-step]
+                  @conclusion-for-all-m |
+                    forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
+                    [using instantiation induction((fun k: Nat => iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)))) base-case induction-step-for-all-k]
                 }
-              @induction-step-for-all-k |
-                forall k: Nat; iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)) -> iterate(f, add(succ(k), n), x) = iterate(f, succ(k), iterate(f, n, x))
-                [by generalize induction-step]
-              @conclusion-for-all-m |
-                forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
-                [using instantiation induction((fun k: Nat => iterate(f, add(k, n), x) = iterate(f, k, iterate(f, n, x)))) base-case induction-step-for-all-k]
+              @discharge-n |
+                forall n: Nat; forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
+                [by generalize generalize-n]
             }
-          @discharge-n |
-            forall n: Nat; forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
-            [by generalize generalize-n]
+          @discharge-x |
+            forall x: Element; forall n: Nat; forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
+            [by generalize generalize-x]
         }
-      @discharge-x |
-        forall x: Element; forall n: Nat; forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
-        [by generalize generalize-x]
+      @discharge-f-is-a-function |
+        isFunction(f) -> forall x: Element; forall n: Nat; forall m: Nat;
+          iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
+        [by discharge given-f-is-a-function]
     }
   @conclusion |
-    forall f: Fn; forall x: Element; forall n: Nat; forall m: Nat; iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
+    forall f: Fn; isFunction(f) -> forall x: Element; forall n: Nat; forall m: Nat;
+      iterate(f, add(m, n), x) = iterate(f, m, iterate(f, n, x))
     [by generalize generalize-f]
 qed
 
 // Iterates of a one-to-one map are one-to-one: f^n(u) = f^n(v) forces u = v. Induction on n,
 // peeling the outer application each step (the successor applied FIRST, then injectivity).
-theorem iterateIsInjective: forall f: Fn; injective(f) -> forall n: Nat; forall u: Element; forall v: Element;
+theorem iterateIsInjective: forall f: Fn; isFunction(f) -> injective(f) ->
+  forall n: Nat; forall u: Element; forall v: Element;
   iterate(f, n, u) = iterate(f, n, v) -> u = v
 proof
   @generalize-f |
     fix f: Fn {
-      @given-injective |
-        assume injective(f) {
-          @injective |
-            forall a: Element; forall b: Element; apply(f, a) = apply(f, b) -> a = b
-            [by hypothesis given-injective]
-          // base case: zero iterates are the points themselves
-          @base-case-proof |
-            fix u: Element {
-              @inner-base |
-                fix v: Element {
-                  @given-equal-base |
-                    assume iterate(f, ZERO, u) = iterate(f, ZERO, v) {
-                      @zero-iterates-equal |
-                        iterate(f, ZERO, u) = iterate(f, ZERO, v)
-                        [by hypothesis given-equal-base]
-                      @u-is-its-zeroth |
-                        iterate(f, ZERO, u) = u
-                        [using specialize iterateZero(f, u)]
-                      @v-is-its-zeroth |
-                        iterate(f, ZERO, v) = v
-                        [using specialize iterateZero(f, v)]
-                      @u-is-v-zeroth |
-                        u = iterate(f, ZERO, v)
-                        [by rewrite u-is-its-zeroth zero-iterates-equal]
-                      @conclusion-base-equal |
-                        u = v
-                        [using chain u-is-v-zeroth v-is-its-zeroth]
+      @given-f-is-a-function |
+        assume isFunction(f) {
+          @f-is-a-function |
+            isFunction(f)
+            [by hypothesis given-f-is-a-function]
+          @given-injective |
+            assume injective(f) {
+              @injective |
+                forall a: Element; forall b: Element; apply(f, a) = apply(f, b) -> a = b
+                [by hypothesis given-injective]
+              // base case: zero iterates are the points themselves
+              @base-case-proof |
+                fix u: Element {
+                  @inner-base |
+                    fix v: Element {
+                      @given-equal-base |
+                        assume iterate(f, ZERO, u) = iterate(f, ZERO, v) {
+                          @zero-iterates-equal |
+                            iterate(f, ZERO, u) = iterate(f, ZERO, v)
+                            [by hypothesis given-equal-base]
+                          @u-is-its-zeroth |
+                            iterate(f, ZERO, u) = u
+                            [using specialize iterateZero(f, u)]
+                          @v-is-its-zeroth |
+                            iterate(f, ZERO, v) = v
+                            [using specialize iterateZero(f, v)]
+                          @u-is-v-zeroth |
+                            u = iterate(f, ZERO, v)
+                            [by rewrite u-is-its-zeroth zero-iterates-equal]
+                          @conclusion-base-equal |
+                            u = v
+                            [using chain u-is-v-zeroth v-is-its-zeroth]
+                        }
+                      @conclusion-base-implication |
+                        iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
+                        [by discharge given-equal-base]
                     }
-                  @conclusion-base-implication |
-                    iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
-                    [by discharge given-equal-base]
+                  @discharge-base-v |
+                    forall v: Element; iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
+                    [by generalize inner-base]
                 }
-              @discharge-base-v |
-                forall v: Element; iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
-                [by generalize inner-base]
-            }
-          @base-case |
-            forall u: Element; forall v: Element; iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
-            [by generalize base-case-proof]
-          // inductive step
-          @induction-step |
-            fix k: Nat {
-              @given-inductive-hypothesis |
-                assume forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v {
-                  @inductive-hypothesis |
-                    forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v
-                    [by hypothesis given-inductive-hypothesis]
-                  @generalize-u |
-                    fix u: Element {
-                      @generalize-v |
-                        fix v: Element {
-                          @given-equal |
-                            assume iterate(f, succ(k), u) = iterate(f, succ(k), v) {
-                              @successor-iterates-equal |
-                                iterate(f, succ(k), u) = iterate(f, succ(k), v)
-                                [by hypothesis given-equal]
-                              @u-successor-inside |
-                                iterate(f, succ(k), u) = iterate(f, k, apply(f, u))
-                                [using specialize iterateSuccInside(f, u, k)]
-                              @v-successor-inside |
-                                iterate(f, succ(k), v) = iterate(f, k, apply(f, v))
-                                [using specialize iterateSuccInside(f, v, k)]
-                              @images-iterates-equal-left |
-                                iterate(f, k, apply(f, u)) = iterate(f, succ(k), v)
-                                [by rewrite u-successor-inside successor-iterates-equal]
-                              @images-iterates-equal |
-                                iterate(f, k, apply(f, u)) = iterate(f, k, apply(f, v))
-                                [by rewrite v-successor-inside images-iterates-equal-left]
-                              @images-equal |
-                                apply(f, u) = apply(f, v)
-                                [using specialize inductive-hypothesis(apply(f, u), apply(f, v)) images-iterates-equal]
-                              @conclusion-equal |
-                                u = v
-                                [using specialize injective(u, v) images-equal]
+              @base-case |
+                forall u: Element; forall v: Element; iterate(f, ZERO, u) = iterate(f, ZERO, v) -> u = v
+                [by generalize base-case-proof]
+              // inductive step
+              @induction-step |
+                fix k: Nat {
+                  @given-inductive-hypothesis |
+                    assume forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v {
+                      @inductive-hypothesis |
+                        forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v
+                        [by hypothesis given-inductive-hypothesis]
+                      @generalize-u |
+                        fix u: Element {
+                          @generalize-v |
+                            fix v: Element {
+                              @given-equal |
+                                assume iterate(f, succ(k), u) = iterate(f, succ(k), v) {
+                                  @successor-iterates-equal |
+                                    iterate(f, succ(k), u) = iterate(f, succ(k), v)
+                                    [by hypothesis given-equal]
+                                  @u-successor-inside |
+                                    iterate(f, succ(k), u) = iterate(f, k, apply(f, u))
+                                    [using specialize iterateSuccInside(f, u, k)]
+                                  @v-successor-inside |
+                                    iterate(f, succ(k), v) = iterate(f, k, apply(f, v))
+                                    [using specialize iterateSuccInside(f, v, k)]
+                                  @images-iterates-equal-left |
+                                    iterate(f, k, apply(f, u)) = iterate(f, succ(k), v)
+                                    [by rewrite u-successor-inside successor-iterates-equal]
+                                  @images-iterates-equal |
+                                    iterate(f, k, apply(f, u)) = iterate(f, k, apply(f, v))
+                                    [by rewrite v-successor-inside images-iterates-equal-left]
+                                  @images-equal |
+                                    apply(f, u) = apply(f, v)
+                                    [using specialize inductive-hypothesis(apply(f, u), apply(f, v)) images-iterates-equal]
+                                  @conclusion-equal |
+                                    u = v
+                                    [using specialize injective(u, v) images-equal]
+                                }
+                              @conclusion-implication |
+                                iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
+                                [by discharge given-equal]
                             }
-                          @conclusion-implication |
-                            iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
-                            [by discharge given-equal]
+                          @discharge-v |
+                            forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
+                            [by generalize generalize-v]
                         }
-                      @discharge-v |
-                        forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
-                        [by generalize generalize-v]
+                      @discharge-u |
+                        forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
+                        [by generalize generalize-u]
                     }
-                  @discharge-u |
-                    forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v
-                    [by generalize generalize-u]
+                  @induction-step-at-k |
+                    (forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v) -> (forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v)
+                    [by discharge given-inductive-hypothesis]
                 }
-              @induction-step-at-k |
-                (forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v) -> (forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v)
-                [by discharge given-inductive-hypothesis]
+              @induction-step-for-all-k |
+                forall k: Nat; (forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v) -> (forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v)
+                [by generalize induction-step]
+              @conclusion-for-all-n |
+                forall n: Nat; forall u: Element; forall v: Element; iterate(f, n, u) = iterate(f, n, v) -> u = v
+                [using instantiation induction((fun k: Nat => forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v)) base-case induction-step-for-all-k]
             }
-          @induction-step-for-all-k |
-            forall k: Nat; (forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v) -> (forall u: Element; forall v: Element; iterate(f, succ(k), u) = iterate(f, succ(k), v) -> u = v)
-            [by generalize induction-step]
-          @conclusion-for-all-n |
-            forall n: Nat; forall u: Element; forall v: Element; iterate(f, n, u) = iterate(f, n, v) -> u = v
-            [using instantiation induction((fun k: Nat => forall u: Element; forall v: Element; iterate(f, k, u) = iterate(f, k, v) -> u = v)) base-case induction-step-for-all-k]
+          @conclusion-injective-implication |
+            injective(f) -> forall n: Nat; forall u: Element; forall v: Element; iterate(f, n, u) = iterate(f, n, v) -> u = v
+            [by discharge given-injective]
         }
-      @conclusion-injective-implication |
-        injective(f) -> forall n: Nat; forall u: Element; forall v: Element; iterate(f, n, u) = iterate(f, n, v) -> u = v
-        [by discharge given-injective]
+      @discharge-f-is-a-function |
+        isFunction(f) -> injective(f) ->
+          forall n: Nat; forall u: Element; forall v: Element;
+          iterate(f, n, u) = iterate(f, n, v) -> u = v
+        [by discharge given-f-is-a-function]
     }
   @conclusion |
-    forall f: Fn; injective(f) -> forall n: Nat; forall u: Element; forall v: Element; iterate(f, n, u) = iterate(f, n, v) -> u = v
+    forall f: Fn; isFunction(f) -> injective(f) ->
+      forall n: Nat; forall u: Element; forall v: Element;
+      iterate(f, n, u) = iterate(f, n, v) -> u = v
     [by generalize generalize-f]
 qed
```
