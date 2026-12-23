//! `2b4m fmt`: parse a file and print it back in canonical layout.
//!
//! The layout lives in the AST's `render` methods (`src/ast.zig`), over a `Canvas`. This file
//! is the entry: it runs a SURFACE parse (`Parser.initSurface`), which keeps comments and a
//! literate document's prose and checks syntax only, so a file whose proofs are wrong still
//! formats. One that does not parse is refused with the parser's diagnostic.
//!
//! The output depends on the parsed file alone. Line breaks and spacing in the source carry no
//! meaning, with one exception: a blank line between two comments keeps them separate blocks.
//! Names, and the text of a comment, are never changed.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Diagnostics = @import("diagnostics.zig");
const Parser = @import("parser.zig").Parser;
const Canvas = @import("Canvas.zig");

pub const Diagnostic = struct {
    /// 1-based, as diagnostics everywhere else in the project are
    line: u32,
    col: u32,
    /// `<line>:<col>: error: <what>`, ready to print
    message: []const u8,
};

pub const Result = struct {
    /// the formatted source, or the source unchanged when there is a diagnostic
    text: []const u8,
    diagnostic: ?Diagnostic,
};

pub const Kind = enum {
    /// a `.b4m` file, or one declaration out of it
    source,
    /// a Markdown document with 2b4m in its ```2b4m fences
    literate,
};

/// Format `source`, or report the first syntax error in it.
pub fn check(arena: Allocator, source: []const u8, kind: Kind) Allocator.Error!Result {
    var sink: Diagnostics.Sink = .init(arena);
    var parser = try Parser.initSurface(arena, source, &sink, kind == .literate);
    const file = try parser.parseFile();
    if (sink.list.items.len != 0) {
        var first = sink.list.items[0];
        for (sink.list.items) |d| if (d.offset < first.offset) {
            first = d;
        };
        const loc = std.zig.findLineColumn(source, @min(first.offset, source.len));
        return .{ .text = source, .diagnostic = .{
            .line = @intCast(loc.line + 1),
            .col = @intCast(loc.column + 1),
            .message = try std.fmt.allocPrint(arena, "{d}:{d}: error: {s}", .{ loc.line + 1, loc.column + 1, first.message }),
        } };
    }
    var out: Canvas = .init(arena, source, file.trivia);
    try file.render(&out);
    return .{ .text = try out.finish(), .diagnostic = null };
}

// --- tests ---

const testing = std.testing;

fn expectFmtAs(kind: Kind, input: []const u8, expected: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    // the second pass checks that formatting is a fixpoint
    for ([_][]const u8{ input, expected }) |source| {
        const got = try check(arena, source, kind);
        if (got.diagnostic) |d| {
            std.debug.print("does not parse: {s}\n", .{d.message});
            return error.TestUnexpectedError;
        }
        try testing.expectEqualStrings(expected, got.text);
    }
}

fn expectFmt(input: []const u8, expected: []const u8) !void {
    return expectFmtAs(.source, input, expected);
}

fn expectFmtError(input: []const u8, expected_msg: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const r = try check(arena_state.allocator(), input, .source);
    const d = r.diagnostic orelse return error.TestExpectedError;
    try testing.expectEqualStrings(expected_msg, d.message);
    try testing.expectEqualStrings(input, r.text);
}

test "spacing within a declaration is canonical, whatever the source's was" {
    try expectFmt(
        \\sort   Nat
        \\  sort Odd=Nat where odd  and small
        \\oper   succ( n:Nat where odd ) => Nat   requires n!=ZERO
        \\macro avoids( x,s )=x  !=  s
        \\axiom a(x:Nat,prop( Nat ),f(Nat , Nat)=>Nat):forall b,c:Nat ;succ(b)!=ZERO
        \\hole h  cites "Judson, 1.2":(  not p() ) and q()
        \\
    ,
        \\sort Nat
        \\sort Odd = Nat where odd and small
        \\
        \\oper succ(n: Nat where odd) => Nat requires n != ZERO
        \\
        \\macro avoids(x, s) = x != s
        \\
        \\axiom a(x: Nat, prop(Nat), f(Nat, Nat) => Nat): forall b, c: Nat; succ(b) != ZERO
        \\
        \\hole h cites "Judson, 1.2": (not p()) and q()
        \\
    );
}

test "a train of one kind has no blank lines; a change of kind has one; facts stand alone" {
    try expectFmt(
        \\theory a <<< "a.b4m"
        \\
        \\theory b <<< "b.b4m"
        \\sort S = a.S
        \\const C = a.C
        \\
        \\
        \\const D = b.D
        \\fact x = a.x
        \\fact y = b.y
        \\axiom p: C = C
        \\axiom q: D = D
        \\model M {
        \\
        \\  a.S: S
        \\
        \\  a.x <- p
        \\}
        \\const E: S
        \\
    ,
        \\theory a <<< "a.b4m"
        \\theory b <<< "b.b4m"
        \\
        \\sort S = a.S
        \\
        \\const C = a.C
        \\const D = b.D
        \\
        \\fact x = a.x
        \\fact y = b.y
        \\
        \\axiom p: C = C
        \\
        \\axiom q: D = D
        \\
        \\model M {
        \\  a.S: S
        \\  a.x <- p
        \\}
        \\
        \\const E: S
        \\
    );
}

test "a comment block touches the fact or model below it, and nothing else" {
    try expectFmt(
        \\// the file
        \\sort S
        \\// about C
        \\const C: S
        \\// about p
        \\
        \\axiom p: C = C
        \\// about M
        \\
        \\model M {
        \\}
        \\// the end
    ,
        \\// the file
        \\
        \\sort S
        \\
        \\// about C
        \\
        \\const C: S
        \\
        \\// about p
        \\axiom p: C = C
        \\
        \\// about M
        \\model M {
        \\}
        \\
        \\// the end
        \\
    );
}

test "a blank line between two comments keeps them separate blocks" {
    try expectFmt(
        \\// the file
        \\
        \\
        \\// about p
        \\// and more
        \\axiom p: C = C
        \\
    ,
        \\// the file
        \\
        \\// about p
        \\// and more
        \\axiom p: C = C
        \\
    );
}

test "a comment has one space after its marker; its text is otherwise kept" {
    try expectFmt(
        \\//tight
        \\//   indented
        \\//
        \\///triple
        \\//! bang
        \\// / a slash
        \\
    ,
        \\// tight
        \\//   indented
        \\//
        \\///triple
        \\//! bang
        \\// / a slash
        \\
    );
}

test "proof steps: label alone on its line, blocks nest, no blank lines" {
    try expectFmt(
        \\theorem t: p() -> q()
        \\proof
        \\
        \\  @outer| assume p() {   @inner| p()
        \\  [by hypothesis outer]
        \\
        \\  @w | q() [by cite r]}
        \\  @f | fix a:Nat { @u | unpack b:Nat from w { @s | p() [using theory(h) definition(1) f] } }
        \\  @r| q()
        \\  case d {
        \\  @a| assume p() { @c| q() [by hypothesis a] }
        \\  }
        \\qed
        \\
    ,
        \\theorem t: p() -> q()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\      @w |
        \\        q()
        \\        [by cite r]
        \\    }
        \\  @f |
        \\    fix a: Nat {
        \\      @u |
        \\        unpack b: Nat from w {
        \\          @s |
        \\            p()
        \\            [using theory(h) definition(1) f]
        \\        }
        \\    }
        \\  @r |
        \\    q()
        \\    case d {
        \\      @a |
        \\        assume p() {
        \\          @c |
        \\            q()
        \\            [by hypothesis a]
        \\        }
        \\    }
        \\qed
        \\
    );
}

test "every form of justification is written back" {
    for ([_][]const u8{
        "[by definition f]",
        "[by definition(1) f]",
        "[using model(M) a.b]",
        "[using model(M) a.sch(fun k: Nat => p(k), q) base]",
        "[using model(M) a.b arithmetic(i <- r) polynomial(r <- c)]",
        "[using model(M) a.sch(fun k: Nat => p(k)) base arithmetic(i <- r)]",
        "[using theory(I) definition f]",
        "[using instantiation induction((fun k: Nat => p(k))) base step]",
        "[using specialize a-step(a, f(b)) c-1 d]",
        "[using arithmetic(peano) fallback(thm) a]",
        "[using polynomial]",
    }) |justification| {
        const source = try std.fmt.allocPrint(testing.allocator, "theorem t: p()\nproof\n  @c |\n    p()\n    {s}\nqed\n", .{justification});
        defer testing.allocator.free(source);
        try expectFmt(source, source);
    }
}

test "comments in a proof or model keep the indent of what follows, or of the block they end" {
    try expectFmt(
        \\theorem t: p()
        \\// before proof
        \\proof
        \\// why
        \\  @g | fix a: Nat { // trailing a brace
        \\// first
        \\
        \\// second
        \\  @s | p() // trailing a formula
        \\  [by cite e]
        \\// ends the block
        \\  }
        \\// ends the proof
        \\qed
        \\model M {
        \\  a: b // why b
        \\// next
        \\  c <- d
        \\// ends the model
        \\}
        \\
    ,
        \\theorem t: p()
        \\// before proof
        \\proof
        \\  // why
        \\  @g |
        \\    fix a: Nat { // trailing a brace
        \\      // first
        \\      // second
        \\      @s |
        \\        p() // trailing a formula
        \\        [by cite e]
        \\      // ends the block
        \\    }
        \\  // ends the proof
        \\qed
        \\
        \\model M {
        \\  a: b // why b
        \\  // next
        \\  c <- d
        \\  // ends the model
        \\}
        \\
    );
}

test "a comment in the middle of a formula survives" {
    try expectFmt(
        \\axiom a: p() and // first
        \\  // second
        \\  q()
        \\
    ,
        \\axiom a: p() and // first
        \\  // second
        \\  q()
        \\
    );
}

test "a formula that fits is one line; a long one breaks at its outermost operator" {
    try expectFmt(
        \\axiom short: forall a: Nat;
        \\  p(a) ->
        \\  q(a)
        \\axiom chain: forall first: Nature; forall second: Nature; lessThan(first, second) -> lessThan(second, first) -> first = second
        \\axiom group: (forall first: Nature; lessThan(first, limit)) and (forall second: Nature; lessThan(second, limit))
        \\axiom sides: combine(aRatherLongFirstName, aRatherLongSecondName) = combine(aRatherLongSecondName, aRatherLongFirstName)
        \\
    ,
        \\axiom short: forall a: Nat; p(a) -> q(a)
        \\
        \\axiom chain:
        \\  forall first: Nature; forall second: Nature;
        \\    lessThan(first, second) -> lessThan(second, first) -> first = second
        \\
        \\axiom group:
        \\  (forall first: Nature; lessThan(first, limit)) and
        \\  (forall second: Nature; lessThan(second, limit))
        \\
        \\axiom sides:
        \\  combine(aRatherLongFirstName, aRatherLongSecondName) =
        \\    combine(aRatherLongSecondName, aRatherLongFirstName)
        \\
    );
}

test "a long call or justification fills its lines" {
    try expectFmt(
        \\theorem t: p()
        \\proof
        \\  @c |
        \\    p()
        \\    [using specialize theCombinationIsBounded(aRatherLongFirstName, aRatherLongSecondName, aThirdName, d) the-first-step the-second-step]
        \\qed
        \\
    ,
        \\theorem t: p()
        \\proof
        \\  @c |
        \\    p()
        \\    [using specialize theCombinationIsBounded(aRatherLongFirstName, aRatherLongSecondName,
        \\      aThirdName, d) the-first-step the-second-step]
        \\qed
        \\
    );
}

test "a cited name stays on its rule's line, however long" {
    try expectFmt(
        \\theorem t: p()
        \\proof
        \\  @c |
        \\    p()
        \\    [by cite aVeryLongTheoremNameThatRunsPastTheLineWidthOnItsOwnWithoutAnyOtherWordsBesideIt]
        \\  @d |
        \\    p()
        \\    [using theory(source_theory) aVeryLongTheoremNameThatRunsPastTheLineWidthOnItsOwnWithoutHelp]
        \\  @conclusion |
        \\    p()
        \\    [using tautology c d]
        \\qed
        \\
    ,
        \\theorem t: p()
        \\proof
        \\  @c |
        \\    p()
        \\    [by cite aVeryLongTheoremNameThatRunsPastTheLineWidthOnItsOwnWithoutAnyOtherWordsBesideIt]
        \\  @d |
        \\    p()
        \\    [using theory(source_theory) aVeryLongTheoremNameThatRunsPastTheLineWidthOnItsOwnWithoutHelp]
        \\  @conclusion |
        \\    p()
        \\    [using tautology c d]
        \\qed
        \\
    );
}

test "parentheses are kept where they group, dropped around an atom" {
    try expectFmt(
        \\axiom a: ((p())) and ((a = b)) and (forall x: S; q(x))
        \\
    ,
        \\axiom a: p() and (a = b) and (forall x: S; q(x))
        \\
    );
}

test "a definition block: one clause per line, sections in canonical order" {
    try expectFmt(
        \\oper g(a: N, n: N) => N: g(a, n) = a when n = Z; // the base
        \\  // the step
        \\  g(a, n) = s(g(a, prev(n))) when n != Z.
        \\  termination(peano): _, {gIsGrounded,gGrounded}
        \\  consistency(peano):   _
        \\oper size(A: Set) => Nat: hasSize(A, size(A)) when isFinite(A).
        \\  uniqueness: u
        \\  existence: e
        \\pred base(): base() iff p().
        \\
    ,
        \\oper g(a: N, n: N) => N:
        \\  g(a, n) = a when n = Z; // the base
        \\  // the step
        \\  g(a, n) = s(g(a, prev(n))) when n != Z.
        \\  consistency(peano): _
        \\  termination(peano): _, {gIsGrounded, gGrounded}
        \\oper size(A: Set) => Nat:
        \\  hasSize(A, size(A)) when isFinite(A).
        \\  existence: e,
        \\  uniqueness: u
        \\
        \\pred base():
        \\  base() iff p().
        \\
    );
}

test "a file that is wrong but parses still formats" {
    // the block mixes clause kinds, omits its obligations, and cites nothing that exists
    try expectFmt(
        \\oper f(a: N) => N:
        \\  f(a) = f(a);
        \\  p(f(a)).
        \\
    ,
        \\oper f(a: N) => N:
        \\  f(a) = f(a);
        \\  p(f(a)).
        \\
    );
}

test "a file that does not parse is refused at its first error, and left alone" {
    try expectFmtError("sort T\n}\n", "2:1: error: expected a declaration, got '}'");
    try expectFmtError(
        \\theorem t: p()
        \\proof
        \\  @outer |
        \\    assume p() {
        \\      @inner |
        \\        p()
        \\        [by hypothesis outer]
        \\qed
        \\
    , "8:1: error: expected a step label '@name', got 'qed'");
}

test "a literate document: its blocks are formatted, everything else is copied" {
    try expectFmtAs(.literate,
        \\#   Title
        \\
        \\Some   prose.
        \\
        \\```2b4m
        \\
        \\sort   S
        \\// about p
        \\theorem p: a
        \\proof
        \\@conclusion | a [by cite h]
        \\qed
        \\
        \\```
        \\
        \\```zig
        \\const x=1;
        \\```
        \\```2b4m
        \\axiom   q: b
        \\```
        \\
        \\more   prose
    ,
        \\#   Title
        \\
        \\Some   prose.
        \\
        \\```2b4m
        \\sort S
        \\
        \\// about p
        \\theorem p: a
        \\proof
        \\  @conclusion |
        \\    a
        \\    [by cite h]
        \\qed
        \\```
        \\
        \\```zig
        \\const x=1;
        \\```
        \\```2b4m
        \\axiom q: b
        \\```
        \\
        \\more   prose
    );
}

test "a document with no 2b4m in it is copied" {
    const source = "```\n@not a step | but looks like one\n```\n";
    try expectFmtAs(.literate, source, source);
}

test "a diagnostic in a literate document has the document's line number" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const r = try check(arena_state.allocator(), "prose\n\n```2b4m\nsort 5\n```\n", .literate);
    try testing.expect(std.mem.startsWith(u8, r.diagnostic.?.message, "4:6: error: "));
}
