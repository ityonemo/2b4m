//! Recursive-descent parser for .b4m files.
//! Error recovery: on a parse error inside a declaration, record one diagnostic
//! and skip to the next top-level declaration keyword.
//!
//! Expression grammar (one unified Expr for terms and formulas):
//!   expr    := quant | lambda | implies
//!   quant   := ('forall'|'exists') binders ';' expr
//!   lambda  := 'fun' lbinders '=>' expr
//!   lbinders := binders (',' binders)*   // each group its own sort
//!   binders := ident (',' ident)* ':' ident
//!   implies := or ('->' expr)?          // right-assoc, lowest precedence
//!   or      := and ('or' and)*
//!   and     := cmp ('and' cmp)*
//!   cmp     := unary (('='|'!=') unary)?  // non-associative
//!   unary   := 'not' unary | primary
//!   primary := ident | ident '(' expr,* ')' | '(' expr ')'

const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer.zig");
const Token = lexer.Token;
const ast = @import("ast.zig");
const Diagnostics = @import("diagnostics.zig");
const InternPool = @import("InternPool.zig");

const ParseError = error{ Recover, OutOfMemory };

/// Is `name` a `by`-side KERNEL primitive? Derived from `InternPool.RuleStr` (the reserved
/// rule vocabulary) minus the `using`-side words its `keyword()` marks (`instantiation`,
/// `model`) — one source of truth, so a new kernel rule added to RuleStr is admitted here
/// automatically. Anything else (accelerant names, typos) is `using`-side.
fn isKernelRule(name: []const u8) bool {
    inline for (@typeInfo(InternPool.RuleStr).@"enum".fields) |f| {
        if (@field(InternPool.RuleStr, f.name).keyword() == .by and std.mem.eql(u8, name, f.name)) {
            return true;
        }
    }
    return false;
}

/// Tactics that accept a `(theory)` argument naming the module their
/// vocabulary + lemmas resolve against (reusing the claim's `schema` slot).
/// The right-hand side of a clause's defining relation: the `=` of a function clause or the
/// `iff` of a predicate one. Descends a leading `->`, because a clause may state its guard as
/// an ANTECEDENT rather than with `when` (`(not (i = k)) -> coeff(monomial(a, k), i) = zeroR`
/// — the shape the whole `monomial` family uses). Null for any other shape, which cannot
/// state an obligation.
fn rhsOf(e: *const ast.Expr) ?*const ast.Expr {
    return switch (e.*) {
        .binary => |b| switch (b.op) {
            .equal, .iff => b.rhs,
            .implies => rhsOf(b.rhs),
            else => null,
        },
        else => null,
    };
}

/// The namespace a clause's CONSTRUCTOR pattern is qualified by, if any — `peano.succ(n)`
/// yields `peano`. That is the theory whose vacuity schema `definition_consistency` needs, and
/// reading it off the token's qualifier is purely syntactic (the parser has no sorts).
///
/// Read from the matched ARGUMENTS only, never the right-hand side: a clause's RHS is full of
/// unrelated qualifiers (`cpower(a, NAT_ZERO) = complex.ONE` would yield `complex`), and it is
/// the pattern that names the constructors. Searched across every clause, since a split
/// commonly writes one side unqualified through a local alias (`NAT_ZERO`) and the other
/// qualified (`peano.succ`). Null when no pattern is qualified: the file owns its
/// constructors, so local resolution is right.
fn constructorTheory(clauses: []const Parser.Clause, sym: lexer.Token) ?lexer.Token {
    for (clauses) |c| {
        const app = findApplication(c.body, sym) orelse continue;
        for (app.args) |arg| {
            if (qualifierIn(arg)) |q| return q;
        }
    }
    return null;
}

fn qualifierIn(e: *const ast.Expr) ?lexer.Token {
    switch (e.*) {
        .call => |c| {
            if (c.callee.qualifier != InternPool.StrId.none) {
                var t = c.callee;
                t.name = c.callee.qualifier;
                t.qualifier = InternPool.StrId.none;
                return t;
            }
            for (c.args) |a| if (qualifierIn(a)) |q| return q;
            return null;
        },
        .binary => |b| return qualifierIn(b.lhs) orelse qualifierIn(b.rhs),
        .not => |n| return qualifierIn(n.operand),
        .quant => |q| return qualifierIn(q.body),
        .lambda => |l| return qualifierIn(l.body),
        .name => |t| {
            if (t.qualifier == InternPool.StrId.none) return null;
            var out = t;
            out.name = t.qualifier;
            out.qualifier = InternPool.StrId.none;
            return out;
        },
    }
}

/// The LEFT-hand side of a clause's defining relation, descending a leading `->` the same way
/// `rhsOf` does. This is the clause's defining APPLICATION, which pins each clause variable's
/// sort by argument position.
fn lhsOf(e: *const ast.Expr) ?*const ast.Expr {
    return switch (e.*) {
        .binary => |b| switch (b.op) {
            .equal, .iff => b.lhs,
            .implies => lhsOf(b.rhs),
            else => null,
        },
        else => null,
    };
}

/// A clause's guard written as a leading `->` ANTECEDENT, else null. The `when` form and this
/// one mean the same thing (the parser desugars `when` to exactly this), so a consistency
/// obligation must read both.
fn antecedentOf(e: *const ast.Expr) ?*const ast.Expr {
    return switch (e.*) {
        .binary => |b| if (b.op == .implies) b.lhs else null,
        else => null,
    };
}

/// Is the clause EXPLICIT — the macro symbol standing alone as the left-hand side?
///
/// An explicit clause is a REWRITE (`f(Z) = Z`, `p(x) iff q(x)`): the symbol is eliminable,
/// which is what makes the definition conservative, and the only obligation it owes is that
/// its clauses AGREE where they overlap (`consistency:`).
///
/// An IMPLICIT clause has the symbol somewhere else — `mul(a, recip(a)) = ONE` characterizes
/// `recip` by a property rather than giving its value. There is no rewrite direction, the
/// symbol is not eliminable, and the clause asserts that a value with that property EXISTS.
/// So it owes `existence:` and `uniqueness:` instead. Without them a user can derive a
/// contradiction: a clause `mul(a, natRecip(a)) = ONE` over ℕ reaches `ZERO = ONE`.
///
/// The test reads the LEFT side only. `f(s(n)) = s(f(n))` is EXPLICIT even though `f` also
/// appears on the right: the left side is still a rewrite target, and the right-hand
/// recurrence is what `termination:` governs.
///
/// Called on the clause BODY, after any `when` guard has been split off, so a guarded clause
/// is classified by its equation rather than its condition.
/// Is `clause` exactly `name(params) = body` (or `name = body` for a const), its head the
/// declared parameters in order? Only such a clause can be written as the short form, which
/// builds that head itself.
fn headIsTheParameters(clause: *const ast.Expr, name: lexer.Token, params: []const ast.Binder) bool {
    const eq = switch (clause.*) {
        .binary => |b| if (b.op == .equal) b else return false,
        else => return false,
    };
    return switch (eq.lhs.*) {
        .name => |n| params.len == 0 and n.name == name.name,
        .call => |c| blk: {
            if (c.callee.name != name.name or c.callee.qualifier != InternPool.StrId.none) break :blk false;
            if (c.args.len != params.len) break :blk false;
            for (c.args, params) |arg, p| switch (arg.*) {
                .name => |n| if (n.name != p.name.name or n.qualifier != InternPool.StrId.none) break :blk false,
                else => break :blk false,
            };
            break :blk true;
        },
        else => false,
    };
}

fn clauseIsExplicit(e: *const ast.Expr, name: lexer.Token) bool {
    // implication guards (`(not (i = k)) -> coeff(...) = ZERO`) classify by the final CONSEQUENT
    const body = stripGuards(e);
    // No top-level equation or biconditional = nothing to rewrite with, so IMPLICIT. Reached
    // by a clause that is a bare predicate application: `hasSize(a, size(a)) when isFinite(a)`
    // (`std/set/finite.b4m`) characterizes `size` without equating it to anything, and its own
    // comment says so — "a set's size is whatever size it has".
    const eq = switch (body.*) {
        .binary => |b| switch (b.op) {
            .equal, .iff => b,
            else => return false,
        },
        else => return false,
    };
    return switch (eq.lhs.*) {
        .call => |c| c.callee.name == name.name and c.callee.qualifier == InternPool.StrId.none,
        .name => |n| n.name == name.name,
        else => false,
    };
}

/// The clause's application of the symbol being DEFINED, searched left-to-right. A clause
/// states its symbol applied to the patterns it matches (`coeff(monomial(a, k), k) = a`
/// applies `monomial`, nested inside another call), so the search descends.
/// Every application of `name` on a clause's RIGHT-HAND SIDE, in source order — the clause's
/// RECURSIVE CALLS. Collects all of them, where `findApplication` stops at the first: `fib`'s
/// step arm calls twice (`fib(sub(k, ONE))`, `fib(sub(k, TWO))`) and the generated predicate
/// transcribes both.
///
/// Reads the RIGHT side only. A clause whose LHS nests the symbol in an accessor
/// (`coeff(monomial(a, k), i) = zeroR`) is not recursive at all — 19 such clauses in `std`,
/// and the naive "symbol appears twice" test flags every one.
fn collectRecursiveCalls(
    arena: std.mem.Allocator,
    e: *const ast.Expr,
    name: lexer.Token,
    out: *std.ArrayList(ast.Expr.Call),
) std.mem.Allocator.Error!void {
    switch (e.*) {
        .call => |c| {
            if (c.callee.name == name.name and c.callee.qualifier == InternPool.StrId.none) try out.append(arena, c);
            for (c.args) |a| try collectRecursiveCalls(arena, a, name, out);
        },
        .binary => |b| {
            try collectRecursiveCalls(arena, b.lhs, name, out);
            try collectRecursiveCalls(arena, b.rhs, name, out);
        },
        .not => |n| try collectRecursiveCalls(arena, n.operand, name, out),
        .quant => |q| try collectRecursiveCalls(arena, q.body, name, out),
        .lambda => |l| try collectRecursiveCalls(arena, l.body, name, out),
        .name => {},
    }
}

/// Does `e` mention the bare name `nm` anywhere? Reads a definition clause's GUARD to find
/// which parameters it constrains — the slots the author declares as controlling the recursion.
fn mentionsName(e: *const ast.Expr, nm: InternPool.StrId) bool {
    return switch (e.*) {
        .name => |n| n.name == nm,
        .call => |c| {
            if (c.callee.name == nm) return true;
            for (c.args) |a| if (mentionsName(a, nm)) return true;
            return false;
        },
        .binary => |b| mentionsName(b.lhs, nm) or mentionsName(b.rhs, nm),
        .not => |n| mentionsName(n.operand, nm),
        .quant => |q| mentionsName(q.body, nm),
        .lambda => |l| mentionsName(l.body, nm),
    };
}

/// Is the DISJUNCTION of all arm conditions a propositional tautology — i.e. do the arms
/// provably cover the domain, by propositional logic alone?
///
/// This is the autodetection route for `totality:`. Decided by truth-table over the distinct
/// ATOMS of the conditions, treating every non-propositional subformula as opaque — the same
/// reading `tautology` uses. So it recognizes, with no theorem required:
///
///   - two-way complementarity: `n = ZERO` against `n != ZERO`     (56 of 62 `std` blocks)
///   - a PREDICATE split:       `p(x)` against `not p(x)`
///   - `swap`'s three-way:      `x = u`, `x = v`, `x != u and x != v`
///
/// and refuses `n = ZERO` against `less_than(ONE, n)`, which leaves a real gap at `ONE`. That
/// refusal is the point: an author must then name a theorem, which is exactly where to look.
/// `monus`'s missing floor clause hid here for sessions — its arms never overlapped, so
/// `consistency:` was satisfied while `i < j` matched neither arm.
///
/// SYNTACTIC AND CONSERVATIVE. Atoms are compared as written (`exprsEqual`), never reasoned
/// about: a detector that decides `n = ZERO or ONE < n` by arithmetic is a prover, and a prover
/// here can be wrong. An equation and its negation are linked by construction (the atom is the
/// same, the polarity differs); nothing else is.
fn conditionsCoverPropositionally(arena: std.mem.Allocator, conds: []const *const ast.Expr) bool {
    if (conds.len == 0) return false;
    var atoms: std.ArrayList(*const ast.Expr) = .empty;
    for (conds) |c| collectAtoms(arena, c, &atoms) catch return false;
    if (atoms.items.len == 0 or atoms.items.len > 16) return false; // same cap `tautology` uses
    // every assignment must satisfy at least one condition
    const n = atoms.items.len;
    var assign: u32 = 0;
    const limit = @as(u32, 1) << @intCast(n);
    while (assign < limit) : (assign += 1) {
        var any = false;
        for (conds) |c| if (evalUnder(c, atoms.items, assign)) {
            any = true;
            break;
        };
        if (!any) return false; // a gap: this assignment satisfies no arm
    }
    return true;
}

/// Can two arm conditions hold AT ONCE, by propositional logic alone? The dual of
/// `conditionsCoverPropositionally`, by the same truth table over the same opaque atoms: `n = ZERO`
/// against `n != ZERO` are disjoint, `n = ZERO` against `exists k; n = succ(k)` are not (that
/// disjointness is arithmetic, which is what `consistency:` is for). Conservative in the same way:
/// past the atom cap it answers "may overlap".
fn conditionsMayOverlap(arena: std.mem.Allocator, a: *const ast.Expr, b: *const ast.Expr) bool {
    var atoms: std.ArrayList(*const ast.Expr) = .empty;
    collectAtoms(arena, a, &atoms) catch return true;
    collectAtoms(arena, b, &atoms) catch return true;
    if (atoms.items.len > 16) return true;
    const limit = @as(u32, 1) << @intCast(atoms.items.len);
    var assign: u32 = 0;
    while (assign < limit) : (assign += 1) {
        if (evalUnder(a, atoms.items, assign) and evalUnder(b, atoms.items, assign)) return true;
    }
    return false;
}

/// Every maximal non-propositional subformula of `e`, deduplicated.
///
/// A DISEQUATION IS THE NEGATION OF ITS EQUATION, not a separate atom — `n != ZERO` registers
/// the atom `n = ZERO` and is read with inverted polarity. Without that, `n = ZERO` and
/// `n != ZERO` would be independent atoms, the truth table would admit "both false", and the
/// commonest covering shape in the corpus would go undetected.
fn collectAtoms(arena: std.mem.Allocator, e: *const ast.Expr, out: *std.ArrayList(*const ast.Expr)) std.mem.Allocator.Error!void {
    switch (e.*) {
        .not => |n| return collectAtoms(arena, n.operand, out),
        .binary => |b| switch (b.op) {
            .and_op, .or_op, .implies, .iff => {
                try collectAtoms(arena, b.lhs, out);
                try collectAtoms(arena, b.rhs, out);
                return;
            },
            // `x != t` contributes the atom `x = t`; polarity is `evalUnder`'s business.
            .not_equal => {
                const positive = try ast.createExpr(arena, .parser);
                positive.* = .{ .binary = .{ .op = .equal, .tok = b.tok, .lhs = b.lhs, .rhs = b.rhs } };
                for (out.items) |have| if (exprsEqual(have, positive)) return;
                try out.append(arena, positive);
                return;
            },
            else => {},
        },
        else => {},
    }
    for (out.items) |have| if (exprsEqual(have, e)) return;
    try out.append(arena, e);
}

/// Truth of `e` under the bit-assignment `assign` over `atoms`.
fn evalUnder(e: *const ast.Expr, atoms: []const *const ast.Expr, assign: u32) bool {
    switch (e.*) {
        .not => |n| return !evalUnder(n.operand, atoms, assign),
        .binary => |b| switch (b.op) {
            // the mirror of `collectAtoms`: look up `x = t` and invert.
            .not_equal => {
                for (atoms, 0..) |a, i| {
                    if (a.* != .binary or a.binary.op != .equal) continue;
                    if (!exprsEqual(a.binary.lhs, b.lhs) or !exprsEqual(a.binary.rhs, b.rhs)) continue;
                    return (assign >> @intCast(i)) & 1 == 0;
                }
                return false;
            },
            .and_op => return evalUnder(b.lhs, atoms, assign) and evalUnder(b.rhs, atoms, assign),
            .or_op => return evalUnder(b.lhs, atoms, assign) or evalUnder(b.rhs, atoms, assign),
            .implies => return !evalUnder(b.lhs, atoms, assign) or evalUnder(b.rhs, atoms, assign),
            .iff => return evalUnder(b.lhs, atoms, assign) == evalUnder(b.rhs, atoms, assign),
            else => {},
        },
        else => {},
    }
    for (atoms, 0..) |a, i| if (exprsEqual(a, e)) return (assign >> @intCast(i)) & 1 == 1;
    return false;
}

/// Structural equality of two clause expressions, by the names the parser can see. The
/// question a complementarity test asks is "the same term as written", not "provably equal",
/// so syntactic comparison is the right instrument and keeps the check deterministic from
/// source text.
fn exprsEqual(a: *const ast.Expr, b: *const ast.Expr) bool {
    return switch (a.*) {
        .name => |x| switch (b.*) {
            .name => |y| x.name == y.name and x.qualifier == y.qualifier,
            else => false,
        },
        .call => |x| switch (b.*) {
            .call => |y| {
                if (x.callee.name != y.callee.name) return false;
                if (x.args.len != y.args.len) return false;
                for (x.args, y.args) |xa, ya| if (!exprsEqual(xa, ya)) return false;
                return true;
            },
            else => false,
        },
        .binary => |x| switch (b.*) {
            .binary => |y| x.op == y.op and exprsEqual(x.lhs, y.lhs) and exprsEqual(x.rhs, y.rhs),
            else => false,
        },
        .not => |x| switch (b.*) {
            .not => |y| exprsEqual(x.operand, y.operand),
            else => false,
        },
        else => false,
    };
}

/// Does this arm's argument NARROW its slot? A pattern narrows — whether it is an application
/// (`succ(ZERO)`) or a bare CONSTANT (`ZERO`). A bare VARIABLE does not: that slot is
/// unconstrained, so there is nothing to negate.
///
/// The two bare-name cases are told apart by the declared parameter: a name matching it is the
/// parameter itself, anything else is a global the arm matches on. That is the same
/// convention `collectClauseVars` reads — lower-case single tokens are variables, and a
/// declaration's own parameter list says which. It does mean an arm that RENAMES the parameter
/// (`convolution(a, b, j, ZERO)` where the declaration says `p, q, j, m`) reads as narrowing
/// slot 0 and generates a spurious `p != a` antecedent; no such clause exists in the corpus,
/// and the narrower reading would need the elaborator's variable-vs-global verdict, which the
/// parser does not have.
///
/// Compares SYNTACTICALLY, which is all the parser can do and all that is wanted: the
/// obligation must be deterministic from source text.
fn narrowsSlot(arm: *const ast.Expr, param: ast.Binder) bool {
    return switch (arm.*) {
        .name => |n| n.name != param.name.name,
        else => true,
    };
}

/// The RHS of a clause, after any `when`/implication guard has been split off. Null when the
/// clause has no top-level equation or biconditional.
/// `e` with every leading implication guard peeled off.
fn stripGuards(e: *const ast.Expr) *const ast.Expr {
    var body = e;
    while (body.* == .binary and body.binary.op == .implies) body = body.binary.rhs;
    return body;
}

/// Does an EXPLICIT clause name `symbol` in a guard, its `when` condition or its right side?
fn mentionsBeyondHead(clause: Parser.Clause, symbol: InternPool.StrId) bool {
    if (clause.guard) |g| if (mentionsName(g, symbol)) return true;
    var body = clause.body;
    while (body.* == .binary and body.binary.op == .implies) : (body = body.binary.rhs) {
        if (mentionsName(body.binary.lhs, symbol)) return true;
    }
    return body.* == .binary and mentionsName(body.binary.rhs, symbol);
}

/// Is this arm of a predicate's block `symbol(…) iff …`, under any implication guards?
fn statesPred(clause: *const ast.Expr, symbol: InternPool.StrId) bool {
    const body = stripGuards(clause);
    if (body.* != .binary or body.binary.op != .iff) return false;
    const head = body.binary.lhs;
    return head.* == .call and head.call.callee.name == symbol;
}

fn clauseRhs(e: *const ast.Expr) ?*const ast.Expr {
    return switch (stripGuards(e).*) {
        .binary => |b| switch (b.op) {
            .equal, .iff => b.rhs,
            else => null,
        },
        else => null,
    };
}

fn findApplication(e: *const ast.Expr, name: lexer.Token) ?ast.Expr.Call {
    switch (e.*) {
        .call => |c| {
            if (c.callee.name == name.name and c.callee.qualifier == InternPool.StrId.none) return c;
            for (c.args) |a| if (findApplication(a, name)) |f| return f;
            return null;
        },
        .binary => |b| return findApplication(b.lhs, name) orelse findApplication(b.rhs, name),
        .not => |n| return findApplication(n.operand, name),
        .quant => |q| return findApplication(q.body, name),
        .lambda => |l| return findApplication(l.body, name),
        .name => return null,
    }
}

/// Append `b` unless a binder of that name is already present — first-appearance order, so
/// the binder list is a function of the text.
fn addBinder(arena: std.mem.Allocator, list: *std.ArrayList(ast.Binder), b: ast.Binder) std.mem.Allocator.Error!void {
    for (list.items) |have| if (have.name.name == b.name.name) return;
    try list.append(arena, b);
}

fn isTheoryRule(name: []const u8) bool {
    return std.mem.eql(u8, name, "arithmetic") or
        std.mem.eql(u8, name, "polynomial") or
        std.mem.eql(u8, name, "polynomial_quantified") or
        std.mem.eql(u8, name, "linear_combination") or
        std.mem.eql(u8, name, "extensionality") or
        std.mem.eql(u8, name, "extensionality_quantified") or
        std.mem.eql(u8, name, "definition_consistency") or
        std.mem.eql(u8, name, "model") or
        std.mem.eql(u8, name, "theory");
}

pub const Parser = struct {
    arena: Allocator,
    source: []const u8,
    lex: lexer.Lexer,
    tok: Token,
    sink: *Diagnostics.Sink,
    /// The file every diagnostic this parser records belongs to — its offsets index
    /// `source`. Set at `init`; see diagnostics.zig on why the file is never ambient.
    file: u32 = 0,
    /// When set, every non-reserved token the parser consumes is interned and
    /// carries its `StrId` (`Token.name`/`.qualifier`) — see `initInterning`.
    interner: ?*InternPool = null,
    /// Interning failure is remembered here (stamping happens inside the
    /// infallible `advance`) and surfaced as OutOfMemory when `parseFile` returns.
    intern_oom: bool = false,
    /// DESUGARED declarations a `parseDecl` produced BESIDES its return value, drained by
    /// `parseFile` right after it. A DEFINITION BLOCK (`pred p(x: T): <clauses>`) is one
    /// source declaration that becomes several AST ones — the `pred`/`oper` itself, returned
    /// normally, plus one `axiom` per clause staged here. Nothing downstream learns that
    /// definitions exist: they are axioms by the time anyone looks.
    pending: std.ArrayList(ast.Decl) = .empty,
    /// The name of the proof-carrying declaration being parsed, once read; recorded in
    /// `abandoned` if a parse error abandons it.
    parsing_name: ?Token = null,
    abandoned: std.ArrayList(Token) = .empty,
    /// Namespaces declared by `import` that no qualifier has mentioned yet, each with the
    /// offset of its declaration. An import is USED iff some token in the file carries its
    /// name as a `ns.` qualifier — a purely SYNTACTIC fact, which is why this lives in the
    /// parser rather than in the six-odd engine sites that resolve a qualifier to a target.
    /// Those sites are reached on DEMAND, so an import nothing happens to cite is never
    /// resolved and a dangling one passes `check` (see `uncited-fact-alias-proves-nothing`).
    /// `stamp` removes a name the moment it appears as a qualifier; whatever remains at
    /// `parseFile`'s end is dead. Keyed by `StrId`, so this only arms under `initInterning`
    /// — parse-only tools (fmt/query) leave ids `.none` and skip the check.
    unused_imports: std.AutoArrayHashMapUnmanaged(InternPool.StrId, PendingImport) = .empty,

    /// Non-`fact` ALIASES (`sort A = ns.B`, and the same for const/oper/pred) that no bare
    /// name has mentioned yet. Same shape as `unused_imports` and deliberately NOT shared
    /// code with it: the two answer different questions over different token kinds (an
    /// import is used by a QUALIFIER, an alias by a BARE name), so a common mechanism would
    /// need a mode flag to tell them apart and earn nothing.
    ///
    /// SORT ALIASES ONLY: a `fact` alias is a genuine re-export — a theory's takeaway result,
    /// meant to be cited from outside, so "unused here" is normal. A `const`/`oper`/`pred`
    /// alias is a re-export the same way: it carries its origin's definition under this
    /// file's spelling, so a root forwards a sub-theory's definition by aliasing its symbol
    /// (`[using theory(real) definition convergesTo]` reaches it). A sort alias carries
    /// nothing to forward, so it is local vocabulary; a consumer should import the theory that
    /// OWNS a sort rather than borrow an intermediate file's nickname for it.
    ///
    /// ONE DRAIN SITE SUFFICES: `stamp` runs from the single `advance`, so every token in
    /// the file passes through it. A bare local name is used in ~10 syntactic positions
    /// (expressions, callees, binder sorts and guards, a guarded sort's parent, a model
    /// block's targets/dischargers/closure facts, oper params and results); enumerating
    /// them would be complete only until someone adds the eleventh.
    unused_aliases: std.AutoArrayHashMapUnmanaged(InternPool.StrId, PendingAlias) = .empty,
    settings: Settings = .{},
    /// kept comments and prose, when `settings.trivia`
    trivia: std.ArrayList(ast.Trivia) = .empty,
    /// where the last kept comment ended, to see whether the next one continues its block
    comment_end: u32 = 0,
    /// `--library` on a `.b4m` file: enforce the HEADER STRUCTURE rule below. Off for a
    /// working-directory check and for every literate `.md` (a document's prose drives its
    /// order), so the parser is unchanged outside a published-library check.
    library_structure: bool = false,
    /// set by `checkHeaderStructure` at the first `theorem`/`lemma`/`model`
    past_header: bool = false,

    /// Namespaces this file re-exports at least one `fact` from. Applied to
    /// `unused_aliases` ONCE at `parseFile`'s end, not eagerly at each `fact`, so the
    /// exemption does not depend on whether the `fact` is written above or below the alias
    /// — declaration order carries no meaning here.
    fact_namespaces: std.AutoArrayHashMapUnmanaged(InternPool.StrId, void) = .empty,

    /// EVERY NAME THIS FILE HAS DECLARED SO FAR — sorts, consts, opers, preds, macros,
    /// facts, theorems. Populated from each `parseDecl` result as the single pass proceeds.
    ///
    /// WHY: `collectClauseVars` has to answer "is this name a free variable of the clause, or
    /// a symbol?", and casing is 100% A CONVENTION — nothing enforces it, and the style guide
    /// PRESCRIBES lower-case for `pi`/`e`/`i`. Guessing from the first character therefore
    /// read a declared constant as a variable: `const zeroF = field.ZERO` made `monomial`'s
    /// synthesized obligation quantify over `zeroF`, and `const intZero` in `aata` is why the
    /// l-value rule was staged off entirely. Two earlier proxies misfired the same way
    /// (spelling flags `intZero`; "appears on the RHS" flags `NAT_ZERO`), so this asks the
    /// file instead of guessing.
    ///
    /// SINGLE-PASS IS NOT A PROBLEM HERE: a clause's names are declared ABOVE it — swept
    /// across the corpus, no clause references a later declaration — so by the time a
    /// definition block is parsed, everything it mentions is already in this set.
    declared_names: std.AutoArrayHashMapUnmanaged(InternPool.StrId, void) = .empty,

    /// The `pred`, `oper` and `const` symbols this file declares itself (not aliases), so far:
    /// what a `definition f(…): …` may define. `defined` is set once a definition block or a
    /// `definition` has defined the symbol.
    definable: std.AutoArrayHashMapUnmanaged(InternPool.StrId, Definable) = .empty,

    const Definable = struct { params: []const ast.Binder, defined: bool, requires: ?*const ast.Expr = null, is_pred: bool = false, result: ?Token = null };

    /// An `import` awaiting its first qualifier: where it was declared, and the path it
    /// names. The PATH is in the message because the most costly version of this bug is a
    /// MISSPELLED path — "import 'group_lagrange' is never used" sends the author looking
    /// for a dead import when the real fault was a typo two directories deep.
    const PendingImport = struct { at: u32, path: InternPool.StrId };

    /// An alias awaiting its first bare mention: where it was declared, its keyword (for the
    /// message — "sort"/"const"/"oper"/"pred"), and the NAMESPACE it was aliased from.
    ///
    /// The namespace is what implements the AGGREGATOR EXEMPTION. A `fact` re-exported from
    /// namespace N is a statement written in N's vocabulary, and a consumer citing it needs
    /// that vocabulary under THIS file's names to say anything about the result. So
    /// `std/peano.b4m` must keep `pred less_than = order.less_than` even though it never
    /// says `less_than` itself: its 16 neighbouring `fact`s (`trichotomy`,
    /// `lessThanTransitive`, …) are phrased in it, and citing `peano.trichotomy` yields
    /// `… less_than(a, b) or a = b or less_than(b, a)`.
    ///
    /// Found the hard way: deleting it left `peano.b4m` passing ALONE (93 decls, 17
    /// theorems) and failing the library sweep with `reference not found: 'less_than'` —
    /// an undemanded `fact` is never resolved, so only a whole-library strict run sees it.
    const PendingAlias = struct { at: u32, kind: []const u8, from: InternPool.StrId };

    /// What a parse keeps and skips. The default is the checker's.
    pub const Settings = struct {
        /// keep comments (and a literate document's prose) as `ast.File.trivia`
        trivia: bool = false,
        /// `source` is a raw Markdown document: code is the contents of its ```2b4m fences, and
        /// the rest is prose
        literate: bool = false,
        /// read definition blocks as written and stop there: stage no clause axioms, synthesize
        /// no obligations, enforce no well-formedness
        surface_only: bool = false,
        /// author-hygiene rules on definition shapes: the checker's own parse of a file, without
        /// `--draft`
        strict_forms: bool = false,
    };

    /// A SURFACE parse, for a tool that reprints source: comments and prose are kept, and only
    /// syntax is checked.
    pub fn initSurface(arena: Allocator, source: []const u8, sink: *Diagnostics.Sink, literate: bool) Allocator.Error!Parser {
        var lex: lexer.Lexer = .init(source);
        lex.keep_comments = true;
        lex.literate = literate;
        var p: Parser = .{
            .arena = arena,
            .source = source,
            .lex = lex,
            .tok = undefined,
            .sink = sink,
            .settings = .{ .trivia = true, .literate = literate, .surface_only = true },
        };
        p.tok = p.nextToken();
        if (p.intern_oom) return error.OutOfMemory;
        return p;
    }

    /// The next CODE token, filing any comment or prose before it under `trivia`.
    fn nextToken(self: *Parser) Token {
        while (true) {
            const t = self.lex.next();
            if (t.tag != .comment and t.tag != .prose) return t;
            if (self.settings.trivia) self.keepTrivia(t) catch {
                self.intern_oom = true;
            };
        }
    }

    fn keepTrivia(self: *Parser, t: Token) Allocator.Error!void {
        if (t.tag == .prose) return self.trivia.append(self.arena, .{ .at = t.start, .kind = .{ .prose = t } });
        const text_of = ast.Trivia.commentText(self.source[t.start..t.end]);
        defer self.comment_end = t.end;
        const line_start = if (std.mem.lastIndexOfScalar(u8, self.source[0..t.start], '\n')) |i| i + 1 else 0;
        if (std.mem.trim(u8, self.source[line_start..t.start], " \t\r").len != 0)
            return self.trivia.append(self.arena, .{ .at = t.start, .kind = .{ .trailing = text_of } });
        // the next line of the block above it, when nothing but one line break lies between
        if (self.trivia.items.len != 0) {
            const last = &self.trivia.items[self.trivia.items.len - 1];
            const gap = self.source[self.comment_end..t.start];
            if (last.kind == .block and std.mem.trim(u8, gap, " \t\r\n").len == 0 and std.mem.count(u8, gap, "\n") == 1) {
                last.kind.block = try std.mem.concat(self.arena, u8, &.{ last.kind.block, "\n", text_of });
                return;
            }
        }
        try self.trivia.append(self.arena, .{ .at = t.start, .kind = .{ .block = text_of } });
    }

    pub fn init(arena: Allocator, source: []const u8, sink: *Diagnostics.Sink) Parser {
        return initInFile(arena, source, sink, 0);
    }

    /// `init` for a driver that knows which file it is parsing (the demand engine); the
    /// bare `init` is for single-file callers (query) whose file index is 0.
    pub fn initInFile(arena: Allocator, source: []const u8, sink: *Diagnostics.Sink, file: u32) Parser {
        var lex: lexer.Lexer = .init(source);
        const first = lex.next();
        return .{ .arena = arena, .source = source, .lex = lex, .tok = first, .sink = sink, .file = file };
    }

    /// Like `init`, but every non-reserved token is interned into `interner` as
    /// it is consumed, so the AST's tokens carry their `StrId`s. This is the
    /// ENGINE's parse entry: past parsing, names are integers — engine code
    /// never re-derives (or compares) name text from source. Parse-only tools
    /// (query/fmt) keep plain `init`; their tokens' ids stay `.none`.
    pub fn initInterning(arena: Allocator, source: []const u8, sink: *Diagnostics.Sink, interner: *InternPool) Parser {
        return initInterningInFile(arena, source, sink, interner, 0);
    }

    /// `initInterning` for a driver that knows its file index (the demand engine).
    pub fn initInterningInFile(arena: Allocator, source: []const u8, sink: *Diagnostics.Sink, interner: *InternPool, file: u32) Parser {
        var p = initInFile(arena, source, sink, file);
        p.interner = interner;
        p.tok = p.stamp(p.tok);
        return p;
    }

    fn advance(self: *Parser) Token {
        const t = self.tok;
        self.tok = self.stamp(self.nextToken());
        return t;
    }

    /// Stamp `Token.name`/`.qualifier` for the stringy tags (no-op without an
    /// interner): identifier/kebab — the name, split at a `.` into
    /// qualifier+name; at_label — the label sans the `@` sigil (a label has no
    /// `.`, so it never splits); string — the
    /// contents sans quotes (never split: paths contain dots). Reserved tokens
    /// pass through untouched. A multi-dot name (`a.b.c`) stamps qualifier=`a`,
    /// name=`b.c` verbatim — resolution diagnoses it downstream.
    fn stamp(self: *Parser, t: Token) Token {
        const ip = self.interner orelse return t;
        var tok = t;
        switch (t.tag) {
            .identifier, .kebab_identifier, .at_label, .at_path => {
                const chars = self.source[t.start + @intFromBool(t.tag == .at_label or t.tag == .at_path) .. t.end];
                if (std.mem.indexOfScalar(u8, chars, '.')) |i| {
                    if (std.mem.indexOfScalar(u8, chars[i + 1 ..], '.') != null) {
                        // diagnosed here (parse time) so resolution never has to re-inspect
                        // name text; the token still stamps (qualifier + dotted remainder).
                        self.sink.add(self.file, t.start, "only one level of namespace qualification is allowed", .{}) catch {
                            self.intern_oom = true;
                            return tok;
                        };
                    }
                    tok.qualifier = ip.internString(chars[0..i]) catch {
                        self.intern_oom = true;
                        return tok;
                    };
                    // this token USES that namespace — whatever it resolves to downstream.
                    // (An `@ns.name` is spelled in the MODEL's file, so it uses no import here.)
                    if (t.tag != .at_path) _ = self.unused_imports.swapRemove(tok.qualifier);
                    tok.name = ip.internString(chars[i + 1 ..]) catch {
                        self.intern_oom = true;
                        return tok;
                    };
                } else {
                    tok.name = ip.internString(chars) catch {
                        self.intern_oom = true;
                        return tok;
                    };
                    // a BARE name USES any local alias of that name. An alias's own name
                    // token also lands here, but harmlessly: each arm records itself AFTER
                    // consuming it, so there is nothing yet to remove (same ordering the
                    // import arm relies on).
                    _ = self.unused_aliases.swapRemove(tok.name);
                }
            },
            .string => tok.name = ip.internString(self.source[t.start + 1 .. t.end - 1]) catch {
                self.intern_oom = true;
                return tok;
            },
            // `model` doubles as a RULE word (`using model(M) …`) — its StrId is reserved,
            // so stamping is a constant, no interning. (`axiom`/`theorem` are NO LONGER rule
            // words — fact citation is `cite` — so their keyword tokens aren't stamped.)
            .keyword_model => tok.name = InternPool.RuleStr.model.id(),
            .keyword_theory => tok.name = InternPool.RuleStr.theory.id(),
            else => {},
        }
        return tok;
    }

    /// Record an alias as presumed-dead until some bare name mentions it. Called at the END
    /// of each non-`fact` alias arm, so the alias's own name token has already passed through
    /// `stamp` with nothing to drain. A re-declaration keeps the FIRST offset.
    fn presumeAliasDead(self: *Parser, name: Token, kind: []const u8, target: Token) ParseError!void {
        if (self.interner == null) return;
        const gop = try self.unused_aliases.getOrPut(self.arena, name.name);
        if (!gop.found_existing) gop.value_ptr.* = .{ .at = name.start, .kind = kind, .from = target.qualifier };
    }

    /// An alias whose UNQUALIFIED target leads back to the alias itself (`sort Nat = Nat`, or
    /// `sort A = B` beside `sort B = A`) can never resolve: its fetch waits on itself, and every
    /// proof that reaches it stalls with no message naming the alias. A qualified target names
    /// another file, and imports are acyclic, so only the same-file edges can close a cycle.
    /// Each alias on a cycle is reported at its own name.
    fn rejectAliasCycles(self: *Parser, decls: []const ast.Decl) Allocator.Error!void {
        const ip = self.interner orelse return;
        var edges: std.AutoArrayHashMapUnmanaged(InternPool.StrId, InternPool.StrId) = .empty;
        for (decls) |*decl| {
            const a = ast.aliasOf(decl) orelse continue;
            if (a.target.qualifier != InternPool.StrId.none) continue;
            try edges.put(self.arena, a.name.name, a.target.name);
        }
        for (decls) |*decl| {
            const a = ast.aliasOf(decl) orelse continue;
            if (a.target.qualifier != InternPool.StrId.none) continue;
            const start = a.name.name;
            var cur = a.target.name;
            var steps: usize = 0;
            while (cur != start and steps < edges.count()) : (steps += 1) {
                cur = edges.get(cur) orelse break;
            }
            if (cur != start) continue;
            const target = ip.stringBytes(a.target.name);
            if (a.target.name == start) {
                self.sink.add(self.file, a.name.start, "alias '{s}' names itself, so it can never resolve — qualify its target with the theory that owns it (`= <namespace>.{s}`)", .{ target, target }) catch return error.OutOfMemory;
            } else {
                self.sink.add(self.file, a.name.start, "alias '{s}' resolves back to itself through '{s}', so it can never resolve — qualify a target in the cycle with the theory that owns it", .{ ip.stringBytes(start), target }) catch return error.OutOfMemory;
            }
        }
    }

    /// Record every name a declaration introduces, so `collectClauseVars` can ask whether a
    /// name is a symbol rather than inferring it from case. Called from `parseFile` on each
    /// `parseDecl` result, so a new declaration kind is covered by adding its arm HERE rather
    /// than by remembering to call something at the end of its parse.
    fn registerDeclaredName(self: *Parser, decl: ast.Decl) std.mem.Allocator.Error!void {
        if (self.interner == null) return;
        const name: ?Token = switch (decl) {
            .sort => |x| switch (x) {
                .local => |t| t,
                .alias => |a| a.name,
                .guarded => |g| g.name,
            },
            .constant => |c| switch (c) {
                .local => |l| l.name,
                .alias => |a| a.name,
            },
            .oper => |f| switch (f) {
                .local => |l| l.name,
                .alias => |a| a.name,
            },
            .pred => |pr| switch (pr) {
                .local => |l| l.name,
                .alias => |a| a.name,
            },
            .macro => |d| d.name,
            .fact => |a| a.name,
            .axiom => |a| switch (a) {
                .local => |l| l.name,
                .alias => |al| al.name,
            },
            .hole => |h| switch (h) {
                .local => |l| l.name,
                .alias => |al| al.name,
            },
            // a theorem/lemma's name is a FACT name, not a term-level symbol, but a clause
            // cannot mention one either way — registering it is harmless and keeps the arm
            // list exhaustive rather than selective.
            .theorem => |t| switch (t) {
                .local => |l| l.fact.name,
                .alias => |a| a.name,
            },
            // an import binds a NAMESPACE, not a bare name; a `forward` names a theorem
            // declared later, and registering it would claim the name early.
            .import, .forward => null,
            else => null,
        };
        if (name) |n| try self.declared_names.put(self.arena, n.name, {});
        const definable: ?struct { name: Token, d: Definable } = switch (decl) {
            .constant => |c| if (c == .local) .{ .name = c.local.name, .d = .{ .params = &.{}, .defined = c.local.definition != null, .result = c.local.sort } } else null,
            .oper => |f| if (f == .local) .{ .name = f.local.name, .d = .{ .params = f.local.params, .defined = f.local.definition != null, .requires = f.local.requires, .result = f.local.result } } else null,
            .pred => |p| if (p == .local) .{ .name = p.local.name, .d = .{ .params = p.local.params, .defined = p.local.definition != null, .is_pred = true } } else null,
            else => null,
        };
        if (definable) |x| try self.definable.put(self.arena, x.name.name, x.d);
    }

    /// Note that this file re-exports a `fact` from `ns`. Every alias drawn from `ns` is then
    /// exempt (applied at `parseFile`'s end): the fact's statement is written in that
    /// namespace's vocabulary, so this file's aliases of it are part of what the re-export
    /// publishes, not dead weight. See `PendingAlias.from`.
    fn noteFactNamespace(self: *Parser, ns: InternPool.StrId) ParseError!void {
        if (self.interner == null or ns == InternPool.StrId.none) return;
        try self.fact_namespaces.put(self.arena, ns, {});
    }

    fn text(self: *const Parser, t: Token) []const u8 {
        return self.source[t.start..t.end];
    }

    /// Report an error at the current token and begin recovery.
    /// Stage the theorem a `_` entry stands for: `definition-<symbol>-{i,j}`, stating that
    /// pair's synthesized obligation, proved by one `definition_consistency` step.
    ///
    /// The name is the user's mangle (`InternPool.consistencyPairName`) — unreachable from
    /// source two ways over (`{` is not an identifier character, and the kebab
    /// `definition-<symbol>` half is rejected in a declaration-name position), and derived
    /// from the symbol and pair indices rather than a counter, so it is stable across runs.
    ///
    /// The step's theory SELECTOR is read off the clause patterns: a constructor written
    /// `peano.succ(n)` carries its namespace as a token QUALIFIER, which is exactly the
    /// theory whose vacuity schema the tactic needs — and reading it is syntactic, so the
    /// parser needs no sorts. With no qualified pattern (a file that owns its own
    /// constructors, or the complementary route, which needs no schema at all) the step goes
    /// bare and the names resolve locally.
    /// Stage the theorem that CHECKS a determinacy obligation: its statement is the
    /// SYNTHESIZED obligation, and its one step cites the fact the author named. So the
    /// author's fact is checked two ways at once, which is exactly what the form promised and
    /// never delivered:
    ///
    ///   - CORRECT SHAPE — the citation only discharges a statement that matches, so a fact
    ///     stating something else fails with both formulas printed;
    ///   - TRUE — the cited fact must itself be proved or disclosed, so naming an `axiom`
    ///     keeps it visible to `--axioms` instead of hiding behind a `— DEFINITION` line.
    ///
    /// Without this a block could name anything: `existence: trivial` against
    /// `theorem trivial: ZERO = ZERO` was accepted, and a clause characterizing a value that
    /// cannot exist then derived `ZERO = ONE` under strict check with zero holes.
    fn stageObligationCitation(
        self: *Parser,
        name: Token,
        which: []const u8,
        obligation: *const ast.Expr,
        named: Token,
    ) ParseError!void {
        const ip = self.interner orelse return; // fmt/query parse without interning
        var mangled = name;
        mangled.name = ip.definitionObligationName(self.arena, self.text(name), which) catch {
            self.intern_oom = true;
            return;
        };
        try self.stageCitation(mangled, obligation, named);
    }

    /// Stage the theorem `mangled: obligation` proved by `[by cite named]` — or, when `named` is
    /// a qualified `ns.thm`, by `[using theory(ns) thm]`: a fact from another file crosses through
    /// `import`, never a qualified `cite`. Shared by every named definition section, and by a
    /// named `consistency:` entry under its pair's mangle.
    fn stageCitation(self: *Parser, mangled: Token, obligation: *const ast.Expr, named: Token) ParseError!void {
        const ip = self.interner orelse return;
        const cross_file = named.qualifier != InternPool.Index.none;
        const rule = ip.internString(if (cross_file) "theory" else "cite") catch {
            self.intern_oom = true;
            return;
        };
        var rule_tok = named; // located at the entry the author wrote, so a mismatch points there
        rule_tok.qualifier = .none;
        rule_tok.name = rule;
        const label = ip.internString("conclusion") catch {
            self.intern_oom = true;
            return;
        };
        var label_tok = named;
        label_tok.qualifier = .none;
        label_tok.name = label;
        const refs = try self.arena.alloc(Token, 1);
        refs[0] = named;
        // cross-file: split `ns.thm` into the selector `ns` and the bare ref `thm`, both ZERO-WIDTH
        // at the entry (a renderer reads their names, not a span spelling `ns.thm`).
        var selector: ?Token = null;
        if (cross_file) {
            var s = named;
            s.name = named.qualifier;
            s.qualifier = .none;
            s.end = s.start;
            selector = s;
            refs[0].qualifier = .none;
            refs[0].end = refs[0].start;
        }
        const steps = try self.arena.alloc(ast.Step, 1);
        steps[0] = .{ .label = label_tok, .body = .{ .claim = .{
            .formula = obligation,
            .kind = if (cross_file) .using else .by,
            .rule = rule_tok,
            .schema = selector,
            .args = &.{},
            .refs = refs,
        } } };
        try self.pending.append(self.arena, .{
            .theorem = .{
                .local = .{
                    // EXPORTED for the same reason a consistency obligation is: the
                    // uncited-lemma check would reject it (discharging it IS its purpose) and
                    // the name is unwritable from source, so exporting reaches nobody.
                    .fact = .{ .name = mangled, .formula = obligation },
                    .steps = steps,
                },
            },
        });
    }

    fn stageConsistencyTheorem(self: *Parser, name: Token, obligation: *const ast.Expr, p: usize, arms: usize, selector: ?Token) ParseError!void {
        const ip = self.interner orelse return; // fmt/query parse without interning
        const cons: ast.Consistency = .{ .arms = arms, .entries = &.{} };
        const pair = cons.pairAt(p);
        var mangled = name;
        mangled.name = ip.consistencyPairName(self.arena, self.text(name), pair.i, pair.j) catch {
            self.intern_oom = true;
            return;
        };
        const rule = ip.internString("definition_consistency") catch {
            self.intern_oom = true;
            return;
        };
        var rule_tok = name;
        rule_tok.name = rule;
        const label = ip.internString("conclusion") catch {
            self.intern_oom = true;
            return;
        };
        var label_tok = name;
        label_tok.name = label;
        const steps = try self.arena.alloc(ast.Step, 1);
        steps[0] = .{ .label = label_tok, .body = .{ .claim = .{
            .formula = obligation,
            .kind = .using,
            .rule = rule_tok,
            .schema = selector,
            .args = &.{},
            .refs = &.{},
        } } };
        try self.pending.append(self.arena, .{
            .theorem = .{
                .local = .{
                    // EXPORTED, not a lemma: the uncited-lemma check would reject it (nothing cites
                    // an obligation — discharging it IS its purpose), and the name is unwritable from
                    // source anyway, so exporting it reaches nobody.
                    .fact = .{ .name = mangled, .formula = obligation },
                    .steps = steps,
                },
            },
        });
    }

    /// Stage the GENERATED predicate a recursive definition's termination obligation is stated
    /// over: `<f>Grounded`, a pure TRANSCRIPTION of the recursive arm's call sites.
    ///
    /// The rule (design/definition-wellformedness.md): in the recursive arm, replace every `f(t…)`
    /// with `<f>Grounded(t…)` and DROP the surrounding non-recursive structure — `fib(k) =
    /// add(fib(sub(k,ONE)), fib(sub(k,TWO)))` transcribes to `fibGrounded(k) iff
    /// fibGrounded(sub(k,ONE)) and fibGrounded(sub(k,TWO))`. The arm's own arithmetic
    /// (`add`) is not termination's business; only WHERE it recurses is.
    ///
    /// The result is a DEFINITION BLOCK, not an axiom — eliminable, as the "no generated
    /// axioms" rule demands. A recursive PRED owes nothing itself: it constrains a truth
    /// assignment rather than constructing a value, and a POSITIVE one always has a solution.
    /// Positivity is structural here, since the substitution puts `<f>Grounded` exactly where
    /// `f` stood, which is never under a negation.
    ///
    /// The author NAMES this predicate in the `{theorem, predicate}` pair, so the declaration
    /// is reachable from source — unlike the mangled consistency theorems. Naming it after the
    /// symbol is required, not cosmetic: two recursive `oper`s in one file would collide on a
    /// fixed name.
    fn stageGroundedPredicate(
        self: *Parser,
        name: Token,
        params: []const ast.Binder,
        clauses: []const Clause,
        rec: usize,
        pred_name: Token,
    ) ParseError!void {
        const clause = clauses[rec];
        const rhs = clauseRhs(clause.body) orelse return;
        var calls: std.ArrayList(ast.Expr.Call) = .empty;
        try collectRecursiveCalls(self.arena, rhs, name, &calls);
        if (calls.items.len == 0) return;

        // the clause's LHS application supplies the HEAD's arguments — whatever patterns the
        // recursive arm matches on (`fib(k)` -> `fibGrounded(k)`).
        const head_app = findApplication(clause.body, name) orelse return;

        // ONLY THE CONTROLLING SLOTS (user, 2026-11-25). A slot is controlling when the
        // recursive arm's own GUARD mentions its parameter — `cappedRun(…) when n != ZERO`
        // declares `n` to be what controls the recursion, and `monus(…) when i != ZERO and
        // j != ZERO` declares both of its. Every other slot RIDES: it may change (an exponent
        // walking up or down beside the length) but termination does not depend on it.
        //
        // READING IT OFF THE GUARD, not off "the argument differs from the head's". That was
        // the first criterion and it is wrong: `segment`'s riding exponent is written
        // `succ(c)`, which differs from `c` while getting LARGER, so "differs" classifies a
        // riding slot as controlling. The guard is the author's own statement of what shrinks,
        // which is exactly the question.
        //
        // Why this matters rather than being tidiness. Transcribing a riding slot puts its
        // arithmetic into the predicate, and if that arithmetic is GUARDED the predicate
        // becomes uninstantiable where the guard fails — while the arm's guard only ever
        // covers the slots it controls. `segment` made
        //
        //     segmentGrounded(j, c, n) iff (segmentGrounded(prev(j), succ(c), prev(n)) or …)
        //
        // unusable at `j = ZERO`: writing `prev(ZERO)` owes `ZERO != ZERO`, which is FALSE, not
        // merely unproved. Measured both ways — the identical shape with total `monus(j, ONE)`
        // in place of `prev(j)` instantiates fine, isolating the cause to a guarded operation
        // on a slot the guard does not cover.
        //
        // Dropping riding slots makes the predicate MORE faithful to what it asserts: whether
        // a recursion reaches a base depends on what shrinks, never on what an exponent does
        // alongside it.
        const slots = try self.controllingSlots(clause, params, head_app.args.len);

        // the predicate's parameters are the oper's AT THOSE SLOTS. A pred has no result sort,
        // so nothing else carries over.
        var kept_params: std.ArrayList(ast.Binder) = .empty;
        for (slots) |pos| if (pos < params.len) try kept_params.append(self.arena, params[pos]);
        const pred_params = kept_params.items;

        const head = try self.groundedCall(pred_name, try self.pickSlots(head_app.args, slots));

        // The body: ONE CONJUNCT PER CALL SITE, each a DISJUNCTION of that call grounded with
        // its argument hitting one of the terminating arms' patterns. This is what supplies the
        // recursion's BASE (user, 2026-11-24): at `k = TWO`, `sub(k, TWO) = ZERO` fires its
        // disjunct's base branch with NO recursive premise, so the chain bottoms out. An
        // earlier form conjoined the bare grounded calls and had a step with no base, which
        // made the obligation unprovable — measured, see the plan.
        //
        // The base patterns come from the TERMINATING arms' l-value arguments at the position
        // the call descends in. They are closed terms by the l-value rule, so comparing a
        // descent against one is always well-formed.
        var body: ?*const ast.Expr = null;
        for (calls.items) |c| {
            var conjunct = try self.groundedCall(pred_name, try self.pickSlots(c.args, slots));
            for (c.args, 0..) |arg, pos| {
                // a base branch belongs only to a slot the predicate still mentions
                var kept = false;
                for (slots) |k| if (k == pos) {
                    kept = true;
                    break;
                };
                if (!kept) continue;
                for (clauses, 0..) |other, other_i| {
                    if (!other.explicit) continue;
                    // only a TERMINATING arm contributes a base branch. The recursive arm's own
                    // l-value is `f(<params>)`, so without this it donates `sub(k, ONE) = k` —
                    // a branch that is not a base and would let the predicate escape its
                    // recursion.
                    if (other_i == rec) continue;
                    const oapp = findApplication(other.body, name) orelse continue;
                    if (pos >= oapp.args.len) continue;
                    const base = oapp.args[pos];
                    // only a CLOSED base pattern is a value to compare against; a bare
                    // parameter in that slot narrows nothing and contributes no branch.
                    if (base.* == .name) {
                        var is_param = false;
                        for (params) |p| if (p.name.name == base.name.name) {
                            is_param = true;
                            break;
                        };
                        if (is_param) continue;
                    }
                    conjunct = try self.binary(.or_op, pred_name, conjunct, try self.binary(.equal, pred_name, arg, base));
                }
            }
            body = if (body) |b| try self.binary(.and_op, pred_name, b, conjunct) else conjunct;
        }

        const defining = try self.binary(.iff, pred_name, head, body.?);
        try self.pending.append(self.arena, .{
            .pred = .{
                .local = .{
                    .name = pred_name,
                    .params = pred_params,
                    // one clause, so no pairs: nothing to declare, exactly as a single-clause block.
                    .consistency = null,
                },
            },
        });
        try self.stageDefinitionAxiom(pred_name, pred_params, defining, 0, true);
    }

    /// The SHARED grounded predicate of a block with TWO OR MORE recursive arms. One predicate
    /// serves every arm, because a call from one recursive arm may land in another:
    /// `multiple(n) = neg(multiple(neg(n)))` for negative `n` recurses into the positive arm,
    /// and a per-arm predicate following only its own arm's calls is circular there
    /// (`g(-1)` needs `g(1)` needs `g(-1)`) although the recursion terminates.
    ///
    /// Each recursive arm contributes one conjunct, guarded by that arm's own condition:
    ///
    ///     G(x) iff (cond_1(x) -> <arm 1's calls grounded>) and (cond_2(x) -> <arm 2's …>)
    ///
    /// with every call site transcribed as in `stageGroundedPredicate` (the call grounded, or
    /// its argument hitting a terminating arm's pattern). An arm with no `when` guard applies
    /// everywhere, so its conjunct is unconditional. Everything is restated over the
    /// DECLARATION'S PARAMETERS, since the arms may spell their variables differently and one
    /// predicate has one set of parameters; its slots are the union of the arms' controlling
    /// slots.
    ///
    /// Positivity still holds — `G` stands only where the symbol stood, and an arm's condition
    /// is an antecedent, not a context `G` sits under — so the least fixpoint, the arguments
    /// where the recursion terminates, satisfies the definition, and proving `G(x)` proves the
    /// recursion reaches a base from `x`.
    fn stageSharedGroundedPredicate(
        self: *Parser,
        name: Token,
        params: []const ast.Binder,
        clauses: []const Clause,
        recs: []const usize,
        slots: []const usize,
        pred_name: Token,
    ) ParseError!void {
        var kept_params: std.ArrayList(ast.Binder) = .empty;
        var head_args: std.ArrayList(*const ast.Expr) = .empty;
        for (slots) |pos| {
            if (pos >= params.len) continue;
            try kept_params.append(self.arena, params[pos]);
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .name = params[pos].name };
            try head_args.append(self.arena, node);
        }
        const head = try self.groundedCall(pred_name, head_args.items);

        var body: ?*const ast.Expr = null;
        for (recs) |rec| {
            const clause = clauses[rec];
            const rhs = clauseRhs(clause.body) orelse continue;
            var calls: std.ArrayList(ast.Expr.Call) = .empty;
            try collectRecursiveCalls(self.arena, rhs, name, &calls);
            var arm: ?*const ast.Expr = null;
            for (calls.items) |c| {
                var conjunct = try self.groundedCall(pred_name, try self.pickSlots(c.args, slots));
                for (c.args, 0..) |arg, pos| {
                    var kept = false;
                    for (slots) |k| if (k == pos) {
                        kept = true;
                        break;
                    };
                    if (!kept) continue;
                    for (clauses, 0..) |other, other_i| {
                        if (!other.explicit) continue;
                        // only a TERMINATING arm contributes a base branch
                        var recursive = false;
                        for (recs) |r| if (r == other_i) {
                            recursive = true;
                            break;
                        };
                        if (recursive) continue;
                        const oapp = findApplication(other.body, name) orelse continue;
                        if (pos >= oapp.args.len) continue;
                        const base = oapp.args[pos];
                        if (base.* == .name) {
                            var is_param = false;
                            for (params) |p| if (p.name.name == base.name.name) {
                                is_param = true;
                                break;
                            };
                            if (is_param) continue;
                        }
                        conjunct = try self.binary(.or_op, pred_name, conjunct, try self.binary(.equal, pred_name, arg, base));
                    }
                }
                arm = if (arm) |a| try self.binary(.and_op, pred_name, a, conjunct) else conjunct;
            }
            var guarded = arm orelse continue;
            if (clause.guard) |g| guarded = try self.binary(.implies, pred_name, g, guarded);
            // restate the arm over the declaration's parameters
            guarded = try self.substituteArmVarsForParams(guarded, name, clause, params);
            body = if (body) |b| try self.binary(.and_op, pred_name, b, guarded) else guarded;
        }

        const defining = try self.binary(.iff, pred_name, head, body orelse return);
        try self.pending.append(self.arena, .{ .pred = .{ .local = .{
            .name = pred_name,
            .params = kept_params.items,
            .consistency = null,
        } } });
        try self.stageDefinitionAxiom(pred_name, kept_params.items, defining, 0, true);
    }

    /// The union, in slot order, of the controlling slots of every recursive arm: the
    /// parameters a SHARED grounded predicate is stated over.
    fn sharedControllingSlots(self: *Parser, name: Token, params: []const ast.Binder, clauses: []const Clause, recs: []const usize) ParseError![]const usize {
        var seen = try self.arena.alloc(bool, params.len);
        @memset(seen, false);
        for (recs) |rec| {
            const app = findApplication(clauses[rec].body, name);
            const arity = if (app) |a| a.args.len else params.len;
            for (try self.controllingSlots(clauses[rec], params, arity)) |pos| {
                if (pos < seen.len) seen[pos] = true;
            }
        }
        var out: std.ArrayList(usize) = .empty;
        for (seen, 0..) |s, pos| if (s) try out.append(self.arena, pos);
        return out.items;
    }

    /// The TERMINATION obligation: `forall <params>; <base conditions negated> -> <f>Grounded(<params>)`.
    ///
    /// Stated over the DECLARATION'S PARAMETERS, not over any arm's variables. For `fib(n: Nat)`:
    ///
    ///     forall n: Nat; n != ZERO -> n != succ(ZERO) -> fibGrounded(n)
    ///
    /// and for `convolution(p: Poly, q: Poly, j: Nat, m: Nat)`, whose recursive arm matches
    /// `succ(m)`:
    ///
    ///     forall p: Poly; forall q: Poly; forall j: Nat; forall m: Nat;
    ///       m != ZERO -> convGrounded(p, q, j, m)
    ///
    /// **The parameters, not the recursive arm's pattern** — and that is load-bearing, not a
    /// style choice. Stating it at the pattern makes the obligation vacuous two ways over for
    /// an arm that matches: `succ(m) != ZERO` is trivially true, so the base arm narrows
    /// nothing; and `convGrounded(…, succ(m))` never claims anything at `ZERO`, so the
    /// predicate's recursion has no base to reach and the obligation is unprovable. Over the
    /// parameters both problems vanish — `m` ranges over the whole sort, so `m != ZERO` is a
    /// real condition and the conclusion is the universal statement induction can establish.
    ///
    /// The conditions are ANTECEDENTS rather than disjuncts of the predicate, and that too is
    /// load-bearing — two earlier drafts put them in the predicate and both died because
    /// instantiating at `ZERO` requires WRITING `sub(ZERO, TWO)`, whose guard is false, and
    /// 2b4m's guard discharge is per-term rather than flow-sensitive. As antecedents they do
    /// the opposite work: `n != ZERO -> n != succ(ZERO)` is exactly what makes `TWO <= n`
    /// derivable, so the `sub` terms become writable inside the author's proof.
    ///
    /// Each non-recursive arm contributes its condition NEGATED: a `when` guard verbatim under
    /// a `not`, or one disequation per argument slot its pattern narrows (`fib(ZERO)` gives
    /// `n != ZERO`; `convolution(p, q, j, ZERO)` gives `m != ZERO`, the other three slots being
    /// bare variables that narrow nothing).
    ///
    /// The obligation names NO ordering and NO induction principle. How to prove it is the
    /// author's choice (`peano.induction` for a one-step arm, strong induction for one reaching
    /// further back), which is the design's one load-bearing insight.
    fn terminationObligation(
        self: *Parser,
        name: Token,
        params: []const ast.Binder,
        clauses: []const Clause,
        rec: usize,
        pred_name: Token,
        shared_slots: ?[]const usize,
    ) ParseError!?*const ast.Expr {
        // The conclusion, at the parameters — but only at the CONTROLLING ones, since that is
        // the arity the predicate is declared with. The two must agree: a SHARED predicate
        // (two or more recursive arms) is stated over the union of the arms' slots.
        const rec_app_for_arity = findApplication(clauses[rec].body, name);
        const arity = if (rec_app_for_arity) |a| a.args.len else params.len;
        const slots = shared_slots orelse try self.controllingSlots(clauses[rec], params, arity);
        var args: std.ArrayList(*const ast.Expr) = .empty;
        for (slots) |pos| {
            if (pos >= params.len) continue;
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .name = params[pos].name };
            try args.append(self.arena, node);
        }
        var body = try self.groundedCall(pred_name, args.items);

        // THE RECURSIVE ARM'S OWN GUARD, when it has one, is the whole antecedent (user,
        // 2026-11-24). `fib(k) = … when less_than(ONE, k)` yields
        //
        //     forall n: Nat; less_than(ONE, n) -> fibGrounded(n)
        //
        // which beats negating each base arm's condition three ways: ONE antecedent however
        // many base arms there are; it is the AUTHOR'S OWN TEXT rather than a derivation; and
        // it is directly usable — `less_than(ONE, k)` is what discharges `sub`'s guard, where
        // the negated-bases form made the proof derive that through constructor coverage.
        //
        // The guard is stated at the PARAMETERS like the rest of the obligation, so a guard
        // written in the arm's own variable names is substituted accordingly.
        if (clauses[rec].guard) |g| {
            const relocated = try self.substituteArmVarsForParams(g, name, clauses[rec], params);
            body = try self.binary(.implies, pred_name, relocated, body);
            var q = params.len;
            while (q > 0) {
                q -= 1;
                const one = try self.arena.alloc(ast.Binder, 1);
                one[0] = params[q];
                const node = try ast.createExpr(self.arena, .parser);
                node.* = .{ .quant = .{ .q = .forall, .tok = pred_name, .binders = one, .body = body } };
                body = node;
            }
            return body;
        }

        // No guard on the recursive arm: fall back to negating each terminating arm's
        // condition. Both base forms stay legal (`fib(ZERO) = ZERO` and
        // `fib(n) = ZERO when n = ZERO`), so this path is reached by a block written in pattern
        // form throughout.
        //
        // antecedents, RIGHT to left so the written order is arm order (`->` is right-assoc).
        var i = clauses.len;
        while (i > 0) {
            i -= 1;
            if (i == rec) continue;
            const c = clauses[i];
            if (c.guard orelse antecedentOf(c.body)) |g| {
                const neg = try ast.createExpr(self.arena, .parser);
                neg.* = .{ .not = .{ .tok = pred_name, .operand = g } };
                body = try self.binary(.implies, pred_name, neg, body);
                continue;
            }
            // a PATTERN arm: one disequation per slot it narrows, against the PARAMETER at
            // that position.
            const app = findApplication(c.body, name) orelse continue;
            var pos = app.args.len;
            while (pos > 0) {
                pos -= 1;
                if (pos >= params.len) continue;
                if (!narrowsSlot(app.args[pos], params[pos])) continue;
                const slot = try ast.createExpr(self.arena, .parser);
                slot.* = .{ .name = params[pos].name };
                const ne = try self.binary(.not_equal, pred_name, slot, app.args[pos]);
                body = try self.binary(.implies, pred_name, ne, body);
            }
        }

        // quantify every parameter, at its declared sort, in declaration order.
        var k = params.len;
        while (k > 0) {
            k -= 1;
            const one = try self.arena.alloc(ast.Binder, 1);
            one[0] = params[k];
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .quant = .{ .q = .forall, .tok = pred_name, .binders = one, .body = body } };
            body = node;
        }
        return body;
    }

    /// Which argument slots CONTROL the recursion: those whose parameter the recursive arm's
    /// own `when` guard mentions. `cappedRun(…) when n != ZERO` declares `n` to be what
    /// controls it; `monus(…) when i != ZERO and j != ZERO` declares both of its.
    ///
    /// Every other slot RIDES — it may change (an exponent walking up or down beside the
    /// controlling length) but termination does not depend on it, so the generated predicate
    /// drops it. Read off the GUARD rather than from "the argument differs from the head's":
    /// that was the first criterion and it is wrong, since a riding exponent written `succ(c)`
    /// differs from `c` while getting LARGER. The guard is the author's own statement of what
    /// shrinks, which is exactly the question being asked.
    ///
    /// Why it matters rather than being tidiness: transcribing a riding slot puts its
    /// arithmetic into the predicate, and if that arithmetic is GUARDED the predicate becomes
    /// uninstantiable where the guard fails — while the arm's guard only ever covers the slots
    /// it controls. `segment`'s riding exponent made
    ///
    ///     segmentGrounded(j, c, n) iff (segmentGrounded(prev(j), succ(c), prev(n)) or …)
    ///
    /// unusable at `j = ZERO`: writing `prev(ZERO)` owes `ZERO != ZERO`, which is FALSE, not
    /// merely unproved. Measured both ways — the identical shape with a TOTAL operation in
    /// place of `prev(j)` instantiates fine, isolating the cause to a guarded operation on a
    /// slot the guard does not cover.
    ///
    /// WITH NO GUARD (or a guard naming no parameter) the full arity is kept: a pattern-form
    /// block has no guard to read, and the degenerate `g(n) = s(g(n))` must keep generating
    /// `gGrounded(n) iff gGrounded(n)` — baseless, hence an obligation nothing can discharge,
    /// which is the behaviour to preserve.
    ///
    /// Shared by the generator and the obligation synthesizer, which must agree on the arity:
    /// they diverged in a first draft and the generated clause then failed its own arity check.
    fn controllingSlots(self: *Parser, clause: Clause, params: []const ast.Binder, arity: usize) ParseError![]const usize {
        var controlling: std.ArrayList(usize) = .empty;
        if (clause.guard) |g| {
            for (params, 0..) |p, pos| {
                if (pos >= arity) continue;
                if (!mentionsName(g, p.name.name)) continue;
                try controlling.append(self.arena, pos);
            }
        }
        if (controlling.items.len != 0) return controlling.items;
        var all: std.ArrayList(usize) = .empty;
        var pos: usize = 0;
        while (pos < arity) : (pos += 1) try all.append(self.arena, pos);
        return all.items;
    }

    /// The arguments at `slots`, in order — the projection a generated predicate applies at.
    fn pickSlots(self: *Parser, args: []const *const ast.Expr, slots: []const usize) ParseError![]const *const ast.Expr {
        var out: std.ArrayList(*const ast.Expr) = .empty;
        for (slots) |pos| if (pos < args.len) try out.append(self.arena, args[pos]);
        return out.items;
    }

    /// `<f>Grounded(args…)` — one application of the generated predicate.
    fn groundedCall(self: *Parser, pred_name: Token, args: []const *const ast.Expr) ParseError!*const ast.Expr {
        const node = try ast.createExpr(self.arena, .parser);
        node.* = .{ .call = .{ .callee = pred_name, .args = try self.arena.dupe(*const ast.Expr, args) } };
        return node;
    }

    /// Synthesize one consistency obligation per unordered clause pair, in the canonical
    /// (lexicographic) order `ast.Consistency.pairAt` walks:
    ///
    ///     forall <binders>; (<cond_i> and <cond_j>) -> <arm_i> = <arm_j>
    ///
    /// DETERMINISTIC FROM SOURCE TEXT (user ruling) — no unification, no generated names, no
    /// choice. Each clause's condition is either its `when` guard verbatim, or, for a clause
    /// that PATTERN-MATCHES in an argument slot, an equation `<slot> = <pattern>` on a fresh
    /// POSITIONAL binder named for the slot (`arg1`, `arg2`, …).
    ///
    /// The binder must be positional and NOT the declared parameter name: `cpower(a, n: Nat)`
    /// has the clause `cpower(a, succ(n))`, whose clause variable SHADOWS the param, so
    /// `<param> = <pattern>` would generate the nonsense `n = succ(n)`.
    ///
    /// Sorts are left `inferred` exactly as `stageDefinitionAxiom` leaves a clause variable's:
    /// the parser cannot know them, and the elaborator settles them from the declarations.
    fn synthesizeObligations(self: *Parser, name: Token, params: []const ast.Binder, clauses: []const Clause, requires: ?*const ast.Expr) ParseError![]const *const ast.Expr {
        var out: std.ArrayList(*const ast.Expr) = .empty;
        var i: usize = 0;
        while (i < clauses.len) : (i += 1) {
            var j: usize = i + 1;
            while (j < clauses.len) : (j += 1) {
                try out.append(self.arena, try self.obligationFor(name, params, clauses[i], clauses[j], requires));
            }
        }
        return out.items;
    }

    /// The obligation relating two clauses. Collects each side's condition, conjoins them, and
    /// implies the equation between the two right-hand sides.
    fn obligationFor(self: *Parser, name: Token, params: []const ast.Binder, written_i: Clause, written_j: Clause, requires: ?*const ast.Expr) ParseError!*const ast.Expr {
        var binders: std.ArrayList(ast.Binder) = .empty;
        var conds: std.ArrayList(*const ast.Expr) = .empty;
        // The parameters are bound first, in declaration order: a parameter either arm
        // pattern-matches as its slot `argN`, any other by its own name. The arms' pattern
        // variables follow.
        //
        // The declaration's `requires` guard is the first condition: the arms are defined only
        // where it holds, and a guarded operation in a right-hand side (`recip(a)`) owes it.
        var guard = requires;
        for (params, 0..) |prm, pos| {
            if (!self.patternAt(name, prm, pos, written_i) and !self.patternAt(name, prm, pos, written_j)) {
                try addBinder(self.arena, &binders, prm);
                continue;
            }
            const slot = try self.typedSlot(name, params, pos);
            try addBinder(self.arena, &binders, slot);
            if (guard) |g| guard = try self.renameFreeName(g, prm.name.name, slot.name);
        }
        if (guard) |g| try conds.append(self.arena, g);
        // A pattern in one arm and the bare parameter in the other, at the same position: the
        // pattern arm speaks of the slot `argN`, so the bare arm must too, in its condition and
        // its right-hand side alike, or the obligation never ties the two.
        const slots_i = try self.slotsAgainst(name, params, written_i, written_j);
        const slots_j = try self.slotsAgainst(name, params, written_j, written_i);
        const ci = try self.renameToSlots(name, params, written_i, slots_i);
        const cj = try self.renameToSlots(name, params, written_j, slots_j);
        try self.conditionOf(name, params, ci, slots_i, &binders, &conds);
        try self.conditionOf(name, params, cj, slots_j, &binders, &conds);

        // The two arms' right-hand sides, joined — the agreed shape `(conditions) -> rhs_i = rhs_j`,
        // with `iff` between a predicate's propositions.
        //
        // KNOWN LIMITATION, `when`-guarded blocks only: a clause VARIABLE that appears
        // nowhere but the guard and the dropped defining application has no sort the
        // ELABORATOR can infer, because its rule is argument-position only — `x = u` does not
        // pin `x` from `u: E` even though equality determines it. `swap` is the one such block
        // in std, and its obligation elaborates only once a named entry is compared. Fixing it
        // means teaching the elaborator to infer across equality, which is a separate change;
        // anchoring the clause's lhs as an extra conjunct also works but changes this shape and
        // breaks the tactic's two-conjunct recognition, so it is not the right trade.
        const li = lhsOf(ci.body) orelse return self.fail("a definition clause must be an equation (or `iff` for a predicate) for its consistency obligation to be stated", .{});
        const ri = rhsOf(ci.body).?;
        const rj = rhsOf(cj.body) orelse return self.fail("a definition clause must be an equation (or `iff` for a predicate) for its consistency obligation to be stated", .{});
        _ = li;
        const stated = stripGuards(ci.body);
        var body = try self.binary(if (stated.binary.op == .iff) .iff else .equal, name, ri, rj);

        // conditions, left to right, conjoined into ONE flat antecedent (user ruling)
        if (conds.items.len > 0) {
            var cond = conds.items[0];
            for (conds.items[1..]) |c| cond = try self.binary(.and_op, name, cond, c);
            body = try self.binary(.implies, name, cond, body);
        }

        // quantify: the clause variables and positional slot binders, first-appearance order
        var k = binders.items.len;
        while (k > 0) {
            k -= 1;
            const one = try self.arena.alloc(ast.Binder, 1);
            one[0] = binders.items[k];
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .quant = .{ .q = .forall, .tok = name, .binders = one, .body = body } };
            body = node;
        }
        return body;
    }

    /// One clause's condition, appended to `conds`, with any binders it introduces appended to
    /// `binders` (deduplicated by name, first-appearance order).
    ///
    /// Two shapes, which is what the two triviality routes correspond to:
    ///   - a `when` guard  -> the guard verbatim
    ///   - a positional pattern (`f(a, ZERO)`) -> `argN = ZERO` on a fresh positional binder
    /// A clause that writes the bare parameter in every slot and carries no guard contributes
    /// NO condition — it applies everywhere, which is exactly why overlapping it is a hazard.
    /// `slots`: positions `renameToSlots` already renamed in `c`, which carry no pattern condition.
    fn conditionOf(self: *Parser, name: Token, params: []const ast.Binder, c: Clause, slots: []const usize, binders: *std.ArrayList(ast.Binder), conds: *std.ArrayList(*const ast.Expr)) ParseError!void {
        // The clause's own variables come first, as stageDefinitionAxiom orders them — but a
        // DECLARED PARAM takes its declared sort, not `inferred`. The clause axiom can leave a
        // param inferred because it keeps the defining application (`at(sw(u, v), x)`), which
        // pins each sort by argument position; the obligation drops that application and keeps
        // only the two right-hand sides, so an inferred param there has nothing to pin it
        // ("cannot infer the sort of 'u'").
        var mentioned: std.ArrayList(ast.Binder) = .empty;
        try self.collectClauseVars(c.body, &mentioned);
        for (mentioned.items) |m| {
            var b = m;
            for (params) |prm| if (prm.name.name == m.name.name) {
                b = prm;
                break;
            };
            try addBinder(self.arena, binders, b);
        }

        // the `when` guard, then the arm's positional patterns: a guarded arm keeps both, or
        // `monus(ZERO, j) = ZERO when j != ZERO` would lose its `ZERO`
        if (c.guard orelse antecedentOf(c.body)) |g| try conds.append(self.arena, g);
        // positional patterns: find the clause's application of the DEFINED symbol and compare
        // each argument against the declared parameter at that position.
        const app = findApplication(c.body, name) orelse return;
        for (app.args, 0..) |arg, pos| {
            if (pos >= params.len) break;
            if (arg.* == .name and arg.name.name == params[pos].name.name) continue; // bare param: no condition
            if (std.mem.indexOfScalar(usize, slots, pos) != null) continue; // renamed to its slot above
            const slot = try self.positionalBinder(name, pos);
            try addBinder(self.arena, binders, slot);
            const slot_ref = try ast.createExpr(self.arena, .parser);
            slot_ref.* = .{ .name = slot.name };
            try conds.append(self.arena, try self.binary(.equal, name, slot_ref, arg));
        }
    }

    /// Parameter `pos` as its positional slot `argN`, at the parameter's declared sort.
    fn typedSlot(self: *Parser, name: Token, params: []const ast.Binder, pos: usize) ParseError!ast.Binder {
        var slot = params[pos];
        slot.name = (try self.positionalBinder(name, pos)).name;
        return slot;
    }

    /// `c` with the parameter at each of `slots` renamed to that position's slot, everywhere.
    fn renameToSlots(self: *Parser, name: Token, params: []const ast.Binder, written: Clause, slots: []const usize) ParseError!Clause {
        var c = written;
        for (slots) |pos| {
            const slot = try self.typedSlot(name, params, pos);
            c.body = try self.renameFreeName(c.body, params[pos].name.name, slot.name);
            if (c.guard) |g| c.guard = try self.renameFreeName(g, params[pos].name.name, slot.name);
        }
        return c;
    }

    /// Whether `c` pattern-matches at parameter `pos` (writes anything but the bare parameter).
    fn patternAt(self: *Parser, name: Token, prm: ast.Binder, pos: usize, c: Clause) bool {
        _ = self;
        const app = findApplication(c.body, name) orelse return false;
        if (pos >= app.args.len) return false;
        return !(app.args[pos].* == .name and app.args[pos].name.name == prm.name.name);
    }

    /// The positions where `c` writes the bare parameter and `other` a pattern.
    fn slotsAgainst(self: *Parser, name: Token, params: []const ast.Binder, c: Clause, other: Clause) ParseError![]const usize {
        const mine = findApplication(c.body, name) orelse return &.{};
        const theirs = findApplication(other.body, name) orelse return &.{};
        var out: std.ArrayList(usize) = .empty;
        for (params, 0..) |prm, pos| {
            if (pos >= mine.args.len or pos >= theirs.args.len) break;
            const bare = mine.args[pos].* == .name and mine.args[pos].name.name == prm.name.name;
            const matched = !(theirs.args[pos].* == .name and theirs.args[pos].name.name == prm.name.name);
            if (bare and matched) try out.append(self.arena, pos);
        }
        return out.items;
    }

    /// One arm's condition for the COVERAGE question, stated at the DECLARATION'S PARAMETERS —
    /// null when the arm is unconditional (it applies everywhere, so the block trivially
    /// covers).
    ///
    /// Differs from `conditionOf`, which serves `consistency:` and introduces fresh positional
    /// binders (`arg1`, `arg2`) because a pair's obligation relates two arms that may name their
    /// variables differently. Coverage is one statement over the parameters, so a pattern arm's
    /// condition is written against the parameter directly: `f(a, ZERO)` gives `n = ZERO` for
    /// the declaration `f(a, n)`, not `arg2 = ZERO`.
    fn coverageConditionOf(self: *Parser, name: Token, params: []const ast.Binder, c: Clause) ParseError!?*const ast.Expr {
        // the `when` guard, then the arm's positional patterns: a guarded arm keeps both
        var cond: ?*const ast.Expr = c.guard orelse antecedentOf(c.body);
        const app = findApplication(c.body, name) orelse return cond;
        for (app.args, 0..) |arg, pos| {
            if (pos >= params.len) break;
            if (arg.* == .name and arg.name.name == params[pos].name.name) continue; // bare param narrows nothing
            const slot = try ast.createExpr(self.arena, .parser);
            slot.* = .{ .name = params[pos].name };
            // A PATTERN BINDS ITS OWN VARIABLES, distinct from the parameters even when
            // spelled the same: `f(i, j, succ(k))` against the declaration `f(i, j, k)` means
            // "k is a successor of SOMETHING", not the false `k = succ(k)`. So the condition is
            // EXISTENTIAL over the pattern's free names.
            //
            // Getting this wrong produces an obligation that is not merely hard but FALSE,
            // which is the same shape of defect as the binder-rename hazard: a synthesized
            // statement that typechecks while asserting something nobody meant.
            // A PATTERN BINDS ITS OWN VARIABLES, distinct from the parameters even when spelled
            // identically: `f(i, j, succ(k))` against the declaration `f(i, j, k)` means "k is a
            // successor of SOMETHING", so the condition is `exists k'; k = succ(k')` — never the
            // false `k = succ(k)`. Getting this wrong yields an obligation that is not merely
            // hard but FALSE, the same shape of defect as the binder-rename hazard: a
            // synthesized statement that typechecks while asserting what nobody meant.
            //
            // The pattern's binders are RENAMED before the equation is built, so the parameter
            // reference on the left keeps its own name — renaming afterwards rewrites both sides
            // alike. The suffix is the slot index, so the spelling is a function of the
            // declaration and stable across runs. It must differ from the parameter's: the
            // obligation already quantifies `forall k`, and `exists k` inside it is rejected by
            // the no-shadowing rule.
            // A BARE NAME argument binds nothing: it is a CONSTANT the arm matches against
            // (`f(zed)`, `f(ZERO)`), so the condition is the plain equation `n = zed` with no
            // existential. Only names nested INSIDE an application are the pattern's own
            // binders — `succ(k)` binds `k`.
            //
            // This distinction cannot be made by spelling. `aata` declares
            // `const intZero = integer.ZERO`, a legal lower-case constant, and the style guide
            // prescribes lower-case for `pi`/`e`/`i`; `collectClauseVars` reads the lower-case
            // convention and so calls `intZero` a variable. Quantifying it produced
            // `exists intZero_at1; n = intZero_at1` — true but vacuous, which both broke
            // complementarity with the `n != intZero` guard (so the block wrongly appeared to
            // owe an obligation) and failed to elaborate. Reading the ARGUMENT'S SHAPE instead
            // of its name sidesteps the ambiguity entirely: the same ambiguity is what blocks
            // the l-value rule.
            var pattern_vars: std.ArrayList(ast.Binder) = .empty;
            if (arg.* != .name) try self.collectClauseVars(arg, &pattern_vars);
            var pattern = arg;
            var fresh_binders: std.ArrayList(ast.Binder) = .empty;
            for (pattern_vars.items) |pv| {
                var fresh = pv;
                if (self.interner) |ip| {
                    const spelled = std.fmt.allocPrint(self.arena, "{s}_at{d}", .{ ip.stringBytes(pv.name.name), pos + 1 }) catch return error.OutOfMemory;
                    fresh.name.name = ip.internString(spelled) catch return error.OutOfMemory;
                    pattern = try self.renameFreeName(pattern, pv.name.name, fresh.name);
                }
                try fresh_binders.append(self.arena, fresh);
            }
            var eq = try self.binary(.equal, name, slot, pattern);
            var fb = fresh_binders.items.len;
            while (fb > 0) {
                fb -= 1;
                const one = try self.arena.alloc(ast.Binder, 1);
                one[0] = fresh_binders.items[fb];
                const node = try ast.createExpr(self.arena, .parser);
                node.* = .{ .quant = .{ .q = .exists, .tok = name, .binders = one, .body = eq } };
                eq = node;
            }
            cond = if (cond) |have| try self.binary(.and_op, name, have, eq) else eq;
        }
        return cond;
    }

    /// The coverage obligation: the arms' conditions DISJOINED, quantified over the
    /// declaration's parameters.
    ///
    ///     forall n: Nat; n = ZERO or less_than(ONE, n)
    ///
    /// Deterministic from source text, like every other synthesized obligation — the author
    /// never writes it, so `--library` reports both sides when a named theorem states something
    /// else.
    fn coverageObligation(self: *Parser, name: Token, params: []const ast.Binder, conds: []const *const ast.Expr, requires: ?*const ast.Expr) ParseError!*const ast.Expr {
        var body = conds[0];
        for (conds[1..]) |c| body = try self.binary(.or_op, name, body, c);
        // the arms cover the domain the `requires` guard admits, as the agreement obligations say
        if (requires) |guard| body = try self.binary(.implies, name, guard, body);
        var i = params.len;
        while (i > 0) {
            i -= 1;
            const one = try self.arena.alloc(ast.Binder, 1);
            one[0] = params[i];
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .quant = .{ .q = .forall, .tok = name, .binders = one, .body = body } };
            body = node;
        }
        return body;
    }

    /// The pair `determinacyObligations` synthesizes. Named rather than anonymous so the
    /// call site can declare a variable of the same type.
    const Obligations = struct { existence: *const ast.Expr, uniqueness: *const ast.Expr };

    /// THE TWO DETERMINACY OBLIGATIONS, synthesized from an implicit clause.
    ///
    /// An implicit clause `P` mentions `f(args)` as a subterm rather than rewriting it away,
    /// so it only DEFINES something if such a value exists and is unique. Both statements are
    /// `P` with that subterm abstracted to a fresh binder:
    ///
    ///     existence:   forall <params>;  <guard> ->  exists v;  forall <clause vars>;  P[f(args) := v]
    ///     uniqueness:  forall <params>;  <guard> ->  forall v w; (forall <clause vars>; P[:=v])
    ///                                                         -> (forall <clause vars>; P[:=w]) -> v = w
    ///
    /// The clause's OWN free variables (an index `i` the clause quantifies over implicitly)
    /// bind INSIDE the existential, because the witness must satisfy the clause at all of
    /// them — `exists r; forall i; icoeff(r,i) = …`, not the other way round.
    ///
    /// Checked against the corpus's hand-written axioms: `aIaddPExists` for
    /// `icoeff(iaddP(p,q), i) = add(icoeff(p,i), icoeff(q,i))` is exactly this, to the token.
    ///
    /// Uniqueness is the shape the obligation MEANS, which is NOT the shape the corpus names:
    /// every site cites sort extensionality (`(forall i; icoeff(p,i) = icoeff(q,i)) -> p = q`)
    /// instead, which is clause-independent and serves every operation on the sort. It implies
    /// this (proved), but a checker comparing statements must bridge the two rather than match.
    fn determinacyObligations(
        self: *Parser,
        name: Token,
        params: []const ast.Binder,
        clauses: []const Clause,
        requires: ?*const ast.Expr,
        /// the declared result sort, given to the witness binders; null leaves them inferred
        result: ?Token,
    ) ParseError!Obligations {
        // Freshened against the DECLARATION'S PARAMETERS, and `other` against `witness` too.
        var witness = try self.freshBinder(name, "v", params);
        var avoid_w: std.ArrayList(ast.Binder) = .empty;
        try avoid_w.appendSlice(self.arena, params);
        try avoid_w.append(self.arena, witness);
        var other = try self.freshBinder(name, "w", avoid_w.items);
        if (result) |sort| {
            witness.sort = sort;
            witness.inferred = false;
            other.sort = sort;
            other.inferred = false;
        }

        // EACH ARM at a given value, with the arm's OWN free variables bound inside it. Per
        // arm rather than once for the block: `rmonomial`'s two clauses bind different
        // variables (`k` is a parameter, `i` is the second arm's alone), so hoisting them
        // together would over-quantify the first arm.
        // A SINGLE ARM'S CONDITION IS NOT INLINED ON EITHER OBLIGATION. For existence it must
        // relativize OUTSIDE the existential (below); for uniqueness it drops entirely — "at
        // most one value satisfies this property" holds wherever the property is written, and
        // the corpus's one PROVED obligation (`hasSizeIsUnique`) states exactly that unguarded
        // form. With SEVERAL arms the conditions partition the domain and each must stay on its
        // own arm, or the conjunction collapses to a contradiction (`swap`'s three arms).
        const inline_conds = clauses.len != 1;
        const at_v = try self.armsAt(name, params, clauses, witness.name, inline_conds);
        const at_w = try self.armsAt(name, params, clauses, other.name, inline_conds);

        // EXISTENCE RELATIVIZES ON A SINGLE ARM'S CONDITION INSTEAD OF CARRYING IT INSIDE.
        // `size`'s one arm is `hasSize(a, size(a)) when isFinite(a)`, and the obligation must
        // be `isFinite(a) -> exists v; hasSize(a, v)`. Stating it as
        // `exists v; isFinite(a) -> hasSize(a, v)` is UNSOUND as an obligation: the implication
        // holds vacuously for any `v` when the condition is false, so it is satisfiable without
        // the value existing at all. The corpus's hand-written `sizeExistsWhenFinite` has the
        // antecedent outside, which is the shape that means something.
        //
        // Only for a SINGLE-ARM block: with several arms the conditions partition the domain
        // and no one of them relativizes the whole claim.
        const ex_inner = at_v;
        const ex_guard: ?*const ast.Expr = if (clauses.len == 1) clauses[0].guard else null;

        // existence: exists v; <arms at v>
        const one_v = try self.arena.alloc(ast.Binder, 1);
        one_v[0] = witness;
        const ex_node = try ast.createExpr(self.arena, .parser);
        ex_node.* = .{ .quant = .{ .q = .exists, .tok = name, .binders = one_v, .body = ex_inner } };

        // uniqueness: forall v w; <at v> -> <at w> -> v = w
        const v_ref = try ast.createExpr(self.arena, .parser);
        v_ref.* = .{ .name = witness.name };
        const w_ref = try ast.createExpr(self.arena, .parser);
        w_ref.* = .{ .name = other.name };
        const same = try self.binary(.equal, name, v_ref, w_ref);
        const un_body = try self.binary(.implies, name, at_v, try self.binary(.implies, name, at_w, same));
        const un_quantified = try self.quantifyOver(.forall, name, &.{ witness, other }, un_body);

        // THE GUARD RELATIVIZES EXISTENCE ONLY. A value need only exist where the declaration
        // is defined — `log`'s on the positives, `size`'s on the finite sets — so existence is
        // stated under the guard. UNIQUENESS is not: "at most one value satisfies this
        // property" holds wherever the property is written, guard or no guard, and weakening it
        // to the guarded case would accept a definition that is ambiguous outside it.
        //
        // Confirmed against the corpus's one PROVED obligation: `hasSizeIsUnique` states
        // exactly the unguarded form, and the guarded synthesis did not match it.
        var ex_body: *const ast.Expr = ex_node;
        if (ex_guard) |g| {
            ex_body = try self.binary(.implies, name, g, ex_body);
        }
        if (requires) |g| {
            ex_body = try self.binary(.implies, name, g, ex_body);
        }
        const un_final = un_quantified;
        return .{
            .existence = try self.quantifyOver(.forall, name, params, ex_body),
            .uniqueness = try self.quantifyOver(.forall, name, params, un_final),
        };
    }

    /// Every arm's body with the defined application replaced by `value`, conjoined, each arm
    /// quantified over ITS OWN free variables (those the declaration's parameters do not
    /// claim). One arm gives just that arm.
    fn armsAt(
        self: *Parser,
        name: Token,
        params: []const ast.Binder,
        clauses: []const Clause,
        value: Token,
        inline_conditions: bool,
    ) ParseError!*const ast.Expr {
        // THE ARM VARIABLES ARE HOISTED, quantified ONCE outside the conjunction rather than
        // per arm. `(forall x; P) and (forall x; Q)` and `forall x; (P and Q)` are equivalent,
        // but the obligation must have ONE deterministic form — and the hoisted one is what
        // the corpus's hand-written axioms state (`aSwapFunctionExists` is
        // `exists f; forall x; (… ) and (… ) and (… )`).
        //
        // Collected over EVERY arm, deduplicated by `collectClauseVars` itself: the arms of a
        // multi-clause block usually share their index variable, and one that does not is
        // simply quantified where it is not used, which is harmless.
        var vars: std.ArrayList(ast.Binder) = .empty;
        for (clauses) |c| {
            try self.collectClauseVars(c.body, &vars);
            // the CONDITION's variables bind with the arm's: `when x = u` introduces `x`
            // where the body may not mention it outside `apply(f, x)`.
            if (c.guard) |g| try self.collectClauseVars(g, &vars);
        }
        var inner: std.ArrayList(ast.Binder) = .empty;
        outer: for (vars.items) |v| {
            for (params) |prm| if (prm.name.name == v.name.name) continue :outer;
            try inner.append(self.arena, v);
        }

        var acc: ?*const ast.Expr = null;
        for (clauses) |c| {
            // AN ARM'S CONDITION IS AN ANTECEDENT ON THAT ARM, not a filter on the block.
            // `swap`'s three arms are each conditional, and dropping the conditions collapsed
            // them to `apply(v,x) = v and = u and = x` — contradictory, so no witness existed.
            var arm = try self.replaceApplication(c.body, name.name, value);
            if (inline_conditions) {
                if (c.guard) |g| arm = try self.binary(.implies, name, g, arm);
            }
            acc = if (acc) |a| try self.binary(.and_op, name, a, arm) else arm;
        }
        return self.quantifyOver(.forall, name, inner.items, acc.?);
    }

    /// A binder named `base`, for a synthesized obligation's abstracted value — FRESHENED
    /// against `avoid` so it cannot capture one of them.
    ///
    /// `swap(u, v)` is the case: a hardcoded witness `v` shadowed the parameter of that name,
    /// and the obligation came out `apply(v, x) = v`. Appends `2`, `3`, … until the name is
    /// unused, the same escape the style guide prescribes for a re-fixed proof variable.
    fn freshBinder(
        self: *Parser,
        name: Token,
        base: []const u8,
        avoid: []const ast.Binder,
    ) ParseError!ast.Binder {
        var tok = name;
        const ip = self.interner orelse return .{ .name = tok, .sort = tok, .inferred = true };
        var candidate: []const u8 = base;
        var n: usize = 2;
        while (true) {
            const id = ip.internString(candidate) catch return error.OutOfMemory;
            var clash = false;
            for (avoid) |b| if (b.name.name == id) {
                clash = true;
                break;
            };
            if (!clash) {
                tok.name = id;
                break;
            }
            candidate = std.fmt.allocPrint(self.arena, "{s}{d}", .{ base, n }) catch return error.OutOfMemory;
            n += 1;
        }
        return .{ .name = tok, .sort = tok, .inferred = true };
    }

    /// `e` with every occurrence of the macro symbol's APPLICATION replaced by the name
    /// `to`. Structural, like `renameFreeName`, but the pattern is a `call` node rather than a
    /// leaf: an implicit clause mentions `f(args)` as a subterm, and the obligation statements
    /// are that clause with the subterm abstracted out.
    ///
    /// Matches on the CALLEE name only — every application of `f` in a single clause is the
    /// same value, since the clause is stated at the declaration's parameters.
    fn replaceApplication(self: *Parser, e: *const ast.Expr, symbol: InternPool.StrId, to: Token) ParseError!*const ast.Expr {
        const node = try ast.createExpr(self.arena, .parser);
        switch (e.*) {
            // a CONSTANT's value is its bare name
            .name => |n| {
                if (n.name != symbol or n.qualifier != InternPool.StrId.none) return e;
                node.* = .{ .name = to };
            },
            .call => |c| {
                if (c.callee.name == symbol and c.callee.qualifier == InternPool.StrId.none) {
                    node.* = .{ .name = to };
                    return node;
                }
                const args = try self.arena.alloc(*const ast.Expr, c.args.len);
                for (c.args, 0..) |a, i| args[i] = try self.replaceApplication(a, symbol, to);
                node.* = .{ .call = .{ .callee = c.callee, .args = args } };
            },
            .binary => |b| node.* = .{ .binary = .{
                .op = b.op,
                .tok = b.tok,
                .lhs = try self.replaceApplication(b.lhs, symbol, to),
                .rhs = try self.replaceApplication(b.rhs, symbol, to),
            } },
            .not => |n| node.* = .{ .not = .{ .tok = n.tok, .operand = try self.replaceApplication(n.operand, symbol, to) } },
            .quant => |q| node.* = .{ .quant = .{
                .q = q.q,
                .tok = q.tok,
                .binders = q.binders,
                .body = try self.replaceApplication(q.body, symbol, to),
            } },
            else => return e,
        }
        return node;
    }

    /// Wrap `body` in `forall` over `binders`, innermost-out — the shape `coverageObligation`
    /// uses, factored out because the determinacy obligations need it at two different binder
    /// lists (the declaration's parameters, and the clause's own free variables).
    fn quantifyOver(
        self: *Parser,
        q: @FieldType(ast.Expr.Quant, "q"),
        tok: Token,
        binders: []const ast.Binder,
        body_in: *const ast.Expr,
    ) ParseError!*const ast.Expr {
        var body = body_in;
        var i = binders.len;
        while (i > 0) {
            i -= 1;
            const one = try self.arena.alloc(ast.Binder, 1);
            one[0] = binders[i];
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .quant = .{ .q = q, .tok = tok, .binders = one, .body = body } };
            body = node;
        }
        return body;
    }

    /// A fresh binder for argument slot `pos`, named `argN` — a function of the DECLARATION
    /// alone, so it is stable under any clause's choice of variable names.
    fn positionalBinder(self: *Parser, name: Token, pos: usize) ParseError!ast.Binder {
        var tok = name;
        if (self.interner) |ip| {
            const slot_name = std.fmt.allocPrint(self.arena, "arg{d}", .{pos + 1}) catch return error.OutOfMemory;
            tok.name = ip.internString(slot_name) catch return error.OutOfMemory;
        }
        return .{ .name = tok, .sort = tok, .inferred = true };
    }

    /// Rewrite an arm's GUARD into the declaration's parameter names. The obligation is stated
    /// over the parameters, but a guard is written in whatever names the arm's l-value binds —
    /// `fib(k) = … when less_than(ONE, k)` binds `k` where the declaration says `n`.
    ///
    /// Positional: the arm's l-value argument at slot `i` corresponds to parameter `i`. Only a
    /// BARE-NAME argument is substituted; a closed base pattern binds nothing, and by the
    /// l-value rule those are the only two cases a recursive block admits.
    fn substituteArmVarsForParams(
        self: *Parser,
        guard: *const ast.Expr,
        name: Token,
        clause: Clause,
        params: []const ast.Binder,
    ) ParseError!*const ast.Expr {
        const app = findApplication(clause.body, name) orelse return guard;
        var out = guard;
        for (app.args, 0..) |arg, pos| {
            if (pos >= params.len) break;
            if (arg.* != .name) continue;
            if (arg.name.name == params[pos].name.name) continue;
            out = try self.renameFreeName(out, arg.name.name, params[pos].name);
        }
        return out;
    }

    /// `out` with every free `.name` leaf spelled `from` respelled as `to`. Structural, no
    /// capture analysis — a definition clause's guard has no binders of its own.
    fn renameFreeName(self: *Parser, e: *const ast.Expr, from: InternPool.StrId, to: Token) ParseError!*const ast.Expr {
        const node = try ast.createExpr(self.arena, .parser);
        switch (e.*) {
            .name => |n| {
                if (n.name != from) return e;
                node.* = .{ .name = to };
            },
            .call => |c| {
                const args = try self.arena.alloc(*const ast.Expr, c.args.len);
                for (c.args, 0..) |a, i| args[i] = try self.renameFreeName(a, from, to);
                node.* = .{ .call = .{ .callee = c.callee, .args = args } };
            },
            .binary => |b| node.* = .{ .binary = .{
                .op = b.op,
                .tok = b.tok,
                .lhs = try self.renameFreeName(b.lhs, from, to),
                .rhs = try self.renameFreeName(b.rhs, from, to),
            } },
            .not => |n| node.* = .{ .not = .{ .tok = n.tok, .operand = try self.renameFreeName(n.operand, from, to) } },
            else => return e,
        }
        return node;
    }

    /// THE L-VALUE TEST for a recursive definition's clause argument: a bare PARAMETER, or a
    /// term with NO FREE VARIABLES.
    ///
    /// "Free variable" follows the same convention `collectClauseVars` reads — a lower-case
    /// single token that the declaration's parameter list does not claim is a clause variable;
    /// anything upper-case or qualified is a global by convention. So `ZERO` and
    /// `succ(succ(ZERO))` pass (closed), `k` passes (a parameter), and `succ(m)` fails for the
    /// free `m` inside it.
    fn argumentIsLegalLValue(self: *Parser, arg: *const ast.Expr, params: []const ast.Binder) bool {
        if (arg.* == .name) {
            for (params) |p| if (p.name.name == arg.name.name) return true;
        }
        var free: std.ArrayList(ast.Binder) = .empty;
        self.collectClauseVars(arg, &free) catch return false;
        return free.items.len == 0;
    }

    fn binary(self: *Parser, op: ast.Expr.BinOp, tok: Token, lhs: *const ast.Expr, rhs: *const ast.Expr) ParseError!*const ast.Expr {
        const node = try ast.createExpr(self.arena, .parser);
        node.* = .{ .binary = .{ .op = op, .tok = tok, .lhs = lhs, .rhs = rhs } };
        return node;
    }

    /// One parsed definition clause, kept so the PAIRS can be synthesized. `guard` is the
    /// `when` condition when written; the positional condition (a constructor pattern in an
    /// argument slot) is recovered from `body` instead.
    /// `explicit` records whether the clause's LHS is the macro symbol (a rewrite — see
    /// `clauseIsExplicit`). It decides which well-formedness obligations the block owes:
    /// `consistency:` for explicit clauses, `existence:`/`uniqueness:` for implicit ones.
    /// What a definition block's well-formedness section declared: the explicit case's
    /// clause-pair `consistency:` list, and/or the implicit case's `existence:`/`uniqueness:`
    /// pair. A block is one or the other, never both — `parseWellformedness` errors if the
    /// declared kind does not match the clauses' shape.
    pub const Wellformedness = struct {
        consistency: ?ast.Consistency = null,
        determinacy: ?ast.Determinacy = null,
        termination: ?ast.Termination = null,
        totality: ?ast.Totality = null,
        definition: ?ast.Definition = null,
    };

    pub const Clause = struct {
        body: *const ast.Expr,
        guard: ?*const ast.Expr,
        explicit: bool = true,
    };

    /// The symbol a macro body merely FORWARDS, if it does: `target(a, b)` for the params `(a, b)`
    /// exactly and in order, or a lone `target` for a macro with none. A reordered, repeated or
    /// partial argument list is an expansion of its own, and so is a param in the callee slot.
    fn forwardedSymbol(params: []const Token, value: *const ast.Expr) ?Token {
        switch (value.*) {
            .name => |t| return if (params.len == 0) t else null,
            .call => |c| {
                if (params.len == 0 or c.args.len != params.len) return null;
                for (params, c.args) |p, arg| {
                    if (c.callee.qualifier == InternPool.Index.none and c.callee.name == p.name) return null;
                    if (arg.* != .name or arg.name.qualifier != InternPool.Index.none or arg.name.name != p.name) return null;
                }
                return c.callee;
            },
            else => return null,
        }
    }

    fn fail(self: *Parser, comptime fmt: []const u8, args: anytype) ParseError {
        self.sink.add(self.file, self.tok.start, fmt, args) catch return error.OutOfMemory;
        return error.Recover;
    }

    fn expect(self: *Parser, tag: Token.Tag) ParseError!Token {
        if (self.tok.tag != tag) {
            return self.fail("expected '{s}', got '{s}'", .{ tag.spelling(), self.describe() });
        }
        return self.advance();
    }

    /// A step-label DEFINITION: `@name` (the `@` sigil is required — it marks a
    /// definition, distinct from the bare names that cite it). Returns a token
    /// spanning just the `name` (sans `@`) so it interns and resolves
    /// identically to those references.
    fn expectLabelDef(self: *Parser) ParseError!Token {
        switch (self.tok.tag) {
            .at_label => {
                const t = self.advance();
                // the stamped ids already exclude the `@` — carry them forward.
                return .{ .tag = .kebab_identifier, .start = t.start + 1, .end = t.end, .name = t.name, .qualifier = t.qualifier };
            },
            else => return self.fail("expected a step label '@name', got '{s}'", .{self.describe()}),
        }
    }

    /// A `[by ...]` reference / `unpack from` / `case` citation: a bare name
    /// (plain or kebab). References carry NO `@` — the sigil is for definitions.
    fn expectLabelRef(self: *Parser) ParseError!Token {
        if (self.atDefinitionRef()) return self.parseDefinitionRef();
        return switch (self.tok.tag) {
            .identifier, .kebab_identifier => self.advance(),
            else => self.fail("expected a label reference, got '{s}'", .{self.describe()}),
        };
    }

    /// Is the parser at a `definition f…` declaration?
    fn atDefinitionDecl(self: *Parser) bool {
        if (self.tok.tag != .identifier or !std.mem.eql(u8, self.text(self.tok), "definition")) return false;
        var probe = self.lex;
        return probe.next().tag == .identifier;
    }

    /// Is the parser at `definition(`? The word is not reserved, so it is recognized by
    /// text plus the paren that follows it.
    fn atDefinitionRef(self: *Parser) bool {
        if (self.tok.tag != .identifier or !std.mem.eql(u8, self.text(self.tok), "definition")) return false;
        var probe = self.lex;
        return probe.next().tag == .l_paren;
    }

    /// Is the parser at `definition(f)` naming a SYMBOL, rather than `definition(N)` selecting a
    /// clause by number?
    fn atDefinitionSymbol(self: *Parser) bool {
        if (!self.atDefinitionRef()) return false;
        var probe = self.lex;
        _ = probe.next(); // `(`
        return probe.next().tag == .identifier;
    }

    /// `definition(f)` in a reference position: the fact a long-form `definition(f): …`
    /// declares (or a definition block's clause 0), named by its symbol. The token is one
    /// reference spanning the whole form, carrying the MANGLED clause name
    /// (`InternPool.definitionClauseName`) and the symbol's qualifier, so it resolves as a
    /// fact like any other, through a local alias of the symbol included.
    fn parseDefinitionRef(self: *Parser) ParseError!Token {
        const keyword = self.advance();
        _ = try self.expect(.l_paren);
        const symbol = try self.expect(.identifier);
        const close = try self.expect(.r_paren);
        var ref = symbol;
        ref.start = keyword.start;
        ref.end = close.end;
        if (self.interner) |ip| {
            ref.name = ip.definitionClauseName(self.arena, ip.stringBytes(lexer.tokName(symbol)), 0) catch {
                self.intern_oom = true;
                return ref;
            };
        }
        return ref;
    }

    /// `definition f(x, y): clause` — a DEFINITION, written apart from `f`'s declaration. It
    /// states the fact a definition block on `f` would emit, under the same mangled name
    /// (`InternPool.definitionClauseName`, clause 0), so it is cited `[by definition f]` and
    /// `--axioms` reports it as a DEFINITION. The head restates `f` applied to fresh variables,
    /// one per declared parameter, which bind the clause at the declared sorts; a `const` has
    /// no parentheses. The clause mentions `f`. Parsed here; `resolveLongDefinitions` reads the
    /// declaration, which may come later in the file, once the whole file is parsed.
    fn parseLongDefinition(self: *Parser) ParseError!ast.Decl {
        const keyword = self.advance();
        const symbol = try self.expect(.identifier);
        var head: std.ArrayList(Token) = .empty;
        if (self.tok.tag == .l_paren) {
            _ = self.advance();
            while (true) {
                const v = try self.expect(.identifier);
                for (head.items) |h| if (std.mem.eql(u8, self.text(h), self.text(v))) {
                    self.sink.add(self.file, v.start, "'{s}' is bound twice in this definition's head", .{self.text(v)}) catch return error.OutOfMemory;
                    return error.Recover;
                };
                try head.append(self.arena, v);
                if (self.tok.tag != .comma) break;
                _ = self.advance();
            }
            _ = try self.expect(.r_paren);
        }
        _ = try self.expect(.colon);
        const from = self.tok.start;
        const clause = try self.parseExpr();
        const to = self.tok.start;
        var lex: lexer.Lexer = .init(self.source[0..to]);
        lex.index = from;
        const mentioned = while (true) {
            const t = lex.next();
            if (t.tag == .eof) break false;
            if (t.tag == .identifier and std.mem.eql(u8, self.source[t.start..t.end], self.text(symbol))) break true;
        };
        if (!mentioned) {
            self.sink.add(self.file, from, "a definition of '{s}' states what '{s}' is, so its clause mentions '{s}'", .{ self.text(symbol), self.text(symbol), self.text(symbol) }) catch return error.OutOfMemory;
            return error.Recover;
        }
        // An implicit clause's sections, as a block writes them: `existence: thm, uniqueness: thm`.
        var existence: ?Token = null;
        var uniqueness: ?Token = null;
        while (self.tok.tag == .identifier) {
            const section = self.text(self.tok);
            const is_ex = std.mem.eql(u8, section, "existence");
            if (!is_ex and !std.mem.eql(u8, section, "uniqueness")) break;
            _ = self.advance();
            _ = try self.expect(.colon);
            const thm = try self.expect(.identifier);
            const slot = if (is_ex) &existence else &uniqueness;
            if (slot.* != null) return self.fail("a definition declares `{s}:` at most once", .{section});
            slot.* = thm;
            if (self.tok.tag == .comma) _ = self.advance();
        }
        var name = symbol;
        name.start = keyword.start;
        if (self.interner) |ip| {
            name.name = ip.definitionClauseName(self.arena, self.text(symbol), 0) catch {
                self.intern_oom = true;
                return error.OutOfMemory;
            };
        }
        return .{ .axiom = .{ .local = .{
            .name = name,
            .formula = clause,
            .defines = .{
                .symbol = symbol,
                .params = try head.toOwnedSlice(self.arena),
                .clause = clause,
                .existence = existence,
                .uniqueness = uniqueness,
            },
        } } };
    }

    /// Close each `definition f(…): clause` over its head, now that every declaration in the
    /// file is known: `f` is a `pred`, `oper` or `const` this file declares itself, with no
    /// definition block and no other `definition`, and the head binds one fresh variable per
    /// declared parameter, at that parameter's sort. A definition that fails is diagnosed and
    /// dropped.
    fn resolveLongDefinitions(self: *Parser, decls: *std.ArrayList(ast.Decl)) Allocator.Error!void {
        if (self.interner == null) return;
        var keep: usize = 0;
        for (decls.items) |decl| {
            const d = if (decl == .axiom and decl.axiom == .local) decl.axiom.local.defines else null;
            const defines = d orelse {
                decls.items[keep] = decl;
                keep += 1;
                continue;
            };
            if (try self.closeLongDefinition(defines)) |formula| {
                var local = decl.axiom.local;
                local.formula = formula;
                decls.items[keep] = .{ .axiom = .{ .local = local } };
                keep += 1;
            }
        }
        decls.shrinkRetainingCapacity(keep);
        // an implicit definition staged its `existence:` / `uniqueness:` theorems
        for (self.pending.items) |extra| try decls.append(self.arena, extra);
        self.pending.clearRetainingCapacity();
    }

    /// Is `e` the definition's head, `f(<head vars, in order>)` (a bare `f` for a const)?
    fn isDefinitionHead(self: *const Parser, e: *const ast.Expr, symbol: Token, params: []const Token) bool {
        _ = self;
        switch (e.*) {
            .name => |n| return params.len == 0 and n.name == symbol.name and n.qualifier == InternPool.StrId.none,
            .call => |c| {
                if (c.callee.name != symbol.name or c.callee.qualifier != InternPool.StrId.none) return false;
                if (c.args.len != params.len) return false;
                for (c.args, params) |a, p| switch (a.*) {
                    .name => |n| if (n.name != p.name or n.qualifier != InternPool.StrId.none) return false,
                    else => return false,
                };
                return true;
            },
            else => return false,
        }
    }

    /// Does an implicit clause apply `symbol` to anything but its head variables? Every
    /// application must be the one value the clause characterizes; any other is recursion.
    fn appliedBeyondHead(self: *Parser, body: *const ast.Expr, symbol: Token, params: []const Token) Allocator.Error!bool {
        if (params.len == 0) return false; // a const has one value, every mention is it
        var calls: std.ArrayList(ast.Expr.Call) = .empty;
        try collectRecursiveCalls(self.arena, body, symbol, &calls);
        for (calls.items) |c| {
            if (c.args.len != params.len) return true;
            for (c.args, params) |a, p| switch (a.*) {
                .name => |n| if (n.name != p.name or n.qualifier != InternPool.StrId.none) return true,
                else => return true,
            };
        }
        return false;
    }

    /// `f(x, y)` / `f`, as a definition's head reads, for a diagnostic.
    fn headText(self: *Parser, symbol: Token, params: []const Token) Allocator.Error![]const u8 {
        if (params.len == 0) return self.text(symbol);
        var out: std.ArrayList(u8) = .empty;
        try out.appendSlice(self.arena, self.text(symbol));
        try out.append(self.arena, '(');
        for (params, 0..) |p, i| {
            if (i != 0) try out.appendSlice(self.arena, ", ");
            try out.appendSlice(self.arena, self.text(p));
        }
        try out.append(self.arena, ')');
        return out.items;
    }

    fn closeLongDefinition(self: *Parser, defines: ast.Fact.Defines) Allocator.Error!?*const ast.Expr {
        const symbol = defines.symbol;
        const entry = self.definable.getPtr(symbol.name) orelse {
            self.sink.add(self.file, symbol.start, "'{s}' is not a pred, oper or const declared in this file; a definition defines one", .{self.text(symbol)}) catch return error.OutOfMemory;
            return null;
        };
        if (entry.defined) {
            self.sink.add(self.file, symbol.start, "'{s}' is already defined in this file; a symbol has one definition", .{self.text(symbol)}) catch return error.OutOfMemory;
            return null;
        }
        if (entry.params.len != defines.params.len) {
            self.sink.add(self.file, symbol.start, "'{s}' is declared with {d} parameter(s); its definition's head binds {d}", .{ self.text(symbol), entry.params.len, defines.params.len }) catch return error.OutOfMemory;
            return null;
        }
        for (defines.params) |v| if (self.declared_names.contains(v.name)) {
            self.sink.add(self.file, v.start, "'{s}' names a declared symbol; a definition's head binds a fresh variable for each parameter", .{self.text(v)}) catch return error.OutOfMemory;
            return null;
        };
        // THE LONG FORM TAKES ONE NON-RECURSIVE CLAUSE. An EXPLICIT one, `f(<head>) = rhs` or
        // `f(<head>) iff rhs` with the head exactly on the left (under any `forall` and `->`
        // guards), owes nothing. An IMPLICIT one characterizes `f(<head>)` by a property and owes
        // `existence:` and `uniqueness:`, synthesized and checked as a block's are. Recursion owes
        // `termination:`, which only a block declares. Without these rules
        // `definition bad: not (bad = bad)` proves anything.
        var body = defines.clause;
        while (body.* == .quant and body.quant.q == .forall) body = body.quant.body;
        var guard: ?*const ast.Expr = null;
        var guarded_by_self = false;
        while (body.* == .binary and body.binary.op == .implies) {
            const g = body.binary.lhs;
            if (mentionsName(g, symbol.name)) guarded_by_self = true;
            guard = if (guard) |prev| blk: {
                const node = try ast.createExpr(self.arena, .parser);
                node.* = .{ .binary = .{ .op = .and_op, .tok = body.binary.tok, .lhs = prev, .rhs = g } };
                break :blk node;
            } else g;
            body = body.binary.rhs;
        }
        const states_head = switch (body.*) {
            .binary => |b| (b.op == .equal or b.op == .iff) and self.isDefinitionHead(b.lhs, symbol, defines.params),
            else => false,
        };
        if (!states_head and entry.is_pred) {
            self.sink.add(self.file, symbol.start, "a predicate is defined explicitly, `{s} iff …`", .{try self.headText(symbol, defines.params)}) catch return error.OutOfMemory;
            return null;
        }
        const recursive = guarded_by_self or if (states_head)
            mentionsName(body.binary.rhs, symbol.name)
        else
            try self.appliedBeyondHead(body, symbol, defines.params);
        if (recursive) {
            self.sink.add(self.file, symbol.start, "'{s}' appears in its own definition beyond the head; a recursive definition needs a definition block, which declares `termination:`", .{self.text(symbol)}) catch return error.OutOfMemory;
            return null;
        }
        if (states_head and (defines.existence != null or defines.uniqueness != null)) {
            self.sink.add(self.file, symbol.start, "'{s}' is defined explicitly, so it owes no `existence:` or `uniqueness:`", .{self.text(symbol)}) catch return error.OutOfMemory;
            return null;
        }
        if (!states_head) {
            if (defines.existence == null or defines.uniqueness == null) {
                self.sink.add(self.file, symbol.start, "the definition of '{s}' is IMPLICIT (its clause characterizes `{s}` rather than stating `{s} = …`), so it must declare both `existence:` and `uniqueness:` after its clause", .{ self.text(symbol), try self.headText(symbol, defines.params), try self.headText(symbol, defines.params) }) catch return error.OutOfMemory;
                return null;
            }
            if (entry.requires != null) for (entry.params, defines.params) |p, v| if (p.name.name != v.name) {
                self.sink.add(self.file, v.start, "'{s}' declares a `requires` guard over its parameter '{s}', so an implicit definition's head names it '{s}' too", .{ self.text(symbol), self.text(p.name), self.text(p.name) }) catch return error.OutOfMemory;
                return null;
            };
        }
        entry.defined = true;
        const binders = try self.arena.alloc(ast.Binder, defines.params.len);
        for (binders, entry.params, defines.params) |*b, p, v| b.* = .{ .name = v, .sort = p.sort, .guard = p.guard };
        if (!states_head) {
            const clause: Clause = .{ .body = body, .guard = guard, .explicit = false };
            const ob = self.determinacyObligations(symbol, binders, &.{clause}, entry.requires, entry.result) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
            self.stageObligationCitation(symbol, "existence", ob.existence, defines.existence.?) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
            self.stageObligationCitation(symbol, "uniqueness", ob.uniqueness, defines.uniqueness.?) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
        }
        return self.quantifyClause(symbol, binders, defines.clause) catch |e| switch (e) {
            error.OutOfMemory => error.OutOfMemory,
            else => null,
        };
    }

    /// Enforce the by/using vocabulary partition at parse time: `by` admits only
    /// kernel-primitive rule words, `using` only accelerant / engine-generation words.
    /// Classified BY TEXT (this is the parser — strcmp is legal here, and the parse-only
    /// tools use `init` without an interner so the token isn't stamped): a KERNEL word (the
    /// pure primitives) requires `by`; everything else — accelerants, `instantiation`,
    /// `model`, and any unknown word — requires `using`. An unknown word therefore surfaces
    /// as "cite with `using`" if written after `by`; if written after `using` it passes here
    /// and the "unsupported by the demand prover" diagnostic fires later.
    fn checkKeyword(self: *Parser, kw: ast.Step.Claim.Kind, rule: Token) ParseError!void {
        const want: ast.Step.Claim.Kind = if (isKernelRule(self.text(rule))) .by else .using;
        if (kw == want) return;
        return switch (want) {
            .by => self.fail("'{s}' is a kernel rule; cite it with `by`, not `using`", .{self.text(rule)}),
            .using => self.fail("'{s}' is an accelerant; cite it with `using`, not `by`", .{self.text(rule)}),
        };
    }

    /// For error messages: identifiers show their text, everything else its spelling.
    fn describe(self: *const Parser) []const u8 {
        return switch (self.tok.tag) {
            .identifier, .kebab_identifier, .at_label => self.text(self.tok),
            else => self.tok.tag.spelling(),
        };
    }

    fn isTopLevelKeyword(tag: Token.Tag) bool {
        return switch (tag) {
            .keyword_sort, .keyword_const, .keyword_macro, .keyword_oper, .keyword_pred, .keyword_fact, .keyword_axiom, .keyword_hole, .keyword_theorem, .keyword_theory, .keyword_forward, .keyword_model => true,
            else => false,
        };
    }

    /// THE LIBRARY HEADER RULE (`--library`, `.b4m` only). A library file's header is its
    /// INTERFACE: what it assumes (`axiom`, `hole`) and what it promises (`intheory`). All of
    /// it must be declared before any of it is used, so a reader learns both without reading a
    /// proof.
    ///
    /// The header admits `theory`, `intheory`, `axiom`, `hole`, `sort`, `oper`, `const`,
    /// `pred`, `macro` and `fact`. The first `theorem`, `lemma`, `exercise` or `model` ends
    /// it; after that, `intheory`, `axiom` and `hole` are errors. Vocabulary — sorts, opers,
    /// consts, preds, macros, `fact` aliases, further `theory` declarations — stays legal
    /// anywhere, since none of it adds an assumption or a promise.
    ///
    /// `fact` is header vocabulary rather than a trigger: an alias is "a local name for the
    /// same thing, not a copy", so it is the same kind of declaration as the `sort`/`oper`
    /// aliases it sits among (91 of 151 std files open with such a block).
    fn checkHeaderStructure(self: *Parser, decl: ast.Decl, loc: u32) void {
        const kind: []const u8 = switch (decl) {
            .theorem => |t| switch (t) {
                .local => @tagName(t.local.fact.visibility),
                .alias => return, // a `theorem X = ns.y` is a re-export; parsed as `fact`
            },
            .model => "model",
            .forward => "intheory",
            .axiom => |a| switch (a) {
                .local => "axiom",
                .alias => return,
            },
            .hole => "hole",
            else => return, // vocabulary: legal anywhere
        };
        // The three PROOF-CARRYING declarations end the header, plus `model` (which discharges
        // obligations). An `exercise` belongs here with `theorem` and `lemma` for the same
        // reason they do: it carries a proof, so it is part of the body a reader reaches AFTER
        // the interface, and it adds neither an assumption nor a promise to that interface.
        if (std.mem.eql(u8, kind, "theorem") or std.mem.eql(u8, kind, "lemma") or
            std.mem.eql(u8, kind, "exercise") or std.mem.eql(u8, kind, "model"))
        {
            self.past_header = true;
            return;
        }
        if (!self.past_header) return;
        self.sink.add(self.file, loc, "`{s}` after the first proof: a library file's header declares everything it assumes and promises before any of it is used — move this above the first theorem/lemma/model (--library only)", .{kind}) catch {
            self.intern_oom = true;
        };
    }

    pub fn parseFile(self: *Parser) Allocator.Error!ast.File {
        var decls: std.ArrayList(ast.Decl) = .empty;
        while (self.tok.tag != .eof) {
            const decl_loc = self.tok.start;
            self.parsing_name = null;
            const decl = self.parseDecl() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.Recover => {
                    if (self.parsing_name) |name| try self.abandoned.append(self.arena, name);
                    // a definition block that failed midway staged some of its clauses; they
                    // belong to no declaration now
                    self.pending.clearRetainingCapacity();
                    // skip to next top-level declaration keyword
                    while (self.tok.tag != .eof and !isTopLevelKeyword(self.tok.tag)) {
                        _ = self.advance();
                    }
                    continue;
                },
            };
            try self.registerDeclaredName(decl);
            try decls.append(self.arena, decl);
            if (self.library_structure) self.checkHeaderStructure(decl, decl_loc);
            // a definition block staged its clause axioms — emit them right after the
            // declaration they belong to, so source order is preserved.
            for (self.pending.items) |extra| try decls.append(self.arena, extra);
            self.pending.clearRetainingCapacity();
        }
        try self.resolveLongDefinitions(&decls);
        try self.rejectAliasCycles(decls.items);
        if (self.intern_oom) return error.OutOfMemory;
        // Dead imports are an ERROR, not a warning (`no-warnings-hard-errors`): an import
        // nothing cites is either a leftover or — the case that motivated this — a MISSPELLED
        // path that `check` would otherwise accept in silence.
        for (self.unused_imports.keys(), self.unused_imports.values()) |ns, pending| {
            const ip = self.interner orelse break;
            self.sink.add(self.file, pending.at, "theory '{s}' ({s}) is never used — cite it, or remove it if the path is wrong", .{ ip.stringBytes(ns), ip.stringBytes(pending.path) }) catch return error.OutOfMemory;
        }
        // Likewise a non-`fact` alias nothing mentions: local vocabulary nothing speaks. A
        // `fact` alias is exempt — it is a re-export, so being unused HERE is its normal state.
        for (self.unused_aliases.keys(), self.unused_aliases.values()) |nm, pending| {
            const ip = self.interner orelse break;
            // the aggregator exemption, applied order-independently
            if (self.fact_namespaces.contains(pending.from)) continue;
            self.sink.add(self.file, pending.at, "{s} alias '{s}' is never used — remove it, or import the theory that owns it where you need it", .{ pending.kind, ip.stringBytes(nm) }) catch return error.OutOfMemory;
        }
        return .{ .decls = try decls.toOwnedSlice(self.arena), .trivia = self.trivia.items, .abandoned = self.abandoned.items };
    }

    fn parseDecl(self: *Parser) ParseError!ast.Decl {
        switch (self.tok.tag) {
            .keyword_theory => {
                _ = self.advance();
                const ns = try self.expect(.identifier);
                _ = try self.expect(.import_arrow);
                const path = try self.expect(.string);
                // presumed dead until some qualifier names it (see `unused_imports`). A
                // re-import of a name already pending keeps the FIRST offset: the duplicate
                // is the redundant one.
                if (self.interner != null) {
                    const gop = try self.unused_imports.getOrPut(self.arena, ns.name);
                    if (!gop.found_existing) gop.value_ptr.* = .{ .at = ns.start, .path = path.name };
                }
                return .{ .import = .{ .ns = ns, .path = path } };
            },
            .keyword_forward => {
                _ = self.advance();
                return .{ .forward = .{ .name = try self.expect(.identifier) } };
            },
            .keyword_sort => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                // `sort N` root | `sort N = T` alias | `sort N = T where p` guarded.
                if (self.tok.tag != .equal) return .{ .sort = .{ .local = name } };
                _ = self.advance();
                const target = try self.expect(.identifier);
                if (self.tok.tag == .keyword_where) {
                    _ = self.advance();
                    // one or more qualifier predicates: `where p` | `where p and q and …`.
                    var guards: std.ArrayList(Token) = .empty;
                    while (true) {
                        try guards.append(self.arena, try self.expect(.identifier));
                        if (self.tok.tag == .keyword_and) {
                            _ = self.advance();
                            continue;
                        }
                        break;
                    }
                    return .{ .sort = .{ .guarded = .{ .name = name, .parent = target, .guards = try guards.toOwnedSlice(self.arena) } } };
                }
                try self.presumeAliasDead(name, "sort", target);
                return .{ .sort = .{ .alias = .{ .name = name, .target = target } } };
            },
            .keyword_const => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                if (try self.parseAliasTail()) |target| {
                    return .{ .constant = .{ .alias = .{ .name = name, .target = target } } };
                }
                _ = try self.expect(.colon);
                const sort = try self.expect(.identifier);
                // `const C: S:` opens a DEFINITION BLOCK, as a pred or oper does. Its own name is
                // declared before its clauses are read, so none of them takes it for a variable.
                // `const C: S = body` is the one-clause definition, its head not repeated.
                if (self.tok.tag == .equal) {
                    try self.declared_names.put(self.arena, name.name, {});
                    return .{ .constant = .{ .local = .{ .name = name, .sort = sort, .definition = try self.parseShortDefinition(name, &.{}, .name) } } };
                }
                if (self.tok.tag != .colon) return .{ .constant = .{ .local = .{ .name = name, .sort = sort } } };
                try self.declared_names.put(self.arena, name.name, {});
                const cwf = try self.parseDefinitionClauses(name, &.{}, null, sort, false);
                return .{ .constant = .{ .local = .{ .name = name, .sort = sort, .consistency = cwf.consistency, .determinacy = cwf.determinacy, .totality = cwf.totality, .definition = cwf.definition } } };
            },
            .keyword_macro => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                // optional `(params)` — a parameterized macro is a function-like macro
                // or predicate; no parens = a nullary term/prop abbreviation.
                const params = try self.parseMacroParams();
                _ = try self.expect(.equal);
                const value = try self.parseExpr();
                // A macro whose whole body is another symbol at the macro's own parameters, in order
                // (or, with no parameters, another symbol alone) expands to nothing of its own: it
                // is an alias, and an alias is citable and model-mappable where a macro is not.
                if (self.settings.strict_forms) {
                    if (forwardedSymbol(params, value)) |target| {
                        self.sink.add(self.file, name.start, "macro '{s}' only forwards '{s}'; write the alias `{s} {s} = {s}` (the keyword is that of what '{s}' is: `pred`, `oper` or `const`; --draft relaxes this)", .{
                            self.text(name), self.text(target), if (params.len == 0) "const" else "pred", self.text(name), self.text(target), self.text(target),
                        }) catch return error.OutOfMemory;
                    }
                }
                return .{ .macro = .{ .name = name, .params = params, .value = value } };
            },
            .keyword_oper => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                if (try self.parseAliasTail()) |target| {
                    return .{ .oper = .{ .alias = .{ .name = name, .target = target } } };
                }
                const params = try self.parseParams(false);
                // `=> Result`, not `: Result` — the colon is reserved for a DEFINITION
                // block (`oper f(a: T) => U:` followed by its defining clauses). `=>` is
                // already the lambda arrow (`fun k: Nat => body`), so it reads the same way:
                // takes these, gives that.
                _ = try self.expect(.fat_arrow);
                const result = try self.expect(.identifier);
                var requires: ?*const ast.Expr = null;
                if (self.tok.tag == .keyword_requires) {
                    _ = self.advance();
                    requires = try self.parseExpr();
                }
                // `oper f(a: T) => U = body` is the one-clause definition, its head not
                // repeated. After a `requires` the `=` would already belong to the guard, so a
                // guarded oper is defined by a block.
                if (self.tok.tag == .equal) return .{ .oper = .{ .local = .{ .name = name, .params = params, .result = result, .requires = requires, .definition = try self.parseShortDefinition(name, params, .call) } } };
                // `oper f(a: T) => U:` opens a DEFINITION BLOCK (see parseDefinitionClauses).
                const fwf: Wellformedness = if (self.tok.tag == .colon) try self.parseDefinitionClauses(name, params, requires, null, false) else .{};
                return .{ .oper = .{ .local = .{ .name = name, .params = params, .result = result, .requires = requires, .consistency = fwf.consistency, .determinacy = fwf.determinacy, .termination = fwf.termination, .totality = fwf.totality, .definition = fwf.definition } } };
            },
            .keyword_pred => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                if (try self.parseAliasTail()) |target| {
                    return .{ .pred = .{ .alias = .{ .name = name, .target = target } } };
                }
                const params = try self.parseParams(true);
                // `pred p(x: T):` opens a DEFINITION BLOCK — the declaration carries the
                // clauses that characterize it. Bare `pred p(x: T)` stays opaque.
                // `pred p(x: T) iff body` is the one-clause definition, its head not repeated.
                if (self.tok.tag == .keyword_iff) return .{ .pred = .{ .local = .{ .name = name, .params = params, .definition = try self.parseShortDefinition(name, params, .call) } } };
                // a `pred` carries no `requires`: it is total.
                const pwf: Wellformedness = if (self.tok.tag == .colon) try self.parseDefinitionClauses(name, params, null, null, true) else .{};
                // A `pred` cannot be implicitly defined — it is total (so existence is free)
                // and determined pointwise by any condition on it (so uniqueness is free), and
                // `parseWellformedness` rejects the obligations on an explicit block. So there
                // is no determinacy to carry here.
                return .{ .pred = .{ .local = .{ .name = name, .params = params, .consistency = pwf.consistency, .totality = pwf.totality, .definition = pwf.definition } } };
            },
            .keyword_fact => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                // ALIAS-ONLY: `fact X = ns.y`. A bare `fact X: formula` is refused, because a
                // LOCAL claim always has a kind — see ast.Decl.fact.
                if (try self.parseAliasTail()) |target| {
                    try self.noteFactNamespace(target.qualifier);
                    return .{ .fact = .{ .name = name, .target = target } };
                }
                return self.fail("a 'fact' is a re-export and must name a target: `fact <name> = <namespace>.<name>`. A local claim has a kind — use `axiom` for this theory's own primitive, `theorem` for a proved result, or `hole` (optionally `cites \"...\"`) for an unproved one", .{});
            },
            .keyword_axiom => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                // an `axiom X = ns.y` RE-EXPORT is now spelled `fact X = ns.y`: the kind of
                // an alias is the TARGET's property, which the alias cannot know and nothing
                // checked. See ast.Decl.fact.
                if (self.tok.tag == .equal) {
                    return self.fail("a re-export is spelled `fact`, not `axiom`: write `fact <name> = <namespace>.<name>`. The alias cannot know its target's kind, so restating it was redundant and went stale", .{});
                }
                // an optional `(params)` makes it an axiom-SCHEMA (a parametric assumption
                // family) — recorded as Fact.params; "schema" is a downstream reading.
                const params = try self.parseOptSchemaParams();
                // `cites` belongs on a HOLE, not an axiom: an axiom is a theory's own
                // primitive, while a borrowed result is assumed on someone else's authority
                // and must stay visible as a hole.
                if (self.tok.tag == .keyword_cites) {
                    return self.fail("'cites' belongs on a hole, not an axiom: an axiom is a theory's own primitive, while a result borrowed from a source is assumed on external authority — write it as a cited hole, which stays disclosed but passes a strict check", .{});
                }
                _ = try self.expect(.colon);
                const formula = try self.parseExpr();
                if (self.tok.tag == .keyword_proof) {
                    return self.fail("an axiom does not carry a proof; declare it as a theorem", .{});
                }
                return .{ .axiom = .{ .local = .{ .name = name, .formula = formula, .params = params } } };
            },
            .keyword_hole => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                const params = try self.parseOptSchemaParams();
                // an optional `cites "locator"` makes this a CITED hole: assumed on external
                // authority, reported but not a strict-mode failure. See ast.Decl.hole.
                const cites: ?Token = if (self.tok.tag == .keyword_cites) blk: {
                    _ = self.advance();
                    break :blk try self.expect(.string);
                } else null;
                _ = try self.expect(.colon);
                if (self.tok.tag == .keyword_proof) {
                    return self.fail("a hole is a placeholder and carries no proof; once you prove it, make it a theorem", .{});
                }
                return .{ .hole = .{ .local = .{ .name = name, .formula = try self.parseExpr(), .params = params, .cites = cites } } };
            },
            // `theorem`, `lemma` and `exercise` are the SAME declaration: identical syntax,
            // identical proof obligation, identical kernel treatment (all three intern as fact
            // kind `theorem`). Only `Fact.visibility` differs, which decides who may cite the
            // name and whether the proof is a root of demand.
            .keyword_theorem, .keyword_lemma, .keyword_exercise => {
                const visibility: ast.Visibility = switch (self.tok.tag) {
                    .keyword_theorem => .theorem,
                    .keyword_lemma => .lemma,
                    else => .exercise,
                };
                const kw: []const u8 = @tagName(visibility);
                _ = self.advance();
                const name = try self.expect(.identifier);
                self.parsing_name = name;
                // likewise `theorem X = ns.y` → `fact X = ns.y`.
                if (self.tok.tag == .equal) {
                    return self.fail("a re-export is spelled `fact`, not `{s}`: write `fact <name> = <namespace>.<name>`. The alias cannot know its target's kind, so restating it was redundant and went stale", .{kw});
                }
                // an optional `(params)` makes it a theorem-SCHEMA (proof re-checked per
                // instantiation) — recorded as Fact.params.
                const params = try self.parseOptSchemaParams();
                _ = try self.expect(.colon);
                const formula = try self.parseExpr();
                const proof = try self.expect(.keyword_proof);
                const steps = try self.parseSteps(.keyword_qed);
                const qed = try self.expect(.keyword_qed);
                return .{ .theorem = .{ .local = .{ .fact = .{ .name = name, .formula = formula, .params = params, .visibility = visibility }, .steps = steps, .qed = qed, .proof = proof } } };
            },
            .keyword_model => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                // no `= carrier [where guard]` header: the carrier is whatever the
                // source carrier maps to, and the guard is inferred from a predicated
                // target sort in the mappings.
                const m = try self.parseModelMappings();
                return .{ .model = .{ .name = name, .identifiers = m.identifiers, .obligations = m.obligations, .close = m.close } };
            },
            .identifier => if (self.atDefinitionDecl())
                return self.parseLongDefinition()
            else if (std.mem.eql(u8, self.text(self.tok), "define"))
                return self.fail("'define' is not a keyword; declare a transparent abbreviation with `macro`", .{})
            else
                return self.fail("expected a declaration, got '{s}'", .{self.describe()}),
            else => return self.fail("expected a declaration, got '{s}'", .{self.describe()}),
        }
    }

    /// The mapping lines of a `model` block. Forms:
    ///   `<source> : <target>`                — a symbol/sort interpretation (→ `identifiers`)
    ///   `<source> : <target>(f1, f2, …)`     — CONST→refined-sort: PARENS base-fact witnesses
    ///                                           (`refined_sort`; one fact per target-sort guard)
    ///   `<source> : <target> -| <closure>`   — OPER→refined-result: closure discharger
    ///                                           (`closed_operation`; single fact for now)
    ///   `<source> <- <localThm>`             — an axiom-obligation discharge (→ `obligations`)
    ///   `<model>@<source> <- <localThm>`     — the same, for an obligation of the source theory's
    ///                                           own model; `<source>` may itself be such a path
    /// A `<-` whose SOURCE is a definition block's symbol discharges its whole clause set
    /// arm-for-arm, and its TARGET must likewise be a definition block (see ModelTask).
    /// The PARENS/`- |` witness clauses are only valid on the `:` form (a symbol map); which of
    /// them is legal for a given symbol (const vs oper) is checked later, in ModelTask, where
    /// the symbol's KIND is resolved.
    fn parseModelMappings(self: *Parser) ParseError!struct { identifiers: []const ast.IdentMapping, obligations: []const ast.Mapping, close: Token } {
        _ = try self.expect(.l_brace);
        // the `:` symbol/sort interpretations and the `<-` obligation discharges go to
        // SEPARATE lists — they resolve against different tables (idents vs facts).
        var identifiers: std.ArrayList(ast.IdentMapping) = .empty;
        var obligations: std.ArrayList(ast.Mapping) = .empty;
        while (self.tok.tag != .r_brace) {
            var source = try self.expect(.identifier);
            var through: std.ArrayList(Token) = .empty;
            while (self.tok.tag == .at_path or self.tok.tag == .at_label) {
                try through.append(self.arena, source);
                const at = self.advance();
                source = .{ .tag = .identifier, .start = at.start + 1, .end = at.end, .name = at.name, .qualifier = at.qualifier };
            }
            const is_symbol = switch (self.tok.tag) {
                .colon => true,
                .obligation_arrow => false,
                else => return self.fail("expected ':' (symbol/sort map) or '<-' (axiom-obligation discharge)", .{}),
            };
            if (is_symbol and through.items.len != 0)
                return self.fail("a 'Model@axiom' names an obligation, so it is discharged with '<-', not mapped with ':'", .{});
            _ = self.advance();
            // an obligation may be discharged by a definition, named `definition(f)`
            const target = if (!is_symbol and self.atDefinitionRef()) try self.parseDefinitionRef() else try self.expect(.identifier);

            if (!is_symbol) {
                // OBLIGATION: `src <- localThm`.
                try obligations.append(self.arena, .{ .through = try through.toOwnedSlice(self.arena), .source = source, .target = target });
                continue;
            }

            // SYMBOL map: `src : target` optionally with a guard-discharger witness clause.
            const mapping: ast.Mapping = .{ .source = source, .target = target };
            const im: ast.IdentMapping = switch (self.tok.tag) {
                // CONST → refined sort: `target(f1, f2, …)` — one base fact per target-sort guard.
                .l_paren => blk: {
                    _ = self.advance();
                    var dischargers: std.ArrayList(Token) = .empty;
                    while (true) {
                        try dischargers.append(self.arena, try self.expect(.identifier));
                        if (self.tok.tag == .comma) {
                            _ = self.advance();
                            continue;
                        }
                        break;
                    }
                    _ = try self.expect(.r_paren);
                    break :blk .{ .refined_sort = .{ .mapping = mapping, .dischargers = try dischargers.toOwnedSlice(self.arena) } };
                },
                // OPER → refined result: `target -| closure1, closure2, …` (one closure fact
                // per guard predicate of the result's refined sort; comma list).
                .closure_turnstile => blk: {
                    _ = self.advance();
                    var closures: std.ArrayList(Token) = .empty;
                    while (true) {
                        try closures.append(self.arena, try self.expect(.identifier));
                        if (self.tok.tag == .comma) {
                            _ = self.advance();
                            continue;
                        }
                        break;
                    }
                    break :blk .{ .closed_operation = .{ .mapping = mapping, .closure_facts = try closures.toOwnedSlice(self.arena) } };
                },
                else => .{ .basic = mapping },
            };
            try identifiers.append(self.arena, im);
        }
        const close = try self.expect(.r_brace);
        return .{ .identifiers = try identifiers.toOwnedSlice(self.arena), .obligations = try obligations.toOwnedSlice(self.arena), .close = close };
    }

    /// The alias tail `= target`, if `=` follows the name — returns the target token, else
    /// null (a local decl). Guard-free: only a SORT alias admits `where`, handled inline in
    /// the sort branch (a guarded sort is a distinct `Sort.guarded`, not an alias).
    fn parseAliasTail(self: *Parser) ParseError!?Token {
        if (self.tok.tag != .equal) return null;
        _ = self.advance();
        return try self.expect(.identifier);
    }

    /// An OPTIONAL `(params)` schema-parameter list — non-null makes the axiom/theorem/hole a
    /// SCHEMA (a parametric template). Absent = a plain fact.
    fn parseOptSchemaParams(self: *Parser) ParseError!?[]const ast.SchemaParam {
        if (self.tok.tag != .l_paren) return null;
        return try self.parseSchemaParams();
    }

    /// `( ident: sort, ... )` — absent or `()` means ZERO-ary.
    /// The SHORT FORM of a one-clause definition, written on the declaration: `iff body` after
    /// a pred's parameters (`p(params) iff body`), `= body` after an oper's result sort
    /// (`f(params) = body`) or a const's sort (`C = body`). It declares no sections, so it
    /// cannot recurse, and its body binds nothing the parameters do not.
    fn parseShortDefinition(self: *Parser, name: Token, params: []const ast.Binder, head_shape: enum { call, name }) ParseError!ast.Definition {
        const op_tok = self.advance();
        const op: ast.Expr.BinOp = if (op_tok.tag == .keyword_iff) .iff else .equal;
        const body = try self.parseExpr();
        const head = try ast.createExpr(self.arena, .parser);
        switch (head_shape) {
            .name => head.* = .{ .name = name },
            .call => {
                const args = try self.arena.alloc(*const ast.Expr, params.len);
                for (params, args) |p, *arg| {
                    const node = try ast.createExpr(self.arena, .parser);
                    node.* = .{ .name = p.name };
                    arg.* = node;
                }
                head.* = .{ .call = .{ .callee = name, .args = args } };
            },
        }
        const clause = try self.binary(op, op_tok, head, body);
        // without an interner every name compares equal, and `check` always interns
        if (self.interner != null and !self.settings.surface_only) {
            if (mentionsName(body, name.name)) {
                self.sink.add(self.file, name.start, "'{s}' appears in its own definition; a recursive definition needs a block with `termination:`", .{self.text(name)}) catch return error.OutOfMemory;
                return error.Recover;
            }
            var vars: std.ArrayList(ast.Binder) = .empty;
            try self.collectClauseVars(body, &vars);
            for (vars.items) |v| {
                for (params) |p| {
                    if (p.name.name == v.name.name) break;
                } else {
                    self.sink.add(self.file, v.name.start, "'{s}' is neither a parameter of '{s}' nor declared above it", .{ self.text(v.name), self.text(name) }) catch return error.OutOfMemory;
                    return error.Recover;
                }
            }
            try self.stageDefinitionAxiom(name, params, clause, 0, false);
        }
        const written = try self.arena.alloc(ast.Definition.Clause, 1);
        written[0] = .{ .body = clause, .guard = null };
        return .{ .clauses = written, .sections = &.{}, .short = true };
    }

    /// A DEFINITION BLOCK's clauses, staged onto `pending` as synthetic `axiom` decls.
    /// Called with the `:` still current, after the `pred`/`oper` header is parsed.
    ///
    ///     pred isEvenPerm(g: Grp):
    ///       isEvenPerm(g) iff exists s: Seq; …
    ///
    ///     oper add(a: Nat, b: Nat) => Nat:
    ///       add(ZERO, b) = b;
    ///       add(succ(k), b) = succ(add(k, b))
    ///
    /// Each clause is written EXACTLY as the axiom it becomes, so the desugaring is a
    /// wrapping, not a translation: universally quantify over the declaration's params and
    /// emit. A clause's own free variables beyond the params (`k` in `add(succ(k), b)`) are
    /// quantified too — collected in first-appearance order so the binder list is a
    /// function of the text, never of a hash walk.
    ///
    /// An optional Erlang-style `when <guard>` makes the clause conditional: the emitted
    /// formula becomes `guard -> clause`. Guards do NOT establish precedence — every clause
    /// states its own condition in full, because axioms have no order (see
    /// design/definition-wellformedness.md).
    /// `requires` is the DECLARATION's guard (`oper log(x) => Real requires 0 < x`), distinct
    /// from a clause's `when` CONDITION — the first relativizes the existence obligation, the
    /// second is an antecedent on its own arm. A `pred` has no guard and passes null.
    fn parseDefinitionClauses(self: *Parser, name: Token, params: []const ast.Binder, requires: ?*const ast.Expr, constant_sort: ?Token, is_pred: bool) ParseError!Wellformedness {
        _ = try self.expect(.colon);
        // Each clause is kept (not just staged) so the PAIRS can be synthesized below: a
        // consistency obligation relates two clauses, which needs both their guards and both
        // their equations.
        var clauses: std.ArrayList(Clause) = .empty;
        var arm: usize = 0;
        while (true) {
            const clause = try self.parseExpr();
            var formula = clause;
            var guard: ?*const ast.Expr = null;
            if (self.tok.tag == .keyword_when) {
                const when_tok = self.tok;
                _ = self.advance();
                guard = try self.parseExpr();
                const node = try ast.createExpr(self.arena, .parser);
                node.* = .{ .binary = .{ .op = .implies, .tok = when_tok, .lhs = guard.?, .rhs = clause } };
                formula = node;
            }
            if (is_pred and self.interner != null and !self.settings.surface_only and !statesPred(clause, name.name)) {
                return self.fail("each arm of predicate '{s}' reads `{s}(…) iff …`; anything else is written as a `definition`", .{ self.text(name), self.text(name) });
            }
            try clauses.append(self.arena, .{ .body = clause, .guard = guard, .explicit = clauseIsExplicit(clause, name) });
            if (!self.settings.surface_only) try self.stageDefinitionAxiom(name, params, formula, arm, false);
            arm += 1;
            if (self.tok.tag != .semicolon) break;
            _ = self.advance();
        }
        // A const has no argument to descend on, so it cannot recurse. The mention is a bare name
        // rather than a call, which the recursion checks below do not see.
        if (constant_sort != null and self.interner != null and !self.settings.surface_only) for (clauses.items) |c| {
            if (c.explicit and mentionsBeyondHead(c, name.name))
                return self.fail("'{s}' appears in its own definition beyond the head; a const cannot recurse", .{self.text(name)});
        };
        // The clause list is TERMINATED by `.`, which separates it from the block's
        // WELL-FORMEDNESS declarations (`consistency:` today, `termination:` later). Without
        // the terminator a dropped `;` just ends the block, and the next clause reports as
        // "expected a declaration" at a line that looks fine — naming `;` or `.` here points
        // at the actual mistake.
        if (self.tok.tag != .dot) {
            return self.fail("expected ';' before the next clause or '.' to end the definition, got '{s}'", .{self.describe()});
        }
        _ = self.advance();
        var sections: std.ArrayList(ast.Definition.Section) = .empty;
        var wf = try self.parseWellformedness(name, params, clauses.items, requires, constant_sort, &sections);
        const written = try self.arena.alloc(ast.Definition.Clause, clauses.items.len);
        for (clauses.items, written) |c, *w| w.* = .{ .body = c.body, .guard = c.guard };
        wf.definition = .{ .clauses = written, .sections = sections.items };
        // One arm and nothing else to declare is the short form's job. A guarded arm, which the
        // short form cannot say, is a `definition`.
        if (is_pred and written.len == 1 and sections.items.len == 0 and self.interner != null and self.settings.strict_forms) {
            self.sink.add(self.file, name.start, "a one-arm predicate is written `pred {s}(…) iff …`; a block is for several arms or a recursive one (--draft relaxes this)", .{self.text(name)}) catch return error.OutOfMemory;
        }
        // The same for an oper or a const: one unguarded arm `f(params) = body` (`C = body`),
        // with no sections and no `requires`, is the short form's job.
        if (!is_pred and written.len == 1 and written[0].guard == null and sections.items.len == 0 and requires == null and
            self.interner != null and self.settings.strict_forms and headIsTheParameters(written[0].body, name, params))
        {
            if (constant_sort != null)
                self.sink.add(self.file, name.start, "a one-arm const is written `const {s}: … = …`; a block is for an implicit clause (--draft relaxes this)", .{self.text(name)}) catch return error.OutOfMemory
            else
                self.sink.add(self.file, name.start, "a one-arm operation is written `oper {s}(…) => … = …`; a block is for several arms, a recursive one, an implicit clause or a `requires` guard (--draft relaxes this)", .{self.text(name)}) catch return error.OutOfMemory;
        }
        return wf;
    }

    /// A definition block's WELL-FORMEDNESS declarations, after the clause list's `.`:
    ///
    ///     consistency: <name | _> [, <name | _>]…
    ///
    /// One entry per unordered clause PAIR in canonical (lexicographic) order — `(0,1)`,
    /// `(0,2)`, … `(1,2)`, … A NAME points that pair at a theorem the author wrote; `_` says
    /// discharge it with `definition_consistency`. Every position is written out even when
    /// automatic, so a reader sees how many pairs exist and a miscount is an error rather than
    /// a silent default. See design/definition-wellformedness.md.
    ///
    /// `consistency` is a plain identifier, not a keyword: nothing in the corpus uses the name,
    /// and a block attribute does not need to be reserved vocabulary.
    fn parseWellformedness(self: *Parser, name: Token, params: []const ast.Binder, clauses: []const Clause, requires: ?*const ast.Expr, constant_sort: ?Token, sections: *std.ArrayList(ast.Definition.Section)) ParseError!Wellformedness {
        const arms = clauses.len;
        var found: ?ast.Consistency = null;
        var ex_tok: ?Token = null;
        var un_tok: ?Token = null;
        // Is ANY clause implicit? One is enough: the block then characterizes its symbol by a
        // property, and owes existence + uniqueness for the clause set as a whole. A block
        // mixing the two kinds is rejected below — nothing in the corpus does it, and the
        // obligations for a mixed block are not defined.
        var implicit_arms: usize = 0;
        for (clauses) |c| if (!c.explicit) {
            implicit_arms += 1;
        };
        if (implicit_arms != 0 and implicit_arms != arms and !self.settings.surface_only) {
            return self.fail("definition '{s}' mixes explicit and implicit clauses ({d} of {d} are implicit) — an explicit clause rewrites its symbol, an implicit one characterizes it, and a block must be one or the other", .{ self.text(name), implicit_arms, arms });
        }
        const is_implicit = implicit_arms != 0;

        // THE WELL-FORMEDNESS SECTIONS, in ANY ORDER. One dispatch loop rather than four
        // sequential `while`s: those only matched at their own position, so `termination:`
        // written before `totality:` was a parse error with a diagnostic that named the wrong
        // thing ("expected a declaration, got 'totality'"). Nothing about the sections is
        // ordered — each is an independent obligation — so the grammar should not impose one.
        //
        // Each arm parses ONLY. Everything that validates or synthesizes runs after the loop,
        // because a check may need a section the loop has not reached yet (`totality:` is owed
        // or unowed depending on the arms, and `termination:` entries are matched against them).
        var tot_theory: ?Token = null;
        var tot_theorem: ?Token = null;
        var term_theory: ?Token = null;
        var term_entries: std.ArrayList(?ast.Termination.Pair) = .empty;
        var saw_termination = false;
        while (self.tok.tag == .identifier) {
            const keyword = self.tok;
            const section = self.text(self.tok);
            if (std.mem.eql(u8, section, "consistency")) {
                _ = self.advance();
                // `consistency(<theory>):` — the theory whose VACUITY SCHEMA a `_` entry's staged
                // proof cites. Optional, because a file owning its own constructors needs none.
                //
                // It exists because the alternative is to SNIFF it: `constructorTheory` reads the
                // theory off whether the author happened to qualify a clause token, so
                // `nrep(a, peano.ZERO)` found `peano` while the same definition written through
                // local aliases (`nrep(a, ZERO)`) found nothing and staged a proof that could not
                // cite the schema. Same mathematics, different behaviour by spelling — the naming
                // coupling [[accelerator-naming-couplings]] forbids. Stating it is the fix.
                var selector: ?Token = null;
                if (self.tok.tag == .l_paren) {
                    _ = self.advance();
                    selector = try self.expect(.identifier);
                    _ = try self.expect(.r_paren);
                }
                _ = try self.expect(.colon);
                var entries: std.ArrayList(?Token) = .empty;
                while (true) {
                    if (self.tok.tag == .identifier and std.mem.eql(u8, self.text(self.tok), "_")) {
                        _ = self.advance();
                        try entries.append(self.arena, null);
                    } else {
                        try entries.append(self.arena, try self.expect(.identifier));
                    }
                    if (self.tok.tag != .comma) break;
                    _ = self.advance();
                }
                try sections.append(self.arena, .{ .keyword = keyword, .theory = selector, .body = .{ .consistency = try self.arena.dupe(?Token, entries.items) } });
                if (self.settings.surface_only) continue;
                const want = arms * (arms - 1) / 2;
                if (entries.items.len != want) {
                    return self.fail("`consistency:` needs one entry per clause pair — {d} clause(s) make {d} pair(s), got {d}", .{ arms, want, entries.items.len });
                }
                if (found != null) return self.fail("a definition block declares `consistency:` at most once", .{});
                if (!clauses[0].explicit) return self.fail("definition '{s}' is IMPLICIT, so it does not owe `consistency:` — its `existence:` obligation already asks for one value satisfying every arm at once, which arms that disagree cannot have", .{self.text(name)});
                const list = try entries.toOwnedSlice(self.arena);
                const obligations = try self.synthesizeObligations(name, params, clauses, requires);
                // A `_` entry has no theorem of the author's, so STAGE one: named by the pair's
                // mangle, stating the synthesized obligation, proved by the one tactic step. That
                // makes the entry real — `ParseTask` racks a ProveTask for any staged theorem with
                // no params, so the obligation is actually DISCHARGED rather than just declared.
                // A NAMED entry stages nothing; its own theorem is checked against the obligation.
                for (list, 0..) |entry, p| {
                    if (p >= obligations.len) break;
                    if (entry) |named| {
                        // A NAMED entry stages a citation of the author's theorem under the pair's
                        // mangle, so the theorem is DEMANDED (proved even as a `lemma`) and its shape
                        // checked by the citation, as for every other named section.
                        const ip = self.interner orelse continue;
                        const pair = (ast.Consistency{ .arms = arms, .entries = &.{} }).pairAt(p);
                        var mangled = name;
                        mangled.name = ip.consistencyPairName(self.arena, self.text(name), pair.i, pair.j) catch {
                            self.intern_oom = true;
                            continue;
                        };
                        try self.stageCitation(mangled, obligations[p], named);
                        continue;
                    }
                    // The DECLARED selector wins; `constructorTheory`'s sniff is the fallback so
                    // existing qualified-pattern blocks keep working unchanged.
                    try self.stageConsistencyTheorem(name, obligations[p], p, arms, selector orelse constructorTheory(clauses, name));
                }
                found = .{ .arms = arms, .entries = list, .obligations = obligations };
            } else if (std.mem.eql(u8, section, "totality")) {
                // ONE entry, because coverage is a single statement about the whole block rather
                // than something per arm or per pair.
                if (tot_theorem != null) return self.fail("a definition block declares `totality:` at most once", .{});
                _ = self.advance();
                if (self.tok.tag == .l_paren) {
                    _ = self.advance();
                    tot_theory = try self.expect(.identifier);
                    _ = try self.expect(.r_paren);
                }
                _ = try self.expect(.colon);
                tot_theorem = try self.expect(.identifier);
                try sections.append(self.arena, .{ .keyword = keyword, .theory = tot_theory, .body = .{ .totality = tot_theorem.? } });
            } else if (std.mem.eql(u8, section, "termination")) {
                // positional over the ARMS: `_` marks a terminating arm, a `{thm, pred}` pair marks
                // a recursive one and names the theorem the author proves plus the predicate the
                // checker generates.
                if (saw_termination) return self.fail("a definition block declares `termination:` at most once", .{});
                saw_termination = true;
                _ = self.advance();
                if (self.tok.tag == .l_paren) {
                    _ = self.advance();
                    term_theory = try self.expect(.identifier);
                    _ = try self.expect(.r_paren);
                }
                _ = try self.expect(.colon);
                while (true) {
                    if (self.tok.tag == .identifier and std.mem.eql(u8, self.text(self.tok), "_")) {
                        _ = self.advance();
                        try term_entries.append(self.arena, null);
                    } else {
                        _ = try self.expect(.l_brace);
                        const thm = try self.expect(.identifier);
                        _ = try self.expect(.comma);
                        const prd = try self.expect(.identifier);
                        _ = try self.expect(.r_brace);
                        try term_entries.append(self.arena, .{ .theorem = thm, .predicate = prd });
                    }
                    if (self.tok.tag != .comma) break;
                    _ = self.advance();
                }
                try sections.append(self.arena, .{ .keyword = keyword, .theory = term_theory, .body = .{ .termination = try self.arena.dupe(?ast.Termination.Pair, term_entries.items) } });
                if (term_entries.items.len != arms and !self.settings.surface_only) {
                    return self.fail("`termination:` needs one entry per clause — {d} clause(s), got {d}", .{ arms, term_entries.items.len });
                }
            } else if (std.mem.eql(u8, section, "existence") or std.mem.eql(u8, section, "uniqueness")) {
                // The IMPLICIT case's pair. Both required, in either order, each once.
                const is_ex = std.mem.eql(u8, section, "existence");
                _ = self.advance();
                _ = try self.expect(.colon);
                const thm = try self.expect(.identifier);
                try sections.append(self.arena, .{ .keyword = keyword, .body = if (is_ex) .{ .existence = thm } else .{ .uniqueness = thm } });
                if (is_ex) {
                    if (ex_tok != null) return self.fail("a definition block declares `existence:` at most once", .{});
                    ex_tok = thm;
                } else {
                    if (un_tok != null) return self.fail("a definition block declares `uniqueness:` at most once", .{});
                    un_tok = thm;
                }
                if (self.tok.tag == .comma) _ = self.advance();
            } else {
                break; // not a section keyword: the block's declarations are done
            }
        }

        if (self.settings.surface_only) return .{};

        // Each entry must MATCH its arm: `_` only where the arm does not recurse, a
        // `{thm, pred}` pair only where it does. Positional declarations drift silently
        // otherwise — an author who reorders the clauses would leave the recursive arm
        // unchecked and the obligation stated about a terminating one.
        var term_obligations: std.ArrayList(?*const ast.Expr) = .empty;
        if (saw_termination and self.interner != null) {
            var recs: std.ArrayList(usize) = .empty;
            for (term_entries.items, clauses, 0..) |entry, c, i| {
                const rhs = clauseRhs(c.body);
                var calls: std.ArrayList(ast.Expr.Call) = .empty;
                if (rhs) |r| try collectRecursiveCalls(self.arena, r, name, &calls);
                const recurses = calls.items.len != 0;
                if (recurses and entry == null) {
                    return self.fail("`termination:` entry {d} is `_`, but clause {d} of '{s}' RECURSES — a recursive arm needs `{{theorem, predicate}}`", .{ i + 1, i, self.text(name) });
                }
                if (!recurses and entry != null) {
                    return self.fail("`termination:` entry {d} names a theorem, but clause {d} of '{s}' does not recurse — a terminating arm takes `_`", .{ i + 1, i, self.text(name) });
                }
                if (entry) |pair| {
                    // TWO OR MORE recursive arms share ONE grounded predicate, since a call
                    // from one may land in another
                    if (recs.items.len != 0) {
                        const first = term_entries.items[recs.items[0]].?;
                        if (first.predicate.name != pair.predicate.name) {
                            return self.fail("`termination:` entries {d} and {d} name different predicates, but '{s}' has several recursive arms, which share ONE grounded predicate (a call from one arm may land in another) — name the same predicate in every entry", .{ recs.items[0] + 1, i + 1, self.text(name) });
                        }
                    }
                    try recs.append(self.arena, i);
                }
            }
            const shared_slots: ?[]const usize = if (recs.items.len >= 2)
                try self.sharedControllingSlots(name, params, clauses, recs.items)
            else
                null;
            if (shared_slots) |slots| {
                const pred = term_entries.items[recs.items[0]].?.predicate;
                try self.stageSharedGroundedPredicate(name, params, clauses, recs.items, slots, pred);
            }
            for (term_entries.items, 0..) |entry, i| {
                const pair = entry orelse {
                    try term_obligations.append(self.arena, null);
                    continue;
                };
                if (shared_slots == null) try self.stageGroundedPredicate(name, params, clauses, i, pair.predicate);
                const ob = try self.terminationObligation(name, params, clauses, i, pair.predicate, shared_slots);
                try term_obligations.append(self.arena, ob);
                const which = try std.fmt.allocPrint(self.arena, "termination{{{d}}}", .{i});
                if (ob) |o| try self.stageObligationCitation(name, which, o, pair.theorem);
            }
        }

        // An IMPLICIT block characterizes its symbol by a property it satisfies rather than
        // rewriting it away, so the clause silently asserts that such a value EXISTS and that
        // the property pins it DOWN. Both must be discharged, or the block is an assumption
        // wearing a definition's clothes: a clause characterizing a value that cannot exist
        // derives `ZERO = ONE`.
        // WITHOUT AN INTERNER none of the checks below can run: name identity is what they are
        // made of, and `fmt`/`query` parse with `.init` rather than `.initInterning`, so
        // every `StrId` is `.none` and every name compares EQUAL to every other. That made
        // `collectRecursiveCalls` read every call as a self-call, so `query uses` reported valid
        // declarations as malformed recursions while `check` on the same file was green.
        //
        // Skipping is right rather than a workaround: these are the CHECKER's soundness
        // obligations, and a formatter or a usage query has no business enforcing them. `check`
        // always interns.
        if (self.interner == null) {
            // CARRY THE NAMES, SKIP THE OBLIGATIONS. What this early return exists to skip is
            // the soundness checking below and the SYNTHESIZED obligation statements, which
            // need interning. The author's declared theorem NAMES are plain syntax, already
            // parsed into `ex_tok`/`un_tok`/`term_entries`/`totality` — and a usage query needs
            // them, because a definition block citing its obligation theorems is the only
            // citation of those facts anywhere. Dropping them made `query cites` report 37 of
            // std's load-bearing facts as uncited.
            return .{
                .consistency = found,
                .determinacy = if (ex_tok != null and un_tok != null)
                    .{ .existence = ex_tok.?, .uniqueness = un_tok.? }
                else
                    null,
                .termination = if (saw_termination)
                    .{ .theory = term_theory, .entries = try term_entries.toOwnedSlice(self.arena) }
                else
                    null,
                .totality = if (tot_theorem) |thm|
                    .{ .theory = tot_theory, .theorem = thm }
                else
                    null,
            };
        }

        if (is_implicit) {
            if (ex_tok == null or un_tok == null) {
                return self.fail("definition '{s}' is IMPLICIT (its clause characterizes '{s}' rather than rewriting it) and must declare both `existence:` and `uniqueness:` after the clause list's `.`", .{ self.text(name), self.text(name) });
            }
        } else if (ex_tok != null or un_tok != null) {
            return self.fail("definition '{s}' is EXPLICIT (its clause rewrites '{s}' away), so `existence:`/`uniqueness:` do not apply — an explicit definition is eliminable and owes only `consistency:` across its clause pairs", .{ self.text(name), self.text(name) });
        }
        // Does this block RECURSE? A recursive one MUST declare `termination:`. Without it
        // nothing checks the recursion reaches a base case, and the author derives a
        // contradiction in six steps — measured, strict-green before this was enforced:
        //
        //     axiom sNoFixedPoint: forall a: N; s(a) != a
        //     oper g(n: N) => N:
        //       g(n) = s(g(n)).
        //     theorem absurd: Z != Z        // the clause at Z, plus sNoFixedPoint at g(Z)
        //
        // `g` asserts a value equal to its own successor, which no `N` has, so the clause is
        // inconsistent and everything follows. Requiring the declaration rejects `g` where it
        // is written, and the obligation the declaration names is what rules the recursion
        // sound.
        //
        // ENFORCED as of the `segment` migration (2026-11-25), which converted the last of the
        // 72 recursive `std` blocks. This and the l-value rule below were staged off together
        // while that ran; both are live now.
        var any_recursive = false;
        var rec_arm: usize = 0;
        for (clauses, 0..) |c, ci| {
            const rhs = clauseRhs(c.body) orelse continue;
            var calls: std.ArrayList(ast.Expr.Call) = .empty;
            collectRecursiveCalls(self.arena, rhs, name, &calls) catch return error.OutOfMemory;
            if (calls.items.len != 0) {
                if (!any_recursive) rec_arm = ci;
                any_recursive = true;
            }
        }
        if (any_recursive and !saw_termination) {
            return self.fail("definition '{s}' is RECURSIVE (a clause calls '{s}' on its right-hand side) and must declare `termination(<theory>): …` after the clause list's `.` — one entry per clause, `_` for a terminating arm and `{{theorem, predicate}}` for a recursive one. Without it nothing checks the recursion reaches a base case, and a definition like `g(n) = s(g(n))` is inconsistent", .{ self.text(name), self.text(name) });
        }
        if (saw_termination and !any_recursive) {
            return self.fail("definition '{s}' is not recursive, so `termination:` does not apply", .{self.text(name)});
        }
        if (any_recursive) {
            // ONE IMPLICIT ARM BANS RECURSION IN THE WHOLE BLOCK (user ruling 2026-11-24).
            // An implicit clause characterizes the value by a property rather than constructing
            // it, so a recursive one characterizes it by a property mentioning itself — with no
            // call sites to transcribe into a grounding predicate and nothing to ground the
            // recursion. There is no obligation to state, which is why this is a prohibition
            // rather than a gap.
            //
            // The ban is on the BLOCK, not on the implicit arm: an implicit arm anywhere means
            // the symbol is not eliminable, so no arm's recursion can be grounded, however the
            // recursive arms themselves are written. Tested per clause rather than deduced from
            // the all-explicit-or-all-implicit mixing check above — that check makes this
            // equivalent today, and this rule should not silently weaken if it ever relaxes.
            //
            // FREE: zero violations in `std` (the accessor-nested l-values like
            // `coeff(monomial(a, k), k) = a` are implicit but not recursive, which the RHS-only
            // `collectRecursiveCalls` already distinguishes).
            for (clauses) |c| {
                if (c.explicit) continue;
                return self.fail("definition '{s}' has an IMPLICIT clause (its left side does not rewrite '{s}' away) and the block is RECURSIVE — an implicit clause characterizes its value by a property, so the symbol is not eliminable and no arm's recursion can be grounded. Write every clause explicitly, or characterize the value without self-reference", .{ self.text(name), self.text(name) });
            }
            // THE L-VALUE RULE (user ruling 2026-11-24): every argument of every arm is a bare
            // parameter, or a term with NO FREE VARIABLES. One test, not two cases — a closed
            // term (`ZERO`, `succ(ZERO)`) is a value the generated predicate can compare a
            // descent against; `succ(m)` is a DESTRUCTURING that puts the descent on the left,
            // where the generator cannot read it. The RHS is unrestricted: whatever descent the
            // author wants lives there, and that is where the call sites are collected from.
            //
            // `argumentIsLegalLValue` asks `collectClauseVars` whether an argument has free
            // variables, which resolves a name against `declared_names` rather than reading
            // its case — so a lower-case constant in a base arm (`f(zed) = zed`,
            // `multiple(intZero, r)`) is a symbol. The rule itself is enforced below the rename
            // check.
            //
            // A clause's l-value argument that RENAMES a declared parameter silently corrupts
            // the generated predicate and opens a VACUOUS DISCHARGE of the termination
            // obligation. Measured, not theorised:
            //
            //   `f(j, ZERO)` against params `(i, k)` makes slot 0 read as a closed PATTERN, so
            //   the generator emits a base branch `i = j`, which the obligation restates at the
            //   parameters as `j = j`. TRUE, so the disjunct fires unconditionally, the
            //   predicate holds everywhere, and `[by reflexivity]` plus `tautology` discharges
            //   the obligation with NO INDUCTION AT ALL. That is exactly the vacuous route
            //   design/definition-wellformedness.md's soundness argument had searched for and not
            //   found.
            //
            // DETECTED VIA THE RECURSIVE ARM, which is the one clause whose argument names are
            // pinned: its l-value must be `f(<params>)` by the l-value rule, so any bare name
            // there that is not the slot's parameter IS a rename. A terminating arm's rename is
            // caught by the l-value rule below, which tells a constant from a variable through
            // `declared_names`; the narrowsSlot hardening is the second line of defence.
            if (clauses.len != 0) {
                const rec_app = findApplication(clauses[rec_arm].body, name);
                if (rec_app) |app| for (app.args, 0..) |arg, pos| {
                    if (arg.* != .name) continue;
                    if (pos >= params.len) continue;
                    if (arg.name.name == params[pos].name.name) continue;
                    const ip = self.interner orelse continue;
                    return self.fail("definition '{s}' is RECURSIVE and its recursive clause writes argument {d} as '{s}' where the declaration names that parameter '{s}' — a recursive block's clauses must use the declared parameter names, because the termination check reads each base pattern by slot and a rename makes the generated predicate's base branch reflexive (provable by reflexivity, so the obligation would be vacuous)", .{ self.text(name), pos + 1, ip.stringBytes(arg.name.name), ip.stringBytes(params[pos].name.name) });
                };
            }
            // The l-value rule also closes the base-arm rename: a bare name that is neither a
            // parameter nor a declared symbol is a free variable, so it is a rename of the
            // slot's parameter, and is reported as one.
            for (clauses) |c| {
                const app = findApplication(c.body, name) orelse continue;
                for (app.args, 0..) |arg, pos| {
                    if (self.argumentIsLegalLValue(arg, params)) continue;
                    if (arg.* == .name and pos < params.len) if (self.interner) |ip| {
                        return self.fail("definition '{s}' is RECURSIVE and a clause writes argument {d} as '{s}' where the declaration names that parameter '{s}' — a recursive block's clauses must use the declared parameter names, because the termination check reads each base pattern by slot and a rename makes the generated predicate's base branch reflexive (provable by reflexivity, so the obligation would be vacuous)", .{ self.text(name), pos + 1, ip.stringBytes(arg.name.name), ip.stringBytes(params[pos].name.name) });
                    };
                    return self.fail("definition '{s}' is RECURSIVE, so every argument on the left of every clause must be a parameter or a term with no free variables — this one destructures, which puts the descent where the termination check cannot read it. Write the pattern's descent on the RIGHT instead", .{self.text(name)});
                }
            }
        }

        // THE COVERAGE DEMAND. A multi-arm EXPLICIT block must either cover propositionally or
        // name a theorem. Implicit blocks are exempt: they characterize a value by a property
        // rather than by cases, so there are no arms to cover with — their obligations are
        // `existence:`/`uniqueness:`.
        var totality: ?ast.Totality = null;
        if (arms > 1 and clauses[0].explicit) {
            var conds: std.ArrayList(*const ast.Expr) = .empty;
            var all_conditioned = true;
            for (clauses) |c| {
                const cond = try self.coverageConditionOf(name, params, c);
                if (cond) |x| try conds.append(self.arena, x) else {
                    // an UNCONDITIONAL arm applies everywhere, so the block trivially covers.
                    all_conditioned = false;
                    break;
                }
            }
            if (all_conditioned and !conditionsCoverPropositionally(self.arena, conds.items)) {
                // REQUIRED. A block whose arms do not provably cover its domain must name the
                // proof that they do — otherwise it may leave the symbol UNDETERMINED
                // somewhere, which is what a definition exists to rule out and an axiom exists
                // to disclose. `monus`'s missing floor clause hid exactly there: its two arms
                // never overlapped, so every `consistency:` pair was vacuous while `i < j`
                // matched neither — undetermined precisely where the flooring was the point.
                //
                // Only blocks autodetection DECLINES reach here; 56 of the corpus's 62
                // applicable blocks are a base pattern beside its exact negation and owe
                // nothing.
                const thm = tot_theorem orelse return self.fail("definition '{s}' has {d} arms whose conditions do not provably cover its domain, so it may leave the symbol UNDETERMINED somewhere — declare `totality(<theory>): <theorem>` naming the proof that they do cover, or widen an arm's condition", .{ self.text(name), arms });
                totality = .{
                    .theory = tot_theory,
                    .theorem = thm,
                    .obligation = try self.coverageObligation(name, params, conds.items, requires),
                };
                try self.stageObligationCitation(name, "totality", totality.?.obligation.?, thm);
            } else if (tot_theorem) |thm| {
                _ = thm;
                return self.fail("definition '{s}' already covers its domain by propositional logic (its arms' conditions are exhaustive), so `totality:` declares an obligation it does not owe", .{self.text(name)});
            }
        } else if (tot_theorem != null) {
            return self.fail("definition '{s}' does not need `totality:` — coverage is a statement about MULTIPLE explicit arms, and this block has {d} arm(s)", .{ self.text(name), arms });
        }

        // THE AGREEMENT DEMAND, the dual of the coverage demand. Two explicit arms whose
        // conditions may hold at once must agree there, or one value is two and the block proves
        // `A = B`. A pair is excused only when its conditions are disjoint by propositional logic
        // alone; any other pair is owed, so the block must declare `consistency:`.
        if (arms > 1 and clauses[0].explicit and found == null) {
            var conds = try self.arena.alloc(?*const ast.Expr, arms);
            for (clauses, 0..) |c, k| conds[k] = try self.coverageConditionOf(name, params, c);
            for (0..arms) |i| for (i + 1..arms) |j| {
                const overlap = if (conds[i] == null or conds[j] == null) true else conditionsMayOverlap(self.arena, conds[i].?, conds[j].?);
                if (overlap) {
                    self.sink.add(self.file, name.start, "definition '{s}' has arms {d} and {d} whose conditions may hold at once, so they must agree there — declare `consistency(<theory>):` with one entry per clause pair (`_` for a pair `definition_consistency` closes)", .{ self.text(name), i, j }) catch return error.OutOfMemory;
                    return error.Recover;
                }
            };
        }

        const determ: ?ast.Determinacy = if (ex_tok != null and un_tok != null) blk: {
            // SYNTHESIZE what each obligation must state, then STAGE a theorem stating it and
            // proved by citing the fact the author named. That is what checks the form: a
            // named fact of the wrong shape fails the citation (with both formulas printed),
            // and one that is merely assumed stays visible to `--axioms` rather than hiding
            // behind a `— DEFINITION` line.
            var ob: ?Obligations = null;
            if (is_implicit) {
                ob = try self.determinacyObligations(name, params, clauses, requires, constant_sort);
                try self.stageObligationCitation(name, "existence", ob.?.existence, ex_tok.?);
                try self.stageObligationCitation(name, "uniqueness", ob.?.uniqueness, un_tok.?);
            }
            break :blk .{
                .existence = ex_tok.?,
                .uniqueness = un_tok.?,
                .existence_obligation = if (ob) |o| o.existence else null,
                .uniqueness_obligation = if (ob) |o| o.uniqueness else null,
            };
        } else null;
        const term: ?ast.Termination = if (saw_termination)
            .{
                .theory = term_theory,
                .entries = try term_entries.toOwnedSlice(self.arena),
                .obligations = try term_obligations.toOwnedSlice(self.arena),
            }
        else
            null;
        return .{ .consistency = found, .determinacy = determ, .termination = term, .totality = totality };
    }

    /// Wrap one clause in `forall` over the declaration's params plus any extra free
    /// variables it mentions, and stage it as an axiom.
    fn stageDefinitionAxiom(self: *Parser, name: Token, params: []const ast.Binder, clause: *const ast.Expr, arm: usize, generated: bool) ParseError!void {
        const formula = try self.quantifyClause(name, params, clause);
        // The emitted axiom's name is MANGLED — it cannot be the declaration's own, which
        // already names the pred/oper (that collision is what `definition{…}` avoids). The
        // mangling is DETERMINISTIC in (symbol, arm), so `[by definition(N) f]` finds the
        // fact by re-mangling rather than searching, and `{}` cannot occur in a parsed
        // identifier, so a mangled name can never collide with a user's. `--axioms` reads
        // the marker to disclose a definition differently from a genuine assumption.
        var mangled = name;
        if (self.interner) |ip| {
            mangled.name = ip.definitionClauseName(self.arena, self.text(name), arm) catch {
                self.intern_oom = true;
                return;
            };
        }
        try self.pending.append(self.arena, .{ .axiom = .{ .local = .{ .name = mangled, .formula = formula, .generated = generated } } });
    }

    /// `clause` closed over `params` (at their declared sorts, those it mentions) and any other
    /// free variable it names (sort inferred): the formula a definition clause states.
    fn quantifyClause(self: *Parser, name: Token, params: []const ast.Binder, clause: *const ast.Expr) ParseError!*const ast.Expr {
        // The clause's free lower-case names, in FIRST-APPEARANCE order (a function of the
        // text, never of a traversal accident). A declared param among them is quantified at
        // its declared sort — a param the clause does not mention is NOT quantified (the axiom
        // is the clause exactly as written, `forall s; cycle(s, ZERO) = id`, with no vacuous
        // `forall k` for a citer to peel). Any other name (`k` in `add(s(k), b) = s(add(k, b))`)
        // is quantified with NO sort (`inferred`): the parser cannot know whether a lower-case
        // name is a clause variable or a global the file declares (`identityFn`), nor which sort
        // a variable has; the elaborator settles both from the declarations (ast.Binder.inferred).
        var mentioned: std.ArrayList(ast.Binder) = .empty;
        try self.collectClauseVars(clause, &mentioned);
        var binders: std.ArrayList(ast.Binder) = .empty;
        for (params) |p| for (mentioned.items) |m| if (m.name.name == p.name.name) {
            try binders.append(self.arena, p);
            break;
        };
        for (mentioned.items) |m| {
            var is_param = false;
            for (params) |p| if (p.name.name == m.name.name) {
                is_param = true;
                break;
            };
            if (!is_param) try binders.append(self.arena, m);
        }
        // NESTED single-binder quantifiers (innermost = last binder): a quantifier node shares
        // ONE sort across its binders, so `oper cycle(s: Points, k: Nat)` must not become
        // `forall s, k: Points`; and an inferred binder is settled per node.
        var formula = clause;
        var i = binders.items.len;
        while (i > 0) {
            i -= 1;
            const one = try self.arena.alloc(ast.Binder, 1);
            one[0] = binders.items[i];
            const node = try ast.createExpr(self.arena, .parser);
            node.* = .{ .quant = .{ .q = .forall, .tok = name, .binders = one, .body = formula } };
            formula = node;
        }
        return formula;
    }

    /// Append every `.name` leaf of `e` that is not already bound (by an inner quantifier or
    /// an earlier find) to `out` as an INFERRED binder (no sort; the elaborator decides
    /// global-vs-variable and the variable's sort). A qualified name or one this file
    /// declares is a global; case plays no part.
    fn collectClauseVars(self: *Parser, e: *const ast.Expr, out: *std.ArrayList(ast.Binder)) ParseError!void {
        switch (e.*) {
            .name => |t| {
                if (t.qualifier != InternPool.StrId.none) return; // qualified: a global
                // A name this file declared is a symbol. An imported one cannot appear bare (it
                // needs a qualifier or an alias, which is a declaration), so what remains is a
                // clause variable.
                if (self.declared_names.contains(t.name)) return;
                for (out.items) |b| if (b.name.name == t.name) return; // already bound
                try out.append(self.arena, .{ .name = t, .sort = t, .inferred = true });
            },
            .call => |c| for (c.args) |a| try self.collectClauseVars(a, out),
            .binary => |b| {
                try self.collectClauseVars(b.lhs, out);
                try self.collectClauseVars(b.rhs, out);
            },
            .not => |n| try self.collectClauseVars(n.operand, out),
            // A QUANTIFIER BINDS ITS OWN, so collect only its body's OTHER frees. Recurse with
            // the binders masked: appended to `out` for the descent, then truncated away, so a
            // name the quantifier binds is "already bound" and skipped while a genuinely free
            // one below it is still caught. (Descending without masking collected the
            // quantifier's binder as a clause variable of the enclosing definition, and the
            // elaborator then tried to infer a sort for an already-bound name — reporting
            // `cannot infer the sort of 'w'` for a binder that spells its sort right there.)
            .quant => |q| try self.collectClauseVarsUnder(q.binders, q.body, out),
            .lambda => |l| try self.collectClauseVarsUnder(l.binders, l.body, out),
        }
    }

    /// `collectClauseVars` on `body` with `binders` treated as already bound.
    fn collectClauseVarsUnder(self: *Parser, binders: []const ast.Binder, body: *const ast.Expr, out: *std.ArrayList(ast.Binder)) ParseError!void {
        const mark = out.items.len;
        for (binders) |b| {
            for (out.items) |seen| if (seen.name.name == b.name.name) break;
            try out.append(self.arena, b);
        }
        try self.collectClauseVars(body, out);
        // drop the masks, keeping anything the descent genuinely found.
        var keep: std.ArrayList(ast.Binder) = .empty;
        for (out.items[mark + binders.len ..]) |found| {
            var shadowed = false;
            for (binders) |b| if (b.name.name == found.name.name) {
                shadowed = true;
            };
            if (!shadowed) try keep.append(self.arena, found);
        }
        out.shrinkRetainingCapacity(mark);
        try out.appendSlice(self.arena, keep.items);
    }

    /// `require_parens` is for `pred`: a predicate ALWAYS writes its signature's parens, so
    /// a zero-argument one is `pred base()` and bare `pred base` is an error. A `oper` does
    /// not (its zero-arity form is `const`), and a nullary proposition is then written `base()`
    /// at every use — one spelling in all four positions (declaration, schema parameter,
    /// formula, schema argument).
    fn parseParams(self: *Parser, require_parens: bool) ParseError![]const ast.Binder {
        if (self.tok.tag != .l_paren) {
            if (require_parens) {
                return self.fail("a predicate writes its parameter list — a zero-argument predicate is 'name()', not a bare name", .{});
            }
            return &.{};
        }
        _ = self.advance();
        var params: std.ArrayList(ast.Binder) = .empty;
        while (self.tok.tag != .r_paren) {
            const name = try self.expect(.identifier);
            _ = try self.expect(.colon);
            const sort = try self.expect(.identifier);
            var guard: ?Token = null;
            if (self.tok.tag == .keyword_where) {
                _ = self.advance();
                guard = try self.expect(.identifier);
            }
            try params.append(self.arena, .{ .name = name, .sort = sort, .guard = guard });
            if (self.tok.tag != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.r_paren);
        return params.toOwnedSlice(self.arena);
    }

    /// `(a, b, …)` — a macro's params are bare NAMES. A sort annotation is a hard error: a
    /// macro's sorts are inferred from its body (a declared sort would be a
    /// second, possibly disagreeing, source).
    fn parseMacroParams(self: *Parser) ParseError![]const Token {
        if (self.tok.tag != .l_paren) return &.{};
        _ = self.advance();
        var params: std.ArrayList(Token) = .empty;
        while (self.tok.tag != .r_paren) {
            const name = try self.expect(.identifier);
            if (self.tok.tag == .colon) {
                return self.fail("macro parameters take no sort — a macro's sorts are inferred from its body", .{});
            }
            try params.append(self.arena, name);
            if (self.tok.tag != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.r_paren);
        return params.toOwnedSlice(self.arena);
    }

    /// `( x: Nat, prop(Nat), spec(Element, Element), f(Item) => Item )`
    ///
    /// THREE KINDS, no keyword — the token after the parameter NAME decides, on one-token
    /// lookahead (and `=>` after the `)` separates oper from pred):
    ///
    ///     x: Nat                  VALUE   `:`
    ///     prop(Nat)   q()          PRED    `(` … `)`
    ///     f(Item) => Item         OPER    `(` … `)` `=>`
    ///
    /// A PRED writes no result because it cannot have one (see `ast.SchemaParam`). This frees
    /// `->` to mean implication only — it used to mean BOTH, disambiguated purely by which
    /// parser function was on the stack — makes arity explicit, makes a nullary pred
    /// representable (`arg_sorts.len == 0` used to MEAN "value"), and kills the silent-kind
    /// change: `(prop: Nat)` is now unambiguously a VALUE param, and the predicate one meant is
    /// `prop(Nat)` — different shapes, not a missing arrow.
    ///
    /// A nullary pred is `q()`, never a bare `q`: a predicate always writes its parens, in
    /// every position (`pred q()` declares, `q()` is used in a formula and supplied as an
    /// argument). A BARE name here is an error — it would be ambiguous with a value param
    /// whose sort was forgotten.
    ///
    /// `x: Nat` is deliberately `parseParams`' own binder spelling, and `prop(Nat)` /
    /// `f(Item) => Item` read like the `pred` / `oper` declarations they stand for.
    fn parseSchemaParams(self: *Parser) ParseError![]const ast.SchemaParam {
        _ = try self.expect(.l_paren);
        var params: std.ArrayList(ast.SchemaParam) = .empty;
        while (self.tok.tag != .r_paren) {
            const name = try self.expect(.identifier);
            const kind: ast.SchemaParam.Kind = if (self.tok.tag == .colon) blk: {
                _ = self.advance();
                break :blk .{ .value = try self.expect(.identifier) };
            } else if (self.tok.tag == .comma or self.tok.tag == .r_paren) {
                // A nullary pred parameter is `q()`, matching how one is declared and used.
                return self.fail("a schema parameter needs its kind: a value is 'x: Sort', a predicate 'q()' or 'q(Sort, …)', a function 'f(Sort) => Sort'", .{});
            } else blk: {
                _ = try self.expect(.l_paren);
                var sorts: std.ArrayList(Token) = .empty;
                while (self.tok.tag != .r_paren) {
                    try sorts.append(self.arena, try self.expect(.identifier));
                    if (self.tok.tag != .comma) break;
                    _ = self.advance();
                }
                _ = try self.expect(.r_paren);
                const args = try sorts.toOwnedSlice(self.arena);
                if (self.tok.tag != .fat_arrow) break :blk .{ .pred = args };
                _ = self.advance();
                break :blk .{ .oper = .{ .args = args, .result = try self.expect(.identifier) } };
            };
            try params.append(self.arena, .{ .name = name, .kind = kind });
            if (self.tok.tag != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.r_paren);
        return params.toOwnedSlice(self.arena);
    }

    fn parseSteps(self: *Parser, end: Token.Tag) ParseError![]const ast.Step {
        var steps: std.ArrayList(ast.Step) = .empty;
        while (self.tok.tag != end and self.tok.tag != .eof) {
            try steps.append(self.arena, try self.parseStep());
        }
        return steps.toOwnedSlice(self.arena);
    }

    fn parseStep(self: *Parser) ParseError!ast.Step {
        const label = try self.expectLabelDef();
        // `|` (not ':') delimits step labels: visually the Fitch proof gutter,
        // and it keeps ':' solely for sort ascription
        _ = try self.expect(.pipe);
        switch (self.tok.tag) {
            .keyword_assume => {
                _ = self.advance();
                const formula = try self.parseExpr();
                const b = try self.parseBlock();
                return .{ .label = label, .body = .{ .assume = .{ .formula = formula, .steps = b.steps, .close = b.close } } };
            },
            .keyword_fix => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                _ = try self.expect(.colon);
                const sort = try self.expect(.identifier);
                const b = try self.parseBlock();
                return .{ .label = label, .body = .{ .fix = .{ .name = name, .sort = sort, .steps = b.steps, .close = b.close } } };
            },
            .keyword_unpack => {
                _ = self.advance();
                const name = try self.expect(.identifier);
                _ = try self.expect(.colon);
                const sort = try self.expect(.identifier);
                _ = try self.expect(.keyword_from);
                const from = try self.expectLabelRef();
                const b = try self.parseBlock();
                return .{ .label = label, .body = .{ .unpack = .{ .name = name, .sort = sort, .from = from, .steps = b.steps, .close = b.close } } };
            },
            else => {
                const formula = try self.parseExpr();
                // a `case` step states its goal, then eliminates a disjunction:
                //   label| GOAL
                //     case disj { arm* }
                if (self.tok.tag == .keyword_case) {
                    _ = self.advance();
                    const disj = try self.expectLabelRef();
                    const c = try self.parseCaseArms();
                    return .{ .label = label, .body = .{ .case = .{ .goal = formula, .disj = disj, .arms = c.arms, .close = c.close } } };
                }
                // the justification is a bracketed unit on its own line:
                //   label| formula
                //     [by rule refs...]
                // A step has no `proof … qed` of its own, and never will: a claim needing one
                // is a top-level lemma.
                if (self.tok.tag == .keyword_proof) {
                    return self.fail("a step cannot carry its own proof; state it as a top-level `lemma` and cite it", .{});
                }
                _ = try self.expect(.l_bracket);
                // the justification keyword: `by` = kernel primitives (pure inference),
                // `using` = accelerants + `instantiation`/`model` (engine proof-generation).
                const kw: ast.Step.Claim.Kind = switch (self.tok.tag) {
                    .keyword_by => .by,
                    .keyword_using => .using,
                    else => return self.fail("expected 'by' or 'using', got '{s}'", .{self.describe()}),
                };
                _ = self.advance();
                // rule position admits `model` and `theory` (the `using model(M)` and
                // `using theory(T)` citation rules) even though they are declaration keywords.
                // `axiom`/`theorem` are not rule words — fact citations use `cite`
                // (kind-agnostic) — and a cross-file citation is `theory`, not `import`;
                // those spellings surface the actionable diagnostics below.
                if (self.tok.tag == .identifier and std.mem.eql(u8, self.text(self.tok), "import"))
                    return self.fail("'import' is not a citation rule; cite across a file with `using theory(<name>) <fact>`", .{});
                var rule = switch (self.tok.tag) {
                    .identifier, .keyword_model, .keyword_theory => self.advance(),
                    .keyword_axiom, .keyword_theorem => return self.fail("'{s}' is no longer a citation rule; cite a fact with `by cite <name>`", .{self.describe()}),
                    else => return self.fail("expected a rule name, got '{s}'", .{self.describe()}),
                };
                // `chad` is another name for `simplify`: the engine matches rules by interned
                // name, so the token takes `simplify`'s.
                if (std.mem.eql(u8, self.text(rule), "chad")) {
                    if (self.interner) |ip| rule.name = try ip.internString("simplify");
                }
                try self.checkKeyword(kw, rule);
                // `instantiation NAME(args)` cites a schema by name (always a plain
                // identifier). `specialize HEAD(args)` cites a forall-quantified
                // THEOREM/AXIOM by name OR a local `forall`-shaped STEP by its label
                // — so its head parses like a reference (plain OR kebab identifier).
                var schema: ?Token = null;
                var schema_form: ast.Step.Claim.SchemaForm = .parenthesized;
                if (std.mem.eql(u8, self.text(rule), "instantiation")) {
                    schema = try self.expect(.identifier);
                    schema_form = .head;
                } else if (std.mem.eql(u8, self.text(rule), "specialize")) {
                    schema = try self.expectLabelRef();
                    schema_form = .head;
                }
                // Theory-parameterized tactics take `(theory)`: the named
                // module whose scope their vocabulary + lemmas resolve against
                // (regardless of local aliases), reusing the `schema` token
                // slot. Bare (no parens) resolves against local scope.
                // `definition(N)` selects a definition block's CLAUSE — a numeral, not a
                // name, so it reuses the `schema` slot with a `.number` token. Bare
                // `definition p` means clause 0 (a predicate has exactly one).
                if (std.mem.eql(u8, self.text(rule), "definition") and self.tok.tag == .l_paren) {
                    _ = self.advance();
                    schema = try self.expect(.number);
                    _ = try self.expect(.r_paren);
                }
                if (isTheoryRule(self.text(rule)) and self.tok.tag == .l_paren) {
                    _ = self.advance();
                    schema = try self.expect(.identifier);
                    // `using theory(I) thm` / `using arithmetic(I) …` NAME a namespace without
                    // writing an `I.` qualifier, so `stamp`'s dotted split never sees it. This
                    // is the corpus's main cross-file citation idiom (86 sites) — mark it used
                    // here or every file whose only use of an import is a citation fails.
                    _ = self.unused_imports.swapRemove(schema.?.name);
                    _ = try self.expect(.r_paren);
                }
                var args: []const *const ast.Expr = &.{};
                if (self.tok.tag == .l_paren) {
                    _ = self.advance();
                    var list: std.ArrayList(*const ast.Expr) = .empty;
                    while (true) {
                        try list.append(self.arena, try self.parseExpr());
                        if (self.tok.tag != .comma) break;
                        _ = self.advance();
                    }
                    _ = try self.expect(.r_paren);
                    args = try list.toOwnedSlice(self.arena);
                }
                // `fallback(<thm>)`: a contextual modifier (NOT a keyword — the
                // identifier `fallback` is otherwise ordinary), recognized only
                // here by text + `(`. Names a manual theorem to cite when the
                // arithmetic certifier chain declines, before the refs loop
                // would otherwise swallow the `fallback` identifier.
                var fallback: ?Token = null;
                if (std.mem.eql(u8, self.text(rule), "arithmetic") and
                    self.tok.tag == .identifier and std.mem.eql(u8, self.text(self.tok), "fallback"))
                {
                    _ = self.advance(); // `fallback`
                    _ = try self.expect(.l_paren);
                    fallback = try self.expect(.identifier);
                    _ = try self.expect(.r_paren);
                }
                // `[using model(M) definition(N) src.f]` — the transferred fact is a DEFINITION
                // BLOCK's clause, not a named theorem. The rule's own `(M)` already claimed the
                // `schema` slot, so the arm rides its own field. Recognized by TEXT before the
                // refs loop, which would otherwise swallow `definition` as the cited name.
                var definition_arm: ?usize = null;
                var definition_number: ?Token = null;
                if (isTheoryRule(self.text(rule)) and self.tok.tag == .identifier and
                    std.mem.eql(u8, self.text(self.tok), "definition") and !self.atDefinitionSymbol())
                {
                    _ = self.advance();
                    var arm: usize = 0;
                    if (self.tok.tag == .l_paren) {
                        _ = self.advance();
                        const n = try self.expect(.number);
                        definition_number = n;
                        arm = std.fmt.parseInt(usize, self.text(n), 10) catch
                            return self.fail("`definition(N)` takes a clause NUMBER (zero-indexed)", .{});
                        _ = try self.expect(.r_paren);
                    }
                    definition_arm = arm;
                }
                // `[using model(M) instantiation src.sch(args)]`: the model- or import-cited
                // schema takes its arguments right after its name, so `instantiation` is not
                // written. Read as the cited name it would turn the real name into a
                // substitution entry and cascade, so it is named here, skipped, and the rest
                // parses as intended. A SINK NOTE, for the same reason as below.
                if (isTheoryRule(self.text(rule)) and self.tok.tag == .identifier and
                    std.mem.eql(u8, self.text(self.tok), "instantiation"))
                {
                    const word = self.advance();
                    self.sink.add(self.file, word.start, "drop `instantiation`: a `{s}(…)` citation takes a schema's arguments right after its name, `[using {s}(…) src.sch(args)]`", .{ self.text(rule), self.text(rule) }) catch return error.OutOfMemory;
                }
                // refs cite proof labels, which may be kebab-case
                var refs: std.ArrayList(Token) = .empty;
                var substitutions: []const ast.Step.Claim.Substitution = &.{};
                while (self.tok.tag == .identifier or self.tok.tag == .kebab_identifier) {
                    const ref = if (self.atDefinitionRef()) try self.parseDefinitionRef() else self.advance();
                    // after a model citation's theorem and its premises: a name with a `(` after
                    // it, which no premise has, starts the substitutions
                    if (rule.tag == .keyword_model and refs.items.len != 0 and ref.tag == .identifier and self.tok.tag == .l_paren) {
                        substitutions = try self.parseSubstitutions(ref);
                        break;
                    }
                    try refs.append(self.arena, ref);
                    // `model(M) src.schema(pred)` / `theory(I) sch(pred)`: a model- or
                    // import-cited SCHEMA takes its instantiation arguments right after the
                    // cited name. The rule's own `(M)` already went to `schema`, so these land
                    // in `args` — the same slot `instantiation NAME(args)` uses, so the engine
                    // sees one shape either way.
                    if (self.tok.tag == .l_paren and args.len == 0 and isTheoryRule(self.text(rule))) {
                        _ = self.advance();
                        var list: std.ArrayList(*const ast.Expr) = .empty;
                        while (true) {
                            try list.append(self.arena, try self.parseExpr());
                            if (self.tok.tag != .comma) break;
                            _ = self.advance();
                        }
                        _ = try self.expect(.r_paren);
                        args = try list.toOwnedSlice(self.arena);
                    }
                }
                _ = try self.expect(.r_bracket);
                const out_refs = try refs.toOwnedSlice(self.arena);
                // A DEFINITION CLAUSE IS CITED ONE WAY ACROSS A FILE: through `theory(I)`.
                // `[by definition(N) ns.f]` looks reasonable and is not supported — the clause
                // is published under a mangled name in its own file's namespace, and the plain
                // `definition` rule resolves in LOCAL scope only. Rather than make the
                // qualified form a second route to the same fact, reject it here and name the
                // one that works; the alternative diagnostic ("'f' has no definition clause N")
                // blames the callee for a caller's choice of form.
                if (std.mem.eql(u8, self.text(rule), "definition")) {
                    for (out_refs) |r| if (r.qualifier != InternPool.Index.none) {
                        const arm = definition_arm orelse
                            (if (schema) |a| std.fmt.parseInt(usize, self.text(a), 10) catch 0 else 0);
                        self.sink.add(self.file, r.start, "a definition clause is cited across a file with `[using theory({s}) definition({d}) {s}]`, not with a qualified `definition` rule", .{
                            self.interner.?.stringBytes(r.qualifier),
                            arm,
                            self.interner.?.stringBytes(lexer.tokName(r)),
                        }) catch {
                            self.intern_oom = true;
                        };
                        // A SINK NOTE, not `error.Recover`: recovering abandons the enclosing
                        // theorem and reports it "never defined", which is worse noise than the
                        // follow-on "'f' has no definition clause N" this leaves in place. The
                        // directed message comes FIRST, which is what a reader acts on.
                    };
                }
                // `cite` IS FOR A FACT IN THIS FILE. A fact from another file is cited through
                // `theory(I)`, the file-boundary seam — one way to do it (user ruling
                // 2026-12-15, "ban raw fact citations"), so a qualified `cite` is refused and
                // the message names the form that works.
                if (std.mem.eql(u8, self.text(rule), "cite")) {
                    // A DEFINITION IS CITED AS ONE: `[by definition f]`, never `cite`, so a
                    // report of what a proof rests on can tell a stipulation from an assumption.
                    for (out_refs) |r| if (self.interner) |ip| if (InternPool.definitionClauseParts(ip.stringBytes(r.name))) |parts| {
                        self.sink.add(self.file, r.start, "a definition is cited with `[by definition {s}]`, not `cite`", .{parts.symbol}) catch {
                            self.intern_oom = true;
                        };
                    };
                    for (out_refs) |r| if (r.qualifier != InternPool.Index.none) {
                        self.sink.add(self.file, r.start, "a fact from another file is cited with `[using theory({s}) {s}]`, not `[by cite {s}.{s}]`", .{
                            self.interner.?.stringBytes(r.qualifier),
                            self.interner.?.stringBytes(lexer.tokName(r)),
                            self.interner.?.stringBytes(r.qualifier),
                            self.interner.?.stringBytes(lexer.tokName(r)),
                        }) catch {
                            self.intern_oom = true;
                        };
                    };
                }
                return .{ .label = label, .body = .{ .claim = .{
                    .formula = formula,
                    .kind = kw,
                    .rule = rule,
                    .schema = schema,
                    .schema_form = schema_form,
                    .args = args,
                    .refs = out_refs,
                    .fallback = fallback,
                    .definition_arm = definition_arm,
                    .definition_number = definition_number,
                    .substitutions = substitutions,
                } } };
            },
        }
    }

    /// `arithmetic(A <- B) polynomial(C <- D)`, the end of a model citation, after its theorem and
    /// its premises; `first` is the first entry's word, already read. `<-` is legal in a
    /// justification only here.
    fn parseSubstitutions(self: *Parser, first: Token) ParseError![]const ast.Step.Claim.Substitution {
        var list: std.ArrayList(ast.Step.Claim.Substitution) = .empty;
        var next: ?Token = first;
        while (next) |tactic| : (next = if (self.tok.tag == .identifier) self.advance() else null) {
            const name = self.text(tactic);
            // A SINK NOTE, not `error.Recover`, which would abandon the theorem and add a
            // "never defined" for it. The entry is parsed and dropped.
            const known = std.mem.eql(u8, name, "arithmetic") or std.mem.eql(u8, name, "polynomial") or std.mem.eql(u8, name, "assoc_commut");
            if (!known) self.sink.add(self.file, tactic.start, "a model citation ends in `arithmetic(A <- B)`, `polynomial(A <- B)` or `assoc_commut(A <- B)` entries; '{s}' is none of them", .{name}) catch return error.OutOfMemory;
            _ = try self.expect(.l_paren);
            const source = try self.expect(.identifier);
            _ = try self.expect(.obligation_arrow);
            const target = try self.expect(.identifier);
            _ = try self.expect(.r_paren);
            for ([_]Token{ source, target }) |t| _ = self.unused_imports.swapRemove(t.name);
            if (known) try list.append(self.arena, .{ .tactic = tactic, .source = source, .target = target });
        }
        return list.toOwnedSlice(self.arena);
    }

    fn parseBlock(self: *Parser) ParseError!struct { steps: []const ast.Step, close: Token } {
        _ = try self.expect(.l_brace);
        const steps = try self.parseSteps(.r_brace);
        return .{ .steps = steps, .close = try self.expect(.r_brace) };
    }

    /// `{ arm* }` where each arm is `label| assume <disjunct> { steps }` — the
    /// body of a `case`. Each arm is structurally an assume-block, labelled.
    fn parseCaseArms(self: *Parser) ParseError!struct { arms: []const ast.Step.CaseBlock.Arm, close: Token } {
        _ = try self.expect(.l_brace);
        var arms: std.ArrayList(ast.Step.CaseBlock.Arm) = .empty;
        while (self.tok.tag != .r_brace) {
            const label = try self.expectLabelDef();
            _ = try self.expect(.pipe);
            _ = try self.expect(.keyword_assume);
            const assumption = try self.parseExpr();
            const b = try self.parseBlock();
            try arms.append(self.arena, .{ .label = label, .assumption = assumption, .steps = b.steps, .close = b.close });
        }
        const close = try self.expect(.r_brace);
        return .{ .arms = try arms.toOwnedSlice(self.arena), .close = close };
    }

    // --- expressions ---

    fn newExpr(self: *Parser, e: ast.Expr) ParseError!*const ast.Expr {
        const p = try ast.createExpr(self.arena, .parser);
        p.* = e;
        return p;
    }

    /// Parse one expression. The grammar is the recursive-descent chain
    /// `expr(quant/lambda) → iff → implies → or → and → cmp → unary → primary`, with
    /// sub-expression recursion at four sites (quant/lambda body, `->`'s right side,
    /// call args, paren groups). Was native recursion over input nesting depth; now a
    /// CONTINUATION MACHINE — the same grammar functions CPS-converted onto explicit
    /// frames, preserving the exact token-consumption + `requireExplicit` order (note
    /// iff/or/and check the lhs BEFORE consuming their operator; implies checks AFTER).
    ///
    /// `iff` is the lowest-precedence boolean operator (below `->`); SURFACE sugar,
    /// desugared by elaboration to `(P -> Q) and (Q -> P)`. Like the other boolean
    /// ops, a *different* boolean operator as an operand must be parenthesized (so
    /// `A -> B iff C` errors, `(A -> B) iff C` is fine). `->` is right-associative
    /// (its rhs re-enters the full expr level, so quantifiers are legal there);
    /// or/and/iff chains are left-associative.
    ///
    /// Each iteration of the outer loop DESCENDS from `level`: pushes the `*_after_lhs`
    /// continuations for every precedence level the entry passes through (outermost
    /// first, so they pop innermost-first — the recursive return path), then runs the
    /// unary+primary entry inline. A primary that needs a sub-expression (call arg,
    /// paren) pushes its continuation and re-descends; an atom produces a value and
    /// falls into the APPLY loop, which pops continuations until one needs another
    /// descend or the stack drains (the parse result).
    pub fn parseExpr(self: *Parser) ParseError!*const ast.Expr {
        const Level = enum(u3) { expr = 0, implies = 1, or_lvl = 2, and_lvl = 3, cmp = 4, unary = 5 };
        const Frame = union(enum) {
            quant_done: struct { tok: Token, binders: []const ast.Binder },
            lambda_done: struct { tok: Token, binders: []const ast.Binder },
            iff_after_lhs,
            iff_after_rhs: struct { lhs: *const ast.Expr, tok: Token },
            implies_after_lhs,
            implies_after_rhs: struct { lhs: *const ast.Expr, tok: Token },
            or_after_lhs,
            or_after_rhs: struct { lhs: *const ast.Expr, tok: Token },
            and_after_lhs,
            and_after_rhs: struct { lhs: *const ast.Expr, tok: Token },
            cmp_after_lhs,
            cmp_after_rhs: struct { lhs: *const ast.Expr, op: ast.Expr.BinOp, tok: Token },
            unary_wrap: struct { nots: []const Token },
            call_arg: struct { callee: Token, args: std.ArrayList(*const ast.Expr) },
            paren_done,
        };
        var conts: std.ArrayList(Frame) = .empty;
        defer conts.deinit(self.arena);

        var level: Level = .expr;
        var value: *const ast.Expr = undefined;
        descend: while (true) {
            // -- DESCEND: entry code from `level` down to a primary --
            if (level == .expr) {
                switch (self.tok.tag) {
                    .keyword_forall, .keyword_exists => {
                        const tok = self.advance();
                        const binders = try self.parseBinders();
                        _ = try self.expect(.semicolon);
                        try conts.append(self.arena, .{ .quant_done = .{ .tok = tok, .binders = binders } });
                        continue :descend; // body: a full expr
                    },
                    .keyword_fun => {
                        const tok = self.advance();
                        const binders = try self.parseLambdaBinders();
                        _ = try self.expect(.fat_arrow);
                        try conts.append(self.arena, .{ .lambda_done = .{ .tok = tok, .binders = binders } });
                        continue :descend; // body: a full expr
                    },
                    else => {},
                }
            }
            if (@intFromEnum(level) <= 0) try conts.append(self.arena, .iff_after_lhs);
            if (@intFromEnum(level) <= 1) try conts.append(self.arena, .implies_after_lhs);
            if (@intFromEnum(level) <= 2) try conts.append(self.arena, .or_after_lhs);
            if (@intFromEnum(level) <= 3) try conts.append(self.arena, .and_after_lhs);
            if (@intFromEnum(level) <= 4) try conts.append(self.arena, .cmp_after_lhs);
            // unary: collect the `not` chain (wrapped inner-to-outer once the operand is built).
            var nots: std.ArrayList(Token) = .empty;
            while (self.tok.tag == .keyword_not) try nots.append(self.arena, self.advance());
            if (nots.items.len > 0) try conts.append(self.arena, .{ .unary_wrap = .{ .nots = nots.items } });
            // primary
            switch (self.tok.tag) {
                .identifier => {
                    const name = self.advance();
                    if (self.tok.tag != .l_paren) {
                        value = try self.newExpr(.{ .name = name });
                        // an atom: fall into APPLY below.
                    } else {
                        _ = self.advance();
                        // `p()` — a NULLARY application. A predicate always writes its
                        // parens (see `parseParams`), so a zero-argument proposition is
                        // `p()`, and the arg list is legitimately empty.
                        if (self.tok.tag == .r_paren) {
                            _ = self.advance();
                            value = try self.newExpr(.{ .call = .{ .callee = name, .args = &.{} } });
                        } else {
                            try conts.append(self.arena, .{ .call_arg = .{ .callee = name, .args = .empty } });
                            level = .expr;
                            continue :descend; // first argument
                        }
                    }
                },
                .l_paren => {
                    _ = self.advance();
                    try conts.append(self.arena, .paren_done);
                    level = .expr;
                    continue :descend; // the group
                },
                // a kebab name is a step label: the usual slip is a step written among a rule's
                // TERM arguments, `specialize law(step)` for `specialize law(…) step`
                .kebab_identifier => return self.fail("'{s}' is a step label, not a term; cite a step in the reference list, after the parenthesized terms", .{self.describe()}),
                else => return self.fail("expected an expression, got '{s}'", .{self.describe()}),
            }

            // -- APPLY: feed `value` through continuations until one needs a sub-parse --
            while (conts.pop()) |fr| switch (fr) {
                .quant_done => |c| value = try self.newExpr(.{ .quant = .{
                    .q = if (c.tok.tag == .keyword_forall) .forall else .exists,
                    .tok = c.tok,
                    .binders = c.binders,
                    .body = value,
                } }),
                .lambda_done => |c| value = try self.newExpr(.{ .lambda = .{ .tok = c.tok, .binders = c.binders, .body = value } }),
                .iff_after_lhs => if (self.tok.tag == .keyword_iff) {
                    try self.requireExplicit(value, .iff); // lhs checked BEFORE consuming `iff`
                    const tok = self.advance();
                    try conts.append(self.arena, .{ .iff_after_rhs = .{ .lhs = value, .tok = tok } });
                    level = .implies;
                    continue :descend;
                },
                .iff_after_rhs => |c| {
                    try self.requireExplicit(value, .iff);
                    value = try self.newExpr(.{ .binary = .{ .op = .iff, .tok = c.tok, .lhs = c.lhs, .rhs = value } });
                    if (self.tok.tag == .keyword_iff) { // left-assoc chain continues
                        const tok = self.advance();
                        try conts.append(self.arena, .{ .iff_after_rhs = .{ .lhs = value, .tok = tok } });
                        level = .implies;
                        continue :descend;
                    }
                },
                .implies_after_lhs => if (self.tok.tag == .arrow) {
                    const tok = self.advance(); // consumed BEFORE the lhs check (original order)
                    try self.requireExplicit(value, .implies);
                    try conts.append(self.arena, .{ .implies_after_rhs = .{ .lhs = value, .tok = tok } });
                    // right-assoc; RHS may be a quantifier: `A -> forall x: Nat; prop(x)`.
                    level = .expr;
                    continue :descend;
                },
                .implies_after_rhs => |c| {
                    try self.requireExplicit(value, .implies);
                    value = try self.newExpr(.{ .binary = .{ .op = .implies, .tok = c.tok, .lhs = c.lhs, .rhs = value } });
                },
                .or_after_lhs => if (self.tok.tag == .keyword_or) {
                    try self.requireExplicit(value, .or_op);
                    const tok = self.advance();
                    try conts.append(self.arena, .{ .or_after_rhs = .{ .lhs = value, .tok = tok } });
                    level = .and_lvl;
                    continue :descend;
                },
                .or_after_rhs => |c| {
                    try self.requireExplicit(value, .or_op);
                    value = try self.newExpr(.{ .binary = .{ .op = .or_op, .tok = c.tok, .lhs = c.lhs, .rhs = value } });
                    if (self.tok.tag == .keyword_or) {
                        const tok = self.advance();
                        try conts.append(self.arena, .{ .or_after_rhs = .{ .lhs = value, .tok = tok } });
                        level = .and_lvl;
                        continue :descend;
                    }
                },
                .and_after_lhs => if (self.tok.tag == .keyword_and) {
                    try self.requireExplicit(value, .and_op);
                    const tok = self.advance();
                    try conts.append(self.arena, .{ .and_after_rhs = .{ .lhs = value, .tok = tok } });
                    level = .cmp;
                    continue :descend;
                },
                .and_after_rhs => |c| {
                    try self.requireExplicit(value, .and_op);
                    value = try self.newExpr(.{ .binary = .{ .op = .and_op, .tok = c.tok, .lhs = c.lhs, .rhs = value } });
                    if (self.tok.tag == .keyword_and) {
                        const tok = self.advance();
                        try conts.append(self.arena, .{ .and_after_rhs = .{ .lhs = value, .tok = tok } });
                        level = .cmp;
                        continue :descend;
                    }
                },
                .cmp_after_lhs => {
                    const op: ast.Expr.BinOp = switch (self.tok.tag) {
                        .equal => .equal,
                        .bang_equal => .not_equal,
                        else => continue,
                    };
                    const tok = self.advance();
                    try conts.append(self.arena, .{ .cmp_after_rhs = .{ .lhs = value, .op = op, .tok = tok } });
                    level = .unary;
                    continue :descend;
                },
                .cmp_after_rhs => |c| value = try self.newExpr(.{ .binary = .{ .op = c.op, .tok = c.tok, .lhs = c.lhs, .rhs = value } }),
                .unary_wrap => |c| {
                    var i: usize = c.nots.len;
                    while (i > 0) {
                        i -= 1;
                        value = try self.newExpr(.{ .not = .{ .tok = c.nots[i], .operand = value } });
                    }
                },
                .call_arg => |c| {
                    var args = c.args;
                    try args.append(self.arena, value);
                    if (self.tok.tag == .comma) {
                        _ = self.advance();
                        try conts.append(self.arena, .{ .call_arg = .{ .callee = c.callee, .args = args } });
                        level = .expr;
                        continue :descend; // next argument
                    }
                    _ = try self.expect(.r_paren);
                    value = try self.newExpr(.{ .call = .{ .callee = c.callee, .args = try args.toOwnedSlice(self.arena) } });
                },
                .paren_done => {
                    _ = try self.expect(.r_paren);
                    value = try self.markParen(value);
                },
            };
            return value; // continuations drained: the full expression
        }
    }

    /// `x, y: Nat`
    /// Lambda binders: COMMA-separated groups, each carrying its own sort —
    /// `fun i: Nat, v: Q => …`. A quantifier cannot share this parse because its
    /// binder list is terminated by `;`, which it uses to chain mixed sorts
    /// (`forall s: QSeq; forall k: Nat; …`); a lambda has one `=>` and no such
    /// escape, so before this a spec over two different sorts had NO lambda form
    /// at all (`schema(Nat, Q)` could only be instantiated at a bare predicate
    /// name). Same-sort grouping still works: `fun y, z: Element => …`, which is
    /// how every pre-existing caller writes it.
    fn parseLambdaBinders(self: *Parser) ParseError![]const ast.Binder {
        var all: std.ArrayList(ast.Binder) = .empty;
        while (true) {
            // one group: `a, b, c: Sort [where inH]`
            var names: std.ArrayList(Token) = .empty;
            try names.append(self.arena, try self.expect(.identifier));
            while (self.tok.tag == .comma) {
                // a comma continues THIS group only while a colon has not been
                // seen yet; once the group's sort is read, a comma starts a new
                // group instead (handled after the sort below).
                _ = self.advance();
                try names.append(self.arena, try self.expect(.identifier));
            }
            _ = try self.expect(.colon);
            const sort = try self.expect(.identifier);
            var guard: ?Token = null;
            if (self.tok.tag == .keyword_where) {
                _ = self.advance();
                guard = try self.expect(.identifier);
            }
            for (names.items) |name| {
                try all.append(self.arena, .{ .name = name, .sort = sort, .guard = guard });
            }
            if (self.tok.tag != .comma) break;
            _ = self.advance(); // next group
        }
        return all.items;
    }

    fn parseBinders(self: *Parser) ParseError![]const ast.Binder {
        var names: std.ArrayList(Token) = .empty;
        try names.append(self.arena, try self.expect(.identifier));
        while (self.tok.tag == .comma) {
            _ = self.advance();
            try names.append(self.arena, try self.expect(.identifier));
        }
        _ = try self.expect(.colon);
        const sort = try self.expect(.identifier);
        // inline refinement `x: S where inH` — an anonymous refined sort (bare
        // predicate name, applied to the binder variable).
        var guard: ?Token = null;
        if (self.tok.tag == .keyword_where) {
            _ = self.advance();
            guard = try self.expect(.identifier);
        }
        const binders = try self.arena.alloc(ast.Binder, names.items.len);
        for (names.items, binders) |name, *b| b.* = .{ .name = name, .sort = sort, .guard = guard };
        return binders;
    }

    /// Return a copy of `e` marked as parenthesized. A name or call is returned
    /// unchanged: parentheses around an atom never mean anything.
    fn markParen(self: *Parser, e: *const ast.Expr) ParseError!*const ast.Expr {
        return switch (e.*) {
            .binary => |b| self.newExpr(.{ .binary = .{ .op = b.op, .tok = b.tok, .lhs = b.lhs, .rhs = b.rhs, .paren = true } }),
            .not => |n| self.newExpr(.{ .not = .{ .tok = n.tok, .operand = n.operand, .paren = true } }),
            .quant => |q| if (self.settings.surface_only) self.newExpr(.{ .quant = .{ .q = q.q, .tok = q.tok, .binders = q.binders, .body = q.body, .paren = true } }) else e,
            .lambda => |l| if (self.settings.surface_only) self.newExpr(.{ .lambda = .{ .tok = l.tok, .binders = l.binders, .body = l.body, .paren = true } }) else e,
            .name, .call => e,
        };
    }

    /// The mixed-boolean-operator paren rule: an operand of a boolean operator
    /// may not itself be a *different* boolean operator (and/or/->/not) unless
    /// parenthesized. Same-operator chains (`A or B or C`, `A -> B -> C`,
    /// `not not A`) stay legal; cross-operator nesting must be explicit.
    /// `=`/`!=` and atoms are not boolean operators and are always fine.
    fn requireExplicit(self: *Parser, operand: *const ast.Expr, outer: ast.Expr.BinOp) ParseError!void {
        const inner: ast.Expr.BinOp = switch (operand.*) {
            .binary => |b| switch (b.op) {
                .implies, .and_op, .or_op, .iff => if (b.paren) return else b.op,
                .equal, .not_equal => return, // comparisons aren't boolean ops
            },
            .not => |n| if (n.paren) return else {
                self.sink.add(self.file, n.tok.start, "parenthesize this 'not' where it meets '{s}': mixed boolean operators require explicit parentheses", .{@tagName(outer)}) catch return error.OutOfMemory;
                return error.Recover;
            },
            else => return,
        };
        if (inner == outer) return; // same-operator chain is fine
        const b = operand.binary;
        self.sink.add(self.file, b.tok.start, "parenthesize: '{s}' and '{s}' are different boolean operators and their nesting must be explicit", .{ @tagName(inner), @tagName(outer) }) catch return error.OutOfMemory;
        return error.Recover;
    }
};

// --- tests ---

const testing = std.testing;

fn expectExprDump(source: []const u8, expected: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const e = p.parseExpr() catch |err| {
        std.debug.print("parse failed: {t}; diagnostics:\n", .{err});
        for (sink.list.items) |d| std.debug.print("  @{d}: {s}\n", .{ d.offset, d.message });
        return err;
    };
    try testing.expectEqual(0, sink.list.items.len);

    var out: std.Io.Writer.Allocating = .init(arena);
    try ast.dumpExpr(arena, &out.writer, source, e);
    try testing.expectEqualStrings(expected, out.written());
}

fn expectParseError(source: []const u8) !void {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    _ = p.parseExpr() catch {
        try testing.expect(sink.list.items.len > 0);
        return;
    };
    std.debug.print("expected a parse error for: {s}\n", .{source});
    return error.ExpectedParseError;
}

test "precedence: same-operator chains parse; -> right-assoc; cmp is not a bool op" {
    // same-operator chains stay legal and unparenthesized
    try expectExprDump("a -> b -> c", "(implies a (implies b c))");
    try expectExprDump("a or b or c", "(or_op (or_op a b) c)");
    try expectExprDump("a and b and c", "(and_op (and_op a b) c)");
    try expectExprDump("not not a", "(not (not a))");
    // = / != are not boolean operators, so they mix with bool ops freely
    try expectExprDump("x = y and p", "(and_op (equal x y) p)");
    try expectExprDump("x != ZERO", "(not_equal x ZERO)");
    // `not` binds tighter than `=`, so this is (not x) = y, not not(x = y)
    try expectExprDump("not x = y", "(equal (not x) y)");
    // explicit parens resolve any mix
    try expectExprDump("(a -> b) -> c", "(implies (implies a b) c)");
    try expectExprDump("(a and b) or c", "(or_op (and_op a b) c)");
    try expectExprDump("(not a) and b", "(and_op (not a) b)");
    try expectExprDump("a -> (b and c)", "(implies a (and_op b c))");
}

test "conditionsCoverPropositionally recognizes the covering shapes, and only those" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // Parse a file's definition-block guards by hand would be circular; build the conditions
    // directly as the parser does, over tokens whose `name` StrIds stand for `n`/`ZERO`/`p`.
    const n_tok: Token = .{ .tag = .identifier, .start = 0, .end = 1, .name = @enumFromInt(1), .qualifier = .none };
    const z_tok: Token = .{ .tag = .identifier, .start = 0, .end = 1, .name = @enumFromInt(2), .qualifier = .none };
    const one_tok: Token = .{ .tag = .identifier, .start = 0, .end = 1, .name = @enumFromInt(3), .qualifier = .none };
    const lt_tok: Token = .{ .tag = .identifier, .start = 0, .end = 1, .name = @enumFromInt(4), .qualifier = .none };

    const n = try ast.createExpr(arena, .parser);
    n.* = .{ .name = n_tok };
    const z = try ast.createExpr(arena, .parser);
    z.* = .{ .name = z_tok };
    const one = try ast.createExpr(arena, .parser);
    one.* = .{ .name = one_tok };

    const n_eq_z = try ast.createExpr(arena, .parser);
    n_eq_z.* = .{ .binary = .{ .op = .equal, .tok = n_tok, .lhs = n, .rhs = z } };
    const n_ne_z = try ast.createExpr(arena, .parser);
    n_ne_z.* = .{ .binary = .{ .op = .not_equal, .tok = n_tok, .lhs = n, .rhs = z } };

    // 1. two-way complementarity — the dominant corpus shape
    try testing.expect(conditionsCoverPropositionally(arena, &.{ n_eq_z, n_ne_z }));

    // 2. a PREDICATE split: p(n) against not p(n)
    const p_args = try arena.alloc(*const ast.Expr, 1);
    p_args[0] = n;
    const p_of_n = try ast.createExpr(arena, .parser);
    p_of_n.* = .{ .call = .{ .callee = lt_tok, .args = p_args } };
    const not_p = try ast.createExpr(arena, .parser);
    not_p.* = .{ .not = .{ .tok = n_tok, .operand = p_of_n } };
    try testing.expect(conditionsCoverPropositionally(arena, &.{ p_of_n, not_p }));

    // 3. `swap`'s THREE-WAY split: x = A, x = B, (x != A and x != B)
    const n_eq_one = try ast.createExpr(arena, .parser);
    n_eq_one.* = .{ .binary = .{ .op = .equal, .tok = n_tok, .lhs = n, .rhs = one } };
    const n_ne_one = try ast.createExpr(arena, .parser);
    n_ne_one.* = .{ .binary = .{ .op = .not_equal, .tok = n_tok, .lhs = n, .rhs = one } };
    const neither = try ast.createExpr(arena, .parser);
    neither.* = .{ .binary = .{ .op = .and_op, .tok = n_tok, .lhs = n_ne_z, .rhs = n_ne_one } };
    try testing.expect(conditionsCoverPropositionally(arena, &.{ n_eq_z, n_eq_one, neither }));

    // 4. THE GAP IT MUST REFUSE: `n = ZERO` beside `less_than(ONE, n)` says nothing at ONE.
    // Deciding that pair needs arithmetic, and a detector that reasons can be wrong.
    const lt_args = try arena.alloc(*const ast.Expr, 2);
    lt_args[0] = one;
    lt_args[1] = n;
    const one_lt_n = try ast.createExpr(arena, .parser);
    one_lt_n.* = .{ .call = .{ .callee = lt_tok, .args = lt_args } };
    try testing.expect(!conditionsCoverPropositionally(arena, &.{ n_eq_z, one_lt_n }));

    // and a single unconditional arm covers nothing on its own evidence
    try testing.expect(!conditionsCoverPropositionally(arena, &.{n_eq_z}));
}

test "mixed boolean operators require explicit parentheses" {
    try expectParseError("a and b or c");
    try expectParseError("a or b and c");
    try expectParseError("not a and b");
    try expectParseError("a -> b and c");
    try expectParseError("a -> b or c");
    try expectParseError("a and b -> c");
    try expectParseError("a or b -> c");
    try expectParseError("not a or b");
}

test "quantifiers bind the rest; multiple binders share a sort" {
    try expectExprDump(
        "forall x, y: Nat; x = y -> y = x",
        "(forall x:Nat y:Nat (implies (equal x y) (equal y x)))",
    );
    try expectExprDump(
        "a -> exists w: Nat; succ(w) = a",
        "(implies a (exists w:Nat (equal (succ w) a)))",
    );
}

test "calls and lambdas" {
    try expectExprDump("add(succ(x), ZERO)", "(add (succ x) ZERO)");
    try expectExprDump("fun k: Nat => add(k, ZERO) = k", "(fun k:Nat (equal (add k ZERO) k))");
    // LAMBDA BINDERS ARE COMMA-SEPARATED GROUPS, each with its own sort. A quantifier chains
    // mixed sorts with `;` (`forall a: Nat; forall v: Q; …`); a lambda has only `=>`, so
    // without per-group sorts a spec over two different sorts had NO lambda form.
    try expectExprDump("fun y, z: Nat => p(y, z)", "(fun y:Nat z:Nat (p y z))");
    try expectExprDump("fun i: Nat, v: Q => p(i, v)", "(fun i:Nat v:Q (p i v))");
    try expectExprDump("fun a, b: Nat, v: Q => p(a, b, v)", "(fun a:Nat b:Nat v:Q (p a b v))");
}

test "declarations parse" {
    const source =
        \\sort Nat
        \\const ZERO: Nat
        \\oper div(a: Nat, b: Nat) => Nat requires b != ZERO
        \\pred even(n: Nat)
        \\axiom reflAx: forall x: Nat; x = x
        \\axiom induction(prop(Nat)):
        \\  prop(ZERO) -> (forall k: Nat; prop(k) -> prop(succ(k))) -> forall n: Nat; prop(n)
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    try testing.expectEqual(6, file.decls.len);

    const div = file.decls[2].oper.local;
    try testing.expectEqualStrings("div", source[div.name.start..div.name.end]);
    try testing.expectEqual(2, div.params.len);
    try testing.expect(div.requires != null);

    const ind = file.decls[5].axiom.local;
    try testing.expectEqual(1, ind.params.?.len);
    // a PRED param: one argument sort, and no result token (its result is Prop, implicitly).
    try testing.expect(ind.params.?[0].kind == .pred);
    try testing.expectEqual(1, ind.params.?[0].argSorts().len);
    try testing.expectEqual(@as(?lexer.Token, null), ind.params.?[0].resultSort());
}

test "theorem with nested proof blocks and instantiate" {
    const source =
        \\theorem impExample: p() -> (q() -> p())
        \\proof
        \\  @outer | assume p() {
        \\    @inner | assume q() {
        \\      @got_p | p() [by hypothesis outer]
        \\    }
        \\    @qtop | q() -> p() [by discharge inner]
        \\  }
        \\  @done | p() -> (q() -> p()) [by discharge outer]
        \\qed
        \\theorem addZeroRight: forall n: Nat; add(n, ZERO) = n
        \\proof
        \\  @conc | forall n: Nat; add(n, ZERO) = n
        \\    [using instantiation induction((fun k: Nat => add(k, ZERO) = k)) base stepcase]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    try testing.expectEqual(2, file.decls.len);

    const thm = file.decls[0].theorem;
    try testing.expectEqual(2, thm.local.steps.len);
    const outer = thm.local.steps[0].body.assume;
    try testing.expectEqual(2, outer.steps.len);
    const inner = outer.steps[0].body.assume;
    try testing.expectEqual(1, inner.steps.len);
    const done = thm.local.steps[1].body.claim;
    try testing.expectEqualStrings("discharge", source[done.rule.start..done.rule.end]);
    try testing.expectEqual(1, done.refs.len);

    const inst = file.decls[1].theorem.local.steps[0].body.claim;
    try testing.expectEqualStrings("instantiation", source[inst.rule.start..inst.rule.end]);
    try testing.expectEqualStrings("induction", source[inst.schema.?.start..inst.schema.?.end]);
    try testing.expectEqual(1, inst.args.len);
    try testing.expect(inst.args[0].* == .lambda);
    try testing.expectEqual(2, inst.refs.len);
}

test "arithmetic fallback(<thm>) parses; fallback stays an ordinary identifier elsewhere" {
    const source =
        \\theorem t: forall a: Nat; p(a)
        \\proof
        \\  @c | forall a: Nat; p(a) [using arithmetic fallback(manualProof)]
        \\qed
        \\theorem u: q
        \\proof
        \\  @fallback | q [by hypothesis fallback]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);

    // the arithmetic claim carries fallback = `manualProof`, no refs
    const arith = file.decls[0].theorem.local.steps[0].body.claim;
    try testing.expectEqualStrings("arithmetic", source[arith.rule.start..arith.rule.end]);
    try testing.expect(arith.fallback != null);
    try testing.expectEqualStrings("manualProof", source[arith.fallback.?.start..arith.fallback.?.end]);
    try testing.expectEqual(0, arith.refs.len);

    // outside an arithmetic claim, `fallback` is a normal name: here a step
    // label cited as a hypothesis ref, with no fallback field set.
    const hyp = file.decls[1].theorem.local.steps[0].body.claim;
    try testing.expectEqualStrings("hypothesis", source[hyp.rule.start..hyp.rule.end]);
    try testing.expect(hyp.fallback == null);
    try testing.expectEqual(1, hyp.refs.len);
    try testing.expectEqualStrings("fallback", source[hyp.refs[0].start..hyp.refs[0].end]);
}

test "hole declaration parses as ast.Decl.hole; carrying a proof is an error" {
    const arena_alloc = std.testing.allocator;
    var arena_state: std.heap.ArenaAllocator = .init(arena_alloc);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    {
        const source = "pred p()\nhole aspirational: p()\n";
        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena, source, &sink);
        const file = try p.parseFile();
        try testing.expectEqual(0, sink.list.items.len);
        try testing.expectEqual(2, file.decls.len);
        try testing.expect(file.decls[1] == .hole);
        const h = file.decls[1].hole;
        try testing.expectEqualStrings("aspirational", source[h.local.name.start..h.local.name.end]);
    }
    {
        // a hole with a proof body is rejected (once proved, it's a theorem)
        const source = "pred p()\nhole bad: p()\nproof\n  @c | p() [by cite pa]\nqed\n";
        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena, source, &sink);
        _ = p.parseFile() catch {};
        try testing.expect(sink.list.items.len > 0);
    }
}

test "@label step definitions; the label name interns without the sigil; refs stay bare" {
    const source =
        \\pred p()
        \\theorem t: p()
        \\proof
        \\  @base | p() [by cite pAx]
        \\  @conc | p() [by symmetry base]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    const thm = file.decls[1].theorem;
    // the label token spans just `base` (no `@`), so it matches the bare ref
    try testing.expectEqualStrings("base", source[thm.local.steps[0].label.start..thm.local.steps[0].label.end]);
    const conc = thm.local.steps[1].body.claim;
    try testing.expectEqualStrings("symmetry", source[conc.rule.start..conc.rule.end]);
    // the reference is bare `base`, no sigil
    try testing.expectEqualStrings("base", source[conc.refs[0].start..conc.refs[0].end]);
}

test "fact citations use the kind-agnostic `cite` rule word" {
    const source =
        \\pred p()
        \\axiom pAx: p()
        \\theorem t1: p()
        \\proof
        \\  @conc | p() [by cite pAx]
        \\qed
        \\theorem t2: p()
        \\proof
        \\  @conc | p() [by cite t1]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    // `cite` cites both an axiom and a theorem — the kernel picks the arm by resolved kind.
    const c1 = file.decls[2].theorem.local.steps[0].body.claim;
    try testing.expectEqualStrings("cite", source[c1.rule.start..c1.rule.end]);
    try testing.expectEqual(1, c1.refs.len);
    const c2 = file.decls[3].theorem.local.steps[0].body.claim;
    try testing.expectEqualStrings("cite", source[c2.rule.start..c2.rule.end]);
}

test "the schema slot records how it was written: a head after the rule, or parenthesized" {
    const source =
        \\theory peano <<< "std/peano.b4m"
        \\theorem t: p()
        \\proof
        \\  @a | p() [using specialize h(x) r]
        \\  @b | p() [using instantiation s(x)]
        \\  @c | p() [using theory(peano) f]
        \\  @d | p() [by definition(1) g]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    const steps = file.decls[1].theorem.local.steps;
    try testing.expectEqual(.head, steps[0].body.claim.schema_form);
    try testing.expectEqual(.head, steps[1].body.claim.schema_form);
    try testing.expectEqual(.parenthesized, steps[2].body.claim.schema_form);
    try testing.expectEqual(.parenthesized, steps[3].body.claim.schema_form);
}

test "`axiom`/`theorem` are NO LONGER citation rule words" {
    const source =
        \\pred p()
        \\axiom pAx: p()
        \\theorem t: p()
        \\proof
        \\  @c | p() [by axiom pAx]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    _ = try p.parseFile();
    try testing.expect(sink.list.items.len > 0);
    try testing.expect(std.mem.indexOf(u8, sink.list.items[0].message, "no longer a citation rule") != null);
}

test "consecutive claim steps: a following label is not swallowed as a ref" {
    const source =
        \\pred p()
        \\theorem t: p()
        \\proof
        \\  @a | p() [by cite x]
        \\  @b | p() [by modus_ponens a a]
        \\  @c | p() [by hypothesis b]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    const steps = file.decls[1].theorem.local.steps;
    try testing.expectEqual(3, steps.len);
    try testing.expectEqual(1, steps[0].body.claim.refs.len);
    try testing.expectEqual(2, steps[1].body.claim.refs.len);
    try testing.expectEqual(1, steps[2].body.claim.refs.len);
}

test "by/using keyword: records the kind + enforces the vocabulary partition" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // a kernel rule under `by` and an accelerant under `using` both parse clean, and the
    // Claim records which keyword introduced the step.
    {
        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena,
            \\pred p()
            \\theorem t: p()
            \\proof
            \\  @a | p() [by cite x]
            \\  @b | p() [using specialize head]
            \\qed
        , &sink);
        const file = try p.parseFile();
        try testing.expectEqual(0, sink.list.items.len);
        const steps = file.decls[1].theorem.local.steps;
        try testing.expectEqual(ast.Step.Claim.Kind.by, steps[0].body.claim.kind);
        try testing.expectEqual(ast.Step.Claim.Kind.using, steps[1].body.claim.kind);
    }
    // `using` on a KERNEL rule is rejected at parse.
    {
        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena, "pred p()\ntheorem t: p()\nproof\n  @a | p() [using axiom x]\nqed", &sink);
        _ = try p.parseFile();
        try testing.expect(sink.list.items.len >= 1);
    }
    // `by` on an ACCELERANT (here `model`, and a bare accelerant word) is rejected at parse.
    {
        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena, "pred p()\ntheorem t: p()\nproof\n  @a | p() [by tautology]\nqed", &sink);
        _ = try p.parseFile();
        try testing.expect(sink.list.items.len >= 1);
    }
}

test "ZERO-ary predicates write their parens; the bare form is rejected" {
    const source =
        \\pred q()
        \\pred r()
        \\axiom both: q() -> r()
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    try testing.expectEqual(3, file.decls.len);
    try testing.expectEqual(0, file.decls[0].pred.local.params.len);
    try testing.expectEqual(0, file.decls[1].pred.local.params.len);

    // a predicate ALWAYS writes its parameter list, so bare `pred p` is an error —
    // one spelling serves the declaration, a use, a schema parameter, and an argument.
    var bare_sink: Diagnostics.Sink = .init(arena);
    var bare: Parser = .init(arena, "pred p", &bare_sink);
    _ = bare.parseFile() catch {};
    try testing.expectEqual(1, bare_sink.list.items.len);
}

test "error recovery: two bad declarations yield two diagnostics" {
    const source =
        \\sort Nat
        \\axiom bad forall x: Nat; x = x
        \\const ZERO: Nat
        \\axiom worse: x =
        \\sort other
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    const file = try p.parseFile();
    try testing.expectEqual(2, sink.list.items.len);
    try testing.expectEqualStrings("expected ':', got 'forall'", sink.list.items[0].message);
    // recovery still parsed the good declarations
    try testing.expectEqual(3, file.decls.len);
}

test "deep nesting: the expression machine is not bounded by the C stack" {
    // ~100k-deep inputs of each recursion-driving shape (paren groups, right-assoc
    // implies chain, not chain). The recursive-descent parser this replaced overflowed
    // the C stack around ~10k frames on these; the continuation machine must not.
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const depth = 100_000;
    inline for (.{
        .{ "(", "p", ")" }, // ((((p))))
        .{ "p -> ", "p", "" }, // p -> p -> … -> p
        .{ "(not ", "p", ")" }, // (not (not … p))
    }) |shape| {
        var src: std.ArrayList(u8) = .empty;
        for (0..depth) |_| try src.appendSlice(arena, shape[0]);
        try src.appendSlice(arena, shape[1]);
        for (0..depth) |_| try src.appendSlice(arena, shape[2]);

        var sink: Diagnostics.Sink = .init(arena);
        var p: Parser = .init(arena, src.items, &sink);
        _ = try p.parseExpr();
        try testing.expectEqual(0, sink.list.items.len);
    }
}

test "an import no qualifier mentions is an error; a model block's qualifier counts as a use" {
    // The check is SYNTACTIC: `used` means some token carries the namespace as a `ns.`
    // qualifier. That is what makes a `model` block's mappings count without the parser
    // knowing anything about models — and why the six engine sites that resolve a qualifier
    // to a target need no instrumentation.
    const source =
        \\theory used_by_sort <<< "a.b4m"
        \\theory used_by_model <<< "b.b4m"
        \\theory dead <<< "c.b4m"
        \\sort G = used_by_sort.G
        \\model M {
        \\  used_by_model.G: G
        \\}
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    _ = try p.parseFile();

    try testing.expectEqual(1, sink.list.items.len);
    try testing.expect(std.mem.indexOf(u8, sink.list.items[0].message, "'dead'") != null);
    try testing.expect(std.mem.indexOf(u8, sink.list.items[0].message, "never used") != null);
    // the PATH is in the message: a misspelled path is the costly form of this bug
    try testing.expect(std.mem.indexOf(u8, sink.list.items[0].message, "c.b4m") != null);
    // reported at the DECLARATION, not at end-of-file
    try testing.expectEqual(std.mem.indexOf(u8, source, "dead").?, sink.list.items[0].offset);
}

test "a theory-rule argument marks an import used: `using theory(I) thm` writes no `I.` qualifier" {
    // 86 aata sites cite across a file boundary this way, and the namespace appears with NO
    // dot — so `stamp`'s dotted split never sees it and the `isTheoryRule` arm must mark it.
    // A CLI fixture cannot isolate this (the citer needs the imported SORT too, which marks
    // the import used via its qualifier), so the unit test is the only place it is guarded.
    const source =
        \\theory cited_only <<< "a.b4m"
        \\sort T
        \\theorem t: forall a: T; a = a
        \\proof
        \\  @conclusion |
        \\    forall a: T; a = a
        \\    [using theory(cited_only) someFact]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    _ = try p.parseFile();
    // no unused-import diagnostic: the citation is the use.
    for (sink.list.items) |d| try testing.expect(std.mem.indexOf(u8, d.message, "never used") == null);
}

test "the unused-import check sleeps without an interner (fmt/query parse this way)" {
    const source =
        \\theory dead <<< "c.b4m"
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .init(arena, source, &sink);
    _ = try p.parseFile();
    // ids are `.none` under plain `init`, so every qualifier would collide on one key;
    // the check is the engine's, not a formatter's.
    try testing.expectEqual(0, sink.list.items.len);
}

test "a definition block synthesizes one consistency obligation per clause pair" {
    // The obligation is DETERMINISTIC from source text (no unification, no generated names).
    // `f(a, ZERO)` / `f(a, succ(n))` matches in slot 2, so each clause's condition is an
    // equation on the POSITIONAL binder `arg2` — never on the declared param `n`, which the
    // step clause SHADOWS (`succ(n)` would otherwise generate the nonsense `n = succ(n)`).
    const source =
        \\sort N
        \\const Z: N
        \\oper s(a: N) => N
        \\oper f(a: N, n: N) => N:
        \\  f(a, Z) = a;
        \\  f(a, s(n)) = s(n).
        \\  consistency: _
        \\  totality(peano): fCovers
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);

    // find `f`'s declaration and its consistency record
    var cons: ?ast.Consistency = null;
    for (file.decls) |d| switch (d) {
        .oper => |fu| switch (fu) {
            .local => |l| if (std.mem.eql(u8, ip.stringBytes(l.name.name), "f")) {
                cons = l.consistency;
            },
            .alias => {},
        },
        else => {},
    };
    const c = cons orelse return error.TestUnexpectedResult;

    // 2 clauses -> 1 pair -> 1 entry, 1 obligation
    try testing.expectEqual(@as(usize, 2), c.arms);
    try testing.expectEqual(@as(usize, 1), c.entries.len);
    try testing.expectEqual(@as(usize, 1), c.obligations.len);
    try testing.expect(c.entries[0] == null); // `_`

    // the obligation's SHAPE: forall … ; (cond and cond) -> rhs = rhs
    var e = c.obligations[0];
    var binders: usize = 0;
    while (e.* == .quant) : (binders += 1) e = e.quant.body;
    try testing.expect(binders > 0);
    try testing.expectEqual(ast.Expr.BinOp.implies, e.binary.op);
    try testing.expectEqual(ast.Expr.BinOp.and_op, e.binary.lhs.binary.op);
    try testing.expectEqual(ast.Expr.BinOp.equal, e.binary.rhs.binary.op);

    // each condition is `arg2 = <pattern>`, on the positional binder
    const c0 = e.binary.lhs.binary.lhs;
    const c1 = e.binary.lhs.binary.rhs;
    try testing.expectEqual(ast.Expr.BinOp.equal, c0.binary.op);
    try testing.expectEqualStrings("arg2", ip.stringBytes(c0.binary.lhs.name.name));
    try testing.expectEqualStrings("Z", ip.stringBytes(c0.binary.rhs.name.name));
    try testing.expectEqualStrings("arg2", ip.stringBytes(c1.binary.lhs.name.name));
    try testing.expectEqualStrings("s", ip.stringBytes(c1.binary.rhs.call.callee.name));

    // the consequent equates the two arms' RIGHT-hand sides: `a` and `s(n)`
    try testing.expectEqualStrings("a", ip.stringBytes(e.binary.rhs.binary.lhs.name.name));
    try testing.expectEqualStrings("s", ip.stringBytes(e.binary.rhs.binary.rhs.call.callee.name));
}

test "collectRecursiveCalls finds every self-call on the RHS, in order" {
    // fib's step arm calls TWICE at different arguments, which is why the collector exists:
    // one obligation per call would need both, and `findApplication` stops at the first.
    const source =
        \\sort Nat
        \\const ZERO: Nat
        \\const ONE: Nat
        \\oper succ(n: Nat) => Nat
        \\oper add(a: Nat, b: Nat) => Nat
        \\oper sub(a: Nat, b: Nat) => Nat
        \\oper fib(n: Nat) => Nat:
        \\  fib(n) = add(fib(sub(n, ONE)), fib(sub(n, succ(ONE)))).
        \\  termination(peano): {fibIsGrounded, fibGrounded}
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    const file = try p.parseFile();

    var fib_name: ?Token = null;
    var clause: ?*const ast.Expr = null;
    for (file.decls) |d| switch (d) {
        .oper => |fu| switch (fu) {
            .local => |l| if (std.mem.eql(u8, ip.stringBytes(l.name.name), "fib")) {
                fib_name = l.name;
            },
            .alias => {},
        },
        // the clause is staged as an axiom; its formula is what we walk. Take the FIRST one:
        // a `termination:` declaration also stages the generated predicate's own clause, so
        // keeping the last would walk `fibGrounded`'s body instead of `fib`'s.
        .axiom => |a| switch (a) {
            .local => |l| if (clause == null) {
                clause = l.formula;
            },
            else => {},
        },
        else => {},
    };
    const nm = fib_name orelse return error.TestUnexpectedResult;
    const cl = clause orelse return error.TestUnexpectedResult;

    // the staged axiom is `forall …; fib(n) = add(fib(…), fib(…))`; walk to the RHS
    // (the clause writes the DECLARED binder `n`: a recursive block may not rename it, since a
    // rename makes the generated predicate's base branch reflexive — see the binder-agreement
    // check in `parseWellformedness`)
    var body = cl;
    while (body.* == .quant) body = body.quant.body;
    const rhs = clauseRhs(body) orelse return error.TestUnexpectedResult;

    var calls: std.ArrayList(ast.Expr.Call) = .empty;
    try collectRecursiveCalls(arena, rhs, nm, &calls);
    // TWO calls, and neither is the LHS's own `fib(k)` — the RHS only
    try testing.expectEqual(@as(usize, 2), calls.items.len);
}

test "a QUALIFIED call of the same name is not a self-call" {
    // `rational.add` inside the block defining `add` is the imported operation, not a
    // recursion, so the block owes no `termination:`.
    const source =
        \\theory rational <<< "std/rational.b4m"
        \\sort Nat
        \\sort Rat = rational.Rat
        \\sort RatPoly
        \\oper coeff(p: RatPoly, i: Nat) => Rat
        \\oper add(p: RatPoly, q: RatPoly) => RatPoly:
        \\  coeff(add(p, q), i) = rational.add(coeff(p, i), coeff(q, i)).
        \\  existence: addExists,
        \\  uniqueness: addIsDetermined
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    _ = try p.parseFile();
    for (sink.list.items) |d| std.debug.print("  @{d}: {s}\n", .{ d.offset, d.message });
    try testing.expectEqual(0, sink.list.items.len);
}

test "a clause variable's case does not matter" {
    const source =
        \\sort S
        \\sort N
        \\pred has(x: S, n: N)
        \\oper size(A: S) => N:
        \\  has(A, size(A)) when exists n: N; has(A, n).
        \\  existence: ex,
        \\  uniqueness: uq
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);
    var quantified = false;
    for (file.decls) |d| {
        if (d != .axiom) continue;
        const f = d.axiom.local.formula;
        if (f.* == .quant and std.mem.eql(u8, p.text(f.quant.binders[0].name), "A")) quantified = true;
    }
    try testing.expect(quantified);
}

test "an ARROW-guarded clause states its condition like `when` does" {
    // A clause may write its guard as a leading antecedent rather than with `when`. The parser
    // desugars `when` to exactly that shape, so the two mean the same thing and the obligation
    // must read both — otherwise such a block could not state an obligation at all ("a
    // definition clause must be an equation").
    const source =
        \\sort R
        \\sort Nat
        \\const zeroR: R
        \\const z: Nat
        \\oper pick(a: R, k: Nat) => R:
        \\  pick(a, z) = a;
        \\  (not (k = z)) -> pick(a, k) = zeroR.
        \\  consistency: _
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    const file = try p.parseFile();
    try testing.expectEqual(0, sink.list.items.len);

    var cons: ?ast.Consistency = null;
    for (file.decls) |d| switch (d) {
        .oper => |fu| switch (fu) {
            .local => |l| if (std.mem.eql(u8, ip.stringBytes(l.name.name), "pick")) {
                cons = l.consistency;
            },
            .alias => {},
        },
        else => {},
    };
    const c = cons orelse return error.TestUnexpectedResult;
    try testing.expectEqual(@as(usize, 1), c.obligations.len);

    var e = c.obligations[0];
    while (e.* == .quant) e = e.quant.body;
    // `(arg2 = z and not (arg2 = z)) -> a = zeroR`: clause 0's pattern, then clause 1's
    // antecedent read THROUGH the arrow, its `k` renamed to the slot the pattern fills; the
    // consequent is the two right-hand sides.
    try testing.expectEqual(ast.Expr.BinOp.implies, e.binary.op);
    try testing.expectEqual(ast.Expr.BinOp.and_op, e.binary.lhs.binary.op);
    try testing.expect(e.binary.lhs.binary.rhs.* == .not);
    try testing.expectEqual(ast.Expr.BinOp.equal, e.binary.rhs.binary.op);
    try testing.expectEqualStrings("a", ip.stringBytes(e.binary.rhs.binary.lhs.name.name));
    try testing.expectEqualStrings("zeroR", ip.stringBytes(e.binary.rhs.binary.rhs.name.name));
}

test "a DECLARED name is a symbol whatever its case, not a clause variable" {
    // CASING IS ONLY A CONVENTION — nothing enforces it, and the style guide prescribes
    // lower-case for `pi`/`e`/`i`. So `collectClauseVars` must ask what the file DECLARED
    // rather than read the first character: `const zeroF` here is a symbol, and quantifying
    // over it produced `forall i; forall zeroF; …` in the synthesized obligation.
    const source =
        \\sort N
        \\sort P
        \\const zeroF: N
        \\oper coeff(p: P, i: N) => N
        \\oper mono(k: N) => P:
        \\  coeff(mono(k), i) = zeroF.
        \\  existence: mExists,
        \\  uniqueness: mUnique
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    const file = try p.parseFile();

    // the lower-case CONST is registered as a declared name
    const zero_id = try ip.internString("zeroF");
    try testing.expect(p.declared_names.contains(zero_id));

    // and the synthesized existence obligation does NOT bind it. `i` is a genuine clause
    // variable and still binds; `zeroF` must not appear as a binder anywhere.
    var determ: ?ast.Determinacy = null;
    for (file.decls) |d| switch (d) {
        .oper => |fu| switch (fu) {
            .local => |l| if (std.mem.eql(u8, ip.stringBytes(l.name.name), "mono")) {
                determ = l.determinacy;
            },
            .alias => {},
        },
        else => {},
    };
    const ob = determ orelse return error.TestUnexpectedResult;
    const ex = ob.existence_obligation orelse return error.TestUnexpectedResult;
    try testing.expect(!bindsName(ex, zero_id));
    try testing.expect(bindsName(ex, try ip.internString("i")));
}

/// Does `e` bind `want` at some quantifier? Test helper for the casing regression above.
fn bindsName(e: *const ast.Expr, want: InternPool.StrId) bool {
    return switch (e.*) {
        .quant => |q| {
            for (q.binders) |b| if (b.name.name == want) return true;
            return bindsName(q.body, want);
        },
        .binary => |b| bindsName(b.lhs, want) or bindsName(b.rhs, want),
        .not => |n| bindsName(n.operand, want),
        .call => |c| {
            for (c.args) |a| if (bindsName(a, want)) return true;
            return false;
        },
        else => false,
    };
}

test "a symbol alias is a forward and may go unused; a sort alias may not" {
    // A `pred`/`oper`/`const` alias carries its origin's definition under this file's
    // spelling, so a root forwards a sub-theory's definition by aliasing the symbol alone.
    const source =
        \\theory lib <<< "a.b4m"
        \\sort T = lib.T
        \\sort Dead = lib.Dead
        \\pred forwarded = lib.forwarded
        \\oper forwardedOper = lib.forwardedOper
        \\const FORWARDED = lib.FORWARDED
        \\theorem t: forall a: T; a = a
        \\proof
        \\  @conclusion |
        \\    forall a: T; a = a
        \\    [by cite someFact]
        \\qed
    ;
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var ip: InternPool = try .init(arena);
    var sink: Diagnostics.Sink = .init(arena);
    var p: Parser = .initInterning(arena, source, &sink, &ip);
    _ = try p.parseFile();

    var unused: usize = 0;
    for (sink.list.items) |d| if (std.mem.indexOf(u8, d.message, "never used") != null) {
        unused += 1;
        try testing.expect(std.mem.indexOf(u8, d.message, "'Dead'") != null);
    };
    try testing.expectEqual(1, unused);
}
