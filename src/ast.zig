//! Surface AST for .b4m files. Arena-allocated tree; nodes reference source
//! tokens for diagnostics. Terms and formulas share one Expr type — the
//! elaborator sorts them out by sort. Lambdas exist only here, never in
//! kernel terms.

const std = @import("std");
const Token = @import("lexer.zig").Token;
const perf = @import("perf.zig");
const Canvas = @import("Canvas.zig");

// RENDERING. Each node type has a `render(out)` that writes it back as canonical source (what
// `2b4m fmt` prints). It reads the tree AS WRITTEN, from a surface parse
// (`Parser.initSurface`). A construct that fits on the line stays on it; one that does not
// breaks at its outermost operator, every operand at one indent.
const Error = Canvas.Error;

/// Where an expression sits: `indent` is where its continuation lines start, `tail` how many
/// columns the caller still has to write after it on its last line, `paren` whether the
/// grammar needs it parenthesized there, which only a generated tree, having recorded no
/// parentheses, leaves to the renderer.
pub const Place = struct { indent: usize, tail: usize = 0, paren: bool = false };

/// Write `items` as `open a, b, c close`, one per line when the list does not fit.
fn renderList(out: *Canvas, open: []const u8, items: []const []const u8, close: []const u8, place: Place) Error!void {
    var len = open.len + close.len;
    for (items, 0..) |item, i| len += item.len + @as(usize, if (i == 0) 0 else 2);
    const flat = out.fits(len + place.tail);
    try out.text(open);
    for (items, 0..) |item, i| {
        if (!flat) out.line(place.indent + 2) else if (i != 0) out.space();
        try out.text(item);
        if (i + 1 != items.len) try out.text(",");
    }
    try out.text(close);
}

/// Write names separated by `, `.
fn renderNames(out: *Canvas, names: []const Token) Error!void {
    for (names, 0..) |name, i| {
        if (i != 0) {
            try out.text(",");
            out.space();
        }
        try out.token(name);
    }
}

/// A binder `x: S` or an INLINE-REFINED binder `x: S where inH` — the optional
/// `guard` predicate-NAME mints an anonymous refined sort (`S` narrowed by inH,
/// applied to the binder variable). Bare pred name; conjunctions use a `macro` pred.
/// `inferred`: a DEFINITION CLAUSE's free name, quantified by the parser with NO sort (`sort`
/// is a placeholder — the name token itself). The elaborator settles it: a name the file
/// declares is that global (the quantifier dissolves), else a clause variable whose sort is
/// read off its first use. Always alone in its quantifier node.
pub const Binder = struct {
    name: Token,
    sort: Token,
    guard: ?Token = null,
    inferred: bool = false,

    /// `a, b: S where p, k: Nat` — binders sharing one written sort are one group.
    fn renderGroups(binders: []const Binder, out: *Canvas) Error!void {
        for (binders, 0..) |b, i| {
            try out.token(b.name);
            const more = i + 1 < binders.len;
            if (!more or !binders[i + 1].sharesGroup(b)) {
                try out.text(":");
                out.space();
                try out.token(b.sort);
                if (b.guard) |g| {
                    out.space();
                    try out.text("where");
                    out.space();
                    try out.token(g);
                }
            }
            if (more) {
                try out.text(",");
                out.space();
            }
        }
    }

    /// Is `self` written in `other`'s `names: sort` group? Parsed binders share the sort's
    /// token; generated ones, whose tokens have no position, share a sort and guard by name.
    fn sharesGroup(self: Binder, other: Binder) bool {
        if (self.sort.start != self.sort.end or other.sort.start != other.sort.end) return self.sort.start == other.sort.start;
        if (!sameName(self.sort, other.sort)) return false;
        const a = self.guard orelse return other.guard == null;
        const b = other.guard orelse return false;
        return sameName(a, b);
    }

    fn sameName(a: Token, b: Token) bool {
        return a.tag == b.tag and a.name == b.name and a.qualifier == b.qualifier;
    }

    /// How many columns `renderGroups` takes on one line.
    fn groupsWidth(binders: []const Binder, out: *const Canvas) usize {
        var len: usize = 0;
        for (binders, 0..) |b, i| {
            len += out.widthOf(b.name);
            const more = i + 1 < binders.len;
            if (!more or !binders[i + 1].sharesGroup(b)) {
                len += ": ".len + out.widthOf(b.sort);
                if (b.guard) |g| len += " where ".len + out.widthOf(g);
            }
            if (more) len += ", ".len;
        }
        return len;
    }

    /// A declaration's parameter list, `(a: S, b: T where p)`.
    fn renderParams(params: []const Binder, out: *Canvas, place: Place) Error!void {
        const items = try out.arena.alloc([]const u8, params.len);
        for (params, items) |p, *item| {
            const guard = if (p.guard) |g| try std.mem.concat(out.arena, u8, &.{ " where ", out.spelling(g) }) else "";
            item.* = try std.mem.concat(out.arena, u8, &.{ out.spelling(p.name), ": ", out.spelling(p.sort), guard });
        }
        try renderList(out, "(", items, ")", place);
    }
};

/// A schema parameter. Three KINDS, distinguished by shape rather than by a keyword — the
/// parser decides on one-token lookahead after the name (see `parseSchemaParams`):
///
///     x: Nat                      VALUE   — `:` follows the name
///     prop(Nat)   prop()          PRED    — `(` follows, nothing after `)`
///     f(Item) => Item             OPER    — `(` follows, `=>` after `)`
///
/// A PRED carries no result sort because it cannot have one: a predicate always yields a
/// proposition, structurally — `ast.Pred.local` has no result field (unlike `Oper.local`), the
/// parser's `pred` arm has no `fat_arrow`, and `FetchTask.assembleSig` stores `Index.none` for
/// it. Writing `=> Prop` would state what the shape already implies.
///
/// The kind is CARRIED, not inferred. It used to be read off `arg_sorts.len == 0`, which made
/// `(prop: Nat)` — a typo for `(prop(Nat))` — silently become a VALUE param whose error
/// surfaced far away, inside the schema's own body at the first `prop(x)`.
pub const SchemaParam = struct {
    name: Token,
    kind: Kind,

    pub const Kind = union(enum) {
        value: Token, // the sort
        pred: []const Token, // argument sorts; result is Prop, implicitly
        oper: struct { args: []const Token, result: Token },
    };

    /// The parameter's argument sorts — empty for a value param. (A value param is the only
    /// kind that is not applied, so "no arguments" and "is a value" coincide; code that only
    /// needs the arity can use this and ignore the kind.)
    pub fn argSorts(self: SchemaParam) []const Token {
        return switch (self.kind) {
            .value => &.{},
            .pred => |a| a,
            .oper => |f| f.args,
        };
    }

    /// The parameter's result sort token, or null for a PRED (whose result is `Prop` and has no
    /// token — callers that sort-check a result must treat null as "the proposition marker").
    pub fn resultSort(self: SchemaParam) ?Token {
        return switch (self.kind) {
            .value => |t| t,
            .pred => null,
            .oper => |f| f.result,
        };
    }

    fn renderAll(params: []const SchemaParam, out: *Canvas, place: Place) Error!void {
        const items = try out.arena.alloc([]const u8, params.len);
        for (params, items) |p, *item| item.* = try p.written(out);
        try renderList(out, "(", items, ")", place);
    }

    /// `x: Nat`, `prop(Nat)` or `f(Item) => Item`
    fn written(self: SchemaParam, out: *Canvas) Error![]const u8 {
        var buf: std.ArrayList(u8) = .empty;
        try buf.appendSlice(out.arena, out.spelling(self.name));
        if (self.kind == .value) {
            try buf.appendSlice(out.arena, ": ");
            try buf.appendSlice(out.arena, out.spelling(self.kind.value));
            return buf.items;
        }
        try buf.append(out.arena, '(');
        for (self.argSorts(), 0..) |s, i| {
            if (i != 0) try buf.appendSlice(out.arena, ", ");
            try buf.appendSlice(out.arena, out.spelling(s));
        }
        try buf.append(out.arena, ')');
        if (self.kind == .oper) {
            try buf.appendSlice(out.arena, " => ");
            try buf.appendSlice(out.arena, out.spelling(self.kind.oper.result));
        }
        return buf.items;
    }
};

/// Create a syntax node. Every `ast.Expr` is made here, so `--perf` counts each one, by the code
/// that made it (`source`) and by what it is for (synthetic or natural; see `perf.zig`).
pub fn createExpr(arena: std.mem.Allocator, comptime source: perf.Source) std.mem.Allocator.Error!*Expr {
    perf.syntaxNode(source);
    return arena.create(Expr);
}

pub const Expr = union(enum) {
    name: Token,
    call: Call,
    binary: Binary,
    not: Not,
    quant: Quant,
    lambda: Lambda,

    pub const Call = struct { callee: Token, args: []const *const Expr };
    // `iff` is SURFACE-ONLY sugar: the parser records it, elaboration desugars
    // `P iff Q` to `(P -> Q) and (Q -> P)`. It never reaches the kernel term
    // language (term.BinOp stays and/or/implies).
    pub const BinOp = enum { implies, and_op, or_op, iff, equal, not_equal };
    pub const Binary = struct {
        op: BinOp,
        tok: Token,
        lhs: *const Expr,
        rhs: *const Expr,
        /// set when this node was wrapped in explicit parentheses in the
        /// source. Used only to enforce the mixed-boolean-operator paren rule
        /// during parsing; ignored everywhere else.
        paren: bool = false,
    };
    pub const Not = struct {
        tok: Token,
        operand: *const Expr,
        /// see Binary.paren
        paren: bool = false,
    };
    pub const Quant = struct {
        q: enum { forall, exists },
        tok: Token,
        binders: []const Binder,
        body: *const Expr,
        /// wrapped in explicit parentheses in the source; only `fmt` reads it
        paren: bool = false,

        fn word(self: Quant) []const u8 {
            return if (self.q == .forall) "forall" else "exists";
        }
    };
    pub const Lambda = struct {
        tok: Token,
        binders: []const Binder,
        body: *const Expr,
        /// see Quant.paren
        paren: bool = false,
    };

    /// Where the expression's first token starts (a parenthesis around it has no position).
    pub fn start(self: *const Expr) u32 {
        var e = self;
        while (true) switch (e.*) {
            .name => |t| return t.start,
            .call => |c| return c.callee.start,
            .binary => |b| e = b.lhs,
            .not => |n| return n.tok.start,
            .quant => |q| return q.tok.start,
            .lambda => |l| return l.tok.start,
        };
    }

    fn isParenthesized(self: *const Expr) bool {
        return switch (self.*) {
            .name, .call => false,
            inline else => |x| x.paren,
        };
    }

    /// How many columns the expression takes on one line.
    pub fn flatWidth(self: *const Expr, out: *const Canvas) usize {
        const parens: usize = if (self.isParenthesized()) 2 else 0;
        return parens + switch (self.*) {
            .name => |t| out.widthOf(t),
            .call => |c| blk: {
                var len = out.widthOf(c.callee) + 2;
                for (c.args, 0..) |a, i| len += a.flatWidth(out) + @as(usize, if (i == 0) 0 else 2);
                break :blk len;
            },
            .binary => |b| b.lhs.widthAs(needsParens(b.op, b.lhs, .left), out) +
                b.rhs.widthAs(needsParens(b.op, b.rhs, .right), out) + opWord(b.op).len + 2,
            .not => |n| "not ".len + n.operand.widthAs(n.operand.needsParensUnderNot(), out),
            .quant => |q| q.word().len + 1 + Binder.groupsWidth(q.binders, out) + "; ".len + q.body.flatWidth(out),
            .lambda => |l| "fun ".len + Binder.groupsWidth(l.binders, out) + " => ".len + l.body.flatWidth(out),
        };
    }

    /// `flatWidth`, with the parentheses `paren` adds where the tree records none.
    fn widthAs(self: *const Expr, paren: bool, out: *const Canvas) usize {
        return self.flatWidth(out) + @as(usize, if (paren and !self.isParenthesized()) 2 else 0);
    }

    const Side = enum { left, right };

    /// Must `child`, as the `side` operand of a binary `op`, be parenthesized to read back as
    /// the same tree (see `Parser.parseExpr` and `requireExplicit`)? A different boolean
    /// operator, or a `not`, under a boolean operator is; `->` nests to the right and the other
    /// boolean operators to the left; a comparison's operands are unary; a quantifier or
    /// lambda is bare only as the right side of `->`.
    fn needsParens(op: BinOp, child: *const Expr, side: Side) bool {
        switch (child.*) {
            .name, .call => return false,
            .not => return isBoolean(op),
            .quant, .lambda => return !(op == .implies and side == .right),
            .binary => |inner| {
                if (!isBoolean(op)) return true;
                if (!isBoolean(inner.op)) return false;
                if (inner.op != op) return true;
                return if (op == .implies) side == .left else side == .right;
            },
        }
    }

    /// Must the expression be parenthesized as the operand of `not`, which binds tightest?
    fn needsParensUnderNot(self: *const Expr) bool {
        return switch (self.*) {
            .binary, .quant, .lambda => true,
            .name, .call, .not => false,
        };
    }

    /// An operator is written from its node, since a generated one has no token text.
    fn opWord(op: BinOp) []const u8 {
        return switch (op) {
            .implies => "->",
            .and_op => "and",
            .or_op => "or",
            .iff => "iff",
            .equal => "=",
            .not_equal => "!=",
        };
    }

    fn isBoolean(op: BinOp) bool {
        return switch (op) {
            .implies, .and_op, .or_op, .iff => true,
            .equal, .not_equal => false,
        };
    }

    pub fn render(self: *const Expr, out: *Canvas, place: Place) Error!void {
        const paren = place.paren or self.isParenthesized();
        const flat = out.fits(self.widthAs(place.paren, out) + place.tail);
        if (!paren) return self.renderBare(out, .{ .indent = place.indent, .tail = place.tail }, flat);
        try out.text("(");
        try self.renderBare(out, .{ .indent = place.indent + 1, .tail = place.tail + 1 }, flat);
        try out.text(")");
    }

    /// `render` without the node's own parentheses. `flat` keeps it on one line.
    fn renderBare(self: *const Expr, out: *Canvas, place: Place, flat: bool) Error!void {
        switch (self.*) {
            .name => |t| try out.token(t),
            .not => |n| {
                try out.reach(n.tok.start);
                try out.text("not");
                out.space();
                try n.operand.render(out, .{ .indent = place.indent, .tail = place.tail, .paren = n.operand.needsParensUnderNot() });
            },
            .call => |c| {
                try out.token(c.callee);
                try renderArgs(c.args, out, place, flat);
            },
            .quant => |q| {
                try out.reach(q.tok.start);
                try out.text(q.word());
                out.space();
                try Binder.renderGroups(q.binders, out);
                try out.text(";");
                try renderBody(q.body, out, place, flat);
            },
            .lambda => |l| {
                try out.reach(l.tok.start);
                try out.text("fun");
                out.space();
                try Binder.renderGroups(l.binders, out);
                out.space();
                try out.text("=>");
                try renderBody(l.body, out, place, flat);
            },
            .binary => |b| switch (b.op) {
                .equal, .not_equal => {
                    try b.lhs.render(out, .{ .indent = place.indent, .tail = opWord(b.op).len + 1, .paren = needsParens(b.op, b.lhs, .left) });
                    out.space();
                    try out.reach(b.tok.start);
                    try out.text(opWord(b.op));
                    const indent = place.indent + 2;
                    if (flat) out.space() else out.line(indent);
                    try b.rhs.render(out, .{ .indent = indent, .tail = place.tail, .paren = needsParens(b.op, b.rhs, .right) });
                },
                .implies, .and_op, .or_op, .iff => try self.renderChain(out, place, flat),
            },
        }
    }

    /// A quantifier's or lambda's body. Consecutive quantifier headers share a line while they
    /// fit; the body they introduce starts its own.
    fn renderBody(body: *const Expr, out: *Canvas, place: Place, flat: bool) Error!void {
        if (flat) {
            out.space();
            return body.render(out, place);
        }
        if (body.* == .quant and !body.quant.paren) {
            const q = body.quant;
            out.space();
            if (out.fits(q.word().len + 1 + Binder.groupsWidth(q.binders, out) + 1)) return body.renderBare(out, place, false);
            out.line(place.indent);
            return body.render(out, place);
        }
        const indent = place.indent + 2;
        out.line(indent);
        try body.render(out, .{ .indent = indent, .tail = place.tail });
    }

    /// A run of one boolean operator: `->` nests to the right, the others to the left. Broken,
    /// each operand takes a line and the operator ends it.
    fn renderChain(self: *const Expr, out: *Canvas, place: Place, flat: bool) Error!void {
        const op = self.binary.op;
        var operands: std.ArrayList(*const Expr) = .empty;
        var operators: std.ArrayList(Token) = .empty;
        var e = self;
        while (e == self or (e.* == .binary and e.binary.op == op and !e.binary.paren)) {
            const b = e.binary;
            try operators.append(out.arena, b.tok);
            try operands.append(out.arena, if (op == .implies) b.lhs else b.rhs);
            e = if (op == .implies) b.rhs else b.lhs;
        }
        try operands.append(out.arena, e);
        if (op != .implies) {
            std.mem.reverse(*const Expr, operands.items);
            std.mem.reverse(Token, operators.items);
        }
        for (operands.items, 0..) |operand, i| {
            const last = i == operators.items.len;
            // `->`'s operands are left sides but the last; the others' are right sides but the first
            const side: Side = if (op == .implies) (if (last) .right else .left) else (if (i == 0) .left else .right);
            try operand.render(out, .{
                .indent = place.indent,
                .tail = if (last) place.tail else opWord(op).len + 1,
                .paren = needsParens(op, operand, side),
            });
            if (last) break;
            out.space();
            try out.reach(operators.items[i].start);
            try out.text(opWord(op));
            if (flat) out.space() else out.line(place.indent);
        }
    }

    /// `(a, b)`. Too long, the arguments fill: one that does not fit starts the next line.
    fn renderArgs(args: []const *const Expr, out: *Canvas, place: Place, flat: bool) Error!void {
        try out.text("(");
        for (args, 0..) |a, i| {
            const last = i + 1 == args.len;
            const tail = if (last) place.tail + 1 else 1;
            if (i != 0) out.space();
            if (!flat and !out.fits(a.flatWidth(out) + tail)) out.line(place.indent + 2);
            try a.render(out, .{ .indent = place.indent + 2, .tail = tail });
            if (!last) try out.text(",");
        }
        try out.text(")");
    }

    fn argsWidth(args: []const *const Expr, out: *const Canvas) usize {
        if (args.len == 0) return 0;
        var len: usize = "()".len + (args.len - 1) * ", ".len;
        for (args) |a| len += a.flatWidth(out);
        return len;
    }
};

pub const Step = struct {
    label: Token,
    body: Body,

    pub const Body = union(enum) {
        claim: Claim,
        assume: Block,
        fix: FixBlock,
        unpack: UnpackBlock,
        case: CaseBlock,
    };
    pub const Claim = struct {
        formula: *const Expr,
        /// which justification keyword introduced this step: `by` for the kernel
        /// primitives (pure inference, always checked), `using` for accelerants
        /// (engine proof-generation: accelerants + `instantiation` + `model`). The
        /// parser enforces the vocabulary partition; dispatch keys on `rule`, not this.
        kind: Kind,
        rule: Token,
        /// The token after the rule word, in one of two written forms (`schema_form` says which):
        /// a HEAD — `instantiation NAME(args)`, `specialize HEAD(args)` — or a PARENTHESIZED
        /// selector — `model(M)`, `theory(I)`, `polynomial(peano)`, `definition(N)`.
        schema: ?Token,
        /// How `schema` was written, so a renderer reprints it without matching on the rule
        /// word. A producer building an `instantiation`/`specialize` step sets `.head`.
        schema_form: SchemaForm = .parenthesized,
        args: []const *const Expr,
        refs: []const Token,
        /// `arithmetic ... fallback(<thm>)`: a manually-proven theorem to cite
        /// as the certificate when the certifier chain declines (instead of the
        /// hard error). Keeps the step kernel-checked. Arithmetic-only for now.
        fallback: ?Token = null,
        /// `[using model(M) definition(N) src.f]` — the cited fact is a DEFINITION BLOCK's
        /// clause N (zero-indexed) rather than a named theorem. Only `model`/`import` carry
        /// this; the plain `definition` RULE keeps its arm in `schema`, since it has no `(M)`
        /// competing for the slot.
        definition_arm: ?usize = null,
        /// the `N` of `definition(N)`; null where the arm is 0 by being left out
        definition_number: ?Token = null,
        /// `[using model(M) src.thm arithmetic(A <- B) …]`: steps of `tactic` about
        /// `source`'s sort, in the transfer and the lemmas it re-proves, cite `target`'s laws.
        substitutions: []const Substitution = &.{},

        pub const Substitution = struct { tactic: Token, source: Token, target: Token };

        pub const Kind = enum { by, using };
        pub const SchemaForm = enum { head, parenthesized };

        fn render(self: Claim, out: *Canvas, indent: usize) Error!void {
            try self.formula.render(out, .{ .indent = indent });
            out.line(indent);
            try self.renderJustification(out, indent);
        }

        /// `[by rule refs]`. Too long, it fills: a word that does not fit starts the next line.
        fn renderJustification(self: Claim, out: *Canvas, indent: usize) Error!void {
            const arena = out.arena;
            // one word, with the instantiation arguments written straight after it
            const Word = struct { text: []const u8, args: []const *const Expr = &.{}, at: u32 = 0 };
            var words: std.ArrayList(Word) = .empty;

            const rule = out.spelling(self.rule);
            // a transferred schema's arguments follow its NAME, every other rule's follow the rule
            const after_ref = self.args.len != 0 and self.refs.len != 0 and self.refs[0].start < self.args[0].start();
            const head: []const u8 = if (self.schema) |s| switch (self.schema_form) {
                .head => try std.mem.concat(arena, u8, &.{ rule, " ", try out.labelSpelling(s) }),
                .parenthesized => try std.mem.concat(arena, u8, &.{ rule, "(", try out.labelSpelling(s), ")" }),
            } else rule;
            try words.append(arena, .{
                .text = try std.mem.concat(arena, u8, &.{ "[", @tagName(self.kind), " ", head }),
                .args = if (after_ref) &.{} else self.args,
                .at = self.rule.start,
            });
            if (self.fallback) |f| try words.append(arena, .{
                .text = try std.mem.concat(arena, u8, &.{ "fallback(", out.spelling(f), ")" }),
                .at = f.start,
            });
            if (self.definition_arm) |arm| try words.append(arena, .{
                .text = if (self.definition_number == null) "definition" else try std.fmt.allocPrint(arena, "definition({d})", .{arm}),
            });
            for (self.refs, 0..) |r, i| {
                const takes_args = after_ref and r.start < self.args[0].start() and
                    (i + 1 == self.refs.len or self.refs[i + 1].start > self.args[0].start());
                try words.append(arena, .{
                    .text = try out.labelSpelling(r),
                    .args = if (takes_args) self.args else &.{},
                    .at = r.start,
                });
            }

            for (self.substitutions) |s| try words.append(arena, .{
                .text = try std.mem.concat(arena, u8, &.{ out.spelling(s.tactic), "(", out.spelling(s.source), " <- ", out.spelling(s.target), ")" }),
                .at = s.tactic.start,
            });

            // A rule's HEAD stays on the rule's line, however long: `[by cite X]`,
            // `[using theory(m) X]`, `[using model(M) src.X]`, so a grep for the rule and the name
            // finds every citation. (`specialize X` and `instantiation X` carry their head in the
            // first word already.) What follows the head still wraps.
            const head_is_first_ref = self.refs.len != 0 and self.fallback == null and self.definition_arm == null and
                (std.mem.eql(u8, rule, "cite") or std.mem.eql(u8, rule, "theory") or std.mem.eql(u8, rule, "model"));
            for (words.items, 0..) |word, i| {
                const tail: usize = if (i + 1 == words.items.len) 1 else 0;
                const len = word.text.len + Expr.argsWidth(word.args, out) + tail;
                if (i != 0) {
                    out.space();
                    if (!(i == 1 and head_is_first_ref) and !out.fits(len)) out.line(indent + 2);
                }
                try out.reach(word.at);
                const flat = out.fits(len);
                try out.text(word.text);
                if (word.args.len != 0)
                    try Expr.renderArgs(word.args, out, .{ .indent = if (i == 0) indent else indent + 2, .tail = tail }, flat);
            }
            try out.text("]");
        }
    };

    /// `@label |` on its own line, then the body two columns in.
    pub fn render(self: Step, out: *Canvas, indent: usize) Error!void {
        try renderLabel(self.label, out, indent);
        const at = indent + 2;
        switch (self.body) {
            .claim => |c| try c.render(out, at),
            .case => |c| try c.render(out, at),
            .assume => |b| try renderAssume(b.formula, b.steps, b.close, out, at),
            .fix => |b| {
                try out.reach(b.name.start);
                try out.text("fix ");
                try Binder.renderGroups(&.{.{ .name = b.name, .sort = b.sort }}, out);
                try renderBlock(b.steps, b.close, out, at);
            },
            .unpack => |b| {
                try out.reach(b.name.start);
                try out.text("unpack ");
                try Binder.renderGroups(&.{.{ .name = b.name, .sort = b.sort }}, out);
                out.space();
                try out.text("from");
                out.space();
                try out.reach(b.from.start);
                try out.text(try out.labelSpelling(b.from));
                try renderBlock(b.steps, b.close, out, at);
            },
        }
    }

    fn renderLabel(label: Token, out: *Canvas, indent: usize) Error!void {
        out.line(indent);
        try out.reach(label.start);
        try out.text("@");
        try out.text(try out.labelSpelling(label));
        out.space();
        try out.text("|");
        out.line(indent + 2);
    }

    fn renderAssume(formula: *const Expr, steps: []const Step, close: ?Token, out: *Canvas, indent: usize) Error!void {
        try out.reach(formula.start());
        try out.text("assume");
        out.space();
        try formula.render(out, .{ .indent = indent + 2, .tail = " {".len });
        try renderBlock(steps, close, out, indent);
    }

    /// ` { steps }`, its brace closing at `indent`.
    fn renderBlock(steps: []const Step, close: ?Token, out: *Canvas, indent: usize) Error!void {
        out.space();
        try out.text("{");
        for (steps) |s| try s.render(out, indent + 2);
        try renderClose(close, out, indent);
    }

    fn renderClose(close: ?Token, out: *Canvas, indent: usize) Error!void {
        // a comment after the last step belongs to the block, so it keeps the steps' indent
        out.line(indent + 2);
        if (close) |c| try out.reach(c.start);
        out.line(indent);
        try out.text("}");
    }
    // `close` on each block is its `}` in the source; null for a generated block.
    pub const Block = struct { formula: *const Expr, steps: []const Step, close: ?Token = null };
    pub const FixBlock = struct { name: Token, sort: Token, steps: []const Step, close: ?Token = null };
    pub const UnpackBlock = struct { name: Token, sort: Token, from: Token, steps: []const Step, close: ?Token = null };
    /// `case disj { arm* }` — eliminate the disjunction proved by step
    /// `disj`, one `arm` per (left-nested) disjunct, all arms concluding the
    /// step's goal. Sugar for a hand-written (nested) `common_conclusion`.
    pub const CaseBlock = struct {
        /// the shared goal every arm concludes (stated on the step line)
        goal: *const Expr,
        disj: Token,
        arms: []const Arm,
        close: ?Token = null,
        /// one arm: `label| assume <disjunct> { steps }`
        pub const Arm = struct { label: Token, assumption: *const Expr, steps: []const Step, close: ?Token = null };

        fn render(self: CaseBlock, out: *Canvas, indent: usize) Error!void {
            try self.goal.render(out, .{ .indent = indent });
            out.line(indent);
            try out.reach(self.disj.start);
            try out.text("case ");
            try out.reach(self.disj.start);
            try out.text(try out.labelSpelling(self.disj));
            out.space();
            try out.text("{");
            for (self.arms) |arm| {
                try renderLabel(arm.label, out, indent + 2);
                try renderAssume(arm.assumption, arm.steps, arm.close, out, indent + 4);
            }
            try renderClose(self.close, out, indent);
        }
    };
};

/// A re-export alias `<kind> name = target` — binds a LOCAL name to an entity that lives
/// under `target` (a qualified `ns.origin` or a same-file name). Uniform + GUARD-FREE: a
/// sort's `where` guard is NOT here — a guarded sort is `Sort.guarded`, a distinct variant
/// (the grammar only allows `where` on a sort, so no alias kind but sort ever carried one).
/// "Identity by origin": resolution binds `name` to `target`'s existing entity, mints
/// nothing (see memory `alias-collapse`).
pub const Alias = struct {
    name: Token,
    target: Token,

    /// `keyword name = target`
    fn render(self: Alias, out: *Canvas, keyword: []const u8) Error!void {
        try renderKeyword(out, keyword, self.name);
        out.space();
        try out.text("=");
        out.space();
        try out.token(self.target);
    }
};

/// `keyword name`, after any comment written before the name.
fn renderKeyword(out: *Canvas, keyword: []const u8, name: Token) Error!void {
    try out.reach(name.start);
    try out.text(keyword);
    out.space();
    try out.token(name);
}

/// `sort N` (root) | `sort N = T` (re-export) | `sort N = T where p` (refined/predicated).
pub const Sort = union(enum) {
    local: Token, // the sort's name
    alias: Alias,
    /// `sort H = G where inH` — a PREDICATED SORT: carrier `parent` narrowed by `guard`
    /// (a unary pred name). Every use injects the guard (hypothesis at binders, obligation
    /// at applications).
    guarded: struct { name: Token, parent: Token, guards: []const Token },

    pub fn render(self: Sort, out: *Canvas) Error!void {
        switch (self) {
            .local => |name| try renderKeyword(out, "sort", name),
            .alias => |a| try a.render(out, "sort"),
            .guarded => |g| {
                try (Alias{ .name = g.name, .target = g.parent }).render(out, "sort");
                for (g.guards, 0..) |guard, i| {
                    out.space();
                    try out.text(if (i == 0) "where" else "and");
                    out.space();
                    try out.token(guard);
                }
            },
        }
    }
};

pub const Constant = union(enum) {
    local: struct {
        name: Token,
        sort: Token,
        /// a DEFINITION BLOCK's sections and the block as written; see `Oper`. A const has no
        /// arguments to descend on, so it never carries `termination:`.
        consistency: ?Consistency = null,
        determinacy: ?Determinacy = null,
        totality: ?Totality = null,
        definition: ?Definition = null,
    },
    alias: Alias,

    pub fn render(self: Constant, out: *Canvas) Error!void {
        switch (self) {
            .alias => |a| try a.render(out, "const"),
            .local => |l| {
                try renderKeyword(out, "const", l.name);
                try out.text(":");
                out.space();
                try out.token(l.sort);
                if (l.definition) |d| try d.render(out);
            },
        }
    }
};

pub const Oper = union(enum) {
    local: struct {
        name: Token,
        params: []const Binder,
        result: Token,
        requires: ?*const Expr,
        /// A DEFINITION BLOCK's `consistency:` list, else null for a bare declaration or a
        /// single-clause block (no pairs, nothing to declare). See `Consistency`.
        consistency: ?Consistency = null,
        /// An IMPLICIT definition block's `existence:` / `uniqueness:` pair, else null. Only
        /// `oper` can be implicitly defined: a `pred` gets both obligations for free, since it
        /// is total (existence) and determined pointwise by any condition on it (uniqueness).
        /// See `Determinacy` and design/definition-wellformedness.md.
        determinacy: ?Determinacy = null,
        /// A RECURSIVE definition block's `termination(<theory>):` list, else null. See
        /// `Termination`.
        termination: ?Termination = null,
        /// A definition block's `totality(<theory>):` declaration, else null — absent both when
        /// the arms cover propositionally (nothing owed) and on a single-arm block. See
        /// `Totality`.
        totality: ?Totality = null,
        /// the definition block AS WRITTEN, else null for a bare declaration. See `Definition`.
        definition: ?Definition = null,
    },
    alias: Alias,

    pub fn render(self: Oper, out: *Canvas) Error!void {
        const l = switch (self) {
            .alias => |a| return a.render(out, "oper"),
            .local => |l| l,
        };
        try renderKeyword(out, "oper", l.name);
        const result_width = " => ".len + out.widthOf(l.result) + @as(usize, if (l.definition != null) 1 else 0);
        if (l.params.len != 0) try Binder.renderParams(l.params, out, .{ .indent = 0, .tail = result_width });
        out.space();
        try out.text("=>");
        out.space();
        try out.token(l.result);
        if (l.requires) |guard| {
            const tail: usize = if (l.definition != null) 1 else 0;
            out.space();
            if (!out.fits("requires ".len + guard.flatWidth(out) + tail)) out.line(2);
            try out.text("requires");
            out.space();
            try guard.render(out, .{ .indent = 4, .tail = tail });
        }
        if (l.definition) |d| try d.render(out);
    }
};

pub const Pred = union(enum) {
    local: struct {
        name: Token,
        params: []const Binder,
        consistency: ?Consistency = null,
        totality: ?Totality = null,
        definition: ?Definition = null,
    },
    alias: Alias,

    pub fn render(self: Pred, out: *Canvas) Error!void {
        switch (self) {
            .alias => |a| try a.render(out, "pred"),
            .local => |l| {
                try renderKeyword(out, "pred", l.name);
                try Binder.renderParams(l.params, out, .{ .indent = 0, .tail = if (l.definition != null) 1 else 0 });
                if (l.definition) |d| try d.render(out);
            },
        }
    }
};

/// A definition block AS WRITTEN: its clauses, then its sections in source order. The checker
/// reads the DESUGARED form instead (one `axiom` per clause plus the `Consistency`,
/// `Termination`, … declarations with their synthesized obligations); this is what a renderer
/// prints.
pub const Definition = struct {
    clauses: []const Clause,
    sections: []const Section,
    /// written on the declaration: `pred p(x: T) iff body`, `oper f(x: T) => U = body` or
    /// `const C: T = body`; its one clause (`p(x) iff body`, `f(x) = body`, `C = body`) is built
    /// by the parser
    short: bool = false,

    /// `body` or `body when guard`
    pub const Clause = struct {
        body: *const Expr,
        guard: ?*const Expr,

        fn render(self: Clause, out: *Canvas, tail: usize) Error!void {
            out.line(2);
            try out.reach(self.body.start());
            const guard = self.guard orelse return self.body.render(out, .{ .indent = 4, .tail = tail });
            const guard_width = " when ".len + guard.flatWidth(out) + tail;
            const flat = out.fits(self.body.flatWidth(out) + guard_width);
            try self.body.render(out, .{ .indent = 4 });
            if (flat) out.space() else out.line(4);
            try out.text("when");
            out.space();
            try guard.render(out, .{ .indent = 6, .tail = tail });
        }
    };

    /// `:` after the declaration's header, its clauses, then its sections in canonical order.
    fn render(self: Definition, out: *Canvas) Error!void {
        if (self.short) {
            const clause = self.clauses[0].body.binary;
            const body = clause.rhs;
            out.space();
            try out.text(if (clause.op == .iff) "iff" else "=");
            if (out.fits(body.flatWidth(out))) out.space() else out.line(2);
            try out.reach(body.start());
            return body.render(out, .{ .indent = 2 });
        }
        try out.text(":");
        for (self.clauses, 0..) |c, i| {
            try c.render(out, 1);
            try out.text(if (i + 1 == self.clauses.len) "." else ";");
        }
        // The sections are independent obligations, so the parser takes them in any order. One
        // order here keeps diffs stable: what the clauses say about each other, then about the
        // domain, then about the recursion, then what an implicit block owes.
        for (std.enums.values(std.meta.Tag(Section.Body))) |kind| {
            for (self.sections) |s| if (s.body == kind) try s.render(out);
        }
    }

    pub const Section = struct {
        /// the section word itself (`consistency`, `totality`, …)
        keyword: Token,
        /// the `(<theory>)` selector, where one is written
        theory: ?Token = null,
        body: Body,

        pub const Body = union(enum) {
            /// one per clause pair; null = `_`
            consistency: []const ?Token,
            totality: Token,
            /// one per clause; null = `_`
            termination: []const ?Termination.Pair,
            existence: Token,
            uniqueness: Token,
        };

        fn render(self: Section, out: *Canvas) Error!void {
            out.line(2);
            try out.token(self.keyword);
            if (self.theory) |t| {
                try out.text("(");
                try out.token(t);
                try out.text(")");
            }
            try out.text(":");
            out.space();
            switch (self.body) {
                .totality, .uniqueness => |name| try out.token(name),
                .existence => |name| {
                    try out.token(name);
                    try out.text(",");
                },
                .consistency => |entries| for (entries, 0..) |entry, i| {
                    const text = if (entry) |name| out.spelling(name) else "_";
                    try renderEntry(out, text, i + 1 == entries.len);
                },
                .termination => |entries| for (entries, 0..) |entry, i| {
                    const text = if (entry) |pair|
                        try std.mem.concat(out.arena, u8, &.{ "{", out.spelling(pair.theorem), ", ", out.spelling(pair.predicate), "}" })
                    else
                        "_";
                    try renderEntry(out, text, i + 1 == entries.len);
                },
            }
        }

        fn renderEntry(out: *Canvas, text: []const u8, last: bool) Error!void {
            if (!out.fits(text.len + 1)) out.line(4);
            try out.text(text);
            if (last) return;
            try out.text(",");
            out.space();
        }
    };
};

/// What a definition block declares about its clauses AGREEING where they overlap: one entry
/// per unordered clause PAIR in canonical (lexicographic) order — `(0,1)`, `(0,2)`, …
/// `(1,2)`, … A `null` entry is `_`: discharge that pair with `definition_consistency` rather
/// than a named theorem.
///
/// `arms` is kept so a consumer can recompute the pairing without re-reading the clauses: the
/// parser already validated `entries.len == arms*(arms-1)/2`, and the pair for position `p`
/// is derived from `arms` alone.
/// A definition block's IMPLICIT-case obligations: the theorems that earn the right to call an
/// implicit characterization a definition rather than an assumption.
///
/// `existence` discharges "a value with this property exists" — without it the symbol may
/// denote nothing and the block is inconsistent. `uniqueness` discharges
/// "at most one value has it" — without it the property picks out a SET, so the symbol is
/// underdetermined, which is an axiom's job rather than a definition's.
///
/// Both are REQUIRED on an implicit block, and both are stated about the PROPERTY rather than
/// about the macro symbol — they must be, or they are circular.
/// A recursive definition's TERMINATION declaration: `termination(<theory>): _, _, {thm, pred}`.
///
/// Positional over the whole block — one entry per arm. A `_` marks a TERMINATING arm (no
/// recursive call), and its condition becomes an antecedent of the obligation. A named entry
/// marks a recursive arm and carries two names: the theorem the author proves, and the
/// predicate the checker generates from the arm's call sites.
///
/// See design/definition-wellformedness.md's WELL-FOUNDEDNESS section — notably that the obligation
/// names no ordering and no induction principle, so how to prove it is the author's choice.
pub const Termination = struct {
    /// the theory supplying the sort's machinery; `.none` name when not written
    theory: ?Token = null,
    /// one per arm, in source order. Null = `_`, a terminating arm.
    entries: []const ?Pair,
    /// The SYNTHESIZED obligation per NAMED entry, same order and length as `entries` (null
    /// where the entry is `_`): the statement the named theorem must match. Generated from the
    /// clauses so the author never writes it, as with `Consistency.obligations`.
    obligations: []const ?*const Expr = &.{},

    pub const Pair = struct {
        /// the theorem the author writes
        theorem: Token,
        /// the predicate the checker generates (`fibGrounded` for `fib`)
        predicate: Token,
    };
};

/// A definition block's COVERAGE declaration: `totality(<theory>): <theorem>`.
///
/// `consistency:` asks whether the arms AGREE where they overlap; this asks whether they COVER
/// the domain. A block can satisfy the first and fail the second — its arms never overlapping,
/// so every consistency pair is vacuous, while some input matches no arm at all and the symbol
/// is left UNDETERMINED there. That is what a definition exists to rule out and an axiom exists
/// to disclose.
///
/// Only present when the arms do NOT cover propositionally. Where they do — two-way
/// complementarity, a predicate split, `swap`'s three-way — the block owes nothing and this
/// stays null. See `Parser.conditionsCoverPropositionally`.
pub const Totality = struct {
    /// the theory supplying the sort's coverage machinery; null when not written
    theory: ?Token = null,
    /// the theorem the author proves
    theorem: Token,
    /// the SYNTHESIZED statement it must match: the arms' conditions disjoined. Generated from
    /// the clauses so the author never writes it.
    obligation: ?*const Expr = null,
};

pub const Determinacy = struct {
    existence: Token,
    uniqueness: Token,

    /// The obligation each named theorem must state, synthesized from the clauses so the
    /// author never writes it. See design/definition-wellformedness.md for the shapes.
    existence_obligation: ?*const Expr = null,
    uniqueness_obligation: ?*const Expr = null,
};

pub const Consistency = struct {
    arms: usize,
    entries: []const ?Token,
    /// The SYNTHESIZED obligation per pair, same order as `entries`: the statement a named
    /// theorem must match, and the goal a `_` entry is discharged against. Generated from the
    /// clauses so it is deterministic from source text — the author never writes it.
    obligations: []const *const Expr = &.{},

    /// The clause pair at list position `p`, in the canonical order the parser enforces.
    pub fn pairAt(self: Consistency, p: usize) struct { i: usize, j: usize } {
        var n: usize = 0;
        var i: usize = 0;
        while (i < self.arms) : (i += 1) {
            var j: usize = i + 1;
            while (j < self.arms) : (j += 1) {
                if (n == p) return .{ .i = i, .j = j };
                n += 1;
            }
        }
        unreachable; // p < entries.len == arms*(arms-1)/2, checked at parse
    }
};

/// The stated proposition of an axiom/theorem/hole. `params` non-null ⇒ it is a SCHEMA (a
/// parametric template — `axiom foo(prop(T)): …`); the parser sets it from the
/// optional `(params)`, so "a schema is an axiom with params" is a downstream reading, not a
/// separate decl kind. A theorem wraps a `Fact` + its proof steps.
/// `cites` is the CITATION on a `hole` — `hole name cites "locator": formula`. A cited hole
/// is still a hole (it is reported, and the kernel treats it as an assumption), but it does
/// not FAIL a strict check: the citation is the claim that some external source vouches for
/// it, which this checker cannot verify and therefore discloses instead. Null on an axiom or
/// theorem, and on a bare hole — which strict mode still rejects.
pub const Fact = struct {
    name: Token,
    formula: *const Expr,
    params: ?[]const SchemaParam = null,
    cites: ?Token = null,
    /// WHICH OF THE THREE PROOF-CARRYING DECLARATIONS this is. The kernel sees no difference —
    /// all three have fact kind `theorem` and the same proof obligation — so this rides on the
    /// surface declaration, not on `InternPool.Fact.Kind`. What differs is reachability and
    /// when the proof is demanded:
    ///
    /// - `theorem`:  citable anywhere, and a root of demand (proved for being declared).
    ///               Owes an `intheory` manifest entry.
    /// - `lemma`:    citable from its own file only, and DEMAND-DRIVEN — proved where a
    ///               citation pulls on it, so one nothing cites is an error.
    /// - `exercise`: citable by NOTHING, and a root of demand. For a file whose job is to
    ///               exercise what it names (an `examples.b4m`) rather than to publish it:
    ///               depending on an example should be impossible, not merely discouraged.
    visibility: Visibility = .theorem,
    /// A `definition f(x, y): clause` as written: the symbol, the head's variables and the
    /// clause. Null for every other fact. `name` is then the mangled clause name
    /// `definition{f}{0}`, and `formula` the clause closed over the head's variables.
    defines: ?Defines = null,
    /// A clause the engine wrote from a recursive definition (its grounded predicate): a transcription
    /// of the recursive arm's call sites, which states nothing at the arguments those calls exclude,
    /// so it owes none of their guards.
    generated: bool = false,

    pub const Defines = struct {
        symbol: Token,
        params: []const Token,
        clause: *const Expr,
        /// an implicit clause's `existence:` / `uniqueness:` theorems, as a block declares them
        existence: ?Token = null,
        uniqueness: ?Token = null,
    };

    /// `keyword name(params) cites "…": formula`, the formula on its own line when it does not
    /// fit after the name.
    fn render(self: Fact, out: *Canvas, keyword: []const u8) Error!void {
        if (self.defines) |d| {
            try renderKeyword(out, "definition", d.symbol);
            if (d.params.len != 0) {
                try out.text("(");
                try renderNames(out, d.params);
                try out.text(")");
            }
            try out.text(":");
            out.space();
            if (!out.fits(d.clause.flatWidth(out))) out.line(2);
            try d.clause.render(out, .{ .indent = 2 });
            if (d.existence) |e| {
                out.line(2);
                try out.text("existence:");
                out.space();
                try out.token(e);
                try out.text(",");
            }
            if (d.uniqueness) |u| {
                out.line(2);
                try out.text("uniqueness:");
                out.space();
                try out.token(u);
            }
            return;
        }
        try renderKeyword(out, keyword, self.name);
        // a generated schema may take no parameters, which is written as a plain fact
        if (self.params) |params| if (params.len != 0) {
            const tail: usize = if (self.cites) |c| " cites :".len + out.widthOf(c) else 1;
            try SchemaParam.renderAll(params, out, .{ .indent = 0, .tail = tail });
        };
        if (self.cites) |c| {
            out.space();
            try out.text("cites");
            out.space();
            try out.token(c);
        }
        try out.text(":");
        out.space();
        if (!out.fits(self.formula.flatWidth(out))) out.line(2);
        try self.formula.render(out, .{ .indent = 2 });
    }
};

pub const Visibility = enum { theorem, lemma, exercise };

pub const Axiom = union(enum) {
    local: Fact,
    alias: Alias,

    /// `keyword` is `axiom` or `hole`, which share this type.
    pub fn render(self: Axiom, out: *Canvas, keyword: []const u8) Error!void {
        switch (self) {
            .local => |f| try f.render(out, keyword),
            .alias => |a| try a.render(out, keyword),
        }
    }
};

pub const Theorem = union(enum) {
    local: struct {
        fact: Fact,
        steps: []const Step,
        /// the closing `qed` of a source-written proof, which ends the declaration's span;
        /// null for a proof an accelerant or the prover generated
        qed: ?Token = null,
        /// the `proof` keyword that ends the statement; null as for `qed`
        proof: ?Token = null,
    },
    alias: Alias,

    pub fn render(self: Theorem, out: *Canvas) Error!void {
        const l = switch (self) {
            .alias => |a| return a.render(out, "fact"),
            .local => |l| l,
        };
        try l.fact.render(out, @tagName(l.fact.visibility));
        out.line(0);
        if (l.proof) |t| try out.reach(t.start);
        try out.text("proof");
        for (l.steps) |s| try s.render(out, 2);
        // a comment after the last step belongs to the proof, so it keeps the steps' indent
        out.line(2);
        if (l.qed) |t| try out.reach(t.start);
        out.line(0);
        try out.text("qed");
    }
};

pub const Decl = union(enum) {
    /// `import ns <<< "path.b4m"` — binds a namespace to a loaded file
    import: struct { ns: Token, path: Token },
    /// `forward name` — a manifest entry: promises `name` is defined later in
    /// this file as a theorem (checked at end of file; nothing else)
    forward: struct { name: Token },
    sort: Sort,
    constant: Constant,
    /// `macro NAME[(params)] = expr` — a transparent (macro) abbreviation: every
    /// use expands to the body at elaboration (with actual args substituted for the
    /// params); the kernel never sees the name. `params` empty = nullary.
    /// `macro f(a, b) = body` — a transparent MACRO. Params are bare NAMES (no sorts): the
    /// args arrive already elaborated and are substituted by name, so the body's own
    /// elaboration types everything; a declared sort would be a second, redundant source.
    macro: struct { name: Token, params: []const Token, value: *const Expr },
    oper: Oper,
    pred: Pred,
    /// `fact NAME = ns.target` — RE-EXPORT of a named fact, whatever its origin kind.
    /// ALIAS-ONLY: there is no `fact X: <formula>` local form, because a local claim always
    /// HAS a kind (`axiom` = this theory's own primitive, `theorem` = proved, `hole` =
    /// unproved, `hole … cites` = assumed on an external authority). The kind of an alias is
    /// the TARGET's property, which the alias cannot know and nothing checked — so restating
    /// it was redundant and went stale (it was wrong in 10 of std/'s 2345 aliases). See
    /// `--axioms` resolves every fact to its origin and reports the true
    /// kind there, so nothing is lost.
    fact: Alias,
    axiom: Axiom,
    /// `hole name: formula` — an aspirational placeholder, accepted like an axiom but
    /// disclosed as a hole (default mode rejects; --draft allows). Same shape as Axiom.
    ///
    /// `hole name cites "locator": formula` — a CITED hole: assumed on the authority of an
    /// external source. Still a hole (still reported, still an assumption to the kernel), but
    /// strict mode PASSES it, printing the citation so a reader can check what the checker
    /// cannot. This is the honest home for a borrowed result: `axiom` is for a theory's own
    /// primitives, and relabelling a borrowed result as an axiom is how an unproved step
    /// stops being visible.
    hole: Axiom,
    theorem: Theorem,
    /// `model <Name> { <src>: <tgt> …; <src> <- <localThm> … }` — a model of an imported
    /// theory. The `:` symbol/sort interpretations and the `<-` obligation discharges are
    /// SPLIT into two lists (they resolve against different tables — idents vs facts). NO
    /// carrier/guard header: the model is GUARDED exactly when a sort mapping's TARGET is a
    /// predicated sort. See design/model-design.md.
    model: struct {
        name: Token,
        identifiers: []const IdentMapping,
        obligations: []const Mapping,
        close: ?Token = null,
    },

    pub fn render(self: Decl, out: *Canvas) Error!void {
        switch (self) {
            .import => |d| {
                try renderKeyword(out, "theory", d.ns);
                out.space();
                try out.text("<<<");
                out.space();
                try out.token(d.path);
            },
            .forward => |d| try renderKeyword(out, "intheory", d.name),
            .sort => |s| try s.render(out),
            .constant => |c| try c.render(out),
            .macro => |d| {
                try renderKeyword(out, "macro", d.name);
                if (d.params.len != 0) {
                    try out.text("(");
                    try renderNames(out, d.params);
                    try out.text(")");
                }
                out.space();
                try out.text("=");
                out.space();
                if (!out.fits(d.value.flatWidth(out))) out.line(2);
                try d.value.render(out, .{ .indent = 2 });
            },
            .oper => |o| try o.render(out),
            .pred => |p| try p.render(out),
            .fact => |a| try a.render(out, "fact"),
            .axiom => |a| try a.render(out, "axiom"),
            .hole => |a| try a.render(out, "hole"),
            .theorem => |t| try t.render(out),
            .model => |m| {
                try renderKeyword(out, "model", m.name);
                out.space();
                try out.text("{");
                // the two lists interleave in the source; put them back in the order written
                var i: usize = 0;
                var j: usize = 0;
                while (i < m.identifiers.len or j < m.obligations.len) {
                    out.line(2);
                    if (j == m.obligations.len or
                        (i < m.identifiers.len and m.identifiers[i].mapped().source.start < m.obligations[j].source.start))
                    {
                        try m.identifiers[i].render(out);
                        i += 1;
                    } else {
                        try m.obligations[j].render(out, " <- ");
                        j += 1;
                    }
                }
                try Step.renderClose(m.close, out, 0);
            },
        }
    }

    /// Does the declaration stand alone between blank lines, instead of in a train of its kind?
    /// Models do, and so does every fact that states something; a `fact X = ns.y` alias does not.
    fn standsAlone(self: Decl) bool {
        return switch (self) {
            .axiom, .hole, .theorem, .model => true,
            .import, .forward, .sort, .constant, .macro, .oper, .pred, .fact => false,
        };
    }
};

pub const IdentMapping = union(enum) {
    basic: Mapping,
    refined_sort: struct {
        mapping: Mapping,
        dischargers: []const Token,
    },
    closed_operation: struct {
        mapping: Mapping,
        closure_facts: []const Token,
    },

    /// The `source : target` pair every form starts with.
    fn mapped(self: IdentMapping) Mapping {
        return switch (self) {
            .basic => |m| m,
            inline else => |x| x.mapping,
        };
    }

    fn render(self: IdentMapping, out: *Canvas) Error!void {
        try self.mapped().render(out, ": ");
        switch (self) {
            .basic => {},
            .refined_sort => |r| {
                try out.text("(");
                try renderNames(out, r.dischargers);
                try out.text(")");
            },
            .closed_operation => |c| {
                out.space();
                try out.text("-|");
                out.space();
                try renderNames(out, c.closure_facts);
            },
        }
    }
};

/// One line in a `model` block. Two forms, distinguished by operator:
///   `src : tgt`       — a SYMBOL/SORT interpretation (`.symbol`): map a source
///                       sort or function/predicate to a local one.
///   `src <- localThm` — an AXIOM OBLIGATION discharge (`.obligation`): the local
///                       fact `localThm` discharges the source axiom `src`.
///   `M@src <- localFact` — the same, for an axiom the source theory's OWN model `M` discharges:
///                       `through` holds the models, outermost first, and `source` is the axiom
///                       as the last model's block spells it.
pub const Mapping = struct {
    through: []const Token = &.{},
    source: Token,
    target: Token,

    fn render(self: Mapping, out: *Canvas, separator: []const u8) Error!void {
        for (self.through) |model| {
            try out.token(model);
            try out.text("@");
        }
        try out.token(self.source);
        try out.text(separator);
        try out.token(self.target);
    }
};

pub const File = struct {
    decls: []const Decl,
    /// What the source holds BESIDES code, in source order. Empty unless the parser was asked
    /// to keep it (`Parser.Settings.trivia`).
    trivia: []const Trivia = &.{},
    /// The name tokens of `theorem`/`lemma`/`exercise` declarations a parse error abandoned.
    /// The error is already reported where it happened, so a later check that misses the
    /// declaration (an `intheory` promise) stays quiet about it rather than cascading.
    abandoned: []const Token = &.{},

    /// The whole file. Between top-level items:
    ///   - a blank line on each side of a comment block, except that one directly above a fact
    ///     or a model belongs to it and touches it;
    ///   - a blank line on each side of a fact or model;
    ///   - a blank line where a train of declarations changes kind, and none within the train;
    ///   - nothing around a literate document's prose, whose fence lines already separate it.
    pub fn render(self: File, out: *Canvas) Error!void {
        const Previous = union(enum) { none, prose, comment, decl: Decl };
        var previous: Previous = .none;
        for (0..self.decls.len + 1) |i| {
            const decl: ?*const Decl = if (i < self.decls.len) &self.decls[i] else null;
            const at: u32 = if (decl) |d| declName(d).start else std.math.maxInt(u32);
            while (out.peekTrivia(at)) |item| {
                out.next_trivia += 1;
                switch (item.kind) {
                    .block => {
                        if (previous == .none or previous == .prose) out.line(0) else out.blank();
                        previous = .comment;
                    },
                    .prose => {
                        out.line(0);
                        previous = .prose;
                    },
                    .trailing => {},
                }
                try out.place(item);
            }
            const d = decl orelse break;
            const apart = switch (previous) {
                .none, .prose => false,
                .comment => !d.standsAlone(),
                .decl => |p| p.standsAlone() or d.standsAlone() or std.meta.activeTag(p) != std.meta.activeTag(d.*),
            };
            if (apart) out.blank() else out.line(0);
            try d.render(out);
            previous = .{ .decl = d.* };
        }
    }
};

/// Non-code source text: comments, and the prose of a literate document. It attaches to no
/// node. `at` is where it starts, and every declaration, step and closing token has a position,
/// so a renderer places each one by emitting whatever starts before the token it is about to
/// write.
pub const Trivia = struct {
    at: u32,
    kind: Kind,

    pub const Kind = union(enum) {
        /// A run of whole-line comments on consecutive lines, as one text: each line without its
        /// `//` (see `commentText`), joined by `\n`. A blank line ends the block, which is the
        /// only thing recorded about whitespace.
        block: []const u8,
        /// a comment after code on the same line, as `commentText`
        trailing: []const u8,
        /// everything outside a literate document's 2b4m blocks, from a closing fence line
        /// through the next opening one
        prose: Token,
    };

    pub fn render(self: Trivia, out: *Canvas) Error!void {
        switch (self.kind) {
            .prose => |t| try out.verbatim(out.spelling(t)),
            .trailing => |text| try renderComment(text, out),
            .block => |text| {
                const indent = out.indent;
                var lines = std.mem.splitScalar(u8, text, '\n');
                while (lines.next()) |line| {
                    try renderComment(line, out);
                    out.line(indent);
                }
            },
        }
    }

    fn renderComment(text: []const u8, out: *Canvas) Error!void {
        try out.text(try std.mem.concat(out.arena, u8, &.{ commentMarker(text), text }));
    }

    /// The text of one `//` comment: the marker and the one space after it removed. A `///` or
    /// `//!` line keeps everything after its first two slashes, so `commentMarker` can tell it
    /// from a comment whose text merely begins with that character.
    pub fn commentText(line: []const u8) []const u8 {
        const rest = std.mem.trimEnd(u8, line[2..], " \t\r");
        if (startsMarked(rest)) return rest;
        return if (std.mem.startsWith(u8, rest, " ")) rest[1..] else rest;
    }

    /// What to write before `text` to turn it back into a comment line.
    pub fn commentMarker(text: []const u8) []const u8 {
        return if (text.len == 0 or startsMarked(text)) "//" else "// ";
    }

    fn startsMarked(text: []const u8) bool {
        const trimmed = std.mem.trimStart(u8, text, " \t");
        return trimmed.len != 0 and (trimmed[0] == '/' or trimmed[0] == '!');
    }
};

// -- per-entity name() accessors (the local/alias union → its declared name token) ---------
pub fn sortName(s: Sort) Token {
    return switch (s) {
        .local => |t| t,
        .alias => |a| a.name,
        .guarded => |g| g.name,
    };
}
pub fn constantName(c: Constant) Token {
    return switch (c) {
        .local => |l| l.name,
        .alias => |a| a.name,
    };
}
pub fn operName(f: Oper) Token {
    return switch (f) {
        .local => |l| l.name,
        .alias => |a| a.name,
    };
}
pub fn predName(p: Pred) Token {
    return switch (p) {
        .local => |l| l.name,
        .alias => |a| a.name,
    };
}
pub fn axiomName(a: Axiom) Token {
    return switch (a) {
        .local => |f| f.name,
        .alias => |al| al.name,
    };
}
pub fn theoremName(t: Theorem) Token {
    return switch (t) {
        .local => |l| l.fact.name,
        .alias => |a| a.name,
    };
}

/// The LOCAL `Fact` if `decl` is a local axiom/theorem/hole (else null — an alias, or a
/// non-fact). `Fact.params != null` ⇒ it is a SCHEMA. For the schema/instance path, which
/// keys off "is this a fact-with-params" rather than a distinct decl kind.
pub fn factOf(decl: *const Decl) ?Fact {
    return switch (decl.*) {
        .axiom, .hole => |a| switch (a) {
            .local => |f| f,
            .alias => null,
        },
        .theorem => |t| switch (t) {
            .local => |l| l.fact,
            .alias => null,
        },
        else => null,
    };
}

/// The re-export `Alias` if `decl` is ANY alias (sort/const/oper/pred/axiom/theorem),
/// else null. For consumers that FOLLOW an alias to its target (query whereis/theorem).
pub fn aliasOf(decl: *const Decl) ?Alias {
    return switch (decl.*) {
        .sort => |s| if (s == .alias) s.alias else null,
        .constant => |c| if (c == .alias) c.alias else null,
        .oper => |f| if (f == .alias) f.alias else null,
        .pred => |p| if (p == .alias) p.alias else null,
        .fact => |a| a,
        .axiom => |a| if (a == .alias) a.alias else null,
        .hole => |a| if (a == .alias) a.alias else null,
        .theorem => |t| if (t == .alias) t.alias else null,
        else => null,
    };
}

/// The NAME token of a declaration — the single token every named decl carries (import→ns,
/// everything else→name). Used to key the by-name AST registry (`Context.ast_index`) and to
/// read the stamped `name` StrId for name-keyed lookups. `forward` is a manifest promise,
/// not a definition — it has a name but is not registry-addressable as a decl.
pub fn declName(decl: *const Decl) Token {
    return switch (decl.*) {
        .import => |d| d.ns,
        .forward => |d| d.name,
        .sort => |s| sortName(s),
        .constant => |c| constantName(c),
        .macro => |d| d.name,
        .oper => |f| operName(f),
        .pred => |p| predName(p),
        .fact => |a| a.name,
        .axiom => |a| axiomName(a),
        .hole => |a| axiomName(a),
        .theorem => |t| theoremName(t),
        .model => |d| d.name,
    };
}

/// One deferred dump action: emit a literal slice, or expand an Expr node.
const DumpAct = union(enum) { text: []const u8, node: *const Expr };

/// Debug/test dump of an Expr as an s-expression. Identifier text comes from source.
/// Iterative (explicit action-stack, no recursion): expanding a node pushes its
/// sub-actions REVERSED so they pop in emission order — output is byte-identical.
pub fn dumpExpr(arena: std.mem.Allocator, w: *std.Io.Writer, source: []const u8, e: *const Expr) std.Io.Writer.Error!void {
    var stack: std.ArrayList(DumpAct) = .empty;
    stack.append(arena, .{ .node = e }) catch return error.WriteFailed;
    while (stack.pop()) |act| switch (act) {
        .text => |s| try w.writeAll(s),
        .node => |node| switch (node.*) {
            .name => |t| try w.writeAll(source[t.start..t.end]),
            .call => |c| {
                // emit: "(callee" arg0-preceded-by-space … ")"
                var acts: std.ArrayList(DumpAct) = .empty;
                const open = std.fmt.allocPrint(arena, "({s}", .{source[c.callee.start..c.callee.end]}) catch return error.WriteFailed;
                acts.append(arena, .{ .text = open }) catch return error.WriteFailed;
                for (c.args) |a| {
                    acts.append(arena, .{ .text = " " }) catch return error.WriteFailed;
                    acts.append(arena, .{ .node = a }) catch return error.WriteFailed;
                }
                acts.append(arena, .{ .text = ")" }) catch return error.WriteFailed;
                pushReversed(arena, &stack, acts.items) catch return error.WriteFailed;
            },
            .binary => |b| {
                const open = std.fmt.allocPrint(arena, "({t} ", .{b.op}) catch return error.WriteFailed;
                pushReversed(arena, &stack, &.{
                    .{ .text = open }, .{ .node = b.lhs }, .{ .text = " " }, .{ .node = b.rhs }, .{ .text = ")" },
                }) catch return error.WriteFailed;
            },
            .not => |n| pushReversed(arena, &stack, &.{
                .{ .text = "(not " }, .{ .node = n.operand }, .{ .text = ")" },
            }) catch return error.WriteFailed,
            .quant => |q| {
                var acts: std.ArrayList(DumpAct) = .empty;
                const open = std.fmt.allocPrint(arena, "({t}", .{q.q}) catch return error.WriteFailed;
                acts.append(arena, .{ .text = open }) catch return error.WriteFailed;
                for (q.binders) |b| {
                    const bt = std.fmt.allocPrint(arena, " {s}:{s}", .{
                        source[b.name.start..b.name.end], source[b.sort.start..b.sort.end],
                    }) catch return error.WriteFailed;
                    acts.append(arena, .{ .text = bt }) catch return error.WriteFailed;
                }
                acts.append(arena, .{ .text = " " }) catch return error.WriteFailed;
                acts.append(arena, .{ .node = q.body }) catch return error.WriteFailed;
                acts.append(arena, .{ .text = ")" }) catch return error.WriteFailed;
                pushReversed(arena, &stack, acts.items) catch return error.WriteFailed;
            },
            .lambda => |l| {
                var acts: std.ArrayList(DumpAct) = .empty;
                acts.append(arena, .{ .text = "(fun" }) catch return error.WriteFailed;
                for (l.binders) |b| {
                    const bt = std.fmt.allocPrint(arena, " {s}:{s}", .{
                        source[b.name.start..b.name.end], source[b.sort.start..b.sort.end],
                    }) catch return error.WriteFailed;
                    acts.append(arena, .{ .text = bt }) catch return error.WriteFailed;
                }
                acts.append(arena, .{ .text = " " }) catch return error.WriteFailed;
                acts.append(arena, .{ .node = l.body }) catch return error.WriteFailed;
                acts.append(arena, .{ .text = ")" }) catch return error.WriteFailed;
                pushReversed(arena, &stack, acts.items) catch return error.WriteFailed;
            },
        },
    };
}

/// Push `acts` onto the action-stack in reverse, so they pop front-to-back.
fn pushReversed(arena: std.mem.Allocator, stack: *std.ArrayList(DumpAct), acts: []const DumpAct) !void {
    var i: usize = acts.len;
    while (i > 0) {
        i -= 1;
        try stack.append(arena, acts[i]);
    }
}

test "Consistency.pairAt walks the canonical pair order" {
    // The order the parser enforces and the entry positions mean: (0,1), (0,2), … (1,2), …
    // Positional entries are only safe if this is exactly what a reader would count.
    const three: Consistency = .{ .arms = 3, .entries = &.{ null, null, null } };
    try std.testing.expectEqual(@as(usize, 0), three.pairAt(0).i);
    try std.testing.expectEqual(@as(usize, 1), three.pairAt(0).j);
    try std.testing.expectEqual(@as(usize, 0), three.pairAt(1).i);
    try std.testing.expectEqual(@as(usize, 2), three.pairAt(1).j);
    try std.testing.expectEqual(@as(usize, 1), three.pairAt(2).i);
    try std.testing.expectEqual(@as(usize, 2), three.pairAt(2).j);

    // the 71-block common case: one pair, (0,1)
    const two: Consistency = .{ .arms = 2, .entries = &.{null} };
    try std.testing.expectEqual(@as(usize, 0), two.pairAt(0).i);
    try std.testing.expectEqual(@as(usize, 1), two.pairAt(0).j);

    // four arms: six pairs, lexicographic throughout
    const four: Consistency = .{ .arms = 4, .entries = &.{ null, null, null, null, null, null } };
    const want = [_][2]usize{ .{ 0, 1 }, .{ 0, 2 }, .{ 0, 3 }, .{ 1, 2 }, .{ 1, 3 }, .{ 2, 3 } };
    for (want, 0..) |w, p| {
        try std.testing.expectEqual(w[0], four.pairAt(p).i);
        try std.testing.expectEqual(w[1], four.pairAt(p).j);
    }
}

test "a generated tree, which records no parentheses, renders with the ones the grammar needs" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const source = "a b c";
    const tok = struct {
        fn at(start: u32) Token {
            return .{ .tag = .identifier, .start = start, .end = start + 1 };
        }
    }.at;
    const a: Expr = .{ .name = tok(0) };
    const b: Expr = .{ .name = tok(2) };
    const c: Expr = .{ .name = tok(4) };
    const op: Token = .{ .tag = .arrow, .start = 0, .end = 0 };
    const ab_imp: Expr = .{ .binary = .{ .op = .implies, .tok = op, .lhs = &a, .rhs = &b } };
    const bc_and: Expr = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &b, .rhs = &c } };
    const bc_eq: Expr = .{ .binary = .{ .op = .equal, .tok = op, .lhs = &b, .rhs = &c } };
    const q: Expr = .{ .quant = .{ .q = .forall, .tok = op, .binders = &.{}, .body = &a } };
    const not_a: Expr = .{ .not = .{ .tok = op, .operand = &a } };
    const cases = [_]struct { e: Expr, want: []const u8 }{
        // `->` nests to the right, so a left `->` is parenthesized and a right one is not
        .{ .e = .{ .binary = .{ .op = .implies, .tok = op, .lhs = &ab_imp, .rhs = &c } }, .want = "(a -> b) -> c" },
        .{ .e = .{ .binary = .{ .op = .implies, .tok = op, .lhs = &c, .rhs = &ab_imp } }, .want = "c -> a -> b" },
        // `and` nests to the left; a different boolean operator is always explicit
        .{ .e = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &a, .rhs = &bc_and } }, .want = "a and (b and c)" },
        .{ .e = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &bc_and, .rhs = &a } }, .want = "b and c and a" },
        .{ .e = .{ .binary = .{ .op = .or_op, .tok = op, .lhs = &bc_and, .rhs = &a } }, .want = "(b and c) or a" },
        // a comparison binds tighter than a boolean operator, and `not` tighter than both
        .{ .e = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &bc_eq, .rhs = &a } }, .want = "b = c and a" },
        .{ .e = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &not_a, .rhs = &b } }, .want = "(not a) and b" },
        .{ .e = .{ .not = .{ .tok = op, .operand = &bc_eq } }, .want = "not (b = c)" },
        // a quantifier is bare only as the right side of `->`
        .{ .e = .{ .binary = .{ .op = .implies, .tok = op, .lhs = &a, .rhs = &q } }, .want = "a -> forall ; a" },
        .{ .e = .{ .binary = .{ .op = .and_op, .tok = op, .lhs = &a, .rhs = &q } }, .want = "a and (forall ; a)" },
    };
    for (cases) |case| {
        var out: Canvas = .init(arena, source, &.{});
        try case.e.render(&out, .{ .indent = 0 });
        try std.testing.expectEqualStrings(case.want, out.out.items);
    }
}
