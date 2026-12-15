//! Surface AST for .b4m files. Arena-allocated tree; nodes reference source
//! tokens for diagnostics. Terms and formulas share one Expr type — the
//! elaborator sorts them out by sort. Lambdas exist only here, never in
//! kernel terms.

const std = @import("std");
const Token = @import("lexer.zig").Token;
const perf = @import("perf.zig");

/// A binder `x: S` or an INLINE-REFINED binder `x: S where inH` — the optional
/// `guard` predicate-NAME mints an anonymous refined sort (`S` narrowed by inH,
/// applied to the binder variable). Bare pred name; conjunctions use a `define`d pred.
/// `inferred`: a DEFINITION CLAUSE's free name, quantified by the parser with NO sort (`sort`
/// is a placeholder — the name token itself). The elaborator settles it: a name the file
/// declares is that global (the quantifier dissolves), else a clause variable whose sort is
/// read off its first use. Always alone in its quantifier node.
pub const Binder = struct { name: Token, sort: Token, guard: ?Token = null, inferred: bool = false };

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
    };
    pub const Lambda = struct { tok: Token, binders: []const Binder, body: *const Expr };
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
        /// selector — `model(M)`, `import(I)`, `polynomial(peano)`, `definition(N)`.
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

        pub const Kind = enum { by, using };
        pub const SchemaForm = enum { head, parenthesized };
    };
    pub const Block = struct { formula: *const Expr, steps: []const Step };
    pub const FixBlock = struct { name: Token, sort: Token, steps: []const Step };
    pub const UnpackBlock = struct { name: Token, sort: Token, from: Token, steps: []const Step };
    /// `case disj { arm* }` — eliminate the disjunction proved by step
    /// `disj`, one `arm` per (left-nested) disjunct, all arms concluding the
    /// step's goal. Sugar for a hand-written (nested) `common_conclusion`.
    pub const CaseBlock = struct {
        /// the shared goal every arm concludes (stated on the step line)
        goal: *const Expr,
        disj: Token,
        arms: []const Arm,
        /// one arm: `label| assume <disjunct> { steps }`
        pub const Arm = struct { label: Token, assumption: *const Expr, steps: []const Step };
    };
};

/// A re-export alias `<kind> name = target` — binds a LOCAL name to an entity that lives
/// under `target` (a qualified `ns.origin` or a same-file name). Uniform + GUARD-FREE: a
/// sort's `where` guard is NOT here — a guarded sort is `Sort.guarded`, a distinct variant
/// (the grammar only allows `where` on a sort, so no alias kind but sort ever carried one).
/// "Identity by origin": resolution binds `name` to `target`'s existing entity, mints
/// nothing (see memory `alias-collapse`).
pub const Alias = struct { name: Token, target: Token };

/// `sort N` (root) | `sort N = T` (re-export) | `sort N = T where p` (refined/predicated).
pub const Sort = union(enum) {
    local: Token, // the sort's name
    alias: Alias,
    /// `sort H = G where inH` — a PREDICATED SORT: carrier `parent` narrowed by `guard`
    /// (a unary pred name). Every use injects the guard (hypothesis at binders, obligation
    /// at applications).
    guarded: struct { name: Token, parent: Token, guards: []const Token },
};

pub const Constant = union(enum) {
    local: struct { name: Token, sort: Token },
    alias: Alias,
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
    },
    alias: Alias,
};

pub const Pred = union(enum) {
    local: struct {
        name: Token,
        params: []const Binder,
        consistency: ?Consistency = null,
        totality: ?Totality = null,
    },
    alias: Alias,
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
/// about the defined symbol — they must be, or they are circular.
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
};

pub const Visibility = enum { theorem, lemma, exercise };

pub const Axiom = union(enum) {
    local: Fact,
    alias: Alias,
};

pub const Theorem = union(enum) {
    local: struct {
        fact: Fact,
        steps: []const Step,
        /// the closing `qed` of a source-written proof, which ends the declaration's span;
        /// null for a proof an accelerant or the prover generated
        qed: ?Token = null,
    },
    alias: Alias,
};

pub const Decl = union(enum) {
    /// `import ns <<< "path.b4m"` — binds a namespace to a loaded file
    import: struct { ns: Token, path: Token },
    /// `forward name` — a manifest entry: promises `name` is defined later in
    /// this file as a theorem (checked at end of file; nothing else)
    forward: struct { name: Token },
    sort: Sort,
    constant: Constant,
    /// `define NAME[(params)] = expr` — a transparent (macro) abbreviation: every
    /// use expands to the body at elaboration (with actual args substituted for the
    /// params); the kernel never sees the name. `params` empty = nullary.
    /// `define f(a, b) = body` — a transparent MACRO. Params are bare NAMES (no sorts): the
    /// args arrive already elaborated and are substituted by name, so the body's own
    /// elaboration types everything; a declared sort would be a second, redundant source.
    define: struct { name: Token, params: []const Token, value: *const Expr },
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
    },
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
};

/// One line in a `model` block. Two forms, distinguished by operator:
///   `src : tgt`       — a SYMBOL/SORT interpretation (`.symbol`): map a source
///                       sort or function/predicate to a local one.
///   `src <- localThm` — an AXIOM OBLIGATION discharge (`.obligation`): the local
///                       fact `localThm` discharges the source axiom `src`.
pub const Mapping = struct {
    source: Token,
    target: Token,
};

pub const File = struct { decls: []const Decl };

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
        .define => |d| d.name,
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
