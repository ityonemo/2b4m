//! Accelerant producers — the per-accelerant half of the `using` framework.
//!
//! An accelerant (`using specialize …`, `using tautology …`, …) is sugar for a GENERATED
//! synthetic schema that the ordinary demand pipeline proves + the kernel re-checks. The
//! re-entry-safe demand PLUMBING (hash-name, front-gate FactKV/IdentKV, registerDecl, rack
//! the instance ProveTask, emit schema_instance) lives ONCE on the `Prove` driver
//! (`demandUsing`/`lowerUsing`). Each accelerant supplies ONLY a PRODUCER: given the citing
//! step, build the synthetic `ast.Decl.schema` + the args to instantiate at + the premise
//! refs to discharge. This file holds the producers + the small synthetic-AST builders they
//! share. See memory `accelerants-emit-ast`.
//!
//! SYNTHETIC AST: nodes carry stamped `.name`/`.qualifier` StrIds (all a consumer reads past
//! parsing) + a dummy loc; formula sub-trees over kernel terms are built with `Delaborate`
//! (term -> ast.Expr). A schema body's args are abstracted into value params by substituting
//! each arg term with a fresh param fvar BEFORE delaborating, so the params appear naturally.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("ast.zig");
const lexer = @import("lexer.zig");
const Token = lexer.Token;
const InternPool = @import("InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("term.zig");
const TermId = term.TermId;
const SortId = term.SortId;
const Delaborate = @import("Engine/ProveTask/Delaborate.zig");
const Verify = @import("Verify.zig");

pub const Site = @import("Accelerants/Site.zig");
pub const Error = Site.Error;

/// What rides in `Claim.schema` for an accelerated tactic — the parser's one overloaded slot.
/// Declared by each tactic as `pub const schema_slot`; the scaffolding reads it at comptime.
pub const SchemaSlot = enum {
    /// the word takes nothing in the slot
    none,
    /// `specialize HEAD(args)`: a forall-quantified fact OR a local step. Must RESOLVE (a typo
    /// is a hard error in both modes) and, when local, seeds a use-all-facts root.
    head,
    /// `extensionality(lemma)`: a fact or local step the producer reads structurally. Seeds a
    /// root when local; a miss is left for strict to diagnose.
    lemma,
    /// `polynomial(theory)` / `arithmetic(theory)`: an IMPORT naming the module whose
    /// vocabulary the decision binds. Never a fact; never a root.
    theory_selector,
};

/// How a call site's premises line up against the instance's `->` antecedents (phase 3).
/// Declared by each tactic as `pub const premise_shape`.
pub const PremiseShape = enum {
    /// the LOCAL refs are the antecedents — minus any the producer DROPPED (recorded in
    /// `producer_premise_refs`); a GLOBAL fact is cited inside the certificate instead. THE
    /// DEFAULT, and what every word but `specialize` uses: it is what lets a ref slot take a
    /// fact or a step alike.
    local_refs_kept,
    /// a LOCAL head is the first antecedent, then the hyp refs (specialize)
    head_then_refs,
};

/// What a producer hands back to the shared `using` plumbing: a synthetic schema to prove +
/// how the call site instantiates and discharges it.
pub const Synthetic = struct {
    /// deterministic (re-entry-stable) name for the synthetic schema, e.g. `specialize{hash}`
    name: StrId,
    /// the synthetic `.schema` decl (params + body + proof steps), all synthetic AST
    decl: ast.Decl,
    /// the args to instantiate the schema at (value per param) — caller-site AST exprs
    args: []const *const ast.Expr,
    /// the premise step-refs the call site discharges against the instance's `->` antecedents
    premises: []const Token,
    /// Caller-scope bindings (display-name → the abstracted free eigenvar) that must be in the
    /// caller's Elab scope while its `args` are elaborated. Normally a producer abstracts only
    /// caller `fix`-bound eigenvars, whose display name the proof-local scope already resolves —
    /// so this is empty. But a LOCAL specialize head can carry a free fvar INHERITED from a
    /// schema-instance monomorphization (e.g. `induction`'s `prop` was instantiated at a lambda
    /// mentioning the OUTER proof's `fix b`): inside the instance ProveTask that `b#N` is a free
    /// constant with NO source binder, so its display-name arg (`b`) would fail to re-resolve.
    /// The plumbing installs these bindings so the arg elaborates back to the very fvar.
    fvar_binds: []const FvarBind = &.{},
    /// Every kernel term the producer DELABORATED into the synthetic (goal, premises, each
    /// intermediate step's formula) — `Builder.seen`. The shared plumbing reads the OBLIGATIONS
    /// these terms owe (a guarded application's required proposition) and prepends them to the
    /// schema body as antecedents the call site discharges (`Prove.wrapObligations`).
    seen: []const TermId = &.{},
    /// The propositions the synthetic's own proof ASSUMES (`Builder.assumed`) — every
    /// `assumeTerm` hypothesis. A proof does not owe what it assumes, so the shared plumbing
    /// subtracts these from the obligations `seen` collects. Anything else stays owed and
    /// becomes a leading antecedent the CALL SITE discharges (`Prove.wrapObligations`).
    assumed: []const TermId = &.{},

    pub const FvarBind = struct { name: StrId, fvar: StrId, sort: SortId };
};

/// A minimal synthetic-AST builder: mints tokens/exprs/steps on `arena`, all stamped with a
/// single dummy `loc`. Interns names through `interner`.
pub const Builder = struct {
    arena: Allocator,
    interner: *InternPool,
    pool: *const term.Pool,
    loc: u32,
    /// Persistent delaborate DAG-dedup memo, shared across every `termExpr` of this synthetic
    /// (goal, each step formula, each premise), so a closed subterm repeated across them —
    /// typically the cited lemma's statement — is delaborated once and shared. See
    /// `Delaborate.runExactMemo`.
    delab_memo: Delaborate.Memo = .empty,
    /// the terms `termExpr` delaborated, in order (see `Synthetic.seen`)
    seen: std.ArrayList(TermId) = .empty,
    /// the terms the synthetic ASSUMES — every `assumeTerm` hypothesis (see `Synthetic.assumed`).
    /// A proposition the proof assumes is one it does not owe: `Prove.syntheticObligations`
    /// subtracts these, and only these, from what the delaborated terms require.
    assumed: std.ArrayList(TermId) = .empty,

    pub fn tok(self: *Builder, name: StrId) Token {
        return .{ .tag = .identifier, .start = self.loc, .end = self.loc, .name = name };
    }

    /// A synthetic SYMBOL token (lexer.Token.Tag.symbol): the resolved identity `sym` itself,
    /// stamped FINAL (`.qualifier = .universe`). A synthetic is built from TERMS, which already
    /// live in the space the proof runs in — the ambient model must not interpret them a second
    /// time (see `Elab.resolveSymbolTok` for the two kinds of stamped symbol).
    pub fn symTok(self: *Builder, sym: InternPool.Index) Token {
        return .{ .tag = .symbol, .start = self.loc, .end = self.loc, .name = sym, .qualifier = .universe };
    }

    /// A sort token for a resolved sort: its identity (an anonymous refined sort has no name).
    pub fn sortTok(self: *Builder, sort: term.SortId) Token {
        return self.symTok(@enumFromInt(@intFromEnum(sort)));
    }

    pub fn intern(self: *Builder, bytes: []const u8) Allocator.Error!StrId {
        return self.interner.internString(bytes) catch error.OutOfMemory;
    }

    /// A single-token ref slice for a synthetic step's `refs`.
    pub fn oneRef(self: *Builder, name: StrId) Allocator.Error![]const Token {
        const r = try self.arena.alloc(Token, 1);
        r[0] = self.tok(name);
        return r;
    }
    /// A `name` expr referencing `name`.
    pub fn nameExpr(self: *Builder, name: StrId) Allocator.Error!*const ast.Expr {
        const e = try ast.createExpr(self.arena, .accelerant);
        e.* = .{ .name = self.tok(name) };
        return e;
    }

    /// Delaborate a kernel term into a fresh AST sub-tree (via `Delaborate`), its symbols
    /// stamped FINAL — a term's symbols are already interpreted (see `symTok`).
    pub fn termExpr(self: *Builder, id: TermId) Allocator.Error!*const ast.Expr {
        @import("perf.zig").bump(.term_expr_calls);
        try self.seen.append(self.arena, id);
        return Delaborate.runExactMemo(self.arena, self.pool, self.interner, id, self.loc, &self.delab_memo, self.arena);
    }

    /// `lhs -> rhs`.
    pub fn implies(self: *Builder, lhs: *const ast.Expr, rhs: *const ast.Expr) Allocator.Error!*const ast.Expr {
        const e = try ast.createExpr(self.arena, .accelerant);
        e.* = .{ .binary = .{ .op = .implies, .tok = self.tok(.none), .lhs = lhs, .rhs = rhs } };
        return e;
    }

    /// A claim step `@label | <formula> [<kw> <rule> <refs>]`.
    pub fn claimStep(self: *Builder, label: StrId, formula: *const ast.Expr, kind: ast.Step.Claim.Kind, rule: StrId, args: []const *const ast.Expr, refs: []const Token) Allocator.Error!ast.Step {
        return .{ .label = self.tok(label), .body = .{ .claim = .{
            .formula = formula,
            .kind = kind,
            .rule = self.tok(rule),
            .schema = null,
            .args = args,
            .refs = refs,
        } } };
    }

    /// A step citing the fact `ref` names, the way a person would write it: `[by cite f]` for a
    /// fact in this proof's namespace, `[using theory(ns) f]` for a qualified `ns.f`. A fact
    /// from another file crosses through `theory`, never a qualified `cite` (which the engine
    /// refuses), so a generated certificate states every file boundary it crosses.
    pub fn citeStep(self: *Builder, label: StrId, formula: *const ast.Expr, ref: Token) Allocator.Error!ast.Step {
        const refs = try self.arena.alloc(Token, 1);
        if (ref.qualifier == InternPool.Index.none) {
            refs[0] = ref;
            return self.claimStep(label, formula, .by, self.interner.internString("cite") catch return error.OutOfMemory, &.{}, refs);
        }
        // split the one qualified token: `ns` becomes the import selector, `f` the bare ref.
        // Both are ZERO-WIDTH at `ref`'s start — a diagnostic still points at what the user
        // wrote, and a renderer reads the name, not a span that spells `ns.f`.
        var selector = ref;
        selector.name = ref.qualifier;
        selector.qualifier = InternPool.Index.none;
        selector.end = selector.start;
        refs[0] = ref;
        refs[0].qualifier = InternPool.Index.none;
        refs[0].end = refs[0].start;
        var step = try self.claimStep(label, formula, .using, self.interner.internString("theory") catch return error.OutOfMemory, &.{}, refs);
        step.body.claim.schema = selector;
        return step;
    }

    /// An `assume <formula> { steps }` block step.
    pub fn assumeStep(self: *Builder, label: StrId, formula: *const ast.Expr, steps: []const ast.Step) Allocator.Error!ast.Step {
        return .{ .label = self.tok(label), .body = .{ .assume = .{ .formula = formula, .steps = steps } } };
    }

    /// `assume <term> { steps }` — the form every producer wants: it RECORDS `term` as assumed
    /// (so the synthetic does not re-owe what it hypothesizes) and delaborates it.
    pub fn assumeTerm(self: *Builder, label: StrId, term_id: TermId, steps: []const ast.Step) Allocator.Error!ast.Step {
        try self.assumed.append(self.arena, term_id);
        return self.assumeStep(label, try self.termExpr(term_id), steps);
    }
};

/// The accelerated-tactic word a `using` rule names, if any (`model`/`theory` are engine words).
/// The trustable ACCELERANT word a rule token names, matched by interned name (no strcmp past
/// the parser: the rule is already a StrId; each candidate word is interned once per call).
/// Engine words (`model`/`theory`) are RuleStr and never reach here as accelerants.
pub fn wordOfRule(interner: *InternPool, rule: StrId) ?Verify.Word {
    inline for (@typeInfo(Verify.Word).@"enum".fields) |f| {
        const engine_word = comptime (std.mem.eql(u8, f.name, "model") or std.mem.eql(u8, f.name, "theory"));
        if (!engine_word) {
            const id = interner.internString(f.name) catch return null;
            if (rule == id) return @field(Verify.Word, f.name);
        }
    }
    return null;
}

/// THE TACTIC UNION: one variant per trustable `using` word, its payload the tactic's struct
/// (a `_quantified` variant shares a file and carries `quantified = true`). The driver
/// dispatches each phase once through `switch (tactic) { inline else => |a| a.<phase>(…) }`
/// and reads `schema_slot`/`premise_shape`/`lemma_args` off the variant's type.
pub const Tactic = union(enum) {
    specialize: @import("Accelerants/Specialize.zig"),
    tautology: @import("Accelerants/Tautology.zig"),
    simplify: @import("Accelerants/Simplify.zig"),
    simplify_quantified: @import("Accelerants/Simplify.zig"),
    chain: @import("Accelerants/Chain.zig"),
    assoc: @import("Accelerants/Assoc.zig"),
    assoc_quantified: @import("Accelerants/Assoc.zig"),
    assoc_commut: @import("Accelerants/Assoc.zig"),
    assoc_commut_quantified: @import("Accelerants/Assoc.zig"),
    polynomial: @import("Accelerants/Polynomial.zig"),
    polynomial_quantified: @import("Accelerants/Polynomial.zig"),
    extensionality: @import("Accelerants/Extensionality.zig"),
    extensionality_quantified: @import("Accelerants/Extensionality.zig"),
    arithmetic: @import("Accelerants/Arithmetic.zig"),
    arithmetic_quantified: @import("Accelerants/Arithmetic.zig"),
    quantifier_negation: @import("Accelerants/QuantifierNegation.zig"),
    disequality_symmetry: @import("Accelerants/DisequalitySymmetry.zig"),
    linear_combination: @import("Accelerants/LinearCombination.zig"),
    definition_consistency: @import("Accelerants/DefinitionConsistency.zig"),

    /// The tactic a trustable word names, its payload constructed for that word's variant —
    /// or null for an engine word (`model`/`theory`).
    pub fn of(word: Verify.Word) ?Tactic {
        return switch (word) {
            .model, .theory => null,
            .specialize => .{ .specialize = .{} },
            .tautology => .{ .tautology = .{} },
            .simplify => .{ .simplify = .{ .quantified = false } },
            .simplify_quantified => .{ .simplify_quantified = .{ .quantified = true } },
            .chain => .{ .chain = .{} },
            .assoc => .{ .assoc = .{ .commut = false, .quantified = false } },
            .assoc_quantified => .{ .assoc_quantified = .{ .commut = false, .quantified = true } },
            .assoc_commut => .{ .assoc_commut = .{ .commut = true, .quantified = false } },
            .assoc_commut_quantified => .{ .assoc_commut_quantified = .{ .commut = true, .quantified = true } },
            .polynomial => .{ .polynomial = .{ .quantified = false } },
            .polynomial_quantified => .{ .polynomial_quantified = .{ .quantified = true } },
            .extensionality => .{ .extensionality = .{ .quantified = false } },
            .extensionality_quantified => .{ .extensionality_quantified = .{ .quantified = true } },
            .arithmetic => .{ .arithmetic = .{} },
            .arithmetic_quantified => .{ .arithmetic_quantified = .{} },
            .quantifier_negation => .{ .quantifier_negation = .{} },
            .disequality_symmetry => .{ .disequality_symmetry = .{} },
            .linear_combination => .{ .linear_combination = .{} },
            .definition_consistency => .{ .definition_consistency = .{} },
        };
    }

    /// The tactic a `using` rule token names, by interned name — for the scanner, which has a
    /// rule StrId and no claim. Null for an engine word or an unknown word.
    pub fn ofRule(interner: *InternPool, rule: StrId) ?Tactic {
        return Tactic.of(wordOfRule(interner, rule) orelse return null);
    }

    pub fn lemmaArgs(self: Tactic) bool {
        return switch (self) {
            inline else => |a| @TypeOf(a).lemma_args,
        };
    }
    pub fn schemaSlot(self: Tactic) SchemaSlot {
        return switch (self) {
            inline else => |a| @TypeOf(a).schema_slot,
        };
    }
    /// The facts a tactic's certificate cites by WELL-KNOWN NAME from the proving file when no
    /// theory selector names another (`arithmetic`, `polynomial`). Under `--fast` the read
    /// pass demands the proof of each one the file declares, as strict's certificate would.
    pub fn wellKnownFacts(self: Tactic) []const []const u8 {
        return switch (self) {
            inline else => |a| if (@hasDecl(@TypeOf(a), "well_known_facts")) &@TypeOf(a).well_known_facts else &.{},
        };
    }
    /// The word a model citation's `word(A <- B)` substitution names this tactic by; null when it names no theory.
    pub fn substituteName(self: Tactic) ?[]const u8 {
        return switch (self) {
            inline else => |a| if (@hasDecl(@TypeOf(a), "substituteNameOf")) a.substituteNameOf() else if (@hasDecl(@TypeOf(a), "substitute_name")) @TypeOf(a).substitute_name else null,
        };
    }
    /// Does the tactic read its step's goal in SOURCE space (`Site.source_goal`) under a transfer?
    pub fn readsSourceGoal(self: Tactic) bool {
        return switch (self) {
            inline else => |a| @hasDecl(@TypeOf(a), "readsSourceGoalOf") and a.readsSourceGoalOf(),
        };
    }
    pub fn premiseShape(self: Tactic) PremiseShape {
        return switch (self) {
            inline else => |a| @TypeOf(a).premise_shape,
        };
    }
};
