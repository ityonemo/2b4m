//! The `assoc` accelerated tactic — a struct that is one variant of `Accelerants.Tactic`. See
//! `Accelerants.zig` for the three-phase contract it implements.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const term = @import("../term.zig");
const TermId = term.TermId;
const SortId = term.SortId;
const kernel = @import("../kernel.zig");
const Engine = @import("../Engine.zig");
const Walk = @import("../Engine/ProveTask/Walk.zig");
const Elab = @import("../Engine/ProveTask/Elab.zig");
const Accelerants = @import("../Accelerants.zig");
const EqCert = @import("EqCert.zig");
const rewrite = @import("rewrite.zig");
const Site = @import("Site.zig");
const Error = Site.Error;
const common = @import("common.zig");
const InternPool = @import("../InternPool.zig");
const lexer = @import("../lexer.zig");
const Context = @import("../Context.zig");
const ac = @import("ac.zig");
const Symbols = @import("symbols.zig").Symbols;

/// `assoc_commut*`: commutativity too (sort to a summand multiset), not re-nesting only
commut: bool,
/// the `_quantified` variant: a `forall …; s = t` goal, peeled first
quantified: bool,

pub const schema_slot: Accelerants.SchemaSlot = .none;
pub const premise_shape: Accelerants.PremiseShape = .local_refs_kept;
/// `Claim.args` name LEMMAS (not value terms): demanded as facts, never elaborated as terms
pub const lemma_args = true;

/// Phase 1: nothing beyond the cited facts, which the scaffolding demands from the consts above.
pub fn read(self: @This(), site: *Site, w: *const Walk, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    _ = self;
    _ = site;
    _ = w;
    _ = c;
    return null;
}

pub fn decide(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!void {
    return common.decideFused(self, site, w, e, goal, c);
}

pub fn certify(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    return if (self.commut)
        (if (self.quantified) produceAssocCommutQuantified(site, w, e, goal, c) else produceAssocCommut(site, w, e, goal, c))
    else
        (if (self.quantified) produceAssocQuantified(site, w, e, goal, c) else produceAssoc(site, w, e, goal, c));
}

/// `using assoc(assocLemma)` — prove `s = t` when the sides differ by ASSOCIATIVITY ALONE of
/// a single operator. The lemma (the sole arg) must have shape `f(f(a,b),c) = f(a,f(b,c))`;
/// the operator `f` is recovered from its LHS head. Right-nests both sides with the lemma as
/// a terminating rewrite and joins.
pub fn produceAssoc(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    const gn = site.pool.get(goal);
    if (gn != .eq) {
        if (gn == .quant and gn.quant.q == .forall) {
            return site.fail(c.rule.start, "assoc proves equations; use assoc_quantified for a 'forall …; s = t' goal", .{});
        }
        return site.fail(c.rule.start, "assoc proves equations; the goal is not an equation", .{});
    }
    return buildAssoc(site, w, e, c, goal, &.{});
}

/// `using assoc_quantified(assocLemma)` — like assoc but over a `forall …; s = t` goal: peel
/// the ∀ prefix into eigenvariables, reorder the body, re-generalize.
pub fn produceAssocQuantified(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    const peeled = try common.peelForallEq(site, goal, c, "assoc_quantified") orelse return null;
    return buildAssoc(site, w, e, c, peeled.body, peeled.eigen);
}

/// Shared assoc core over the (possibly ∀-peeled) equation body `eq_goal_raw`. Abstracts the
/// goal's free caller-locals into params, builds the one-rule assoc set from the arg lemma,
/// right-nests both sides, and hands the join to `finishReorder`.
fn buildAssoc(site: *Site, w: *const Walk, e: *Elab, c: ast.Step.Claim, eq_goal_raw: TermId, eigen: []const term.Node.Fvar) Error!?Accelerants.Synthetic {
    if (c.args.len != 1) {
        return site.fail(c.rule.start, "assoc requires an associativity lemma: assoc(<assocLemma>); got {d} argument(s)", .{c.args.len});
    }
    // ADMIT: goal-shape (equation) validated in the caller + arg-count here. The next step
    // (`argRule` → resolveFactRef) RESOLVES the associativity lemma — which is exactly what an
    // admitted step must NOT require proved (e.g. assoc_oracle's `opAssoc` is unresolvable). Skip.
    // `--fast` declines to EMIT the certificate; the ASSOCIATIVITY NORMALIZATION still runs.
    // Admit lands after the normal-form comparison below.
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    const prepared = try common.argRule(site, w, c.args[0]);
    // validate the shape `f(f(a,b),c) = f(a,f(b,c))`: the LHS must be a binary app whose head
    // `f` is shared by the RHS. (The rule's binders/lhs/rhs carry pattern fvars already.)
    const l = site.pool.get(prepared.rule.lhs);
    if (l != .app or l.app.args.len != 2) {
        return site.fail(Elab.exprLoc(c.args[0]), "assoc: the associativity lemma must have shape 'f(f(a, b), c) = f(a, f(b, c))'", .{});
    }
    const op_sym = l.app.sym;
    const r = site.pool.get(prepared.rule.rhs);
    if (r != .app or r.app.sym != op_sym) {
        return site.fail(Elab.exprLoc(c.args[0]), "assoc: the associativity lemma's two sides must share the operator", .{});
    }

    // abstract free caller-local fvars into params UP FRONT (before normalizing) so the goal,
    // the trace, and the schema body all speak `p1, p2, …`. Eigenvariables stay free (re-bound
    // by the `fix` wrapper). A LOCAL lemma's formula may share such an fvar — include it.
    const local_pf: []const TermId = if (prepared.local) &.{prepared.formula} else &.{};
    const ag = try common.abstractGoal(site, &b, eq_goal_raw, local_pf, eigen);
    const abs = ag.abs;
    const eq_goal = ag.goal_p;
    const gn = site.pool.get(eq_goal).eq;
    const s = gn.lhs;
    const t = gn.rhs;

    const rules = [_]rewrite.Rule{prepared.rule};
    const cites = [_]EqCert.RuleCite{prepared.cite};

    // right-nest each side by the single associativity rule (terminating). The resulting
    // canonical forms agree iff the sides differ by associativity alone.
    const rs = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, &rules, s, 1000) catch |err| switch (err) {
        error.Limit => return site.fail(c.rule.start, "assoc: rewrite limit reached", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };
    const rt = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, &rules, t, 1000) catch |err| switch (err) {
        error.Limit => return site.fail(c.rule.start, "assoc: rewrite limit reached", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };
    if (!site.pool.alphaEq(rs.nf, rt.nf)) {
        return site.fail(c.rule.start, "assoc: sides differ by more than associativity: '{s}' vs '{s}'", .{
            try site.renderTerm(try common.unabstract(site, rs.nf, abs)),
            try site.renderTerm(try common.unabstract(site, rt.nf, abs)),
        });
    }
    // ADMIT: both sides reached the same associativity normal form, so a certificate
    // demonstrably exists — only emitting it is pruned.
    if (site.admit_mode) {
        site.producer_premise_refs = null;
        site.admit_ok = true;
        return null;
    }
    return common.finishReorder(site, w, e, &b, c, "assoc", s, t, &rules, &cites, rs, rt, abs, eigen, if (prepared.local) &.{prepared} else &.{});
}

/// `using assoc_commut` (bare = the well-known add/mul triple) or `assoc_commut(a, c, s)`
/// (an explicit assoc/comm/swap triple for a custom operator) — reorder an A/C sum: optional
/// distribute pre-pass (LOCAL cited refs → antecedents), then re-associate + flatten +
/// bubble-sort each side into canonical order, joining the concatenated traces.
pub fn produceAssocCommut(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    const gn = site.pool.get(goal);
    if (gn != .eq) {
        if (gn == .quant and gn.quant.q == .forall) {
            return site.fail(c.rule.start, "assoc_commut proves equations; use assoc_commut_quantified for a 'forall …; s = t' goal", .{});
        }
        return site.fail(c.rule.start, "assoc_commut proves equations; the goal is not an equation", .{});
    }
    return buildAssocCommut(site, w, e, c, goal, &.{});
}

pub fn produceAssocCommutQuantified(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    const peeled = try common.peelForallEq(site, goal, c, "assoc_commut_quantified") orelse return null;
    return buildAssocCommut(site, w, e, c, peeled.body, peeled.eigen);
}

/// WHERE `assoc_commut` CITES ITS LAWS, and the name they are formed from. A model maps the
/// SPELLINGS a file writes, so the laws are found from the spelling the step writes: the file
/// that spelling is in when it declares `<name>IsAssociative`, `<name>IsCommutative` and
/// `<name>LeftSwap`, else the next file down the spelling's alias chain. `oper addReal = real.add`
/// with no `addReal…` laws cites `real.addIsAssociative`. Under a transfer the laws are read
/// through the model, as every law the source cites is. When the step's premises distributed the
/// goal into another operation, which the step does not spell, the laws are where that operation
/// is declared. A transfer's substitution has already chosen the laws; they are named after the
/// operation as the target writes it.
fn placeLaws(site: *Site, c: ast.Step.Claim, op_sym: term.SymId, written: ?InternPool.Index) Error![]const u8 {
    const ctx = site.ctx;
    const op: InternPool.Index = @enumFromInt(@intFromEnum(op_sym));
    if (site.substituted) return ctx.interner.stringBytes(ctx.interner.nameOf(op));
    if (written == op) if (spelling(c.formula)) |tok| if (try spelledLaws(site, tok)) |name| return name;
    const source_op = if (site.source_goal) |g| sourceOperation(site, g, op, written) orelse
        return site.fail(c.rule.start, "assoc_commut: no operation of the source theorem's step becomes '{s}' under the model", .{ctx.interner.stringBytes(ctx.interner.nameOf(op))}) else op;
    const home = ctx.idents.homeOf(ctx.io, source_op) orelse
        return site.fail(c.rule.start, "assoc_commut: '{s}' is not a declared operation, so it has no laws to cite", .{ctx.interner.stringBytes(ctx.interner.nameOf(source_op))});
    site.laws = .{
        .file = ctx.interner.keyOf(home.namespace).namespace.file,
        .ns = home.namespace,
        .model = site.laws.model,
    };
    return ctx.interner.stringBytes(home.name);
}

/// The operation token at the head of the left side of the equation `formula` concludes.
fn spelling(formula: *const ast.Expr) ?lexer.Token {
    var cur = formula;
    while (true) switch (cur.*) {
        .quant => |q| cur = q.body,
        .binary => |b| switch (b.op) {
            .implies => cur = b.rhs,
            .equal => return if (b.lhs.* == .call) b.lhs.call.callee else null,
            else => return null,
        },
        else => return null,
    };
}

/// Follow `tok`, written in the proving file, down its alias chain to the first file that declares
/// the three laws under the name it is spelled by there. Sets `site.laws`; null when none does.
fn spelledLaws(site: *Site, tok: lexer.Token) Error!?[]const u8 {
    const ctx = site.ctx;
    var file = site.file;
    var ns = site.ns;
    var cur = tok;
    var hops: usize = 0;
    while (hops < 16) : (hops += 1) {
        if (cur.qualifier != InternPool.Index.none) {
            const imported = ctx.idents.lookup(ctx.io, .{ .namespace = ns, .name = cur.qualifier }) orelse return null;
            if (imported != .done) return null;
            const key = ctx.interner.keyOf(imported.done.index);
            if (key != .import) return null;
            file = ctx.interner.keyOf(key.import.namespace).namespace.file;
            ns = try ctx.interner.namespace(.universe, file);
        }
        const fid = ctx.fileOf(file) orelse return null;
        const name = ctx.interner.stringBytes(cur.name);
        if (try declaresLaws(site, fid, name)) {
            site.laws = .{ .file = file, .ns = ns, .model = site.laws.model };
            return name;
        }
        const decl = ctx.declOf(fid, cur.name) orelse return null;
        if (decl.* != .oper or decl.oper != .alias) return null;
        cur = decl.oper.alias.target;
    }
    return null;
}

/// Does file `fid` declare `<name>IsAssociative`, `<name>IsCommutative` and `<name>LeftSwap`?
fn declaresLaws(site: *Site, fid: Context.FileId, name: []const u8) Error!bool {
    const ctx = site.ctx;
    for ([_][]const u8{ "IsAssociative", "IsCommutative", "LeftSwap" }) |suffix| {
        const law = try std.fmt.allocPrint(ctx.arena, "{s}{s}", .{ name, suffix });
        if (ctx.declOf(fid, try ctx.interner.internString(law)) == null) return false;
    }
    return true;
}

/// The operation in source-space `goal` that the transfer's model makes `target`. When `target`
/// is the head of the target goal's left side as written, it is the head of the source goal's:
/// the model maps the spellings a file writes, so an operation's image is found by its place,
/// not computed from the operation. Otherwise, after a distribution, it is an operation of the
/// source goal whose image is `target`.
fn sourceOperation(site: *Site, goal: TermId, target: InternPool.Index, written: ?InternPool.Index) ?InternPool.Index {
    const ctx = site.ctx;
    if (written == target) {
        var cur = goal;
        while (true) switch (site.pool.get(cur)) {
            .quant => |q| cur = q.body,
            .bin => |bn| if (bn.op == .implies) {
                cur = bn.rhs;
            } else break,
            .eq => |p| {
                if (site.pool.get(p.lhs) == .app) return @enumFromInt(@intFromEnum(site.pool.get(p.lhs).app.sym));
                break;
            },
            else => break,
        };
    }
    var stack: std.ArrayList(TermId) = .empty;
    stack.append(ctx.arena, goal) catch return null;
    while (stack.pop()) |cur| switch (site.pool.get(cur)) {
        .quant => |q| stack.append(ctx.arena, q.body) catch return null,
        .not => |inner| stack.append(ctx.arena, inner) catch return null,
        .bin => |bn| stack.appendSlice(ctx.arena, &.{ bn.lhs, bn.rhs }) catch return null,
        .eq => |p| stack.appendSlice(ctx.arena, &.{ p.lhs, p.rhs }) catch return null,
        .app => |ap| {
            const s: InternPool.Index = @enumFromInt(@intFromEnum(ap.sym));
            if (imageOf(site, s) == target) return s;
            stack.appendSlice(ctx.arena, site.pool.args(ap)) catch return null;
        },
        else => {},
    };
    return null;
}

fn imageOf(site: *Site, s: InternPool.Index) InternPool.Index {
    const ctx = site.ctx;
    const by_root = ctx.interner.applyModel(site.model, s);
    if (by_root != s) return by_root;
    const key = ctx.idents.homeOf(ctx.io, s) orelse return s;
    const state = ctx.idents.lookup(ctx.io, key) orelse return s;
    return switch (state) {
        .done => |d| ctx.idents.modelImage(ctx.io, site.model, key, d),
        .in_flight => s,
    };
}

/// `assoc_commut` names its steps' laws for a transfer's substitution; `assoc` names its law.
pub fn substituteNameOf(self: @This()) ?[]const u8 {
    return if (self.commut) "assoc_commut" else null;
}

/// `assoc_commut` reads the source step's operation to find where its laws are declared.
pub fn readsSourceGoalOf(self: @This()) bool {
    return self.commut;
}

/// Shared assoc_commut core over the (possibly ∀-peeled) equation body. Prepares the AC rule
/// set (distribute pre-rules from `c.refs` at the FRONT, then the AC triple), abstracts the
/// goal, distributes + AC-sorts both sides, and hands the concatenated traces to
/// `finishReorder`.
fn buildAssocCommut(site: *Site, w: *const Walk, e: *Elab, c: ast.Step.Claim, eq_goal_raw: TermId, eigen: []const term.Node.Fvar) Error!?Accelerants.Synthetic {
    if (c.args.len != 0) {
        return site.fail(c.rule.start, "assoc_commut takes no arguments: it cites the laws named after the operator it reorders", .{});
    }
    // ADMIT: goal-shape (equation) validated in the caller + arg-count here. Everything below
    // RESOLVES the distribute pre-rules and runs the AC re-association search. Skip the
    // resolution + decision under `--fast`.
    // `--fast` declines to EMIT the certificate; the A/C REORDERING DECISION still runs.
    // Admit lands after the summand comparison below.
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    // optional distribute PRE-RULES from the cited refs (L→R before flattening); their rule
    // indices sit at the FRONT so the AC bubble-sort's indices shift after them.
    var rules: std.ArrayList(rewrite.Rule) = .empty;
    var cites: std.ArrayList(EqCert.RuleCite) = .empty;
    var pre_prepared: std.ArrayList(common.PreparedRule) = .empty;
    for (c.refs) |ref| {
        const p = try common.prepareRule(site, w, ref);
        try rules.append(site.ctx.arena, p.rule);
        try cites.append(site.ctx.arena, p.cite);
        try pre_prepared.append(site.ctx.arena, p);
    }
    const pre_count = rules.items.len;

    // the reordered operator is the head of the left side AFTER the cited pre-rules have
    // distributed it (`mul(add(a, b), c)` is an add-sum once mulDistributesOverAddRight fires).
    const raw = site.pool.get(eq_goal_raw).eq;
    const lhs_pre = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, rules.items[0..pre_count], raw.lhs, 1000) catch |err| switch (err) {
        error.Limit => return site.fail(c.rule.start, "assoc_commut: pre-normalization rewrite limit reached", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };
    const head = site.pool.get(lhs_pre.nf);
    if (head != .app or head.app.args.len != 2) {
        return site.fail(c.rule.start, "assoc_commut reorders a sum of one binary operation; the goal's left side is '{s}'", .{try site.renderTerm(raw.lhs)});
    }
    const op_sym = head.app.sym;
    // the operation as the goal writes it, before distribution: what the source step's goal
    // has in the same place
    const written: ?InternPool.Index = if (site.pool.get(raw.lhs) == .app) @enumFromInt(@intFromEnum(site.pool.get(raw.lhs).app.sym)) else null;
    const law_name = try placeLaws(site, c, op_sym, written);
    // BUILD the AC triple as HARDCODED shapes (no facts.lookup, no existence check). Each rule's
    // LHS/RHS is constructed from the goal's own operator sym; the law NAMES are emitted as bare
    // cites in `site.laws`, resolved + kernel-checked by the generated schema's ProveTask (a
    // missing law fails THERE). The operand sort is the goal LHS's sort.
    const sort: term.SortId = @enumFromInt(@intFromEnum(site.termSort(raw.lhs)));
    const assoc_name = try std.fmt.allocPrint(site.ctx.arena, "{s}IsAssociative", .{law_name});
    const comm_name = try std.fmt.allocPrint(site.ctx.arena, "{s}IsCommutative", .{law_name});
    const swap_name = try std.fmt.allocPrint(site.ctx.arena, "{s}LeftSwap", .{law_name});
    try ac.pushACTriple(site, &rules, &cites, op_sym, sort, assoc_name, comm_name, swap_name, .none, c.rule.start);
    const assoc_idx = pre_count;
    const comm_idx = pre_count + 1;
    const swap_idx = pre_count + 2;

    // abstract free caller-locals into params (goal + any LOCAL premise formula), then rewrite
    // both sides IN PARAM SPACE so the trace + schema body speak `p1, p2, …`.
    var local_pf: std.ArrayList(TermId) = .empty;
    for (pre_prepared.items) |p| try local_pf.append(site.ctx.arena, p.formula);
    const ag = try common.abstractGoal(site, &b, eq_goal_raw, local_pf.items, eigen);
    const abs = ag.abs;
    const eq_goal = ag.goal_p;
    const gn = site.pool.get(eq_goal).eq;
    const s0 = gn.lhs;
    const t0 = gn.rhs;

    const symbols: Symbols = .{ .add = op_sym };
    const pre_rules = rules.items[0..pre_count];

    // distribute both sides (L→R with the pre-rules); traces feed the join unchanged.
    const s_pre = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, pre_rules, s0, 1000) catch |err| switch (err) {
        error.Limit => return site.fail(c.rule.start, "assoc_commut: pre-normalization rewrite limit reached", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };
    const t_pre = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, pre_rules, t0, 1000) catch |err| switch (err) {
        error.Limit => return site.fail(c.rule.start, "assoc_commut: pre-normalization rewrite limit reached", .{}),
        error.OutOfMemory => return error.OutOfMemory,
    };

    // per side: re-associate to a right-nested comb, flatten, bubble-sort.
    const plan_s = (try ac.acPlan(site, symbols, rules.items, assoc_idx, comm_idx, swap_idx, s_pre.nf)) orelse
        return site.fail(c.rule.start, "assoc_commut: could not re-associate the left side", .{});
    const plan_t = (try ac.acPlan(site, symbols, rules.items, assoc_idx, comm_idx, swap_idx, t_pre.nf)) orelse
        return site.fail(c.rule.start, "assoc_commut: could not re-associate the right side", .{});
    if (!site.pool.alphaEq(plan_s.sorted, plan_t.sorted)) {
        return site.fail(c.rule.start, "assoc_commut: sides have different summands: '{s}' vs '{s}'", .{
            try site.renderTerm(try common.unabstract(site, plan_s.sorted, abs)),
            try site.renderTerm(try common.unabstract(site, plan_t.sorted, abs)),
        });
    }
    // prepend the distribution trace so the join replays s0 -> distributed -> sorted.
    const full_s = try common.concatTrace(site, s_pre.trace, plan_s.trace);
    const full_t = try common.concatTrace(site, t_pre.trace, plan_t.trace);
    const rs: rewrite.Result = .{ .nf = plan_s.sorted, .trace = full_s };
    const rt: rewrite.Result = .{ .nf = plan_t.sorted, .trace = full_t };
    // ADMIT: both sides sort to the same summand multiset, so a certificate demonstrably
    // exists — only emitting it is pruned.
    if (site.admit_mode) {
        site.producer_premise_refs = null;
        site.admit_ok = true;
        return null;
    }
    return common.finishReorder(site, w, e, &b, c, "assoc_commut", s0, t0, rules.items, cites.items, rs, rt, abs, eigen, pre_prepared.items);
}
