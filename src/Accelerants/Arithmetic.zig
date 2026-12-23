//! The `arithmetic` accelerated tactic — a struct that is one variant of `Accelerants.Tactic`. See
//! `Accelerants.zig` for the three-phase contract it implements.

const std = @import("std");
const scratch_arenas = @import("../scratch.zig");
const Allocator = std.mem.Allocator;
const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
const InternPool = @import("../InternPool.zig");
const StrId = InternPool.StrId;
const term = @import("../term.zig");
const TermId = term.TermId;
const SortId = term.SortId;
const kernel = @import("../kernel.zig");
const Engine = @import("../Engine.zig");
const Walk = @import("../Engine/ProveTask/Walk.zig");
const RefScan = @import("../Engine/ProveTask/RefScan.zig");
const Elab = @import("../Engine/ProveTask/Elab.zig");
const Schema = @import("../Engine/ProveTask/Schema.zig");
const Accelerants = @import("../Accelerants.zig");
const EqCert = @import("EqCert.zig");
const polycanon = @import("polycanon.zig");
const groebner = @import("groebner.zig");
const fourier = @import("fourier.zig");
const LinearCombination = @import("LinearCombination.zig");
const rewrite = @import("rewrite.zig");
const presburger = @import("presburger.zig");
const smt = @import("smt.zig");
const farkas = @import("farkas.zig");
const FactKV = @import("../FactKV.zig");
const Site = @import("Site.zig");
const Demand = @import("../Engine/ProveTask/Demand.zig");
const FetchTask = @import("../Engine/FetchTask.zig");
const Error = Site.Error;
const tokName = Site.tokName;
const testing = std.testing;
const common = @import("common.zig");
const carrier = @import("carrier.zig");
const ac = @import("ac.zig");
const testrig = @import("testrig.zig");
const Symbols = @import("symbols.zig").Symbols;

pub const schema_slot: Accelerants.SchemaSlot = .theory_selector;
pub const premise_shape: Accelerants.PremiseShape = .local_refs_kept;
/// `Claim.args` name LEMMAS (not value terms): demanded as facts, never elaborated as terms
pub const lemma_args = false;
/// the word a model citation's `word(A <- B)` substitution names this tactic by
pub const substitute_name = "arithmetic";
/// the laws its certificates cite by name from the proving file (`Tactic.wellKnownFacts`)
pub const well_known_facts = [_][]const u8{
    "addCancelLeft",        "addIsAssociative",            "addIsCommutative",     "additionPreservesOrder",
    "addLeftSwap",          "addNegLeft",                  "addNegRight",          "addPrevLeft",
    "addPrevRight",         "addSuccLeft",                 "addSuccRight",         "addZeroLeft",
    "addZeroRight",         "aGapShowsLessThan",           "lessThanHasAGap",      "lessThanIrreflexive",
    "lessThanTrichotomy",   "zeroLessThanOne",             "positiveProduct",      "squareNonneg",
    "lessOrEqualIsGapExistential", "lessThanTransitive",   "mulSuccLeft",                 "mulSuccRight",         "multiplicationPreservesOrder",
    "mulZeroLeft",          "mulZeroRight",                "negAdd",               "negNeg",
    "negPrev",              "negSucc",                     "negZero",              "nonnegSucc",
    "nonnegZero",           "oneIsSuccZero",
    "prevOfSuccIsIdentity", "succOfPrevIsIdentity",
};

/// Phase 1: the decision binds its well-known operator symbols by name — `add` for the
/// mul/order certs, `nonneg` to pick the ℕ-vs-ℤ fragment — even when the goal itself does not
/// mention them (a pure-succ order goal, a ground `mul`). Demand every well-known name DECLARED
/// in this file so the producer's ident lookups find them done; an absent name is skipped (no
/// fetch, no error). Without `nonneg` resolved a ℕ goal is read over ℤ and
/// `less_than(a, add(a, succ(b)))` decides FALSE — which is what the trusted path once did.
pub fn read(self: @This(), site: *Site, w: *const Walk, c: ast.Step.Claim) Allocator.Error!?Engine.TaskIndex {
    _ = self;
    _ = w;
    const loc = c.rule.start;
    const laws = site.laws;
    if (try carrier.demandTheory(site.ctx, site.h, laws.file, laws.model, site.self_key, loc, site.file)) |blocked| return blocked;
    if (c.schema) |sel| if (try demandSelector(site, sel)) |blocked| return blocked;
    // `nonneg`, where `readArithSymbols` looks for it: the proving file, the laws' theory and
    // the selected theory
    if (try demandNonneg(site, site.file, site.ns, site.model, loc)) |blocked| return blocked;
    if (laws.ns != site.ns) if (try demandNonneg(site, laws.file, laws.ns, laws.model, loc)) |blocked| return blocked;
    if (selectedNamespace(site, c)) |ns| {
        const n = site.ctx.interner.keyOf(ns).namespace;
        if (ns != site.ns and ns != laws.ns) if (try demandNonneg(site, n.file, ns, n.model, loc)) |blocked| return blocked;
    }
    // the Cooper induction path instantiates the `induction` schema — demand its `.schema`
    // locator so the producer's schema lookup finds it `done`. Only when the laws' file declares
    // `induction` as a schema (a parameterized axiom); a bare re-export or a theory-qualified
    // name is left to the ordinary resolver (the induction path declines if it can't resolve).
    if (c.schema != null) return null;
    const induction_id = site.ctx.interner.internString("induction") catch return error.OutOfMemory;
    const decl = site.ctx.declOf(site.ctx.fileOf(laws.file).?, induction_id) orelse return null;
    const fact = ast.factOf(decl) orelse return null;
    if (fact.params == null) return null;
    const ref: RefScan.Ref = .{ .ns = null, .name = induction_id, .domain = .schema, .loc = loc, .loc_file = site.file };
    return Demand.resolveRefs(site.ctx, site.h, laws.file, laws.ns, laws.model, site.self_key, &.{ref});
}

/// Demand the theory a selector names, and the vocabulary it declares.
fn demandSelector(site: *Site, sel: lexer.Token) Allocator.Error!?Engine.TaskIndex {
    const state = site.ctx.idents.lookup(site.ctx.io, .{ .namespace = site.ns, .name = tokName(sel) }) orelse
        return try site.h.rackIndexed(try FetchTask.new(site.ctx.arena, .{ .file = site.file, .name = tokName(sel), .loc = sel.start, .loc_file = site.file }));
    const done = switch (state) {
        .in_flight => |owner| return owner,
        .done => |d| d,
    };
    const ns = switch (site.ctx.interner.keyOf(done.index)) {
        .import => |m| m.namespace,
        else => return null, // not a theory: the certificate's cites report it
    };
    const file = site.ctx.interner.keyOf(ns).namespace.file;
    return carrier.demandTheory(site.ctx, site.h, file, site.model, site.self_key, sel.start, site.file);
}

pub fn decide(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!void {
    return common.decideFused(self, site, w, e, goal, c);
}

pub fn certify(self: @This(), site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    _ = self;
    return produceArithmetic(site, w, e, goal, c);
}

/// A well-known symbol's name text (for the head-name reads that build `Symbols`).
fn symName(site: *const Site, sym: term.SymId) []const u8 {
    return site.ctx.interner.stringBytes(site.ctx.interner.nameOf(@enumFromInt(@intFromEnum(sym))));
}

/// Build the arithmetic `Symbols` by reading the goal's (and premises') operator head-NAMES
/// — like `readPolyOps`. An absent symbol stays null (shrinking the fragment).
///
/// THE CARRIER COMES FIRST. One name can belong to two carriers in one step (the `sub` inside
/// `abs(sub(z, w))` in a goal over ℝ is ℂ's), so the step's own sort is settled from its
/// conclusion and only operations of that sort are read. `c.schema` qualifies the emitted lemma
/// CITES and, when given, must name a theory of that same sort.
fn readArithSymbols(site: *Site, goal: TermId, premises: []const TermId, c: ast.Step.Claim) Error!Symbols {
    var s: Symbols = .{ .interner = site.ctx.interner };
    s.nat = carrier.ofFormula(site.ctx.interner, site.pool, goal) orelse for (premises) |p| {
        if (carrier.ofFormula(site.ctx.interner, site.pool, p)) |sort| break sort;
    } else null;
    const selected = selectedNamespace(site, c);
    if (selected) |ns| if (s.nat) |nat| if (carrier.ofTheory(site.ctx, ns, site.model)) |sort| if (s.foreign(sort))
        return site.fail(c.schema.?.start, "arithmetic: the goal is about '{s}', but '{s}' is a theory of '{s}'", .{ sortText(site, nat), site.text(c.schema.?), sortText(site, sort) });
    try collectArithSyms(site, goal, &s);
    for (premises) |p| try collectArithSyms(site, p, &s);
    // Fill any core operator ABSENT from the goal by IDENT lookup, in the proving file and then
    // in the selected theory (best-effort, no
    // fetch/suspend). A pure-succ order goal like `less_than(succ(ZERO), succ(succ(ZERO)))` has
    // no `add`, but the order cert needs it for `aGapShowsLessThan`'s `add(a, succ(d)) = b`.
    // Absent (not a top-level ident), or a namesake over another sort → stays null.
    for ([_]?InternPool.Index{ site.laws.ns, selected }) |maybe_ns| {
        const ns = maybe_ns orelse continue;
        if (s.add == null) s.add = resolveArithSym(site, &s, ns, "add", .oper);
        if (s.mul == null) s.mul = resolveArithSym(site, &s, ns, "mul", .oper);
        if (s.succ == null) s.succ = resolveArithSym(site, &s, ns, "succ", .oper);
        if (s.prev == null) s.prev = resolveArithSym(site, &s, ns, "prev", .oper);
        if (s.zero == null) s.zero = resolveArithSym(site, &s, ns, "ZERO", .constant);
        if (s.one == null) s.one = resolveArithSym(site, &s, ns, "ONE", .constant);
        if (s.neg == null) s.neg = resolveArithSym(site, &s, ns, "neg", .oper);
        if (s.sub == null) s.sub = resolveArithSym(site, &s, ns, "sub", .oper);
        if (s.less_than == null) s.less_than = resolveArithSym(site, &s, ns, "lessThan", .pred);
    }

    // a step with no relation in it at all (a bare `nonneg` goal apart) has no sort of its own:
    // take the one its vocabulary is about.
    if (s.nat == null) {
        const anchor = s.succ orelse s.add orelse s.zero orelse s.one orelse s.mul orelse s.sub orelse s.neg;
        if (anchor) |sym| s.nat = carrier.ofSymbol(site.ctx.interner, sym, .oper);
    }
    // A carrier with a `recip` is a field: its order is dense, and the decision reads it over ℚ.
    // Read over ℤ, `a < b -> b < a + 1 -> false` would hold of ℝ.
    // Looked up where `read` demanded it: the laws' theory and the selected one.
    for ([_]?InternPool.Index{ site.laws.ns, selected }) |maybe_ns| {
        const ns = maybe_ns orelse continue;
        if (resolveArithSym(site, &s, ns, "recip", .oper) != null) s.dense = true;
    }
    // A well-known `nonneg` predicate: the theory's request to constrain its variables nonneg,
    // read as x ≥ 0 by the engine and injected per free var below. Resolved by IDENT lookup
    // (best-effort, no fetch/suspend) — it's a top-level alias, resolved in the read pass.
    for ([_]?InternPool.Index{ site.ns, site.laws.ns, selected }) |maybe_ns| {
        const ns = maybe_ns orelse continue;
        if (s.nonneg == null) s.nonneg = resolveArithSym(site, &s, ns, "nonneg", .pred);
    }
    // The NAME only says where to look. The assumption holds only where the symbol's own
    // theory proves it of everything — ℕ's `nonnegAll` — and ℤ's `nonneg`, a real sign test,
    // has no such fact. Unlicensed → pure ℤ.
    if (s.nonneg) |nn| if (!(try nonnegHoldsEverywhere(site, nn, s.nat))) {
        s.sign_test = nn;
        s.nonneg = null;
    };
    return s;
}

/// The fact that licenses reading `nonneg` as "every variable of the carrier is nonneg".
const nonneg_licence = "nonnegAll";

/// Demand `nonneg` in `file` (namespace `ns`) when that file declares it, and the fact licensing
/// it (`nonnegHoldsEverywhere`) in the theory that declares the symbol, when that theory states
/// one. Without `nonneg` resolved a ℕ goal is read over ℤ, where `n <= add(n, g)` is false.
fn demandNonneg(site: *Site, file: InternPool.Index, ns: InternPool.Index, model: InternPool.Index, loc: u32) Allocator.Error!?Engine.TaskIndex {
    const nonneg_id = site.ctx.interner.internString("nonneg") catch return error.OutOfMemory;
    const fid = site.ctx.fileOf(file) orelse return null;
    const decl = site.ctx.declOf(fid, nonneg_id) orelse return null;
    if (decl.* == .macro) return null;
    const ref: RefScan.Ref = .{ .ns = null, .name = nonneg_id, .domain = .ident, .loc = loc, .loc_file = site.file };
    if (try Demand.resolveRefs(site.ctx, site.h, file, ns, model, site.self_key, &.{ref})) |blocked| return blocked;
    const st = site.ctx.idents.lookup(site.ctx.io, .{ .namespace = ns, .name = nonneg_id }) orelse return null;
    if (st != .done) return null;
    const home = site.ctx.idents.homeOf(site.ctx.io, st.done.index) orelse return null;
    const home_file = site.ctx.interner.keyOf(home.namespace).namespace.file;
    const licence_id = site.ctx.interner.internString(nonneg_licence) catch return error.OutOfMemory;
    const hf = site.ctx.fileOf(home_file) orelse return null;
    if (site.ctx.declOf(hf, licence_id) == null) return null;
    const licence: RefScan.Ref = .{ .ns = null, .name = licence_id, .domain = .fact, .loc = loc, .loc_file = site.file };
    return Demand.resolveRefs(site.ctx, site.h, home_file, home.namespace, .universe, site.self_key, &.{licence});
}

/// Does the theory that DECLARES `nn` prove `forall x: <carrier>; nn(x)`, under the name
/// `nonneg_licence`? The statement is compared term for term, same symbol and same sort, so a
/// fact of that name saying anything else licenses nothing. `read` demands the fact.
fn nonnegHoldsEverywhere(site: *Site, nn: term.SymId, nat: ?SortId) Error!bool {
    const sort = nat orelse return false;
    const home = site.ctx.idents.homeOf(site.ctx.io, @enumFromInt(@intFromEnum(nn))) orelse return false;
    const name = try site.ctx.interner.internString(nonneg_licence);
    const state = site.ctx.facts.lookup(site.ctx.io, .{ .namespace = home.namespace, .name = name }) orelse return false;
    const fact = switch (state) {
        .proven => |x| x,
        .in_flight, .pending => return false,
    };
    if (site.ctx.interner.keyOf(fact) != .fact) return false;
    const stated = try site.pool.copyIn(site.ctx.interner, site.ctx.interner.keyOf(fact).fact.formula);
    const x = try site.pool.add(.{ .fvar = .{ .name = name, .sort = sort } });
    const expected = try closeForallVar(site, try site.pool.addApp(.pred, nn, &.{x}), name, sort);
    return site.pool.alphaEq(stated, expected);
}

fn sortText(site: *const Site, sort: SortId) []const u8 {
    return site.ctx.interner.sortName(@enumFromInt(@intFromEnum(sort)));
}

/// The namespace the step's `(theory)` selector names, once the read pass has fetched it.
fn selectedNamespace(site: *const Site, c: ast.Step.Claim) ?InternPool.Index {
    const sel = c.schema orelse return null;
    const state = site.ctx.idents.lookup(site.ctx.io, .{ .namespace = site.ns, .name = tokName(sel) }) orelse return null;
    if (state != .done) return null;
    return switch (site.ctx.interner.keyOf(state.done.index)) {
        .import => |m| m.namespace,
        else => null,
    };
}

/// Resolve a well-known arithmetic symbol by NAME in this proof's namespace (a `done` IdentKV
/// entry of the given kind), or null. No fetch/suspend — a top-level alias/decl is resolved in
/// the read pass; an absent name reads as unresolved. This is the demand-framework equivalent
/// of the old scope-based `wellKnownSym`.
/// A namesake over another sort than the carrier is not this step's, and reads as absent.
fn resolveArithSym(site: *Site, s: *const Symbols, ns: InternPool.Index, name: []const u8, comptime kind: carrier.SymKind) ?term.SymId {
    const model = if (ns == site.laws.ns) site.laws.model else site.model;
    const sym = carrier.lookup(site.ctx, ns, model, name, kind) orelse return null;
    if (carrier.ofSymbol(site.ctx.interner, sym, kind)) |sort| if (s.foreign(sort)) return null;
    return sym;
}

/// Collect a `nonneg(t)` guard into `out` for each distinct free var of the arithmetic sort in
/// `id` (dedup by name), and for each distinct OPAQUE application into the carrier (`size(a)`,
/// dedup by term) — the ℕ theory's x ≥ 0 the pure-ℤ engine needs. The decision reads an opaque
/// application as a free atom, so without its guard it ranges below zero and refutes a true goal
/// (`size(a) <= add(size(a), size(b))`). `nonnegAll` licenses the guard for every term of the
/// carrier, and the guards feed only the decision, never a certificate.
fn collectArithNonneg(site: *Site, id: TermId, symbols: *const Symbols, nat: term.SortId, nn: term.SymId, seen: *std.AutoHashMapUnmanaged(StrId, void), out: *std.ArrayList(TermId)) Error!void {
    // collect one `nonneg(x)` per distinct nat-sorted fvar. Iterative work-stack; the `seen` dedup
    // makes emission order-independent. NOTE the original emits the fvar's `nonneg` on FIRST sight
    // in traversal order — dedup by name means the SET is identical regardless of stack order.
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    var stack: std.ArrayList(TermId) = .empty;
    try stack.append(wa, id);
    while (stack.pop()) |cur| {
        const node = site.pool.get(cur);
        switch (node) {
            .fvar => |v| {
                if (v.sort != nat) continue;
                const gop = seen.getOrPut(site.ctx.arena, v.name) catch return error.OutOfMemory;
                if (gop.found_existing) continue;
                try out.append(site.ctx.arena, try site.pool.addApp(.pred, nn, &.{cur}));
            },
            .app => |a| {
                if (isOpaqueIntoCarrier(site, symbols, a.sym)) {
                    const guard = try site.pool.addApp(.pred, nn, &.{cur});
                    if (std.mem.indexOfScalar(TermId, out.items, guard) == null) try out.append(site.ctx.arena, guard);
                }
                try site.pool.pushChildren(&stack, wa, node);
            },
            else => try site.pool.pushChildren(&stack, wa, node),
        }
    }
}

/// Is `sym` an operation into the carrier that the decision does not read (so treats as a free
/// atom)? The arithmetic vocabulary is read, not abstracted, and needs no guard.
fn isOpaqueIntoCarrier(site: *Site, symbols: *const Symbols, sym: term.SymId) bool {
    for ([_]?term.SymId{ symbols.zero, symbols.one, symbols.succ, symbols.prev, symbols.add, symbols.neg, symbols.sub }) |known| {
        if (known == sym) return false;
    }
    const sort = carrier.ofSymbol(site.ctx.interner, sym, .oper) orelse return false;
    return !symbols.foreign(sort);
}

fn collectArithSyms(site: *Site, id: TermId, s: *Symbols) Error!void {
    // resolve the arithmetic vocabulary by well-known name over the whole term. Iterative work-
    // stack; field-setting is order-independent (a name maps to one sym).
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    var stack: std.ArrayList(TermId) = .empty;
    try stack.append(wa, id);
    while (stack.pop()) |cur| {
        const node = site.pool.get(cur);
        switch (node) {
            .app, .pred => |a| {
                const name = symName(site, a.sym);
                const own = if (carrier.ofSymbol(site.ctx.interner, a.sym, if (node == .pred) .pred else .oper)) |sort| !s.foreign(sort) else false;
                if (!own) {
                    // a namesake over another sort, or a name with no sort: not this step's
                } else if (std.mem.eql(u8, name, "ZERO")) s.zero = a.sym //
                else if (std.mem.eql(u8, name, "ONE")) s.one = a.sym //
                else if (std.mem.eql(u8, name, "succ")) s.succ = a.sym //
                else if (std.mem.eql(u8, name, "prev")) s.prev = a.sym //
                else if (std.mem.eql(u8, name, "add")) s.add = a.sym //
                else if (std.mem.eql(u8, name, "mul")) s.mul = a.sym //
                else if (std.mem.eql(u8, name, "neg")) s.neg = a.sym //
                else if (std.mem.eql(u8, name, "sub")) s.sub = a.sym //
                else if (std.mem.eql(u8, name, "lessThan")) s.less_than = a.sym //
                else if (std.mem.eql(u8, name, "nonneg")) s.nonneg = a.sym;
                try site.pool.pushChildren(&stack, wa, node);
            },
            .eq, .not, .bin, .quant => try site.pool.pushChildren(&stack, wa, node),
            else => {},
        }
    }
}

/// Does the term `id` mention the symbol `want` anywhere?
fn usesSym(site: *Site, want: term.SymId, id: TermId) bool {
    var fb = std.heap.stackFallback(term.Pool.inline_stack * @sizeOf(TermId), site.ctx.gpa);
    const a = fb.get();
    var stack: std.ArrayList(TermId) = .empty;
    defer stack.deinit(a);
    stack.append(a, id) catch return true; // OOM conservative
    while (stack.pop()) |cur| {
        const node = site.pool.get(cur);
        switch (node) {
            .app, .pred => |ap| if (ap.sym == want) return true,
            else => {},
        }
        site.pool.pushChildren(&stack, a, node) catch return true;
    }
    return false;
}

/// A cite token for a well-known lemma named `name`, qualified by the theory selector
/// `c.schema` (bare when absent) — the generated ProveTask resolves + kernel-checks it. No
/// facts.lookup here.
fn wkCite(site: *Site, name: []const u8, c: ast.Step.Claim) Error!lexer.Token {
    const nid = site.ctx.interner.internString(name) catch return error.OutOfMemory;
    return .{
        .tag = .identifier,
        .start = c.rule.start,
        .end = c.rule.start,
        .name = nid,
        .qualifier = if (c.schema) |sel| sel.name else InternPool.Index.none,
    };
}

/// Resolve a cited premise `ref` (an equation or `less_than` atom) to its formula + how the
/// cert cites it (a LOCAL step restated by hypothesis, or a GLOBAL fact cited by name). Only
/// LOCAL refs are schema antecedents; a GLOBAL premise is cited inside the cert.
const ArithPremise = struct {
    formula: TermId,
    local: bool,
    /// LOCAL: the restated-hypothesis label (a schema antecedent). GLOBAL: unused.
    hyp: StrId,
    /// GLOBAL: the cite token + kind. LOCAL: unused.
    head: lexer.Token,
    /// a defined constant's clause `C = t`, added by `withConstantClauses` rather than cited
    clause: bool = false,
};

fn resolveArithPremise(site: *Site, w: *const Walk, ref: lexer.Token) Error!ArithPremise {
    const is_local = ref.qualifier == InternPool.Index.none and w.findStep(Site.tokName(ref)) != null;
    if (is_local) {
        const sref = try site.resolveStepRef(w, ref);
        return .{
            .formula = site.producerPremiseFormula(sref),
            .local = true,
            .hyp = try common.premiseHypLabel(site, ref),
            .head = ref,
        };
    }
    // `--fast` racks no proof for a cited fact, so the decision reads its statement alone.
    const formula = try common.citedFactFormula(site, ref);
    return .{
        .formula = formula,
        .local = false,
        .hyp = undefined,
        .head = ref,
    };
}

/// The cited premises plus the defining clause of every DEFINED CONSTANT the goal or a premise
/// mentions (`const TWO: Real: TWO = add(ONE, ONE).`), each a GLOBAL premise cited by the
/// clause's published name. A constant is otherwise an opaque atom the decision cannot read, so
/// `lessThan(ZERO, TWO)` would rest on a free variable standing in for it. Clauses can mention
/// further defined constants, so the scan runs over each added clause too.
///
/// Only a constant the step can cite is unfolded: one declared in the proving file (cited bare)
/// or in the theory the step selects (cited through the selector). Any other stays opaque.
fn withConstantClauses(site: *Site, goal: TermId, cited: []const ArithPremise, c: ast.Step.Claim) Error![]ArithPremise {
    var out: std.ArrayList(ArithPremise) = .empty;
    try out.appendSlice(site.ctx.arena, cited);
    var seen: std.AutoHashMapUnmanaged(term.SymId, void) = .empty;
    var pending: std.ArrayList(TermId) = .empty;
    try pending.append(site.ctx.arena, goal);
    for (cited) |p| try pending.append(site.ctx.arena, p.formula);
    const selected_file: ?InternPool.Index = if (selectedNamespace(site, c)) |ns| site.ctx.interner.keyOf(ns).namespace.file else null;
    while (pending.pop()) |formula| {
        var consts: std.ArrayList(term.SymId) = .empty;
        try collectNullaryApps(site, formula, &consts);
        for (consts.items) |sym| {
            if ((try seen.fetchPut(site.ctx.arena, sym, {})) != null) continue;
            const ix: InternPool.Index = @enumFromInt(@intFromEnum(sym));
            if (site.ctx.interner.keyOf(ix) != .constant) continue;
            const home = site.ctx.idents.homeOf(site.ctx.io, ix) orelse continue;
            const home_file = site.ctx.interner.keyOf(home.namespace).namespace.file;
            const qualifier = if (home_file == site.file)
                InternPool.Index.none
            else if (selected_file != null and home_file == selected_file.?)
                c.schema.?.name
            else
                continue;
            const fid = site.ctx.fileOf(home_file) orelse continue;
            const decl = site.ctx.declOf(fid, home.name) orelse continue;
            if (decl.* != .constant or decl.constant != .local or decl.constant.local.definition == null) continue;
            const clause = site.ctx.interner.definitionClauseName(site.ctx.arena, site.ctx.interner.stringBytes(home.name), 0) catch return error.OutOfMemory;
            const head: lexer.Token = .{ .tag = .identifier, .start = c.rule.start, .end = c.rule.start, .name = clause, .qualifier = qualifier };
            const formula_c = try common.factStatement(site, head);
            try out.append(site.ctx.arena, .{ .formula = formula_c, .local = false, .hyp = undefined, .head = head, .clause = true });
            try pending.append(site.ctx.arena, formula_c);
        }
    }
    return out.items;
}

/// Every symbol applied to no arguments in `id` (a constant), in visiting order.
fn collectNullaryApps(site: *Site, id: TermId, out: *std.ArrayList(term.SymId)) Error!void {
    var stack: std.ArrayList(TermId) = .empty;
    try stack.append(site.ctx.arena, id);
    while (stack.pop()) |cur| {
        const node = site.pool.get(cur);
        if (node == .app and node.app.args.len == 0) try out.append(site.ctx.arena, node.app.sym);
        try site.pool.pushChildren(&stack, site.ctx.arena, node);
    }
}

/// The arithmetic certificate emitter: a growable step list plus the shared builder. Mirrors
/// the old `emitStep`/`newBlock` API onto `ast.Step`s the kernel re-checks.
const ArithCert = struct {
    p: *Site,
    b: *Accelerants.Builder,
    c: ast.Step.Claim,

    /// A claim step `@label | <formula> [by <rule> args refs]`; refs are label StrIds.
    pub fn claim(self: *ArithCert, block: *std.ArrayList(ast.Step), formula: TermId, rule: []const u8, args: []const *const ast.Expr, refs: []const StrId) Error!StrId {
        const toks = try self.p.ctx.arena.alloc(lexer.Token, refs.len);
        for (refs, toks) |r, *o| o.* = self.b.tok(r);
        const label = try self.p.freshNamed("arith");
        try block.append(self.p.ctx.arena, try self.b.claimStep(label, try self.b.termExpr(formula), .by, try common.internStrRt(self.p, rule), args, toks));
        return label;
    }

    /// Cite a well-known lemma by name (qualified by the theory selector, so it crosses through
    /// `theory`); returns the cite step's label (its formula = the lemma's `forall …` statement).
    pub fn citeLemma(self: *ArithCert, block: *std.ArrayList(ast.Step), name: []const u8, formula: TermId) Error!StrId {
        const label = try self.p.freshNamed("arith-lemma");
        try block.append(self.p.ctx.arena, try self.b.citeStep(label, try self.b.termExpr(formula), try wkCite(self.p, name, self.c)));
        return label;
    }

    /// Cite a GLOBAL user premise (arith premise) by its own head token.
    pub fn citeGlobalPremise(self: *ArithCert, block: *std.ArrayList(ast.Step), prem: ArithPremise) Error!StrId {
        const label = try self.p.freshNamed("arith-prem");
        try block.append(self.p.ctx.arena, try self.b.citeStep(label, try self.b.termExpr(prem.formula), prem.head));
        return label;
    }

    /// `apply_at` the fact at `label` (formula `cur`) at each binding, appending steps;
    /// returns the final label + opened formula.
    pub fn elimChain(self: *ArithCert, block: *std.ArrayList(ast.Step), label: StrId, cur: TermId, bindings: []const TermId) Error!struct { label: StrId, formula: TermId } {
        var cur_label = label;
        var cur_formula = cur;
        for (bindings) |val| {
            const qn = self.p.pool.get(cur_formula);
            const opened = try self.p.pool.open(qn.quant.body, val);
            const arg1 = try self.p.ctx.arena.alloc(*const ast.Expr, 1);
            arg1[0] = try self.b.termExpr(val);
            cur_label = try self.claim(block, opened, "apply_at", arg1, &.{cur_label});
            cur_formula = opened;
        }
        return .{ .label = cur_label, .formula = cur_formula };
    }

    /// A `fix name: sort { steps }` block step (returns the step + label).
    pub fn fixStep(self: *ArithCert, label_prefix: []const u8, name: StrId, sort: SortId, steps: []const ast.Step) Error!struct { step: ast.Step, label: StrId } {
        const fix_label = try self.p.freshNamed(label_prefix);
        const bname = self.b.tok(try common.displayName(self.p, name));
        return .{ .step = .{ .label = self.b.tok(fix_label), .body = .{ .fix = .{ .name = bname, .sort = self.b.sortTok(sort), .steps = steps } } }, .label = fix_label };
    }
};

/// `[using arithmetic (theory)? refs… (fallback(thm))?]` — the entry producer for both the
/// bare `arithmetic` and the `arithmetic_quantified` alias (same body; the goal shape drives
/// the ∀-peel). See `buildArithmetic`.
pub fn produceArithmetic(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    if (c.args.len != 0) return site.fail(c.rule.start, "arithmetic takes no arguments", .{});
    return buildArithmetic(site, w, e, goal, c);
}

/// The arithmetic core: DECIDE the goal from its cited premises (+ injected nonneg guards),
/// then walk the certifier chain (equation/order/exists → premise-combination → Farkas →
/// Cooper), first that certifies wins, emitting its cert as the synthetic schema's proof.
/// A declined-but-valid goal with `fallback(thm)` emits the fallback path; else a terminal
/// error. STRICT ONLY — never a trusted verdict.
/// The diagnostic for a refuted `arithmetic` goal. Shared by the DECISION GATE (which runs in
/// both modes) and the strict certifier path, because both refute on the same `decideMixed`
/// verdict and a reader deserves the same message either way — the gate used to carry only the
/// two degenerate branches, so running it in strict (e884a17) silently downgraded every
/// countermodel to "the statement is false" and broke three goldens.
///
/// Three shapes, in order of what they can tell you:
///   - an abstracted opaque subterm (`mul(a, b)`, `f(x)`) is in the countermodel: the goal
///     needs more than linear arithmetic, and its atom values are not independently
///     realizable, so naming the subterm beats inventing numbers;
///   - no values and no opaques: nothing to show, the statement is just false;
///   - otherwise: the falsifying assignment, with the abstraction's params (p1, p2, …) mapped
///     back to the CALLER's own variable names and sorted for stability.
fn arithCountermodelFail(
    site: *Site,
    loc: u32,
    cm: anytype,
    abs: common.FvarAbstraction,
    prems: []const ArithPremise,
) Error!?Accelerants.Synthetic {
    for (cm.values) |a| if (a.term) |offending| if (!pinnedByClause(site, prems, offending))
        return site.fail(loc, "arithmetic: '{s}' is outside linear arithmetic, so the decision cannot settle this step and no certificate proves it; cite the facts that fix its value, or name a proven theorem with `fallback(thm)`", .{try site.renderTerm(offending)});
    // a defined constant pinned by its clause is not a variable of the countermodel
    var free_values: std.ArrayList(@TypeOf(cm.values[0])) = .empty;
    for (cm.values) |a| if (a.term == null) try free_values.append(site.ctx.arena, a);
    if (free_values.items.len == 0 and cm.opaques.len == 0)
        return site.fail(loc, "arithmetic: the statement is false", .{});
    const Shown = struct { name: []const u8, value: i128, den: i128 };
    const shown = try site.ctx.arena.alloc(Shown, free_values.items.len);
    for (free_values.items, shown) |a, *out| {
        var orig = a.name;
        for (abs.names, abs.origs) |pn, on| if (pn == a.name) {
            orig = on;
        };
        out.* = .{ .name = site.ctx.interner.stringBytes(try common.displayName(site, orig)), .value = a.value, .den = a.den };
    }
    std.mem.sort(Shown, shown, {}, struct {
        fn lessThan(_: void, x: Shown, y: Shown) bool {
            return std.mem.lessThan(u8, x.name, y.name);
        }
    }.lessThan);
    var msg: std.Io.Writer.Allocating = .init(site.ctx.arena);
    var count: usize = 0;
    for (shown) |a| {
        msg.writer.print("{s}{s} := {d}", .{ if (count > 0) ", " else "", a.name, a.value }) catch return error.OutOfMemory;
        if (a.den != 1) msg.writer.print("/{d}", .{a.den}) catch return error.OutOfMemory;
        count += 1;
    }
    for (cm.opaques) |lit| {
        msg.writer.print("{s}{s} := {s}", .{ if (count > 0) ", " else "", try site.renderTerm(lit.atom), if (lit.value) "true" else "false" }) catch return error.OutOfMemory;
        count += 1;
    }
    return site.fail(loc, "arithmetic: false at {s}", .{msg.written()});
}

fn buildArithmetic(site: *Site, w: *const Walk, e: *Elab, goal: TermId, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    // `--fast` declines to EMIT the certificate; the DECISION still runs. (It did run until
    // `4d84393` restored per-word admit and inserted an early return here, collapsing it away —
    // which let `--fast` accept `succ(ZERO) = succ(succ(ZERO))` and `add(a, succ(b)) < a`, both
    // plainly false.) The decision admits on exactly ONE outcome: the goal is TRUE.
    //
    //   FALSE                     -> fail, with strict's own diagnostic.
    //   TRUE (certifiable or not) -> admit. Certifiability is a fact about our CERTIFIER
    //                                strategies, not about the goal, so `--fast` accepts both
    //                                and never consults `fallback(...)` — a fallback supplies a
    //                                CERTIFICATE, which `--fast` is not building.
    //   SHAPE IT CANNOT HANDLE    -> fail. Nothing was adjudicated, so admitting would invent
    //                                a verdict; strict reports the same gap.
    //
    // The admit point is after the decision below, before the certifier chain — which exists
    // only to BUILD a certificate. The well-known idents the decision needs (`nonneg` above
    // all, which picks the ℕ-vs-ℤ fragment) are demanded in the read pass by
    // `demandArithIdents`, for trusted steps as well as untrusted — without that the decision
    // here would read a ℕ goal over ℤ. See design/acceleration.md.
    var b: Accelerants.Builder = .{ .arena = site.ctx.arena, .interner = site.ctx.interner, .pool = site.pool, .loc = c.rule.start };

    // resolve cited premises (local steps / global facts), then add the defining clause of each
    // defined constant they or the goal mention.
    const cited = try site.ctx.arena.alloc(ArithPremise, c.refs.len);
    for (c.refs, cited) |r, *out| out.* = try resolveArithPremise(site, w, r);
    const prems = try withConstantClauses(site, goal, cited, c);
    const prem_formulae = try site.ctx.arena.alloc(TermId, prems.len);
    for (prems, prem_formulae) |p, *out| out.* = p.formula;

    const symbols = try readArithSymbols(site, goal, prem_formulae, c);

    // ABSTRACT genuinely-free caller-local fvars (an enclosing `fix`) into value params — so
    // the cert steps, premises and schema body all speak the param names. (The ∀-goal's own
    // binders are NOT free here; they are peeled into eigenvariables by each cert path.)
    var local_pf: std.ArrayList(TermId) = .empty;
    for (prems) |p| if (p.local) try local_pf.append(site.ctx.arena, p.formula);
    const ag = try common.abstractGoal(site, &b, goal, local_pf.items, &.{});
    const abs = ag.abs;
    const goal_p = ag.goal_p;
    for (prems, prem_formulae) |*p, *pf| {
        p.formula = try common.substFvarsToParams(site, p.formula, abs);
        pf.* = p.formula;
    }

    // THE DECISION — under `--fast`, the whole of the check. Same inputs as the strict decide
    // below (abstracted goal, param-substituted premises, injected `nonneg` guards), so the two
    // modes always agree on the goal's truth.
    // THE DECISION GATE, run in BOTH modes. Strict must apply every gate `--fast` applies and
    // then additionally emit and kernel-check the certificate; a gate that runs only under
    // `--fast` lets the two modes DISAGREE, which is the invariant's whole point. This block
    // used to be wrapped in `if (prove.admit_mode)`, so strict skipped it and fell straight
    // through to the certifier — and `--fast` could then REJECT a step strict accepted (the
    // mirror of the 2026-10-26 sweep, which only probed the other direction).
    //
    // Only the ADMIT differs by mode: on `.valid`, `--fast` is done and strict goes on to
    // build the certificate.
    {
        const peel = try arithPeel(site, goal_p);
        var dprems: std.ArrayList(TermId) = .empty;
        try dprems.appendSlice(site.ctx.arena, prem_formulae);
        if (symbols.nonneg) |nn| if (symbols.nat) |nat| {
            var seen: std.AutoHashMapUnmanaged(StrId, void) = .empty;
            try collectArithNonneg(site, peel.body, &symbols, nat, nn, &seen, &dprems);
            for (prem_formulae) |pf| try collectArithNonneg(site, pf, &symbols, nat, nn, &seen, &dprems);
        };
        switch (try decideArith(site, symbols, dprems.items, peel.body)) {
            .valid => {
                if (site.admit_mode) {
                    site.admit_ok = true;
                    return null;
                }
                // strict: decided TRUE, now go build the certificate below.
            },
            .countermodel => |cm| {
                // Does this refutation rest on an ABSTRACTED OPAQUE SUBTERM (`sumTo(succ(k))`,
                // `mul(a, b)`)? Then the decision adjudicated NOTHING: it replaced the subterm
                // with a fresh variable free to range, so the "countermodel" is an artifact of
                // that abstraction rather than a falsifying assignment — a cited premise may
                // well pin the subterm's value, which is exactly how `examples/gauss.b4m` is
                // true and certifiable while the decision cannot see it.
                var abstained = false;
                for (cm.values) |a| if (a.term) |t| if (!pinnedByClause(site, prems, t)) {
                    abstained = true;
                };
                // AN ABSTENTION IS NOT A VERDICT, so neither mode may admit on it. Both fall
                // through to the certifier: `--fast` must never reject what strict certifies, and
                // must never accept a goal nothing adjudicated, which may be false. A certificate
                // or a matching `fallback(thm)` carries the step; otherwise it fails in both modes,
                // naming the unknown term. A genuine countermodel (nothing opaque in it) is a real
                // refutation and rejects at once.
                if (!abstained) return arithCountermodelFail(site, c.rule.start, cm, abs, prems);
            },
            .too_many_atoms => |n| return site.fail(c.rule.start, "arithmetic: {d} distinct atoms exceeds the limit of {d}", .{ n, smt.atom_limit }),
            .too_large => return site.fail(c.rule.start, "arithmetic: decision exceeded the work limit", .{}),
            .overflow => return site.fail(c.rule.start, "arithmetic: coefficient overflow", .{}),
        }
    }

    // build the cert into a fresh step list. Try each certifier in order — every path is
    // kernel-checked, so we CERTIFY FIRST and only run the decision procedure for a good error
    // when all decline. (The decision gate would otherwise need the theory's per-variable
    // `nonneg` guard for a ℕ order goal — resolvable only by an ident fetch — while the cert
    // itself, e.g. an order goal whose difference is a literal `succ`-tower, never needs it.)
    var cert: ArithCert = .{ .p = site, .b = &b, .c = c };
    var body_steps: std.ArrayList(ast.Step) = .empty;
    var proved_prop: TermId = goal_p; // the eigen-closed prop the wrapped cert concludes
    var certified = false;
    if (try arithEquationCert(site, &cert, &body_steps, goal_p, &proved_prop, prems, symbols)) {
        certified = true;
    } else if (try arithFarkasCert(site, &cert, &body_steps, goal_p, &proved_prop, prems, symbols)) {
        certified = true;
    } else if (try arithCooperCert(site, &cert, &body_steps, goal_p, &proved_prop, symbols)) {
        certified = true;
    } else if (try arithMixedCert(site, &cert, &body_steps, goal_p, &proved_prop, prems, symbols)) {
        certified = true;
    } else if (try arithFieldNumeralCert(site, &cert, &body_steps, goal_p, &proved_prop, prems, symbols)) {
        certified = true;
    }

    if (!certified) {
        if (c.fallback) |fb| {
            // `--fast` reaches here only from an abstention: a matching fallback carries it
            const synthetic = try buildArithFallback(site, w, e, &b, fb, goal_p, prems, abs, c);
            if (site.admit_mode and synthetic != null) {
                site.admit_ok = true;
                return null;
            }
            return synthetic;
        }
        // DECIDE to produce a good error: a genuine non-consequence names the countermodel; a
        // valid-but-uncertifiable goal reports the fragment gap. Strip the ∀-Nat prefix +
        // inject the theory's per-variable `nonneg` guard (when it binds one) so a ℕ order
        // goal decides true.
        const decide_peel = try arithPeel(site, goal_p);
        var decide_prems: std.ArrayList(TermId) = .empty;
        try decide_prems.appendSlice(site.ctx.arena, prem_formulae);
        if (symbols.nonneg) |nn| if (symbols.nat) |nat| {
            var seen: std.AutoHashMapUnmanaged(StrId, void) = .empty;
            try collectArithNonneg(site, decide_peel.body, &symbols, nat, nn, &seen, &decide_prems);
            for (prem_formulae) |pf| try collectArithNonneg(site, pf, &symbols, nat, nn, &seen, &decide_prems);
        };
        const verdict = decideArith(site, symbols, decide_prems.items, decide_peel.body) catch return error.OutOfMemory;
        switch (verdict) {
            .valid => {
                // every link declined; name each one's reason (the farkas link needs the order
                // predicate, the others decline on shape).
                const farkas_reason: []const u8 = if (symbols.less_than == null) "theory lacks symbol 'lessThan'" else "form not in certification scope";
                return site.fail(c.rule.start, "'arithmetic' is valid but no certifier could prove it here:\n  - equation/order/exists: form not in certification scope\n  - mixed-skeleton: form not in certification scope\n  - farkas: {s}\n  - cooper: form not in certification scope\nuse --fast to accept the accelerated verdict", .{farkas_reason});
            },
            .countermodel => |cm| return arithCountermodelFail(site, c.rule.start, cm, abs, prems),
            .too_many_atoms => |n| return site.fail(c.rule.start, "arithmetic: {d} distinct atoms exceeds the limit of {d}", .{ n, smt.atom_limit }),
            .too_large => return site.fail(c.rule.start, "arithmetic: decision exceeded the work limit", .{}),
            .overflow => return site.fail(c.rule.start, "arithmetic: coefficient overflow", .{}),
        }
    }
    // certified on our own: a `fallback(thm)` is redundant (strict; --draft suppresses).
    if (c.fallback) |fb| {
        if (!site.ctx.verify.draft) return site.fail(fb.start, "'arithmetic' certifies this goal on its own — the fallback '{s}' is unnecessary; drop `fallback({s})`", .{ site.text(fb), site.text(fb) });
    }

    // `--fast` reaches here only from an abstention the certifier has now settled
    if (site.admit_mode) {
        site.admit_ok = true;
        return null;
    }

    // package with the cert's ACTUAL conclusion (`proved_prop`), not the raw `goal_p`: the
    // ∀-re-generalization shell (wrapArithForall) re-quantifies at the eigenvariables' fresh
    // names, so `proved_prop` is alpha-equal to `goal_p` but its binder hints match the proof's
    // final `generalize` steps. Declaring the schema body from `proved_prop` keeps the stated
    // schema and the emitted proof's conclusion byte-identical (a hint mismatch would surface as
    // "claims forall b1 but derives forall …", the cooper_witness bug).
    return try packageArith(site, w, &b, "arithmetic", proved_prop, prems, abs, body_steps.items, c);
}

/// Package the emitted cert `body_steps` (proving the param-substituted `goal_p`) as the
/// synthetic schema: body = `localPrem0 -> … -> goal_p` wrapped in `assume` blocks for the
/// LOCAL premises; params from the abstracted caller-locals; deterministic hash name.
fn packageArith(site: *Site, w: *const Walk, b: *Accelerants.Builder, comptime prefix: []const u8, goal_p: TermId, prems: []const ArithPremise, abs: common.FvarAbstraction, body_steps: []const ast.Step, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    // LOCAL premises become schema antecedents (restated by hypothesis, discharged at the
    // call site) in ref order; GLOBAL premises are cited inside the cert (not antecedents).
    var local_cites: std.ArrayList(EqCert.RuleCite) = .empty;
    var local_formulae: std.ArrayList(TermId) = .empty;
    for (prems) |p| if (p.local) {
        try local_cites.append(site.ctx.arena, .{ .local = .{ .hyp = p.hyp } });
        try local_formulae.append(site.ctx.arena, p.formula);
    };

    const kept = try common.keptPremises(site, local_cites.items, local_formulae.items, body_steps);
    const kept_refs = try common.keptRefTokens(site, w, c.refs, local_cites.items, body_steps);
    const inner_prop = try common.impliesChain(site, goal_p, kept);
    const steps = try common.wrapSimplifyPremises(site, b, local_cites.items, local_formulae.items, goal_p, body_steps);

    const body_expr = try b.termExpr(inner_prop);
    const params = try site.ctx.arena.alloc(ast.SchemaParam, abs.names.len);
    for (abs.names, abs.sorts, params) |name, sort, *pp| {
        pp.* = .{ .name = b.tok(name), .kind = .{ .value = b.sortTok(sort) } };
    }

    const hash = Schema.termHash(site.ctx.interner, site.pool, inner_prop);
    const name = try b.intern(try std.fmt.allocPrint(site.ctx.arena, prefix ++ "{{{x}}}", .{hash}));
    return .{
        .name = name,
        .decl = .{ .theorem = .{ .local = .{ .fact = .{ .name = b.tok(name), .formula = body_expr, .params = params }, .steps = steps } } },
        .args = abs.args,
        .premises = kept_refs,
        .seen = b.seen.items,
        .assumed = b.assumed.items,
        .fvar_binds = try common.fvarBinds(site, w, abs),
    };
}

/// `fallback(thm)` path: the certifier chain declined (or the goal isn't in the certifiable
/// fragment) but the goal is an INSTANCE of the manually-proven theorem `fb`. Emit the cert:
/// cite `fb`, apply_at at the inferred witnesses, then modus_ponens each `->` antecedent
/// against the matching cited ref. Every step kernel-checked. Fast-path when `fb`'s statement
/// α-equals the goal (cite it directly). Packages the synthetic schema.
fn buildArithFallback(site: *Site, w: *const Walk, e: *Elab, b: *Accelerants.Builder, fb: lexer.Token, goal_p: TermId, prems: []const ArithPremise, abs: common.FvarAbstraction, c: ast.Step.Claim) Error!?Accelerants.Synthetic {
    _ = e;
    const fact = try site.resolveFactRef(fb);
    const key = site.ctx.interner.keyOf(fact).fact;
    const formula = try site.pool.copyIn(site.ctx.interner, key.formula);
    var cert: ArithCert = .{ .p = site, .b = b, .c = c };
    var block: std.ArrayList(ast.Step) = .empty;

    // FAST PATH: fb IS the goal (α-equal) — cite it directly.
    if (site.pool.alphaEq(formula, goal_p)) {
        const label = try site.freshNamed("arith-fallback");
        try block.append(site.ctx.arena, try b.citeStep(label, try b.termExpr(goal_p), fb));
        return try packageArith(site, w, b, "arithmetic", goal_p, prems, abs, block.items, c);
    }

    // SPECIALIZE PATH: peel fb's ∀ prefix into pattern fvars, split leading `->` antecedents.
    var pattern: std.ArrayList(term.Node.Fvar) = .empty;
    var f = formula;
    while (true) {
        const node = site.pool.get(f);
        if (node == .quant and node.quant.q == .forall) {
            const fv: term.Node.Fvar = .{ .name = try site.freshNamed("fallback-var"), .sort = node.quant.sort };
            try pattern.append(site.ctx.arena, fv);
            f = try site.pool.open(node.quant.body, try site.pool.add(.{ .fvar = fv }));
        } else break;
    }
    var antecedents: std.ArrayList(TermId) = .empty;
    while (true) {
        const node = site.pool.get(f);
        if (node == .bin and node.bin.op == .implies) {
            try antecedents.append(site.ctx.arena, node.bin.lhs);
            f = node.bin.rhs;
        } else break;
    }
    // infer each pattern var by matching the consequent against the goal.
    var binds: std.AutoHashMapUnmanaged(StrId, TermId) = .empty;
    if (!try arithMatchPattern(site, pattern.items, f, goal_p, &binds)) {
        return site.fail(fb.start, "fallback theorem '{s}' does not prove this goal (its conclusion does not match, even after specialization)", .{site.text(fb)});
    }
    const witnesses = try site.ctx.arena.alloc(TermId, pattern.items.len);
    for (pattern.items, witnesses) |pv, *out| {
        out.* = binds.get(pv.name) orelse
            return site.fail(fb.start, "fallback theorem '{s}' does not prove this goal (variable unconstrained by the conclusion)", .{site.text(fb)});
    }

    // resolve each antecedent (at the witnesses) to a matching cited ref.
    const ant_labels = try site.ctx.arena.alloc(StrId, antecedents.items.len);
    for (antecedents.items, ant_labels) |ant_raw, *out_label| {
        var ant = ant_raw;
        for (pattern.items, witnesses) |pv, wit| ant = try site.pool.substFvar(ant, pv.name, wit);
        var matched: ?StrId = null;
        for (prems) |p| {
            if (site.pool.alphaEq(p.formula, ant)) {
                matched = if (p.local) p.hyp else try cert.citeGlobalPremise(&block, p);
                break;
            }
        }
        out_label.* = matched orelse
            return site.fail(fb.start, "fallback theorem '{s}' needs a hypothesis '{s}' — supply it as a ref to the arithmetic step", .{ site.text(fb), try site.renderTerm(ant) });
    }

    // emit: cite fb, apply_at at each witness, modus_ponens each antecedent.
    const cite_label = try site.freshNamed("arith-fallback");
    try block.append(site.ctx.arena, try b.citeStep(cite_label, try b.termExpr(formula), fb));
    const elim = try cert.elimChain(&block, cite_label, formula, witnesses);
    var cur_label = elim.label;
    var cur_formula = elim.formula;
    for (ant_labels) |al| {
        const imp = site.pool.get(cur_formula).bin;
        cur_label = try cert.claim(&block, imp.rhs, "modus_ponens", &.{}, &.{ cur_label, al });
        cur_formula = imp.rhs;
    }
    return try packageArith(site, w, b, "arithmetic", goal_p, prems, abs, block.items, c);
}

/// First-order match: bind each `pattern` fvar (by name) so substituting yields `target`. Iterative
/// parallel two-tree walk (was native recursion) over a work-stack of `(pat, target)` pairs that
/// must ALL match (a conjunction — stack order irrelevant; the `binds` re-encounter check is
/// order-independent). Scratch on ctx.gpa; OOM → no match.
fn arithMatchPattern(site: *Site, pattern: []const term.Node.Fvar, pat: TermId, target: TermId, binds: *std.AutoHashMapUnmanaged(StrId, TermId)) Error!bool {
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    var stack: std.ArrayList([2]TermId) = .empty;
    try stack.append(wa, .{ pat, target });
    while (stack.pop()) |pair| {
        const p = pair[0];
        const t = pair[1];
        const pn = site.pool.get(p);
        if (pn == .fvar) {
            const bound = for (pattern) |pv| {
                if (pv.name == pn.fvar.name) break true;
            } else false;
            if (bound) {
                if (binds.get(pn.fvar.name)) |prev| {
                    if (!site.pool.alphaEq(prev, t)) return false;
                } else binds.put(site.ctx.arena, pn.fvar.name, t) catch return error.OutOfMemory;
                continue;
            }
            const tn = site.pool.get(t);
            if (!(tn == .fvar and tn.fvar.name == pn.fvar.name and tn.fvar.sort == pn.fvar.sort)) return false;
            continue;
        }
        const tn = site.pool.get(t);
        if (std.meta.activeTag(pn) != std.meta.activeTag(tn)) return false;
        switch (pn) {
            .bvar => if (pn.bvar != tn.bvar) return false,
            .fvar => unreachable,
            .app => |a| {
                if (a.sym != tn.app.sym or a.args.len != tn.app.args.len) return false;
                for (site.pool.args(a), site.pool.args(tn.app)) |x, y| try stack.append(wa, .{ x, y });
            },
            .pred => |a| {
                if (a.sym != tn.pred.sym or a.args.len != tn.pred.args.len) return false;
                for (site.pool.args(a), site.pool.args(tn.pred)) |x, y| try stack.append(wa, .{ x, y });
            },
            .eq => |pp| {
                try stack.append(wa, .{ pp.lhs, tn.eq.lhs });
                try stack.append(wa, .{ pp.rhs, tn.eq.rhs });
            },
            .not => |tt| try stack.append(wa, .{ tt, tn.not }),
            .bin => |bb| {
                if (bb.op != tn.bin.op) return false;
                try stack.append(wa, .{ bb.lhs, tn.bin.lhs });
                try stack.append(wa, .{ bb.rhs, tn.bin.rhs });
            },
            .quant => |q| {
                if (!(q.q == tn.quant.q and q.sort == tn.quant.sort)) return false;
                try stack.append(wa, .{ q.body, tn.quant.body });
            },
        }
    }
    return true;
}

/// The Farkas certifier — order-composition / infeasibility over the difference-logic edges.
/// (Not exercised by the target fixtures; declines for now — a follow-up port.)
/// A proved strict-order hypothesis `less_than(lo, hi)`: its endpoints (as terms) and the label
/// of the step proving it (a restated `->` antecedent, or a derived scaled/summed edge).
const OrderHyp = struct { lo: TermId, hi: TermId, ref: StrId };

/// The Farkas certifier over the difference-logic fragment. A goal
/// `forall v..; H1 -> … -> Hn -> C` whose Hi are strict-order atoms `less_than(s, t)` is
/// certified by composing them with `lessThanTransitive`. Three conclusion shapes:
///   (a) order composition `less_than(s, t)` (s != t): fold a path s < … < t;
///   (b) prove-loop `less_than(x, x)`: fold a cycle;
///   (c) INFEASIBILITY of an arbitrary conclusion: fold a cycle to `less_than(x, x)`, contradict
///       with `lessThanIrreflexive`, then `ex_falso`.
/// Stage 1 (scaling) lifts a hypothesis by a literal coefficient via
/// `multiplicationPreservesOrder`; stage 2 (sum) combines two edges over distinct variables via
/// `additionPreservesOrder`. Declines (false) on any out-of-fragment shape.
fn arithFarkasCert(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), goal_p: TermId, proved_prop: *TermId, prems: []const ArithPremise, symbols_in: Symbols) Error!bool {
    var symbols = symbols_in;
    const less_than = symbols.less_than orelse return false;

    // 1. peel the ∀ prefix into eigenvariables; the body is `H1 -> … -> Hn -> C`.
    const peel = try arithPeel(site, goal_p);

    // A pure-order fixture (only `less_than` + a bare sort in scope, no arithmetic op) leaves
    // `symbols.nat` unanchored; recover it from the quantified eigenvariables' sort so the order
    // lemmas (`lessThanTransitive`/`lessThanIrreflexive`) can be built.
    if (symbols.nat == null and peel.eigen.len != 0) symbols.nat = peel.eigen[0].sort;
    if (symbols.nat == null) return false;
    if ((try arithLemmaFormula(site, "lessThanTransitive", symbols)) == null) return false;

    // 2. peel the `->` antecedent chain — each must be a strict-order atom — recording each as a
    //    difference-logic edge (nodes = distinct endpoint terms) with the label that will restate
    //    it by hypothesis inside its assume block. `residual[k]` = the formula proved inside
    //    assume[k] (the conclusion of the remaining chain).
    var edges: std.ArrayList(farkas.Edge) = .empty;
    var hyps: std.ArrayList(OrderHyp) = .empty;
    var node_ids: std.ArrayList(TermId) = .empty;
    var blk_labels: std.ArrayList(StrId) = .empty; // the assume-block label per antecedent
    var ante_formulae: std.ArrayList(TermId) = .empty;
    var body = peel.body;
    while (true) {
        const node = site.pool.get(body);
        if (node != .bin or node.bin.op != .implies) break;
        const ante = node.bin.lhs;
        const an = site.pool.get(ante);
        if (an != .pred or !ac.symIs(an.pred.sym, less_than) or an.pred.args.len != 2) return false;
        const args = site.pool.args(an.pred);
        const blk_label = try site.freshNamed("given-order");
        const restate_label = try site.freshNamed("order-hyp"); // the OrderHyp ref (the fold cites this)
        try edges.append(site.ctx.arena, .{
            .lo = try farkasNodeId(site, &node_ids, args[0]),
            .hi = try farkasNodeId(site, &node_ids, args[1]),
        });
        try hyps.append(site.ctx.arena, .{ .lo = args[0], .hi = args[1], .ref = restate_label });
        try blk_labels.append(site.ctx.arena, blk_label);
        try ante_formulae.append(site.ctx.arena, ante);
        body = node.bin.rhs;
    }
    const ante_count = edges.items.len;
    // a CITED local order premise is a base edge too: its restated hypothesis (`p.hyp`) is in
    // scope around the whole certificate, so the fold cites it as it cites an antecedent.
    for (prems) |p| if (p.local) {
        const pn = site.pool.get(p.formula);
        if (pn != .pred or !ac.symIs(pn.pred.sym, less_than) or pn.pred.args.len != 2) continue;
        const args = site.pool.args(pn.pred);
        try edges.append(site.ctx.arena, .{
            .lo = try farkasNodeId(site, &node_ids, args[0]),
            .hi = try farkasNodeId(site, &node_ids, args[1]),
        });
        try hyps.append(site.ctx.arena, .{ .lo = args[0], .hi = args[1], .ref = p.hyp });
    };

    // the fold + derived-edge steps live in an INNER block that runs inside the innermost assume
    // (where every antecedent hypothesis is in scope).
    var inner: std.ArrayList(ast.Step) = .empty;

    // a cited GLOBAL order premise is a base edge too, cited inside the certificate
    for (prems) |p| if (!p.local and !p.clause) {
        const pn = site.pool.get(p.formula);
        if (pn != .pred or !ac.symIs(pn.pred.sym, less_than) or pn.pred.args.len != 2) continue;
        const args = site.pool.args(pn.pred);
        const label = try cert.citeGlobalPremise(&inner, p);
        try edges.append(site.ctx.arena, .{
            .lo = try farkasNodeId(site, &node_ids, args[0]),
            .hi = try farkasNodeId(site, &node_ids, args[1]),
        });
        try hyps.append(site.ctx.arena, .{ .lo = args[0], .hi = args[1], .ref = label });
    };

    // A NEGATED conclusion `not P`, with P an order atom or an equation, is proved by refuting P:
    // the steps run inside `assume P`, which a `contradiction` step closes. An order atom is one
    // more edge; an equation `a = b` rewrites each edge across it, in both directions, so that
    // `lessThan(ZERO, M)` under `M = ZERO` becomes the self-loop `lessThan(ZERO, ZERO)`.
    const negated: ?TermId = blk: {
        const cn = site.pool.get(body);
        if (cn != .not) break :blk null;
        const pn = site.pool.get(cn.not);
        if (pn == .eq) break :blk cn.not;
        if (pn == .pred and ac.symIs(pn.pred.sym, less_than) and pn.pred.args.len == 2) break :blk cn.not;
        break :blk null;
    };
    const negation_label: StrId = if (negated != null) try site.freshNamed("given-negation") else undefined;
    if (negated) |p| {
        const restate = try site.freshNamed("negation-hyp");
        try inner.append(site.ctx.arena, try cert.b.claimStep(restate, try cert.b.termExpr(p), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, negation_label)));
        const pn = site.pool.get(p);
        if (pn == .pred) {
            const args = site.pool.args(pn.pred);
            try edges.append(site.ctx.arena, .{
                .lo = try farkasNodeId(site, &node_ids, args[0]),
                .hi = try farkasNodeId(site, &node_ids, args[1]),
            });
            try hyps.append(site.ctx.arena, .{ .lo = args[0], .hi = args[1], .ref = restate });
        } else {
            const sides = [2][2]TermId{ .{ pn.eq.lhs, pn.eq.rhs }, .{ pn.eq.rhs, pn.eq.lhs } };
            // the equation's own sides may differ by a constant (`succ(succ(k)) = k`): that gap
            // is an edge, and rewriting it across the equation closes it into a self-loop
            _ = try farkasNodeId(site, &node_ids, pn.eq.lhs);
            _ = try farkasNodeId(site, &node_ids, pn.eq.rhs);
            _ = try addConstantGapEdges(site, cert, &inner, symbols, less_than, &edges, &hyps, &node_ids);
            const before = hyps.items.len;
            for (0..before) |i| {
                const h = hyps.items[i];
                for (sides) |side| {
                    const lo = try site.pool.rewriteAll(h.lo, side[0], side[1]);
                    const hi = try site.pool.rewriteAll(h.hi, side[0], side[1]);
                    if (site.pool.alphaEq(lo, h.lo) and site.pool.alphaEq(hi, h.hi)) continue;
                    const rewritten = try site.pool.addApp(.pred, less_than, &.{ lo, hi });
                    const label = try cert.claim(&inner, rewritten, "rewrite", &.{}, &.{ restate, h.ref });
                    try edges.append(site.ctx.arena, .{
                        .lo = try farkasNodeId(site, &node_ids, lo),
                        .hi = try farkasNodeId(site, &node_ids, hi),
                    });
                    try hyps.append(site.ctx.arena, .{ .lo = lo, .hi = hi, .ref = label });
                }
            }
        }
    }
    if (edges.items.len == 0) return false; // nothing to combine: not Farkas
    const base_count = edges.items.len;

    // 2b. COEFFICIENT SCALING: derive `less_than(mul(k,lo), mul(k,hi))` edges for each literal k
    //     the conclusion / hypotheses mention.
    var literals: std.ArrayList(usize) = .empty;
    try collectFarkasScaleLiterals(site, symbols, body, &literals);
    for (hyps.items[0..base_count]) |h| {
        try collectFarkasScaleLiterals(site, symbols, h.lo, &literals);
        try collectFarkasScaleLiterals(site, symbols, h.hi, &literals);
    }
    if (literals.items.len != 0) {
        if (!try emitFarkasScaledEdges(site, cert, &inner, symbols, literals.items, base_count, &edges, &hyps, &node_ids)) return false;
    }

    // 2c. SUM PATH: if the conclusion is `less_than(add(_,_), add(_,_))` no single edge proves,
    //     derive a summed edge from a pair of base hypotheses.
    if (symbols.add != null) {
        const cn0 = site.pool.get(body);
        const wants_sum = cn0 == .pred and ac.symIs(cn0.pred.sym, less_than) and cn0.pred.args.len == 2 and
            isFarkasAddSum(site, symbols, site.pool.args(cn0.pred)[0]);
        // a common addend on both sides: one hypothesis, translated by it.
        const translated = wants_sum and
            try emitFarkasTranslatedEdge(site, cert, &inner, symbols, body, base_count, &edges, &hyps, &node_ids);
        if (wants_sum and !translated) {
            if (!try emitFarkasSumEdge(site, cert, &inner, symbols, body, base_count, &edges, &hyps, &node_ids)) return false;
        }
    }

    // 3. prove the conclusion `body` from the order edges, dispatching on its shape.
    if (negated) |p| {
        // refute P: fold a cycle to `lessThan(x, x)` against `lessThanIrreflexive` at x
        const irr_stmt = (try arithLemmaFormula(site, "lessThanIrreflexive", symbols)) orelse return false;
        const refutation = (try farkas.refute(site.ctx.arena, edges.items, null)) orelse blk: {
            if (!try addConstantGapEdges(site, cert, &inner, symbols, less_than, &edges, &hyps, &node_ids)) return false;
            break :blk (try farkas.refute(site.ctx.arena, edges.items, null)) orelse return false;
        };
        const cycle_label = try emitFarkasFold(site, cert, &inner, symbols, refutation.chain, hyps.items);
        const irr_label = try cert.citeLemma(&inner, "lessThanIrreflexive", irr_stmt);
        const not_lt = try cert.elimChain(&inner, irr_label, irr_stmt, &.{node_ids.items[refutation.node]});
        var refuted: std.ArrayList(ast.Step) = .empty;
        try refuted.append(site.ctx.arena, try cert.b.assumeTerm(negation_label, p, inner.items));
        _ = try cert.claim(&refuted, body, "contradiction", &.{}, &.{ negation_label, cycle_label, not_lt.label });
        inner = refuted;
    } else {
        if ((try emitFarkasConclusion(site, cert, &inner, symbols, less_than, body, edges.items, hyps.items, &node_ids)) == null) {
            if (!try addConstantGapEdges(site, cert, &inner, symbols, less_than, &edges, &hyps, &node_ids)) return false;
            _ = (try emitFarkasConclusion(site, cert, &inner, symbols, less_than, body, edges.items, hyps.items, &node_ids)) orelse return false;
        }
    }

    // 4. wrap `inner` in nested assume blocks (innermost antecedent first): each block restates
    //    its hypothesis, runs the (progressively) exported proof, and `discharge` exports
    //    `H_k -> … -> C`. Mirrors `wrapSimplifyPremises`.
    var carry_steps = inner.items;
    var carry_formula = body; // the conclusion proved inside the current level
    var k = ante_count;
    while (k > 0) {
        k -= 1;
        const blk_label = blk_labels.items[k];
        const restate_label = hyps.items[k].ref;
        var blk_body = try std.ArrayList(ast.Step).initCapacity(site.ctx.arena, carry_steps.len + 1);
        // restate the assumption (label = the OrderHyp `ref` the fold cites) via `hypothesis`
        // citing the enclosing assume block.
        blk_body.appendAssumeCapacity(try cert.b.claimStep(restate_label, try cert.b.termExpr(ante_formulae.items[k]), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, blk_label)));
        blk_body.appendSliceAssumeCapacity(carry_steps);

        var lvl: std.ArrayList(ast.Step) = .empty;
        try lvl.append(site.ctx.arena, try cert.b.assumeTerm(blk_label, ante_formulae.items[k], blk_body.items));
        const exported = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = ante_formulae.items[k], .rhs = carry_formula } });
        _ = try cert.claim(&lvl, exported, "discharge", &.{}, &.{blk_label});
        carry_formula = exported;
        carry_steps = try lvl.toOwnedSlice(site.ctx.arena);
    }

    // 5. wrap in the ∀ fix/generalize shell.
    const wrapped = try wrapArithForall(site, cert, peel.eigen, peel.body, carry_steps);
    try out.appendSlice(site.ctx.arena, wrapped.steps);
    proved_prop.* = wrapped.prop;
    return true;
}

/// A GROUND strict order between numerals over an ordered field: `lessThan(s, t)` where both
/// sides are built from `ZERO`, `ONE`, `add`, `succ` and defined constants (read through their
/// clause premises), and `t` exceeds `s` by a whole number `k >= 1`. The discrete route
/// (`aGapShowsLessThan`) needs a successor gap that a dense order does not have, so this proves
/// it from the field's own laws:
///
///   - `ZERO < D` for `D = ONE + … + ONE` (k ones): `zeroLessThanOne`, then each further `ONE` by
///     `X < X + ONE` (`additionPreservesOrder` at `ZERO < ONE`, then `addZeroRight`) and
///     `lessThanTransitive`;
///   - `s + ZERO < s + D` by `additionPreservesOrder`, then `addZeroRight` on the left and the
///     equation `add(s, D) = t` (the equation certifier, given the clause premises) on the right.
fn arithFieldNumeralCert(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), goal_p: TermId, proved_prop: *TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const less_than = symbols.less_than orelse return false;
    const add = symbols.add orelse return false;
    const zero_sym = symbols.zero orelse return false;
    const one_sym = symbols.one orelse return false;
    const gn = site.pool.get(goal_p);
    if (gn != .pred or !ac.symIs(gn.pred.sym, less_than) or gn.pred.args.len != 2) return false;
    const args = site.pool.args(gn.pred);
    const s = args[0];
    const t = args[1];
    const sv = numeralValue(site, symbols, prems, s, 0) orelse return false;
    const tv = numeralValue(site, symbols, prems, t, 0) orelse return false;
    if (tv <= sv) return false;
    const k = tv - sv;
    if (k > 64) return false;

    const apo_stmt = (try arithLemmaFormula(site, "additionPreservesOrder", symbols)) orelse return false;
    const azr_stmt = (try arithLemmaFormula(site, "addZeroRight", symbols)) orelse return false;
    const zlo_stmt = (try arithLemmaFormula(site, "zeroLessThanOne", symbols)) orelse return false;
    const tr_stmt = (try arithLemmaFormula(site, "lessThanTransitive", symbols)) orelse return false;

    var block: std.ArrayList(ast.Step) = .empty;
    const zero = try site.pool.addApp(.app, zero_sym, &.{});
    const one = try site.pool.addApp(.app, one_sym, &.{});

    // ZERO < ONE, the base
    var d = one;
    var zero_below_d = try cert.citeLemma(&block, "zeroLessThanOne", zlo_stmt);
    var i: i128 = 1;
    while (i < k) : (i += 1) {
        // d < d + ONE: additionPreservesOrder(ZERO, ONE, d) gives add(d, ZERO) < add(d, ONE)
        const next = try site.pool.addApp(.app, add, &.{ d, one });
        const apo_label = try cert.citeLemma(&block, "additionPreservesOrder", apo_stmt);
        const apo = try cert.elimChain(&block, apo_label, apo_stmt, &.{ zero, one, d });
        const zero_below_one = try cert.citeLemma(&block, "zeroLessThanOne", zlo_stmt);
        const shifted = try cert.claim(&block, site.pool.get(apo.formula).bin.rhs, "modus_ponens", &.{}, &.{ apo.label, zero_below_one });
        const azr_label = try cert.citeLemma(&block, "addZeroRight", azr_stmt);
        const azr = try cert.elimChain(&block, azr_label, azr_stmt, &.{d});
        const d_below_next = try cert.claim(&block, try site.pool.addApp(.pred, less_than, &.{ d, next }), "rewrite", &.{}, &.{ azr.label, shifted });
        // ZERO < d < d + ONE
        const tr_label = try cert.citeLemma(&block, "lessThanTransitive", tr_stmt);
        const tr = try cert.elimChain(&block, tr_label, tr_stmt, &.{ zero, d, next });
        const half = try cert.claim(&block, site.pool.get(tr.formula).bin.rhs, "modus_ponens", &.{}, &.{ tr.label, zero_below_d });
        zero_below_d = try cert.claim(&block, try site.pool.addApp(.pred, less_than, &.{ zero, next }), "modus_ponens", &.{}, &.{ half, d_below_next });
        d = next;
    }

    // add(s, ZERO) < add(s, D), then the two sides rewritten to s and t
    const apo_label = try cert.citeLemma(&block, "additionPreservesOrder", apo_stmt);
    const apo = try cert.elimChain(&block, apo_label, apo_stmt, &.{ zero, d, s });
    const shifted = try cert.claim(&block, site.pool.get(apo.formula).bin.rhs, "modus_ponens", &.{}, &.{ apo.label, zero_below_d });
    const azr_label = try cert.citeLemma(&block, "addZeroRight", azr_stmt);
    const azr = try cert.elimChain(&block, azr_label, azr_stmt, &.{s});
    const s_plus_d = try site.pool.addApp(.app, add, &.{ s, d });
    const s_below = try cert.claim(&block, try site.pool.addApp(.pred, less_than, &.{ s, s_plus_d }), "rewrite", &.{}, &.{ azr.label, shifted });
    if (site.pool.alphaEq(s_plus_d, t)) {
        try out.appendSlice(site.ctx.arena, block.items);
    } else {
        // a sum of ONEs needs only `add`'s laws; a `succ` the carrier declares would pull in
        // successor laws an ordered field need not state
        var sum_symbols = symbols;
        sum_symbols.succ = null;
        sum_symbols.prev = null;
        if (!try arithEmitEquation(site, cert, &block, s_plus_d, t, prems, sum_symbols)) return false;
        const eq_label = try arithLastLabel(site, block.items);
        _ = try cert.claim(&block, goal_p, "rewrite", &.{}, &.{ eq_label, s_below });
        try out.appendSlice(site.ctx.arena, block.items);
    }
    proved_prop.* = goal_p;
    return true;
}

/// The whole-number value of a ground numeral term, or null when it is not one: `ZERO`, `ONE`,
/// `add`, `succ`, and a defined constant through its clause premise.
fn numeralValue(site: *Site, symbols: Symbols, prems: []const ArithPremise, t: TermId, depth: usize) ?i128 {
    if (depth > 32) return null;
    const node = site.pool.get(t);
    if (node != .app) return null;
    const sym = node.app.sym;
    const args = site.pool.args(node.app);
    if (args.len == 0) {
        if (ac.symIs(sym, symbols.zero)) return 0;
        if (ac.symIs(sym, symbols.one)) return 1;
        for (prems) |p| if (p.clause) {
            const pn = site.pool.get(p.formula);
            if (pn == .eq and site.pool.alphaEq(pn.eq.lhs, t)) return numeralValue(site, symbols, prems, pn.eq.rhs, depth + 1);
        };
        return null;
    }
    if (args.len == 1 and ac.symIs(sym, symbols.succ)) {
        const v = numeralValue(site, symbols, prems, args[0], depth + 1) orelse return null;
        return v + 1;
    }
    if (args.len == 2 and ac.symIs(sym, symbols.add)) {
        const a = numeralValue(site, symbols, prems, args[0], depth + 1) orelse return null;
        const b = numeralValue(site, symbols, prems, args[1], depth + 1) orelse return null;
        return a + b;
    }
    return null;
}

/// The edges no hypothesis states but the terms themselves do: for each ordered pair of nodes
/// whose tower difference is a positive constant (`neg(ONE)` below `ZERO`, `n` below `succ(n)`),
/// prove `lessThan(x, y)` through the gap lemma and add it. Returns whether any edge was added.
/// Bounded to a small node set, since every pair is tried.
fn addConstantGapEdges(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, less_than: term.SymId, edges: *std.ArrayList(farkas.Edge), hyps: *std.ArrayList(OrderHyp), node_ids: *std.ArrayList(TermId)) Error!bool {
    const nodes = try site.ctx.arena.dupe(TermId, node_ids.items);
    if (nodes.len > 12) return false;
    var added = false;
    for (nodes) |x| for (nodes) |y| {
        if (site.pool.alphaEq(x, y)) continue;
        if ((try arithOrderDiff(site, x, y, symbols, 1, certQualifier(cert))) == null) continue;
        const goal = try site.pool.addApp(.pred, less_than, &.{ x, y });
        var probe: std.ArrayList(ast.Step) = .empty;
        if (!try arithEmitOrder(site, cert, &probe, goal, &.{}, symbols)) continue;
        try block.appendSlice(site.ctx.arena, probe.items);
        try edges.append(site.ctx.arena, .{
            .lo = try farkasNodeId(site, node_ids, x),
            .hi = try farkasNodeId(site, node_ids, y),
        });
        try hyps.append(site.ctx.arena, .{ .lo = x, .hi = y, .ref = try arithLastLabel(site, probe.items) });
        added = true;
    };
    return added;
}

/// Intern a term as an abstract Farkas node identity (by structural order).
fn farkasNodeId(site: *Site, list: *std.ArrayList(TermId), t: TermId) Error!usize {
    for (list.items, 0..) |x, i| {
        if (site.pool.alphaEq(x, t)) return i;
    }
    try list.append(site.ctx.arena, t);
    return list.items.len - 1;
}

/// Prove the Farkas conclusion `body`, returning the label of a step proving it (or null to
/// decline). (a)/(b): if `body` is an order atom `less_than(s, t)`, compose a chain s < … < t
/// (a cycle when s == t). (c): otherwise fold ANY cycle to `less_than(x, x)`, contradict with
/// `lessThanIrreflexive`, and `ex_falso` proves the (arbitrary) conclusion.
fn emitFarkasConclusion(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, less_than: term.SymId, body: TermId, edges: []const farkas.Edge, hyps: []const OrderHyp, node_ids: *std.ArrayList(TermId)) Error!?StrId {
    const cn = site.pool.get(body);
    const is_order = cn == .pred and ac.symIs(cn.pred.sym, less_than) and cn.pred.args.len == 2;

    if (is_order) {
        const cargs = site.pool.args(cn.pred);
        const from = try farkasNodeId(site, node_ids, cargs[0]);
        const to = try farkasNodeId(site, node_ids, cargs[1]);
        if (try farkas.compose(site.ctx.arena, edges, from, to)) |path| {
            return try emitFarkasFold(site, cert, block, symbols, path.chain, hyps);
        }
        // no direct chain: fall through to the infeasibility cap.
    }

    // (c) INFEASIBILITY CAP.
    if ((try arithLemmaFormula(site, "lessThanIrreflexive", symbols)) == null) return null;
    const refutation = (try farkas.refute(site.ctx.arena, edges, null)) orelse return null;
    const cycle_label = try emitFarkasFold(site, cert, block, symbols, refutation.chain, hyps);
    const cnode = node_ids.items[refutation.node];

    // cite lessThanIrreflexive, apply_at at cnode → `not less_than(cnode, cnode)`; ex_falso
    // against the folded `less_than(cnode, cnode)` proves the (arbitrary) `body`.
    const irr_stmt = (try arithLemmaFormula(site, "lessThanIrreflexive", symbols)).?;
    const irr_label = try cert.citeLemma(block, "lessThanIrreflexive", irr_stmt);
    const not_lt = try cert.elimChain(block, irr_label, irr_stmt, &.{cnode});
    return try cert.claim(block, body, "ex_falso", &.{}, &.{ cycle_label, not_lt.label });
}

/// Fold an order chain (edge indices, each hi linking to the next lo) into a single proof
/// `less_than(chain-first-lo, chain-last-hi)` by composing consecutive hypotheses with
/// `lessThanTransitive`. Returns the label of that proof (the sole hypothesis for a one-edge
/// chain).
fn emitFarkasFold(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, chain: []const usize, hyps: []const OrderHyp) Error!StrId {
    var acc_label = hyps[chain[0]].ref;
    const acc_lo = hyps[chain[0]].lo;
    var acc_hi = hyps[chain[0]].hi;

    const tr_stmt = (try arithLemmaFormula(site, "lessThanTransitive", symbols)).?;
    for (chain[1..]) |idx| {
        const next = hyps[idx];
        // lessThanTransitive(acc_lo, acc_hi, next.hi):
        //   less_than(acc_lo,acc_hi) -> less_than(acc_hi,next.hi) -> less_than(acc_lo,next.hi)
        const tr_label = try cert.citeLemma(block, "lessThanTransitive", tr_stmt);
        const elim = try cert.elimChain(block, tr_label, tr_stmt, &.{ acc_lo, acc_hi, next.hi });
        const inner = site.pool.get(elim.formula).bin.rhs; // less_than(acc_hi,next.hi) -> less_than(acc_lo,next.hi)
        const mp1 = try cert.claim(block, inner, "modus_ponens", &.{}, &.{ elim.label, acc_label });
        const concl = site.pool.get(inner).bin.rhs; // less_than(acc_lo, next.hi)
        acc_label = try cert.claim(block, concl, "modus_ponens", &.{}, &.{ mp1, next.ref });
        acc_hi = next.hi;
    }
    return acc_label;
}

/// If `t` is a ground successor tower `succ^k(ZERO)`, return k, else 0.
fn farkasLiteral(site: *Site, symbols: Symbols, t: TermId) usize {
    var k: usize = 0;
    var cur = t;
    while (true) {
        const node = site.pool.get(cur);
        if (node == .app and ac.symIs(node.app.sym, symbols.succ) and node.app.args.len == 1) {
            k += 1;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        if (node == .app and ac.symIs(node.app.sym, symbols.zero) and node.app.args.len == 0) return k;
        return 0;
    }
}

/// Scan `t` for `mul(<literal>, x)` subterms, collecting distinct literal coefficients k >= 2.
fn collectFarkasScaleLiterals(site: *Site, symbols: Symbols, t: TermId, out: *std.ArrayList(usize)) Error!void {
    // collect the distinct scale literals k>=2 from `mul(k, _)` subterms. Iterative work-stack; the
    // `out` dedup makes order-independent.
    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const wa = scratch.allocator();
    var stack: std.ArrayList(TermId) = .empty;
    try stack.append(wa, t);
    while (stack.pop()) |cur| {
        const node = site.pool.get(cur);
        switch (node) {
            .app, .pred => |a| {
                if (ac.symIs(a.sym, symbols.mul) and a.args.len == 2) {
                    const args = site.pool.args(a);
                    const k = farkasLiteral(site, symbols, args[0]);
                    if (k >= 2) {
                        for (out.items) |x| {
                            if (x == k) break;
                        } else try out.append(site.ctx.arena, k);
                    }
                }
                try site.pool.pushChildren(&stack, wa, node);
            },
            .eq, .not, .bin, .quant => try site.pool.pushChildren(&stack, wa, node),
            else => {},
        }
    }
}

/// Is `t` an `add(_, _)` application?
fn isFarkasAddSum(site: *Site, symbols: Symbols, t: TermId) bool {
    const node = site.pool.get(t);
    return node == .app and ac.symIs(node.app.sym, symbols.add) and node.app.args.len == 2;
}

/// For each base hypothesis and literal k, emit a SCALED edge `less_than(mul(k,lo), mul(k,hi))`
/// via `multiplicationPreservesOrder` (k = succ(c), so apply_at at c = succ^{k-1}(ZERO)),
/// appending it to `edges`/`hyps`/`node_ids`. Returns false (declines) if the lemma or the
/// mul/succ/zero symbols are absent.
fn emitFarkasScaledEdges(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, literals: []const usize, base_count: usize, edges: *std.ArrayList(farkas.Edge), hyps: *std.ArrayList(OrderHyp), node_ids: *std.ArrayList(TermId)) Error!bool {
    const succ = symbols.succ orelse return false;
    const zero_sym = symbols.zero orelse return false;
    const mpo_stmt = (try arithLemmaFormula(site, "multiplicationPreservesOrder", symbols)) orelse return false;
    const zero = try site.pool.addApp(.app, zero_sym, &.{});

    for (literals) |k| {
        // c = succ^{k-1}(ZERO), so succ(c) = k.
        var c = zero;
        for (0..k - 1) |_| c = try site.pool.addApp(.app, succ, &.{c});
        for (0..base_count) |bi| {
            const h = hyps.items[bi];
            // multiplicationPreservesOrder(h.lo, h.hi, c):
            //   less_than(h.lo,h.hi) -> less_than(mul(succ(c),h.lo), mul(succ(c),h.hi))
            const mpo_label = try cert.citeLemma(block, "multiplicationPreservesOrder", mpo_stmt);
            const elim = try cert.elimChain(block, mpo_label, mpo_stmt, &.{ h.lo, h.hi, c });
            const concl = site.pool.get(elim.formula).bin.rhs; // the scaled order atom
            const scaled_label = try cert.claim(block, concl, "modus_ponens", &.{}, &.{ elim.label, h.ref });
            const scaled = site.pool.get(concl).pred;
            const sargs = site.pool.args(scaled);
            try edges.append(site.ctx.arena, .{
                .lo = try farkasNodeId(site, node_ids, sargs[0]),
                .hi = try farkasNodeId(site, node_ids, sargs[1]),
            });
            try hyps.append(site.ctx.arena, .{ .lo = sargs[0], .hi = sargs[1], .ref = scaled_label });
        }
    }
    return true;
}

/// The conclusion is `less_than(add(A,B), add(C,D))`. Find base hypotheses proving A<C and B<D,
/// derive the summed edge `less_than(add(A,B), add(C,D))`, and append it. Returns false
/// (declines) when the matching hypotheses or the needed lemmas are absent.
fn emitFarkasSumEdge(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, body: TermId, base_count: usize, edges: *std.ArrayList(farkas.Edge), hyps: *std.ArrayList(OrderHyp), node_ids: *std.ArrayList(TermId)) Error!bool {
    const add = symbols.add orelse return false;
    const less_than = symbols.less_than orelse return false;
    const cargs = site.pool.args(site.pool.get(body).pred);
    const lhs_args = site.pool.args(site.pool.get(cargs[0]).app); // [A, B]
    const rhs_args = site.pool.args(site.pool.get(cargs[1]).app); // [C, D]
    const a = lhs_args[0];
    const bb = lhs_args[1];
    const cc = rhs_args[0];
    const dd = rhs_args[1];
    // find base hyps A<C and B<D.
    var ha: ?OrderHyp = null;
    var hb: ?OrderHyp = null;
    for (hyps.items[0..base_count]) |h| {
        if (site.pool.alphaEq(h.lo, a) and site.pool.alphaEq(h.hi, cc)) ha = h;
        if (site.pool.alphaEq(h.lo, bb) and site.pool.alphaEq(h.hi, dd)) hb = h;
    }
    const first = ha orelse return false;
    const second = hb orelse return false;

    const apo_stmt = (try arithLemmaFormula(site, "additionPreservesOrder", symbols)) orelse return false;
    const comm_stmt = (try arithLemmaFormula(site, "addIsCommutative", symbols)) orelse return false;
    const tr_stmt = (try arithLemmaFormula(site, "lessThanTransitive", symbols)) orelse return false;

    const p = first.lo;
    const q = first.hi;
    const r = second.lo;
    const s = second.hi;

    // lift p<q by c:=r via additionPreservesOrder → add(r,p) < add(r,q).
    const apo1_label = try cert.citeLemma(block, "additionPreservesOrder", apo_stmt);
    const apo1 = try cert.elimChain(block, apo1_label, apo_stmt, &.{ p, q, r });
    const lifted1 = site.pool.get(apo1.formula).bin.rhs; // less_than(add(r,p), add(r,q))
    const rp_lt_rq = try cert.claim(block, lifted1, "modus_ponens", &.{}, &.{ apo1.label, first.ref });

    // commute add(r,p)=add(p,r), add(r,q)=add(q,r); rewrite both.
    const pr = try site.pool.addApp(.app, add, &.{ p, r });
    const rq = try site.pool.addApp(.app, add, &.{ r, q });
    const qr = try site.pool.addApp(.app, add, &.{ q, r });
    const eq_rp = try emitFarkasCommEq(cert, block, comm_stmt, r, p); // add(r,p)=add(p,r)
    const eq_rq = try emitFarkasCommEq(cert, block, comm_stmt, r, q); // add(r,q)=add(q,r)
    const pr_lt_rq_f = try site.pool.addApp(.pred, less_than, &.{ pr, rq });
    const pr_lt_rq = try cert.claim(block, pr_lt_rq_f, "rewrite", &.{}, &.{ eq_rp, rp_lt_rq });
    const pr_lt_qr_f = try site.pool.addApp(.pred, less_than, &.{ pr, qr });
    const pr_lt_qr = try cert.claim(block, pr_lt_qr_f, "rewrite", &.{}, &.{ eq_rq, pr_lt_rq });

    // lift r<s by c:=q via additionPreservesOrder → add(q,r) < add(q,s).
    const apo2_label = try cert.citeLemma(block, "additionPreservesOrder", apo_stmt);
    const apo2 = try cert.elimChain(block, apo2_label, apo_stmt, &.{ r, s, q });
    const lifted2 = site.pool.get(apo2.formula).bin.rhs; // less_than(add(q,r), add(q,s))
    const qr_lt_qs = try cert.claim(block, lifted2, "modus_ponens", &.{}, &.{ apo2.label, second.ref });

    // chain add(p,r) < add(q,r) < add(q,s) via lessThanTransitive.
    const qs = try site.pool.addApp(.app, add, &.{ q, s });
    const tr_label = try cert.citeLemma(block, "lessThanTransitive", tr_stmt);
    const chain = try cert.elimChain(block, tr_label, tr_stmt, &.{ pr, qr, qs });
    const chain_inner = site.pool.get(chain.formula).bin.rhs;
    const chain2 = try cert.claim(block, chain_inner, "modus_ponens", &.{}, &.{ chain.label, pr_lt_qr });
    const summed_f = site.pool.get(chain_inner).bin.rhs; // less_than(add(p,r), add(q,s))
    const summed_label = try cert.claim(block, summed_f, "modus_ponens", &.{}, &.{ chain2, qr_lt_qs });

    try edges.append(site.ctx.arena, .{
        .lo = try farkasNodeId(site, node_ids, pr),
        .hi = try farkasNodeId(site, node_ids, qs),
    });
    try hyps.append(site.ctx.arena, .{ .lo = pr, .hi = qs, .ref = summed_label });
    return true;
}

/// The conclusion is `less_than(add(A,B), add(C,D))` with ONE side's addend common to both: a
/// base hypothesis proving the other pair ordered is TRANSLATED by the common term. A common left
/// addend (`A = C`, hypothesis `B < D`) is `additionPreservesOrder` as stated; a common right one
/// (`B = D`, hypothesis `A < C`) is that, then `addIsCommutative` on each side. The pair may be
/// ordered by one hypothesis or by a chain of them, composed first. Appends the edge;
/// returns false (declines) when no hypothesis or lemma fits.
fn emitFarkasTranslatedEdge(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), symbols: Symbols, body: TermId, base_count: usize, edges: *std.ArrayList(farkas.Edge), hyps: *std.ArrayList(OrderHyp), node_ids: *std.ArrayList(TermId)) Error!bool {
    const add = symbols.add orelse return false;
    const less_than = symbols.less_than orelse return false;
    const cargs = site.pool.args(site.pool.get(body).pred);
    if (!isFarkasAddSum(site, symbols, cargs[1])) return false;
    const lhs_args = site.pool.args(site.pool.get(cargs[0]).app); // [A, B]
    const rhs_args = site.pool.args(site.pool.get(cargs[1]).app); // [C, D]
    const common_left = site.pool.alphaEq(lhs_args[0], rhs_args[0]);
    const common_right = site.pool.alphaEq(lhs_args[1], rhs_args[1]);
    if (!common_left and !common_right) return false;
    // the pair the hypothesis must order, and the shared addend it is translated by
    const lo = if (common_left) lhs_args[1] else lhs_args[0];
    const hi = if (common_left) rhs_args[1] else rhs_args[0];
    const shared = if (common_left) lhs_args[0] else lhs_args[1];
    // the pair ordered: by one hypothesis, or by a chain of them composed
    const ordered: StrId = for (hyps.items[0..base_count]) |h| {
        if (site.pool.alphaEq(h.lo, lo) and site.pool.alphaEq(h.hi, hi)) break h.ref;
    } else ordered: {
        const from = try farkasNodeId(site, node_ids, lo);
        const to = try farkasNodeId(site, node_ids, hi);
        const path = (try farkas.compose(site.ctx.arena, edges.items, from, to)) orelse return false;
        break :ordered try emitFarkasFold(site, cert, block, symbols, path.chain, hyps.items);
    };

    const apo_stmt = (try arithLemmaFormula(site, "additionPreservesOrder", symbols)) orelse return false;
    // add(shared, lo) < add(shared, hi)
    const apo_label = try cert.citeLemma(block, "additionPreservesOrder", apo_stmt);
    const apo = try cert.elimChain(block, apo_label, apo_stmt, &.{ lo, hi, shared });
    const lifted = site.pool.get(apo.formula).bin.rhs;
    var translated = try cert.claim(block, lifted, "modus_ponens", &.{}, &.{ apo.label, ordered });
    if (!common_left) {
        // add(shared, lo) < add(shared, hi)  →  add(lo, shared) < add(hi, shared)
        const comm_stmt = (try arithLemmaFormula(site, "addIsCommutative", symbols)) orelse return false;
        const lo_shared = try site.pool.addApp(.app, add, &.{ lo, shared });
        const shared_hi = try site.pool.addApp(.app, add, &.{ shared, hi });
        const hi_shared = try site.pool.addApp(.app, add, &.{ hi, shared });
        const eq_lo = try emitFarkasCommEq(cert, block, comm_stmt, shared, lo);
        const eq_hi = try emitFarkasCommEq(cert, block, comm_stmt, shared, hi);
        const half = try cert.claim(block, try site.pool.addApp(.pred, less_than, &.{ lo_shared, shared_hi }), "rewrite", &.{}, &.{ eq_lo, translated });
        translated = try cert.claim(block, try site.pool.addApp(.pred, less_than, &.{ lo_shared, hi_shared }), "rewrite", &.{}, &.{ eq_hi, half });
    }
    try edges.append(site.ctx.arena, .{
        .lo = try farkasNodeId(site, node_ids, cargs[0]),
        .hi = try farkasNodeId(site, node_ids, cargs[1]),
    });
    try hyps.append(site.ctx.arena, .{ .lo = cargs[0], .hi = cargs[1], .ref = translated });
    return true;
}

/// Emit `add(x,y) = add(y,x)` via addIsCommutative(x, y). Returns the equation step's label.
fn emitFarkasCommEq(cert: *ArithCert, block: *std.ArrayList(ast.Step), comm_stmt: TermId, x: TermId, y: TermId) Error!StrId {
    const comm_label = try cert.citeLemma(block, "addIsCommutative", comm_stmt);
    const elim = try cert.elimChain(block, comm_label, comm_stmt, &.{ x, y });
    return elim.label;
}

/// The MIXED-D2 certifier: a goal whose boolean structure mixes propositional atoms with
/// linear/order (theory) atoms. Peel the ∀ prefix + strip the leading `->` premises (surfaced
/// as local hypotheses), then prove the residual body by a propositional-skeleton proof
/// (excluded-middle split + `common_conclusion` per atom, like the tautology cert) whose leaves are
/// discharged EITHER propositionally (an assumed literal) OR by the arithmetic equation/order
/// certs (a theory atom, closed from the branch's assumed theory literals). Every step is
/// kernel-checked. Declines (false) when `smt.decideMixed` doesn't confirm validity, when the
/// atom count exceeds the limit, or when a theory leaf can't be discharged.
/// Is `body` a skeleton the mixed certifier can decompose into atoms — i.e. quantifier-free?
/// A bare atom counts (see `arithMixedCert`); a quantifier does not, its binders having been
/// peeled into eigenvariables before the body is examined.
fn mixedCertShape(site: *const Site, body: TermId) bool {
    return site.pool.get(body) != .quant;
}

fn arithMixedCert(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), goal_p: TermId, proved_prop: *TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const peel = try arithPeel(site, goal_p);
    // strip the body's leading `->` antecedents into local hypotheses (assume blocks); each
    // becomes a theory/prop premise available to the skeleton + theory leaves.
    var body = peel.body;
    var strip_assumes: std.ArrayList(TermId) = .empty; // the stripped antecedents, in order
    while (true) {
        const node = site.pool.get(body);
        if (node != .bin or node.bin.op != .implies) break;
        try strip_assumes.append(site.ctx.arena, node.bin.lhs);
        body = node.bin.rhs;
    }
    // the body must be a SKELETON the atom decomposition can handle: any quantifier-free
    // proposition. A boolean combination is the motivating case, but a BARE atom belongs here
    // too — the equation certifier proves an equation by REWRITING, which cannot always
    // connect goal to premise (`sub(y,x) = succ(d)` from `add(x, succ(d)) = y`: the premise
    // rule fires on a term the goal does not contain), while the skeleton decides it
    // semantically. Gating on `bin`/`not` refused exactly that and declined the whole chain —
    // the pre-refactor engine's mixed certifier had no such gate (std/integer/divides.b4m:1153).
    if (!mixedCertShape(site, body)) return false;

    // collect the atoms (premises + stripped antecedents + body); decide validity.
    var decide_prems: std.ArrayList(TermId) = .empty;
    for (prems) |p| try decide_prems.append(site.ctx.arena, p.formula);
    try decide_prems.appendSlice(site.ctx.arena, strip_assumes.items);
    if (symbols.nonneg) |nn| if (symbols.nat) |nat| {
        var seen: std.AutoHashMapUnmanaged(StrId, void) = .empty;
        try collectArithNonneg(site, body, &symbols, nat, nn, &seen, &decide_prems);
        for (decide_prems.items[0 .. prems.len + strip_assumes.items.len]) |pf| try collectArithNonneg(site, pf, &symbols, nat, nn, &seen, &decide_prems);
    };
    const verdict = decideArith(site, symbols, decide_prems.items, body) catch return error.OutOfMemory;
    // over a field an abstention (a countermodel resting on an opaque monomial) still reaches the
    // skeleton: its branches are refuted with product facts the decision does not know
    if (verdict != .valid and !(symbols.dense and verdict == .countermodel)) return false;

    // the skeleton's atoms (premises + stripped + body); over-cap declines.
    var atoms: std.ArrayList(TermId) = .empty;
    for (prems) |p| try smt.collectAtoms(site.ctx.arena, site.pool, &atoms, p.formula);
    for (strip_assumes.items) |a| try smt.collectAtoms(site.ctx.arena, site.pool, &atoms, a);
    try smt.collectAtoms(site.ctx.arena, site.pool, &atoms, body);
    if (atoms.items.len > smt.atom_limit) return false;

    const assignment = try site.ctx.arena.alloc(?bool, atoms.items.len);
    @memset(assignment, null);
    const lit_blocks = try site.ctx.arena.alloc(?StrId, atoms.items.len);
    @memset(lit_blocks, null);

    // the stripped antecedents each get an assume-block (restated hypothesis); the cited
    // premises (LOCAL restated / GLOBAL cited) provide their labels directly.
    var mixed: MixedAst = .{
        .p = site,
        .cert = cert,
        .body = body,
        .atoms = atoms.items,
        .assignment = assignment,
        .lit_blocks = lit_blocks,
        .symbols = symbols,
    };

    // emit the cited-premise + stripped-antecedent hypotheses so their theory atoms are
    // available to the leaves, then the skeleton proof. We build inside the ∀-`fix` shell
    // (via wrapArithForall) after assembling the body proof.
    var body_steps: std.ArrayList(ast.Step) = .empty;
    // GLOBAL cited premises: cite them; LOCAL cited premises: restated hyp label lives in the
    // schema-antecedent wrapper (packageArith). Register both as leaf-usable premises.
    for (prems) |p| {
        const label = if (p.local) p.hyp else try cert.citeGlobalPremise(&body_steps, p);
        try mixed.premise_labels.append(site.ctx.arena, .{ .formula = p.formula, .label = label });
    }
    // stripped antecedents become assume blocks wrapping the rest; emit the skeleton inside the
    // innermost. Build the skeleton first, then nest the assume blocks outward.
    var inner: std.ArrayList(ast.Step) = .empty;
    // restate each stripped antecedent's hypothesis inside its block (labels created here).
    const strip_labels = try site.ctx.arena.alloc(StrId, strip_assumes.items.len);
    const strip_blocks = try site.ctx.arena.alloc(StrId, strip_assumes.items.len);
    for (strip_assumes.items, strip_labels, strip_blocks) |a, *lbl, *blk| {
        lbl.* = try site.freshNamed("mixed-hyp");
        blk.* = try site.freshNamed("mixed-assume");
        try mixed.premise_labels.append(site.ctx.arena, .{ .formula = a, .label = lbl.* });
    }
    if (!try mixed.deriveGoal(&inner)) return false;

    // nest the stripped antecedents' assume blocks (innermost = last antecedent), exporting
    // `a_i -> …` out through each with discharge.
    var wrapped_body = inner.items;
    var residual = body;
    var i = strip_assumes.items.len;
    while (i > 0) {
        i -= 1;
        var blk_body: std.ArrayList(ast.Step) = .empty;
        try blk_body.append(site.ctx.arena, try cert.b.claimStep(strip_labels[i], try cert.b.termExpr(strip_assumes.items[i]), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, strip_blocks[i])));
        try blk_body.appendSlice(site.ctx.arena, wrapped_body);
        var lvl: std.ArrayList(ast.Step) = .empty;
        try lvl.append(site.ctx.arena, try cert.b.assumeTerm(strip_blocks[i], strip_assumes.items[i], blk_body.items));
        residual = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = strip_assumes.items[i], .rhs = residual } });
        _ = try cert.claim(&lvl, residual, "discharge", &.{}, &.{strip_blocks[i]});
        wrapped_body = lvl.items;
    }
    try body_steps.appendSlice(site.ctx.arena, wrapped_body);

    // re-generalize under the ∀ eigenvariables.
    const wrapped = try wrapArithForall(site, cert, peel.eigen, peel.body, body_steps.items);
    try out.appendSlice(site.ctx.arena, wrapped.steps);
    proved_prop.* = wrapped.prop;
    return true;
}

/// The mixed-skeleton certificate emitter (D2): a propositional excluded-middle/common_conclusion
/// skeleton over the goal's atoms whose leaves are discharged EITHER by an assumed literal
/// (propositional) OR by the arithmetic equation/order certs (a theory atom, closed from the
/// branch's assumed theory literals). Mirrors `common.TautAst` but adds theory-leaf discharge.
const MixedAst = struct {
    p: *Site,
    cert: *ArithCert,
    body: TermId,
    atoms: []const TermId,
    assignment: []?bool,
    /// per atom: the assume-block LABEL whose hypothesis is the (positive/negative) literal
    lit_blocks: []?StrId,
    symbols: Symbols,
    /// premises (cited + stripped antecedents) usable as theory-leaf rewrite rules: formula +
    /// the label of a step/hypothesis proving it.
    premise_labels: std.ArrayList(struct { formula: TermId, label: StrId }) = .empty,

    pub fn pool(self: *const MixedAst) *term.Pool {
        return self.p.pool;
    }

    pub fn eval(self: *const MixedAst, f: TermId) ?bool {
        return smt.eval(self.pool(), self.atoms, self.assignment, f);
    }

    /// Is `atom` a theory (linear/order) atom the arithmetic certs can discharge?
    pub fn isTheory(self: *const MixedAst, atom: TermId) bool {
        return switch (self.pool().get(atom)) {
            .eq => |p| !self.symbols.foreignTerm(self.pool(), p.lhs),
            .pred => |pr| ac.symIs(pr.sym, self.symbols.less_than),
            else => false,
        };
    }

    /// Is `f` an atom this branch assumed true?
    pub fn assumedTrue(self: *const MixedAst, f: TermId) bool {
        for (self.atoms, self.assignment, self.lit_blocks) |a, v, blk| {
            if (v == true and blk != null and self.pool().alphaEq(a, f)) return true;
        }
        return false;
    }

    /// The assume-block label whose hypothesis is the literal for a propositional atom `f`.
    pub fn litBlock(self: *const MixedAst, f: TermId) StrId {
        for (self.atoms, self.lit_blocks) |a, blk| {
            if (self.pool().alphaEq(a, f)) return blk.?;
        }
        unreachable;
    }

    /// The theory literals assumed TRUE on the current branch (assigned atoms + always-true
    /// premises), as `ArithPremise`s the equation/order certs use as rewrite rules. Each needs
    /// a citable step label: an assigned atom cites its split assume-block hypothesis (restated
    /// into `block`); a premise cites its own label.
    pub fn theoryPremises(self: *MixedAst, block: *std.ArrayList(ast.Step)) Error![]const ArithPremise {
        var out: std.ArrayList(ArithPremise) = .empty;
        // premises whose formula is a theory atom (or a conjunction of them — restate atoms).
        for (self.premise_labels.items) |pl| {
            if (self.isTheory(pl.formula)) {
                try out.append(self.p.ctx.arena, .{ .formula = pl.formula, .local = true, .hyp = pl.label, .head = undefined });
            }
        }
        // atoms assigned TRUE that are theory atoms: restate their literal hypothesis.
        for (self.atoms, self.assignment) |a, v| {
            if (v != true) continue;
            if (!self.isTheory(a)) continue;
            const restated = try self.p.freshNamed("mixed-theory");
            try block.append(self.p.ctx.arena, try self.cert.b.claimStep(restated, try self.cert.b.termExpr(a), .by, try self.p.internStr("hypothesis"), &.{}, try common.oneRef(self.p, self.cert.b, self.litBlock(a))));
            try out.append(self.p.ctx.arena, .{ .formula = a, .local = true, .hyp = restated, .head = undefined });
        }
        return out.items;
    }

    /// Prove `self.body` in `block`. A refuted premise closes by `ex_falso`; a true goal derives
    /// structurally (theory leaves via the arith certs); a fully-decided branch that is
    /// theory-UNSAT derives a theory contradiction; otherwise split on the first unassigned
    /// atom via excluded-middle + `common_conclusion`.
    pub fn deriveGoal(self: *MixedAst, block: *std.ArrayList(ast.Step)) Error!bool {
        var scratch = scratch_arenas.borrow();
        defer scratch.release();
        const sa = scratch.allocator();

        const Frame = union(enum) {
            expand: *std.ArrayList(ast.Step),
            arm_right: struct { idx: usize, right: *OpenBlock },
            finish: struct { block: *std.ArrayList(ast.Step), idx: usize, atom: TermId, not_atom: TermId, lem: StrId, left: *OpenBlock, right: *OpenBlock },
        };
        var work: std.ArrayList(Frame) = .empty;
        var failed = false;
        try work.append(sa, .{ .expand = block });

        while (work.pop()) |frame| {
            if (failed) continue; // a leaf/theory discharge failed; drain, then return false.
            switch (frame) {
                .expand => |blk| {
                    // a premise assumed false on this branch → ex_falso (rare; premises are true).
                    const refuted_idx: ?usize = for (self.premise_labels.items, 0..) |pl, i| {
                        if (self.eval(pl.formula) == false) break i;
                    } else null;
                    if (refuted_idx) |ri| {
                        const pl = self.premise_labels.items[ri];
                        if (try self.deriveFalse(blk, pl.formula)) |refuted| {
                            _ = try self.cert.claim(blk, self.body, "ex_falso", &.{}, &.{ pl.label, refuted });
                        } else failed = true;
                        continue;
                    }
                    if (self.eval(self.body) == true) {
                        if ((try self.deriveTrue(blk, self.body)) == null) failed = true;
                        continue;
                    }
                    // find the first unassigned atom.
                    const unassigned = for (self.assignment, 0..) |v, i| {
                        if (v == null) break i;
                    } else null;
                    if (unassigned == null) {
                        // fully decided, body false, no premise refuted: theory-UNSAT branch.
                        if (!try self.deriveTheoryContradiction(blk)) failed = true;
                        continue;
                    }
                    const idx = unassigned.?;
                    const atom = self.atoms[idx];
                    const not_atom = try self.pool().add(.{ .not = atom });
                    const disj = try self.pool().add(.{ .bin = .{ .op = .or_op, .lhs = atom, .rhs = not_atom } });
                    const lem = try self.emitLem(blk, atom, not_atom, disj);

                    const left = try sa.create(OpenBlock);
                    left.* = try self.openBlock();
                    const right = try sa.create(OpenBlock);
                    right.* = try self.openBlock();

                    try work.append(sa, .{ .finish = .{ .block = blk, .idx = idx, .atom = atom, .not_atom = not_atom, .lem = lem, .left = left, .right = right } });
                    try work.append(sa, .{ .arm_right = .{ .idx = idx, .right = right } });
                    self.assignment[idx] = true;
                    self.lit_blocks[idx] = left.label;
                    try work.append(sa, .{ .expand = &left.body });
                },
                .arm_right => |a| {
                    self.assignment[a.idx] = false;
                    self.lit_blocks[a.idx] = a.right.label;
                    try work.append(sa, .{ .expand = &a.right.body });
                },
                .finish => |c| {
                    try self.finishBlock(c.block, c.left, c.atom);
                    try self.finishBlock(c.block, c.right, c.not_atom);
                    self.assignment[c.idx] = null;
                    self.lit_blocks[c.idx] = null;
                    _ = try self.cert.claim(c.block, self.body, "common_conclusion", &.{}, &.{ c.lem, c.left.label, c.right.label });
                },
            }
        }
        return !failed;
    }

    /// A fully-decided theory-UNSAT branch: for each theory atom assigned FALSE, try to PROVE
    /// it (positively) from the true theory literals via the equation/order cert; on success,
    /// `ex_falso` the proof against the atom's assumed-false hypothesis, closing the branch to any
    /// goal. Returns false if no such contradiction can be built.
    pub fn deriveTheoryContradiction(self: *MixedAst, block: *std.ArrayList(ast.Step)) Error!bool {
        // over a dense order, refute the branch's literals as a whole (a Farkas certificate)
        if (DenseRefuter.init(self.p, self.cert, self.symbols, self.body)) |dense_init| {
            var dense = dense_init;
            const arena = self.p.ctx.arena;
            var probe: std.ArrayList(ast.Step) = .empty;
            const tp = try self.theoryPremises(&probe);
            var strict: std.ArrayList(DenseRefuter.Strict) = .empty;
            var eqs: std.ArrayList(DenseRefuter.Equation) = .empty;
            var negs: std.ArrayList(DenseRefuter.Negated) = .empty;
            var unequal: std.ArrayList(DenseRefuter.Negated) = .empty;
            for (tp) |lit| switch (self.pool().get(lit.formula)) {
                .eq => |e| try eqs.append(arena, .{ .lhs = e.lhs, .rhs = e.rhs, .label = lit.hyp }),
                .pred => |pr| {
                    const args = self.pool().args(pr);
                    try strict.append(arena, .{ .lo = args[0], .hi = args[1], .label = lit.hyp });
                },
                else => {},
            };
            for (self.atoms, self.assignment) |a, v| {
                if (v != false) continue;
                switch (self.pool().get(a)) {
                    .pred => |pr| {
                        if (!ac.symIs(pr.sym, self.symbols.less_than)) continue;
                        const args = self.pool().args(pr);
                        try negs.append(arena, .{ .lo = args[0], .hi = args[1], .block = self.litBlock(a) });
                    },
                    .eq => |e| if (self.isTheory(a)) try unequal.append(arena, .{ .lo = e.lhs, .hi = e.rhs, .block = self.litBlock(a) }),
                    else => {},
                }
            }
            if (unequal.items.len <= DenseRefuter.max_unequal and try dense.splitUnequal(&probe, strict.items, eqs.items, negs.items, unequal.items)) {
                try block.appendSlice(arena, probe.items);
                return true;
            }
        }
        for (self.atoms, self.assignment) |a, v| {
            if (v != false) continue;
            if (!self.isTheory(a)) continue;
            var probe: std.ArrayList(ast.Step) = .empty;
            const tp = try self.theoryPremises(&probe);
            if (!try arithBodyEqCert(self.p, self.cert, &probe, a, tp, self.symbols)) continue;
            const proof = try arithLastLabel(self.p, probe.items);
            try block.appendSlice(self.p.ctx.arena, probe.items);
            // restate the assumed-false literal `not a` as a step (the assume-block hypothesis),
            // then `ex_falso` the positive proof against it (ex_falso wants s1 = P, s2 = not P).
            const not_a = try self.pool().add(.{ .not = a });
            const neg_ref = try self.emit(block, not_a, "hypothesis", &.{self.litBlock(a)});
            _ = try self.cert.claim(block, self.body, "ex_falso", &.{}, &.{ proof, neg_ref });
            return true;
        }
        return false;
    }

    const OpenBlock = struct { label: StrId, body: std.ArrayList(ast.Step) = .empty };

    pub fn openBlock(self: *MixedAst) Error!OpenBlock {
        return .{ .label = try self.p.freshNamed("mixed") };
    }

    pub fn finishBlock(self: *MixedAst, parent: *std.ArrayList(ast.Step), blk: *OpenBlock, formula: TermId) Error!void {
        try parent.append(self.p.ctx.arena, try self.cert.b.assumeTerm(blk.label, formula, blk.body.items));
    }

    pub fn hyp(self: *MixedAst, blk: *OpenBlock, formula: TermId) Error!StrId {
        const label = try self.p.freshNamed("mixed");
        try blk.body.append(self.p.ctx.arena, try self.cert.b.claimStep(label, try self.cert.b.termExpr(formula), .by, try self.p.internStr("hypothesis"), &.{}, try common.oneRef(self.p, self.cert.b, blk.label)));
        return label;
    }

    pub fn emit(self: *MixedAst, block: *std.ArrayList(ast.Step), formula: TermId, rule: []const u8, refs: []const StrId) Error!StrId {
        const toks = try self.p.ctx.arena.alloc(lexer.Token, refs.len);
        for (refs, toks) |r, *o| o.* = self.cert.b.tok(r);
        const label = try self.p.freshNamed("mixed");
        try block.append(self.p.ctx.arena, try self.cert.b.claimStep(label, try self.cert.b.termExpr(formula), .by, try common.internStrRt(self.p, rule), &.{}, toks));
        return label;
    }

    /// `atom or not atom` classically: contradiction on the negated disjunction, double_negation.
    pub fn emitLem(self: *MixedAst, block: *std.ArrayList(ast.Step), atom: TermId, not_atom: TermId, disj: TermId) Error!StrId {
        const not_disj = try self.pool().add(.{ .not = disj });
        const not_not = try self.pool().add(.{ .not = not_disj });
        var outer = try self.openBlock();
        const hyp_outer = try self.hyp(&outer, not_disj);
        var innerb = try self.openBlock();
        const hyp_inner = try self.hyp(&innerb, atom);
        const or_left = try self.emit(&innerb.body, disj, "either_lhs", &.{hyp_inner});
        try self.finishBlock(&outer.body, &innerb, atom);
        const derived_not = try self.emit(&outer.body, not_atom, "contradiction", &.{ innerb.label, or_left, hyp_outer });
        const or_right = try self.emit(&outer.body, disj, "either_rhs", &.{derived_not});
        try self.finishBlock(block, &outer, not_disj);
        const nn = try self.emit(block, not_not, "contradiction", &.{ outer.label, or_right, hyp_outer });
        return self.emit(block, disj, "double_negation", &.{nn});
    }

    /// Prove `f` (evaluates true) in `block`; return its label, or null on a theory-leaf
    /// discharge failure.
    pub fn deriveTrue(self: *MixedAst, block: *std.ArrayList(ast.Step), f: TermId) Error!?StrId {
        return self.deriveStructural(.true, block, f);
    }

    /// Prove `not f` (f evaluates false) in `block`; return its label, or null on failure.
    pub fn deriveFalse(self: *MixedAst, block: *std.ArrayList(ast.Step), f: TermId) Error!?StrId {
        return self.deriveStructural(.false, block, f);
    }

    const Mode = enum { true, false };

    /// The shared iterative engine behind `deriveTrue`/`deriveFalse` (was mutual native recursion
    /// over formula structure). Same post-order worklist as `common.TautAst.deriveStructural`, but a
    /// theory-leaf discharge can FAIL: on failure a leaf sets `failed`, the loop drains without
    /// emitting, and the entry returns null. Otherwise byte-identical step vocabulary + order.
    pub fn deriveStructural(self: *MixedAst, root_mode: Mode, root_block: *std.ArrayList(ast.Step), root_f: TermId) Error!?StrId {
        var scratch = scratch_arenas.borrow();
        defer scratch.release();
        const sa = scratch.allocator();

        const Frame = union(enum) {
            expand: struct { mode: Mode, block: *std.ArrayList(ast.Step), f: TermId },
            combine_and: struct { block: *std.ArrayList(ast.Step), f: TermId },
            combine_or_left: struct { block: *std.ArrayList(ast.Step), f: TermId },
            combine_or_right: struct { block: *std.ArrayList(ast.Step), f: TermId },
            combine_true_implies: struct { block: *std.ArrayList(ast.Step), f: TermId, blk: *OpenBlock, ante: TermId },
            combine_true_implies_absurd: struct { block: *std.ArrayList(ast.Step), f: TermId, blk: *OpenBlock, ante: TermId, conseq: TermId, hyp: StrId },
            combine_false_and: struct { block: *std.ArrayList(ast.Step), f: TermId, nf: TermId, side: TermId, left_false: bool },
            combine_false_or: struct { block: *std.ArrayList(ast.Step), f: TermId, nf: TermId, lhs: TermId, rhs: TermId },
            combine_false_implies: struct { block: *std.ArrayList(ast.Step), f: TermId, nf: TermId, rhs: TermId },
            combine_false_not: struct { block: *std.ArrayList(ast.Step), f: TermId, nf: TermId },
        };
        var work: std.ArrayList(Frame) = .empty;
        var results: std.ArrayList(StrId) = .empty;
        var failed = false;
        try work.append(sa, .{ .expand = .{ .mode = root_mode, .block = root_block, .f = root_f } });

        while (work.pop()) |frame| {
            if (failed) continue; // a theory leaf failed; drain without emitting.
            switch (frame) {
                .expand => |e| switch (e.mode) {
                    .true => switch (self.pool().get(e.f)) {
                        .bin => |bin| switch (bin.op) {
                            .and_op => {
                                try work.append(sa, .{ .combine_and = .{ .block = e.block, .f = e.f } });
                                try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = bin.rhs } });
                                try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = bin.lhs } });
                            },
                            .or_op => {
                                if (self.eval(bin.lhs) == true) {
                                    try work.append(sa, .{ .combine_or_left = .{ .block = e.block, .f = e.f } });
                                    try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = bin.lhs } });
                                } else {
                                    try work.append(sa, .{ .combine_or_right = .{ .block = e.block, .f = e.f } });
                                    try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = bin.rhs } });
                                }
                            },
                            .implies => {
                                const blk = try sa.create(OpenBlock);
                                blk.* = try self.openBlock();
                                if (self.eval(bin.rhs) == true) {
                                    try work.append(sa, .{ .combine_true_implies = .{ .block = e.block, .f = e.f, .blk = blk, .ante = bin.lhs } });
                                    try work.append(sa, .{ .expand = .{ .mode = .true, .block = &blk.body, .f = bin.rhs } });
                                } else {
                                    const h = try self.hyp(blk, bin.lhs);
                                    try work.append(sa, .{ .combine_true_implies_absurd = .{ .block = e.block, .f = e.f, .blk = blk, .ante = bin.lhs, .conseq = bin.rhs, .hyp = h } });
                                    try work.append(sa, .{ .expand = .{ .mode = .false, .block = &blk.body, .f = bin.lhs } });
                                }
                            },
                        },
                        .not => |inner| try work.append(sa, .{ .expand = .{ .mode = .false, .block = e.block, .f = inner } }),
                        else => {
                            // an atom assigned true. THEORY atom: discharge via arith cert; a
                            // failure bails the whole cert. Propositional: restate its assumption.
                            if (self.assumedTrue(e.f)) {
                                // the branch assumed this very literal
                                try results.append(sa, try self.emit(e.block, e.f, "hypothesis", &.{self.litBlock(e.f)}));
                            } else if (self.isTheory(e.f)) {
                                const tp = try self.theoryPremises(e.block);
                                if (!try arithBodyEqCert(self.p, self.cert, e.block, e.f, tp, self.symbols)) {
                                    failed = true;
                                } else {
                                    try results.append(sa, try arithLastLabel(self.p, e.block.items));
                                }
                            } else {
                                try results.append(sa, try self.emit(e.block, e.f, "hypothesis", &.{self.litBlock(e.f)}));
                            }
                        },
                    },
                    .false => switch (self.pool().get(e.f)) {
                        .bin => |bin| switch (bin.op) {
                            .and_op => {
                                const left_false = self.eval(bin.lhs) == false;
                                const side = if (left_false) bin.lhs else bin.rhs;
                                const nf = try self.pool().add(.{ .not = e.f });
                                try work.append(sa, .{ .combine_false_and = .{ .block = e.block, .f = e.f, .nf = nf, .side = side, .left_false = left_false } });
                                try work.append(sa, .{ .expand = .{ .mode = .false, .block = e.block, .f = side } });
                            },
                            .or_op => {
                                const nf = try self.pool().add(.{ .not = e.f });
                                try work.append(sa, .{ .combine_false_or = .{ .block = e.block, .f = e.f, .nf = nf, .lhs = bin.lhs, .rhs = bin.rhs } });
                                try work.append(sa, .{ .expand = .{ .mode = .false, .block = e.block, .f = bin.rhs } });
                                try work.append(sa, .{ .expand = .{ .mode = .false, .block = e.block, .f = bin.lhs } });
                            },
                            .implies => {
                                const nf = try self.pool().add(.{ .not = e.f });
                                try work.append(sa, .{ .combine_false_implies = .{ .block = e.block, .f = e.f, .nf = nf, .rhs = bin.rhs } });
                                try work.append(sa, .{ .expand = .{ .mode = .false, .block = e.block, .f = bin.rhs } });
                                try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = bin.lhs } });
                            },
                        },
                        .not => |inner| {
                            const nf = try self.pool().add(.{ .not = e.f });
                            try work.append(sa, .{ .combine_false_not = .{ .block = e.block, .f = e.f, .nf = nf } });
                            try work.append(sa, .{ .expand = .{ .mode = .true, .block = e.block, .f = inner } });
                        },
                        else => {
                            const nf = try self.pool().add(.{ .not = e.f });
                            try results.append(sa, try self.emit(e.block, nf, "hypothesis", &.{self.litBlock(e.f)}));
                        },
                    },
                },
                .combine_and => |c| {
                    const right = results.pop().?;
                    const left = results.pop().?;
                    const rule: []const u8 = if (self.p.isBiconditionalShape(c.f)) "make_equivalence" else "both";
                    try results.append(sa, try self.emit(c.block, c.f, rule, &.{ left, right }));
                },
                .combine_or_left => |c| {
                    const l = results.pop().?;
                    try results.append(sa, try self.emit(c.block, c.f, "either_lhs", &.{l}));
                },
                .combine_or_right => |c| {
                    const r = results.pop().?;
                    try results.append(sa, try self.emit(c.block, c.f, "either_rhs", &.{r}));
                },
                .combine_true_implies => |c| {
                    _ = results.pop().?;
                    try self.finishBlock(c.block, c.blk, c.ante);
                    try results.append(sa, try self.emit(c.block, c.f, "discharge", &.{c.blk.label}));
                },
                .combine_true_implies_absurd => |c| {
                    const refuted = results.pop().?;
                    _ = try self.emit(&c.blk.body, c.conseq, "ex_falso", &.{ c.hyp, refuted });
                    try self.finishBlock(c.block, c.blk, c.ante);
                    try results.append(sa, try self.emit(c.block, c.f, "discharge", &.{c.blk.label}));
                },
                .combine_false_and => |c| {
                    const refuted = results.pop().?;
                    var blk = try self.openBlock();
                    const h = try self.hyp(&blk, c.f);
                    const elim = try self.emit(&blk.body, c.side, if (c.left_false) "and_lhs" else "and_rhs", &.{h});
                    try self.finishBlock(c.block, &blk, c.f);
                    try results.append(sa, try self.emit(c.block, c.nf, "contradiction", &.{ blk.label, elim, refuted }));
                },
                .combine_false_or => |c| {
                    const not_right = results.pop().?;
                    const not_left = results.pop().?;
                    var blk = try self.openBlock();
                    const h = try self.hyp(&blk, c.f);
                    var left = try self.openBlock();
                    _ = try self.hyp(&left, c.lhs);
                    try self.finishBlock(&blk.body, &left, c.lhs);
                    var right = try self.openBlock();
                    const rh = try self.hyp(&right, c.rhs);
                    _ = try self.emit(&right.body, c.lhs, "ex_falso", &.{ rh, not_right });
                    try self.finishBlock(&blk.body, &right, c.rhs);
                    const conc = try self.emit(&blk.body, c.lhs, "common_conclusion", &.{ h, left.label, right.label });
                    try self.finishBlock(c.block, &blk, c.f);
                    try results.append(sa, try self.emit(c.block, c.nf, "contradiction", &.{ blk.label, conc, not_left }));
                },
                .combine_false_implies => |c| {
                    const not_conseq = results.pop().?;
                    const ante = results.pop().?;
                    var blk = try self.openBlock();
                    const h = try self.hyp(&blk, c.f);
                    const conseq = try self.emit(&blk.body, c.rhs, "modus_ponens", &.{ h, ante });
                    try self.finishBlock(c.block, &blk, c.f);
                    try results.append(sa, try self.emit(c.block, c.nf, "contradiction", &.{ blk.label, conseq, not_conseq }));
                },
                .combine_false_not => |c| {
                    const truth = results.pop().?;
                    var blk = try self.openBlock();
                    const h = try self.hyp(&blk, c.f);
                    try self.finishBlock(c.block, &blk, c.f);
                    try results.append(sa, try self.emit(c.block, c.nf, "contradiction", &.{ blk.label, truth, h }));
                },
            }
        }
        if (failed) return null;
        return results.items[0];
    }
};

/// The Cooper certifier (period-1 witness). Peel the goal's ∀ prefix into `fix` blocks; the
/// body must be `exists y; disj`. Trace the Cooper elimination, reconstruct each boundary
/// witness as a term, and prove the body at the first witness whose opened disjunction has a
/// provable arm (equation/order under the fix vars), lifting through the or-intro path with an
/// `witness`. Wraps in the `fix`/`generalize` shell. Declines on period>1 (induction —
/// not ported) or a nested/multi-var shape.
fn arithCooperCert(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), goal_p: TermId, proved_prop: *TermId, symbols: Symbols) Error!bool {
    if (symbols.nat == null) return false;
    const peel = try arithPeel(site, goal_p);
    const bn = site.pool.get(peel.body);
    if (bn != .quant or bn.quant.q != .exists) return false;

    const traced = presburger.trace(site.ctx.arena, site.pool, symbols, &.{}, peel.body) catch return error.OutOfMemory;
    if (traced != .replay) return false;
    const replay = traced.replay;
    if (replay.period != 1) return arithCooperInduction(site, cert, out, peel, goal_p, proved_prop, symbols);

    // reconstruct candidate boundary witnesses as terms.
    var candidates: std.ArrayList(TermId) = .empty;
    for (replay.disjuncts) |d| {
        const bw = switch (d) {
            .minus_inf => continue,
            .boundary => |x| x,
        };
        if (try arithBuildWitness(site, replay, replay.boundaries[bw.b_index], bw.j, peel.eigen, symbols)) |wtn| {
            try candidates.append(site.ctx.arena, wtn);
        }
    }

    // prove `exists y; disj` at the first candidate that closes an arm.
    var body_steps: std.ArrayList(ast.Step) = .empty;
    const ok = try arithEmitExistsWitness(site, cert, &body_steps, peel.body, candidates.items, &.{}, symbols);
    if (!ok) return false;
    const wrapped = try wrapArithForall(site, cert, peel.eigen, peel.body, body_steps.items);
    try out.appendSlice(site.ctx.arena, wrapped.steps);
    proved_prop.* = wrapped.prop;
    return true;
}

/// Cooper layer 3 (period > 1): synthesize an induction on the single fixed variable to
/// certify a period-D `forall x; exists y; body`. Predicate P(k) = body[x:=k]; base P(ZERO)
/// and step `forall k; P(k) -> P(succ(k))` are proved by the witness search (the step unpacks
/// the IH witness and case-splits its disjunction, shifting the witness per residue arm using
/// the arm equation as a rewrite premise), then the `induction` schema is instantiated at P.
/// Declines (returns false) on a multi-fixed-variable goal or a missing symbol/lemma; every
/// emitted step is kernel-checked (an `instantiation induction(…)` step the generated
/// ProveTask re-demands + the kernel re-checks). The instance concludes `forall n; P(n)` =
/// the goal, so no ∀-re-generalization shell is needed.
fn arithCooperInduction(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), peel: ArithPeel, goal_p: TermId, proved_prop: *TermId, symbols: Symbols) Error!bool {
    if (peel.eigen.len != 1) return false; // layer 3 = single induction variable
    const nat = symbols.nat orelse return false;
    const zero = symbols.zero orelse return false;
    const succ = symbols.succ orelse return false;
    // the `induction` schema must be declared in this proof's namespace (a parameterized
    // axiom) for the instantiation step to resolve.
    const induction_id = try common.internStrRt(site, "induction");
    if (resolveArithSchema(site, induction_id) == null) return false;

    // P as a body closed over the induction variable: P(t) = open(p_closed, t).
    const x = peel.eigen[0];
    const p_closed = try site.pool.close(peel.body, x.name);
    const zero_t = try site.pool.addApp(.app, zero, &.{});

    // --- base case: P(ZERO) --------------------------------------------------------------
    const p_zero = try site.pool.open(p_closed, zero_t);
    const base_candidates = try arithWitnessCandidates(site, symbols, null);
    var base_steps: std.ArrayList(ast.Step) = .empty;
    if (!try arithEmitExistsWitness(site, cert, &base_steps, p_zero, base_candidates, &.{}, symbols)) return false;
    // the base's exists proof ends in a claim step proving `p_zero`; its label is citable.
    const base_cite = try arithLastLabel(site, base_steps.items);

    // --- step: forall k; P(k) -> P(succ(k)) ----------------------------------------------
    const k: term.Node.Fvar = .{ .name = try site.freshNamed("k"), .sort = nat };
    const k_id = try site.pool.add(.{ .fvar = .{ .name = k.name, .sort = nat } });
    const p_k = try site.pool.open(p_closed, k_id);
    const succ_k = try site.pool.addApp(.app, succ, &.{k_id});
    const p_succ_k = try site.pool.open(p_closed, succ_k);
    const step_impl = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = p_k, .rhs = p_succ_k } });

    // the IH existential var y0; the IH body (disjunction) opened at y0.
    const ihn = site.pool.get(p_k);
    if (ihn != .quant or ihn.quant.q != .exists) return false;
    const y0: term.Node.Fvar = .{ .name = try site.freshNamed("y"), .sort = ihn.quant.sort };
    const y0_id = try site.pool.add(.{ .fvar = .{ .name = y0.name, .sort = y0.sort } });
    const ih_body = try site.pool.open(ihn.quant.body, y0_id);

    // labels for the step's block structure (all `#`-mangled, collision-free).
    const ih_label = try site.freshNamed("inductive-hypothesis");
    const step_candidates = try arithWitnessCandidates(site, symbols, y0_id);

    // inside the unpack: restate the IH body (disjunction) by hypothesis, then case-split it,
    // each arm proving P(succ(k)) via the witness search using the arm equation as a premise.
    var unpack_body: std.ArrayList(ast.Step) = .empty;
    const ih_body_label = try site.freshNamed("ih-disjunct");
    const unpack_block_label = try site.freshNamed("with-witness");
    try unpack_body.append(site.ctx.arena, try cert.b.claimStep(ih_body_label, try cert.b.termExpr(ih_body), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, unpack_block_label)));
    if ((try arithEmitInductionCases(site, cert, &unpack_body, ih_body, ih_body_label, p_succ_k, step_candidates, symbols)) == null) return false;

    // the unpack block: `unpack y from <ih>` — draws the existential witness y0 out of the IH.
    const unpack_step: ast.Step = .{ .label = cert.b.tok(unpack_block_label), .body = .{ .unpack = .{
        .name = cert.b.tok(try common.displayName(site, y0.name)),
        .sort = cert.b.sortTok(y0.sort),
        .from = cert.b.tok(ih_label),
        .steps = unpack_body.items,
    } } };

    // the assume P(k) block: restate the IH, then unpack + case-split, exporting P(succ(k)).
    var assume_body: std.ArrayList(ast.Step) = .empty;
    const assume_block_label = try site.freshNamed("given-ih");
    try assume_body.append(site.ctx.arena, try cert.b.claimStep(ih_label, try cert.b.termExpr(p_k), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, assume_block_label)));
    try assume_body.append(site.ctx.arena, unpack_step);
    // export P(succ(k)) out of the unpack (unpacked).
    _ = try cert.claim(&assume_body, p_succ_k, "unpacked", &.{}, &.{unpack_block_label});
    const assume_step = try cert.b.assumeTerm(assume_block_label, p_k, assume_body.items);

    // the fix k block: assume P(k), conclude P(succ(k)), export the implication.
    var fix_body: std.ArrayList(ast.Step) = .empty;
    try fix_body.append(site.ctx.arena, assume_step);
    _ = try cert.claim(&fix_body, step_impl, "discharge", &.{}, &.{assume_block_label});
    const fixr = try cert.fixStep("cooper-step-fix", k.name, nat, fix_body.items);
    const step_forall = try closeForallVar(site, step_impl, k.name, nat);

    // assemble `out`: base steps, then the fix block, then the step's generalize, then the
    // induction instantiation. (base + step labels must precede the instantiation cite.)
    try out.appendSlice(site.ctx.arena, base_steps.items);
    try out.append(site.ctx.arena, fixr.step);
    const step_cite = try cert.claim(out, step_forall, "generalize", &.{}, &.{fixr.label});

    // --- instantiate the `induction` schema at P -----------------------------------------
    // build the predicate arg `fun x => P(x)` as a lambda AST expr (binder trims to the
    // eigenvar's display name, so the delaborated body's refs bind to it — single eigenvar,
    // no collision). The generated ProveTask re-demands the instance; the kernel re-checks it.
    const lambda_arg = try arithInductionLambda(site, cert.b, p_closed, x, nat);
    const args = try site.ctx.arena.alloc(*const ast.Expr, 1);
    args[0] = lambda_arg;
    const inst_label = try site.freshNamed("cooper-induction");
    const refs = try site.ctx.arena.alloc(lexer.Token, 2);
    refs[0] = cert.b.tok(base_cite);
    refs[1] = cert.b.tok(step_cite);
    try out.append(site.ctx.arena, .{ .label = cert.b.tok(inst_label), .body = .{ .claim = .{
        .formula = try cert.b.termExpr(goal_p),
        .kind = .using,
        .rule = cert.b.tok(try common.internStrRt(site, "instantiation")),
        .schema = try wkCite(site, "induction", cert.c),
        .schema_form = .head,
        .args = args,
        .refs = refs,
    } } });
    proved_prop.* = goal_p;
    return true;
}

/// Candidate existential witnesses for the induction base/step: constant towers around ZERO
/// (`succ^0..3(ZERO)`, and over ℤ `prev^1..3(ZERO)`) and, in the step, the shifted IH witness
/// `y0` (`y0`, `succ(y0)`, `succ(succ(y0))`, and over ℤ `prev`-shifts). One of these proves the
/// residue-class arm at succ(k) (the bounded realization of the arbitrary-period shift table).
fn arithWitnessCandidates(site: *Site, symbols: Symbols, ih_witness: ?TermId) Error![]const TermId {
    var out: std.ArrayList(TermId) = .empty;
    const zero = symbols.zero orelse return out.items;
    const zero_t = try site.pool.addApp(.app, zero, &.{});
    for ([_]i128{ 0, 1, 2, 3, -1, -2, -3 }) |off| {
        if (try ac.buildArithTowerSigned(site, off, zero_t, symbols)) |w| try out.append(site.ctx.arena, w);
    }
    if (ih_witness) |y0| {
        for ([_]i128{ 0, 1, 2, -1, -2 }) |off| {
            if (try ac.buildArithTowerSigned(site, off, y0, symbols)) |w| try out.append(site.ctx.arena, w);
        }
    }
    return out.items;
}

/// Prove `goal` (= P(succ(k))) by an `common_conclusion` over `disj` (the IH witness disjunction at
/// y0). Each arm assumes one disjunct — an equation over k, y0 — restates it by hypothesis,
/// and proves `goal` by the witness search using that equation as a rewrite premise. Returns
/// the concluding `common_conclusion` step's label, or null if any arm fails.
///
/// A right-nested `or` was handled by prove-recursion on the rhs; now an iterative
/// descend-then-unwind over the spine: DESCEND emits each level's left arm and seeds its
/// right-arm body (the next level's target block); UNWIND (innermost→outermost) wraps each
/// right body as its assume block and claims the level's `common_conclusion` — the same emission
/// order the recursion produced. Scratch stacks on the pool's GPA; the right bodies are
/// scratch-heap-allocated so their pointers stay stable across levels.
fn arithEmitInductionCases(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), disj: TermId, disj_label: StrId, goal: TermId, candidates: []const TermId, symbols: Symbols) Error!?StrId {
    const root = site.pool.get(disj);
    if (root != .bin or root.bin.op != .or_op) return null;

    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const sa = scratch.allocator();

    const Level = struct {
        block: *std.ArrayList(ast.Step), // where this level's assume/common_conclusion steps land
        rhs: TermId,
        disj_label: StrId,
        left_label: StrId,
        right_label: StrId,
        right_body: *std.ArrayList(ast.Step),
    };
    var levels: std.ArrayList(Level) = .empty;

    var cur_disj = disj;
    var cur_label = disj_label;
    var cur_block = block;
    while (true) {
        const node = site.pool.get(cur_disj); // an `or` (root check above / descend condition below)
        // left arm: assume the lhs disjunct, prove goal at some witness using it as a premise.
        const left_label = try site.freshNamed("arm-left");
        const left_hyp = try site.freshNamed("arm-hyp");
        var left_body: std.ArrayList(ast.Step) = .empty;
        try left_body.append(site.ctx.arena, try cert.b.claimStep(left_hyp, try cert.b.termExpr(node.bin.lhs), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, left_label)));
        const lprem = try site.ctx.arena.dupe(ArithPremise, &.{.{ .formula = node.bin.lhs, .local = true, .hyp = left_hyp, .head = undefined }});
        if (!try arithEmitExistsWitness(site, cert, &left_body, goal, candidates, lprem, symbols)) return null;
        try cur_block.append(site.ctx.arena, try cert.b.assumeTerm(left_label, node.bin.lhs, left_body.items));

        // right arm: the rhs disjunct (possibly itself an `or`, descended into).
        const right_label = try site.freshNamed("arm-right");
        const right_hyp = try site.freshNamed("arm-hyp");
        const right_body = try sa.create(std.ArrayList(ast.Step));
        right_body.* = .empty;
        try right_body.append(site.ctx.arena, try cert.b.claimStep(right_hyp, try cert.b.termExpr(node.bin.rhs), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, right_label)));
        try levels.append(sa, .{ .block = cur_block, .rhs = node.bin.rhs, .disj_label = cur_label, .left_label = left_label, .right_label = right_label, .right_body = right_body });

        const rn = site.pool.get(node.bin.rhs);
        if (rn == .bin and rn.bin.op == .or_op) {
            cur_disj = node.bin.rhs;
            cur_label = right_hyp;
            cur_block = right_body;
            continue;
        }
        const rprem = try site.ctx.arena.dupe(ArithPremise, &.{.{ .formula = node.bin.rhs, .local = true, .hyp = right_hyp, .head = undefined }});
        if (!try arithEmitExistsWitness(site, cert, right_body, goal, candidates, rprem, symbols)) return null;
        break;
    }

    // unwind: close each level's right assume + common_conclusion, innermost first; the outermost
    // level's common_conclusion label (the last popped) is the result.
    var result: StrId = undefined;
    while (levels.pop()) |lvl| {
        try lvl.block.append(site.ctx.arena, try cert.b.assumeTerm(lvl.right_label, lvl.rhs, lvl.right_body.items));
        result = try cert.claim(lvl.block, goal, "common_conclusion", &.{}, &.{ lvl.disj_label, lvl.left_label, lvl.right_label });
    }
    return result;
}

/// Build the induction predicate arg `fun x: Nat => P(x)` as a lambda AST expr. The binder is
/// named by the eigenvar's display name (trimmed of the `#` mangle); the body delaborates
/// `p_closed` opened at the eigenvar, whose free-var refs trim to the same name and so re-bind
/// to the lambda binder (single eigenvar ⇒ no display collision).
fn arithInductionLambda(site: *Site, b: *Accelerants.Builder, p_closed: TermId, x: term.Node.Fvar, nat: term.SortId) Error!*const ast.Expr {
    const x_id = try site.pool.add(.{ .fvar = .{ .name = x.name, .sort = nat } });
    const p_open = try site.pool.open(p_closed, x_id);
    const body = try b.termExpr(p_open);
    const bname = try common.displayName(site, x.name);
    const binders = try site.ctx.arena.alloc(ast.Binder, 1);
    binders[0] = .{ .name = b.tok(bname), .sort = b.sortTok(nat) };
    const e = try ast.createExpr(site.ctx.arena, .accelerant);
    e.* = .{ .lambda = .{ .tok = b.tok(InternPool.Index.none), .binders = binders, .body = body } };
    return e;
}

/// Resolve a schema by NAME in this proof's namespace (a `proven` FactKV `.schema` locator),
/// or null. A schema is a fact-with-params, so it lives in the FACT table.
fn resolveArithSchema(site: *Site, name: StrId) ?InternPool.Index {
    const state = site.ctx.facts.lookup(site.ctx.io, .{ .namespace = site.laws.ns, .name = name }) orelse return null;
    const ix = switch (state) {
        .proven => |x| x,
        // not available: `in_flight` is mid-proof, `pending` is an undemanded lemma.
        .in_flight, .pending => return null,
    };
    return if (site.ctx.interner.keyOf(ix) == .schema) ix else null;
}

/// Close `body` (mentioning fvar `name`) into `forall name; …`.
fn closeForallVar(site: *Site, body: TermId, name: StrId, sort: term.SortId) Error!TermId {
    const closed = try site.pool.close(body, name);
    return site.pool.add(.{ .quant = .{ .q = .forall, .sort = sort, .hint = name, .body = closed } });
}

/// Prove `exists y; disj` in `block` at one of `candidates`: open the body at the witness,
/// prove a provable arm of the (possibly disjunctive) instance, lift through the or-intro
/// path, and emit `witness`. Returns false if no candidate closes.
fn arithEmitExistsWitness(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), exists_body: TermId, candidates: []const TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const en = site.pool.get(exists_body);
    if (en != .quant or en.quant.q != .exists) return false;
    for (candidates) |wtn| {
        const instance = try site.pool.open(en.quant.body, wtn);
        // try each arm of the right/left or-nest.
        var arm_steps: std.ArrayList(ast.Step) = .empty;
        const found = (try arithProveDisjArm(site, cert, &arm_steps, instance, prems, symbols)) orelse continue;
        try block.appendSlice(site.ctx.arena, arm_steps.items);
        // lift the arm through the or-intro path (innermost first).
        var arm_label = found.label;
        var arm_formula = found.formula;
        var pi = found.path.len;
        while (pi > 0) {
            pi -= 1;
            const disj = try arithDisjAt(site, instance, found.path[0..pi]);
            const rule: []const u8 = if (found.path[pi]) "either_rhs" else "either_lhs";
            arm_label = try cert.claim(block, disj, rule, &.{}, &.{arm_label});
            arm_formula = disj;
        }
        // witness at the witness.
        const arg1 = try site.ctx.arena.alloc(*const ast.Expr, 1);
        arg1[0] = try cert.b.termExpr(wtn);
        const label = try site.freshNamed("arith");
        const refs = try site.ctx.arena.alloc(lexer.Token, 1);
        refs[0] = cert.b.tok(arm_label);
        try block.append(site.ctx.arena, try cert.b.claimStep(label, try cert.b.termExpr(exists_body), .by, try site.internStr("witness"), arg1, refs));
        return true;
    }
    return false;
}

const ArithArm = struct { label: StrId, formula: TermId, path: []const bool };

/// Prove one arm of a right/left `or`-nest `instance` via the equation/order body cert; return
/// the arm's step label + formula + the or-intro path to it, or null if no arm is provable.
fn arithProveDisjArm(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), instance: TermId, prems: []const ArithPremise, symbols: Symbols) Error!?ArithArm {
    var path: std.ArrayList(bool) = .empty;
    var cur = instance;
    while (true) {
        const node = site.pool.get(cur);
        if (node == .bin and node.bin.op == .or_op) {
            var probe: std.ArrayList(ast.Step) = .empty;
            if (try arithBodyEqCert(site, cert, &probe, node.bin.lhs, prems, symbols)) {
                try block.appendSlice(site.ctx.arena, probe.items);
                const label = try arithLastLabel(site, probe.items);
                try path.append(site.ctx.arena, false);
                return .{ .label = label, .formula = node.bin.lhs, .path = try site.ctx.arena.dupe(bool, path.items) };
            }
            try path.append(site.ctx.arena, true);
            cur = node.bin.rhs;
            continue;
        }
        var probe: std.ArrayList(ast.Step) = .empty;
        if (try arithBodyEqCert(site, cert, &probe, cur, prems, symbols)) {
            try block.appendSlice(site.ctx.arena, probe.items);
            const label = try arithLastLabel(site, probe.items);
            return .{ .label = label, .formula = cur, .path = try site.ctx.arena.dupe(bool, path.items) };
        }
        return null;
    }
}

/// Descend `instance` (a right/left `or`-nest) along `path` (false=left, true=right).
fn arithDisjAt(site: *Site, instance: TermId, path: []const bool) Error!TermId {
    var cur = instance;
    for (path) |go_right| {
        const node = site.pool.get(cur);
        cur = if (go_right) node.bin.rhs else node.bin.lhs;
    }
    return cur;
}

/// Reconstruct a boundary witness `boundaries[i] + j` (a linear form over the fix vars) as a
/// term: coeff 0 → a constant tower over ZERO; coeff 1 on the single eigenvariable → a tower
/// over it. Higher coeff / 2+ vars → null. Port of the old `buildWitness`.
fn arithBuildWitness(site: *Site, replay: presburger.Replay, dump: presburger.LinearDump, j: i128, fix_vars: []const term.Node.Fvar, symbols: Symbols) Error!?TermId {
    var fix_index: ?usize = null;
    for (dump.coeffs, 0..) |co, id| {
        if (co == 0) continue;
        if (co != 1) return null;
        const pos = std.mem.indexOfScalar(u32, replay.free_ids, @intCast(id)) orelse return null;
        if (fix_index != null) return null;
        fix_index = pos;
    }
    // A witness that is exactly a fixed eigenvariable (`y := x` for `exists y; x = y or …`, the
    // left arm reflexive) is fine: the proof pool is locally nameless and hash-consed, so
    // `witness(x)` closes only the existential slot and the instance re-checks as written.
    const offset = dump.konst + j;
    const base = if (fix_index) |pos| blk: {
        if (pos >= fix_vars.len) return null;
        break :blk try site.pool.add(.{ .fvar = fix_vars[pos] });
    } else blk: {
        const zero = symbols.zero orelse return null;
        break :blk try site.pool.addApp(.app, zero, &.{});
    };
    return try ac.buildArithTowerSigned(site, offset, base, symbols);
}

/// Peel `goal`'s ∀ prefix into fresh eigenvariables (outermost first); return the body + the
/// eigenvariables (for the `fix`/`generalize` re-generalization shell). Used by each
/// arithmetic certifier so a `forall …; body` goal skeletonizes to `body` at fixed vars.
const ArithPeel = struct { body: TermId, eigen: []const term.Node.Fvar, opened: []const TermId };

fn arithPeel(site: *Site, goal: TermId) Error!ArithPeel {
    var eigen: std.ArrayList(term.Node.Fvar) = .empty;
    var opened: std.ArrayList(TermId) = .empty;
    var body = goal;
    while (true) {
        const node = site.pool.get(body);
        if (node != .quant or node.quant.q != .forall) break;
        const hint = site.ctx.interner.stringBytes(node.quant.hint);
        const fv: term.Node.Fvar = .{ .name = try site.freshNamed(if (hint.len > 0) hint else "q"), .sort = node.quant.sort };
        body = try site.pool.open(node.quant.body, try site.pool.add(.{ .fvar = fv }));
        try eigen.append(site.ctx.arena, fv);
        try opened.append(site.ctx.arena, body);
    }
    return .{ .body = body, .eigen = eigen.items, .opened = opened.items };
}

/// Wrap `inner` steps (proving `body`) in nested `fix` blocks for `eigen` (outermost first),
/// concluding each level with `generalize`. Returns the wrapped steps + the eigen-closed
/// prop the outermost `generalize` proves (the schema body must use THIS prop, so its
/// binder hints match the fix blocks). (Same shell as `wrapSimplifyForall`.)
const WrappedArith = struct { steps: []const ast.Step, prop: TermId };

fn wrapArithForall(site: *Site, cert: *ArithCert, eigen: []const term.Node.Fvar, body: TermId, inner: []const ast.Step) Error!WrappedArith {
    if (eigen.len == 0) return .{ .steps = inner, .prop = body };
    var steps = inner;
    var prop = body;
    var i: usize = eigen.len;
    while (i > 0) {
        i -= 1;
        const fv = eigen[i];
        const fixr = try cert.fixStep("arith-fix", fv.name, fv.sort, steps);
        const closed = try site.pool.close(prop, fv.name);
        prop = try site.pool.add(.{ .quant = .{ .q = .forall, .sort = fv.sort, .hint = fv.name, .body = closed } });
        var lvl: std.ArrayList(ast.Step) = .empty;
        try lvl.append(site.ctx.arena, fixr.step);
        _ = try cert.claim(&lvl, prop, "generalize", &.{}, &.{fixr.label});
        steps = try lvl.toOwnedSlice(site.ctx.arena);
    }
    return .{ .steps = steps, .prop = prop };
}

/// The EQUATION / ORDER cert. Peels the goal's ∀ prefix, then certifies the body:
///   - an equation `s = t`: canonicalize both sides to a shared normal form (the ring
///     `Polynomial` path when `mul` is present; else an additive AC + inverse-elimination
///     path), emit the `EqCert` join;
///   - an order atom `less_than(s, t)`: find the difference `d` with `add(s, succ(d)) = t`
///     an additive identity, prove that equation, and cite `aGapShowsLessThan` (`add(a,succ(d))=b
///     -> less_than(a,b)`).
/// Wraps the body proof in the `fix`/`generalize` shell. Returns false (declines) on any
/// shape/normal-form mismatch — the caller tries the next certifier.
fn arithEquationCert(site: *Site, cert: *ArithCert, out: *std.ArrayList(ast.Step), goal_p: TermId, proved_prop: *TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const peel = try arithPeel(site, goal_p);
    var body_steps: std.ArrayList(ast.Step) = .empty;
    const ok = try arithBodyEqCert(site, cert, &body_steps, peel.body, prems, symbols);
    if (!ok) return false;
    const wrapped = try wrapArithForall(site, cert, peel.eigen, peel.body, body_steps.items);
    try out.appendSlice(site.ctx.arena, wrapped.steps);
    proved_prop.* = wrapped.prop;
    return true;
}

/// Certify one (∀-free) equation/order body into `block`; returns false if out of scope.
///
/// The EXISTS case is a witness search: `exists y; inner` tries constant witnesses
/// succ^k(ZERO), k=0..33, proving `inner[y:=witness]` by the equation/order cert, then
/// `witness` (the old arithCertCore C2c). Handles e.g. `exists y; add(y,y) =
/// succ(succ(ZERO))` (witness y=1). A NESTED exists recursed; now an explicit backtracking
/// frame stack — one frame per open exists level, `k` its next witness index; a child frame
/// lives for exactly one parent witness attempt (child exhausted → pop → parent advances).
/// On a leaf success the leaf steps + one `witness` per level (innermost→outermost,
/// each citing the previous last label) flatten into `block` — the same step sequence the
/// recursive appendSlice chain produced. Scratch on the pool's GPA.
fn arithBodyEqCert(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), body: TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const node = site.pool.get(body);
    if (node == .eq) {
        return arithEmitEquation(site, cert, block, node.eq.lhs, node.eq.rhs, prems, symbols);
    }
    if (node == .pred and ac.symIs(node.pred.sym, symbols.less_than) and node.pred.args.len == 2) {
        return arithEmitOrder(site, cert, block, body, prems, symbols);
    }
    if (node == .bin and node.bin.op == .or_op) return arithEmitLessOrEqual(site, cert, block, body, symbols);
    if (node != .quant or node.quant.q != .exists) return false;

    const zero = symbols.zero orelse return false;
    const zero_t = try site.pool.addApp(.app, zero, &.{});

    var scratch = scratch_arenas.borrow();
    defer scratch.release();
    const sa = scratch.allocator();

    const Frame = struct {
        formula: TermId, // the `exists y; inner` this level proves
        inner: TermId, // its quant body
        k: usize = 0, // next witness index (0..34)
        witness: TermId = undefined, // current attempt's witness (set before descending)
    };
    var stack: std.ArrayList(Frame) = .empty;
    try stack.append(sa, .{ .formula = body, .inner = node.quant.body });

    while (stack.items.len > 0) {
        const f = &stack.items[stack.items.len - 1];
        if (f.k >= 34) {
            // exhausted: this level fails; the parent advances to its next witness.
            _ = stack.pop();
            continue;
        }
        const witness = (try ac.buildArithTowerSigned(site, @intCast(f.k), zero_t, symbols)) orelse {
            // tower construction failing stops the search at this level (the recursive `break`).
            _ = stack.pop();
            continue;
        };
        f.k += 1;
        f.witness = witness;
        const instance = try site.pool.open(f.inner, witness);
        const in = site.pool.get(instance);
        if (in == .quant and in.quant.q == .exists) {
            // nested exists: a child frame for this attempt. (f is invalidated by the append.)
            try stack.append(sa, .{ .formula = instance, .inner = in.quant.body });
            continue;
        }
        // leaf attempt into a fresh probe (discarded on failure, like the recursive version).
        var probe: std.ArrayList(ast.Step) = .empty;
        const ok = if (in == .eq)
            try arithEmitEquation(site, cert, &probe, in.eq.lhs, in.eq.rhs, prems, symbols)
        else if (in == .pred and ac.symIs(in.pred.sym, symbols.less_than) and in.pred.args.len == 2)
            try arithEmitOrder(site, cert, &probe, instance, prems, symbols)
        else
            false;
        if (!ok) continue; // next witness at this level
        // SUCCESS: flatten — the leaf steps, then one witness per level innermost first
        // (accumulated in `probe`), the whole sequence + the root's witness into `block`.
        var inst_label = try arithLastLabel(site, probe.items);
        var i = stack.items.len;
        while (i > 0) {
            i -= 1;
            const fr = stack.items[i];
            const out: *std.ArrayList(ast.Step) = if (i == 0) blk: {
                try block.appendSlice(site.ctx.arena, probe.items);
                break :blk block;
            } else &probe;
            const arg1 = try site.ctx.arena.alloc(*const ast.Expr, 1);
            arg1[0] = try cert.b.termExpr(fr.witness);
            const label = try site.freshNamed("arith");
            const refs = try site.ctx.arena.alloc(lexer.Token, 1);
            refs[0] = cert.b.tok(inst_label);
            try out.append(site.ctx.arena, try cert.b.claimStep(label, try cert.b.termExpr(fr.formula), .by, try site.internStr("witness"), arg1, refs));
            inst_label = label;
        }
        return true;
    }
    return false;
}

/// Emit a proof of the equation `s = t` into `block`; false if it can't join. Dispatches on
/// whether the goal has `mul` (ring `Polynomial` canonicalizer) or is additive-only (AC +
/// inverse elimination), plus a PREMISE-COMBINATION fallback (goal = ±1·premise). The cited
/// premises join as ground rewrite rules where their sides occur literally.
pub fn arithEmitEquation(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), s: TermId, t: TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    if (site.pool.alphaEq(s, t)) {
        _ = try cert.claim(block, try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = t } }), "reflexivity", &.{}, &.{});
        return true;
    }
    const eq_goal = try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = t } });

    // build the ring/additive rule set (well-known lemmas cited by name) + premise rules.
    var rules: std.ArrayList(rewrite.Rule) = .empty;
    var cites: std.ArrayList(EqCert.RuleCite) = .empty;
    const have_mul = symbols.mul != null and (usesSym(site, symbols.mul.?, s) or usesSym(site, symbols.mul.?, t));
    const qualifier = certQualifier(cert);
    if (have_mul) {
        // FIRST try the ring `Polynomial` canonicalizer (distribution/fold + AC) — handles
        // symbolic ring identities like `mul(2, n) = add(n, n)`. If the NFs disagree it may
        // still be a GROUND numeric identity (`mul(2, 2) = 4`) the ring form can't evaluate —
        // fall through to the additive path (which carries the mul RECURSION rules).
        if (try polycanon.readPolyOps(site, eq_goal)) |ops| {
            const pr = try polycanon.polyRules(site, ops, qualifier, cert.c.rule.start);
            if (try polycanon.polyCanon(site, pr, s)) |rs| {
                if (try polycanon.polyCanon(site, pr, t)) |rt| {
                    if (site.pool.alphaEq(rs.nf, rt.nf)) {
                        var ec: EqCert = .{ .b = cert.b, .pool = site.pool, .rules = pr.rules, .cites = pr.cites, .fresh_ctx = site, .freshFn = common.eqCertFresh };
                        _ = try ec.emitJoin(block, s, t, rs, rt);
                        return true;
                    }
                }
            }
        }
    }
    // additive path: elimination + succ/mul RECURSION pre-rules, then AC-sort + inverse-cancel.
    const add_sym = symbols.add orelse return false;
    try pushAdditiveElim(site, &rules, &cites, symbols, qualifier, cert.c.rule.start);
    // PREMISE ground rules: a cited equation premise `P_l = P_r` joins the normalizer as a
    // ground rewrite `P_l -> P_r`, firing where `P_l` occurs literally (e.g. the Cooper
    // induction-step arm rewrites the fixed var by its case hypothesis `k = add(y0, y0)`). A
    // prove-embedding rule (`P_l` a subterm of `P_r`) would loop — skip it.
    try pushPremiseRules(site, &rules, &cites, prems);
    const pre_count = rules.items.len;
    const sort: term.SortId = @enumFromInt(@intFromEnum(site.termSort(s)));
    try ac.pushACTriple(site, &rules, &cites, add_sym, sort, "addIsAssociative", "addIsCommutative", "addLeftSwap", qualifier, cert.c.rule.start);
    const assoc_idx = pre_count;
    const comm_idx = pre_count + 1;
    const swap_idx = pre_count + 2;
    const pre_rules = rules.items[0..pre_count];

    const s_pre = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, pre_rules, s, 1000) catch |err| switch (err) {
        error.Limit => return false,
        error.OutOfMemory => return error.OutOfMemory,
    };
    const t_pre = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, pre_rules, t, 1000) catch |err| switch (err) {
        error.Limit => return false,
        error.OutOfMemory => return error.OutOfMemory,
    };
    // pre-normalization alone may already agree (pure numerals / leafless towers where the
    // AC sort is a no-op) — join directly, skipping acPlan (which declines on leafless sums).
    if (site.pool.alphaEq(s_pre.nf, t_pre.nf)) {
        var ec: EqCert = .{ .b = cert.b, .pool = site.pool, .rules = rules.items, .cites = cites.items, .fresh_ctx = site, .freshFn = common.eqCertFresh };
        _ = try ec.emitJoin(block, s, t, s_pre, t_pre);
        return true;
    }
    // canonicalize each side to a fixpoint: AC-sort + bubble-cancel inverse pairs + re-normalize,
    // repeating until stable (arithCanon carries `symbols` so its cancelInverses has neg/zero).
    const rs = (try arithCanon(site, symbols, rules.items, pre_rules, assoc_idx, comm_idx, swap_idx, s_pre)) orelse return false;
    const rt = (try arithCanon(site, symbols, rules.items, pre_rules, assoc_idx, comm_idx, swap_idx, t_pre)) orelse return false;
    if (site.pool.alphaEq(rs.nf, rt.nf)) {
        var ec: EqCert = .{ .b = cert.b, .pool = site.pool, .rules = rules.items, .cites = cites.items, .fresh_ctx = site, .freshFn = common.eqCertFresh };
        _ = try ec.emitJoin(block, s, t, rs, rt);
        return true;
    }
    // PREMISE COMBINATION: goal = ±1·(an equality premise). Certify via addCancelLeft.
    return arithPremiseCombination(site, cert, block, s, t, prems, symbols);
}

/// Canonicalize `start` (with its initial pre-normalize `Result`) to a fixpoint by alternating
/// AC-sort (`acPlan`) and pre-rule normalize (elim + adjacent inverse-cancel + ZERO-drop),
/// concatenating every trace. The sort places an inverse pair adjacent so the next normalize's
/// addNegRight/Left cancels it. Returns the final `Result` (NF + full trace), null on decline.
fn arithCanon(site: *Site, symbols: Symbols, rules: []const rewrite.Rule, pre_rules: []const rewrite.Rule, assoc_idx: usize, comm_idx: usize, swap_idx: usize, pre: rewrite.Result) Error!?rewrite.Result {
    // the pre-rules float succ/prev to the root (`succ(add(…))`), so both the AC sort and the
    // inverse-cancel work UNDER that tower: acPlan strips it, cancelInverses parses it.
    var nf = pre.nf;
    var trace: std.ArrayList(rewrite.Rewrite) = .empty;
    try trace.appendSlice(site.ctx.arena, pre.trace);
    var iter: usize = 0;
    while (iter < 6) : (iter += 1) {
        const plan = (try ac.acPlan(site, symbols, rules, assoc_idx, comm_idx, swap_idx, nf)) orelse return null;
        try trace.appendSlice(site.ctx.arena, plan.trace);
        // BUBBLE-cancel non-adjacent inverse pairs (`x … neg(x)` separated by other summands):
        // reuse Polynomial's cancelInverses, which moves the pair together before applying
        // addNegRight/Left — sort adjacency alone (the re-normalize below) misses separated pairs.
        const cancelled = (try ac.cancelInverses(site, symbols, rules, comm_idx, swap_idx, plan.sorted, &trace)) orelse plan.sorted;
        // re-normalize the (bubble-cancelled) sorted form (drop any residual ZERO, fold).
        const renorm = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, pre_rules, cancelled, 1000) catch |err| switch (err) {
            error.Limit => return null,
            error.OutOfMemory => return error.OutOfMemory,
        };
        try trace.appendSlice(site.ctx.arena, renorm.trace);
        if (site.pool.alphaEq(renorm.nf, plan.sorted)) {
            // stable: sort + cancel produced no change this round.
            return .{ .nf = renorm.nf, .trace = trace.items };
        }
        nf = renorm.nf;
    }
    return .{ .nf = nf, .trace = trace.items };
}

/// Emit a proof of `less_than(s, t)` via `aGapShowsLessThan`: synthesize the difference witness
/// `d` (from the normalized towers), prove `add(s, succ(d)) = t`, then cite `aGapShowsLessThan`,
/// apply_at at (s, d, t), and modus_ponens the equation. Declines (false) when the towers
/// don't yield a nonneg difference or the equation can't join. (Peano shape; the ℤ nonneg-
/// antecedent variant is not needed by the fixtures.)
fn arithEmitOrder(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), body: TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    if (!try lawStated(site, cert, "aGapShowsLessThan")) return false;
    const succ = symbols.succ orelse return false;
    const add = symbols.add orelse return false;
    const pred = site.pool.get(body).pred;
    const args = site.pool.args(pred);
    const s = args[0];
    const t = args[1];

    // find the difference d such that add(s, succ(d)) = t. Try d = ZERO, then peel: since the
    // engine already decided validity, search a small tower / structural difference. Simple
    // structural approach: if t = add(s, succ(x)) syntactically, d = x; else if t = succ^k(s)-
    // shaped, compute via normalized towers. Use the additive normalizer to canonicalize.
    const d = (try arithOrderDiff(site, s, t, symbols, 1, certQualifier(cert))) orelse
        // no GROUND difference: try an order PREMISE + transitivity (e.g. prove
        // `less_than(a, succ(b))` from the premise `less_than(a, b)` by chaining a ground
        // edge `less_than(b, succ(b))`). Only fires when a premise anchors the difference.
        return arithEmitOrderFromPremise(site, cert, block, s, t, prems, symbols);
    const succ_d = try site.pool.addApp(.app, succ, &.{d});
    const eq_lhs = try site.pool.addApp(.app, add, &.{ s, succ_d });

    // prove add(s, succ(d)) = t via the equation cert.
    if (!try arithEmitEquation(site, cert, block, eq_lhs, t, &.{}, symbols)) return false;
    const eq_label = try arithLastLabel(site, block.items);

    // cite aGapShowsLessThan, apply_at at (s, d, t), modus_ponens the equation → less_than(s,t).
    const intro_stmt = (try arithLemmaFormula(site, "aGapShowsLessThan", symbols)) orelse return false;
    var nonneg_label: ?StrId = null;
    {
        // over ℤ the lemma first asks `nonneg(gap)`: provable here only for a ground gap
        var probe = intro_stmt;
        for (0..3) |_| {
            const qn = site.pool.get(probe);
            if (qn != .quant) return false;
            probe = qn.quant.body;
        }
        const pn = site.pool.get(probe);
        if (pn == .bin and pn.bin.op == .implies and site.pool.get(pn.bin.lhs) == .pred) {
            nonneg_label = (try arithEmitGroundNonneg(site, cert, block, d, symbols)) orelse return false;
        }
    }
    const intro_label = try cert.citeLemma(block, "aGapShowsLessThan", intro_stmt);
    const elim = try cert.elimChain(block, intro_label, intro_stmt, &.{ s, d, t });
    var gap_label = elim.label;
    if (nonneg_label) |nl| {
        gap_label = try cert.claim(block, site.pool.get(elim.formula).bin.rhs, "modus_ponens", &.{}, &.{ elim.label, nl });
    }
    _ = try cert.claim(block, body, "modus_ponens", &.{}, &.{ gap_label, eq_label });
    return true;
}

/// Prove `nonneg(d)` for a ground gap `d = succ^k(ZERO)` from `nonnegZero` and `nonnegSucc`,
/// returning the label of the step, or null when `d` is not such a tower or the laws are absent.
fn arithEmitGroundNonneg(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), d: TermId, symbols: Symbols) Error!?StrId {
    var tower: std.ArrayList(TermId) = .empty; // d, its argument, …, down to ZERO
    var cur = d;
    while (true) {
        try tower.append(site.ctx.arena, cur);
        const node = site.pool.get(cur);
        if (node != .app) return null;
        if (node.app.args.len == 0 and ac.symIs(node.app.sym, symbols.zero)) break;
        if (node.app.args.len != 1 or !ac.symIs(node.app.sym, symbols.succ)) return null;
        cur = site.pool.args(node.app)[0];
    }
    const zero_stmt = (try arithLemmaFormula(site, "nonnegZero", symbols)) orelse return null;
    const succ_stmt = (try arithLemmaFormula(site, "nonnegSucc", symbols)) orelse return null;
    var label = try cert.citeLemma(block, "nonnegZero", zero_stmt);
    var i = tower.items.len - 1;
    while (i > 0) : (i -= 1) {
        const succ_label = try cert.citeLemma(block, "nonnegSucc", succ_stmt);
        const elim = try cert.elimChain(block, succ_label, succ_stmt, &.{tower.items[i]});
        label = try cert.claim(block, site.pool.get(elim.formula).bin.rhs, "modus_ponens", &.{}, &.{ elim.label, label });
    }
    return label;
}

/// Emit a proof of `less_than(s, t) or s = t` (`lessOrEqual(s, t)` after its macro expands) over
/// ℕ through `lessOrEqualIsGapExistential`: synthesize the gap `d` from the normalized towers (it
/// may be zero), prove `add(s, d) = t`, `witness` it into `exists gap; add(s, gap) = t`, and
/// take the lemma's converse at (s, t). Declines on any other disjunction, on a difference with
/// a negative part, and over ℤ (a theory with `neg`), whose gap lemma also asks `nonneg(gap)`.
fn arithEmitLessOrEqual(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), body: TermId, symbols: Symbols) Error!bool {
    if (symbols.neg != null) return false;
    const add = symbols.add orelse return false;
    const nat = symbols.nat orelse return false;
    const disj = site.pool.get(body).bin;
    const lt = site.pool.get(disj.lhs);
    const eq = site.pool.get(disj.rhs);
    if (lt != .pred or !ac.symIs(lt.pred.sym, symbols.less_than) or lt.pred.args.len != 2) return false;
    if (eq != .eq) return false;
    const args = site.pool.args(lt.pred);
    const s = args[0];
    const t = args[1];
    if (!site.pool.alphaEq(eq.eq.lhs, s) or !site.pool.alphaEq(eq.eq.rhs, t)) return false;

    const d = (try arithOrderDiff(site, s, t, symbols, 0, certQualifier(cert))) orelse return false;
    // prove add(s, d) = t via the equation cert.
    const eq_lhs = try site.pool.addApp(.app, add, &.{ s, d });
    if (!try arithEmitEquation(site, cert, block, eq_lhs, t, &.{}, symbols)) return false;
    const eq_label = try arithLastLabel(site, block.items);

    // witness(d): exists gap; add(s, gap) = t.
    const gap_name = try site.freshNamed("gap");
    const gap = try site.pool.add(.{ .fvar = .{ .name = gap_name, .sort = nat } });
    const gap_eq = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ s, gap }), .rhs = t } });
    const exists_gap = try site.pool.add(.{ .quant = .{ .q = .exists, .sort = nat, .hint = gap_name, .body = try site.pool.close(gap_eq, gap_name) } });
    const arg1 = try site.ctx.arena.alloc(*const ast.Expr, 1);
    arg1[0] = try cert.b.termExpr(d);
    const witness_label = try cert.claim(block, exists_gap, "witness", arg1, &.{eq_label});

    // the lemma at (s, t) is `(le -> gap) and (gap -> le)`; its converse closes the goal.
    const stmt = (try arithLemmaFormula(site, "lessOrEqualIsGapExistential", symbols)) orelse return false;
    const lemma_label = try cert.citeLemma(block, "lessOrEqualIsGapExistential", stmt);
    const elim = try cert.elimChain(block, lemma_label, stmt, &.{ s, t });
    const converse = site.pool.get(elim.formula).bin.rhs;
    const converse_label = try cert.claim(block, converse, "and_rhs", &.{}, &.{elim.label});
    _ = try cert.claim(block, body, "modus_ponens", &.{}, &.{ converse_label, witness_label });
    return true;
}

/// Prove `less_than(s, t)` from an order PREMISE `less_than(s, m)` (matching the goal's lower
/// bound) via `lessThanHasAGap` + `aGapShowsLessThan`: unpack the premise's witness `w` (so
/// `add(s, succ(w)) = m`), then the goal's own difference `d = arithOrderDiff(m, t)` gives
/// `add(m, succ(d)) = t`; substituting `m` yields `add(s, succ(add(succ(w), d))) = t`, i.e. the
/// goal's difference is `add(succ(w), d)`. Emit: the elim instance + mp, an `unpack w` block
/// proving the goal via `aGapShowsLessThan` (the difference equation reduced under the witness
/// equation), and `unpacked` exporting `less_than(s, t)`. Declines when no premise anchors
/// `s`, the goal→premise difference isn't a ground tower, or a lemma is absent.
fn arithEmitOrderFromPremise(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), s: TermId, t: TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const less_than = symbols.less_than orelse return false;
    const succ = symbols.succ orelse return false;
    const add = symbols.add orelse return false;
    // ℤ's gap lemmas carry a `nonneg(gap)` this route does not discharge
    if (symbols.neg != null) return false;
    const elim_stmt = (try arithLemmaFormula(site, "lessThanHasAGap", symbols)) orelse return false;
    const intro_stmt = (try arithLemmaFormula(site, "aGapShowsLessThan", symbols)) orelse return false;
    for (prems) |p| {
        const pn = site.pool.get(p.formula);
        if (pn != .pred or !ac.symIs(pn.pred.sym, less_than) or pn.pred.args.len != 2) continue;
        const pargs = site.pool.args(pn.pred);
        const pl = pargs[0];
        const pr = pargs[1]; // premise: less_than(pl, pr)
        if (!site.pool.alphaEq(pl, s)) continue; // need the premise's lower bound = goal's

        // the goal's difference over the premise's upper bound `pr`: add(pr, succ(dg)) = t.
        const dg = (try arithOrderDiff(site, pr, t, symbols, 1, certQualifier(cert))) orelse continue;

        // cite the premise, instantiate lessThanHasAGap at (pl, pr), MP → exists w; add(pl,succ(w))=pr.
        const prem_label = if (p.local) p.hyp else try cert.citeGlobalPremise(block, p);
        const elim_label = try cert.citeLemma(block, "lessThanHasAGap", elim_stmt);
        const elim = try cert.elimChain(block, elim_label, elim_stmt, &.{ pl, pr });
        const exists_f = site.pool.get(elim.formula).bin.rhs; // exists w; add(pl, succ(w)) = pr
        const exists_label = try cert.claim(block, exists_f, "modus_ponens", &.{}, &.{ elim.label, prem_label });

        // unpack the witness w; inside prove less_than(s, t) via aGapShowsLessThan at difference
        // `add(succ(w), dg)` (add(s, succ(add(succ(w), dg))) = t reduces under add(s,succ(w))=pr).
        const en = site.pool.get(exists_f);
        const w: term.Node.Fvar = .{ .name = try site.freshNamed("w"), .sort = en.quant.sort };
        const w_id = try site.pool.add(.{ .fvar = .{ .name = w.name, .sort = w.sort } });
        const wit_eq = try site.pool.open(en.quant.body, w_id); // add(pl, succ(w)) = pr
        const unpack_block = try site.freshNamed("order-witness");
        const wit_hyp = try site.freshNamed("witness-eq");
        var ub: std.ArrayList(ast.Step) = .empty;
        try ub.append(site.ctx.arena, try cert.b.claimStep(wit_hyp, try cert.b.termExpr(wit_eq), .by, try site.internStr("hypothesis"), &.{}, try common.oneRef(site, cert.b, unpack_block)));
        // FLIP the witness eq to `pr = add(s, succ(w))` (symmetry): the additive normalizer lifts
        // `add(s, succ(w))` to a `succ`-tower, so a forward rule `add(s,succ(w)) -> pr` would never
        // fire; the reverse rule `pr -> add(s, succ(w))` rewrites the opaque `pr` into the tower.
        const wn = site.pool.get(wit_eq).eq;
        const flipped = try site.pool.add(.{ .eq = .{ .lhs = wn.rhs, .rhs = wn.lhs } });
        const flip_hyp = try cert.claim(&ub, flipped, "symmetry", &.{}, &.{wit_hyp});
        // difference d = add(succ(w), dg); prove add(s, succ(d)) = t using the flipped witness eq.
        const d = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, succ, &.{w_id}), dg });
        const goal = try site.pool.addApp(.pred, less_than, &.{ s, t });
        const succ_d = try site.pool.addApp(.app, succ, &.{d});
        const eq_lhs = try site.pool.addApp(.app, add, &.{ s, succ_d });
        const wit_prem = try site.ctx.arena.dupe(ArithPremise, &.{.{ .formula = flipped, .local = true, .hyp = flip_hyp, .head = undefined }});
        if (!try arithEmitEquation(site, cert, &ub, eq_lhs, t, wit_prem, symbols)) continue;
        const eq_label = try arithLastLabel(site, ub.items);
        const intro_label = try cert.citeLemma(&ub, "aGapShowsLessThan", intro_stmt);
        const intro_elim = try cert.elimChain(&ub, intro_label, intro_stmt, &.{ s, d, t });
        _ = try cert.claim(&ub, goal, "modus_ponens", &.{}, &.{ intro_elim.label, eq_label });

        const unpack_step: ast.Step = .{ .label = cert.b.tok(unpack_block), .body = .{ .unpack = .{
            .name = cert.b.tok(try common.displayName(site, w.name)),
            .sort = cert.b.sortTok(w.sort),
            .from = cert.b.tok(exists_label),
            .steps = ub.items,
        } } };
        try block.append(site.ctx.arena, unpack_step);
        _ = try cert.claim(block, goal, "unpacked", &.{}, &.{unpack_block});
        return true;
    }
    return false;
}

/// Synthesize the difference `d` with `add(s, succ(d)) = t` for a valid `less_than(s, t)`.
/// Uses the additive-tower parse: t-tower minus s-tower (leaves + offset), minus one for the
/// `succ`. Returns null if the difference isn't a nonneg tower over the shared leaves.
fn arithOrderDiff(site: *Site, s: TermId, t: TermId, symbols: Symbols, slack: i128, qualifier: StrId) Error!?TermId {
    // canonicalize both sides additively (fold sub/neg, sort) so the tower parse is clean.
    var rules: std.ArrayList(rewrite.Rule) = .empty;
    var cites: std.ArrayList(EqCert.RuleCite) = .empty;
    try pushAdditiveElim(site, &rules, &cites, symbols, qualifier, 0);
    const rs = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, rules.items, s, 1000) catch return null;
    const rt = rewrite.normalize(site.ctx.arena, site.pool, site.ctx.interner, rules.items, t, 1000) catch return null;
    const tower_s = (try parseArithTower(site, rs.nf, symbols)) orelse return null;
    const tower_t = (try parseArithTower(site, rt.nf, symbols)) orelse return null;
    if (tower_t.offset < tower_s.offset + slack) return null;
    // multiset difference t - s
    var remaining: std.ArrayList(TermId) = .empty;
    try remaining.appendSlice(site.ctx.arena, tower_t.leaves);
    for (tower_s.leaves) |sl| {
        const found = for (remaining.items, 0..) |rl, i| {
            if (site.pool.alphaEq(rl, sl)) break i;
        } else return null;
        _ = remaining.swapRemove(found);
    }
    const comb = (try buildArithComb(site, remaining.items, symbols)) orelse return null;
    return try ac.buildArithTowerSigned(site, tower_t.offset - tower_s.offset - slack, comb, symbols);
}

const ArithTower = struct { offset: i128, leaves: []const TermId };

/// Parse `succ^j(prev^k(right-nested add of leaves))`, folding numeral summands into a signed
/// offset. Anything else → null (out of the additive fragment). Port of the old `parseTower`.
fn parseArithTower(site: *Site, t: TermId, symbols: Symbols) Error!?ArithTower {
    var offset: i128 = 0;
    var cur = t;
    while (true) {
        const node = site.pool.get(cur);
        if (node == .app and ac.symIs(node.app.sym, symbols.succ) and node.app.args.len == 1) {
            offset += 1;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        if (node == .app and ac.symIs(node.app.sym, symbols.prev) and node.app.args.len == 1) {
            offset -= 1;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        break;
    }
    var leaves: std.ArrayList(TermId) = .empty;
    while (true) {
        if (arithNumeral(site, cur, symbols)) |v| {
            offset += v;
            break;
        }
        if (isArithLeaf(site, cur, symbols)) {
            try leaves.append(site.ctx.arena, cur);
            break;
        }
        // a `succ`/`prev` INSIDE the sum (`add(n, succ(g))`) adds to the offset like an outer one
        if (peelStep(site, cur, symbols)) |p| {
            offset += p.delta;
            cur = p.arg;
            continue;
        }
        const node = site.pool.get(cur);
        if (node != .app) return null;
        if (ac.symIs(node.app.sym, symbols.add) and node.app.args.len == 2) {
            const a = try site.ctx.arena.dupe(TermId, site.pool.args(node.app));
            while (peelStep(site, a[0], symbols)) |p| {
                offset += p.delta;
                a[0] = p.arg;
            }
            if (arithNumeral(site, a[0], symbols)) |v| {
                offset += v;
                cur = a[1];
                continue;
            }
            if (!isArithLeaf(site, a[0], symbols)) return null;
            try leaves.append(site.ctx.arena, a[0]);
            cur = a[1];
            continue;
        }
        return null;
    }
    return .{ .offset = offset, .leaves = leaves.items };
}

/// `succ(x)` as `(+1, x)`, `prev(x)` as `(-1, x)`, anything else null.
fn peelStep(site: *Site, t: TermId, symbols: Symbols) ?struct { delta: i128, arg: TermId } {
    const node = site.pool.get(t);
    if (node != .app or node.app.args.len != 1) return null;
    if (ac.symIs(node.app.sym, symbols.succ)) return .{ .delta = 1, .arg = site.pool.args(node.app)[0] };
    if (ac.symIs(node.app.sym, symbols.prev)) return .{ .delta = -1, .arg = site.pool.args(node.app)[0] };
    return null;
}

/// Signed numeral value of `t` (`succ^n(ZERO)`→+n, `prev^n(ZERO)`→−n, `neg` flips), else null.
fn arithNumeral(site: *Site, t: TermId, symbols: Symbols) ?i128 {
    var cur = t;
    var sign: i128 = 1;
    while (true) {
        const node = site.pool.get(cur);
        if (node == .app and ac.symIs(node.app.sym, symbols.neg) and node.app.args.len == 1) {
            sign = -sign;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        break;
    }
    var mag: i128 = 0;
    while (true) {
        const node = site.pool.get(cur);
        if (node == .app and ac.symIs(node.app.sym, symbols.succ) and node.app.args.len == 1) {
            mag += 1;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        if (node == .app and ac.symIs(node.app.sym, symbols.prev) and node.app.args.len == 1) {
            mag -= 1;
            cur = site.pool.args(node.app)[0];
            continue;
        }
        break;
    }
    const node = site.pool.get(cur);
    if (node == .app and ac.symIs(node.app.sym, symbols.zero) and node.app.args.len == 0) return sign * mag;
    return null;
}

/// A tower leaf: an fvar, an opaque atom, or `neg` of a leaf (so inverse pairs can cancel).
fn isArithLeaf(site: *Site, t0: TermId, symbols: Symbols) bool {
    // linear neg-peel recursion → loop.
    var t = t0;
    const node = while (true) {
        const n = site.pool.get(t);
        if (n == .app and ac.symIs(n.app.sym, symbols.neg) and n.app.args.len == 1) {
            t = site.pool.args(n.app)[0];
            continue;
        }
        break n;
    };
    if (node == .fvar) return true;
    if (node != .app) return false;
    const sym = node.app.sym;
    return !(ac.symIs(sym, symbols.add) or ac.symIs(sym, symbols.succ) or
        ac.symIs(sym, symbols.prev) or ac.symIs(sym, symbols.neg) or
        ac.symIs(sym, symbols.sub) or ac.symIs(sym, symbols.zero) or ac.symIs(sym, symbols.one));
}

/// Right-nested `add`-comb of `leaves` (ZERO for empty).
fn buildArithComb(site: *Site, leaves: []const TermId, symbols: Symbols) Error!?TermId {
    if (leaves.len == 0) {
        const zero = symbols.zero orelse return null;
        return try site.pool.addApp(.app, zero, &.{});
    }
    var cur = leaves[leaves.len - 1];
    var i = leaves.len - 1;
    while (i > 0) {
        i -= 1;
        const add = symbols.add orelse return null;
        cur = try site.pool.addApp(.app, add, &.{ leaves[i], cur });
    }
    return cur;
}

/// Append the well-known ℤ elimination rules (sub/neg/prev folding toward an add-of-atoms
/// form) as hardcoded shapes cited by name, gated on the theory providing each symbol. These
/// let an additive goal over sub/neg normalize before the AC sort (e.g. `add(a, sub(b,a))`).
pub fn pushAdditiveElim(site: *Site, rules: *std.ArrayList(rewrite.Rule), cites: *std.ArrayList(EqCert.RuleCite), symbols: Symbols, qualifier: StrId, loc: u32) Error!void {
    const add = symbols.add orelse return;
    const sort: term.SortId = @enumFromInt(@intFromEnum(site.ctx.interner.symResult(@enumFromInt(@intFromEnum(add)))));
    // succ FLOAT: addSuccLeft add(succ(a),b)=succ(add(a,b)); addSuccRight add(a,succ(b))=
    // succ(add(a,b)) — lift succ to the tower prefix so the tower parse is clean.
    if (symbols.succ) |succ| {
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, succ, &.{a.t}), bb.t });
            const rhs = try site.pool.addApp(.app, succ, &.{try site.pool.addApp(.app, add, &.{ a.t, bb.t })});
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "addSuccLeft", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, succ, &.{bb.t}) });
            const rhs = try site.pool.addApp(.app, succ, &.{try site.pool.addApp(.app, add, &.{ a.t, bb.t })});
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "addSuccRight", qualifier, loc);
        }
    }
    // ZERO drop: addZeroLeft add(ZERO,b)=b; addZeroRight add(n,ZERO)=n.
    if (symbols.zero) |zero| {
        const z = try site.pool.addApp(.app, zero, &.{});
        {
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ z, bb.t });
            try pushQualified(site, rules, cites, &.{.{ .fvar = bb.name, .sort = sort }}, lhs, bb.t, "addZeroLeft", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ a.t, z });
            try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, a.t, "addZeroRight", qualifier, loc);
        }
        // ONE unfold: oneIsSuccZero ONE = succ(ZERO) — dissolve a bare `ONE` constant into the
        // succ-tower so numeral goals (`add(ONE, ONE) = succ(succ(ZERO))`) reduce to a common
        // form. Nullary rule; gated on the theory declaring `oneIsSuccZero` (+ ONE/succ present).
        if (symbols.one) |one| if (symbols.succ) |succ| {
            const one_t = try site.pool.addApp(.app, one, &.{});
            const succ_z = try site.pool.addApp(.app, succ, &.{z});
            try pushQualified(site, rules, cites, &.{}, one_t, succ_z, "oneIsSuccZero", qualifier, loc);
        };
    }
    // mul RECURSION (ground numeric evaluation): mulZeroLeft mul(ZERO,b)=ZERO; mulSuccLeft
    // mul(succ(a),b)=add(mul(a,b),b) — expands `mul(n, x)` to a sum for numeral n.
    if (symbols.mul) |mul| if (symbols.zero) |zero| if (symbols.succ) |succ| {
        const z = try site.pool.addApp(.app, zero, &.{});
        {
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, mul, &.{ z, bb.t });
            try pushQualified(site, rules, cites, &.{.{ .fvar = bb.name, .sort = sort }}, lhs, z, "mulZeroLeft", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, mul, &.{ try site.pool.addApp(.app, succ, &.{a.t}), bb.t });
            const rhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, mul, &.{ a.t, bb.t }), bb.t });
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "mulSuccLeft", qualifier, loc);
        }
        // mulZeroRight mul(n,ZERO)=ZERO; mulSuccRight mul(a,succ(b))=add(mul(a,b),a) — the right
        // mirrors, so a numeral on EITHER factor expands.
        {
            const a = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, mul, &.{ a.t, z });
            try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, z, "mulZeroRight", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, mul, &.{ a.t, try site.pool.addApp(.app, succ, &.{bb.t}) });
            const rhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, mul, &.{ a.t, bb.t }), a.t });
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "mulSuccRight", qualifier, loc);
        }
    };
    // `sub`'s definition clause: sub(a,b) = add(a, neg(b)). Cited by its published name, which an
    // alias of `sub` carries into its own file; a file whose `sub` has no clause has no rule.
    if (symbols.sub != null and symbols.neg != null) clause: {
        const sub_name = site.ctx.interner.internString("sub") catch return error.OutOfMemory;
        const clause = if (qualifier == InternPool.Index.none)
            (try site.localClause(sub_name, 0)) orelse break :clause
        else
            site.ctx.interner.definitionClauseName(site.ctx.arena, "sub", 0) catch return error.OutOfMemory;
        const a = try ac.freshACFvar(site, sort);
        const bb = try ac.freshACFvar(site, sort);
        const lhs = try site.pool.addApp(.app, symbols.sub.?, &.{ a.t, bb.t });
        const rhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, symbols.neg.?, &.{bb.t}) });
        try pushNamed(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, clause, qualifier, loc);
    }
    if (symbols.neg) |neg| {
        // negAdd: neg(add(a,b)) = add(neg(a), neg(b))
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, neg, &.{try site.pool.addApp(.app, add, &.{ a.t, bb.t })});
            const rhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, neg, &.{a.t}), try site.pool.addApp(.app, neg, &.{bb.t}) });
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "negAdd", qualifier, loc);
        }
        // negNeg: neg(neg(a)) = a
        {
            const a = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, neg, &.{try site.pool.addApp(.app, neg, &.{a.t})});
            try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, a.t, "negNeg", qualifier, loc);
        }
        // addNegRight: add(a, neg(a)) = ZERO; addNegLeft: add(neg(a), a) = ZERO — cancel an
        // inverse pair the AC sort brings adjacent (the addZero rules then drop the ZERO).
        if (symbols.zero) |zero| {
            const z = try site.pool.addApp(.app, zero, &.{});
            {
                const a = try ac.freshACFvar(site, sort);
                const lhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, neg, &.{a.t}) });
                try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, z, "addNegRight", qualifier, loc);
            }
            {
                const a = try ac.freshACFvar(site, sort);
                const lhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, neg, &.{a.t}), a.t });
                try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, z, "addNegLeft", qualifier, loc);
            }
            // negZero: neg(ZERO) = ZERO (nullary).
            {
                const lhs = try site.pool.addApp(.app, neg, &.{z});
                try pushQualified(site, rules, cites, &.{}, lhs, z, "negZero", qualifier, loc);
            }
        }
        // negSucc: neg(succ(a)) = prev(neg(a)); negPrev: neg(prev(a)) = succ(neg(a)) — push neg
        // through succ/prev toward the leaves so a `neg`-of-numeral becomes a prev/succ tower.
        if (symbols.succ) |succ| if (symbols.prev) |prev| {
            {
                const a = try ac.freshACFvar(site, sort);
                const lhs = try site.pool.addApp(.app, neg, &.{try site.pool.addApp(.app, succ, &.{a.t})});
                const rhs = try site.pool.addApp(.app, prev, &.{try site.pool.addApp(.app, neg, &.{a.t})});
                try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, rhs, "negSucc", qualifier, loc);
            }
            {
                const a = try ac.freshACFvar(site, sort);
                const lhs = try site.pool.addApp(.app, neg, &.{try site.pool.addApp(.app, prev, &.{a.t})});
                const rhs = try site.pool.addApp(.app, succ, &.{try site.pool.addApp(.app, neg, &.{a.t})});
                try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, rhs, "negPrev", qualifier, loc);
            }
        };
    }
    // succ/prev collapse + prev FLOAT (ℤ): prevOfSuccIsIdentity prev(succ(a))=a; succOfPrevIsIdentity succ(prev(a))=a;
    // addPrevLeft add(prev(a),b)=prev(add(a,b)); addPrevRight add(a,prev(b))=prev(add(a,b)) —
    // lift prev to the tower prefix (mirror of the succ float) so the tower parse is clean.
    if (symbols.prev) |prev| if (symbols.succ) |succ| {
        {
            const a = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, prev, &.{try site.pool.addApp(.app, succ, &.{a.t})});
            try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, a.t, "prevOfSuccIsIdentity", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, succ, &.{try site.pool.addApp(.app, prev, &.{a.t})});
            try pushQualified(site, rules, cites, &.{.{ .fvar = a.name, .sort = sort }}, lhs, a.t, "succOfPrevIsIdentity", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ try site.pool.addApp(.app, prev, &.{a.t}), bb.t });
            const rhs = try site.pool.addApp(.app, prev, &.{try site.pool.addApp(.app, add, &.{ a.t, bb.t })});
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "addPrevLeft", qualifier, loc);
        }
        {
            const a = try ac.freshACFvar(site, sort);
            const bb = try ac.freshACFvar(site, sort);
            const lhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, prev, &.{bb.t}) });
            const rhs = try site.pool.addApp(.app, prev, &.{try site.pool.addApp(.app, add, &.{ a.t, bb.t })});
            try pushQualified(site, rules, cites, &.{ .{ .fvar = a.name, .sort = sort }, .{ .fvar = bb.name, .sort = sort } }, lhs, rhs, "addPrevRight", qualifier, loc);
        }
    };
}

/// `pushHardcoded` but with the theory-selector `qualifier` stamped onto the cite (so
/// `arithmetic(theory)` resolves the lemma in the theory's namespace).
fn pushQualified(site: *Site, rules: *std.ArrayList(rewrite.Rule), cites: *std.ArrayList(EqCert.RuleCite), binders_in: []const rewrite.Binder, lhs: TermId, rhs: TermId, name_text: []const u8, qualifier: StrId, loc: u32) Error!void {
    // Skip a rule whose lemma this file does NOT declare (unqualified only): pushing it would
    // let `normalize` cite an absent lemma, failing the generated proof. A qualified cite
    // (theory selector) targets another namespace we can't check here, so it's kept.
    const name = site.ctx.interner.internString(name_text) catch return error.OutOfMemory;
    if (qualifier == InternPool.Index.none) {
        const fid = site.ctx.fileOf(site.laws.file).?;
        if (site.ctx.declOf(fid, name) == null) return;
    }
    try pushNamed(site, rules, cites, binders_in, lhs, rhs, name, qualifier, loc);
}

/// Push the rule `forall binders; lhs = rhs`, cited as `name` in `qualifier`'s theory.
fn pushNamed(site: *Site, rules: *std.ArrayList(rewrite.Rule), cites: *std.ArrayList(EqCert.RuleCite), binders_in: []const rewrite.Binder, lhs: TermId, rhs: TermId, name: StrId, qualifier: StrId, loc: u32) Error!void {
    // dupe onto the arena — callers pass inline `&.{…}` literals (stack temporaries).
    const binders = try site.ctx.arena.dupe(rewrite.Binder, binders_in);
    var formula = try site.pool.add(.{ .eq = .{ .lhs = lhs, .rhs = rhs } });
    var i = binders.len;
    while (i > 0) {
        i -= 1;
        const closed = try site.pool.close(formula, binders[i].fvar);
        formula = try site.pool.add(.{ .quant = .{ .q = .forall, .sort = binders[i].sort, .hint = binders[i].fvar, .body = closed } });
    }
    try rules.append(site.ctx.arena, .{ .binders = binders, .lhs = lhs, .rhs = rhs, .formula = formula });
    try cites.append(site.ctx.arena, .{ .global = .{ .head = .{ .tag = .identifier, .start = loc, .end = loc, .name = name, .qualifier = qualifier } } });
}

/// Push each equation premise `P_l = P_r` as a ground rewrite rule (`P_l -> P_r`) with its
/// citation (LOCAL restated-hypothesis label / GLOBAL fact cite). A prove-embedding rule
/// (`P_l` a subterm of `P_r`) is skipped — it would loop the normalizer.
fn pushPremiseRules(site: *Site, rules: *std.ArrayList(rewrite.Rule), cites: *std.ArrayList(EqCert.RuleCite), prems: []const ArithPremise) Error!void {
    for (prems) |p| {
        const pn = site.pool.get(p.formula);
        if (pn != .eq) continue;
        if (containsSubterm(site, pn.eq.rhs, pn.eq.lhs)) continue;
        try rules.append(site.ctx.arena, .{ .binders = &.{}, .lhs = pn.eq.lhs, .rhs = pn.eq.rhs, .formula = p.formula });
        try cites.append(site.ctx.arena, if (p.local)
            .{ .local = .{ .hyp = p.hyp } }
        else
            .{ .global = .{ .head = p.head } });
    }
}

/// Does `hay` contain `needle` (alpha-equal) as a subterm?
fn containsSubterm(site: *Site, hay: TermId, needle: TermId) bool {
    var fb = std.heap.stackFallback(term.Pool.inline_stack * @sizeOf(TermId), site.ctx.gpa);
    const a = fb.get();
    var stack: std.ArrayList(TermId) = .empty;
    defer stack.deinit(a);
    stack.append(a, hay) catch return true; // OOM conservative
    while (stack.pop()) |cur| {
        if (site.pool.alphaEq(cur, needle)) return true;
        site.pool.pushChildren(&stack, a, site.pool.get(cur)) catch return true;
    }
    return false;
}

/// Certify `s = t` as a linear combination of an equality PREMISE `P_l = P_r`: it holds iff
/// `add(P_l, s) = add(P_r, t)` is a pure additive identity. Emit that identity, rewrite the
/// premise (P_l→P_r), then cancel with addCancelLeft. Every step kernel-checked. Only fires
/// for a LOCAL/GLOBAL premise cited at this scope.
fn arithPremiseCombination(site: *Site, cert: *ArithCert, block: *std.ArrayList(ast.Step), s: TermId, t: TermId, prems: []const ArithPremise, symbols: Symbols) Error!bool {
    const add = symbols.add orelse return false;
    for (prems) |p| {
        const pn = site.pool.get(p.formula);
        if (pn != .eq) continue;
        const pl = pn.eq.lhs;
        const pr = pn.eq.rhs;
        const comb_lhs = try site.pool.addApp(.app, add, &.{ pl, s });
        const comb_rhs = try site.pool.addApp(.app, add, &.{ pr, t });
        // certify the combined identity as an additive identity (no premise rules).
        var probe_steps: std.ArrayList(ast.Step) = .empty;
        var probe_cert: ArithCert = .{ .p = site, .b = cert.b, .c = cert.c };
        if (!try arithEmitEquation(site, &probe_cert, &probe_steps, comb_lhs, comb_rhs, &.{}, symbols)) continue;

        // PLAN OK — emit for real. combined identity add(P_l,s) = add(P_r,t).
        var join_steps: std.ArrayList(ast.Step) = .empty;
        _ = try arithEmitEquation(site, cert, &join_steps, comb_lhs, comb_rhs, &.{}, symbols);
        try block.appendSlice(site.ctx.arena, join_steps.items);
        const comb_label = try arithLastLabel(site, join_steps.items);

        // the premise, cited at this scope (LOCAL restated hyp / GLOBAL cite).
        const prem_label = if (p.local) p.hyp else try cert.citeGlobalPremise(block, p);
        // rewrite P_l→P_r in the combined identity's LHS: add(P_r, s) = add(P_r, t).
        const rewritten = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ pr, s }), .rhs = comb_rhs } });
        const rewritten_label = try cert.claim(block, rewritten, "rewrite", &.{}, &.{ prem_label, comb_label });
        // addCancelLeft(P_r, s, t): add(P_r,s)=add(P_r,t) -> s=t. cite + elim + mp.
        const cancel_stmt = (try arithLemmaFormula(site, "addCancelLeft", symbols)) orelse return false;
        const cancel_label = try cert.citeLemma(block, "addCancelLeft", cancel_stmt);
        const elim = try cert.elimChain(block, cancel_label, cancel_stmt, &.{ pr, s, t });
        const goal_eq = try site.pool.add(.{ .eq = .{ .lhs = s, .rhs = t } });
        _ = try cert.claim(block, goal_eq, "modus_ponens", &.{}, &.{ elim.label, rewritten_label });
        return true;
    }
    return false;
}

/// The last step's label in an emitted slice (its concluding equation).
fn arithLastLabel(site: *Site, steps: []const ast.Step) Error!StrId {
    _ = site;
    return Site.tokName(steps[steps.len - 1].label);
}

/// Build a well-known lemma's exact `forall …` statement from the arithmetic `symbols`. The
/// cert cites the lemma by name and states THIS formula on the cite step (the kernel re-checks
/// it against the resolved fact, and apply_at opens it at the arguments). The shapes match
/// the std peano/integer statements: a mis-shape simply fails the generated ProveTask's
/// kernel check. `null` when a needed symbol is absent.
fn arithLemmaFormula(site: *Site, name: []const u8, symbols: Symbols) Error!?TermId {
    const sort = symbols.nat orelse return null;
    const mkfv = struct {
        fn f(p: *Site, s: term.SortId, hint: []const u8) Error!ArithVar {
            const nm = try p.freshNamed(hint);
            return .{ .name = nm, .t = try p.pool.add(.{ .fvar = .{ .name = nm, .sort = s } }) };
        }
    }.f;
    if (std.mem.eql(u8, name, "addCancelLeft")) {
        // forall c, a, b; add(c, a) = add(c, b) -> a = b
        const add = symbols.add orelse return null;
        const cc = try mkfv(site, sort, "c");
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const lhs = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ cc.t, a.t }), .rhs = try site.pool.addApp(.app, add, &.{ cc.t, bb.t }) } });
        const rhs = try site.pool.add(.{ .eq = .{ .lhs = a.t, .rhs = bb.t } });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = lhs, .rhs = rhs } });
        return try closeForallChain(site, body, &.{ cc, a, bb }, sort);
    }
    if (std.mem.eql(u8, name, "lessOrEqualIsGapExistential")) {
        // forall a, b; (less_than(a, b) or a = b) iff (exists gap; add(a, gap) = b), with the
        // iff desugared as the elaborator does: (P -> Q) and (Q -> P)
        const add = symbols.add orelse return null;
        const less_than = symbols.less_than orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const gap = try mkfv(site, sort, "gap");
        const lt = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const same = try site.pool.add(.{ .eq = .{ .lhs = a.t, .rhs = bb.t } });
        const le = try site.pool.add(.{ .bin = .{ .op = .or_op, .lhs = lt, .rhs = same } });
        const gap_eq = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ a.t, gap.t }), .rhs = bb.t } });
        const has_gap = try site.pool.add(.{ .quant = .{ .q = .exists, .sort = sort, .hint = gap.name, .body = try site.pool.close(gap_eq, gap.name) } });
        const forward = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = le, .rhs = has_gap } });
        const backward = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = has_gap, .rhs = le } });
        const body = try site.pool.add(.{ .bin = .{ .op = .and_op, .lhs = forward, .rhs = backward } });
        return try closeForallChain(site, body, &.{ a, bb }, sort);
    }
    if (std.mem.eql(u8, name, "aGapShowsLessThan")) {
        // forall a, d, b; add(a, succ(d)) = b -> less_than(a, b)
        const add = symbols.add orelse return null;
        const less_than = symbols.less_than orelse return null;
        const succ = symbols.succ orelse return null;
        const a = try mkfv(site, sort, "a");
        const d = try mkfv(site, sort, "d");
        const bb = try mkfv(site, sort, "b");
        const eq = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, succ, &.{d.t}) }), .rhs = bb.t } });
        const lt = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = eq, .rhs = lt } });
        // over ℤ (a theory with `neg`) the gap must be shown nonnegative first
        if (symbols.neg != null) if (symbols.sign_test) |nonneg| {
            const guarded = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = try site.pool.addApp(.pred, nonneg, &.{d.t}), .rhs = body } });
            return try closeForallChain(site, guarded, &.{ a, d, bb }, sort);
        };
        return try closeForallChain(site, body, &.{ a, d, bb }, sort);
    }
    if (std.mem.eql(u8, name, "nonnegZero")) {
        // nonneg(ZERO), ℤ's sign test
        const nonneg = symbols.sign_test orelse return null;
        const zero = symbols.zero orelse return null;
        return try site.pool.addApp(.pred, nonneg, &.{try site.pool.addApp(.app, zero, &.{})});
    }
    if (std.mem.eql(u8, name, "nonnegSucc")) {
        // forall n; nonneg(n) -> nonneg(succ(n)), ℤ's sign test
        const nonneg = symbols.sign_test orelse return null;
        const succ = symbols.succ orelse return null;
        const n = try mkfv(site, sort, "n");
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = try site.pool.addApp(.pred, nonneg, &.{n.t}), .rhs = try site.pool.addApp(.pred, nonneg, &.{try site.pool.addApp(.app, succ, &.{n.t})}) } });
        return try closeForallChain(site, body, &.{n}, sort);
    }
    if (std.mem.eql(u8, name, "lessThanHasAGap")) {
        // forall a, b; less_than(a, b) -> exists d; add(a, succ(d)) = b
        const add = symbols.add orelse return null;
        const less_than = symbols.less_than orelse return null;
        const succ = symbols.succ orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const d = try mkfv(site, sort, "d");
        const lt = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const eq = try site.pool.add(.{ .eq = .{ .lhs = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, succ, &.{d.t}) }), .rhs = bb.t } });
        const closed_d = try site.pool.close(eq, d.name);
        const exists_d = try site.pool.add(.{ .quant = .{ .q = .exists, .sort = sort, .hint = d.name, .body = closed_d } });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = lt, .rhs = exists_d } });
        return try closeForallChain(site, body, &.{ a, bb }, sort);
    }
    if (std.mem.eql(u8, name, "lessThanTransitive")) {
        // forall a, b, c; less_than(a, b) -> less_than(b, c) -> less_than(a, c)
        const less_than = symbols.less_than orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const cc = try mkfv(site, sort, "c");
        const ab = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const bc = try site.pool.addApp(.pred, less_than, &.{ bb.t, cc.t });
        const a_lt_c = try site.pool.addApp(.pred, less_than, &.{ a.t, cc.t });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = ab, .rhs = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = bc, .rhs = a_lt_c } }) } });
        return try closeForallChain(site, body, &.{ a, bb, cc }, sort);
    }
    if (std.mem.eql(u8, name, "lessThanIrreflexive")) {
        // forall n; not less_than(n, n)
        const less_than = symbols.less_than orelse return null;
        const n = try mkfv(site, sort, "n");
        const nn = try site.pool.addApp(.pred, less_than, &.{ n.t, n.t });
        const body = try site.pool.add(.{ .not = nn });
        return try closeForallChain(site, body, &.{n}, sort);
    }
    if (std.mem.eql(u8, name, "additionPreservesOrder")) {
        // forall a, b, c; less_than(a, b) -> less_than(add(c, a), add(c, b))
        const add = symbols.add orelse return null;
        const less_than = symbols.less_than orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const cc = try mkfv(site, sort, "c");
        const ab = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const ca = try site.pool.addApp(.app, add, &.{ cc.t, a.t });
        const cb = try site.pool.addApp(.app, add, &.{ cc.t, bb.t });
        const lifted = try site.pool.addApp(.pred, less_than, &.{ ca, cb });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = ab, .rhs = lifted } });
        return try closeForallChain(site, body, &.{ a, bb, cc }, sort);
    }
    if (std.mem.eql(u8, name, "addZeroRight")) {
        // forall a; add(a, ZERO) = a
        const add = symbols.add orelse return null;
        const zero = symbols.zero orelse return null;
        const a = try mkfv(site, sort, "a");
        const sum = try site.pool.addApp(.app, add, &.{ a.t, try site.pool.addApp(.app, zero, &.{}) });
        const body = try site.pool.add(.{ .eq = .{ .lhs = sum, .rhs = a.t } });
        return try closeForallChain(site, body, &.{a}, sort);
    }
    if (std.mem.eql(u8, name, "zeroLessThanOne")) {
        // less_than(ZERO, ONE)
        const less_than = symbols.less_than orelse return null;
        const zero = symbols.zero orelse return null;
        const one = symbols.one orelse return null;
        return try site.pool.addApp(.pred, less_than, &.{ try site.pool.addApp(.app, zero, &.{}), try site.pool.addApp(.app, one, &.{}) });
    }
    if (std.mem.eql(u8, name, "multiplicationPreservesOrder")) {
        // forall a, b, c; less_than(a, b) -> less_than(mul(succ(c), a), mul(succ(c), b))
        const less_than = symbols.less_than orelse return null;
        const succ = symbols.succ orelse return null;
        const mul = symbols.mul orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const cc = try mkfv(site, sort, "c");
        const ab = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const succ_c = try site.pool.addApp(.app, succ, &.{cc.t});
        const ma = try site.pool.addApp(.app, mul, &.{ succ_c, a.t });
        const mb = try site.pool.addApp(.app, mul, &.{ succ_c, bb.t });
        const lifted = try site.pool.addApp(.pred, less_than, &.{ ma, mb });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = ab, .rhs = lifted } });
        return try closeForallChain(site, body, &.{ a, bb, cc }, sort);
    }
    if (std.mem.eql(u8, name, "positiveProduct")) {
        // forall a, b; less_than(ZERO, a) -> less_than(ZERO, b) -> less_than(ZERO, mul(a, b))
        const less_than = symbols.less_than orelse return null;
        const mul = symbols.mul orelse return null;
        const zero = try site.pool.addApp(.app, symbols.zero orelse return null, &.{});
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const pa = try site.pool.addApp(.pred, less_than, &.{ zero, a.t });
        const pb = try site.pool.addApp(.pred, less_than, &.{ zero, bb.t });
        const pab = try site.pool.addApp(.pred, less_than, &.{ zero, try site.pool.addApp(.app, mul, &.{ a.t, bb.t }) });
        const body = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = pa, .rhs = try site.pool.add(.{ .bin = .{ .op = .implies, .lhs = pb, .rhs = pab } }) } });
        return try closeForallChain(site, body, &.{ a, bb }, sort);
    }
    if (std.mem.eql(u8, name, "squareNonneg")) {
        // forall a; less_than(ZERO, mul(a, a)) or ZERO = mul(a, a) — `lessOrEqual` unfolded
        const less_than = symbols.less_than orelse return null;
        const mul = symbols.mul orelse return null;
        const zero = try site.pool.addApp(.app, symbols.zero orelse return null, &.{});
        const a = try mkfv(site, sort, "a");
        const aa = try site.pool.addApp(.app, mul, &.{ a.t, a.t });
        const below = try site.pool.addApp(.pred, less_than, &.{ zero, aa });
        const same = try site.pool.add(.{ .eq = .{ .lhs = zero, .rhs = aa } });
        const body = try site.pool.add(.{ .bin = .{ .op = .or_op, .lhs = below, .rhs = same } });
        return try closeForallChain(site, body, &.{a}, sort);
    }
    if (std.mem.eql(u8, name, "lessThanTrichotomy")) {
        // forall a, b; (less_than(a, b) or a = b) or less_than(b, a) — `or` groups to the left
        const less_than = symbols.less_than orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const below = try site.pool.addApp(.pred, less_than, &.{ a.t, bb.t });
        const same = try site.pool.add(.{ .eq = .{ .lhs = a.t, .rhs = bb.t } });
        const above = try site.pool.addApp(.pred, less_than, &.{ bb.t, a.t });
        const first = try site.pool.add(.{ .bin = .{ .op = .or_op, .lhs = below, .rhs = same } });
        const body = try site.pool.add(.{ .bin = .{ .op = .or_op, .lhs = first, .rhs = above } });
        return try closeForallChain(site, body, &.{ a, bb }, sort);
    }
    if (std.mem.eql(u8, name, "addIsCommutative")) {
        // forall a, b; add(a, b) = add(b, a)
        const add = symbols.add orelse return null;
        const a = try mkfv(site, sort, "a");
        const bb = try mkfv(site, sort, "b");
        const ab = try site.pool.addApp(.app, add, &.{ a.t, bb.t });
        const ba = try site.pool.addApp(.app, add, &.{ bb.t, a.t });
        const body = try site.pool.add(.{ .eq = .{ .lhs = ab, .rhs = ba } });
        return try closeForallChain(site, body, &.{ a, bb }, sort);
    }
    return null;
}

/// A fresh var pair: its interned name + its fvar term (for lemma-shape construction).
const ArithVar = struct { name: StrId, t: TermId };

/// Close `body` in `forall v0, v1, …;` over the fresh vars (outermost = vars[0]).
fn closeForallChain(site: *Site, body: TermId, vars: []const ArithVar, sort: term.SortId) Error!TermId {
    var f = body;
    var i = vars.len;
    while (i > 0) {
        i -= 1;
        const closed = try site.pool.close(f, vars[i].name);
        f = try site.pool.add(.{ .quant = .{ .q = .forall, .sort = sort, .hint = vars[i].name, .body = closed } });
    }
    return f;
}

test "mixedCertShape: a bare equation/order atom is in scope for the mixed skeleton" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const p = rig.site;
    const a = try rig.v("a");
    const b = try rig.v("b");
    // `a = b` — the std/integer/divides.b4m:1153 shape (a bare equation the equation cert
    // cannot reach by rewriting, decided semantically by the skeleton instead).
    try testing.expect(mixedCertShape(p, try rig.eq(a, b)));
    // a boolean combination is in scope too (the original motivating shape).
    const conj = try p.pool.add(.{ .bin = .{ .op = .and_op, .lhs = try rig.eq(a, b), .rhs = try rig.eq(b, a) } });
    try testing.expect(mixedCertShape(p, conj));
    const neg = try p.pool.add(.{ .not = try rig.eq(a, b) });
    try testing.expect(mixedCertShape(p, neg));
}

test "mixedCertShape: a QUANTIFIED body is not a skeleton (its binders are peeled first)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const p = rig.site;
    const a = try rig.v("a");
    const body = try rig.eq(a, a);
    const closed = try p.pool.close(body, try rig.ctx.interner.internString("a"));
    const q = try p.pool.add(.{ .quant = .{ .q = .forall, .sort = rig.int, .hint = try rig.ctx.interner.internString("a"), .body = closed } });
    try testing.expect(!mixedCertShape(p, q));
}

test "arithCanon: sort + inverse-cancel both act UNDER the succ tower — succ(add(add(x, d), add(y, neg(x)))) ≡ succ(add(y, d))" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const tr = try towerRules(rig);
    const x = try rig.v("x");
    const y = try rig.v("y");
    const d = try rig.v("d");
    const lhs = try rig.a1(rig.succ, try rig.a2(rig.add, try rig.a2(rig.add, x, d), try rig.a2(rig.add, y, try rig.a1(rig.neg, x))));
    const rhs = try rig.a1(rig.succ, try rig.a2(rig.add, y, d));
    const pre_rules = tr.rules[0..tr.assoc];
    const rs = (try arithCanon(rig.site, tr.symbols, tr.rules, pre_rules, tr.assoc, tr.comm, tr.swap, .{ .nf = lhs, .trace = &.{} })).?;
    const rt = (try arithCanon(rig.site, tr.symbols, tr.rules, pre_rules, tr.assoc, tr.comm, tr.swap, .{ .nf = rhs, .trace = &.{} })).?;
    try testing.expect(rig.site.pool.alphaEq(rs.nf, rt.nf));
}

/// The additive normalizer's rule set over the rig's ring + succ, exactly as arithEmitEquation
/// builds it: the ℤ elimination pre-rules (qualified, so the rig file needn't declare the
/// lemmas) followed by the add AC triple at assoc/comm/swap.
const TowerRules = struct { rules: []const rewrite.Rule, assoc: usize, comm: usize, swap: usize, symbols: Symbols };

fn towerRules(rig: testrig.Rig) !TowerRules {
    const symbols: Symbols = .{ .nat = rig.int, .zero = rig.zero, .succ = rig.succ, .add = rig.add, .neg = rig.neg };
    var rules: std.ArrayList(rewrite.Rule) = .empty;
    var cites: std.ArrayList(EqCert.RuleCite) = .empty;
    try pushAdditiveElim(rig.site, &rules, &cites, symbols, try rig.ctx.interner.internString("T"), 0);
    const pre = rules.items.len;
    try ac.pushACTriple(rig.site, &rules, &cites, rig.add, rig.int, "addIsAssociative", "addIsCommutative", "addLeftSwap", .none, 0);
    return .{ .rules = rules.items, .assoc = pre, .comm = pre + 1, .swap = pre + 2, .symbols = symbols };
}

test "acPlan: a succ-tower root sorts the sum UNDER the tower — succ(add(y, x)) ≡ succ(add(x, y))" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const tr = try towerRules(rig);
    const x = try rig.v("x");
    const y = try rig.v("y");
    const yx = try rig.a1(rig.succ, try rig.a2(rig.add, y, x));
    const xy = try rig.a1(rig.succ, try rig.a2(rig.add, x, y));
    const ps = (try ac.acPlan(rig.site, tr.symbols, tr.rules, tr.assoc, tr.comm, tr.swap, yx)).?;
    const pt = (try ac.acPlan(rig.site, tr.symbols, tr.rules, tr.assoc, tr.comm, tr.swap, xy)).?;
    try testing.expect(rig.site.pool.alphaEq(ps.sorted, pt.sorted));
    // exactly one side moved, by ONE commutativity rewrite whose before/after are the whole towers.
    const moved = if (ps.trace.len > 0) ps else pt;
    const moved_start = if (ps.trace.len > 0) yx else xy;
    try testing.expectEqual(@as(usize, 1), moved.trace.len);
    try testing.expect(rig.site.pool.alphaEq(moved.trace[0].before, moved_start));
    try testing.expect(rig.site.pool.alphaEq(moved.trace[0].after, moved.sorted));
}

test "cancelInverses: an inverse pair UNDER a succ tower cancels and the tower survives — succ(add(x, add(d, neg(x)))) ≡ succ(d)" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var threaded: std.Io.Threaded = .init(arena, .{});
    const rig = try testrig.Rig.init(arena, threaded.io());
    const tr = try towerRules(rig);
    const x = try rig.v("x");
    const d = try rig.v("d");
    const whole = try rig.a1(rig.succ, try rig.a2(rig.add, x, try rig.a2(rig.add, d, try rig.a1(rig.neg, x))));
    var trace: std.ArrayList(rewrite.Rewrite) = .empty;
    const out = (try ac.cancelInverses(rig.site, tr.symbols, tr.rules, tr.comm, tr.swap, whole, &trace)).?;
    try testing.expect(rig.site.pool.alphaEq(out, try rig.a1(rig.succ, d)));
    // the rewrites chain: the first starts at the whole tower, each next at the previous after,
    // the last lands on the result — every step names the WHOLE term (kernel `rewrite` shape).
    try testing.expect(trace.items.len > 0);
    try testing.expect(rig.site.pool.alphaEq(trace.items[0].before, whole));
    for (trace.items[1..], 0..) |rw, i| try testing.expect(rig.site.pool.alphaEq(rw.before, trace.items[i].after));
    try testing.expect(rig.site.pool.alphaEq(trace.items[trace.items.len - 1].after, out));
}

/// Is `t` a defined constant whose clause `t = …` is among the premises? Its value is then fixed,
/// so a countermodel that assigns it is a real one rather than an abstraction artifact.
fn pinnedByClause(site: *Site, prems: []const ArithPremise, t: TermId) bool {
    for (prems) |p| if (p.clause) {
        const node = site.pool.get(p.formula);
        if (node == .eq and site.pool.alphaEq(node.eq.lhs, t)) return true;
    };
    return false;
}

/// The theory selector a certificate cites its laws through (`arithmetic(T)`), or none for the
/// proving file's own.
fn certQualifier(cert: *const ArithCert) StrId {
    return if (cert.c.schema) |sel| sel.name else InternPool.Index.none;
}

/// Whether the theory a certificate cites its laws from (the `arithmetic(T)` selector, else the
/// step's laws file) states `name`: a route whose certificate needs a law the carrier lacks, such
/// as a successor gap over a dense order, declines instead of emitting a citation that fails.
/// the highest total degree of `p`'s monomials
fn polyDegree(p: groebner.Poly) usize {
    var degree: usize = 0;
    for (p) |t| {
        var d: usize = 0;
        for (t.m) |e| d += e;
        degree = @max(degree, d);
    }
    return degree;
}

fn lawStated(site: *Site, cert: *const ArithCert, name: []const u8) Error!bool {
    const file = if (selectedNamespace(site, cert.c)) |ns| site.ctx.interner.keyOf(ns).namespace.file else site.laws.file;
    const fid = site.ctx.fileOf(file) orelse return false;
    return site.ctx.declOf(fid, try site.ctx.interner.internString(name)) != null;
}

/// A contradiction among a branch's literals over a DENSE order (an ordered field), certified
/// from the order laws:
///
///   - each true `x < y` is a row `y − x > 0`, each true equation `l = r` a row `l − r = 0`, and
///     `0 < 1` (`zeroLessThanOne`) one more strict row;
///   - a literal `not (a < b)` is split by `lessThanTrichotomy(a, b)`: its `a < b` arm contradicts
///     it, its `a = b` and `b < a` arms are refuted with the new row;
///   - `fourier.refute` finds integer multipliers `mᵢ` summing the rows to 0 (each monomial an
///     opaque variable), never trusted;
///   - the strict rows, each `mᵢ` times, are summed into `X < Y` (`additionPreservesOrder`,
///     `addIsCommutative`, `lessThanTransitive`);
///   - `Y = X` is proved from the equations as `linear_combination` proves it (`polynomial`
///     identities and one kernel `rewrite` per equation), so `X < X`, against
///     `lessThanIrreflexive`;
///   - when those rows are satisfiable, product facts true of every value join them
///     (`positiveProduct`, `squareNonneg`), each one a countermodel of the search violates
///     (`run`).
const DenseRefuter = struct {
    p: *Site,
    cert: *ArithCert,
    symbols: Symbols,
    ops: polycanon.Ops,
    /// what each closed branch concludes, by `ex_falso`
    body: TermId,

    const Strict = struct { lo: TermId, hi: TermId, label: StrId };
    const Equation = struct { lhs: TermId, rhs: TermId, label: StrId };
    /// `block` is the enclosing assume block whose hypothesis is `not lessThan(lo, hi)`
    const Negated = struct { lo: TermId, hi: TermId, block: StrId };
    /// `label` proves `lessThan(lo, hi) or lo = hi`
    const Split = struct { lo: TermId, hi: TermId, label: StrId };

    /// the most `not (a < b)` literals split by trichotomy (each doubles the work)
    const max_splits = 4;
    /// the most copies of rows one certificate sums, and the largest equation multiplier
    const max_multiplier = 64;

    fn init(p: *Site, cert: *ArithCert, symbols: Symbols, body: TermId) ?DenseRefuter {
        if (!symbols.dense) return null;
        const sort = symbols.nat orelse return null;
        if (symbols.add == null or symbols.mul == null or symbols.neg == null or symbols.one == null or symbols.zero == null or symbols.less_than == null) return null;
        return .{ .p = p, .cert = cert, .symbols = symbols, .body = body, .ops = .{
            .add = symbols.add,
            .mul = symbols.mul,
            .zero = symbols.zero,
            .one = symbols.one,
            .neg = symbols.neg,
            .sub = symbols.sub,
            .succ = null,
            .prev = null,
            .sort = sort,
        } };
    }

    fn lessThan(self: *DenseRefuter, lo: TermId, hi: TermId) Error!TermId {
        return self.p.pool.addApp(.pred, self.symbols.less_than.?, &.{ lo, hi });
    }

    /// `assume formula { @h | formula [by hypothesis] … }`: the block's label, its restated
    /// hypothesis, and its steps so far.
    const Open = struct { label: StrId, hyp: StrId, formula: TermId, steps: std.ArrayList(ast.Step) };

    fn open(self: *DenseRefuter, formula: TermId) Error!Open {
        var o: Open = .{ .label = try self.p.freshNamed("dense"), .hyp = try self.p.freshNamed("dense"), .formula = formula, .steps = .empty };
        try o.steps.append(self.p.ctx.arena, try self.cert.b.claimStep(o.hyp, try self.cert.b.termExpr(formula), .by, try self.p.internStr("hypothesis"), &.{}, try common.oneRef(self.p, self.cert.b, o.label)));
        return o;
    }

    fn close(self: *DenseRefuter, parent: *std.ArrayList(ast.Step), o: *Open) Error!void {
        try parent.append(self.p.ctx.arena, try self.cert.b.assumeTerm(o.label, o.formula, o.steps.items));
    }

    /// Prove `self.body` into `block`; false, with `block` untouched, when no certificate is found.
    ///
    /// One search over every row picks what the certificate needs: the `not (a < b)` literals,
    /// weighed as rows `a − b ≥ 0` (only those used are split by trichotomy), and — when the
    /// literals alone do not refute — PRODUCT facts. Those are found by a loop between the
    /// linear search and its countermodel: while the rows are satisfiable, `fourier.model` gives
    /// a point, and each candidate the point violates is added — `0 < dᵢ·dⱼ` for two strict
    /// literals `dᵢ > 0`, `dⱼ > 0` (`positiveProduct`), and `0 ≤ t·t` for an atom `t`
    /// (`squareNonneg`). Each added fact cuts off the current point. Only the facts the final
    /// multipliers use are proved.
    fn run(self: *DenseRefuter, block: *std.ArrayList(ast.Step), strict: []const Strict, eqs: []const Equation, negs: []const Negated) Error!bool {
        const a = self.p.ctx.arena;
        var conv: LinearCombination.Convert = .{ .site = self.p, .ops = self.ops, .atoms = .empty, .arena = a };
        for (strict) |r| {
            try conv.collect(r.lo);
            try conv.collect(r.hi);
        }
        for (eqs) |e| {
            try conv.collect(e.lhs);
            try conv.collect(e.rhs);
        }
        for (negs) |n| {
            try conv.collect(n.lo);
            try conv.collect(n.hi);
        }
        var ctx: groebner.Ctx = .{ .arena = a, .nvars = conv.atoms.items.len };
        var rows: std.ArrayList(fourier.Row) = .empty;
        var cands: std.ArrayList(Candidate) = .empty;
        var factors: std.ArrayList(Factor) = .empty;
        // the candidates added, in the order their rows follow the base rows
        var cand_order: std.ArrayList(Candidate) = .empty;
        const base_len = strict.len + eqs.len + negs.len + 1;
        const found = search: {
            for (strict) |r| try rows.append(a, .{ .poly = conv.difference(&ctx, r.hi, r.lo) catch |err| break :search err, .kind = .strict });
            for (eqs) |e| try rows.append(a, .{ .poly = conv.difference(&ctx, e.lhs, e.rhs) catch |err| break :search err, .kind = .eq });
            for (negs) |n| try rows.append(a, .{ .poly = conv.difference(&ctx, n.lo, n.hi) catch |err| break :search err, .kind = .nonstrict });
            try rows.append(a, .{ .poly = ctx.constant(groebner.Q.one) catch |err| break :search err, .kind = .strict });
            if (fourier.refute(a, rows.items) catch |err| break :search err) |m| break :search m;
            // products: candidates, then the loop
            if (!try lawStated(self.p, self.cert, "positiveProduct") or !try lawStated(self.p, self.cert, "squareNonneg")) break :search null;
            // the positive factors: the strict literals' gaps, then each product the loop adds
            for (rows.items[0..@min(strict.len, max_product_literals)], 0..) |r, i| {
                try factors.append(a, .{ .poly = r.poly, .origin = .{ .literal = i } });
                for (0..factors.items.len) |j| try self.productCandidate(&ctx, &cands, factors.items, j, factors.items.len - 1);
            }
            // squares of the atoms, and of each pair's sum and difference
            const atoms = conv.atoms.items[0..@min(conv.atoms.items.len, max_square_atoms)];
            var bases: std.ArrayList(TermId) = .empty;
            try bases.appendSlice(a, atoms);
            for (atoms, 0..) |x, i| for (atoms[i + 1 ..]) |y| {
                try bases.append(a, try self.p.pool.addApp(.app, self.symbols.add.?, &.{ x, try self.p.pool.addApp(.app, self.symbols.neg.?, &.{y}) }));
                try bases.append(a, try self.p.pool.addApp(.app, self.symbols.add.?, &.{ x, y }));
            };
            for (bases.items) |t| {
                const x = conv.poly(&ctx, t) catch |err| break :search err;
                try cands.append(a, .{ .what = .{ .square = t }, .row = .{ .poly = ctx.mul(x, x) catch |err| break :search err, .kind = .nonstrict } });
            }
            // each equation times each atom: no fact to prove, only a polynomial multiplier
            for (rows.items[strict.len..][0..eqs.len]) |e| for (0..atoms.len) |v| {
                const poly = ctx.mul(e.poly, ctx.variable(v) catch |err| break :search err) catch |err| break :search err;
                if (polyDegree(poly) <= max_product_degree) try cands.append(a, .{ .what = .scaled_equation, .row = .{ .poly = poly, .kind = .eq } });
            };
            var total: usize = 0;
            for (0..max_product_rounds) |_| {
                const point = (fourier.model(a, rows.items) catch |err| break :search err) orelse break;
                var any = false;
                // candidates appended this round wait for the next point
                const now = cands.items.len;
                for (0..now) |ci| {
                    const cand = cands.items[ci];
                    if (cand.added or total == max_product_facts) continue;
                    const v = point.eval(cand.row.poly) catch continue;
                    const violated = switch (cand.row.kind) {
                        .strict => v.n <= 0,
                        .nonstrict => v.n < 0,
                        .eq => !v.isZero(),
                    };
                    if (!violated) continue;
                    cands.items[ci].added = true;
                    total += 1;
                    any = true;
                    try rows.append(a, cand.row);
                    try cand_order.append(a, cand);
                    // a product added is itself a factor of the next round's candidates
                    if (cand.what == .product and factors.items.len < max_factors) {
                        try factors.append(a, .{ .poly = cand.row.poly, .origin = .{ .product = cand.what.product } });
                        cand_order.items[cand_order.items.len - 1].factor = factors.items.len - 1;
                        for (0..factors.items.len) |j| try self.productCandidate(&ctx, &cands, factors.items, j, factors.items.len - 1);
                    }
                }
                if (!any) break;
                if (fourier.refute(a, rows.items) catch |err| break :search err) |m| break :search m;
            }
            break :search null;
        } catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TooHard => return false,
        };
        const mult = found orelse return false;

        var local: std.ArrayList(ast.Step) = .empty;
        var all_strict: std.ArrayList(Strict) = .empty;
        try all_strict.appendSlice(a, strict);
        var splits: std.ArrayList(Split) = .empty;
        const proved = try a.alloc(?Strict, factors.items.len);
        @memset(proved, null);
        for (cand_order.items, mult[base_len..]) |cand, m| {
            if (m == 0) continue;
            switch (cand.what) {
                .product => |ij| {
                    const fact = if (cand.factor) |k|
                        (try self.proveFactor(&local, strict, factors.items, proved, k)) orelse return false
                    else blk: {
                        const di = (try self.proveFactor(&local, strict, factors.items, proved, ij[0])) orelse return false;
                        const dj = (try self.proveFactor(&local, strict, factors.items, proved, ij[1])) orelse return false;
                        break :blk (try self.product(&local, di, dj)) orelse return false;
                    };
                    try all_strict.append(a, fact);
                },
                .square => |t| try splits.append(a, (try self.square(&local, t)) orelse return false),
                // `farkas` finds the equation's polynomial multiplier again
                .scaled_equation => {},
            }
        }
        var used: std.ArrayList(Negated) = .empty;
        for (negs, mult[strict.len + eqs.len ..][0..negs.len]) |n, m| if (m != 0) try used.append(a, n);
        if (used.items.len + splits.items.len > max_splits) return false;
        if (!try self.refute(&local, all_strict.items, eqs, used.items, splits.items)) return false;
        try block.appendSlice(a, local.items);
        return true;
    }

    /// the false equations split before the search, each into three arms
    const max_unequal = 2;

    /// Prove `self.body` into `block` with each false equation `not (a = b)` split by
    /// `lessThanTrichotomy(a, b)`: its `a = b` arm contradicts it, its `a < b` and `b < a` arms
    /// are each refuted by `run` with one more strict row.
    fn splitUnequal(self: *DenseRefuter, block: *std.ArrayList(ast.Step), strict: []const Strict, eqs: []const Equation, negs: []const Negated, unequal: []const Negated) Error!bool {
        if (unequal.len == 0) return self.run(block, strict, eqs, negs);
        const a = self.p.ctx.arena;
        const u = unequal[0];
        var local: std.ArrayList(ast.Step) = .empty;
        const same = try self.p.pool.add(.{ .eq = .{ .lhs = u.lo, .rhs = u.hi } });
        const u_label = try self.cert.claim(&local, try self.p.pool.add(.{ .not = same }), "hypothesis", &.{}, &.{u.block});
        const tri_stmt = (try arithLemmaFormula(self.p, "lessThanTrichotomy", self.symbols)) orelse return false;
        const tri_label = try self.cert.citeLemma(&local, "lessThanTrichotomy", tri_stmt);
        const tri = try self.cert.elimChain(&local, tri_label, tri_stmt, &.{ u.lo, u.hi });
        const below = try self.lessThan(u.lo, u.hi);
        const above = try self.lessThan(u.hi, u.lo);
        const below_or_same = try self.p.pool.add(.{ .bin = .{ .op = .or_op, .lhs = below, .rhs = same } });

        var below_blk = try self.open(below);
        const with_below = try std.mem.concat(a, Strict, &.{ strict, &.{.{ .lo = u.lo, .hi = u.hi, .label = below_blk.hyp }} });
        if (!try self.splitUnequal(&below_blk.steps, with_below, eqs, negs, unequal[1..])) return false;
        // a = b: the literal says otherwise
        var same_blk = try self.open(same);
        _ = try self.cert.claim(&same_blk.steps, self.body, "ex_falso", &.{}, &.{ same_blk.hyp, u_label });
        var first_blk = try self.open(below_or_same);
        try self.close(&first_blk.steps, &below_blk);
        try self.close(&first_blk.steps, &same_blk);
        _ = try self.cert.claim(&first_blk.steps, self.body, "common_conclusion", &.{}, &.{ first_blk.hyp, below_blk.label, same_blk.label });
        var above_blk = try self.open(above);
        const with_above = try std.mem.concat(a, Strict, &.{ strict, &.{.{ .lo = u.hi, .hi = u.lo, .label = above_blk.hyp }} });
        if (!try self.splitUnequal(&above_blk.steps, with_above, eqs, negs, unequal[1..])) return false;
        try self.close(&local, &first_blk);
        try self.close(&local, &above_blk);
        _ = try self.cert.claim(&local, self.body, "common_conclusion", &.{}, &.{ tri.label, first_blk.label, above_blk.label });
        try block.appendSlice(a, local.items);
        return true;
    }

    /// A product or square fact the search may add.
    const Candidate = struct {
        /// a product of two factors (indices into the factor list), a square, or an equation
        /// times an atom
        what: union(enum) { product: [2]usize, square: TermId, scaled_equation },
        row: fourier.Row,
        added: bool = false,
        /// the factor this product became once added, if the factor list had room
        factor: ?usize = null,
    };

    /// A positive value the search multiplies: a strict literal's gap `hi − lo`, or a product
    /// of two earlier factors.
    const Factor = struct {
        poly: groebner.Poly,
        origin: union(enum) { literal: usize, product: [2]usize },
    };

    /// the product of factors `i` and `j` as a candidate, unless its degree passes the bound
    fn productCandidate(self: *DenseRefuter, ctx: *groebner.Ctx, cands: *std.ArrayList(Candidate), factors: []const Factor, i: usize, j: usize) Error!void {
        const poly = ctx.mul(factors[i].poly, factors[j].poly) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TooHard => return,
        };
        if (polyDegree(poly) > max_product_degree) return;
        try cands.append(self.p.ctx.arena, .{ .what = .{ .product = .{ i, j } }, .row = .{ .poly = poly, .kind = .strict } });
    }

    /// `0 < f` for factor `k`, proved once
    fn proveFactor(self: *DenseRefuter, out: *std.ArrayList(ast.Step), strict: []const Strict, factors: []const Factor, proved: []?Strict, k: usize) Error!?Strict {
        if (proved[k]) |f| return f;
        proved[k] = switch (factors[k].origin) {
            .literal => |i| blk: {
                var memo: ?Strict = null;
                break :blk (try self.positiveGap(out, strict[i], &memo)) orelse return null;
            },
            .product => |ij| blk: {
                const di = (try self.proveFactor(out, strict, factors, proved, ij[0])) orelse return null;
                const dj = (try self.proveFactor(out, strict, factors, proved, ij[1])) orelse return null;
                break :blk (try self.product(out, di, dj)) orelse return null;
            },
        };
        return proved[k];
    }

    /// the strict literals whose pairwise products are candidates, the atoms whose squares (and
    /// whose pairs' sums' and differences' squares) are,
    /// the rounds of the loop and the product facts it may add in all
    const max_product_literals = 6;
    const max_square_atoms = 6;
    const max_product_rounds = 6;
    const max_product_facts = 12;
    /// the factors the search may multiply (literals and the products it adds), and the highest
    /// degree of a product candidate
    const max_factors = 10;
    const max_product_degree = 4;

    /// `0 < hi − lo` from `lo < hi`, as `0 < add(neg(lo), hi)` (`hi` itself when `lo` is `ZERO`),
    /// proved once per literal.
    fn positiveGap(self: *DenseRefuter, out: *std.ArrayList(ast.Step), s: Strict, memo: *?Strict) Error!?Strict {
        if (memo.*) |m| return m;
        const zero = try self.p.pool.addApp(.app, self.symbols.zero.?, &.{});
        if (self.p.pool.alphaEq(s.lo, zero)) {
            memo.* = s;
            return s;
        }
        const add = self.symbols.add.?;
        const minus_lo = try self.p.pool.addApp(.app, self.symbols.neg.?, &.{s.lo});
        const apo_stmt = (try arithLemmaFormula(self.p, "additionPreservesOrder", self.symbols)) orelse return null;
        const apo_label = try self.cert.citeLemma(out, "additionPreservesOrder", apo_stmt);
        const apo = try self.cert.elimChain(out, apo_label, apo_stmt, &.{ s.lo, s.hi, minus_lo });
        const shifted = try self.cert.claim(out, self.p.pool.get(apo.formula).bin.rhs, "modus_ponens", &.{}, &.{ apo.label, s.label });
        // neg(lo) + lo = ZERO, a ring identity
        var conv: LinearCombination.Convert = .{ .site = self.p, .ops = self.ops, .atoms = .empty, .arena = self.p.ctx.arena };
        const cancel = try LinearCombination.emitCombination(self.p, self.cert.b, self.cert.c.schema, &conv, try self.p.pool.addApp(.app, add, &.{ minus_lo, s.lo }), zero, &.{}, &.{}, &.{}, &.{}, out);
        const gap = try self.p.pool.addApp(.app, add, &.{ minus_lo, s.hi });
        const label = try self.cert.claim(out, try self.lessThan(zero, gap), "rewrite", &.{}, &.{ cancel, shifted });
        memo.* = .{ .lo = zero, .hi = gap, .label = label };
        return memo.*;
    }

    /// `0 < x·y` from `0 < x` and `0 < y`
    fn product(self: *DenseRefuter, out: *std.ArrayList(ast.Step), x: Strict, y: Strict) Error!?Strict {
        const stmt = (try arithLemmaFormula(self.p, "positiveProduct", self.symbols)) orelse return null;
        const label = try self.cert.citeLemma(out, "positiveProduct", stmt);
        const at = try self.cert.elimChain(out, label, stmt, &.{ x.hi, y.hi });
        const half = try self.cert.claim(out, self.p.pool.get(at.formula).bin.rhs, "modus_ponens", &.{}, &.{ at.label, x.label });
        const fact = self.p.pool.get(self.p.pool.get(at.formula).bin.rhs).bin.rhs;
        const done = try self.cert.claim(out, fact, "modus_ponens", &.{}, &.{ half, y.label });
        return .{ .lo = x.lo, .hi = try self.p.pool.addApp(.app, self.symbols.mul.?, &.{ x.hi, y.hi }), .label = done };
    }

    /// `0 < t·t or 0 = t·t` (`squareNonneg`, whose `lessOrEqual` is that disjunction)
    fn square(self: *DenseRefuter, out: *std.ArrayList(ast.Step), t: TermId) Error!?Split {
        const stmt = (try arithLemmaFormula(self.p, "squareNonneg", self.symbols)) orelse return null;
        const label = try self.cert.citeLemma(out, "squareNonneg", stmt);
        const at = try self.cert.elimChain(out, label, stmt, &.{t});
        const zero = try self.p.pool.addApp(.app, self.symbols.zero.?, &.{});
        return .{ .lo = zero, .hi = try self.p.pool.addApp(.app, self.symbols.mul.?, &.{ t, t }), .label = at.label };
    }

    fn refute(self: *DenseRefuter, block: *std.ArrayList(ast.Step), strict: []const Strict, eqs: []const Equation, negs: []const Negated, splits: []const Split) Error!bool {
        if (negs.len == 0 and splits.len == 0) return self.farkas(block, strict, eqs);
        const a = self.p.ctx.arena;
        if (negs.len == 0) {
            // `lo < hi or lo = hi`: a strict row in one arm, an equation in the other
            const sp = splits[0];
            var local: std.ArrayList(ast.Step) = .empty;
            var below_blk = try self.open(try self.lessThan(sp.lo, sp.hi));
            const with_strict = try std.mem.concat(a, Strict, &.{ strict, &.{.{ .lo = sp.lo, .hi = sp.hi, .label = below_blk.hyp }} });
            if (!try self.refute(&below_blk.steps, with_strict, eqs, negs, splits[1..])) return false;
            var same_blk = try self.open(try self.p.pool.add(.{ .eq = .{ .lhs = sp.lo, .rhs = sp.hi } }));
            const with_eq = try std.mem.concat(a, Equation, &.{ eqs, &.{.{ .lhs = sp.lo, .rhs = sp.hi, .label = same_blk.hyp }} });
            if (!try self.refute(&same_blk.steps, strict, with_eq, negs, splits[1..])) return false;
            try self.close(&local, &below_blk);
            try self.close(&local, &same_blk);
            _ = try self.cert.claim(&local, self.body, "common_conclusion", &.{}, &.{ sp.label, below_blk.label, same_blk.label });
            try block.appendSlice(a, local.items);
            return true;
        }
        const n = negs[0];
        var local: std.ArrayList(ast.Step) = .empty;
        const not_below = try self.p.pool.add(.{ .not = try self.lessThan(n.lo, n.hi) });
        const n_label = try self.cert.claim(&local, not_below, "hypothesis", &.{}, &.{n.block});
        const tri_stmt = (try arithLemmaFormula(self.p, "lessThanTrichotomy", self.symbols)) orelse return false;
        const tri_label = try self.cert.citeLemma(&local, "lessThanTrichotomy", tri_stmt);
        const tri = try self.cert.elimChain(&local, tri_label, tri_stmt, &.{ n.lo, n.hi });
        const below = try self.lessThan(n.lo, n.hi);
        const same = try self.p.pool.add(.{ .eq = .{ .lhs = n.lo, .rhs = n.hi } });
        const above = try self.lessThan(n.hi, n.lo);
        const below_or_same = try self.p.pool.add(.{ .bin = .{ .op = .or_op, .lhs = below, .rhs = same } });

        // a < b: the literal says otherwise
        var below_blk = try self.open(below);
        _ = try self.cert.claim(&below_blk.steps, self.body, "ex_falso", &.{}, &.{ below_blk.hyp, n_label });
        // a = b: one more equation
        var same_blk = try self.open(same);
        const with_eq = try std.mem.concat(a, Equation, &.{ eqs, &.{.{ .lhs = n.lo, .rhs = n.hi, .label = same_blk.hyp }} });
        if (!try self.refute(&same_blk.steps, strict, with_eq, negs[1..], splits)) return false;
        var first_blk = try self.open(below_or_same);
        try self.close(&first_blk.steps, &below_blk);
        try self.close(&first_blk.steps, &same_blk);
        _ = try self.cert.claim(&first_blk.steps, self.body, "common_conclusion", &.{}, &.{ first_blk.hyp, below_blk.label, same_blk.label });
        // b < a: one more strict row
        var above_blk = try self.open(above);
        const with_strict = try std.mem.concat(a, Strict, &.{ strict, &.{.{ .lo = n.hi, .hi = n.lo, .label = above_blk.hyp }} });
        if (!try self.refute(&above_blk.steps, with_strict, eqs, negs[1..], splits)) return false;
        try self.close(&local, &first_blk);
        try self.close(&local, &above_blk);
        _ = try self.cert.claim(&local, self.body, "common_conclusion", &.{}, &.{ tri.label, first_blk.label, above_blk.label });
        try block.appendSlice(a, local.items);
        return true;
    }

    fn farkas(self: *DenseRefuter, block: *std.ArrayList(ast.Step), strict: []const Strict, eqs: []const Equation) Error!bool {
        const a = self.p.ctx.arena;
        var conv: LinearCombination.Convert = .{ .site = self.p, .ops = self.ops, .atoms = .empty, .arena = a };
        for (strict) |r| {
            try conv.collect(r.lo);
            try conv.collect(r.hi);
        }
        for (eqs) |e| {
            try conv.collect(e.lhs);
            try conv.collect(e.rhs);
        }
        var ctx: groebner.Ctx = .{ .arena = a, .nvars = conv.atoms.items.len };
        var rows: std.ArrayList(fourier.Row) = .empty;
        // after the base rows: each equation times each atom, `scaled[k]` the pair of row k
        var scaled: std.ArrayList([2]usize) = .empty;
        const one_row = strict.len + eqs.len;
        const found = search: {
            for (strict) |r| try rows.append(a, .{ .poly = conv.difference(&ctx, r.hi, r.lo) catch |err| break :search err, .kind = .strict });
            for (eqs) |e| try rows.append(a, .{ .poly = conv.difference(&ctx, e.lhs, e.rhs) catch |err| break :search err, .kind = .eq });
            try rows.append(a, .{ .poly = ctx.constant(groebner.Q.one) catch |err| break :search err, .kind = .strict });
            if (fourier.refute(a, rows.items) catch |err| break :search err) |m| break :search m;
            if (eqs.len == 0) break :search null;
            for (0..eqs.len) |i| for (0..@min(conv.atoms.items.len, max_square_atoms)) |v| {
                const poly = ctx.mul(rows.items[strict.len + i].poly, ctx.variable(v) catch |err| break :search err) catch |err| break :search err;
                if (polyDegree(poly) > max_product_degree) continue;
                try rows.append(a, .{ .poly = poly, .kind = .eq });
                try scaled.append(a, .{ i, v });
            };
            break :search fourier.refute(a, rows.items);
        } catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TooHard => return false,
        };
        const mult = found orelse return false;
        var copies: i128 = 0;
        for (mult, rows.items) |m, r| switch (r.kind) {
            .strict => copies += m,
            .eq => if (@abs(m) > max_multiplier) return false,
            .nonstrict => unreachable, // split into strict rows and equations before this
        };
        if (copies > max_multiplier) return false;

        var local: std.ArrayList(ast.Step) = .empty;
        // the strict facts, each as often as its multiplier says
        var facts: std.ArrayList(Strict) = .empty;
        for (strict, mult[0..strict.len]) |r, m| for (0..@intCast(m)) |_| try facts.append(a, r);
        const one_copies = mult[one_row];
        if (one_copies > 0) {
            const stmt = (try arithLemmaFormula(self.p, "zeroLessThanOne", self.symbols)) orelse return false;
            const label = try self.cert.citeLemma(&local, "zeroLessThanOne", stmt);
            const zero = try self.p.pool.addApp(.app, self.symbols.zero.?, &.{});
            const one = try self.p.pool.addApp(.app, self.symbols.one.?, &.{});
            for (0..@intCast(one_copies)) |_| try facts.append(a, .{ .lo = zero, .hi = one, .label = label });
        }
        var acc = facts.items[0];
        for (facts.items[1..]) |next| acc = (try self.sum(&local, acc, next)) orelse return false;

        // Y = X from the equations
        var used: std.ArrayList(usize) = .empty;
        const coefficient_terms = try a.alloc(TermId, eqs.len);
        const labels = try a.alloc(StrId, eqs.len);
        const sides = try a.alloc([2]TermId, eqs.len);
        for (eqs, mult[strict.len..][0..eqs.len], coefficient_terms, labels, sides, 0..) |e, m, *ct, *l, *sd, i| {
            l.* = e.label;
            sd.* = .{ e.lhs, e.rhs };
            // the equation's multiplier: its own, plus each atom its scaled rows carry
            var coefficient = ctx.constant(groebner.Q.int(m)) catch return false;
            for (scaled.items, mult[one_row + 1 ..]) |iv, mv| {
                if (iv[0] != i or mv == 0) continue;
                const scaled_atom = ctx.scale(ctx.variable(iv[1]) catch return false, groebner.Q.int(mv)) catch return false;
                coefficient = ctx.add(coefficient, scaled_atom) catch return false;
            }
            if (coefficient.len == 0) continue;
            ct.* = try conv.toTerm(ctx.scale(coefficient, groebner.Q.int(-1)) catch return false, self.cert.c.rule.start);
            try used.append(a, i);
        }
        const y_is_x = try LinearCombination.emitCombination(self.p, self.cert.b, self.cert.c.schema, &conv, acc.hi, acc.lo, labels, sides, used.items, coefficient_terms, &local);
        const x_below_x = try self.cert.claim(&local, try self.lessThan(acc.lo, acc.lo), "rewrite", &.{}, &.{ y_is_x, acc.label });
        const irr_stmt = (try arithLemmaFormula(self.p, "lessThanIrreflexive", self.symbols)) orelse return false;
        const irr_label = try self.cert.citeLemma(&local, "lessThanIrreflexive", irr_stmt);
        const irr = try self.cert.elimChain(&local, irr_label, irr_stmt, &.{acc.lo});
        _ = try self.cert.claim(&local, self.body, "ex_falso", &.{}, &.{ x_below_x, irr.label });
        try block.appendSlice(a, local.items);
        return true;
    }

    /// From `X < Y` and `x < y`, `x + X < Y + y`.
    fn sum(self: *DenseRefuter, out: *std.ArrayList(ast.Step), acc: Strict, next: Strict) Error!?Strict {
        const add = self.symbols.add.?;
        const apo_stmt = (try arithLemmaFormula(self.p, "additionPreservesOrder", self.symbols)) orelse return null;
        const comm_stmt = (try arithLemmaFormula(self.p, "addIsCommutative", self.symbols)) orelse return null;
        const tr_stmt = (try arithLemmaFormula(self.p, "lessThanTransitive", self.symbols)) orelse return null;
        // x + X < x + Y
        const apo1_label = try self.cert.citeLemma(out, "additionPreservesOrder", apo_stmt);
        const apo1 = try self.cert.elimChain(out, apo1_label, apo_stmt, &.{ acc.lo, acc.hi, next.lo });
        const left = try self.cert.claim(out, self.p.pool.get(apo1.formula).bin.rhs, "modus_ponens", &.{}, &.{ apo1.label, acc.label });
        // Y + x < Y + y
        const apo2_label = try self.cert.citeLemma(out, "additionPreservesOrder", apo_stmt);
        const apo2 = try self.cert.elimChain(out, apo2_label, apo_stmt, &.{ next.lo, next.hi, acc.hi });
        const right = try self.cert.claim(out, self.p.pool.get(apo2.formula).bin.rhs, "modus_ponens", &.{}, &.{ apo2.label, next.label });
        // x + Y = Y + x joins them
        const comm_label = try self.cert.citeLemma(out, "addIsCommutative", comm_stmt);
        const comm = try self.cert.elimChain(out, comm_label, comm_stmt, &.{ next.lo, acc.hi });
        const lo = try self.p.pool.addApp(.app, add, &.{ next.lo, acc.lo });
        const mid = try self.p.pool.addApp(.app, add, &.{ acc.hi, next.lo });
        const hi = try self.p.pool.addApp(.app, add, &.{ acc.hi, next.hi });
        const joined = try self.cert.claim(out, try self.lessThan(lo, mid), "rewrite", &.{}, &.{ comm.label, left });
        const tr_label = try self.cert.citeLemma(out, "lessThanTransitive", tr_stmt);
        const tr = try self.cert.elimChain(out, tr_label, tr_stmt, &.{ lo, mid, hi });
        const half = try self.cert.claim(out, self.p.pool.get(tr.formula).bin.rhs, "modus_ponens", &.{}, &.{ tr.label, joined });
        const label = try self.cert.claim(out, try self.lessThan(lo, hi), "modus_ponens", &.{}, &.{ half, right });
        return .{ .lo = lo, .hi = hi, .label = label };
    }
};

/// The arithmetic DECISION, over `symbols`'s carrier. Over a field each carrier term is first
/// put in polynomial normal form (`normalizedForDecision`), so `mul(a, b)` and `mul(b, a)` are
/// one opaque atom and `mul(add(a, ONE), b)` is `mul(a, b) + b`. Each monomial stays an opaque
/// variable free to take any value, so this only strengthens the statement decided.
fn decideArith(site: *Site, symbols: Symbols, premises: []const TermId, goal: TermId) Allocator.Error!smt.MixedVerdict {
    if (!symbols.dense) return smt.decideMixed(site.ctx.arena, site.pool, symbols, premises, goal);
    var norm = (Normalizer.init(site, symbols) catch return error.OutOfMemory) orelse return smt.decideMixed(site.ctx.arena, site.pool, symbols, premises, goal);
    const prems = try site.ctx.arena.alloc(TermId, premises.len);
    for (premises, prems) |p, *out| out.* = norm.formula(p) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => p,
    };
    const g = norm.formula(goal) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => goal,
    };
    return smt.decideMixed(site.ctx.arena, site.pool, symbols, prems, g);
}

/// Rewrites the carrier terms of a quantifier-free formula into polynomial normal form over one
/// shared atom table: products expanded, like monomials gathered, each monomial written in a
/// fixed atom order. A term with no product is left as it is (the decision reads it already).
const Normalizer = struct {
    site: *Site,
    symbols: Symbols,
    conv: LinearCombination.Convert,
    ctx: groebner.Ctx,

    fn init(site: *Site, symbols: Symbols) Allocator.Error!?Normalizer {
        const sort = symbols.nat orelse return null;
        if (symbols.add == null or symbols.mul == null or symbols.neg == null or symbols.one == null) return null;
        const ops: polycanon.Ops = .{ .add = symbols.add, .mul = symbols.mul, .zero = symbols.zero, .one = symbols.one, .neg = symbols.neg, .sub = symbols.sub, .succ = null, .prev = null, .sort = sort };
        return .{ .site = site, .symbols = symbols, .conv = .{ .site = site, .ops = ops, .atoms = .empty, .arena = site.ctx.arena }, .ctx = .{ .arena = site.ctx.arena, .nvars = 0 } };
    }

    const NormError = Error || groebner.Error;

    fn formula(self: *Normalizer, f: TermId) NormError!TermId {
        const pool = self.site.pool;
        return switch (pool.get(f)) {
            .pred => |pr| blk: {
                if (!ac.symIs(pr.sym, self.symbols.less_than)) break :blk f;
                const args = pool.args(pr);
                break :blk try pool.addApp(.pred, pr.sym, &.{ try self.term(args[0]), try self.term(args[1]) });
            },
            .eq => |e| if (self.symbols.foreignTerm(pool, e.lhs)) f else try pool.add(.{ .eq = .{ .lhs = try self.term(e.lhs), .rhs = try self.term(e.rhs) } }),
            .not => |inner| try pool.add(.{ .not = try self.formula(inner) }),
            .bin => |b| try pool.add(.{ .bin = .{ .op = b.op, .lhs = try self.formula(b.lhs), .rhs = try self.formula(b.rhs) } }),
            // a binder's body is read as written
            else => f,
        };
    }

    fn term(self: *Normalizer, t: TermId) NormError!TermId {
        if (!self.hasProduct(t)) return t;
        try self.conv.collect(t);
        self.ctx.nvars = self.conv.atoms.items.len;
        const p = try self.conv.poly(&self.ctx, t);
        for (p) |tm| if (tm.c.d != 1 or @abs(tm.c.n) > 64) return t;
        if (p.len == 0) return self.site.pool.addApp(.app, self.symbols.zero orelse return t, &.{});
        return self.conv.toTerm(p, 0);
    }

    /// does `t` multiply two terms neither of which is a numeral?
    fn hasProduct(self: *Normalizer, t: TermId) bool {
        const pool = self.site.pool;
        const node = pool.get(t);
        if (node != .app) return false;
        const args = pool.args(node.app);
        if (ac.symIs(node.app.sym, self.symbols.mul) and args.len == 2) return true;
        for (args) |a| if (self.hasProduct(a)) return true;
        return false;
    }
};
