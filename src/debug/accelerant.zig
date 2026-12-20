//! `2b4m debug accelerant <file> <line>` (or `<file> <theorem> <step-label>`): reprint, as
//! RE-PARSEABLE 2B4M SOURCE, the synthetic theorem an accelerant produced for a step.
//!
//! Every `[using <tactic> …]` step is sugar for a GENERATED synthetic schema that the ordinary
//! demand pipeline proves and the kernel re-checks (`Prove.demandUsing`). That decl is plain
//! `ast` — built by the producer, registered on the process arena, and recorded BY STEP in
//! `Context.synthetic_at`. This module runs the ordinary check (EXACTLY the code that generates
//! the decl — no second producer entry point), finds the decl the selected step produced, and
//! renders it back into the `theorem … proof … qed` form a human would have written, so you can
//! read exactly what was kernel-checked.
//!
//! A step inside a theorem transferred through a model produces one synthetic PER SPACE, so
//! `--model <Name>` (repeatable) selects which one to reprint: the names compose
//! left-to-right, outermost first, matching how the citation nests. With no flag you get the
//! universe-space synthetic — the ordinary un-modelled proof. With no synthetic in the space
//! you asked for, the error LISTS the spaces that step actually produced, since a reader who
//! gets the tower wrong needs to be told what the right one is.
//!
//! The reprint goes through the AST's `render` methods, as `fmt` does, over a `Canvas` that spells
//! the generated tokens from the interner. It is a READABLE reprint, not a byte-for-byte
//! round-trip: the `{hash}`/`{mN}` name mangle is trimmed, `.symbol` identity tokens print their
//! entity's name, and a hygienic `x#N` binder prints as `x` — so two distinct binders CAN print
//! alike in one scope (paste-and-fix, by design).

const std = @import("std");
const Allocator = std.mem.Allocator;

const ast = @import("../ast.zig");
const lexer = @import("../lexer.zig");
const Token = lexer.Token;
const parser = @import("../parser.zig");
const diagnostics = @import("../diagnostics.zig");
const InternPool = @import("../InternPool.zig");
const root = @import("../root.zig");
const Canvas = @import("../Canvas.zig");

pub const Result = struct {
    text: []const u8,
    ok: bool,
};

/// `selector`: a line number (`"15"`) OR a `<theorem> <step-label>` pair.
pub const Selector = union(enum) {
    line: usize,
    step: struct { theorem: []const u8, label: []const u8 },
};

/// Locate the accelerant step `selector` names in the ROOT file, run the ordinary strict check
/// of the whole project (which produces every synthetic), and render the synthetic that step
/// produced. `read_fn`/`std_root` are the same import-resolution hooks `check` uses.
pub fn accelerant(
    io: std.Io,
    arena: Allocator,
    path: []const u8,
    source: []const u8,
    selector: Selector,
    models: []const []const u8,
    read_ctx: ?*anyopaque,
    read_fn: root.ReadFileFn,
    std_root: []const u8,
) Allocator.Error!Result {
    // parse the ROOT file separately for selector resolution (line/label -> the accelerant
    // step's rule-token offset); its AST is what the user is pointing at.
    const psink = try arena.create(diagnostics.Sink);
    psink.* = .init(arena);
    var p: parser.Parser = .init(arena, source, psink);
    const file = try p.parseFile();
    const root_only = [_]diagnostics.FileSrc{.{ .path = path, .source = source }};
    if (psink.list.items.len > 0) return renderDiagnostics(arena, &root_only, psink);

    const target_offset = switch (selector) {
        .line => |ln| lineToStepOffset(source, file, ln) orelse
            return fail(arena, "no proof step on line {d}", .{ln}),
        .step => |s| stepLabelOffset(source, file, s.theorem, s.label) orelse
            return fail(arena, "no step '{s}' in theorem '{s}'", .{ s.label, s.theorem }),
    };

    // the ordinary STRICT check of the project (default Verify → every synthetic is produced
    // by the very code that always produces it). A proof/resolution error surfaces as a
    // diagnostic, rendered against the root path AS GIVEN (the loader canonicalizes it).
    // `.custom`: this command reads through whatever `read_fn` its caller supplied, so the
    // pool loader (which honours it) rather than the ring (which opens paths itself).
    const loaded = try root.loadProject(io, arena, &.{.{ .path = path }}, read_ctx, read_fn, .custom, .{}, std_root);
    const files = try arena.dupe(diagnostics.FileSrc, loaded.files);
    files[@intFromEnum(loaded.root_file)].path = path;
    // DIAGNOSTICS DO NOT SUPPRESS THE REPRINT. A FAILING step is exactly when you most want to
    // read what was generated — the producer already ran and recorded its decl, so the
    // synthetic exists even though the check rejected it. Print the diagnostics AND the
    // synthetic, and keep `ok = false` so the exit status still reports failure. Only when no
    // synthetic was recorded for the selected step do the diagnostics stand alone (the step
    // never reached a producer — a parse error, an unknown name, a selector that missed).
    const had_diagnostics = loaded.sink.list.items.len > 0;

    // a CLEAN `arithmetic … fallback(<thm>)` step was proved by CITING that manual theorem
    // (the certifier chain declined) — there is no accelerant certificate to reprint. Say so,
    // and name it. Only when the check is CLEAN: a fallback that turns out unnecessary is a
    // hard error, and reporting "proved by fallback" for a step the checker rejected would
    // describe a proof that does not exist. With diagnostics present they are the answer, and
    // the reprint below adds the synthetic when one was recorded.
    if (!had_diagnostics) {
        if (fallbackAt(file, target_offset)) |fb|
            return fail(arena, "proof by fallback: this `arithmetic` step is discharged by the manual theorem '{s}' (the certifiers declined), so there is no accelerant synthetic to reprint", .{source[fb.start..fb.end]});
    }

    // the SPACE to read: compose the named models in order, or the universe with no flag.
    const space = switch (try resolveTower(arena, loaded, models)) {
        .ok => |ix| ix,
        .err => |msg| return .{ .text = msg, .ok = false },
    };

    const decl = loaded.context.syntheticAt(loaded.root_file, target_offset, space) orelse {
        // nothing generated for this step: the diagnostics ARE the answer.
        if (had_diagnostics) return renderDiagnostics(arena, files, loaded.sink);
        return missingSpace(arena, loaded, file, source, target_offset, models);
    };
    const text = try renderDecl(arena, loaded.interner, source, decl);
    if (!had_diagnostics) return .{ .text = text, .ok = true };

    const diags = try renderDiagnostics(arena, files, loaded.sink);
    var out: std.Io.Writer.Allocating = .init(arena);
    out.writer.print(
        \\{s}
        \\// THE STEP ABOVE FAILED. The synthetic below is what the producer generated and the
        \\// pipeline rejected — read it to see what was actually checked.
        \\{s}
    , .{ diags.text, text }) catch return error.OutOfMemory;
    return .{ .text = try out.toOwnedSlice(), .ok = false };
}

// --- the reprint --------------------------------------------------------------------------

/// Render a generated declaration as 2b4m source, through the same `render` methods `fmt`
/// uses. A real token in it (one copied from the step) spells from the root `source`.
pub fn renderDecl(arena: Allocator, interner: *const InternPool, source: []const u8, decl: *const ast.Decl) Allocator.Error![]const u8 {
    var out: Canvas = .initGenerated(arena, source, interner);
    try decl.render(&out);
    return out.finish();
}

// --- selector resolution -----------------------------------------------------------------

/// The rule-token offset of the first claim step whose text spans `line` (1-based): a step
/// runs from its label line through its `[by …]` line, so the user may point at the label, the
/// formula, or the justification. Walks every proof in the file; the lowest offset wins.
fn lineToStepOffset(source: []const u8, file: ast.File, line: usize) ?u32 {
    var best: ?u32 = null;
    for (file.decls) |*d| {
        const steps = declSteps(d) orelse continue;
        var it: StepIter = .{};
        var buf: [256]ast.Step = undefined;
        it.start(&buf, steps);
        while (it.next()) |s| {
            if (s.body != .claim) continue;
            const c = s.body.claim;
            const first = offsetLine(source, s.label.start);
            const last = offsetLine(source, c.rule.start);
            if (line >= first and line <= last) {
                if (best == null or c.rule.start < best.?) best = c.rule.start;
            }
        }
    }
    return best;
}

/// The rule-token offset of claim step `label` in the proof named `theorem` (a plain theorem
/// or a proof-carrying schema). A block-opening label has no single tactic → null.
fn stepLabelOffset(source: []const u8, file: ast.File, theorem: []const u8, label: []const u8) ?u32 {
    for (file.decls) |*d| {
        const nm = declName(source, d) orelse continue;
        if (!std.mem.eql(u8, nm, theorem)) continue;
        const steps = declSteps(d) orelse return null;
        var it: StepIter = .{};
        var buf: [256]ast.Step = undefined;
        it.start(&buf, steps);
        while (it.next()) |s| {
            if (!std.mem.eql(u8, stripAt(source[s.label.start..s.label.end]), label)) continue;
            return if (s.body == .claim) s.body.claim.rule.start else null;
        }
        return null;
    }
    return null;
}

/// The `fallback(<thm>)` token of the claim step whose rule token sits at `offset`, if any.
fn fallbackAt(file: ast.File, offset: u32) ?Token {
    for (file.decls) |*d| {
        const steps = declSteps(d) orelse continue;
        var it: StepIter = .{};
        var buf: [256]ast.Step = undefined;
        it.start(&buf, steps);
        while (it.next()) |s| {
            if (s.body == .claim and s.body.claim.rule.start == offset) return s.body.claim.fallback;
        }
    }
    return null;
}

/// Pre-order iteration over a proof's steps, descending into every block (assume/fix/unpack/
/// case arms). An explicit LIFO in a fixed buffer (no recursion, no allocation): a block's
/// children are pushed reversed so they pop front-to-back right after their parent. Proof
/// nesting is shallow; the buffer bounds the pending (unvisited) siblings, not the depth.
const StepIter = struct {
    buf: []ast.Step = &.{},
    len: usize = 0,

    fn start(self: *StepIter, buf: []ast.Step, steps: []const ast.Step) void {
        self.buf = buf;
        self.len = 0;
        self.pushReversed(steps);
    }

    fn pushReversed(self: *StepIter, steps: []const ast.Step) void {
        var i: usize = steps.len;
        while (i > 0) {
            i -= 1;
            if (self.len == self.buf.len) return; // pathological breadth: stop descending
            self.buf[self.len] = steps[i];
            self.len += 1;
        }
    }

    fn next(self: *StepIter) ?ast.Step {
        if (self.len == 0) return null;
        self.len -= 1;
        const s = self.buf[self.len];
        switch (s.body) {
            .claim => {},
            .assume => |b| self.pushReversed(b.steps),
            .fix => |b| self.pushReversed(b.steps),
            .unpack => |b| self.pushReversed(b.steps),
            .case => |b| {
                var i: usize = b.arms.len;
                while (i > 0) {
                    i -= 1;
                    self.pushReversed(b.arms[i].steps);
                }
            },
        }
        return s;
    }
};

fn declSteps(d: *const ast.Decl) ?[]const ast.Step {
    return switch (d.*) {
        .theorem => |t| switch (t) {
            .local => |l| l.steps,
            .alias => null,
        },
        else => null,
    };
}

fn declName(source: []const u8, d: *const ast.Decl) ?[]const u8 {
    return switch (d.*) {
        .theorem => |t| switch (t) {
            .local => |l| source[l.fact.name.start..l.fact.name.end],
            .alias => null,
        },
        else => null,
    };
}

fn stripAt(s: []const u8) []const u8 {
    return if (s.len > 0 and s[0] == '@') s[1..] else s;
}

fn offsetLine(source: []const u8, offset: u32) usize {
    var line: usize = 1;
    for (source[0..@min(offset, source.len)]) |ch| {
        if (ch == '\n') line += 1;
    }
    return line;
}

fn renderDiagnostics(arena: Allocator, files: []const diagnostics.FileSrc, sink: *diagnostics.Sink) Allocator.Error!Result {
    var out: std.Io.Writer.Allocating = .init(arena);
    sink.render(&out.writer, files) catch return error.OutOfMemory;
    return .{ .text = try out.toOwnedSlice(), .ok = false };
}

/// The composed space for a `--model A --model B …` tower, or a rendered error.
///
/// `model` is a FULL OVERLAY over the universe, not a scoped rename, so a tower is composed
/// with `composeModel` (which interns structurally — the same composition is the same model)
/// and NOT by renaming in sequence. Order is left-to-right, outermost first, matching how the
/// citation nests: `--model A --model B` is A's overlay applied over B's result, which is what
/// `Prove` builds when a proof already under A cites through B.
fn resolveTower(arena: Allocator, loaded: root.LoadedProject, models: []const []const u8) Allocator.Error!union(enum) {
    ok: InternPool.Index,
    err: []const u8,
} {
    if (models.len == 0) return .{ .ok = .universe };

    const root_path = loaded.files[@intFromEnum(loaded.root_file)].path;
    const file_ix = loaded.context.fileIndex(root_path) catch return error.OutOfMemory;
    const ns = loaded.interner.namespace(.universe, file_ix) catch return error.OutOfMemory;

    // compose LEFT TO RIGHT: `--model A --model B` is A ∘ B, A the ambient model and B the one
    // cited under it, which is what `Prove` builds. The accumulated composite is always the
    // OUTER of the next step — a composed model is complete as an outer, not as an inner
    // (`InternPool.composeModelWith`).
    var space: InternPool.Index = .universe;
    for (models) |name| {
        const name_id = loaded.interner.internString(name) catch return error.OutOfMemory;
        const st = loaded.context.idents.lookup(loaded.context.io, .{ .namespace = ns, .name = name_id }) orelse
            return .{ .err = try std.fmt.allocPrint(arena, "error: no model '{s}' in this file\n", .{name}) };
        const ix = switch (st) {
            .done => |d| d.index,
            .in_flight => return .{ .err = try std.fmt.allocPrint(arena, "error: '{s}' did not finish resolving\n", .{name}) },
        };
        if (loaded.interner.keyOf(ix) != .model)
            return .{ .err = try std.fmt.allocPrint(arena, "error: '{s}' is not a model\n", .{name}) };
        // the first flag IS the space; each further one is cited UNDER it. Composing with the
        // universe is not the identity here — `composeModel` reads `inner` as a model — so the
        // first iteration must take `ix` directly.
        space = if (space == .universe)
            ix
        else
            loaded.context.composeModel(space, ix) catch return error.OutOfMemory;
    }
    return .{ .ok = space };
}

/// No synthetic in the space asked for. Name the spaces the step DID produce, because a
/// reader who guessed the tower wrong cannot otherwise discover the right one — and a step
/// reached only under a model has no universe-space synthetic at all, which is the common
/// way to land here with no flag.
fn missingSpace(
    arena: Allocator,
    loaded: root.LoadedProject,
    file: ast.File,
    source: []const u8,
    offset: u32,
    models: []const []const u8,
) Allocator.Error!Result {
    const spaces = try loaded.context.syntheticSpacesAt(arena, loaded.root_file, offset);
    if (spaces.len == 0)
        return fail(arena, "no accelerant produced a theorem there (is it a `[using <tactic> …]` step?)", .{});

    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    if (models.len == 0) {
        w.writeAll("error: that step produced no synthetic in the universe space") catch return error.OutOfMemory;
    } else {
        w.print("error: that step produced no synthetic in the space", .{}) catch return error.OutOfMemory;
        for (models) |m| w.print(" {s}", .{m}) catch return error.OutOfMemory;
    }
    w.writeAll(" — it produced:\n") catch return error.OutOfMemory;
    for (spaces) |sp| {
        const label = if (sp.model == .universe or sp.model == InternPool.Index.none)
            "the universe space (no --model)"
        else
            try modelLabel(arena, loaded, file, source, sp.model);
        w.print("  {s}\n", .{label}) catch return error.OutOfMemory;
    }
    return .{ .text = try out.toOwnedSlice(), .ok = false };
}

/// A model Index as a `--model` argument the user can retype.
///
/// A model is an UNNAMED InternPool kind — `nameOf` is `unreachable` on it, because the name
/// lives in `IdentKV` under the namespace that declared it, not on the entity. So recover it
/// the way it was bound: walk the root file's `model` declarations and match by Index. A
/// COMPOSED model was never declared under any one name and so matches nothing; say that
/// rather than inventing a name the user cannot pass back.
fn modelLabel(
    arena: Allocator,
    loaded: root.LoadedProject,
    file: ast.File,
    source: []const u8,
    ix: InternPool.Index,
) Allocator.Error![]const u8 {
    const root_path = loaded.files[@intFromEnum(loaded.root_file)].path;
    const file_ix = loaded.context.fileIndex(root_path) catch return error.OutOfMemory;
    const ns = loaded.interner.namespace(.universe, file_ix) catch return error.OutOfMemory;
    for (file.decls) |d| {
        const m = switch (d) {
            .model => |m| m,
            else => continue,
        };
        const name = source[m.name.start..m.name.end];
        const name_id = loaded.interner.internString(name) catch return error.OutOfMemory;
        const st = loaded.context.idents.lookup(loaded.context.io, .{ .namespace = ns, .name = name_id }) orelse continue;
        const declared = switch (st) {
            .done => |dd| dd.index,
            .in_flight => continue,
        };
        if (declared == ix) return try std.fmt.allocPrint(arena, "--model {s}", .{name});
    }
    return "a COMPOSED space (name its layers with repeated --model, outermost first)";
}

fn fail(arena: Allocator, comptime fmt: []const u8, args: anytype) Allocator.Error!Result {
    const msg = try std.fmt.allocPrint(arena, "error: " ++ fmt ++ "\n", args);
    return .{ .text = msg, .ok = false };
}

// --- tests -------------------------------------------------------------------------------

const testing = std.testing;

const test_source =
    \\sort Nat
    \\const ZERO: Nat
    \\oper succ(n: Nat) => Nat
    \\oper add(a: Nat, b: Nat) => Nat
    \\pred even(n: Nat)
    \\axiom addZeroLeft: forall b: Nat; add(ZERO, b) = b
    \\theorem shape(prop(Nat), k: Nat): forall x, y: Nat; (even(x) and (not even(y))) -> add(x, y) != ZERO -> exists z: Nat; add(z, z) = x
    \\proof
    \\  @generalize |
    \\    fix x: Nat {
    \\      @given |
    \\        assume even(x) or (even(x) -> even(x)) {
    \\          @restated |
    \\            even(x) or (even(x) -> even(x))
    \\            [by hypothesis given]
    \\          @split |
    \\            even(x)
    \\            case restated {
    \\              @left |
    \\                assume even(x) {
    \\                  @l1 |
    \\                    even(x)
    \\                    [by hypothesis left]
    \\                }
    \\              @right |
    \\                assume even(x) -> even(x) {
    \\                  @r1 |
    \\                    even(x)
    \\                    [using arithmetic(peano) fallback(addZeroLeft) restated]
    \\                }
    \\            }
    \\          @inst |
    \\            forall b: Nat; add(ZERO, b) = b
    \\            [using instantiation addZeroLeft(fun n: Nat => even(n), succ(ZERO))]
    \\          @spec |
    \\            add(ZERO, ZERO) = ZERO
    \\            [using specialize addZeroLeft(ZERO)]
    \\          @elim |
    \\            add(ZERO, ZERO) = ZERO
    \\            [by apply_at(ZERO) inst]
    \\        }
    \\    }
    \\qed
    \\
;

fn parseTest(arena: Allocator, source: []const u8) !ast.File {
    const sink = try arena.create(diagnostics.Sink);
    sink.* = .init(arena);
    var p: parser.Parser = .init(arena, source, sink);
    const file = try p.parseFile();
    try testing.expectEqual(@as(usize, 0), sink.list.items.len);
    return file;
}

test "renderDecl: the reprint RE-PARSES to the same tree (render ∘ parse is idempotent) and keeps every construct" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var interner = try InternPool.init(arena);
    const file = try parseTest(arena, test_source);
    const decl = &file.decls[file.decls.len - 1];
    const once = try renderDecl(arena, &interner, test_source, decl);
    // the reprint parses clean and renders IDENTICALLY (a fixed point = no information lost
    // in either direction: precedence, parens, blocks, case arms, every justification shape).
    const again = try parseTest(arena, once);
    const twice = try renderDecl(arena, &interner, once, &again.decls[again.decls.len - 1]);
    try testing.expectEqualStrings(once, twice);
    // spot-check the shapes that need care.
    try testing.expect(std.mem.indexOf(u8, once, "theorem shape(prop(Nat), k: Nat):\n  forall x, y: Nat; (even(x) and (not even(y))) -> add(x, y) != ZERO -> exists z: Nat; add(z, z) = x\n") != null);
    try testing.expect(std.mem.indexOf(u8, once, "assume even(x) or (even(x) -> even(x)) {") != null);
    try testing.expect(std.mem.indexOf(u8, once, "case restated {") != null);
    try testing.expect(std.mem.indexOf(u8, once, "[using arithmetic(peano) fallback(addZeroLeft) restated]") != null);
    try testing.expect(std.mem.indexOf(u8, once, "[using instantiation addZeroLeft(fun n: Nat => even(n), succ(ZERO))]") != null);
    try testing.expect(std.mem.indexOf(u8, once, "[using specialize addZeroLeft(ZERO)]") != null);
    try testing.expect(std.mem.indexOf(u8, once, "[by apply_at(ZERO) inst]") != null);
}

test "selector: a line inside a nested block resolves to that step's rule token; a label inside fix/assume/case resolves; a block label does not" {
    var arena_state: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const file = try parseTest(arena, test_source);
    // `@elim |` is the label line of the last claim; its rule token is on the line after next.
    const elim_label_line = offsetLine(test_source, @intCast(std.mem.indexOf(u8, test_source, "@elim |").?));
    const rule_off: u32 = @intCast(std.mem.indexOf(u8, test_source, "apply_at(ZERO) inst").?);
    try testing.expectEqual(rule_off, lineToStepOffset(test_source, file, elim_label_line).?);
    try testing.expectEqual(rule_off, lineToStepOffset(test_source, file, elim_label_line + 2).?);
    try testing.expectEqual(rule_off, stepLabelOffset(test_source, file, "shape", "elim").?);
    // a case-arm step, by label.
    const r1_off: u32 = @intCast(std.mem.indexOf(u8, test_source, "arithmetic(peano)").?);
    try testing.expectEqual(r1_off, stepLabelOffset(test_source, file, "shape", "r1").?);
    // a block-opening label has no single tactic; an unknown theorem/label is a miss.
    try testing.expect(stepLabelOffset(test_source, file, "shape", "given") == null);
    try testing.expect(stepLabelOffset(test_source, file, "nope", "elim") == null);
    try testing.expect(lineToStepOffset(test_source, file, 1) == null);
    // the fallback token of the r1 step, and none on a plain step.
    const fb = fallbackAt(file, r1_off).?;
    try testing.expectEqualStrings("addZeroLeft", test_source[fb.start..fb.end]);
    try testing.expect(fallbackAt(file, rule_off) == null);
}
