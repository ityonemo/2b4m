//! 2b4m CLI: `2b4m check <file.b4m>`.

const std = @import("std");
const Io = std.Io;
const b4m = @import("b4m");

// User program, not a library: io lives in a global for convenience.
pub var io: Io = undefined;

fn fail(comptime fmt: []const u8, args: anytype) u8 {
    var buf: [512]u8 = undefined;
    var fw: Io.File.Writer = .init(.stderr(), io, &buf);
    const err = &fw.interface;
    err.print(fmt, args) catch {};
    err.flush() catch {};
    return 1;
}

/// `2b4m fmt [--check] <file>`: whitespace/indentation normalizer.
/// In place by default; --check reports (exit 1) instead of rewriting.
fn fmtCommand(arena: std.mem.Allocator, rest: []const [:0]const u8) !u8 {
    var check_only = false;
    var path: ?[]const u8 = null;
    for (rest) |arg| {
        if (std.mem.eql(u8, arg, "--check")) {
            check_only = true;
        } else if (path == null) {
            path = arg;
        } else {
            return fail("usage: 2b4m fmt [--check] <file.b4m|.md>\n", .{});
        }
    }
    const p = path orelse return fail("usage: 2b4m fmt [--check] <file.b4m|.md>\n", .{});

    const source = Io.Dir.cwd().readFileAlloc(io, p, arena, .limited(64 << 20)) catch |e| switch (e) {
        error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{p}),
        else => return fail("error: cannot open '{s}': {t}\n", .{ p, e }),
    };
    // A `.md` is a literate document: reformat only the ```2b4m blocks, leaving
    // prose verbatim. A `.b4m` is formatted whole.
    const result = if (std.mem.endsWith(u8, p, ".md"))
        try b4m.literate.checkLiterate(arena, source)
    else
        try b4m.fmt.check(arena, source);
    // Braces that do not balance are a hard error in BOTH modes: fmt decides
    // indentation from nesting depth, so it cannot format what it cannot nest.
    // Rewriting the file would be worse than refusing — `check` diagnoses the
    // same file properly, so point there.
    if (result.diagnostic) |d| {
        return fail("{s}:{s}\n", .{ p, d.message });
    }
    const formatted = result.text;
    if (std.mem.eql(u8, source, formatted)) return 0;
    if (check_only) {
        return fail("{s}: not formatted\n", .{p});
    }
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = p, .data = formatted });
    return 0;
}

/// `2b4m lint <file>`: convention checks (binder order, later casing/labels).
/// Reports violations with locations; exit 1 if any (or a parse error). Reads
/// `.md` through the literate extractor and tells the linter the input was
/// literate so source-mirroring rules stay suspended.
fn lintCommand(arena: std.mem.Allocator, rest: []const [:0]const u8) !u8 {
    var path: ?[]const u8 = null;
    for (rest) |arg| {
        if (path == null) path = arg else return fail("usage: 2b4m lint <file.b4m|.md>\n", .{});
    }
    const p = path orelse return fail("usage: 2b4m lint <file.b4m|.md>\n", .{});
    const is_literate = std.mem.endsWith(u8, p, ".md");
    const source = readSource(arena, p) catch |e| switch (e) {
        error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{p}),
        else => return fail("error: cannot open '{s}': {t}\n", .{ p, e }),
    };
    const result = try b4m.lint.lint(arena, p, source, is_literate);
    return emitQuery(result.text, result.ok);
}

/// `2b4m debug accelerant <file> <line>` | `<file> <theorem> <step-label>`: reprint the
/// synthetic theorem the named accelerant step produced, as re-parseable 2b4m source. Reads
/// `.md` through the literate extractor.
/// `2b4m index <file.b4m>` — print the file's HEADER (every line before the first
/// `theorem`/`lemma`/`model`), trailing newline stripped. `.b4m` only: a literate `.md`
/// has no enforced header and its extraction is blank-padded. See src/index.zig.
fn indexCommand(arena: std.mem.Allocator, rest: []const [:0]const u8) !u8 {
    const usage = "usage: 2b4m index <file.b4m>\n";
    var path: ?[]const u8 = null;
    for (rest) |arg| {
        if (path == null) path = arg else return fail(usage, .{});
    }
    const p = path orelse return fail(usage, .{});
    if (std.mem.endsWith(u8, p, ".md")) {
        return fail("error: index takes a .b4m file; '{s}' is a literate document, whose prose drives its declaration order\n", .{p});
    }
    const source = readSource(arena, p) catch |e| switch (e) {
        error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{p}),
        else => return fail("error: cannot open '{s}': {t}\n", .{ p, e }),
    };
    const head = b4m.index.header(source);
    var buf: [4096]u8 = undefined;
    var fw: Io.File.Writer = .init(.stdout(), io, &buf);
    const w = &fw.interface;
    try w.writeAll(head);
    if (head.len != 0) try w.writeByte('\n');
    try w.flush();
    return 0;
}

const edit_usage =
    "usage: 2b4m edit rename <file> <old> <new>\n" ++
    "       2b4m edit prune <file>\n" ++
    "       2b4m edit replace <file>                              # `<old>\\n@@@\\n<new>` on stdin\n" ++
    "       2b4m edit insert-step <file> <theorem> <before-label> # step body on stdin\n" ++
    "       2b4m edit insert-block <file> <theorem> <before-label> [--closer <label>]\n" ++
    "       2b4m edit new-fact <file> [before-name] [--after <ident>]  # theorem/lemma/axiom/hole/model on stdin\n" ++
    "       2b4m edit delete-step <file> <theorem> <label>       # refuses a step anything cites\n" ++
    "       2b4m edit delete-lemma <file> <name>                 # lemmas only; refuses if cited\n" ++
    "       2b4m edit export <file> <name>                       # -> theorem + intheory (no check)\n" ++
    "       2b4m edit local <file> <name>                        # -> lemma, drop intheory (no check)\n" ++
    "       2b4m edit exercise <file> <name>                     # -> exercise, drop intheory (no check)\n" ++
    "       2b4m edit move <from> <name> <to>                    # relocate, rewriting citations\n" ++
    "  flags: --dry-run (print, write nothing) | --into <path> | --revert / --norevert\n" ++
    "         --closer <label> (insert-block) | --after <ident> (new-fact)\n";

/// `2b4m edit <op>` — STRUCTURAL edits, each gated by a `check` of the result.
///
/// The gate is the point. An edit that breaks the file is REVERTED by default for
/// the three operations that transform existing text (`rename`, `prune`,
/// `replace`), because a broken result there is never what was wanted. The three
/// GENERATIVE operations (`insert-step`, `insert-block`, `new-theorem`) default to
/// `--norevert`: the inserted step is usually the thing being worked out, so a
/// failing check is information to read, not a reason to throw the work away.
/// `--revert` / `--norevert` override either default.
fn editCommand(arena: std.mem.Allocator, std_root: []const u8, rest: []const [:0]const u8) !u8 {
    if (rest.len == 0) return fail("{s}", .{edit_usage});

    const Op = enum { rename, prune, replace, @"insert-step", @"insert-block", @"new-fact", @"delete-step", @"delete-lemma", @"export", local, exercise, move };
    const op = std.meta.stringToEnum(Op, rest[0]) orelse
        return fail("error: unknown edit operation '{s}'\n{s}", .{ rest[0], edit_usage });

    var positional: std.ArrayList([]const u8) = .empty;
    var dry_run = false;
    var into: ?[]const u8 = null;
    var closer: ?[]const u8 = null;
    var after: ?[]const u8 = null;
    // generative operations keep a failing edit; transforming ones revert it
    // THREE policies, not two. `rename`/`prune`/`replace` treat the check as a
    // GATE: a broken result is never what was wanted. The generative operations and
    // `delete-step` treat it as INFORMATION — you expect it may not check, and what
    // depended on the thing you changed IS the answer, so reverting discards it.
    // `export`/`local` run NO CHECK at all (see `checks_result` below).
    var revert = switch (op) {
        .rename, .prune, .replace => true,
        .@"insert-step", .@"insert-block", .@"new-fact", .@"delete-step", .@"delete-lemma" => false,
        .@"export", .local, .exercise => false,
        // `move` runs its own two-file path below and reverts BOTH on failure
        .move => true,
    };
    var i: usize = 1;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (std.mem.eql(u8, arg, "--dry-run")) {
            dry_run = true;
        } else if (std.mem.eql(u8, arg, "--revert")) {
            revert = true;
        } else if (std.mem.eql(u8, arg, "--norevert")) {
            revert = false;
        } else if (std.mem.eql(u8, arg, "--into")) {
            if (i + 1 >= rest.len) return fail("error: --into needs a path\n", .{});
            i += 1;
            into = rest[i];
        } else if (std.mem.eql(u8, arg, "--closer")) {
            if (i + 1 >= rest.len) return fail("error: --closer needs a step label\n", .{});
            i += 1;
            closer = rest[i];
        } else if (std.mem.eql(u8, arg, "--after")) {
            if (i + 1 >= rest.len) return fail("error: --after needs an identifier\n", .{});
            i += 1;
            after = rest[i];
        } else if (std.mem.startsWith(u8, arg, "--")) {
            return fail("error: unknown flag '{s}'\n{s}", .{ arg, edit_usage });
        } else {
            try positional.append(arena, arg);
        }
    }
    if (closer != null and op != .@"insert-block") {
        return fail("error: --closer applies to insert-block\n", .{});
    }
    if (after != null and op != .@"new-fact") {
        return fail("error: --after applies to new-fact\n", .{});
    }
    // a move writes TWO files, so redirecting one of them is meaningless.
    if (into != null and op == .move) {
        return fail("error: --into cannot apply to a move: it writes two files (use --dry-run to inspect both)\n", .{});
    }

    const want: usize = switch (op) {
        .rename => 3,
        .prune, .replace => 1,
        .@"insert-step", .@"insert-block", .@"delete-step" => 3,
        .@"new-fact" => 1,
        .@"export", .local, .exercise, .@"delete-lemma" => 2,
        .move => 3,
    };
    const max: usize = if (op == .@"new-fact") 2 else want;
    if (positional.items.len < want or positional.items.len > max) return fail("{s}", .{edit_usage});

    const path = positional.items[0];
    // `edit` rewrites SOURCE TEXT, so it reads the file raw — a literate `.md`'s
    // offsets would be the masked extraction's, not the file's.
    if (std.mem.endsWith(u8, path, ".md")) {
        return fail("error: edit takes a .b4m file; '{s}' is a literate document, whose 2b4m lives inside prose\n", .{path});
    }
    const source = readFile(arena, path) catch |e| switch (e) {
        error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
        else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
    };

    // MOVE is the one operation over two files, so it runs its own path: read the
    // destination too, transform both, write both, and check both.
    if (op == .move) {
        const to_path = positional.items[2];
        if (std.mem.endsWith(u8, to_path, ".md")) {
            return fail("error: edit takes a .b4m file; '{s}' is a literate document\n", .{to_path});
        }
        const to_source = readFile(arena, to_path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{to_path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ to_path, e }),
        };
        const mv = try b4m.edit.move(arena, source, path, positional.items[1], to_source, to_path);
        var mbuf: [4096]u8 = undefined;
        if (!mv.ok) {
            var mfw: Io.File.Writer = .init(.stderr(), io, &mbuf);
            try mfw.interface.writeAll(mv.text);
            try mfw.interface.flush();
            return 1;
        }
        if (dry_run) {
            var mfw: Io.File.Writer = .init(.stdout(), io, &mbuf);
            try mfw.interface.writeAll(mv.text);
            try mfw.interface.print("--- source ({s}) (--dry-run: nothing written) ---\n", .{path});
            try mfw.interface.writeAll(mv.source.?);
            try mfw.interface.print("--- destination ({s}) (--dry-run: nothing written) ---\n", .{to_path});
            try mfw.interface.writeAll(mv.destination.?);
            try mfw.interface.flush();
            return 0;
        }
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = mv.source.? });
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = to_path, .data = mv.destination.? });
        // CHECK BOTH, and revert BOTH on failure — the only operation where a
        // partial revert would leave the corpus inconsistent.
        var mverify: b4m.Verify = .{};
        mverify.trusted = b4m.Verify.Word.all();
        const mroots: []const b4m.Context.Root = &.{ .{ .path = path }, .{ .path = to_path } };
        const mchecked = b4m.checkProject(io, arena, mroots, null, readRaw, .filesystem, mverify, std_root, false, false) catch null;
        const mok = if (mchecked) |c| c.ok() else false;
        var mfw: Io.File.Writer = .init(if (mok) .stdout() else .stderr(), io, &mbuf);
        const mw = &mfw.interface;
        try mw.writeAll(mv.text);
        if (mok) {
            try mw.print("check --fast: OK ({s}, {s}) — structure holds; plain `2b4m check` is the finish line\n", .{ path, to_path });
            try mw.flush();
            return 0;
        }
        if (mchecked) |c| try c.sink.render(mw, c.files);
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = source });
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = to_path, .data = to_source });
        try mw.print("reverted BOTH {s} and {s} — the move broke the check\n", .{ path, to_path });
        try mw.flush();
        return 1;
    }

    // the generative operations take their body on stdin
    const stdin: []const u8 = switch (op) {
        .replace, .@"insert-step", .@"insert-block", .@"new-fact" => try readStdIn(arena),
        else => "",
    };

    const result = switch (op) {
        .rename => try b4m.edit.rename(arena, source, positional.items[1], positional.items[2]),
        .prune => try b4m.edit.prune(arena, source),
        .replace => try b4m.edit.replace(arena, source, stdin),
        .@"insert-step" => try b4m.edit.insertStep(arena, source, positional.items[1], positional.items[2], stdin),
        .@"insert-block" => try b4m.edit.insertBlock(arena, source, positional.items[1], positional.items[2], stdin, closer),
        .@"new-fact" => try b4m.edit.newFact(arena, source, stdin, if (positional.items.len == 2) positional.items[1] else null, after),
        .@"delete-step" => try b4m.edit.deleteStep(arena, source, positional.items[1], positional.items[2]),
        .@"delete-lemma" => try b4m.edit.deleteLemma(arena, source, positional.items[1]),
        .@"export" => try b4m.edit.exportFact(arena, source, positional.items[1]),
        .local => try b4m.edit.localizeFact(arena, source, positional.items[1]),
        .exercise => try b4m.edit.exerciseFact(arena, source, positional.items[1]),
        // handled above, on its own two-file path
        .move => unreachable,
    };

    // `export`/`local` are mechanical declaration edits whose consequences a
    // per-file check cannot see: exporting only widens visibility (nothing that
    // checked can stop checking), and localizing breaks a library only through
    // `check --library` rejecting a now-unreachable axiom — which a passing
    // `--fast` run would hide behind a green line. So they skip the check and say
    // so in their own report.
    const checks_result = switch (op) {
        .@"export", .local, .exercise => false,
        else => true,
    };

    var buf: [4096]u8 = undefined;
    if (!result.ok) {
        var fw: Io.File.Writer = .init(.stderr(), io, &buf);
        try fw.interface.writeAll(result.text);
        try fw.interface.flush();
        return 1;
    }
    const edited = result.source orelse {
        // nothing to do (an empty prune) — report it and exit clean
        var fw: Io.File.Writer = .init(.stdout(), io, &buf);
        try fw.interface.writeAll(result.text);
        try fw.interface.flush();
        return 0;
    };

    if (dry_run) {
        var fw: Io.File.Writer = .init(.stdout(), io, &buf);
        try fw.interface.writeAll(result.text);
        try fw.interface.writeAll("--- result (--dry-run: nothing written) ---\n");
        try fw.interface.writeAll(edited);
        try fw.interface.flush();
        return 0;
    }

    const target = into orelse path;
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = target, .data = edited });

    // the no-check operations stop here: write, report (their own text already
    // explains why no check ran), exit clean.
    if (!checks_result) {
        var nbuf: [4096]u8 = undefined;
        var nfw: Io.File.Writer = .init(.stdout(), io, &nbuf);
        try nfw.interface.writeAll(result.text);
        try nfw.interface.print("wrote {s}\n", .{target});
        try nfw.interface.flush();
        return 0;
    }

    // THE GATE: check the result. `--into /dev/null` means the check cannot run
    // on the written file, so it runs on the ORIGINAL path's new content only
    // when that is where we wrote.
    const check_path = target;
    var verify: b4m.Verify = .{};
    // THE GATE IS `--fast` for every operation but `prune`, deliberately: this runs on every
    // edit, so it has to be cheap enough not to be skipped. What that buys is the structural
    // guarantee — the steps compose, the blocks discharge, the references resolve — which is
    // exactly the class of damage a structural edit does. It does NOT drill into
    // certificates, so a `check: OK` here is not a finished proof; the report says so, and
    // plain `2b4m check` remains the finish line.
    //
    // `prune` IS THE EXCEPTION: it removes NAMES, and an accelerant's generated proof cites
    // some names that no source token spells — so a `--fast` run, which never generates that
    // proof, passes a prune that broke the file. Its gate is STRICT, and WITHIN THE FILE
    // (`within_roots`): every certificate in the file is built, while a citation into another
    // file is taken at its statement, since removing an alias here cannot break a proof there.
    const strict_gate = op == .prune;
    if (strict_gate) verify.within_roots = true else verify.trusted = b4m.Verify.Word.all();
    const roots: []const b4m.Context.Root = &.{.{ .path = check_path }};
    var checked = b4m.checkProject(io, arena, roots, null, readRaw, .filesystem, verify, std_root, false, false) catch null;
    var check_ok = if (checked) |c| c.ok() else false;
    var report_text = result.text;

    // PRUNE'S RETRY: only a `fact` alias can be cited by a generated proof, so when the full
    // prune breaks the strict check, prune again keeping every `fact` alias. One extra check,
    // and the dead aliases of every other kind still go.
    if (!check_ok and op == .prune) {
        const retry = try b4m.edit.pruneWith(arena, source, .{ .keep_facts = true });
        const retry_source = retry.source orelse source;
        if (retry.ok and !std.mem.eql(u8, retry_source, edited)) {
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = target, .data = retry_source });
            const rechecked = b4m.checkProject(io, arena, roots, null, readRaw, .filesystem, verify, std_root, false, false) catch null;
            if (if (rechecked) |c| c.ok() else false) {
                checked = rechecked;
                check_ok = true;
                report_text = retry.text;
            } else {
                // the facts were not the problem; report the full prune's failure
                try Io.Dir.cwd().writeFile(io, .{ .sub_path = target, .data = edited });
            }
        }
    }

    var fw: Io.File.Writer = .init(if (check_ok) .stdout() else .stderr(), io, &buf);
    const w = &fw.interface;
    try w.writeAll(report_text);
    if (check_ok) {
        if (strict_gate) {
            try w.print("check (strict, within the file): OK ({s})\n", .{target});
        } else {
            try w.print("check --fast: OK ({s}) — structure holds; plain `2b4m check` is the finish line\n", .{target});
        }
        try w.flush();
        return 0;
    }
    if (checked) |c| {
        try c.sink.render(w, c.files);
    } else {
        try w.writeAll("error: the edited file could not be checked\n");
    }
    if (revert) {
        // In place: restore the original bytes. To `--into` a separate path:
        // DELETE it. Writing the unedited original there would leave a file that
        // never existed, reading as a copy of the subject rather than as "this
        // edit was rejected".
        if (into == null) {
            try Io.Dir.cwd().writeFile(io, .{ .sub_path = target, .data = source });
            try w.print("reverted {s} — the edit broke the check (pass --norevert to keep it)\n", .{target});
        } else {
            Io.Dir.cwd().deleteFile(io, target) catch {};
            try w.print("reverted: discarded {s} — the edit broke the check (pass --norevert to keep it)\n", .{target});
        }
    } else {
        try w.print("kept {s} despite the failing check (--norevert; pass --revert to undo)\n", .{target});
    }
    try w.flush();
    return 1;
}

/// Read all of stdin — the body of a generative `edit` operation.
fn readStdIn(arena: std.mem.Allocator) ![]const u8 {
    var buf: [4096]u8 = undefined;
    var fr: Io.File.Reader = .init(.stdin(), io, &buf);
    var out: std.Io.Writer.Allocating = .init(arena);
    _ = fr.interface.streamRemaining(&out.writer) catch {};
    return out.toOwnedSlice();
}

const debug_usage =
    "usage: 2b4m debug accelerant <file> <line> [--model <Name>]…\n" ++
    "       2b4m debug accelerant <file> <theorem> <step-label> [--model <Name>]…\n" ++
    "       2b4m debug taint <file> [theorem]\n" ++
    "       2b4m debug model <file> [Name]\n";

/// `2b4m debug <op>` — proof-machinery introspection.
///   accelerant — reprint the synthetic theorem an accelerated step produced.
///   taint      — per proof, every accelerated step at its file:line:col.
///   model      — a model's mapping surface, and what it leaves unmapped.
fn debugCommand(arena: std.mem.Allocator, std_root: []const u8, rest: []const [:0]const u8) !u8 {
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "accelerant")) {
        // `--model <Name>` is repeatable and composes a tower; split it off so the
        // positional selector keeps its existing 1-or-2 argument shape.
        var positional: std.ArrayList([:0]const u8) = .empty;
        var models: std.ArrayList([]const u8) = .empty;
        var i: usize = 1;
        while (i < rest.len) : (i += 1) {
            if (std.mem.eql(u8, rest[i], "--model")) {
                if (i + 1 >= rest.len) return fail("error: --model needs a model name\n", .{});
                i += 1;
                try models.append(arena, rest[i]);
            } else if (std.mem.startsWith(u8, rest[i], "--model=")) {
                try models.append(arena, rest[i]["--model=".len..]);
            } else {
                try positional.append(arena, rest[i]);
            }
        }
        const pos = positional.items;
        if (pos.len < 2) return fail(debug_usage, .{});
        const p = pos[0];
        const selector: b4m.debug.accelerant.Selector = if (pos.len == 2)
            (if (std.fmt.parseInt(usize, pos[1], 10)) |ln| .{ .line = ln } else |_| return fail(debug_usage, .{}))
        else if (pos.len == 3)
            .{ .step = .{ .theorem = pos[1], .label = pos[2] } }
        else
            return fail(debug_usage, .{});
        const source = readSource(arena, p) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{p}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ p, e }),
        };
        const result = try b4m.debug.accelerant.accelerant(io, arena, p, source, selector, models.items, null, readRaw, std_root);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "taint")) {
        if (rest.len < 2 or rest.len > 3) return fail(debug_usage, .{});
        const path = rest[1];
        const thm: ?[]const u8 = if (rest.len == 3) rest[2] else null;
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.debug.taint.taint(arena, path, source, thm);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "model")) {
        if (rest.len < 2 or rest.len > 3) return fail(debug_usage, .{});
        const path = rest[1];
        const name: ?[]const u8 = if (rest.len == 3) rest[2] else null;
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.debug.model.model(arena, path, source, name, null, queryReadFile, std_root);
        return emitQuery(result.text, result.ok);
    }
    return fail(debug_usage, .{});
}

const query_usage =
    "usage: 2b4m query outline <file.b4m> [theorem]\n" ++
    "       2b4m query claims <file.b4m> [theorem]\n" ++
    "       2b4m query theorem <file.b4m> <theorem> [--sig]\n" ++
    "       2b4m query whereis <file.b4m> <identifier>\n" ++
    "       2b4m query search <file.b4m|dir> <query>\n" ++
    "       2b4m query uses <file.b4m> [theorem]\n" ++
    "       2b4m query cites <file.b4m[:theorem] | dir> [scope-dir]\n" ++
    "       2b4m query instance <file.b4m> <hash> [theorem]\n";

/// Print a query op's result (stdout when ok, stderr otherwise) and map to an
/// exit code.
fn emitQuery(text: []const u8, ok: bool) !u8 {
    var buf: [4096]u8 = undefined;
    const stream: Io.File = if (ok) .stdout() else .stderr();
    var fw: Io.File.Writer = .init(stream, io, &buf);
    const w = &fw.interface;
    try w.writeAll(text);
    try w.flush();
    return if (ok) 0 else 1;
}

fn readFile(arena: std.mem.Allocator, path: []const u8) ![]const u8 {
    return Io.Dir.cwd().readFileAlloc(io, path, arena, .limited(64 << 20)) catch |e| switch (e) {
        error.FileNotFound => return error.FileNotFound,
        else => return e,
    };
}

/// Read a file as 2b4m SOURCE: a `.md` is a literate document, so extract its
/// ```2b4m blocks (prose masked, offsets preserved). Used by `check` and the
/// `query` commands so both operate on the same extracted source.
fn readSource(arena: std.mem.Allocator, path: []const u8) ![]const u8 {
    const raw = try readFile(arena, path);
    if (std.mem.endsWith(u8, path, ".md")) return b4m.literate.extract(arena, raw);
    return raw;
}

/// `2b4m query <op> …` — read-only inspection.
///   outline <file> [theorem]  — proof skeleton (labels + block headers)
///   claims  <file> [theorem]  — proof skeleton (claim formulas, label-free)
///   theorem <file> <name>     — full source of a theorem (aliases followed)
fn queryCommand(arena: std.mem.Allocator, std_root: []const u8, rest: []const [:0]const u8) !u8 {
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "outline")) {
        if (rest.len < 2 or rest.len > 3) return fail(query_usage, .{});
        const path = rest[1];
        const thm: ?[]const u8 = if (rest.len == 3) rest[2] else null;
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.query.outline.outline(arena, path, source, thm);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "claims")) {
        if (rest.len < 2 or rest.len > 3) return fail(query_usage, .{});
        const path = rest[1];
        const thm: ?[]const u8 = if (rest.len == 3) rest[2] else null;
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.query.claims.claims(arena, path, source, thm);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "theorem")) {
        // `query theorem <file> <name> [--sig]` — --sig prints just the
        // statement (kind + name + formula, one line), no proof body.
        var sig_only = false;
        var path: ?[]const u8 = null;
        var name: ?[]const u8 = null;
        for (rest[1..]) |arg| {
            if (std.mem.eql(u8, arg, "--sig")) {
                sig_only = true;
            } else if (path == null) {
                path = arg;
            } else if (name == null) {
                name = arg;
            } else {
                return fail(query_usage, .{});
            }
        }
        const p = path orelse return fail(query_usage, .{});
        const n = name orelse return fail(query_usage, .{});
        const source = readSource(arena, p) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{p}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ p, e }),
        };
        const result = try b4m.query.theorem.theorem(arena, p, source, n, null, queryReadFile, std_root, sig_only);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "whereis")) {
        if (rest.len != 3) return fail(query_usage, .{});
        const path = rest[1];
        const ident = rest[2];
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.query.whereis.whereis(arena, path, source, ident, null, queryReadFile, std_root);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "uses")) {
        if (rest.len < 2 or rest.len > 3) return fail(query_usage, .{});
        const path = rest[1];
        const thm: ?[]const u8 = if (rest.len == 3) rest[2] else null;
        const source = readSource(arena, path) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.query.uses.uses(arena, path, source, thm);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "cites")) {
        // `query cites <target> [scope]` — the reverse citation query. THREE target forms:
        // `file:theorem` (one export), `file` (that file's whole manifest), or a directory
        // (every file's manifest). The optional second argument is the SCOPE searched for
        // citers; it defaults to the target's own directory for a file target, and to the
        // target itself for a directory one.
        if (rest.len < 2 or rest.len > 3) return fail(query_usage, .{});
        const target = rest[1];
        // split `file.b4m:theoremName` — the colon only counts if what follows is not a path
        var target_file: ?[]const u8 = target;
        var target_theorem: ?[]const u8 = null;
        if (std.mem.lastIndexOfScalar(u8, target, ':')) |ci| {
            target_file = target[0..ci];
            target_theorem = target[ci + 1 ..];
        }
        const tf = target_file.?;
        const is_dir = blk: {
            const st = Io.Dir.cwd().statFile(io, tf, .{}) catch break :blk false;
            break :blk st.kind == .directory;
        };
        // a directory target means "every file's exports" — of files UNDER THAT DIRECTORY,
        // which `target_dir` carries so a wider citer scope does not widen the target set
        var target_dir: ?[]const u8 = null;
        if (is_dir) {
            target_dir = tf;
            target_file = null;
            target_theorem = null;
        }
        const scope = if (rest.len == 3) rest[2] else if (is_dir) tf else std.fs.path.dirname(tf) orelse ".";
        const found = collectSearchFiles(arena, scope, std_root) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': not found\n", .{scope}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ scope, e }),
        };
        // the TARGET file must be in the searched set even when the scope excludes it
        var files = found;
        if (target_file) |want| {
            var present = false;
            for (found) |f| if (std.mem.eql(u8, f.path, want)) {
                present = true;
                break;
            };
            if (!present) {
                const src = readSource(arena, want) catch |e| switch (e) {
                    error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{want}),
                    else => return fail("error: cannot open '{s}': {t}\n", .{ want, e }),
                };
                var grown = try arena.alloc(b4m.query.cites.File, found.len + 1);
                grown[0] = .{ .path = want, .source = src };
                @memcpy(grown[1..], found);
                files = grown;
            }
        }
        const result = try b4m.query.cites.cites(arena, files, target_file, target_theorem, target_dir, std_root);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "instance")) {
        // `query instance <file> <hash>` — decode a `Schema{<hash>}` into the instantiation it
        // names. Unlike its siblings this RUNS THE PROVER, because a hash exists only as a
        // product of elaboration; the file is read by the loader rather than here.
        if (rest.len < 3 or rest.len > 4) return fail(query_usage, .{});
        const thm: ?[]const u8 = if (rest.len == 4) rest[3] else null;
        const result = try b4m.query.instance.instance(io, arena, rest[1], rest[2], thm, null, readRaw, std_root);
        return emitQuery(result.text, result.ok);
    }
    if (rest.len >= 1 and std.mem.eql(u8, rest[0], "search")) {
        if (rest.len != 3) return fail(query_usage, .{});
        const path = rest[1];
        const q = rest[2];
        const files = collectSearchFiles(arena, path, std_root) catch |e| switch (e) {
            error.FileNotFound => return fail("error: cannot open '{s}': not found\n", .{path}),
            else => return fail("error: cannot open '{s}': {t}\n", .{ path, e }),
        };
        const result = try b4m.query.search.search(arena, files, q);
        return emitQuery(result.text, result.ok);
    }
    return fail(query_usage, .{});
}

/// Every `.b4m` and `.md` under `dir`, recursively, as paths joined onto `dir` (so diagnostics
/// print the path the user would type), sorted for a stable run order.
fn collectCheckFiles(arena: std.mem.Allocator, dir_path: []const u8) ![]const []const u8 {
    var dir = try Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer dir.close(io);
    var walker = try dir.walk(arena);
    defer walker.deinit();
    var paths: std.ArrayList([]const u8) = .empty;
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file) continue;
        const is_b4m = std.mem.endsWith(u8, entry.path, ".b4m");
        const is_md = std.mem.endsWith(u8, entry.path, ".md");
        if (!(is_b4m or is_md)) continue;
        try paths.append(arena, try std.fs.path.join(arena, &.{ dir_path, entry.path }));
    }
    std.mem.sort([]const u8, paths.items, {}, struct {
        fn lessThan(_: void, a: []const u8, b: []const u8) bool {
            return std.mem.lessThan(u8, a, b);
        }
    }.lessThan);
    return paths.items;
}

/// Build the `{path, source}` set `query search` runs over. A DIRECTORY yields every
/// `.b4m`/`.md` UNDER it, recursively (corpus discovery); a FILE yields that file plus
/// everything it transitively imports (scope-aware).
///
/// The walk must RECURSE: a single-level `iterate()` saw only `std/*.b4m` and silently
/// skipped `std/group/`, `std/permutation/`, … — most of the library. `query search std
/// conjugate` then reported "no theorem or axiom matching" while `query search
/// std/permutation conjugate` found three, so the documented corpus-discovery scope was
/// the one that could not see the corpus.
fn collectSearchFiles(arena: std.mem.Allocator, path: []const u8, std_root: []const u8) ![]const b4m.query.search.File {
    const cwd = Io.Dir.cwd();
    const st = try cwd.statFile(io, path, .{});
    var files: std.ArrayList(b4m.query.search.File) = .empty;
    if (st.kind == .directory) {
        var dir = try cwd.openDir(io, path, .{ .iterate = true });
        defer dir.close(io);
        var walker = try dir.walk(arena);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            // `.b4m` proofs and `.md` literate documents (readSource extracts
            // the ```2b4m blocks from the latter).
            const is_b4m = std.mem.endsWith(u8, entry.path, ".b4m");
            const is_md = std.mem.endsWith(u8, entry.path, ".md");
            if (entry.kind != .file or !(is_b4m or is_md)) continue;
            const full = try std.fs.path.join(arena, &.{ path, entry.path });
            const src = readSource(arena, full) catch continue;
            try files.append(arena, .{ .path = full, .source = src });
        }
        return files.items;
    }
    // a file: it + its transitive imports (BFS over import decls).
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var queue: std.ArrayList([]const u8) = .empty;
    try queue.append(arena, path);
    var qi: usize = 0;
    while (qi < queue.items.len) : (qi += 1) {
        const p = queue.items[qi];
        if (seen.contains(p)) continue;
        try seen.put(arena, p, {});
        const src = readSource(arena, p) catch continue;
        try files.append(arena, .{ .path = p, .source = src });
        for (try importPaths(arena, src, p, std_root)) |imp| {
            if (!seen.contains(imp)) try queue.append(arena, imp);
        }
    }
    return files.items;
}

/// Resolve every `import ns <<< "path"` in `source` to its file path (loader's
/// std/-prefix + relative rule).
fn importPaths(arena: std.mem.Allocator, source: []const u8, from: []const u8, std_root: []const u8) ![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    var lex: b4m.lexer.Lexer = .init(source);
    var after_import = false;
    while (true) {
        const t = lex.next();
        if (t.tag == .eof) break;
        if (t.tag == .keyword_theory) {
            after_import = true;
        } else if (after_import and t.tag == .string) {
            const raw = source[t.start + 1 .. t.end - 1];
            const resolved = if (std.mem.startsWith(u8, raw, "std/"))
                try std.fs.path.resolve(arena, &.{ std_root, raw["std/".len..] })
            else
                try std.fs.path.resolve(arena, &.{ std.fs.path.dirname(from) orelse ".", raw });
            try out.append(arena, resolved);
            after_import = false;
        }
    }
    return out.items;
}

/// `ReadFileFn` for cross-file alias resolution in `query theorem`.
fn queryReadFile(ctx: ?*anyopaque, arena: std.mem.Allocator, path: []const u8) anyerror![]const u8 {
    _ = ctx;
    return readSource(arena, path);
}

pub fn main(init: std.process.Init) !u8 {
    const arena = init.arena.allocator();
    io = init.io;

    const args = try init.minimal.args.toSlice(arena);
    if (args.len == 2 and std.mem.eql(u8, args[1], "--help")) {
        var buf: [1024]u8 = undefined;
        var fw: Io.File.Writer = .init(.stdout(), io, &buf);
        const out = &fw.interface;
        try out.writeAll(
            \\2b4m — a proof checker
            \\
            \\usage: 2b4m check [--fast | --fast-only W… | --fast-except W…] [--draft] [--axioms] [--library] [--trace-facts] [--list-proved[=PATH]] [-j<n>] [--io-threads=<n>] [--sync-io] [--io-delay=<us>] <file.b4m | dir> [theorem]
            \\       2b4m fmt [--check] <file.b4m|.md>
            \\       2b4m lint <file.b4m|.md>
            \\       2b4m index <file.b4m>
            \\       2b4m debug accelerant <file> <line | theorem step-label> [--model <Name>]…
            \\       2b4m debug taint <file> [theorem]
            \\       2b4m debug model <file> [Name]
            \\       2b4m query outline <file.b4m> [theorem]
            \\       2b4m query claims <file.b4m> [theorem]
            \\       2b4m query theorem <file.b4m> <theorem> [--sig]
            \\       2b4m query whereis <file.b4m> <identifier>
            \\       2b4m query search <file.b4m|dir> <query>
            \\       2b4m query uses <file.b4m> [theorem]
            \\       2b4m query instance <file.b4m> <hash> [theorem]
            \\
            \\check proves every theorem of the file; with a theorem name it proves
            \\only that one (and what it cites) — the rest of the file is not run.
            \\A DIRECTORY checks every .b4m and .md under it (recursively) in one
            \\pass — a fact two files cite is proved once — and prints one line.
            \\--library (a directory) additionally FAILS on any axiom declared in the
            \\directory that no theorem in it rests on: a library ships no unused
            \\assumptions.
            \\--trace-facts reports, for every fact citation, WHICH fact it resolved
            \\to and in which namespace — for when a name means more than one thing
            \\in a run (see agents/debug-guide.md).
            \\--list-proved[=PATH] writes one line per PROVEN fact,
            \\file:line:kind:name, sorted — the SET of what a run established,
            \\so two runs diff cleanly ("did my change alter what gets
            \\proved?"). Unlike --trace-facts, which logs one line per
            \\CITATION with run-varying task indices. Synthetic accelerant
            \\instances and model transfers are excluded: their names and
            \\their very existence are demand-order dependent.
            \\Engine-developer flags (--perf, --perf-memory, --audit-task-arenas,
            \\--chaos) are described in DEBUG.md.
            \\--axioms additionally reports what the proof BOTTOMS OUT IN: every
            \\axiom it transitively rests on, with the site each was declared at.
            \\A `hole` is an axiom as far as the kernel is concerned, so it is
            \\listed too and marked — which means --axioms only reaches a
            \\hole-bearing proof under --draft (default mode rejects it first).
            \\check reports every failure as
            \\  file:line:col: error: <message>
            \\on stderr (exit 1), or a summary line on stdout (exit 0).
            \\Import paths beginning "std/" resolve in the standard library
            \\($B4M_STD_DIR, default ./std).
            \\
            \\By default check VERIFIES EVERYTHING: every `using` step (an
            \\accelerant, or a model/import citation) produces a checkable
            \\certificate the kernel re-checks; `by` primitives always are.
            \\`--fast` defers that work per `using` WORD to speed up iteration
            \\(the run discloses exactly which words it admitted):
            \\  --fast            trust ALL `using` words
            \\  --fast-only W…    trust ONLY the listed words (allowlist)
            \\  --fast-except W…  trust all words EXCEPT the listed (denylist)
            \\Words are accelerant tactics (arithmetic, tautology, polynomial,
            \\simplify, …, plus their `_quantified` variants) and the engine
            \\words model / import (group word `engine`); `instantiation` is
            \\never trustable. Re-run plain `2b4m check` to fully verify.
            \\
            \\fmt normalizes whitespace and indentation in place; --check
            \\reports instead of rewriting. On a literate `.md` it reformats
            \\only the ```2b4m blocks, leaving prose verbatim.
            \\
            \\lint reports convention violations check ignores (they don't affect
            \\validity) — currently canonical binder order (a leading forall
            \\must bind in first-appearance order). See design/conventions.md.
            \\
            \\debug accelerant reprints the synthetic theorem an accelerated step
            \\produced (statement + proof, as valid 2b4m that round-trips through
            \\check). Select the step by line number, or by enclosing theorem +
            \\step-label.
            \\debug model prints a model's mapping surface grouped by source theory,
            \\and which of each theory's declarations the model never mentions — the
            \\checklist to read when a transfer fails on an undischarged obligation.
            \\
            \\debug taint flags, per proof, every step whose rule can fall back to
            \\an accelerated verdict (arithmetic/tautology/polynomial/assoc_commut/
            \\assoc/extensionality), at its file:line:col — where trust enters the proof; a
            \\clean report means every step is kernel-checked.
            \\
            \\query outline prints a proof's structural skeleton: one line per
            \\step (bare label), with a header on steps that open a nesting
            \\block (fix / assume / unpack / case). With no theorem argument it
            \\outlines every proof in the file.
            \\query claims is the same skeleton but shows each step's CLAIM
            \\FORMULA instead of its label — the propositions the proof
            \\establishes, label-free (block openers keep fix/assume/case headers).
            \\query theorem prints the full source of one theorem (following
            \\aliases across files to the real proof; axioms are marked).
            \\query whereis traces an identifier through every alias/import hop
            \\to its original definition (the file-chase as one command).
            \\query uses lists, per proof, the rules/tactics it invokes and the
            \\axioms/theorems/schemas it cites (its dependency audit).
            \\query cites is the REVERSE: who cites this export, reported at the
            \\citing step. A `file:theorem` target asks about one; a file asks
            \\about its whole `intheory` manifest; a directory about every file's.
            \\Only an export is askable — a lemma is own-file-only and an exercise
            \\is citable by nothing, so naming one is refused with the reason.
            \\
        );
        // WHICH BINARY IS THIS? A Debug build is ~35x slower than ReleaseFast, and every
        // other output surface is pinned byte-exactly by the test gates, so this is the one
        // place the mode can be disclosed. Printed in EVERY mode, not just Debug: the
        // question "which build am I running" needs an answer, not a silence that has to be
        // interpreted. `zig build` defaults to ReleaseFast; `-Doptimize=Debug` is the opt-in.
        try out.print("\nbuilt: {s}{s}\n", .{
            @tagName(@import("builtin").mode),
            if (@import("builtin").mode == .Debug)
                " — ~35x slower than ReleaseFast; rebuild with plain `zig build`"
            else
                "",
        });
        try out.flush();
        return 0;
    }
    const std_root = init.environ_map.get("B4M_STD_DIR") orelse "std";
    if (args.len >= 2 and std.mem.eql(u8, args[1], "fmt")) {
        return fmtCommand(arena, args[2..]);
    }
    if (args.len >= 2 and std.mem.eql(u8, args[1], "query")) {
        return queryCommand(arena, std_root, args[2..]);
    }
    if (args.len >= 2 and std.mem.eql(u8, args[1], "lint")) {
        return lintCommand(arena, args[2..]);
    }
    if (args.len >= 2 and std.mem.eql(u8, args[1], "index")) {
        return indexCommand(arena, args[2..]);
    }
    if (args.len >= 2 and std.mem.eql(u8, args[1], "debug")) {
        return debugCommand(arena, std_root, args[2..]);
    }
    if (args.len >= 2 and std.mem.eql(u8, args[1], "edit")) {
        return editCommand(arena, std_root, args[2..]);
    }
    const usage = "usage: 2b4m check [--fast | --fast-only W… | --fast-except W…] [--draft] [--axioms] [--library] [--trace-facts] [-j<n>] [--io-threads=<n>] [--sync-io] [--io-delay=<us>] <file.b4m | dir> [theorem]\n       2b4m fmt [--check] <file.b4m|.md>\n       2b4m lint <file.b4m|.md>\n" ++
        "       2b4m index <file.b4m>\n       2b4m edit rename|prune|replace|insert-step|insert-block|new-fact …\n       2b4m debug accelerant <file> <line | theorem step-label> [--model <Name>]…\n       2b4m debug taint <file> [theorem]\n       2b4m debug model <file> [Name]\n       2b4m query outline <file.b4m> [theorem]\n       2b4m query claims <file.b4m> [theorem]\n       2b4m query theorem <file.b4m> <theorem> [--sig]\n       2b4m query whereis <file.b4m> <identifier>\n       2b4m query search <file.b4m|dir> <query>\n       2b4m query uses <file.b4m> [theorem]\n       2b4m query instance <file.b4m> <hash> [theorem]\n";
    if (args.len < 3 or !std.mem.eql(u8, args[1], "check")) {
        return fail(usage, .{});
    }
    // --fast TRUST FLAGS: a `using` step whose WORD is trusted is accelerated (its proof is not
    // generated/checked — the word ADMITS it via its own fast check). `by` primitives are ALWAYS
    // kernel-checked. Grammar (the three modes are mutually exclusive):
    //   --fast                 trust ALL `using` words
    //   --fast-only W…         trust ONLY the listed words (allowlist)
    //   --fast-except W…       trust all words EXCEPT the listed (denylist)
    // Words are the 17 individual `using` words plus group words `engine` and `<tactic>_all`
    // (the six tactics that have a `_quantified` variant). See src/Verify.zig `Word.parse`.
    // `--draft` (allows holes / relaxes author-hygiene; NOT a trust bypass) is orthogonal.
    const Mode = enum { none, all, only, except };
    var verify: b4m.Verify = .{};
    var draft = false;
    var axioms = false;
    var library = false;
    var perf = false;
    var mode: Mode = .none;
    var listed: b4m.Verify.Word.Set = b4m.Verify.Word.Set.initEmpty(); // the W… allow/deny list
    // Non-flag positionals: the trust WORDS (only valid with --fast-only/--fast-except), the
    // PATH (the first positional naming a .b4m/.md source), then an optional THEOREM name —
    // see `splitCheckArgs`.
    var positionals: std.ArrayList([]const u8) = .empty;
    for (args[2..]) |arg| {
        const flag: ?Mode = if (std.mem.eql(u8, arg, "--fast")) .all else if (std.mem.eql(u8, arg, "--fast-only")) .only else if (std.mem.eql(u8, arg, "--fast-except")) .except else null;
        if (flag) |m| {
            if (mode != .none) return fail("error: at most one of --fast / --fast-only / --fast-except\n", .{});
            mode = m;
        } else if (std.mem.eql(u8, arg, "--draft")) {
            draft = true;
        } else if (std.mem.eql(u8, arg, "--axioms")) {
            axioms = true;
        } else if (std.mem.eql(u8, arg, "--library")) {
            library = true;
        } else if (std.mem.eql(u8, arg, "--perf")) {
            perf = true;
        } else if (std.mem.eql(u8, arg, "--perf-memory")) {
            b4m.perfmem.on = true;
        } else if (std.mem.eql(u8, arg, "--audit-task-arenas")) {
            verify.audit_task_arenas = true;
        } else if (std.mem.eql(u8, arg, "--trace-facts")) {
            verify.trace_facts = true;
        } else if (std.mem.eql(u8, arg, "--list-proved")) {
            verify.list_proved = ""; // bare form: stdout
        } else if (std.mem.startsWith(u8, arg, "--list-proved=")) {
            verify.list_proved = arg["--list-proved=".len..];
            if (verify.list_proved.?.len == 0)
                return fail("error: --list-proved= takes a path, e.g. --list-proved=proved.txt (or bare --list-proved for stdout)\n", .{});
        } else if (std.mem.startsWith(u8, arg, "-j")) {
            verify.workers = std.fmt.parseInt(usize, arg["-j".len..], 10) catch
                return fail("error: -j takes a worker count, e.g. -j4\n", .{});
            if (verify.workers.? == 0) return fail("error: -j needs at least one worker\n", .{});
        } else if (std.mem.startsWith(u8, arg, "--io-threads=")) {
            verify.io_threads = std.fmt.parseInt(usize, arg["--io-threads=".len..], 10) catch
                return fail("error: --io-threads= takes a thread count, e.g. --io-threads=16\n", .{});
            if (verify.io_threads.? == 0) return fail("error: --io-threads needs at least one thread (use --sync-io for no pool)\n", .{});
            if (verify.io_threads.? > b4m.Verify.max_io_threads) return fail("error: --io-threads is capped at {d}\n", .{b4m.Verify.max_io_threads});
        } else if (std.mem.eql(u8, arg, "--sync-io")) {
            verify.sync_io = true;
        } else if (std.mem.startsWith(u8, arg, "--io-delay=")) {
            const us = std.fmt.parseInt(u64, arg["--io-delay=".len..], 10) catch
                return fail("error: --io-delay= takes microseconds, e.g. --io-delay=5000\n", .{});
            verify.io_delay_ns = us * std.time.ns_per_us;
        } else if (std.mem.eql(u8, arg, "--chaos")) {
            verify.chaos_seed = 0;
        } else if (std.mem.startsWith(u8, arg, "--chaos=")) {
            verify.chaos_seed = std.fmt.parseInt(u64, arg["--chaos=".len..], 10) catch
                return fail("error: --chaos= takes a number (the seed)\n", .{});
        } else if (std.mem.startsWith(u8, arg, "--")) {
            return fail("error: unknown flag '{s}'\n{s}", .{ arg, usage });
        } else {
            try positionals.append(arena, arg);
        }
    }
    const split = b4m.splitCheckArgs(positionals.items) orelse return fail(usage, .{});
    const root_path = split.path;
    const words = split.words;
    // bare --fast (and no-fast) take no trust words; --fast-only/--fast-except require them.
    switch (mode) {
        .none, .all => if (words.len > 0) return fail(usage, .{}),
        .only, .except => if (words.len == 0) return fail("error: {s} needs at least one word (e.g. `--fast-only tautology`)\n", .{if (mode == .only) "--fast-only" else "--fast-except"}),
    }
    for (words) |wtext| {
        const set = b4m.Verify.Word.parse(wtext) orelse
            return fail("error: unknown trust word '{s}' (see `2b4m check` help)\n", .{wtext});
        listed = listed.unionWith(set);
    }
    // resolve the trusted set from the mode.
    verify.trusted = switch (mode) {
        .none => b4m.Verify.Word.Set.initEmpty(),
        .all => b4m.Verify.Word.all(),
        .only => listed, // allowlist
        .except => b4m.Verify.Word.all().differenceWith(listed), // denylist
    };
    // --draft is for WIP proofs: allow holes AND relax author-hygiene checks
    // (dead steps, redundant fallbacks, …). One coarse bit read by all of them.
    verify.draft = draft;
    verify.library = library;

    // the root must EXIST (a typo'd path is a usage-level error, said plainly); its bytes are
    // the engine's business — each root's ParseTask reads them, like any file's.
    const root_stat = Io.Dir.cwd().statFile(io, root_path, .{}) catch |e| switch (e) {
        error.FileNotFound => return fail("error: cannot open '{s}': file not found\n", .{root_path}),
        else => return fail("error: cannot open '{s}': {t}\n", .{ root_path, e }),
    };
    // A DIRECTORY is every `.b4m` and `.md` under it, recursively, each a root of the same
    // engine pass (a fact two of them cite is proved once). A `.md` with no 2b4m is a root
    // that parses to nothing. A theorem selector needs one file.
    const is_dir = root_stat.kind == .directory;
    if (library and !is_dir) return fail("error: --library checks a directory (a library is its whole file set); '{s}' is a file\n", .{root_path});
    const roots: []const b4m.Context.Root = if (is_dir) blk: {
        if (split.theorem != null) return fail("error: a theorem selects within one file; '{s}' is a directory\n", .{root_path});
        const paths = try collectCheckFiles(arena, root_path);
        if (paths.len == 0) return fail("error: no .b4m or .md files under '{s}'\n", .{root_path});
        const rs = try arena.alloc(b4m.Context.Root, paths.len);
        for (paths, rs) |pth, *r| r.* = .{ .path = pth };
        break :blk rs;
    } else &.{.{ .path = root_path, .theorem = split.theorem }};

    var result = try b4m.checkProject(io, arena, roots, null, readRaw, .filesystem, verify, std_root, axioms, library);
    // `--perf`: the counters, printed whatever the verdict (a failing run is still a measurement).
    if (perf) {
        var pbuf: [4096]u8 = undefined;
        var pfw: Io.File.Writer = .init(.stderr(), io, &pbuf);
        try b4m.perf.report(&pfw.interface);
        try pfw.interface.flush();
    }
    // `--perf-memory`: the allocator report. The run arena is `init.arena`, never reset, so its
    // final reserved size is its peak.
    if (b4m.perfmem.on) {
        var mbuf: [4096]u8 = undefined;
        var mfw: Io.File.Writer = .init(.stderr(), io, &mbuf);
        try b4m.perfmem.report(io, &mfw.interface, init.arena.queryCapacity());
        try mfw.interface.flush();
    }
    // `--trace-facts`: the citation trace, printed as one block BEFORE the verdict so it is
    // readable even when the run then fails (which is the case it exists for).
    if (verify.trace_facts) {
        var tbuf: [4096]u8 = undefined;
        var tfw: Io.File.Writer = .init(.stderr(), io, &tbuf);
        const t = &tfw.interface;
        try t.print("--- fact resolution trace ({d} citations) ---\n", .{result.fact_trace.len});
        for (result.fact_trace) |line| try t.writeAll(line);
        try t.writeAll("--- end trace ---\n");
        try t.flush();
    }
    // `--list-proved`: the SET of facts this run established, sorted. Written AFTER the run
    // completed, in one `writeFile` — so the file is absent or whole, never a truncated list
    // that would diff against a complete one as "my change stopped proving these".
    if (verify.list_proved) |dest| {
        if (dest.len == 0) {
            var lbuf: [4096]u8 = undefined;
            var lfw: Io.File.Writer = .init(.stdout(), io, &lbuf);
            try lfw.interface.writeAll(result.proved_list);
            try lfw.interface.flush();
        } else {
            Io.Dir.cwd().writeFile(io, .{ .sub_path = dest, .data = result.proved_list }) catch |e|
                return fail("error: cannot write '{s}': {t}\n", .{ dest, e });
        }
    }
    if (!result.ok()) {
        var buf: [4096]u8 = undefined;
        var fw: Io.File.Writer = .init(.stderr(), io, &buf);
        const err = &fw.interface;
        try result.sink.render(err, result.files);
        try err.flush();
        return 1;
    }
    // Holes: aspirational placeholders. Default mode REJECTS any file that has
    // them (they are enumerated with their dependents as the reason) so a
    // hole-bearing result is never mistaken for complete; --draft allows them.
    // A CITED hole (`hole x cites "src": …`) does not fail a strict run: the citation asserts
    // an external authority this checker cannot verify, so the run DISCLOSES it (below, with
    // the OK line) instead of rejecting. A BARE hole is still rejected — the citation is the
    // only thing that buys passage, which is what keeps `hole` the honest home for a borrowed
    // result rather than a second escape hatch beside `axiom`.
    var bare_holes: usize = 0;
    for (result.holes) |h| {
        if (h.cites == null) bare_holes += 1;
    }
    if (bare_holes > 0 and !draft) {
        var buf: [4096]u8 = undefined;
        var fw: Io.File.Writer = .init(.stderr(), io, &buf);
        const err = &fw.interface;
        try err.print("error: {d} uncited hole(s) remain (default mode rejects them; use --draft while filling them, or `cites \"<source>\"` if an external source vouches for one):\n", .{bare_holes});
        for (result.holes) |h| {
            if (h.cites != null) continue;
            try err.print("  - {s}  ({s}:{d})", .{ h.name, h.path, h.line });
            if (h.dependents.len > 0) {
                try err.writeAll("  — rested on by: ");
                for (h.dependents, 0..) |d, i| {
                    if (i > 0) try err.writeAll(", ");
                    try err.writeAll(d);
                }
            }
            try err.writeAll("\n");
        }
        try err.flush();
        return 1;
    }
    // `--library`: a definition block's clauses must be DECLARED to agree where they overlap.
    // Only here — in plain `check` an unused definition demands nothing, so nothing checks it.
    if (result.consistency_gaps.len > 0) {
        var ebuf: [4096]u8 = undefined;
        var efw: Io.File.Writer = .init(.stderr(), io, &ebuf);
        const err = &efw.interface;
        try err.print("error: {d} definition block(s) with an unsettled `consistency:` declaration:\n", .{result.consistency_gaps.len});
        for (result.consistency_gaps) |g| {
            if (g.stated) |st| {
                // BOTH sides: the author never wrote the obligation, so naming only what they
                // did write would leave them guessing at the target.
                try err.print("  - {s}  ({s}:{d}) — '{s}' does not state the obligation for clauses {d} and {d}\n      it states:  {s}\n      wanted:     {s}\n", .{ g.symbol, g.path, g.line, g.missing_name.?, g.pair_i, g.pair_j, st, g.wanted.? });
            } else if (g.missing_name) |n| {
                try err.print("  - {s}  ({s}:{d}) — '{s}' names no fact in this file (declared for clauses {d} and {d})\n", .{ g.symbol, g.path, g.line, n, g.pair_i, g.pair_j });
            } else {
                try err.print("  - {s}  ({s}:{d}) — no `consistency:` declaration; {d} clause pair(s) to settle (a name per pair, or `_` to discharge it with `definition_consistency`)\n", .{ g.symbol, g.path, g.line, g.pairs });
            }
        }
        try err.flush();
        return 1;
    }
    // `--library`: a RECURSIVE definition block's termination theorem must state the
    // obligation. The parser already required the declaration and matched each entry to its
    // arm; what is left needs elaboration, so it lands here with the consistency check.
    if (result.termination_gaps.len > 0) {
        var ebuf: [4096]u8 = undefined;
        var efw: Io.File.Writer = .init(.stderr(), io, &ebuf);
        const err = &efw.interface;
        try err.print("error: {d} recursive definition block(s) with an unsettled `termination:` declaration:\n", .{result.termination_gaps.len});
        for (result.termination_gaps) |g| {
            if (g.stated) |st| {
                // BOTH sides: the author never wrote the obligation, so naming only what they
                // did write would leave them guessing at the target.
                try err.print("  - {s}  ({s}:{d}) — '{s}' does not state the termination obligation for clause {d}\n      it states:  {s}\n      wanted:     {s}\n", .{ g.symbol, g.path, g.line, g.theorem, g.arm, st, g.wanted.? });
            } else {
                try err.print("  - {s}  ({s}:{d}) — '{s}' names no fact in this file (declared for clause {d})\n", .{ g.symbol, g.path, g.line, g.theorem, g.arm });
            }
        }
        try err.flush();
        return 1;
    }
    // `--library`: a definition block's `totality:` theorem must state the coverage obligation.
    // Only blocks whose arms do NOT cover propositionally reach here — autodetection handles
    // the rest, which is 56 of the corpus's 62 applicable blocks.
    if (result.totality_gaps.len > 0) {
        var ebuf: [4096]u8 = undefined;
        var efw: Io.File.Writer = .init(.stderr(), io, &ebuf);
        const err = &efw.interface;
        try err.print("error: {d} definition block(s) with an unsettled `totality:` declaration:\n", .{result.totality_gaps.len});
        for (result.totality_gaps) |g| {
            if (g.stated) |st| {
                try err.print("  - {s}  ({s}:{d}) — '{s}' does not state the coverage obligation\n      it states:  {s}\n      wanted:     {s}\n", .{ g.symbol, g.path, g.line, g.theorem, st, g.wanted.? });
            } else {
                try err.print("  - {s}  ({s}:{d}) — '{s}' names no fact in this file\n", .{ g.symbol, g.path, g.line, g.theorem });
            }
        }
        try err.flush();
        return 1;
    }
    // `--library`: a library must not ship assumptions nothing rests on. Every root-file
    // axiom no root theorem's proof reaches is an error (each named at its declaration).
    if (result.unused_axioms.len > 0) {
        var ebuf: [4096]u8 = undefined;
        var efw: Io.File.Writer = .init(.stderr(), io, &ebuf);
        const err = &efw.interface;
        var unused_definitions: usize = 0;
        for (result.unused_axioms) |a| {
            if (a.is_definition) unused_definitions += 1;
        }
        const unused_axioms = result.unused_axioms.len - unused_definitions;
        // A definition is as much a library's SURFACE as an assumption is, so an unused one
        // is equally an error — but calling it an "unused axiom" reads as nonsense. Name each
        // for what it is.
        if (unused_axioms > 0 and unused_definitions > 0) {
            try err.print("error: {d} unused axiom(s) and {d} unused definition(s) — nothing in the library rests on them:\n", .{ unused_axioms, unused_definitions });
        } else if (unused_definitions > 0) {
            try err.print("error: {d} unused definition(s) — nothing in the library uses them:\n", .{unused_definitions});
        } else {
            try err.print("error: {d} unused axiom(s) — no theorem in the library rests on them:\n", .{unused_axioms});
        }
        for (result.unused_axioms) |a| try err.print("  - {s}{s}  ({s}:{d})\n", .{ a.name, if (a.is_definition) " — DEFINITION" else "", a.path, a.line });
        try err.flush();
        return 1;
    }
    var buf: [256]u8 = undefined;
    var fw: Io.File.Writer = .init(.stdout(), io, &buf);
    const out = &fw.interface;
    // ONE aggregate line: a directory adds its file count.
    if (is_dir) {
        try out.print("OK: {d} files, {d} declarations, {d} theorems proven", .{ result.files_checked, result.declarations, result.theorems_proven });
    } else {
        try out.print("OK: {d} declarations, {d} theorems proven", .{ result.declarations, result.theorems_proven });
    }
    // --fast trust disclosure. When at least one step was ACTUALLY ADMITTED (a trusted `using`
    // word accepted it without a kernel-checked proof), the result is NOT fully verified — say so
    // loudly, listing HOW MANY theorems accelerated and under WHICH words (the words actually
    // admitted, not the whole trusted set). If a `--fast` set was given but NOTHING used it, the
    // run is fully verified in practice; note that so the trust flag isn't silently ignored.
    // Strict runs (no trusted set) say nothing.
    // `--axioms`: what the checked proof(s) BOTTOM OUT IN. A `hole` is an axiom to the kernel,
    // so it is listed here too and marked as one — default mode has already rejected a
    // hole-bearing run above, so a hole only reaches this report under --draft.
    if (axioms) {
        if (result.axioms.len == 0) {
            try out.writeAll("\n  — rests on no axioms");
        } else {
            try out.print("\n  — rests on {d} axiom(s):", .{result.axioms.len});
            for (result.axioms) |a| {
                try out.print("\n      {s}  ({s}:{d})", .{ a.name, a.path, a.line });
                // a CITED hole is marked as such: still an assumption, but one with an
                // external authority named — a reader weighs it differently from a bare hole.
                if (a.is_hole) {
                    var cited_locator: ?[]const u8 = null;
                    for (result.holes) |h| {
                        if (std.mem.eql(u8, h.name, a.name) and h.line == a.line) cited_locator = h.cites;
                    }
                    if (cited_locator != null) try out.writeAll("  — CITED HOLE") else try out.writeAll("  — HOLE");
                }
                // a DEFINITION is not an assumption to weigh: it introduces a symbol, and
                // doubting it is not coherent. Marked so the report's real content — what
                // this result actually ASSUMES — is readable at a glance.
                if (a.is_definition) try out.writeAll("  — DEFINITION");
            }
        }
    }
    if (result.theorems_accelerated > 0) {
        try out.print("\n  \u{2014} NOT FULLY VERIFIED: {d} theorem(s) accelerated (admitted, not proved): ", .{result.theorems_accelerated});
        for (result.accelerated_names, 0..) |name, i| {
            if (i > 0) try out.writeAll(", ");
            try out.writeAll(name);
        }
    } else if (verify.trusted.count() > 0) {
        try out.print("\n  \u{2014} (--fast set given, but no step used a trusted word — fully verified)", .{});
    }
    if (result.theorems_trusted > 0) {
        try out.print(" ({d} via trusted imports)", .{result.theorems_trusted});
    }
    // --draft with holes: loud disclosure that the result rests on aspirational
    // placeholders, listing them (like the --fast banner). Exit stays 0.
    // CITED HOLES: a strict run passes with these, but they are assumptions on someone else's
    // authority — the one thing this checker cannot check. Say so, with each locator, so the
    // citations are reviewable in one place rather than scattered through comments.
    {
        var cited: usize = 0;
        for (result.holes) |h| {
            if (h.cites != null) cited += 1;
        }
        if (cited > 0) {
            try out.print("\n  \u{2014} {d} CITED hole(s) — assumed on external authority, NOT verified here; check each citation:", .{cited});
            for (result.holes) |h| {
                if (h.cites) |c| {
                    try out.print("\n      {s}  ({s}:{d})\n          cites {s}", .{ h.name, h.path, h.line, c });
                }
            }
        }
    }
    if (draft and result.holes.len > 0) {
        try out.print("\n  \u{2014} DRAFT — {d} hole(s) unfilled (aspirational; the result is conditional on them):", .{result.holes.len});
        for (result.holes) |h| {
            try out.print(" {s}", .{h.name});
        }
        try out.writeAll("; re-run `2b4m check` (no --draft) once filled.");
    }
    try out.writeAll("\n");
    try out.flush();
    return 0;
}

/// The ENGINE's file reader: raw bytes. The engine's ParseTask does the literate extraction
/// itself (a `.md` root and a `.md` import are the same to it), so the CLI must NOT extract
/// here — extracting twice would blank an already-extracted source.
fn readRaw(ctx: ?*anyopaque, arena: std.mem.Allocator, path: []const u8) anyerror![]const u8 {
    _ = ctx;
    return readFile(arena, path);
}
