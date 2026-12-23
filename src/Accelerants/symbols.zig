//! The well-known arithmetic VOCABULARY: which symbols in scope play `add`, `mul`, `succ`,
//! `ZERO`, `ONE`, `less_than`, `nonneg`, … A plain table, resolved by name in the theory
//! scope (see `Arithmetic.read`). Shared by every engine that reasons over that vocabulary —
//! the Presburger decision, the AC/tower substrate, the polynomial canonicalizer — so it lives
//! below all of them rather than inside one.

const InternPool = @import("../InternPool.zig");
const term = @import("../term.zig");
const TermId = term.TermId;
const SortId = term.SortId;
const SymId = term.SymId;

/// The arithmetic vocabulary, resolved by well-known name in the use site's
/// scope. Absent names shrink the fragment; a term outside it is a located
/// error naming the term.
pub const Symbols = struct {
    /// THE CARRIER: the one sort this step reasons over. With `interner` set, an equation, a
    /// quantifier or a relation over any other sort is outside the fragment (`foreign`), so it
    /// reaches the decision only as an opaque true-or-false atom.
    nat: ?SortId = null,
    /// what resolves an application's sort; null in unit tests, whose pools hold one sort
    interner: ?*const InternPool = null,
    zero: ?SymId = null,
    one: ?SymId = null,
    succ: ?SymId = null,
    /// predecessor: prev(x) = x - 1 (ℤ theories; absent for ℕ).
    prev: ?SymId = null,
    add: ?SymId = null,
    mul: ?SymId = null,
    /// unary negation neg(x) = -x and total subtraction sub(a,b) = a - b
    /// (ℤ theories; absent for ℕ, whose sub is truncated monus — NOT linear).
    neg: ?SymId = null,
    sub: ?SymId = null,
    less_than: ?SymId = null,
    /// a well-known nonnegativity predicate nonneg(x) meaning x >= 0. Its
    /// PRESENCE is a theory's request to constrain its variables nonneg: the
    /// engine reads nonneg(x) hypotheses as x >= 0, and the elaborator injects
    /// nonneg(x) per bound variable when this is set. Absent → pure ℤ (no
    /// nonnegativity assumed anywhere).
    nonneg: ?SymId = null,
    /// THE ORDER IS DENSE: the carrier is a field (its theory declares `recip`), so the decision
    /// reads variables over ℚ, where a strict bound is not `>= 1` and nothing is discrete. Off,
    /// the decision reads them over ℤ (or ℕ, with `nonneg`).
    dense: bool = false,
    /// the same `nonneg` where it is a SIGN TEST rather than an assumption (ℤ): never read as
    /// x >= 0 of a variable, only what ℤ's gap lemmas ask of a gap.
    sign_test: ?SymId = null,

    /// Is `sort` something other than the carrier? A refined sort is its root's.
    pub fn foreign(self: *const Symbols, sort: SortId) bool {
        const interner = self.interner orelse return false;
        const nat = self.nat orelse return false;
        return rootSort(interner, sort) != rootSort(interner, nat);
    }

    /// Is the TERM `t` of some other sort than the carrier?
    pub fn foreignTerm(self: *const Symbols, pool: *const term.Pool, t: TermId) bool {
        const interner = self.interner orelse return false;
        return self.foreign(switch (pool.get(t)) {
            .fvar => |v| v.sort,
            .app => |a| @enumFromInt(@intFromEnum(interner.symResult(@enumFromInt(@intFromEnum(a.sym))))),
            else => return false, // not a term: the caller reports the shape itself
        });
    }
};

/// The root sort a (possibly refined) sort is cut from.
pub fn rootSort(interner: *const InternPool, sort: SortId) SortId {
    return @enumFromInt(@intFromEnum(interner.carrierOf(@enumFromInt(@intFromEnum(sort)))));
}
