"""Which pairs of halves carry the direction that reads charge (run 2837).

Light's two halves are a root a at one level of the stack and its opposite -a at another (CRY-1930). As a sum they
are nothing; as a direction the pair pushes on a root r by the product <a, r>. Here the pairs are sorted by the sort
of their root, and two questions are put to them with whole numbers:

    squares      F_K(r) = sum over the pairs {a, -a} of the sort K of <a, r>^2      (a pair has no sense here)
    directions   sum of c_a a, c_a whole, each pair taken in one sense            (which half is which counts)

and both are compared with the charge: the vector 3q of modem.stack.two_fives, <3q, r> = 3 Q(r) on every root.

Ten sorts: the nine kinds of modem.kind, the lepton doublets split into the left-handed charged leptons (on no
colour link) and the neutrinos. Nothing is put in.

Side: the modem (reads E8, the kinds and the address).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from typing import Iterable, Sequence

from physics.math import e8
from physics.modem import kind
from physics.modem.stack import ring_five
from physics.modem.stack import two_fives

Root = tuple

E_RIGHT = "right-handed charged lepton"
E_LEFT = "left-handed charged lepton"
NEUTRINO = "neutrino"
QUARK_DOUBLET = "quark doublet"
DOWN_RIGHT = "down-type right-handed quark"
UP_RIGHT = "up-type right-handed quark"
GLUON = "gluon"
W = "W"
RING = "neutral ring root"
TWELVE = "X-like twelve"

SORTS = (E_RIGHT, E_LEFT, NEUTRINO, QUARK_DOUBLET, DOWN_RIGHT, UP_RIGHT, GLUON, W, RING, TWELVE)
HALF_LIGHTS = (E_LEFT, NEUTRINO)

_BY_KIND = {(2, 0, 2): E_RIGHT, (2, 1, 1): QUARK_DOUBLET, (1, 1, 0): DOWN_RIGHT, (2, 2, 0): UP_RIGHT,
            (0, 2, 0): GLUON, (0, 0, 2): W, (0, 0, 0): RING, (0, 1, 1): TWELVE}


@lru_cache(maxsize=None)
def roots() -> tuple[Root, ...]:
    return tuple(sorted(tuple(int(x) for x in r) for r in e8.ROOTS))


def product(u: Sequence[int], v: Sequence[int]) -> int:
    return int(e8.inner(u, v))


@lru_cache(maxsize=None)
def charge_thrice() -> Root:
    """3q: its product with a root is three times the root's charge"""
    return two_fives.charge_vector_thrice()


@lru_cache(maxsize=None)
def _sorts() -> dict[Root, str]:
    out = {}
    for r in roots():
        s, nc, nw = kind.particle(r).kind
        if (abs(s), nc, nw) == (1, 0, 1):
            out[r] = E_LEFT if ring_five.address(r)[:3] == (0, 0, 0) else NEUTRINO
        else:
            out[r] = _BY_KIND[(abs(s), nc, nw)]
    return out


def sort_of(r: Sequence[int]) -> str:
    """the sort of a root: its kind without the sign, the lepton doublets split by the colour links"""
    return _sorts()[tuple(int(x) for x in r)]


def of_sorts(*sorts: str) -> tuple[Root, ...]:
    """every root of the given sorts, both halves of every pair"""
    return tuple(r for r in roots() if _sorts()[r] in sorts)


def pairs(sort: str) -> tuple[Root, ...]:
    """one root for each pair {a, -a} of a sort"""
    return tuple(r for r in of_sorts(sort) if r > tuple(-x for x in r))


def one_sense(sort: str) -> tuple[Root, ...]:
    """the half of a sort with one sign: the sign of the kind where the kind has one (for a doublet, the charged
    lepton and the neutrino of one doublet go together); the sign of the charge for the W and the twelve; nothing
    for the gluons and the ring roots, which have neither"""
    out = []
    for r in of_sorts(sort):
        sign = kind.particle(r).kind[0] or product(charge_thrice(), r)
        if sign > 0:
            out.append(r)
    return tuple(out)


def total(frames: Iterable[Sequence[int]]) -> Root:
    out = (0,) * 8
    for a in frames:
        out = tuple(x + y for x, y in zip(out, a))
    return out


def reads_charge(direction: Sequence[int]) -> int:
    """the whole number m with <direction, r> = m * 3 Q(r) on every root; 0 when there is none (or the direction
    pushes on nothing)"""
    q = charge_thrice()
    m, rest = divmod(product(direction, q), product(q, q))
    if rest or m == 0:
        return 0
    return m if all(product(direction, r) == m * product(q, r) for r in roots()) else 0


# ---- squares: a pair without a sense -------------------------------------------------------------------------------


@lru_cache(maxsize=None)
def push_squared(sort: str) -> dict[Root, int]:
    """F_K(r) = sum over the pairs of the sort of <a, r>^2, on every root r"""
    ps = pairs(sort)
    return {r: sum(product(a, r) ** 2 for a in ps) for r in roots()}


def table() -> dict[str, dict[tuple[str, int], int]]:
    """F_K(r) by the sort of r and the size of three times its charge; one number in every place"""
    q = charge_thrice()
    out: dict[str, dict[tuple[str, int], int]] = {}
    for k in SORTS:
        f, row = push_squared(k), {}
        for r in roots():
            place = (sort_of(r), abs(product(q, r)))
            assert row.setdefault(place, f[r]) == f[r]
        out[k] = row
    return out


def _solve(rows: list[list[Fraction]]) -> tuple[int, tuple[Fraction, ...] | None]:
    """rows (A | b): the rank of A, and the solution of A w = b when there is exactly one"""
    m = [list(r) for r in rows]
    n = len(m[0]) - 1
    pivots, at = [], 0
    for col in range(n + 1):
        p = next((i for i in range(at, len(m)) if m[i][col] != 0), None)
        if p is None:
            continue
        m[at], m[p] = m[p], m[at]
        m[at] = [x / m[at][col] for x in m[at]]
        for i in range(len(m)):
            if i != at and m[i][col] != 0:
                m[i] = [x - m[i][col] * y for x, y in zip(m[i], m[at])]
        pivots.append(col)
        at += 1
    rank = sum(1 for c in pivots if c < n)
    if n in pivots or rank < n:
        return rank, None
    return rank, tuple(m[i][n] for i in range(n))


def _rows(columns: Sequence[dict[Root, int]], right: dict[Root, int]) -> list[list[Fraction]]:
    seen = {tuple(c[r] for c in columns) + (right[r],) for r in roots()}
    return [[Fraction(x) for x in row] for row in sorted(seen)]


def charge_squared_nine() -> dict[Root, int]:
    """(3 Q(r))^2 on every root"""
    q = charge_thrice()
    return {r: product(q, r) ** 2 for r in roots()}


def rank_of_squares(groups: Sequence[Sequence[str]]) -> int:
    """how many of the forms are independent; a group of sorts is taken as one form"""
    columns = [{r: sum(push_squared(k)[r] for k in g) for r in roots()} for g in groups]
    return _solve(_rows(columns, {r: 0 for r in roots()}))[0]


def in_span_of_squares(groups: Sequence[Sequence[str]], right: dict[Root, int]) -> bool:
    """is the function on the roots a combination of the forms of the groups?"""
    columns = [{r: sum(push_squared(k)[r] for k in g) for r in roots()} for g in groups]
    return rank_of_squares(groups) == _solve(_rows(columns + [right], {r: 0 for r in roots()}))[0]


def weights_for_charge_squared(sorts: Sequence[str]) -> tuple[Fraction, ...] | None:
    """the weights w_K with sum of w_K F_K(r) = (3 Q(r))^2 on every root, when these sorts have exactly one set of
    them"""
    columns = [push_squared(k) for k in sorts]
    return _solve(_rows(columns, charge_squared_nine()))[1]


@lru_cache(maxsize=None)
def least_sets_for_charge_squared() -> dict[tuple[str, ...], tuple[Fraction, ...]]:
    """the least sets of sorts whose squares combine to the charge squared, with their weights; no set of fewer
    sorts does it"""
    for n in range(1, len(SORTS) + 1):
        out = {}
        for ks in combinations(SORTS, n):
            w = weights_for_charge_squared(ks)
            if w is not None and all(w):
                out[ks] = w
        if out:
            return out
    return {}


def sorts_that_leave_the_chargeless_alone() -> tuple[str, ...]:
    """the sorts whose pairs push on no root without charge. A sum of squares with weights that are not negative
    is nothing on a root only when every term is; so only these sorts could enter a reading of the charge squared
    by pairs that are counted and not set against each other."""
    q = charge_thrice()
    quiet = [r for r in roots() if product(q, r) == 0]
    return tuple(k for k in SORTS if all(push_squared(k)[r] == 0 for r in quiet))


# ---- directions: every pair in one sense ---------------------------------------------------------------------------


def _whole_basis(vectors: Iterable[Sequence[int]]) -> list[list[int]]:
    rows = [list(v) for v in vectors]
    out = []
    for col in range(8):
        while True:
            live = sorted((r for r in rows if r[col]), key=lambda r: abs(r[col]))
            if len(live) <= 1:
                break
            for r in live[1:]:
                f = r[col] // live[0][col]
                for i in range(8):
                    r[i] -= f * live[0][i]
        live = [r for r in rows if r[col]]
        if live:
            out.append(live[0])
            rows.remove(live[0])
        rows = [r for r in rows if any(r)]
    return out


def _in_whole_span(basis: list[list[int]], v: Sequence[int]) -> bool:
    v = list(v)
    for b in basis:
        col = next(i for i, x in enumerate(b) if x)
        if v[col] % b[col]:
            return False
        f = v[col] // b[col]
        v = [x - f * y for x, y in zip(v, b)]
    return not any(v)


def least_multiple_in_whole_span(*sorts: str, upto: int = 60) -> int | None:
    """the least m with m * 3q a whole-number combination of roots of these sorts; None when no multiple is"""
    basis = _whole_basis(of_sorts(*sorts))
    q = charge_thrice()
    return next((m for m in range(1, upto + 1) if _in_whole_span(basis, tuple(m * x for x in q))), None)


def _one_more(have: dict[Root, tuple[Root, ...]], pool: Sequence[Root]) -> dict[Root, tuple[Root, ...]]:
    new: dict[Root, tuple[Root, ...]] = {}
    for s, way in have.items():
        for a in pool:
            new.setdefault(tuple(x + y for x, y in zip(s, a)), way + (a,))
    return new


def sums(pool: Sequence[Root], count: int) -> dict[Root, tuple[Root, ...]]:
    """every sum of `count` frames of the pool (a frame may come more than once), each with one way of making it"""
    out: dict[Root, tuple[Root, ...]] = {(0,) * 8: ()}
    for _ in range(count):
        out = _one_more(out, pool)
    return out


def least_frames(*sorts: str, upto: int = 8) -> tuple[Root, ...] | None:
    """the least number of frames of these sorts (one half of a pair each, a pair may come more than once) that
    add to 3q, with one such set; None when there is none of `upto` frames or fewer"""
    pool, q = of_sorts(*sorts), charge_thrice()
    made = [sums(pool, 0)]
    for n in range(1, upto + 1):
        low = n // 2
        while len(made) <= n - low:
            made.append(_one_more(made[-1], pool))
        for s, way in made[low].items():
            rest = tuple(x - y for x, y in zip(q, s))
            if rest in made[n - low]:
                return tuple(sorted(way + made[n - low][rest]))
    return None


def four_numbers(v: Sequence[int]) -> tuple[int, int, int, int]:
    """(three times the charge, the three colour links' total, the fourth link, the corners' total)"""
    a = ring_five.address(v)
    return (product(charge_thrice(), v), sum(a[:3]), a[3], sum(a[4:]))


def fifteen_quark_doublets() -> tuple[Root, ...] | None:
    """fifteen quark doublet frames that add to 3q: six of charge -1/3 and nine of charge +2/3 (the only counts
    the four numbers allow)"""
    q = charge_thrice()
    low = [r for r in of_sorts(QUARK_DOUBLET) if product(q, r) == -1]
    high = [r for r in of_sorts(QUARK_DOUBLET) if product(q, r) == 2]
    six, four, five = sums(low, 6), sums(high, 4), sums(high, 5)
    for s, way in six.items():
        rest = tuple(x - y for x, y in zip(q, s))
        for s4, way4 in four.items():
            last = tuple(x - y for x, y in zip(rest, s4))
            if last in five:
                return tuple(sorted(way + way4 + five[last]))
    return None


def half_light_fives() -> list[tuple[Root, ...]]:
    """every set of four left-handed charged lepton frames and one neutrino frame that adds to 3q (a frame may
    come more than once)"""
    q = charge_thrice()
    charged = [r for r in of_sorts(E_LEFT) if product(q, r) > 0]
    neutrinos = set(of_sorts(NEUTRINO))
    out = []
    for i, a in enumerate(charged):
        for j in range(i, len(charged)):
            for k in range(j, len(charged)):
                for m in range(k, len(charged)):
                    four = (a, charged[j], charged[k], charged[m])
                    rest = tuple(x - y for x, y in zip(q, total(four)))
                    if rest in neutrinos:
                        out.append(four + (rest,))
    return out
