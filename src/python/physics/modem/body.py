"""A body of four chronons (run 2786): four different chronons, one per frame of the 4 x 30, each projected on its own,
put together at the modem on E12's four links.

The owner's picture (7 Dec), built literally: "We have 4 times 30 ticks in a frame. So we feed 4 different chi to the
[machine], and for each we calculate projection. We put them together at the [modem] ... The [machine] sees no
position. It just sees 4 different calculations for 4 different chi and 4 different frames." One step, synchronized:
the four chronons tick together, each for the thirty ticks of its own frame, and nothing inside a calculation knows a
place.

    projection     f(a) = sum_(t<30) g_t(a) = <a, b>        one chronon over its own frame (modem.day_sums); none: 0
    the body       d = (f(a_1), f(a_2), f(a_3), f(a_4))      on E12's four null links n_i, frame i on link i
    E12's form     Q(d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2       (modem.stack.headings.form)
                   T = sum d = f(a_1 + a_2 + a_3 + a_4),   x = d . SPACE2 / 2  (the tetrahedron's corners, halved)
    rest mass      m^2 = -Q(d) = 2 sum_(i<k) f_i f_k
    speed          v^2 = |x|^2 / ((3/4) T^2): 1 on a null four-vector, below 1 on a time-like one

The body's own time a day, T, is the day sum of the four's sum, which the meeting (demodulation) keeps: a meeting may
rewrite the four, never their T.

The meeting is the modem's demodulation (modem.demodulation.meeting): two chronons meet when the joined day
g(a) + g(b) demodulates into a pair other than {a, b}, so the meeting can rewrite them; by the counts of two-root sets
with the sum a + b (120, 28, 7, 1, 1 for <a, b> = -2 .. 2) that is <a, b> <= 0. Products are kept by the tick, so a
pair that meets once a day meets every day. Four chronons keep meeting (a body) when the meeting graph on the four is
connected; the stricter reading, all six pairs meet, is counted beside it. Both are choices of this run, reported as
candidates for the ansatz ledger, not entered in it (the owner's definition says "keep meeting", not which pairs).

Light is one chronon and three empty frames: d = f n_i, null, speed 1; it meets nothing.

The place: frame by frame the projection is the same over any thirty consecutive ticks (w b = b), so after n days the
body stands at n (T, x): a steady step, the first law.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from functools import lru_cache
from typing import Any, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.cache import disk_cache, freeze
from physics.math import e8
from physics.math.counts import DAY
from physics.math.e8 import Root, act
from physics.modem.day_sums import day_sum, day_vector
from physics.modem.demodulation import meeting as D
from physics.modem.screen.raster import SPACE2
from physics.modem.stack import headings as H

Chronon = Any                    # a root of E8, or None for an empty frame
KINDS = ("time-like", "null", "space-like", "zero")
PARTS = ("all", "body", "all six meet", "apart")


# ================================================================================================ the four projections


def projection(a: Chronon) -> int:
    """One chronon over its own frame of thirty ticks: its day sum f(a) = <a, b>, the signed bits added. An empty frame
    projects nothing."""
    return 0 if a is None else day_sum(Root(tuple(int(x) for x in a)))


def four_vector(chronons: Sequence[Chronon]) -> tuple[int, ...]:
    """The four projections put together at the modem, frame i on link i: d = (f(a_1), .., f(a_4))."""
    assert len(chronons) == 4
    return tuple(projection(a) for a in chronons)


def form(d: Sequence[int]) -> int:
    """E12's form on the links: Q(d) = |d|^2 - (sum d)^2."""
    return H.form(d)


def mass_squared(d: Sequence[int]) -> int:
    """m^2 = -Q(d) = 2 sum_(i<k) f_i f_k."""
    return -form(d)


def kind(d: Sequence[int]) -> str:
    """'zero' (nothing on any link), else 'null', 'time-like' (Q < 0), 'space-like' (Q > 0)."""
    if not any(d):
        return "zero"
    q = form(d)
    return "null" if q == 0 else ("time-like" if q < 0 else "space-like")


def time_and_space(d: Sequence[int]) -> tuple[int, NDArray[np.int64]]:
    """(T, 2x): the body's own time a day, sum d, and twice its step in space, d . SPACE2."""
    return H.time_and_space(d)


def speed_squared(d: Sequence[int]) -> Fraction | None:
    """v^2 = |x|^2 / ((3/4) T^2) = |2x|^2 / (3 T^2); None when T = 0 (no time a day: nothing that moves)."""
    T, x2 = time_and_space(d)
    if T == 0:
        return None
    return Fraction(int(x2 @ x2), 3 * T * T)


def place(chronons: Sequence[Chronon], days: int) -> tuple[int, NDArray[np.int64]]:
    """Where the body stands after `days` days, from where it was: n (T, 2x), the day's step taken n times."""
    T, x2 = time_and_space(four_vector(chronons))
    return days * T, days * x2


# ================================================================================================ the meeting


def meets(a: Chronon, b: Chronon) -> bool:
    """Two chronons meet when the demodulation of their joined day g(a) + g(b) has an outcome other than the pair (the
    modem can rewrite them there). An empty frame meets nothing."""
    if a is None or b is None:
        return False
    return len(D.meet(a, b, sizes=(2,))[2]) > 1


def _graph_connected(edges: Sequence[tuple[int, int]], nodes: Sequence[int]) -> bool:
    if not nodes:
        return False
    seen, todo = {nodes[0]}, [nodes[0]]
    while todo:
        n = todo.pop()
        for i, j in edges:
            for x, y in ((i, j), (j, i)):
                if x == n and y not in seen:
                    seen.add(y)
                    todo.append(y)
    return seen == set(nodes)


def keeps_meeting(chronons: Sequence[Chronon]) -> bool:
    """A body: at least two chronons, and their meeting graph connected (every one meets the body through a chain)."""
    nodes = [i for i, a in enumerate(chronons) if a is not None]
    if len(nodes) < 2:
        return False
    edges = [(i, j) for i, j in itertools.combinations(nodes, 2) if meets(chronons[i], chronons[j])]
    return _graph_connected(edges, nodes)


def weyl_image(u: NDArray[np.int64], chronons: Sequence[Chronon]) -> tuple[Chronon, ...]:
    """The same element u of E8's Weyl group acting on all four chronons."""
    return tuple(None if a is None else act(u, Root(tuple(int(x) for x in a))) for a in chronons)


def day_sums_under(u: NDArray[np.int64]) -> NDArray[np.int64]:
    """The day sums of all 240 roots after the same Weyl element u acts on them: f(u a) = <u a, b>, in E8's root
    order (one array; a body's four-vector after u is four entries of it)."""
    R = np.array(e8.ROOTS, dtype=np.int64)
    images = R @ np.asarray(u, dtype=np.int64).T
    return freeze(images @ np.array(e8.CARTAN, dtype=np.int64) @ np.array(day_vector(), dtype=np.int64))


def form_kept(u: NDArray[np.int64], quadruples: NDArray[np.int64]) -> bool:
    """Whether u, acting on all four chronons, keeps m^2 of every quadruple (rows of four root indices)."""
    f0 = day_sums_under(np.eye(len(e8.THETA), dtype=np.int64))[quadruples]
    f1 = day_sums_under(u)[quadruples]
    m2 = lambda d: d.sum(axis=1) ** 2 - (d * d).sum(axis=1)
    return bool((m2(f0) == m2(f1)).all())


def body_indices(indices: Sequence[int] | None = None) -> NDArray[np.int64]:
    """Every unordered quadruple of distinct roots (of `indices`) that keeps meeting, as rows of four root indices."""
    idx = list(range(len(e8.ROOTS))) if indices is None else [int(i) for i in indices]
    _, M = _roots_data()
    conn = _connected_masks()
    rows = []
    for q in itertools.combinations(idx, 4):
        m = sum(int(M[q[a], q[b]]) << e for e, (a, b) in enumerate(_EDGES))
        if conn[m]:
            rows.append(q)
    return np.array(rows, dtype=np.int64).reshape(-1, 4)


# ================================================================================================ the census


_EDGES = tuple(itertools.combinations(range(4), 2))       # (0,1) (0,2) (0,3) (1,2) (1,3) (2,3): bits 0..5


@lru_cache(maxsize=1)
def _connected_masks() -> NDArray[np.bool_]:
    """For each of the 2^6 graphs on four nodes (bit e set: edge _EDGES[e]), whether it is connected."""
    out = np.zeros(1 << len(_EDGES), dtype=bool)
    for m in range(len(out)):
        out[m] = _graph_connected([_EDGES[e] for e in range(len(_EDGES)) if m >> e & 1], [0, 1, 2, 3])
    return freeze(out)


@lru_cache(maxsize=1)
def _roots_data() -> tuple[NDArray[np.int64], NDArray[np.bool_]]:
    R = np.array(e8.ROOTS, dtype=np.int64)
    f = R @ np.array(e8.CARTAN, dtype=np.int64) @ np.array(day_vector(), dtype=np.int64)
    gram = R @ np.array(e8.CARTAN, dtype=np.int64) @ R.T
    return freeze(f), freeze(gram <= 0)


def pair_meetings_agree_with_demodulation() -> bool:
    """For every pair of distinct roots, meets (the demodulation) is the product condition <a, b> <= 0 the census uses."""
    _, M = _roots_data()
    n = len(e8.ROOTS)
    return all(meets(e8.ROOTS[i], e8.ROOTS[j]) == bool(M[i, j]) for i in range(n) for j in range(i + 1, n))


def _canonical(d: NDArray[np.int64]) -> NDArray[np.int64]:
    """A four-vector up to the order of the frames and its sign, as one integer (a day sum lies in -DAY .. DAY)."""
    s = np.sort(d, axis=1)
    t = np.sort(-d, axis=1)
    base = 2 * DAY + 1
    code = lambda a: (((a[:, 0] + DAY) * base + a[:, 1] + DAY) * base + a[:, 2] + DAY) * base + a[:, 3] + DAY
    return np.minimum(code(s), code(t))


def _colex_triples(m: int) -> NDArray[np.int64]:
    """Every triple a < b < c < m in colex order (by c, then b, then a): those below m' are the first C(m', 3)."""
    parts = []
    for c in range(2, m):
        a, b = np.triu_indices(c, 1)
        parts.append(np.stack([a, b, np.full(len(a), c)], axis=1))
    return np.concatenate(parts).astype(np.int64) if parts else np.zeros((0, 3), dtype=np.int64)


def _census(indices: tuple[int, ...]) -> dict[str, Any]:
    f_all, M_all = _roots_data()
    idx = np.array(indices, dtype=np.int64)
    f, M = f_all[idx], M_all[np.ix_(idx, idx)].astype(np.int64)
    n = len(idx)
    conn = _connected_masks()
    tallies = {p: np.zeros(4, dtype=np.int64) for p in PARTS}
    types: dict[str, set[int]] = {k: set() for k in KINDS}
    m2_lo, m2_hi = None, None
    triples = _colex_triples(n)
    for i in range(n - 3):
        m = n - i - 1
        t = triples[: m * (m - 1) * (m - 2) // 6] + (i + 1)
        J, K, L = t[:, 0], t[:, 1], t[:, 2]
        mask = (M[i, J] | (M[i, K] << 1) | (M[i, L] << 2) | (M[J, K] << 3) | (M[J, L] << 4) | (M[K, L] << 5))
        body = conn[mask]
        all6 = mask == (1 << len(_EDGES)) - 1
        d = np.stack([np.full(len(J), f[i]), f[J], f[K], f[L]], axis=1)
        s1, s2 = d.sum(axis=1), (d * d).sum(axis=1)
        q = s2 - s1 * s1
        code = np.where(s2 == 0, 3, np.where(q < 0, 0, np.where(q == 0, 1, 2)))
        for part, sel in (("all", slice(None)), ("body", body), ("all six meet", all6), ("apart", ~body)):
            tallies[part] += np.bincount(code[sel], minlength=4)
        cb, db, mb = code[body], d[body], -q[body]
        canon = _canonical(db)
        for k in range(4):
            if (cb == k).any():
                types[KINDS[k]].update(np.unique(canon[cb == k]).tolist())
        pos = mb[mb > 0]
        if len(pos):
            lo, hi = int(pos.min()), int(pos.max())
            m2_lo = lo if m2_lo is None else min(m2_lo, lo)
            m2_hi = hi if m2_hi is None else max(m2_hi, hi)
    out: dict[str, Any] = {}
    for p in PARTS:
        tt = tallies[p]
        out[p] = {"count": int(tt.sum()), **{KINDS[k]: int(tt[k]) for k in range(4)}}
    out["body types"] = {k: len(v) for k, v in types.items()}
    out["body m^2 range"] = (m2_lo, m2_hi)
    return out


@disk_cache(maxsize=None)
def _census_cached(indices: tuple[int, ...]) -> Mapping[str, Any]:
    """The census, kept on disk under the package's hash (about half a minute over all 240 roots)."""
    return freeze(_census(indices))


def census(indices: Sequence[int] | None = None) -> Mapping[str, Any]:
    """Every unordered quadruple of distinct roots (of `indices`, default all 240), one per frame: for all of them,
    for the bodies (meeting graph connected), for the stricter 'all six meet' and for the rest ('apart'), the count and
    how many read time-like, null, space-like or zero; the bodies' distinct four-vectors (up to frame order and sign)
    by kind, and the least positive and the largest m^2 among bodies. The order of the frames does not change a kind, so
    one unordered set stands for its 24 placements."""
    idx = tuple(range(len(e8.ROOTS))) if indices is None else tuple(int(i) for i in indices)
    return _census_cached(idx)


def largest_mass_ratio() -> float:
    """The largest ratio of rest masses between two bodies of four, sqrt(max m^2 / least positive m^2)."""
    lo, hi = census()["body m^2 range"]
    return math.sqrt(hi / lo)
