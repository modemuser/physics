"""A body as a frame: four day sums on four links.  Paper, Part III section 1 ("Four generations, four links").

    frame(alpha) = (f(C4^i alpha))_(i=0..3),  v(alpha) = sum_i f_i n_i  (n_i the four null links of E12)
    <n_i, n_i> = 0, <n_i, n_j> = -1:   <v, v> = sum f_i^2 - T^2,  T = sum f_i = the observer's own time of the body
    ladder roots (the 128 matter roots): f = F, F+1, F+2, F+3, T = 4F + 6, <v, v> = -(3/4) T^2 + 5  [C CRY-1515]
    v(C4 alpha) = (s_10 s_11 s_12)^(-1) v(alpha): turning the generations turns the links  [C CRY-1512]
    light: one link, f n_i (a single day's sum on one link)  [C CRY-1520]
Vectors are integer vectors in E12 simple-root coordinates.
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math.e8 import CARTAN, I8, THETA, Root, act, inner
from physics.observer.spacetime import cartan, form, null_links
from physics.machine.tick import STANDARD_ORDER
from physics.modem.day_sums import day_sum, generation_day_sums
from physics.math.e8.turns import turn_of_four
from physics.math.counts import RANK

LINKS = null_links(12)


def frame(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """Four day sums f(C4^i alpha), i = 0..3 [C CRY-1512]."""
    return generation_day_sums(root, order)


def on_links(fr: Sequence[int]) -> tuple[int, ...]:
    """v = sum f_i n_i, an integer vector in E12 coordinates (in the complement of E8)."""
    return tuple(sum(int(fr[i]) * LINKS[i][k] for i in range(4)) for k in range(12))


def own_time(fr: Sequence[int]) -> int:
    """T = sum of the four day sums."""
    return sum(int(x) for x in fr)


def e2(fr: Sequence[int]) -> int:
    """e2 = sum_(i<j) f_i f_j; <v,v> = -2 e2."""
    T = own_time(fr)
    return (T * T - sum(int(x) ** 2 for x in fr)) // 2


def interval(fr: Sequence[int]) -> int:
    """<v, v> = -2 e2 = sum f^2 - T^2."""
    return -2 * e2(fr)


def kind_of_vector(v: Sequence[int]) -> str:
    """'zero', 'time-like' (<v,v> < 0), 'null', 'space-like' (> 0) for a vector in E12 coordinates."""
    if not any(v):
        return "zero"
    n = form(12, v, v)
    return "time-like" if n < 0 else "null" if n == 0 else "space-like"


def kind_of_frame(fr: Sequence[int]) -> str:
    return kind_of_vector(on_links(fr)) if any(fr) else "zero"


def averaged(frames: Sequence[Sequence[int]]) -> Fraction:
    """<v, v> for m frames added, averaged over the 4^(m-1) relative cyclic alignments:
    -(3/4) T^2 + 5 m when every frame is a ladder [C CRY-1520].  (The sum of frames is by hand: blank III.4.)"""
    vals: list[int] = []
    for sh in itertools.product(range(4), repeat=len(frames) - 1):
        g = [0] * 4
        for j, f in enumerate(frames):
            s = 0 if j == 0 else sh[j - 1]
            for i in range(4):
                g[(i + s) % 4] += int(f[i])
        vals.append(interval(g))
    return Fraction(sum(vals), len(vals))


def light(root: Root, link: int = 0, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """Light as one link: f(alpha) n_link (null; the zero vector when f = 0) [C CRY-1520]."""
    f = day_sum(root, order)
    return tuple(f * x for x in LINKS[link])


def link_turn() -> NDArray[np.int64]:
    """s_10 s_11 s_12 (s_12 first) on E12 simple-root coordinates: the turn of the links, order 4."""
    c_mat = np.array(cartan(12), dtype=np.int64)
    eye = np.eye(12, dtype=np.int64)
    mat = eye.copy()
    for k in (12, 11, 10):
        r = eye[k - 1]
        mat = (eye - np.outer(r, r @ c_mat)) @ mat
    return mat


def link_turn_order() -> int:
    mat, x_mat, n = link_turn(), link_turn(), 1
    while not (x_mat == np.eye(12, dtype=np.int64)).all():
        x_mat, n = mat @ x_mat, n + 1
    return n


def turn_intertwines(root: Root) -> bool:
    """v(C4 alpha) = (s_10 s_11 s_12)^(-1) v(alpha) [C CRY-1512]."""
    m_inv = np.rint(np.linalg.inv(link_turn())).astype(np.int64)
    v = np.array(on_links(frame(root)), dtype=np.int64)
    v2 = np.array(on_links(frame(act(turn_of_four(), root))), dtype=np.int64)
    return bool((m_inv @ v == v2).all())


# ---- the six orders of the four renderings ----------------------------------------------------------
def _b_pieces(order: Sequence[int] = STANDARD_ORDER) -> tuple[NDArray[np.int64], NDArray[np.int64], list[Fraction], list[Fraction]]:
    """Day vector b, C4^-1, and its split b = m + y, m the part fixed by C4 (|m|^2 = 25), y in the A3 of the carriers."""
    from physics.modem.day_sums import day_vector
    b = np.array(day_vector(order), dtype=np.int64)
    c4i = np.rint(np.linalg.inv(turn_of_four())).astype(np.int64)
    m_arr = sum((np.linalg.matrix_power(c4i, i) @ b for i in range(4)), np.zeros(RANK, dtype=np.int64))
    m = [Fraction(int(x), 4) for x in m_arr]
    y = [Fraction(int(bi)) - mi for bi, mi in zip(b, m)]
    return b, c4i, m, y


def renderings_gram(order: Sequence[int] = STANDARD_ORDER) -> list[list[int]]:
    """Gram of the four fixed vectors b_i = C4^(-i) b: first row (30, 24, 22, 24) in the standard cyclic order [C CRY-1470, CRY-1512]."""
    b, c4i, _, _ = _b_pieces(order)
    bs = [np.linalg.matrix_power(c4i, i) @ b for i in range(4)]
    return [[inner(x, y) for y in bs] for x in bs]


def gram_for_cycles(order: Sequence[int] = STANDARD_ORDER) -> list[tuple[Fraction, ...]]:
    """First rows of the Gram of the four renderings for each of the six 4-cycles of the four generation slots.
    b = m + y; y is a regular vector l in the A3 of the carriers a_7, a_8, -theta (coordinates l_1..l_4 summing to 0).
    Rows are (30,24,22,24), (30,21,28,21), (30,25,20,25), each twice [C CRY-1470, CRY-1512]; their mean is the regular
    tetrahedron with c = 20/3 (every off-diagonal 70/3)."""
    _, _, m, y = _b_pieces(order)
    m2 = sum((m[i] * int(CARTAN[i, j]) * m[j] for i in range(RANK) for j in range(RANK)), Fraction(0))
    carriers = [I8[6], I8[7], -np.array(THETA, dtype=np.int64)]
    d = [sum((y[i] * int(CARTAN[i, j]) * int(c[j]) for i in range(RANK) for j in range(RANK)), Fraction(0)) for c in carriers]
    l1 = -sum(((3 - i) * d[i] for i in range(3)), Fraction(0)) / 4
    l_vec = [l1, l1 + d[0], l1 + d[0] + d[1], l1 + d[0] + d[1] + d[2]]
    rows: list[tuple[Fraction, ...]] = []
    for p in itertools.permutations(range(4)):
        if all(p[p[i]] != i for i in range(4)) and all(p[p[p[p[i]]]] == i for i in range(4)):
            vs: list[list[Fraction]] = []
            cur = list(l_vec)
            for _ in range(4):
                vs.append(list(cur))
                cur = [cur[p[k]] for k in range(4)]
            rows.append(tuple(sum((a * c for a, c in zip(vs[0], v)), Fraction(0)) + m2 for v in vs))
    return rows
