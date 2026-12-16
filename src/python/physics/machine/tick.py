"""The machine: the tick w, its bits, its counts, the ring of nine, the latch, the turns of three and four.

The four durations live in physics.math.alphabet (14 Dec): the tick ℵ (aleph), one step of time, one turn of the nine
reflections; the hour ℷ (gimel) = HOUR = ℸ/3 = 10 ticks; the day ℸ (daleth) = DAY = 30 ticks, which leaves one frame
(a holon ρ, one level of the stack); the year ℶ (beth) = YEAR = 4ℸ = 120 ticks, four frames, one on each of E12's four
links (and the sum of E9's squared marks); what lives a year is a body δ.
The day's thirty is also E8's Coxeter number; the day's element is a different element of the same order.

Paper, Part I section 1:
    w = s_0 s_1 ... s_8,  w^30 = 1 on E8,  w^30 alpha = alpha + f(alpha) delta on the stack, f(alpha) = <alpha, b>
    g_t(alpha) = <w^t alpha, theta>,  g_t(w alpha) = g_{t+1}(alpha),  level_{t+1} = level_t - g_t.

Conventions (see e8.py): words apply the FIRST listed factor first.  The default order is the standard
one of runs 1912 and 1914, node order (4,2,3,5,1,6,7,8,0) as applied (matrix s_0 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4);
the paper's literal "s_0 s_1 ... s_8" as a matrix is the application order (8,7,...,0), LITERAL_ORDER.
All 256 orders (one per orientation of E9's diagram) are conjugate, CRY-258.  Bits are g_t = <w^t a, theta>, t = 0..29
(runs 1917 and 1918 used the shift <w^(t+1) a, theta>; day sums, counts and rings do not see the shift).
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.cache import freeze
from physics.math.e8 import CARTAN, I8, ROOTS, S, THETA, Root, act, inner, matrix_order, orbits, word
from physics.math.counts import DAY, HOUR, RANK, REFLECTIONS, YEAR

STANDARD_ORDER: tuple[int, ...] = (4, 2, 3, 5, 1, 6, 7, 8, 0)
LITERAL_ORDER: tuple[int, ...] = (8, 7, 6, 5, 4, 3, 2, 1, 0)
# DAY (ℸ, the day: thirty ticks), YEAR (ℶ, the year: four days, a day in each of the four frames of the turn of four on
# E8, 120 ticks; what lives a year is a body δ, the observer's period under the default link order, observer.spacetime.durations)
# and HOUR (ℷ, the hour, ℸ/3: ten ticks) are read from physics.math.counts, the alphabet's letters too.
_THETA_ROW: NDArray[np.int64] = np.array(THETA, dtype=np.int64) @ CARTAN        # g = _THETA_ROW . (coordinates)


def applied(order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """The reflections the tick applies, read from config 'tick_element' at call time: the nine in the given order
    (the tick w, E9's Coxeter element, the default), or with E9's node 0 taken back, 'eight reflections' (E8's own
    Coxeter element c' = s_theta w when node 0 is applied last; run 2597)."""
    from physics import config
    assert sorted(order) == list(range(REFLECTIONS))
    element = config.get("tick_element")
    if element == "nine reflections":
        return tuple(order)
    if element == "eight reflections":
        return tuple(k for k in order if k != 0)
    raise ValueError(f"tick_element is 'nine reflections' or 'eight reflections', not {element!r}")


def tick_matrix(order: Sequence[int] = STANDARD_ORDER) -> NDArray[np.int64]:
    """w: the nine reflections once each, in the given application order (CRY-246); E8's Coxeter element under
    config tick_element = 'eight reflections' (applied)."""
    return word(applied(order))


def tick_order(order: Sequence[int] = STANDARD_ORDER) -> int:
    """Order of w on E8: 30 for every one of the 256 orders [C CRY-246]."""
    return matrix_order(tick_matrix(order))


def all_orders() -> list[tuple[int, ...]]:
    """The 256 application orders of the nine reflections, one per orientation of E9's tree diagram."""
    edges = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1)]
    orders: set[tuple[int, ...]] = set()
    for orient in itertools.product((0, 1), repeat=len(edges)):
        succ: dict[int, list[int]] = {n: [] for n in range(REFLECTIONS)}
        indeg = {n: 0 for n in range(REFLECTIONS)}
        for (u, v), s in zip(edges, orient):
            a, b = (u, v) if s == 0 else (v, u)
            succ[a].append(b)
            indeg[b] += 1
        out: list[int] = []
        ready = sorted(n for n in indeg if indeg[n] == 0)
        while ready:
            n = ready.pop(0)
            out.append(n)
            for m in succ[n]:
                indeg[m] -= 1
                if indeg[m] == 0:
                    ready.append(m)
            ready.sort()
        orders.add(tuple(out))
    return sorted(orders)


def _powers(order: tuple[int, ...]) -> tuple[NDArray[np.int64], ...]:
    return _powers_of(applied(order))


@lru_cache(maxsize=None)
def _powers_of(reflections: tuple[int, ...]) -> tuple[NDArray[np.int64], ...]:
    """w^0 .. w^DAY, cached on the reflections actually applied (so a change of tick_element is never stale)."""
    w_mat = word(reflections)
    p_list: list[NDArray[np.int64]] = [I8]
    for _ in range(DAY):
        p_list.append(w_mat @ p_list[-1])
    return freeze(tuple(p_list))


def day_vector(order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """b = sum_{t<30} w^(-t) theta, so that f(alpha) = <alpha, b> [L CRY-056].
    Standard order: (3,6,8,15,10,6,3,1), <b,b> = 30, w b = b."""
    winv = word(tuple(reversed(applied(order))))
    x, b = np.array(THETA, dtype=np.int64), np.zeros(RANK, dtype=np.int64)
    for _ in range(DAY):
        b += x
        x = winv @ x
    return tuple(int(v) for v in b)


def day_sum(root: Root, order: Sequence[int] = STANDARD_ORDER) -> int:
    """f(alpha) = <alpha, b>: the signed bits added over a day [C CRY-1508]."""
    return inner(root, day_vector(order))


def alternating_sum(root: Root, order: Sequence[int] = STANDARD_ORDER) -> int:
    """s2 = sum_t (-1)^t g_t over a day, t = 0..29: the bits' wave of period two (run 2452). With the day sum
    f = -6 Y it carries s2 = 30 T3, and the seesaw's momentum is f s2 / 15 (tests/modem/test_seesaw.py)."""
    return sum(g if t % 2 == 0 else -g for t, g in enumerate(bits(root, order)))


def bits(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """The thirty bits g_t = <w^t alpha, theta>, t = 0..29 [L CRY-1480]."""
    p_list = _powers(tuple(order))
    a = np.array(root, dtype=np.int64)
    return tuple(int(_THETA_ROW @ (p_list[t] @ a)) for t in range(DAY))


def counts(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, int]:
    """(E, Q): E ticks empty (bit 0), Q ticks carrying a bit, E + Q = 30 [C CRY-1508]."""
    g = bits(root, order)
    empty = sum(1 for x in g if x == 0)
    return empty, DAY - empty


def mean_square_bit(order: Sequence[int] = STANDARD_ORDER) -> Fraction:
    """Mean of g^2 over all 240 roots and 30 ticks: 1/2 (= 4/rank at rank 8) [C CRY-1208]."""
    tot = sum(x * x for r in ROOTS for x in bits(r, order))
    return Fraction(tot, len(ROOTS) * DAY)


def level_after(root: Root, ticks: int, order: Sequence[int] = STANDARD_ORDER) -> int:
    """Paper's level: level_(t+1) = level_t - g_t, starting at 0: minus the sum of g_0..g_(t-1)."""
    g = bits(root, order)
    return -sum(g[t % DAY] for t in range(ticks))


def stack_level_after(root: Root, ticks: int, order: Sequence[int] = STANDARD_ORDER) -> int:
    """The level by the actual action on the stack (alpha, n) of E9: s_0 sends (alpha, n) to
    (s_theta alpha, n + <alpha, theta>), the other s_k act on alpha only [L CRY-034, CRY-1348].
    Agrees with level_after on whole days; inside a day it carries the bit one tick later
    (increment at tick t is -g_(t+1)), so the two differ by g_0 - g_t. Under tick_element = 'eight reflections' node 0
    is not applied and the level never moves."""
    a, n = np.array(root, dtype=np.int64), 0
    reflections = applied(order)
    for _ in range(ticks):
        for k in reflections:
            if k == 0:
                n += int(_THETA_ROW @ a)
            a = S[k] @ a
    return n


def level_after_a_day(root: Root, order: Sequence[int] = STANDARD_ORDER) -> int:
    """n -> n - f over a day [L CRY-056]."""
    return stack_level_after(root, DAY, order)


def rings(order: Sequence[int] = STANDARD_ORDER) -> list[list[Root]]:
    """The rings (orbits) of w on the 240 roots: 23 of them [C CRY-1508]."""
    return orbits(tick_matrix(order))


# ---- the ring of nine and the flip ------------------------------------------------------------
RING_ORDER = (1, 3, 4, 5, 6, 7, 8, 0)     # all reflections but s_2: a chain of eight nodes (A8), as applied


def ring_of_nine() -> NDArray[np.int64]:
    """R9 = the nine reflections but s_2, the Coxeter element of the chain 0-8-7-6-5-4-3-1: order 9 [C CRY-1506]."""
    return word(RING_ORDER)


def tick_from_ring() -> NDArray[np.int64]:
    """tick = R9 s_2 (s_2 applied first) [C CRY-1507]; order 30."""
    return ring_of_nine() @ S[2]


def ring_lengths_of_nine() -> dict[int, int]:
    """{ring length: number of rings} of R9 on the 240 roots: {9: 26, 3: 2} [C CRY-1507]."""
    out: dict[int, int] = {}
    for r in orbits(ring_of_nine()):
        out[len(r)] = out.get(len(r), 0) + 1
    return out


# ---- the latch, the turn of three, the turn of four -------------------------------------------
def latch_frame(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """The latch's frame (A+x, A+y, A-x, A-y): the day sums of alpha, s_1 alpha, s_1 s_2 alpha, s_2 alpha
    [L CRY-1472; C CRY-1435].  Returned as the four numbers (Fractions) in that order."""
    b = day_vector(order)
    imgs = [root, act(S[1], root), act(S[1] @ S[2], root), act(S[2], root)]
    f0, f1, f2, f3 = (Fraction(inner(x, b)) for x in imgs)
    return (f0, f1, f2, f3)


def latch_parts(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[Fraction, Fraction, Fraction]:
    """(A, x, y) with the latch's frame (A+x, A+y, A-x, A-y)."""
    f0, f1, f2, _f3 = latch_frame(root, order)
    a_val = (f0 + f2) / 2
    return a_val, f0 - a_val, f1 - a_val


def turn_of_three() -> NDArray[np.int64]:
    """P = s_7 s_8 (s_7 first): the turn of three on the generations; order 3 [L CRY-809]."""
    return S[7] @ S[8]


def turn_of_four() -> NDArray[np.int64]:
    """C4 = s_0 s_8 s_7 = s_theta s_8 s_7 (s_7 first): order 4 [C CRY-1468, CRY-1470]."""
    return S[0] @ S[8] @ S[7]


def generations(root: Root) -> tuple[Root, ...]:
    """The four roots C4^i alpha, i = 0..3 (for a matter root, its four generations)."""
    c4_mat = turn_of_four()
    out: list[Root] = []
    x = root
    for _ in range(4):
        out.append(x)
        x = act(c4_mat, x)
    return tuple(out)


def generation_day_sums(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """f(C4^i alpha), i = 0..3: for a matter root they are F, F+1, F+2, F+3 in some order [C CRY-1468, CRY-1470]."""
    b = day_vector(order)
    return tuple(inner(x, b) for x in generations(root))
