"""The day sums: the bits of a root added over a day, plain and alternating, and the frames built of them (run 2771, out
of the tick's label file).

    b = sum_(t<30) w^(-t) theta,     f(alpha) = <alpha, b> = sum_t g_t(alpha)     [L CRY-056; C CRY-1508]
    s2(alpha) = sum_t (-1)^t g_t(alpha)                                          the wave of period two (run 2452)
    the latch's frame (A+x, A+y, A-x, A-y) = (f(alpha), f(s_1 alpha), f(s_1 s_2 alpha), f(s_2 alpha))
                                                                                 [L CRY-1472; C CRY-1435]
    f(C4^i alpha), i = 0..3: for a matter root F, F+1, F+2, F+3 in some order    [C CRY-1468, CRY-1470]

Standard order: b = (3,6,8,15,10,6,3,1), <b,b> = 30, w b = b. Sums of the modem's read-out (physics.modem.readout).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np

from physics.machine.tick import DAY, STANDARD_ORDER, applied
from physics.math.e8 import S, THETA, Root, act, inner, word
from physics.math.e8.turns import generations
from physics.modem.readout import bits


def day_vector(order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """b = sum_{t<30} w^(-t) theta, so that f(alpha) = <alpha, b> [L CRY-056].
    Standard order: (3,6,8,15,10,6,3,1), <b,b> = 30, w b = b."""
    return _day_vector_of(tuple(applied(order)))


@lru_cache(maxsize=None)
def _day_vector_of(reflections: tuple[int, ...]) -> tuple[int, ...]:
    """The day vector of the tick that applies these reflections: made once for each tick."""
    winv = word(tuple(reversed(reflections)))
    x, b = np.array(THETA, dtype=np.int64), np.zeros(len(THETA), dtype=np.int64)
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


def generation_day_sums(root: Root, order: Sequence[int] = STANDARD_ORDER) -> tuple[int, ...]:
    """f(C4^i alpha), i = 0..3: for a matter root they are F, F+1, F+2, F+3 in some order [C CRY-1468, CRY-1470]."""
    b = day_vector(order)
    return tuple(inner(x, b) for x in generations(root))
