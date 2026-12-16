"""The modem's read-out: the bit of a root at each tick of a day, read against theta (run 2771, out of the tick's label
file).

    g_t(alpha) = <w^t alpha, theta>,   t = 0 .. 29,        g_t(w alpha) = g_(t+1)(alpha)
    (E, Q): E ticks empty (g = 0), Q ticks carrying a bit, E + Q = 30
    <g^2> over the 240 roots and 30 ticks = 1/2 (= 4/rank at rank 8)

The machine only ticks (alpha -> w alpha); the bit is the modem's reading of where the tick has carried a root, against
the highest root theta (the reading direction; a put-in, tests/machine/test_labels.py). Bits are g_t, t = 0..29 (runs
1917 and 1918 used the shift <w^(t+1) a, theta>; day sums, counts and rings do not see the shift).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.cache import freeze
from physics.machine.tick import DAY, STANDARD_ORDER, applied
from physics.math.e8 import CARTAN, I8, ROOTS, THETA, Root, word

_THETA_ROW: NDArray[np.int64] = np.array(THETA, dtype=np.int64) @ CARTAN        # g = _THETA_ROW . (coordinates)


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
