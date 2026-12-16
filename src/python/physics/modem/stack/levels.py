"""The stack's level of a root: where on E9's stack (alpha, n) the tick has carried it (run 2771, out of the tick's label
file).

    level_(t+1) = level_t - g_t,  level_0 = 0                         (the paper's level, from the read-out's bits)
    s_0 (alpha, n) = (s_theta alpha, n + <alpha, theta>), s_k (alpha, n) = (s_k alpha, n)   [L CRY-034, CRY-1348]
    over a day: n -> n - f(alpha)                                     [L CRY-056]

The two agree on whole days; inside a day the stack carries the bit one tick later (increment at tick t is -g_(t+1)),
so they differ by g_0 - g_t.
"""
from __future__ import annotations

from typing import Sequence

import numpy as np

from physics.machine.tick import DAY, STANDARD_ORDER, applied
from physics.math.e8 import S, Root
from physics.modem.readout import _THETA_ROW, bits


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
