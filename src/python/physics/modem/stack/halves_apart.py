"""Two frames on the stack followed tick by tick: their levels, the gap between them, when they meet (run 2838).

A frame is a root of E8 at a whole level of the stack, (alpha, n). One tick is the nine reflections of affine E8:
s_0 sends (alpha, n) to (s_theta alpha, n + <alpha, theta>), the others act on alpha only [L CRY-034, CRY-1348].
After a day the root is itself again and its level has moved by minus its time part T (the sum of its thirty
bits, the corners' total) [L CRY-056]. So with p the path inside the first day,

    level(alpha, 30 q + s) = -q T + p_s,          level(-alpha, t) = -level(alpha, t),
    gap(t) = gap(0) + level(second, t) - level(first, t)      (the second frame's level less the first's),

and for two halves, a root and its opposite: gap(t) = gap(0) - 2 level(alpha, t), 2 T more every day. A meeting
is a tick at which the gap is nothing: the two frames at one level.

Conventions: ticks are whole and not negative; the level is the stack's own (modem.stack.levels.stack_level_after),
the order of the reflections the one in use. Nothing is put in.

Side: the modem (reads the machine's tick and E8).
"""
from __future__ import annotations

from functools import lru_cache
from typing import Sequence

import numpy as np

from physics.cache import tick_cache
from physics.machine.tick import DAY, applied
from physics.math.e8 import S
from physics.modem.readout import _THETA_ROW

Frame = tuple[tuple[int, ...], int]


@tick_cache()
def _day(root: tuple[int, ...], reflections: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], int], ...]:
    """the root and its level after 0, 1, .., DAY ticks, the level starting at 0"""
    a, n = np.array(root, dtype=np.int64), 0
    out = [(root, 0)]
    for _ in range(DAY):
        for k in reflections:
            if k == 0:
                n += int(_THETA_ROW @ a)
            a = S[k] @ a
        out.append((tuple(int(x) for x in a), n))
    return tuple(out)


def _of(root: Sequence[int]) -> tuple[tuple[tuple[int, ...], int], ...]:
    return _day(tuple(int(x) for x in root), applied())


def frame_after(root: Sequence[int], level: int, ticks: int) -> Frame:
    """(alpha, n) after so many ticks: the root the tick has turned it into, and its level"""
    day = _of(root)
    q, s = divmod(ticks, DAY)
    return day[s][0], level + q * day[DAY][1] + day[s][1]


def level(root: Sequence[int], ticks: int) -> int:
    """the level after so many ticks of a root that starts at level 0"""
    return frame_after(root, 0, ticks)[1]


def stays(root: Sequence[int]) -> bool:
    """is the root back at its level every day (no time part)?"""
    return _of(root)[DAY][1] == 0


@lru_cache(maxsize=4096)
def _path(root: tuple[int, ...], reflections: tuple[int, ...], ticks: int) -> np.ndarray:
    """the levels at ticks 0, 1, .., ticks of a root that starts at level 0"""
    day = _day(root, reflections)
    inside = np.array([n for _, n in day[:DAY]], dtype=np.int64)
    t = np.arange(ticks + 1)
    path = (t // DAY) * day[DAY][1] + inside[t % DAY]
    path.setflags(write=False)
    return path


def _gaps(first: Sequence[int], second: Sequence[int], start: int, ticks: int) -> np.ndarray:
    order = applied()
    return (start + _path(tuple(int(x) for x in second), order, ticks)
            - _path(tuple(int(x) for x in first), order, ticks))


def gaps(first: Sequence[int], second: Sequence[int], start: int, ticks: int) -> tuple[int, ...]:
    """the second frame's level less the first's at ticks 0, 1, .., ticks, the second starting `start` levels
    above the first"""
    return tuple(int(g) for g in _gaps(first, second, start, ticks))


def gap_change_a_day(first: Sequence[int], second: Sequence[int]) -> int:
    """what a day adds to the gap: the first's time part less the second's (twice the root's for two halves)"""
    return level(second, DAY) - level(first, DAY)


def meetings(first: Sequence[int], second: Sequence[int], start: int, ticks: int) -> tuple[int, ...]:
    """the ticks 0 .. ticks at which the two frames sit at one level"""
    return tuple(int(t) for t in np.nonzero(_gaps(first, second, start, ticks) == 0)[0])


def between(gap: int) -> int:
    """the levels strictly between two frames this far apart"""
    return max(abs(gap) - 1, 0)
