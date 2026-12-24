"""A frame's own clock: its period under the tick, and the level it gains in one turn (run 2845).

Nothing is put in.

Side: the modem.
"""
from __future__ import annotations

from typing import Sequence

from physics.cache import tick_cache
from physics.math import counts
from physics.modem.stack import halves_apart


@tick_cache()
def _period(root: tuple) -> int:
    for t in (1, 2, 3, 5, 6, 10, 15, counts.DAY):  # number: the divisors of the day of thirty
        if halves_apart.frame_after(root, 0, t)[0] == root:
            return t
    raise ValueError("the tick has period thirty")


def period(root: Sequence[int]) -> int:
    """the least number of ticks after which the tick has turned the root into itself"""
    return _period(tuple(int(x) for x in root))


def levels_a_day(root: Sequence[int]) -> int:
    return halves_apart.frame_after(tuple(root), 0, counts.DAY)[1]


def ticks_for(root: Sequence[int], turns: int) -> int:
    """the ticks in so many levels' worth of the root's own turns: the day's thirty over its levels a day, each"""
    a_day = abs(levels_a_day(root))
    if not a_day:
        raise ValueError("a frame without a time part gains no level")
    ticks, rest = divmod(counts.DAY * turns, a_day)
    if rest:
        raise ValueError("not a whole number of ticks")
    return ticks
