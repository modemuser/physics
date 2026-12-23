"""Every tick stands at a right angle to the last one (run 2954).

Tick t moves a body by its own value g(t) along J^t e, J a quarter turn (pairs_of_ticks.py). So each step is at a right
angle to the last, on every root and every body, and the ticks draw one figure: a rectangle, the even ticks along one
side and the odd ticks along the other, with the sides' squares the even and the odd sum of g^2. Then

    E        is the diagonal squared (Pythagoras),
    m/2      is the area, so E^2 - p^2 = m^2,
    delta    = (area)^2/(diagonal)^4 = cos^2 f sin^2 f = b(2f) b(2f + half a turn),

f the diagonal's angle to a side and b(x) = cos^2(x/2) the bracket the masses are made of (row_of_brackets.py): the
angle of the generations is itself two brackets of the figure's one angle.

THE RIGHT ANGLE IS NOT PUT IN. A state that is back with its shift needs J^2 = -1 (one_plane.py). It is asked here a
second time: of the sixtieths of a round a tick might turn, only a quarter round, one way or the other, gives E^2 - p^2
= m^2 on all vectors.

WHAT IS LEFT. The even ticks lie along one line, and still their squares add and not their lengths. If all ticks were at
right angles to each other the areas would be nearly a half for every body. And that the wheel turns by the square of
the area's share, not by the share, is not shown. Both stay in the last put-in.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-6


def _pt():
    from physics.observer.particles import pairs_of_ticks as PT
    return PT


def each_at_a_right_angle_to_the_last() -> bool:
    return all(a[0] * b[0] + a[1] * b[1] == 0 for v in _pt().tried() for s in (_pt().steps(v),) for a, b in zip(s, s[1:]))


def _squares(vectors) -> np.ndarray:
    return np.array([_pt()._bm()._ht().values(v) for v in vectors], dtype=float) ** 2


def angles_that_give_the_mass() -> tuple[int, ...]:
    """sixtieths of a round from tick to tick for which four times the areas squared are E^2 - p^2 on all roots and bodies"""
    from physics.math import alphabet
    from physics.observer.particles import one_formula as F
    vectors, round_ = _pt().tried(), _pt()._day()
    want = np.array([F.energy(v) ** 2 - F.momentum(v) ** 2 for v in vectors], dtype=float)
    g = _squares(vectors)
    s, t = np.triu_indices(g.shape[1], 1)
    pairs, one = g[:, s] * g[:, t], float(alphabet.turn()) / round_
    return tuple(k for k in range(round_) if np.abs(4 * pairs @ np.sin((t - s) * k * one) ** 2 - want).max() < TOL)


def _body(sector: str):
    return _pt().bodies(sector)[0]


def sides_squared(sector: str) -> tuple[int, int]:
    s = _pt().steps(_body(sector))
    return sum(x * x for x, _ in s), sum(y * y for _, y in s)


def diagonal_squared(sector: str) -> int:
    return sum(sides_squared(sector))


def area_squared(sector: str) -> int:
    a, b = sides_squared(sector)
    return a * b


def energy(sector: str) -> int:
    from physics.observer.particles import one_formula as F
    return F.energy(_body(sector))


def mass_squared(sector: str) -> int:
    from physics.observer.particles import one_formula as F
    v = _body(sector)
    return F.energy(v) ** 2 - F.momentum(v) ** 2


def delta(sector: str) -> Fraction:
    from physics.observer.particles import one_formula as F
    return F.phase(sector)


def by_brackets(sector: str) -> float:
    from physics.math import alphabet
    from physics.observer.particles import row_of_brackets as RB
    a, b = sides_squared(sector)
    f = math.atan2(math.sqrt(b), math.sqrt(a))
    return RB.bracket(2 * f) * RB.bracket(2 * f + float(alphabet.turn()) / 2)


def with_all_at_right_angles(sector: str) -> float:
    """every pair of ticks spanning its full area, over E^2"""
    (g,) = _squares([_body(sector)])
    return float((g.sum() ** 2 - (g ** 2).sum()) / 2 / g.sum() ** 2)
