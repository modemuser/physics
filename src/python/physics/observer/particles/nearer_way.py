"""Which way round the boost goes: the way that moves the three generations less (run 2972).

TWO WAYS. A boost multiplies the lightest generation by k and the middle one by 1/k, or the other way about. An exchange
of the two generations turns the boost over and the angle with it (part_of_a_whole.py), and the masses are the same; the
boost alone turned over gives others. So no symmetry says which, and until this run the sign was put in.

THE LEAST IS MOVED is the equation's second sentence (nearest_point.py). Take the three amplitudes, the roots of the
masses, l and d the lighter and the middle one, and r the boost of an amplitude. The other way moves them further by

    (d^2 - l^2)(r - 1)^3 (r + 1)/r^2

in squares, above nought for every boost, since the middle one is the heavier. Their product stays, so the two are drawn
together or pushed apart, and together is nearer. It is the way in use. Masses, their squares or one over their roots
say the same, by the distance and by the sum.

A NEW PLACE for the sentence: it was used for turns, in E9's own form; here it is used for the amplitudes of three
generations, with the plain sum of squares.
"""
from __future__ import annotations

import math

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
WAYS = (1, -1)
AMPLITUDE = 0.5                                                         # number: a mass is an amplitude squared


def _before(sector: str) -> tuple[float, ...]:
    """the central equation's masses at A = 1 on the places k = 0, 1, 2"""
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import row_of_brackets as RB
    return tuple(RB.masses(sector, float(F.phase(sector))))


def _size(sector: str) -> float:
    from physics.observer.particles import one_rule_two_loops as OR
    return float(OR.stretch(sector))


def boosted(sector: str, way: int, k: float | None = None) -> tuple[float, ...]:
    """by k, the package's own if none is given, this way or the other"""
    from physics.observer.particles import boost_of_the_wheel as BW
    size = _size(sector) if k is None else k
    return tuple(m * size ** (way * g) for m, g in zip(_before(sector), BW.on_the_wheel(sector)))


def moved(sector: str, way: int, k: float | None = None, power: float = AMPLITUDE) -> float:
    """squared, how far the three are moved, each mass to the power"""
    return math.fsum((a ** power - b ** power) ** 2 for a, b in zip(boosted(sector, way, k), _before(sector)))


def added(sector: str, way: int, power: float = AMPLITUDE) -> float:
    return math.fsum(m ** power for m in boosted(sector, way))


def way(sector: str, k: float | None = None) -> int:
    """the nearer; if nothing is moved both are the same"""
    return min(WAYS, key=lambda w: moved(sector, w, k))


def other_less_this(l, d, r):
    """squared distances for amplitudes l and d and a boost r of an amplitude: l down and d up, less l up and d down"""
    def far(x, by):
        return (x * by - x) ** 2
    return far(l, 1 / r) + far(d, r) - far(l, r) - far(d, 1 / r)


def off_when_the_boost_alone_is_turned_over(sector: str) -> float:
    return max(abs(a / b - 1) for a, b in zip(sorted(boosted(sector, 1)), sorted(boosted(sector, -1))))
