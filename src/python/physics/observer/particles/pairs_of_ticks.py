"""The generations' angle as a count over pairs of ticks (run 2949).

Tick t moves a body v by its own value g(t) = <v, a(t)> (hub_ticks), E9's own size, at the place the quarter turns J have
reached on the coil: the step s(t) = g(t) J^t e. The ticks taken one by one and two by two are

    E = sum over the ticks of |s(t)|^2,        m^2/4 = sum over the pairs of (s(t) x s(t'))^2,

the length of a step squared, and the area two steps span squared. Only an even and an odd tick stand at right angles, so
the pairs are the even ticks' squares times the odd ones', and that is Cauchy's and Binet's theorem for the determinant of
the body matrix M = sum of s s^T (body_matrix.py). Both are in one polynomial, M's own,

    x^2 - E x + m^2/4,    nought at the even and at the odd ticks' squares,    delta = pairs / E^2.

A pair has no first and no second tick, a square no sign: no order of the ticks, no start of the day and no gathering of
those at one place, as the path of run 2930 needed. The steps themselves add up to nought after sixty ticks.

NOT SHOWN: why the state turns by the square of an area. Weyl's turn is an area, and in the ticks' order the areas do not add
up to delta (day_of_sixty.in_the_ticks_order). It stands in the third put-in: what counts, counts squared.
"""
from __future__ import annotations

from fractions import Fraction

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Step = tuple[int, int]


def _bm():
    from physics.observer.particles import body_matrix as BM
    return BM


def _day() -> int:
    from physics.observer.particles import day_of_sixty as DS
    return DS.names()["day"]


def bodies(sector: str) -> list:
    return list(_bm()._ht()._bodies(sector))


def own_bodies(sector: str) -> list:
    """a particle's own two halves, fused"""
    from physics.observer.particles import own_halves as OH
    return list(OH.fused(sector))


def tried() -> list:
    """all roots and every particle's own body"""
    return _bm()._roots() + [v for s in _bm()._sectors() for v in own_bodies(s)]


def steps(v, ticks: int | None = None) -> list[Step]:
    """g(t) J^t e, a frame's ticks if not said"""
    g = _bm()._ht().values(v)
    many = ticks or len(g)
    return [(g[t % len(g)] * int(z[0]), g[t % len(g)] * int(z[1])) for t, z in enumerate(_bm()._ends_at(many))]


def _area(a: Step, b: Step) -> int:
    return a[0] * b[1] - a[1] * b[0]


def _ones(ss: list[Step]) -> int:
    return sum(x * x + y * y for x, y in ss)


def _pairs(ss: list[Step]) -> int:
    return sum(_area(a, b) ** 2 for i, a in enumerate(ss) for b in ss[i + 1:])


def ones(v) -> int:
    return _ones(steps(v))


def pairs(v) -> int:
    return _pairs(steps(v))


def angle_of(ss: list[Step]) -> Fraction:
    return Fraction(_pairs(ss), _ones(ss) ** 2)


def pairs_that_count() -> set[tuple[int, int]]:
    """(first, second) tick, even 0 or odd 1, of the pairs that span an area, over all that is tried"""
    out = set()
    for v in tried():
        ss = steps(v)
        out |= {(i % 2, j % 2) for i, a in enumerate(ss) for j, b in enumerate(ss) if _area(a, b)}
    return out


def left_over(v, ticks: int) -> Step:
    """what the steps of so many ticks add up to"""
    x, y = zip(*steps(v, ticks))
    return sum(x), sum(y)


# ------------------------------------------------------------------------------------------------ for the equation

def polynomial(sector: str) -> tuple[int, int, int]:
    """x^2 - E x + pairs, one for all of the sector's bodies"""
    (out,) = {(1, -ones(v), pairs(v)) for v in bodies(sector)}
    return out


def its_roots(sector: str) -> set[int]:
    _, b, c = polynomial(sector)
    return {x for x in range(-b + 1) if x * x + b * x + c == 0}


@mass_cache()
def turn(sector: str, length: int = 2) -> Fraction:
    """one step of the generations by a root of this length squared: delta for matter, 2"""
    (delta,) = {angle_of(steps(v)) for v in bodies(sector)}
    return delta * Fraction(length, 2)


@mass_cache()
def closes(sector: str) -> bool:
    return all(not any(left_over(v, _day())) for v in bodies(sector))
