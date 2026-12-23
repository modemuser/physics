"""The angle and the boost by one rule (run 2967).

THE RULE is the modem's projection (physics.modem.projection.from_counts), Mercator's map: two counts a and b are read
as one number

    u = (a - b)/(a + b) = tanh phi,      e^(2 phi) = a/b.

THE DAY, thirty ticks, has its even and its odd ticks as the two, each by its squares: 18 and 9 for an electron and for
the proton a down quark is counted with, 20 and 15 for an up quark. They give the equation's angle, delta = (1 - u^2)/4
(one_formula.py): 2/9, 2/9, 12/49.

THE SECOND LOOP, twenty-four ticks, has the electron's steady part and the body's own (steady_and_turning.py): 24 and 24,
24 and 8/3, 24 and 32/3. They give the boost (boost_of_the_wheel.py), k = e^phi: 1, 3, 3/2. Counts are squares and the
rule has 2 phi, so the logarithm and the power are the rule's and not chosen: one tick of three turned over is a mean of
1/3, a square of 1/9, a stretch of 3. Colour and generation are not told, and of a body's three parts only the steady
one is alike tick by tick in all of them.

LEFT PUT IN, in day_and_height.py: that a body is compared with the electron (electron_as_yardstick.py), and one sign,
which way round. The rule was read off after the 3 was known. The size stays 2 to 7 per cent above what the masses ask.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.modem import projection
from physics.observer.particles import part_of_a_whole as PW
from physics.observer.particles import steady_and_turning as SAT

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Pair = tuple[Fraction, Fraction]


def _days(sector: str) -> Pair:
    """the counted body's even and odd ticks, the larger first"""
    from physics.observer.particles import quark_and_its_gluon as QG
    (one,) = {tuple(sorted(PW._in_two(PW._day(v)), reverse=True)) for v in QG.counted_bodies(sector)}
    return Fraction(one[0]), Fraction(one[1])


def _second_loops(sector: str) -> Pair:
    """the electron's steady part and the body's own (electron_as_yardstick.py)"""
    return SAT.split("leptons")[0], SAT.split(sector)[0]


def counts(loop: str, sector: str) -> Pair:
    return {"day": _days, "second loop": _second_loops}[loop](sector)


def _read(loop: str, sector: str) -> projection.Hinge:
    """the modem's projection of the two; it takes whole counts"""
    a, b = counts(loop, sector)
    whole = math.lcm(a.denominator, b.denominator)
    return projection.from_counts(int(b * whole), int(a * whole))


def speed(loop: str, sector: str) -> Fraction:
    return _read(loop, sector).u


def height(loop: str, sector: str) -> float:
    return _read(loop, sector).phi


def angle(sector: str) -> Fraction:
    """delta by the day"""
    return _read("day", sector).interval / 4                                # number: 4 alpha omega = 1 - u^2


def stretch(sector: str) -> Fraction:
    """k = e^phi by the second loop, exact: the projection's clock N is e^(-2 phi)"""
    clock = _read("second loop", sector).N
    root = Fraction(math.isqrt(clock.denominator), math.isqrt(clock.numerator))
    assert root ** 2 == 1 / clock
    return root


def alike_tick_by_tick(sector: str) -> tuple[bool, ...]:
    """is each of (steady, colour, generations) the same at every tick for all colours and generations"""
    return tuple(len(set(part)) == 1 for part in zip(*map(SAT._parts, SAT._bodies(sector))))
