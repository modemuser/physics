"""Matter's masses as polynomials inside polynomials (run 2947).

All nine in one line, n the mirrors between the halves (one, or two for the heaviest up quark), k the place on the wheel:

    m^2 = A^2/128 (1 + cos(n half turns + (2n - 1) delta)) (1 + sqrt2^n cos(delta + k/3 of a turn))^4.

It is mass_in_ticks.py's formula: half of n mirrors stays by h_n = 2/sqrt2^n, the two empty places and the count of two mirrors
(swap_count.py) are four, and h_1^4 = 4, h_2^4 times four = 4, so one number stands in front of both kinds.

NESTED. With x = cos delta a cosine of a multiple is a polynomial in x with whole coefficients (Chebyshev 1854), cos 3 delta =
4x^3 - 3x, and one inside the other is again one. For one mirror v = sqrt2 cos(delta + k/3) are the three roots of one cubic,

    2 v^3 - 3 v = sqrt2 cos 3 delta,    (2 v^3 - 3 v)^2 = 1 + cos 6 delta,    m^2 = A^2/128 (1 - x)(1 + v)^4,

and for two

    m^2 = A^2/128 (1 + cos 3 delta)(1 + 2x)^4,    1 + cos 3 delta = (1 + x)(2x - 1)^2.

delta is itself a polynomial in p/E of the ticks, (1 - (p/E)^2)/4. The one step that is none is x = cos delta, the turn at E9.

READ OFF. Koide's two thirds is the cubic's coefficients: sum v = 0, sum v^2 = 3, so sum (1 + v)^2 over (sum (1 + v))^2 is 6/9,
whatever delta. The product of the three 1 + v is (sqrt2 cos 3 delta - 1)/2, nought at delta = 1/24 of a turn; all three kinds lie
just below, and the nearer the lighter their lightest.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Poly = tuple[int, ...]                                                      # whole coefficients, the constant first
CUBIC: Poly = (0, -3, 0, 2)                                                 # number: the double of cos 3f on sqrt2 cos f


def _mt():
    from physics.observer.particles import mass_in_ticks as MT
    return MT


# ------------------------------------------------------------------------------------------------ polynomials

def _times(a: Poly, b: Poly) -> Poly:
    return tuple(int(c) for c in np.convolve(a, b))


def _plus(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [int(x) + int(y) for x, y in zip((*a, *(0,) * (n - len(a))), (*b, *(0,) * (n - len(b))))]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def multiple(n: int) -> Poly:
    """cos(n f) in cos f: twice the cosine times the last, less the one before"""
    before, now = (1,), (0, 1)
    for _ in range(n - 1):
        before, now = now, _plus(_times((0, 2), now), tuple(-c for c in before))
    return now if n else before


def inside(outer: Poly, inner: Poly) -> Poly:
    out: Poly = (0,)
    for c in reversed(outer):
        out = _plus(_times(out, inner), (c,))
    return out


def value(p: Poly, x: float) -> float:
    return float(sum(c * x ** i for i, c in enumerate(p)))


# ------------------------------------------------------------------------------------------------ the cubic

def _x(sector: str) -> float:
    return math.cos(float(_mt().delta(sector)))


def _roots(sector: str) -> list[float]:
    """v of the three places, out of the cubic alone, sorted"""
    c = list(CUBIC)
    c[0] -= math.sqrt(2) * value(multiple(3), _x(sector))                   # number: once round the generations
    return sorted(float(r.real) for r in np.roots(c[::-1]))


def _on_the_wheel(sector: str) -> list[float]:
    MT = _mt()
    return sorted(math.sqrt(2) * math.cos(float(MT.delta(sector)) + MT._turn() * k / 3) for k in range(3))   # number: places


def cubic_error(sector: str) -> float:
    return max(abs(a - b) for a, b in zip(_roots(sector), _on_the_wheel(sector)))


def squared_cubic_error(sector: str) -> float:
    six = value(multiple(6), _x(sector))                                    # number: twice round the generations
    return max(abs(value(CUBIC, v) ** 2 - 1 - six) for v in _on_the_wheel(sector))


def koide() -> Fraction:
    """sum m over (sum sqrt m)^2 for 1 + v, by the cubic's coefficients"""
    _, one, two, three = (Fraction(c, CUBIC[-1]) for c in CUBIC)
    first = -two
    squares = first ** 2 - 2 * one
    n = len(CUBIC) - 1
    assert three == 1
    return (n + 2 * first + squares) / (n + first) ** 2


def massless_at() -> Fraction:
    """delta in turns where the product of the three 1 + v is nought: sqrt2 cos 3 delta = 1"""
    return Fraction(math.acos(1 / math.sqrt(2)) / 3 / _mt()._turn()).limit_denominator(1000)   # number: finer than the answer


def product_error(sector: str) -> float:
    p = math.prod(1 + v for v in _on_the_wheel(sector))
    return abs(p - (math.sqrt(2) * value(multiple(3), _x(sector)) - 1) / 2)  # number: once round the generations


# ------------------------------------------------------------------------------------------------ the masses

def front() -> Fraction:
    """places and count, times h_n^4 over the four ways of C twice squared, times the half of 1 + cos; one for n = 1 and 2"""
    from physics.observer.particles import split_and_join as SJ
    c4 = SJ.way(SJ.ways_in_c()) ** 4                                        # number: C stands twice in m, four times in m^2
    out = {Fraction(n * n) * Fraction(2 ** 4, 2 ** (2 * n)) * c4 / 2 for n in (1, 2)}
    (one,) = out
    return one


def masses(sector: str) -> list[float]:
    """the one line, at A = 1, sorted"""
    MT, d, out = _mt(), float(_mt().delta(sector)), []
    for n, k in MT._ways(sector):
        swap = 1 + math.cos(n * MT._turn() / 2 + (2 * n - 1) * d)
        out.append(math.sqrt(float(front()) * swap) * (1 + math.sqrt(2) ** n * math.cos(d + MT._turn() * k / 3)) ** 2)
    return sorted(out)


def masses_by_polynomials(sector: str) -> list[float]:
    """in x = cos delta and the cubic's roots"""
    x, f = _x(sector), float(front())
    out = [math.sqrt(f * (1 - x)) * (1 + v) ** 2 for v in _roots(sector)]
    if _mt().steps(sector) == 2:                                            # number: two mirrors, on the still place
        out[-1] = math.sqrt(f * (1 + value(multiple(3), x))) * (1 + 2 * x) ** 2   # number: once round the generations
    return out if out == sorted(out) else sorted(out)
