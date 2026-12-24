"""The hand of a set of light's halves, and the one sense of the machine's clocks (run 2842).

A frame's five corner numbers c_j (ring_five.address) give, for each plane of the pentagon, a number of the
fifth roots of one: z_n = sum_j c_j zeta^(n j), n = 1 for the plane the tick turns by a fifth, n = 2 for the one it
turns by two fifths. For a set of four charged half-lights a and one neutrino half-light nu the quantity

    (sum_a z_n(a)^2) * z_n(nu)^3

is unchanged when the pentagon is turned and goes to its conjugate when it is reflected; the sign of its imaginary
part is the set's hand in that plane. Arithmetic is whole: a number of the fifth roots is five whole coefficients,
and the sign of N_1 sin 72 + N_2 sin 144 is the sign of N_1 phi + N_2 (phi the golden ratio).

The overall sign of each hand is a convention (the hand +1 is the one named so here); that mirror partners have
opposite hands is not.

Side: the modem.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.modem.stack import ring_five, still_five

Five = tuple


def _times(a: Five, b: Five) -> Five:
    out = [0] * 5
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[(i + j) % 5] += x * y
    return tuple(out)


def _power(a: Five, n: int) -> Five:
    out = (1, 0, 0, 0, 0)
    for _ in range(n):
        out = _times(out, a)
    return out


def _plus(a: Five, b: Five) -> Five:
    return tuple(x + y for x, y in zip(a, b))


def harmonic(r: Sequence[int], plane: int) -> Five:
    """sum_j c_j zeta^(plane j) as five whole coefficients of the powers of zeta"""
    c = ring_five.address(r)[4:]
    out = [0] * 5
    for j in range(5):
        out[(plane * j) % 5] += c[j]
    return tuple(out)


def _sign_of_imaginary(a: Five) -> int:
    """the sign of the imaginary part of sum_m a_m zeta^m = (a_1 - a_4) sin 72 + (a_2 - a_3) sin 144"""
    n1, n2 = a[1] - a[4], a[2] - a[3]
    big, root = 2 * n2 + n1, n1                      # 2 (n1 phi + n2) = big + root sqrt 5
    if big == 0 and root == 0:
        return 0
    if big >= 0 and root >= 0:
        return 1
    if big <= 0 and root <= 0:
        return -1
    return (1 if big > 0 else -1) if big * big > 5 * root * root else (1 if root > 0 else -1)


def _split(frames: Sequence[Sequence[int]]) -> tuple[list, list]:
    charged = [r for r in frames if ring_five.address(r)[:3] == (0, 0, 0)]
    neutral = [r for r in frames if ring_five.address(r)[:3] != (0, 0, 0)]
    return charged, neutral


def hand(frames: Sequence[Sequence[int]], plane: int = 1) -> int:
    """+1, -1 or 0: the hand of a set of charged half-lights and neutrino half-lights in one plane of the pentagon"""
    charged, neutral = _split(frames)
    squares = (0,) * 5
    for a in charged:
        squares = _plus(squares, _power(harmonic(a, plane), 2))
    cubes = (0,) * 5
    for nu in neutral:
        cubes = _plus(cubes, _power(harmonic(nu, plane), 3))
    return _sign_of_imaginary(_times(squares, cubes))


def hand_all_alike(frames: Sequence[Sequence[int]], plane: int = 1) -> int:
    """the same with the five halves not told apart: (sum z^2) (sum z^3)"""
    squares, cubes = (0,) * 5, (0,) * 5
    for a in frames:
        squares = _plus(squares, _power(harmonic(a, plane), 2))
        cubes = _plus(cubes, _power(harmonic(a, plane), 3))
    return _sign_of_imaginary(_times(squares, cubes))


def _apply(g, v: Sequence) -> tuple:
    return tuple(sum(int(g[i][j]) * Fraction(v[j]) for j in range(8)) for i in range(8))


def _sense(g, vectors: Sequence[Sequence]) -> int:
    """+1 if g carries the vectors round in their own order (up to one sign for all), -1 if it reverses the order"""
    where = []
    for v in vectors:
        image = _apply(g, v)
        where.append(next(k for k, u in enumerate(vectors)
                          if image == tuple(u) or image == tuple(-x for x in u)))
    n = len(vectors)
    if all((where[i] - where[0]) % n == i for i in range(n)):
        return 1
    if all((where[0] - where[i]) % n == i for i in range(n)):
        return -1
    raise ValueError("neither a turn nor a reflection")


def senses(g) -> tuple[int, int]:
    """(what g does to the pentagon's five places, what it does to the three colour weights): +1 a turn, -1 a
    reflection"""
    return _sense(g, ring_five.places()), _sense(g, still_five._still()[2])


def times(a: Five, b: Five) -> Five:
    """the product of two numbers of the fifth roots of one, each as five whole coefficients"""
    return _times(a, b)


def sign_of_imaginary(a: Five) -> int:
    """the sign of the imaginary part of a number of the fifth roots of one"""
    return _sign_of_imaginary(a)
