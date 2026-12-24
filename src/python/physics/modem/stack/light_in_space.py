"""Light on the four links: the ray that reads charge and the directions across it (run 2841).

The links carry the form sum c_i d_i - (sum c)(sum d) (still_five.link_form), the form of space-time at E12. The
vector k = (1, 1, 1, -1), the neutrino's landing (still_five.NEUTRAL_LIGHT), is light-like, and its product with a
frame's landing is three times the frame's charge. The directions at right angles to k, with k itself set aside,
are light's polarisations.

Nothing is put in.

Side: the modem.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.modem.stack import still_five

Vec = tuple


def ray() -> Vec:
    """the light-like vector on the links whose product with a frame is three times its charge"""
    return tuple(still_five.NEUTRAL_LIGHT)


def partner() -> Vec:
    """the other colourless light-like direction: the tick carries the ray to it and back"""
    return (0, 0, 0, 1)


def _rank(rows: list[list[Fraction]]) -> int:
    rows = [list(map(Fraction, r)) for r in rows]
    rank = 0
    for col in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col] != 0:
                f = rows[i][col] / rows[rank][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def _units() -> list[Vec]:
    return [tuple(int(i == j) for j in range(4)) for i in range(4)]


def across_dimension() -> int:
    """the dimension of the vectors on the links at right angles to the ray"""
    return 4 - _rank([[still_five.link_form(ray(), u) for u in _units()]])


def along_the_ray(c: Sequence) -> bool:
    return _rank([list(c), list(ray())]) <= 1


def polarisations_dimension() -> int:
    """the directions across the ray with the ray itself set aside (it is at right angles to itself)"""
    assert still_five.link_form(ray(), ray()) == 0
    return across_dimension() - 1
