"""A photon passed between two bodies (run 2844).

A body is a frame of the stack: (root, level). A half of the photon is a pair (f, -f) k levels apart (photon.py);
as frames, (f, m) + (-f, k - m) is k levels and nothing else (CRY-1930). A body (a, n) can give off f first when
a - f is a root, that is <a, f> = 1, and the opposite first when <a, f> = -1; after both it is (a, n - k).

Nothing is put in.

Side: the modem.
"""
from __future__ import annotations

from typing import Sequence

from physics.modem.stack import halves_charge

Root = tuple
Frame = tuple


def gives_off(a: Sequence[int], level: int, f: Sequence[int], k: int, first_at: int = 0):
    """the body (a, level) gives off the pair of f, k levels in all: (the frame between, the frame after), or
    None when it can give neither half first"""
    a, f = tuple(a), tuple(f)
    p = halves_charge.product(a, f)
    if p == 1:
        between = (tuple(x - y for x, y in zip(a, f)), level - first_at)
    elif p == -1:
        between = (tuple(x + y for x, y in zip(a, f)), level - first_at)
    else:
        return None
    return between, (a, level - k)


def ways(a: Sequence[int], halves: Sequence[Sequence[int]]) -> tuple[int, int]:
    """(how many of the halves the body can give off frame first, how many opposite first); a half that is the
    body itself or its opposite counts twice, as its product does"""
    products = [halves_charge.product(a, f) for f in halves]
    return sum(p for p in products if p > 0), -sum(p for p in products if p < 0)


def strength(a: Sequence[int]) -> int:
    """the two ways' difference, the same for every one of the photon's sets: three times the body's charge"""
    return halves_charge.product(halves_charge.charge_thrice(), a)


def weight(a: Sequence[int], b: Sequence[int]) -> int:
    """the weight of a photon passed between two bodies: the product of their strengths, nine times Q Q'"""
    return strength(a) * strength(b)


def passed(giver: Frame, taker: Frame, k: int) -> tuple[Frame, Frame]:
    """a photon of k levels leaves the giver and joins the taker"""
    (a, n), (b, m) = giver, taker
    return (tuple(a), n - k), (tuple(b), m + k)
