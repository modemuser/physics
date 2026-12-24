"""Two pentagons: the links' side as a five of its own, and the direction that reads charge (run 2834).

The tick splits E8's space into a part of four dimensions read on the links (run 2816) and the ring of four
dimensions with its five corners (run 2826). The twenty roots that live on the links alone (six gluons, the W's two,
the X-like twelve) are the moves between five places there: three colour places and two weak places. Every other
root is a shape on these five and a shape on the ring's five.

Conventions: places 0, 1, 2 are the colour places, 3 and 4 the weak ones; the first is fixed by the least chain of
roots (gluon, gluon, one of the twelve, W) in sorted order. Nothing is put in.

Side: the modem (reads the machine's tick and E8; the kinds only to name the chain).
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.cache import tick_cache
from physics.math import e8
from physics.modem import kind
from physics.modem.stack import still_five

Vec = tuple

_GLUON, _W, _TWELVE = (0, 2, 0), (0, 0, 2), (0, 1, 1)


def _roots() -> list[tuple[int, ...]]:
    return sorted(tuple(int(x) for x in r) for r in e8.ROOTS)


@tick_cache()
def first_places() -> tuple[Vec, Vec, Vec, Vec, Vec]:
    """the five places of the links' side: q_0 - q_1 and q_1 - q_2 gluons, q_2 - q_3 one of the twelve, q_3 - q_4
    a W; <q, q> = 4/5, <q, q'> = -1/5"""
    by = {k: [r for r in _roots() if kind.particle(r).kind == k] for k in (_GLUON, _W, _TWELVE)}
    for a1 in by[_GLUON]:
        for a2 in by[_GLUON]:
            if e8.inner(a1, a2) != -1:
                continue
            for a3 in by[_TWELVE]:
                if e8.inner(a2, a3) != -1 or e8.inner(a1, a3) != 0:
                    continue
                for a4 in by[_W]:
                    if e8.inner(a3, a4) == -1 and e8.inner(a1, a4) == 0 and e8.inner(a2, a4) == 0:
                        chain = (a1, a2, a3, a4)
                        q = [tuple(sum(Fraction(c, 5) * x for c, x in zip((4, 3, 2, 1), col)) for col in zip(*chain))]
                        for a in chain:
                            q.append(tuple(x - y for x, y in zip(q[-1], a)))
                        return tuple(q)
    raise AssertionError("no chain of gluon, gluon, twelve, W")


def first_of(r: Sequence) -> tuple[int, ...]:
    """a vector on the first five: whole numbers on the five places, the least set to 0"""
    z = [still_five._inner(r, q) for q in first_places()]
    low = min(z)
    return tuple(int(k - low) for k in z)


@tick_cache()
def charge_vector_thrice() -> tuple[int, ...]:
    """the vector whose product with a root is three times its charge: 3 (u2 / 2 - b / 6), b the day vector and u2
    the reversed one (the charge vector of ONE-454, as a whole vector)"""
    b, u2, _ = still_five._still()
    return tuple(int(Fraction(3, 2) * Fraction(y) - Fraction(x) / 2) for x, y in zip(b, u2))  # number: the share of the second five


def frames_adding_to(v: Sequence[int], count: int) -> list[tuple[tuple[int, ...], ...]]:
    """every set of two or three roots that add to v"""
    roots = _roots()
    have = set(roots)
    sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
    out = set()
    if count == 2:
        for a in roots:
            if sub(v, a) in have:
                out.add(tuple(sorted((a, sub(v, a)))))
    elif count == 3:
        for a in roots:
            d = sub(v, a)
            if e8.inner(d, d) <= 8:
                for c in roots:
                    if sub(d, c) in have:
                        out.add(tuple(sorted((a, c, sub(d, c)))))
    else:
        raise ValueError("two or three frames")
    return sorted(out)
