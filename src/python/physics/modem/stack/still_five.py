"""E8's roots on the four links by the tick's own still part (run 2816; the map is CRY-1836's, run 2155).

The tick w keeps one vector of E8's space, the day vector b (<b, b> = 30), reverses one, u2 (<u2, u2> = 2), and turns
one plane by a third of a turn, the plane of thirds (six roots, an A2). These four dimensions are the still space V4.
On it the tick keeps every form c1 |P1 x|^2 + c2 |P2 x|^2 + c3 |P3 x|^2 (P1, P2, P3 the parts along b, u2 and in the
plane). The five weights

    c_k = b/15 - w_k (k = 1, 2, 3; w_k the plane's three weights, turned into each other),   c_4, c_5 = -b/10 +- u2/2

are all light-like for exactly one such form up to scale, q5 = -5 |P1|^2 + 3 |P2|^2 + |P3|^2, and c_1, c_2, c_3, -c_4
then have the products of the four null links (0 with themselves, -1 with each other). So n_k -> c_k, n_4 -> -c_4
carries the links onto the still space, and a root's part there is a sum of links:

    P_V4(r) = x_1 c_1 + x_2 c_2 + x_3 c_3 - x_4 c_4,        links_of(r) = (x_1, x_2, x_3, x_4).

The tick then acts on the links as n_1 -> n_2 -> n_3 -> n_1, n_4 -> n_1 + n_2 + n_3 - n_4 (turned).

Conventions: b and u2 with positive coordinates on the simple roots; the three weights in the order the tick turns
them. Nothing is put in: the tick and E8's form are the package's.

Side: the modem (reads the machine's tick and E8; no names).
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from physics.cache import tick_cache
from physics.math import counts
from physics.machine import tick
from physics.math import e8

Vec = tuple[Fraction, ...]
Q5 = (Fraction(-5), Fraction(3), Fraction(1))     # the form's three weights on the parts along b, u2, the plane


# the Cartan matrix's own entries that are not nought: (i, j, whole number)
_LINKS = tuple((i, j, int(e8.CARTAN[i][j])) for i in range(8) for j in range(8) if e8.CARTAN[i][j])


def _inner(u: Sequence, v: Sequence) -> Fraction:
    u, v = [Fraction(x) for x in u], [Fraction(x) for x in v]
    return sum((u[i] * c * v[j] for i, j, c in _LINKS if u[i] and v[j]), Fraction(0))


def _apply(m, v: Sequence) -> Vec:
    return tuple(sum((int(m[i][j]) * Fraction(v[j]) for j in range(8)), Fraction(0)) for i in range(8))


@tick_cache()
def _still() -> tuple[Vec, Vec, tuple[Vec, Vec, Vec]]:
    """(b, u2, the three weights of the plane of thirds in the order the tick turns them)"""
    import sympy as sp
    w = sp.Matrix(tick.tick_matrix().tolist())
    out = []
    for sign, norm in ((1, counts.DAY), (-1, 2)):
        (v,) = (w - sign * sp.eye(8)).nullspace()
        v = tuple(Fraction(int(sp.Rational(x).p), int(sp.Rational(x).q)) for x in v)
        scale = Fraction(norm) / _inner(v, v)
        root = Fraction(int(sp.sqrt(sp.Rational(scale.numerator, scale.denominator))))
        assert root * root == scale
        v = tuple(root * x for x in v)
        # the sign from the reader theta, which every change of the reflections' order keeps (not from the
        # coordinates, which do not follow such a change: in 88 of 256 orders that read charge as neither +3Q nor -3Q)
        toward = _inner(v, e8.THETA)
        if toward == 0:
            raise ValueError("the reader theta is at right angles to a still direction of the tick")
        out.append(v if toward > 0 else tuple(-x for x in v))
    m = tick.tick_matrix()
    plane = [tuple(int(x) for x in r) for r in e8.ROOTS
             if all(a + b + c == 0 for a, b, c in zip(_apply(m, _apply(m, r)), _apply(m, r), r))]
    assert len(plane) == 6
    r1 = plane[0]
    r2 = _apply(m, r1)
    if _inner(r1, r2) != -1:
        r2 = tuple(-x for x in r2)
    w1 = tuple((2 * Fraction(a) + b) / 3 for a, b in zip(r1, r2))
    ws = (w1, _apply(m, w1), _apply(m, _apply(m, w1)))
    assert all(sum(x) == 0 for x in zip(*ws)) and _inner(w1, w1) == Fraction(2, 3)  # number: a weight of the triangle, 2/3 long
    return out[0], out[1], ws


def day_vector() -> Vec:
    return _still()[0]


def reversed_vector() -> Vec:
    return _still()[1]


def parts(x: Sequence) -> tuple[Vec, Vec, Vec]:
    """(the part along b, the part along u2, the part in the plane of thirds) of a vector of the still space or of
    any vector of E8's space (its part outside the still space is dropped)"""
    b, u2, ws = _still()
    p1 = tuple(_inner(x, b) / counts.DAY * y for y in b)
    p2 = tuple(_inner(x, u2) / 2 * y for y in u2)
    # the plane: dual basis of the weights' span; <w_i, w_j> = 2/3 (i = j), -1/3 (else); w_1 + w_2 + w_3 = 0
    a1, a2 = _inner(x, ws[0]), _inner(x, ws[1])
    p3 = tuple((2 * a1 + a2) * y1 + (a1 + 2 * a2) * y2 for y1, y2 in zip(ws[0], ws[1]))
    return p1, p2, p3


def form(x: Sequence, y: Sequence) -> Fraction:
    """q5 = -5 <P1 x, P1 y> + 3 <P2 x, P2 y> + <P3 x, P3 y>"""
    px, py = parts(x), parts(y)
    return sum((c * _inner(a, b) for c, a, b in zip(Q5, px, py)), Fraction(0))


def weights() -> tuple[Vec, Vec, Vec, Vec, Vec]:
    """the five weights of the still space: b/15 - w_k (k = 1, 2, 3) and -b/10 + u2/2, -b/10 - u2/2"""
    b, u2, ws = _still()
    three = tuple(tuple(x / (counts.DAY // 2) - y for x, y in zip(b, w)) for w in ws)
    return (*three, tuple(-x / 10 + y / 2 for x, y in zip(b, u2)), tuple(-x / 10 - y / 2 for x, y in zip(b, u2)))


def links_of(r: Sequence) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """(x_1, x_2, x_3, x_4) with P_V4(r) = x_1 c_1 + x_2 c_2 + x_3 c_3 - x_4 c_4: x_4 = -<r, u2>,
    x_1 + x_2 + x_3 = <r, b>/2 + 3 <r, u2>/2, and x_k = (x_1 + x_2 + x_3)/3 - <r, w_k>"""
    b, u2, ws = _still()
    x4 = -_inner(r, u2)
    s = _inner(r, b) / 2 - Fraction(3, 2) * x4  # number: the share of x4 on a pair
    x = [s / 3 - _inner(r, w) for w in ws]
    return x[0], x[1], x[2], x4


def turned(c: Sequence) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """the tick on link coordinates: n_1 -> n_2 -> n_3 -> n_1, n_4 -> n_1 + n_2 + n_3 - n_4"""
    x1, x2, x3, x4 = (Fraction(x) for x in c)
    return x3 + x4, x1 + x4, x2 + x4, -x4


def link_form(c: Sequence, d: Sequence) -> Fraction:
    """the links' form 1 - J: sum c_i d_i - (sum c)(sum d)"""
    return sum((Fraction(x) * Fraction(y) for x, y in zip(c, d)), Fraction(0)) - Fraction(sum(c)) * Fraction(sum(d))


# ---- the whole table, and the day's own time (run 2817) ---------------------------------------------------------------

THREE_LINKS = (Fraction(1), Fraction(1), Fraction(1), Fraction(0))     # n_1 + n_2 + n_3: a fifth of the day vector


def table() -> dict[tuple, int]:
    """(kind, electric charge, landing) -> how many of the 240 roots, the landing with its first three coordinates
    sorted (which of the three links is the colour's)"""
    from collections import Counter
    from physics.modem import kind as K
    out: Counter = Counter()
    for r in e8.ROOTS:
        r = tuple(int(x) for x in r)
        p, c = K.particle(r), links_of(r)
        out[p.kind, p.charge, tuple(int(x) for x in sorted(c[:3])) + (int(c[3]),)] += 1
    return dict(out)


def day_frame(c: Sequence) -> dict:
    """a sum of links read against the day's time, n_1 + n_2 + n_3: its time part tau (c = tau (n_1 + n_2 + n_3) +
    space), the space part, speed^2 = <space, space>/(6 tau^2), mass^2 = -<c, c>, mass^2/(4 E^2) with E^2 = 6 tau^2,
    and the clock (1 - u)/(1 + u) when the speed u is a fraction below one (else None)"""
    import math
    c = tuple(Fraction(x) for x in c)
    norm = link_form(THREE_LINKS, THREE_LINKS)                      # -6
    tau = link_form(c, THREE_LINKS) / norm
    space = tuple(x - tau * y for x, y in zip(c, THREE_LINKS))
    m2 = -link_form(c, c)
    out = {"time": tau, "space": space, "mass squared": m2, "speed squared": None,
           "mass over twice the energy, squared": None, "clock": None}
    if tau:
        e2 = -norm * tau * tau
        u2 = link_form(space, space) / e2
        out["speed squared"], out["mass over twice the energy, squared"] = u2, m2 / (4 * e2)
        if 0 <= u2 < 1:
            u = Fraction(math.isqrt(u2.numerator), math.isqrt(u2.denominator))
            out["clock"] = (1 - u) / (1 + u) if u * u == u2 else None
    return out


def threes(c: Sequence) -> int:
    """a frame's count on the three links read in threes (run 2820): x_1 + x_2 + x_3 mod 3 as 0, +1 or -1. It is 0
    exactly when the three coordinates of a root are alike or differ as one link less another."""
    s = Fraction(sum(c[:3]))
    assert s.denominator == 1
    return (int(s) + 1) % 3 - 1


# ---- frames of light on the links (run 2824) --------------------------------------------------------------------------

NEUTRAL_LIGHT = (1, 1, 1, -1)       # n_1 + n_2 + n_3 - n_4: light-like, no colour, no electric charge


def light_like_without_colour() -> tuple[tuple, tuple]:
    """the light-like directions of the links with x_1 = x_2 = x_3 = a, x_4 = d, least whole, first coordinate not
    negative: 3 a^2 + d^2 = (3 a + d)^2 gives a = 0 or d = -a"""
    found = []
    for a in range(0, 3):
        for d in range(-3, 4):
            c = (a, a, a, d)
            if any(c) and link_form(c, c) == 0 and (a, d) in ((0, 1), (1, -1)):
                found.append(c)
    assert all(link_form((a, a, a, d), (a, a, a, d)) != 0 or a == 0 or d == -a
               for a in range(-3, 4) for d in range(-3, 4))
    return tuple(found)


# ---- what one tick changes in a frame (run 2825) ----------------------------------------------------------------------

def colour_turn(c: Sequence) -> tuple:
    """the part of the tick's change that turns the three links: (x_3 - x_1, x_1 - x_2, x_2 - x_3, 0), a sum of
    places of one link less another"""
    x1, x2, x3, _ = (Fraction(x) for x in c)
    return x3 - x1, x1 - x2, x2 - x3, Fraction(0)


def weak_flip(c: Sequence) -> Fraction:
    """the part of the tick's change along n_1 + n_2 + n_3 - 2 n_4: its coefficient x_4"""
    return Fraction(c[3])


def change_size(c: Sequence) -> Fraction:
    """the length^2, by the links' form, of what one tick changes in a frame: turned(c) - c"""
    d = tuple(a - b for a, b in zip(turned(c), c))
    return link_form(d, d)
