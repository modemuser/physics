"""One set of particle labels: each root of E8 as a pair of SU(5) weights, everything else computed from them.

In the tick's frame (CS5, CSB5 below; CRY-975, CRY-978) E8 splits as SU(5) x SU(5):
    248 = (24, 1) + (1, 24) + (10, 5) + (5b, 10) + (10b, 5b) + (5, 10b).
The first SU(5) carries the forces: slots 0, 1, 2 colour, slots 3, 4 weak. The second is the ring of five, the tick's
turning five: its weight is where on the ring a root sits (a place for a 10, a pair of places for a 5b).
A root's label is two integer 5-vectors, `force` and `ring`, each the weight with the smallest whole entries (sum s in
-2..2: 10 has s = 2, 5b s = -1, ...). From them, linearly:
    Y  = -(1/3)(w0 + w1 + w2) + (1/2)(w3 + w4),   T3 = (w4 - w3)/2,   Q = T3 + Y,   drift f = -6 Y (observer, run 2309).
A root's kind is the machine's own: (s, nc, nw), the weight's sum and its spread over the colour and the weak slots
(fourteen kinds: six of the 10 and 10b, four of the 5 and 5b, three of the force roots, the ring). The machine names
nothing (16 Dec, run 2736): the observer's names of the kinds (Q, u^c, e^c, d^c, L, their conjugates, gluon, W, X,
ring) are entries of the dictionary (physics.observer.dictionary: name(p) a root's name, of(name) the roots of a name);
nothing here reads them (18 Dec: math reads nothing of physics).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from physics.math.e8 import ROOTS, Root, inner

# The two SU(5) frames in simple-root coordinates (run 1826, frames.json "project"): a root's reading on frame i is
# <root, c_i>/5. CS5: the forces (colour 0..2, weak 3..4); CSB5: the tick's ring of five. As written they are the
# frames of the tick in the order WRITTEN_ORDER; the frames of any other order of the nine reflections are frames(order)
# (run 2796). Math reads no setting: whoever reads names off a tick passes that tick's order.
WRITTEN_ORDER: tuple[int, ...] = (4, 2, 3, 5, 1, 6, 7, 8, 0)
CS5 = ((-1, -2, -1, -5, -5, -2, -1, -2), (-6, -7, -11, -15, -10, -7, -6, -2), (4, 3, 4, 5, 5, 3, 4, 3),
       (4, 8, 9, 15, 10, 8, 4, 3), (-1, -2, -1, 0, 0, -2, -1, -2))
CSB5 = ((2, -1, 2, 0, 0, -1, -3, -1), (-3, -1, -3, -5, -5, -6, -3, -1), (-3, -6, -8, -10, -10, -6, -3, -1),
        (2, 4, 7, 10, 10, 9, 7, 4), (2, 4, 2, 5, 5, 4, 2, -1))


@lru_cache(maxsize=None)
def _frames(signs: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    from physics.math.e8 import orders                     # at the call: orders reads this module
    written = orders.join_signs(WRITTEN_ORDER)
    if signs == written:
        return CS5, CSB5
    g = orders._conjugators(written)[signs]
    cs5, csb5 = (tuple(tuple(int(x) for x in g @ list(c)) for c in cs) for cs in (CS5, CSB5))
    return cs5, csb5


def frames(order: tuple[int, ...] = WRITTEN_ORDER) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    """(CS5, CSB5) of the tick in the given order of the nine reflections: c_i -> g c_i, with g the isometry that
    fixes theta and carries the written order's tick to the given one, w_o = g w g^-1 (math.e8.orders.conjugator), so
    <a, g c_i> = <g^-1 a, c_i>: a root reads in order o what g^-1 a reads in the written order. Computed at the call,
    cached per tick (two orders with one tick share their frames). The numbering of the colour slots and of the ring's
    places is carried by that g; the charges and the kind do not depend on it."""
    from physics.math.e8 import orders
    return _frames(orders.join_signs(order))


def _y(root: Root, cs: tuple[tuple[int, ...], ...]) -> list[Fraction]:
    return [Fraction(inner(root, c), 5) for c in cs]

COLOUR, WEAK = (0, 1, 2), (3, 4)
Kind = tuple[int, int, int]
# the machine's kinds (s, nc, nw): the weight's sum, its colour spread, its weak spread
KIND_10_MIXED, KIND_10_COLOUR, KIND_10_WEAK = (2, 1, 1), (2, 2, 0), (2, 0, 2)
KIND_10B_MIXED, KIND_10B_COLOUR, KIND_10B_WEAK = (-2, 1, 1), (-2, 2, 0), (-2, 0, 2)
KIND_5B_COLOUR, KIND_5B_WEAK, KIND_5_COLOUR, KIND_5_WEAK = (-1, 1, 0), (-1, 0, 1), (1, 1, 0), (1, 0, 1)
KIND_GAUGE_COLOUR, KIND_GAUGE_WEAK, KIND_GAUGE_MIXED, KIND_RING = (0, 2, 0), (0, 0, 2), (0, 1, 1), (0, 0, 0)
KINDS: tuple[Kind, ...] = (KIND_10_MIXED, KIND_10_COLOUR, KIND_10_WEAK, KIND_5B_COLOUR, KIND_5B_WEAK,
                           KIND_10B_MIXED, KIND_10B_COLOUR, KIND_10B_WEAK, KIND_5_COLOUR, KIND_5_WEAK,
                           KIND_GAUGE_COLOUR, KIND_GAUGE_WEAK, KIND_GAUGE_MIXED, KIND_RING)
_Y = (Fraction(-1, 3),) * 3 + (Fraction(1, 2),) * 2


def _weight(y: list[Fraction]) -> tuple[int, ...]:
    """Minus the reading y, made whole: the SU(5) weight with sum in -2..2."""
    m = sum(y, Fraction(0)) / 5
    for s in (0, 1, -1, 2, -2):
        c = [-(v - m) + Fraction(s, 5) for v in y]
        if all(x.denominator == 1 for x in c):
            return tuple(int(x) for x in c)
    raise ValueError(f"not a weight: {y}")


def _kind(w: tuple[int, ...]) -> Kind:
    """(s, nc, nw): the weight's sum, and how far it spreads over the colour slots and over the weak slots"""
    return (sum(w), sum(abs(w[i]) for i in COLOUR), sum(abs(w[i]) for i in WEAK))


@dataclass(frozen=True)
class Particle:
    root: Root
    force: tuple[int, ...]     # SU(5) weight: colour slots 0..2, weak slots 3..4
    ring: tuple[int, ...]      # weight on the ring of five

    @property
    def kind(self) -> Kind:
        """the machine's kind (s, nc, nw) of the root (no name: the dictionary names the kinds)"""
        return _kind(self.force)

    @property
    def triality(self) -> int:
        """sum of the colour weight mod 3, written in -1..1: +1 on the colour triplets' class, -1 on the other"""
        t = sum(self.force[i] for i in COLOUR) % 3
        return t - 3 if t > 1 else t

    @property
    def Y(self) -> Fraction:
        return sum((a * b for a, b in zip(self.force, _Y)), Fraction(0))

    @property
    def T3(self) -> Fraction:
        return Fraction(self.force[4] - self.force[3], 2)

    @property
    def charge(self) -> Fraction:
        return self.T3 + self.Y

    @property
    def colour(self) -> tuple[int, ...]:
        return self.force[:3]

    @property
    def drift(self) -> int:
        return int(-6 * self.Y)

    @property
    def places(self) -> tuple[int, ...]:
        """Ring places a root sits on (+) or comes from (-): e.g. (2,) for a 10 at place 2, (0, 3) for a 5b on {0, 3}."""
        return tuple(i for i, v in enumerate(self.ring) if v)

    @property
    def grade(self) -> int:
        """E8's Z5 grading by E8 > SU(5) x SU(5): g = 2 (sum of the force weight) mod 5, written in -2..2.
        0 on the gauge roots and the ring; -1, -2 on one family's sixteen kinds (Q, u^c, e^c | d^c, L); +1, +2 on
        their conjugates."""
        g = (2 * sum(self.force)) % 5
        return g - 5 if g > 2 else g

    @property
    def hand(self) -> int:
        """+1 left (the sixteen: Q, u^c, e^c, d^c, L), -1 right (their conjugates), 0 for the self-conjugate roots
        (gluon, W, X, ring): minus the sign of the grade. A root and its conjugate have opposite hands."""
        return -1 if self.grade > 0 else (1 if self.grade < 0 else 0)

    def conjugate(self) -> "Particle":
        """the particle of the opposite root, in the same frames: both weights negated"""
        return Particle(tuple(-x for x in self.root), tuple(-x for x in self.force), tuple(-x for x in self.ring))


@lru_cache(maxsize=None)
def particle(root: Root, order: tuple[int, ...] = WRITTEN_ORDER) -> Particle:
    """A root's two weights, read off the frames of the given order (a tuple; the written order unless given)."""
    cs5, csb5 = frames(order)
    f, r = _weight(_y(root, cs5)), _weight(_y(root, csb5))
    return Particle(tuple(root), f, r)


def all_particles(order: tuple[int, ...] = WRITTEN_ORDER) -> list[Particle]:
    return [particle(r, order) for r in ROOTS]


def with_kind(kind: Kind, places: tuple[int, ...] | None = None, order: tuple[int, ...] = WRITTEN_ORDER) -> list[Particle]:
    """All roots of a kind, optionally on given ring places, in the frames of the given order."""
    return [p for p in all_particles(order) if p.kind == kind and (places is None or p.places == tuple(places))]


# -- B - L: a Cartan charge once a ring place k0 is set aside (run 2320) ----------------------------------------------
# One family j != k0 is Q(j), u^c(j), e^c(j), d^c({j, k0}), L({j, k0}) (run 2180's sixteens, convention C1). On these
# four families B - L = (4Y - X)/5 (SO(10)'s 16 under SU(5) x U(1)_X, Fritzsch and Minkowski 1975: X = -1 on the 10,
# 3 on the 5b, conjugates opposite) is linear in the root: a Cartan direction, so every bracket keeps it. B and L
# separately are not (the X roots carry B - L = +-2/3 and change B).

def in_family(p: Particle, k0: int = 0) -> bool:
    """A root of one of the four families that leave out ring place k0."""
    return p.hand != 0 and ((len(p.places) == 1 and p.places != (k0,)) or (len(p.places) == 2 and k0 in p.places))


_X = {2: -1, -1: 3, -2: 1, 1: -3}          # U(1)_X of SO(10) > SU(5) x U(1) on the 10, 5b and their conjugates


def _bl_on_family(p: Particle) -> Fraction:
    return (4 * p.Y - _X[sum(p.force)]) / 5


@lru_cache(maxsize=None)
def _bl_direction(k0: int, order: tuple[int, ...] = WRITTEN_ORDER) -> tuple[Fraction, ...]:
    import numpy as np
    fam = [p for p in all_particles(order) if in_family(p, k0)]
    want = [_bl_on_family(p) for p in fam]
    A = np.array([p.root for p in fam], dtype=float)
    lam = np.linalg.lstsq(A, np.array([float(w) for w in want]), rcond=None)[0]
    exact = tuple(Fraction(float(x)).limit_denominator(60) for x in lam)
    for p, w in zip(fam, want):
        if sum((Fraction(r) * x for r, x in zip(p.root, exact)), Fraction(0)) != w:
            raise AssertionError("B - L is not linear on the families")
    return exact


def b_minus_l(p: Particle, k0: int = 0, order: tuple[int, ...] = WRITTEN_ORDER) -> Fraction:
    """B - L of any root, by the Cartan direction that is B - L on the four families leaving out k0 (the families of
    the frames of the given order: the order p was read in)."""
    return sum((Fraction(r) * x for r, x in zip(p.root, _bl_direction(k0, order))), Fraction(0))
