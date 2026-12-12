"""One set of particle labels: each root of E8 as a pair of SU(5) weights, everything else computed from them.

In the tick's frame (CS5, CSB5 below; CRY-975, CRY-978) E8 splits as SU(5) x SU(5):
    248 = (24, 1) + (1, 24) + (10, 5) + (5b, 10) + (10b, 5b) + (5, 10b).
The first SU(5) carries the forces: slots 0, 1, 2 colour, slots 3, 4 weak. The second is the ring of five, the tick's
turning five: its weight is where on the ring a root sits (a place for a 10, a pair of places for a 5b).
A root's label is two integer 5-vectors, `force` and `ring`, each the weight with the smallest whole entries (sum s in
-2..2: 10 has s = 2, 5b s = -1, ...). From them, linearly:
    Y  = -(1/3)(w0 + w1 + w2) + (1/2)(w3 + w4),   T3 = (w4 - w3)/2,   Q = T3 + Y,   drift f = -6 Y (observer, run 2309).
Names (left-handed fields and their conjugates): Q, u^c, e^c (in the 10); d^c, L (in the 5b); Qbar, u, e (10b);
d, Lbar (5); gluon, W, X (force roots); ring (ring roots). The one label set of the package since 12 Dec (the older two
labellings, SO(10) x SU(4) copies and the tick-frame kinds, are retired).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from physics.e8 import ROOTS, Root, inner

# The two SU(5) frames in simple-root coordinates (run 1826, frames.json "project"): a root's reading on frame i is
# <root, c_i>/5. CS5: the forces (colour 0..2, weak 3..4); CSB5: the tick's ring of five.
CS5 = ((-1, -2, -1, -5, -5, -2, -1, -2), (-6, -7, -11, -15, -10, -7, -6, -2), (4, 3, 4, 5, 5, 3, 4, 3),
       (4, 8, 9, 15, 10, 8, 4, 3), (-1, -2, -1, 0, 0, -2, -1, -2))
CSB5 = ((2, -1, 2, 0, 0, -1, -3, -1), (-3, -1, -3, -5, -5, -6, -3, -1), (-3, -6, -8, -10, -10, -6, -3, -1),
        (2, 4, 7, 10, 10, 9, 7, 4), (2, 4, 2, 5, 5, 4, 2, -1))


def _y(root: Root, cs: tuple[tuple[int, ...], ...]) -> list[Fraction]:
    return [Fraction(inner(root, c), 5) for c in cs]

COLOUR, WEAK = (0, 1, 2), (3, 4)
CONJUGATE = {"Q": "Qbar", "u^c": "u", "e^c": "e", "d^c": "d", "L": "Lbar"}
CONJUGATE.update({v: k for k, v in list(CONJUGATE.items())})
_Y = (Fraction(-1, 3),) * 3 + (Fraction(1, 2),) * 2


def _weight(y: list[Fraction]) -> tuple[int, ...]:
    """Minus the reading y, made whole: the SU(5) weight with sum in -2..2."""
    m = sum(y, Fraction(0)) / 5
    for s in (0, 1, -1, 2, -2):
        c = [-(v - m) + Fraction(s, 5) for v in y]
        if all(x.denominator == 1 for x in c):
            return tuple(int(x) for x in c)
    raise ValueError(f"not a weight: {y}")


def _name(w: tuple[int, ...], ring: tuple[int, ...]) -> str:
    s = sum(w)
    nc, nw = sum(abs(w[i]) for i in COLOUR), sum(abs(w[i]) for i in WEAK)
    if s == 2:
        return {(1, 1): "Q", (2, 0): "u^c", (0, 2): "e^c"}[(nc, nw)]
    if s == -2:
        return {(1, 1): "Qbar", (2, 0): "u", (0, 2): "e"}[(nc, nw)]
    if s == -1:
        return "d^c" if nc else "L"
    if s == 1:
        return "d" if nc else "Lbar"
    if any(w):
        return "gluon" if nw == 0 else "W" if nc == 0 else "X"
    return "ring"


@dataclass(frozen=True)
class Particle:
    root: Root
    force: tuple[int, ...]     # SU(5) weight: colour slots 0..2, weak slots 3..4
    ring: tuple[int, ...]      # weight on the ring of five
    name: str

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
        return particle(tuple(-x for x in self.root))


@lru_cache(maxsize=None)
def particle(root: Root) -> Particle:
    f, r = _weight(_y(root, CS5)), _weight(_y(root, CSB5))
    return Particle(tuple(root), f, r, _name(f, r))


def all_particles() -> list[Particle]:
    return [particle(r) for r in ROOTS]


def of(name: str, places: tuple[int, ...] | None = None) -> list[Particle]:
    """All roots of a name, optionally on given ring places."""
    return [p for p in all_particles() if p.name == name and (places is None or p.places == tuple(places))]


# -- B - L: a Cartan charge once a ring place k0 is set aside (run 2320) ----------------------------------------------
# One family j != k0 is Q(j), u^c(j), e^c(j), d^c({j, k0}), L({j, k0}) (run 2180's sixteens, convention C1). On these
# four families B - L (Q 1/3, u^c and d^c -1/3, L -1, e^c +1, conjugates opposite) is linear in the root: a Cartan
# direction, so every bracket keeps it. B and L separately are not (the X roots carry B - L = +-2/3 and change B).

def in_family(p: Particle, k0: int = 0) -> bool:
    """A root of one of the four families that leave out ring place k0."""
    return p.hand != 0 and ((len(p.places) == 1 and p.places != (k0,)) or (len(p.places) == 2 and k0 in p.places))


_BL = {"Q": Fraction(1, 3), "u^c": Fraction(-1, 3), "d^c": Fraction(-1, 3), "L": Fraction(-1), "e^c": Fraction(1)}


@lru_cache(maxsize=None)
def _bl_direction(k0: int) -> tuple[Fraction, ...]:
    import numpy as np
    fam = [p for p in all_particles() if in_family(p, k0)]
    want = [_BL[p.name] if p.name in _BL else -_BL[CONJUGATE[p.name]] for p in fam]
    A = np.array([p.root for p in fam], dtype=float)
    lam = np.linalg.lstsq(A, np.array([float(w) for w in want]), rcond=None)[0]
    exact = tuple(Fraction(float(x)).limit_denominator(60) for x in lam)
    for p, w in zip(fam, want):
        if sum((Fraction(r) * x for r, x in zip(p.root, exact)), Fraction(0)) != w:
            raise AssertionError("B - L is not linear on the families")
    return exact


def b_minus_l(p: Particle, k0: int = 0) -> Fraction:
    """B - L of any root, by the Cartan direction that is B - L on the four families leaving out k0."""
    return sum((Fraction(r) * x for r, x in zip(p.root, _bl_direction(k0))), Fraction(0))
