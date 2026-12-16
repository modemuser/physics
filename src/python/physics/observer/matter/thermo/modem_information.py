"""Area and information inside the modem's layers (run 2534).

Area:
    holon        the ruler squared psi^2 = (2 omega)^2 = (2 E_e/B)^2 places a link; N psi^2 = m^2/B^2
    waves        the carrier lattices L_d = E8 cap P_d(R^8): squared cells 30, 2, 3, 5, product DALETH^2, index DALETH
    screen       the shell of r steps on the four-link net: 6 r^2 + 2 places; the outflux of G through it (Gauss)
    lens         R = 2M/(1 - N^2) at depth y, N = e^{-2y}: A = 16 pi M^2/(1 - e^{-4y})^2
Information:
    waves        the pieces P_d a add back to a; the three clocks together tell all 240 roots apart
    projection   the shares' maps are bijective; of a root only its sides (E_e, E_o) cross
    lens         Fisher's information of one tick's bit about the depth: sech^2 y = 4 alpha omega
    holons       N holons carry N ln 240 nats; a hole of their mass holds 4 pi N^2 alpha_G nats

alpha_G is read through modem.projection.gravitational_coupling (its halvings sit in config, run 2530); nothing else is
put in here.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Any, Iterable

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math import e8
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import readout
from physics.modem import modulation as Mod, projection as P
from physics.modem.projection.reading_point import reading_point
from physics.observer.matter.thermo import information
from physics.math.counts import RANK

ROOTS: tuple[e8.Root, ...] = tuple(e8.Root(r) for r in e8.ROOTS)


def __getattr__(name: str) -> Fraction:
    """HINGE_U, the old name of the reading point u = -1/4 where alpha_G is read: modem.projection.reading_point.reading_point()"""
    if name == "HINGE_U":
        return reading_point()
    raise AttributeError(name)


# ---- area ------------------------------------------------------------------------------------------------------------
def holon_ruler_squared(a: e8.Root) -> Fraction:
    """psi^2 = (2 omega)^2 = (2 E_e/B)^2 of a root's two sides: places a link (pairs of bits, in shares)."""
    ev, od = F.sides(a)
    return Fraction(2 * ev, ev + od) ** 2


@lru_cache(maxsize=None)
def carrier_lattice(d: int) -> tuple[tuple[int, ...], ...]:
    """An integer basis (simple-root coordinates) of E8 cap P_d(R^8): the rational kernel of 1 - P_d with its
    denominators cleared and each vector made primitive. (Whole when the Gram determinant is squarefree.)"""
    import sympy as sp
    Pd = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in Mod.projector(d)])
    out = []
    for v in (sp.eye(RANK) - Pd).nullspace():
        w = v * sp.ilcm(*[x.q for x in v])
        g = math.gcd(*[int(x) for x in w])
        out.append(tuple(int(x) // g for x in w))
    return tuple(out)


def carrier_cell(d: int) -> int:
    """The squared cell (Gram determinant under E8's Cartan form) of the carrier lattice L_d."""
    import sympy as sp
    B = sp.Matrix(carrier_lattice(d)).T
    G = sp.Matrix(np.asarray(e8.CARTAN, dtype=np.int64).tolist())
    return int((B.T * G * B).det())


def carrier_index() -> int:
    """[E8 : sum of the L_d] = sqrt(prod det L_d / det E8), det E8 = 1."""
    prod = math.prod(carrier_cell(d) for d in Mod.CARRIERS)
    k = math.isqrt(prod)
    assert k * k == prod
    return k


def _box_points(r: int) -> Iterable[tuple[int, int, int]]:
    rng = range(-r, r + 1)
    return ((x, y, z) for x in rng for y in rng for z in rng if x % 2 == y % 2 == z % 2)


def shell_places(r: int) -> int:
    """Places of the four-link net (coordinates all even or all odd) with max|x_i| = r: the shell of r steps."""
    return sum(1 for p in _box_points(r) if max(abs(c) for c in p) == r)


def ball_places(r: int) -> int:
    """Places with max|x_i| <= r: the ball of r steps."""
    return sum(1 for _ in _box_points(r))


def step_distances(lat: Any) -> NDArray[np.int64]:
    """Steps from the origin to every place of the net (breadth first along the eight links)."""
    dist = np.full(lat.n, -1, dtype=np.int64)
    dist[lat.origin] = 0
    front = np.array([lat.origin])
    k = 0
    while front.size:
        k += 1
        nxt = np.unique(lat.links[front].reshape(-1))
        nxt = nxt[dist[nxt] < 0]
        dist[nxt] = k
        front = nxt
    return dist


def ball_outflux(lat: Any, g: NDArray[np.float64], dist: NDArray[np.int64], r: int) -> float:
    """sum over the ball of r steps of (1 - P) g: what flows out through its shell."""
    res = g - lat.hop @ g
    return float(res[dist <= r].sum())


def areal_radius_from_clock(M: Fraction, N: Fraction) -> Fraction:
    """R = 2M/(1 - N^2): the areal radius at isotropic clock N (Schwarzschild's N^2 = 1 - 2M/R)."""
    return 2 * Fraction(M) / (1 - Fraction(N) ** 2)


def sphere_area_at_depth(M: float, y: float) -> float:
    """A = 4 pi R^2 = 16 pi M^2/(1 - e^{-4y})^2 at the lens depth y (N = e^{-2y}); 16 pi is eight turns."""
    return 8 * alphabet.turn() * M * M / math.expm1(-4 * y) ** 2


# ---- information -----------------------------------------------------------------------------------------------------
def _bits(classes: Counter) -> float:
    n = sum(classes.values())
    return information.shannon_entropy([c / n for c in classes.values()])


def _wave_classes(ds: tuple[int, ...]) -> Counter:
    return Counter(tuple(Mod.piece(a, d) for d in ds) for a in ROOTS)


def told_apart(ds: tuple[int, ...]) -> int:
    """How many of the 240 roots the pieces on the carriers ds tell apart (distinct joint pieces)."""
    return len(_wave_classes(tuple(ds)))


def wave_bits(ds: tuple[int, ...]) -> float:
    """Shannon bits the carriers ds carry of a root drawn evenly from the 240."""
    return _bits(_wave_classes(tuple(ds)))


def _projection_key(a: e8.Root, kind: str) -> Any:
    ev, od = F.sides(a)
    return Fraction(ev - od, ev + od) if kind == "u" else (ev, od)


def projection_classes(kind: str) -> int:
    """Classes of the 240 roots the projection keeps: by u (clock and ruler) or by the sides (u with B)."""
    return len(Counter(_projection_key(a, kind) for a in ROOTS))


def projection_bits(kind: str) -> float:
    """Shannon bits of a root that cross the projection: H(u) or H(E_e, E_o)."""
    return _bits(Counter(_projection_key(a, kind) for a in ROOTS))


def depth_fisher(y: float) -> float:
    """Fisher information of one tick's bit about the depth y: (d omega/dy)^2/(alpha omega) = sech^2 y."""
    return 1.0 / math.cosh(y) ** 2


def eight_bits(a: e8.Root) -> tuple[int, ...]:
    """The bits of a root's first eight ticks (enough to tell all 240 apart)."""
    return readout.bits(a)[:8]


def holons_nats(N: float) -> float:
    """N holons, each one of the 240 roots, ways multiplying: N ln 240 nats."""
    return N * math.log(len(ROOTS))


def hole_nats(N: float) -> float:
    """A hole of N protons' mass: S = 4 pi N^2 alpha_G nats (alpha_G read at the hinge); 4 pi is two turns."""
    return 2 * alphabet.turn() * N * N * float(P.gravitational_coupling(reading_point()))


def holons_hole_crossing() -> float:
    """N* = ln 240/(4 pi alpha_G): where the hole of N holons' mass holds as much as the holons."""
    return math.log(len(ROOTS)) / (2 * alphabet.turn() * float(P.gravitational_coupling(reading_point())))
