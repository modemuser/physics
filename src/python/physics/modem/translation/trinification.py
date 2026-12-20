"""Trinification in the fused hour (run 2600): the four turns of three of E8's Coxeter element read with the package's
labels, what one reflection does to them, three families as E8 > E6 x SU(3), and the weak angle where the couplings
are equal.

Run 2599 (modem.modulation.two_ticks): the fused clock c* (a Coxeter element of E8, built as g c' g^-1) has the hour
c*^10 = w*, four turns of three at once on four orthogonal A2, the quad:

    colour = the gluons,  family = the ring roots on places 1, 2, 3,
    right  = e^c, e on places 0, 4 and the ring root between them,  weak = W, L, Lbar on places 0, 4,

colour x family x SU(3)_L x SU(3)_R. Read here:
  - the reflections s_r that take c* into the tick's class (A4 + A2 + A1) and the A2 each one's hour turns
    (tick_class_reflections, turned_a2, invariant_a2s, quad_hit_by_one_reflection); the steady direction each brings
    (steady_direction);
  - hypercharge and T3 split over the quad (dual_direction, charge_parts);
  - the family A2's centraliser (E6), the projection of the roots onto the family plane (family_weight_classes), one
    family's weight and its 27 (family_weight, twenty_seven, trinification_content);
  - the whole-number isometries of E8 keeping the quad, and those commuting with w* (quad_symmetries, quad_images);
  - the weak angle as a law of g_L/g_R through hypercharge's two parts (weak_angle).

Every c with c^10 = w* is h c* h^-1 with h commuting with w*: the map c -> c^10 on Coxeter elements is equivariant and
all of them are conjugate, so the number of c with c^10 = w* is |C(w*)|/|C(c*)|, which is also the size of c*'s orbit
under C(w*) (C(c*) lies in C(w*)). What holds for c* and is kept by conjugation with C(w*) holds for all of them.
"""
from __future__ import annotations

import itertools
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from math import lcm
from typing import Callable

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.modem import kind as P
from physics.cache import freeze, tick_cache
from physics.math.e8 import CARTAN, I8, ROOTS, Root, act, inner, orbits, reflection
from physics.modem.modulation import two_ticks as T
from physics.math.counts import HOUR
from physics.machine import tick
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

NAMES: tuple[str, ...] = ("colour", "family", "right", "weak")     # the order of two_ticks.hour_frame
SWAP_COLOUR_FAMILY: tuple[int, ...] = (1, 0, 2, 3)                  # perm[i]: the A2 that A2 i goes to
CYCLE_COLOUR_WEAK_RIGHT: tuple[int, ...] = (3, 1, 0, 2)             # colour -> weak -> right -> colour, family kept
RANK = len(CARTAN)
GRAM = sp.Matrix(CARTAN.tolist())


# ---- the quad and the fused clock ------------------------------------------------------------------------------------

def quad() -> tuple[tuple[Root, ...], ...]:
    """(colour, family, right, weak): the four A2 the fused hour turns."""
    return T.hour_frame()


def quad_part(name: str) -> tuple[Root, ...]:
    return quad()[NAMES.index(name)]


@tick_cache()
def fused_hour() -> NDArray[np.int64]:
    """w*: colour turned as the tick's hour turns it, the families 1 -> 2 -> 3, and a turn of right and of weak."""
    return freeze(T.colour_family_hour())


@tick_cache()
def fused_clock() -> NDArray[np.int64]:
    """c*: a Coxeter element with c*^10 = w* (run 2599)."""
    return freeze(T.coxeter_with_hour(fused_hour()))


def rings(c: NDArray[np.int64]) -> list[list[Root]]:
    return orbits(c)


# ---- planes, projections, directions ---------------------------------------------------------------------------------

def projector(roots: list[Root]) -> sp.Matrix:
    """The orthogonal projector (E8's form) onto the span of the roots."""
    cols: list[sp.Matrix] = []
    for r in roots:
        if sp.Matrix.hstack(*(cols + [sp.Matrix(r)])).rank() > len(cols):
            cols.append(sp.Matrix(r))
    B = sp.Matrix.hstack(*cols)
    return B * (B.T * GRAM * B).inv() * B.T * GRAM


def norm(v: sp.Matrix) -> Fraction:
    return Fraction(str((v.T * GRAM * v)[0]))


def rank(roots: list[Root]) -> int:
    return sp.Matrix([list(r) for r in roots]).rank()


def components(roots: list[Root]) -> int:
    """The number of connected parts of a root set (two roots joined when not orthogonal)."""
    left, n = set(roots), 0
    while left:
        part, grow = {left.pop()}, True
        while grow:
            new = {x for x in left if any(inner(x, y) for y in part)}
            grow = bool(new)
            part |= new
            left -= new
        n += 1
    return n


def orthogonal_roots(system: list[Root]) -> list[Root]:
    return [r for r in ROOTS if all(inner(r, x) == 0 for x in system)]


def dual_direction(charge: Callable[[P.Particle], Fraction]) -> sp.Matrix:
    """h with <r, h> = charge(r) on every root (a Cartan charge): fixed on the simple roots, checked on all 240."""
    c = sp.Matrix([sp.Rational(str(charge(P.particle(Root(tuple(I8[k])))))) for k in range(RANK)])
    h = GRAM.inv() * c
    for r in ROOTS:
        assert (sp.Matrix(r).T * GRAM * h)[0] == sp.Rational(str(charge(P.particle(r))))
    return h


def charge_parts(charge: Callable[[P.Particle], Fraction]) -> dict[str, Fraction]:
    """name -> |P_A h|^2/|h_T3|^2: how a charge's direction splits over the quad, in units of T3's length."""
    h, unit = dual_direction(charge), norm(dual_direction(lambda p: p.T3))
    return {n: norm(projector(s) * h) / unit for n, s in zip(NAMES, quad())}


def steady_direction(M: NDArray[np.int64]) -> sp.Matrix:
    """The one direction M keeps, made whole."""
    (v,) = sp.Matrix((np.asarray(M) - I8).tolist()).nullspace()
    return v * lcm(*(int(sp.fraction(x)[1]) for x in v))


def parallel(u: sp.Matrix, v: sp.Matrix) -> bool:
    return sp.Matrix.hstack(u, v).rank() == 1


# ---- what one reflection does to the fused clock ---------------------------------------------------------------------

def turned_a2(H: NDArray[np.int64]) -> list[Root]:
    """The roots in the plane an element of order three turns (killed by 1 + H + H^2)."""
    A = I8 + H + H @ H
    return sorted(r for r in ROOTS if not (A @ np.array(r)).any())


def invariant_a2s(w: NDArray[np.int64]) -> set[frozenset]:
    """The A2 kept by w, as root sets: the six roots +-w^k r when they span a plane (for w with Phi_3^4, every root's)."""
    out = set()
    for r in ROOTS:
        s, x = set(), r
        while x not in s:
            s |= {x, Root(tuple(-v for v in x))}
            x = act(w, x)
        if len(s) == 6 and np.linalg.matrix_rank(np.array(sorted(s), dtype=float)) == 2:
            out.add(frozenset(s))
    return out


def tick_class_reflections(c: NDArray[np.int64]) -> list[Root]:
    """The positive roots r with s_r c in the tick's class (the tick's clock parts)."""
    tick = T.clock_parts(T.tick())
    return [r for r in T.positive_roots() if T.clock_parts(reflection(r) @ c) == tick]


def quad_hit_by_one_reflection(c: NDArray[np.int64], kept: set[frozenset] | None = None) -> dict[Root, frozenset]:
    """r -> the A2 the hour (s_r c)^10 turns, for the tick-class reflections r whose hour turns an A2 in `kept`
    (default: the A2 kept by c's own hour c^10, the quad's four among them)."""
    if kept is None:
        kept = invariant_a2s(np.linalg.matrix_power(c, HOUR))
    out = {}
    for r in tick_class_reflections(c):
        a2 = frozenset(turned_a2(np.linalg.matrix_power(reflection(r) @ c, HOUR)))
        if a2 in kept:
            out[r] = a2
    return out


def turn_in_hour(name: str) -> NDArray[np.int64]:
    """The fused hour's turn on one A2 of the quad alone: w* on that plane, 1 beside it."""
    Pm = projector(quad_part(name))
    M = sp.eye(RANK) + (sp.Matrix(fused_hour().tolist()) - sp.eye(RANK)) * Pm
    assert all(e.is_integer for e in M)
    return np.array(M.tolist(), dtype=np.int64)


# ---- three families: E8 > E6 x SU(3) ---------------------------------------------------------------------------------

@tick_cache()
def _projections() -> Mapping[Root, tuple[Fraction, ...]]:
    Pm = projector(quad_part("family"))
    return freeze({r: tuple(Fraction(str(x)) for x in Pm * sp.Matrix(r)) for r in ROOTS})


def family_weight_classes() -> Counter:
    """The roots counted by their projection onto the family plane."""
    return Counter(_projections().values())


def _family_roots(j: int, hand: int) -> list[P.Particle]:
    return [p for p in P.all_particles() if P.in_family(p) and p.hand == hand
            and (p.places == (j,) or set(p.places) == {0, j})]


def family_weight(j: int, hand: int = 1) -> tuple[Fraction, ...]:
    """The one projection onto the family plane shared by family j's roots of one hand (k0 = 0 set aside)."""
    (lam,) = {_projections()[p.root] for p in _family_roots(j, hand)}
    return lam


def twenty_seven(j: int) -> list[Root]:
    """The roots with family j's weight."""
    lam = family_weight(j)
    return [r for r, v in _projections().items() if v == lam]


def trinification_content(roots: list[Root]) -> dict[tuple[str, ...], list[str]]:
    """(the A2 among colour, weak, right on which a root's projection is not zero) -> the roots' names."""
    Ps = {n: projector(quad_part(n)) for n in ("colour", "weak", "right")}
    out: dict[tuple[str, ...], list[str]] = {}
    for r in roots:
        key = tuple(sorted(n for n, Pm in Ps.items() if any(Pm * sp.Matrix(r))))
        out.setdefault(key, []).append(dictionary.name(P.particle(r), order=tick.order_in_use()))
    return out


# ---- the quad's symmetries -------------------------------------------------------------------------------------------

def permutations_of_the_quad() -> list[tuple[int, ...]]:
    return list(itertools.permutations(range(len(NAMES))))


def _simple_pairs(system: list[Root]) -> list[tuple[Root, Root]]:
    return [(a, b) for a in system for b in system if inner(a, b) == -1]


@tick_cache()
def _quad_symmetries(perm: tuple[int, ...]) -> tuple[NDArray[np.int64], ...]:
    """Every whole-number g with g(A2_i) = A2_perm[i]: a simple pair of each A2 sent to any simple pair of its image,
    g = Y X^-1 kept when whole (a whole-number isometry of E8 is in W(E8))."""
    q = quad()
    X = np.array([v for s in q for v in _simple_pairs(s)[0]]).T
    Xs = sp.Matrix(X.tolist())
    D = int(Xs.det())
    adj = np.array((Xs.inv() * D).tolist(), dtype=np.int64)
    cand = itertools.product(*[_simple_pairs(q[perm[i]]) for i in range(len(q))])
    Y = np.array([[v for a, b in c for v in (a, b)] for c in cand]).transpose(0, 2, 1)
    M = Y @ adj
    return freeze(tuple(M[(M % D == 0).all(axis=(1, 2))] // D))


def quad_symmetries(perm: tuple[int, ...], commuting_with: NDArray[np.int64] | None = None) -> list[NDArray[np.int64]]:
    gs = _quad_symmetries(tuple(perm))
    if commuting_with is None:
        return list(gs)
    return [g for g in gs if (g @ commuting_with == commuting_with @ g).all()]


def quad_images(M: NDArray[np.int64]) -> dict[str, str | None]:
    """name -> the name of the A2 of the quad that M sends it to (None when its image is not in the quad)."""
    q = {n: frozenset(s) for n, s in zip(NAMES, quad())}
    out = {}
    for n, s in q.items():
        img = frozenset(act(M, r) for r in s)
        out[n] = next((m for m, t in q.items() if t == img), None)
    return out


def keeps_the_quad(M: NDArray[np.int64]) -> bool:
    return None not in quad_images(M).values()


# ---- the weak angle at the fused point -------------------------------------------------------------------------------

def weak_angle(ratio: Fraction) -> Fraction:
    """sin^2 theta_W with hypercharge's weak and right parts coupled by g_L and g_R, ratio = g_L^2/g_R^2:
    1/g_Y^2 = |Y_weak|^2/g_L^2 + |Y_right|^2/g_R^2 and g_2 = g_L/|T3| (E8's one form normalises every generator), so
    sin^2 = |T3|^2/(|T3|^2 + |Y_weak|^2 + |Y_right|^2 ratio), in units of |T3|^2."""
    y = charge_parts(lambda p: p.Y)
    return 1 / (1 + y["weak"] + y["right"] * ratio)
