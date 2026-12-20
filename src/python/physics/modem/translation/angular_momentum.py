"""Angular momentum on the holon and through the modem (run 2571).

Angular momentum generates rotations; a mixing matrix is a rotation between families; a rotational band is
E_J = J(J+1)/(2I). This module builds the rotations the holon has and reads them through the modem.

On the holon. E8's Lie algebra from its roots alone: a basis E_b for the 240 roots and the eight simple coroots H_k,

    [H_k, E_b] = <a_k, b> E_b,   [E_a, E_-a] = -a,   [E_a, E_b] = eps(a, b) E_(a+b) when a + b is a root,

eps(a, b) = (-1)^B(a, b), B the upper half of the Cartan matrix with ones on the diagonal (a sign for each pair; the
spectra below do not depend on it). An su(2) is a triple (e, f, h) with [h, e] = 2e, [h, f] = -2f, [e, f] = h;
J3 = h/2 and the Casimir J^2 = J3^2 + (ef + fe)/2 acts on the 248 by ad with eigenvalues j(j+1):

    a root's su(2), e = E_c, f = -E_-c, h = c:   J3(b) = <b, c>/2, so a root's labels p_k are twice its J3 under the
                                                 eight simple roots' su(2)s; e8 = e7 + (56, 2) + (1, 3)
    two orthogonal roots a, c:                   e8 = so(16) + 128 seen by so(3) x so(13): 78 + 14 x 3 + 64 x 2
    the principal su(2), h = 2 rho:              J3 = height, j = the exponents 1, 7, 11, 13, 17, 19, 23, 29 (Kostant)

The su(2) of E9's node (theta, s_0 = s_theta) has J3(b) = b_8/2: spin 0 on the storey E7, spin 1/2 on the last
slab's 112 roots with b_8 = +-1, spin 1 on +-theta. Half-whole j needs (h, b) odd; h/2 runs over E8/2E8, so the roots
with half-whole j are 0, 112 or 128 of them, never the 200 roots of the families (half_whole_class_sizes).

The pair as x ^ p. For two roots a, b the bivector a ^ b is the generator of the turn s_a s_b in their plane;
|a ^ b|^2 = |a|^2 |b|^2 - <a, b>^2 = 4 - <a, b>^2: 3 for a pair that meets (a third of a turn), 4 for an orthogonal
pair (half a turn).

Through the modem. A root's bit g_t = <w^(t+1) a, theta> is laid on link l(t) (modem.stack.links); its screen position
x_t is the sum of the spatial parts of the links so far, its momentum per tick p_t = g_t n_l(t), and over a year its
screen angular momentum is L = sum_t x_t x p_t. Every root comes back to its place (no orbital part), every L points
along one screen axis, and sigma(a) = L_x(a)/YEAR (spatial parts of the links in their own units, corners/2) is a
quadratic form that commutes with the tick: a weight kappa_c on each of the tick's clocks,

    sigma(a) = sum_c kappa_c |a_c|^2 / |a|^2.
"""
from __future__ import annotations

import itertools
import math
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple

import numpy as np

from physics.math import alphabet
from physics.math import e8
from physics.math.alphabet import BETH, DALETH
from physics.cache import freeze, tick_cache, TICK_SETTINGS, setting_cache
from physics.math.e8 import CARTAN, I8, INDEX, ROOTS, THETA, Root, exact_inverse, inner
from physics.modem import kind
from physics.machine import tick
from physics.math.e8 import turns
from physics.modem.stack import links

RANK = len(I8)
N_ROOTS = len(ROOTS)
CARTAN_INDEX: tuple[int, ...] = tuple(range(N_ROOTS, N_ROOTS + RANK))
FORCE_KINDS = ((0, 2, 0), (0, 0, 2), (0, 1, 1), (0, 0, 0))   # the force and ring roots' kinds (physics.math.kind.KINDS)
Element = dict  # {basis index: whole coefficient}


def dimension() -> int:
    """240 roots and the rank: the 248."""
    return N_ROOTS + RANK


def root_index(r: Root) -> int:
    return INDEX[Root(r)]


def _form_row(b) -> np.ndarray:
    """(<a_k, b>)_k: the pairings of b with the simple roots."""
    return np.asarray(CARTAN, dtype=np.int64) @ np.asarray(b, dtype=np.int64)


@lru_cache(maxsize=None)
def _eps(i: int, j: int) -> int:
    a, b = ROOTS[i], ROOTS[j]
    B = sum(a[k] * b[k] for k in range(RANK)) + sum(a[k] * b[m] * int(CARTAN[k][m])
                                                    for k in range(RANK) for m in range(k + 1, RANK))
    return -1 if B % 2 else 1


@lru_cache(maxsize=None)
def _basis_bracket(i: int, j: int) -> tuple[tuple[int, int], ...]:
    if i >= N_ROOTS and j >= N_ROOTS:
        return ()
    if i >= N_ROOTS:
        return ((j, int(_form_row(ROOTS[j])[i - N_ROOTS])),)
    if j >= N_ROOTS:
        return ((i, -int(_form_row(ROOTS[i])[j - N_ROOTS])),)
    a, b = ROOTS[i], ROOTS[j]
    s = a + b
    if not any(s):
        return tuple((N_ROOTS + k, -a[k]) for k in range(RANK) if a[k])
    if s in INDEX:
        return ((INDEX[s], _eps(i, j)),)
    return ()


def bracket(x: Element, y: Element) -> Element:
    out: dict[int, int] = {}
    for i, c in x.items():
        for j, d in y.items():
            for k, v in _basis_bracket(i, j):
                out[k] = out.get(k, 0) + c * d * v
    return {k: v for k, v in out.items() if v}


def jacobi(x: Element, y: Element, z: Element) -> Element:
    """[x, [y, z]] + [y, [z, x]] + [z, [x, y]]: empty on a Lie algebra."""
    out: dict[int, int] = {}
    for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
        for k, v in bracket(a, bracket(b, c)).items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def ad(x: Element) -> np.ndarray:
    n = dimension()
    M = np.zeros((n, n), dtype=np.int64)
    for i, c in x.items():
        for j in range(n):
            for k, v in _basis_bracket(i, j):
                M[k, j] += c * v
    return M


# ---- su(2)s on the holon ----------------------------------------------------------------------------------------------

class Su2(NamedTuple):
    e: Element
    f: Element
    h: tuple[int, ...]          # the Cartan element h = sum h_k H_k


def _cartan(h: tuple[int, ...]) -> Element:
    return {N_ROOTS + k: int(h[k]) for k in range(RANK) if h[k]}


def is_su2(s: Su2) -> bool:
    H = _cartan(s.h)
    return (bracket(H, s.e) == {k: 2 * v for k, v in s.e.items()}
            and bracket(H, s.f) == {k: -2 * v for k, v in s.f.items()}
            and bracket(s.e, s.f) == H)


def root_su2(c: Root) -> Su2:
    """e = E_c, f = -E_-c, h = c."""
    c = Root(c)
    s = Su2({root_index(c): 1}, {root_index(-c): -1}, tuple(c))
    assert is_su2(s)
    return s


def pair_su2(a: Root, c: Root) -> Su2:
    """The diagonal su(2) of two orthogonal roots."""
    a, c = Root(a), Root(c)
    assert inner(a, c) == 0 and a != c
    s = Su2({root_index(a): 1, root_index(c): 1}, {root_index(-a): -1, root_index(-c): -1}, tuple(a + c))
    assert is_su2(s)
    return s


def principal_su2() -> Su2:
    """h = 2 rho (<h, a_k> = 2 for every simple root), e = sum E_(a_k), f = -sum h_k E_(-a_k)."""
    inv = exact_inverse(CARTAN)
    h = tuple(int(2 * sum(inv[k][m] for m in range(RANK))) for k in range(RANK))
    simple = [Root(I8[k]) for k in range(RANK)]
    s = Su2({root_index(r): 1 for r in simple}, {root_index(-r): -h[k] for k, r in enumerate(simple)}, h)
    assert is_su2(s)
    return s


def j3(s: Su2, b: Root) -> Fraction:
    """J3 on E_b: (h, b)/2."""
    return Fraction(int(np.dot(s.h, _form_row(b))), 2)


def multiplets(s: Su2) -> dict[int, int]:
    """{2j: number of spin-j multiplets} on the 248, from the J3 multiplicities: n_j = m(j) - m(j + 1)."""
    m = Counter(int(2 * j3(s, b)) for b in ROOTS) + Counter({0: RANK})
    return {k: m[k] - m[k + 2] for k in sorted(m) if k >= 0 and m[k] - m[k + 2]}


def casimir_spectrum(s: Su2) -> dict[int, int]:
    """{4 j(j+1): multiplicity}: the eigenvalues of 4 J^2 = (ad h)^2 + 2 (ad e ad f + ad f ad e) on the 248."""
    H, E, F = ad(_cartan(s.h)), ad(s.e), ad(s.f)
    C4 = H @ H + 2 * (E @ F + F @ E)
    ev = np.linalg.eigvals(C4.astype(float))
    out = Counter(int(round(x.real)) for x in ev)
    assert all(abs(x - round(x.real)) < 1e-6 for x in ev)
    return dict(sorted(out.items()))


def half_whole_roots(s: Su2) -> set[Root]:
    return {b for b in ROOTS if j3(s, b).denominator == 2}


@lru_cache(maxsize=1)
def _classes() -> tuple[frozenset, ...]:
    out = []
    for v in itertools.product((0, 1), repeat=RANK):
        out.append(frozenset(b for b in ROOTS if inner(Root(v), b) % 2))
    return freeze(tuple(out))


def half_whole_class_sizes() -> dict[int, int]:
    """{number of roots with half-whole j: number of classes h/2 in E8/2E8}."""
    return dict(sorted(Counter(len(c) for c in _classes()).items()))


def family_roots() -> frozenset:
    return frozenset(b for b in ROOTS if kind.particle(b).kind not in FORCE_KINDS)


def best_family_mismatch() -> int:
    """The fewest roots on which a class's half-whole set and the families' roots differ."""
    fam = family_roots()
    return min(len(c ^ fam) for c in _classes())


# ---- the pair as x ^ p ---------------------------------------------------------------------------------------------

def bivector_norm(a: Root, b: Root) -> int:
    """|a ^ b|^2 = |a|^2 |b|^2 - <a, b>^2."""
    return inner(a, a) * inner(b, b) - inner(a, b) ** 2


def pair_turn(a: Root, b: Root) -> Fraction:
    """The turn s_a s_b makes in the plane of a and b, in turns (0 when b = +-a)."""
    order = e8.matrix_order(e8.reflection(a) @ e8.reflection(b))
    return Fraction(1, order) if order > 1 else Fraction(0)


# ---- turns: the Coxeter element, the tick, the turn of three ------------------------------------------------------

def _angles(M, unit: int) -> list[int]:
    """Eigen-angles of M in units of a turn/unit, each in (-unit/2, unit/2]."""
    full_turn = alphabet.turn()
    out = []
    for z in np.linalg.eigvals(np.asarray(M, dtype=float)):
        k = int(round(np.angle(z) * unit / full_turn))
        out.append(k if 2 * k > -unit else k + unit)
    return sorted(out)


def coxeter_angles() -> list[int]:
    """E8's Coxeter element s_1 ... s_8 on R^8, in thirtieths of a turn."""
    return _angles(e8.word(range(1, RANK + 1)), DALETH)


def tick_angles() -> list[int]:
    """The tick on R^8, in thirtieths of a turn."""
    return _angles(tick.tick_matrix(), DALETH)


def smallest_coxeter_turn() -> float:
    return alphabet.turn() * min(k for k in coxeter_angles() if k > 0) / DALETH


def family_turn_angles() -> list[Fraction]:
    """The turn of three on the generations (P = s_7 s_8) on R^8, in turns."""
    return sorted(Fraction(k, DALETH) for k in _angles(turns.turn_of_three(), DALETH))


# ---- through the modem: a root's loop on the screen -----------------------------------------------------------------

@lru_cache(maxsize=1)
def _link_space() -> np.ndarray:
    """The spatial parts of the four null links, doubled (whole corners of a cube): rows x, y, z, columns the links."""
    from physics.modem.modem import SCREEN_LINKS
    return freeze(np.rint(2 * np.asarray(SCREEN_LINKS)[1:]).astype(np.int64))


@tick_cache()
def _bit_rows() -> tuple[np.ndarray, ...]:
    """row_t with g_t(a) = row_t . a, t = 0 .. YEAR - 1 (the modem's convention, modem.demodulation.durations.link_map)."""
    w = np.asarray(tick.tick_matrix(), dtype=np.int64)
    r = np.asarray(THETA, dtype=np.int64) @ np.asarray(CARTAN, dtype=np.int64) @ w
    out = []
    for _ in range(BETH):
        out.append(r.copy())
        r = r @ w
    return freeze(tuple(out))


def screen_loop(a: Root) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """(net displacement, L = sum_t x_t x p_t) over a year, in doubled screen units (corners of the cube)."""
    C = _link_space()
    x = np.zeros(3, dtype=np.int64)
    L = np.zeros(3, dtype=np.int64)
    for t, row in enumerate(_bit_rows()):
        p = int(row @ np.asarray(a, dtype=np.int64)) * C[:, links.link(t)]
        L += np.cross(x, p)
        x = x + p
    return tuple(int(v) for v in x), tuple(int(v) for v in L)


def screen_spin(a: Root) -> Fraction:
    """sigma(a) = L_x(a) / YEAR in the links' own spatial units (the doubled corners give a factor 2 x 2)."""
    return Fraction(screen_loop(a)[1][0], 2 * 2 * BETH)


@tick_cache()
def _screen_form() -> np.ndarray:
    """Q with L_x(a) = a^T Q a / 2 (Q symmetric, whole)."""
    C = _link_space()
    rows = _bit_rows()
    S = np.zeros((RANK, RANK), dtype=np.int64)
    for s in range(BETH):
        for t in range(s + 1, BETH):
            k = int(np.cross(C[:, links.link(s)], C[:, links.link(t)])[0])
            if k:
                S += k * np.outer(rows[s], rows[t])
    return freeze(S + S.T)


_CLOCK_NAMES = {0: "steady", DALETH // 2: "two", DALETH // 3: "three", DALETH // 5: "five (1/5 turn)",
                2 * DALETH // 5: "five (2/5 turn)"}


@setting_cache(*TICK_SETTINGS, "turn", maxsize=1)
def screen_spin_weights() -> Mapping:
    """{clock: kappa_c}, exact (sympy): the eigenvalues of G^-1 Q / (2 x 2 x YEAR) on the tick's invariant planes."""
    full_turn = alphabet.turn()
    import sympy as sp
    G = sp.Matrix(np.asarray(CARTAN).tolist())
    M = G.inv() * sp.Matrix(_screen_form().tolist())
    w = sp.Matrix(np.asarray(tick.tick_matrix()).tolist())
    assert (w * M - M * w).is_zero_matrix
    out = {}
    for lam, _mult, vecs in M.eigenvects():
        for v in vecs:
            vn = np.array([complex(sp.N(x)) for x in v])
            wv = np.asarray(tick.tick_matrix(), dtype=float) @ vn
            cos = float(np.real(np.vdot(vn, np.asarray(CARTAN) @ wv) / np.vdot(vn, np.asarray(CARTAN) @ vn)))
            k = int(round(math.acos(max(-1.0, min(1.0, cos))) * DALETH / full_turn))
            out[_CLOCK_NAMES[k]] = sp.nsimplify(sp.simplify(lam / (2 * 2 * BETH)), [2 * alphabet.phi_exact() - 1])
    return freeze(out)


def screen_spin_from_clocks(a: Root) -> float:
    """sum_c kappa_c |a_c|^2 / |a|^2 with a_c the part of a in clock c's plane (projectors orthogonal in the form)."""
    import scipy.linalg as sla
    G = np.asarray(CARTAN, dtype=float)
    # the screen form is symmetric and G positive: Q u = lam G u has real lam and vectors orthonormal in G, also inside
    # a plane of equal lam, so each vector's share |u.G a|^2 adds up to its plane's with no grouping of eigenvalues
    lam, U = sla.eigh(_screen_form().astype(float), G)
    v = np.asarray(a, dtype=float)
    shares = (U.T @ G @ v) ** 2 / float(v @ G @ v)
    return float(lam @ shares) / (2 * 2 * BETH)


# ---- the rotor -----------------------------------------------------------------------------------------------------

def rotor_ratio(J: int, J0: int) -> Fraction:
    """E_J / E_J0 for E_J = J(J+1)/(2I)."""
    return Fraction(J * (J + 1), J0 * (J0 + 1))


def symmetric_power_spins(two_j: int, n: int) -> list[int]:
    """The 2J of the multiplets in the n-th symmetric power of spin j, with repetition."""
    ms = range(-two_j, two_j + 1, 2)
    m = Counter(sum(c) for c in itertools.combinations_with_replacement(ms, n))
    return sorted(k for k in m if k >= 0 for _ in range(m[k] - m[k + 2]))
