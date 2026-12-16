"""The tick's own screen: E8 projected on the plane where the day turns, a 30-fold screen (run 2737, CRY-NEW-533).

Which element turns E8 by a thirtieth. The package's tick w (E9's Coxeter element, config tick_element = 'nine
reflections', the default) acts on E8 as 1 + w_2 + w_3 + w_5: a still line and the clocks of two, three and five side
by side, characteristic polynomial (x - 1)(x + 1) Phi_3 Phi_5 (run 2597). It has no plane turned by 1/30; its own
planes are run 2729's layered screen (the clock of five, Penrose), the clock of three's plane (a crystal) and two
lines. The element that turns E8 as one day is c' = s_theta w, the tick with E9's node taken back (config
tick_element = 'eight reflections'; modem.modulation.two_ticks.fused_in_tick_order): E8's Coxeter element in the tick's order,
characteristic polynomial Phi_30. Its eigenvalues are zeta_30^m for E8's exponents m = 1, 7, 11, 13, 17, 19, 23, 29;
its four real planes P_1, P_7, P_11, P_13 are orthogonal and fill R^8, c' turning P_m by m/30 of a turn. The screen
is P_1 (the Coxeter plane); the hidden space is P_7 + P_11 + P_13. Every Coxeter element is conjugate to c' in W(E8),
so the screen does not depend on which one, up to an isometry.

The module. Phi_30 is irreducible and Q(zeta_30) has class number one, so E8 is a free Z[zeta_30]-module of rank one:
every root g makes g, c' g, ..., c'^7 g a Z-basis (all 240 do; cyclic_generator takes the package's first root, -theta,
E9's own node; nothing is chosen). A vector x = sum_j a_j c'^j g has the coordinate xi_x = sum_j a_j zeta^j, and its shadow on
P_m is sigma_m(xi_x) pi_m(g): the four shadows are the Minkowski embedding of Z[zeta_30] (Baake and Grimm, Aperiodic
Order vol. 1, ch. 7), the screen a cyclotomic model set of order 30.

The window, no radius put in: the hidden shadow of E8's Voronoi cell V = {x : <x, r> <= 1 for every root r}, whose
vertices are the 2160 deep holes v/2 (|v|^2 = 4) and the 17280 shallow holes v/3 (|v|^2 = 8, v not twice a root):
inradius 1/sqrt2, circumradius 1. A lattice point x is shown when its hidden part lies in the window: some y in V has
x's hidden part (a two-variable linear programme, decided at once inside radius 1/sqrt2 and outside radius 1).

The inflation: a unit lambda of the real subfield Z[2 cos(pi/15)] that is a Pisot-Vijayaraghavan number for the screen
(|sigma_1(lambda)| > 1 > |sigma_7|, |sigma_11|, |sigma_13|), the smallest such (pv_unit); its matrix p(c' + c'^-1) is
whole of determinant one and maps the screen into itself when lambda* shrinks the window into itself.

The layer classes: the primes of Z[zeta_30] above 5, 3, 2 are (1 - zeta_5), (1 - zeta_3) and the two above 2
(1 - zeta_30 is a unit, 30 not being a prime power); the classes E8 / (1 - c'^d) E8 for d = 6, 10, 15 are their
residue rings, the analogue of run 2729's depth (A4*/A4 = Z/5 on the tick's five-fold plane).

Nothing here is put in: c', the planes, the window, the unit and the classes come from E8 and the tick.
"""
from __future__ import annotations

from collections.abc import Mapping
import cmath
import itertools
import math
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable, Hashable, Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math.alphabet import DALETH as DAY
from physics.math.e8 import CARTAN, EDGES, ROOT_ARRAY, ROOTS, Root, orbits, word
from physics.machine import tick as TK
from physics.modem.modulation import two_ticks
from physics.cache import freeze

RANK = len(CARTAN)
PLANES: tuple[int, ...] = tuple(m for m in range(1, DAY // 2) if math.gcd(m, DAY) == 1)   # 1, 7, 11, 13
SCREEN = PLANES[0]
HIDDEN = PLANES[1:]
TOL = 1e-9
IntArray = NDArray[np.int64]


# ------------------------------------------------------------------------------ the elements

def tick() -> IntArray:
    """the tick as config tick_element gives it (w by default, c' under 'eight reflections')"""
    return TK.tick_matrix()


def fused() -> IntArray:
    """c' = s_theta w: E8's Coxeter element in the tick's order, the day as one turn"""
    return two_ticks.fused_in_tick_order()


def _poly_at(coeffs: Sequence[int], M: IntArray) -> IntArray:
    out = np.zeros_like(M)
    for a in coeffs:                                   # Horner, highest first
        out = out @ M + a * np.eye(len(M), dtype=np.int64)
    return out


def is_cyclotomic(M: IntArray, n: int) -> bool:
    """Phi_n(M) = 0 on E8: M makes E8 a Z[zeta_n]-module"""
    x = sp.symbols("x")
    coeffs = [int(c) for c in sp.Poly(sp.cyclotomic_poly(n, x), x).all_coeffs()]
    return bool((_poly_at(coeffs, np.asarray(M, dtype=np.int64)) == 0).all())


def _krylov(M: IntArray, v: Sequence[int]) -> IntArray:
    cols = [np.asarray(v, dtype=np.int64)]
    for _ in range(RANK - 1):
        cols.append(M @ cols[-1])
    return np.array(cols).T


def cyclic_generator(M: IntArray) -> Root | None:
    """the first root g (package order) with g, M g, ..., M^7 g a Z-basis of E8, when Phi_30(M) = 0; else None"""
    if not is_cyclotomic(M, DAY):
        return None
    for r in ROOTS:
        if abs(int(sp.Matrix(_krylov(M, r).tolist()).det())) == 1:
            return r
    return None


def generating_roots(M: IntArray) -> int:
    """how many roots g make g, M g, ..., M^7 g a Z-basis of E8"""
    return sum(1 for r in ROOTS if abs(int(sp.Matrix(_krylov(M, r).tolist()).det())) == 1)


def exponents(M: IntArray) -> tuple[int, ...]:
    """the m with zeta_30^m an eigenvalue of M, sorted"""
    vals = np.linalg.eigvals(np.asarray(M, dtype=float))
    turn = alphabet.turn()
    return tuple(sorted(int(round(cmath.phase(z) / turn * DAY)) % DAY for z in vals))


# ------------------------------------------------------------------------------ the planes

@lru_cache(maxsize=1)
def _euclid() -> NDArray[np.float64]:
    """B with B^T B = CARTAN: x's Euclidean vector is B x"""
    return freeze(np.linalg.cholesky(CARTAN.astype(float)).T)


def plane_functionals(M: IntArray, phase_from: Sequence[int] | None = None) -> dict[int, NDArray[np.complex128]]:
    """for each m in PLANES the complex functional F_m on coordinates with pi_m(x) = F_m . x, |pi_m(x)| the length of
    x's part in the real plane where M turns by m/30, and pi_m(M x) = zeta^m pi_m(x); the phase set so pi_m of
    phase_from is real and positive (no turn read)"""
    B = _euclid()
    O = B @ np.asarray(M, dtype=float) @ np.linalg.inv(B)
    vals, vecs = np.linalg.eig(O)
    out: dict[int, NDArray[np.complex128]] = {}
    zeta = alphabet.spiral(Fraction(1, DAY))
    for m in PLANES:
        z = zeta ** m
        k = int(np.argmin(np.abs(vals - z)))
        v = vecs[:, k] / np.linalg.norm(vecs[:, k])
        F = math.sqrt(2) * (v.conj() @ B)
        if phase_from is not None:
            p = F @ np.asarray(phase_from, dtype=float)
            F = F * (abs(p) / p)
        out[m] = F
    return out


@lru_cache(maxsize=1)
def _F() -> Mapping[int, NDArray[np.complex128]]:
    c = fused()
    return freeze(plane_functionals(c, cyclic_generator(c)))


def shadow(x: Sequence[float], m: int = SCREEN) -> complex:
    """pi_m(x): x's shadow on the plane P_m of c' as a complex number (m = 1: the screen)"""
    return complex(_F()[m] @ np.asarray(x, dtype=float))


def screen_norm(x: Sequence[float]) -> float:
    return abs(shadow(x, SCREEN)) ** 2


def internal_norm(x: Sequence[float]) -> float:
    return sum(abs(shadow(x, m)) ** 2 for m in HIDDEN)


def rings() -> list[list[complex]]:
    """c''s eight rings of thirty roots, each in the order of c''s action, as shadows on the screen"""
    return [[shadow(r) for r in ring] for ring in orbits(fused())]


# ------------------------------------------------------------------------------ the module Z[zeta_30]

@lru_cache(maxsize=1)
def _basis() -> tuple[IntArray, IntArray]:
    c = fused()
    g = cyclic_generator(c)
    assert g is not None
    K = _krylov(c, g)
    Ki = np.array(sp.Matrix(K.tolist()).inv().tolist(), dtype=np.int64)
    return freeze((K, Ki))


def coordinate(x: Sequence[int]) -> tuple[int, ...]:
    """a with x = sum_j a_j c'^j g: x's coordinate xi_x = sum_j a_j zeta^j in Z[zeta_30]"""
    return tuple(int(v) for v in _basis()[1] @ np.asarray(x, dtype=np.int64))


def from_coordinate(a: Sequence[int]) -> Root:
    return Root(int(v) for v in _basis()[0] @ np.asarray(a, dtype=np.int64))


def sigma(a: Sequence[int], m: int) -> complex:
    """sigma_m(sum_j a_j zeta^j) = sum_j a_j zeta^(m j)"""
    z = alphabet.spiral(Fraction(m, DAY))
    return sum(int(aj) * z ** j for j, aj in enumerate(a))


# ------------------------------------------------------------------------------ the window

def _enumerate(gram: NDArray[np.float64], bound: float) -> list[tuple[int, ...]]:
    """every whole c with c^T gram c <= bound (Fincke and Pohst)"""
    U = np.linalg.cholesky(gram).T
    n = len(U)
    out: list[tuple[int, ...]] = []
    c = [0] * n

    def rec(i: int, rest: float) -> None:
        if i < 0:
            out.append(tuple(c))
            return
        centre = -sum(U[i, j] * c[j] for j in range(i + 1, n)) / U[i, i]
        r = math.sqrt(max(rest, 0.0)) / U[i, i]
        for v in range(math.ceil(centre - r - 1e-9), math.floor(centre + r + 1e-9) + 1):
            c[i] = v
            t = U[i, i] * (v - centre)
            rec(i - 1, rest - t * t)
        c[i] = 0
    rec(n - 1, bound + 1e-9)
    return out


@lru_cache(maxsize=1)
def voronoi_vertices() -> tuple[NDArray[np.float64], ...]:
    """the 19440 vertices of E8's Voronoi cell (coordinates on the simple roots): v/2 for |v|^2 = 4, v/3 for |v|^2 = 8
    with v not twice a root"""
    twice = {tuple(2 * np.asarray(r)) for r in ROOTS}
    out: list[NDArray[np.float64]] = []
    for v in _enumerate(CARTAN.astype(float), 8.0):
        n = int(np.asarray(v) @ CARTAN @ np.asarray(v))
        if n == 4:
            out.append(np.asarray(v, dtype=float) / 2)
        elif n == 8 and v not in twice:
            out.append(np.asarray(v, dtype=float) / 3)
    return freeze(tuple(out))


def window_radii() -> tuple[float, float]:
    """(inradius, circumradius) of E8's Voronoi cell: 1/|r| for the roots' facets, the largest vertex"""
    G = CARTAN.astype(float)
    inner = min(1 / math.sqrt(float(r @ G @ r)) for r in ROOT_ARRAY.astype(float))
    outer = max(math.sqrt(float(v @ G @ v)) for v in voronoi_vertices())
    return inner, outer


@lru_cache(maxsize=1)
def _lp_data() -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """the roots' Euclidean vectors R and the screen's orthonormal Euclidean pair (e1, e2)"""
    E = _plane_basis_from(_F()[SCREEN])
    R = (_euclid() @ ROOT_ARRAY.T.astype(float)).T
    return freeze((R, E[0], E[1]))


def in_window(x: Sequence[float]) -> bool:
    """x's hidden part lies in the window, the hidden shadow of E8's Voronoi cell"""
    from scipy.optimize import linprog
    r2 = internal_norm(x)
    if r2 <= 0.5 - TOL:
        return True
    if r2 > 1.0 + TOL:
        return False
    R, e1, e2 = _lp_data()
    X = _euclid() @ np.asarray(x, dtype=float)
    Xi = X - e1 * (e1 @ X) - e2 * (e2 @ X)
    A = np.column_stack([R @ e1, R @ e2, np.ones(len(R))])
    b = 1 - R @ Xi
    res = linprog([0, 0, -1], A_ub=A, b_ub=b, bounds=[(None, None), (None, None), (None, 1)], method="highs")
    return bool(res.status == 0 and -res.fun >= -TOL)


def lattice_points(phys2: float, int2: float) -> list[tuple[int, ...]]:
    """every x in E8 with |pi_1 x|^2 <= phys2 and internal norm <= int2"""
    F = _F()[SCREEN]
    P = np.outer(F.real, F.real) + np.outer(F.imag, F.imag)
    Q = P / phys2 + (CARTAN.astype(float) - P) / int2
    return [x for x in _enumerate(Q, 2.0) if screen_norm(x) <= phys2 + TOL and internal_norm(x) <= int2 + TOL]


def model_set(phys2: float) -> list[tuple[int, ...]]:
    """the tick screen's points within |pi_1 x|^2 <= phys2: lattice points whose hidden part is in the window"""
    return [x for x in lattice_points(phys2, 1.0) if in_window(x)]


# ------------------------------------------------------------------------------ the inflation

def _two_cos(m: int) -> float:
    return 2 * math.cos(alphabet.turn() * m / DAY)


def conjugates(coeffs: Sequence[int]) -> dict[int, float]:
    """sigma_m(lambda) for lambda = sum_i a_i t^i, t = zeta + zeta^-1 = 2 cos(2 pi/30), on the four planes"""
    return {m: sum(a * _two_cos(m) ** i for i, a in enumerate(coeffs)) for m in PLANES}


@lru_cache(maxsize=None)
def pv_unit(box: int = 4) -> tuple[int, ...]:
    """the smallest PV unit of Z[2 cos(pi/15)] for the screen (|sigma_1| > 1, the hidden three below 1; units of norm
    +-1), as coefficients on 1, t, t^2, t^3; ties to the positive one"""
    best: tuple[float, int, tuple[int, ...]] | None = None
    for a in itertools.product(range(-box, box + 1), repeat=len(PLANES)):
        s = conjugates(a)
        if abs(abs(math.prod(s.values())) - 1) > 1e-9 or abs(s[SCREEN]) <= 1 + 1e-12:
            continue
        if any(abs(s[m]) >= 1 for m in HIDDEN):
            continue
        key = (round(abs(s[SCREEN]), 9), 0 if s[SCREEN] > 0 else 1, a)
        if best is None or key < best:
            best = key
    assert best is not None, "no PV unit in the box"
    return freeze(best[2])


def inflation() -> IntArray:
    """p(c' + c'^-1) for the PV unit p(t): whole, det 1, the screen stretched by sigma_1(lambda)"""
    c = fused()
    T = c + np.linalg.matrix_power(c, DAY - 1)
    out = np.zeros_like(T)
    for i, a in enumerate(pv_unit()):
        out = out + a * np.linalg.matrix_power(T, i)
    return out


def inflation_keeps_the_window() -> bool:
    """lambda* W inside W: at once when the hidden conjugates are below inradius/circumradius (the sandwich), else at
    every vertex of the Voronoi cell (one per orbit of c' and -1): the inflated vertex's hidden part is in W"""
    s = conjugates(pv_unit())
    inner, outer = window_radii()
    if max(abs(s[m]) for m in HIDDEN) <= inner / outer:
        return True
    M = inflation().astype(float)
    c = fused().astype(float)
    seen: set[tuple[float, ...]] = set()
    for v in voronoi_vertices():
        if tuple(np.round(v, 6)) in seen:
            continue
        x = v
        for _ in range(DAY):
            seen.add(tuple(np.round(x, 6)))
            seen.add(tuple(np.round(-x, 6)))
            x = c @ x
        if not in_window(M @ v):
            return False
    return True


# ------------------------------------------------------------------------------ turns and centres

def turn_orders() -> set[int]:
    """the orders n of the turns c'^k makes of the screen (by k/30 of a turn): the divisors of 30"""
    return {DAY // math.gcd(k, DAY) for k in range(DAY)}


def admits_turn(n: int) -> bool:
    return n in turn_orders()


def bipartite_halves() -> tuple[IntArray, IntArray]:
    """A, B: the products of the simple reflections of each colour of E8's tree (each a product of commuting
    reflections, an involution); A B is a Coxeter element"""
    colour = {1: 0}
    while len(colour) < RANK:
        for a, b in EDGES:
            if a in colour and b not in colour:
                colour[b] = 1 - colour[a]
            elif b in colour and a not in colour:
                colour[a] = 1 - colour[b]
    A = word(k for k in sorted(colour) if colour[k] == 0)
    B = word(k for k in sorted(colour) if colour[k] == 1)
    return A, B


def _plane_basis_from(F: NDArray[np.complex128]) -> NDArray[np.float64]:
    """an orthonormal Euclidean pair (2 x 8) spanning the plane of the functional F = sqrt2 v^H B"""
    v = (F @ np.linalg.inv(_euclid())) / math.sqrt(2)
    return np.array([math.sqrt(2) * v.real, math.sqrt(2) * v.imag])


def _restricted(g: IntArray, c: IntArray) -> NDArray[np.float64] | None:
    """g on c's first plane (2 x 2), or None when g does not keep the plane"""
    E = _plane_basis_from(plane_functionals(c)[SCREEN])
    B = _euclid()
    Og = B @ np.asarray(g, dtype=float) @ np.linalg.inv(B)
    img = Og @ E.T
    R = E @ img
    if np.abs(E.T @ R - img).max() > 1e-9:
        return None
    return R


def acts_as_mirror_on_coxeter_plane(g: IntArray, c: IntArray) -> bool:
    R = _restricted(g, c)
    return R is not None and abs(np.linalg.det(R) + 1) < 1e-9 and np.allclose(R @ R, np.eye(2), atol=1e-9)


def group_order_on_plane(gens: Sequence[IntArray], c: IntArray, cap: int = 1000) -> int:
    """the order of the group the generators make, as matrices on c's first plane"""
    mats = [_restricted(g, c) for g in gens]
    assert all(m is not None for m in mats)
    seen = {tuple(np.round(np.eye(2), 6).ravel())}
    frontier = [np.eye(2)]
    while frontier and len(seen) < cap:
        nxt = []
        for h in frontier:
            for m in mats:
                k = m @ h  # type: ignore[operator]
                key = tuple(np.round(k, 6).ravel())
                if key not in seen:
                    seen.add(key)
                    nxt.append(k)
        frontier = nxt
    return len(seen)


# ------------------------------------------------------------------------------ the layered screen (run 2729)

@lru_cache(maxsize=1)
def _layered_projector() -> NDArray[np.float64]:
    """P_(5,1) = (P_5 + K/sqrt5)/2 on coordinates: run 2729's screen, the tick's five-fold plane"""
    from physics.modem import screen
    P5 = np.array(screen.P5(), dtype=float)
    K = np.array(screen.K_operator(), dtype=float)
    return freeze((P5 + K / (2 * alphabet.phi() - 1)) / 2)          # sqrt5 = 2 phi - 1


def roots_killed_by_layered_plane() -> int:
    P = _layered_projector()
    return sum(1 for r in ROOT_ARRAY if np.abs(P @ r.astype(float)).max() < 1e-9)


def principal_angles_to_layered_plane() -> list[float]:
    """the two principal angles between the tick screen (P_1 of c') and run 2729's plane, in radians"""
    B = _euclid()
    L = B @ _layered_projector() @ np.linalg.inv(B)
    U, _, _ = np.linalg.svd(L)
    E = _plane_basis_from(_F()[SCREEN])
    cos = np.linalg.svd(E @ U[:, :2], compute_uv=False)
    return [float(math.acos(min(1.0, max(-1.0, x)))) for x in cos]


def five_sublattice() -> list[Root]:
    """L5 = Z[c'^6] g: g, c'^6 g, c'^12 g, c'^18 g (rank 4, c'^6 turning it as zeta_5)"""
    c6 = np.linalg.matrix_power(fused(), 6)
    g = np.asarray(cyclic_generator(fused()), dtype=np.int64)
    out = []
    for _ in range(4):
        out.append(Root(int(v) for v in g))
        g = c6 @ g
    return out


def l5_point(n: Sequence[int], e: int = 1) -> Root:
    """sum_j n_j c'^(6 e j) g, j = 0..4: the layered screen's sum n_j s_j carried onto L5 (e = +-1, the two ways)"""
    c6 = np.linalg.matrix_power(fused(), 6 if e == 1 else DAY - 6)
    g = np.asarray(cyclic_generator(fused()), dtype=np.int64)
    acc = np.zeros(RANK, dtype=np.int64)
    for nj in n:
        acc = acc + int(nj) * g
        g = c6 @ g
    return Root(int(v) for v in acc)


# ------------------------------------------------------------------------------ the layer classes

def _one_minus(d: int) -> IntArray:
    return np.eye(RANK, dtype=np.int64) - np.linalg.matrix_power(fused(), d)


def layer_invariants(d: int) -> tuple[int, ...]:
    """the invariant factors of E8 / (1 - c'^d) E8, ascending"""
    from sympy.matrices.normalforms import smith_normal_form
    Sm = smith_normal_form(sp.Matrix(_one_minus(d).tolist()), domain=sp.ZZ)
    return tuple(sorted(abs(int(Sm[i, i])) for i in range(RANK)))


@lru_cache(maxsize=None)
def _adjugate(d: int) -> tuple[IntArray, int]:
    M = sp.Matrix(_one_minus(d).tolist())
    adj = np.array(M.adjugate().tolist(), dtype=np.int64)
    return freeze((adj, abs(int(M.det()))))


def layer_class(x: Sequence[int], d: int) -> tuple[int, ...]:
    """x's class in E8 / (1 - c'^d) E8: adj(1 - c'^d) x mod |det| (x = y mod the sublattice iff equal)"""
    adj, n = _adjugate(d)
    return tuple(int(v) % n for v in adj @ np.asarray(x, dtype=np.int64))


def is_class_function(label: Callable[[Root], Hashable], d: int) -> bool:
    """the label is one value on all the roots of each class mod (1 - c'^d)"""
    seen: dict[tuple[int, ...], Any] = {}
    for r in ROOTS:
        k = layer_class(r, d)
        v = label(r)
        if seen.setdefault(k, v) != v:
            return False
    return True
