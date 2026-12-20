"""Hydrogen on Fock's sphere (Fock 1935; runs 2195, 2197, 2238; CRY-1989, CRY-1995, CRY-2077, CRY-2078).

A body of mass M bound by -k/r (observer.light.kernel's atom: the 1/r from the walk, M = tan m with m the mass angle,
k = 1/(M a_B)) obeys in momentum space

    (p^2/2M - E) phi(p) = (k / 2 pi^2) int phi(p') / |p - p'|^2 d^3p'.                                    (C)

Fock's projection. With p0^2 = -2ME, the stereographic point of momentum space on the sphere S^3,

    xi = (2 p0 p, p0^2 - p^2) / (p0^2 + p^2),       xi_4 = (p0^2 - p^2)/(p0^2 + p^2),

has |p - p'|^2 = (p0^2 + p^2)(p0^2 + p'^2) |xi - xi'|^2 / (4 p0^2) and d^3p = ((p0^2 + p^2)/(2 p0))^3 dOmega
(chordal_identity_holds, volume_identity_holds). With Phi(xi) = (p0^2 + p^2)^2 phi(p), (C) becomes

    Phi = (k M / p0) K Phi,      K Phi (xi) = (1 / 2 pi^2) int Phi(xi') / |xi - xi'|^2 dOmega'.

K depends on xi . xi' alone, so it commutes with SO(4); on the harmonics of degree n - 1 it is 1/n
(kernel_eigenvalue, by Funk and Hecke), and their Laplacian is -(n^2 - 1) (laplacian_eigenvalue): K = (1 - Lap)^(-1/2).
So k M / p0 = n, p0 = k M / n, and

    E_n = -p0^2 / 2M = E_1 / n^2,  E_1 = -M k^2 / 2,

each level holding the n^2 harmonics of degree n - 1 (harmonic_count; SO(4)'s (j, j), n = 2j + 1, Casimir n^2 - 1;
under the turns of space l = 0 .. n - 1). Fock's momentum forms phi_nl = (p0^2 + p^2)^-2 |xi_vec|^l C^(l+1)_(n-l-1)(xi_4)
solve (C) itself (residual: the angular integral done by Legendre's Q_l, the radial one by quadrature).

The modem (CRY-1989, CRY-1995). With p/p0 = e^(-eta), xi_4 = tanh eta = sin theta = u, the modem's projection
(modem.projection), and |xi_vec| = cos theta = sech eta: the levels are shifts by ln n along Mercator's cylinder. Fock's
point is the square of the chronon eta = (p0 + p)/|p0 + p| (alphabet.chronon_product): with its shares
omega = eta_0^2, alpha = |eta_vec|^2, omega - alpha = xi_4 = u and 4 alpha omega = |xi_vec|^2 (chronon_square). That the
atom's momentum is read as such a chronon is the records' reading, not shown here.

Put in, as observer.light.kernel's hydrogen (config): the mass angle (M = tan m) and the Bohr radius a_B (k = 1/(M a_B));
the 1/r field and Schrodinger's motion are the package's found laws (law_coulomb_1_over_r, law_the_thread).
Not ported here: run 2238's overlaps of the net's own states with Fock's forms (0.998 to 0.9999 at a_B = 8) and its
Runge-Lenz operator on the net (CRY-2077, CRY-2078): they need the net's eigenvectors at a box of 256 links.
Tests: tests/observer/light/test_fock.py.
"""
from __future__ import annotations

import math
from functools import lru_cache
from itertools import combinations
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.cache import freeze

BORROWED_LAWS: tuple[str, ...] = ("law_coulomb_1_over_r", "law_the_thread")

Vec = NDArray[np.float64]
SPHERE_DIM = 4                      # Fock's sphere S^3 sits in four coordinates (xi_1, xi_2, xi_3, xi_4)


# ---- the atom's scales (observer.light.kernel's hydrogen) -------------------------------------------------------------------

def mass() -> float:
    """M = tan m, m the mass angle (config mass_angle): 1 at the given eighth of a turn."""
    return math.tan(float(config.get("mass_angle")))


def coupling() -> float:
    """k = 1/(M a_B), a_B the Bohr radius in links (config a_B), as observer.light.kernel.run_hydrogen_from_light."""
    return 1 / (mass() * float(config.get("a_B")))


def p0(n: int) -> float:
    """p0 = k M / n: the sphere's radius at level n, where k M / p0 is the inverse of K's eigenvalue 1/n."""
    return coupling() * mass() / n


def level(n: int) -> float:
    """E_n = -p0(n)^2 / 2M."""
    return -p0(n) ** 2 / (2 * mass())


# ---- the projection ---------------------------------------------------------------------------------------------------

def stereographic(p: Sequence[float], p_0: float) -> Vec:
    """xi = (2 p0 p, p0^2 - p^2)/(p0^2 + p^2): (xi_1, xi_2, xi_3, xi_4) on the unit S^3."""
    p = np.asarray(p, dtype=np.float64)
    p2 = float(p @ p)
    den = p_0 ** 2 + p2
    return np.array([*(2 * p_0 * p / den), (p_0 ** 2 - p2) / den], dtype=np.float64)


def chronon(p: Sequence[float], p_0: float) -> tuple:
    """eta = (p0 + p)/|p0 + p|: the chronon (real part p0, pure part p) whose square is Fock's point."""
    q = np.array([p_0, *p], dtype=np.float64)
    return tuple(float(t) for t in q / np.linalg.norm(q))


def chronon_square(p: Sequence[float], p_0: float) -> tuple:
    """eta^2 by the chronon product: Fock's point as (xi_4; xi_1, xi_2, xi_3) (CRY-1995)."""
    eta = chronon(p, p_0)
    return alphabet.chronon_product(eta, eta)


def _symbolic_points():
    import sympy as sp
    P0 = sp.symbols("p0", positive=True)
    p, q = sp.symbols("p1:4", real=True), sp.symbols("q1:4", real=True)

    def xi(v):
        v2 = sum(t * t for t in v)
        return [2 * P0 * t / (P0 ** 2 + v2) for t in v] + [(P0 ** 2 - v2) / (P0 ** 2 + v2)]
    return sp, P0, p, q, xi


@lru_cache(maxsize=1)
def chordal_identity_holds() -> bool:
    """|p - p'|^2 = (p0^2 + p^2)(p0^2 + p'^2)|xi - xi'|^2/(4 p0^2), exactly (sympy)."""
    sp, P0, p, q, xi = _symbolic_points()
    a, b = xi(p), xi(q)
    lhs = sum((s - t) ** 2 for s, t in zip(p, q))
    rhs = (P0 ** 2 + sum(t * t for t in p)) * (P0 ** 2 + sum(t * t for t in q)) * sum((s - t) ** 2 for s, t in zip(a, b))
    return sp.cancel(sp.together(lhs - rhs / (4 * P0 ** 2))) == 0


@lru_cache(maxsize=1)
def volume_identity_holds() -> bool:
    """The projection is conformal: the sphere's metric pulled back is (2 p0/(p0^2 + p^2))^2 delta_ij, so
    d^3p = ((p0^2 + p^2)/(2 p0))^3 dOmega, exactly (sympy); and xi lies on the unit sphere."""
    sp, P0, p, _, xi = _symbolic_points()
    x = xi(p)
    if sp.cancel(sp.together(sum(t * t for t in x) - 1)) != 0:
        return False
    conformal = (2 * P0 / (P0 ** 2 + sum(t * t for t in p))) ** 2
    for i in range(len(p)):
        for j in range(len(p)):
            g = sum(sp.diff(t, p[i]) * sp.diff(t, p[j]) for t in x)
            if sp.cancel(sp.together(g - (conformal if i == j else 0))) != 0:
                return False
    return True


# ---- the kernel on the sphere -----------------------------------------------------------------------------------------

def kernel_eigenvalue(n: int) -> float:
    """K's eigenvalue on the harmonics of degree n - 1, by Funk and Hecke: a kernel f(xi . xi') on S^3 acts on them as
    |S^2| int_0^pi f(cos chi) U_(n-1)(cos chi)/U_(n-1)(1) sin^2 chi dchi, U the zonal harmonic sin(n chi)/sin chi,
    U(1) = n; here f = 1/(2 pi^2 |xi - xi'|^2) = 1/(2 pi^2 2(1 - cos chi)). Computed by quadrature: 1/n."""
    from scipy.integrate import quad
    turn, half = alphabet.turn(), alphabet.half_turn()
    sphere2 = 2 * turn                                   # |S^2| = 4 pi

    def integrand(chi: float) -> float:
        return math.sin(n * chi) * math.sin(chi) / (2 * (1 - math.cos(chi)) * n)
    val, _ = quad(integrand, 0, half)
    return sphere2 * val / (turn * half)                 # over 2 pi^2


@lru_cache(maxsize=None)
def _monomials(degree: int) -> tuple[tuple[int, ...], ...]:
    out = []

    def grow(prefix: tuple[int, ...], left: int) -> None:
        if len(prefix) == SPHERE_DIM - 1:
            out.append(prefix + (left,))
            return
        for k in range(left, -1, -1):
            grow(prefix + (k,), left - k)
    grow((), degree)
    return tuple(out)


def _laplacian_matrix(degree: int) -> NDArray[np.int64]:
    """The flat Laplacian of R^4 from degree-`degree` monomials to degree - 2."""
    src, dst = _monomials(degree), _monomials(degree - 2)
    index = {m: r for r, m in enumerate(dst)}
    M = np.zeros((len(dst), len(src)), dtype=np.int64)
    for c, m in enumerate(src):
        for a in range(SPHERE_DIM):
            if m[a] >= 2:
                t = list(m)
                t[a] -= 2
                M[index[tuple(t)], c] += m[a] * (m[a] - 1)
    return M


def _rotation_matrix(degree: int, a: int, b: int) -> NDArray[np.int64]:
    """L_ab = x_a d_b - x_b d_a on the degree-`degree` monomials (it keeps the degree)."""
    mons = _monomials(degree)
    index = {m: r for r, m in enumerate(mons)}
    M = np.zeros((len(mons), len(mons)), dtype=np.int64)
    for c, m in enumerate(mons):
        for (u, v), sign in (((a, b), 1), ((b, a), -1)):
            if m[v] >= 1:
                t = list(m)
                t[v] -= 1
                t[u] += 1
                M[index[tuple(t)], c] += sign * m[v]
    return M


@lru_cache(maxsize=None)
def harmonics(n: int) -> NDArray[np.float64]:
    """The harmonic polynomials of degree n - 1 in four coordinates (columns: coefficients on the monomials), an exact
    basis of the Laplacian's kernel (sympy)."""
    import sympy as sp
    degree = n - 1
    if degree < 2:
        return freeze(np.eye(len(_monomials(degree))))
    ns = sp.Matrix(_laplacian_matrix(degree).tolist()).nullspace()
    return freeze(np.array([[float(v) for v in col] for col in ns], dtype=np.float64).T)


def harmonic_count(n: int) -> int:
    """The number of harmonics of degree n - 1 on S^3: the dimension of the Laplacian's kernel."""
    return int(harmonics(n).shape[1])


def _casimir_on_harmonics(n: int, axes: Sequence[int]) -> NDArray[np.float64]:
    """-sum L_ab^2 over the pairs of `axes`, on the harmonics of degree n - 1, in their own basis."""
    degree, H = n - 1, harmonics(n)
    C = sum(_rotation_matrix(degree, a, b) @ _rotation_matrix(degree, a, b) for a, b in combinations(axes, 2))
    image = -np.asarray(C, dtype=np.float64) @ H
    coeffs, *_ = np.linalg.lstsq(H, image, rcond=None)
    assert np.abs(H @ coeffs - image).max() < 1e-9, "the turns left the harmonics"
    return coeffs


def laplacian_eigenvalue(n: int) -> int:
    """The sphere's Laplacian sum_(a<b) L_ab^2 on the harmonics of degree n - 1: one eigenvalue, -(n - 1)(n + 1)."""
    w = np.linalg.eigvals(-_casimir_on_harmonics(n, range(SPHERE_DIM)))
    vals = {int(round(float(t.real))) for t in w}
    assert len(vals) == 1 and np.abs(w - next(iter(vals))).max() < 1e-9, vals
    return next(iter(vals))


def so4_casimir(n: int) -> int:
    """SO(4)'s Casimir -sum L_ab^2 on the level: n^2 - 1 = 4 j (j + 1) with n = 2j + 1."""
    return -laplacian_eigenvalue(n)


def l_content(n: int) -> list[int]:
    """The turns of space (SO(3) on xi_1, xi_2, xi_3, fixing xi_4) split the level into l's: each eigenvalue l(l + 1) of
    L^2 occurs 2l + 1 times; the sorted list of the l's."""
    w = np.linalg.eigvals(_casimir_on_harmonics(n, range(SPHERE_DIM - 1))).real
    out = []
    for lam in sorted({round(float(t), 6) for t in w}):
        l = int(round((math.sqrt(1 + 4 * lam) - 1) / 2))
        assert abs(l * (l + 1) - lam) < 1e-6 and int(np.sum(np.abs(w - lam) < 1e-6)) == 2 * l + 1, (lam, w)
        out.append(l)
    return out


# ---- the momentum equation itself ---------------------------------------------------------------------------------------

def _legendre_q(l: int, z: float) -> float:
    """Legendre's Q_l(z), z > 1: Q_0 = (1/2) ln((z + 1)/(z - 1)), (k + 1) Q_(k+1) = (2k + 1) z Q_k - k Q_(k-1)."""
    q_prev, q = 0.0, 0.5 * math.log1p(2 / (z - 1))
    if l == 0:
        return q
    q_prev, q = q, z * q - 1
    for k in range(1, l):
        q_prev, q = q, ((2 * k + 1) * z * q - k * q_prev) / (k + 1)
    return q


def fock_form(n: int, l: int, p: float, p_0: float) -> float:
    """Fock's radial momentum form phi_nl(p) = (p0^2 + p^2)^-2 |xi_vec|^l C^(l+1)_(n-l-1)(xi_4) (unnormalised): the S^3
    harmonic sin^l chi C^(l+1)_(n-l-1)(cos chi) brought back by the projection."""
    from scipy.special import eval_gegenbauer
    den = p_0 ** 2 + p ** 2
    s, c = 2 * p_0 * p / den, (p_0 ** 2 - p ** 2) / den
    return float(s ** l * eval_gegenbauer(n - l - 1, l + 1, c) / den ** 2)


def residual(n: int, l: int, p0_scale: float = 1.0, points: Sequence[float] = (0.3, 0.7, 1.3, 2.9)) -> float:
    """How far Fock's form at p0 = p0_scale p0(n) is from solving (C) with E = -p0^2/2M: the largest
    |(p^2/2M - E) phi - (k/2 pi^2) int phi/|p - p'|^2 d^3p'| at p = p0 times `points`, over the largest left side there.
    The angles are done by int dOmega' P_l(cos g)/|p - p'|^2 = (2 pi/(p p')) Q_l((p^2 + p'^2)/(2 p p')), so the
    right side is (k/(pi p)) int_0^inf p' phi(p') Q_l dp' (a logarithm at p' = p, integrable)."""
    from scipy.integrate import quad
    M, k = mass(), coupling()
    pz = p0(n) * p0_scale
    E = -pz ** 2 / (2 * M)
    half = alphabet.half_turn()

    def right(p: float) -> float:
        f = lambda t: t * fock_form(n, l, t, pz) * _legendre_q(l, (p * p + t * t) / (2 * p * t))
        a, _ = quad(f, 0, p)
        b, _ = quad(f, p, 2 * p)
        c, _ = quad(f, 2 * p, np.inf)
        return k * (a + b + c) / (half * p)

    lefts, gaps = [], []
    for x in points:
        p = pz * x
        lhs = (p * p / (2 * M) - E) * fock_form(n, l, p, pz)
        lefts.append(abs(lhs))
        gaps.append(abs(lhs - right(p)))
    return max(gaps) / max(lefts)


# ---- the n = 2 multiplet --------------------------------------------------------------------------------------------------

def harmonic_2s(xi: Sequence[float]) -> float:
    """The 2s on S^3: -xi_4."""
    return -float(xi[3])


def harmonic_2pz(xi: Sequence[float]) -> float:
    """The 2p_z on S^3: xi_z."""
    return float(xi[2])


def quarter_turn_4z(xi: Sequence[float]) -> Vec:
    """The quarter turn of S^3 in the (xi_z, xi_4) plane: (xi_z, xi_4) -> (xi_4, -xi_z)."""
    x = np.asarray(xi, dtype=np.float64)
    return np.array([x[0], x[1], x[3], -x[2]], dtype=np.float64)

