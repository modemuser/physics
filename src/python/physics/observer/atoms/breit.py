"""Two of the package's Dirac walkers exchanging one light: the two-body Breit-Pauli terms (run 2745).

The vertices. The package's Dirac H(p, m) = sum_a p_a A_a + m B (observer.atoms.spin_orbit, run 2741: the walk's Weyl step and
its mirror coupled by the mass meeting; c = 1/2) has the velocity dH/dp_a = A_a: a walker couples to light through
its own generators (p -> p - eA). Between its positive-energy spinors u(p) (canonical, u^+ u = 1, spin_orbit._spinor)

    rho = u(p')^+ u(p)          = 1 - d c^2 q^2/m^2 + i s c^2 sigma.(q x p)/m^2           (run 2741: d = 1/8, s = 1/4)
    J_a = u(p')^+ (A_a/c) u(p)  = (c/m) [kappa (p + p')_a + i g_s (sigma x q)_a]          (current_vertex)

q = p' - p; kappa (convection) and g_s (spin current, g = 4 g_s) are read off the package's matrices.

One light (Breit 1929). Exchanged at zero frequency in Coulomb gauge between two walkers (p1 -> p1 + q, p2 -> p2 - q),

    K = (4 pi e^2/q^2) [rho_1 rho_2 - J_1 . (1 - q q/q^2) . J_2]                         (light_kernel)

and to order p^2/m^2 (both electrons, m = 1, e^2 = 1)

    K = (4 pi/q^2) { 1 - 2 d c^2 q^2 + i s c^2 [s1.(q x p1) - s2.(q x p2)]
                     - 2 kappa g_s i c^2 [s1.(q x p2) - s2.(q x p1)] - 4 kappa^2 c^2 [p1.p2 - (p1.q)(p2.q)/q^2]
                     - g_s^2 c^2 (s1 x q).(s2 x q) }       (sigma's in s1, s2; Berestetskii, Lifshitz, Pitaevskii 83.9).

Fourier's transform (1/r <-> 4 pi/q^2, r/r^3 <-> -4 pi i q/q^2, (delta_ab - 3 r_a r_b/r^2)/r^3 - (8 pi/3) delta_ab
delta(r) <-> -4 pi (delta_ab - q_a q_b/q^2), (delta_ab + r_a r_b/r^2)/(2r) <-> 4 pi (delta_ab - q_a q_b/q^2)/q^2) gives
Bethe and Salpeter's eq. 39.14 with (two_body_coefficients)

    spin-same-orbit a = 4 s,  spin-other-orbit b = 8 kappa g_s,  spin-spin c_ss = 4 g_s^2,  orbit-orbit c_oo = 4 kappa^2,
    the electrons' Darwin 8 d,

and with the one-body term from the nucleus, Hartree units (c = 1/alpha, s_i = sigma_i/2):

    H_fs = (alpha^2/2) a sum_i (Z/r_i^3) l_i.s_i - (alpha^2/2) sum_(i != j) (r_ij x p_i).(a s_i + b s_j)/r_ij^3
           + c_ss alpha^2 sum_(i<j) [s_i.s_j/r_ij^3 - 3 (s_i.r_ij)(s_j.r_ij)/r_ij^5]  (+ contact terms, nought on triplets).

Helium's 1s2p 3P. The spatial amplitude is a vector (L = 1, odd), antisymmetric under the swap:

    psi_a(r1, r2) = sum_k c_k [G_k(r1, r2, r12) r2_a - G_k(r2, r1, r12) r1_a],
    G_k = r1^i r2^j r12^l exp(-A r1 - B r2)                                                (Hylleraas functions)

solved variationally on H = sum_i (-(1/2) nabla_i^2 - Z/r_i) + 1/r12 (infinite nuclear mass). Every matrix element is
a rotation scalar, evaluated at one placing of the two electrons (r1 on x, r2 in the xy plane) and integrated over
(r1, r2, r12) with the weight r1 r2 r12: in the perimetric coordinates x = r2 + r12 - r1, y = r1 + r12 - r2,
z = r1 + r2 - r12 the integrands of H are polynomials times exp(-(B/2)x - (A/2)y - ((A+B)/2) z) for each pair of a
function and a function or its swap, and Gauss-Laguerre is exact. The fine-structure operator on the nine states
(L = 1 times S = 1) follows from three scalars of the solved psi (isotropy: a vector operator's elements between the
psi_a are i eps_acb times one number, a symmetric traceless tensor's are one number times its isotropic form), its
levels read by J.

Many electrons (carbon's 2p^2 3P, sodium's 3p). The open shell's two electrons get the same operator with their own
radial functions from the atom's exact-exchange field (observer.atoms.field.hartree_fock), the nucleus screened by the core's
charge alone (Gauss; the core's direct spin-same-orbit); the mixing with the configuration's other terms is the
one-body run 2741's (observer.atoms.spin_orbit.levels). LEFT OUT: the closed core's exchange spin-other-orbit and
spin-same-orbit (Blume and Watson 1962) and core polarization.

Standard physics used: Coulomb's potential (law_coulomb_1_over_r), the swap sign (law_pauli_antisymmetry); the light's
transverse projector 1 - q q/q^2 is Maxwell's in Coulomb gauge (Breit 1929), not derived here from the package's light.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Any, Mapping

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache, freeze

BORROWED_LAWS: tuple[str, ...] = ("law_coulomb_1_over_r", "law_pauli_antisymmetry")

FW_EPS_STEPS = (2e-2, 1e-2)          # numerics: the momenta (in m/c) of the current vertex's Richardson pair
HYLLERAAS_OMEGA = 7                  # numerics: Hylleraas functions with i + j + l <= OMEGA (120 functions)
HYLLERAAS_EXPONENTS = (2.18204775, 0.84531398)   # number: numerics, (A, B) at OMEGA, the energy's minimum (optimal_exponents)
LAGUERRE_POINTS = 24                 # numerics: Gauss-Laguerre points a perimetric coordinate (exact to degree 47)
FS_RADIAL_POINTS = 64                # numerics: the fine structure's radial nodes (r1, r2, each side of r1 = r2)
FS_R12_POINTS = 32                   # numerics: its nodes in r12 between |r1 - r2| and r1 + r2

FloatArray = NDArray[np.float64]


# ------------------------------------------------------------------------------------------------ the vertices

def _so():
    from physics.observer.atoms import spin_orbit
    return spin_orbit


def _vertex(pp: np.ndarray, p: np.ndarray) -> tuple[np.ndarray, list[np.ndarray]]:
    """(rho, [J_x, J_y, J_z]): the 2 x 2 density and current between the package's spinors, m = 1."""
    so = _so()
    A, _, c = so.dirac_generators()
    u, up = so._spinor(p, 1.0), so._spinor(pp, 1.0)
    return up.conj().T @ u, [up.conj().T @ (a / c) @ u for a in A]


def _current_at(eps: float) -> dict[str, float]:
    so = _so()
    c = so.light_speed()
    m = float(np.linalg.eigvalsh(so.dirac_hamiltonian(np.zeros(3), 1.0)).max())
    p, pp = np.array([eps / c, 0, 0]), np.array([0, eps / c, 0])
    _, J = _vertex(pp, p)
    s = so.rest_spin()
    q = pp - p
    conv = (np.trace(J[0]).real / 2) * m / (c * (p + pp)[0])
    spin = float((np.trace(s[0] @ J[2]) / 2).imag) * m / (c * q[1])     # (sigma x q)_z = sigma_x q_y - sigma_y q_x
    return {"convection": float(conv), "spin": spin}


def current_vertex() -> dict[str, float]:
    """{convection kappa, spin g_s} of u(p')^+ (A_a/c) u(p) = (c/m)[kappa (p + p')_a + i g_s (sigma x q)_a], from the
    package's matrices (Richardson between the two momenta FW_EPS_STEPS)."""
    big, small = (_current_at(e) for e in FW_EPS_STEPS)
    return {k: (4 * small[k] - big[k]) / 3 for k in big}


def light_kernel(p1: np.ndarray, p2: np.ndarray, q: np.ndarray) -> np.ndarray:
    """(4 pi/q^2) [rho_1 (x) rho_2 - sum_ab (delta_ab - q_a q_b/q^2) J1_a (x) J2_b] on the two spins: one light at zero
    frequency in Coulomb gauge between two of the package's walkers, p1 -> p1 + q, p2 -> p2 - q (m = 1, e^2 = 1)."""
    p1, p2, q = (np.asarray(v, dtype=float) for v in (p1, p2, q))
    r1, J1 = _vertex(p1 + q, p1)
    r2, J2 = _vertex(p2 - q, p2)
    q2 = float(q @ q)
    T = np.eye(3) - np.outer(q, q) / q2
    k = np.kron(r1, r2) - sum(T[a, b] * np.kron(J1[a], J2[b]) for a in range(3) for b in range(3))
    return 4 * alphabet.half_turn() / q2 * k


def two_body_coefficients(anomaly: float = 0.0) -> dict[str, float]:
    """Bethe and Salpeter's eq. 39.14 coefficients from the package's vertices: spin-same-orbit 4 s, spin-other-orbit
    8 kappa g_s, spin-spin 4 g_s^2, orbit-orbit 4 kappa^2, the electrons' Darwin 8 d. anomaly a_e: g_s -> g_s (1 + a_e)
    and s -> s (1 + 2 a_e) (a moment beyond Dirac's; 0 for the package's Dirac)."""
    fw = _so().foldy_wouthuysen()
    v = current_vertex()
    s, d = fw["spin_orbit"] * (1 + 2 * anomaly), fw["darwin"]
    kappa, gs = v["convection"], v["spin"] * (1 + anomaly)
    return {"spin_same_orbit": 4 * s, "spin_other_orbit": 8 * kappa * gs, "spin_spin": 4 * gs * gs,
            "orbit_orbit": 4 * kappa * kappa, "darwin": 8 * d}


# ------------------------------------------------------------------------------------------------ the placing

def _place(r1: FloatArray, r2: FloatArray, r12: FloatArray) -> tuple[FloatArray, FloatArray]:
    """The two electrons' places for given distances: r1 on the x axis, r2 in the xy plane (any rotation scalar is a
    function of the three distances alone)."""
    cos = np.clip((r1 * r1 + r2 * r2 - r12 * r12) / (2 * r1 * r2), -1.0, 1.0)
    z = np.zeros_like(r1)
    v1 = np.stack([r1, z, z], axis=-1)
    v2 = np.stack([r2 * cos, r2 * np.sqrt(1 - cos * cos), z], axis=-1)
    return v1, v2


def hylleraas_powers(omega: int = HYLLERAAS_OMEGA) -> tuple[tuple[int, int, int], ...]:
    """(i, j, l) with i + j + l <= omega: G = r1^i r2^j r12^l exp(-A r1 - B r2)."""
    return tuple((i, j, l) for n in range(omega + 1) for i in range(n + 1) for j in range(n + 1 - i)
                 for l in [n - i - j])


class _Grid:
    """Gauss-Laguerre in the perimetric coordinates for the weight exp(-a1 r1 - a2 r2): nodes (r1, r2, r12) and weights
    carrying r1 r2 r12 dr1 dr2 dr12 (the 8 pi^2 of the orientations left out: it cancels in every ratio)."""

    def __init__(self, a1: float, a2: float, points: int = LAGUERRE_POINTS):
        t, w = np.polynomial.laguerre.laggauss(points)
        bx, by, bz = a2 / 2, a1 / 2, (a1 + a2) / 2
        X, Y, Z = np.meshgrid(t / bx, t / by, t / bz, indexing="ij")
        W = np.einsum("i,j,k->ijk", w / bx, w / by, w / bz)
        x, y, z, wt = X.ravel(), Y.ravel(), Z.ravel(), W.ravel()
        self.r1, self.r2, self.r12 = (y + z) / 2, (x + z) / 2, (x + y) / 2
        self.w = wt * self.r1 * self.r2 * self.r12 / 4
        self.v1, self.v2 = _place(self.r1, self.r2, self.r12)


def _parts(powers, A: float, B: float, r1, r2, r12, v1, v2, swap: bool, with_exp: bool):
    """For every function: (G, dG/dr1vec, dG/dr2vec) at the nodes; swap: G(r2, r1, r12). Without the exponential when
    the grid's weight carries it."""
    P = np.array(powers, dtype=float)
    i, j, l = (P[:, 0:1], P[:, 1:2], P[:, 2:3]) if not swap else (P[:, 1:2], P[:, 0:1], P[:, 2:3])
    a, b = (A, B) if not swap else (B, A)
    G = r1 ** i * r2 ** j * r12 ** l
    if with_exp:
        G = G * np.exp(-a * r1 - b * r2)
    u1, u2, u12 = v1 / r1[:, None], v2 / r2[:, None], (v1 - v2) / r12[:, None]
    g1, g2, g12 = (i / r1 - a) * G, (j / r2 - b) * G, (l / r12) * G
    d1 = g1[..., None] * u1 + g12[..., None] * u12
    d2 = g2[..., None] * u2 - g12[..., None] * u12
    return G, d1, d2


def _dot(a: FloatArray, b: FloatArray, w: FloatArray) -> FloatArray:
    """sum_n w_n a_k(n) . b_m(n) over the three components."""
    return sum((a[:, :, d] * w) @ b[:, :, d].T for d in range(3))


def _matrices(A: float, B: float, z: float, powers) -> tuple[FloatArray, FloatArray]:
    """(S, H) on the functions Phi_k = G_k r2 - swap: 2 (<D|.|D'> - <D|.|X'>), each part on its exact grid."""
    out = []
    for kind in ("direct", "exchange"):
        g = _Grid(2 * A, 2 * B) if kind == "direct" else _Grid(A + B, A + B)
        G, d1, d2 = _parts(powers, A, B, g.r1, g.r2, g.r12, g.v1, g.v2, False, False)
        v1, v2, w = g.v1, g.v2, g.w
        pot = (-z / g.r1 - z / g.r2 + 1 / g.r12) * w
        r2d1, r2d2 = np.einsum("nd,knd->kn", v2, d1), np.einsum("nd,knd->kn", v2, d2)
        if kind == "direct":
            rr = np.einsum("nd,nd->n", v2, v2)
            S = (G * rr) @ (G * w).T
            V = (G * rr) @ (G * pot).T
            T1 = _dot(d1, d1, w * rr)
            GW = G * w
            T2 = (_dot(d2, d2, w * rr) + GW @ r2d2.T + r2d2 @ GW.T + 3 * GW @ G.T)
        else:
            Gs, e1, e2 = _parts(powers, A, B, g.r1, g.r2, g.r12, g.v1, g.v2, True, False)
            rr = np.einsum("nd,nd->n", v1, v2)
            S = (G * rr) @ (Gs * w).T
            V = (G * rr) @ (Gs * pot).T
            r1e2 = np.einsum("nd,knd->kn", v1, e2)
            T1 = _dot(d1, e1, w * rr) + r2d1 @ (Gs * w).T
            T2 = _dot(d2, e2, w * rr) + (G * w) @ r1e2.T
        out.append((S, 0.5 * (T1 + T2) + V))
    (Sd, Hd), (Sx, Hx) = out
    S, H = 2 * (Sd - Sx), 2 * (Hd - Hx)
    return (S + S.T) / 2, (H + H.T) / 2


def _lowest(S: FloatArray, H: FloatArray) -> tuple[float, FloatArray]:
    """The lowest root of H c = E S c, on S's well-conditioned part (canonical orthogonalization of the functions
    scaled to unit norm)."""
    n = 1 / np.sqrt(np.diag(S))
    s, U = np.linalg.eigh(S * np.outer(n, n))
    keep = s > s.max() * 1e-14
    X = n[:, None] * (U[:, keep] / np.sqrt(s[keep]))
    e, v = np.linalg.eigh(X.T @ H @ X)
    return float(e[0]), X @ v[:, 0]


def optimal_exponents(z: float, omega: int, start: tuple[float, float] = HYLLERAAS_EXPONENTS) -> tuple[float, float]:
    """(A, B) at the energy's minimum (Nelder-Mead): the exponents are chosen by the energy alone."""
    from scipy.optimize import minimize
    powers = hylleraas_powers(omega)
    f = lambda x: _lowest(*_matrices(float(x[0]), float(x[1]), z, powers))[0]
    res = minimize(f, np.array(start), method="Nelder-Mead", options={"xatol": 1e-3, "fatol": 1e-10})
    return float(res.x[0]), float(res.x[1])


def _solve_p(z: float, omega: int, A: float, B: float) -> dict[str, Any]:
    powers = hylleraas_powers(omega)
    e, c = _lowest(*_matrices(A, B, z, powers))
    return {"energy": e, "A": A, "B": B, "coef": c, "powers": powers}


@disk_cache
def _solve_p_cached(z: float, omega: int, A: float, B: float) -> Mapping[str, Any]:
    return _solve_p(z, omega, A, B)


def helium_2_3p_state(omega: int = HYLLERAAS_OMEGA) -> Mapping[str, Any]:
    """Helium's 1s2p 3P on Hylleraas functions: {energy (E_h), A, B, coef, powers}; the exponents the energy's minimum
    (stored for HYLLERAAS_OMEGA, found by optimal_exponents for another omega)."""
    A, B = HYLLERAAS_EXPONENTS if omega == HYLLERAAS_OMEGA else optimal_exponents(2.0, omega)
    return freeze(_solve_p_cached(2.0, omega, A, B))


def helium_2_3p_energy(omega: int = HYLLERAAS_OMEGA) -> float:
    """Helium's 1s2p 3P nonrelativistic energy, E_h (infinite nuclear mass)."""
    return float(helium_2_3p_state(omega)["energy"])


# ------------------------------------------------------------------------------------------------ the fine structure

def _fs_nodes(scale: float, points_r: int = FS_RADIAL_POINTS, points_12: int = FS_R12_POINTS):
    """Nested nodes for singular operators: r1 on (0, inf) (r = scale t/(1 - t)), r2 on (0, r1) and (r1, inf), r12
    between |r1 - r2| and r1 + r2 (Gauss-Legendre, clustered at the lower end); weights carry r1 r2 r12."""
    t, w = np.polynomial.legendre.leggauss(points_r)
    t, w = (t + 1) / 2, w / 2
    r1 = scale * t / (1 - t)
    w1 = w * scale / (1 - t) ** 2
    t12, w12 = np.polynomial.legendre.leggauss(points_12)
    t12, w12 = (t12 + 1) / 2, w12 / 2
    R1, R2, R12, W = [], [], [], []
    for a, wa in zip(r1, w1):
        inner, winner = a * t, a * w                                # r2 in (0, r1)
        outer = a + scale * t / (1 - t)
        wouter = w * scale / (1 - t) ** 2
        for b_, wb in ((inner, winner), (outer, wouter)):
            lo, hi = np.abs(a - b_), a + b_
            s = t12 * t12                                           # clustered at the lower end
            r12 = lo[:, None] + (hi - lo)[:, None] * s[None, :]
            w_ = (hi - lo)[:, None] * (2 * t12 * w12)[None, :]
            R1.append(np.full(r12.shape, a).ravel())
            R2.append(np.repeat(b_, points_12))
            R12.append(r12.ravel())
            W.append((wa * wb[:, None] * w_).ravel())
    r1_, r2_, r12_, w_ = (np.concatenate(x) for x in (R1, R2, R12, W))
    return r1_, r2_, r12_, w_ * r1_ * r2_ * r12_


def _summed(powers, A: float, B: float, c: FloatArray, r1, r2, r12, swap: bool):
    """sum_k c_k (G_k, (i/r1 - a) G_k, (j/r2 - b) G_k, (l/r12) G_k) at the nodes (swap: G_k(r2, r1, r12))."""
    P = np.array(powers)
    i, j, l = (P[:, 0], P[:, 1], P[:, 2]) if not swap else (P[:, 1], P[:, 0], P[:, 2])
    a, b = (A, B) if not swap else (B, A)
    top = int(P.max()) + 1
    p1, p2, p12 = (np.stack([x ** k for k in range(top)]) for x in (r1, r2, r12))
    G = p1[i] * p2[j] * p12[l]                                         # (K, N)
    e = np.exp(-a * r1 - b * r2)
    return (c @ G * e, (c * i) @ (G / r1) * e - a * (c @ G) * e, (c * j) @ (G / r2) * e - b * (c @ G) * e,
            (c * l) @ (G / r12) * e)


def _amplitude(state: Mapping[str, Any], r1, r2, r12, v1, v2):
    """psi_a = sum_k c_k [G_k r2_a - G_k(swapped) r1_a] and its gradients J1[n, e, a] = d psi_a/d r1_e, J2 likewise."""
    A, B, c, powers = state["A"], state["B"], np.asarray(state["coef"]), state["powers"]
    u1, u2, u12 = v1 / r1[:, None], v2 / r2[:, None], (v1 - v2) / r12[:, None]
    g, g1, g2, g12 = _summed(powers, A, B, c, r1, r2, r12, False)
    gs, h1, h2, h12 = _summed(powers, A, B, c, r1, r2, r12, True)
    d1 = g1[:, None] * u1 + g12[:, None] * u12
    d2 = g2[:, None] * u2 - g12[:, None] * u12
    e1 = h1[:, None] * u1 + h12[:, None] * u12
    e2 = h2[:, None] * u2 - h12[:, None] * u12
    psi = g[:, None] * v2 - gs[:, None] * v1
    eye = np.eye(3)[None]
    J1 = np.einsum("ne,na->nea", d1, v2) - np.einsum("ne,na->nea", e1, v1) - gs[:, None, None] * eye
    J2 = np.einsum("ne,na->nea", d2, v2) + g[:, None, None] * eye - np.einsum("ne,na->nea", e2, v1)
    return psi, J1, J2


def _curl_scalar(psi, J, v):
    """sum_abc eps_acb psi_a (v x grad)_c psi_b = psi^T J v - (psi . v) tr J, per node."""
    return np.einsum("na,nab,nb->n", psi, J, v) - np.einsum("na,na->n", psi, v) * np.einsum("naa->n", J)


def fine_structure_scalars(amplitude, z: float, scale: float, points_r: int = FS_RADIAL_POINTS,
                           points_12: int = FS_R12_POINTS) -> dict[str, float]:
    """The rotation scalars of a two-electron L = 1 amplitude psi_a(r1, r2) (amplitude(r1, r2, r12, v1, v2) ->
    (psi, J1, J2); z the nucleus's charge, or the charge Z - N_core(r) a function of r): norm n = (1/3) int psi.psi; for the vector operators D_c (real; the operator is -i D_c)
    R = sum eps_acb int psi_a D_c psi_b of the nucleus's Z (v_i x grad_i)/r_i^3 (so1, so2), of
    (r_ij x grad_i)/r_ij^3 (k1, k2) and of the orbit (v_1 x grad_1 + v_2 x grad_2) (orbit); and the tensor
    int psi_c T_cd psi_d, T_cd = (delta_cd r12^2 - 3 r12_c r12_d)/r12^5 (ss)."""
    r1, r2, r12, w = _fs_nodes(scale, points_r, points_12)
    out = {k: 0.0 for k in ("n", "so1", "so2", "k1", "k2", "orbit", "ss")}
    for sl in np.array_split(np.arange(len(r1)), max(1, len(r1) // 20000)):   # number: numerics, nodes a slice (memory)
        a, b_, c_, wt = r1[sl], r2[sl], r12[sl], w[sl]
        v1, v2 = _place(a, b_, c_)
        psi, J1, J2 = amplitude(a, b_, c_, v1, v2)
        v12 = v1 - v2
        out["n"] += float(np.sum(wt * np.einsum("na,na->n", psi, psi))) / 3
        z1, z2 = (z(a), z(b_)) if callable(z) else (z, z)
        out["so1"] += float(np.sum(wt * z1 / a ** 3 * _curl_scalar(psi, J1, v1)))
        out["so2"] += float(np.sum(wt * z2 / b_ ** 3 * _curl_scalar(psi, J2, v2)))
        out["k1"] += float(np.sum(wt / c_ ** 3 * _curl_scalar(psi, J1, v12)))
        out["k2"] += float(np.sum(wt / c_ ** 3 * _curl_scalar(psi, J2, -v12)))
        out["orbit"] += float(np.sum(wt * (_curl_scalar(psi, J1, v1) + _curl_scalar(psi, J2, v2))))
        pv = np.einsum("na,na->n", psi, v12)
        out["ss"] += float(np.sum(wt * (np.einsum("na,na->n", psi, psi) * c_ ** 2 - 3 * pv * pv) / c_ ** 5))
    return out


_EPS = np.zeros((3, 3, 3))
for _a, _b, _c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
    _EPS[_a, _b, _c], _EPS[_a, _c, _b] = 1.0, -1.0


def _tensor_form() -> np.ndarray:
    """P_abcd = (delta_ac delta_bd + delta_ad delta_bc)/2 - delta_ab delta_cd/3: the one isotropic form of a symmetric
    traceless tensor's elements between the three places of L = 1."""
    d = np.eye(3)
    return (np.einsum("ac,bd->abcd", d, d) + np.einsum("ad,bc->abcd", d, d)) / 2 - np.einsum("ab,cd->abcd", d, d) / 3


def fine_structure_operator(sc: Mapping[str, float], coefficients: Mapping[str, float], alpha: float,
                            one_body: bool = True) -> tuple[np.ndarray, list[np.ndarray]]:
    """H_fs on the nine states (the places a of L = 1) x (S = 1), and J: from the scalars of fine_structure_scalars
    and the Breit-Pauli coefficients (Hartree units):
        (alpha^2/2) a sum_i Z l_i.s_i/r_i^3 - (alpha^2/2) sum_(i != j) (r_ij x p_i).(a s_i + b s_j)/r_ij^3
        + c_ss alpha^2 [s1.s2/r12^3 - 3 (s1.r12)(s2.r12)/r12^5].
    A vector operator -i D_c has elements -i eps_acb R/(6 n) between the normalized places; the tensor has t P_abcd,
    t = (int psi.T.psi)/(n sum P^2). one_body False: the two-body terms alone."""
    n = sc["n"]
    vec = lambda R: -alphabet.i() * np.einsum("acb->cab", _EPS) * R / (6 * n)   # [c][a, b]
    P = _tensor_form()
    t = sc["ss"] / (n * float(np.sum(P * P)))
    T = np.einsum("abcd->cdab", P) * t                                            # [c, d][a, b]
    half = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -alphabet.i()], [alphabet.i(), 0]]) / 2,
            np.diag([0.5, -0.5])]
    I2 = np.eye(2)
    s1 = [np.kron(x, I2) for x in half]
    s2 = [np.kron(I2, x) for x in half]
    a, b, css = coefficients["spin_same_orbit"], coefficients["spin_other_orbit"], coefficients["spin_spin"]
    so1, so2, k1, k2 = vec(sc["so1"]), vec(sc["so2"]), vec(sc["k1"]), vec(sc["k2"])
    H = np.zeros((12, 12), dtype=complex)
    for c in range(3):
        H += one_body * (alpha ** 2 / 2) * a * (np.kron(so1[c], s1[c]) + np.kron(so2[c], s2[c]))
        H += -(alpha ** 2 / 2) * (np.kron(k1[c], a * s1[c] + b * s2[c]) + np.kron(k2[c], a * s2[c] + b * s1[c]))
        for d in range(3):
            H += css * alpha ** 2 * np.kron(T[c, d], s1[c] @ s2[d])
    S2 = sum((x + y) @ (x + y) for x, y in zip(s1, s2)).real               # real: real triplet states, K is plain
    e, v = np.linalg.eigh(S2)
    trip = v[:, np.isclose(e, 2)]
    Pt = np.kron(np.eye(3), trip)
    L = [-alphabet.i() * _EPS[c] for c in range(3)]
    J = [Pt.conj().T @ (np.kron(L[c], np.eye(4)) + np.kron(np.eye(3), s1[c] + s2[c])) @ Pt for c in range(3)]
    Hf = Pt.conj().T @ H @ Pt
    return (Hf + Hf.conj().T) / 2, J


def time_reversal() -> np.ndarray:
    """U of time reversal T = U K on the nine states: the places are real functions (K alone reverses L = -i eps), the
    triplet's states real combinations of the two spins (exp(-i pi S_y) K, S_y imaginary there)."""
    from scipy.linalg import expm
    half_y = np.array([[0, -alphabet.i()], [alphabet.i(), 0]]) / 2
    I2 = np.eye(2)
    sy = np.kron(half_y, I2) + np.kron(I2, half_y)
    half = [np.array([[0, 1], [1, 0]]) / 2, half_y, np.diag([0.5, -0.5])]
    S2 = sum((np.kron(x, I2) + np.kron(I2, x)) @ (np.kron(x, I2) + np.kron(I2, x)) for x in half).real
    e, v = np.linalg.eigh(S2)
    trip = v[:, np.isclose(e, 2)]
    return np.kron(np.eye(3), trip.T @ expm(-alphabet.i() * alphabet.half_turn() * sy) @ trip)


def levels_by_j(H: np.ndarray, J: list[np.ndarray]) -> dict[Fraction, float]:
    """{J: energy} of H's eigenvalues, J read from J^2."""
    from physics.observer.atoms.spin_orbit import _quantum
    J2 = sum(x @ x for x in J)
    e, v = np.linalg.eigh(H)
    out: dict[Fraction, float] = {}
    for k in range(len(e)):
        out.setdefault(_quantum(float(np.vdot(v[:, k], J2 @ v[:, k]).real)), float(e[k]))
    return out


@disk_cache
def _helium_scalars(omega: int) -> Mapping[str, float]:
    st = helium_2_3p_state(omega)
    return fine_structure_scalars(lambda *x: _amplitude(st, *x), 2.0, 1.0)


def helium_fine_structure_operator(anomaly: float = 0.0, omega: int = HYLLERAAS_OMEGA
                                   ) -> tuple[np.ndarray, list[np.ndarray]]:
    """Helium's 2 3P fine-structure operator on its nine states, E_h, and J."""
    return fine_structure_operator(_helium_scalars(omega), two_body_coefficients(anomaly),
                                   float(config.get("alpha_em")))


def helium_2_3p(anomaly: float = 0.0, omega: int = HYLLERAAS_OMEGA) -> dict[Fraction, float]:
    """{J: energy} of helium's 2 3P from the Breit-Pauli terms of the package's walkers, E_h (from the 3P centre)."""
    return levels_by_j(*helium_fine_structure_operator(anomaly, omega))


# ------------------------------------------------------------------------------------------------ an open p^2 shell

def _open_p(z: int, subshell: str, cfg: tuple[tuple[str, int], ...]) -> tuple[FloatArray, FloatArray, Any, float]:
    """(a_k, zeta_k, core charge inside r, zeta_core): the open p orbital P(r) = sum_k a_k r^2 exp(-zeta_k r) of the
    atom's own exact-exchange field (the field's Slater functions, observer.atoms.field.hartree_fock), the core's charge
    N_core(r), and the one-body strength zeta_core = 2 s alpha^2 int P^2 (Z - N_core(r))/r^3 dr (the nucleus screened
    by the core alone: the other open electrons enter through the two-body terms)."""
    from physics.observer.atoms import spin_orbit as so
    st = so._field(z, cfg)
    b = st["basis"]
    n, l = int(subshell[:-1]), "spdfg".index(subshell[-1])
    chi = b.l(l)["chi"]
    norm = chi[:, 0] / (b.r[0] ** (l + 1) * np.exp(-b.zetas * b.r[0]))
    a = st["coef"][(l, 0)][:, n - l - 1] * norm
    P = st["coef"][(l, 0)][:, n - l - 1] @ chi
    rho = sum(q * Q * Q for _, _, q, Q in st["orbitals"])
    k_open = dict(cfg)[subshell]
    core = rho - k_open * P * P
    inside = np.cumsum(core * b.w) - 0.5 * core * b.w
    r = b.r.copy()
    s = _so().foldy_wouthuysen()["spin_orbit"]
    zeta = float(2 * s * float(config.get("alpha_em")) ** 2 * np.sum(P * P * (z - inside) / b.r ** 3 * b.w))
    return a, b.zetas.copy(), (lambda x: np.interp(x, r, inside)), zeta


def _p2_amplitude(a: FloatArray, zetas: FloatArray):
    """psi_c = R(r1) R(r2) (r1 x r2)_c / (r1 r2), R = P/r = sum_k a_k r exp(-zeta_k r): two p electrons in 3P."""
    f = lambda r: np.exp(-np.outer(r, zetas)) @ a                       # R/r
    df = lambda r: -np.exp(-np.outer(r, zetas)) @ (a * zetas)

    def amp(r1, r2, r12, v1, v2):
        f1, f2, g1, g2 = f(r1), f(r2), df(r1), df(r2)
        cr = np.cross(v1, v2)
        psi = (f1 * f2)[:, None] * cr
        u1, u2 = v1 / r1[:, None], v2 / r2[:, None]
        # d(r1 x r2)_c / d r1_e = eps_c e g r2_g ; d/d r2_e = eps_c f e r1_f
        E1 = np.einsum("ceg,ng->nec", _EPS, v2)
        E2 = np.einsum("cfe,nf->nec", _EPS, v1)
        J1 = np.einsum("n,ne,nc->nec", g1 * f2, u1, cr) + (f1 * f2)[:, None, None] * E1
        J2 = np.einsum("n,ne,nc->nec", f1 * g2, u2, cr) + (f1 * f2)[:, None, None] * E2
        return psi, J1, J2
    return amp


@disk_cache
def _carbon_parts() -> tuple[Mapping[str, float], float, tuple[tuple[str, int], ...]]:
    from physics.observer.atoms import valence
    cfg = tuple(sorted(valence.built_configuration(6).items()))
    a, zetas, core, zeta = _open_p(6, "2p", cfg)
    return fine_structure_scalars(_p2_amplitude(a, zetas), lambda r: 6 - core(r), 1.0), zeta, cfg


def carbon_ground_triplet(anomaly: float = 0.0) -> dict[Fraction, float]:
    """{J: energy} of carbon's 2s2 2p2 3P, E_h: the open shell's repulsion and one-body spin-orbit zeta_core sum_i
    l_i.s_i diagonalized on the 2p^2 modes (observer.atoms.spin_orbit.levels: the mixing with 1D2 and 1S0), plus the two-body
    Breit-Pauli terms of the two 2p electrons on the 3P (first order). Left out: the core's exchange terms."""
    from physics.observer.atoms import many_electron
    from physics.observer.atoms import spin_orbit as so
    sc, zeta, _ = _carbon_parts()
    lv = so.levels(1, 2, many_electron.slater_integrals(6, "2p"), zeta)
    one = {J: e for t, J, e in lv if t == "3P"}
    two = levels_by_j(*fine_structure_operator(sc, two_body_coefficients(anomaly), float(config.get("alpha_em")),
                                               one_body=False))
    return {J: one[J] + two[J] for J in one}


def sodium_doublet() -> float:
    """E(3p 2P3/2) - E(3p 2P1/2) of sodium, E_h. One electron outside closed shells: the two-body terms with the core are
    its direct spin-same-orbit, the core's screening (Gauss), already in the one-body zeta of observer.atoms.spin_orbit; their
    exchange part (Blume and Watson 1962) and core polarization are left out, so the doublet is run 2741's."""
    from physics.observer.atoms import spin_orbit as so
    return so.doublet(11, "3p")
