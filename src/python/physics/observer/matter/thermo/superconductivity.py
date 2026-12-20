"""Superconductivity (run 2749): the pair from a place's two modes, the 2 in h/2e, Cooper's bound state, the gap
equation's universal numbers, London's length, and the attraction through a second charged species.

1. The pair. A place's sixteen carries two fermion modes, up and down (observer.quantum.fermions, CRY-766). The pair operator
   P_x = c_(x,down) c_(x,up) takes both. P_x^dagger |vac> is a spin singlet; [N, P_x^dagger] = 2 P_x^dagger, so the
   pair carries two electrons' charge (the dictionary's Q_e = -1, q* = -2); the two modes carry the same parity string
   (Jordan-Wigner), which cancels in their product, so pairs at different places commute and at one place
   [P_x, P_x^dagger] = 1 - N_x: hard-core bosons (BCS 1957's b_k). A boson of charge q* with one phase around a ring
   holds the flux in units h/(|q*| e): Phi_0 = h/2e, K_J = 2e/h.
2. Cooper's problem and the gap equation (borrowed: law_bcs_reduced_pairing): a constant attraction -V on the states
   within omega of the sea, lambda = N(0) V. Cooper: the two-electron matrix 2 xi_i delta_ij - lambda sqrt(w_i w_j) on a
   quadrature of the shell (no level spacing put in). BCS: 1/lambda = int_0^omega dxi (alpha - omega)(E)/E with
   E^2 = xi^2 + Delta^2, where alpha - omega = tanh(E/2T) is the difference of the shares of a quasi-particle's two
   states at the Boltzmann ratio alpha/omega = e^(E/T) (law_maxent_boltzmann; tests/laws/test_views_of_the_basics.py).
   Removing the cutoff against T_c gives the universal equation, T_c = 1:
       int_0^inf dxi [tanh(E/2t)/E - tanh(xi/2)/xi] = 0,
   whose Delta(0) = pi e^(-gamma), Delta(t) -> pi sqrt(8/(7 zeta(3))) sqrt(1 - t), and the specific heat
   C_es = 2 int dxi (-df/dE)(E^2/t - (1/2) dDelta^2/dt) against the normal gamma = C_en/T (2 pi^2/3 with N(0) = k_B = 1,
   computed by the same integral) are computed here.
3. London: j = -(n_s q*^2/m*) A with Ampere's law gives B'' = B/lambda_L^2; pairs (mass 2m, charge 2e, density n/2)
   give lambda_L^2 = m/(mu_0 n e^2). The superfluid share n_s/n = 1 - Y(t), Y = int dxi (-df/dE).
4. The attraction (borrowed: law_jellium_overscreening): two like charges exchange rank 1 (observer.light.exchange: like
   repel); a second species of free heavy charges (the ions) responds as -Omega_p^2/w^2, which goes with the square of
   its charge, so its sign does not matter: eps(q, w) = 1 + k_s^2/q^2 - Omega_p^2/w^2 and
       V(q, w) = 4 pi e^2/(q^2 eps) = 4 pi e^2/(q^2 + k_s^2) w^2/(w^2 - Omega_q^2),  Omega_q^2 = Omega_p^2 q^2/(q^2 + k_s^2),
   attractive below Omega_q; Omega_q -> c_s q with c_s = Omega_p/k_s, Bohm and Staver's sound.

What is not here: the ions. The package has no ion lattice and no phonon spectrum, so lambda, the cutoff and omega_ln
of a metal (its T_c, strong-coupling ratios) are not computed (strong_coupling_ratio, pairing_strength raise).
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

import numpy as np
from numpy.typing import NDArray
from scipy import integrate, optimize
from scipy.linalg import solve_banded

from physics.math import alphabet as A
from physics.observer.light import exchange
from physics.observer.quantum import fermions

BORROWED_LAWS: tuple[str, ...] = ("law_bcs_reduced_pairing", "law_jellium_overscreening", "law_maxent_boltzmann")

UP, DOWN = fermions.UP, fermions.DOWN

QUAD_LIMIT = 400          # subintervals scipy's quad may use
QUAD_PANELS, QUAD_ORDER = 60, 16   # the shell's quadrature: geometric panels, Gauss-Legendre nodes a panel
QUAD_TAIL = 80.0          # beyond it tanh is 1 to e^-40 for t <= 1: the rest is done in closed form
QUAD_SPAN = 60            # -df/dE is below e^-60 beyond 60 t: the thermal integrals stop there
FIELD_GRID_DEPTHS = 16.0  # the London solve's depth in lambda_L (B(depth) = 0 costs e^-32 at the surface)


# ---- 1. the pair ---------------------------------------------------------------------------------------------------

def _place_pair() -> tuple[NDArray[np.complex128], NDArray[np.complex128]]:
    """(P, N) at one place: P = c_down c_up, N = n_up + n_down"""
    up, down = fermions.place_modes()
    return down @ up, up.conj().T @ up + down.conj().T @ down


def pair_spin() -> tuple[float, float]:
    """(<S^2>, <S_z>) of P^dagger |vac> at one place, with the place's spin built from its two modes"""
    p, _ = _place_pair()
    s = p.conj().T @ fermions.place_vacuum()
    s = s / np.linalg.norm(s)
    sx, sy, sz = fermions.place_spin()
    s2 = sx @ sx + sy @ sy + sz @ sz
    return float(np.vdot(s, s2 @ s).real), float(np.vdot(s, sz @ s).real)


def pair_count() -> int:
    """k in [N, P^dagger] = k P^dagger: the electrons a pair adds"""
    p, n = _place_pair()
    pd = p.conj().T
    comm = n @ pd - pd @ n
    k = np.vdot(pd.ravel(), comm.ravel()).real / np.vdot(pd.ravel(), pd.ravel()).real
    assert np.allclose(comm, round(k) * pd), "the commutator is a multiple of P^dagger"
    return int(round(k))


def pair_charge() -> Fraction:
    """the pair's charge: pair_count() electrons, each the dictionary's electron charge"""
    from physics.observer import dictionary
    q_e = dictionary.reading(dictionary.body_roots("electron")[0]).charge
    return pair_count() * q_e


def pair_algebra(n_places: int = 3) -> dict[str, float]:
    """the largest entries of the pair commutators on a net of n_places sixteens (Jordan-Wigner modes)"""
    c = fermions.net_modes(n_places)
    P = [(c[x][DOWN] @ c[x][UP]).tocsr() for x in range(n_places)]
    N = [(c[x][UP].conj().T @ c[x][UP] + c[x][DOWN].conj().T @ c[x][DOWN]).tocsr() for x in range(n_places)]
    import scipy.sparse as sp
    one = sp.identity(P[0].shape[0], dtype=np.complex128, format="csr")

    def norm(m: "sp.spmatrix") -> float:
        m = sp.csr_matrix(m)
        return float(np.max(np.abs(m.data))) if m.nnz else 0.0

    pairs = [(x, y) for x in range(n_places) for y in range(n_places) if x != y]
    return {
        "different places, max |[P_x, P_y^dagger]|": max(norm(P[x] @ P[y].conj().T - P[y].conj().T @ P[x]) for x, y in pairs),
        "different places, max |[P_x, P_y]|": max(norm(P[x] @ P[y] - P[y] @ P[x]) for x, y in pairs),
        "one place, max |[P, P^dagger] - (1 - N)|": max(norm(P[x] @ P[x].conj().T - P[x].conj().T @ P[x] - (one - N[x]))
                                                        for x in range(n_places)),
        "one place, max |P^2|": max(norm(P[x] @ P[x]) for x in range(n_places)),
    }


def pair_space_sign(spin: str) -> int:
    """the swap sign of the pair's two places in a spin state (observer.quantum.fermions.space_sign): singlet +1, triplet -1"""
    return fermions.space_sign(spin)


def flux_quantum() -> float:
    """h/(|q*| e) in Wb: one phase of a boson of charge q* around a ring, q* the pair's charge; h and e from CODATA"""
    from physics.data import codata
    h, e = codata.value("Planck constant")[0], codata.value("elementary charge")[0]
    return h / (abs(float(pair_charge())) * e)


def josephson_constant() -> float:
    """|q*| e/h in Hz/V"""
    from physics.data import codata
    h, e = codata.value("Planck constant")[0], codata.value("elementary charge")[0]
    return abs(float(pair_charge())) * e / h


# ---- 2. Cooper's problem and the gap equation ----------------------------------------------------------------------

@functools.lru_cache(maxsize=None)
def _shell_quadrature(omega: float, smallest: float, panels: int = QUAD_PANELS,
                      order: int = QUAD_ORDER) -> tuple[tuple[float, ...], tuple[float, ...]]:
    """Gauss-Legendre nodes and weights on [0, omega], panels growing geometrically from `smallest`"""
    edges = np.concatenate(([0.0], np.geomspace(smallest, omega, panels)))
    x, w = np.polynomial.legendre.leggauss(order)
    nodes: list[float] = []
    weights: list[float] = []
    for a, b in zip(edges[:-1], edges[1:]):
        nodes.extend((0.5 * (b - a) * x + 0.5 * (b + a)).tolist())
        weights.extend((0.5 * (b - a) * w).tolist())
    return tuple(nodes), tuple(weights)


def cooper_binding(lam: float, omega: float = 1.0) -> float:
    """-E of the lowest state of two electrons (k up, -k down) above a filled sea with the attraction -V on the shell
    0 < xi < omega, lambda = N(0) V: the lowest eigenvalue of 2 xi_i delta_ij - lambda sqrt(w_i w_j)"""
    nodes, weights = _shell_quadrature(omega, omega * 1e-12)
    xi, sw = np.array(nodes), np.sqrt(np.array(weights))
    h = np.diag(2 * xi) - lam * np.outer(sw, sw)
    return float(-np.linalg.eigvalsh(h)[0])


def alpha_minus_omega(energy: float, t: float) -> float:
    """the shares' difference of a quasi-particle's two states (empty and full) at the Boltzmann ratio
    alpha/omega = e^(E/T): alpha - omega = tanh(E/2T) (1 at T = 0)"""
    if t <= 0:
        return 1.0
    return math.tanh(energy / (2 * t))


def _gap_integral(delta: float, t: float, omega: float) -> float:
    """int_0^omega dxi tanh(E/2t)/E"""
    def f(xi: float) -> float:
        e = math.hypot(xi, delta)
        return alpha_minus_omega(e, t) / e if e > 0 else 1 / (2 * t)
    pts = [p for p in (delta, t, 10 * t) if 0 < p < omega]
    return integrate.quad(f, 0, omega, limit=QUAD_LIMIT, epsabs=1e-14, epsrel=1e-13, points=pts or None)[0]


def gap(t: float, lam: float, omega: float) -> float:
    """Delta(T) from 1/lambda = int_0^omega dxi tanh(E/2T)/E (0 at and above T_c)"""
    if t >= critical_temperature(lam, omega):
        return 0.0
    return float(optimize.brentq(lambda d: _gap_integral(d, t, omega) - 1 / lam, 1e-15 * omega, 2 * omega,
                                 xtol=1e-16, rtol=1e-14))


@functools.lru_cache(maxsize=None)
def critical_temperature(lam: float, omega: float) -> float:
    """T_c from 1/lambda = int_0^omega dxi tanh(xi/2T)/xi"""
    return float(optimize.brentq(lambda t: _gap_integral(0.0, t, omega) - 1 / lam, 1e-12 * omega, omega,
                                 xtol=1e-16, rtol=1e-14))


def _universal_residual(delta: float, t: float) -> float:
    """int_0^inf dxi [tanh(E/2t)/E - tanh(xi/2)/xi], T_c = 1 (the cutoff removed); the tail beyond QUAD_TAIL in closed
    form, int_X^inf (1/E - 1/xi) = ln(2/Delta) - asinh(X/Delta) + ln X"""
    def f(xi: float) -> float:
        e = math.hypot(xi, delta)
        normal = math.tanh(xi / 2) / xi if xi > 0 else 0.5
        return alpha_minus_omega(e, t) / e - normal
    body = integrate.quad(f, 0, QUAD_TAIL, limit=QUAD_LIMIT, epsabs=1e-14, epsrel=1e-13, points=[delta, 1.0, 5.0])[0]
    return body + math.log(2 / delta) - math.asinh(QUAD_TAIL / delta) + math.log(QUAD_TAIL)


@functools.lru_cache(maxsize=None)
def universal_gap(t: float) -> float:
    """Delta(T)/(k_B T_c) in weak coupling, t = T/T_c (0 for t >= 1)"""
    if t >= 1:
        return 0.0
    return float(optimize.brentq(lambda d: _universal_residual(d, t), 1e-9, 3.0, xtol=1e-15, rtol=1e-14))


def weak_coupling_ratio() -> float:
    """2 Delta(0)/(k_B T_c)"""
    return 2 * universal_gap(0.0)


def gap_near_tc_coefficient() -> float:
    """lim Delta(t)/sqrt(1 - t) as t -> 1 (two points, linear in 1 - t)"""
    h = 1e-4
    c1, c4 = (universal_gap(1 - k * h) / math.sqrt(k * h) for k in (1, 4))
    return (4 * c1 - c4) / 3


def _minus_df_de(energy: float, t: float) -> float:
    """-df/dE = (1/4t) sech^2(E/2t), sech^2 x = 4 e^(-2x)/(1 + e^(-2x))^2 (no overflow)"""
    x = math.exp(-abs(energy) / t)
    return 4 * x / (1 + x) ** 2 / (4 * t)


def _normal_gamma() -> float:
    """gamma = C_en/T = 2 int_-inf^inf dxi (-df/dxi) xi^2/T^2 at T = 1 (N(0) = k_B = 1; 2 pi^2/3, computed)"""
    return 2 * 2 * integrate.quad(lambda xi: _minus_df_de(xi, 1.0) * xi * xi, 0, QUAD_SPAN, limit=QUAD_LIMIT,
                                  epsabs=1e-15, epsrel=1e-13)[0]


def specific_heat(t: float) -> float:
    """C_es/(gamma T_c) at t = T/T_c: 2 int_-inf^inf dxi (-df/dE)(E^2/t - (1/2) dDelta^2/dt) / gamma"""
    d = universal_gap(t)
    step = 1e-6
    dd2 = (universal_gap(t + step) ** 2 - universal_gap(t - step) ** 2) / (2 * step) if d > 0 else 0.0

    def f(xi: float) -> float:
        e = math.hypot(xi, d)
        return _minus_df_de(e, t) * (e * e / t - 0.5 * dd2)
    both_signs = 2 * integrate.quad(f, 0, QUAD_SPAN * t, limit=QUAD_LIMIT, epsabs=1e-14, epsrel=1e-12)[0]
    return 2 * both_signs / _normal_gamma()


def specific_heat_jump() -> float:
    """Delta C/(gamma T_c) = lim (C_es(t) - C_en(t))/(gamma T_c) as t -> 1 from below, C_en = gamma T"""
    h = 1e-4
    j1, j4 = (specific_heat(1 - k * h) - (1 - k * h) for k in (1, 4))
    return (4 * j1 - j4) / 3


# ---- 3. London -----------------------------------------------------------------------------------------------------

def london_length(mass: float, density: float, charge: float, mu0: float) -> float:
    """lambda_L = sqrt(m/(mu_0 n q^2)) for carriers of mass m, density n, charge q"""
    return math.sqrt(mass / (mu0 * density * charge * charge))


def london_length_from_pairs(m_e: float, n_electrons: float, e: float, mu0: float) -> float:
    """lambda_L of the pairs: each pair_count() electrons, so mass k m, charge k e, density n/k"""
    k = pair_count()
    return london_length(k * m_e, n_electrons / k, k * e, mu0)


def field_inside(depths: float = FIELD_GRID_DEPTHS, points: int = 4001) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """B(x)/B(0) inside a superconductor filling x > 0, x in units of lambda_L: London's j = -(n_s q^2/m) A and
    Ampere's curl B = mu_0 j give B'' = B/lambda_L^2; solved by finite differences with B(0) = 1, B(depths) = 0"""
    x = np.linspace(0.0, depths, points)
    h = x[1] - x[0]
    n = points - 2
    ab = np.zeros((3, n))
    ab[0, 1:] = 1.0 / h ** 2
    ab[1] = -2.0 / h ** 2 - 1.0
    ab[2, :-1] = 1.0 / h ** 2
    rhs = np.zeros(n)
    rhs[0] = -1.0 / h ** 2
    inner = solve_banded((1, 1), ab, rhs)
    return x, np.concatenate(([1.0], inner, [0.0]))


def superfluid_share(t: float) -> float:
    """n_s/n = 1 - Y(t), Yosida's Y = int_-inf^inf dxi (-df/dE), with BCS's gap (clean, local)"""
    if t <= 0:
        return 1.0
    d = universal_gap(t)
    y = 2 * integrate.quad(lambda xi: _minus_df_de(math.hypot(xi, d), t), 0, QUAD_SPAN * t, limit=QUAD_LIMIT,
                           epsabs=1e-15, epsrel=1e-13)[0]
    return 1.0 - y


# ---- 4. the attraction ---------------------------------------------------------------------------------------------

def ion_frequency(q: float, k_s: float, omega_p: float) -> float:
    """Omega_q = Omega_p q/sqrt(q^2 + k_s^2): where eps(q, w) = 1 + k_s^2/q^2 - Omega_p^2/w^2 has its zero"""
    return omega_p * q / math.sqrt(q * q + k_s * k_s)


def pair_interaction(q_a: float, q_b: float, q: float, w: float, k_s: float, omega_p: float,
                     ion_charge: float = 1.0) -> float:
    """V(q, w)/(4 pi e^2) between charges q_a, q_b: the rank-1 exchange (observer.light.exchange: q_a q_b, like repel) over
    q^2 eps(q, w), eps = 1 + k_s^2/q^2 - ion_charge^2 Omega_p^2/w^2 (Thomas-Fermi electrons, free heavy ions; Omega_p
    for a unit ion charge)"""
    eps = 1 + (k_s / q) ** 2 - ion_charge ** 2 * omega_p ** 2 / (w * w)
    return exchange.interaction(q_a, q_b, 1) / (q * q * eps)


def bohm_staver_speed(z: int, m_over_mass: float, v_fermi: float) -> float:
    """lim Omega_q/q as q -> 0 for ions of charge z and mass M = m/m_over_mass among electrons of Fermi speed v_F
    (units m = e = n = 1, Gaussian): k_s^2 = 6 pi n e^2/E_F (Thomas-Fermi), Omega_p^2 = 4 pi (n/z) z^2 e^2/M"""
    e_f = v_fermi ** 2 / 2
    k_s = math.sqrt(6 * A.half_turn() / e_f)
    omega_p = math.sqrt(4 * A.half_turn() * z * m_over_mass)
    q = 1e-8 * k_s
    return ion_frequency(q, k_s, omega_p) / q


# ---- 5. metal-specific strong coupling and anisotropy ---------------------------------------------------------------

def carbotte_gap_ratio(tc: float, omega_ln: float) -> float:
    """Strong-coupling gap ratio 2 Delta(0) / (k_B T_c) via Carbotte (1990, Rev. Mod. Phys. 62, 1027) and
    Mitrovic, Zarate & Carbotte (1984): weak_coupling_ratio() * [1 + 12.5 (T_c / omega_ln)^2 ln(omega_ln / (2 T_c))]."""
    if tc <= 0 or omega_ln <= 2 * tc:
        return weak_coupling_ratio()
    x = tc / omega_ln
    return weak_coupling_ratio() * (1 + 12.5 * x * x * math.log(omega_ln / (2 * tc)))  # number: Mitrovic, Zarate & Carbotte (1984) strong-coupling fit coefficient 12.5


def anisotropic_gap_ratio(mean_square_anisotropy: float, *, n_quad: int = 400) -> float:
    """Weak-coupling BCS average gap ratio 2 <Delta(0)> / (k_B T_c) for separable Fermi-surface gap anisotropy
    Delta(k) = Delta_0 (1 + eta f(k)) with <f> = 0, <f^2> = 1, eta^2 = mean_square_anisotropy (Markowitz & Kadanoff
    1963; Clem 1966): 2 Delta_BCS exp(-<(1 + eta f)^2 ln|1 + eta f|> / (1 + eta^2)), integrated over uniform f on
    [-sqrt(3), sqrt(3)]."""
    if mean_square_anisotropy <= 0:
        return weak_coupling_ratio()
    eta = math.sqrt(mean_square_anisotropy)
    width = math.sqrt(3)
    xs = [(-1 + 2 * (i + 0.5) / n_quad) * width for i in range(n_quad)]
    avg = sum((1 + eta * f) ** 2 * math.log(abs(1 + eta * f)) for f in xs if abs(1 + eta * f) > 0) / n_quad
    return weak_coupling_ratio() * math.exp(-avg / (1 + mean_square_anisotropy))


def strong_coupling_ratio(symbol: str, *, from_table: bool = False) -> float:
    """2 Delta(0)/k_B T_c of a metal via Carbotte (1990). By default uses the package's own ions (jellium T_c and
    Debye cutoff); with from_table=True reads Kittel's T_c and Allen-Dynes/Carbotte omega_ln from data."""
    if from_table:
        from physics.data import solids, superconductor_gaps as G
        return carbotte_gap_ratio(G.critical_temperature(symbol), solids.omega_ln(symbol))
    from physics.observer.matter.thermo import ions
    return carbotte_gap_ratio(ions.critical_temperature(symbol), ions.debye_temperature(symbol))


def pairing_strength(symbol: str, *, from_table: bool = False) -> tuple[float, float]:
    """(lambda = N(0) V, cutoff in kelvin) of a metal. By default uses the package's own ions (Thomas-Fermi jellium
    lambda and Bohm-Staver/Ewald Debye temperature); with from_table=True reads Allen-Dynes (lambda, omega_ln)."""
    if from_table:
        from physics.data import solids
        return solids.electron_phonon_coupling(symbol), solids.omega_ln(symbol)
    from physics.observer.matter.thermo import ions
    return ions.electron_phonon_coupling(symbol), ions.debye_temperature(symbol)
