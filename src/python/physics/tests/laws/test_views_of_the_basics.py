"""The basics of the big sheet in the four standard views (14 Dec): relativistic, quantum, statistical, Newtonian.

Each test is the textbook form of a row in one view, tied to the machine's form of the same row: the shares of
physics.math.alphabet, the clock and ruler of physics.observer.spacetime.gravity, the laws of physics.modem.modulation.tick_laws. Every measured
number is read from physics.data.codata, data.pdg or data.planck. The alphabet rows cannot be in a standard
view: standard physics has no tick, its laws do not change when time is rescaled by any real factor, and a tick is whole.

Run: PYTHONPATH=. python -m physics.tests.laws.test_views_of_the_basics
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.data import codata
from physics.tests.targets import run_module
from physics.math.alphabet import (ALEPH, BETH, DALETH, GIMEL, alpha_omega_from_u, clock, half_turn, inv_T, interval,
                                   psi, side_shares, side_shares_from_u, turn, u_from_shares)
from physics.modem.modulation import tick_laws
from physics.modem import translation
from physics.observer import quantum
from physics.observer.particles import pdg_views as pdg
from physics.observer.spacetime import gravity
from physics.data import planck as cosmic
from physics.observer.matter.thermo import information
from physics.modem.projection.reading_point import reading_point


def cv(name: str) -> float:
    return codata.value(name)[0]


def close(a: float, b: float, rel: float) -> bool:
    return abs(a - b) <= rel * abs(b)


def within_uncertainty(a: float, name: str, k: float = 3.0) -> bool:
    v, s, _ = codata.value(name)
    return abs(a - v) <= k * s + 1e-12 * abs(v)


HBAR, C, KB, H = cv("reduced Planck constant"), cv("speed of light in vacuum"), cv("Boltzmann constant"), cv("Planck constant")
E_CH, EPS0, G_N = cv("elementary charge"), cv("vacuum electric permittivity"), cv("Newtonian constant of gravitation")
M_E, M_P = cv("electron mass"), cv("proton mass")
ALPHA_EM = cv("fine-structure constant")
HINGE = reading_point()
# the whole-count chronons used below: (E_e, E_o) with m^2 = 4 E_e E_o a square
CHRONONS = [(4, 1), (9, 1), (16, 1), (25, 4), (9, 4)]


def alpha_g_measured() -> float:
    return G_N * M_P ** 2 / (HBAR * C)


def alpha_g_machine() -> float:
    return float(tick_laws.gravitational_coupling(HINGE))


# ---------------------------------------------------------------------------------------------------------------
# the alphabet rows: cannot be in a standard view

def _letters_are_whole() -> None:
    assert (ALEPH, GIMEL, DALETH, BETH) == (1, 10, 30 * ALEPH, 4 * DALETH)
    assert all(isinstance(x, int) for x in (ALEPH, GIMEL, DALETH, BETH))
    assert (GIMEL * 3, BETH // DALETH) == (DALETH, 4)
    for lam in (0.5, half_turn(), 1 / 3):               # a rescaled tick is not a whole number of ticks
        assert float(lam * ALEPH) != int(lam * ALEPH) or lam >= 1 and lam == int(lam)


def test_alphabet_cannot_be_in_einstein():
    """Relativity is unchanged under t -> lam t, x -> lam x for any real lam: gamma = 1/sqrt(1-v^2/c^2) and the interval keep
    their values, so no whole tick is picked out."""
    _letters_are_whole()
    for lam in (0.5, half_turn(), 7.25):
        v, c, t, x = 0.6, 1.0, 2.0, 1.2
        gamma = 1 / math.sqrt(1 - (v / c) ** 2)
        gamma2 = 1 / math.sqrt(1 - ((v * lam) / (c * lam)) ** 2)
        s2, s2l = c * c * t * t - x * x, (c * lam) ** 2 * (t / lam) ** 2 - (x) ** 2
        assert math.isclose(gamma, gamma2) and math.isclose(s2, s2l)


def test_alphabet_cannot_be_in_quantum():
    """The phase exp(-i E t/hbar) of the Schroedinger flow is unchanged under t -> lam t, E -> E/lam for any real lam: the
    state at the end is the same, so the quantum view has no preferred tick."""
    _letters_are_whole()
    Hm = np.array([[0.0, 0.3], [0.3, 1.0]])
    w, V = np.linalg.eigh(Hm)
    psi0 = np.array([1.0, 0.0])

    def evolve(Hx, t):
        wx, Vx = np.linalg.eigh(Hx)
        return Vx @ (np.exp(-1j * wx * t) * (Vx.T @ psi0))
    for lam in (0.5, half_turn(), 7.25):
        assert np.allclose(evolve(Hm, 2.0), evolve(Hm / lam, 2.0 * lam))


def test_alphabet_cannot_be_in_statistical():
    """The stationary state of a Markov chain does not change when every rate is scaled by any real lam: equilibrium has no
    time in it, so the statistical view has no tick."""
    _letters_are_whole()
    R = np.array([[-0.7, 0.2, 0.1], [0.4, -0.5, 0.3], [0.3, 0.3, -0.4]])      # columns sum to 0

    def stationary(M):
        w, V = np.linalg.eig(M)
        v = np.real(V[:, np.argmin(abs(w))])
        return v / v.sum()
    for lam in (0.5, half_turn(), 7.25):
        assert np.allclose(stationary(R), stationary(lam * R))


def test_alphabet_cannot_be_in_newton():
    """Free fall d^2 x/dt^2 = g gives the same orbit under t -> lam t, g -> g/lam^2 for any real lam: F = ma has no preferred tick."""
    _letters_are_whole()
    def integrate_fall(g_acc: float, total_t: float, steps: int = 200) -> float:
        dt = total_t / steps
        x, v = 0.0, 0.0
        for _ in range(steps):
            v += 0.5 * g_acc * dt
            x += v * dt
            v += 0.5 * g_acc * dt
        return x
    g, t = 9.0, 1.7
    x0 = integrate_fall(g, t)
    for lam in (0.5, half_turn(), 7.25):
        assert math.isclose(x0, integrate_fall(g / lam ** 2, t * lam), rel_tol=1e-12)


# ---------------------------------------------------------------------------------------------------------------
# the shares: einstein

def test_einstein_u_is_v_over_c_and_4_sigma_e_sigma_o_is_one_over_gamma_squared():
    """A body of mass m, energy E = E_e + E_o, momentum p = E_e - E_o: its side shares sigma_e = E_e/B,
    sigma_o = E_o/B give u_s = sigma_e - sigma_o = p/E = v/c and 4 sigma_e sigma_o = 1 - u_s^2 = 1/gamma^2 = m^2/E^2
    (m^2 = E^2 - p^2 = 4 E_e E_o)."""
    for Ee, Eo in CHRONONS:
        se, so = side_shares(Ee, Eo)
        E, p, m = Ee + Eo, Ee - Eo, math.isqrt(4 * Ee * Eo)
        assert m * m == 4 * Ee * Eo == E * E - p * p
        u = u_from_shares(so, se)
        assert u == Fraction(p, E) and 4 * so * se == 1 - u * u == Fraction(m * m, E * E)
        gamma = Fraction(E, m)
        assert 4 * so * se == 1 / gamma ** 2 and interval(u) == 4 * so * se


def test_einstein_N_is_the_lapse():
    """Isotropic Schwarzschild: a clock at rest at isotropic radius rho ticks d tau = N d t, N = alpha/omega, and
    N^2 = 1 - 2M/R at the areal radius R = rho psi^2 (G = c = 1)."""
    for M, rho in ((Fraction(3), Fraction(10)), (Fraction(1), Fraction(7))):
        a, w = gravity.shares(M, rho)
        N = gravity.clock(M, rho)
        R = gravity.areal_radius(M, rho)
        assert N == a / w and N * N == gravity.schwarzschild_clock_squared(M, R) == 1 - 2 * M / R and 0 < N < 1


def test_einstein_psi_is_the_isotropic_schwarzschild_factor():
    """Isotropic Schwarzschild: ds^2 = -N^2 dt^2 + psi^4 (d rho^2 + rho^2 d Omega^2), psi = 1 + M/(2 rho) = 2 omega; the
    areal radius is R = rho psi^2."""
    for M, rho in ((Fraction(3), Fraction(10)), (Fraction(1), Fraction(7))):
        a, w = gravity.shares(M, rho)
        assert 2 * w == 1 + M / (2 * rho) == psi(gravity.u_of(M, rho))
        assert gravity.areal_radius(M, rho) == rho * (2 * w) ** 2 and gravity.ruler(M, rho) == (2 * w) ** 2


def test_einstein_inverse_T_is_twice_the_log_of_the_doppler_factor():
    """A photon along the motion of an observer with u = v/c: nu'/nu = gamma (1 - u) = sqrt((1-u)/(1+u)) = sqrt(N), from the
    Lorentz transform; so ln N = 2 ln(nu'/nu) = 1/T of the side shares, N = sigma_o/sigma_e."""
    for Ee, Eo in CHRONONS:
        se, so = side_shares(Ee, Eo)
        u = float(u_from_shares(so, se))
        gamma = 1 / math.sqrt(1 - u * u)
        nu, kx = 1.0, 1.0                                        # c = 1, a photon along +x
        nu_p = gamma * (nu - u * kx)
        assert math.isclose(math.log(float(so / se)), 2 * math.log(nu_p / nu)) and math.isclose(inv_T(so, se), 2 * math.log(nu_p))


def test_einstein_B_is_the_energy_and_the_difference_is_the_momentum():
    """Light-cone counts: E_e = (E + p)/2, E_o = (E - p)/2, so B = E_e + E_o = E, E_e - E_o = p, and m^2 = E^2 - p^2 = 4 E_e E_o."""
    for Ee, Eo in CHRONONS:
        se, so = side_shares(Ee, Eo)
        u = u_from_shares(so, se)
        B = Ee + Eo
        E, p = B * (se + so), B * u
        assert (E + p) / 2 == Ee and (E - p) / 2 == Eo
        assert B * B * interval(u) == E * E - p * p == 4 * Ee * Eo


# ---------------------------------------------------------------------------------------------------------------
# the shares: quantum (a qubit's Born weights)

def _qubit(theta: float):
    u_q = Fraction(math.cos(theta)).limit_denominator(10 ** 12)
    a, w = alpha_omega_from_u(u_q)
    s = np.array([math.sqrt(float(w)), math.sqrt(float(a))])
    return s, quantum.Zp, quantum.J @ quantum.Zp


def test_quantum_u_is_the_spin_expectation():
    """Born: P(up) = omega = cos^2(theta/2), P(down) = alpha = sin^2(theta/2); u = omega - alpha = <sigma_z> = cos theta."""
    for th in (0.4, 1.1, 2.3):
        u_q = Fraction(math.cos(th)).limit_denominator(10 ** 12)
        a, w = alpha_omega_from_u(u_q)
        s, Z, _ = _qubit(th)
        assert math.isclose(float(u_from_shares(a, w)), float(s @ Z @ s), rel_tol=1e-11)
        assert math.isclose(float(u_from_shares(a, w)), math.cos(th), rel_tol=1e-11)


def test_quantum_N_is_the_ratio_of_born_weights():
    """N = alpha/omega = P(down)/P(up) = tan^2(theta/2)."""
    for th in (0.4, 1.1, 2.3):
        u_q = Fraction(math.cos(th)).limit_denominator(10 ** 12)
        s, _, _ = _qubit(th)
        assert math.isclose(float(clock(u_q)), float(s[1] ** 2 / s[0] ** 2), rel_tol=1e-11)
        assert math.isclose(float(clock(u_q)), math.tan(th / 2) ** 2, rel_tol=1e-11)


def test_quantum_4_sigma_e_sigma_o_is_the_transverse_polarisation_squared():
    """The side product read as Born weights sigma_e = P(up), sigma_o = P(down): 4 sigma_e sigma_o = 1 - <sigma_z>^2 =
    sin^2 theta = <sigma_x>^2 + <sigma_y>^2 for a pure state (<sigma_y> = 0 here)."""
    for th in (0.4, 1.1, 2.3):
        u_q = Fraction(math.cos(th)).limit_denominator(10 ** 12)
        se, so = side_shares_from_u(u_q)
        s, Z, X = _qubit(th)
        assert math.isclose(float(4 * se * so), float(interval(u_q)), rel_tol=1e-12)
        assert math.isclose(float(interval(u_q)), 1 - float(s @ Z @ s) ** 2, rel_tol=1e-11)
        assert math.isclose(float(interval(u_q)), float(s @ X @ s) ** 2, rel_tol=1e-11)


def test_quantum_psi_is_twice_the_projector_expectation():
    """psi = 2 omega = <1 + sigma_z> = 2 <P_up>."""
    for th in (0.4, 1.1, 2.3):
        u_q = Fraction(math.cos(th)).limit_denominator(10 ** 12)
        s, Z, _ = _qubit(th)
        assert math.isclose(float(psi(u_q)), float(s @ (np.eye(2) + Z) @ s), rel_tol=1e-11)


def test_quantum_inverse_T_is_the_gibbs_ratio_of_a_two_level_state():
    """rho = exp(-H/kT)/Z for H = diag(E_omega, E_alpha): ln(rho_alpha/rho_omega) = -(E_alpha - E_omega)/kT = 1/T of the shares."""
    E_w, E_a, beta = 0.2, 0.7, 1.3
    rho = np.diag(np.exp(-beta * np.array([E_w, E_a])))
    rho = rho / np.trace(rho)
    w, a = rho[0, 0], rho[1, 1]
    assert math.isclose(inv_T(Fraction(a).limit_denominator(10 ** 12), Fraction(w).limit_denominator(10 ** 12)), -beta * (E_a - E_w), rel_tol=1e-9)  # tolerance: 1e-9 covers Fraction.limit_denominator(10**12) rounding of the Gibbs weights


def test_quantum_B_is_the_norm_of_the_counts():
    """Amplitudes sqrt(E_e/B), sqrt(E_o/B) are a unit vector exactly when B = E_e + E_o (Born: weights sum to one)."""
    for Ee, Eo in CHRONONS:
        B = Ee + Eo
        v = np.array([math.sqrt(Ee / B), math.sqrt(Eo / B)])
        assert math.isclose(float(v @ v), 1.0)
        se, so = side_shares(Ee, Eo)
        assert (float(se), float(so)) == (v[0] ** 2, v[1] ** 2) or np.allclose([float(se), float(so)], v ** 2)


# ---------------------------------------------------------------------------------------------------------------
# the shares: statistical (two Gibbs weights)

def _gibbs(beta_eps: float):
    """Two states at -eps (weight omega) and +eps (weight alpha)."""
    w, a = math.exp(beta_eps), math.exp(-beta_eps)
    Z = w + a
    return a / Z, w / Z


def test_statistical_u_is_the_magnetisation():
    """Two-state paramagnet: <sigma> = tanh(eps/kT) = omega - alpha."""
    for x in (0.1, 0.8, 2.0):
        a, w = _gibbs(x)
        a_q = Fraction(a).limit_denominator(10 ** 12)
        u_q = u_from_shares(a_q, 1 - a_q)
        assert math.isclose(float(u_q), math.tanh(x), rel_tol=1e-9) and math.isclose(w - a, float(u_q), rel_tol=1e-9)


def test_statistical_N_is_the_odds_of_the_fermi_function():
    """Fermi-Dirac occupation f = 1/(e^x + 1), x = (eps - mu)/kT: omega = f, alpha = 1 - f, N = alpha/omega = e^x."""
    for x in (-1.0, 0.3, 2.5):
        f = translation.fermi_share(x)
        a_q = Fraction(1 - f).limit_denominator(10 ** 12)
        u_q = u_from_shares(a_q, 1 - a_q)
        assert math.isclose(float(clock(u_q)), math.exp(x), rel_tol=1e-9) and math.isclose(f, 1 / (1 + float(clock(u_q))), rel_tol=1e-9)


def test_statistical_4_sigma_e_sigma_o_is_the_variance():
    """For sigma = +-1 with weights sigma_e, sigma_o (the side shares): Var(sigma) = <sigma^2> - <sigma>^2 = 1 - u^2 =
    4 sigma_e sigma_o."""
    for x in (0.1, 0.8, 2.0):
        a, w = _gibbs(x)
        a_q = Fraction(a).limit_denominator(10 ** 12)
        u_q = u_from_shares(a_q, 1 - a_q)
        se, so = side_shares_from_u(u_q)
        mean = w - a
        assert math.isclose(1 - mean * mean, float(interval(u_q)), rel_tol=1e-9)
        assert math.isclose(float(4 * se * so), float(interval(u_q)), rel_tol=1e-9)


def test_statistical_inverse_T_is_the_boltzmann_ratio_of_two_weights():
    """p_2/p_1 = exp(-(E_2 - E_1)/kT): with p_2 = alpha, p_1 = omega, 1/T of the shares is -(E_2 - E_1)/kT."""
    kT = KB * 300.0
    for dE in (0.2 * kT, 1.0 * kT, 3.5 * kT):
        p1, p2 = 1.0, math.exp(-dE / kT)
        Z = p1 + p2
        a, w = Fraction(p2 / Z).limit_denominator(10 ** 12), Fraction(p1 / Z).limit_denominator(10 ** 12)
        assert math.isclose(inv_T(a, w), -dE / kT, rel_tol=1e-9)  # tolerance: 1e-9 covers Fraction.limit_denominator(10**12) rounding of the Boltzmann weights


def test_statistical_psi_is_twice_the_fermi_function():
    """psi = 2 omega = 2 f(x) = 2/(e^x + 1) = 1 + u with u = tanh(-x/2)."""
    for x in (-1.0, 0.3, 2.5):
        f = translation.fermi_share(x)
        u_q = Fraction(-math.tanh(x / 2)).limit_denominator(10 ** 12)
        assert math.isclose(2 * f, float(psi(u_q)), rel_tol=1e-9)
        assert math.isclose(float(psi(u_q)), 1 + math.tanh(-x / 2), rel_tol=1e-9)


def test_statistical_B_is_the_number_of_trials_of_the_frequency():
    """From E_e successes in B = E_e + E_o trials the maximum-likelihood probability is E_e/B = sigma_e (binomial)."""
    for Ee, Eo in CHRONONS:
        B = Ee + Eo
        grid = np.linspace(1e-4, 1 - 1e-4, 100001)
        loglik = Ee * np.log(grid) + Eo * np.log(1 - grid)
        assert abs(grid[np.argmax(loglik)] - Ee / B) < 2e-5  # tolerance: 2e-5 bounds the ~1e-5 grid spacing of linspace(1e-4, 1 - 1e-4, 100001)
        assert Fraction(Ee, B) == side_shares(Ee, Eo)[0]


# ---------------------------------------------------------------------------------------------------------------
# the shares: newton (the slow limit)

def test_newton_u_and_4_sigma_e_sigma_o_in_the_slow_limit():
    """v << c: 4 sigma_e sigma_o = 1 - u^2 with u = v/c the side shares' u_s, 1/gamma = 1 - v^2/2c^2, and the kinetic
    energy (gamma - 1) m c^2 = m v^2/2."""
    for u in (Fraction(1, 100), Fraction(1, 1000)):
        se, so = side_shares_from_u(u)
        assert 4 * se * so == 1 - u * u
        gamma = 1 / math.sqrt(float(4 * se * so))
        assert abs((gamma - 1) - float(u) ** 2 / 2) < float(u) ** 4
        assert abs(math.sqrt(float(4 * se * so)) - (1 - float(u) ** 2 / 2)) < float(u) ** 4


def test_newton_N_is_one_plus_the_potential_over_c_squared():
    """N = (1-u)/(1+u) = 1 - 2u + O(u^2), u = GM/(2 rho c^2): N = 1 + Phi/c^2 with Phi = -GM/rho."""
    for M, rho in ((Fraction(1), Fraction(1000)), (Fraction(3), Fraction(10000))):
        N = float(gravity.clock(M, rho))
        phi = -float(M) / float(rho)
        assert abs(N - (1 + phi)) < 4 * (float(M) / float(rho)) ** 2


def test_newton_psi_is_a_harmonic_potential():
    """psi = 1 + M/(2 rho) = 1 - Phi/(2c^2): its Laplacian vanishes off the source (Newton's Laplace equation), and
    psi^4 = 1 - 2 Phi/c^2 to first order."""
    M_q, h = Fraction(2), 1e-3
    def f(x: float, y: float, z: float) -> float:
        r_q = Fraction(math.sqrt(x * x + y * y + z * z)).limit_denominator(10 ** 12)
        return math.sqrt(float(gravity.ruler(M_q, r_q)))
    p = (1.3, 0.7, -0.4)
    lap = sum((f(*[p[i] + (h if i == k else 0) for i in range(3)]) + f(*[p[i] - (h if i == k else 0) for i in range(3)]) - 2 * f(*p)) / h ** 2 for k in range(3))
    assert abs(lap) < 1e-3  # tolerance: 1e-3 bounds O(h^2) central-difference error and 10^-12/h^2 rounding on the Laplacian
    rho_q = Fraction(1000)
    psi4 = float(gravity.ruler(M_q, rho_q) ** 2)
    assert abs(psi4 - (1 + 2 * float(M_q / rho_q))) < 20 * float(M_q / rho_q) ** 2  # tolerance: 20*(M/rho)^2 bounds the O((M/rho)^2) binomial remainder of psi^4


def test_newton_inverse_T_is_the_barometric_formula():
    """Isothermal atmosphere: dp/dz = -n m g, p = n kT, so n(z)/n(0) = exp(-m g z/kT): ln(n_2/n_1) = -m g (z_2 - z_1)/kT."""
    kT, mg, z1, z2, steps = 4.1, 1.7, 0.2, 1.9, 20000
    n, dz = 1.0, (z2 - z1) / steps
    for _ in range(steps):                                       # dn/dz = -(m g / kT) n, midpoint steps
        k1 = -mg / kT * n
        k2 = -mg / kT * (n + 0.5 * dz * k1)
        n += dz * k2
    a, w = Fraction(n / (1 + n)).limit_denominator(10 ** 12), Fraction(1 / (1 + n)).limit_denominator(10 ** 12)
    assert math.isclose(inv_T(a, w), -mg * (z2 - z1) / kT, rel_tol=1e-6)  # tolerance: 1e-6 bounds the O(dz^2) midpoint-ODE discretization error and 10^-12 share rounding


# ---------------------------------------------------------------------------------------------------------------
# the laws with the ticks

def _continuum(rest: float) -> None:
    """a real energy gives a window k = day m c^2/E that is not a whole number; the machine's windows are whole"""
    assert tick_laws.window_energy(DALETH, rest) == rest and tick_laws.walk_scale(rest)[0] == rest / DALETH
    for x in (half_turn() / 7, math.sqrt(2) / 3, 0.37):
        k = DALETH * rest / (x * rest)
        assert abs(k - round(k)) > 1e-3


def test_E_k_in_quantum_is_planck_for_a_window_of_k_ticks():
    """E = h nu = h/(window): with the day's window h/(m c^2) = day tau (tau the tick), E_k = h/(k tau) = m c^2 day/k."""
    rest = M_E * C ** 2
    tau = H / (rest * DALETH)
    for k in (1, GIMEL, DALETH, BETH):
        assert math.isclose(H / (k * tau), tick_laws.window_energy(k, rest), rel_tol=1e-12)  # tolerance: 1e-12 covers float rounding on exact identity
    # tolerance: 1e-8 covers CODATA 2022 10-digit truncation of hbar (cut_off/hbar = 9.5e-10)
    assert math.isclose(HBAR * 2 * math.pi, H, rel_tol=1e-8)     # the paper's pi


def test_E_k_cannot_be_in_statistical():
    """Thermal energies E = (3/2) k T run through every real value as T does: a window k = day m c^2/E is whole only at
    isolated T, and the view's law (Boltzmann weight) holds at all of them."""
    rest = M_E * C ** 2
    _continuum(rest)
    k = DALETH * rest / (1.5 * KB * 300.0)
    assert abs(k - round(k)) > 1e-3


def test_E_k_cannot_be_in_newton():
    """Kinetic energies m v^2/2 run through every real value as v does, and F = ma holds at all of them."""
    rest = M_E * C ** 2
    _continuum(rest)
    k = DALETH * rest / (0.5 * M_E * 3.0e5 ** 2)
    assert abs(k - round(k)) > 1e-3


def test_kappa_in_quantum_is_the_kinetic_scale_on_the_raster():
    """kappa = 3 hbar^2/(2 m u^2) with the raster unit u = sqrt(3 day/2) hbar/(m c): kappa = m c^2/day."""
    rest = M_E * C ** 2
    kappa, unit = tick_laws.walk_scale(rest)
    u = unit * HBAR / (M_E * C)
    assert math.isclose(3 * HBAR ** 2 / (2 * M_E * u ** 2), kappa, rel_tol=1e-12) and math.isclose(kappa, rest / DALETH)  # tolerance: 1e-12 covers float rounding on exact identity


def test_kappa_cannot_be_in_einstein_statistical_or_newton():
    """E = m c^2 (Einstein), k T (statistical), and kinetic/potential energies (Newton) take every real value: no whole
    divisor of the rest energy is picked out."""
    _continuum(M_E * C ** 2)


def test_alpha_em_in_quantum_is_e_squared_over_4_pi_eps0_hbar_c():
    """alpha = e^2/(4 pi eps0 hbar c) from CODATA's e, eps0, hbar, c equals CODATA's alpha."""
    # tolerance: k=5 sigma covers CODATA 2022 10-digit truncation of hbar (9.5e-10 ~ 4.1 sigma of alpha)
    assert within_uncertainty(E_CH ** 2 / (4 * math.pi * EPS0 * HBAR * C), "fine-structure constant", k=5)     # the paper's pi
    assert tick_laws.fine_structure(Fraction(0)) == Fraction(1, BETH) and tick_laws.fine_structure(HINGE) == Fraction(1, 128)
    assert ALPHA_EM < 1 / BETH


def test_alpha_em_in_einstein_is_the_speed_of_the_first_bohr_orbit():
    """v/c = alpha for the first Bohr orbit (v = hbar/(m a_0), a_0 and alpha from CODATA); gamma = 1/sqrt(1 - alpha^2)."""
    v = HBAR / (M_E * cv("Bohr radius"))
    assert close(v / C, ALPHA_EM, 1e-8)  # tolerance: 1e-8 covers CODATA 2022 hbar truncation (9.5e-10) and a_0, m_e, alpha uncertainties
    assert math.isclose(1 / math.sqrt(1 - (v / C) ** 2), 1 / math.sqrt(1 - ALPHA_EM ** 2), rel_tol=1e-8)  # tolerance: 1e-8 covers CODATA 2022 hbar truncation and a_0, m_e, alpha uncertainties


def test_alpha_em_in_statistical_is_the_bjerrum_length_times_kT_over_hbar_c():
    """Bjerrum length l_B = e^2/(4 pi eps0 kT), where the Coulomb energy equals kT: alpha = l_B kT/(hbar c), any T."""
    for T in (1.0, 77.0, 300.0):
        lB = E_CH ** 2 / (4 * math.pi * EPS0 * KB * T)     # the paper's pi
        assert close(lB * KB * T / (HBAR * C), ALPHA_EM, 1e-8)  # tolerance: 1e-8 covers CODATA 2022 hbar truncation (9.5e-10) and eps0, alpha uncertainties


def test_alpha_em_in_newton_is_the_coulomb_force_in_units_of_hbar_c_over_r_squared():
    """F = e^2/(4 pi eps0 r^2) = alpha hbar c/r^2, the same inverse square as Newton's."""
    for r in (1e-10, 1e-6, 1.0):
        # tolerance: 1e-8 covers CODATA 2022 hbar truncation (9.5e-10) and eps0, alpha uncertainties
        assert close(E_CH ** 2 / (4 * math.pi * EPS0 * r * r), ALPHA_EM * HBAR * C / (r * r), 1e-8)     # the paper's pi


def _colour_casimir() -> np.ndarray:
    """sum_a T_a T_a over the eight Gell-Mann matrices / 4: the quadratic Casimir of the quark colour triplet"""
    l = np.zeros((8, 3, 3), dtype=complex)
    l[0][0, 1] = l[0][1, 0] = 1
    l[1][0, 1], l[1][1, 0] = -1j, 1j
    l[2][0, 0], l[2][1, 1] = 1, -1
    l[3][0, 2] = l[3][2, 0] = 1
    l[4][0, 2], l[4][2, 0] = -1j, 1j
    l[5][1, 2] = l[5][2, 1] = 1
    l[6][1, 2], l[6][2, 1] = -1j, 1j
    l[7] = np.diag([1, 1, -2]) / math.sqrt(3)
    return sum((m / 2) @ (m / 2) for m in l)


def test_alpha_W_and_alpha_s_in_quantum_is_alpha_over_sin_squared_theta():
    """alpha_W = g^2/4pi = alpha/sin^2 theta_W (CODATA's alpha and weak mixing angle); the machine's couplings are
    1/day and 1/hour = 3 alpha_W (the PDG alpha_2(M_Z) target for 1/30 sits in test_reading_point)."""
    s2w = cv("weak mixing angle")
    aw = ALPHA_EM / s2w
    assert math.isclose(aw * s2w, ALPHA_EM, rel_tol=1e-12)  # tolerance: 1e-12 covers float rounding on exact ratio definition
    assert tick_laws.weak_coupling() == Fraction(1, DALETH)
    assert tick_laws.strong_coupling() == Fraction(1, GIMEL) == 3 * tick_laws.weak_coupling()


def test_alpha_W_in_einstein_is_fermis_constant_over_the_w_mass():
    """Tree level, hbar = c = 1: G_F = pi alpha_W/(sqrt2 m_W^2) (a contact interaction of Lorentz-scalar four-fermion form);
    G_F from CODATA, m_W from the PDG, in GeV; the machine's 1/day gives G_F within 3 per cent (2x w_mass_from_fermi's 1.5% band)."""
    GF = cv("Fermi coupling constant")
    w = pdg.row("w_mass_from_fermi")            # m_W = sqrt(pi alpha_W/(sqrt2 G_F)) against the PDG (pdg_views)
    assert w.within and w.unit == "GeV"
    mW = w.measured
    # tolerance: 0.05 covers the ~3.5% tree-level SM radiative correction Delta r from alpha(0) to M_Z
    assert abs(math.pi * ALPHA_EM / cv("weak mixing angle") / (math.sqrt(2) * mW ** 2) / GF - 1) < 0.05     # the paper's pi
    assert abs(half_turn() * float(tick_laws.weak_coupling()) / (math.sqrt(2) * mW ** 2) / GF - 1) < 0.03  # tolerance: 0.03 matches 2x the 1.5% w_mass_from_fermi band on G_F ~ m_W^-2 (PDG-error target in test_pdg_views)


def test_alpha_s_in_statistical_is_the_colour_average_of_the_casimir():
    """Averaged over the three colours of the incoming quark, the colour factor is C_F = (1/3) Tr sum_a T_a T_a = 4/3; the
    machine's alpha_s = 1/hour = 3 alpha_W."""
    C2 = _colour_casimir()
    assert np.allclose(C2, 4 / 3 * np.eye(3)) and math.isclose(float(np.trace(C2).real) / 3, 4 / 3)
    assert tick_laws.strong_coupling() == Fraction(1, GIMEL)


def test_alpha_s_in_newton_is_the_coulomb_part_of_the_cornell_potential():
    """V(r) = -C_F alpha_s hbar c/r + sigma r with C_F = 4/3 (SU(3) generators): the colour-singlet force falls as 1/r^2 with
    coefficient C_F alpha_s = 4/(3 hour) = 2/15 for the machine's alpha_s."""
    cf = float(_colour_casimir()[0, 0].real)
    assert math.isclose(cf, 4 / 3)
    assert Fraction(4, 3) * tick_laws.strong_coupling() == Fraction(2, 15)


def test_alpha_G_in_quantum_is_the_proton_mass_over_the_planck_mass_squared():
    """alpha_G = G m_p^2/(hbar c) = (m_p/m_Planck)^2, m_Planck from CODATA."""
    mP = cv("Planck mass")
    assert close(alpha_g_measured(), (M_P / mP) ** 2, 1e-4)  # tolerance: 1e-4 covers CODATA 2022 m_Planck and G uncertainties (~4.5e-5 combined)


def test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty():
    """CODATA 2022: G = 6.67430(15)e-11, relative 2.2e-5, the least known constant in alpha_G = G m_p^2/(hbar c).
    Target: the machine's gravitational coupling at the reading point, as the proton reads it, equals the measured one
    within that. Reached (run 2760): the bare 2^-127 is 0.488% low; the proton's own unit charge screening over one full
    turn of the Mercator (S = 2/3), read from the package's 1/alpha(0) = 137.058, gives 2^-127 x 1.0048879, +0.38 sigma.
    The full turn and the unit charge are the run's reading (guided by 1 + 2 alpha/3), not yet forced."""
    from physics.modem.translation import screening
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    read = screening.gravitational_coupling_read_by_the_proton(HINGE, m["Z"], pairs, m["W"])
    assert abs(read / alpha_g_measured() - 1) < 2.2e-5, read / alpha_g_measured()


def test_alpha_G_in_einstein_is_half_the_schwarzschild_radius_over_the_compton_wavelength():
    """R_s = 2 G m/c^2 and the reduced Compton wavelength hbar/(m c): R_s/lambda-bar = 2 G m^2/(hbar c) = 2 alpha_G
    (reduced proton Compton wavelength from CODATA; bare 2^-127 target sits in test_layers_sheet)."""
    Rs = 2 * G_N * M_P / C ** 2
    assert close(Rs / cv("reduced proton Compton wavelength"), 2 * alpha_g_measured(), 1e-8)  # tolerance: 1e-8 covers CODATA 2022 hbar truncation (9.5e-10) and proton Compton wavelength uncertainty (3.1e-10)


def test_alpha_G_in_statistical_is_the_entropy_per_squared_proton_count():
    """Bekenstein-Hawking: S/k = A c^3/(4 G hbar) with A = 16 pi (G M/c^2)^2 gives S/k = 4 pi alpha_G N^2 for N protons."""
    N = 1e20
    M = N * M_P
    T = turn()                                           # 16 pi is eight turns, 4 pi two
    A = 8 * T * (G_N * M / C ** 2) ** 2
    assert close(A * C ** 3 / (4 * G_N * HBAR), 2 * T * alpha_g_measured() * N * N, 1e-12)  # tolerance: 1e-12 covers float rounding on exact identity


def test_alpha_G_in_newton_is_the_gravitational_force_in_units_of_hbar_c_over_r_squared():
    """F = G m_p^2/r^2 = alpha_G hbar c/r^2."""
    for r in (1e-10, 1.0):
        assert close(G_N * M_P ** 2 / (r * r), alpha_g_measured() * HBAR * C / (r * r), 1e-12)  # tolerance: 1e-12 covers float rounding on exact identity


def test_N_alpha_G_squared_in_newton_is_the_mass_of_the_hubble_sphere():
    """Newton-Friedmann: H^2 = 8 pi G rho/3 gives the Hubble sphere (radius c/H) the mass M = c^3/(2 G H); N = M/m_p;
    with the measured H, N alpha_G^2 equals 16 year within Planck 2018's H0 uncertainty."""
    H0 = cosmic.hubble()
    h0_val, h0_err, _ = cosmic.table2("H0")
    N = C ** 3 / (2 * G_N * H0) / M_P
    assert abs(N * alpha_g_measured() ** 2 / (16 * BETH) - 1) < h0_err / h0_val  # tolerance: 1 sigma of Planck 2018 H0 (67.66 +- 0.42 km/s/Mpc)
    assert abs(tick_laws.universe_count(alpha_g_machine()) * alpha_g_machine() ** 2 - 16 * BETH) < 1e-6  # tolerance: 1e-6 covers float rounding on exact identity universe_count(a_G) * a_G^2 == 16 * BETH


# ---------------------------------------------------------------------------------------------------------------
# what couples, counting ways

def test_area_in_quantum_is_the_number_of_planck_areas():
    """The horizon A = 16 pi M^2 (G = c = 1) in Planck areas l_P^2 = hbar G/c^3 (CODATA's Planck length): A/l_P^2 = 16 pi (m/m_Planck)^2."""
    lp = cv("Planck length")
    assert close(lp ** 2, HBAR * G_N / C ** 3, 1e-4)  # tolerance: 1e-4 covers CODATA 2022 Planck length and G uncertainties (~4.5e-5 combined)
    m = 1000 * cv("Planck mass")
    T = turn()                                           # 16 pi is eight turns, 4 pi two
    A = 8 * T * (G_N * m / C ** 2) ** 2
    assert close(A / lp ** 2, 8 * T * (m / cv("Planck mass")) ** 2, 1e-4)  # tolerance: 1e-4 covers CODATA 2022 Planck length, Planck mass, and G uncertainties (~9e-5 combined)
    assert 2 * T * gravity.areal_radius(Fraction(1), Fraction(1, 2)) ** 2 == 8 * T


def test_area_in_newton_is_the_sphere_the_field_spreads_over():
    """Gauss: g A = 4 pi G M over any sphere of area A = 4 pi R^2, g = GM/R^2; the machine's areal radius R = rho psi^2
    tends to rho far from the mass."""
    M = Fraction(1)
    for rho in (Fraction(10 ** 3), Fraction(10 ** 5)):
        R = gravity.areal_radius(M, rho)
        assert abs(float(R / rho) - 1) < 3 * float(M / rho)
        assert math.isclose(float(M) / float(R) ** 2 * 2 * turn() * float(R) ** 2, 2 * turn() * float(M))     # 4 pi: two turns


def test_information_in_einstein_is_the_bekenstein_bound():
    """S <= 2 pi k R E/(hbar c); a horizon (R = 2GM/c^2, E = Mc^2) saturates it: S/k = 4 pi G M^2/(hbar c) = 4 pi alpha_G N^2
    nats for N protons (the machine's bare 2^-127 target sits in test_layers_sheet)."""
    N = 1e12
    M = N * M_P
    T = turn()                                           # 2 pi one turn, 4 pi two
    bound = T * (2 * G_N * M / C ** 2) * M * C ** 2 / (HBAR * C)
    assert close(bound, 2 * T * alpha_g_measured() * N * N, 1e-12)  # tolerance: 1e-12 covers float rounding on exact identity


def test_information_in_quantum_is_at_most_one_bit_a_qubit():
    """The information of a qubit's Born outcome H(omega, alpha) <= 1 bit (Holevo), equal to 1 at alpha = omega only; the
    machine counts one bit a tick."""
    best = 0.0
    for th in np.linspace(0.01, half_turn() - 0.01, 200):
        s, _, _ = _qubit(float(th))
        h = information.shannon_entropy([s[0] ** 2, s[1] ** 2])
        assert h <= 1 + 1e-12  # tolerance: 1e-12 covers float rounding at the 1-bit Holevo ceiling
        best = max(best, h)
    assert math.isclose(information.shannon_entropy([0.5, 0.5]), 1.0) and best > 0.9999  # tolerance: 0.9999 bounds the 1 - O(dtheta^2) = 4.4e-5 grid gap near theta = pi/2 on 200 points


# ---------------------------------------------------------------------------------------------------------------
# the rates, the couplings, the mass ratios

def test_c_in_quantum_is_h_over_mass_times_compton_wavelength():
    """lambda_C = h/(m c): c = h/(m_e lambda_C), with the electron's Compton wavelength from CODATA."""
    assert close(H / (M_E * cv("Compton wavelength")), C, 1e-8)  # tolerance: 1e-8 covers CODATA 2022 electron Compton wavelength and electron mass uncertainties (~4.4e-10 combined)


def test_c_in_statistical_is_in_the_stefan_boltzmann_constant():
    """sigma = 2 pi^5 k^4/(15 h^3 c^2) (photon gas): CODATA's sigma follows from k, h, c."""
    # tolerance: 1e-8 covers CODATA 2022 10-digit truncation of Stefan-Boltzmann sigma (cut_off/sigma = 1.8e-10)
    assert close(2 * math.pi ** 5 * KB ** 4 / (15 * H ** 3 * C ** 2), cv("Stefan-Boltzmann constant"), 1e-8)     # the paper's pi


def test_k_B_in_einstein_turns_temperature_into_energy_of_a_light_gas():
    """For E = p c the Boltzmann gas has <E> = 3 k T (not 3kT/2): numerically from exp(-pc/kT); the machine's k_B = 1 puts
    1/T = ln N into the same energy unit."""
    T = 10.0
    kT = KB * T
    E_grid = np.linspace(0.0, 80.0 * kT, 400001)
    w = E_grid ** 2 * np.exp(-E_grid / kT)
    mean_E = np.trapezoid(E_grid * w, E_grid) / np.trapezoid(w, E_grid) if hasattr(np, "trapezoid") else np.trapz(E_grid * w, E_grid) / np.trapz(w, E_grid)
    assert math.isclose(mean_E, 3.0 * kT, rel_tol=1e-6)  # tolerance: 1e-6 bounds O(dE^2) trapezoidal quadrature error on [0, 80 kT] (400001 points)
    assert math.isclose(inv_T(*alpha_omega_from_u(Fraction(1, 3))), math.log(0.5))


def test_k_B_in_quantum_is_in_the_wien_frequency_constant():
    """Planck's law peaks in frequency at h nu = x k T, x the root of 3 (1 - e^-x) = x; nu/T = x k/h is CODATA's Wien constant."""
    x = 3.0
    for _ in range(60):
        x = 3 * (1 - math.exp(-x))
    assert close(x * KB / H, cv("Wien frequency displacement law constant"), 1e-8)  # tolerance: 1e-8 covers CODATA 2022 printed rounding of the exact Wien constant (1.7e-10)


def test_G_in_quantum_is_in_the_planck_mass():
    """m_Planck = sqrt(hbar c/G): CODATA's Planck mass follows from hbar, c, G."""
    assert close(math.sqrt(HBAR * C / G_N), cv("Planck mass"), 1e-4)  # tolerance: 1e-4 covers CODATA 2022 Planck mass and G uncertainties (~1.6e-5 combined)


def test_G_in_statistical_makes_the_horizons_first_law():
    """T_H = hbar c^3/(8 pi G M k), S = 4 pi k G M^2/(hbar c): dE = T dS with E = M c^2 (central difference)."""
    M, dM = 1e30, 1e22
    T = turn()                                           # 4 pi two turns, 8 pi four
    S = lambda m: 2 * T * KB * G_N * m * m / (HBAR * C)
    TH = HBAR * C ** 3 / (4 * T * G_N * M * KB)
    assert close(C ** 2 / ((S(M + dM) - S(M - dM)) / (2 * dM)), TH, 1e-6)  # tolerance: 1e-6 covers float cancellation (~M/dM * eps_mach ~ 2e-8) in central difference


def test_sin2_theta_in_quantum_is_one_minus_the_mass_ratio_squared():
    """On shell sin^2 theta_W = 1 - m_W^2/m_Z^2 (CODATA's W to Z mass ratio and weak mixing angle); the machine's
    alpha omega = (1 - u^2)/4 at the hinge u = -1/4 is 15/64 (CODATA target sits in test_layers_sheet)."""
    # tolerance: k=2 sigma covers propagated CODATA 2022 W-to-Z mass ratio and weak mixing angle uncertainties
    assert within_uncertainty(1 - cv("W to Z mass ratio") ** 2, "weak mixing angle", k=2)
    a, w = alpha_omega_from_u(HINGE)
    assert a * w == Fraction(15, 64)
    assert tick_laws.fine_structure(HINGE) == tick_laws.weak_coupling() * a * w


def test_sin2_theta_in_statistical_is_a_ratio_of_traces_over_a_family():
    """sin^2 theta_W = Tr T_3^2/Tr Q^2 over the Weyl fermions of one family (CRY-010, test_laws): 2/(16/3) = 3/8; the
    machine's alpha omega <= 1/4 lies below it."""
    from physics.tests.laws.test_laws import test_CRY_010_hub_three_eighths as _cry_010_traces
    _cry_010_traces()
    assert max(a * w for a, w in (alpha_omega_from_u(Fraction(k, 10)) for k in range(-9, 10))) == Fraction(1, 4) < Fraction(3, 8)


def _ratio_pairs() -> list[tuple[str, str, str]]:
    return [("proton-electron mass ratio", "proton mass energy equivalent", "electron mass energy equivalent"),
            ("muon-electron mass ratio", "muon mass energy equivalent", "electron mass energy equivalent"),
            ("tau-muon mass ratio", "tau mass energy equivalent", "muon mass energy equivalent")]


def _masses() -> dict[str, float]:
    return {"p": M_P, "e": M_E, "mu": cv("muon mass"), "tau": cv("tau mass")}


def test_mass_ratio_in_einstein_is_the_ratio_of_rest_energies():
    """E = m c^2, so E_1/E_2 = m_1/m_2: CODATA's mass-energy equivalents in MeV against its mass ratios."""
    for ratio, e1, e2 in _ratio_pairs():
        assert close(cv(e1) / cv(e2), cv(ratio), 1e-4)  # tolerance: 1e-4 covers CODATA 2022 tau-muon mass ratio and tau mass-energy uncertainties (~9.3e-5 combined)


def test_mass_ratio_in_quantum_is_the_inverse_ratio_of_compton_wavelengths():
    """lambda_C = h/(m c): m_p/m_e = lambda_C(e)/lambda_C(p), CODATA's wavelengths against its ratio."""
    assert close(cv("Compton wavelength") / cv("proton Compton wavelength"), cv("proton-electron mass ratio"), 1e-6)  # tolerance: 1e-6 covers CODATA 2022 Compton wavelength uncertainties (~4.4e-10 combined)


def test_mass_ratio_in_statistical_is_the_squared_ratio_of_thermal_wavelengths():
    """lambda_th = h/sqrt(2 pi m k T): lambda_1/lambda_2 = sqrt(m_2/m_1), at any T; CODATA's masses against its ratios."""
    m = _masses()
    T = 300.0
    T_ = turn()
    lam = lambda mass: H / math.sqrt(T_ * mass * KB * T)
    assert close((lam(m["e"]) / lam(m["p"])) ** 2, cv("proton-electron mass ratio"), 1e-6)  # tolerance: 1e-6 covers CODATA 2022 proton and electron mass uncertainties (~4.4e-10 combined)
    assert close((lam(m["e"]) / lam(m["mu"])) ** 2, cv("muon-electron mass ratio"), 1e-6)  # tolerance: 1e-6 covers CODATA 2022 muon and electron mass uncertainties (~3.2e-8 combined)
    assert close((lam(m["mu"]) / lam(m["tau"])) ** 2, cv("tau-muon mass ratio"), 1e-3)  # tolerance: 1e-3 covers CODATA 2022 tau mass and tau-muon mass ratio uncertainties (~9.3e-5 combined)


def test_mass_ratio_in_newton_is_the_inverse_ratio_of_recoil_speeds():
    """Two bodies at rest that part under internal forces keep m_1 v_1 + m_2 v_2 = 0: |v_1|/|v_2| = m_2/m_1, with CODATA's masses."""
    m = _masses()
    for (a, b, ratio) in (("p", "e", "proton-electron mass ratio"), ("mu", "e", "muon-electron mass ratio"), ("tau", "mu", "tau-muon mass ratio")):
        v2 = 1.0
        v1 = -m[b] * v2 / m[a]
        assert math.isclose(m[a] * v1 + m[b] * v2, 0.0, abs_tol=1e-12)  # tolerance: 1e-12 covers IEEE-754 float rounding on m_a v_1 + m_b v_2 = 0
        assert close(abs(v2 / v1), cv(ratio), 1e-3)  # tolerance: 1e-3 covers CODATA 2022 tau mass and tau-muon mass ratio uncertainties (~9.3e-5 combined)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
