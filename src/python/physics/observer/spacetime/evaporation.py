"""Hawking from the crowd, evaporation and the Page curve (runs 2606, 2710).  Chapter: tests/observer/spacetime/test_evaporation.py.

Everything is read from the package's objects: the crowd's 1/T = ln(alpha/omega) (modem.dictionary), the clock N =
alpha/omega, the ruler psi^2 and the light speed N/psi^2 (observer.spacetime.gravity), the clock's stop rho = M/2 and the area
(observer.spacetime.horizons), the one turn TURN (alphabet.turn) and the chronon's i (alphabet.i).

    the crowd along light   d ln(alpha/omega)/dt = (N'/N)(N/psi^2) = N'/psi^2 -> kappa = 1/(4M) at the stop:
                            near the stop the crowd's ratio is e^(kappa t) along outgoing light
    far time of light       t(rho) = (M/2)[x + 8 ln(x - 1) - 4 ln x + 1/x], x = 2 rho/M  (int psi^2/N drho)
    kappa                   dN/dl at the stop, l the ruler's length: N = kappa l near it
    the infaller's ticks    left to the stop along ingoing light: int N dt = l; d ln l/dt = -N/l -> -kappa:
                            its count runs out as e^(-kappa t) in the outside's ticks (the freeze, run 2706)
    a mode, outside only    a count steady in the infaller's ticks, e^(i x), x = e^(-kappa t), read in the outside's
                            ticks over t in (-inf, inf) (x > 0: the stop approached, never passed):
                            F(nu) = int dt e^(i nu t) e^(i x) = Gamma(-i nu/kappa) (-i)^(i nu/kappa)/kappa
                            (horizons.reader_weight), w = |F(-E)|^2/|F(E)|^2 = e^(-TURN E/kappa)
    the mode's crowd        w = omega/alpha: 1/T = ln(alpha/omega) = TURN E/kappa, T = kappa/TURN = T_H for every E
    Stefan-Boltzmann        u = g (sphere/TURN^3) int k^3/(e^(k/T) - 1) dk = TURN^2 T^4/60, sigma = u/4 = TURN^2/240
    luminosity              P = sigma A T_H^4 = 1/(7680 TURN M^2) = 1/(15360 pi M^2)
    lifetime                t = 2560 TURN M0^3 = 5120 pi M0^3,  M(t)^3 = M0^3 - 3 C t
    Page                    S_(m,n) = sum_(k=n+1)^(mn) 1/k - (m - 1)/(2n), m <= n

Nothing passes the clock's stop (run 2710): no mode is continued through it (the earlier route of run 2606, a mode
as one function of the crowd's ratio through the stop to alpha < 0, is removed). The one statement the temperature
rests on: the arriving count is steady in its own ticks up to the stop (the freeze: those ticks converge, run 2706);
the 2 pi is the phase of the shared i in the damped power integral, a step of the integral, not a place. The Page
curve rests on Page's typical pure state of the dark sphere and its radiation. The dark sphere is the model's term:
the limit in which the clock N = alpha/omega stops, at areal radius 2M (rho = M/2); "black hole" is said only where a
published target is cited.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.math import alphabet
from physics.cache import disk_cache
from physics.modem import translation
from physics.observer.spacetime import gravity, horizons, net

BORROWED_LAWS: tuple[str, ...] = ()

_HALF = Fraction(1, 2)


# ---------------------------------------------------------------- the crowd along outgoing light

def crowd_ratio(M: Fraction, rho: Fraction) -> Fraction:
    """alpha/omega at rho from the package's shares: the crowd's Boltzmann ratio, e^(1/T); 0 at the stop, refused
    beyond it (gravity.u_of)."""
    alpha, omega = gravity.shares(M, rho)
    return alpha / omega


def crowd_rate_along_light(M: Fraction, rho: Fraction) -> Fraction:
    """d ln(alpha/omega)/dt along outgoing light: (dN/drho / N)(drho/dt) with drho/dt = N/psi^2, so the clock N cancels
    and the rate is N'/psi^2, finite at the stop."""
    return gravity.static_acceleration(M, rho) / gravity.ruler(M, rho)


def kappa_of(M: Fraction) -> Fraction:
    """The crowd's rate along light at the clock's stop, the clock's slope in the ruler's length there:
    kappa = N'/psi^2 = dN/dl = 1/(4M)."""
    M = Fraction(M)
    return crowd_rate_along_light(M, horizons.clock_stop(M))


def light_time(M: Fraction | float, rho: Fraction | float) -> float:
    """Far time of outgoing light to rho (up to a constant): int psi^2/N drho = (M/2)[x + 8 ln(x - 1) - 4 ln x + 1/x],
    x = 2 rho/M > 1, the partial fractions of (x + 1)^3/(x^2 (x - 1)); x - 1 is taken exactly."""
    M, rho = Fraction(M), Fraction(rho)
    x = 2 * rho / M
    xf = float(x)
    return float(M) / 2 * (xf + 8 * math.log(x - 1) - 4 * math.log(xf) + 1 / xf)


def proper_distance(M: Fraction | float, rho: Fraction | float) -> float:
    """l = int_(M/2)^rho psi^2 drho' with psi^2 = 1 + M/rho + M^2/(4 rho^2): with d = rho - M/2 (exact),
    l = d + M ln(1 + 2d/M) + M d/(2 rho), the ruler's length from the stop."""
    M, rho = Fraction(M), Fraction(rho)
    d = rho - M / 2
    if d < 0:
        raise gravity.beyond_the_stop(f"rho = {rho}")
    return float(d) + float(M) * math.log1p(float(2 * d / M)) + float(M * d / (2 * rho))


# ---------------------------------------------------------------- the infaller's ticks, read from outside

def ticks_left(M: Fraction | float, rho: Fraction | float) -> float:
    """The ticks an infaller has left to the stop along ingoing light from rho: int N dt = int psi^2 drho = l, the
    ruler's length to the stop (finite: its own ticks converge, run 2706)."""
    return proper_distance(M, rho)


def freeze_rate(M: Fraction | float, rho: Fraction | float) -> float:
    """-d ln(ticks left)/dt along ingoing light at rho: (dl/drho)(N/psi^2)/l = N/l, the rate at which the infaller's
    count runs out in the outside's ticks; -> kappa at the stop (N = kappa l)."""
    M, rho = Fraction(M), Fraction(rho)
    return float(gravity.clock(M, rho)) / ticks_left(M, rho)


def mode_weight(E: float, kappa: float) -> float:
    """w of the pitches -E against +E in a count steady in the infaller's ticks, read in the outside's ticks (which
    run as x = e^(-kappa t), outside only): horizons.reader_weight(E, kappa) = e^(-TURN E/kappa)."""
    return horizons.reader_weight(E, kappa)


def mode_share(E: float, kappa: float) -> float:
    """The mode's share omega = w/(1 + w): of its two possibilities, the one that leaves."""
    w = mode_weight(E, kappa)
    return w / (1 + w)


def radiated_energy(kappa: float, E_max: float) -> float:
    """int_0^E_max E share(E) dE: the energy the mode line carries up to E_max."""
    import mpmath
    return float(mpmath.quad(lambda E: float(E) * mode_share(float(E), kappa), [0, E_max]))


def crowd_temperature_of_mode(E: float, M: Fraction) -> float:
    """T of the mode's crowd: its shares (alpha, omega) = (1 - share, share), 1/T = ln(alpha/omega) per unit E
    (translation.inverse_temperature): T = E/ln(alpha/omega)."""
    s = mode_share(E, float(kappa_of(M)))
    return E / translation.inverse_temperature(Fraction(1 - s), Fraction(s))


def crowd_hawking_temperature(M: Fraction | float) -> float:
    """The horizon's temperature from the crowd of its modes, read at E = kappa (the same at every E)."""
    M = Fraction(M)
    return crowd_temperature_of_mode(float(kappa_of(M)), M)


# ---------------------------------------------------------------- whole counts on modes: Stefan-Boltzmann

@disk_cache
def zeta_even_over_turn(two_k: int) -> Fraction:
    """zeta(2k)/TURN^(2k) = |B_2k|/(2 (2k)!) (Euler, with Bernoulli's numbers, exact)."""
    import sympy
    return abs(Fraction(str(sympy.bernoulli(two_k)))) / (2 * math.factorial(two_k))


@disk_cache
def _planck_quad(power: int, sign: int) -> float:
    import mpmath
    return float(mpmath.quad(lambda x: x ** power / (mpmath.exp(x) + sign), [0, mpmath.inf]))


def planck_integral(power: int, sign: int) -> tuple[float, float]:
    """(quadrature, exact) of int_0^inf x^p/(e^x + sign) dx: sign -1 for whole counts (one arrangement per count),
    +1 for the crowd's Fermi share; exact Gamma(p + 1) zeta(p + 1) (times 1 - 2^-p for the Fermi share), p odd."""
    q = _planck_quad(int(power), int(sign))
    exact = math.factorial(power) * float(zeta_even_over_turn(power + 1)) * alphabet.turn() ** (power + 1)
    if sign > 0:
        exact *= 1 - Fraction(1, 2 ** power)
    return q, exact


def _space() -> int:
    """The directions of space: the length of a link vector of the four-link net."""
    return len(net.LINKS[0])


def energy_density_over_turn_squared(helicities: int = 2) -> Fraction:
    """u/(TURN^2 T^4) = g (sphere/TURN) Gamma(4) zeta(4)/TURN^4: modes d^3k/TURN^3, the sphere two turns, whole counts
    1/(e^(k/T) - 1) on each, g the helicities of light (two)."""
    d = _space()
    sphere_over_turn = 2
    return helicities * sphere_over_turn * math.factorial(d) * zeta_even_over_turn(d + 1)


def stefan_boltzmann_over_turn_squared(helicities: int = 2) -> Fraction:
    """sigma/TURN^2 = u/(4 TURN^2): half the directions leave a surface, at mean cosine one half."""
    return energy_density_over_turn_squared(helicities) * _HALF * _HALF


def stefan_boltzmann(helicities: int = 2) -> float:
    """sigma (k_B = hbar = c = 1) = TURN^2/240 = pi^2/60."""
    return float(stefan_boltzmann_over_turn_squared(helicities)) * alphabet.turn() ** 2


# ---------------------------------------------------------------- evaporation

def luminosity_times_turn(M: Fraction) -> Fraction:
    """P TURN = (sigma/TURN^2)(A/TURN)(T_H TURN)^4 with A/TURN = 8 M^2 (horizons.area_over_pi/2) and T_H TURN = kappa:
    1/(7680 M^2)."""
    M = Fraction(M)
    return stefan_boltzmann_over_turn_squared() * horizons.area_over_pi(M) * _HALF * kappa_of(M) ** 4


@alphabet.turn_cache()
def unit_luminosity() -> float:
    """P(M = 1) = sigma A(1) T_H(1)^4 from the crowd's T_H and the area at the stop (for Schwarzschild scaling P(M) = P(1)/M^2)."""
    one = Fraction(1)
    return stefan_boltzmann() * float(horizons.area_over_pi(one)) * alphabet.half_turn() * crowd_hawking_temperature(one) ** 4


def luminosity(M: Fraction | float) -> float:
    """P = sigma A T_H^4 = P(1)/M^2, using A = 16 pi M^2 and T_H = 1/(8 pi M) (crowd's T_H at unit mass)."""
    mf = float(M)
    return unit_luminosity() / (mf * mf)


def lifetime_over_turn(M0: Fraction) -> Fraction:
    """t/TURN = M0^3/(3 C) with C = P TURN M^2, the same at every M: dM/dt = -C/(TURN M^2)."""
    M0 = Fraction(M0)
    return M0 ** 3 / (3 * luminosity_times_turn(M0) * M0 * M0)


def lifetime(M0: Fraction | float) -> float:
    """t_evap = 2560 TURN M0^3 = 5120 pi M0^3 (G = hbar = c = 1)."""
    return float(lifetime_over_turn(Fraction(M0))) * alphabet.turn()


def stefan_boltzmann_pi_squared_denominator() -> int:
    """The whole number in the textbook's sigma = pi^2/n (k_B = hbar = c = 1): sigma/TURN^2 = 1/240 and TURN = 2 pi."""
    n = 1 / (stefan_boltzmann_over_turn_squared() / (_HALF * _HALF))
    assert n.denominator == 1
    return int(n)


def luminosity_pi_denominator() -> int:
    """The whole number beside pi in the textbook's P = 1/(n pi M^2): n = 1/(P pi M^2), with pi = TURN/2."""
    n = 1 / (luminosity_times_turn(Fraction(1)) * _HALF)
    assert n.denominator == 1
    return int(n)


def lifetime_pi_coefficient() -> int:
    """The whole number beside pi in the textbook's t = n pi M0^3: n = t/(pi M0^3), with pi = TURN/2."""
    n = lifetime_over_turn(Fraction(1)) / _HALF
    assert n.denominator == 1
    return int(n)


def mass_at(M0: Fraction | float, t: float) -> float:
    """M(t) = (M0^3 - 3 C t/TURN)^(1/3), nought from t_evap on."""
    M0f = float(M0)
    C = float(luminosity_times_turn(Fraction(M0)) * Fraction(M0) ** 2)
    m3 = M0f ** 3 - 3 * C * t / alphabet.turn()
    eps = 1e-12
    return 0.0 if m3 <= eps * M0f ** 3 else math.cbrt(m3)


def evaporate(M0: Fraction | float, t: float, steps: int = 1000) -> float:
    """RK4 of dM/dt = -P(M) with the package's P (luminosity) from M0 over time t."""
    m, dt = float(M0), t / steps
    f = lambda x: -luminosity(x)
    for _ in range(steps):
        k1 = f(m)
        k2 = f(m + dt / 2 * k1)
        k3 = f(m + dt / 2 * k2)
        k4 = f(m + dt * k3)
        m += dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return m


def lifetime_si(M: float, G: float, hbar: float, c: float) -> float:
    """t = lifetime(1) (M/m_P)^3 t_P, m_P = sqrt(hbar c/G), t_P = sqrt(hbar G/c^5)."""
    m_P, t_P = math.sqrt(hbar * c / G), math.sqrt(hbar * G / c ** 5)
    return lifetime(Fraction(1)) * (M / m_P) ** 3 * t_P


def capture_cross_section_over_pi(M: Fraction) -> Fraction:
    """b_c^2 = R^2/N^2 at the light circle R = 3M, N^2 = 1 - 2M/R: the impact parameter whose light circles forever."""
    R = gravity.circular_light_radius(M)
    return R * R / gravity.schwarzschild_clock_squared(M, R)


def geometric_optics_luminosity_times_turn(M: Fraction) -> Fraction:
    """P TURN with the capture cross-section pi b_c^2 in place of the area: (sigma/TURN^2)(b_c^2/2) kappa^4."""
    M = Fraction(M)
    return stefan_boltzmann_over_turn_squared() * capture_cross_section_over_pi(M) * _HALF * kappa_of(M) ** 4


# ---------------------------------------------------------------- the dark sphere's possibilities

def first_law_entropy(M: Fraction, c: Fraction | float) -> Fraction | float:
    """S = int_0^M dM'/T(M') with T = c kappa(M') = c/(4M'): S = M/(2 c kappa(M)) = 2 M^2/c."""
    M = Fraction(M)
    return M / (2 * c * kappa_of(M))


def sphere_entropy_over_turn(M: Fraction) -> Fraction:
    """S_BH/TURN from the crowd's T_H = kappa/TURN and the first law, S(0) = 0: 2 M^2 (S_BH = 4 pi M^2 = A/4)."""
    M = Fraction(M)
    return M / kappa_of(M) * _HALF


def sphere_bits(M: Fraction | float) -> float:
    """S_BH/ln 2: the dark sphere's possibilities counted in bits."""
    return float(sphere_entropy_over_turn(Fraction(M))) * alphabet.turn() / math.log(2)


def mass_with_bits(bits: float) -> float:
    """The mass whose dark sphere holds `bits` bits: S/TURN = c2 M^2, M = sqrt(bits ln 2/(TURN c2))."""
    c2 = float(sphere_entropy_over_turn(Fraction(1)))
    return math.sqrt(bits * math.log(2) / (alphabet.turn() * c2))


# ---------------------------------------------------------------- Page 1993

_HARMONICS: list[Fraction] = [Fraction(0)]


def _harmonic(n: int) -> Fraction:
    """H_n = sum_(k=1)^n 1/k, exact, grown once and kept."""
    while len(_HARMONICS) <= n:
        _HARMONICS.append(_HARMONICS[-1] + Fraction(1, len(_HARMONICS)))
    return _HARMONICS[n]


def page_entropy(m: int, n: int) -> Fraction:
    """Page's average entanglement entropy (nats) of a part of dimension m of a uniform pure state on m n:
    sum_(k=n+1)^(mn) 1/k - (m - 1)/(2n) for m <= n (symmetric in m, n)."""
    m, n = min(m, n), max(m, n)
    return _harmonic(m * n) - _harmonic(n) - Fraction(m - 1, 2 * n)


def page_curve(n_bits: int) -> list[Fraction]:
    """S(k) = S_(2^k, 2^(n-k)) over k = 0..n bits radiated: the radiation and the dark sphere, a pure total."""
    return [page_entropy(2 ** k, 2 ** (n_bits - k)) for k in range(n_bits + 1)]


def bit_times(n_bits: int) -> tuple[float, list[tuple[float, Fraction]]]:
    """(M0, [(t_k, S(k))]): the dark sphere holds n bits at M0; the k-th bit leaves when S_BH = (n - k) ln 2, at
    t_k = (M0^3 - M_k^3) TURN/(3 C)."""
    M0 = mass_with_bits(n_bits)
    C = float(luminosity_times_turn(Fraction(1)))
    S = page_curve(n_bits)
    out = []
    for k in range(n_bits + 1):
        Mk = mass_with_bits(n_bits - k)
        out.append(((M0 ** 3 - Mk ** 3) * alphabet.turn() / (3 * C), S[k]))
    return M0, out


def page_time_share() -> float:
    """t_Page/t_evap: half the entropy left means M^2 halves, so 1 - (M_half/M0)^3."""
    return 1 - (mass_with_bits(1) / mass_with_bits(2)) ** 3


@disk_cache
def radiated_entropy_over_sphere_loss() -> float:
    """The entropy the radiated whole counts carry, int x^2 [(1 + n) ln(1 + n) - n ln n] dx with n = 1/(e^x - 1),
    over their energy in units of T, int x^3 n dx; the dark sphere loses dM/T_H (first law)."""
    import mpmath
    def s(x):
        n = 1 / mpmath.expm1(x)
        return x * x * ((1 + n) * mpmath.log(1 + n) - n * mpmath.log(n))
    return float(mpmath.quad(s, [0, mpmath.inf]) / mpmath.quad(lambda x: x ** 3 / mpmath.expm1(x), [0, mpmath.inf]))


# ---------------------------------------------------------------- 1 + 1 dimensions

def _fermi(x: float) -> float:
    return translation.fermi_share(min(float(x), math.log(sys.float_info.max)))


@disk_cache
def _dirac_flux_quad() -> float:
    import mpmath
    return float(mpmath.quad(lambda x: x * _fermi(x), [0, mpmath.inf]))


@disk_cache
def _dirac_entropy_quad() -> float:
    import mpmath
    def h(x):
        p = _fermi(x)
        return 0.0 if p <= 0 or p >= 1 else -p * math.log(p) - (1 - p) * math.log(1 - p)
    return float(mpmath.quad(h, [0, mpmath.inf]))


def dirac_flux_1p1(T: float) -> float:
    """Energy flux of one Dirac field (particle and antiparticle) in 1+1 dimensions: 2 int dk/TURN k fermi(k/T)."""
    return 2 / alphabet.turn() * T * T * _dirac_flux_quad()


def dirac_entropy_flux_1p1(T: float) -> float:
    """Entropy flux of the same: 2 int dk/TURN h(fermi(k/T)), h the crowd's binary entropy in nats."""
    return 2 / alphabet.turn() * T * _dirac_entropy_quad()
