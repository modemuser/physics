"""The dictionary of Part II section 4 and the walk of Part III section 2: machine, map, observer.  Small exact functions.

    own time          d tau = N dt,                N = e^(-2 phi) = alpha/omega
    redshift          1 + z = e^(2 (phi_1 - phi_2)) = N_2 / N_1        [L CRY-1356]
    velocity          v = tanh eta, rapidities add: (v1 + v2)/(1 + v1 v2) [L CRY-1352]
    energy            E = m N
    heat              1/T = ln(alpha/omega),  omega = 1/(e^(1/T) + 1),  W = C(B, Q)   [L CRY-870; C CRY-858]
    mode at a horizon omega = 1/(e^(TURN E/kappa) + 1),  kappa = 1/(4M), temperature kappa/TURN, TURN = 2 pi the
                      shared full turn (alphabet.turn)   [L CRY-791, CRY-739]
    cold start        d omega/dt = c alpha omega,  N = e^(-c t), phi = c t/2   [CRY-1404]
    walk              sin^2 w = sin^2 m + cos^2 m (1 - cos kx cos ky cos kz)/2   [L CRY-088]; light: w ~ |k|/2 (half a cube side a step)
    Bell              E(a,b) = cos 2(a - b), CHSH <= 2 sqrt 2, reached   [L CRY-097, CRY-875]
"""
from __future__ import annotations

import math
from fractions import Fraction
from math import comb

from physics import alphabet

BORROWED_LAWS: tuple[str, ...] = ("law_geodesic_metric",)


def own_time_rate(N: Fraction) -> Fraction:
    """d tau / dt = N."""
    return Fraction(N)


def redshift(N_emit: Fraction, N_receive: Fraction) -> Fraction:
    """1 + z = N_receive/N_emit for a signal sent where the clock rate is N_emit and received where it is N_receive."""
    return Fraction(N_receive) / Fraction(N_emit)


def add_velocities(v1: Fraction, v2: Fraction) -> Fraction:
    """(v1 + v2)/(1 + v1 v2): the rapidity (height) adds, the clock rate multiplies."""
    return (Fraction(v1) + Fraction(v2)) / (1 + Fraction(v1) * Fraction(v2))


def energy(m: float, N: float) -> float:
    """E = m N (own turning m, clock rate N)."""
    return m * N


def inverse_temperature(alpha: Fraction, omega: Fraction) -> float:
    """1/T = ln(alpha/omega): +infinity at the cold start, 0 at alpha = omega, -infinity at heat death."""
    return math.log(Fraction(alpha) / Fraction(omega))


def fermi_share(inv_T: float) -> float:
    """omega = 1/(e^(1/T) + 1)."""
    return 1 / (math.exp(inv_T) + 1)


def ways(B: int, Q: int) -> int:
    """W = C(B, Q): the number of ways to place Q bits among B ticks; largest at alpha = omega [C CRY-858]."""
    return comb(B, Q)


def horizon_mode_share(E: float, kappa: float) -> float:
    """omega = 1/(e^(TURN E / kappa) + 1) for a mode of energy E at surface gravity kappa (TURN = alphabet.turn())."""
    return 1 / (math.exp(alphabet.turn() * E / kappa) + 1)


def surface_gravity(M: Fraction) -> Fraction:
    """kappa = 1/(4M)."""
    return 1 / (4 * Fraction(M))


def temperature(M: Fraction) -> Fraction:
    """kappa/TURN = 1/(8 pi M), returned as the coefficient of 1/pi: kappa pi/TURN, with pi/TURN = 1/2 exactly at the
    given (TURN = alphabet.turn(), the half turns in a turn read as a Fraction): 1/(8M)."""
    return surface_gravity(M) * Fraction(math.pi / alphabet.turn())


def limit_sphere_area_over_pi(M: Fraction) -> Fraction:
    """Area of the limit sphere 16 pi M^2, as the coefficient of pi [L CRY-1320, CRY-1259]."""
    return 16 * Fraction(M) ** 2


def cold_start_clock(c: float, t: float) -> float:
    """N = e^(-c t) from d omega/dt = c alpha omega (so phi = c t/2)."""
    return math.exp(-c * t)


def walk_omega(m: float, kx: float, ky: float, kz: float) -> float:
    """The walk's mass shell: sin^2 w = sin^2 m + cos^2 m (1 - cos kx cos ky cos kz)/2."""
    s2 = math.sin(m) ** 2 + math.cos(m) ** 2 * (1 - math.cos(kx) * math.cos(ky) * math.cos(kz)) / 2
    return math.asin(math.sqrt(s2))


def chsh(a: float, a2: float, b: float, b2: float) -> float:
    """CHSH value with E(x, y) = cos 2 (x - y): E(a,b) - E(a,b') + E(a',b) + E(a',b')."""
    def _corr(x: float, y: float) -> float:
        return math.cos(2 * (x - y))
    return _corr(a, b) - _corr(a, b2) + _corr(a2, b) + _corr(a2, b2)
