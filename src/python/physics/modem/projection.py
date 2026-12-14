"""The hinge (E9): two whole counts to clock, ruler and interval.  Paper, Part II section 2.

    alpha = E/B, omega = Q/B, alpha + omega = 1                      (one tick per tick)
    u = omega - alpha = (Q - E)/B,   -1 <= u <= 1                    (one number)
    u = sin(theta) = tanh(phi),      cos(theta) cosh(phi) = 1        (Mercator)
    N = alpha/omega = (1-u)/(1+u) = exp(-2 phi),  psi^2 = (2 omega)^2 = (1+u)^2,  N psi^2 = 4 alpha omega = 1 - u^2
    down:  omega = (1+u)/2 = 1/(1+N) = (1 + sin theta)/2
    amplitudes: (sqrt(alpha), sqrt(omega)) = (cos lam, sin lam),  tan lam = exp(phi),  theta = 2 lam - pi/2
Exact (Fractions) wherever the result is rational; angles and heights are floats (they are logarithms).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

from physics import config


def u_from_shares(alpha: Fraction, omega: Fraction) -> Fraction:
    """u = omega - alpha (requires alpha + omega = 1)."""
    assert alpha + omega == 1
    return omega - alpha


def alpha_omega_from_u(u: Fraction) -> tuple[Fraction, Fraction]:
    """Down: omega = (1+u)/2, alpha = 1 - omega."""
    omega = (1 + Fraction(u)) / 2
    return 1 - omega, omega


def omega_from_N(N: Fraction) -> Fraction:
    """Down: omega = 1/(1+N)."""
    return 1 / (1 + Fraction(N))


def omega_from_theta(theta: float) -> float:
    """Down: omega = (1 + sin theta)/2."""
    return (1 + math.sin(theta)) / 2


def theta_of_u(u: float) -> float:
    """theta = asin u (the circle)."""
    return math.asin(u)


def phi_of_u(u: float) -> float:
    """phi = atanh u (the hyperbola); infinite at |u| = 1."""
    if abs(u) == 1:
        return math.copysign(math.inf, u)
    return math.atanh(u)


def theta_exact(u: Fraction):
    """theta = asin u, exact (sympy): pi enters here, light (u = 1) at pi/2 (run 2521)."""
    import sympy as sp
    return sp.asin(sp.Rational(Fraction(u).numerator, Fraction(u).denominator))


def phi_exact(u: Fraction):
    """phi = atanh u = (1/2) ln((1 + u)/(1 - u)), exact (sympy), |u| < 1: a logarithm of a fraction (run 2521)."""
    import sympy as sp
    q = sp.Rational(Fraction(u).numerator, Fraction(u).denominator)
    return sp.log((1 + q) / (1 - q)) / 2


def clock(u: Fraction) -> Fraction:
    """N = alpha/omega = (1-u)/(1+u)."""
    return (1 - Fraction(u)) / (1 + Fraction(u))


def ruler(u: Fraction) -> Fraction:
    """psi^2 = (2 omega)^2 = (1+u)^2."""
    return (1 + Fraction(u)) ** 2


def interval(u: Fraction) -> Fraction:
    """N psi^2 = 4 alpha omega = 1 - u^2 = cos^2 theta."""
    return clock(u) * ruler(u)


def amplitudes(u: float) -> tuple[float, float, float]:
    """(sqrt alpha, sqrt omega) and lam with tan lam = exp(phi); theta = 2 lam - pi/2."""
    omega = (1 + u) / 2
    alpha = 1 - omega
    lam = math.atan2(math.sqrt(omega), math.sqrt(alpha))
    return math.sqrt(alpha), math.sqrt(omega), lam


def lam_from_theta(theta: float) -> float:
    return (theta + math.pi / 2) / 2


@dataclass(frozen=True)
class Hinge:
    """Everything the two counts give. E, Q whole; alpha, omega, u, N, psi2 exact; theta, phi floats."""
    E: int
    Q: int
    B: int
    alpha: Fraction
    omega: Fraction
    u: Fraction
    N: Fraction | None          # None when omega = 0 is not the case but alpha = 0 gives N = 0; omega = 0 gives no N
    psi2: Fraction
    interval: Fraction
    theta: float
    phi: float


def from_counts(E: int, Q: int) -> Hinge:
    """Up: u = (Q-E)/B, then N, psi^2, theta, phi [C CRY-1508].  Q = 0 has no clock (N undefined: None)."""
    B = E + Q
    alpha, omega = Fraction(E, B), Fraction(Q, B)
    u = omega - alpha
    N = None if Q == 0 else alpha / omega
    return Hinge(E, Q, B, alpha, omega, u, N, ruler(u), 1 - u * u, theta_of_u(float(u)), phi_of_u(float(u)))


# ---------------------------------------------------------------- the couplings at the hinge (runs 2372, 2373)

def weak_mixing(u: Fraction) -> Fraction:
    """sin^2 theta_W = alpha omega = (1 - u^2)/4: the weak angle is the product of the shares (CRY-1554; at u = -1/4,
    15/64; omega = 3/8 there is the angle at full symmetry, CRY-010)."""
    return interval(u) / 4


def weak_coupling(day: int | None = None) -> Fraction:
    """alpha_W = g^2/(4 pi) = 1/day: one per tick of a day (day = machine.tick.DAY = 30). Put in: a count match (run 2372),
    not derived."""
    if day is None:
        from physics.machine.tick import DAY as day
    return Fraction(config.get("weak_per_day"), day)


def strong_coupling(day: int | None = None) -> Fraction:
    """alpha_s = 3/ℸ: the strong coupling's machine value, the hour, a third of a day (machine.tick.THIRD = 10), three
    times the weak's 1/day. A working assumption (13 Dec, CRY-NEW-182), not derived; the modem reads it at its own place
    (1/alpha_s = 10 at 337 GeV in the measured running, CRY-NEW-180), which is open."""
    if day is None:
        from physics.machine.tick import DAY as day
    return Fraction(config.get("strong_per_day"), day)


def body(day: int | None = None) -> int:
    """the body ℶ = 4ℸ: four frames, one a day, 4 x 30 = 120 (machine.tick.BODY at the day ℸ = DAY)"""
    if day is None:
        from physics.machine.tick import DAY as day
    return 4 * day


def fine_structure(u: Fraction) -> Fraction:
    """alpha_em = alpha_W sin^2 theta_W = (1 - u^2)/120 = cos^2 theta / 120 = 1/(120 cosh^2 phi): the body read through
    the modem (run 2373). At the hinge u = -1/4: 1/128."""
    return weak_coupling() * weak_mixing(u)


def gravitational_coupling(u: Fraction) -> Fraction:
    """alpha_G = G m^2/(hbar c) in the machine: the charge's coupling halved once per tick of the body,
    alpha(u) 2^-body = (1 - u^2)/120 x 2^-120; at the hinge 2^-127 (run 2530). PUT IN (config "gravity_halvings"): the
    halving per tick of the body (a count match on CODATA's alpha_G, run 2469; no mechanism yet). pi-free: the pi of Gauss and Einstein
    (4 pi G, 8 pi G) comes with the projection onto a sphere."""
    return fine_structure(u) / 2 ** config.get("gravity_halvings")


@dataclass(frozen=True)
class FineStructureHinge:
    """where a value of alpha_em sits on the modem: |u| = sqrt(1 - 120 alpha_em), theta, phi, shares (alpha > omega)"""
    u: float
    u2: float
    theta: float
    phi: float
    alpha: float
    omega: float


def hinge_of_fine_structure(alpha_em: float) -> FineStructureHinge:
    """back through the modem: u^2 = 1 - body alpha_em, u <= 0 (more empty ticks than bits, as at the hinge)"""
    u2 = 1 - body() * alpha_em
    u = -math.sqrt(u2)
    return FineStructureHinge(u, u2, theta_of_u(u), phi_of_u(u), (1 - u) / 2, (1 + u) / 2)


def n_of_s(s: complex) -> complex:
    """One function through all three places: with x = e^s, n = 2 + Log R / s, R = -(x^3 + x^2 - 1)/(x^3 - x - 1).
    n = 9 + 30 s^2 + (455/2) s^4 + ...; s = i theta below nine, s = eta = ln rho_n above [C CRY-1508].  Principal log; small s."""
    import cmath
    x = cmath.exp(s)
    R = -(x ** 3 + x ** 2 - 1) / (x ** 3 - x - 1)
    return 2 + cmath.log(R) / s


def koide_sqrt_masses(delta: float) -> tuple[float, float, float]:
    """sqrt(m_k) proportional to 1 + sqrt(2) cos(delta + 2 pi k/3), k = 0,1,2 [L CRY-664]."""
    k0, k1, k2 = (1 + math.sqrt(2) * math.cos(delta + 2 * math.pi * k / 3) for k in range(3))
    return (k0, k1, k2)


def koide_ratio(delta: float) -> float:
    """sum m / (sum sqrt m)^2 = 2/3 for every delta [L CRY-664, CRY-731]."""
    r = koide_sqrt_masses(delta)
    return sum(x * x for x in r) / sum(r) ** 2
