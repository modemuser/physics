"""Gravity: the clock and the ruler with a harmonic excess.  Paper, Part III section 3.

    u(rho) = M / (2 rho)            (the harmonic excess)
    N = alpha/omega = (1-u)/(1+u),  psi^2 = (2 omega)^2 = (1+u)^2,  R = rho psi^2
    N^2 = 1 - 2M/R                  (isotropic Schwarzschild: ds^2 = -N^2 dt^2 + psi^4 (d rho^2 + rho^2 dOmega^2))  [L CRY-188]
    speed of light N/psi^2,  light bending 4M/b [L CRY-086],  perihelion 6 pi M/p [L CRY-144],  Newton M/rho^2 [L CRY-083]
    circles at R = 3M (light) and 6M (stable bodies) [L CRY-789, CRY-823]
Exact (Fractions) for the clock, ruler, areal radius.  The bending and the perihelion are NUMERIC CHECKS by quadrature
and by integrating the orbit equation; they are not proofs.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.modem.projection import alpha_omega_from_u, clock as _clock, ruler as _ruler

BORROWED_LAWS: tuple[str, ...] = ("law_geodesic_metric",)


def u_of(M: Fraction, rho: Fraction) -> Fraction:
    """u = M / (2 rho)."""
    return Fraction(M) / (2 * Fraction(rho))


def clock(M: Fraction, rho: Fraction) -> Fraction:
    """N = (1-u)/(1+u) = (2 rho - M)/(2 rho + M)."""
    return _clock(u_of(M, rho))


def ruler(M: Fraction, rho: Fraction) -> Fraction:
    """psi^2 = (1+u)^2."""
    return _ruler(u_of(M, rho))


def areal_radius(M: Fraction, rho: Fraction) -> Fraction:
    """R = rho psi^2."""
    return Fraction(rho) * ruler(M, rho)


def light_speed(M: Fraction, rho: Fraction) -> Fraction:
    """Coordinate speed of light N / psi^2 (the isotropic form)."""
    return clock(M, rho) / ruler(M, rho)


def schwarzschild_clock_squared(M: Fraction, R: Fraction) -> Fraction:
    """1 - 2M/R, to be compared with N^2 at R = rho psi^2."""
    return 1 - 2 * Fraction(M) / Fraction(R)


def shares(M: Fraction, rho: Fraction) -> tuple[Fraction, Fraction]:
    """(alpha, omega) at rho."""
    return alpha_omega_from_u(u_of(M, rho))


def static_acceleration(M: Fraction, rho: Fraction) -> Fraction:
    """dN/d rho = 2 M / (rho^2 (1 + u)^2 (2 + ...)) in closed form: N = (2rho - M)/(2rho + M), dN/drho = 4 M /(2 rho + M)^2.
    Tends to M/rho^2 at large rho (Newton's limit) [L CRY-083]."""
    return 4 * Fraction(M) / (2 * Fraction(rho) + Fraction(M)) ** 2


def circular_light_radius(M: Fraction) -> Fraction:
    """R = 3M: where d/dR [(1 - 2M/R)/R^2] = -2/R^3 + 6M/R^4 vanishes."""
    return 3 * Fraction(M)


def circular_angular_momentum_sq(M: Fraction, R: Fraction) -> Fraction:
    """L^2 = M R^2/(R - 3M) of a body on a circle of areal radius R."""
    return Fraction(M) * Fraction(R) ** 2 / (Fraction(R) - 3 * Fraction(M))


def last_stable_radius(M: Fraction) -> Fraction:
    """R = 6M: where dL^2/dR = M R (R - 6M)/(R - 3M)^2 changes sign."""
    return 6 * Fraction(M)


# ---- numeric checks -----------------------------------------------------------------------------
def bending_isotropic(M: float, b: float, nodes: int = 600) -> float:
    """NUMERIC CHECK.  Deflection of light by the clock and ruler alone: a ray in the isotropic form has index
    n(rho) = psi^2/N = (1+u)^3/(1-u) and conserves n rho sin(angle) = b.  Total turn = 2 int_0^x0 b dx/sqrt(n^2 - b^2 x^2), x = 1/rho,
    minus pi.  Gauss-Legendre with x = x0 (1 - s^2).  Returns the deflection; compare 4M/b."""
    from numpy.typing import NDArray
    def _n_scalar(x: float) -> float:
        return (1.0 + M * x / 2.0) ** 3 / (1.0 - M * x / 2.0)
    def _n_arr(x: NDArray[np.float64]) -> NDArray[np.float64]:
        return (1.0 + M * x / 2.0) ** 3 / (1.0 - M * x / 2.0)
    lo, hi = 0.0, 1.0 / b * 2                     # f(x) = n(x) - b x : positive at 0, negative at hi
    for _ in range(200):
        mid = (lo + hi) / 2
        if _n_scalar(mid) - b * mid > 0:
            lo = mid
        else:
            hi = mid
    x0 = (lo + hi) / 2
    s_raw, w_raw = np.polynomial.legendre.leggauss(nodes)
    s_arr = (np.asarray(s_raw, dtype=np.float64) + 1.0) / 2.0
    w_arr = np.asarray(w_raw, dtype=np.float64) / 2.0
    x_arr = x0 * (1.0 - s_arr ** 2)
    denom = np.sqrt(np.maximum(_n_arr(x_arr) ** 2 - (b ** 2) * (x_arr ** 2), 1e-300))
    integrand: NDArray[np.float64] = (b / denom) * (2.0 * x0 * s_arr)
    return float(2.0 * float((w_arr * integrand).sum()) - math.pi)


def perihelion_shift(M: float, p: float, e: float = 0.3, h: float = 2e-3) -> float:
    """NUMERIC CHECK.  Advance of the perihelion per orbit beyond 2 pi, in areal radius R = rho psi^2 where N^2 = 1 - 2M/R:
    u = 1/R obeys u'' + u = M/L^2 + 3 M u^2 with L^2 = M p.  RK4 from a maximum of u (perihelion), u = (1+e)/p, to the next one.
    Compare 6 pi M/p."""
    L2 = M * p

    def acc(u_val: float) -> float:
        return -u_val + M / L2 + 3 * M * u_val * u_val

    u, v, phi = (1 + e) / p, 0.0, 0.0           # start at a maximum of u (perihelion)
    prev_v, prev_phi = v, phi
    while True:
        k1u, k1v = v, acc(u)
        k2u, k2v = v + h / 2 * k1v, acc(u + h / 2 * k1u)
        k3u, k3v = v + h / 2 * k2v, acc(u + h / 2 * k2u)
        k4u, k4v = v + h * k3v, acc(u + h * k3u)
        u, v = u + h / 6 * (k1u + 2 * k2u + 2 * k3u + k4u), v + h / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
        prev_phi, phi = phi, phi + h
        # v = du/dphi falls from + to - at the next maximum of u: interpolate the zero
        if phi > math.pi and prev_v > 0 >= v:
            return prev_phi + h * prev_v / (prev_v - v) - 2 * math.pi
        prev_v = v
