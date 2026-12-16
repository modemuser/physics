"""Gravity: the clock and the ruler with a harmonic excess.  Paper, Part III section 3.

    u(rho) = M / (2 rho)            (the harmonic excess)
    N = alpha/omega = (1-u)/(1+u),  psi^2 = (2 omega)^2 = (1+u)^2,  R = rho psi^2
    N^2 = 1 - 2M/R                  (isotropic Schwarzschild: ds^2 = -N^2 dt^2 + psi^4 (d rho^2 + rho^2 dOmega^2))  [L CRY-188]
    speed of light N/psi^2,  light bending 4M/b [L CRY-086],  perihelion 6 pi M/p [L CRY-144],  Newton M/rho^2 [L CRY-083]
    circles at R = 3M (light) and 6M (stable bodies) [L CRY-789, CRY-823]
Nothing passes the clock's stop (run 2710): rho < M/2 (u > 1, R < 2M) is refused, never continued; at the stop N = 0.
Exact (Fractions) for the clock, ruler, areal radius.  The bending and the perihelion are NUMERIC CHECKS by quadrature
and by integrating the orbit equation; they are not proofs.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.modem.modulation import lowest_harmonic, primes_of
from physics.modem.projection import alpha_omega_from_u, clock as _clock, ruler as _ruler
from physics.observer.spacetime import net

BORROWED_LAWS: tuple[str, ...] = ("law_geodesic_metric",)


def beyond_the_stop(what: str) -> ValueError:
    """The one refusal: nothing passes the clock's stop (run 2710, observer.spacetime.freeze)."""
    return ValueError(f"{what} is beyond the clock's stop: nothing passes it, nothing is evaluated there")


def u_of(M: Fraction, rho: Fraction) -> Fraction:
    """u = M / (2 rho), at most 1 (the clock's stop); beyond it refused."""
    u = Fraction(M) / (2 * Fraction(rho))
    if u > 1 or rho <= 0:
        raise beyond_the_stop(f"rho = {rho} (u = {u})")
    return u


def _outside(M: Fraction, R: Fraction) -> Fraction:
    """an areal radius R >= 2M, the stop or outside it; beyond it refused"""
    if Fraction(R) < 2 * Fraction(M):
        raise beyond_the_stop(f"R = {R}")
    return Fraction(R)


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
    return 1 - 2 * Fraction(M) / _outside(M, R)


def shares(M: Fraction, rho: Fraction) -> tuple[Fraction, Fraction]:
    """(alpha, omega) at rho."""
    return alpha_omega_from_u(u_of(M, rho))


def static_acceleration(M: Fraction, rho: Fraction) -> Fraction:
    """dN/d rho = 2 M / (rho^2 (1 + u)^2 (2 + ...)) in closed form: N = (2rho - M)/(2rho + M), dN/drho = 4 M /(2 rho + M)^2.
    Tends to M/rho^2 at large rho (Newton's limit) [L CRY-083]."""
    u_of(M, rho)
    return 4 * Fraction(M) / (2 * Fraction(rho) + Fraction(M)) ** 2


def circular_light_radius(M: Fraction) -> Fraction:
    """R = 3M: where d/dR [(1 - 2M/R)/R^2] = -2/R^3 + 6M/R^4 vanishes."""
    return 3 * Fraction(M)


def circular_angular_momentum_sq(M: Fraction, R: Fraction) -> Fraction:
    """L^2 = M R^2/(R - 3M) of a body on a circle of areal radius R."""
    _outside(M, R)
    return Fraction(M) * Fraction(R) ** 2 / (Fraction(R) - 3 * Fraction(M))


def last_stable_radius(M: Fraction) -> Fraction:
    """R = 6M: where dL^2/dR = M R (R - 6M)/(R - 3M)^2 changes sign."""
    return 6 * Fraction(M)


def net_green_box(L: int) -> NDArray[np.float64]:
    """Periodic BCC Green function G_box solving (1 - P) G_box = (pi/2)(delta_0 - 1/n) on net.box(L); pi/2 the quarter turn."""
    lat = net.box(L)
    lam = 1.0 - lat.symbol()
    inv = np.zeros_like(lam, dtype=np.float64)
    nz = lam > 1e-12
    inv[nz] = (alphabet.turn() / 4) / lam[nz]
    src = np.full(lat.n, -1.0 / lat.n, dtype=np.float64)
    src[lat.origin] += 1.0
    return lat.apply(inv, src)


def net_excess(M: float, L_ref: int = 128) -> tuple[NDArray[np.float64], int]:
    """Harmonic excess u(x) = (M/2) G(x) on the four-link BCC net from net.green_table(L_ref)."""
    g_table, n_half = net.green_table(L_ref)
    return 0.5 * float(M) * g_table, n_half


def depth_of_field(M: Fraction, rho: Fraction) -> float:
    """Observer depth y = artanh(M/(2 rho)) = -(1/2) ln N of the field at radius rho."""
    return math.atanh(float(u_of(M, rho)))


def carrier_weight_in_field(d: int, M: Fraction, rho: Fraction) -> Fraction:
    """Exact rational lens weight w_d = prod_{p|d} (1 - u^2)^(m_p/2) for carrier/beat d | 30 at radius rho,
    with m_p = lowest_harmonic(p) = {2: 2, 3: 6, 5: 10} (so exponents 1, 3, 5)."""
    u = u_of(M, rho)
    one_minus_u2 = 1 - u * u
    out = Fraction(1)
    for p in primes_of(d):
        out *= one_minus_u2 ** (lowest_harmonic(p) // 2)
    return out


def clock_index(M: Fraction, rho: Fraction) -> Fraction:
    """Refractive index n_clk = 1/N = (2 rho + M)/(2 rho - M) from the clock alone."""
    return 1 / clock(M, rho)


def walk_fall_speed_sq(m: float, n0: float, n: float) -> float:
    """Local squared speed (v/c)^2 = 1 - sin^2 m / sin^2(m N_0 / N) of a body falling from rest at N_0 on the walk."""
    return 1.0 - (math.sin(m) / math.sin(m * n0 / n)) ** 2


def walk_turn_back_clock(m: float, n0: float = 1.0) -> float:
    """Clock rate N_turn = N_0 m / (pi - m) where the falling walk body reaches the band edge and turns back; the band
    edge is the half turn pi. What happens OUTSIDE the stop (run 2710): N_turn > 0 for m > 0, so on the walk a body of
    mass angle m is turned back by the walk's bounded band (a phase of at most a half turn a tick) where its local phase
    per tick reaches the edge, before the stop; light (m -> 0) is not turned back (N_turn -> 0) and freezes at the stop
    (observer.spacetime.freeze). Nothing passes the stop either way; that a massive walker comes back before it while a count
    carried by ticks freezes is the walk's band edge, a Planck-scale statement (for any known particle m is tiny and
    N_turn ~ m/pi), not a property of the stop."""
    return n0 * m / (alphabet.half_turn() - m)


def walk_turn_back_u(m: float) -> float:
    """Excess u_turn = 1 - 2m/pi at turn-back from N_0 = 1, strictly inside (0, 1) (outside the horizon) for 0 < m < pi/2:
    one less the mass angle over a quarter turn."""
    return 1.0 - m / (alphabet.turn() / 4)


def horizon_entropy_over_pi(M: Fraction) -> Fraction:
    """Bekenstein-Hawking entropy S/pi = 4 M^2 = (A/pi)/4 from integrating dM = T_H dS with T_H = 1/(8 pi M)."""
    return 4 * Fraction(M) ** 2


# ---- numeric checks -----------------------------------------------------------------------------
def _eikonal_deflection(n_scalar, n_arr, b: float, nodes: int = 600) -> float:
    """Gauss-Legendre quadrature of 2 int_0^x0 b dx/sqrt(n(x)^2 - b^2 x^2) - pi, x = 1/rho: the bend is what the ray
    sweeps beyond a half turn (a straight line sweeps exactly pi)."""
    lo, hi = 0.0, 1.0 / b * 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if n_scalar(mid) - b * mid > 0:
            lo = mid
        else:
            hi = mid
    x0 = (lo + hi) / 2
    s_raw, w_raw = np.polynomial.legendre.leggauss(nodes)
    s_arr = (np.asarray(s_raw, dtype=np.float64) + 1.0) / 2.0
    w_arr = np.asarray(w_raw, dtype=np.float64) / 2.0
    x_arr = x0 * (1.0 - s_arr ** 2)
    denom = np.sqrt(np.maximum(n_arr(x_arr) ** 2 - (b ** 2) * (x_arr ** 2), 1e-300))
    integrand: NDArray[np.float64] = (b / denom) * (2.0 * x0 * s_arr)
    return float(2.0 * float((w_arr * integrand).sum()) - alphabet.half_turn())


def bending_isotropic(M: float, b: float, nodes: int = 600) -> float:
    """NUMERIC CHECK.  Deflection of light by the clock and ruler alone: a ray in the isotropic form has index
    n(rho) = psi^2/N = (1+u)^3/(1-u) and conserves n rho sin(angle) = b.  Total turn = 2 int_0^x0 b dx/sqrt(n^2 - b^2 x^2), x = 1/rho,
    minus pi.  Gauss-Legendre with x = x0 (1 - s^2).  Returns the deflection; compare 4M/b."""
    from numpy.typing import NDArray
    def _n_scalar(x: float) -> float:
        return (1.0 + M * x / 2.0) ** 3 / (1.0 - M * x / 2.0)
    def _n_arr(x: NDArray[np.float64]) -> NDArray[np.float64]:
        return (1.0 + M * x / 2.0) ** 3 / (1.0 - M * x / 2.0)
    return _eikonal_deflection(_n_scalar, _n_arr, b, nodes)


def bending_clock_only(M: float, b: float, nodes: int = 600) -> float:
    """NUMERIC CHECK.  Deflection of light by the clock alone: n(rho) = 1/N = (1+u)/(1-u), giving 2M/b (half of 4M/b)."""
    def _n_scalar(x: float) -> float:
        return (1.0 + M * x / 2.0) / (1.0 - M * x / 2.0)
    def _n_arr(x: NDArray[np.float64]) -> NDArray[np.float64]:
        return (1.0 + M * x / 2.0) / (1.0 - M * x / 2.0)
    return _eikonal_deflection(_n_scalar, _n_arr, b, nodes)


def perihelion_shift(M: float, p: float, e: float = 0.3, h: float = 2e-3) -> float:
    """NUMERIC CHECK.  Advance of the perihelion per orbit beyond 2 pi, in areal radius R = rho psi^2 where N^2 = 1 - 2M/R:
    u = 1/R obeys u'' + u = M/L^2 + 3 M u^2 with L^2 = M p.  RK4 from a maximum of u (perihelion), u = (1+e)/p, to the next one.
    Compare 6 pi M/p."""
    full_turn = alphabet.turn()
    L2 = M * p

    def acc(u_val: float) -> float:
        return -u_val + M / L2 + 3 * M * u_val * u_val

    half = full_turn / 2                        # the next maximum lies beyond a half turn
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
        if phi > half and prev_v > 0 >= v:
            return prev_phi + h * prev_v / (prev_v - v) - full_turn
        prev_v = v
