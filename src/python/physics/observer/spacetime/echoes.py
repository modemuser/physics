"""Echoes from the dark sphere: does the clock's stop send a ringdown back (run 2705)?  Chapter: tests/observer/spacetime/test_echoes.py.

The dark sphere is where the clock N = alpha/omega = (2 rho - M)/(2 rho + M) stops: rho = M/2, areal radius R = 2M
(horizons.clock_stop). Light's time across a place is the ruler over the clock (observer.spacetime.gravity):

    dt = psi^2/N drho,   integrated:  r_*(R) = R + 2M ln(R/2M - 1)       (the tortoise coordinate, R = rho psi^2)
    proper distance from the stop     l = int_{M/2}^{rho} psi^2 drho,   so  R - 2M -> l^2/(8M)
    delay between the light ring and a surface at l      Delta t = 2 (r_*(3M) - r_*(R_s)) -> 8M ln(M/l) + const

A wave on the dark sphere's outside feels the Regge-Wheeler potential in light's time, V = N^2 (l(l+1)/R^2 - 6M/R^3)
(axial, spin 2; the clock squared N^2 = 1 - 2M/R); its ringdown is the potential's top read by WKB to third order
(Iyer and Will 1987), and the barrier lets through |T|^2 = 1/(1 + exp(TURN (V0 - w^2)/sqrt(-2 V0''))).

What the package says of a surface: nothing reflects. A wave stepped on the clock freezes at the stop, never crossing
and never returning (observer.spacetime.freeze, run 2706: no ticks are left there), and nothing is evaluated beyond the stop
(run 2710: tortoise and light_time refuse inside, light's time to the stop is infinite). By default (config
echo_surface = 'none') there is no surface outside the stop and no echo. A last place put in echo_surface_links links
out (a link the Planck length) with amplitude reflectivity 'thermal', R = exp(-TURN w/(2 kappa)) = exp(-w/(2 T_H)),
the square root of the outside reader's weight between the pitches -w and +w at the stop's rate kappa
(horizons.reader_weight; the Boltzmann reflectivity proposed for such surfaces by Oshita, Wang and Afshordi, JCAP 04
(2020) 016), or 'full', R = 1 (config echo_reflectivity), gives echoes
    A_k = |T|^2 R (R |R_b|)^(k-1)      against the ringdown, |R_b|^2 = 1 - |T|^2.
The spinning dark sphere is observer.spacetime.spinning (run 2706, Kerr's outside put in); kerr_ringdown reads it.
"""
from __future__ import annotations

from fractions import Fraction

import mpmath
import sympy

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache
from physics.modem import translation
from physics.observer.spacetime import gravity, horizons
from physics.data import gwtc

_DPS = 120          # number: mpmath working precision in decimal digits (not the year)


def _mp(x):
    """an mpf from an int, float or Fraction"""
    x = Fraction(x) if not isinstance(x, (mpmath.mpf, float)) else x
    return mpmath.mpf(x.numerator) / x.denominator if isinstance(x, Fraction) else mpmath.mpf(x)


def areal(M: Fraction, rho: Fraction) -> Fraction:
    """R = rho psi^2 (gravity.areal_radius)."""
    return gravity.areal_radius(M, rho)


def tortoise(M, R):
    """r_*(R) = R + 2M ln(R/2M - 1); -infinity at the stop (light's time to it diverges), refused beyond it."""
    with mpmath.workdps(_DPS):
        M, R = _mp(M), _mp(R)
        if R < 2 * M:
            raise gravity.beyond_the_stop(f"R = {R}")
        return R + 2 * M * mpmath.log(R / (2 * M) - 1) if R > 2 * M else -mpmath.inf


def light_time(M: Fraction, rho1: Fraction, rho2: Fraction):
    """int_{rho1}^{rho2} psi^2/N drho: light's time in the package's clock and ruler (quadrature, a numeric check);
    infinite to the stop, refused beyond it."""
    with mpmath.workdps(_DPS):
        m = _mp(M)
        lo = min(_mp(rho1), _mp(rho2))
        if lo < m / 2:
            raise gravity.beyond_the_stop(f"rho = {lo}")
        if lo == m / 2:
            return mpmath.inf
        f = lambda r: (1 + m / (2 * r)) ** 2 * (2 * r + m) / (2 * r - m)
        return mpmath.quad(f, [_mp(rho1), _mp(rho2)])


def _proper(M, rho):
    """int psi^2 drho = rho + M ln rho - M^2/(4 rho)."""
    return rho + M * mpmath.log(rho) - M * M / (4 * rho)


def surface_radius(M, l):
    """The areal radius of the place a proper distance l outside the clock's stop."""
    with mpmath.workdps(_DPS):
        M, l = _mp(M), _mp(l)
        stop = M / 2
        rho = mpmath.findroot(lambda r: _proper(M, r) - _proper(M, stop) - l, stop + l / 4)
        return rho * (1 + M / (2 * rho)) ** 2


def delay(M, l) -> float:
    """Delta t = 2 (r_*(3M) - r_*(R_s)): light ring (gravity.circular_light_radius) to the surface and back."""
    with mpmath.workdps(_DPS):
        R_peak = _mp(gravity.circular_light_radius(Fraction(1))) * _mp(M)
        return float(2 * (tortoise(M, R_peak) - tortoise(M, surface_radius(M, l))))


# ---------------------------------------------------------------- the ringdown (WKB on the potential's top)

@disk_cache
def _potential_derivatives(l: int) -> tuple[mpmath.mpf, ...]:
    """V0 and d^k V/dr_*^k (k = 2..6) at the top of the Regge-Wheeler potential, M = 1."""
    R = sympy.symbols("R", positive=True)
    f = 1 - 2 / R
    V = f * (l * (l + 1) / R ** 2 - 6 / R ** 3)
    top = sympy.nsolve(sympy.diff(V, R), R, 3, prec=_DPS)
    ders = [V]
    for _ in range(6):
        ders.append(sympy.simplify(f * sympy.diff(ders[-1], R)))
    return tuple(mpmath.mpf(str(sympy.N(d.subs(R, top), _DPS))) for d in ders)


@disk_cache
def ringdown(l: int = 2, n: int = 0) -> complex:
    """M w of the l, n mode: WKB to third order (Iyer and Will 1987) on the potential's top."""
    with mpmath.workdps(_DPS):
        V0, _, V2, V3, V4, V5, V6 = _potential_derivatives(l)
        a = mpmath.mpf(n) + mpmath.mpf(1) / 2
        s = mpmath.sqrt(-2 * V2)  # number: Iyer and Will 1987, the WKB coefficients
        Lam = (V4 / V2 * (mpmath.mpf(1) / 4 + a ** 2) / 8 - (V3 / V2) ** 2 * (7 + 60 * a ** 2) / 288) / s  # number: Iyer and Will 1987, the WKB coefficients
        Om = ((V3 / V2) ** 4 * (77 + 188 * a ** 2) * mpmath.mpf(5) / 6912  # number: Iyer and Will 1987, the WKB coefficients
              - V3 ** 2 * V4 / V2 ** 3 * (51 + 100 * a ** 2) / 384  # number: Iyer and Will 1987, the WKB coefficients
              + (V4 / V2) ** 2 * (67 + 68 * a ** 2) / 2304  # number: Iyer and Will 1987, the WKB coefficients
              + V3 * V5 / V2 ** 2 * (19 + 28 * a ** 2) / 288  # number: Iyer and Will 1987, the WKB coefficients
              - V6 / V2 * (5 + 4 * a ** 2) / 288) / (-2 * V2)  # number: Iyer and Will 1987, the WKB coefficients
        w2 = V0 + s * Lam - alphabet.i() * a * s * (1 + Om)
        w = mpmath.sqrt(w2)
        return complex(w.real) - alphabet.i() * abs(complex(w).imag)


def barrier_transmission(M: float, omega: float, l: int = 2) -> float:
    """|T|^2 = 1/(1 + exp(TURN (V0 - w^2)/sqrt(-2 V0''))), first order WKB at the potential's top."""
    V0, _, V2, *_ = _potential_derivatives(l)
    x = float((V0 - (M * omega) ** 2) / mpmath.sqrt(-2 * V2))
    return 1 / (1 + mpmath.exp(horizons.turn() * x))


def thermal_reflectivity(M: float, omega: float) -> float:
    """R = sqrt(horizons.reader_weight(w, kappa)) = exp(-TURN w/(2 kappa)), kappa = translation.surface_gravity(M) =
    1/(4M): the square root of the outside reader's weight between the pitches -w and +w (read outside only, run
    2710), for a surface put in; the package itself has none."""
    kappa = float(translation.surface_gravity(Fraction(M)))
    return horizons.reader_weight(omega, kappa) ** Fraction(1, 2)


def reflectivity(M: float, omega: float) -> float:
    """The surface's amplitude reflectivity, by config echo_reflectivity."""
    how = config.get("echo_reflectivity")
    if how == "thermal":
        return thermal_reflectivity(M, omega)
    if how == "full":
        return 1.0
    raise ValueError(how)


def echo_amplitudes(M: float = 1.0, n: int = 3, l: int = 2) -> list[float]:
    """A_k = |T|^2 R (R |R_b|)^(k-1), k = 1..n, against the ringdown, at the l mode's frequency; all zero when
    config echo_surface = 'none' (the package's own: no surface)."""
    if config.get("echo_surface") == "none":
        return [0.0] * n
    w = ringdown(l).real / M
    T2 = barrier_transmission(M, w, l)
    R = reflectivity(M, w)
    Rb = (1 - T2) ** Fraction(1, 2)
    return [float(T2 * R * (R * Rb) ** (k - 1)) for k in range(1, n + 1)]


# ---------------------------------------------------------------- a published remnant

def remnant_mass_seconds(event: str, c: float) -> float:
    """GM/c^3 of the remnant in the detector frame, M_source (1 + z) (data.gwtc.gw, GWTC-1); c in m/s is
    handed in by the caller (CODATA, read on the screen's side)."""
    m, _, _ = gwtc.gw(event, "final_mass_source")
    z, _, _ = gwtc.gw(event, "redshift")
    gm, _, _ = gwtc.gw("sun", "GM_nominal")
    return m * (1 + z) * gm / c ** 3


def echo_delay_seconds(event: str, planck_length: float, c: float) -> float:
    """Delta t for the remnant, non-spinning, surface echo_surface_links Planck lengths out (planck_length in m and c
    in m/s handed in by the caller); ValueError when the package has no surface (config echo_surface = 'none')."""
    if config.get("echo_surface") == "none":
        raise ValueError("no surface outside the clock's stop: no echoes")
    l = config.get("echo_surface_links") * planck_length / c
    return delay(remnant_mass_seconds(event, c), l)


def kerr_ringdown(a: float) -> complex:
    """Kerr's l = m = 2 mode, M w: the spinning dark sphere's (observer.spacetime.spinning, run 2706; Kerr's outside put in)."""
    from physics.observer.spacetime import spinning
    return spinning.kerr_ringdown(a)
