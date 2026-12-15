"""The Lamb shift: what the lens leaves out of hydrogen's levels (run 2467).

The lens (modem.lens, Dirac's levels mu sech y) is whole for one electron and a point charge; it is a series in
alpha^2. The Lamb shift carries ln alpha, so it is no term of that series: it is the electron's two meetings the lens
leaves out. Leading order, for an s state,

    dE = 4 alpha (Z alpha)^4 mu^3 / (3 pi n^3 m^2) [ ln (Z alpha)^-2 - ln k0 + 5/6 + screening share ],

- the electron meeting its own light: Bethe's logarithm ln k0, the mean log of the energies the electron's light
  reaches, weighted over hydrogen's own levels; computed here, not typed in. 5/6 = 11/24 + 3/8 (3/8 the
  anomalous moment) is put in.
- the screening pairs: share -3 c with c the slope at zero of modem.screening.pair_screening
  (Delta alpha = c alpha s/(pi m^2), c = 1/15): the same screening that runs 1/128 to 1/137.

Bethe's logarithm by Dalgarno and Lewis: with p|1s> an l = 1 wave, for each photon energy k one radial equation
(H - E_0 + k) phi = p|1s> gives J(k) = <1s|p (H - E_0 + k)^-1 p|1s>, F(k) = <p^2> - k J(k) and
sum |p_0n|^2 dE_n ln dE_n = lim_K [ D ln K - int_0^K F dk ],  D = sum |p_0n|^2 dE_n = 2 pi Z |psi(0)|^2.
Atomic units, Z = 1; ln k0 in Rydbergs.
"""
from __future__ import annotations

import math
from functools import lru_cache

import numpy as np
from scipy.linalg import solve_banded

from physics import alphabet


def _grid(r_min: float = 1e-9, r_max: float = 80.0, n: int = 40000):
    x = np.linspace(math.log(r_min), math.log(r_max), n)
    return x, np.exp(x), x[1] - x[0]


def resolvent_1s(k: float, grid=None) -> float:
    """J(k) = <1s| p (H - E_0 + k)^-1 p |1s> (atomic units, Z = 1). With u = r R = sqrt(r) w on x = ln r the l = 1
    equation is -w''/2 + [9/8 - r + (1/2 + k) r^2] w = r^(5/2) e^-r, and J = 4 int e^-r r^(5/2) w dx."""
    x, r, h = grid or _grid()
    diag = 1.0 / h**2 + 9.0 / 8 - r + (0.5 + k) * r * r
    off = -0.5 / h**2 * np.ones_like(r)
    ab = np.vstack([off, diag, off])
    src = r**2.5 * np.exp(-r)
    w = solve_banded((1, 1), ab, src)
    return 4.0 * float(np.sum(np.exp(-r) * r**2.5 * w) * h)


@lru_cache(maxsize=None)
def bethe_log_1s(k_max_list: tuple[float, ...] = (1e3, 3e3, 1e4, 3e4, 1e5), per_decade: int = 60) -> float:
    """ln k0(1s) in Rydbergs, from hydrogen's own levels (Dalgarno-Lewis); S(K) = D ln K - int_0^K F extrapolated in
    K^(-1/2), K^-1 to K -> infinity."""
    grid = _grid()
    D, p2 = 2.0, 1.0
    k_lo = 1e-6
    t = np.linspace(math.log(k_lo), math.log(max(k_max_list)),
                    int(per_decade * math.log10(max(k_max_list) / k_lo)) + 1)
    k = np.exp(t)
    F = np.array([p2 - kk * resolvent_1s(float(kk), grid) for kk in k])
    integrand = F * k
    cum = np.concatenate([[0.0], np.cumsum((integrand[1:] + integrand[:-1]) / 2 * np.diff(t))]) + p2 * k_lo
    S = [D * math.log(K) - float(np.interp(math.log(K), t, cum)) for K in k_max_list]
    A = np.array([[1.0, K**-0.5, 1.0 / K] for K in k_max_list])
    S_inf = float(np.linalg.lstsq(A, np.array(S), rcond=None)[0][0])
    return S_inf / D + math.log(2.0)


def screening_slope(alpha: float) -> float:
    """c in Delta alpha(-q^2) = c alpha q^2/(pi m^2) for a static field (space-like q^2 = -s), from the package's
    one-loop screening at small time-like s (a Richardson step at s = 1e-3; smaller s loses digits to cancellation)"""
    from physics.modem.screening import pair_screening
    half = alphabet.half_turn()                          # pi, the half turn
    g = lambda s: pair_screening(s, 1.0, 1.0, alpha) / (alpha / half * s)
    return -(2 * g(1e-3) - g(2e-3))


def screening_share(alpha: float) -> float:
    """the screening pairs' share of the Lamb bracket: -3 c (Uehling's potential -4 c Z alpha^2/m^2 delta(r) read at
    |psi(0)|^2 = (Z alpha m)^3/(pi n^3), over the bracket's prefactor 4/(3 pi))"""
    return -3.0 * screening_slope(alpha)


def lamb_shift_s(n: int, Z: int, alpha: float, m: float, mu: float, ln_k0: float | None = None) -> float:
    """the leading Lamb shift of an s level (same units as m, mu); ln_k0 defaults to 1s's, computed"""
    if ln_k0 is None:
        assert n == 1, "Bethe's logarithm is computed for 1s only so far"
        ln_k0 = bethe_log_1s()
    za = Z * alpha
    pre = 4 * alpha * za**4 * mu**3 / (3 * alphabet.half_turn() * n**3 * m * m)     # pi, the half turn
    return pre * (math.log(1 / za**2) - ln_k0 + 5.0 / 6 + screening_share(alpha))
