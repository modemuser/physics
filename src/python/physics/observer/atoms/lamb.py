"""The Lamb shift: what the lens leaves out of hydrogen's levels (run 2467).

The lens (modem.projection.lens, Dirac's levels mu sech y) is whole for one electron and a point charge; it is a series in
alpha^2. The Lamb shift carries ln alpha, so it is no term of that series: it is the electron's two meetings the lens
leaves out. Leading order, for an s state,

    dE = 4 alpha (Z alpha)^4 mu^3 / (3 pi n^3 m^2) [ ln (Z alpha)^-2 - ln k0 + 5/6 + screening share ],

- the electron meeting its own light: Bethe's logarithm ln k0, the mean log of the energies the electron's light
  reaches, weighted over hydrogen's own levels; computed here, not typed in. 5/6 = 11/24 + 3/8 (11/24 the form
  factor's slope, 3/8 the anomalous moment) is put in (config: lamb_form_factor_slope, lamb_anomalous_moment).
- the screening pairs: share -3 c with c the slope at zero of modem.translation.screening.pair_screening
  (Delta alpha = c alpha s/(pi m^2), c = 1/15): the same screening that runs 1/128 to 1/137.

Bethe's logarithm by Dalgarno and Lewis: with p|1s> an l = 1 wave, for each photon energy k one radial equation
(H - E_0 + k) phi = p|1s> gives J(k) = <1s|p (H - E_0 + k)^-1 p|1s>, F(k) = <p^2> - k J(k) and
sum |p_0n|^2 dE_n ln dE_n = lim_K [ D ln K - int_0^K F dk ],  D = sum |p_0n|^2 dE_n = 2 pi Z |psi(0)|^2.
Atomic units, Z = 1; ln k0 in Rydbergs.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.linalg import solve_banded

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache

BORROWED_LAWS: tuple[str, ...] = ("law_two_body_recoil", "lamb_form_factor_slope", "lamb_anomalous_moment",
                                  "lamb_next_order")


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


@disk_cache(pure_args=True)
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
    from physics.modem.translation.screening import pair_screening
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
    return pre * (math.log(1 / za**2) - ln_k0 + _form_factor() + _moment() + screening_share(alpha))


def _form_factor() -> float:
    return float(config.get("lamb_form_factor_slope"))


def _moment() -> float:
    return float(config.get("lamb_anomalous_moment"))


# ---------------------------------------------------------------------------------------------------------------
# Every level (run 2703). Bethe's logarithm of a level (n, l): the electron's light reaches the levels of the two
# channels l' = l +- 1 with the weights (l + 1)/(2l + 1) and l/(2l + 1); in u = r R the gradient's radial parts are
# u' - (l + 1) u/r (to l + 1) and u' + l u/r (to l - 1). The levels at or below n in a channel (finitely many) are taken
# out of the source and added one by one, |p_nm|^2 dE ln|dE|; the rest by the resolvent at -E_n + k > 0, as for 1s.
# ln k0(n, l) = sum_m |p_nm|^2 dE_m ln(|dE_m|/Ry) / (2/n^3): the s levels' sum rule 2 pi |psi(0)|^2 = 2/n^3 is the
# norm for every l (Bethe's convention); for l > 0 the sum rule is 0 and the norm stays 2/n^3.

def _radial_u(n: int, l: int, r: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """u = r R_nl and du/dr of hydrogen's level (n, l), atomic units, Z = 1, normalised: int u^2 dr = 1"""
    from scipy.special import gammaln, genlaguerre
    rho = 2 * r / n
    k = n - l - 1
    c = math.exp((3 * math.log(2 / n) + gammaln(k + 1) - math.log(2 * n) - gammaln(n + l + 1)) / 2)
    lag = genlaguerre(k, 2 * l + 1)(rho)
    dlag = -genlaguerre(k - 1, 2 * l + 2)(rho) if k >= 1 else np.zeros_like(r)
    e = np.exp(-rho / 2)
    u = c * r * rho**l * e * lag
    du = c * e * rho**l * (lag + r * (2 / n) * ((l / rho) * lag - lag / 2 + dlag))
    return u, du


@disk_cache(pure_args=True)
def bethe_log(n: int, l: int, points: int = 40000, k_steps: tuple[float, ...] = (1e6, 3e6, 1e7, 3e7, 1e8),
              per_decade_steps: int = 60) -> float:
    """ln k0(n, l) in Rydbergs from hydrogen's own levels (Dalgarno-Lewis, the levels at or below n taken out and
    added one by one); the cut K extrapolated in K^(-1/2), K^-1 to infinity. Atomic units, Z = 1 (ln k0 is the same at
    any Z in units of Z^2 Ry)."""
    r_box = max(80.0, 8.0 * n * n + 60.0 * n)                         # the computing box, many times the level's size
    x = np.linspace(math.log(1e-9), math.log(r_box), points)
    r, h = np.exp(x), x[1] - x[0]
    e_n = -1 / (2 * n * n)
    u, du = _radial_u(n, l, r)
    ip = lambda a, b: h * float(np.sum(r * r * a * b))                  # int u_a u_b dr in w = u/sqrt(r)
    k_lo = 1e-6
    t = np.linspace(math.log(k_lo), math.log(max(k_steps)), int(per_decade_steps * math.log10(max(k_steps) / k_lo)) + 1)
    k = np.exp(t)
    d_all = 2 / n**3 if l == 0 else 0.0                                 # sum |p_nm|^2 dE_m = 2 pi |psi_n(0)|^2
    below, d_below, tail = 0.0, 0.0, np.zeros(len(k_steps))
    for lp, weight in ((l + 1, (l + 1) / (2 * l + 1)), (l - 1, l / (2 * l + 1))):
        if lp < 0 or weight == 0:
            continue
        f = du - (l + 1) * u / r if lp == l + 1 else du + l * u / r
        fw = f / np.sqrt(r)
        off = -np.ones_like(r) / (2 * h * h)
        band = lambda energy: np.vstack([off, 1 / (h * h) + (lp + 0.5)**2 / 2 - r - energy * r * r, off])
        for nm in range(lp + 1, n + 1):                                 # the levels at or below n: one by one
            e_m = -1 / (2 * nm * nm)
            wm = _radial_u(nm, lp, r)[0] / np.sqrt(r)
            for _ in range(2):                                          # the net's own level, by inverse iteration
                wm = solve_banded((1, 1), band(e_m), r * r * wm)
                wm = wm / math.sqrt(ip(wm, wm))
            c = ip(wm, fw)
            fw = fw - c * wm
            de = e_m - e_n
            if de != 0:
                below += weight * c * c * de * math.log(abs(de))
                d_below += weight * c * c * de
        p2 = weight * ip(fw, fw)
        src = r * r * fw
        F = np.array([p2 - kk * weight * h * float(np.sum(src * solve_banded((1, 1), band(e_n - kk), src)))
                      for kk in k])
        integrand = F * k
        cum = np.concatenate([[0.0], np.cumsum((integrand[1:] + integrand[:-1]) / 2 * np.diff(t))]) + p2 * k_lo
        tail -= np.array([float(np.interp(math.log(K), t, cum)) for K in k_steps])
    S = tail + (d_all - d_below) * np.log(np.array(k_steps))
    A = np.array([[1.0, K**-0.5, 1.0 / K] for K in k_steps])
    S_inf = float(np.linalg.lstsq(A, S, rcond=None)[0][0])
    return (S_inf + below + d_all * math.log(2)) * n**3 / 2           # hartree to rydberg: + d_all ln 2


def kappa(l: int, j: float) -> int:
    """Dirac's kappa: -(l + 1) at j = l + 1/2, l at j = l - 1/2"""
    return -(l + 1) if j > l else l


def lamb_shift(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float) -> float:
    """The leading Lamb shift of the level (n, l, j) (same units as m, mu), Bethe's bracket for every l:

        dE = 4 alpha (Z alpha)^4 mu^3/(3 pi n^3 m^2) [ d_l0 (ln (Z alpha)^-2 + 11/24 - 3c) - ln k0(n, l)
                                                      - (3/8)/(kappa (2l + 1)) ],

    the logarithm, the form factor's slope and the screening pairs (-3c = -1/5) on s levels only (they need the
    electron at the proton); Bethe's logarithm on every level; the anomalous moment as the spin-orbit term it turns
    (+3/8 on s, where kappa = -1). The reduced mass as CODATA 2010 carries it (Sapirstein and Yennie 1990; run 2704):
    the logarithm's argument (m/mu)(Z alpha)^-2, +0.59 MHz at 1s; the moment's term on l > 0 with (mu/m)^2."""
    za = Z * alpha
    pre = 4 * alpha * za**4 * mu**3 / (3 * alphabet.half_turn() * n**3 * m * m)     # pi, the half turn
    s_only = math.log(m / mu / za**2) + _form_factor() + screening_share(alpha) if l == 0 else 0.0
    moment = -_moment() / (kappa(l, j) * (2 * l + 1)) * (1 if l == 0 else m / mu)
    return pre * (s_only - bethe_log(n, l) + moment)


def finite_size(n: int, l: int, Z: int, alpha: float, mu: float, nucleus: str = "proton") -> float:
    """The nucleus's size on a level (eV, mu in eV): its charge spread over its own rms radius r_N (CODATA 2022: the
    proton's for hydrogen, the deuteron's for deuterium; run 2709) lifts an s level by
    (2/3)(Z alpha)^4 mu^3 r_N^2/n^3 (hbar = c = 1), the field inside the charge read at |psi(0)|^2; other levels not at
    this order."""
    from physics.observer import si
    from physics.data import codata
    if l:
        return 0.0
    r_n = codata.value(f"{nucleus} rms charge radius")[0] / si.hbar_c("eV", "m")            # in 1/eV
    return (2 / 3) * (Z * alpha)**4 * mu**3 * r_n**2 / n**3  # number: 2/3 = (2 pi/3)/pi, the charge's second moment over |psi(0)|^2's pi


def next_order(n: int, l: int, Z: int, alpha: float, m: float, mu: float) -> float:
    """The Lamb shift's next order on an s level (same units as m, mu): alpha (Z alpha)^5 m (mu/m)^3/n^3 times the
    put-in coefficient 4(1 + 11/128 - ln2/2) + 5/48 (config lamb_next_order); other levels not at this order."""
    if l:
        return 0.0
    return float(config.get("lamb_next_order")) * alpha * (Z * alpha)**5 * mu**3 / (m * m * n**3)


def recoil(n: int, j: float, alpha: float, total: float, mu: float) -> float:
    """The recoil beyond the reduced mass (Barker and Glover 1955, borrowed: law_two_body_recoil), same units as mu:
    -mu^2 (f - 1)^2/(2(m + M)) with f = sech y the lens's level (modem.projection.lens.level_speed), total = m + M; Z = 1."""
    from physics.modem.projection import lens
    f = 1 / math.cosh(math.atanh(lens.level_speed(n, j, alpha)))
    return -mu * mu * (f - 1)**2 / (2 * total)


def level_shift(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float, nucleus: str = "proton") -> float:
    """what the lens mu (sech y - 1) leaves out of the level (n, l, j) of hydrogen (nucleus 'proton') or deuterium
    ('deuteron'), eV: the two-body recoil, the Lamb shift at leading order and its next order on s levels, the
    nucleus's own size, and the orders beyond (runs 2704, 2709, observer.atoms.lamb_orders.beyond: two loops,
    alpha (Z alpha)^6, the muon's pairs, Salpeter's recoil, the radiative recoil, CODATA 2022's eq. (30)/(31) recoil,
    the deuteron's polarizability). Z = 1 (the recoil is the atom's of one electron)."""
    from physics.observer.atoms import lamb_orders
    total = m * m / (m - mu)                                    # m + M from m and mu = m M/(m + M)
    return (recoil(n, j, Z * alpha, total, mu) + lamb_shift(n, l, j, Z, alpha, m, mu)
            + next_order(n, l, Z, alpha, m, mu) + finite_size(n, l, Z, alpha, mu, nucleus)
            + lamb_orders.beyond(n, l, j, Z, alpha, m, mu, nucleus))


def rydberg_scale(alpha: float, m: float) -> float:
    """the factor on hydrogen's levels from the scale (config hydrogen_scale): 1 for 'alpha and m_e' (alpha^2 m_e/2
    from the measured alpha and the PDG's m_e, m in eV); for 'Rydberg constant', CODATA's R_inf over alpha^2 m/(2 h c),
    so every level, all of them proportional to m at fixed m/M, rides on R_inf (partly circular against NIST's
    hydrogen table: CODATA fits R_inf chiefly from hydrogen and deuterium spectroscopy)"""
    from physics.observer import si
    from physics.data import codata
    scale = config.get("hydrogen_scale")
    if scale == "alpha and m_e":
        return 1.0
    if scale != "Rydberg constant":
        raise ValueError(f"hydrogen_scale: {scale!r}")
    per_m = si.convert(1, "eV", "cm^-1") * 100                   # eV to m^-1 (a cm is a hundredth of a metre)
    return codata.value("Rydberg constant")[0] / (alpha * alpha * m / 2 * per_m)
