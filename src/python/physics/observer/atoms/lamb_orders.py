"""The Lamb shift beyond its first two orders (run 2704): what observer.atoms.lamb leaves out of hydrogen's levels.

observer.atoms.lamb has the lens's leftovers at (Z alpha)^4 alpha (Bethe's logarithm computed from hydrogen's own levels), at
(Z alpha)^5 alpha on s levels, the proton's size and Barker and Glover's recoil. Here the next orders, each with the
reduced-mass factor (mu/m)^3 (the moment's terms on l > 0 with (mu/m)^2) and the logarithm L = ln (m/mu)(Z alpha)^-2:

- two loops, (alpha/pi)^2 (Z alpha)^4/n^3 m [B40 + B50 Z alpha + (Z alpha)^2 (B63 L^3 + B62 L^2 + B61 L + B60)]:
  B40 = d_l0 (4 S2 - 82/81) - a2/(kappa (2l + 1)), the two-loop slope S2, the screening pairs at two loops (Kallen and
  Sabry) and the two-loop moment a2 put in as closed forms; B50 and the (Z alpha)^6 terms borrowed (s levels only);
- one loop at (Z alpha)^6, (alpha/pi)(Z alpha)^6/n^3 m [A62 L^2 + A61 L + G_SE + V61 L + G_VP + WK]: A61 a closed
  form in n, l, j; G_SE and G_VP borrowed tables (CODATA 2010, Tables VI and VIII), between the tabulated n read
  linearly in 1/n, beyond the last held; nothing for l >= 2 but A61 (G_SE of d levels is below 0.04, 25 Hz at 3d);
- the muon's screening pairs: the package's own screening share (observer.atoms.lamb.screening_share) at the muon's mass;
- the recoil beyond Barker and Glover: Salpeter's (Z alpha)^5 m^2/M, D60 (Z alpha)^6 m^2/M, and the radiative recoil
  alpha (Z alpha)^5 m^2/M; and CODATA 2022's eq. (30) term (Z alpha)^4 m_r^3/(2 n^3 M^2)/(kappa (2l + 1)) on l > 0
  for the proton, on every l for the deuteron (eq. 31; run 2709);
- the deuteron's two-photon polarizability, CODATA 2022 eq. (55), on deuterium's s levels (run 2709).
Every coefficient is in config (law_one_loop_binding, law_two_loop_binding, law_salpeter_recoil, law_nucleus_recoil,
law_deuteron_polarizability; lamb_two_loop_*).
Energies in the units of m, mu, M; Z = 1 is hydrogen.
"""
from __future__ import annotations

import math

from physics.math import alphabet
from physics import config

BORROWED_LAWS: tuple[str, ...] = ("law_one_loop_binding", "law_two_loop_binding", "law_salpeter_recoil",
                                  "law_nucleus_recoil", "law_deuteron_polarizability", "lamb_two_loop_kallen_sabry",
                                  "lamb_two_loop_slope", "lamb_two_loop_moment")


def _harmonic(n: int) -> float:
    return sum(1 / k for k in range(1, n + 1))


def _log(Z: int, alpha: float, m: float, mu: float) -> float:
    """L = ln (m/mu)(Z alpha)^-2, CODATA's argument with the reduced mass"""
    return math.log(m / mu / (Z * alpha) ** 2)


def _table(values: dict[int, float], n: int) -> float:
    """a published table in n read at n: exact where listed, linear in 1/n between neighbours, held beyond the ends"""
    ns = sorted(values)
    if n in values:
        return float(values[n])
    if n < ns[0]:
        return float(values[ns[0]])
    if n > ns[-1]:
        return float(values[ns[-1]])
    lo = max(k for k in ns if k < n)
    hi = min(k for k in ns if k > n)
    t = (1 / n - 1 / lo) / (1 / hi - 1 / lo)
    return float(values[lo]) + t * (float(values[hi]) - float(values[lo]))


def _kappa(l: int, j: float) -> int:
    from physics.observer.atoms.lamb import kappa
    return kappa(l, j)


def b40(l: int, j: float) -> float:
    """the two-loop bracket at (Z alpha)^4: d_l0 (4 S2 + KS) - a2/(kappa (2l + 1)) (CODATA 2010 eq. 54)"""
    slope = float(config.get("lamb_two_loop_slope"))
    ks = float(config.get("lamb_two_loop_kallen_sabry"))
    a2 = float(config.get("lamb_two_loop_moment"))
    s_only = 4 * slope + ks if l == 0 else 0.0
    return s_only - a2 / (_kappa(l, j) * (2 * l + 1))


def two_loop(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float,
             orders: tuple[int, ...] = (4, 5, 6)) -> float:
    """(alpha/pi)^2 (Z alpha)^4/n^3 m F4: B40 at order 4 ((mu/m)^3 on s, (mu/m)^2 on l > 0), B50 at 5 and the
    (Z alpha)^2 terms at 6 on s levels"""
    za, half = Z * alpha, alphabet.half_turn()                               # pi, the half turn
    pre = (alpha / half) ** 2 * za ** 4 * m / n ** 3
    r = mu / m
    out = 0.0
    if 4 in orders:
        out += b40(l, j) * (r ** 3 if l == 0 else r * r)
    if l == 0:
        law = config.get("law_two_loop_binding")
        if 5 in orders:
            out += float(law["B50_s"]) * za * r ** 3
        if 6 in orders:
            L = _log(Z, alpha, m, mu)
            c62, k62 = (float(x) for x in law["B62_s"])
            b62 = c62 * (k62 - math.log(2) + _harmonic(n - 1) - math.log(n) - 1 / n + 1 / (4 * n * n))
            bracket = (float(law["B63_s"]) * L ** 3 + b62 * L * L + _table(law["B61_s"], n) * L
                       + _table(law["B60_s"], n))
            out += za * za * bracket * r ** 3
    return pre * out


def a61(n: int, l: int, j: float) -> float:
    """A61 of CODATA 2010 eq. (38) (Sec. IV.A.1.d five-line block A41..A61, tag on the A50 line): s, p and higher l"""
    law = config.get("law_one_loop_binding")
    if l == 0:
        c2, c0, cn = (float(x) for x in law["A61_s"])
        return 4 * _harmonic(n) + c2 * math.log(2) - 4 * math.log(n) + c0 + cn / n ** 2
    out = 0.0
    if l == 1:
        p0, ph = (float(x) for x in law["A61_p"])
        out += (1 - 1 / n ** 2) * (p0 + (ph if j < l else 0.0))
    a, b = law["A61_l"]
    return out + (a * n * n + b * l * (l + 1)) / (3 * n * n * (2 * l - 1) * (2 * l) * (2 * l + 1) * (2 * l + 2)
                                                 * (2 * l + 3))


def one_loop_six(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float,
                 parts: tuple[str, ...] = ("self", "pairs")) -> float:
    """(alpha/pi)(Z alpha)^6 (mu/m)^3 m/n^3 [self: A62 L^2 + A61 L + G_SE; pairs: V61 L + G_VP + WK]"""
    law = config.get("law_one_loop_binding")
    za, half = Z * alpha, alphabet.half_turn()                               # pi, the half turn
    L = _log(Z, alpha, m, mu)
    key = (l, round(2 * j))
    out = 0.0
    if "self" in parts and l <= 1:
        out += a61(n, l, j) * L
        if l == 0:
            out += float(law["A62_s"]) * L * L
        out += _table(law["G_SE"][key], n)
    elif "self" in parts:
        out += a61(n, l, j) * L
    if "pairs" in parts and l <= 1:
        out += _table(law["G_VP"][key], n)
        if l == 0:
            w0, w2 = (float(x) for x in law["wichmann_kroll_s"])
            out += float(law["V61_s"]) * L + w0 + w2 * half * half
    return alpha / half * za ** 6 * (mu / m) ** 3 * m / n ** 3 * out


def muon_pairs(n: int, l: int, Z: int, alpha: float, m: float, mu: float) -> float:
    """the muon's screening pairs on an s level: the leading Lamb shift's screening share at the muon's mass,
    (4/3)(alpha/pi)(Z alpha)^4 (mu^3/m^2)/n^3 share (m/m_mu)^2 (the PDG's muon)"""
    if l:
        return 0.0
    from physics.observer.atoms.lamb import screening_share
    from physics.data import pdg as PM
    ratio = PM.mass("S003").value / PM.mass("S004").value                   # m/m_mu, the PDG's masses
    za, half = Z * alpha, alphabet.half_turn()                               # pi, the half turn
    return 4 * alpha * za ** 4 * mu ** 3 / (3 * half * n ** 3 * m * m) * screening_share(alpha) * ratio ** 2


def _a_n(n: int, l: int) -> float:
    if l == 0:
        return -2 * (math.log(2 / n) + _harmonic(n) + 1 - 1 / (2 * n))
    return 1 / (l * (l + 1) * (2 * l + 1))


def salpeter(n: int, l: int, Z: int, alpha: float, m: float, mu: float, M: float) -> float:
    """Salpeter's recoil, CODATA 2010 eq. 28: mu^3/(m M) (Z alpha)^5/(pi n^3) [(1/3) d_l0 ln (Z alpha)^-2
    - (8/3) ln k0(n, l) - (1/9) d_l0 - (7/3) a_n - 2 d_l0 (M^2 ln(m/mu) - m^2 ln(M/mu))/(M^2 - m^2)]"""
    from physics.observer.atoms.lamb import bethe_log
    c_log, c_k0, c_one, c_an = (float(x) for x in config.get("law_salpeter_recoil")["bracket"])
    za, half = Z * alpha, alphabet.half_turn()                               # pi, the half turn
    s = l == 0
    br = (c_log * math.log(za ** -2) + c_one if s else 0.0) + c_k0 * bethe_log(n, l) + c_an * _a_n(n, l)
    if s:
        br -= 2 * (M * M * math.log(m / mu) - m * m * math.log(M / mu)) / (M * M - m * m)
    return mu ** 3 / (m * M) * za ** 5 / (half * n ** 3) * br


def recoil_six(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float, M: float) -> float:
    """(m/M)(Z alpha)^6 m/n^3 D60: 4 ln2 - 7/2 on s (eq. 31), [3 - l(l + 1)/n^2] 2/((4l^2 - 1)(2l + 3)) else (eq. 33)"""
    if l == 0:
        d60 = 4 * math.log(2) + float(config.get("law_salpeter_recoil")["D60_s"])
    else:
        d60 = (3 - l * (l + 1) / n ** 2) * 2 / ((4 * l * l - 1) * (2 * l + 3))
    return m * m / M * (Z * alpha) ** 6 / n ** 3 * d60


def radiative_recoil(n: int, l: int, Z: int, alpha: float, m: float, mu: float, M: float) -> float:
    """CODATA 2010 eq. 79: mu^3/(m M) alpha (Z alpha)^5/(pi^2 n^3) [6 zeta(3) - 2 pi^2 ln2 + 35 pi^2/36 - 448/27
    + (2/3) pi Z alpha ln^2 (Z alpha)^-2], s levels"""
    if l:
        return 0.0
    from scipy.special import zeta
    c35, c448, c23 = (float(x) for x in config.get("law_salpeter_recoil")["radiative"])
    za, half = Z * alpha, alphabet.half_turn()                               # pi, the half turn
    br = (6 * float(zeta(3)) - 2 * half ** 2 * math.log(2) + c35 * half ** 2 + c448
          + c23 * half * za * math.log(za ** -2) ** 2)
    return mu ** 3 / (m * M) * alpha * za ** 5 / (half ** 2 * n ** 3) * br


def nucleus_recoil(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float, M: float,
                   nucleus: str = "proton") -> float:
    """CODATA 2022 eqs. (30), (31) (Mohr, Newell, Taylor, Tiesinga, Rev. Mod. Phys. 97, 025002, 2025), the term after
    Barker and Glover's: c/(kappa (2l + 1)) (Z alpha)^4 mu^3/(2 n^3 M^2), c = 1 - d_l0 for a spin-one-half nucleus
    (the proton), c = 1 on every l for a spin-one nucleus (the deuteron); same units as m, mu, M"""
    law = config.get("law_nucleus_recoil")
    on = float(law["on_s"][nucleus]) if l == 0 else 1.0
    return on * float(law["factor"]) * (Z * alpha) ** 4 * mu ** 3 / (n ** 3 * M * M) / (_kappa(l, j) * (2 * l + 1))


def polarizability(n: int, l: int, nucleus: str = "proton") -> float:
    """the nucleus's two-photon polarizability on an s level, eV: CODATA 2022 eq. (55) for the deuteron,
    E_pol/h = c d_l0/n^3 kHz (c = -21.78, config law_deuteron_polarizability); for the proton none at this order
    in the package (its alpha^5 nuclear term, eq. (51), is about 0.1 kHz at 1S)"""
    if l or nucleus != "deuteron":
        return 0.0
    from physics.observer import si
    from physics.data import codata
    khz = float(config.get("law_deuteron_polarizability")["kHz"])
    return si.convert(khz * 1e3 * codata.value("Planck constant")[0], "J", "eV") / n ** 3        # E = h nu


def beyond(n: int, l: int, j: float, Z: int, alpha: float, m: float, mu: float, nucleus: str = "proton") -> float:
    """everything here on the level (n, l, j): two loops, one loop at (Z alpha)^6, the muon's pairs, Salpeter's recoil
    with its next order, the radiative recoil, CODATA 2022's eq. (30)/(31) recoil and the nucleus's polarizability.
    Z = 1 (the recoil is the atom's of one electron); nucleus 'proton' or 'deuteron'."""
    big = m * mu / (m - mu)                                                  # M from m and mu = m M/(m + M)
    return (two_loop(n, l, j, Z, alpha, m, mu) + one_loop_six(n, l, j, Z, alpha, m, mu)
            + muon_pairs(n, l, Z, alpha, m, mu) + salpeter(n, l, Z, alpha, m, mu, big)
            + recoil_six(n, l, j, Z, alpha, m, mu, big) + radiative_recoil(n, l, Z, alpha, m, mu, big)
            + nucleus_recoil(n, l, j, Z, alpha, m, mu, big, nucleus) + polarizability(n, l, nucleus))
