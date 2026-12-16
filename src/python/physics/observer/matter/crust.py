"""Beta equilibrium in dense matter: the outer crust of a cold star, the neutron drip, and uniform matter past it
(run 2716). Chapter: tests/observer/matter/test_crust.py.

The outer crust (Baym, Pethick and Sutherland's construction, on the package's pieces).
    the electrons   star.electron_gas's counting (g = 2 modes a momentum): x = p_F / (m_e c),
                    n_e = g x^3 / (6 pi^2 lambda^3),
                    P_e = (g m_e c^2 / lambda^3) / (16 pi^2) [x (2x^2/3 - 1) sqrt(1 + x^2) + asinh x],
                    mu_e = m_e c^2 sqrt(1 + x^2)
    the lattice     ions of charge Z on a body-centred lattice in the electrons' uniform sea:
                    E_L = C Z^2 alpha hbar c / a an ion, a = (3 Z / (4 pi n_e))^(1/3) the Wigner-Seitz radius, C star.madelung('bcc');
                    P_L = n_N E_L / 3
    the pressure    P = P_e(x) + n_N E_L / 3 fixes x for each Z (electron_x_at_pressure)
    the Gibbs energy a nucleon at fixed pressure
                    g = (M c^2 + Z mu_e + (4/3) E_L) / A   (M the nucleus's mass: the chart's, star._M, or measured
                    where data.iaea has it); the equilibrium nucleus is the least g over the table
                    (equilibrium_at_pressure); a takeover is where two nuclei's g are equal at one pressure (sequence)
    the drip        where the least g reaches the free neutron's m_n c^2 (drip)

The guard on the deuteron crystal: g_d = (M_d c^2 + mu_e + (4/3) E_L) / 2 (Z = 1) at the same pressure, against the
chart's equilibrium and the free neutron (deuteron_lowest, deuteron_margin).

Uniform matter past the drip: ideal Fermi gases of neutrons, protons and electrons (the same counting, two modes a
momentum, each with its own mass), charge neutral (n_p = n_e, so the protons' and electrons' Fermi momenta are equal)
and in beta equilibrium mu_n = mu_p + mu_e (npe).

Nothing is put in: the counting, the lattice and the chart are run 2713's and the chart's; measured values from
CODATA (through star.si) and the IAEA (data.iaea, for the measured-mass check and the deuteron).
"""
from __future__ import annotations

import functools
import math
from collections.abc import Mapping

import numpy as np
from scipy.optimize import brentq

from physics.math import alphabet
from physics.cache import disk_cache, freeze
from physics.data import iaea
from physics.observer.matter import star as S

SCAN_POINTS = 1000                   # pressures on the scan from the lowest to the drip (takeovers then refined)
BISECTIONS = 80                      # number: halvings of log x in the pressure balance (past double precision)
X_LOW, X_HIGH = 1e-4, 1e4            # p_F / (m_e c) bracket
X_SERIES = 0.05                      # number: below it P_e by its series (the closed form cancels to x^5)
X_START = 0.2                        # number: the scan starts at the electrons' pressure at this x (mu_e 1.02 m_e c^2)
DEUTERON = (1, 1)


# ================================================================================================ units

@functools.lru_cache(maxsize=1)
def _u() -> Mapping[str, float]:
    """MeV and fm: hbar c, the masses, alpha, and the conversions to Pa and g/cm^3."""
    k = S.si()
    mev = k["MeV"]
    to = lambda kg: kg * k["c"] ** 2 / mev
    hbar_c = k["hbar"] * k["c"] / mev * 1e15
    return freeze({"hbar_c": hbar_c, "m_e": to(k["m_e"]), "m_n": to(k["m_n"]), "m_p": to(k["m_p"]), "alpha": k["alpha"],
                   "lam": hbar_c / to(k["m_e"]), "g": S.modes_per_momentum(),
                   "Pa": mev * 1e45,                                     # 1 MeV/fm^3 in Pa
                   "g_cm3": mev / k["c"] ** 2 * 1e45 * 1e-3})             # 1 MeV/fm^3 over c^2 in g/cm^3


def neutron_rest_mev() -> float:
    return _u()["m_n"]


def lattice_coefficient_cubic() -> float:
    """The bcc Madelung constant per cubic lattice constant a (n_N a^3 = 2): C (8 pi / 3)^(1/3), the Wigner-Seitz
    radius being a (3 / (8 pi))^(1/3)."""
    return S.madelung("bcc") * float(np.cbrt(8 * alphabet.half_turn() / 3))


# ================================================================================================ the electrons and the lattice

def _pe(x: np.ndarray) -> np.ndarray:
    """P_e in MeV/fm^3"""
    u = _u()
    x = np.asarray(x, dtype=float)
    pi2 = alphabet.half_turn() ** 2
    pref = u["g"] / 2 * u["m_e"] / u["lam"] ** 3
    closed = pref / (8 * pi2) * (x * (2 * x * x / 3 - 1) * np.sqrt(1 + x * x) + np.arcsinh(x))
    # int_0^x t^4 (1 + t^2)^(-1/2) dt term by term
    series = pref / (3 * pi2) * (x ** 5 / 5 - x ** 7 / 14 + x ** 9 / 24)  # number: the series' coefficients
    return np.where(x < X_SERIES, series, closed)


def _ne(x):
    return _u()["g"] / 2 * np.asarray(x, dtype=float) ** 3 / (3 * alphabet.half_turn() ** 2 * _u()["lam"] ** 3)


def _mu_e(x):
    return _u()["m_e"] * np.sqrt(1 + np.asarray(x, dtype=float) ** 2)


def _eps_e(x):
    return _ne(x) * _mu_e(x) - _pe(x)


def _lattice_ion(x, Z):
    """E_L an ion, MeV: C Z^2 alpha hbar c / a, a = (3 Z / (4 pi n_e))^(1/3)"""
    u = _u()
    a = np.cbrt(3 * np.asarray(Z, dtype=float) / (4 * alphabet.half_turn() * _ne(x)))
    return S.madelung("bcc") * np.asarray(Z, dtype=float) ** 2 * u["alpha"] * u["hbar_c"] / a


def _p_total(x, Z, lattice: bool = True):
    pl = _ne(x) / np.asarray(Z, dtype=float) * _lattice_ion(x, Z) / 3 if lattice else 0.0
    return _pe(x) + pl


def _x_at(P: float, Zs: np.ndarray, lattice: bool = True) -> np.ndarray:
    """x for each Z at total pressure P (MeV/fm^3), by bisection in log x; P(x) rises through P once above its
    minimum (the lattice's negative pressure wins only at small x)"""
    Zs = np.asarray(Zs, dtype=float)
    lo = np.full(Zs.shape, math.log(X_LOW))
    hi = np.full(Zs.shape, math.log(X_HIGH))
    for _ in range(BISECTIONS):
        mid = (lo + hi) / 2
        above = _p_total(np.exp(mid), Zs, lattice) > P
        hi = np.where(above, mid, hi)
        lo = np.where(above, lo, mid)
    return np.exp((lo + hi) / 2)


def electron_pressure_at(mu_e: float) -> float:
    """P_e (Pa) of the electrons alone at chemical potential mu_e (MeV, rest energy included)"""
    x = math.sqrt((mu_e / _u()["m_e"]) ** 2 - 1)
    return float(_pe(x)) * _u()["Pa"]


def electron_x_at_pressure(P: float, Z: int, lattice: bool = True) -> float:
    return float(_x_at(P / _u()["Pa"], np.array([Z]), lattice)[0])


def total_pressure(x: float, Z: int, lattice: bool = True) -> float:
    return float(_p_total(x, Z, lattice)) * _u()["Pa"]


# ================================================================================================ the tables of masses

@disk_cache
def _table(masses: str) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """(Z, N, M c^2 in MeV): 'chart' the chart's held nuclides and masses (star._held_arrays); 'measured' the measured
    mass (data.iaea) wherever there is one, the chart's elsewhere, over both sets"""
    Zs, Ns, Ms = S._held_arrays()
    if masses == "chart":
        return Zs, Ns, Ms
    if masses != "measured":
        raise ValueError(masses)
    u = _u()
    out = {(int(z), int(n)): float(m) for z, n, m in zip(Zs, Ns, Ms)}
    for z, n in iaea.ground_states():
        out[(z, n)] = z * u["m_p"] + n * u["m_n"] - iaea.binding(z, n)
    keys = sorted(out)
    return freeze((np.array([k[0] for k in keys]), np.array([k[1] for k in keys]), np.array([out[k] for k in keys])))


def _gibbs_all(P: float, masses: str, lattice: bool = True) -> tuple[np.ndarray, np.ndarray]:
    """(g a nucleon for every nuclide of the table, x for every nuclide) at P (MeV/fm^3)"""
    Zs, Ns, Ms = _table(masses)
    uz, inv = np.unique(Zs, return_inverse=True)
    xz = _x_at(P, uz, lattice)
    x = xz[inv]
    eL = _lattice_ion(x, Zs) if lattice else 0.0
    return (Ms + Zs * _mu_e(x) + 4 * eL / 3) / (Zs + Ns), x


def _state(P: float, Z: int, N: int, M: float, lattice: bool = True) -> dict:
    x = float(_x_at(P, np.array([Z]), lattice)[0])
    eL = float(_lattice_ion(x, Z)) if lattice else 0.0
    mu = float(_mu_e(x))
    nN = float(_ne(x)) / Z
    eps = nN * (M + eL) + float(_eps_e(x))
    u = _u()
    return {"g": (M + Z * mu + 4 * eL / 3) / (Z + N), "mu_e": mu, "x": x, "n_b_fm3": nN * (Z + N),
            "rho_g_cm3": eps * u["g_cm3"], "P_Pa": P * u["Pa"]}


def _mass(Z: int, N: int, masses: str) -> float:
    Zs, Ns, Ms = _table(masses)
    i = np.nonzero((Zs == Z) & (Ns == N))[0]
    if len(i):
        return float(Ms[i[0]])
    u = _u()
    return Z * u["m_p"] + N * u["m_n"] - iaea.binding(Z, N)            # the deuteron and the light ones


def gibbs_at_pressure(P: float, Z: int, N: int, masses: str = "chart", lattice: bool = True) -> float:
    """g (MeV) of nuclide (Z, N) in its electron sea at pressure P (Pa)"""
    return _state(P / _u()["Pa"], Z, N, _mass(Z, N, masses), lattice)["g"]


def equilibrium_at_pressure(P: float, masses: str = "chart", lattice: bool = True) -> dict:
    """the least g a nucleon over the table at pressure P (Pa): nucleus, g (MeV), mu_e (MeV), rho (g/cm^3)"""
    p = P / _u()["Pa"]
    g, _x = _gibbs_all(p, masses, lattice)
    i = int(np.argmin(g))
    Zs, Ns, Ms = _table(masses)
    out = _state(p, int(Zs[i]), int(Ns[i]), float(Ms[i]), lattice)
    out["nucleus"] = (int(Zs[i]), int(Ns[i]))
    return out


# ================================================================================================ the drip and the sequence

def _p_start() -> float:
    return float(_pe(X_START))


def _min_g(p: float, masses: str, lattice: bool) -> float:
    return float(np.min(_gibbs_all(p, masses, lattice)[0]))


@disk_cache
def _p_drip(masses: str, lattice: bool) -> float:
    m_n = _u()["m_n"]
    lo, hi = math.log(_p_start()), math.log(_p_start())
    while _min_g(math.exp(hi), masses, lattice) < m_n:
        hi += 1.0
    return math.exp(brentq(lambda lp: _min_g(math.exp(lp), masses, lattice) - m_n, lo, hi, xtol=1e-13, rtol=1e-14))


def drip(masses: str = "chart", lattice: bool = True) -> dict:
    """the neutron drip: the pressure where the least g reaches m_n c^2; the nucleus there, its mu_e (MeV), mass
    density (g/cm^3) and g"""
    return equilibrium_at_pressure(_p_drip(masses, lattice) * _u()["Pa"], masses, lattice)


@disk_cache
def _sequence(masses: str, lattice: bool) -> tuple[Mapping, ...]:
    Zs, Ns, Ms = _table(masses)
    p0, p1 = _p_start(), _p_drip(masses, lattice)
    ps = np.exp(np.linspace(math.log(p0), math.log(p1), SCAN_POINTS))
    winners = [int(np.argmin(_gibbs_all(float(p), masses, lattice)[0])) for p in ps]

    def g_of(i: int, p: float) -> float:
        return _state(p, int(Zs[i]), int(Ns[i]), float(Ms[i]), lattice)["g"]

    rows = []
    for k in range(1, len(ps)):
        a, b = winners[k - 1], winners[k]
        if a == b:
            continue
        lo, hi = math.log(ps[k - 1]), math.log(ps[k])
        if (g_of(a, math.exp(lo)) - g_of(b, math.exp(lo))) * (g_of(a, math.exp(hi)) - g_of(b, math.exp(hi))) < 0:
            lp = brentq(lambda q: g_of(a, math.exp(q)) - g_of(b, math.exp(q)), lo, hi, xtol=1e-14, rtol=1e-15)
        else:                                                  # a third nucleus between: take the grid's step
            lp = hi
        rows.append((a, math.exp(lp)))
    rows.append((winners[-1], p1))
    out = []
    for i, p in rows:
        s = _state(p, int(Zs[i]), int(Ns[i]), float(Ms[i]), lattice)
        out.append({"nucleus": (int(Zs[i]), int(Ns[i])), "P_top": s["P_Pa"], "mu_e_top": s["mu_e"],
                    "rho_top": s["rho_g_cm3"], "g_top": s["g"]})
    return freeze(tuple(out))


def sequence(masses: str = "chart", lattice: bool = True) -> list[dict]:
    """The layers from the lowest pressure (electrons at x = 0.2) to the drip, in order: each with its nucleus and,
    at its top (where the next takes over; the last at the drip), P (Pa), mu_e (MeV), rho (g/cm^3), g (MeV)"""
    return [dict(r) for r in _sequence(masses, lattice)]


# ================================================================================================ the deuteron crystal

@disk_cache
def _deuteron_scan(points: int) -> tuple[Mapping[str, float], ...]:
    """at each pressure from the deuteron's x = 0.01 (mu_e = m_e c^2) to twice the drip's: g_d, the chart's least g,
    m_n c^2"""
    M_d = _mass(*DEUTERON, "chart")
    p0 = float(_p_total(0.01, 1))
    p1 = 2 * _p_drip("chart", True)
    out = []
    for p in np.exp(np.linspace(math.log(p0), math.log(p1), points)):
        d = _state(float(p), 1, 1, M_d)
        out.append({"P_Pa": d["P_Pa"], "mu_e": d["mu_e"], "g_d": d["g"],
                    "g_eq": _min_g(float(p), "chart", True), "m_n": _u()["m_n"]})
    return freeze(tuple(out))


def deuteron_lowest(points: int = 400) -> list[tuple[float, float]]:
    """[(P in Pa, the deuteron crystal's mu_e in MeV)] wherever the deuteron crystal is below both the chart's
    equilibrium and the free neutron"""
    return [(r["P_Pa"], r["mu_e"]) for r in _deuteron_scan(points) if r["g_d"] < min(r["g_eq"], r["m_n"])]


def deuteron_margin(points: int = 400) -> dict:
    """the least of g_d - min(g_eq, m_n c^2) on the scan (MeV), where it is, and the deuteron crystal's mu_e at which
    it costs m_n c^2 (below it the deuteron crystal is cheaper than a free neutron)"""
    rows = _deuteron_scan(points)
    m = [r["g_d"] - min(r["g_eq"], r["m_n"]) for r in rows]
    i = int(np.argmin(m))
    M_d = _mass(*DEUTERON, "chart")
    lp = brentq(lambda q: _state(math.exp(q), 1, 1, M_d)["g"] - _u()["m_n"],
                math.log(rows[0]["P_Pa"] / _u()["Pa"]), math.log(rows[-1]["P_Pa"] / _u()["Pa"]))
    return {"least": m[i], "at_P_Pa": rows[i]["P_Pa"], "at_mu_e": rows[i]["mu_e"],
            "below_free_neutron_until_mu_e": _state(math.exp(lp), 1, 1, M_d)["mu_e"],
            "largest": max(m)}


# ================================================================================================ uniform matter past the drip

def _fermi(k_fm: float, mass_kg: float) -> float:
    """mu (MeV, rest energy included) of a gas with Fermi wave number k (fm^-1): star.electron_gas's counting with the
    species's mass"""
    k = S.si()
    x = k["hbar"] * k_fm * 1e15 / (mass_kg * k["c"])
    return S.electron_gas(x, mass_kg)["mu"] / k["MeV"]


def npe(n_b: float) -> dict:
    """ideal n + p + e matter at baryon density n_b (fm^-3), charge neutral and in beta equilibrium: x_p, mu_n, mu_p,
    mu_e (MeV)"""
    k = S.si()
    pi2 = alphabet.half_turn() ** 2

    def parts(x: float) -> tuple[float, float, float]:
        kp = float(np.cbrt(3 * pi2 * x * n_b))
        kn = float(np.cbrt(3 * pi2 * (1 - x) * n_b))
        return _fermi(kn, k["m_n"]), _fermi(kp, k["m_p"]), _fermi(kp, k["m_e"])

    x = brentq(lambda x: (lambda n, p, e: n - p - e)(*parts(x)), 1e-9, 0.5, xtol=1e-14)
    mn, mp, me = parts(x)
    return {"x_p": x, "mu_n": mn, "mu_p": mp, "mu_e": me, "n_b": n_b}
