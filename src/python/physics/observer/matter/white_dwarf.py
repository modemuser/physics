"""White dwarfs with temperature: observer.matter.star's carbon white dwarf given heat, a helium layer and a hydrogen layer
(run 2748). Chapter: tests/observer/matter/test_white_dwarf.py.

The gas at a temperature.
    electrons    each momentum two modes (observer.matter.star.modes_per_momentum), filled by Fermi's occupation at temperature
                 T and chemical potential mu: with theta = k T / (m c^2), eta = (mu - m c^2) / (k T) and x the kinetic
                 energy over k T,
                     n = (g / (2 pi^2 lambda^3)) theta^(3/2) int sqrt(x (2 + theta x)) (1 + theta x) f dx
                     P = (g m c^2 / (6 pi^2 lambda^3)) theta^(5/2) int (x (2 + theta x))^(3/2) f dx
                     u = (g m c^2 / (2 pi^2 lambda^3)) theta^(5/2) int x^(3/2) sqrt(2 + theta x) (1 + theta x) f dx
                 f = 1 / (exp(x - eta) + 1); the three integrals are tabulated over (eta, theta) (fd_table); far into
                 degeneracy the gas is observer.matter.star's counted gas at T = 0, far out of it Boltzmann's (P = n k T)
    ions         an ideal gas, P = n_i k T, energy (3/2) n_i k T; their Coulomb energy observer.matter.star's lattice (Ewald's
                 Madelung constant, C Z^2 e^2 / a an ion); radiation a T^4 / 3
    composition  the core carbon-12 (observer.matter.star.CARBON); a helium-4 layer of mass share q_He above it and, for a
                 hydrogen atmosphere, a hydrogen layer q_H above that (config white_dwarf_helium_layer,
                 white_dwarf_hydrogen_layer: the canonical sizes stellar evolution leaves, put in); a helium atmosphere
                 has no hydrogen layer (its spectrum shows none); every layer fully ionised

The envelope (borrowed laws, config: law_kramers_opacity, law_radiative_diffusion, law_mestel_envelope).
    opacity      Kramers' free-free absorption, Gaunt factor one, averaged over the black body with Rosseland's
                 weight (rosseland_factor: <u^3 / (1 - e^-u)> = 196.5), plus Thomson scattering on the electrons
    diffusion    d ln T / d ln P = 3 kappa L P / (64 pi sigma G M T^4) from the photosphere (Eddington's grey
                 atmosphere: T = T_eff at tau = 2/3, P = (2/3) g / kappa there) inward
    the core     below the depth where the electrons turn degenerate (their pressure at zero temperature equals
                 n_e k T: Mestel's boundary) conduction holds the core at one temperature T_c

The star.
    hot_star     the envelope gives T(P) and T_c for a luminosity L = 4 pi R^2 sigma T_eff^4; the layers' bases are
                 the pressures where the mass above is q M; the equation of state along T(P) is integrated by
                 observer.matter.star.star (the package's interior equation, Tolman-Oppenheimer-Volkoff) to the photosphere;
                 the central pressure is set for the mass; R, the layers and L are iterated together
    cooling      Mestel (borrowed, law_mestel_cooling): the ions' heat (3/2) k T_c an ion leaves through the
                 envelope, dU/dt = -L; the age is the time to cool from hot to today's T_c along the envelope's L(T_c)

Measured values: CODATA (data.codata), the IAU's sun (data.gwtc, through observer.matter.star.si), IAEA (the nuclei's masses).
"""
from __future__ import annotations

import functools
import math
import os
import sys
from collections.abc import Mapping
from fractions import Fraction

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import PchipInterpolator, RectBivariateSpline
from scipy.optimize import brentq
from scipy.special import expit

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache, freeze
from physics.data import codata
from physics.observer.matter import star as S
from physics.math.units import JULIAN_YEAR_S

BORROWED_LAWS: tuple[str, ...] = ("law_kramers_opacity", "law_radiative_diffusion", "law_schwarzschild_convection",
                                  "law_mestel_envelope", "law_mestel_cooling", "white_dwarf_helium_layer",
                                  "white_dwarf_hydrogen_layer")

HYDROGEN, HELIUM = (1, 0), (2, 2)
ATMOSPHERES = ("H", "He", "C")          # hydrogen (DA), helium (DB, DQ), none (bare carbon: the cold check)

ETA_LOW, ETA_HIGH = -40.0, 1e5  # number: the degeneracy table's ends (numerics); beyond them Boltzmann's gas and the counted cold gas
LOG_THETA_LOW, LOG_THETA_HIGH = -9.0, -0.5
S_STEP, LOG_THETA_STEP = 0.04, 0.1
GAUSS_NODES, EDGE_STEP = 24, 4.0          # the table's quadrature: nodes a panel, panel width at the Fermi edge
FINE_POINTS = 257                         # the fine grid inside one table step (pressure to about 1e-7)
STAR_RTOL, R_TOLERANCE = 1e-8, 1e-6         # the interior's integration; the iteration's stop
EOS_POINTS = 120                          # number: a table size, not a year; an equation of state's table along T(P), each layer
P_TOP = 1e27                              # the equation of state's highest pressure (Pa): above any white dwarf's centre
P_C_LOW, P_C_HIGH = 1e21, 1e26            # the central pressures searched (Pa): 0.31 to 1.35 suns (below, hot bloated stars)
EDDINGTON_TAU = Fraction(2, 3)  # number: Eddington's photosphere at optical depth 2/3 (the grey atmosphere, a borrowed law)


# ================================================================================================ constants

@functools.lru_cache(maxsize=1)
def k() -> Mapping[str, float]:
    """observer.matter.star's SI constants and the ones heat needs (CODATA)."""
    v = lambda q: codata.value(q)[0]
    out = dict(S.si())
    out.update({"k_B": v("Boltzmann constant"), "sigma": v("Stefan-Boltzmann constant"), "h": v("Planck constant"),
                "sigma_T": v("Thomson cross section")})
    out["a_rad"] = 4 * out["sigma"] / out["c"]
    return freeze(out)


@functools.lru_cache(maxsize=1)
def _prefactors() -> tuple[float, float, float, float]:
    """(g / (2 pi^2 lambda^3), g m c^2 / (6 pi^2 lambda^3), g m c^2 / (2 pi^2 lambda^3), m c^2)"""
    c = k()
    lam = c["hbar"] / (c["m_e"] * c["c"])
    g = S.modes_per_momentum()
    pi = alphabet.half_turn()
    mc2 = c["m_e"] * c["c"] ** 2
    return g / (2 * pi ** 2 * lam ** 3), g * mc2 / (6 * pi ** 2 * lam ** 3), g * mc2 / (2 * pi ** 2 * lam ** 3), mc2


# ================================================================================================ the electron gas

def _eta_of_s(s):
    return 4 * np.sinh(s)


def _fd_integrals(eta: float, theta: float) -> tuple[float, float, float]:
    """the three integrals int w(x) / (exp(x - eta) + 1) dx of n, P and u, by adaptive quadrature (the check of the
    table's panels)"""
    top = max(eta, 0.0) + 80.0  # number: the Fermi integral's cut 80 kT above the edge (numerics)
    pts = [eta] if eta > 0 else None
    ws = (lambda x: math.sqrt(x * (2 + theta * x)) * (1 + theta * x),
          lambda x: (x * (2 + theta * x)) ** 1.5,  # number: the Fermi-Dirac integral's power 3/2 (the textbook law)
          lambda x: x ** 1.5 * math.sqrt(2 + theta * x) * (1 + theta * x))  # number: the Fermi-Dirac integral's power 3/2 (the textbook law)
    return tuple(quad(lambda x, w=w: w(x) * expit(eta - x), 0, top, points=pts, limit=400, epsabs=0,  # number: quadrature limit (numerics)
                      epsrel=1e-11)[0] for w in ws)


@functools.lru_cache(maxsize=1)
def _legendre() -> tuple[np.ndarray, np.ndarray]:
    return freeze(np.polynomial.legendre.leggauss(GAUSS_NODES))


def _x_breaks(eta: float) -> np.ndarray:
    """panel edges in x: the filled bulk, the Fermi edge in steps of EDGE_STEP, the tail"""
    if eta <= 0:
        return np.linspace(0.0, 80.0, 9)  # number: the table's grid (numerics)
    lo = max(eta - 40.0, 0.0)  # number: the grid's reach 40 kT below the edge (numerics)
    bulk = [0.0] if lo == 0 else [0.0, lo / 4, lo / 2, lo]
    return np.unique(np.concatenate([bulk, np.arange(lo, eta + 80.0 + EDGE_STEP / 2, EDGE_STEP)]))  # number: the grid's reach 80 kT above the edge (numerics)


def fd_integrals(eta: float, thetas: np.ndarray) -> np.ndarray:
    """the three integrals for one eta and an array of theta (shape 3 x len(thetas)): Gauss-Legendre panels in
    y = sqrt(x), where every integrand is smooth (x = y^2, dx = 2 y dy)"""
    t, w = _legendre()
    yb = np.sqrt(_x_breaks(eta))
    a, b = yb[:-1, None], yb[1:, None]
    y = ((b - a) / 2 * t + (a + b) / 2).ravel()
    wy = ((b - a) / 2 * w).ravel()
    f = expit(eta - y * y) * wy * 2
    th = np.asarray(thetas)[None, :]
    yy = (y * y)[:, None]
    r = np.sqrt(2 + th * yy)
    one = 1 + th * yy
    In = (f * y * y)[:, None] * r * one
    IP = (f * y ** 4)[:, None] * r ** 3
    Iu = (f * y ** 4)[:, None] * r * one
    return np.array([In.sum(0), IP.sum(0), Iu.sum(0)])


@disk_cache
def fd_table() -> Mapping[str, np.ndarray]:
    """log of the three integrals over s = asinh(eta / 4) and log10 theta"""
    s = np.arange(math.asinh(ETA_LOW / 4), math.asinh(ETA_HIGH / 4) + S_STEP, S_STEP)
    lt = np.arange(LOG_THETA_LOW, LOG_THETA_HIGH + LOG_THETA_STEP / 2, LOG_THETA_STEP)
    out = np.empty((3, len(s), len(lt)))
    for i, si_ in enumerate(s):
        out[:, i, :] = np.log(fd_integrals(float(_eta_of_s(si_)), 10.0 ** lt))
    return freeze({"s": s, "log_theta": lt, "logI": out})


@functools.lru_cache(maxsize=1)
def _splines():
    t = fd_table()
    return tuple(RectBivariateSpline(t["s"], t["log_theta"], t["logI"][i]) for i in range(3)), \
        (float(t["s"][0]), float(t["s"][-1])), freeze(np.array(t["s"]))


def _theta(T: float) -> float:
    c = k()
    return c["k_B"] * T / (c["m_e"] * c["c"] ** 2)


def _gas_of_s(s, T: float):
    """(n, P, u) of the electrons at s = asinh(eta/4) (scalar or array) and T, from the table"""
    th = _theta(T)
    lt = math.log10(th)
    a, b, cc, _ = _prefactors()
    (sn, sp, su), _, _ = _splines()
    if np.ndim(s):                                              # a rising array of s: the tensor evaluation
        ev = lambda f: f(s, [lt], grid=True)[:, 0]
    else:
        ev = lambda f: f(s, lt, grid=False)
    return a * th ** 1.5 * np.exp(ev(sn)), b * th ** 2.5 * np.exp(ev(sp)), cc * th ** 2.5 * np.exp(ev(su))  # number: the nondegenerate limits' powers of theta, 3/2 and 5/2 (the textbook law)


def _cold_x(n: float) -> float:
    """x = p_F / (m c) of the counted cold gas at electron density n"""
    return (n / _prefactors()[0] * 3) ** (1 / 3)  # number: the cube root of the Fermi momentum's 3 n (the textbook law)


def _cold(x: float) -> tuple[float, float]:
    """(P, u kinetic) of the counted cold gas at x, closed forms (series below x = 1e-2, where they cancel)"""
    _, b, cc, _ = _prefactors()
    if x < 1e-2:
        return b * (x ** 5 / 5 - x ** 7 / 14), cc * (x ** 5 / 10 - x ** 7 / 56)  # number: the cold gas's series in x (x^5/5 - x^7/14, x^5/10 - x^7/56: the textbook expansion)
    s = math.sqrt(1 + x * x)
    P = b * (x * (2 * x * x - 3) * s + 3 * math.asinh(x)) / 8
    u = cc * ((x * (2 * x * x + 1) * s - math.asinh(x)) / 8 - x ** 3 / 3)
    return P, u


def electron_gas_at(n: float, T: float) -> dict[str, float]:
    """The electrons at density n (1/m^3) and temperature T (K): P (Pa), u (J/m^3, kinetic), eta, P_cold (their
    pressure at zero temperature)."""
    c = k()
    _, (s_lo, s_hi), s_grid = _splines()
    if n >= _gas_of_s(s_hi, T)[0]:                              # far into degeneracy: the counted cold gas
        g = S.electron_gas(_cold_x(n))
        return {"P": g["P"], "u": g["eps"] - n * _prefactors()[3], "eta": math.inf, "P_cold": g["P"]}
    P_cold = _cold(_cold_x(n))[0]
    if n <= _gas_of_s(s_lo, T)[0]:                              # far out of it: Boltzmann's gas
        P = n * c["k_B"] * T
        return {"P": P, "u": 1.5 * P, "eta": -math.inf, "P_cold": P_cold}  # number: an ideal gas's u = 3P/2 (the textbook law)
    ln = math.log(n)
    s = brentq(lambda q: math.log(_gas_of_s(q, T)[0]) - ln, s_lo, s_hi, xtol=1e-13)
    _, P, u = _gas_of_s(s, T)
    return {"P": float(P), "u": float(u), "eta": float(_eta_of_s(s)), "P_cold": P_cold}


# ================================================================================================ matter at a temperature

@functools.lru_cache(maxsize=1)
def _madelung() -> float:
    return float(S.madelung("bcc"))


@functools.lru_cache(maxsize=None)
def _ion(ZN: tuple[int, int]) -> Mapping[str, float]:
    c = k()
    Z, N = ZN
    M = S._nuclear_mass(Z, N) / c["c"] ** 2
    return freeze({"Z": Z, "A": Z + N, "M": M, "rho_per_electron": M / Z + c["m_e"]})


def _ions_and_light(n_e, T: float, ZN: tuple[int, int]):
    """(P, eps without the electrons' kinetic energy) of the ions, their lattice and radiation; rho"""
    c = k()
    ion = _ion(ZN)
    nN = n_e / ion["Z"]
    a = (3 / (2 * alphabet.turn() * nN)) ** (1 / 3)  # number: the ion sphere's radius (3/(4 pi n))^(1/3) (the textbook law)
    eL = nN * _madelung() * ion["Z"] ** 2 * c["alpha"] * c["hbar"] * c["c"] / a
    P_i = nN * c["k_B"] * T
    rad = c["a_rad"] * T ** 4
    rho = n_e * ion["rho_per_electron"]
    return P_i + eL / 3 + rad / 3, rho * c["c"] ** 2 + 1.5 * P_i + eL + rad, rho  # number: radiation's P = u/3 and the ions' u = 3P/2 (the textbook laws)


def matter_at(n_e: float, T: float, ZN: tuple[int, int]) -> dict[str, float]:
    """Ions (Z, N) in the electron gas at electron density n_e and temperature T: P, eps (all rest energy), rho,
    and the electrons' degeneracy (P_cold / (n_e k T))."""
    e = electron_gas_at(n_e, T)
    P_o, eps_o, rho = _ions_and_light(n_e, T, ZN)
    return {"P": e["P"] + P_o, "eps": eps_o + e["u"], "rho": rho, "n_e": n_e, "eta": e["eta"],
            "degeneracy": e["P_cold"] / (n_e * k()["k_B"] * T)}


def matter_at_pressure(P: float, T: float, ZN: tuple[int, int]) -> dict[str, float]:
    """The matter of pressure P at temperature T: the least dense that gives P. The pressure rises with density,
    except where the lattice cancels the cold gas (cool, thin matter): there a hot gas holds up to the top of its rise,
    and above that pressure only the condensed matter remains (no Maxwell construction: the jump sits at the top)."""
    c = k()
    _, (s_lo, s_hi), s_grid = _splines()
    n, Pe, _ = _gas_of_s(s_grid, T)
    Ptot = Pe + _ions_and_light(n, T, ZN)[0]
    if P < Ptot[0]:                                             # Boltzmann's gas, below the table
        Z = ZN[0]
        f = lambda q: (lambda ne: ne * c["k_B"] * T + _ions_and_light(ne, T, ZN)[0])(math.exp(q)) - P
        top = math.log(float(n[0]))
        qs = np.append(np.arange(math.log(P / ((1 + 1 / Z) * c["k_B"] * T)) - 5, top, 0.25), top)  # number: the pressure grid's reach and step (numerics)
        fs = [f(q) for q in qs]
        if fs[0] > 0:
            raise ValueError(f"the light alone presses harder than {P} Pa at {T} K")
        j = next(i for i in range(len(qs) - 1) if fs[i] * fs[i + 1] <= 0)
        return matter_at(math.exp(brentq(f, qs[j], qs[j + 1], xtol=1e-13)), T, ZN)
    idx = np.nonzero((Ptot[:-1] - P) * (Ptot[1:] - P) <= 0)[0]
    if idx.size == 0:                                           # the counted cold gas (the ions' heat beside it)
        f = lambda q: (lambda ne: _cold(_cold_x(ne))[0] + _ions_and_light(ne, T, ZN)[0])(math.exp(q)) - P
        lo = math.log(n[-1])
        hi = lo + 1.0
        while f(hi) < 0:
            hi += 2.0
        return matter_at(math.exp(brentq(f, lo, hi, xtol=1e-13)), T, ZN)
    i = int(idx[0])
    fine = np.linspace(float(s_grid[i]), float(s_grid[i + 1]), FINE_POINTS)     # the spline on a fine grid: one call
    nf, Pf, _ = _gas_of_s(fine, T)
    Pt = Pf + _ions_and_light(nf, T, ZN)[0]
    j = min(int(np.searchsorted(Pt, P)), FINE_POINTS - 1) if Pt[-1] > Pt[0] else FINE_POINTS - 1
    j = max(j, 1)
    s = float(fine[j - 1] + (fine[j] - fine[j - 1]) * (P - Pt[j - 1]) / (Pt[j] - Pt[j - 1]))
    n_e, P_e, u = (float(v) for v in _gas_of_s(s, T))
    P_o, eps_o, rho = _ions_and_light(n_e, T, ZN)
    return {"P": P_e + P_o, "eps": eps_o + u, "rho": rho, "n_e": n_e, "eta": float(_eta_of_s(s)),
            "degeneracy": _cold(_cold_x(n_e))[0] / (n_e * c["k_B"] * T)}


# ================================================================================================ opacity

@functools.lru_cache(maxsize=1)
def rosseland_factor() -> float:
    """<u^3 / (1 - e^-u)> over Rosseland's weight u^4 e^u / (e^u - 1)^2: the black body's average of the inverse of
    Kramers' free-free frequency dependence u^-3 (1 - e^-u)"""
    w = lambda u: u ** 4 * math.exp(u) / math.expm1(u) ** 2
    top = 200  # number: the Rosseland integral's upper end (numerics)
    return quad(lambda u: u ** 3 / -math.expm1(-u) * w(u), 0, top, epsabs=0, epsrel=1e-12)[0] / \
        quad(w, 0, top, epsabs=0, epsrel=1e-12)[0]


@functools.lru_cache(maxsize=1)
def _free_free_si() -> float:
    """K in kappa_ff rho = K Z^2 n_e n_i T^(-7/2) (SI): Kramers' (4/3) sqrt(2 pi / (3 m_e k T)) e^6 / (h c m_e)
    nu^-3 (1 - e^-u) per unit volume (Gaunt factor one, e^2 = alpha hbar c), averaged by Rosseland's weight"""
    c = k()
    e2 = c["alpha"] * c["hbar"] * c["c"]
    return ((4 / 3) * math.sqrt(alphabet.turn() / (3 * c["m_e"] * c["k_B"])) * e2 ** 3 / (c["h"] * c["c"] * c["m_e"])  # number: Kramers' free-free prefactor 4/3 (the textbook law)
            * (c["h"] / c["k_B"]) ** 3 / rosseland_factor())


def free_free_coefficient_cgs() -> float:
    """the free-free opacity of pure hydrogen written as K (X + Y)(1 + X) rho T^(-7/2) in cm^2/g (rho in g/cm^3):
    K = kappa rho^-1 T^(7/2) / 2 at X = 1"""
    m = _ion(HYDROGEN)["rho_per_electron"]               # kg of hydrogen an electron (and a proton)
    K_si = _free_free_si() / m ** 2                      # kappa = K_si rho T^-3.5 (SI)
    return K_si / 2 * 10 * 1e3                            # m^2/kg -> cm^2/g; rho kg/m^3 -> g/cm^3


def opacity(m: Mapping[str, float], T: float, ZN: tuple[int, int]) -> float:
    """kappa (m^2/kg): Kramers' free-free (Rosseland mean, Gaunt one) plus Thomson scattering"""
    Z = ZN[0]
    n_e, rho = m["n_e"], m["rho"]
    return _free_free_si() * Z * n_e * n_e / rho * T ** -3.5 + k()["sigma_T"] * n_e / rho  # number: Kramers' T^-3.5 (the textbook law)


# ================================================================================================ the envelope

def layers(atmosphere: str) -> tuple[tuple[tuple[int, int], float], ...]:
    """(composition, mass share from the surface to its base), outermost first; the core below"""
    q_He = float(config.get("white_dwarf_helium_layer"))
    q_H = float(config.get("white_dwarf_hydrogen_layer"))
    if atmosphere == "H":
        return ((HYDROGEN, q_H), (HELIUM, q_He))
    if atmosphere == "He":
        return ((HELIUM, q_He),)
    if atmosphere == "C":
        return ()
    raise ValueError(atmosphere)


def _composition(P: float, bounds) -> tuple[int, int]:
    for ZN, P_base in bounds:
        if P < P_base:
            return ZN
    return S.CARBON


def adiabatic_gradient(beta: float) -> float:
    """d ln T / d ln P at fixed entropy for an ideal monatomic gas with the black body's light, beta the gas's share
    of the pressure (Chandrasekhar 1939; Clayton 1968, eq. 2-145): (1 + (1-b)(4+b)/b^2) / (5/2 + 4(1-b)(4+b)/b^2);
    2/5 for the gas alone, 1/4 for light alone. Where the radiative gradient is steeper, the gas turns over
    (Schwarzschild's criterion) and carries the heat at this gradient (efficient convection)."""
    beta = min(max(beta, 1e-12), 1.0)
    x = (1 - beta) * (4 + beta) / beta ** 2
    return (1 + x) / (2.5 + 4 * x)  # number: the envelope's fitted form (1 + x)/(2.5 + 4x) (Mestel's cooling, a borrowed law)


def envelope(M: float, R: float, T_eff: float, bounds, L: float | None = None) -> dict:
    """The radiative envelope (SI: M kg, R m) inward from the photosphere to Mestel's boundary: T_c and the profile
    ln T(ln P). bounds: ((composition, pressure at its base), ...) outermost first."""
    c = k()
    g = c["G"] * M / R ** 2
    L = 2 * alphabet.turn() * R ** 2 * c["sigma"] * T_eff ** 4 if L is None else L
    ZN0 = _composition(0.0, bounds)
    P = g * 1e-2                                                      # the photosphere: P = (2/3) g / kappa
    for _ in range(200):  # number: iteration cap (numerics)
        P_new = float(EDDINGTON_TAU) * g / opacity(matter_at_pressure(P, T_eff, ZN0), T_eff, ZN0)
        if abs(P_new / P - 1) < 1e-10:
            break
        P = math.sqrt(P * P_new)
    P_ph = P
    pre = 3 * L / (8 * alphabet.turn() * 4 * c["sigma"] * c["G"] * M)       # 3 L / (64 pi sigma G M)

    def rhs(lnP, y):
        P_, T_ = math.exp(lnP), math.exp(y[0])
        ZN = _composition(P_, bounds)
        radiative = pre * opacity(matter_at_pressure(P_, T_, ZN), T_, ZN) * P_ / T_ ** 4
        return [min(radiative, adiabatic_gradient(1 - c["a_rad"] * T_ ** 4 / (3 * P_)))]

    def degenerate(lnP, y):
        P_, T_ = math.exp(lnP), math.exp(y[0])
        return math.log(matter_at_pressure(P_, T_, _composition(P_, bounds))["degeneracy"])
    degenerate.terminal, degenerate.direction = True, 1
    sol = solve_ivp(rhs, (math.log(P_ph), math.log(P_TOP)), [math.log(T_eff)], events=degenerate, rtol=1e-8,
                    atol=1e-10, max_step=0.25, dense_output=True)
    if not sol.t_events[0].size:
        raise ValueError("the envelope never turned degenerate")
    lnP_c = float(sol.t_events[0][0])
    return {"P_ph": P_ph, "T_c": math.exp(float(sol.y_events[0][0][0])), "L": L, "sol": sol, "lnP_c": lnP_c}


class HotEquationOfState:
    """eps(P), rho(P) along the envelope's T(P) and the core's T_c, layer by layer (observer.matter.star.star reads eps_of,
    rho_of, P_min)."""

    def __init__(self, env: dict, bounds, P_max: float = P_TOP):
        self.P_min = env["P_ph"]
        self.P_core = None
        self._env = env
        edges = [self.P_min] + [b for _, b in bounds if self.P_min < b < P_max] + [P_max]
        segments = []
        for lo, hi in zip(edges[:-1], edges[1:]):
            Ps = np.logspace(math.log10(lo), math.log10(hi), EOS_POINTS)
            ZN = _composition(math.sqrt(lo * hi), bounds)
            rows = [matter_at_pressure(float(p), self.T_of(float(p)), ZN) for p in Ps]
            segments.append((hi, PchipInterpolator(np.log(Ps), np.log([r["eps"] for r in rows])),
                             PchipInterpolator(np.log(Ps), np.log([r["rho"] for r in rows]))))
        self._segments = tuple(segments)

    def T_of(self, P: float) -> float:
        lnP = math.log(P)
        if lnP >= self._env["lnP_c"]:
            return self._env["T_c"]
        return math.exp(float(self._env["sol"].sol(lnP)[0]))

    def _seg(self, P: float):
        for seg in self._segments:
            if P <= seg[0]:
                return seg
        return self._segments[-1]

    def eps_of(self, P: float) -> float:
        P = max(P, self.P_min)
        return float(np.exp(self._seg(P)[1](math.log(P))))

    def rho_of(self, P: float) -> float:
        P = max(P, self.P_min)
        return float(np.exp(self._seg(P)[2](math.log(P))))


# ================================================================================================ the star

def structure(eos: HotEquationOfState, P_c: float, dense: bool = False) -> dict:
    """The package's interior equation (observer.matter.star.interior_equations: Tolman-Oppenheimer-Volkoff) integrated
    outward with ln P as the variable, from the centre (P_c, Pa) to the photosphere: dr/dlnP = P / (dp/dr),
    dm/dlnP = (dm/dr) dr/dlnP; no event to find, the layers' jumps in density are plain steps. M (suns), R (m); with
    dense=True the solution m(ln P), r(ln P) (geometric m, metres)."""
    c = k()
    to_geo, _ = S._geo()
    dm, _, dp = S._rhs()
    pi = alphabet.half_turn()
    p_c = P_c * to_geo
    e_c = eos.eps_of(P_c) * to_geo
    delta = 1e-6                                            # start where p = p_c (1 - delta): the centre's series
    r0 = math.sqrt(delta * p_c / ((alphabet.turn() / 3) * (e_c + p_c) * (e_c + 3 * p_c)))
    y0 = [r0, 4 * pi / 3 * e_c * r0 ** 3]

    def f(lnp, y):
        r, m = y
        p = math.exp(lnp)
        e = eos.eps_of(p / to_geo) * to_geo
        drdl = p / dp(r, m, p, e)
        return [drdl, dm(r, m, p, e) * drdl]
    sol = solve_ivp(f, (math.log(p_c) + math.log1p(-delta), math.log(eos.P_min * to_geo)), y0, method="DOP853",
                    rtol=STAR_RTOL, atol=[r0 * 1e-6, y0[1] * 1e-6], dense_output=dense)
    if not sol.success:
        raise ValueError(sol.message)
    R, m = float(sol.y[0][-1]), float(sol.y[1][-1])
    out = {"M": m / (c["G"] * c["M_sun"] / c["c"] ** 2), "R": R, "P_c": P_c}
    if dense:
        out["sol"] = sol
        out["to_geo"] = to_geo
    return out



def _cold_guess(M: float) -> float:
    """a first radius (m): R ~ y^(-1/3) sqrt(1 - y^(4/3)), y = M / M_Ch, at the counted gas's slow-star scale"""
    y = min(M / S.white_dwarf_limit(newton=True)["M_max"], 0.99)  # number: stays below the limiting mass (numerics)
    return 1.3e-2 * k()["R_sun"] * y ** (-1 / 3) * math.sqrt(1 - y ** (4 / 3))  # number: Nauenberg's 1972 mass-radius fit, 0.013 R_sun and its powers (a borrowed law)


def _layer_pressures(M_kg: float, R: float, atmosphere: str, profile: dict | None):
    """the pressure at the base of each layer: where the mass above is q M (on the last structure; at first the thin
    shell's q G M^2 / (4 pi R^4))"""
    c = k()
    out = []
    for ZN, q in layers(atmosphere):
        if profile is None:
            P_b = q * c["G"] * M_kg ** 2 / (2 * alphabet.turn() * R ** 4)
        else:
            sol = profile["sol"]
            lnp = np.linspace(sol.t[0], sol.t[-1], 4001)  # number: the profile's output grid (numerics)
            m = sol.sol(lnp)[1]
            target = m[-1] * (1 - q)
            j = int(np.searchsorted(m, target))
            lp = brentq(lambda x: sol.sol(x)[1] - target, lnp[j - 1], lnp[j], xtol=1e-12)
            P_b = math.exp(lp) / profile["to_geo"]
        out.append((ZN, P_b))
    return tuple(out)


@disk_cache
def hot_star(M: float, T_eff: float, atmosphere: str = "H") -> Mapping:
    """The white dwarf of mass M (suns) and effective temperature T_eff (K): R (m and solar radii), T_c (K), L (W),
    the layers' base pressures, the photosphere's pressure, the iterations."""
    c = k()
    M_kg = M * c["M_sun"]
    R = _cold_guess(M)
    profile = None
    q = 0.0
    for it in range(40):  # number: iteration cap (numerics)
        bounds = _layer_pressures(M_kg, R, atmosphere, profile)
        env = envelope(M_kg, R, T_eff, bounds)
        eos = HotEquationOfState(env, bounds)
        mass = lambda q: structure(eos, math.exp(q))["M"] - M
        lo, hi = (math.log(P_C_LOW), math.log(P_C_HIGH)) if it == 0 else (q - 0.2, q + 0.2)  # number: the bracket's half width in ln P (numerics)
        while it and mass(lo) > 0:
            lo -= 0.5
        while it and mass(hi) < 0:
            hi += 0.5
        q = brentq(mass, lo, hi, xtol=1e-9)
        st = structure(eos, math.exp(q), dense=True)
        R_new = st["R"]
        profile = st
        done = abs(R_new / R - 1) < R_TOLERANCE
        if os.environ.get("PHYSICS_LOG"):
            print(f"hot_star {M} {T_eff} {atmosphere}: iteration {it}, R {R_new / c['R_sun']:.7f} R_sun, "
                  f"T_c {env['T_c']:.4g} K", file=sys.stderr, flush=True)
        R = R_new
        if done:
            break
    return freeze({"R": R, "R_sun": R / c["R_sun"], "T_c": env["T_c"], "L": env["L"], "P_c": math.exp(q),
                   "layers": tuple(b for _, b in bounds), "P_ph": env["P_ph"], "iterations": it + 1})


def hot_radius(M: float, T_eff: float, atmosphere: str = "H") -> float:
    """R in solar radii"""
    return float(hot_star(M, T_eff, atmosphere)["R_sun"])


def hot_radius_m(M: float, T_eff: float, atmosphere: str = "H") -> float:
    """R in metres"""
    return float(hot_star(M, T_eff, atmosphere)["R"])


# ================================================================================================ the envelope's laws

def _today(M: float, T_eff: float, atmosphere: str):
    s = hot_star(M, T_eff, atmosphere)
    return tuple(zip([ZN for ZN, _ in layers(atmosphere)], s["layers"])), s


def core_temperature(M: float, T_eff: float, atmosphere: str, L: float) -> float:
    """T_c (K) under the envelope of today's star of (M, T_eff) carrying luminosity L (W)"""
    bounds, s = _today(M, T_eff, atmosphere)
    return envelope(M * k()["M_sun"], s["R"], T_eff, bounds, L=L)["T_c"]


@disk_cache
def luminosity_slope(M: float, T_eff: float, atmosphere: str = "H", step: float = 0.05) -> float:
    """d ln L / d ln T_c of today's envelope (Mestel: 7/2)"""
    L = hot_star(M, T_eff, atmosphere)["L"]
    lo, hi = (core_temperature(M, T_eff, atmosphere, L * math.exp(d)) for d in (-step, step))
    return 2 * step / math.log(hi / lo)


@disk_cache
def envelope_index(M: float, T_eff: float, atmosphere: str = "H") -> float:
    """d ln T / d ln P at the deepest point of today's envelope where the electrons are still a Boltzmann gas
    (eta < -2)"""
    bounds, s = _today(M, T_eff, atmosphere)
    env = envelope(M * k()["M_sun"], s["R"], T_eff, bounds)
    sol = env["sol"]
    best = None
    for lnP in np.linspace(math.log(env["P_ph"]), env["lnP_c"], 400):  # number: the envelope's grid (numerics)
        T = math.exp(float(sol.sol(lnP)[0]))
        if matter_at_pressure(math.exp(lnP), T, _composition(math.exp(lnP), bounds))["eta"] < -2:
            best = float(lnP)
    h = 1e-3
    return float((sol.sol(best + h)[0] - sol.sol(best - h)[0]) / (2 * h))


@disk_cache
def cooling_age_myr(M: float, T_eff: float, atmosphere: str = "H", decades: float = 4.0, points: int = 41) -> float:
    """Mestel's cooling age (Myr): t = int C_V dT_c / L along the envelope's L(T_c), from today's L up by `decades`
    (the rest, L ~ T_c^s, in closed form); C_V = (3/2) k N_ions of the carbon core"""
    c = k()
    s = hot_star(M, T_eff, atmosphere)
    C_V = 1.5 * c["k_B"] * M * c["M_sun"] / _ion(S.CARBON)["M"]  # number: the ions' heat capacity 3/2 k per ion (the textbook law)
    lnL = np.linspace(math.log(s["L"]), math.log(s["L"]) + decades * math.log(10), points)
    lnT = np.log([core_temperature(M, T_eff, atmosphere, float(math.exp(x))) for x in lnL])
    f = C_V * np.exp(lnT) / np.exp(lnL)                   # C_V dT_c / L = (C_V T_c / L) d ln T_c
    t = float(np.sum((f[1:] + f[:-1]) / 2 * np.diff(lnT)))
    slope = (lnL[-1] - lnL[-5]) / (lnT[-1] - lnT[-5])
    t += float(f[-1] / (slope - 1))
    return t / JULIAN_YEAR_S / 1e6
