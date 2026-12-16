"""A compact star as a solid of end nuclei squeezed by its own gravity; white dwarfs as the check (run 2713).
Chapter: tests/observer/matter/test_star.py.

The pressure, from counts.
    modes        each place carries the sixteen's two fermion modes (observer.quantum.fermions): a momentum holds two
                 electrons at most (modes_per_momentum)
    the count    on a periodic net of n^3 places the momenta are k = 2 pi m / n; the count with |k| < k_F, two modes
                 each, per place tends to g k_F^3 / (6 pi^2) (net_count, count_density): the Fermi ball, the far view
    energy       the walk's dispersion cos w = cos m cos qx cos qy cos qz (observer.spacetime.net) is w^2 = m^2 + q^2 when m
                 and q are small (walk_energy_error): a momentum p costs sqrt(p^2 c^2 + m^2 c^4)
    the gas      x = p_F / (m c), lambda = hbar / (m c):  n = g x^3 / (6 pi^2 lambda^3),
                 eps = (g m c^2 / (16 pi^2 lambda^3)) [x (2x^2 + 1) sqrt(1 + x^2) - asinh x],  P = n mu - eps,
                 mu = m c^2 sqrt(1 + x^2) (zero temperature: the Gibbs-Duhem identity)
    the lattice  ions of charge Z on a lattice in the electrons' uniform sea: energy per ion C Z^2 e^2 / a, a the
                 Wigner-Seitz radius, C by Ewald's sum (madelung); P_L = eps_L / 3. Shear constants by straining the
                 sum at fixed volume (shear_constants); the angle average (2 c' + 3 c44)/5 the crystal's shear modulus

Gravity with pressure.
    interior_equations   the package's Einstein tensor (observer.spacetime.jacobson) on ds^2 = -e^(2 Phi) dt^2 +
                 dr^2 / (1 - 2m/r) + r^2 dOmega^2 with a perfect fluid T^a_b = diag(-eps, p, p, p) as source, the
                 coupling R_kk = (turn / eta) T_kk = 8 pi T_kk of run 2605 (jacobson; eta the area coefficient 1/4),
                 and nabla_a T^a_r = 0: dm/dr, dPhi/dr, dp/dr. The test checks they are Tolman-Oppenheimer-Volkoff's.
                 Outside the star the metric is the package's clock and ruler (N^2 = 1 - 2M/R, gravity) by Birkhoff.
    the star     the derived equations, lambdified, integrated from the centre to p = 0 (star); the Newtonian
                 balance dp/dr = -rho m / r^2 with the rest-mass density for the white dwarfs' check (newton=True)
    Love number  Hinderer's (2008) y = r H'/H along the same interior, the jump -4 pi R^3 eps_s / M at a surface of
                 nonzero density, k2 and Lambda = (2/3) k2 / C^5 (tidal)
    torsion      Newtonian toroidal modes of a solid ball (Aki and Richards): dW/dr = W/r + T/mu,
                 dT/dr = ((l - 1)(l + 2) mu / r^2 - rho w^2) W - 3T/r, T(R) = 0, on the star's profile (torsion);
                 seen from far by the clock at the surface, f_inf = f sqrt(1 - 2M/R) (an approximation)

Matter.
    white dwarfs   carbon-12 ions (mu_e = A / Z) in the electron gas; the lattice optional
    the end star   end nuclei (observer.nuclei.end_of_table: Z = 146, N = 240) in the electron gas with the body-centred
                   lattice, up to contact (the nuclei's spheres touching, end_of_table.crystal_density); past
                   contact the count forbids two end nuclei to share roots (fusing needs 2N = 480 > 240 roots): the
                   package's answer is a hard core, the energy density held at contact for every higher pressure
    stability      end_capture: the lowest electron chemical potential at which the end nucleus with Z - Z'
                   electrons captured becomes a held nuclide (Z', N') of the chart plus A - A' free neutrons;
                   drip_mu_e: where the equilibrium nucleus of the chart (least Gibbs energy a nucleon,
                   (M c^2 + Z mu_e)/A over every held nuclide) costs more than a free neutron

Borrowed (in config: law_perfect_fluid_source, law_tidal_love_number, law_toroidal_modes): the perfect-fluid source T^a_b =
diag(-eps, p, p, p), the far view of a crowd of counts at rest; Hinderer's tidal equation and k2 formula; the
Newtonian toroidal equation and the surface-clock reading of its frequency. Measured values: CODATA (data.codata),
the IAU's GM and radius of the sun (data.gwtc), IAEA (through end_of_table and chart).
"""
from __future__ import annotations

import functools
import itertools
import math
from collections.abc import Mapping
from fractions import Fraction

import mpmath
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq, minimize_scalar
from scipy.special import erfc

from physics.math import alphabet
from physics.cache import disk_cache, freeze
from physics.data import codata, gwtc, iaea
from physics.observer.nuclei import chart as C
from physics.observer.nuclei import end_of_table as EOT
from physics.observer.quantum import fermions
from physics.observer.spacetime import horizons
from physics.observer.spacetime import net as spacetime_net

BORROWED_LAWS: tuple[str, ...] = ("law_perfect_fluid_source", "law_tidal_love_number", "law_toroidal_modes")

CARBON = (6, 6)                      # the white dwarfs' ion: carbon-12 (Z, N)
GRID_POINTS = 600                    # the equation of state's table (and the uniform sphere's radii)
PROFILE_POINTS = 4000                # a star's profile
X_GRID_LOW, X_GRID_HIGH = 1e-5, 1e4  # p_F / (m c) over the table


# ================================================================================================ constants

@functools.lru_cache(maxsize=1)
def si() -> Mapping[str, float]:
    """CODATA and the IAU's sun, SI."""
    v = lambda q: codata.value(q)[0]
    G = v("Newtonian constant of gravitation")
    return freeze({"hbar": v("reduced Planck constant"), "c": v("speed of light in vacuum"), "G": G,
                   "m_e": v("electron mass"), "m_u": v("atomic mass constant"), "m_p": v("proton mass"),
                   "m_n": v("neutron mass"), "alpha": v("fine-structure constant"), "MeV": v("electron volt") * 1e6,
                   "M_sun": gwtc.gw("sun", "GM_nominal")[0] / G, "R_sun": gwtc.gw("sun", "R_nominal")[0]})


# ================================================================================================ the count

def modes_per_momentum() -> int:
    """The sixteen's fermion modes a place (observer.quantum.fermions.place_modes), checked to be fermion modes: each squares
    to zero, the two anticommute, and a a^dagger + a^dagger a is the same for both."""
    modes = fermions.place_modes()
    eye = np.eye(modes[0].shape[0])
    for a in modes:
        assert np.allclose(a @ a, 0)
    a, b = modes
    assert np.allclose(a @ b + b @ a, 0) and np.allclose(a @ b.conj().T + b.conj().T @ a, 0)
    anti = [x @ x.conj().T + x.conj().T @ x for x in modes]
    assert np.allclose(anti[0], anti[1]) and np.allclose(anti[0] @ anti[0], anti[0]) and not np.allclose(anti[0], 0 * eye)
    return len(modes)


def net_count(n: int, kF: float) -> float:
    """Modes with |k| < kF among the n^3 momenta 2 pi m / n of a periodic net, per place (k in units of 1/spacing)."""
    m = alphabet.turn() * (np.arange(n) - n // 2) / n
    k2 = m[:, None, None] ** 2 + m[None, :, None] ** 2 + m[None, None, :] ** 2
    return modes_per_momentum() * float((k2 < kF * kF).sum()) / n ** 3


def count_density(kF: float) -> float:
    """The far view: g (4 pi kF^3 / 3) / (2 pi)^3 = g kF^3 / (6 pi^2) per unit volume."""
    return modes_per_momentum() * kF ** 3 / (6 * alphabet.half_turn() ** 2)


def walk_energy_error(s: float) -> float:
    """|w - sqrt(m^2 + q^2)| / w for the walk's dispersion at mass angle m = s and momentum q = s (1/2, 1/4, 1/4),
    read through observer.spacetime.net's own formula on a box whose grid holds that q."""
    q = s * np.array([2.0, 1.0, 1.0]) / 4
    m = s
    w = float(np.arccos(math.cos(m) * np.prod(np.cos(q))))
    return abs(w - math.sqrt(m * m + float(q @ q))) / w


def _walk_dispersion_is_the_nets() -> bool:
    """the formula above is observer.spacetime.net's: compared on a small box at its own momenta"""
    box = spacetime_net.box(8)
    m = 0.5
    full_turn = alphabet.turn()
    q = full_turn * np.fft.fftfreq(8)
    qh = full_turn * np.fft.rfftfreq(8)
    w = np.arccos(math.cos(m) * np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]) - m
    return bool(np.allclose(box.dispersion(m), w))


# ================================================================================================ the gas

def electron_gas(x: float, mass: float | None = None) -> dict[str, float]:
    """The degenerate gas of a fermion of mass `mass` (the electron by default) at x = p_F / (m c), SI:
    n (1/m^3), eps (J/m^3, rest energy included), P (Pa), mu (J, rest energy included)."""
    k = si()
    m = k["m_e"] if mass is None else mass
    lam = k["hbar"] / (m * k["c"])
    g = modes_per_momentum()
    pi = alphabet.half_turn()
    mc2 = m * k["c"] ** 2
    s = math.sqrt(1 + x * x)
    n = g * x ** 3 / (6 * pi ** 2 * lam ** 3)
    eps = g * mc2 / ((4 * pi) ** 2 * lam ** 3) * (x * (2 * x * x + 1) * s - math.asinh(x))
    mu = mc2 * s
    # P = n mu - eps (Gibbs-Duhem at zero temperature), summed as (g mc^2 / (6 pi^2 lambda^3)) int_0^x t^4 / sqrt(1 + t^2)
    # dt so the slow gas keeps its digits (n mu and eps cancel to x^5 there)
    P = g * mc2 / (6 * pi ** 2 * lam ** 3) * quad(lambda t: t ** 4 / math.sqrt(1 + t * t), 0, x, epsabs=0,
                                                  epsrel=1e-13)[0]
    return {"n": n, "eps": eps, "P": P, "mu": mu, "x": x}


def electron_gas_by_quadrature(x: float, mass: float | None = None) -> dict[str, float]:
    """n and eps by summing the count over the Fermi ball: (g / 2 pi^2) int_0^kF k^2 (1, E(k)) dk."""
    k = si()
    m = k["m_e"] if mass is None else mass
    lam = k["hbar"] / (m * k["c"])
    g = modes_per_momentum()
    pi = alphabet.half_turn()
    mc2 = m * k["c"] ** 2
    pre = g / (2 * pi ** 2 * lam ** 3)
    n = pre * quad(lambda t: t * t, 0, x, epsabs=0, epsrel=1e-13)[0]
    eps = pre * mc2 * quad(lambda t: t * t * math.sqrt(1 + t * t), 0, x, epsabs=0, epsrel=1e-13)[0]
    return {"n": n, "eps": eps}


# ================================================================================================ the lattice

def _primitive(kind: str) -> np.ndarray:
    """primitive vectors (rows) of the cubic lattice of side 1: body-centred or face-centred"""
    if kind == "bcc":
        return np.array([[-1, 1, 1], [1, -1, 1], [1, 1, -1]], dtype=float) / 2
    if kind == "fcc":
        return np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], dtype=float) / 2
    raise ValueError(kind)


def _ewald(vectors: np.ndarray, shells: int = 7) -> float:
    """Ewald's energy per ion of unit point charges on the lattice spanned by `vectors`, in a uniform neutralising sea:
    (1/2) sum' erfc(sqrt(eta) R)/R + (2 pi / V) sum' exp(-G^2 / 4 eta) / G^2 - sqrt(eta / pi) - pi / (2 eta V)."""
    pi = alphabet.half_turn()
    V = abs(float(np.linalg.det(vectors)))
    recip = alphabet.turn() * np.linalg.inv(vectors).T
    eta = pi / np.cbrt(V) ** 2
    idx = np.array([p for p in itertools.product(range(-shells, shells + 1), repeat=3) if any(p)], dtype=float)
    R = np.linalg.norm(idx @ vectors, axis=1)
    G = np.linalg.norm(idx @ recip, axis=1)
    real = 0.5 * float(np.sum(erfc(math.sqrt(eta) * R) / R))
    rec = alphabet.turn() / V * float(np.sum(np.exp(-G ** 2 / (4 * eta)) / G ** 2))
    return real + rec - math.sqrt(eta / pi) - pi / (2 * eta * V)


def _ws_radius(vectors: np.ndarray) -> float:
    return float(np.cbrt(3 * abs(float(np.linalg.det(vectors))) / (4 * alphabet.half_turn())))


@disk_cache
def madelung(kind: str = "bcc") -> float:
    """C in E / ion = C Z^2 e^2 / a: Ewald's energy times the Wigner-Seitz radius."""
    v = _primitive(kind)
    return _ewald(v) * _ws_radius(v)


@disk_cache
def shear_constants(kind: str = "bcc", h: float = 1e-3) -> Mapping[str, float]:
    """c44 and c' = (c11 - c12)/2 in n Z^2 e^2 / a, from the energy of the lattice strained at fixed volume:
    W = 2 c s^2 per volume for F = exp([[0, s, 0], [s, 0, 0], [0, 0, 0]]) (c44) and exp(diag(s, -s, 0)) (c');
    mu_eff = (2 c' + 3 c44)/5, the angle average (Voigt) of the cubic crystal's shear."""
    v = _primitive(kind)
    a = _ws_radius(v)
    E0 = _ewald(v)

    def second(F) -> float:
        e = [_ewald(v @ F(t).T) for t in (-h, h)]
        return (e[0] + e[1] - 2 * E0) / h ** 2                      # d^2 E / ds^2 per ion, unit charges

    shear = lambda t: np.array([[math.cosh(t), math.sinh(t), 0], [math.sinh(t), math.cosh(t), 0], [0, 0, 1]])
    stretch = lambda t: np.diag([math.exp(t), math.exp(-t), 1.0])
    # W = (n d^2E/ds^2 / 2) s^2 = 2 c s^2  =>  c = n E'' / 4;  in units n Z^2 e^2 / a:  c = E'' a / 4
    c44 = second(shear) * a / 4
    cp = second(stretch) * a / 4
    return freeze({"c44": c44, "c_prime": cp, "mu_eff": (2 * cp + 3 * c44) / 5})


# ================================================================================================ matter

def _nuclear_mass(Z: int, N: int) -> float:
    """M c^2 of the nucleus (J): Z m_p + N m_n less its binding (the IAEA's measured where it has one, else the
    chart's)."""
    k = si()
    try:
        B = iaea.binding(Z, N)
    except KeyError:
        B = C.binding(Z, N)
    return (Z * k["m_p"] + N * k["m_n"]) * k["c"] ** 2 - B * k["MeV"]


def matter(x: float, Z: int, N: int, lattice: str | None = "bcc") -> dict[str, float]:
    """Ions (Z, N) in the electron gas at x = p_F / (m_e c): n_e, n_N, eps (J/m^3, all rest energy), P (Pa),
    rho_rest (kg/m^3: the ions' and electrons' rest masses), a (the Wigner-Seitz radius, m)."""
    k = si()
    e = electron_gas(x)
    nN = e["n"] / Z
    a = float(np.cbrt(3 / (4 * alphabet.half_turn() * nN)))
    eL = 0.0 if lattice is None else nN * madelung(lattice) * Z * Z * k["alpha"] * k["hbar"] * k["c"] / a
    rest = nN * _nuclear_mass(Z, N) / k["c"] ** 2 + e["n"] * k["m_e"]
    eps = nN * _nuclear_mass(Z, N) + e["eps"] + eL
    return {"n_e": e["n"], "n_N": nN, "eps": eps, "P": e["P"] + eL / 3, "rho_rest": rest, "a": a,
            "mu_e": e["mu"], "x": x}


class EquationOfState:
    """eps(P), rho_rest(P) and d eps / dP from a table over x; above P_core (if given) the energy density is held at
    its value there (the hard core)."""

    __frozen__ = True

    def __init__(self, Z: int, N: int, lattice: str | None, x_core: float | None = None):
        xs = np.logspace(math.log10(X_GRID_LOW), math.log10(X_GRID_HIGH if x_core is None else x_core), GRID_POINTS)
        rows = [matter(float(x), Z, N, lattice) for x in xs]
        P = np.array([r["P"] for r in rows])
        keep = P > 0
        keep &= np.concatenate([[True], np.diff(P) > 0])
        self.rows = freeze(tuple(r for r, k_ in zip(rows, keep) if k_))
        self.P = freeze(P[keep])
        self.eps = freeze(np.array([r["eps"] for r in self.rows]))
        self.rho = freeze(np.array([r["rho_rest"] for r in self.rows]))
        self._eps = PchipInterpolator(np.log(self.P), np.log(self.eps))
        self._deps = self._eps.derivative()
        self._rho = PchipInterpolator(np.log(self.P), np.log(self.rho))
        self._x = PchipInterpolator(np.log(self.P), np.log([r["x"] for r in self.rows]))
        self.P_min, self.P_core = float(self.P[0]), (float(self.P[-1]) if x_core is not None else None)
        self.Z, self.N, self.lattice = Z, N, lattice

    def __setattr__(self, name: str, value) -> None:
        if hasattr(self, "lattice"):
            raise AttributeError("EquationOfState is immutable")
        object.__setattr__(self, name, value)

    def __delattr__(self, name: str) -> None:
        raise AttributeError("EquationOfState is immutable")

    def eps_of(self, P: float) -> float:
        if self.P_core is not None and P >= self.P_core:
            return float(self.eps[-1])
        return float(np.exp(self._eps(math.log(max(P, self.P_min)))))

    def rho_of(self, P: float) -> float:
        if self.P_core is not None and P >= self.P_core:
            return float(self.rho[-1])
        return float(np.exp(self._rho(math.log(max(P, self.P_min)))))

    def deps_dP(self, P: float) -> float:
        if (self.P_core is not None and P >= self.P_core) or P <= self.P_min:
            return 0.0 if P > self.P_min else float(self.eps[0] / self.P[0])
        lp = math.log(P)
        return self.eps_of(P) / P * float(self._deps(lp))

    def x_of(self, P: float) -> float:
        P = min(P, self.P_core) if self.P_core is not None else P
        return float(np.exp(self._x(math.log(max(P, self.P_min)))))


# ================================================================================================ gravity with pressure

@functools.lru_cache(maxsize=1)
def interior_equations() -> Mapping:
    """dm/dr, dPhi/dr, dp/dr of a static ball of perfect fluid from the package's Einstein tensor (G = c = 1)."""
    import sympy as sp
    from physics.observer.spacetime import jacobson
    t, r, th, ph = sp.symbols("t r theta phi", positive=True)
    m_, p_, e_ = sp.symbols("m p epsilon", positive=True)
    Phi, M, P, E = (sp.Function(s)(r) for s in ("Phi", "m", "P", "E"))
    g = sp.diag(-sp.exp(2 * Phi), 1 / (1 - 2 * M / r), r ** 2, r ** 2 * sp.sin(th) ** 2)
    x = (t, r, th, ph)
    G = jacobson.einstein_tensor(g, x)
    gi = sp.diag(*[1 / g[a, a] for a in range(4)])
    mixed = lambda a: sp.simplify(gi[a, a] * G[a, a])               # G^a_a (diagonal)
    kappa = alphabet.turn_exact() / sp.nsimplify(horizons.area_coefficient(Fraction(1)))   # 8 pi
    sol_m = sp.solve(sp.Eq(mixed(0), -kappa * E), sp.diff(M, r))[0]
    sol_phi = sp.solve(sp.Eq(mixed(1), kappa * P), sp.diff(Phi, r))[0]
    # nabla_a T^a_r = 0 with T^a_b = diag(-E, P, P, P)
    Gam = jacobson.christoffel(g, x)
    T = sp.diag(-E, P, P, P)
    cons = sp.diff(T[1, 1], r) + sum(Gam[a][a][1] * T[1, 1] for a in range(4)) \
        - sum(Gam[b][a][1] * T[a, b] for a in range(4) for b in range(4))
    sol_p = sp.solve(sp.Eq(cons, 0), sp.diff(P, r))[0]
    sub = {M: m_, P: p_, E: e_}
    dphi = sp.simplify(sol_phi.subs(sub))
    dp = sp.simplify(sol_p.subs(sp.diff(Phi, r), sol_phi).subs(sub))
    return freeze({"symbols": (r, m_, p_, e_), "dm_dr": sp.simplify(sol_m.subs(sub)), "dPhi_dr": dphi, "dp_dr": dp,
                   "kappa": kappa})


@functools.lru_cache(maxsize=1)
def _rhs():
    import sympy as sp
    eq = interior_equations()
    args = eq["symbols"]
    return (sp.lambdify(args, eq["dm_dr"], "math"), sp.lambdify(args, eq["dPhi_dr"], "math"),
            sp.lambdify(args, eq["dp_dr"], "math"))


def _geo() -> tuple[float, float]:
    """(J/m^3 or Pa -> 1/m^2, kg -> m)"""
    k = si()
    return k["G"] / k["c"] ** 4, k["G"] / k["c"] ** 2


def star(eos: EquationOfState, P_c: float, newton: bool = False, love: bool = False,
         profile: bool = False, rtol: float = 1e-9) -> dict:
    """Integrate the interior from the centre (pressure P_c, Pa) to p = 0. Returns M (suns), R (km), C = M/R
    (geometric), and with love=True y(R) with the surface jump; with profile=True the arrays r (m), P, eps, rho,
    m (m), Phi'. newton=True: dp/dr = -rho m / r^2, dm/dr = 4 pi r^2 rho with the rest-mass density."""
    k = si()
    to_geo, kg_to_m = _geo()
    dm, dphi, dp = _rhs()
    pi = alphabet.half_turn()
    rho_geo = lambda P: eos.rho_of(P) * k["c"] ** 2 * to_geo
    eps_geo = lambda P: eos.eps_of(P) * to_geo
    p_stop = eos.P_min * to_geo * (1 + 1e-4)

    def f(r, s):
        m, p = s[0], s[1]
        p_si = p / to_geo
        if newton:
            e = rho_geo(p_si)
            out = [4 * pi * r * r * e, -e * m / (r * r), 0.0]
        else:
            e = eps_geo(p_si)
            out = [dm(r, m, p, e), dp(r, m, p, e), dphi(r, m, p, e)]
        if love:
            y = s[3]
            el = 1 / (1 - 2 * m / r)
            nu = 2 * out[2]
            de = eos.deps_dP(p_si)                      # dimensionless: d eps / dP
            Q = 4 * pi * el * (5 * e + 9 * p + (e + p) * de) - 6 * el / (r * r) - nu * nu
            out.append((-y * y - y * el * (1 + 4 * pi * r * r * (p - e)) - r * r * Q) / r)
        return out

    stop = lambda r, s: s[1] - p_stop
    stop.terminal, stop.direction = True, -1
    p0 = P_c * to_geo
    e0 = (rho_geo if newton else eps_geo)(P_c)
    r0 = 1e-6 * math.sqrt(1 / max(e0, 1e-300))
    s0 = [4 * pi * r0 ** 3 * e0 / 3, p0, 0.0] + ([2.0] if love else [])
    atol = [s0[0] * 1e-6, p_stop * 1e-3, 1e-12] + ([1e-10] if love else [])
    sol = solve_ivp(f, (r0, 1e13), s0, events=stop, rtol=rtol, atol=atol, dense_output=profile, method="LSODA")
    if not sol.t_events[0].size:
        raise ValueError("the pressure never fell to the table's floor")
    R = float(sol.t_events[0][0])
    sR = sol.y_events[0][0]
    M = float(sR[0])
    out = {"M": M / (k["G"] * k["M_sun"] / k["c"] ** 2), "R": R * 1e-3, "C": M / R, "P_c": P_c}
    if love:                                                # the surface's density: y drops by 4 pi R^3 eps_s / M
        out["y"] = float(sR[3]) - 4 * pi * R ** 3 * eos.eps_of(eos.P_min) * to_geo / M
    if profile:
        rr = np.linspace(r0, R, PROFILE_POINTS)
        Y = sol.sol(rr)
        out["profile"] = {"r": rr, "m": Y[0], "P": Y[1] / to_geo,
                          "eps": np.array([eos.eps_of(float(p) / to_geo) for p in Y[1]]),
                          "rho": np.array([eos.rho_of(float(p) / to_geo) for p in Y[1]])}
    return out


def love_k2(C_: float, y: float) -> float:
    """Hinderer's k2 (ApJ 677, 1216, 2008, with its erratum) from the compactness C and y = R H'/H at the surface."""
    c = C_
    log = mpmath.log if isinstance(c, mpmath.mpf) else math.log      # its terms cancel to C^5: small C needs digits
    num = 8 * c ** 5 / 5 * (1 - 2 * c) ** 2 * (2 + 2 * c * (y - 1) - y)
    den = (2 * c * (6 - 3 * y + 3 * c * (5 * y - 8))
           + 4 * c ** 3 * (13 - 11 * y + c * (3 * y - 2) + 2 * c * c * (1 + y))  # number: Hinderer's k2 coefficients
           + 3 * (1 - 2 * c) ** 2 * (2 - y + 2 * c * (y - 1)) * log(1 - 2 * c))
    return num / den


class _Uniform:
    """a ball of one energy density (the check of the Love number): eps fixed, d eps/dP = 0, a surface jump"""

    def __init__(self, eps: float):
        self._e = eps
        self.P_min = eps * 1e-14
        self.P_core = None

    def eps_of(self, P):
        return self._e

    rho_of = lambda self, P: self._e / si()["c"] ** 2

    def deps_dP(self, P):
        return 0.0


def uniform_ball_y(C_target: float) -> dict:
    """y = R H'/H at the surface (the jump included) and the compactness of a uniform ball of the end crystal's density
    whose central pressure gives C_target (Newton: P_c / eps = C / 2). The Newtonian homogeneous body has y = -1,
    k2 = (2 - y) / (2 (y + 3)) = 3/4."""
    eps = EOT.crystal_density(EOT.end()["A_max"]) * si()["c"] ** 2
    s = star(_Uniform(eps), C_target / 2 * eps, love=True)
    return {"y": s["y"], "C": s["C"]}


# ================================================================================================ white dwarfs

@disk_cache
def white_dwarf_eos(lattice: str | None = None) -> EquationOfState:
    return EquationOfState(*CARBON, lattice)


@disk_cache
def _white_dwarf_limit(newton: bool = True) -> Mapping:
    eos = white_dwarf_eos()
    mu_e = sum(CARBON) / CARBON[0]
    if newton:
        return freeze({"M_max": star(eos, float(eos.P[-1]), newton=True)["M"], "mu_e": mu_e})
    lp = np.log(eos.P)
    res = minimize_scalar(lambda q: -star(eos, math.exp(q))["M"], bounds=(lp[len(lp) // 2], lp[-1]), method="bounded",
                          options={"xatol": 1e-4})
    return freeze({"M_max": -res.fun, "mu_e": mu_e, "P_c": math.exp(res.x)})


def white_dwarf_limit(newton: bool = True) -> dict:
    """The largest carbon white dwarf: Newtonian, the mass at the top of the table (it grows to the limit);
    with the interior equation, the maximum over central pressures."""
    return dict(_white_dwarf_limit(newton))


def _radius_at_mass(eos: EquationOfState, M_target: float, newton: bool, scan_points: int = 40) -> dict:
    """the star of mass M_target on the stable branch: the first crossing of M(P_c) = M_target up the table"""
    lp = np.log(eos.P)
    qs = np.linspace(lp[len(lp) // 4], lp[-1], scan_points)
    Ms = [star(eos, math.exp(q), newton=newton)["M"] for q in qs]
    i = next(i for i in range(scan_points - 1) if (Ms[i] - M_target) * (Ms[i + 1] - M_target) <= 0)
    q = brentq(lambda q: star(eos, math.exp(q), newton=newton)["M"] - M_target, qs[i], qs[i + 1], xtol=1e-7)
    return star(eos, math.exp(q), newton=newton)


@disk_cache
def white_dwarf_radius(M: float) -> Mapping:
    """The carbon white dwarf of mass M (suns) on the interior equation: radius in solar radii without and with the
    body-centred lattice."""
    R_sun = si()["R_sun"] * 1e-3
    a = _radius_at_mass(white_dwarf_eos(None), M, False)
    b = _radius_at_mass(white_dwarf_eos("bcc"), M, False)
    return freeze({"R_sun": a["R"] / R_sun, "R_sun_lattice": b["R"] / R_sun})


# ================================================================================================ the end star

def _end() -> tuple[int, int]:
    return EOT.end()["last"]


def contact_x(Z: int | None = None, N: int | None = None, packing: float | None = None) -> float:
    """x = p_F / (m_e c) of the electrons when the end nuclei's spheres touch on the body-centred lattice."""
    if Z is None:
        Z, N = _end()
    A = Z + N
    pack = EOT.BCC_PACKING if packing is None else packing
    R = EOT.nuclear_radius(A) * 1e-15
    nN = pack / (4 * alphabet.half_turn() * R ** 3 / 3)
    n_e = Z * nN
    k = si()
    lam = k["hbar"] / (k["m_e"] * k["c"])
    return float(np.cbrt(6 * alphabet.half_turn() ** 2 * n_e / modes_per_momentum())) * lam


@disk_cache
def end_eos(hard_core: bool = True) -> EquationOfState:
    Z, N = _end()
    return EquationOfState(Z, N, "bcc", contact_x(Z, N) if hard_core else None)


@disk_cache
def end_star(M: float) -> Mapping:
    """The star of end nuclei of mass M suns: R (km), the hard core's radius (km), its central x and mu_e (MeV)."""
    eos = end_eos()
    best = end_star_max()
    lp_lo = math.log(eos.P_core) - 8
    f = lambda q: star(eos, math.exp(q))["M"] - M
    q = brentq(f, lp_lo, math.log(best["P_c"]), xtol=1e-7)
    s = star(eos, math.exp(q), profile=True)
    pr = s["profile"]
    core = pr["r"][pr["P"] >= eos.P_core]
    s["core_radius_km"] = float(core[-1]) * 1e-3 if core.size else 0.0
    s.pop("profile")
    return freeze(s)


def end_star_radius(M: float) -> float:
    return end_star(M)["R"]


@disk_cache
def end_star_max() -> Mapping:
    """The largest mass of the star of end nuclei over central pressures (the hard core: it grows until 2M/R nears
    8/9)."""
    eos = end_eos()
    lp0 = math.log(eos.P_core)
    res = minimize_scalar(lambda q: -star(eos, math.exp(q), rtol=1e-8)["M"], bounds=(lp0, lp0 + math.log(1e8)), method="bounded",
                          options={"xatol": 1e-4})
    s = star(eos, math.exp(res.x))
    return freeze({"M_max": s["M"], "R": s["R"], "C": s["C"], "P_c": math.exp(res.x)})


@disk_cache
def end_star_electrons_only() -> Mapping:
    """The largest star of end nuclei held by the electrons and the lattice alone (no hard core)."""
    eos = end_eos(hard_core=False)
    lp = np.log(eos.P)
    res = minimize_scalar(lambda q: -star(eos, math.exp(q))["M"], bounds=(lp[len(lp) // 3], lp[-1]), method="bounded",
                          options={"xatol": 1e-4})
    return freeze({"M_max": -res.fun, "P_c": math.exp(res.x), "x_c": eos.x_of(math.exp(res.x))})


@disk_cache
def end_star_centre(M: float) -> Mapping:
    """mu_e (MeV, rest energy included) and x at the centre of the end star of mass M (frozen at contact in the
    core)."""
    eos = end_eos()
    x = eos.x_of(end_star(M)["P_c"])
    return freeze({"x": x, "mu_e": electron_gas(x)["mu"] / si()["MeV"]})


@disk_cache
def end_star_tidal(M: float) -> Mapping:
    eos = end_eos()
    s = star(eos, end_star(M)["P_c"], love=True)
    k2 = love_k2(s["C"], s["y"])
    return freeze({"k2": k2, "C": s["C"], "y": s["y"], "Lambda": 2 * k2 / (3 * s["C"] ** 5), "R": s["R"]})


# ================================================================================================ torsion

def _toroidal_shoot(r, mu, rho, l: int, w: float) -> float:
    """T at the surface for the toroidal equation started regular at the centre (W ~ r^l): its zeros are modes."""
    L2 = (l - 1) * (l + 2)
    mu_f = lambda x: float(np.interp(x, r, mu))
    rho_f = lambda x: float(np.interp(x, r, rho))

    def f(x, s):
        W, T = s
        m = mu_f(x)
        return [W / x + T / m, (L2 * m / (x * x) - rho_f(x) * w * w) * W - 3 * T / x]

    x0 = r[0]
    W0 = x0 ** l
    T0 = mu_f(x0) * (l - 1) * x0 ** (l - 1)                        # T = mu r (W/r)' for W = r^l
    sol = solve_ivp(f, (x0, r[-1]), [W0, T0], rtol=1e-9, atol=1e-40, method="LSODA")
    return float(sol.y[1][-1] / max(abs(sol.y[0]).max(), 1e-300))


def _lowest_mode(r, mu, rho, l: int, w_lo: float, w_hi: float, scan_points: int = 48) -> float:
    ws = np.linspace(w_lo, w_hi, scan_points)
    vals = [_toroidal_shoot(r, mu, rho, l, w) for w in ws]
    for i in range(len(ws) - 1):
        if vals[i] == 0 or vals[i] * vals[i + 1] < 0:
            return brentq(lambda w: _toroidal_shoot(r, mu, rho, l, w), ws[i], ws[i + 1], xtol=1e-10 * w_hi)
    raise ValueError("no mode in the window")


@disk_cache
def uniform_sphere_torsion(l: int = 2) -> float:
    """k R = w R / v_s of the lowest toroidal mode of a uniform solid sphere (R = 1, mu = rho = 1)."""
    r = np.linspace(1e-4, 1.0, GRID_POINTS)
    one = np.ones_like(r)
    return _lowest_mode(r, one, one, l, 0.5, 6.0)


@disk_cache
def end_star_torsion(M: float, l: int = 2) -> Mapping:
    """The fundamental torsional mode of the whole-solid star of end nuclei of mass M: Newtonian on its profile, the
    shear modulus mu = mu_eff n_N Z^2 e^2 / a (Ewald's angle average), the density eps / c^2; f_local and
    f_inf = f_local sqrt(1 - 2M/R)."""
    k = si()
    eos = end_eos()
    Z, N = _end()
    s = star(eos, end_star(M)["P_c"], profile=True)
    pr = s["profile"]
    ok = pr["P"] > eos.P_min * (1 + 1e-2)
    r = pr["r"][ok]
    rho = pr["eps"][ok] / k["c"] ** 2
    lam = k["hbar"] / (k["m_e"] * k["c"])
    xs = np.array([eos.x_of(float(p)) for p in pr["P"][ok]])
    nN = modes_per_momentum() * xs ** 3 / (6 * alphabet.half_turn() ** 2 * lam ** 3) / Z      # electron_gas's n / Z
    a = np.cbrt(3 / (4 * alphabet.half_turn() * nN))
    mu = shear_constants("bcc")["mu_eff"] * nN * Z * Z * k["alpha"] * k["hbar"] * k["c"] / a
    v_s = math.sqrt(float(mu[0] / rho[0]))
    R = float(r[-1])
    w = _lowest_mode(r, mu, rho, l, v_s / R / 5, 8 * v_s / R)
    f = w / alphabet.turn()
    return freeze({"f_local": f, "f_inf": f * math.sqrt(1 - 2 * s["C"]), "v_s_centre": v_s, "R_km": R * 1e-3})


# ================================================================================================ stability

def _M(Z: int, N: int) -> float:
    """the chart's nuclear mass M c^2 in MeV (Z m_p + N m_n less the chart's binding)"""
    k = si()
    return (Z * k["m_p"] + N * k["m_n"]) * k["c"] ** 2 / k["MeV"] - C.binding(Z, N)


@disk_cache
def _end_capture() -> Mapping:
    k = si()
    m_n = k["m_n"] * k["c"] ** 2 / k["MeV"]
    Z, N = _end()
    MZ = _M(Z, N)
    best = None
    cap = EOT.count_capacity()
    for z, n in EOT._held_set():
        if z < Z and z + n <= Z + N and n <= cap:
            mu = (_M(z, n) + (Z + N - z - n) * m_n - MZ) / (Z - z)
            if best is None or mu < best[0]:
                best = (mu, (z, n))
    mu, into = best
    return freeze({"mu_e": mu, "into": into, "neutrons": Z + N - sum(into)})


def end_capture() -> dict:
    """The lowest mu_e (MeV, rest energy included) at which the end nucleus (Z, N) with Z - Z' electrons captured
    becomes a held nuclide (Z', N') plus A - A' free neutrons: min over held (Z' < Z, A' <= A) of
    [M(Z', N') + (A - A') m_n - M(Z, N)] / (Z - Z')."""
    return dict(_end_capture())


@disk_cache
def _held_arrays() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    held = sorted(EOT._held_set())
    Zs = np.array([z for z, _n in held])
    Ns = np.array([n for _z, n in held])
    Ms = np.array([_M(z, n) for z, n in held])
    return freeze((Zs, Ns, Ms))


def equilibrium(mu_e: float) -> dict:
    """The chart's equilibrium nucleus in an electron sea of chemical potential mu_e (MeV): least Gibbs energy a
    nucleon g = (M c^2 + Z mu_e) / A over every held nuclide (the lattice left out), and whether a free neutron is
    cheaper (g > m_n c^2: neutron drip)."""
    Zs, Ns, Ms = _held_arrays()
    g = (Ms + Zs * mu_e) / (Zs + Ns)
    i = int(np.argmin(g))
    k = si()
    return {"nucleus": (int(Zs[i]), int(Ns[i])), "g": float(g[i]),
            "drips": float(g[i]) > k["m_n"] * k["c"] ** 2 / k["MeV"]}


def _mev(kg: float) -> float:
    return kg * si()["c"] ** 2 / si()["MeV"]


@disk_cache
def drip_mu_e() -> float:
    """The mu_e (MeV) where the chart's equilibrium nucleus first costs more than a free neutron (searched from the
    electron's rest energy up)."""
    return brentq(lambda mu: equilibrium(mu)["g"] - _mev(si()["m_n"]), _mev(si()["m_e"]), 1e3, xtol=1e-6)


def end_is_ever_equilibrium(points: int = 400) -> list[float]:
    """the mu_e (MeV) on a grid from the electron's rest energy to the drip where the end nucleus is the chart's
    equilibrium nucleus"""
    end = _end()
    return [float(mu) for mu in np.linspace(_mev(si()["m_e"]), drip_mu_e(), points)
            if equilibrium(float(mu))["nucleus"] == end]


if __name__ == "__main__":
    from physics.data import hst, nicer
    print("walk dispersion is the net's:", _walk_dispersion_is_the_nets(), flush=True)
    print("madelung bcc, fcc", madelung("bcc"), madelung("fcc"), "shear", shear_constants("bcc"), flush=True)
    print("white dwarfs: Newton", white_dwarf_limit(True), "interior equation", white_dwarf_limit(False), flush=True)
    print("Sirius B", white_dwarf_radius(hst.hst("Sirius B", "mass")[0]), flush=True)
    m = matter(contact_x(), *_end())
    print("at contact: mu_e", m["mu_e"] / si()["MeV"], "MeV; P", m["P"], "Pa; P/eps", m["P"] / m["eps"], flush=True)
    print("electrons only", end_star_electrons_only(), "; largest", end_star_max(), flush=True)
    for a in nicer.analyses():
        M = nicer.nicer(a, "mass")[0]
        print(a, M, end_star(M), flush=True)
    reference = 1.4                                       # number: GW170817's reference star of 1.4 suns
    print("tidal", end_star_tidal(reference), "torsion", end_star_torsion(reference), flush=True)
    print("capture", end_capture(), "drip mu_e", drip_mu_e(), flush=True)
