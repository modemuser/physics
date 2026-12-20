"""Each atom's own field with exact exchange: the fermion sign, orbital by orbital (Hartree-Fock; run 2340).

For electrons of one spin the amplitude is a determinant (the package's found law pauli_antisymmetry), and its energy
carries minus the exchange integral of every pair; an electron's own exchange term cancels its own Hartree term
exactly, so nothing of an electron acts on itself (unlike observer.atoms.field.self_consistent's local exchange). Spin by spin, each subshell
averaged over m (the spherical ensemble), each radial function P_a = r R_a expanded in even-tempered r^(l+1) e^(-z r):

    E = sum_a q_a <a|h|a> + (1/2) integral rho V_H
        - (1/2) sum_s sum_ab q_as q_bs sum_k (l_a k l_b; 0 0 0)^2 G^k(a, b),

h = -(1/2) d^2/dr^2 + l(l+1)/(2 r^2) - Z/r. Each (l, spin) has one Fock operator h + J - K_s; its lowest states are
the occupied subshells (n - l - 1 counts them). Inside a partly filled subshell of l > 0 the same-spin pairs take
Slater's average over pairs of distinct spin-orbitals (no electron meets itself). A configuration is {subshell: (up, down)} as in observer.atoms.field.self_consistent.
Standard physics used: the central field averaged over m, nonrelativistic, no correlation. Hartree atomic units.
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any

import numpy as np

from physics.math import alphabet
from physics.cache import disk_cache
from physics.observer.atoms.field.self_consistent import HARTREE_EV, hund, parse  # noqa: F401  (re-exported for callers)
from physics.observer.atoms.field.grid import RadialGrid


@lru_cache(maxsize=None)
def three_j_squared(l1: int, k: int, l2: int) -> float:
    """(l1 k l2; 0 0 0)^2."""
    J = l1 + k + l2
    if J % 2 or k < abs(l1 - l2) or k > l1 + l2:
        return 0.0
    g = J // 2
    f = math.factorial
    v = (f(J - 2 * l1) * f(J - 2 * k) * f(J - 2 * l2) / f(J + 1)) * (
        f(g) / (f(g - l1) * f(g - k) * f(g - l2))) ** 2
    return float(v)


class Basis:
    def __init__(self, z: int, n_grid: int = 3000, r_max: float = 150.0, n_basis: int = 34,
                 zeta_min: float = 0.12, zeta_max_per_z: float = 3.0, relativistic: bool = False) -> None:
        self.z = z
        self.relativistic = relativistic
        self.grid = RadialGrid(z, n_grid, r_max)
        self.t, self.h, self.r, self.w = self.grid.t, self.grid.h, self.grid.r, self.grid.w
        self.zetas = zeta_min * (zeta_max_per_z * z / zeta_min) ** (np.arange(n_basis) / (n_basis - 1))
        self._per_l: dict[int, dict[str, np.ndarray]] = {}
        self._rk_cache: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}

    def l(self, l: int) -> dict[str, np.ndarray]:
        if l not in self._per_l:
            r, w = self.r, self.w
            chi = r[None, :] ** (l + 1) * np.exp(-self.zetas[:, None] * r[None, :])
            chi /= np.sqrt(np.sum(chi * chi * w, axis=1))[:, None]
            tchi = (-0.5 * self.zetas[:, None] ** 2 + self.zetas[:, None] * (l + 1) / r[None, :]) * chi
            S = (chi * w) @ chi.T
            T = (chi * w) @ tchi.T
            T = 0.5 * (T + T.T)
            V = (chi * w * (-self.z / r)) @ chi.T
            s, U = np.linalg.eigh(S)
            keep = s > 1e-10 * s.max()
            X = U[:, keep] / np.sqrt(s[keep])
            h = T + V
            if self.relativistic:
                # <p.Vp> = int V (R_i' R_j' + l(l+1) R_i R_j / r^2) r^2 dr, R = chi/r, R' = (l/r - zeta) chi/r
                d = (l / r[None, :] - self.zetas[:, None]) * chi
                Wm = (d * w * (-self.z / r)) @ d.T + l * (l + 1) * (chi * w * (-self.z / r ** 3)) @ chi.T
                h = dirac_one_electron(T, V, Wm, S, X, light_speed())
            self._per_l[l] = {"chi": chi, "h": h, "X": X}
        return self._per_l[l]


def light_speed() -> float:
    """c in atomic units: 1/alpha, alpha from the ledger (alpha_em)."""
    from physics import config
    return 1.0 / float(config.get("alpha_em"))


def dirac_one_electron(T: np.ndarray, V: np.ndarray, W: np.ndarray, S: np.ndarray, X: np.ndarray, c: float) -> np.ndarray:
    """Dirac's equation in the field V, spin-free, decoupled exactly to the electron's two components (X2C).

    In the orthonormal basis (X^T S X = 1), the modified Dirac matrix with kinetic balance
        [[V, T], [T, W/(4c^2) - T]] C = [[1, 0], [0, T/(2c^2)]] C E
    has 2m solutions; the m of the electron give X2 = C_S C_L^-1, R = (1 + X2^T T X2/(2c^2))^-1/2 and
        h = R (V + T X2 + X2^T T + X2^T (W/(4c^2) - T) X2) R.
    Returned in the original basis as S X h X^T S (so that X^T (.) X = h). For c -> infinity it is T + V."""
    from scipy.linalg import eigh
    t, v, wm = X.T @ T @ X, X.T @ V @ X, X.T @ W @ X
    m = t.shape[0]
    H = np.block([[v, t], [t, wm / (4 * c * c) - t]])
    M = np.block([[np.eye(m), np.zeros((m, m))], [np.zeros((m, m)), t / (2 * c * c)]])
    e, C = eigh(H, M)
    CL, CS = C[:m, m:], C[m:, m:]
    X2 = np.linalg.solve(CL.T, CS.T).T
    St = np.eye(m) + X2.T @ t @ X2 / (2 * c * c)
    se, sU = np.linalg.eigh(St)
    R = (sU / np.sqrt(se)) @ sU.T
    h = R @ (v + t @ X2 + X2.T @ t + X2.T @ (wm / (4 * c * c) - t) @ X2) @ R
    h = 0.5 * (h + h.T)
    SX = S @ X
    return SX @ h @ SX.T


def _hartree(b: Basis, rho: np.ndarray) -> np.ndarray:
    inner = np.cumsum(rho * b.w) - 0.5 * rho * b.w
    outer = rho / b.r * b.w
    tail = np.cumsum(outer[::-1])[::-1] - 0.5 * outer
    return inner / b.r + tail


def _yk(b: Basis, f: np.ndarray, k: int) -> np.ndarray:
    """Y^k(r) = r^-(k+1) integral_0^r r'^k f + r^k integral_r^inf r'^-(k+1) f, row by row."""
    rk = b._rk_cache.get(k)
    if rk is None:
        r, w = b.r, b.w
        r_k = r ** k
        r_m = r ** (-(k + 1))
        rk = (r_k, r_m, r_k * w, r_m * w)
        b._rk_cache[k] = rk
    r_k, r_m, rw_k, rw_m = rk
    a = f * rw_k
    inner = np.cumsum(a, axis=-1) - 0.5 * a
    c = f * rw_m
    outer = np.cumsum(c[..., ::-1], axis=-1)[..., ::-1] - 0.5 * c
    return inner * r_m + outer * r_k


def _solve_direct(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-9, damp: float = 0.5,
                  max_iter: int = 300, basis: Basis | None = None, relativistic: bool = False) -> dict[str, Any]:
    """Reference Hartree-Fock solver without closed-shell spin symmetry."""
    return _solve_impl(z, config, tol=tol, damp=damp, max_iter=max_iter, basis=basis,
                       relativistic=relativistic, use_spin_symmetry=False)


def solve(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-9, damp: float = 0.5,
          max_iter: int = 300, basis: Basis | None = None, relativistic: bool = False) -> dict[str, Any]:
    """The Hartree-Fock field of the configuration (spherical ensemble, spin by spin); total energy and orbitals.
    relativistic: the one-electron part is Dirac's equation, spin-free (dirac_one_electron; run 2342)."""
    return _solve_impl(z, config, tol=tol, damp=damp, max_iter=max_iter, basis=basis,
                       relativistic=relativistic, use_spin_symmetry=True)


def _solve_impl(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-9, damp: float = 0.5,
                max_iter: int = 300, basis: Basis | None = None, relativistic: bool = False,
                use_spin_symmetry: bool = True) -> dict[str, Any]:
    b = basis or (Basis(z, n_basis=46, zeta_max_per_z=30.0, relativistic=True) if relativistic else Basis(z))  # number: the basis's largest exponent per Z, a numerics setting of the Gaussian basis
    shells = parse(config)
    ls = sorted({sh[1] for sh in shells})
    channels = [(l, s) for l in ls for s in (0, 1) if any(sh[1] == l and sh[2 + s] > 0 for sh in shells)]
    occ = {(l, s): [(n, sh[2 + s]) for n, ll, *_ in shells for sh in [next(x for x in shells if x[0] == n and x[1] == ll)]
                    if ll == l and sh[2 + s] > 0] for (l, s) in channels}
    spin_paired = use_spin_symmetry and all(occ.get((l, 0)) == occ.get((l, 1)) for l in ls)
    active_channels = [(l, 0) for l in ls if (l, 0) in occ] if spin_paired else channels
    spin_mult = 2.0 if spin_paired else 1.0
    coef: dict[tuple[int, int], np.ndarray] = {}
    for (l, s) in active_channels:                                   # start: the bare nucleus
        B = b.l(l)
        e, y = np.linalg.eigh(B["X"].T @ B["h"] @ B["X"])
        coef[(l, s)] = B["X"] @ y
    F_old: dict[tuple[int, int], np.ndarray] = {}
    e_old = 0.0
    energy = 0.0
    eps: dict[tuple[str, int], float] = {}
    for it in range(max_iter):
        orb: list[tuple[int, int, float, np.ndarray]] = []          # (l, spin, q, P on the grid)
        for (l, s) in active_channels:
            chi = b.l(l)["chi"]
            for n, q in occ[(l, s)]:
                orb.append((l, s, q, coef[(l, s)][:, n - l - 1] @ chi))
        rho = spin_mult * sum(q * P * P for _, _, q, P in orb)
        v_h = _hartree(b, rho)
        energy = 0.5 * float(np.sum(rho * v_h * b.w))
        # Same-spin pairs inside a partly filled subshell (l > 0): the spherical ensemble lets q electrons meet
        # themselves; the true average over pairs of distinct spin-orbitals (Slater's average of configuration) is
        # (1/2) q (q - 1) [F0 - (2l+1)/(2l) sum_(k>0) A_k F^k]. Add the difference to E, and its derivative as a local
        # potential on that (l, spin) channel.
        v_corr: dict[tuple[int, int], np.ndarray] = {}
        for l, s, q, P in orb:
            if l == 0 or q >= 2 * l + 1:
                continue
            dens = P * P
            alpha = 0.5 * q * (q - 1) - 0.5 * q * q * (2 * l) / (2 * l + 1)   # the ensemble's F0: Hartree less k = 0 exchange
            yk0 = _yk(b, dens, 0)
            pot = alpha * yk0
            energy += spin_mult * alpha * float(np.sum(dens * yk0 * b.w))
            for k in range(2, 2 * l + 1, 2):
                a = three_j_squared(l, k, l)
                beta = -0.5 * q * (q - 1) * (2 * l + 1) / (2 * l) * a + 0.5 * q * q * a
                yk = _yk(b, dens, k)
                pot = pot + beta * yk
                energy += spin_mult * beta * float(np.sum(dens * yk * b.w))
            v_corr[(l, s)] = v_corr.get((l, s), 0) + (2.0 / q) * pot
        F_new: dict[tuple[int, int], np.ndarray] = {}
        for (l, s) in active_channels:
            B = b.l(l)
            chi = B["chi"]
            J = (chi * b.w * v_h) @ chi.T
            K = np.zeros_like(J)
            for lb, sb, qb, Pb in orb:
                if sb != s:
                    continue
                pair = chi * Pb[None, :]
                for k in range(abs(l - lb), l + lb + 1):
                    a = three_j_squared(l, k, lb)
                    if a:
                        K += qb * a * (pair * b.w) @ _yk(b, pair, k).T
            K = 0.5 * (K + K.T)
            for n, q in occ[(l, s)]:
                c = coef[(l, s)][:, n - l - 1]
                energy += spin_mult * (q * float(c @ B["h"] @ c) - 0.5 * q * float(c @ K @ c))
            F = B["h"] + J - K
            if (l, s) in v_corr:
                F = F + (chi * b.w * v_corr[(l, s)]) @ chi.T
            F_new[(l, s)] = F if (l, s) not in F_old else damp * F + (1 - damp) * F_old[(l, s)]
        for (l, s) in active_channels:
            X = b.l(l)["X"]
            e, y = np.linalg.eigh(X.T @ F_new[(l, s)] @ X)
            coef[(l, s)] = X @ y
            for n, _ in occ[(l, s)]:
                eps[(f"{n}{'spdf'[l]}", s)] = float(e[n - l - 1])
        F_old = F_new
        if it > 3 and abs(energy - e_old) < tol:
            break
        e_old = energy
    else:
        raise RuntimeError(f"Z = {z} {config}: the field did not settle")
    if spin_paired:
        for l, _ in active_channels:
            coef[(l, 1)] = coef[(l, 0)]
            F_new[(l, 1)] = F_new[(l, 0)]
            for n, _ in occ[(l, 0)]:
                eps[(f"{n}{'spdf'[l]}", 1)] = eps[(f"{n}{'spdf'[l]}", 0)]
        orb = []
        for (l, s) in channels:
            chi = b.l(l)["chi"]
            for n, q in occ[(l, s)]:
                orb.append((l, s, q, coef[(l, s)][:, n - l - 1] @ chi))
    return {"E": energy, "eps": eps, "iterations": it + 1, "basis": b, "coef": coef, "occ": occ, "orbitals": orb,
            "v_h": v_h, "fock": F_new}


@disk_cache
def _solve_energy_iters(z: int, cfg_items: tuple[tuple[str, tuple[float, float]], ...], tol: float, damp: float,
                        max_iter: int, relativistic: bool) -> tuple[float, int]:
    res = solve(z, dict(cfg_items), tol=tol, damp=damp, max_iter=max_iter, relativistic=relativistic)
    return float(res["E"]), int(res["iterations"])


def _energy_solver(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-9, damp: float = 0.5,
                   max_iter: int = 300, relativistic: bool = False) -> dict[str, Any]:
    cfg_items = tuple((str(k), (float(v[0]), float(v[1]))) for k, v in config.items())
    e, iters = _solve_energy_iters(int(z), cfg_items, float(tol), float(damp), int(max_iter), bool(relativistic))
    return {"E": e, "iterations": iters}


def energy(z: int, config: dict[str, Any], **kw: Any) -> float:
    first = next(iter(config.values()))
    cfg = hund(config) if isinstance(first, int) else config
    if "basis" in kw:
        return float(solve(z, cfg, **kw)["E"])
    return float(_energy_solver(z, cfg, **kw)["E"])


def move_energy(z: int, **kw: Any) -> dict[str, Any]:
    """observer.atoms.field.self_consistent.move_energy with exact exchange (run 2340); relativistic=True for Dirac's equation (run 2342)."""
    from physics.observer.atoms.field import self_consistent as field
    kw.setdefault("max_iter", 600)
    solver = solve if "basis" in kw else _energy_solver
    return field.move_energy(z, solver=solver, **kw)


def ionization(z: int, config: dict[str, tuple[float, float]], config_ion: dict[str, tuple[float, float]],
               relativistic: bool = False) -> float:
    """Energy to take the electron that config has and config_ion lacks away, in eV (both solved with solve)."""
    e_ion = _energy_solver(z, config_ion, relativistic=relativistic)["E"]
    e_cfg = _energy_solver(z, config, relativistic=relativistic)["E"]
    return (e_ion - e_cfg) * HARTREE_EV


@disk_cache
def first_ionization(z: int, relativistic: bool = False) -> float:
    """First ionization energy (eV) of atom z from its measured configuration (observer.atoms.valence), the electron taken from
    the outermost subshell: highest n, then highest l (B to Ne lose 2p, not 2s; Pd loses 4d; Fe loses 4s, not 3d);
    run 2342 (Ag, Au)."""
    from physics.observer.atoms import valence
    cfg = dict(valence.measured_configuration(z))
    outer = max((o for o, k in cfg.items() if k), key=lambda o: (int(o[:-1]), "spdfg".index(o[-1])))
    ion = dict(cfg)
    ion[outer] -= 1
    return ionization(z, hund(cfg), hund(ion), relativistic)


@disk_cache
def one_electron_1s(z: int) -> tuple[float, float]:
    """(the engine's 1s eigenvalue with Dirac's equation, Dirac's exact c^2 (sqrt(1 - (Z/c)^2) - 1)) in Hartree (run 2342)."""
    c = light_speed()
    B = Basis(z, n_basis=46, zeta_max_per_z=30.0, relativistic=True).l(0)  # number: the basis's largest exponent per Z, a numerics setting of the Gaussian basis
    e = float(np.linalg.eigvalsh(B["X"].T @ B["h"] @ B["X"])[0])
    return e, float(c * c * (math.sqrt(1 - (z / c) ** 2) - 1))
