"""Each atom's own field with exact exchange: the fermion sign, orbital by orbital (Hartree-Fock; run 2340).

For electrons of one spin the amplitude is a determinant (the package's found law pauli_antisymmetry), and its energy
carries minus the exchange integral of every pair; an electron's own exchange term cancels its own Hartree term
exactly, so nothing of an electron acts on itself (unlike matter.field's local exchange). Spin by spin, each subshell
averaged over m (the spherical ensemble), each radial function P_a = r R_a expanded in even-tempered r^(l+1) e^(-z r):

    E = sum_a q_a <a|h|a> + (1/2) integral rho V_H
        - (1/2) sum_s sum_ab q_as q_bs sum_k (l_a k l_b; 0 0 0)^2 G^k(a, b),

h = -(1/2) d^2/dr^2 + l(l+1)/(2 r^2) - Z/r. Each (l, spin) has one Fock operator h + J - K_s; its lowest states are
the occupied subshells (n - l - 1 counts them). Inside a partly filled subshell of l > 0 the same-spin pairs take
Slater's average over pairs of distinct spin-orbitals (no electron meets itself). A configuration is {subshell: (up, down)} as in matter.field.
Standard physics used: the central field averaged over m, nonrelativistic, no correlation. Hartree atomic units.
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any

import numpy as np

from physics.matter.field import HARTREE_EV, hund, parse  # noqa: F401  (re-exported for callers)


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
                 zeta_min: float = 0.12, zeta_max_per_z: float = 3.0) -> None:
        self.z = z
        self.t = np.linspace(np.log(1e-7 / z), np.log(r_max), n_grid)
        self.h = float(self.t[1] - self.t[0])
        self.r = np.exp(self.t)
        self.w = self.r * self.h                                   # dr = r dt
        self.zetas = zeta_min * (zeta_max_per_z * z / zeta_min) ** (np.arange(n_basis) / (n_basis - 1))
        self._per_l: dict[int, dict[str, np.ndarray]] = {}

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
            self._per_l[l] = {"chi": chi, "h": T + V, "X": X}
        return self._per_l[l]


def _hartree(b: Basis, rho: np.ndarray) -> np.ndarray:
    inner = np.cumsum(rho * b.w) - 0.5 * rho * b.w
    outer = rho / b.r * b.w
    tail = np.cumsum(outer[::-1])[::-1] - 0.5 * outer
    return inner / b.r + tail


def _yk(b: Basis, f: np.ndarray, k: int) -> np.ndarray:
    """Y^k(r) = r^-(k+1) integral_0^r r'^k f + r^k integral_r^inf r'^-(k+1) f, row by row."""
    r, w = b.r, b.w
    a = f * (r ** k * w)
    inner = np.cumsum(a, axis=-1) - 0.5 * a
    c = f * (r ** (-(k + 1)) * w)
    outer = np.cumsum(c[..., ::-1], axis=-1)[..., ::-1] - 0.5 * c
    return inner * r ** (-(k + 1)) + outer * r ** k


def solve(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-9, damp: float = 0.5,
          max_iter: int = 300, basis: Basis | None = None) -> dict[str, Any]:
    """The Hartree-Fock field of the configuration (spherical ensemble, spin by spin); total energy and orbitals."""
    b = basis or Basis(z)
    shells = parse(config)
    ls = sorted({sh[1] for sh in shells})
    channels = [(l, s) for l in ls for s in (0, 1) if any(sh[1] == l and sh[2 + s] > 0 for sh in shells)]
    occ = {(l, s): [(n, sh[2 + s]) for n, ll, *_ in shells for sh in [next(x for x in shells if x[0] == n and x[1] == ll)]
                    if ll == l and sh[2 + s] > 0] for (l, s) in channels}
    coef: dict[tuple[int, int], np.ndarray] = {}
    for (l, s) in channels:                                          # start: the bare nucleus
        B = b.l(l)
        e, y = np.linalg.eigh(B["X"].T @ B["h"] @ B["X"])
        coef[(l, s)] = B["X"] @ y
    F_old: dict[tuple[int, int], np.ndarray] = {}
    e_old = 0.0
    energy = 0.0
    eps: dict[tuple[str, int], float] = {}
    for it in range(max_iter):
        orb: list[tuple[int, int, float, np.ndarray]] = []          # (l, spin, q, P on the grid)
        for (l, s) in channels:
            chi = b.l(l)["chi"]
            for n, q in occ[(l, s)]:
                orb.append((l, s, q, coef[(l, s)][:, n - l - 1] @ chi))
        rho = sum(q * P * P for _, _, q, P in orb)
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
            pot = alpha * _yk(b, dens, 0)
            energy += alpha * float(np.sum(dens * _yk(b, dens, 0) * b.w))
            for k in range(2, 2 * l + 1, 2):
                a = three_j_squared(l, k, l)
                beta = -0.5 * q * (q - 1) * (2 * l + 1) / (2 * l) * a + 0.5 * q * q * a
                yk = _yk(b, dens, k)
                pot = pot + beta * yk
                energy += beta * float(np.sum(dens * yk * b.w))
            v_corr[(l, s)] = v_corr.get((l, s), 0) + (2.0 / q) * pot
        F_new: dict[tuple[int, int], np.ndarray] = {}
        for (l, s) in channels:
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
                energy += q * float(c @ B["h"] @ c) - 0.5 * q * float(c @ K @ c)
            F = B["h"] + J - K
            if (l, s) in v_corr:
                F = F + (chi * b.w * v_corr[(l, s)]) @ chi.T
            F_new[(l, s)] = F if (l, s) not in F_old else damp * F + (1 - damp) * F_old[(l, s)]
        for (l, s) in channels:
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
    return {"E": energy, "eps": eps, "iterations": it + 1}


def energy(z: int, config: dict[str, Any], **kw: Any) -> float:
    first = next(iter(config.values()))
    cfg = hund(config) if isinstance(first, int) else config
    return float(solve(z, cfg, **kw)["E"])
