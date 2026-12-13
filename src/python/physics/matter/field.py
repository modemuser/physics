"""Each atom's own field, self-consistent, with exchange: the energy engine (run 2338).

One electron in the nucleus's -Z/r (the net's kernel far out, CRY-1246), the electrons' mean field from Poisson, and
exchange from the count of each spin's Fermi sea (Dirac's local exchange: the hole the fermion sign digs around each
electron, for its own spin only). Spin by spin, so electrons of one spin gain together: Hund's rule is in the energy,
not put in. Subshells are averaged over m (spherical).

Radial equation on r = e^t, u = e^(t/2) w:   -(1/2) w'' + (1/2)(l + 1/2)^2 w + r^2 V w = e r^2 w.
Total energy:   E = sum occ e - E_H - sum_s integral v_x,s n_s + E_x,
                E_x = -(3/4)(6/pi)^(1/3) sum_s integral n_s^(4/3),   v_x,s = -(6 n_s / pi)^(1/3).

A configuration is {subshell: (up, down)}, e.g. {"1s": (1, 0), "2s": (1, 0)}. Standard physics used: the central
mean field, Dirac's local exchange (no correlation), nonrelativistic. Hartree atomic units.
"""
from __future__ import annotations

import re
from typing import Any

import numpy as np

HARTREE_EV = 27.211386245988
HARTREE_CM = 219474.6313632
_LETTER = {"s": 0, "p": 1, "d": 2, "f": 3}


def parse(config: dict[str, tuple[float, float]]) -> list[tuple[int, int, float, float]]:
    out = []
    for name, (up, down) in config.items():
        m = re.fullmatch(r"(\d+)([spdf])", name)
        assert m, name
        out.append((int(m.group(1)), _LETTER[m.group(2)], float(up), float(down)))
    return out


def hund(config: dict[str, int]) -> dict[str, tuple[float, float]]:
    """{subshell: electrons} -> {subshell: (up, down)}, each subshell filling one spin first (its own largest S_z)."""
    out = {}
    for name, k in config.items():
        places = 2 * _LETTER[name[-1]] + 1
        out[name] = (float(min(k, places)), float(max(0, k - places)))
    return out


class Grid:
    def __init__(self, z: float, n: int = 1600, r_max: float = 60.0) -> None:
        self.t = np.linspace(np.log(1e-7 / max(z, 1.0)), np.log(r_max), n)
        self.h = float(self.t[1] - self.t[0])
        self.r = np.exp(self.t)

    def integral(self, f: np.ndarray) -> float:
        """integral f dr = integral f r dt."""
        return float(np.sum(f * self.r) * self.h)


def _count_below(diag: np.ndarray, r2: np.ndarray, off2: float, lam: np.ndarray) -> np.ndarray:
    """Eigenvalues of the pencil (A, r^2) below each lam: negative pivots of the LDL^T of A - lam r^2 (Sturm), the
    way run 2199 found stable where a weight spanning many decades breaks the usual solvers."""
    d = diag[0] - lam * r2[0]
    cnt = (d < 0).astype(np.int32)
    for i in range(1, len(diag)):
        d = np.where(d == 0, 1e-300, d)
        d = diag[i] - lam * r2[i] - off2 / d
        cnt += d < 0
    return cnt


def _levels(g: Grid, v: np.ndarray, l: int, k: int, lo: float | None = None) -> tuple[np.ndarray, np.ndarray]:
    """The k lowest (e, w) for angular momentum l in potential v (columns of w normalized: sum r^2 w^2 h = 1):
    eigenvalues by bisection on the Sturm count, states by inverse iteration on the pencil."""
    from scipy.linalg import solve_banded
    r2 = g.r ** 2
    diag = 1.0 / g.h ** 2 + 0.5 * (l + 0.5) ** 2 + r2 * v
    off = -0.5 / g.h ** 2
    low = np.full(k, float(np.min(v)) if lo is None else lo)
    high = np.zeros(k)
    idx = np.arange(k)
    for _ in range(52):
        mid = 0.5 * (low + high)
        up = _count_below(diag, r2, off * off, mid) > idx
        high, low = np.where(up, mid, high), np.where(up, low, mid)
    e = 0.5 * (low + high)
    w = np.empty((len(diag), k))
    for j in range(k):
        ab = np.zeros((3, len(diag)))
        ab[0, 1:] = off
        ab[1] = diag - e[j] * r2 + 1e-14 * abs(e[j]) * r2
        ab[2, :-1] = off
        x = np.ones(len(diag))
        for _ in range(3):
            x = solve_banded((1, 1), ab, r2 * x)
            x /= np.max(np.abs(x))
        w[:, j] = x
    w /= np.sqrt(np.sum(r2[:, None] * w * w, axis=0) * g.h)
    return e, w


def _refine(g: Grid, v: np.ndarray, l: int, guess: np.ndarray, w0: np.ndarray) -> tuple[np.ndarray, np.ndarray] | None:
    """Levels near the previous step's: inverse iteration from the old states, Rayleigh quotients, then one Sturm
    count to check each is still the level it should be (else None, and the caller bisects)."""
    from scipy.linalg import solve_banded
    r2 = g.r ** 2
    diag = 1.0 / g.h ** 2 + 0.5 * (l + 0.5) ** 2 + r2 * v
    off = -0.5 / g.h ** 2
    k = len(guess)
    e = np.empty(k)
    w = np.empty_like(w0)
    for j in range(k):
        x = w0[:, j].copy()
        sigma = guess[j]
        for _ in range(3):
            ab = np.zeros((3, len(diag)))
            ab[0, 1:] = off
            ab[1] = diag - sigma * r2
            ab[2, :-1] = off
            x = solve_banded((1, 1), ab, r2 * x)
            x /= np.sqrt(np.sum(r2 * x * x) * g.h)
            ax = diag * x
            ax[1:] += off * x[:-1]
            ax[:-1] += off * x[1:]
            sigma = float(np.dot(x, ax) / np.dot(x, r2 * x))
        e[j], w[:, j] = sigma, x
    tiny = 1e-9 * np.maximum(1.0, np.abs(e))
    counts = _count_below(diag, r2, off * off, np.concatenate([e - tiny, e + tiny]))
    if not (np.array_equal(counts[:k], np.arange(k)) and np.array_equal(counts[k:], np.arange(1, k + 1))):
        return None
    return e, w


def _hartree(g: Grid, n: np.ndarray) -> np.ndarray:
    dq = 4 * np.pi * g.r ** 3 * n * g.h
    q = np.cumsum(dq) - 0.5 * dq
    outer = 4 * np.pi * g.r ** 2 * n * g.h
    tail = np.cumsum(outer[::-1])[::-1] - 0.5 * outer
    return q / g.r + tail


def solve(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-8, mix: float = 0.4,
          max_iter: int = 400, grid: Grid | None = None) -> dict[str, Any]:
    """The self-consistent field of the configuration; returns the total energy and the subshell energies by spin."""
    g = grid or Grid(z)
    shells = parse(config)
    v_nuc = -float(z) / g.r
    n_s = [np.zeros_like(g.r), np.zeros_like(g.r)]
    v_s = [v_nuc.copy(), v_nuc.copy()]
    e_old = 0.0
    eps: dict[tuple[str, int], float] = {}
    cache: dict[tuple[int, int], tuple[np.ndarray, np.ndarray]] = {}
    for it in range(max_iter):
        new = [np.zeros_like(g.r), np.zeros_like(g.r)]
        eps = {}
        band = 0.0
        for spin in (0, 1):
            for l in sorted({sh[1] for sh in shells}):
                here = [sh for sh in shells if sh[1] == l and sh[2 + spin] > 0]
                if not here:
                    continue
                kmax = max(n - l for n, *_ in here)
                got = None
                if (spin, l) in cache and cache[(spin, l)][0].shape[0] == kmax:
                    got = _refine(g, v_s[spin], l, *cache[(spin, l)])
                if got is None:
                    got = _levels(g, v_s[spin], l, kmax)
                e, w = got
                cache[(spin, l)] = (e, w)
                for n, _, up, down in here:
                    occ = (up, down)[spin]
                    i = n - l - 1
                    new[spin] += occ * w[:, i] ** 2 / g.r / (4 * np.pi)
                    eps[(f"{n}{'spdf'[l]}", spin)] = float(e[i])
                    band += occ * float(e[i])
        n_s = new if it == 0 else [mix * a + (1 - mix) * b for a, b in zip(new, n_s)]
        n_tot = n_s[0] + n_s[1]
        v_h = _hartree(g, n_tot)
        v_x = [-(6 * np.maximum(n, 0) / np.pi) ** (1 / 3) for n in n_s]
        dv = 4 * np.pi * g.r ** 2
        e_h = 0.5 * g.integral(dv * v_h * n_tot)
        e_x = -0.75 * (6 / np.pi) ** (1 / 3) * sum(g.integral(dv * np.maximum(n, 0) ** (4 / 3)) for n in n_s)
        vxn = sum(g.integral(dv * vx * n) for vx, n in zip(v_x, n_s))
        # energy from the input density (n_s) and the band from the field of the previous step: evaluate consistently
        v_s = [v_nuc + v_h + vx for vx in v_x]
        energy = band - e_h - vxn + e_x
        if it > 5 and abs(energy - e_old) < tol:
            break
        e_old = energy
    else:
        if mix > 0.05:   # not settled: start again with gentler mixing (run 2339: Mn 3d6 4s at 0.4)
            return solve(z, config, tol=tol, mix=mix / 4, max_iter=max_iter * 2, grid=grid)
        raise RuntimeError(f"Z = {z} {config}: the field did not settle")
    return {"E": energy, "eps": eps, "iterations": it + 1, "density": n_s, "grid": g, "mix": mix}


def energy(z: int, config: dict[str, Any], **kw: Any) -> float:
    """Total energy (Hartree) of a configuration: {subshell: (up, down)} or {subshell: electrons} (filled by hund)."""
    first = next(iter(config.values()))
    cfg = hund(config) if isinstance(first, int) else config
    return float(solve(z, cfg, **kw)["E"])


def move_energy(z: int, solver: Any = None, **kw: Any) -> dict[str, Any]:
    """Does the engine make an outlier's move (run 2339)? The energy change, in eV, from the built configuration of
    atom z to the same with its row's move made (matter.valence.configs), each filled by hund and solved with `solver`
    (default solve; matter.exchange_field passes its own). The engine moves the electron where the change is negative;
    measured_moves is whether the measured configuration makes the move (matter.valence.outliers)."""
    from physics.matter import valence
    solve_with = solver or solve
    built, moved = valence.configs(z)
    r0 = solve_with(z, hund(built), **kw)
    r1 = solve_with(z, hund(moved), **kw)
    d = (r1["E"] - r0["E"]) * HARTREE_EV
    return {"z": z, "delta_eV": d, "engine_moves": bool(d < 0), "measured_moves": valence.outlier_move(z)[3],
            "iterations": [r0["iterations"], r1["iterations"]]}
