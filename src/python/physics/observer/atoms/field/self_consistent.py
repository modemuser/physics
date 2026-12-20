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
from collections.abc import Mapping
from typing import Any

import numpy as np

from physics.cache import disk_cache, freeze
from physics.observer.atoms.field.grid import RadialGrid

from physics.observer import si
from physics.math import alphabet

HARTREE_EV = si.convert(1, "E_h", "eV")                                    # the Hartree energy in eV (CODATA 2022)
HARTREE_CM = si.convert(1, "E_h", "cm^-1")                                 # the Hartree energy per cm (h c)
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


def _levels(g: RadialGrid, v: np.ndarray, l: int, k: int, lo: float | None = None) -> tuple[np.ndarray, np.ndarray]:
    """The k lowest (e, w) for angular momentum l in potential v (columns of w normalized: sum r^2 w^2 h = 1). The
    pencil (A, r^2) is r^-1 A r^-1 on y = r w, a symmetric tridiagonal matrix; LAPACK's Sturm bisection (stebz) with
    an absolute tolerance finds its levels. Run 2199's trouble with the usual solvers was the default tolerance, scaled
    to the matrix's norm (of order 1/(h r_min)^2): with an absolute one the plain solve matches the hand-written Sturm
    count to every digit (13 Dec). `lo` is kept for the callers and not needed."""
    from scipy.linalg import eigh_tridiagonal
    r = g.r
    r2 = r * r
    diag = 1.0 / g.h ** 2 + 0.5 * (l + 0.5) ** 2 + r2 * v
    off = -0.5 / g.h ** 2
    e, y = eigh_tridiagonal(diag / r2, off / (r[:-1] * r[1:]), select="i", select_range=(0, k - 1),
                            lapack_driver="stebz", tol=_ABS_TOL)
    w = y / r[:, None]
    w /= np.sqrt(np.sum(r2[:, None] * w * w, axis=0) * g.h)
    return e, w


_ABS_TOL = 1e-13


def _hartree(g: RadialGrid, n: np.ndarray) -> np.ndarray:
    T = alphabet.turn()                                  # the sphere's 4 pi is two turns
    dq = 2 * T * g.r ** 3 * n * g.h
    q = np.cumsum(dq) - 0.5 * dq
    outer = 2 * T * g.r ** 2 * n * g.h
    tail = np.cumsum(outer[::-1])[::-1] - 0.5 * outer
    return q / g.r + tail


@disk_cache
def _solve_cached(z: int, config_items: tuple[tuple[str, tuple[float, float]], ...], tol: float, mix: float,
                  max_iter: int) -> Mapping[str, Any]:
    return freeze(_solve_uncached(z, dict(config_items), tol=tol, mix=mix, max_iter=max_iter, grid=None))


def solve(z: int, config: dict[str, tuple[float, float]], tol: float = 1e-8, mix: float = 0.4,
          max_iter: int = 400, grid: RadialGrid | None = None) -> dict[str, Any]:
    """The self-consistent field of the configuration; returns the total energy and the subshell energies by spin."""
    if grid is None:
        cfg_items = tuple((str(k), (float(v[0]), float(v[1]))) for k, v in config.items())
        cached = _solve_cached(int(z), cfg_items, float(tol), float(mix), int(max_iter))
        return {
            "E": cached["E"],
            "eps": dict(cached["eps"]),
            "iterations": cached["iterations"],
            "density": [a.copy() for a in cached["density"]],
            "grid": cached["grid"],
            "mix": cached["mix"],
        }
    return _solve_uncached(z, config, tol=tol, mix=mix, max_iter=max_iter, grid=grid)


def _solve_uncached(z: int, config: dict[str, tuple[float, float]], tol: float, mix: float,
                    max_iter: int, grid: RadialGrid | None) -> dict[str, Any]:
    g = grid or RadialGrid(z)
    shells = parse(config)
    T = alphabet.turn()                                  # the sphere's 4 pi is two turns, pi the half turn
    v_nuc = -float(z) / g.r
    n_s = [np.zeros_like(g.r), np.zeros_like(g.r)]
    v_s = [v_nuc.copy(), v_nuc.copy()]
    e_old = 0.0
    eps: dict[tuple[str, int], float] = {}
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
                e, w = _levels(g, v_s[spin], l, kmax)
                for n, _, up, down in here:
                    occ = (up, down)[spin]
                    i = n - l - 1
                    new[spin] += occ * w[:, i] ** 2 / g.r / (2 * T)
                    eps[(f"{n}{'spdf'[l]}", spin)] = float(e[i])
                    band += occ * float(e[i])
        n_s = new if it == 0 else [mix * a + (1 - mix) * b for a, b in zip(new, n_s)]
        n_tot = n_s[0] + n_s[1]
        v_h = _hartree(g, n_tot)
        v_x = [-(12 * np.maximum(n, 0) / T) ** (1 / 3) for n in n_s]
        dv = 2 * T * g.r ** 2
        e_h = 0.5 * g.integral(dv * v_h * n_tot)
        e_x = -0.75 * (12 / T) ** (1 / 3) * sum(g.integral(dv * np.maximum(n, 0) ** (4 / 3)) for n in n_s)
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
    atom z to the same with its row's move made (observer.atoms.valence.configs), each filled by hund and solved with `solver`
    (default solve; observer.atoms.field.hartree_fock passes its own). The engine moves the electron where the change is negative;
    measured_moves is whether the measured configuration makes the move (observer.atoms.valence.outliers)."""
    from physics.observer.atoms import valence
    solve_with = solver or solve
    built, moved = valence.configs(z)
    r0 = solve_with(z, hund(built), **kw)
    r1 = solve_with(z, hund(moved), **kw)
    d = (r1["E"] - r0["E"]) * HARTREE_EV
    return {"z": z, "delta_eV": d, "engine_moves": bool(d < 0), "measured_moves": valence.outlier_move(z)[3],
            "iterations": [r0["iterations"], r1["iterations"]]}
