"""The atom's own screened field, and the order its levels fill (run 2336; the computation is run 2199's, CRY-2000).

The neutral atom's field from counting and Poisson (Thomas-Fermi): the nucleus's 1/r is the net's kernel far out
(CRY-1246); the electrons' density is the phase-space count n = p_F^3 / (3 pi^2), two states to an orbital state; the
field follows from Poisson. In x = r/b, b = b0 Z^(-1/3), b0 = (1/2)(3 pi/4)^(2/3), the screening function solves

    chi'' = chi^(3/2) / sqrt(x),   chi(0) = 1,   chi(inf) = 0,        chi'(0) = -1.58807.

The neutral atom's chemical potential is 0, so it holds what is bound at E < 0. In x the zero-energy problem
-u'' + l(l+1) u/x^2 = g chi(x) u/x is the same for every atom (g = 2 b0 Z^(2/3)): subshell (n, l) first binds when Z
passes Z_c = (g_c / (2 b0))^(3/2). fill_order() is the subshells in the order Z crosses their thresholds: the list
builds itself.

Standard physics used: Thomas-Fermi (mean field, no exchange), the continuum radial equation. Not here: the energies of
the levels at a given Z (in this field they leave 3d empty from Sc to Fe, run 2199) and exchange; so the order is one
order for all atoms.
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np
from scipy.integrate import solve_bvp

from physics import alphabet

LETTERS = "spdfghik"
_X0, _X1 = 1e-8, 1e5


def b0() -> float:
    """B0 = (1/2)(3 pi/4)^(2/3), Thomas-Fermi's constant, with pi the half turn: (1/2)(3 TURN/8)^(2/3)."""
    return 0.5 * (3 * alphabet.turn() / 8) ** (2.0 / 3.0)


@lru_cache(maxsize=1)
def _tf() -> object:
    s = np.linspace(np.log(_X0), np.log(_X1), 1500)
    x = np.exp(s)
    guess = np.vstack([1 / (1 + 0.54 * x) ** 2, -2 * 0.54 * x / (1 + 0.54 * x) ** 3])

    def f(s: np.ndarray, y: np.ndarray) -> np.ndarray:
        x = np.exp(s)
        return np.vstack([y[1], y[1] + x ** 1.5 * np.maximum(y[0], 0.0) ** 1.5])

    def bc(ya: np.ndarray, yb: np.ndarray) -> np.ndarray:
        return np.array([ya[0] - 1.0, yb[1] + 3 * yb[0]])   # chi ~ 144/x^3 far out

    def jac(s: np.ndarray, y: np.ndarray) -> np.ndarray:
        x = np.exp(s)
        J = np.zeros((2, 2, s.size))
        J[0, 1] = 1.0
        J[1, 0] = 1.5 * x ** 1.5 * np.sqrt(np.maximum(y[0], 0.0))
        J[1, 1] = 1.0
        return J

    return solve_bvp(f, bc, s, guess, fun_jac=jac, tol=1e-10, max_nodes=100000)


def chi_slope_at_zero() -> float:
    """chi'(0) (Thomas-Fermi's constant, -1.588071)."""
    sol = _tf()
    return float(sol.sol(np.log(_X0))[1] / _X0 - 2 * np.sqrt(_X0))  # type: ignore[attr-defined]


def chi(x: np.ndarray) -> np.ndarray:
    x = np.asarray(x, dtype=float)
    sol = _tf()
    s = np.log(np.maximum(x, 1e-300))
    out = np.empty_like(x)
    lo, hi = x < _X0, s > np.log(_X1)
    mid = ~(lo | hi)
    out[lo] = 1 + chi_slope_at_zero() * x[lo]
    out[mid] = sol.sol(s[mid])[0]  # type: ignore[attr-defined]
    out[hi] = sol.sol(np.log(_X1))[0] * _X1 ** 3 / x[hi] ** 3  # type: ignore[attr-defined]
    return out


def _neg_count(base: np.ndarray, wgt: np.ndarray, lam: np.ndarray, h: float) -> np.ndarray:
    """Negative pivots of the LDL^T of A - lam W (tridiagonal, off-diagonal -1/h^2): eigenvalues below lam."""
    off2 = 1.0 / h ** 4
    d = base[0][:, None] - lam * wgt[0]
    cnt = (d < 0).astype(np.int32)
    for i in range(1, base.shape[0]):
        d = np.where(d == 0, 1e-300, d)
        d = base[i][:, None] - lam * wgt[i] - off2 / d
        cnt += d < 0
    return cnt


@alphabet.turn_cache(maxsize=4)
def thresholds(l_max: int = 3, per_l: int = 8, h: float = 0.004) -> tuple[tuple[float, int, int], ...]:
    """(Z_c, n, l) for each subshell, sorted by Z_c: the Z past which (n, l) is bound in the neutral atom's field."""
    t = np.arange(-14.0, 18.0, h)[1:]
    wgt = np.exp(t) * chi(np.exp(t))
    ls = list(range(l_max + 1))
    base = np.stack([np.full_like(t, 2 / h ** 2 + (l + 0.5) ** 2) for l in ls], axis=1)
    kk = np.arange(per_l)[None, :].repeat(len(ls), 0)
    lo, hi = np.zeros((len(ls), per_l)), np.full((len(ls), per_l), 400.0)
    for _ in range(46):
        mid = 0.5 * (lo + hi)
        up = _neg_count(base, wgt, mid, h) > kk
        hi, lo = np.where(up, mid, hi), np.where(up, lo, mid)
    g = 0.5 * (lo + hi)
    b = b0()
    out = [(float((g[l, k] / (2 * b)) ** 1.5), k + l + 1, l) for l in ls for k in range(per_l) if g[l, k] < 399]
    return tuple(sorted(out))


def fill_order(l_max: int = 3, per_l: int = 8) -> tuple[tuple[str, int], ...]:
    """(subshell, number of places) in the order the thresholds are crossed."""
    return tuple((f"{n}{LETTERS[l]}", 2 * l + 1) for _, n, l in thresholds(l_max, per_l))
