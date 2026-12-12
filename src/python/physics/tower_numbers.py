"""E_n's numbers continued through E9: the diagram T(2, 3, n-3), one formula for every storey.

- the triangle number 12 (n - 3) / (9 - n): the rotation group of the solid (12, 24, 60), infinite at E9 (a flat
  tiling), negative above (a hyperbolic tiling; E10 gives Hurwitz's 84);
- the Coxeter element (the n reflections in diagram order): a rotation by 2 pi / h up to E8, a shear at E9, a boost
  of stretch lambda_n > 1 from E10;
- the group's size: |W| up to E8 from the Poincare polynomial, and from E10 the growth rate gamma_n of the number
  of elements of length L (radius of convergence of the Poincare series, Steinberg's formula over finite parabolics).
Pure mathematics of the diagrams; no physics read in.
"""
from __future__ import annotations

import itertools
from collections import Counter
from fractions import Fraction

import numpy as np
from numpy.polynomial import polynomial as P  # type: ignore[import-untyped]
from numpy.typing import NDArray

FloatArray = NDArray[np.float64]


def diagram(n: int) -> list[tuple[int, int]]:
    """Edges of E_n = T(2,3,n-3): node 0 the short arm, 1-2 the arm of two, 3 the branch node, 4.. the long arm.
    Nodes: 0 - 3, 1 - 2 - 3, 3 - 4 - 5 - ... - (n-1)."""
    edges = [(0, 3), (1, 2), (2, 3)]
    edges += [(i, i + 1) for i in range(3, n - 1)]
    return edges


def cartan(n: int) -> FloatArray:
    a_mat = 2.0 * np.eye(n, dtype=np.float64)
    for i, j in diagram(n):
        a_mat[i, j] = -1.0
        a_mat[j, i] = -1.0
    return a_mat


def coxeter_element(n: int) -> FloatArray:
    a_mat = cartan(n)
    c_mat = np.eye(n, dtype=np.float64)
    for i in range(n):
        s_mat = np.eye(n, dtype=np.float64)
        s_mat[i, :] -= a_mat[i, :]   # s_i(a_j) = a_j - A_ij a_i, acting on row vectors of root coefficients
        c_mat = c_mat @ s_mat
    return c_mat


def spectral(n: int) -> tuple[float, float]:
    """(largest |eigenvalue|, smallest nonzero angle / 2pi of the unit-circle eigenvalues) of the Coxeter element."""
    ev = np.linalg.eigvals(coxeter_element(n))
    rho = float(max(abs(ev)))
    angs = [abs(np.angle(z)) / (2 * np.pi) for z in ev if abs(abs(z) - 1) < 1e-6 and abs(np.angle(z)) > 1e-6]
    return rho, (min(angs) if angs else 0.0)


def triangle_number(n: int) -> Fraction | None:
    return None if n == 9 else Fraction(12 * (n - 3), 9 - n)


def _degrees(nodes: tuple[int, ...], n: int) -> list[int] | None:
    """Degrees of the finite Coxeter group on a connected subset of the diagram, or None if infinite."""
    s = set(nodes)
    m = len(s)
    if 3 not in s or sum(1 for v in (0, 2, 4) if v in s) < 3:
        return list(range(2, m + 2))                      # a path: A_m
    a = 1                                                  # arm through node 0
    b = 1 + (1 in s)                                       # arm through 2 (and 1)
    c = 0
    while 4 + c in s:
        c += 1
    arms = sorted((a, b, c))
    if arms[0] == 1 and arms[1] == 1:
        return [2 * k for k in range(1, m)] + [m]          # D_m
    table: dict[tuple[int, int, int], list[int]] = {
        (1, 2, 2): [2, 5, 6, 8, 9, 12],
        (1, 2, 3): [2, 6, 8, 10, 12, 14, 18],
        (1, 2, 4): [2, 8, 12, 14, 18, 20, 24, 30],
    }
    return table.get((arms[0], arms[1], arms[2]))


def _components(T: tuple[int, ...], n: int) -> list[tuple[int, ...]]:
    adj: dict[int, set[int]] = {v: set() for v in T}
    for i, j in diagram(n):
        if i in adj and j in adj:
            adj[i].add(j)
            adj[j].add(i)
    seen: set[int] = set()
    out: list[tuple[int, ...]] = []
    for v in T:
        if v in seen:
            continue
        stack: list[int] = [v]
        comp: list[int] = []
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            stack.extend(adj[x] - seen)
        out.append(tuple(sorted(comp)))
    return out


def _poincare(degs: list[int]) -> FloatArray:
    p: FloatArray = np.array([1.0], dtype=np.float64)
    for d in degs:
        p = np.asarray(P.polymul(p, np.ones(d, dtype=np.float64)), dtype=np.float64)
    return p


def parabolic_degrees(T: tuple[int, ...], n: int) -> list[int] | None:
    out: list[int] = []
    for comp in _components(T, n):
        d = _degrees(comp, n)
        if d is None:
            return None
        out += d
    return out


def group_order(n: int) -> int | None:
    d = parabolic_degrees(tuple(range(n)), n)
    return None if d is None else int(np.prod(d))


def growth_rate(n: int) -> float:
    """gamma_n: 1 / (smallest positive zero of 1/W(x)), with 1/W(1/t) = sum over finite parabolics (-1)^|T| / W_T(t)."""
    terms: Counter[tuple[int, ...]] = Counter()
    for k in range(n + 1):
        for T in itertools.combinations(range(n), k):
            d = parabolic_degrees(T, n)
            if d is not None:
                terms[tuple(sorted(d))] += (-1) ** k
    polys: list[tuple[int, FloatArray]] = [(c, _poincare(list(d))) for d, c in terms.items() if c]

    def inv_W(x: FloatArray) -> FloatArray:
        t = 1.0 / x
        acc = np.zeros_like(x, dtype=np.float64)
        for c, p in polys:
            acc = acc + float(c) / np.asarray(P.polyval(t, p), dtype=np.float64)
        return acc

    xs = np.linspace(0.5, 0.99999, 20001, dtype=np.float64)
    v = inv_W(xs)
    idx = [i for i, flag in enumerate(np.sign(v[:-1]) != np.sign(v[1:])) if bool(flag)]
    if not idx:
        return 1.0
    lo, hi = float(xs[idx[0]]), float(xs[idx[0] + 1])
    for _ in range(100):
        mid = (lo + hi) / 2.0
        if float(inv_W(np.array([lo], dtype=np.float64))[0]) * float(inv_W(np.array([mid], dtype=np.float64))[0]) <= 0.0:
            hi = mid
        else:
            lo = mid
    return 1.0 / ((lo + hi) / 2.0)
