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
from fractions import Fraction

import numpy as np
from numpy.polynomial import polynomial as P


def diagram(n: int) -> list[tuple[int, int]]:
    """Edges of E_n = T(2,3,n-3): node 0 the short arm, 1-2 the arm of two, 3 the branch node, 4.. the long arm.
    Nodes: 0 - 3, 1 - 2 - 3, 3 - 4 - 5 - ... - (n-1)."""
    edges = [(0, 3), (1, 2), (2, 3)]
    edges += [(i, i + 1) for i in range(3, n - 1)]
    return edges


def cartan(n: int) -> np.ndarray:
    A = 2 * np.eye(n)
    for i, j in diagram(n):
        A[i, j] = A[j, i] = -1
    return A


def coxeter_element(n: int) -> np.ndarray:
    A = cartan(n)
    C = np.eye(n)
    for i in range(n):
        S = np.eye(n)
        S[i, :] -= A[i, :]   # s_i(a_j) = a_j - A_ij a_i, acting on row vectors of root coefficients
        C = C @ S
    return C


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
    table = {(1, 2, 2): [2, 5, 6, 8, 9, 12], (1, 2, 3): [2, 6, 8, 10, 12, 14, 18],
             (1, 2, 4): [2, 8, 12, 14, 18, 20, 24, 30]}
    return table.get(tuple(arms))


def _components(T: tuple[int, ...], n: int) -> list[tuple[int, ...]]:
    adj: dict[int, set[int]] = {v: set() for v in T}
    for i, j in diagram(n):
        if i in adj and j in adj:
            adj[i].add(j)
            adj[j].add(i)
    seen: set[int] = set()
    out = []
    for v in T:
        if v in seen:
            continue
        stack, comp = [v], []
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            stack.extend(adj[x] - seen)
        out.append(tuple(sorted(comp)))
    return out


def _poincare(degs: list[int]) -> np.ndarray:
    p = np.array([1.0])
    for d in degs:
        p = P.polymul(p, np.ones(d))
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
    from collections import Counter
    terms: Counter[tuple[int, ...]] = Counter()
    for k in range(n + 1):
        for T in itertools.combinations(range(n), k):
            d = parabolic_degrees(T, n)
            if d is not None:
                terms[tuple(sorted(d))] += (-1) ** k
    polys = [(c, _poincare(list(d))) for d, c in terms.items() if c]

    def inv_W(x: np.ndarray) -> np.ndarray:
        t = 1.0 / x
        return sum(c / P.polyval(t, p) for c, p in polys)
    xs = np.linspace(0.5, 0.99999, 20001)
    v = inv_W(xs)
    idx = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
    if len(idx) == 0:
        return 1.0
    lo, hi = float(xs[idx[0]]), float(xs[idx[0] + 1])
    for _ in range(100):
        mid = (lo + hi) / 2
        if inv_W(np.array([lo]))[0] * inv_W(np.array([mid]))[0] <= 0:
            hi = mid
        else:
            lo = mid
    return 1.0 / ((lo + hi) / 2)
