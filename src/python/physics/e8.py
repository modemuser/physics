"""E8 from its diagram, exact integers.

Convention (stated once, for the whole package):
  * nodes 1..8 are E8's diagram, Bourbaki: edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8; the hub is node 4.
  * node 0 is the affine node E9 adds, joined to node 8; its reflection acts on E8 as the reflection
    in the highest root theta = (2,3,4,6,5,4,3,2), so s_0 = s_theta on E8.
  * a vector is a tuple/array of eight integers: its coefficients on the simple roots (column).
  * a reflection is an 8x8 integer matrix acting on such columns; words are matrix products
    with the FIRST applied factor on the RIGHT (word((a, b, c)) = s_c s_b s_a).
  * p_k = <alpha, a_k> is the pairing with the simple root of node k (a root's "label" p_k).
"""
from __future__ import annotations

from fractions import Fraction
from typing import Iterable, Sequence

import numpy as np

EDGES = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
CARTAN = 2 * np.eye(8, dtype=np.int64)
for _a, _b in EDGES:
    CARTAN[_a - 1, _b - 1] = CARTAN[_b - 1, _a - 1] = -1
I8 = np.eye(8, dtype=np.int64)
THETA = (2, 3, 4, 6, 5, 4, 3, 2)

Root = tuple


def inner(u: Sequence, v: Sequence) -> int:
    """<u, v> = u^T C v in simple-root coordinates (integers)."""
    return int(np.asarray(u, dtype=np.int64) @ CARTAN @ np.asarray(v, dtype=np.int64))


def reflection(v: Sequence) -> np.ndarray:
    """Reflection in the root v (norm 2): x -> x - <x, v> v."""
    v = np.asarray(v, dtype=np.int64)
    return I8 - np.outer(v, v @ CARTAN)


# S[0] = s_theta (node 0), S[1..8] = s_1..s_8.
S = [reflection(THETA)] + [reflection(I8[k]) for k in range(8)]


def word(order: Iterable[int]) -> np.ndarray:
    """Matrix of the reflections applied in the given order (first listed applied first)."""
    M = I8.copy()
    for k in order:
        M = S[k] @ M
    return M


def matrix_order(M: np.ndarray, cap: int = 2000) -> int:
    """Order of an integer matrix (smallest n > 0 with M^n = 1)."""
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all():
            return n
        X = M @ X
    raise ValueError("order above cap")


def _closure() -> list[Root]:
    roots = {tuple(int(x) for x in I8[k]) for k in range(8)}
    frontier = list(roots)
    while frontier:
        new = []
        for r in frontier:
            for k in range(1, 9):
                q = tuple(int(x) for x in S[k] @ np.array(r))
                if q not in roots:
                    roots.add(q)
                    new.append(q)
        frontier = new
    return sorted(roots)


ROOTS: list[Root] = _closure()
assert len(ROOTS) == 240
INDEX = {r: i for i, r in enumerate(ROOTS)}
ROOT_ARRAY = np.array(ROOTS, dtype=np.int64)


def neg(r: Root) -> Root:
    return tuple(-x for x in r)


def act(M: np.ndarray, r: Root) -> Root:
    """Image of a root under an integer matrix."""
    return tuple(int(x) for x in M @ np.array(r, dtype=np.int64))


def labels_p(r: Root) -> tuple:
    """p_k = <r, a_k>, k = 1..8 (CRY-1435)."""
    return tuple(int(x) for x in np.array(r, dtype=np.int64) @ CARTAN)


def orbits(M: np.ndarray) -> list[list[Root]]:
    """Orbits (rings) of the 240 roots under M, each listed in order of M's action."""
    seen: set = set()
    out = []
    for r in ROOTS:
        if r in seen:
            continue
        ring, x = [], r
        while x not in seen:
            seen.add(x)
            ring.append(x)
            x = act(M, x)
        out.append(ring)
    return out


# ---- the Weyl groups of the storeys E1..E8, from orbits of fundamental weights -----------------
def _storey_orbit_size(n: int) -> int:
    """Size of the orbit of the node-n fundamental weight under the first n reflections.
    By orbit-stabiliser |W(E_n)| = this orbit size times |W(E_(n-1))| (CRY-1471)."""
    Cn = CARTAN[:n, :n]
    start = tuple(1 if i == n - 1 else 0 for i in range(n))   # Dynkin labels of omega_n
    seen = {start}
    frontier = [start]
    while frontier:
        new = []
        for lam in frontier:
            for k in range(n):
                mu = tuple(lam[j] - lam[k] * int(Cn[k, j]) for j in range(n))
                if mu not in seen:
                    seen.add(mu)
                    new.append(mu)
        frontier = new
    return len(seen)


def storey_orbit_sizes() -> dict[int, int]:
    """{n: orbit size of omega_n under W(E_n)}: 2, 2, 3, 10, 16, 27, 56, 240 for n = 1..8."""
    return {n: _storey_orbit_size(n) for n in range(1, 9)}


def weyl_order(n: int) -> int:
    """|W(E_n)| for the storey of the first n nodes: 2, 4, 12, 120, 1920, 51840, 2903040, 696729600."""
    out = 1
    for m in range(1, n + 1):
        out *= _storey_orbit_size(m)
    return out


def storey_roots(n: int) -> list[Root]:
    """Roots that use only the first n nodes (E1: 2, E2: 4, E3: 8, E4: 20, E5: 40, E6: 72, E7: 126, E8: 240)."""
    return [r for r in ROOTS if all(r[k] == 0 for k in range(n, 8))]


def exact_inverse(M: Sequence[Sequence[int]]) -> list[list[Fraction]]:
    """Exact inverse by Gauss-Jordan over Fractions."""
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def hub_weight() -> tuple:
    """omega_4, the hub's fundamental weight, in simple-root coordinates: (10,15,20,30,24,18,12,6), norm 30."""
    inv = exact_inverse(CARTAN.tolist())
    return tuple(inv[i][3] for i in range(8))


def e8_mass_ratios() -> list[float]:
    """Ratios of the Perron-Frobenius eigenvector of E8's Cartan matrix (its lowest eigenvalue), sorted, over the smallest:
    1, 1.618, 1.989, 2.405, 2.956, 3.218, 3.891, 4.783 [D CRY-563].  Floats (digits)."""
    w, v = np.linalg.eigh(CARTAN.astype(float))
    x = np.sort(np.abs(v[:, 0]))
    return [float(t) for t in x / x.min()]
