"""E_n in the numbering space-time uses: E8's diagram on nodes 1..8, then the chain 8-9-10-...-n. Pure mathematics of
the diagram: its Cartan matrix and its Coxeter element in any order of the reflections (moved here from physics.observer.spacetime
and physics.observer on 14 Dec, run 2426). physics.math.e8.series numbers the same diagram differently.
"""
from __future__ import annotations


def cartan(n: int) -> list[list[int]]:
    """Cartan matrix of E_n: E8's diagram for nodes 1..8, then a chain 8-9-10-...-n (n >= 3 as the E_n series)."""
    edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)] + [(k, k + 1) for k in range(8, n)]
    mat = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for a, b in edges:
        if a <= n and b <= n:
            mat[a - 1][b - 1] = mat[b - 1][a - 1] = -1
    return mat



def coxeter(n: int, order: tuple[int, ...] | None = None):
    """(G, T): the Cartan matrix of E_n and its Coxeter element, the product of the simple reflections in `order`
    (default 0..n-1), acting on column vectors in root coordinates."""
    import numpy as np
    G = np.array(cartan(n), dtype=float)
    T = np.eye(n)
    for i in (order if order is not None else tuple(range(n))):
        S = np.eye(n); S[i, :] -= G[i, :]          # s_i x = x - <x, a_i> a_i  (column vectors in root coordinates)
        T = T @ S
    return G, T
