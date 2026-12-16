"""The nine reflections of affine E8 in every order, and the ring of nine: facts of E9's Weyl group (run 2771, out of
the tick's label file).

    all_orders            the 256 application orders of s_0 .. s_8, one per orientation of E9's tree diagram (8 edges,
                          2^8); every one gives a Coxeter element of order 30, all conjugate (CRY-246, CRY-258)
    ring_of_nine          R9 = the nine reflections but s_2, the Coxeter element of the chain 0-8-7-6-5-4-3-1 (A8):
                          order 9 [C CRY-1506]
    tick_from_ring        R9 s_2 (s_2 applied first): the nine reflections in the order RING_ORDER then 2, order 30
                          [C CRY-1507]
    ring_lengths_of_nine  {ring length: number of rings} of R9 on the 240 roots: {9: 26, 3: 2} [C CRY-1507]

The rings of any element M are physics.math.e8.orbits(M); the tick's rings are orbits(tick_matrix()). Reads E8 only.
"""
from __future__ import annotations

import itertools

from numpy.typing import NDArray
import numpy as np

from physics.math.e8 import S, orbits, word

RING_ORDER = (1, 3, 4, 5, 6, 7, 8, 0)     # all reflections but s_2: a chain of eight nodes (A8), as applied
_EDGES_OF_E9 = ((0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1))


def all_orders() -> list[tuple[int, ...]]:
    """The 256 application orders of the nine reflections, one per orientation of E9's tree diagram."""
    nodes = range(len(S))
    orders: set[tuple[int, ...]] = set()
    for orient in itertools.product((0, 1), repeat=len(_EDGES_OF_E9)):
        succ: dict[int, list[int]] = {n: [] for n in nodes}
        indeg = {n: 0 for n in nodes}
        for (u, v), s in zip(_EDGES_OF_E9, orient):
            a, b = (u, v) if s == 0 else (v, u)
            succ[a].append(b)
            indeg[b] += 1
        out: list[int] = []
        ready = sorted(n for n in indeg if indeg[n] == 0)
        while ready:
            n = ready.pop(0)
            out.append(n)
            for m in succ[n]:
                indeg[m] -= 1
                if indeg[m] == 0:
                    ready.append(m)
            ready.sort()
        orders.add(tuple(out))
    return sorted(orders)


def ring_of_nine() -> NDArray[np.int64]:
    """R9 = the nine reflections but s_2, the Coxeter element of the chain 0-8-7-6-5-4-3-1: order 9 [C CRY-1506]."""
    return word(RING_ORDER)


def tick_from_ring() -> NDArray[np.int64]:
    """R9 s_2 (s_2 applied first) [C CRY-1507]; order 30."""
    return ring_of_nine() @ S[2]


def ring_lengths_of_nine() -> dict[int, int]:
    """{ring length: number of rings} of R9 on the 240 roots: {9: 26, 3: 2} [C CRY-1507]."""
    out: dict[int, int] = {}
    for r in orbits(ring_of_nine()):
        out[len(r)] = out.get(len(r), 0) + 1
    return out
