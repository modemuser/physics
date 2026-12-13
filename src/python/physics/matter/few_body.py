"""A few nucleons walking on the raster with twelve neighbours, pulled together on neighbouring holons (13 Dec, run 2363).

Positions are taken relative to nucleon 0 (the sector of total momentum zero, exact on the raster); relatives lie in a ball
|r|^2 <= R2; one nucleon a holon. Each nucleon walks with kappa (1 - Hop/12) (the raster's 1 - lambda, whose inverse is the
free spread g; slow limit kappa k^2/3, the walk's Schrodinger limit CRY-090). A pair on neighbouring holons is pulled by g.

    hamiltonian(A, R2)   (T, P): the walk T (units of kappa) and the count P of neighbouring pairs, sparse, diagonal P
    gain(A, x, R2)       B / kappa = minus the lowest eigenvalue of T - x P, x = g / kappa
    threshold(R2)        the pull x_c at which two nucleons first bind (about 0.706)

    light_nuclei(x_d)    binding (units of kappa) of the deuteron, the triton (= helium-3 without its light) and helium-4,
                         each pair pulled by its ground state's pull per pair (matter.seesaws.ground_pull: 54 w in the
                         deuteron, 30.52 w in the three and four), x_d = 54 w / kappa the deuteron's pull

Wigner's limit: with a force the same in every spin-isospin channel, these curves are exact for that force; the
spin-isospin state is taken frozen at its static best (matter.seesaws), its pull per pair the same for every pair.

Put in: the walk's scale kappa = 3/(2m) (prescribed by the walk's slow limit, CRY-090) and the one strength x_d = 54 w /
kappa, an argument; nothing measured selects it here. One nucleon a holon; the ball R2 is numerics.
"""
from __future__ import annotations

import itertools
from functools import lru_cache

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

NB = [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
      (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]


def ball(R2: int) -> list[tuple[int, int, int]]:
    m = int(np.sqrt(R2)) + 1
    return [p for p in itertools.product(range(-m, m + 1), repeat=3) if sum(p) % 2 == 0 and 0 < sum(x * x for x in p) <= R2]


@lru_cache(maxsize=8)
def hamiltonian(A: int, R2: int) -> tuple[sp.csr_matrix, np.ndarray]:
    pts = ball(R2)
    ix = {p: i for i, p in enumerate(pts)}
    states = [s for s in itertools.product(range(len(pts)), repeat=A - 1) if len(set(s)) == A - 1]
    code = {s: k for k, s in enumerate(states)}
    n = len(states)
    rows: list[int] = []
    cols: list[int] = []
    pull = np.zeros(n)
    for k, s in enumerate(states):
        rel = [pts[i] for i in s]
        allp = [(0, 0, 0)] + rel
        pull[k] = sum(1 for a, b in itertools.combinations(allp, 2) if sum((a[q] - b[q]) ** 2 for q in range(3)) == 2)
        occ = set(rel)
        for d in NB:
            for i in range(A - 1):
                t = (rel[i][0] + d[0], rel[i][1] + d[1], rel[i][2] + d[2])
                if t in ix and t not in occ:
                    rows.append(k)
                    cols.append(code[s[:i] + (ix[t],) + s[i + 1:]])
            sh = [(r[0] - d[0], r[1] - d[1], r[2] - d[2]) for r in rel]
            if all(t in ix for t in sh):
                rows.append(k)
                cols.append(code[tuple(ix[t] for t in sh)])
    T = sp.identity(n, format="csr") * A - sp.csr_matrix((np.full(len(rows), 1 / len(NB)), (rows, cols)), shape=(n, n))
    return T.tocsr(), pull


def gain(A: int, x: float, R2: int) -> float:
    T, P = hamiltonian(A, R2)
    H = T - x * sp.diags(P)
    if H.shape[0] <= 400:
        return -float(np.linalg.eigvalsh(H.toarray())[0])
    return -float(sla.eigsh(H, k=1, which="SA", tol=1e-10)[0][0])


def threshold(R2: int = 98, lo: float = 0.6, hi: float = 0.8) -> float:
    for _ in range(40):
        mid = (lo + hi) / 2
        if gain(2, mid, R2) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def light_nuclei(x_d: float, R2: tuple[int, int, int] = (98, 32, 8), pull=None) -> dict[str, float]:
    """bindings in units of kappa; pull(A, Z) -> pull per pair (default matter.seesaws.ground_pull's)"""
    if pull is None:
        from physics.matter import seesaws
        pull = lambda A, Z: seesaws.ground_pull(A, Z)[0]
    per = {A: pull(A, Z) for A, Z in ((2, 1), (3, 1), (4, 2))}
    return {name: gain(A, x_d * per[A] / per[2], r2) for name, A, r2 in
            (("deuteron", 2, R2[0]), ("triton", 3, R2[1]), ("helium-4", 4, R2[2]))}
