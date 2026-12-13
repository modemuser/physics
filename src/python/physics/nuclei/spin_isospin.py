"""Spin and isospin of A nucleons: Wigner's SU(4) ground states on the slots, and the deuteron crystal (runs 2364 to 2398).

A nucleons, Z of them protons, each on its own slot (nuclei.seesaws), every pair neighbours; each pair pulled by the day
product with spin through the event of two (nuclei.force.day_product.pair_energy). In units of the neighbour weight w:

    ground_pull(A, Z)   the most-bound spin-isospin state, per pair (deuteron 54, triton and helium 30.52)
    pull_per_pair(A, Z) 30 (1 - s) + s ground_pull(A, Z), s = config 'nucleon_spin_split' (a put-in, 1/4, run 2367):
                        the share of the day's spin split a pair feels around the SU(4) mean
    cross_pull(A, Z)    between two closed units: the scalar part only, 3/4 w per touching pair at best (run 2397)
    touching(A, Z)      the same as ground_pull, sparse, with the ground state's total spin and degeneracy (A <= 8)
    crystal(k)          k deuterons on mutually touching pixels: spins 1, 0, 1, 0 (run 2398, CRY-NEW-186)

Put in: the spin split's share s (config). eigsh in touching: the lowest state of a Hamiltonian (law_the_thread).
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

import itertools
from functools import lru_cache

import numpy as np

from physics.nuclei.force.day_product import _T3, _UP
from physics.nuclei.seesaws import all_slots

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)   # eigsh in touching: the lowest state of a Hamiltonian

# ---------------------------------------------------------------- dense: every choice of slots

def _on(A: int, i: int, m: np.ndarray, j: int | None = None, mj: np.ndarray | None = None) -> np.ndarray:
    out = np.array([[1.0]])
    for q in range(A):
        out = np.kron(out, m if q == i else (mj if q == j else np.eye(4)))
    return out

@lru_cache(maxsize=None)
def _pair_operators(A: int) -> tuple[tuple[np.ndarray, np.ndarray], ...]:
    """for each pair (i, j) of A nucleons: (E_ij, D_ij), E the spin exchange 1/2 + 2 s_i.s_j and D the isospin day part
    DAY (t3 t3 + (t+ t- + t- t+)/2) times E; they do not depend on the slots, so they are built once (shake 2, 13 Dec)"""
    I2 = np.eye(2)
    sigma = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([0.5, -0.5])]
    iso = [(np.kron(_T3, I2), np.kron(_T3, I2), 1.0), (np.kron(_UP, I2), np.kron(_UP.T, I2), 0.5),
           (np.kron(_UP.T, I2), np.kron(_UP, I2), 0.5)]
    out = []
    for i, j in itertools.combinations(range(A), 2):
        exchange = 0.5 * np.eye(4 ** A) + 2 * sum(_on(A, i, np.kron(I2, s), j, np.kron(I2, s)) for s in sigma)
        day = DAY * sum(c * _on(A, i, a, j, bb) for a, bb, c in iso)
        out.append((exchange, day @ exchange))
    return tuple(out)

@lru_cache(maxsize=None)
def ground_pull(A: int, Z: int) -> tuple[float, tuple[int, ...]]:
    """(pull per pair in units of w, the slot relations of the pairs) of the most-bound spin-isospin state of A nucleons,
    Z of them protons, each on its own slot, every pair neighbours. H = sum over pairs of 2 [(6 b - 9/2) E + D], b the
    places the pair's slots share: only b changes from one choice of slots to the next."""
    I2 = np.eye(2)
    t3_total = sum(_on(A, i, np.kron(_T3, I2)) for i in range(A)).real.diagonal()
    sector = np.flatnonzero(np.isclose(t3_total, Z - A / 2))
    ops = [(E[np.ix_(sector, sector)], D[np.ix_(sector, sector)]) for E, D in _pair_operators(A)]
    pairs = list(itertools.combinations(range(A), 2))
    best = (-np.inf, ())
    for chosen in itertools.combinations(all_slots(), A):
        bs = [len(chosen[i] & chosen[j]) for i, j in pairs]
        H = sum(2 * ((6 * b - 4.5) * E + D) for b, (E, D) in zip(bs, ops))
        pull = -np.linalg.eigvalsh(H)[0].real / (A * (A - 1) / 2)
        if pull > best[0] + 1e-9:
            best = (round(float(pull), 9), tuple(bs))
    return best

def pull_per_pair(A: int, Z: int) -> float:
    """the pull per pair (units of w): the seesaws' SU(4) mean, 30, plus the share s of the day's own split"""
    from physics import config
    s = config.get("nucleon_spin_split")
    return DAY * (1 - s) + s * ground_pull(A, Z)[0]

def cross_pull(A: int = 4, Z: int = 2) -> tuple[float, float]:
    """(best, worst) pull per touching pair between two closed units, units of w (run 2397, CRY-NEW-185).
    A nucleon of one unit and one of another are distinguishable, and a closed unit holds each of the four
    spin-isospin states once, so a cross pair feels the pair operator traced over its 16 spin-isospin states:
    Tr(2 day exchange)/16 with day = (6b - 9/2) + 30 t.t', exchange = 1/2 + 2 s.s' leaves the scalar part only,
    9/2 - 6b for slots sharing b places. Each unit is on the slots of ground_pull(A, Z); the two units' slots
    are disjoint; the mean over the A^2 cross pairs, best and worst over the choices."""
    best_rel = sorted(ground_pull(A, Z)[1])
    units = [c for c in itertools.combinations(all_slots(), A)
             if sorted(len(a & b) for a, b in itertools.combinations(c, 2)) == best_rel]
    vals = [sum(4.5 - 6 * len(a & b) for a in u1 for b in u2) / A ** 2
            for u1 in units for u2 in units if not set(u1) & set(u2)]
    return max(vals), min(vals)

# ---------------------------------------------------------------- the deuteron crystal (run 2398)

def _sparse_on(A: int, ops: dict[int, np.ndarray]):
    import scipy.sparse as sp
    out = sp.identity(1, format="csr")
    for q in range(A):
        out = sp.kron(out, sp.csr_matrix(ops[q]) if q in ops else sp.identity(4, format="csr"), format="csr")
    return out

@lru_cache(maxsize=None)
def _sector_operators(A: int, Z: int):
    """the pair operators (E_ij, D_ij) and the total spin squared, sparse, on the sector of Z protons"""
    import scipy.sparse as sp
    I2 = np.eye(2)
    sigma = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([0.5, -0.5])]
    t3_total = sum(_sparse_on(A, {i: np.kron(_T3, I2)}) for i in range(A)).diagonal().real
    sec = np.flatnonzero(np.isclose(t3_total, Z - A / 2))
    cut = lambda M: M[sec][:, sec].tocsr()
    iso = [(np.kron(_T3, I2), np.kron(_T3, I2), 1.0), (np.kron(_UP, I2), np.kron(_UP.T, I2), 0.5),
           (np.kron(_UP.T, I2), np.kron(_UP, I2), 0.5)]
    pairs = []
    for i, j in itertools.combinations(range(A), 2):
        E = 0.5 * sp.identity(4 ** A, format="csr") + 2 * sum(_sparse_on(A, {i: np.kron(I2, s), j: np.kron(I2, s)}) for s in sigma)
        D = DAY * sum(c * _sparse_on(A, {i: a, j: bb}) for a, bb, c in iso) @ E
        pairs.append((cut(E), cut(D)))
    S = [cut(sum(_sparse_on(A, {i: np.kron(I2, s)}) for i in range(A))) for s in sigma]
    return pairs, sum(s @ s for s in S)

def crystal(k: int) -> dict:
    """k deuterons on mutually touching pixels (k <= 4): the ground pull of A = 2k nucleons, Z = k (touching)."""
    return touching(2 * k, k)

@lru_cache(maxsize=None)
def touching(A: int, Z: int) -> dict:
    """A nucleons, Z protons, every pair neighbours, on distinct slots (as ground_pull, sparse): grains of at most a
    deuteron on up to four mutually touching pixels (A <= 8). Returns pull per pair and total (units of w), the slot
    relations, and the ground state's total spin S (from S(S+1)) and its degeneracy."""
    import scipy.sparse.linalg as sla
    ops, S2 = _sector_operators(A, Z)
    pairs = list(itertools.combinations(range(A), 2))
    Dsum = sum(2 * D for _, D in ops)
    best = None
    for chosen in itertools.combinations(all_slots(), A):
        bs = tuple(len(chosen[i] & chosen[j]) for i, j in pairs)
        H = Dsum + sum(2 * (6 * b - 4.5) * E for b, (E, _) in zip(bs, ops))
        n = H.shape[0]
        vals, vecs = (np.linalg.eigh(H.toarray()) if n <= 600 else sla.eigsh(H, k=6, which="SA", tol=1e-10))
        order = np.argsort(vals.real)
        e0 = vals.real[order[0]]
        if best is None or -e0 > best[0] + 1e-9:
            deg = int(np.sum(np.abs(vals.real - e0) < 1e-6))
            v = vecs[:, order[0]]
            s2 = float(np.real(np.conj(v) @ (S2 @ v)))
            best = (-e0, bs, deg, s2)
    total, bs, deg, s2 = best
    return {"pull_per_pair": round(total / len(pairs), 9), "total": round(float(total), 6), "relations": bs,
            "spin": round((-1 + np.sqrt(1 + 4 * s2)) / 2, 6), "degeneracy": deg}
