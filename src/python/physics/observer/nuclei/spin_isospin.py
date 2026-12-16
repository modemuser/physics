"""Spin and isospin of A nucleons: Wigner's SU(4) ground states on the slots, and the deuteron crystal (runs 2364 to 2398).

A nucleons, Z of them protons, each on its own slot (observer.nuclei.seesaws), every pair neighbours; each pair pulled by the day
product with spin through the event of two (observer.nuclei.force.day_product.pair_energy). In units of the neighbour weight w:

    ground_pull(A, Z)   the most-bound spin-isospin state, per pair (deuteron 54, triton and helium 30.52)
    pull_per_pair(A, Z) 30 (1 - s) + s ground_pull(A, Z), s = config 'nucleon_spin_split' (a put-in, 1/4, run 2367):
                        the share of the day's spin split a pair feels around the SU(4) mean
    cross_pull(A, Z)    between two closed units: the scalar part only, 3/4 w per touching pair at best (run 2397)
    touching(A, Z)      the same, with the ground state's total spin and degeneracy (A <= 8)
    shape(chosen)       a choice of slots up to a relabelling of the five places: one solve a shape, g(A) of them for
                        the C(10, A) choices (the graphs on five vertices with A edges); touching(A, Z) = touching(A, A - Z)
                        by the isospin mirror. The loops over every choice stay as checks (*_by_choices, run 2588)
    SpinIsospin(A, Z)   the spin-isospin states of A nucleons with Z protons and the pair operators on them, built once:
                        both ground_pull and touching diagonalise its hamiltonian(relations)
    crystal(k)          k deuterons on mutually touching pixels: spins 1, 0, 1, 0 (run 2398, CRY-NEW-186)

Put in: the spin split's share s (config). eigsh in touching: the lowest state of a Hamiltonian (law_the_thread).
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

import itertools
from collections.abc import Mapping
from functools import lru_cache
from typing import Any

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

from physics.cache import freeze

from physics.observer.nuclei.force.day_product import _T3, _UP
from physics.observer.nuclei.seesaws import all_slots

from physics.math import alphabet

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)   # eigsh in touching: the lowest state of a Hamiltonian

# ---------------------------------------------------------------- the spin-isospin states and their pair operators

_I2 = np.eye(2)
def _spin() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """s = sigma / 2, sigma_y with the chronon's i"""
    I = alphabet.i()  # the chronon's i
    return np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -I], [I, 0]]) / 2, np.diag([0.5, -0.5])
_ISOSPIN = ((np.kron(_T3, _I2), np.kron(_T3, _I2), 1.0), (np.kron(_UP, _I2), np.kron(_UP.T, _I2), 0.5),
            (np.kron(_UP.T, _I2), np.kron(_UP, _I2), 0.5))          # t.t' = t3 t3' + (t+ t-' + t- t+')/2


def on(A: int, ops: dict[int, np.ndarray]) -> Any:
    """an operator on A nucleons (each with four states: isospin x spin) acting as ops[i] on nucleon i, sparse"""
    out = sp.identity(1, format="csr")
    for q in range(A):
        out = sp.kron(out, sp.csr_matrix(ops[q]) if q in ops else sp.identity(4, format="csr"), format="csr")
    return out


class SpinIsospin:
    """The spin-isospin states of A nucleons, Z of them protons (the sector of 4^A states with T3 = Z - A/2), and for
    every pair (i, j) the two operators the day puts on it, both sparse on the sector:

        E_ij   the spin exchange 1/2 + 2 s_i.s_j: +1 on the pair's spin one, -1 on its spin zero (the event of two)
        D_ij   DAY t_i.t_j E_ij: the isospin part of the day product, with spin

    and the total spin squared S^2. They do not depend on the slots; the slots enter only through the number of places
    b_ij each pair's slots share, in hamiltonian()."""

    __frozen__ = True

    def __init__(self, A: int, Z: int) -> None:
        self.A, self.Z = A, Z
        spin = _spin()
        t3_total = sum(on(A, {i: np.kron(_T3, _I2)}) for i in range(A)).diagonal().real
        sector = np.flatnonzero(np.isclose(t3_total, Z - A / 2))
        cut = lambda M: M[sector][:, sector].tocsr()
        self.pairs = tuple(itertools.combinations(range(A), 2))
        ops = []
        for i, j in self.pairs:
            E = 0.5 * sp.identity(4 ** A, format="csr") + 2 * sum(on(A, {i: np.kron(_I2, s), j: np.kron(_I2, s)})
                                                                  for s in spin)
            D = DAY * sum(c * on(A, {i: a, j: b}) for a, b, c in _ISOSPIN) @ E
            ops.append((cut(E), cut(D)))
        self.operators = tuple(ops)
        S = [cut(sum(on(A, {i: np.kron(_I2, s)}) for i in range(A))) for s in spin]
        self.spin_squared = sum(s @ s for s in S)

    def __setattr__(self, name: str, value: Any) -> None:
        if hasattr(self, "spin_squared"):
            raise AttributeError("SpinIsospin is immutable")
        object.__setattr__(self, name, value)

    def __delattr__(self, name: str) -> None:
        raise AttributeError("SpinIsospin is immutable")

    def hamiltonian(self, relations: tuple[int, ...]) -> Any:
        """H = sum over pairs of 2 [(6 b - 9/2) E + D], b the places the pair's slots share (in the order of pairs)"""
        return sum(2 * ((6 * b - 4.5) * E + D) for b, (E, D) in zip(relations, self.operators))

    def relations(self, chosen: tuple) -> tuple[int, ...]:
        """the places shared by each pair's slots, for one slot a nucleon"""
        return tuple(len(chosen[i] & chosen[j]) for i, j in self.pairs)


@lru_cache(maxsize=None)
def states(A: int, Z: int) -> SpinIsospin:
    """the spin-isospin states of A nucleons with Z protons, built once"""
    return SpinIsospin(A, Z)


# ---------------------------------------------------------------- the ground state on every choice of slots

@lru_cache(maxsize=1)
def _relabellings() -> tuple[Mapping[int, int], ...]:
    """every relabelling of the five places the slots are pairs of (the symmetric group on five letters)"""
    places = sorted(set().union(*all_slots()))
    return freeze(tuple(dict(zip(places, image)) for image in itertools.permutations(places)))


@lru_cache(maxsize=None)
def shape(chosen: tuple) -> tuple:
    """A choice of slots up to a relabelling of the five places. A slot is a pair of places, so A slots are a graph of A
    edges on the five places; the places each pair of nucleons shares, b_ij = |k_i & k_j|, are the same for every
    relabelling, and two choices of one shape have Hamiltonians conjugate by a permutation of the nucleons (the same
    spectrum, the same ground spin). The C(10, A) choices fall into g(A) shapes, the graphs on five vertices with A
    edges: 1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1 for A = 0 to 10."""
    return min(tuple(sorted(tuple(sorted(s[x] for x in k)) for k in chosen)) for s in _relabellings())


def _ground_pull(A: int, Z: int, by_shape: bool) -> tuple[float, tuple[int, ...]]:
    sec = states(A, Z)
    best = (-np.inf, ())
    solved: dict = {}
    for chosen in itertools.combinations(all_slots(), A):
        bs = sec.relations(chosen)
        key = shape(chosen) if by_shape else chosen
        if key not in solved:
            solved[key] = -np.linalg.eigvalsh(sec.hamiltonian(bs).toarray())[0].real / len(sec.pairs)
        pull = solved[key]
        if pull > best[0] + 1e-9:
            best = (round(float(pull), 9), bs)
    return best


@lru_cache(maxsize=None)
def ground_pull(A: int, Z: int) -> tuple[float, tuple[int, ...]]:
    """(pull per pair in units of w, the slot relations of the pairs) of the most-bound spin-isospin state of A nucleons,
    Z of them protons, each on its own slot, every pair neighbours (H of SpinIsospin, dense eigenvalues). One solve a
    shape of the slots (shape); the relations are those of the first choice, in the order of the choices, that holds
    the most-bound state, as when every choice is solved (ground_pull_by_choices, the check)."""
    return _ground_pull(A, Z, True)


def ground_pull_by_choices(A: int, Z: int) -> tuple[float, tuple[int, ...]]:
    """ground_pull with one solve for every choice of A slots (the C(10, A) loop), the check on small A"""
    return _ground_pull(A, Z, False)


def pull_per_pair(A: int, Z: int) -> float:
    """the pull per pair (units of w): the seesaws' SU(4) mean, 30, plus the share s of the day's own split.
    ansatz: nucleon_spin_split"""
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

def crystal(k: int) -> dict:
    """k deuterons on mutually touching pixels (k <= 4): the ground pull of A = 2k nucleons, Z = k (touching)."""
    return touching(2 * k, k)


def _touching(A: int, Z: int, by_shape: bool) -> dict:
    sec = states(A, Z)
    best = None
    solved: dict = {}
    for chosen in itertools.combinations(all_slots(), A):
        bs = sec.relations(chosen)
        key = shape(chosen) if by_shape else chosen
        if key not in solved:
            H = sec.hamiltonian(bs)
            n = H.shape[0]
            vals, vecs = (np.linalg.eigh(H.toarray()) if n <= 600 else sla.eigsh(H, k=6, which="SA", tol=1e-10))
            order = np.argsort(vals.real)
            e0 = vals.real[order[0]]
            deg = int(np.sum(np.abs(vals.real - e0) < 1e-6))
            v = vecs[:, order[0]]
            solved[key] = (e0, deg, float(np.real(np.conj(v) @ (sec.spin_squared @ v))))
        e0, deg, s2 = solved[key]
        if best is None or -e0 > best[0] + 1e-9:
            best = (-e0, bs, deg, s2)
    total, bs, deg, s2 = best
    return freeze({"pull_per_pair": round(total / len(sec.pairs), 9), "total": round(float(total), 6), "relations": bs,
                   "spin": round((-1 + np.sqrt(1 + 4 * s2)) / 2, 6), "degeneracy": deg})


@lru_cache(maxsize=None)
def touching(A: int, Z: int) -> Mapping:
    """A nucleons, Z protons, every pair neighbours, on distinct slots (as ground_pull): grains of at most a deuteron on up
    to four mutually touching pixels (A <= 8). Returns pull per pair and total (units of w), the slot relations, and the
    ground state's total spin S (from S(S+1)) and its degeneracy.

    One solve a shape of the slots (shape): g(A) solves for the C(10, A) choices (A = 8: 2 for 45). The mirror
    Z -> A - Z (every proton a neutron) is the same nucleus: the pull t.t' = t3 t3' + (t+ t-' + t- t+')/2 and the spin
    exchange do not change when the two isospin states trade places, so touching(A, Z) = touching(A, A - Z).
    touching_by_choices is the loop over every choice and both Z, the check."""
    if 2 * Z > A:
        return touching(A, A - Z)
    return _touching(A, Z, True)


def touching_by_choices(A: int, Z: int) -> dict:
    """touching with one solve for every choice of A slots, at Z itself (no mirror), the check on small A"""
    return _touching(A, Z, False)
