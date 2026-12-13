"""The tower of seesaws: a nucleus's particles built from E8's roots, each seesaw a root with its opposite (runs 2360 to 2366).

A seesaw is a root r and its opposite -r with their SU(2) (E_r, E_-r, H_r): what sits on one end, sits on the other end
with every charge reversed. The nucleus's seesaws, on the ten slots (pairs of the five places, matter.slots):

    proton(k)      the proton root on slot k                   electron(k) = -proton(k)     (p + e = 0)
    neutron(k)     the neutron root on slot k                  neutrino(k) = -neutron(k)    (n + nu = 0)
    w()            the one root with neutron(k) = proton(k) + w() on every slot: isospin is one seesaw
    place(k, l)    proton(k) + neutron(l) on disjoint slots: a place, the e^c root;  right_electron = -place
    deuteron(k, l) the linked pair (proton(k), neutron(l)); its partner (neutron(k), proton(l)) sums to the same place

    tower(k, l)    the six seesaws a deuteron and w() make: they close into one SU(4) (A3), simple roots
                   proton(k) - w() - proton(l), highest root the place; nothing else (CRY-NEW-149)

The force between two nucleons is the product of their days (matter.day_split.day), written in slots (exact, 190 pairs):

    day_product(a, b) = 6 shared(a, b) - 9/2 + 30 t3(a) t3(b)       shared = 2 same slot, 1 one place, 0 disjoint

and the w() seesaw completes its isospin part, t3 t3' -> t . t' (CRY-NEW-148): a proton and a neutron trade places. Spin
enters through the event of two: the sum channel (spin one) and the difference channel (spin zero), with sign +1 and -1
(CRY-2006). So the pair's energy, in units of the neighbour weight w, is

    pair_energy(shared) = 2 (day_product as an isospin operator) x (spin exchange)      (the day product is a cost)

    channels(shared)  pulls in the two s-wave channels:  (S=1, T=0): 54 - 12 shared   (S=0, T=1): 6 + 12 shared
                      their mean is 30 for every slot relation (Wigner's SU(4) in the mean; exactly SU(4) on one slot)
    ground_pull(A, Z) the most-bound spin-isospin state of A nucleons (Z protons) on distinct slots, all pairs
                      neighbours, per pair, in units of w (deuteron 54, triton and helium 30.52)

    pull_per_pair(A, Z)  30 (1 - s) + s ground_pull(A, Z), s = config 'nucleon_spin_split' (a put-in, 1/4, run 2367):
                      the share of the day's spin split a pair feels around the SU(4) mean

Put in: the spin split's share s (config); nothing else here. The sign of the w() exchange is the one that keeps isospin unitary (the seesaw's own loop sign
eps(w, p) eps(-w, n) is -1 on all ten slots; by hand, CRY-NEW-148). The strength w and the walk's scale are matter.few_body's.
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

import itertools
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics import e8
from physics import particles
from physics.matter import day_split
from physics.matter import nucleon_force
from physics.matter import slots

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)   # eigsh in crystal/touching: the lowest state of a Hamiltonian

Root = tuple[int, ...]
Slot = frozenset[int]


def _plus(a: Root, b: Root) -> Root:
    return tuple(x + y for x, y in zip(a, b))


def opposite(r: Root) -> Root:
    return tuple(-x for x in r)


# ---------------------------------------------------------------- the particles on the slots

@lru_cache(maxsize=1)
def _on_slots() -> tuple[dict[Slot, Root], dict[Slot, Root]]:
    return {slots.slot(p): p for p in slots.protons()}, {slots.slot(n): n for n in slots.neutrons()}


def all_slots() -> list[Slot]:
    return sorted(_on_slots()[0], key=sorted)


def proton(k: Slot) -> Root:
    return _on_slots()[0][k]


def neutron(k: Slot) -> Root:
    return _on_slots()[1][k]


def electron(k: Slot) -> Root:
    return opposite(proton(k))


def neutrino(k: Slot) -> Root:
    return opposite(neutron(k))


@lru_cache(maxsize=1)
def w() -> Root:
    steps = {tuple(n - p for p, n in zip(proton(k), neutron(k))) for k in all_slots()}
    assert len(steps) == 1, "one w for every slot"
    return steps.pop()


def place(k: Slot, l: Slot) -> Root:
    assert not (k & l), "a place is made by a proton and a neutron on disjoint slots"
    return _plus(proton(k), neutron(l))


def right_electron(k: Slot, l: Slot) -> Root:
    return opposite(place(k, l))


def deuteron(k: Slot, l: Slot) -> tuple[Root, Root]:
    return proton(k), neutron(l)


def partner(k: Slot, l: Slot) -> tuple[Root, Root]:
    """the other deuteron on the same place: the w() seesaw trades the proton and the neutron"""
    return neutron(k), proton(l)


def deuterons() -> list[tuple[Slot, Slot]]:
    return [(k, l) for k, l in itertools.permutations(all_slots(), 2) if not (k & l)]


# ---------------------------------------------------------------- the tower: the seesaws close into SU(4)

@dataclass(frozen=True)
class Seesaw:
    name: str          # what sits on the up end
    up: Root

    @property
    def down(self) -> Root:
        return opposite(self.up)


def tower(k: Slot, l: Slot) -> list[Seesaw]:
    """the six seesaws of a deuteron on slots k, l and the w(): A3 = SU(4)"""
    return [Seesaw("proton k", proton(k)), Seesaw("neutron l", neutron(l)), Seesaw("place", place(k, l)),
            Seesaw("w", w()), Seesaw("neutron k", neutron(k)), Seesaw("proton l", proton(l))]


def closure(k: Slot, l: Slot) -> list[Root]:
    """every root in the span of the deuteron and w(): the roots the seesaws reach under the bracket"""
    B = np.array([proton(k), neutron(l), w()], float).T
    out = []
    for r in e8.ROOTS:
        c, *_ = np.linalg.lstsq(B, np.array(r, float), rcond=None)
        if np.allclose(B @ c, r):
            out.append(tuple(r))
    return out


# ---------------------------------------------------------------- the force between two nucleons

def shared(a: Root, b: Root) -> int:
    return len(slots.slot(a) & slots.slot(b))


def t3(r: Root) -> Fraction:
    return Fraction(nucleon_force.kind(r)) / 2


def day_product(a: Root, b: Root) -> int:
    return sum(x * y for x, y in zip(day_split.day(a), day_split.day(b)))


def day_product_in_slots(a: Root, b: Root) -> Fraction:
    return 6 * shared(a, b) - Fraction(9, 2) + DAY * t3(a) * t3(b)


_T3 = np.diag([0.5, -0.5])                  # isospin: |proton>, |neutron>
_UP = np.array([[0.0, 1.0], [0.0, 0.0]])    # w() as a seesaw: neutron -> proton
_SPIN_EXCHANGE = np.array([[1.0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])  # +1 sum channel, -1 difference


def _isospin_dot() -> np.ndarray:
    """t . t' = t3 t3' + (t+ t-' + t- t+')/2: the w() seesaw trades a proton and a neutron"""
    return np.kron(_T3, _T3) + 0.5 * (np.kron(_UP, _UP.T) + np.kron(_UP.T, _UP))


def pair_energy(shared_places: int) -> np.ndarray:
    """on isospin x isospin x spin x spin (16 x 16), units of w"""
    day = (6 * shared_places - 4.5) * np.eye(4) + DAY * _isospin_dot()
    return 2 * np.kron(day, _SPIN_EXCHANGE)


def channels(shared_places: int) -> dict[tuple[int, int], float]:
    """pull (units of w) in the s-wave channels (S, T) = (1, 0), the deuteron's, and (0, 1)"""
    H = pair_energy(shared_places)
    symmetric = (np.eye(4) + _SPIN_EXCHANGE) / 2
    antisymmetric = (np.eye(4) - _SPIN_EXCHANGE) / 2
    out = {}
    for (S, T), Pi in (((1, 0), np.kron(antisymmetric, symmetric)), ((0, 1), np.kron(symmetric, antisymmetric))):
        out[(S, T)] = -float(np.trace(H @ Pi) / np.trace(Pi))
    return out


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


def names(r: Root) -> tuple[str, Fraction]:
    """the package's own label of a root (particles, the one label set) and its charge"""
    p = particles.particle(r)
    return p.name, p.charge


def loop_sign() -> set[int]:
    """the w() seesaw's own loop on each slot, eps(w, proton) eps(-w, neutron): proton -> neutron -> proton (run 2364)"""
    from physics.particles.feynman import eps
    return {eps(w(), proton(k)) * eps(opposite(w()), neutron(k)) for k in all_slots()}


def pull_per_pair(A: int, Z: int) -> float:
    """the pull per pair (units of w): the seesaws' SU(4) mean, 30, plus the share s of the day's own split"""
    from physics import config
    s = config.get("nucleon_spin_split")
    return DAY * (1 - s) + s * ground_pull(A, Z)[0]


# ---------------------------------------------------------------- the force over a frame's four renderings (run 2369)

def rendering_day_product(a: Root, b: Root, i: int) -> int:
    """the day product of the i-th renderings C4^i a and C4^i b (machine.tick.generations): one link of the frame"""
    from physics.machine.tick import generations
    return day_product(generations(a)[i], generations(b)[i])


def frame_day_product(a: Root, b: Root) -> Fraction:
    """the day product averaged over the frame's four renderings (the four links, stack.frame)"""
    return Fraction(sum(rendering_day_product(a, b, i) for i in range(4)), 4)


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
