"""Masses on the ring of five: the day's mass tables in the one label set, sorted by the ring's modes (run 2311).

The tick keeps every particle's name and moves its ring place by one (a -> a + 1 mod 5, all 240 roots; tested); on the
forces it acts with order 6 (it turns colour and swaps weak isospin: L(-1) -> L(0)), so w^6 keeps every charge and moves
the ring by one. A day, D = sum_t w^-t M w^t, commutes with w and so with w^6, and its masses are labelled by the ring mode k
(the w-eigenvalue e^(2 pi i k/5) on the ring), k = 0, +-1, +-2. A mass table is a block of D from one set of names
(left-handed, the columns) to another (right-handed, the rows); its masses are the block's singular values.

    day(M, delta, carrier)  D(delta) = sum_{t=0}^{29} c_d(t) e^(i delta t) w^-t M w^t      (the observer's turn delta,
                            run 2293; carrier d as in physics.modem.modulation, d = 1 the plain day)
    block(D, rows, cols)    the table between two sets of particles
    ring_modes(ps)          for particles closed under the tick: the ring mode of each w-eigenvector on them
    masses_by_mode(...)     the masses of a table, each with its ring mode k

    standing_doublets()     H_d (neutral L) and H_u (neutral Lbar), each two S^6 orbits of five (runs 2315, 2316)
    mass_tables(), dirac_masses(), mass_rank()    the four Dirac pairings, read in both directions of a block
    seesaw_table(), seesaw_day(G), seesaw_spectrum(G), seesaw_kernel()    the neutral type-I seesaw (runs 2317, 2318)

Put in: the standing roots (the corners M, physics.modem.screen.feynman.corner_matrix), which names are left and right.
"""
from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Iterable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.modem import kind as P
from physics.math.e8 import INDEX, ROOTS, Root
from physics.machine.tick import DAY
from physics.modem.modulation import ramanujan, tick_operator
from physics.modem.screen import feynman
from physics.observer import dictionary

RING = 5


def _w(tick: NDArray[np.int64] | None = None) -> NDArray[np.float64]:
    """The tick on root vectors as a 240 x 240 matrix: the lifted tick (feynman.tick()) unless one is given."""
    return tick_operator(feynman.tick() if tick is None else tick).astype(float)


def ring_shift(root: Root) -> tuple[str, int] | None:
    """(name after one tick, shift of the ring places) for a root with places; None without places."""
    p = P.particle(root)
    q = P.particle(ROOTS[int(feynman.tick_perm()[INDEX[tuple(root)]])])
    if not p.places:
        return None
    shifts = {(b - a) % RING for a, b in zip(sorted(p.places), sorted(q.places))}
    if len(p.places) == 2 and shifts != {1}:                  # a pair {a, b} -> {a+1, b+1}, sorted order may swap
        shifts = {1} if {(x + 1) % RING for x in p.places} == set(q.places) else shifts
    return dictionary.name(q), shifts.pop() if len(shifts) == 1 else -1


def day(M: NDArray[np.int64], delta: float = 0.0, carrier: int = 1,
        tick: NDArray[np.int64] | None = None) -> NDArray[np.complex128]:
    """D(delta) = sum_t c_d(t) e^(i delta t) w^-t M w^t on the 240 roots (w the lifted tick unless one is given)."""
    I = alphabet.i()  # the chronon's i
    wm = _w(tick)
    A, Ainv = np.eye(len(ROOTS)), np.eye(len(ROOTS))
    out = np.zeros((len(ROOTS), len(ROOTS)), dtype=complex)
    for t in range(DAY):
        out += ramanujan(carrier, t) * cmath.exp(I * delta * t) * (Ainv @ M @ A)
        A, Ainv = wm @ A, Ainv @ wm.T
    return out


def select(pred: Callable[[P.Particle], bool]) -> list[P.Particle]:
    return [p for p in P.all_particles() if pred(p)]


def block(D: NDArray[np.complex128], rows: Sequence[P.Particle], cols: Sequence[P.Particle]) -> NDArray[np.complex128]:
    return D[np.ix_([INDEX[p.root] for p in rows], [INDEX[p.root] for p in cols])]


def ring_modes(ps: Sequence[P.Particle], tick: NDArray[np.int64] | None = None) -> tuple[NDArray[np.complex128], list[int]]:
    """An orthonormal eigenbasis of w^6 on particles closed under the tick (columns), with each vector's ring mode k:
    w^6 v = e^(2 pi i k/5) v, k in {0, +-1, +-2}. w^6 moves the ring by one place (6 = 1 mod 5) and fixes the force
    weight (w acts there with order 6), so k is the ring's own mode."""
    full_turn = alphabet.turn()
    idx = [INDEX[p.root] for p in ps]
    w6 = np.linalg.matrix_power(_w(tick), 6)[np.ix_(idx, idx)]       # one tick also turns the forces (order 6 there):
    if not np.allclose(w6 @ w6.T, np.eye(len(idx))):              # w^6 is what keeps a set of names and charges
        raise ValueError("the particles are not closed under w^6")
    vals, vecs = np.linalg.eig(w6)
    ks = [int(round(cmath.phase(v) / (full_turn / RING))) % RING for v in vals]
    ks = [k - RING if k > 2 else k for k in ks]
    out = np.zeros_like(vecs)
    for k in set(ks):                                     # orthonormalise inside each eigenspace
        cols = [i for i, kk in enumerate(ks) if kk == k]
        q, _ = np.linalg.qr(vecs[:, cols])
        out[:, cols] = q
    return out, ks


@dataclass(frozen=True)
class Mass:
    m: float
    k_left: int | None        # ring mode of the left singular vector (None if it mixes modes)
    k_right: int | None


def masses_by_mode(D: NDArray[np.complex128], rows: Sequence[P.Particle], cols: Sequence[P.Particle],
                   tol: float = 1e-9, tick: NDArray[np.int64] | None = None) -> list[Mass]:
    """Singular values of the table rows x cols with the ring mode of each singular pair. Degenerate pairs are split
    by the mode first (the table is diagonalised inside each ring mode), so k is exact whenever D commutes with w^6."""
    B = block(D, rows, cols)
    bR, kR = ring_modes(rows, tick)
    bL, kL = ring_modes(cols, tick)
    out: list[Mass] = []
    used_L: set[int] = set()
    for k in sorted(set(kR) | set(kL)):
        r = [i for i, kk in enumerate(kR) if kk == k]
        c = [i for i, kk in enumerate(kL) if kk == k]
        sub = bR[:, r].conj().T @ B @ bL[:, c] if r and c else np.zeros((len(r), len(c)))
        s = np.linalg.svd(sub, compute_uv=False) if r and c else np.array([])
        for x in s:
            out.append(Mass(float(x), k, k))
        used_L |= set(c)
        # left states in mode k with no partner in mode k
        for _ in range(len(c) - len(s)):
            out.append(Mass(0.0, k, None))
    leak = np.linalg.norm(B) ** 2 - sum(m.m ** 2 for m in out)
    if abs(leak) > 1e-6 * max(1.0, np.linalg.norm(B) ** 2):
        raise ValueError(f"the table mixes ring modes (|leak| = {leak:.3g}): D does not commute with the ring")
    return sorted(out, key=lambda m: -m.m)


def is_mass(a: P.Particle, b: P.Particle) -> bool:
    """The rule for which meetings are masses (run 2318: every reading is code): a corner that
    takes a to b is a mass when it joins opposite hands, or two self-conjugate roots (a Majorana mass: only a field
    that is its own conjugate, like the ring's, can pair with itself); joining one hand to itself it is a family hop
    (kinetic mixing), not a mass. So e <-> L, d <-> Q, u <-> Q, L(0) <-> ring and ring <-> ring are masses; e -> e,
    L -> L, Q -> Q at another ring place are hops."""
    return a.hand != b.hand or a.hand == 0


def split(D: NDArray[np.generic], fields: Sequence[P.Particle]) -> tuple[NDArray[np.generic], NDArray[np.generic]]:
    """The day D on the given fields (rows b, columns a), split by is_mass into (masses, hops): block = masses + hops."""
    mask = np.array([[is_mass(a, b) for a in fields] for b in fields])
    B = np.asarray(block(np.asarray(D), fields, fields))
    return np.where(mask, B, 0), np.where(mask, 0, B)


def standing_higgs_corners() -> NDArray[np.int64]:
    """The corners of the neutral L, Lbar with the amplitudes the lifted tick carries (run 2313)."""
    return feynman.standing_corners(standing_higgs())


def standing_higgs() -> list[Root]:
    """The standing roots used since run 2299: the neutral L and Lbar (20 roots)."""
    return [p.root for p in P.all_particles() if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]


def standing(names: Iterable[str]) -> list[Root]:
    names = set(names)
    return [p.root for p in P.all_particles() if (dictionary.name(p) in names) or ("L0" in names and dictionary.name(p) in ("L", "Lbar") and p.charge == 0)]


# ---- two standing doublets and the seesaw (runs 2315 to 2317; records CRY-NEW-44, CRY-NEW-47, CRY-NEW-52) -------------

def standing_doublets() -> dict[str, list[Root]]:
    """The two standing doublets (run 2315, CRY-NEW-44): the neutral L roots (both S^6 orbits of five, amplitudes carried
    by the lifted tick) are H_d, the neutral Lbar roots H_u. Each stands still alone (no two of its roots add to a root).
    Put in: that the Q = 0 colourless L (resp. Lbar) roots stand; nothing selects them yet."""
    out: dict[str, list[Root]] = {}
    for key, name in (("H_d", "L"), ("H_u", "Lbar")):
        orbits = feynman.standing_orbits([p.root for p in P.all_particles() if dictionary.name(p) == name and p.charge == 0])
        out[key] = [h for o in orbits for h in o]
    return out


def ring_orbits() -> list[list[Root]]:
    """The four S^6 orbits of five among the Q = 0 ring roots (run 2315): the right-handed neutrino's partners."""
    return feynman.standing_orbits([p.root for p in P.all_particles() if dictionary.name(p) == "ring" and p.charge == 0])


def mass_tables() -> dict[str, tuple[list[P.Particle], list[P.Particle]]]:
    """The four mass tables as (rows, columns): e|L(-1), d|Q(-1/3), u|Q(2/3) and ring|L(0): the Dirac pairings of the
    charged leptons, down quarks, up quarks and neutrinos (the right-handed fields are the rows)."""
    return {
        "e|L": (select(lambda p: dictionary.name(p) == "e"), select(lambda p: dictionary.name(p) == "L" and p.charge == -1)),
        "d|Qd": (select(lambda p: dictionary.name(p) == "d"), select(lambda p: dictionary.name(p) == "Q" and p.charge == Fraction(-1, 3))),
        "u|Qu": (select(lambda p: dictionary.name(p) == "u"), select(lambda p: dictionary.name(p) == "Q" and p.charge == Fraction(2, 3))),
        "ring|L0": (select(lambda p: dictionary.name(p) == "ring"), select(lambda p: dictionary.name(p) == "L" and p.charge == 0)),
    }


def standing_day(standing: Iterable[Root]) -> NDArray[np.float64]:
    """The (real) day of the corners of a standing set, with the amplitudes the lifted tick carries."""
    return day(feynman.standing_corners(standing)).real


def dirac_masses(D: NDArray[np.generic], rows: Sequence[P.Particle], cols: Sequence[P.Particle],
                 reverse: bool = False) -> NDArray[np.float64]:
    """Singular values of the table rows x cols, largest first (the masses of the pairing); reverse=True reads the block
    the other way (cols x rows). A doublet gives masses in one direction only: H_d reads e, d forward and u reversed,
    H_u the opposite (run 2316, the Standard Model's H and its conjugate)."""
    B = block(np.asarray(D), cols, rows) if reverse else block(np.asarray(D), rows, cols)
    return np.sort(np.linalg.svd(B, compute_uv=False))[::-1]


def mass_rank(D: NDArray[np.generic], rows: Sequence[P.Particle], cols: Sequence[P.Particle], tol: float = 1e-8) -> int:
    """Number of non-zero masses of the table rows x cols."""
    return int((np.linalg.svd(block(np.asarray(D), rows, cols), compute_uv=False) > tol).sum())


def seesaw_table() -> list[P.Particle]:
    """The neutral table of run 2317: the 10 neutral L(0) fields followed by the 20 ring fields (30)."""
    return [*select(lambda p: dictionary.name(p) == "L" and p.charge == 0), *select(lambda p: dictionary.name(p) == "ring")]


def seesaw_day(G: float, orbit: int = 0) -> NDArray[np.float64]:
    """D_H + G D_R: the doublet standing (standing_higgs) plus one ring orbit (ring_orbits()[orbit]) at weight G
    (run 2317). Put in: the weight G (free) and which ring orbit stands."""
    return standing_day(standing_higgs()) + G * standing_day(ring_orbits()[orbit])


def seesaw_kernel(orbit: int = 0, tol: float = 1e-8) -> int:
    """Dimension of the kernel of the ring orbit's day on the neutral table: 8 (run 2317, CRY-NEW-47). Charged tables
    have none, so only the neutral sector gets light states."""
    T = seesaw_table()
    return len(T) - int(np.linalg.matrix_rank(block(standing_day(ring_orbits()[orbit]), T, T), tol))


def seesaw_spectrum(G: float, orbit: int = 0, table: Sequence[P.Particle] | None = None,
                    by_hand: bool = False) -> NDArray[np.float64]:
    """Singular values (ascending) of D_H + G D_R on a table (the neutral seesaw table by default). With the
    doublet and a ring orbit standing, the neutral table keeps 8 light states: 2 massless and 6 falling as 1/G (type I
    seesaw). by_hand=True keeps only the masses of the hand rule (is_mass, run 2318): then the charged tables do not
    depend on G at all, and a pair stays at 15 (2 - sqrt 2) on the neutral one."""
    T = list(seesaw_table() if table is None else table)
    D = seesaw_day(G, orbit)
    if by_hand:
        return np.sort(np.linalg.svd(split(D, T)[0], compute_uv=False))
    return np.sort(np.linalg.svd(block(D, T, T), compute_uv=False))
