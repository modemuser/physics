"""Masses on the ring of five: the day's mass tables in the one label set, sorted by the ring's modes (run 2311).

The tick keeps every particle's name and moves its ring place by one (a -> a + 1 mod 5, all 240 roots; tested); on the
forces it acts with order 6 (it turns colour and swaps weak isospin: L(-1) -> L(0)), so W^6 keeps every charge and moves
the ring by one. A day, D = sum_t W^-t M W^t, commutes with W and so with W^6, and its masses are labelled by the ring mode k
(the W-eigenvalue e^(2 pi i k/5) on the ring), k = 0, +-1, +-2. A mass table is a block of D from one set of names
(left-handed, the columns) to another (right-handed, the rows); its masses are the block's singular values.

    day(M, delta, carrier)  D(delta) = sum_{t=0}^{29} c_d(t) e^(i delta t) W^-t M W^t      (the observer's turn delta,
                            run 2293; carrier d as in physics.modem.modulation, d = 1 the plain day)
    block(D, rows, cols)    the table between two sets of particles
    ring_modes(ps)          for particles closed under the tick: the ring mode of each W-eigenvector on them
    masses_by_mode(...)     the masses of a table, each with its ring mode k

Put in: the standing roots (the corners M, physics.particles.feynman.corner_matrix), which names are left and right.
"""
from __future__ import annotations

import cmath
from dataclasses import dataclass
from typing import Callable, Iterable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import particles as P
from physics.e8 import INDEX, ROOTS, Root
from physics.machine.tick import DAY
from physics.modem.modulation import ramanujan, tick_operator
from physics.particles import feynman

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
    return q.name, shifts.pop() if len(shifts) == 1 else -1


def day(M: NDArray[np.int64], delta: float = 0.0, carrier: int = 1,
        tick: NDArray[np.int64] | None = None) -> NDArray[np.complex128]:
    """D(delta) = sum_t c_d(t) e^(i delta t) W^-t M W^t on the 240 roots (W the lifted tick unless one is given)."""
    Wm = _w(tick)
    A, Ainv = np.eye(len(ROOTS)), np.eye(len(ROOTS))
    out = np.zeros((len(ROOTS), len(ROOTS)), dtype=complex)
    for t in range(DAY):
        out += ramanujan(carrier, t) * cmath.exp(1j * delta * t) * (Ainv @ M @ A)
        A, Ainv = Wm @ A, Ainv @ Wm.T
    return out


def select(pred: Callable[[P.Particle], bool]) -> list[P.Particle]:
    return [p for p in P.all_particles() if pred(p)]


def block(D: NDArray[np.complex128], rows: Sequence[P.Particle], cols: Sequence[P.Particle]) -> NDArray[np.complex128]:
    return D[np.ix_([INDEX[p.root] for p in rows], [INDEX[p.root] for p in cols])]


def ring_modes(ps: Sequence[P.Particle], tick: NDArray[np.int64] | None = None) -> tuple[NDArray[np.complex128], list[int]]:
    """An orthonormal eigenbasis of W^6 on particles closed under the tick (columns), with each vector's ring mode k:
    W^6 v = e^(2 pi i k/5) v, k in {0, +-1, +-2}. W^6 moves the ring by one place (6 = 1 mod 5) and fixes the force
    weight (W acts there with order 6), so k is the ring's own mode."""
    idx = [INDEX[p.root] for p in ps]
    W6 = np.linalg.matrix_power(_w(tick), 6)[np.ix_(idx, idx)]       # one tick also turns the forces (order 6 there):
    if not np.allclose(W6 @ W6.T, np.eye(len(idx))):              # W^6 is what keeps a set of names and charges
        raise ValueError("the particles are not closed under W^6")
    vals, vecs = np.linalg.eig(W6)
    ks = [int(round(cmath.phase(v) / (2 * np.pi / RING))) % RING for v in vals]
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
    by the mode first (the table is diagonalised inside each ring mode), so k is exact whenever D commutes with W^6."""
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
    """The rule for which meetings are masses (Tom, 12 Dec, run 2318: "every reading must be code"): a corner that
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
    return [p.root for p in P.all_particles() if p.name in ("L", "Lbar") and p.charge == 0]


def standing(names: Iterable[str]) -> list[Root]:
    names = set(names)
    return [p.root for p in P.all_particles() if (p.name in names) or ("L0" in names and p.name in ("L", "Lbar") and p.charge == 0)]
