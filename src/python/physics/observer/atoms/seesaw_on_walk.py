"""The W's seesaw laid on the walk (run 2857).

On the machine (observer.nuclei.seesaws): the neutrino is the electron less the W root, nu(k) = e(k) - w, so the W's
su(2) has T_3 = -<r, w>/2: +1/2 on the neutrino, -1/2 on the electron, and Q - T_3 = -1/2 on both, the hypercharge
the links read on a walker at rest (ONE-590).

On the walk (observer.quantum.walk.mass_tick, spin generators observer.quantum.spin): the eight states with
J^2 = 3/4 (two hands, two doublets each, ONE-589) are spin one half times a four-state index, so an isospin that
commutes with spin is a 4 x 4 operator on that index. Each massive positive doublet at small momentum is spin one
half in the moving sense (a helicity pair, -1/2 and +1/2), but not spin times one state of the index: its two
helicities sit in different states of the index, and it does not commute with the spin at rest even as k -> 0. A fixed
T_3 (a seesaw) acts on the index as 1 x t; the operators t that keep both branches in every direction in the far view
are five, and none gives the two branches different values.

Put in: nothing here (the mass angle and momentum size are sample points).
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Sequence

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

_MASS_ANGLE = 0.7  # number: a sample mass angle
_SIZE = 0.1
DIRECTIONS = ((1, 1, -1), (1, 1, 1), (1, 1, 0), (0.3, 0.5, 0.81), (1, 2, 3), (2, -1, 0.5), (1, 0, 0.2))  # number: sample directions


def _inner(a, b) -> Fraction:
    """E8's own form on two roots (the roots are written in simple-root coordinates)"""
    from physics.modem.stack import both_hands
    return Fraction(both_hands.product(tuple(int(x) for x in a), tuple(int(x) for x in b)))


def seesaw_isospin() -> dict:
    """slot -> ((T_3 nu, T_3 e), (Q - T_3 for nu, for e)) with T_3 = -<r, w>/2"""
    from physics.observer import light
    from physics.observer.nuclei import seesaws as S
    w = S.w()
    out = {}
    for k in S.all_slots():
        nu, e = S.neutrino(k), S.electron(k)
        t = tuple(-_inner(r, w) / 2 for r in (nu, e))
        q = tuple(Fraction(light.light_charge(tuple(int(x) for x in r))) for r in (nu, e))
        out[tuple(sorted(k))] = (t, (q[0] - t[0], q[1] - t[1]))
    return out


# ---- the walk's spin-one-half states as spin times an index ------------------------------------------------------------

def _spin_space():
    """(B, Jb, U): B the 16 x 8 orthonormal states with J^2 = 3/4, Jb the spin generators there, U the 8 x 4 states
    with J_z = +1/2 (one per state of the index)"""
    from physics.observer.quantum import spin
    j = spin._spin_generators_16()
    j2 = sum(g @ g for g in j)
    values, vectors = np.linalg.eigh((j2 + j2.conj().T) / 2)
    b = vectors[:, np.abs(values - 0.75) < 1e-6]  # number: spin one half, s (s + 1)
    jb = [b.conj().T @ g @ b for g in j]
    zv, zvec = np.linalg.eigh((jb[2] + jb[2].conj().T) / 2)
    u = zvec[:, np.abs(zv - 0.5) < 1e-6]
    return b, jb, u


def commutant_dimension() -> int:
    """the complex dimension of the operators on the eight states that commute with all three spin generators"""
    _, jb, _ = _spin_space()
    n = jb[0].shape[0]
    eye = np.eye(n)
    stacked = np.vstack([np.kron(eye, g) - np.kron(g.T, eye) for g in jb])
    s = np.linalg.svd(stacked, compute_uv=False)
    return int(np.sum(s < 1e-8)) + max(0, n * n - len(s))


def _doublet_projector(branch: str, direction: Sequence[float]) -> np.ndarray:
    from physics.observer.quantum import walk
    d = np.asarray(direction, dtype=float)
    k = _SIZE * d / np.linalg.norm(d)
    values, vectors = np.linalg.eig(walk.mass_tick(k, _MASS_ANGLE))
    inner = walk.cos_omega(k) if branch == "omega" else math.cos(walk.theta_of(k))
    target = math.acos(math.cos(_MASS_ANGLE) * inner)
    idx = np.where(np.abs(np.angle(values) - target) < 1e-11)[0]
    q, _ = np.linalg.qr(vectors[:, idx])
    return q @ q.conj().T


def helicity_pair(branch: str, direction: Sequence[float]) -> tuple[float, list[float]]:
    """(largest commutator of the branch's doublet with the spin along the motion J . k, its two helicities)"""
    b, jb, _ = _spin_space()
    d = np.asarray(direction, dtype=float)
    d = d / np.linalg.norm(d)
    jk = sum(x * g for x, g in zip(d, jb))
    p = b.conj().T @ _doublet_projector(branch, direction) @ b
    values, vectors = np.linalg.eigh((p + p.conj().T) / 2)
    q = vectors[:, -2:]
    helicities = sorted(round(float(h), 4) for h in np.linalg.eigvalsh(q.conj().T @ jk @ q))
    return float(np.abs(p @ jk - jk @ p).max()), helicities


def rest_spin_commutator(branch: str, direction: Sequence[float]) -> float:
    """the largest commutator of the branch's doublet with the spin at rest (J_x, J_y, J_z)"""
    b, jb, _ = _spin_space()
    p = b.conj().T @ _doublet_projector(branch, direction) @ b
    return max(float(np.abs(p @ g - g @ p).max()) for g in jb)


def _index_embedding():
    """1 x t on the eight states for t a 4 x 4 operator on the index, in the basis |up, i>, |down, i> = J_- |up, i>"""
    _, jb, u = _spin_space()
    jm = jb[0] - alphabet.i() * jb[1]
    d = np.hstack([u, jm @ u])
    return d, np.linalg.inv(d)


def index_residuals(size: float) -> np.ndarray:
    """the singular values of t -> ([1 x t, P] over both branches and all DIRECTIONS) at momentum `size`, rising"""
    global _SIZE
    b, _, _ = _spin_space()
    d, di = _index_embedding()
    old, _SIZE = _SIZE, size
    try:
        ps = [b.conj().T @ _doublet_projector(br, x) @ b for x in DIRECTIONS for br in ("omega", "theta")]
    finally:
        _SIZE = old
    units = []
    for i in range(16):  # number: the walk's sixteen bands
        e = np.zeros((4, 4), dtype=complex)
        e[i // 4, i % 4] = 1
        units.append(d @ np.kron(np.eye(2), e) @ di)
    a = np.array([np.concatenate([(p @ x - x @ p).ravel() for p in ps]) for x in units]).T
    return np.sort(np.linalg.svd(a, compute_uv=False))


def far_view_index_operators() -> tuple[int, float, float]:
    """(how many index operators keep both branches in every direction as k -> 0, the ratio of their largest residual at
    k = 0.03 and at 0.01 (3 when it falls as k), the least residual of the rest at 0.01)"""
    small, smaller = index_residuals(0.03), index_residuals(0.01)  # number: two small momenta, for the order of the remainder
    count = int(np.sum(smaller < 0.1))
    return count, float(small[count - 1] / smaller[count - 1]), float(smaller[count])


def branch_split() -> float:
    """the largest |<t>_omega - <t>_theta| over the far-view index operators t (unit norm) and all DIRECTIONS, k = 0.01"""
    global _SIZE
    b, _, _ = _spin_space()
    d, di = _index_embedding()
    old, _SIZE = _SIZE, 0.01
    try:
        ps = {(br, x): b.conj().T @ _doublet_projector(br, x) @ b for x in DIRECTIONS for br in ("omega", "theta")}
    finally:
        _SIZE = old
    units = []
    for i in range(16):  # number: the walk's sixteen bands
        e = np.zeros((4, 4), dtype=complex)
        e[i // 4, i % 4] = 1
        units.append(e)
    embedded = [d @ np.kron(np.eye(2), e) @ di for e in units]
    a = np.array([np.concatenate([(p @ x - x @ p).ravel() for p in ps.values()]) for x in embedded]).T
    _, sv, vh = np.linalg.svd(a)
    count, _, _ = far_view_index_operators()
    out = 0.0
    for row in vh[np.argsort(sv)[:count]]:
        t = row.conj().reshape(4, 4)
        for h in ((t + t.conj().T) / 2, (t - t.conj().T) / (2 * alphabet.i())):
            norm = np.linalg.norm(h)
            if norm < 1e-9:
                continue
            x = d @ np.kron(np.eye(2), h / norm) @ di
            for direction in DIRECTIONS:
                diff = abs(np.trace(ps["omega", direction] @ x) - np.trace(ps["theta", direction] @ x)) / 2
                out = max(out, float(diff))
    return out
