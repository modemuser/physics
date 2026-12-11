"""Run 249: GAS18, a momentum-conserving walker gas on the 18-neighbour cubic lattice.

Why: on the 6-neighbour lattice of physics, a walker that carries y-momentum moves along y, so it never
leaves its x-plane. Any momentum-conserving local rule there conserves the y-momentum of every x-plane
separately (a spurious invariant; the momentum flux tensor sum_c c_x c_y is 0), so momentum cannot
spread sideways (zero shear viscosity). The smallest cubic velocity set whose 4th-rank moment can be
made isotropic is the 6 faces + 12 edges (D3Q18), with weights w_face = 2 w_edge (textbook lattice-gas /
lattice-Boltzmann fact).

Rules:
- velocities V (18), weights W: face 1/12, edge 1/24 (sum 1). A walker streams by its velocity.
- collisions: random disjoint pairs in a cell; the pair's ordered velocities are redrawn inside the set of
  ordered pairs with the same total momentum, with probability proportional to w_i w_j. That kernel is
  symmetric with respect to the product measure, so equilibrium is: each walker independently has
  velocity c with probability w_c. Momentum and number are conserved exactly.
- scramble at conversion: new velocity drawn from w_c (1 + 2 c.v), mean exactly v (needs |c.v| <= 1/2).
"""
from __future__ import annotations

import itertools

import numpy as np

from gas import pair_up

FACE = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 1]
EDGE = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2]
V = np.array(FACE + EDGE, np.int64)          # (18, 3)
W = np.array([1 / 12] * 6 + [1 / 24] * 12)    # sum 1
NV = 18



class VelSet:
    """Velocity set + pair-collision tables for any lattice gas of this kind (q6 = physics's 6 neighbours)."""

    def __init__(self, V, W):
        self.V, self.W, self.n = np.asarray(V, np.int64), np.asarray(W, float), len(V)
        n = self.n
        pairs = [(i, j) for i in range(n) for j in range(n)]
        qs = [tuple(self.V[i] + self.V[j]) for i, j in pairs]
        keys = sorted(set(qs))
        fid = {q: m for m, q in enumerate(keys)}
        self.fibre_of = np.array([fid[q] for q in qs], np.int64).reshape(n, n)
        members = [[] for _ in keys]
        for (i, j), q in zip(pairs, qs):
            members[fid[q]].append(i * n + j)
        mx = max(len(m) for m in members)
        self.mem = np.full((len(keys), mx), -1, np.int64)
        self.cum = np.full((len(keys), mx), 2.0)
        for f, m in enumerate(members):
            w = np.array([self.W[p // n] * self.W[p % n] for p in m])
            self.mem[f, :len(m)] = m
            self.cum[f, :len(m)] = np.cumsum(w) / w.sum()
            self.cum[f, len(m) - 1] = 1.0
        # scramble with mean v: w_c (1 + s c.v), s = 1 / (sum_c w_c c_x^2)
        self.s = 1.0 / float((self.W * self.V[:, 0] ** 2).sum())

    def collide(self, cell, vel, rng, rounds=1):
        n = self.n
        for _ in range(rounds):
            a, b = pair_up(cell, rng)
            if a.size == 0:
                continue
            f = self.fibre_of[vel[a], vel[b]]
            pick = (rng.random(a.size)[:, None] >= self.cum[f]).sum(axis=1)
            p = self.mem[f, pick]
            vel[a] = p // n
            vel[b] = p % n

    def draw(self, n, rng, v=None):
        if v is None:
            return rng.choice(self.n, n, p=self.W)
        p = self.W[None, :] * (1 + self.s * (v @ self.V.T))
        assert p.min() >= -1e-12, 'scramble: velocity too large for this set'
        return (rng.random(n)[:, None] >= np.cumsum(p, axis=1)).sum(axis=1).clip(0, self.n - 1)


# fibres: ordered pairs (i, j) grouped by total momentum
_pairs = [(i, j) for i in range(NV) for j in range(NV)]
_q = [tuple(V[i] + V[j]) for i, j in _pairs]
_keys = sorted(set(_q))
_fid = {q: n for n, q in enumerate(_keys)}
FIBRE_OF = np.array([_fid[q] for q in _q], np.int64).reshape(NV, NV)
_members = [[] for _ in _keys]
for (i, j), q in zip(_pairs, _q):
    _members[_fid[q]].append(i * NV + j)
MAXF = max(len(m) for m in _members)
MEM = np.full((len(_keys), MAXF), -1, np.int64)
CUM = np.full((len(_keys), MAXF), 2.0)
for f, m in enumerate(_members):
    w = np.array([W[p // NV] * W[p % NV] for p in m])
    MEM[f, :len(m)] = m
    CUM[f, :len(m)] = np.cumsum(w) / w.sum()
    CUM[f, len(m) - 1] = 1.0


def collide18(cell, vel, rng, rounds=1):
    for _ in range(rounds):
        a, b = pair_up(cell, rng)
        if a.size == 0:
            continue
        f = FIBRE_OF[vel[a], vel[b]]
        u = rng.random(a.size)
        pick = (u[:, None] >= CUM[f]).sum(axis=1)
        p = MEM[f, pick]
        vel[a] = p // NV
        vel[b] = p % NV


def draw18(n, rng, v=None):
    """Velocities from w_c (1 + 2 c.v), v an (n, 3) array; v = None gives the equilibrium w_c."""
    if v is None:
        return rng.choice(NV, n, p=W)
    p = W[None, :] * (1 + 2 * (v @ V.T))
    assert p.min() >= -1e-12, 'scramble18 needs |c.v| <= 1/2'
    u = rng.random(n)
    return (u[:, None] >= np.cumsum(p, axis=1)).sum(axis=1).clip(0, NV - 1)


def momentum18(vel):
    return np.bincount(vel, minlength=NV) @ V


def check_tables():
    """Self-test: every fibre member has the fibre's momentum; equilibrium moments."""
    for f, m in enumerate(_members):
        q = {tuple(V[p // NV] + V[p % NV]) for p in m}
        assert len(q) == 1
    M2 = np.einsum('c,ci,cj->ij', W, V, V)
    M4 = np.einsum('c,ci,cj,ck,cl->ijkl', W, V, V, V, V)
    return dict(fibres=len(_keys), max_fibre=MAXF, second_moment=M2.round(12).tolist(),
                xxxx=float(M4[0, 0, 0, 0]), xxyy=float(M4[0, 0, 1, 1]),
                isotropic_4th=bool(abs(M4[0, 0, 0, 0] - 3 * M4[0, 0, 1, 1]) < 1e-12))


if __name__ == '__main__':
    print(check_tables())


Q18 = VelSet(V, W)
Q6 = VelSet(np.array(FACE, np.int64), np.full(6, 1 / 6))
