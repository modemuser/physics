"""Run 249: momentum bookkeeping for the walker rules.

Two motion rules on the cubic lattice (directions DIRS, opposite of d is d ^ 1):

- WALK (the existing rule, run 205 / Stage 6): every step every walker draws a fresh direction
  uniformly from the 6, independent of everything else. Its kinematic momentum is the hop it just
  made, so each step replaces every walker's momentum by an independent random unit vector.
- GAS (run 249's minimal momentum-conserving change, "M2"): every walker keeps a velocity c (one of
  the 6 unit vectors) and streams along it. In every cell, walkers meet in random pairs; a pair's
  velocities are redrawn uniformly among the ordered pairs with the same total momentum
  (head-on pairs turn to a random axis, perpendicular pairs swap or not, parallel pairs stay).
  Momentum and number are conserved exactly in every collision. Motion stays type-blind.

Conversion at matter (a tick that arrived in a matter cell turns to heat with probability k):
- 'flip'     : type flip only (run 205). Velocity unchanged.
- 'scramble' : heat is scrambled in the matter's rest frame: the new velocity is drawn from
               P(c) = (1 + 3 e_c . v)/6, whose mean is v (needs |v_i| <= 1/3). The matter takes
               the difference old - new (recoil ledger), so walker + matter momentum is conserved.
"""
from __future__ import annotations

import numpy as np

DIRS = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], np.int64)


def walk_redraw(n, rng):
    """WALK: a fresh uniform direction for each of n walkers."""
    return rng.integers(0, 6, n)


def pair_up(cell, rng):
    """Random disjoint pairs of walkers sharing a cell. Returns index arrays (a, b)."""
    n = cell.size
    if n < 2:
        return np.zeros(0, np.int64), np.zeros(0, np.int64)
    perm = rng.permutation(n)
    order = perm[np.argsort(cell[perm], kind='stable')]
    cs = cell[order]
    new_group = np.empty(n, bool)
    new_group[0] = True
    new_group[1:] = cs[1:] != cs[:-1]
    start = np.maximum.accumulate(np.where(new_group, np.arange(n), 0))
    rank = np.arange(n) - start
    i = np.flatnonzero((rank % 2 == 0)[:-1] & (cs[1:] == cs[:-1]))
    return order[i], order[i + 1]


def collide(cell, vel, rng, rounds=2):
    """GAS collisions in place: `rounds` rounds of random pairing per step.
    Ordered pairs with the same total momentum: head-on (total 0) -> 6 choices; perpendicular -> 2
    (keep or swap); parallel -> 1. Redraw uniformly within that set."""
    for _ in range(rounds):
        a, b = pair_up(cell, rng)
        if a.size == 0:
            continue
        va, vb = vel[a], vel[b]
        head = (va ^ 1) == vb
        perp = ((va >> 1) != (vb >> 1))
        nh = int(head.sum())
        if nh:
            new = rng.integers(0, 6, nh)
            vel[a[head]] = new
            vel[b[head]] = new ^ 1
        sw = perp & (rng.random(a.size) < 0.5)
        if sw.any():
            tmp = vel[a[sw]].copy()
            vel[a[sw]] = vel[b[sw]]
            vel[b[sw]] = tmp


def scramble_draw(vx, vy, rng):
    """Velocities drawn from P(c) = (1 + 3 e_c . v)/6 for v = (vx, vy, 0); mean exactly v."""
    n = vx.size
    p = np.empty((n, 6))
    p[:, 0] = 1 + 3 * vx; p[:, 1] = 1 - 3 * vx
    p[:, 2] = 1 + 3 * vy; p[:, 3] = 1 - 3 * vy
    p[:, 4] = 1; p[:, 5] = 1
    p /= 6
    assert p.min() >= -1e-12, 'scramble needs |v_i| <= 1/3'
    u = rng.random(n)
    return (u[:, None] >= np.cumsum(p, axis=1)).sum(axis=1).clip(0, 5)


def momentum(vel):
    """Total kinematic momentum (integer 3-vector) of walkers with velocity indices vel."""
    return np.bincount(vel, minlength=6) @ DIRS
