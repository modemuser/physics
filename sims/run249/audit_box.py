"""Run 249, Step 1: momentum ledger of every event in a closed (periodic) box.

The box is a torus (translation-invariant, no walls, no reservoir), so any momentum drift must come
from the rules themselves. The pair events are run 205's own code (Gravity205._pair_events, unchanged);
the hop and conversion code below repeats run 205's step() without the open boundary.

Momenta tracked:
- P_kin: kinematic momentum, the sum of the walkers' current velocities (WALK: the hop just made;
  GAS: the velocity the walker carries).
- P_lab: a carried vector label (run 226's label, but given to every walker at the start with a net
  bias, so a drift would show). Motion ignores it.
- P_mat: the matter's recoil ledger (what matter must take for walker + matter momentum to balance).
Per event type we record the change of each sum. Usage: audit_box.py [steps] [L]
"""
from __future__ import annotations

import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.expanduser('a private sandbox))
from gravity205 import Gravity205  # noqa: E402

from gas import DIRS, collide, momentum, scramble_draw, walk_redraw  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


class Box(Gravity205):
    """Run 205 world on a torus. motion: 'walk' or 'gas'; conv: 'flip' or 'scramble'; stamp: label stamping."""

    def setup(self, motion, conv, stamp, v, rng_seed):
        self.motion, self.conv_rule, self.stamp, self.v = motion, conv, stamp, np.asarray(v, float)
        r = np.random.default_rng(rng_seed)
        nw = self.typ.size
        # kinematic: at t = 0 velocities are biased like the labels (30 % +x), so P_kin starts large
        vel = r.integers(0, 6, nw)
        vel[r.random(nw) < 0.3] = 0
        self.vel = vel.astype(np.int64)
        # carried labels: a unit vector each, biased: 30 % +x, rest uniform
        lab = r.integers(0, 6, nw)
        lab[r.random(nw) < 0.3] = 0
        self.lab = DIRS[lab].astype(np.int64)
        self.P_mat = np.zeros(3, np.int64)
        self.P_lab_mat = np.zeros(3, np.int64)
        self.ledger = []

    def P(self):
        return momentum(self.vel), self.lab.sum(axis=0)

    def step(self):
        rng, L = self.rng, self.L
        rec = dict(t=self.t + 1)
        Pk0, Pl0 = self.P()
        # 1. hops
        if self.motion == 'walk':
            self.vel = walk_redraw(self.vel.size, rng)
        Pk1, Pl1 = self.P()
        rec['hop'] = dict(kin=(Pk1 - Pk0).tolist(), lab=(Pl1 - Pl0).tolist())
        d = self.vel
        axis = d >> 1
        sign = (1 - 2 * (d & 1)).astype(np.int16)
        self.xyz[axis, np.arange(d.size)] += sign
        self.xyz %= L  # torus: nothing leaves, nothing enters
        # 2. conversion: a tick in a matter cell (every walker just moved) turns to heat w.p. k
        flat = self._flat()
        cand = np.flatnonzero((self.typ == 0) & self.matter_flat[flat])
        conv = cand[rng.random(cand.size) < self.k]
        self.typ[conv] = 1
        self.converted += conv.size
        Pk2a, Pl2a = self.P()
        if conv.size and self.conv_rule == 'scramble':
            old = self.vel[conv].copy()
            self.vel[conv] = scramble_draw(np.full(conv.size, self.v[0]), np.full(conv.size, self.v[1]), rng)
            self.P_mat += momentum(old) - momentum(self.vel[conv])
        if conv.size and self.stamp:
            u = rng.random(conv.size)
            vx, vy = self.v[0], self.v[1]
            new = np.zeros((conv.size, 3), np.int64)
            ax = u < abs(vx)
            ay = (~ax) & (u < abs(vx) + abs(vy))
            new[ax, 0] = int(np.sign(vx)); new[ay, 1] = int(np.sign(vy))
            self.P_lab_mat += self.lab[conv].sum(axis=0) - new.sum(axis=0)
            self.lab[conv] = new
        Pk2, Pl2 = self.P()
        rec['conv'] = dict(n=int(conv.size), kin=(Pk2 - Pk0 - (Pk1 - Pk0)).tolist(), lab=(Pl2 - Pl1).tolist(),
                           kin_plus_matter=(Pk2 + self.P_mat).tolist(), lab_plus_matter=(Pl2 + self.P_lab_mat).tolist())
        # 3. GAS collisions (pair meetings exchange momentum)
        if self.motion == 'gas':
            collide(flat, self.vel, rng)
        Pk3, Pl3 = self.P()
        rec['collide'] = dict(kin=(Pk3 - Pk2).tolist(), lab=(Pl3 - Pl2).tolist())
        # 4. pair events: run 205's own code, unchanged
        heat = self.typ == 1
        self.tc = np.bincount(flat[~heat], minlength=self.N).astype(np.int32)
        self.hc = np.bincount(flat[heat], minlength=self.N).astype(np.int32)
        snap = (self.vel.copy(), self.lab.copy(), self.xyz.copy(), self.typ.copy())
        n_before = int(self.n.sum())
        ev0 = dict(self.events)
        self._pair_events()
        Pk4, Pl4 = self.P()
        untouched = all(np.array_equal(a, b) for a, b in zip(snap, (self.vel, self.lab, self.xyz, self.typ)))
        rec['pairs'] = dict(kin=(Pk4 - Pk3).tolist(), lab=(Pl4 - Pl3).tolist(), walkers_untouched=bool(untouched),
                            splits=self.events['split'] - ev0['split'], merges=self.events['merge'] - ev0['merge'],
                            dnodes=int(self.n.sum()) - n_before)
        rec['P_kin'] = Pk4.tolist(); rec['P_lab'] = Pl4.tolist()
        rec['P_mat'] = self.P_mat.tolist(); rec['P_lab_mat'] = self.P_lab_mat.tolist()
        rec['walkers'] = int(self.typ.size)
        self.ledger.append(rec)
        self.t += 1


def run(motion, conv, stamp, steps, L, v=(0.2, 0.1, 0.0), seed=1):
    b = Box(L=L, rho=4.0, k=0.3, n0=20, q=0.25, merge_rule=1, seed=seed, t_settle=10 ** 9)
    b.setup(motion, conv, stamp, v, seed + 100)
    N = b.typ.size
    b.P0 = momentum(b.vel).tolist()
    t0 = time.perf_counter()
    for _ in range(steps):
        b.step()
    secs = time.perf_counter() - t0
    led = b.ledger
    Pk = np.array([r['P_kin'] for r in led], float)
    hop = np.array([r['hop']['kin'] for r in led], float)
    out = dict(motion=motion, conv=conv, stamp=stamp, steps=steps, L=L, walkers=N, seconds=secs,
               P_kin_start=b.P0, P_kin_after_1=Pk[0].tolist(),
               P_kin_end=Pk[-1].tolist(),
               walkers_constant=all(r['walkers'] == N for r in led),
               conversions=int(sum(r['conv']['n'] for r in led)))
    # per-event totals (sums of |change| over the run, per component)
    for ev in ('hop', 'conv', 'collide', 'pairs'):
        k = np.array([r[ev]['kin'] for r in led], float)
        lb = np.array([r[ev]['lab'] for r in led], float)
        out[f'{ev}_kin_abs_sum'] = np.abs(k).sum(axis=0).tolist()
        out[f'{ev}_lab_abs_sum'] = np.abs(lb).sum(axis=0).tolist()
    out['pairs_walkers_untouched_every_step'] = all(r['pairs']['walkers_untouched'] for r in led)
    out['splits'] = int(sum(r['pairs']['splits'] for r in led)); out['merges'] = int(sum(r['pairs']['merges'] for r in led))
    kpm = np.array([r['conv']['kin_plus_matter'] for r in led])
    lpm = np.array([r['conv']['lab_plus_matter'] for r in led])
    out['kin_plus_matter_drift'] = (np.abs(kpm - kpm[0]).max(axis=0)).tolist()
    out['lab_plus_matter_drift'] = (np.abs(lpm - lpm[0]).max(axis=0)).tolist()
    out['P_lab_start'] = led[0]['P_lab']; out['P_lab_end'] = led[-1]['P_lab']
    out['P_mat_end'] = led[-1]['P_mat']; out['P_lab_mat_end'] = led[-1]['P_lab_mat']
    # WALK: autocorrelation of P_kin between consecutive steps (after step 1)
    x = Pk[1:, 0]
    out['P_kin_x_lag1_corr'] = float(np.corrcoef(x[:-1], x[1:])[0, 1])
    out['P_kin_x_sd'] = float(x.std()); out['P_kin_x_sd_expected_iid'] = float(np.sqrt(N / 3))
    out['hop_momentum_to_lattice_per_step_rms'] = float(np.sqrt((hop[1:] ** 2).sum(axis=1).mean()))
    return out


if __name__ == '__main__':
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 21
    res = {}
    for name, args in (('walk_flip', ('walk', 'flip', False)), ('walk_stamp', ('walk', 'flip', True)),
                       ('gas_flip', ('gas', 'flip', False)), ('gas_scramble', ('gas', 'scramble', True))):
        res[name] = run(*args, steps, L)
        print(name, json.dumps(res[name]), flush=True)
    with open(os.path.join(HERE, 'results', 'audit_box.json'), 'w') as f:
        json.dump(res, f, indent=1)
