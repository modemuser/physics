"""Run 249, Step 2: the rotation check with momentum instead of the label.

World = run 226a (ball of radius R inside a reservoir, matter ball |x| <= a, ticks turn to heat in matter with
probability k, matter rotates rigidly, v = Omega z x x). Motion:
- walk : the existing rule (fresh random direction every step). Conversion = flip. Labels stamped as in run 226.
         This world only validates the code against run 226's exact mean.
- q6   : momentum-conserving gas on the 6-neighbour lattice (pair collisions, VelSet Q6).
- q18  : momentum-conserving gas on the 18-neighbour lattice (VelSet Q18).
For q6/q18 the conversion is 'scramble': the new heat walker's velocity is drawn isotropic in the matter's
rest frame (mean v), the matter takes the recoil. Labels are stamped too (control, same world, same events).
Read-outs per cell (time sums, B blocks): ticks, heat, conversions, labels (Wx, Wy), momentum g = sum of
velocities after collisions (gx, gy), injected momentum at conversions (ix, iy).
Usage: rot.py NAME R a motion --settle T0 --steps S [--k 0.3] [--lam 2] [--Omega w] [--rounds 1] [--seed 1]
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'run226'))
from lattice import Geometry  # noqa: E402

from gas18 import Q6, Q18  # noqa: E402

RES = os.path.join(HERE, 'results')


def live_update(name, payload):
    path = os.path.join(RES, 'live.json')
    try:
        with open(path) as f:
            live = json.load(f)
    except Exception:
        live = {}
    live.setdefault('runs', {})[name] = payload
    live['updated'] = time.strftime('%Y-%m-%d %H:%M:%S')
    tmp = path + f'.{os.getpid()}.tmp'
    with open(tmp, 'w') as f:
        json.dump(live, f)
    os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name'); ap.add_argument('R', type=int); ap.add_argument('a', type=float)
    ap.add_argument('motion', choices=['walk', 'q6', 'q18'])
    ap.add_argument('--settle', type=int, default=1000); ap.add_argument('--steps', type=int, default=2000)
    ap.add_argument('--k', type=float, default=0.3); ap.add_argument('--lam', type=float, default=2.0)
    ap.add_argument('--Omega', type=float, default=None); ap.add_argument('--rounds', type=int, default=1)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--blocks', type=int, default=20)
    ap.add_argument('--live_every', type=int, default=250)
    A = ap.parse_args()
    Om = A.Omega if A.Omega is not None else 0.3 / A.a
    geo = Geometry(A.R, A.a, Omega=Om)
    VS = Q18 if A.motion == 'q18' else Q6
    Vv = VS.V
    rng = np.random.default_rng(A.seed)
    n3, lam = geo.n ** 3, A.lam
    inside, matter = geo.inside, geo.matter
    off = Vv @ geo.stride
    # entry channels: (world cell x, velocity c) with x - c outside; Poisson(lam w_c) per kind per step
    ex, ec, ew = [], [], []
    for c in range(VS.n):
        src = geo.idx - off[c]
        out = ~inside[src]
        ex.append(geo.idx[out]); ec.append(np.full(out.sum(), c)); ew.append(np.full(out.sum(), VS.W[c]))
    ex, ec, ew = np.concatenate(ex), np.concatenate(ec), np.concatenate(ew)
    cumw = np.cumsum(ew) / ew.sum()
    rate = lam * ew.sum()  # mean entries per kind per step
    nt = rng.poisson(lam, geo.N); nh = rng.poisson(lam, geo.N)
    pos = np.concatenate([np.repeat(geo.idx, nt), np.repeat(geo.idx, nh)]).astype(np.int64)
    typ = np.concatenate([np.zeros(nt.sum(), np.uint8), np.ones(nh.sum(), np.uint8)])
    vel = VS.draw(pos.size, rng)
    lab = np.zeros(pos.size, np.int8)
    LX = np.array([0, 1, -1, 0, 0], float); LY = np.array([0, 0, 0, 1, -1], float)
    B = A.blocks
    keys = ('tau', 'eta', 'conv', 'Wx', 'Wy', 'gx', 'gy', 'ix', 'iy')
    acc = {k: np.zeros((B, n3)) for k in keys}
    nB = np.zeros(B, int)
    tor_series = []  # per measured step: net torque injected (z), torque from v only
    gas = A.motion != 'walk'
    timing = []
    t_start = time.perf_counter()
    for step in range(A.settle + A.steps):
        ts = time.perf_counter()
        if not gas:
            vel = rng.integers(0, 6, pos.size)
        pos = pos + off[vel]
        keep = inside[pos]
        pos, typ, lab, vel = pos[keep], typ[keep], lab[keep], vel[keep]
        ni_t, ni_h = rng.poisson(rate), rng.poisson(rate)
        which = np.searchsorted(cumw, rng.random(ni_t + ni_h), side='right').clip(0, ex.size - 1)
        pos = np.concatenate([pos, ex[which]])
        typ = np.concatenate([typ, np.zeros(ni_t, np.uint8), np.ones(ni_h, np.uint8)])
        lab = np.concatenate([lab, np.zeros(ni_t + ni_h, np.int8)])
        vel = np.concatenate([vel, ec[which]])
        measuring = step >= A.settle
        blk = min((step - A.settle) * B // A.steps, B - 1) if measuring else 0
        # conversion
        cand = np.flatnonzero((typ == 0) & matter[pos])
        conv = cand[rng.random(cand.size) < A.k]
        typ[conv] = 1
        if conv.size:
            cp = pos[conv]
            vx, vy = geo.vx[cp], geo.vy[cp]
            u = rng.random(conv.size)
            axx = u < np.abs(vx)
            axy = (~axx) & (u < np.abs(vx) + np.abs(vy))
            Lb = np.zeros(conv.size, np.int8)
            Lb[axx] = np.where(vx[axx] > 0, 1, 2)
            Lb[axy] = np.where(vy[axy] > 0, 3, 4)
            lab[conv] = Lb
            if gas:
                old = vel[conv].copy()
                vel[conv] = VS.draw(conv.size, rng, np.stack([vx, vy, np.zeros(conv.size)], axis=1))
                dP = Vv[vel[conv]] - Vv[old]
                if measuring:
                    acc['ix'][blk] += np.bincount(cp, weights=dP[:, 0], minlength=n3)
                    acc['iy'][blk] += np.bincount(cp, weights=dP[:, 1], minlength=n3)
                    X, Y = geo.X[cp], geo.Y[cp]
                    tor_series.append(((X * dP[:, 1] - Y * dP[:, 0]).sum(), (X * vy - Y * vx).sum(), conv.size))
            if measuring:
                acc['conv'][blk] += np.bincount(cp, minlength=n3)
        if gas:
            VS.collide(pos, vel, rng, A.rounds)
        if measuring:
            heat = typ == 1
            acc['tau'][blk] += np.bincount(pos[~heat], minlength=n3)
            acc['eta'][blk] += np.bincount(pos[heat], minlength=n3)
            lb = np.flatnonzero(lab)
            acc['Wx'][blk] += np.bincount(pos[lb], weights=LX[lab[lb]], minlength=n3)
            acc['Wy'][blk] += np.bincount(pos[lb], weights=LY[lab[lb]], minlength=n3)
            if gas:
                acc['gx'][blk] += np.bincount(pos, weights=Vv[vel, 0], minlength=n3)
                acc['gy'][blk] += np.bincount(pos, weights=Vv[vel, 1], minlength=n3)
            nB[blk] += 1
        timing.append(time.perf_counter() - ts)
        if (step + 1) % A.live_every == 0 or step + 1 == A.settle + A.steps:
            el = time.perf_counter() - t_start
            ms = 1000 * np.mean(timing[-A.live_every:])
            left = (A.settle + A.steps - step - 1) * ms / 1000
            live_update(A.name, dict(step=step + 1, total=A.settle + A.steps, walkers=int(pos.size),
                                     ms_per_step=round(ms, 2), elapsed_min=round(el / 60, 2),
                                     eta_min=round(left / 60, 1), motion=A.motion, R=A.R, a=A.a))
    meta = dict(vars(A), Omega=Om, seconds=time.perf_counter() - t_start, ms_per_step=1000 * float(np.mean(timing)),
                ms_first50=1000 * float(np.mean(timing[:50])), nB=nB.tolist(), walkers_end=int(pos.size))
    if tor_series:
        ts_ = np.array(tor_series, float)
        meta['torque_net_sum'] = float(ts_[:, 0].sum()); meta['torque_v_sum'] = float(ts_[:, 1].sum())
        meta['conv_sum'] = float(ts_[:, 2].sum())
        np.save(os.path.join(RES, f'{A.name}_torque.npy'), ts_)
    np.savez_compressed(os.path.join(RES, f'{A.name}.npz'), nB=nB, **{k: v[:, geo.idx] for k, v in acc.items()})
    with open(os.path.join(RES, f'{A.name}.json'), 'w') as f:
        json.dump(meta, f, indent=1)
    print(json.dumps(meta))


if __name__ == '__main__':
    main()
