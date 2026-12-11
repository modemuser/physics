"""Run 226a walker Monte Carlo (MC): the run-205 rules on a ball-shaped box, with a rotating source.

Usage: mc.py NAME R a --steps S --settle T0 [--drift d] [--sink s] [--labels] [--gamma g] [--k k]
Writes results/NAME.npz (time-averaged fields), results/NAME.json (summary) and updates results/live.json.
Rules are those of lattice.py; the MC uses no formula for any field.
"""
from __future__ import annotations

import argparse
import json
import os
import time

import numpy as np

from lattice import DIRS, Geometry

HERE = os.path.dirname(os.path.abspath(__file__))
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
    ap.add_argument('--steps', type=int, default=2000); ap.add_argument('--settle', type=int, default=1000)
    ap.add_argument('--drift', type=float, default=0.0); ap.add_argument('--sink', type=float, default=0.0)
    ap.add_argument('--labels', action='store_true'); ap.add_argument('--gamma', type=float, default=0.0)
    ap.add_argument('--k', type=float, default=0.3); ap.add_argument('--lam', type=float, default=2.0)
    ap.add_argument('--Omega', type=float, default=None); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--live_every', type=int, default=250)
    A = ap.parse_args()
    Om = A.Omega if A.Omega is not None else 0.7 / (A.a * np.sqrt(2))  # |v_x|+|v_y| <= 0.7 in matter
    geo = Geometry(A.R, A.a, Omega=Om, drift=A.drift)
    rng = np.random.default_rng(A.seed)
    n3 = geo.n ** 3
    lam = A.lam
    inside, matter = geo.inside, geo.matter
    biased = np.abs(geo.p - 1 / 6).max(axis=1) > 1e-15
    cum = np.cumsum(geo.p, axis=1)
    vmax = max(np.abs(geo.vx).max(), np.abs(geo.vy).max())
    # boundary bonds: (world cell x, direction d) with x - e_d outside
    bx, bd = [], []
    for d in range(6):
        src = geo.idx - geo.off[d]
        out = ~inside[src]
        bx.append(geo.idx[out]); bd.append(np.full(out.sum(), d))
    bx = np.concatenate(bx); bd = np.concatenate(bd)
    nb = bx.size
    # initial walkers: Poisson(lam) per kind per world cell
    nt = rng.poisson(lam, geo.N); nh = rng.poisson(lam, geo.N)
    pos = np.concatenate([np.repeat(geo.idx, nt), np.repeat(geo.idx, nh)]).astype(np.int64)
    typ = np.concatenate([np.zeros(nt.sum(), np.uint8), np.ones(nh.sum(), np.uint8)])
    lab = np.zeros(pos.size, np.int8)  # 0 none, 1 +x, 2 -x, 3 +y, 4 -y
    LX = np.array([0, 1, -1, 0, 0], np.float64); LY = np.array([0, 0, 0, 1, -1], np.float64)
    B = 10  # blocks for jackknife errors
    keys_acc = ('tau', 'eta', 'Wx', 'Wy', 'conv', 'jtot_x', 'jtot_y', 'jtick_x', 'jtick_y')
    accB = {k: np.zeros((B, n3)) for k in keys_acc}
    nB = np.zeros(B, int)
    nacc = 0
    sx, sy = geo.stride[0], geo.stride[1]
    # per-step loop circulations (z = 0 squares of half-side s), keys into the 2*n3 bincount (x bonds even, y odd)
    c = geo.c
    flat = lambda x, y: (c + x) * sx + (c + y) * sy + c
    loop_s = list(range(2, int((A.R - 1) / np.sqrt(2)) + 1))
    loop_keys, loop_sign = [], []
    for q in loop_s:
        kk, sg = [], []
        for x in range(-q, q):
            kk += [2 * flat(x, -q), 2 * flat(x, q)]; sg += [1, -1]
        for y in range(-q, q):
            kk += [2 * flat(q, y) + 1, 2 * flat(-q, y) + 1]; sg += [1, -1]
        loop_keys.append(np.array(kk)); loop_sign.append(np.array(sg, float))
    series_tot = np.zeros((A.steps, len(loop_s)), np.float32)
    series_tick = np.zeros((A.steps, len(loop_s)), np.float32)
    t_start = time.perf_counter(); t_last = t_start
    timing = []
    for step in range(A.settle + A.steps):
        ts = time.perf_counter()
        nw = pos.size
        # 1. hops (type-blind; biased only on drift cells)
        d = rng.integers(0, 6, nw)
        if biased.any():
            bw = np.flatnonzero(biased[pos])
            u = rng.random(bw.size)
            d[bw] = (u[:, None] >= cum[pos[bw]]).sum(axis=1).clip(0, 5)
        old = pos
        pos = old + geo.off[d]
        measuring = step >= A.settle
        if measuring:
            blk = min((step - A.settle) * B // A.steps, B - 1)
            acc = {k: v[blk] for k, v in accB.items()}
        if measuring:
            # net bond currents: +x hop from o -> bond (o,x) +1; -x hop from o -> bond (o-ex, x) -1
            mxp, mxm, myp, mym = d == 0, d == 1, d == 2, d == 3
            keys = np.concatenate([2 * old[mxp], 2 * (old[mxm] - sx), 2 * old[myp] + 1, 2 * (old[mym] - sy) + 1])
            w = np.concatenate([np.ones(mxp.sum()), -np.ones(mxm.sum()), np.ones(myp.sum()), -np.ones(mym.sum())])
            tk = np.concatenate([typ[mxp], typ[mxm], typ[myp], typ[mym]]) == 0
            jt = np.bincount(keys, weights=w, minlength=2 * n3)
            jk = np.bincount(keys[tk], weights=w[tk], minlength=2 * n3)
            acc['jtot_x'] += jt[0::2]; acc['jtot_y'] += jt[1::2]
            acc['jtick_x'] += jk[0::2]; acc['jtick_y'] += jk[1::2]
            i_s = step - A.settle
            for li in range(len(loop_s)):
                series_tot[i_s, li] = (jt[loop_keys[li]] * loop_sign[li]).sum()
                series_tick[i_s, li] = (jk[loop_keys[li]] * loop_sign[li]).sum()
        # 2. exits
        keep = inside[pos]
        pos, typ, lab, d = pos[keep], typ[keep], lab[keep], d[keep]
        # 3. entries from the reservoir (Poisson per kind), unlabelled
        ni_t = rng.poisson(nb * lam / 6); ni_h = rng.poisson(nb * lam / 6)
        which = rng.integers(0, nb, ni_t + ni_h)
        pos = np.concatenate([pos, bx[which]])
        typ = np.concatenate([typ, np.zeros(ni_t, np.uint8), np.ones(ni_h, np.uint8)])
        lab = np.concatenate([lab, np.zeros(ni_t + ni_h, np.int8)])
        d = np.concatenate([d, bd[which]])
        # 3b. label decay acts on carried labels only, before new stamps (matches W = (1-g) P W + v s)
        if A.gamma and A.labels:
            lb = np.flatnonzero(lab)
            lab[lb[rng.random(lb.size) < A.gamma]] = 0
        # 4. conversion in matter (every walker hopped, so every tick in matter just arrived)
        cand = np.flatnonzero((typ == 0) & matter[pos])
        if cand.size:
            kk = np.full(cand.size, A.k)
            if A.sink:
                cp = pos[cand]
                ev = DIRS[d[cand], 0] * geo.vx[cp] + DIRS[d[cand], 1] * geo.vy[cp]
                kk = A.k * (1 - A.sink * ev / vmax)
            conv = cand[rng.random(cand.size) < kk]
            typ[conv] = 1
            if A.labels and conv.size:
                cp = pos[conv]
                vx, vy = geo.vx[cp], geo.vy[cp]
                u = rng.random(conv.size)
                ax_x = u < np.abs(vx)
                ax_y = (~ax_x) & (u < np.abs(vx) + np.abs(vy))
                L = np.zeros(conv.size, np.int8)
                L[ax_x] = np.where(vx[ax_x] > 0, 1, 2)
                L[ax_y] = np.where(vy[ax_y] > 0, 3, 4)
                lab[conv] = L
            if measuring:
                acc['conv'] += np.bincount(pos[conv], minlength=n3)
        # 5. occupancy
        if measuring:
            heat = typ == 1
            acc['tau'] += np.bincount(pos[~heat], minlength=n3)
            acc['eta'] += np.bincount(pos[heat], minlength=n3)
            if A.labels:
                lb = np.flatnonzero(lab)
                acc['Wx'] += np.bincount(pos[lb], weights=LX[lab[lb]], minlength=n3)
                acc['Wy'] += np.bincount(pos[lb], weights=LY[lab[lb]], minlength=n3)
            nacc += 1
            nB[blk] += 1
        timing.append(time.perf_counter() - ts)
        if (step + 1) % A.live_every == 0 or step + 1 == A.settle + A.steps:
            now = time.perf_counter()
            done = step + 1
            per = np.mean(timing[-A.live_every:])
            payload = dict(step=done, total=A.settle + A.steps, walkers=int(pos.size), ms_per_step=1e3 * per,
                           eta_min=(A.settle + A.steps - done) * per / 60, R=A.R, a=A.a, drift=A.drift,
                           sink=A.sink, labels=A.labels, gamma=A.gamma, Omega=Om, k=A.k,
                           elapsed_min=(now - t_start) / 60)
            if nacc:
                fl = {k: v.sum(axis=0)[geo.idx] / nacc for k, v in accB.items()}
                U = (fl['eta'] - fl['tau']) / lam
                rr = geo.r[geo.idx]
                Rr = np.rint(rr).astype(int); ok = ~matter[geo.idx]
                cnt = np.bincount(Rr[ok], minlength=A.R + 2)
                prof = np.bincount(Rr[ok], weights=U[ok], minlength=A.R + 2) / np.maximum(cnt, 1)
                payload['U_profile'] = prof.tolist()
                if A.labels:
                    X, Y = geo.X[geo.idx], geo.Y[geo.idx]
                    rc = np.hypot(X, Y)
                    Wphi = 2 / lam * (-Y * fl['Wx'] + X * fl['Wy']) / np.where(rc > 0, rc, 1)
                    eq = ok & (np.abs(geo.Z[geo.idx]) <= 1) & (rc > 0)
                    Rc = np.rint(rc).astype(int)
                    c2 = np.bincount(Rc[eq], minlength=A.R + 2)
                    payload['Wphi_eq'] = (np.bincount(Rc[eq], weights=Wphi[eq], minlength=A.R + 2) / np.maximum(c2, 1)).tolist()
            live_update(A.name, payload)
            t_last = now
    fields = {k: v[:, geo.idx].astype(np.float64) for k, v in accB.items()}  # block SUMS
    np.savez_compressed(os.path.join(RES, f'{A.name}.npz'), nB=nB, loop_s=np.array(loop_s),
                        series_tot=series_tot, series_tick=series_tick, **fields)
    summ = dict(vars(A), Omega=Om, N=geo.N, steps_measured=nacc, walkers_end=int(pos.size),
                ms_per_step_mean=1e3 * float(np.mean(timing)), ms_first10=[1e3 * x for x in timing[:10]],
                minutes=(time.perf_counter() - t_start) / 60)
    with open(os.path.join(RES, f'{A.name}.json'), 'w') as f:
        json.dump(summ, f, indent=1)
    print(json.dumps({k: summ[k] for k in ('name', 'N', 'steps_measured', 'ms_per_step_mean', 'minutes')}))


if __name__ == '__main__':
    main()
