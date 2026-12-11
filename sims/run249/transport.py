"""Run 249: transport coefficients in a periodic box (no matter, no boundary).

Measures, from the decay of one Fourier mode k = 2 pi m / L along x:
- D_tag: a tag (colour) carried by walkers, motion ignores it. This is how U (conversion heat) and run 226's
  labels are transported.
- nu: transverse momentum g_y(x) (shear wave). Only for GAS (WALK forgets momentum in one step).
Each rate Gamma is converted to a coefficient in WALK units: D_eff = (1/6) Gamma / Gamma_walk(k),
Gamma_walk(k) = -ln(1 - (1 - cos k)/3), so the existing walk has D_tag = 1/6 exactly.
Usage: transport.py motion L m steps seeds rounds [x|xy]   (motion: walk, gas, gas18)
"""
from __future__ import annotations

import json
import os
import sys
import time

import numpy as np

from gas import DIRS, collide, scramble_draw
from gas18 import V as V18, collide18, draw18

HERE = os.path.dirname(os.path.abspath(__file__))


def run(motion, L, m, steps, seed, rounds=2, rho=4.0, A_shear=0.25, A_tag=0.5, direction='x'):
    rng = np.random.default_rng(seed)
    N = L ** 3
    nper = rng.poisson(rho, N)
    cell = np.repeat(np.arange(N), nper)
    xyz = np.stack(np.unravel_index(cell, (L, L, L))).astype(np.int64)
    k = 2 * np.pi * m / L
    phase = (lambda q: k * q[0]) if direction == 'x' else (lambda q: k * (q[0] + q[1]))
    tcomp = 1 if direction == 'x' else 2   # transverse component of the shear wave
    sx = np.sin(phase(xyz))
    if motion == 'gas18':
        Vs = V18
        v = np.zeros((cell.size, 3)); v[:, tcomp] = A_shear * sx
        vel = draw18(cell.size, rng, v)
    else:
        assert direction == 'x'
        Vs = DIRS
        vel = scramble_draw(np.zeros(cell.size), A_shear * sx, rng)  # mean velocity (0, vy, 0): a shear wave
    tag = rng.random(cell.size) < 0.5 * (1 + A_tag * sx)
    amp_g, amp_t = [], []
    t0 = time.perf_counter()
    for t in range(steps + 1):
        s = np.sin(phase(xyz))
        gy = (Vs[vel, tcomp] * s).sum() * 2 / N
        tg = (tag * s).sum() * 2 / N
        amp_g.append(gy); amp_t.append(tg)
        if t == steps:
            break
        if motion == 'walk':
            vel = rng.integers(0, 6, cell.size)
        xyz += Vs[vel].T
        xyz %= L
        flat = (xyz[0] * L + xyz[1]) * L + xyz[2]
        if motion == 'gas':
            collide(flat, vel, rng, rounds)
        elif motion == 'gas18':
            collide18(flat, vel, rng, rounds)
    return np.array(amp_g), np.array(amp_t), time.perf_counter() - t0


def fit_rate(a, t0, t1):
    t = np.arange(t0, t1)
    y = a[t0:t1]
    ok = y > 0
    p = np.polyfit(t[ok], np.log(y[ok]), 1, w=y[ok])
    return -p[0]


if __name__ == '__main__':
    motion, L, m, steps, seeds = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    rounds = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    direction = sys.argv[7] if len(sys.argv) > 7 else 'x'
    G, T, secs = [], [], 0.0
    for sd in range(seeds):
        g, tg, s = run(motion, L, m, steps, sd + 1, rounds, direction=direction)
        G.append(g); T.append(tg); secs += s
    G, T = np.mean(G, axis=0), np.mean(T, axis=0)
    k = 2 * np.pi * m / L
    kv = (k, 0, 0) if direction == 'x' else (k, k, 0)
    gw = -np.log(sum(np.cos(kv)) / 3)
    out = dict(motion=motion, L=L, m=m, k=k, direction=direction, steps=steps, seeds=seeds, rounds=rounds, seconds=secs,
               ms_per_step=1000 * secs / (seeds * steps), Gamma_walk=gw)
    # fit windows: skip the kinetic transient (first 10 % of the run or 20 steps), stop at amplitude 0.1 of start
    for name, a in (('tag', T), ('shear', G)):
        a0 = a[0]
        stop = int(np.argmax(a < 0.1 * a0)) if (a < 0.1 * a0).any() else len(a)
        t0 = max(20, len(a) // 10)
        if stop - t0 < 20:
            out[name] = dict(note='decayed too fast', a=a[:40].tolist())
            continue
        rate = fit_rate(a, t0, stop)
        rate2 = fit_rate(a, (t0 + stop) // 2, stop)
        out[name] = dict(Gamma=rate, Gamma_late=rate2, D_eff=rate / gw / 6, D_eff_late=rate2 / gw / 6,
                         window=[t0, stop], a_start=float(a0), a_t0=float(a[t0]))
    out['curve_tag'] = T[::5].tolist(); out['curve_shear'] = G[::5].tolist()
    print(json.dumps({k_: v for k_, v in out.items() if not k_.startswith('curve')}))
    with open(os.path.join(HERE, 'results', f'transport_{motion}_L{L}_m{m}_r{rounds}_{direction}.json'), 'w') as f:
        json.dump(out, f)
