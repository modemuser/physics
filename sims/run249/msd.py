"""Run 249: tagged-walker diffusion constant from the mean-square displacement (periodic box, unwrapped).
D = slope of <dx^2> / 2 between t1 and t2 (WALK: exactly 1/6). This is the transport of U and of labels.
Usage: msd.py motion L steps rounds seed
"""
from __future__ import annotations

import json
import os
import sys
import time

import numpy as np

from gas import DIRS
from gas18 import Q6, Q18

HERE = os.path.dirname(os.path.abspath(__file__))

if __name__ == '__main__':
    motion, L, steps, rounds, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    rng = np.random.default_rng(seed)
    N = L ** 3
    cell = np.repeat(np.arange(N), rng.poisson(4.0, N))
    xyz = np.stack(np.unravel_index(cell, (L, L, L))).astype(np.int64)
    VS = Q18 if motion == 'q18' else Q6
    vel = VS.draw(cell.size, rng)
    disp = np.zeros((3, cell.size), np.int64)
    msd = []
    t0 = time.perf_counter()
    for t in range(steps):
        if motion == 'walk':
            vel = rng.integers(0, 6, cell.size)
        dv = VS.V[vel].T
        disp += dv
        xyz = (xyz + dv) % L
        if motion != 'walk':
            VS.collide((xyz[0] * L + xyz[1]) * L + xyz[2], vel, rng, rounds)
        msd.append(float((disp.astype(float) ** 2).mean()))  # mean over walkers and the 3 axes = per-axis MSD
    msd = np.array(msd)
    t = np.arange(1, steps + 1)
    out = dict(motion=motion, L=L, steps=steps, rounds=rounds, seed=seed, walkers=int(cell.size),
               seconds=time.perf_counter() - t0)
    for lo in (steps // 4, steps // 2):
        p = np.polyfit(t[lo:], msd[lo:], 1)
        out[f'D_from_{lo}'] = p[0] / 2
        out[f'offset_from_{lo}'] = p[1]
    out['msd_per_axis'] = msd[::max(1, steps // 50)].tolist()
    print(json.dumps({k: v for k, v in out.items() if k != 'msd_per_axis'}))
    with open(os.path.join(HERE, 'results', f'msd_{motion}_L{L}_r{rounds}_s{seed}.json'), 'w') as f:
        json.dump(out, f)
