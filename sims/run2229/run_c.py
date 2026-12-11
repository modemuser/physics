"""run2229, third part (written after reading parts one and two): the equal-weight control.

Run 2225's gas showed that even at equal weight (the invariant measure) first meetings of a pair fire above P_eq and
repeat meetings below, while all meetings pooled sit at P_eq. So the kind-by-kind departures must be compared with the
same plate started at equal weight (each chronon's root drawn uniformly and independently, the product measure that
the step keeps), not with zero. Same sites and seeds as run.py / run_b.py.
C1  machine A, L = 8, K = 16, seed 0 sites, arm L, 3,000 ticks, roots uniform at random (3 draws).
C2  machine B (the hop plate), L = 24 and 48, K = 16, roots uniform at random (2 draws each).
Usage: .venv/bin/python sims/run2229/run_c.py > sims/run2229/out_c.txt
"""
import runpy
from pathlib import Path

import numpy as np

G = runpy.run_path(str(Path(__file__).with_name("run.py")), run_name="run2229_lib")
run_A, run_B, random_sites, summary_line, say, hdr = (G[k] for k in ("run_A", "run_B", "random_sites", "summary_line",
                                                                      "say", "hdr"))
N = 240
K = 16
st = random_sites(np.random.default_rng(1000 * 8 + 10 * K + 0), K, 8, 4)
for d in range(3):
    hdr(f"C1 machine A, equal-weight start, draw {d}")
    a0 = np.random.default_rng(900 + d).integers(0, N, N * K)
    res, _ = run_A(f"C1_L8_K16_seed0_armL_equal_weight_draw{d}", "L", 3000, L=8, sites=st, alpha0=a0)
    say(f"C1_draw{d}_summary", summary_line(res))
for L in (24, 48):
    stB = random_sites(np.random.default_rng(5000 + 10 * L + K), K, L, 2)
    for d in range(2):
        hdr(f"C2 hop plate L={L}, equal-weight start, draw {d}")
        r0 = np.random.default_rng(950 + d + L).integers(0, N, N * K)
        res, _ = run_B(f"C2_hop_plate_L{L}_K16_equal_weight_draw{d}", 3000, L, stB, root0=r0)
        say(f"C2_L{L}_draw{d}_summary", summary_line(res, kinds=("same_first", "same_repeat", "cross_first",
                                                                  "cross_repeat", "every_meeting")))
