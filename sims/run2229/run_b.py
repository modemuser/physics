"""run2229, second part (written after reading the first results): controls on the disordered plate.

S1  the same plate (L = 8, K = 4 and 16, seed 0 of run.py) with NO firing: does the disorder of the sites alone give
    equal weight at cross-pixel first meetings, and is the repeat meetings' fire deficit a firing effect?
S2  the same plate with firing (arm L) for 12,000 ticks: is the repeat departure stable over time?
S3  arm O on the same plate (K = 16).
Usage: .venv/bin/python sims/run2229/run_b.py > sims/run2229/out_b.txt
"""
import runpy
from pathlib import Path

import numpy as np

G = runpy.run_path(str(Path(__file__).with_name("run.py")), run_name="run2229_lib")
run_A, random_sites, summary_line, say, hdr = G["run_A"], G["random_sites"], G["summary_line"], G["say"], G["hdr"]

L = 8
for K in (4, 16):
    st = random_sites(np.random.default_rng(1000 * L + 10 * K + 0), K, L, 4)     # seed 0 of run.py's scan
    hdr(f"S1 K={K}: no firing (control)")
    res, _ = run_A(f"S1_L8_K{K}_seed0_armnone", "none", 3000, L=L, sites=st)
    say(f"S1_K{K}_none_summary", summary_line(res))
    if K == 16:
        hdr("S2 K=16 arm L, 12,000 ticks")
        res, _ = run_A("S2_L8_K16_seed0_armL_12000", "L", 12000, L=L, sites=st)
        say("S2_summary", summary_line(res))
        hdr("S3 K=16 arm O, 3,000 ticks")
        res, _ = run_A("S3_L8_K16_seed0_armO", "O", 3000, L=L, sites=st)
        say("S3_summary", summary_line(res))
