import math, sys, os, numpy as np
src = open("cells1095.py").read().split("w = ws = 0.0")[0]; exec(src)
for size in (0.05, 0.025, 0.0125):
    w1 = w2 = 0.0
    for _ in range(100):
        tau = size * rng.normal(size=(3, 3)); Nf = frame_of(tau); M, g = metric(0.0, 0.0, np.zeros(3), Nf); off = ~np.eye(3, dtype=bool)
        w1 = max(w1, np.abs((g - Nf @ Nf.T)[off]).max()); w2 = max(w2, np.abs((g - formula(tau))[off]).max())
    print("turns of size %.4f: tilts against the frame's own products %.1e; against the first-order formula %.1e" % (size, w1, w2))
