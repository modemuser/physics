"""Run 1060, third part: the negative share of what single sites write, against width and field (64^3)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R41 = os.path.join(HERE, "..", "run1041")
base = open(os.path.join(R41, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
diag = open(os.path.join(R41, "diag1041.py")).read().split("OUT = {}")[0].split("exec(src)")[1]
exec(base.replace("N = 32; m = 0.3", "N = 64; m = 0.3")); exec(diag)
RES = {}
for w in (4.0, 6.0, 8.0, 10.0):
    for U0 in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
        phi, wts, _ = packet(U0, w); tot = sum(parts(phi, np.full((N, N, N), U0)))
        neg = float(-tot[tot < 0].sum() / tot.sum())
        RES[f"{w}_{U0}"] = (neg, float(wts[0, 0, 0]))
        print("width %4.1f, field %g: negative share %.3e (weight in the mode k = 0: %.2f)" % (w, U0, neg, wts[0, 0, 0]), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_limit.json"), "w"), indent=1)
