"""Run 1041, check after the hostile read: the width test again on 64^3, and the weight of the packet in the mode k = 0."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
base = open(os.path.join(HERE, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
diag = open(os.path.join(HERE, "diag1041.py")).read().split("OUT = {}")[0].split("exec(src)")[1]
OUT = {}
for NN in (32, 64):
    exec(base.replace("N = 32; m = 0.3", "N = %d; m = 0.3" % NN)); exec(diag)
    for U0 in (1e-3, 1e-5):
        for w in (3.0, 4.0, 6.0, 8.0):
            phi, wts, _ = packet(U0, w); p = parts(phi, np.full((N, N, N), U0)); tot = sum(p)
            ex = np.abs(p[2] - p[2].sum() * (np.abs(phi) ** 2).sum(axis=0)).sum() / p[2].sum(); neg = -tot[tot < 0].sum() / tot.sum()
            OUT[f"{NN}_{U0}_{w}"] = (float(ex), float(neg), float(wts[0, 0, 0]))
            print("grid %d^3, field %g, width %g: weight in the mode k = 0: %.2f; pattern over total %.4f; negative share %.2e" % (NN, U0, w, wts[0, 0, 0], ex, neg), flush=True)
json.dump(OUT, open(os.path.join(HERE, "res_check64.json"), "w"), indent=1)
