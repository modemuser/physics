"""Run 1041, second diagnostic: how the pattern of the qK part falls with the width of the packet."""
import os, json
import numpy as np
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "diag1041.py")).read().split("OUT = {}")[0]
exec(src)
OUT = {}
for U0 in (1e-3, 1e-5):
    for w in (3.0, 4.0, 6.0, 8.0):
        phi, _, _ = packet(U0, w); p = parts(phi, np.full((N, N, N), U0)); tot = sum(p); ex = np.abs(p[2] - p[2].sum() * (np.abs(phi) ** 2).sum(axis=0)).sum() / p[2].sum()
        neg = -tot[tot < 0].sum() / tot.sum(); OUT[f"{U0}_{w}"] = (float(ex), float(neg))
        print("field %g, width %g: the qK part away from (its total x the weight), sum of sizes over its total: %.4f; share of negative amounts %.2e" % (U0, w, ex, neg))
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_width.json"), "w"), indent=1)
