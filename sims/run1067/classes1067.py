"""Run 1067: in the step on the links, is 'sign of the four times parity of the site' kept? (see lab_notes.md)"""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R41 = os.path.join(HERE, "..", "run1041")
exec(open(os.path.join(R41, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0])
rng = np.random.default_rng(1067)
x = np.arange(N); par = (1 - 2 * (x % 2))[:, None, None] * np.ones((N, N, N))          # parity of the site (x; all three coordinates change together)
cls = chi[:, None, None, None] * par[None]                                              # +1 or -1 for every link amplitude
phi = rng.standard_normal((8, N, N, N)) + 1j * rng.standard_normal((8, N, N, N)); phi[cls < 0] = 0; phi /= np.sqrt((np.abs(phi) ** 2).sum())
U = rng.uniform(0.01, 0.05, (N, N, N)); out = []
for t in range(6):
    w_other = float((np.abs(phi[cls < 0]) ** 2).sum()); w_four = float((np.abs(phi[chi > 0]) ** 2).sum()); w_even = float((np.abs(phi) ** 2).sum(axis=0)[par > 0].sum())
    out.append((t, w_other, w_four, w_even)); print("step %d: weight in the other class %.1e; in the + four %.4f; on even sites %.4f" % out[-1])
    phi = step(phi, U)
per_site = np.count_nonzero(cls[:, 0, 0, 0] > 0); print("amplitudes of one class at a site: %d of 8" % per_site)
json.dump(out, open(os.path.join(HERE, "res_classes.json"), "w"))
