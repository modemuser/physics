"""Run 1763 part C: joint equidistribution of the Salem phases (k theta_1..k theta_m) on the torus T^m, k up to 1e5."""
import json, numpy as np, mpmath as mp
from run import *
d = json.load(open("results.json")); J = {}
for n in (10, 12, 13):
    mp.mp.dps = 150
    C = cartan(n); M = coxeter(C, orders(n)["bipartite"]); cp = charpoly(M); cyc, sal = split_factors(cp)
    rts = mp.polyroots([int(c) for c in sal.all_coeffs()], maxsteps=3000, extraprec=3000)
    a = sorted([mp.arg(r)/(2*mp.pi) for r in rts if abs(abs(r)-1) < mp.mpf(10)**-40 and mp.im(r) > 0])
    m = len(a); Mod = 2**256
    A = [int(x*mp.mpf(2)**256) for x in a]
    for N in (10**3, 10**4, 10**5):
        fr = np.array([[((k*Ai) % Mod)/Mod for Ai in A] for k in range(1, N+1)], dtype=np.float64)
        for b in (3, 5):
            idx = np.floor(fr*b).astype(int); flat = np.zeros(N, dtype=int)
            for j in range(m): flat = flat*b + idx[:, j]
            cnt = np.bincount(flat, minlength=b**m); e = N/b**m
            chi2 = float(((cnt-e)**2/e).sum()); dof = b**m-1
            J.setdefault("E%d" % n, {})["N=%d, %d^%d cells" % (N, b, m)] = {"empty_cells": int((cnt == 0).sum()), "chi2/dof": chi2/dof, "expected_per_cell": e}
    print("E%d" % n, J["E%d" % n], flush=True)
d["C_joint_equidistribution"] = J
json.dump(d, open("results.json", "w"), indent=1, default=str)
