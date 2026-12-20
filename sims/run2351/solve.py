"""run2351 part 2: for which weights of the four types is the 2n piece (place, movers) lower than every filler in
shells 4..8? Linear programme on the exact profiles of run.py; margin maximised with weights in [-1, 1]."""
import json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
res = json.load(open("sims/run2351/results.json"))["0"]
T = ("place", "six", "three", "mover")
def prof(n, t, which):  # which 0 carriers, 1 partners
    v = res[n - 1][t]
    assert len(v) == 1, (n, t, v)
    return np.array(v[0][which])
for which, lab in ((0, "carrier c = a + b"), (1, "partner b")):
    for sign_free in (False, True):
        A, rows = [], []
        for n in range(4, 9):
            for i in ("place", "mover"):
                for f in ("six", "three"):
                    A.append(prof(n, i, which) - prof(n, f, which)); rows.append((n, i, f))
        # maximise m s.t. (pI - pF).w + m <= 0, weights in [lo, 1], sum w = 1 (scale)
        lo = -1 if sign_free else 0
        nA = np.array(A, dtype=float)
        c = np.zeros(5); c[4] = -1
        Aub = np.hstack([nA, np.ones((len(A), 1))]); bub = np.zeros(len(A))
        Aeq = np.array([[1, 1, 1, 1, 0]]); beq = [1]
        r = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=[(lo, 1)] * 4 + [(None, None)])
        w, m = r.x[:4], r.x[4]
        print(f"by {lab}, weights {'free sign' if sign_free else '>= 0'}: best margin {m:+.4f} at w(place, six, three, mover) = {np.round(w, 4)}", flush=True)
        if m > 1e-9:
            for n in range(2, 9):
                e = {t: float(prof(n, t, which) @ w) for t in T if t in res[n - 1] and res[n - 1][t]}
                print(f"    n={n}: " + ", ".join(f"{t} {v:.3f}" for t, v in e.items()), flush=True)
    # one dial: all types weight 1 except one type weighted r
    for t0 in range(4):
        ok = []
        for r_ in np.linspace(-3, 3, 6001):
            w = np.ones(4); w[t0] = r_
            if all((prof(n, i, which) - prof(n, f, which)) @ w < 0 for n in range(4, 9) for i in ("place", "mover") for f in ("six", "three")):
                ok.append(r_)
        print(f"  one dial on {T[t0]} ({lab}): allowed r in " + (f"[{min(ok):.3f}, {max(ok):.3f}] ({len(ok)} of 6001 grid points)" if ok else "nothing"), flush=True)
