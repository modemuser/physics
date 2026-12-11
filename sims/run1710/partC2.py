import json, numpy as np, sympy as sp
B1 = json.load(open("partB1.json"))
def Q(ms):
    ms = np.array(ms, float); s = np.sum(np.sqrt(ms)); return float(np.sum(ms)/s**2)
for N in ["9","13","18","25","38"]:
    St = sp.Matrix([[sp.Rational(x) for x in r] for r in B1[N]["St"]])
    ev = np.linalg.eigvalsh(np.array(St.tolist(), float)); ev = [x for x in ev if x > 1e-12]
    # three largest of nonzero
    for k in (3,):
        top = sorted(ev)[-3:] if len(ev) >= 3 else None
        if top is None: print(N, "only", len(ev), "nonzero eigenvalues", ev); continue
        print(N, "nonzero eig of 4x4 (top 3):", ["%.5f"%x for x in top], "Q as masses %.4f, Q as amplitudes %.4f, max/min masses %.3g, amplitudes %.3g" % (Q(top), Q([x*x for x in top]), top[-1]/top[0], (top[-1]/top[0])**2))
