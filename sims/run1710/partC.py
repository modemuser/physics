import sys, itertools; sys.path.insert(0, "<local-path>")
import json, math
import numpy as np, sympy as sp
B1 = json.load(open("partB1.json"))
def Q(ms):
    ms = np.array(ms, dtype=float)
    if np.any(ms < 0): return None
    s = np.sum(np.sqrt(ms))
    return float(np.sum(ms)/s**2) if s > 0 else None
def desc(ms):
    ms = sorted(ms, reverse=True)
    return ["%.5g" % m for m in ms]
out = {}
for N in ["9","13","18","25","38"]:
    St = sp.Matrix([[sp.Rational(x) for x in r] for r in B1[N]["St"]])
    d = [float(St[i,i]) for i in range(3)]
    d4 = [float(St[i,i]) for i in range(4)]
    blk = St[:3,:3]; ev = sorted([float(x) for x in np.linalg.eigvalsh(np.array(blk.tolist(), dtype=float))])
    ev4 = sorted([float(x) for x in np.linalg.eigvalsh(np.array(St.tolist(), dtype=float))])
    rows = {
     "diag(1..3) as masses": d,
     "diag(1..3) as amplitudes (m=d^2)": [x*x for x in d],
     "eig 3x3 block as masses": ev,
     "eig 3x3 block as amplitudes (m=e^2)": [x*x for x in ev],
    }
    print("N", N, "S_t diag", [str(St[i,i]) for i in range(4)], "block eig", ["%.5f" % x for x in ev], "4x4 eig", ["%.5f" % x for x in ev4])
    res = {}
    for k, ms in rows.items():
        q = Q(ms)
        pos = [m for m in ms if m > 1e-12]
        hier = (max(ms)/min(pos)) if len(pos) > 1 else None
        zero = sum(1 for m in ms if m <= 1e-12)
        print("   %-40s Q=%s  max/min=%s  zeros=%d  values=%s" % (k, None if q is None else "%.4f" % q, None if hier is None else "%.3g" % hier, zero, ["%.4g" % m for m in ms]))
        res[k] = dict(Q=q, hier=hier, zeros=zero, values=[float(m) for m in ms])
    out[N] = res
json.dump(out, open("partC.json", "w"), indent=1)
