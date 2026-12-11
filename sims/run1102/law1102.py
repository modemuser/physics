"""Run 1102: scan of the flow-like term of a travelling winding (see lab_notes.md)."""
import os, json, math, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "..", "run1080", "long1080.py")).read().split("def energies")[0])
mh = I4; SZ4 = np.kron(S0, SZ); L = 64; par = np.array([1, -1] * (L // 2))
def listing(px, q, N, size, thr=0.6):
    U = np.eye(4 * L, dtype=complex); j = np.arange(L)
    for t in range(N):
        ph = 2 * math.pi * ((t + 0.5) / N - q * j / L); bs = [size * np.array([math.cos(a), math.sin(a), 0.0]) for a in ph]; U = step(np.array([px, 0.0, 0.0]), bs) @ U
    w, v = np.linalg.eig(U); E = -np.angle(w) / N; v3 = v.reshape(L, 4, -1); nrm = (np.abs(v3) ** 2).sum(axis=(0, 1))
    wt = ((np.abs(v3.sum(axis=0)) ** 2).sum(axis=0) + (np.abs((v3 * par[:, None, None]).sum(axis=0)) ** 2).sum(axis=0)) / L / nrm
    keep = np.nonzero(wt > thr)[0]; return np.sort(E[keep])
def drift(q, N, size, p):
    Ep = listing(p, q, N, size); Em = listing(-p, q, N, size)
    if len(Ep) != 8 or len(Em) != 8: return None
    a, b = Ep[Ep > 0], Em[Em > 0]
    if len(a) != 4 or len(b) != 4: return None
    return (a.mean() - b.mean()) / (2 * p), max(np.ptp(a), np.ptp(b))
OUT = {}
for dwv in (0.25, 0.0):
    dw = dwv
    for size in (0.3, 0.15):
        be = math.asin(math.cos(dw) * math.sin(size)); fac = 1 - math.cos(be)
        for N in (16, 32, 64):
            if (dwv, size) != (0.25, 0.3) and N != 32: continue
            for q in (4, 8, 12, 16, 20, 24, 28, 32):
                k = 2 * math.pi * q / L; wt_ = 2 * math.pi / N; r = [drift(q, N, size, p) for p in (0.03, 0.06)]
                if r[0] is None or r[1] is None: print("dwell %.2f size %.2f N %2d q %2d (k %.3f): not eight long waves" % (dw, size, N, q, k), flush=True); continue
                print("dwell %.2f size %.2f N %2d q %2d (k %.3f, pattern speed %.3f): w %+.4e, %+.4e at the two momenta; spread %.0e; w/(1-cos beta_eff) = %+.4f" % (dw, size, N, q, k, wt_ / k, r[0][0], r[1][0], max(r[0][1], r[1][1]), r[0][0] / fac), flush=True)
                OUT["%s_%s_%d_%d" % (dw, size, N, q)] = [r[0][0], r[1][0], fac]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
