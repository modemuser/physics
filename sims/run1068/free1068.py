"""Run 1068: a free packet on the lattice against Schrodinger's spreading (see lab_notes.md)."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n, U0, T = 8192, 0.002, 2000; x = np.arange(n) - n // 2; V = np.full(n, U0); RES = {}
Nc, L = A.NL(U0)
for m, width in ((0.2, 10.0), (0.2, 20.0), (0.2, 40.0), (0.1, 20.0), (0.4, 20.0)):
    h = 1e-3; Minv = float((A.E1(h, m, U0) - 2 * A.E1(0.0, m, U0) + A.E1(-h, m, U0)) / h ** 2)
    R, Lm = A.packet1(m, U0, 0.0, n // 2, n, width); rho = np.abs(R) ** 2 + np.abs(Lm) ** 2
    s0 = np.sqrt(float((rho * x ** 2).sum())); out = []
    for t in range(1, T + 1):
        R, Lm = A.step1(R, Lm, V, m, 1 if t % 2 == 1 else -1)
        if t in (500, 1000, 2000):
            rho = np.abs(R) ** 2 + np.abs(Lm) ** 2; c = float((rho * x).sum()); s = np.sqrt(float((rho * (x - c) ** 2).sum()))
            ss = np.sqrt(s0 ** 2 + (t * Minv / (2 * s0)) ** 2); g = np.exp(-(x - c) ** 2 / (2 * ss ** 2)); g /= g.sum()
            out.append((t, s, ss, s / ss - 1, float(np.abs(rho - g).sum())))
    RES[f"{m}_{width}"] = dict(Minv=Minv, bare=float(Nc / (m * L ** 2)), s0=float(s0), rec=out)
    print("m %.1f width %2.0f (m x width %.0f): 1/M from the law %.5f, N/(m L^2) %.5f (ratio %.4f); start width %.3f" % (m, width, m * width, Minv, Nc / (m * L ** 2), Minv * m * L ** 2 / Nc, s0))
    for t, s, ss, d, l1 in out:
        print("   step %4d: width %.4f, Schrodinger %.4f, off by %+.2e; profile differs by %.2e" % (t, s, ss, d, l1), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_free.json"), "w"), indent=1)
