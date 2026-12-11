"""Run 1101, second pass: list every state that is mostly a long wave (same at every cell, or alternating with the cell's parity)."""
import os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "travel1101.py")).read().split("def states")[0])
par = np.array([1, -1] * (L // 2))
def listing(px, q, size=beta, thr=0.6):
    U = np.eye(4 * L, dtype=complex)
    for t in range(N):
        bs = [size * np.array([math.cos(2 * math.pi * ((t + 0.5) / N - q * j / L)), math.sin(2 * math.pi * ((t + 0.5) / N - q * j / L)), 0.0]) for j in range(L)]
        U = step(np.array([px, 0.0, 0.0]), bs) @ U
    w, v = np.linalg.eig(U); E = -np.angle(w) / N; v3 = v.reshape(L, 4, -1); nrm = (np.abs(v3) ** 2).sum(axis=(0, 1))
    wt = ((np.abs(v3.sum(axis=0)) ** 2).sum(axis=0) + (np.abs((v3 * par[:, None, None]).sum(axis=0)) ** 2).sum(axis=0)) / L / nrm
    keep = np.nonzero(wt > thr)[0]; keep = keep[np.argsort(E[keep])]
    spin = [float(np.real(sum(np.vdot(v3[j, :, i], SZ4 @ v3[j, :, i]) for j in range(L)) / nrm[i])) for i in keep]
    return E[keep], wt[keep], np.array(spin)
p0 = 3 * m / cperp; OUT = {}
for q in (0, 1, 2, -2, 4):
    print("q = %+d" % q)
    for px in (0.0, p0, -p0):
        E, wt, sp = listing(px, q); print("   p %+.4f: %d long-wave states; energies/m %s; spin along z %s" % (px, len(E), np.round(E / m, 3), np.round(sp, 2)), flush=True); OUT["%d_%.4f" % (q, px)] = [(E / m).tolist(), sp.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res2.json"), "w"), indent=1)
