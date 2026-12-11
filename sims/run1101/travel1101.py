"""Run 1101: a winding that travels along x (see lab_notes.md)."""
import os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "..", "run1080", "long1080.py")).read().split("def energies")[0])
mh = I4; dw = 0.25                                             # light; step() reads these
L = N = 32; beta = 0.5
be = math.asin(math.cos(dw) * math.sin(beta)); m = 2 * math.pi / N * (1 - math.cos(be)) / 2; cperp = math.cos(dw) * math.sqrt(1 - math.sin(beta) ** 2 / 2)
SZ4 = np.kron(S0, SZ)
def states(px, q, size=beta):
    U = np.eye(4 * L, dtype=complex)
    for t in range(N):
        bs = [size * np.array([math.cos(2 * math.pi * ((t + 0.5) / N - q * j / L)), math.sin(2 * math.pi * ((t + 0.5) / N - q * j / L)), 0.0]) for j in range(L)]
        U = step(np.array([px, 0.0, 0.0]), bs) @ U
    w, v = np.linalg.eig(U); E = -np.angle(w) / N; v3 = v.reshape(L, 4, -1)
    smooth = (np.abs(v3.sum(axis=0)) ** 2).sum(axis=0) / L / (np.abs(v3) ** 2).sum(axis=(0, 1))          # share of the state that is the same at every cell
    pick = np.argsort(-smooth)[:4]; o = pick[np.argsort(E[pick])]
    spin = [float(np.real(sum(np.vdot(v3[j, :, i], SZ4 @ v3[j, :, i]) for j in range(L)) / np.vdot(v[:, i], v[:, i]))) for i in o]
    return E[o], smooth[o], np.array(spin)
OUT = {}; p0 = 3 * m / cperp
print("m = %.4e; c' = %.4f; p0 = 3 m / c' = %.4e" % (m, cperp, p0))
for q in (0, 1, -1, 2, -2):
    print("q = %+d" % q)
    for px in (0.0, p0, -p0):
        E, sm, sp = states(px, q); print("   p %+.4f: energies/m %s; smooth share %s; spin along z %s" % (px, np.round(E / m, 3), np.round(sm, 2), np.round(sp, 2)), flush=True)
        OUT["%d_%.4f" % (q, px)] = [(E / m).tolist(), sm.tolist(), sp.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
