"""Run 1093: scan of turns placed round each part of the move (see lab_notes.md)."""
import math, json
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2)); NAME = ("1", "sx", "sy", "sz")
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
def two_steps(p, mu, case):
    G, k0, back, alt, ang = case
    A = [np.block([[part(p[2], 2), Z2], [Z2, part(p[0], 0).conj().T]]), np.block([[part(p[1], 1), Z2], [Z2, part(p[1], 1).conj().T]]), np.block([[part(p[0], 0), Z2], [Z2, part(p[2], 2).conj().T]])]
    mh = rot(np.kron(SY, S0), mu / 2)
    def W(s):
        a = ang * (s if alt else 1); m = I4
        for k in range(3):
            m = (rot(G, a) @ A[k] @ rot(G, -a if back else a) @ m) if k == k0 else A[k] @ m
        return mh @ mh @ m
    return W(-1) @ W(+1)
def energies(p, mu, case): return np.sort(-np.angle(np.linalg.eigvals(two_steps(p, mu, case))) / 2)[2:]
def table(mu, case, h=0.004):
    f = lambda p: float((energies(np.array(p, float), mu, case) ** 2).mean()); M2 = f((0, 0, 0)); g = np.zeros((3, 3)); I = np.eye(3)
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * M2) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    return math.sqrt(max(M2, 0)), g
rng = np.random.default_rng(2); PS = rng.uniform(-1, 1, (20, 3)); OUT = []
for hi, H in enumerate((SX, SY)):
    for si, S in enumerate((S0,) + SIG):
        G = np.kron(H, S)
        for k0 in range(3):
            for back in (True, False):
                for alt in (False, True):
                    case = (G, k0, back, alt, 0.3); row = []
                    for mu in (0.0, 0.3):
                        M, g = table(mu, case); d = np.diag(g); off = max(abs(g[0, 1]), abs(g[0, 2]), abs(g[1, 2]))
                        split = max((lambda E: E[1] - E[0])(energies(p, mu, case)) for p in PS); row.append((M, d, off, split))
                    name = "%s x %-2s round part %d, %s, sign %s" % ("XY"[hi], NAME[si], k0 + 1, "and back " if back else "twice    ", "changes" if alt else "same   ")
                    d0 = row[0][1]; kind = "all alike" if np.ptp(d0) < 1e-6 else "BY AXIS"
                    print("%s | light %s off %.0e split %.0e | mass: rest %.4f %s off %.0e split %.0e | %s" % (name, np.round(d0, 4), row[0][2], row[0][3], row[1][0], np.round(row[1][1], 4), row[1][2], row[1][3], kind))
                    OUT.append([name] + [[float(r[0]), r[1].tolist(), float(r[2]), float(r[3])] for r in row])
json.dump(OUT, open("res.json", "w"))
