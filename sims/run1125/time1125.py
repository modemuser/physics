"""Run 1125: field and flow with one shared energy, in time (see lab_notes.md)."""
import math, json, numpy as np
N = 64; G = np.indices((N,) * 3).astype(float); KF = 2 * np.pi * np.fft.fftfreq(N); SHP = ((N, 1, 1), (1, N, 1), (1, 1, N))
Ds = [lambda f, sh=sh: np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f))) for sh in SHP]              # slopes through the box's waves, for the momentum
D = lambda f, a: (np.roll(f, -2, axis=a) - np.roll(f, 2, axis=a)) / 4                                           # the lattice's difference over two cells
def avg8(f):
    for ax in range(3): f = 0.5 * (np.roll(f, 1, axis=ax) + np.roll(f, -1, axis=ax))
    return f
g = 0.3; gF = -4 * g; lump = lambda c, w2: np.exp(-sum((G[i] - c[i]) ** 2 for i in range(3)) / w2)
def forces(U, F):
    dF = [[D(F[i], j) for j in range(3)] for i in range(3)]                # dF[i][j] = D_j F_i
    div = dF[0][0] + dF[1][1] + dF[2][2]; q1 = sum(dF[i][j] ** 2 for i in range(3) for j in range(3)); q2 = sum(dF[j][i] * dF[i][j] for i in range(3) for j in range(3)) - div ** 2
    dEdU = (15 / 8 * q1 - 7 / 4 * q2) / (8 * g); dEdF = []
    for i in range(3):       # E = (1/8g) sum U [...]; dE/dF_i = (1/8g) [ (15/8) 2 D^T_j (U D_j F_i) - (7/4) ( 2 D^T_j (U D_i F_j) - 2 D^T_i (U div) ) ],  D^T = -D
        t1 = -sum(D(U * dF[i][j], j) for j in range(3)); t2 = -sum(D(U * dF[j][i], j) for j in range(3)); t3 = -D(U * div, i)
        dEdF.append((15 / 8 * 2 * t1 - 7 / 4 * (2 * t2 - 2 * t3)) / (8 * g))
    return dEdU, dEdF
def run(write_U=True, steps=40):
    U0 = 0.3 * lump((30, 32, 32), 72.0); U1 = 0.3 * lump((30.6, 32.3, 31.8), 72.0)
    cs = ((36, 30, 33), (33, 36, 30), (29, 33, 36)); mv = ((0.4, -0.2, 0.3), (-0.3, 0.5, 0.2), (0.2, 0.3, -0.5))
    F0 = [0.05 * lump(c, 60.0) for c in cs]; F1 = [0.05 * lump(tuple(c[k] + m_[k] for k in range(3)), 60.0) for c, m_ in zip(cs, mv)]; rec = []; big = 0.0
    for t in range(steps):
        dEdU, dEdF = forces(U1, F1); U2 = 2 * avg8(U1) - U0 + (2 * g * (-dEdU) if write_U else 0.0); F2 = [2 * avg8(F1[i]) - F0[i] + 2 * gF * (-dEdF[i]) for i in range(3)]
        pU = np.array([-float((U2 * d_(U1)).sum()) / (2 * g) for d_ in Ds]); pF = sum(np.array([-float((F2[i] * d_(F1[i])).sum()) / (2 * gF) for d_ in Ds]) for i in range(3))
        rec.append(np.concatenate([pU, pF])); U0, U1 = U1, U2; F0, F1 = F1, F2; big = max(big, np.abs(U1).max(), max(np.abs(f).max() for f in F1))
    return np.array(rec), big
OUT = {}
for name, w in (("with what the flow writes into the field", True), ("without it", False)):
    rec, big = run(w); tot = rec[:, :3] + rec[:, 3:]; sc = np.abs(rec[0, :3]).max()
    print("%s: U's momentum at the start %s; over 40 steps U's changes by %s, the flow's by %s, the sum by %s (all over U's largest %.3f); largest field value %.3f" % (name, np.round(rec[0, :3], 4), np.array2string(np.abs(rec[:, :3] - rec[0, :3]).max(0) / sc, precision=2), np.array2string(np.abs(rec[:, 3:] - rec[0, 3:]).max(0) / sc, precision=2), np.array2string(np.abs(tot - tot[0]).max(0) / sc, precision=2), sc, big), flush=True)
    OUT[name] = [(np.abs(rec[:, :3] - rec[0, :3]).max(0) / sc).tolist(), (np.abs(rec[:, 3:] - rec[0, 3:]).max(0) / sc).tolist(), (np.abs(tot - tot[0]).max(0) / sc).tolist()]
json.dump(OUT, open("res.json", "w"), indent=1)
