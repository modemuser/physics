"""Run 1069: bound states of one beat of the step in a well of the field, against Schrodinger (see lab_notes.md)."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n, m, Aw, s = 1024, 0.2, 0.02, 30.0; x = np.arange(n) - n // 2; RES = {}

def step1s(R, L, V, sg):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sg * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sg * A.dcl(V) * od / sn

def rest(U):
    Nc, L = A.NL(U); return np.arcsin(np.minimum(Nc / L, 1.0) * np.sin(m * L))

for U0 in (0.002, 1e-5):
    V = U0 + Aw * np.exp(-x ** 2 / (2 * s ** 2))
    B = np.zeros((2 * n, 2 * n), complex)
    for j in range(2 * n):
        R = np.zeros(n, complex); L = np.zeros(n, complex); (R if j < n else L)[j % n] = 1.0
        R, L = A.step1(R, L, V, m, +1); R, L = A.step1(R, L, V, m, -1); B[:, j] = np.concatenate([R, L])
    w, v = np.linalg.eig(B); E = -np.angle(w) / 2; far = float(rest(np.array(U0)))
    wt = np.abs(v[:n]) ** 2 + np.abs(v[n:]) ** 2; wt /= wt.sum(axis=0); inside = wt[np.abs(x) < 4 * s].sum(axis=0)
    sel = np.nonzero((E > 0) & (E < far) & (inside > 0.9))[0]; sel = sel[np.argsort(E[sel])]
    # Schrodinger on the same sites
    h = 1e-3; Minv = np.array([(A.E1(h, m, u) - 2 * A.E1(0.0, m, u) + A.E1(-h, m, u)) / h ** 2 for u in V]); Vp = rest(V)
    kin = np.zeros((n, n))
    for i in range(n):
        a = 0.25 * (Minv[i] + Minv[(i + 1) % n]); b = 0.25 * (Minv[i] + Minv[(i - 1) % n])
        kin[i, i] += a + b; kin[i, (i + 1) % n] -= a; kin[i, (i - 1) % n] -= b
    ws, vs = np.linalg.eigh(kin + np.diag(Vp)); bs = np.nonzero(ws < far)[0]
    print("background %g: rest energy far away %.6f; depth of the well in energy %.6f" % (U0, far, far - Vp.min()))
    print("   bound states of the lattice beat: %d; of Schrodinger: %d" % (len(sel), len(bs)))
    out = []
    for i, k in enumerate(sel):
        R, L = v[:n, k].copy(), v[n:, k].copy(); nrm = np.sqrt((np.abs(R) ** 2 + np.abs(L) ** 2).sum()); R, L = R / nrm, L / nrm
        R1, L1, s1 = step1s(R, L, V, +1); _, _, s2 = step1s(R1, L1, V, -1); S = s1 + s2
        neg = float(-S[S < 0].sum() / S.sum()); neg1 = float(-s1[s1 < 0].sum() / abs(s1.sum()))
        rho = np.abs(R) ** 2 + np.abs(L) ** 2; width = float(np.sqrt((rho * x ** 2).sum() - (rho * x).sum() ** 2))
        line = dict(E=float(E[k]), binding=float(far - E[k]), width=width, neg_beat=neg, neg_step=neg1, total=float(S.sum()), min_amount=float(S.min()))
        if i < len(bs):
            line["binding_S"] = float(far - ws[bs[i]]); rs = vs[:, bs[i]] ** 2; line["profile_diff"] = float(np.abs(rho - rs).sum())
        out.append(line)
        print("   state %d: binding %.6e%s; width %.2f; per beat it writes %.5f, least amount at a site %+.3e, negative share %.2e (per single step %.2e)" % (
            i, line["binding"], (" (Schrodinger %.6e, off by %+.2e; weight differs by %.2e)" % (line["binding_S"], line["binding"] / line["binding_S"] - 1, line["profile_diff"])) if "binding_S" in line else "", width, line["total"], line["min_amount"], neg, neg1), flush=True)
    RES[str(U0)] = out
json.dump(RES, open(os.path.join(HERE, "res_bound.json"), "w"), indent=1)
