"""Run 1069, second attempt: the body on both sublattices (dwell sign = parity of the site), its bound states of one
phase per step in a well of the field, against Schrodinger; what they write."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n, m, Aw, s = 1024, 0.2, 0.02, 30.0; x = np.arange(n) - n // 2; sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0); RES = {}
C = lambda f: f / 2 + (np.roll(f, 1) + np.roll(f, -1)) / 4

def stepT(R, L, V):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sgf * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sgf * A.dcl(V) * od / sn

def rest(U):
    Nc, L = A.NL(U); return np.arcsin(np.minimum(Nc / L, 1.0) * np.sin(m * L))

for U0 in (0.002, 1e-5, 1e-8):
    V = U0 + Aw * np.exp(-x ** 2 / (2 * s ** 2))
    Tm = np.zeros((2 * n, 2 * n), complex)
    for j in range(2 * n):
        R = np.zeros(n, complex); L = np.zeros(n, complex); (R if j < n else L)[j % n] = 1.0
        R, L, _ = stepT(R, L, V); Tm[:, j] = np.concatenate([R, L])
    w, v = np.linalg.eig(Tm); E = -np.angle(w); far = float(rest(np.array(U0)))
    wt = np.abs(v[:n]) ** 2 + np.abs(v[n:]) ** 2; wt /= wt.sum(axis=0); inside = wt[np.abs(x) < 4 * s].sum(axis=0)
    sel = np.nonzero((E > 0) & (E < far) & (inside > 0.9))[0]; sel = sel[np.argsort(E[sel])]
    h = 1e-3; Minv = np.array([(A.E1(h, m, u) - 2 * A.E1(0.0, m, u) + A.E1(-h, m, u)) / h ** 2 for u in V]); Vp = rest(V)
    kin = np.zeros((n, n))
    for i in range(n):
        a = 0.25 * (Minv[i] + Minv[(i + 1) % n]); b = 0.25 * (Minv[i] + Minv[(i - 1) % n])
        kin[i, i] += a + b; kin[i, (i + 1) % n] -= a; kin[i, (i - 1) % n] -= b
    ws, vs = np.linalg.eigh(kin + np.diag(Vp)); bs = np.nonzero(ws < far)[0]
    print("background %g: rest energy far away %.6f; bound states of the step: %d; of Schrodinger: %d" % (U0, far, len(sel), len(bs)))
    out = []
    for i, k in enumerate(sel):
        R, L = v[:n, k].copy(), v[n:, k].copy(); nrm = np.sqrt((np.abs(R) ** 2 + np.abs(L) ** 2).sum()); R, L = R / nrm, L / nrm
        rho = np.abs(R) ** 2 + np.abs(L) ** 2; we = float(rho[::2].sum())
        R1, L1, s1 = stepT(R, L, V); _, _, s2 = stepT(R1, L1, V)
        neg = lambda q: float(-q[q < 0].sum() / abs(q.sum()))
        line = dict(E=float(E[k]), binding=float(far - E[k]), even=we, total=float(s1.sum()), total_next=float(s2.sum()), neg_bare=neg(s1), neg_box=neg(C(s1)), least_box=float(C(s1).min()), steady=float(np.abs(C(s1) - C(s2)).sum() / abs(s1.sum())))
        if i < len(bs):
            line["binding_S"] = float(far - ws[bs[i]]); line["profile_diff"] = float(np.abs(C(rho) - C(vs[:, bs[i]] ** 2)).sum())
        out.append(line)
        print("   state %d: binding %.6e%s; weight on even sites %.6f" % (i, line["binding"], (" (Schrodinger %.6e, off by %+.2e; weight differs by %.2e)" % (line["binding_S"], line["binding"] / line["binding_S"] - 1, line["profile_diff"])) if "binding_S" in line else "", we))
        print("      writes %.5f per step (next step %.5f; through the box the pattern changes by %.1e of it); negative share bare %.2e, through the box %.2e; least amount through the box %+.3e" % (line["total"], line["total_next"], line["steady"], line["neg_bare"], line["neg_box"], line["least_box"]), flush=True)
    RES[str(U0)] = out
json.dump(RES, open(os.path.join(HERE, "res_body.json"), "w"), indent=1)
