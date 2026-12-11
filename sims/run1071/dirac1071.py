"""Run 1071: bound states of the lattice body against the Dirac equation in the static field (see lab_notes.md)."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n = 1024; x = np.arange(n) - n // 2; sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0); U0 = 0.002; RES = {}
C = lambda f: f / 2 + (np.roll(f, 1) + np.roll(f, -1)) / 4
k = 2 * np.pi * np.fft.fftfreq(n); F = np.fft.fft(np.eye(n), axis=0); Pm = (np.conj(F.T) @ (k[:, None] * F)) / n      # the Fourier derivative -i d/dx as a matrix

def run(name, m, Aw, s):
    def stepT(R, L, V):
        u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0)
        R, L = A.flip_x(R, L, mu / 2); R, L = A.flip_y(R, L, sgf * np.arccos(c)); R, L = A.flip_x(R, L, mu / 2)
        return np.roll(R, 1), np.roll(L, -1)
    V = U0 + Aw * np.exp(-x ** 2 / (2 * s ** 2)); Nc, Lr = A.NL(V)
    rest = np.arcsin(np.minimum(Nc / Lr, 1.0) * np.sin(m * Lr)); far = float(rest[0])
    Tm = np.zeros((2 * n, 2 * n), complex)
    for j in range(2 * n):
        R = np.zeros(n, complex); L = np.zeros(n, complex); (R if j < n else L)[j % n] = 1.0
        R, L = stepT(R, L, V); Tm[:, j] = np.concatenate([R, L])
    w, v = np.linalg.eig(Tm); E = -np.angle(w)
    wt = np.abs(v[:n]) ** 2 + np.abs(v[n:]) ** 2; wt /= wt.sum(axis=0); inside = wt[np.abs(x) < max(4 * s, 40)].sum(axis=0)
    sel = np.nonzero((E > 0) & (E < far) & (inside > 0.9))[0]; sel = sel[np.argsort(E[sel])]
    h = 1e-3; Minv = np.array([(A.E1(h, m, u) - 2 * A.E1(0.0, m, u) + A.E1(-h, m, u)) / h ** 2 for u in V])
    def dirac(Mx, cx):
        Cm = np.diag(cx); K = 0.5 * (Pm @ Cm + Cm @ Pm); H = np.block([[K, np.diag(Mx)], [np.diag(Mx), -K]])
        ws, vs = np.linalg.eigh(H); rho = np.abs(vs[:n]) ** 2 + np.abs(vs[n:]) ** 2
        ins = rho[np.abs(x) < max(4 * s, 40)].sum(axis=0); ok = np.nonzero((ws > 0) & (ws < far) & (ins > 0.9))[0]
        return ws[ok], rho[:, ok]
    d_own = dirac(rest, np.sqrt(rest * Minv)); d_plain = dirac(m * Nc, Nc / Lr)
    kin = np.zeros((n, n))
    for i in range(n):
        a = 0.25 * (Minv[i] + Minv[(i + 1) % n]); b = 0.25 * (Minv[i] + Minv[(i - 1) % n])
        kin[i, i] += a + b; kin[i, (i + 1) % n] -= a; kin[i, (i - 1) % n] -= b
    wsS, vsS = np.linalg.eigh(kin + np.diag(rest))
    far_plain = float((m * Nc)[0])
    print("%s (m %.1f, depth %.2f, width %g): rest energy far %.6f, at the centre %.6f; speed far %.4f, centre %.4f; lattice bound states %d, Dirac %d" % (name, m, Aw, s, far, rest.min(), (Nc / Lr)[0], (Nc / Lr).min(), len(sel), len(d_own[0])))
    out = []
    for i, kk in enumerate(sel[:3]):
        R, L = v[:n, kk], v[n:, kk]; rho = np.abs(R) ** 2 + np.abs(L) ** 2; rho = rho / rho.sum(); b = far - E[kk]
        line = dict(binding=float(b), even=float(rho[::2].sum()))
        msg = "   level %d: binding %.6e" % (i, b)
        if i < len(d_own[0]):
            bo = far - d_own[0][i]; line["dirac_own"] = float(bo); line["w_own"] = float(np.abs(C(rho) - C(d_own[1][:, i])).sum()); msg += "; Dirac, own law %.6e (lattice off by %+.2e, weight differs %.1e)" % (bo, b / bo - 1, line["w_own"])
        if i < len(d_plain[0]):
            bp = far_plain - d_plain[0][i]; line["dirac_plain"] = float(bp); msg += "; Dirac, plain %.6e (%+.2e)" % (bp, b / bp - 1)
        bS = far - wsS[i]
        if bS > 0:
            line["schrodinger"] = float(bS); msg += "; Schrodinger %.6e (%+.2e)" % (bS, b / bS - 1)
        out.append(line); print(msg, flush=True)
    RES[name] = out

run("gentle", 0.2, 0.02, 30.0); run("medium", 0.5, 0.3, 8.0); run("steep", 0.5, 0.3, 3.0)
json.dump(RES, open(os.path.join(HERE, "res_dirac.json"), "w"), indent=1)
