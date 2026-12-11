"""Run 1066: the body with spin on both sublattices, dwell sign by the parity of the site. usage: site1066.py site|cell"""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
mode = sys.argv[1]; bg = 0.002; sys.argv = [sys.argv[0]]
import adopted1023 as A
J = A.J; N = A.N; m, width, g, T = 0.3, 7.0, 0.3, 60
KF = J.KF; kx = 1j * KF.reshape(1, N, 1)      # momentum along y: the sign of the dwell depends on x only
D = lambda f: np.real(np.fft.ifftn(kx * np.fft.fftn(f)))
C = (lambda f: 0.5 * (f + J.avg8(f))) if mode == "cell" else (lambda f: f)
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0)      # the step moves first: the half on even sites arrives on odd sites and must meet +theta there

def mom_and_weight(fields):
    tot = 0.0; w = 0.0
    for F in fields:
        a = np.abs(np.fft.fftn(F)) ** 2; w += float(a.sum()); tot += float((a.sum(axis=(0, 2)) * KF).sum())
    return tot, w

C0 = (N // 2,) * 3
u, _ = A.spinor((0.0, 0.0, 0.0), m, bg)
P, M, kept = A.project(*A.packet((0.0, 0.0, 0.0), C0, width, u), m, bg)
V0 = np.full((N,) * 3, bg); P1, M1, _ = A.step3(P, M, V0, m, +1, False)
KX, KY, KZ = np.meshgrid(KF, KF, KF, indexing="ij"); ph = np.exp(1j * A.E_law(np.stack([KX, KY, KZ], axis=-1), m, bg))
P1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(P1[k])) for k in range(2)]); M1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(M1[k])) for k in range(2)])
P = np.where(even, P, P1); M = np.where(even, M, M1)
nrm = np.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); P, M = P / nrm, M / nrm
dy = (J.GY - (N // 2 + 12)); r2 = dy ** 2 + (J.GX - N // 2) ** 2 + (J.GZ - N // 2) ** 2
U0 = bg * (1 + 0.5 * np.exp(-r2 / (2 * 8.0 ** 2))); Uold = U0.copy(); Ucur = U0.copy(); rec = []
p0, w0 = mom_and_weight([P[0], P[1], M[0], M[1]]); P_start = p0 / w0
for t in range(T):
    V = J.avg8(Ucur); Vr = C(V)
    P, M, s_site = A.step3(P, M, Vr, m, sgf); s = C(s_site)
    Unew = 2 * V - Uold + 2 * g * s
    pb, w = mom_and_weight([P[0], P[1], M[0], M[1]]); Pb = pb / w; Pf = -float((Unew * D(V)).sum()) / (2 * g)
    rho = A.density(P, M); we = float(rho[even].sum() / rho.sum())
    negw = float(-s[s < 0].sum() / abs(s.sum())); negs = float(-s_site[s_site < 0].sum() / abs(s_site.sum()))
    rec.append((t, Pb, Pf, Pb + Pf, float(s.sum()), negw, negs, we, float(Unew.min())))
    Uold, Ucur = Ucur, Unew
    if t % 10 == 9:
        print("%s step %2d: body %+.6e total %+.12e; written %+.5f; negative share of what is written %.3e (at bare sites %.3e); weight on even sites %.6f" % (mode, t, Pb, Pb + Pf, rec[-1][4], negw, negs, we), flush=True)
rec = np.array(rec); moved = np.abs(rec[:, 1] - P_start).max(); drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved; w = rec[10:, 4]
print("%s: momentum the body gains at most %.4e (start %.3e); total changes by at most %.2e of it" % (mode, moved, P_start, drift))
print("   written per step between %+.5f and %+.5f (after step 10), mean %.5f" % (w.min(), w.max(), w.mean()))
print("   negative share of what is written: mean %.3e, largest %.3e; at bare sites mean %.3e; weight on even sites between %.6f and %.6f; least field %.5f" % (rec[:, 5].mean(), rec[:, 5].max(), rec[:, 6].mean(), rec[:, 7].min(), rec[:, 7].max(), rec[:, 8].min()))
json.dump(dict(mode=mode, moved=float(moved), drift=float(drift), rec=rec.tolist()), open(os.path.join(HERE, f"res_{mode}.json"), "w"))
