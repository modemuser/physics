"""Run 1066: the body with spin on both sublattices, dwell sign by the parity of the site. usage: site1066.py site|cell"""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
mode = "cell"; bg = 0.002; sys.argv = [sys.argv[0]]
import adopted1023 as A
J = A.J; N = A.N; m, width, g, T = 0.3, 7.0, 0.3, 80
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
Vcur = J.avg8(Ucur); prev = None
ovl = lambda A1, A2: np.vdot(A1[0][0], A2[0][0]) + np.vdot(A1[0][1], A2[0][1]) + np.vdot(A1[1][0], A2[1][0]) + np.vdot(A1[1][1], A2[1][1])
for t in range(T):
    V = Vcur; Vr = C(V)
    Pn, Mn, s_site = A.step3(P, M, Vr, m, sgf); w = C(s_site)
    Unew = 2 * V - Uold + 2 * g * w; Vnew = J.avg8(Unew)
    p1 = -float(np.angle(ovl((P, M), (Pn, Mn)))); p2 = -float(np.angle(ovl(prev, (Pn, Mn)))) if prev is not None else float("nan")
    Ef = float((Unew * Vnew + Ucur * V - 2 * Vnew * V).sum()) / (4 * g); a_t = float((w * (Vnew - V)).sum())
    rec.append((t, p1, p2, Ef, a_t))
    prev = (P, M); P, M = Pn, Mn; Uold, Ucur, Vcur = Ucur, Unew, Vnew
    if t % 20 == 19:
        print("step %2d done" % t, flush=True)
rec = np.array(rec)
p1m = 0.5 * (rec[1:, 1] + rec[:-1, 1]); better = (8 * p1m - rec[1:, 2]) / 6; Efm = 0.5 * (rec[1:, 3] + rec[:-1, 3]); am = 0.5 * (rec[1:, 4] + rec[:-1, 4])
late = slice(3, None); one = (p1m + Efm - am / 2)[late]; two = (better + Efm - am / 2)[late]; dEb = np.abs(p1m[late] - p1m[3]).max()
d1 = np.abs(one - one[0]).max(); d2 = np.abs(two - two[0]).max()
print("body's energy changes by %.4e; total with the one-step reading changes by %.3e (%.2e of that); with the two-step reading %.3e (%.2e); the readings differ by %.3e on average" % (dEb, d1, d1 / dEb, d2, d2 / dEb, (better - p1m)[late].mean()))
print("   one-step, total minus start at steps 10, 20, 40, 60, 78: " + " ".join("%+.2e" % (one[i] - one[0]) for i in (7, 17, 37, 57, 74)))
print("   two-step, total minus start at steps 10, 20, 40, 60, 78: " + " ".join("%+.2e" % (two[i] - two[0]) for i in (7, 17, 37, 57, 74)))
json.dump(dict(dEb=float(dEb), one=float(d1), two=float(d2), rec=rec.tolist()), open(os.path.join(HERE, "res_energy3d.json"), "w"))
