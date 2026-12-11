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
Vcur = J.avg8(Ucur)
for t in range(T):
    V = Vcur; Vr = C(V)
    Pn, Mn, s_site = A.step3(P, M, Vr, m, sgf); w = C(s_site)
    Unew = 2 * V - Uold + 2 * g * w; Vnew = J.avg8(Unew)
    ov = np.vdot(P[0], Pn[0]) + np.vdot(P[1], Pn[1]) + np.vdot(M[0], Mn[0]) + np.vdot(M[1], Mn[1])
    Eb = -float(np.angle(ov)); Ef = float((Unew * Vnew + Ucur * V - 2 * Vnew * V).sum()) / (4 * g); a_t = float((w * (Vnew - V)).sum())
    P, M = Pn, Mn
    pb, wt = mom_and_weight([P[0], P[1], M[0], M[1]]); Pb = pb / wt; Pf = -float((Unew * D(V)).sum()) / (2 * g)
    rec.append((t, Pb, Pf, Pb + Pf, Eb, Ef, a_t, float(w.sum()), float(-w[w < 0].sum() / abs(w.sum()))))
    Uold, Ucur, Vcur = Ucur, Unew, Vnew
    if t % 10 == 9:
        print("step %2d: momentum total %+.12e; body energy %.8f field energy %+.8e; total energy %+.10f, with the count %+.10f" % (t, Pb + Pf, Eb, Ef, Eb + Ef, Eb + Ef - a_t / 2), flush=True)
rec = np.array(rec); moved = np.abs(rec[:, 1] - P_start).max(); drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved
late = slice(3, None); dEb = np.abs(rec[late, 4] - rec[3, 4]).max(); plain = rec[late, 4] + rec[late, 5]; fixed = plain - rec[late, 6] / 2
d0 = np.abs(plain - plain[0]).max(); d1 = np.abs(fixed - fixed[0]).max()
print("momentum: the body gains at most %.4e; total changes by at most %.2e of it" % (moved, drift))
print("energy: the body's changes by at most %.4e, the field's by %.4e; total changes by at most %.3e (%.2e of the body's change); counted at one instant %.3e (%.2e)" % (dEb, np.abs(rec[late, 5] - rec[3, 5]).max(), d0, d0 / dEb, d1, d1 / dEb))
print("   counted at one instant, total minus its start at steps 10, 20, 40, 60, 79: " + " ".join("%+.2e" % (fixed[i] - fixed[0]) for i in (7, 17, 37, 57, 76)))
print("   negative share of what is written: mean %.2e" % rec[:, 8].mean())
json.dump(dict(moved=float(moved), drift=float(drift), dEb=float(dEb), plain=float(d0), fixed=float(d1), rec=rec.tolist()), open(os.path.join(HERE, "res_energy3d.json"), "w"))
