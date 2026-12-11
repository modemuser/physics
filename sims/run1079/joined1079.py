"""Run 1079, T2: body on both sublattices joined to its own field, a bump beside it (run 1073's setup).
usage: joined1079.py adopted|pair nx ny nz"""
import os, sys, json
import numpy as np
kind = sys.argv[1]; axis = tuple(float(v) for v in sys.argv[2:5])
import pair1079 as Q
A = Q.A; J = Q.J; N = J.N; HERE = Q.HERE; S = Q.Step(kind, axis)
bg, m, width, g, T = 0.002, 0.3, 7.0, 0.3, 80
KF = J.KF; kx = 1j * KF.reshape(1, N, 1)
D = lambda f: np.real(np.fft.ifftn(kx * np.fft.fftn(f)))
C = lambda f: 0.5 * (f + J.avg8(f))
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0)
neg = lambda q: float(-q[q < 0].sum() / abs(q.sum()))

def mom_and_weight(fields):
    tot = 0.0; w = 0.0
    for F in fields:
        a = np.abs(np.fft.fftn(F)) ** 2; w += float(a.sum()); tot += float((a.sum(axis=(0, 2)) * KF).sum())
    return tot, w

C0 = (N // 2,) * 3
u, _ = S.spinor((0.0, 0.0, 0.0), m, bg)
P, M = S.project(*A.packet((0.0, 0.0, 0.0), C0, width, u), m, bg)
V0 = np.full((N,) * 3, bg); P1, M1, _ = S.step(P, M, V0, m, +1, False)
KX, KY, KZ = np.meshgrid(KF, KF, KF, indexing="ij"); ph = np.exp(1j * S.E_law(np.stack([KX, KY, KZ], axis=-1), m, bg))
P1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(P1[k])) for k in range(2)]); M1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(M1[k])) for k in range(2)])
P = np.where(even, P, P1); M = np.where(even, M, M1)
nrm = np.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); P, M = P / nrm, M / nrm
spin = lambda F: [float(np.real(np.vdot(F, np.stack([F[1], F[0]])))), float(np.real(np.vdot(F, np.stack([-1j * F[1], 1j * F[0]])))), float(np.real(np.vdot(F, np.stack([F[0], -F[1]]))))]
sp0 = np.array(spin(P)) + np.array(spin(M))
dy = (J.GY - (N // 2 + 12)); r2 = dy ** 2 + (J.GX - N // 2) ** 2 + (J.GZ - N // 2) ** 2
U0 = bg * (1 + 0.5 * np.exp(-r2 / (2 * 8.0 ** 2))); Uold = U0.copy(); Ucur = U0.copy(); rec = []
p0, w0 = mom_and_weight([P[0], P[1], M[0], M[1]]); P_start = p0 / w0
Vcur = J.avg8(Ucur)
print("%s, axis %s: spin of the body at the start %s" % (kind, axis, np.round(sp0, 4)), flush=True)
for t in range(T):
    V = Vcur; Vr = C(V)
    Pn, Mn, s_site = S.step(P, M, Vr, m, sgf); w = C(s_site)
    Unew = 2 * V - Uold + 2 * g * w; Vnew = J.avg8(Unew)
    ov = np.vdot(P[0], Pn[0]) + np.vdot(P[1], Pn[1]) + np.vdot(M[0], Mn[0]) + np.vdot(M[1], Mn[1])
    Eb = -float(np.angle(ov)); Ef = float((Unew * Vnew + Ucur * V - 2 * Vnew * V).sum()) / (4 * g); a_t = float((w * (Vnew - V)).sum())
    P, M = Pn, Mn
    pb, wt = mom_and_weight([P[0], P[1], M[0], M[1]]); Pb = pb / wt; Pf = -float((Unew * D(V)).sum()) / (2 * g)
    rec.append((t, Pb, Pf, Pb + Pf, Eb, Ef, a_t, float(w.sum()), neg(w), neg(s_site), float(Unew.min()), float(np.abs(s_site).max() / abs(s_site.sum())), float(np.abs(w).max() / abs(w.sum()))))
    Uold, Ucur, Vcur = Ucur, Unew, Vnew
    if t % 10 == 9:
        print("step %2d: momentum of the body %+.6e, total %+.12e; written %.5f; taken back, box %.2e, bare sites %.2e; body energy %.8f; least field %.2e" % (t, Pb, Pb + Pf, rec[-1][7], rec[-1][8], rec[-1][9], Eb, rec[-1][10]), flush=True)
rec = np.array(rec); moved = np.abs(rec[:, 1] - P_start).max(); drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved
late = slice(3, None); dEb = np.abs(rec[late, 4] - rec[3, 4]).max(); plain = rec[late, 4] + rec[late, 5]; fixed = plain - rec[late, 6] / 2
d0 = np.abs(plain - plain[0]).max(); d1 = np.abs(fixed - fixed[0]).max()
sp1 = np.array(spin(P)) + np.array(spin(M))
print("momentum: the body gains %+.6e by the end (at most %.4e); total changes by at most %.2e of it" % (rec[-1, 1] - P_start, moved, drift))
print("written per step: mean %.5f, between %.5f and %.5f" % (rec[:, 7].mean(), rec[:, 7].min(), rec[:, 7].max()))
print("taken back: through the box mean %.2e (late steps %.2e); at bare sites mean %.2e" % (rec[:, 8].mean(), rec[40:, 8].mean(), rec[:, 9].mean()))
print("energy: body changes by at most %.4e; total %.3e (%.2e of it); counted at one instant %.3e (%.2e)" % (dEb, d0, d0 / dEb, d1, d1 / dEb))
print("spin at the end %s" % np.round(sp1, 4))
json.dump(dict(kind=kind, axis=axis, gain=float(rec[-1, 1] - P_start), moved=float(moved), drift=float(drift), written=float(rec[:, 7].mean()), neg_box=float(rec[:, 8].mean()), neg_box_late=float(rec[40:, 8].mean()),
               neg_bare=float(rec[:, 9].mean()), dEb=float(dEb), plain=float(d0), fixed=float(d1), spin0=sp0.tolist(), spin1=sp1.tolist(), rec=rec.tolist()),
          open(os.path.join(HERE, "res_joined_%s_%g%g%g.json" % (kind, *axis)), "w"))
