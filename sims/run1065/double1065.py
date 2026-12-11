"""Run 1065: the body with spin, single (angle in turn) and double (two halves that change places). See lab_notes.md."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
mode = sys.argv[1]; bg = float(sys.argv[2]) if len(sys.argv) > 2 else 0.002; sys.argv = [sys.argv[0]]
import adopted1023 as A
J = A.J; N = A.N; m, width, g, T = 0.3, 7.0, 0.3, 60
KF = J.KF; kx = 1j * KF.reshape(N, 1, 1)
D = lambda f: np.real(np.fft.ifftn(kx * np.fft.fftn(f)))

def mom_and_weight(fields):
    tot = 0.0; w = 0.0
    for F in fields:
        a = np.abs(np.fft.fftn(F)) ** 2; w += float(a.sum()); tot += float((a.sum(axis=(1, 2)) * KF).sum())
    return tot, w

def rough(fields):
    hi = 0.0; al = 0.0; K = np.maximum(np.maximum(np.abs(KF)[:, None, None], np.abs(KF)[None, :, None]), np.abs(KF)[None, None, :]) > np.pi / 2
    for F in fields:
        a = np.abs(np.fft.fftn(F)) ** 2; hi += float(a[K].sum()); al += float(a.sum())
    return hi / al

C0 = (N // 2,) * 3
u, _ = A.spinor((0.0, 0.0, 0.0), m, bg)
P, M, kept = A.project(*A.packet((0.0, 0.0, 0.0), C0, width, u), m, bg)
halves = [[P, M]]
if mode == "double":
    V0 = np.full((N,) * 3, bg); P1, M1, _ = A.step3(P, M, V0, m, +1, False)
    KX, KY, KZ = np.meshgrid(KF, KF, KF, indexing="ij"); ph = np.exp(1j * A.E_law(np.stack([KX, KY, KZ], axis=-1), m, bg))
    P1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(P1[k])) for k in range(2)]); M1 = np.stack([np.fft.ifftn(ph * np.fft.fftn(M1[k])) for k in range(2)])
    halves = [[P / np.sqrt(2), M / np.sqrt(2)], [P1 / np.sqrt(2), M1 / np.sqrt(2)]]
dx = (J.GX - (N // 2 + 12)); r2 = dx ** 2 + (J.GY - N // 2) ** 2 + (J.GZ - N // 2) ** 2
U0 = bg * (1 + 0.5 * np.exp(-r2 / (2 * 8.0 ** 2))); Uold = U0.copy(); Ucur = U0.copy(); rec = []
allf = lambda hs: [F for h in hs for X in h for F in X]
p0, w0 = mom_and_weight(allf(halves)); P_start = p0 / w0
for t in range(T):
    V = J.avg8(Ucur); s = np.zeros((N,) * 3); new = []
    for i, (Pp, Mm) in enumerate(halves):
        sg = (1 if t % 2 == 0 else -1) if mode == "single" else (1 if i == 0 else -1)
        Pn, Mn, si = A.step3(Pp, Mm, V, m, sg); s += si; new.append([Pn, Mn])
    halves = new[::-1] if mode == "double" else new
    Unew = 2 * V - Uold + 2 * g * s
    pb, w = mom_and_weight(allf(halves)); Pb = pb / w; Pf = -float((Unew * D(V)).sum()) / (2 * g)
    wts = [mom_and_weight([F for X in h for F in X])[1] / w for h in halves]
    rec.append((t, Pb, Pf, Pb + Pf, float(s.sum()), float(-s[s < 0].sum() / abs(s.sum())), rough(allf(halves)), wts[0], float(Unew.min())))
    Uold, Ucur = Ucur, Unew
    if t % 10 == 9:
        print("%s step %2d: body %+.6e total %+.12e; written %+.5f; negative share %.3e; rough %.1e; weight of the first half %.6f" % (mode, t, Pb, Pb + Pf, rec[-1][4], rec[-1][5], rec[-1][6], wts[0]), flush=True)
rec = np.array(rec); moved = np.abs(rec[:, 1] - P_start).max(); drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved; w = rec[10:, 4]
print("%s, background %g: momentum the body gains at most %.4e; total changes by at most %.2e of it" % (mode, bg, moved, drift))
print("   written per step between %+.5f and %+.5f (after step 10), mean %.5f; largest change from one step to the next %.2e of the mean" % (w.min(), w.max(), w.mean(), np.abs(np.diff(w)).max() / abs(w.mean())))
print("   negative share at single sites: mean %.3e, largest %.3e; weight of the first half between %.6f and %.6f; least field %.5f; kept by the projection %.3f" % (rec[:, 5].mean(), rec[:, 5].max(), rec[:, 7].min(), rec[:, 7].max(), rec[:, 8].min(), kept))
json.dump(dict(mode=mode, bg=bg, moved=float(moved), drift=float(drift), rec=rec.tolist()), open(os.path.join(HERE, f"res_{mode}_{bg:g}.json"), "w"))
