"""Run 1021: the lone body that writes more than its mass (see lab_notes.md).
usage: lone1021.py ambient | lone1021.py fall"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1017")); sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
what = sys.argv[1]; OUT = {}


def dtheta(U):
    u = U / 2; c = (1 - u) / (1 + u) ** 3
    return (2 - u) / ((1 + u) ** 4 * np.sqrt(1 - c * c))


if what == "ambient":
    import compact1017 as K
    N = K.N; C = K.C
    g, m, w = 0.3, 0.3, 6
    rho = np.where(K.R2 <= (3 * w) ** 2, np.exp(-K.R2 / (2 * w ** 2)), 0.0); rho /= rho.sum(); body = rho > 0
    for U0 in (0.01, 0.02, 0.04, 0.08):
        Uold = np.full((N, N, N), U0); Ucur = Uold.copy(); W = []; Uc = []
        for t in range(N - 3 * w):
            lam = 0.0 if t < 40 else min(1.0, (t - 40) / 30)
            V = K.avg8(Ucur)
            s = m * rho / (1 + V / 2) ** 2
            if lam > 0:
                sw = np.zeros_like(rho); sw[body] = dtheta(V[body]) * rho[body] * lam
                s = s - (1 if t % 2 == 0 else -1) * sw
            W.append(float(s.sum())); Uc.append(float(V[C]))
            Unew = 2 * V - Uold + 2 * g * s
            Uold, Ucur = Ucur, Unew
        S = float(np.mean(Uc[-20:])); amount = float(np.mean(W[-20:])); clock_part = float(np.mean(W[30:40]))
        formula = 0.0056 * g / (w ** 3 * S ** 2)
        OUT[f"U0_{U0}"] = dict(S=S, amount=amount, clock_part=clock_part, excess=amount - clock_part, formula=formula)
        print(f"U0 = {U0}: smooth field at the centre {S:.4f}; amount {amount:.5f}, without the swing {clock_part:.5f}; "
              f"excess / mass {(amount - clock_part) / m:.5f}; 0.0056 g / (w^3 m S^2) = {formula / m:.5f}; ratio {(amount - clock_part) / formula:.2f}", flush=True)

elif what == "fall":
    import joined1014 as J
    N = J.N; Cw = (N // 2,) * 3
    g, m, width, U0, A, T = 0.0275, 1.2, 7.0, 3e-4, 1e-4, 106
    Uext = U0 + A * np.sin(2 * np.pi * (J.GX - N // 2) / N)                 # steepest at the body; slope 2 pi A / N
    slope = 2 * np.pi * A / N * math.cos(2 * np.pi / N) ** 0               # the mean over the neighbours changes it by 1e-3
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3); mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
    for gg in (g, 0.0):
        P, M = J.project(*J.packet(Cw, width, J.spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)
        Uold = np.zeros((N,) * 3); Ucur = np.zeros((N,) * 3); rec = []
        for t in range(T):
            lam = 0.0 if t < 30 else min(1.0, (t - 30) / 30)
            V = J.avg8(Uext + Ucur); vv = V / 2; sg = 1 if t % 2 == 0 else -1
            Pm, Mm = J.moved(P, M)
            ov = 2 * np.imag(np.conj(Pm[0]) * Mm[0] + np.conj(Pm[1]) * Mm[1])
            s = (m / (1 + vv) ** 2 - lam * sg * dtheta(V)) * ov
            full = (m / (1 + vv) ** 2 - sg * dtheta(V)) * ov                   # the forced amount of this step, whatever is written
            DV = np.real(np.fft.ifftn(1j * J.KF.reshape(N, 1, 1) * np.fft.fftn(V)))
            rho = (abs(P) ** 2).sum(axis=0) + (abs(M) ** 2).sum(axis=0)
            rec.append((t, J.mean_momentum(P, M)[0], float(((J.GX - N // 2) * rho).sum()), float(s.sum()), float(full.sum()), float((full * DV).sum())))
            P, M = J.flip(Pm, Mm, m * (1 - vv) / (1 + vv) + sg * np.arccos((1 - vv) / (1 + vv) ** 3))
            Unew = 2 * J.avg8(Ucur) - Uold + 2 * gg * s
            Uold, Ucur = Ucur, Unew
        rec = np.array(rec)
        res = {}
        for name, lo, hi in (("without the swing", 10, 30), ("with the swing", 70, 104)):
            sel = (rec[:, 0] >= lo) & (rec[:, 0] < hi)
            amount = float(rec[sel, 3].mean()); full = float(rec[sel, 4].mean()); force = float(rec[sel, 5].mean())
            # the momentum and the centre jitter from step to step with the two flip angles; fit even and odd steps apart
            pd, ac = [], []
            for par in (0, 1):
                q = sel & (rec[:, 0] % 2 == par)
                pd.append(np.polyfit(rec[q, 0], rec[q, 1], 1)[0]); ac.append(2 * np.polyfit(rec[q, 0], rec[q, 2], 2)[0])
            pdot = float(np.mean(pd)); acc = float(np.mean(ac))
            res_par = (float(pd[0]), float(pd[1]))
            res[name] = dict(pdot=pdot, acc=acc, amount=amount, full=full, force=force)
            print(f"coupling {gg}: {name} (steps {lo} to {hi}): written {amount:.4f}, forced amount {full:.4f}; gain of momentum per step {pdot:.4e}; "
                  f"sum of (forced amount x slope of the field read) {force:.4e}; ratio {pdot / force:.4f}; acceleration of the centre {acc:.3e}", flush=True)
        step_err = float(np.abs(np.diff(rec[:, 1]) - rec[:-1, 5]).max())
        print(f"   step by step: largest |gain of momentum in a step - (forced amount x slope) of that step| = {step_err:.1e} "
              f"(largest gain in a step {np.abs(np.diff(rec[:, 1])).max():.1e})", flush=True)
        OUT[f"g{gg}"] = res
    a, b = OUT[f"g{g}"], OUT["g0.0"]
    for name in ("without the swing", "with the swing"):
        print(f"own field over none, {name}: forced amount {a[name]['full'] / b[name]['full']:.4f}, gain of momentum {a[name]['pdot'] / b[name]['pdot']:.4f}, "
              f"acceleration of the centre {a[name]['acc'] / b[name]['acc']:.4f}", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"))
