"""Run 1017: the ripple of period four with the walk itself (see lab_notes.md). usage: walk1017.py"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import joined1014 as J
N = J.N; C = (N // 2, N // 2, N // 2)
AX = np.arange(N) - N // 2


def dtheta(U):
    u = U / 2; c = (1 - u) / (1 + u) ** 3
    return (2 - u) / ((1 + u) ** 4 * np.sqrt(1 - c * c))


def run(lam_end, g=0.0275, m=1.2, width=7.0, U0=3e-4, eps=1e-3, T=105):
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3); mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
    P, M = J.project(*J.packet(C, width, J.spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)
    Uold = np.full((N, N, N), U0); Ucur = Uold.copy(); Uc = []; rec = []
    for t in range(T):
        lam = 0.0 if t < 30 else lam_end * min(1.0, (t - 30) / 30)
        if t == 62:
            S = float(Ucur[C] + Uold[C]) / 2
            mode = np.cos(np.pi * AX / 2)[:, None, None] * np.cos(np.pi * AX / 2)[None, :, None] * np.ones(N)[None, None, :]
            bell = np.exp(-((J.GX - C[0]) ** 2 + (J.GY - C[1]) ** 2 + (J.GZ - C[2]) ** 2) / (2 * width ** 2))
            Ucur = Ucur + eps * S * mode * bell
        if float(Ucur.min()) <= 0:
            print(f"   the field reached flat at step {t}"); break
        uu = Ucur / 2; sg = 1 if t % 2 == 0 else -1
        th = np.arccos((1 - uu) / (1 + uu) ** 3)
        Pm, Mm = J.moved(P, M)
        ov = 2 * np.imag(np.conj(Pm[0]) * Mm[0] + np.conj(Pm[1]) * Mm[1])
        s = (m / (1 + uu) ** 2 - lam * sg * dtheta(Ucur)) * ov
        P, M = J.flip(Pm, Mm, m * (1 - uu) / (1 + uu) + sg * th)
        Uc.append(float(Ucur[C]))
        if t >= 60 and t % 2 == 0:
            S = (Uc[-1] + Uc[-2]) / 2
            rec.append((t, float(ov[C]), S, g * lam * float(ov[C]) / (2 * S ** 1.5), float(s.sum())))
        Unew = 2 * J.avg8(Ucur) - Uold + 2 * g * s
        Uold, Ucur = Ucur, Unew
    U = np.array(Uc)
    r = np.abs(U[8:] - 4 * U[6:-2] + 6 * U[4:-4] - 4 * U[2:-6] + U[:-8]) / 16
    ts = np.arange(8, len(U)) - 4
    sel = ts >= 68
    env = np.sqrt(r[sel][:-1] ** 2 + r[sel][1:] ** 2); tt = ts[sel][:-1]      # even and odd steps hold the two phases of the ripple
    rate = float(np.polyfit(tt, np.log(env + 1e-300), 1)[0])
    kap = float(np.mean([x[3] for x in rec if x[0] >= 68]))
    return dict(lam=lam_end, rate=rate, kappa=kap, first=float(env[0]), last=float(env[-1]), rec=rec, steps=len(U))


if __name__ == "__main__":
    OUT = []
    for lam in (1.0, 0.0):
        t0 = time.time(); r = run(lam); OUT.append(r)
        a, b = r["rec"][4], r["rec"][-1]
        print(f"swing part x {lam}: weight at the centre {a[1]:.3e} -> {b[1]:.3e}, smooth field {a[2]:.3e} -> {b[2]:.3e}, kappa {a[3]:.3f} -> {b[3]:.3f} "
              f"(mean {r['kappa']:.3f}); written {a[4]:.3f} -> {b[4]:.3f}\n"
              f"   the ripple goes from {r['first']:.2e} to {r['last']:.2e} between steps 68 and {r['steps'] - 5}: rate {r['rate']:+.4f} per step"
              f"{', rate / kappa ' + format(r['rate'] / r['kappa'], '.2f') if r['kappa'] else ''}   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_walk.json"), "w"))
