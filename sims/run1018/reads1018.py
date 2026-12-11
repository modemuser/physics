"""Run 1018: what stops the ripple (see lab_notes.md).
usage: N1017=192 reads1018.py cap | N1017=192 reads1018.py floor | N1017=192 reads1018.py arriving | reads1018.py walk | reads1018.py momentum"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1017")); sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import compact1017 as K
N = K.N; C = K.C; AX = K.AX; dtheta = K.dtheta; avg8 = K.avg8


def envelope(U, t_from):
    r = np.abs(U[8:] - 4 * U[6:-2] + 6 * U[4:-4] - 4 * U[2:-6] + U[:-8]) / 16
    ts = np.arange(8, len(U)) - 4
    sel = ts >= t_from
    return ts[sel][:-1], np.sqrt(r[sel][:-1] ** 2 + r[sel][1:] ** 2)


def fixed(g, m, sigma, mode, seed=1e-3, T=None):
    """the body held fixed; mode: site (run 1017), arriving (reads avg U), cap (the two limits), none (no taking back)"""
    rho = np.where(K.R2 <= (3 * sigma) ** 2, np.exp(-K.R2 / (2 * sigma ** 2)), 0.0); rho /= rho.sum(); body = rho > 0
    Uold = np.zeros((N, N, N)); Ucur = np.zeros((N, N, N)); Uc = []; W = []; bag = np.zeros_like(rho); kap = None; cut = 0
    T = T or N - 3 * sigma
    for t in range(T):
        lam = 0.0 if (t < 40 or mode == "none") else min(1.0, (t - 40) / 50)
        if t == 92 and seed:
            S = float(Ucur[C] + Uold[C]) / 2
            kap = g * lam * float(rho[C]) / (2 * S ** 1.5)
            wave = np.cos(np.pi * AX / 2)[:, None, None] * np.cos(np.pi * AX / 2)[None, :, None] * np.ones(N)[None, None, :]
            Ucur = Ucur + seed * S * wave * rho / rho[C]
        V = avg8(Ucur) if mode == "arriving" else Ucur
        s = m * rho / (1 + V / 2) ** 2
        Unew = 2 * avg8(Ucur) - Uold + 2 * g * s
        if lam > 0:
            if mode not in ("cap", "floor") and float(V[body].min()) <= 0:
                print(f"   the field read by the body reached flat at step {t}"); break
            sw = np.zeros_like(rho)
            with np.errstate(divide="ignore", invalid="ignore"):
                sw[body] = np.where(V[body] > 0, dtheta(np.maximum(V[body], 1e-300)), np.inf) * rho[body] * lam
            if t % 2 == 0:                                   # the body takes back
                if mode in ("cap", "floor"):
                    room = np.maximum(Unew, 0) / (2 * g)     # what the site has above flat
                    cut += int((sw[body] > room[body]).sum())
                    sw = np.minimum(sw, room); bag = sw.copy()
                Unew = Unew - 2 * g * sw; s = s - sw
            else:                                            # the body gives
                if mode in ("cap", "floor"):
                    sw = np.minimum(sw, bag)                 # no more than it took
                Unew = Unew + 2 * g * sw; s = s + sw
        if mode == "floor":
            Unew = np.maximum(Unew, 0.0)                     # no value of the field below flat
        Uc.append(float(Ucur[C])); W.append(float(s.sum()))
        Uold, Ucur = Ucur, Unew
    return np.array(Uc), np.array(W), kap, cut


def walk(reads):
    import joined1014 as J
    g, m, width, U0, eps, T = 0.0275, 1.2, 7.0, 3e-4, 1e-3, 105
    Cw = (J.N // 2,) * 3; AXw = np.arange(J.N) - J.N // 2
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3); mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
    P, M = J.project(*J.packet(Cw, width, J.spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)
    Uold = np.full((J.N,) * 3, U0); Ucur = Uold.copy(); Uc = []; kaps = []
    for t in range(T):
        lam = 0.0 if t < 30 else min(1.0, (t - 30) / 30)
        if t == 62:
            S = float(Ucur[Cw] + Uold[Cw]) / 2
            wave = np.cos(np.pi * AXw / 2)[:, None, None] * np.cos(np.pi * AXw / 2)[None, :, None] * np.ones(J.N)[None, None, :]
            bell = np.exp(-((J.GX - Cw[0]) ** 2 + (J.GY - Cw[1]) ** 2 + (J.GZ - Cw[2]) ** 2) / (2 * width ** 2))
            Ucur = Ucur + eps * S * wave * bell
        V = J.avg8(Ucur) if reads == "arriving" else Ucur
        if float(V.min()) <= 0:
            print(f"   the field read by the body reached flat at step {t}"); break
        vv = V / 2; sg = 1 if t % 2 == 0 else -1
        Pm, Mm = J.moved(P, M)
        ov = 2 * np.imag(np.conj(Pm[0]) * Mm[0] + np.conj(Pm[1]) * Mm[1])
        s = (m / (1 + vv) ** 2 - lam * sg * dtheta(V)) * ov
        P, M = J.flip(Pm, Mm, m * (1 - vv) / (1 + vv) + sg * np.arccos((1 - vv) / (1 + vv) ** 3))
        Uc.append(float(Ucur[Cw]))
        if t >= 68 and t % 2 == 0:
            S = (Uc[-1] + Uc[-2]) / 2; kaps.append(g * lam * float(ov[Cw]) / (2 * S ** 1.5))
        Unew = 2 * J.avg8(Ucur) - Uold + 2 * g * s
        Uold, Ucur = Ucur, Unew
    tt, env = envelope(np.array(Uc), 68)
    return float(np.polyfit(tt, np.log(env + 1e-300), 1)[0]), float(np.mean(kaps)), float(env[0]), float(env[-1])


def momentum(case):
    import joined1014 as J
    Nw = J.N; KF = J.KF
    ruler = case == "ruler"; g = 3.0; masses = (0.3, 0.6); t_end = 90
    U0 = 0.02 if ruler else 0.0
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3) if ruler else 0.0
    cA = (Nw / 2 - 15.0, Nw / 2, Nw / 2); cB = (Nw / 2 + 15.0, Nw / 2, Nw / 2)
    kx = 1j * KF.reshape(Nw, 1, 1)
    bodies = []
    for m, c in zip(masses, (cA, cB)):
        mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
        bodies.append(list(J.project(*J.packet(c, 7.0, J.spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)))
    Uold = np.full((Nw,) * 3, U0); Ucur = Uold.copy(); rec = []
    Pb = [J.mean_momentum(*b)[0] for b in bodies]
    for t in range(t_end + 1):
        V = J.avg8(Ucur); vv = V / 2
        th = np.arccos(np.minimum((1 - vv) / (1 + vv) ** 3, 1.0)) if ruler else 0.0
        s = np.zeros((Nw,) * 3); new = []
        for (P, M), m in zip(bodies, masses):
            Pm, Mm = J.moved(P, M)
            s += J.written(Pm, Mm, V, m, "exact", ruler, 1 if t % 2 == 0 else -1)
            new.append(list(J.flip(Pm, Mm, m * (1 - vv) / (1 + vv) + (th if t % 2 == 0 else -th))))
        Unew = 2 * V - Uold + 2 * g * s
        Pn = [J.mean_momentum(*b)[0] for b in new]
        DV = np.real(np.fft.ifftn(kx * np.fft.fftn(V))); DU = np.real(np.fft.ifftn(kx * np.fft.fftn(Ucur)))
        rec.append(dict(t=t, PA=Pb[0], PB=Pb[1], through_mean=Pn[0] + Pn[1] - float((Unew * DV).sum()) / (2 * g),
                        as_1015=Pn[0] + Pn[1] - float((Unew * DU).sum()) / (2 * g), written=float(s.sum())))
        bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
    return rec


if __name__ == "__main__":
    what = sys.argv[1]; OUT = {}
    if what in ("cap", "floor"):
        for sigma in (6, 8):
            U, W, _, cut = fixed(0.3, 0.3, sigma, what, seed=0.0)
            for a, b in ((92, 110), (110, 130), (130, len(U))):
                seg = U[a:b]; S = seg.mean()
                tt, env = envelope(U[:b], a + 4)
                print(f"sigma = {sigma}, steps {a} to {b}: smooth field {S:.3e}, field between {seg.min():.3e} and {seg.max():.3e}; "
                      f"ripple of period four / smooth field {env.mean() / S:.3f}; mean amount / mass {W[a:b].mean() / 0.3:.2f}", flush=True)
            print(f"   sites and steps at which the taking was cut: {cut}", flush=True)
            OUT[f"sigma{sigma}"] = dict(U=U.tolist(), W=W.tolist(), cut=cut)
    elif what == "arriving":
        for sigma in (6, 8, 12):
            res = {}
            for mode in ("none", "site", "arriving"):
                U, W, kap, _ = fixed(0.3, 0.3, sigma, mode)
                tt, env = envelope(U, 100)
                res[mode] = dict(rate=float(np.polyfit(tt, np.log(env + 1e-300), 1)[0]), kappa=kap, amount=float(W[-20:].mean() / 0.3),
                                 swing=float(abs(U[-1] - U[-2]) / (U[-1] + U[-2])))
            OUT[f"sigma{sigma}"] = res
            print(f"sigma = {sigma:2d}: ripple per step: no taking back {res['none']['rate']:+.4f}; reading the field at the site {res['site']['rate']:+.4f} "
                  f"(kappa {res['site']['kappa']:.3f}); reading the arriving field {res['arriving']['rate']:+.4f} (kappa {res['arriving']['kappa']:.3f})\n"
                  f"   mean amount / mass: at the site {res['site']['amount']:.2f}, arriving {res['arriving']['amount']:.2f}; "
                  f"swing / smooth field: {res['site']['swing']:.3f}, {res['arriving']['swing']:.3f}", flush=True)
    elif what == "walk":
        for reads in ("site", "arriving"):
            rate, kap, a, b = walk(reads)
            OUT[reads] = dict(rate=rate, kappa=kap, first=a, last=b)
            print(f"the walk reading the field {'at the site' if reads == 'site' else 'that arrives'}: kappa {kap:.3f}; ripple {a:.2e} -> {b:.2e}, rate {rate:+.4f} per step", flush=True)
    elif what == "momentum":
        for case in ("clock", "ruler"):
            rec = momentum(case); OUT[case] = rec
            gain = max(abs(rec[-1]["PA"] - rec[0]["PA"]), abs(rec[-1]["PB"] - rec[0]["PB"]))
            d1 = max(abs(r["through_mean"] - rec[0]["through_mean"]) for r in rec); d2 = max(abs(r["as_1015"] - rec[0]["as_1015"]) for r in rec)
            print(f"{case}: gain of a body {gain:.4e} (A {rec[-1]['PA']:+.4e}, B {rec[-1]['PB']:+.4e}); largest change of the total / gain: "
                  f"field counted through the mean {d1 / gain:.2e}; counted as in run 1015 {d2 / gain:.2e}; written {rec[-2]['written']:+.3f}, {rec[-1]['written']:+.3f}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"))
