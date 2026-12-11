"""Run 1011: paper I's walk and the rule in time on one lattice in one dimension, acting on each other
(see lab_notes.md). usage: joined1011.py"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N, WIDTH, T_END, G = 16384, 300.0, 2500, 1e-4
PK = 2 * np.pi * np.fft.fftfreq(N)


def packet(m, p0, centre):
    env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * WIDTH) ** 2)
    c, s = math.cos(m), math.sin(m)
    R = np.zeros(N, complex); L = np.zeros(N, complex)
    for i in np.nonzero(env > 1e-14)[0]:
        p = PK[i]
        W = np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])
        w, v = np.linalg.eig(W)
        k = int(np.argmin(np.angle(w)))
        u = v[:, k] / (v[0, k] / abs(v[0, k]))
        ph = np.exp(-1j * p * centre)
        R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
    R = np.fft.ifft(R); L = np.fft.ifft(L)
    n = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / n, L / n


def momentum(R, L):
    a = np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2
    return float((PK * a).sum() / a.sum())


def run(rule, p0=(0.0, 0.0), masses=(0.1, 0.2), sep=1500, g=G, t_end=T_END):
    x1, x2 = N // 2 - sep // 2, N // 2 + sep // 2
    bodies = [list(packet(masses[0], p0[0], x1)) + [masses[0]], list(packet(masses[1], p0[1], x2)) + [masses[1]]]
    Told = np.ones(N); Tcur = np.ones(N)
    rec = []
    for t in range(t_end + 1):
        U = 2 - 2 * Tcur
        psi = 1 + U / 2                                   # 2 omega
        Nclock = (1 - U / 2) / psi
        s = np.zeros(N); new = []; Eb = []
        for R, L, m in bodies:
            th = m * Nclock
            c, sn = np.cos(th), np.sin(th)
            R2 = np.roll(c * R - 1j * sn * L, 1)
            L2 = np.roll(-1j * sn * R + c * L, -1)
            rho = abs(R) ** 2 + abs(L) ** 2
            if rule == "flip":
                s += m * 2 * np.real(np.conj(R) * L) / psi ** 2
            elif rule == "absorber":
                s += m * rho * (1 - U / 2)
            elif rule == "plain":
                s += m * rho
            Eb.append(-float(np.angle(np.vdot(R, R2) + np.vdot(L, L2))))
            new.append([R2, L2, m])
        Tnew = np.roll(Tcur, 1) + np.roll(Tcur, -1) - Told - g * s
        if t % 25 == 0:
            Ut = -2 * (Tnew - Told) / 2
            Ux = -2 * (np.roll(Tcur, -1) - np.roll(Tcur, 1)) / 2
            Pf = -float((Ut * Ux).sum()) / (2 * g)
            Ef = float((Ut ** 2 + Ux ** 2).sum()) / (4 * g)
            P = [momentum(b[0], b[1]) for b in bodies]
            xs = np.arange(N)
            cen = [float((xs * (abs(b[0]) ** 2 + abs(b[1]) ** 2)).sum()) for b in bodies]
            wid = [float(math.sqrt((((xs - c0) ** 2) * (abs(b[0]) ** 2 + abs(b[1]) ** 2)).sum())) for b, c0 in zip(bodies, cen)]
            rec.append(dict(t=t, P1=P[0], P2=P[1], Pf=Pf, Ptot=P[0] + P[1] + Pf, E1=Eb[0], E2=Eb[1], Ef=Ef,
                            W=Eb[0] + Eb[1] + Ef, U1=float(U[int(round(cen[0])) % N]), U2=float(U[int(round(cen[1])) % N]),
                            x1=cen[0], x2=cen[1], w1=wid[0], w2=wid[1], written=float(s.sum())))
        bodies = new; Told, Tcur = Tcur, Tnew
    return rec


if __name__ == "__main__":
    OUT = {}
    for rule in ("flip", "absorber", "plain"):
        rec = run(rule)
        OUT[rule] = rec
        last = rec[-1]; mid = [r for r in rec if r["t"] == 1500][0]
        gain = max(abs(last["P1"]), abs(last["P2"]))
        drift = max(abs(r["Ptot"]) for r in rec)
        W0 = rec[1]["W"]; Wmax = max(abs(r["W"] - W0) for r in rec[1:])
        print(f"{rule:8s}: P1 = {last['P1']:+.4e}, P2 = {last['P2']:+.4e}, field {last['Pf']:+.4e}; total {last['Ptot']:+.3e}; "
              f"largest |total| / gain = {drift / gain:.2e}; g m1 m2 (t - 1500) = {G * 0.02 * 1000:.3e}; "
              f"U on the bodies {last['U1']:.4f}, {last['U2']:.4f}; widths {last['w1']:.0f}, {last['w2']:.0f}; "
              f"energy change {Wmax:.2e} of field energy {last['Ef']:.2e}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_joined.json"), "w"))
