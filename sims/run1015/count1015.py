"""Run 1015: the count of momentum for the walk joined to its field (see lab_notes.md).
usage: count1015.py 1d [g] | 1dclock | 3d clock|ruler [rules]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))


def one_d(g):
    N, WIDTH = 16384, 300.0
    PK = 2 * np.pi * np.fft.fftfreq(N)

    def angles(U, m, sg, c0):
        u = U / 2; psi = 1 + u
        ratio = np.minimum(c0 * (1 - u) / psi ** 3, 1.0)
        dthr = -(c0 * (u - 2) / psi ** 4) / np.sqrt(1 - ratio ** 2)
        return m * (1 - u) / psi + sg * np.arccos(ratio), -m / psi ** 2 + sg * dthr

    def step(R, L, th):
        c, s = np.cos(th), np.sin(th)
        return np.roll(c * R - 1j * s * L, 1), np.roll(-1j * s * R + c * L, -1)

    def W1(p, th):
        c, s = math.cos(th), math.sin(th)
        return np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])

    def packet(mu, theta, p0, centre):
        env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * WIDTH) ** 2)
        R = np.zeros(N, complex); L = np.zeros(N, complex)
        for i in np.nonzero(env > 1e-14)[0]:
            p = PK[i]
            w, v = np.linalg.eig(W1(p, mu - theta) @ W1(p, mu + theta))
            k = int(np.argmin(np.angle(w)))
            j = 0 if abs(v[0, k]) > 1e-9 else 1
            u = v[:, k] / (v[j, k] / abs(v[j, k]))
            ph = np.exp(-1j * p * centre)
            R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
        R = np.fft.ifft(R); L = np.fft.ifft(L)
        n = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
        return R / n, L / n

    def momentum(R, L):
        a = np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2
        return float((PK * a).sum() / a.sum())

    def D(f):
        return np.real(np.fft.ifft(1j * PK * np.fft.fft(f)))

    OUT = {}; c0 = math.cos(0.05); t_end = 2400
    for rule in ("step", "pair"):
        specs = [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)]
        th0 = math.acos(c0)
        bodies = [list(packet(m, th0, p0, x)) + [m] for m, p0, x in specs]
        prev = [None, None]
        Uold = np.zeros(N); Ucur = Uold.copy(); rec = []
        Pb = [momentum(b[0], b[1]) for b in bodies]
        for t in range(t_end + 1):
            sg = 1 if t % 2 == 0 else -1
            s = np.zeros(N); new = []
            for i, (R, L, m) in enumerate(bodies):
                th, dth = angles(Ucur, m, sg, c0)
                ov = 2 * np.real(np.conj(R) * L)
                if rule == "step":
                    s += -dth * ov
                else:
                    _, dth_other = angles(Ucur, m, -sg, c0)
                    po = ov if prev[i] is None else prev[i]
                    s += -0.5 * (dth * ov + dth_other * po)
                prev[i] = ov
                new.append(list(step(R, L, th)) + [m])
            Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * s
            Pn = [momentum(b[0], b[1]) for b in new]
            DU = D(Ucur)
            Pf_new = -float((Unew * DU).sum()) / (2 * g)                      # between U(t) and U(t+1)
            Pf_old = -float(((Unew - Uold) / 2 * DU).sum()) / (2 * g)         # the count of runs 1012 and 1014
            rec.append(dict(t=t, P1=Pb[0], P2=Pb[1], new=Pn[0] + Pn[1] + Pf_new, old=Pb[0] + Pb[1] + Pf_old,
                            gain=(Pn[0] - Pb[0]) + (Pn[1] - Pb[1])))
            bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
        OUT[rule] = rec
        moved = max(abs(r["P2"] - rec[0]["P2"]) for r in rec)
        moved = max(moved, max(abs(r["P1"] - rec[0]["P1"]) for r in rec))
        new0 = rec[0]["new"]
        dn_e = max(abs(r["new"] - new0) for r in rec if r["t"] % 2 == 0); dn_o = max(abs(r["new"] - new0) for r in rec if r["t"] % 2)
        do_e = max(abs(r["old"] - rec[0]["old"]) for r in rec if r["t"] % 2 == 0); do_o = max(abs(r["old"] - rec[1]["old"]) for r in rec if r["t"] % 2)
        chk = max(abs(r["old"] - (r["new"] - 0.5 * r["gain"])) for r in rec)
        step_gain = max(abs(r["gain"]) for r in rec)
        print(f"1d {rule:5s} g = {g:g}: momentum moved {moved:.4e}; largest gain of the bodies in one step {step_gain:.3e}\n"
              f"   new count: largest change / moved  {dn_e / moved:.2e} (even steps), {dn_o / moved:.2e} (odd steps)\n"
              f"   old count: largest change / moved  {do_e / moved:.2e} (even steps), {do_o / moved:.2e} (odd steps)\n"
              f"   old count - (new count - half the step's gain): largest / moved {chk / moved:.2e}", flush=True)
    json.dump({k: v[::10] for k, v in OUT.items()}, open(os.path.join(HERE, f"res_1d_g{g:g}.json"), "w"))


def one_d_clock():
    """run 1011 again (clock only, two bodies), with the new count"""
    sys.path.insert(0, os.path.join(HERE, "..", "run1011"))
    import joined1011 as J
    N, g = J.N, J.G; PK = J.PK
    OUT = {}
    for name, p0 in (("rest", (0.0, 0.0)), ("moving", (0.05, -0.05))):
        for rule in ("flip", "absorber", "plain"):
            masses = (0.1, 0.2); x1, x2 = N // 2 - 750, N // 2 + 750
            bodies = [list(J.packet(masses[0], p0[0], x1)) + [masses[0]], list(J.packet(masses[1], p0[1], x2)) + [masses[1]]]
            Uold = np.zeros(N); Ucur = np.zeros(N); rec = []
            Pb = [J.momentum(b[0], b[1]) for b in bodies]
            for t in range(J.T_END + 1):
                psi = 1 + Ucur / 2; s = np.zeros(N); new = []
                for R, L, m in bodies:
                    th = m * (1 - Ucur / 2) / psi
                    c, sn = np.cos(th), np.sin(th)
                    if rule == "flip":
                        s += m * 2 * np.real(np.conj(R) * L) / psi ** 2
                    elif rule == "absorber":
                        s += m * (abs(R) ** 2 + abs(L) ** 2) * (1 - Ucur / 2)
                    else:
                        s += m * (abs(R) ** 2 + abs(L) ** 2)
                    new.append([np.roll(c * R - 1j * sn * L, 1), np.roll(-1j * sn * R + c * L, -1), m])
                Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * s
                Pn = [J.momentum(b[0], b[1]) for b in new]
                DU = np.real(np.fft.ifft(1j * PK * np.fft.fft(Ucur)))
                rec.append(dict(t=t, P1=Pb[0], P2=Pb[1], new=Pn[0] + Pn[1] - float((Unew * DU).sum()) / (2 * g),
                                old=Pb[0] + Pb[1] - float(((Unew - Uold) / 2 * DU).sum()) / (2 * g)))
                bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
            OUT[f"{name}_{rule}"] = rec[::25]
            moved = max(max(abs(r["P1"] - rec[0]["P1"]) for r in rec), max(abs(r["P2"] - rec[0]["P2"]) for r in rec))
            dn = max(abs(r["new"] - rec[0]["new"]) for r in rec); do = max(abs(r["old"] - rec[0]["old"]) for r in rec)
            print(f"1d clock, {name:6s} {rule:8s}: momentum moved {moved:.4e}; new count: largest change / moved {dn / moved:.2e}; old count: {do / moved:.2e}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_1d_clock.json"), "w"))


def three_d(case, rules):
    sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
    import joined1014 as J
    N = J.N; KF = J.KF
    ruler = case == "ruler"; g = 3.0; masses = (0.3, 0.6); t_end = 90
    U0 = 0.02 if ruler else 0.0
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3) if ruler else 0.0
    cA = (N / 2 - 15.0, N / 2, N / 2); cB = (N / 2 + 15.0, N / 2, N / 2)
    kx = 1j * KF.reshape(N, 1, 1)
    OUT = {}
    for rule in rules:
        t0 = time.time()
        bodies = []
        for m, c in zip(masses, (cA, cB)):
            mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
            bodies.append(list(J.project(*J.packet(c, 7.0, J.spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)))
        prev = {}
        Told = np.full((N, N, N), 1 - U0 / 2); Tcur = Told.copy(); rec = []
        Pb = [J.mean_momentum(*b)[0] for b in bodies]
        for t in range(t_end + 1):
            U = 2 - 2 * Tcur; uu = U / 2
            th = np.arccos(np.minimum((1 - uu) / (1 + uu) ** 3, 1.0)) if ruler else 0.0
            s = np.zeros((N, N, N)); new = []
            for (P, M), m in zip(bodies, masses):
                ang = m * (1 - uu) / (1 + uu) + (th if t % 2 == 0 else -th)
                Pm, Mm = J.moved(P, M)
                if rule == "mean":                                    # half the sum of this step's and the last step's amount
                    ex = J.written(Pm, Mm, U, m, "exact", ruler, 1 if t % 2 == 0 else -1)
                    s += 0.5 * (ex + prev.get(m, ex)); prev[m] = ex
                else:
                    s += J.written(Pm, Mm, U, m, rule, ruler, 1 if t % 2 == 0 else -1)
                new.append(list(J.flip(Pm, Mm, ang)))
            Tnew = 2 * J.avg8(Tcur) - Told - g * s
            Pn = [J.mean_momentum(*b)[0] for b in new]
            DU = np.real(np.fft.ifftn(kx * np.fft.fftn(U)))
            Unew = 2 - 2 * Tnew; Uold = 2 - 2 * Told
            Pf_new = -float((Unew * DU).sum()) / (2 * g)
            Pf_old = -float(((Unew - Uold) / 2 * DU).sum()) / (2 * g)
            rec.append(dict(t=t, PA=Pb[0], PB=Pb[1], new=Pn[0] + Pn[1] + Pf_new, old=Pb[0] + Pb[1] + Pf_old,
                            gain=(Pn[0] - Pb[0]) + (Pn[1] - Pb[1]), written=float(s.sum())))
            bodies = new; Pb = Pn; Told, Tcur = Tcur, Tnew
        OUT[rule] = rec
        moved = max(abs(rec[-1]["PA"] - rec[0]["PA"]), abs(rec[-1]["PB"] - rec[0]["PB"]))
        dn = max(abs(r["new"] - rec[0]["new"]) for r in rec)
        do = max(abs(r["old"] - rec[0]["old"]) for r in rec if r["t"] % 2 == 0)
        print(f"3d {case} {rule:8s}: gain of a body {moved:.4e} (A {rec[-1]['PA']:+.4e}, B {rec[-1]['PB']:+.4e}); "
              f"new count: largest change / gain {dn / moved:.2e}, at the end {abs(rec[-1]['new'] - rec[0]['new']) / moved:.2e}; "
              f"old count (even steps): {do / moved:.2e}; written per step {rec[-2]['written']:+.3f}, {rec[-1]['written']:+.3f}   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, f"res_3d_{case}{'_' + '_'.join(rules) if len(rules) < 4 else ''}.json"), "w"))


if __name__ == "__main__":
    if sys.argv[1] == "1dclock":
        one_d_clock()
    elif sys.argv[1] == "1d":
        one_d(float(sys.argv[2]) if len(sys.argv) > 2 else 1e-4)
    else:
        three_d(sys.argv[2], sys.argv[3:] or ["exact", "forced", "absorber", "plain"])
