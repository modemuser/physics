"""Run 1012: the walk with two flip angles in turn (clock and ruler) in one dimension (see lab_notes.md).
usage: ruler1012.py free | given | joined"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N, WIDTH = 16384, 300.0
PK = 2 * np.pi * np.fft.fftfreq(N)
XS = np.arange(N)


def angles(U, m, sg, c0):
    u = U / 2; psi = 1 + u
    Ncl = (1 - u) / psi
    ratio = np.minimum(c0 * (1 - u) / psi ** 3, 1.0)
    thr = np.arccos(ratio)
    dN = -1 / psi ** 2
    with np.errstate(divide="ignore", invalid="ignore"):
        dthr = -(c0 * (u - 2) / psi ** 4) / np.sqrt(1 - ratio ** 2)
    return m * Ncl + sg * thr, m * dN + sg * dthr


def step(R, L, th):
    c, s = np.cos(th), np.sin(th)
    return np.roll(c * R - 1j * s * L, 1), np.roll(-1j * s * R + c * L, -1)


def W1(p, th):
    c, s = math.cos(th), math.sin(th)
    return np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])


def packet(mu, theta, p0, centre):
    """positive-energy packet of the two-step walk (even step first, angle mu + theta)"""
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


def centre(R, L):
    rho = abs(R) ** 2 + abs(L) ** 2
    return float((XS * rho).sum())


def E_lattice(mu, ct, p):
    return math.asin(math.sqrt(math.sin(mu) ** 2 * math.cos(p) ** 2 + ct ** 2 * math.sin(p) ** 2))


def E_of_U(U, m, c0, p):
    u = U / 2
    return E_lattice(m * (1 - u) / (1 + u), c0 * (1 - u) / (1 + u) ** 3, p)


what = sys.argv[1]; OUT = {}
if what == "free":
    for mu, theta, p0 in ((0.0, 0.3, 0.2), (0.0, 0.3, 0.5), (0.1, 0.3, 0.1), (0.1, 0.05, 0.1)):
        R, L = packet(mu, theta, p0, N // 2)
        cen = {}
        for t in range(241):
            if t in (40, 240):
                cen[t] = centre(R, L)
            R, L = step(R, L, mu + (theta if t % 2 == 0 else -theta))
        v = (cen[240] - cen[40]) / 200
        ct = math.cos(theta); E = E_lattice(mu, ct, p0)
        dE = math.sin(p0) * math.cos(p0) * (ct ** 2 - math.sin(mu) ** 2) / (math.sin(E) * math.cos(E))
        OUT[f"mu{mu}_th{theta}_p{p0}"] = dict(speed=v, dEdp=dE, E=E)
        print(f"mu = {mu}, theta = {theta}, p = {p0}: speed {v:.5f}, dE/dp = {dE:.5f}, ratio {v / dE:.5f}; cos theta = {ct:.5f}")
elif what == "given":
    c0 = math.cos(0.05); U0, a = 0.05, 2e-6
    x0 = N // 2
    U = U0 + a * (XS - x0)
    for m, p0 in ((0.1, 0.0), (0.1, 0.1), (0.0, 0.3)):
        u0 = U0 / 2
        mu = m * (1 - u0) / (1 + u0); theta = math.acos(c0 * (1 - u0) / (1 + u0) ** 3)
        R, L = packet(mu, theta, p0, x0)
        ts, Ps, cs = [], [], []
        for t in range(601):
            if t % 2 == 0:
                ts.append(t); Ps.append(momentum(R, L)); cs.append(centre(R, L))
            th, _ = angles(U, m, 1 if t % 2 == 0 else -1, c0)
            R, L = step(R, L, th)
        rate = float(np.polyfit(ts, Ps, 1)[0])
        Um = U0 + a * (float(np.mean(cs)) - x0); pm = float(np.mean(Ps)); h = 1e-5
        dEdU = (E_of_U(Um + h, m, c0, pm) - E_of_U(Um - h, m, c0, pm)) / (2 * h)
        E = E_of_U(Um, m, c0, pm)
        OUT[f"m{m}_p{p0}"] = dict(rate=rate, forced=-dEdU, slope=a, ratio=rate / (-dEdU * a), E=E, over_energy=rate / (a * E) if E > 0 else None)
        print(f"m = {m}, p = {p0}: gain of momentum per step {rate:.4e}; -dE/dU x slope = {-dEdU * a:.4e}; ratio {rate / (-dEdU * a):.4f}; "
              f"gain / (slope x energy) = {rate / (a * E):.4f}")
elif what in ("joined", "joined2"):
    c0 = math.cos(0.05); g = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-4; t_end = 2400
    U0 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
    for rule in ("pair", "clock", "cross", "cross1"):
        c0 = 1.0 if (rule in ("cross", "cross1") or U0 > 0) else math.cos(0.05)
        if what == "joined":
            specs = [(0.0, 0.3, N // 2 - 2000), (0.2, 0.0, N // 2 + 1000)]        # (m, p0, centre): a pulse of light, a body
        else:
            specs = [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)]               # the pulse passes through the body
        th0 = math.acos(min(1.0, c0 * (1 - U0 / 2) / (1 + U0 / 2) ** 3))
        bodies = [list(packet(m * (1 - U0 / 2) / (1 + U0 / 2), th0, p0, x)) + [m] for m, p0, x in specs]
        prev_ov = [None, None]
        Told = np.full(N, 1 - U0 / 2); Tcur = Told.copy(); rec = []; keep = None
        for t in range(t_end + 1):
            U = 2 - 2 * Tcur
            sg = 1 if t % 2 == 0 else -1
            s = np.zeros(N); new = []
            for i, (R, L, m) in enumerate(bodies):
                th, dth = angles(U, m, sg, c0)
                ov = 2 * np.real(np.conj(R) * L)
                if rule == "clock":
                    s += -m * (-1 / (1 + U / 2) ** 2) * ov
                elif rule in ("cross", "cross1"):
                    u = U / 2
                    po = ov if (prev_ov[i] is None or rule == "cross1") else prev_ov[i]
                    ph_x = np.angle(np.conj(R) * np.roll(R, -1) + np.conj(L) * np.roll(L, -1))
                    s += m / (1 + u) ** 2 * 0.5 * (ov + po) + (2 - u) / ((1 + u) * (1 - u)) * ph_x * (abs(R) ** 2 - abs(L) ** 2)
                else:
                    _, dth_other = angles(U, m, -sg, c0)
                    po = ov if prev_ov[i] is None else prev_ov[i]
                    s += -0.5 * (dth * ov + dth_other * po)
                prev_ov[i] = ov
                R2, L2 = step(R, L, th)
                new.append([R2, L2, m])
            Tnew = np.roll(Tcur, 1) + np.roll(Tcur, -1) - Told - g * s
            if t % 50 == 0:
                keep = [(b[0].copy(), b[1].copy()) for b in bodies]; kt = t
                Ut = -2 * (Tnew - Told) / 2; Ux = -2 * (np.roll(Tcur, -1) - np.roll(Tcur, 1)) / 2
                Pf = -float((Ut * Ux).sum()) / (2 * g); Ef = float((Ut ** 2 + Ux ** 2).sum()) / (4 * g)
                P = [momentum(b[0], b[1]) for b in bodies]
                cen = [centre(b[0], b[1]) for b in bodies]
                rec.append(dict(t=t, P1=P[0], P2=P[1], Pf=Pf, Ptot=P[0] + P[1] + Pf, Ef=Ef, x1=cen[0], x2=cen[1],
                                U1=float(U[int(round(cen[0])) % N]), U2=float(U[int(round(cen[1])) % N]),
                                Umin=float(U.min()), written=float(s.sum())))
            if keep is not None and t == kt + 2:
                Eb = [-float(np.angle(np.vdot(k0[0], b[0]) + np.vdot(k0[1], b[1]))) / 2 for k0, b in zip(keep, bodies)]
                rec[-1]["E1"], rec[-1]["E2"] = Eb; rec[-1]["W"] = Eb[0] + Eb[1] + rec[-1]["Ef"]
            bodies = new; Told, Tcur = Tcur, Tnew
        rec = [r for r in rec if "W" in r]
        OUT[rule] = rec
        f, l = rec[0], rec[-1]
        ex = max(abs(l["P1"] - f["P1"]), abs(l["P2"] - f["P2"]))
        drift = max(abs(r["Ptot"] - f["Ptot"]) for r in rec)
        Wd = max(abs(r["W"] - rec[1]["W"]) for r in rec[1:])
        print(f"{rule:6s}: pulse p {f['P1']:.5f} -> {l['P1']:.5f}, body p {f['P2']:+.5f} -> {l['P2']:+.5f}, field {l['Pf']:+.4e}; "
              f"exchanged {ex:.3e}; largest change of the total / exchanged = {drift / ex:.2e}; written per step at the end {l['written']:.4f}; "
              f"U on pulse and body {l['U1']:.4f}, {l['U2']:.4f}, lowest U {l['Umin']:.1e}; energy change {Wd:.2e} of field energy {l['Ef']:.2e}", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}{'_g' + sys.argv[2] if len(sys.argv) > 2 else ''}{'_U' + sys.argv[3] if len(sys.argv) > 3 else ''}.json"), "w"))
