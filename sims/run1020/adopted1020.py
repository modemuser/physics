"""Run 1020: checks called for by the hostile read (see lab_notes.md).
usage: adopted1020.py momentum | swing | step | diagonal | canonical"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
what = sys.argv[1]; OUT = {}


def arriving(U):
    return 0.5 * (np.roll(U, 1) + np.roll(U, -1))


if what == "momentum":
    N, WIDTH = 16384, 300.0
    PK = 2 * np.pi * np.fft.fftfreq(N)

    def D(f):
        return np.real(np.fft.ifft(1j * PK * np.fft.fft(f)))

    def angles(V, m, sg, c0, ruler):
        u = V / 2; psi = 1 + u
        if not ruler:
            return m * (1 - u) / psi, -m / psi ** 2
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

    c0 = math.cos(0.05)
    cases = [("clock, at rest", False, [(0.1, 0.0, N // 2 - 750), (0.2, 0.0, N // 2 + 750)], 2500),
             ("clock, in motion", False, [(0.1, 0.05, N // 2 - 750), (0.2, -0.05, N // 2 + 750)], 2500),
             ("ruler, a pulse through a body", True, [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)], 2400)]
    for name, ruler, specs, t_end in cases:
        g = 1e-4; th0 = math.acos(c0) if ruler else 0.0
        bodies = [list(packet(m, th0, p0, x)) + [m] for m, p0, x in specs]
        Uold = np.zeros(N); Ucur = np.zeros(N); rec = []
        Pb = [momentum(b[0], b[1]) for b in bodies]
        for t in range(t_end + 1):
            V = arriving(Ucur); sg = 1 if t % 2 == 0 else -1
            s = np.zeros(N); new = []
            for R, L, m in bodies:
                th, dth = angles(V, m, sg, c0, ruler)
                s += -dth * 2 * np.real(np.conj(R) * L)
                new.append(list(step(R, L, th)) + [m])
            Unew = 2 * V - Uold + 2 * g * s
            Pn = [momentum(b[0], b[1]) for b in new]
            rec.append((Pb[0], Pb[1], Pn[0] + Pn[1] - float((Unew * D(V)).sum()) / (2 * g), Pn[0] + Pn[1] - float((Unew * D(Ucur)).sum()) / (2 * g)))
            bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
        rec = np.array(rec)
        moved = max(np.abs(rec[:, 0] - rec[0, 0]).max(), np.abs(rec[:, 1] - rec[0, 1]).max())
        d1 = np.abs(rec[:, 2] - rec[0, 2]).max() / moved; d2 = np.abs(rec[:, 3] - rec[0, 3]).max() / moved
        OUT[name] = dict(moved=float(moved), through_mean=float(d1), as_1015=float(d2))
        print(f"{name}: momentum moved {moved:.4e}; largest change of the total / moved: field counted through the mean {d1:.2e}; counted as in run 1015 {d2:.2e}", flush=True)

elif what == "swing":
    N, WIDTH, T_END, G = 8192, 150.0, 1200, 1e-5
    PK = 2 * np.pi * np.fft.fftfreq(N)

    def cl(U):
        u = U / 2
        return (1 - u) / (1 + u) ** 3

    def dcl(U):
        u = U / 2
        return (u - 2) / (1 + u) ** 4

    def angles(U, m, sg):
        u = U / 2; c = cl(U)
        return m * (1 - u) / (1 + u) + sg * np.arccos(c), -m / (1 + u) ** 2 + sg * (-dcl(U) / np.sqrt(1 - c ** 2))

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

    def E_law(mu, th, p):
        return math.asin(math.sqrt(math.sin(mu) ** 2 * math.cos(p) ** 2 + math.cos(th) ** 2 * math.sin(p) ** 2))

    def law(U, m, p):
        u = U / 2; mu = m * (1 - u) / (1 + u); th = math.acos(cl(U)); h = 1e-6
        Emu = (E_law(mu + h, th, p) - E_law(mu - h, th, p)) / (2 * h); Eth = (E_law(mu, th + h, p) - E_law(mu, th - h, p)) / (2 * h)
        dmu = -m / (1 + u) ** 2; dth = -dcl(U) / math.sqrt(1 - cl(U) ** 2)
        return -(dmu * Emu + dth * Eth), dth * Emu + dmu * Eth, dth

    def run(m, p0, U0, rule):
        x0 = N // 4 if p0 else N // 2
        R, L = packet(m * (1 - U0 / 2) / (1 + U0 / 2), math.acos(cl(U0)), p0, x0)
        Uold = np.full(N, U0); Ucur = Uold.copy(); prev = None; c = None; keep = None
        rec = dict(W=[], Vc=[], sc=[], E=[])
        for t in range(T_END + 1):
            V = arriving(Ucur)
            th, dth = angles(V, m, 1 if t % 2 == 0 else -1)
            ex = -dth * 2 * np.real(np.conj(R) * L)
            s = ex if rule == "step" else 0.5 * (ex + (0.0 if prev is None else prev)); prev = ex
            if t >= T_END - 200:
                rho = abs(R) ** 2 + abs(L) ** 2
                if c is None:
                    c = int(round(float((np.arange(N) * rho).sum()))) + (45 if p0 and m else 0)
                if keep is not None:
                    rec["E"].append(-float(np.angle(np.vdot(keep[0], R) + np.vdot(keep[1], L))))
                keep = (R.copy(), L.copy())
                rec["W"].append(float(s.sum())); rec["Vc"].append(float(V[c])); rec["sc"].append(float(s[c])); rec["rho2"] = float((rho ** 2).sum())
            R, L = step(R, L, th)
            Unew = 2 * V - Uold + 2 * G * s
            Uold, Ucur = Ucur, Unew
        return rec

    def alt(a, i):
        return (a[i] - 0.5 * (a[i - 1] + a[i + 1])) / 2 * (1 if i % 2 == 0 else -1)

    for name, m, p0, U0 in (("rest", 0.2, 0.0, 0.02), ("moving", 0.2, 0.1, 0.02)):
        a = run(m, p0, U0, "step"); b = run(m, p0, U0, "mean")
        W = a["W"]; i = len(W) - 3
        even = np.mean(W[0::2][-20:]); odd = np.mean(W[1::2][-20:]); Vb = float(np.mean(a["Vc"][-20:]))
        mean_law, X_law, dth = law(Vb, m, p0)
        A = alt(a["sc"], i); bV = alt(a["Vc"], i + 1)        # the field read at step t+1 is the mean of the field after the amount of step t
        Ea = float(np.mean(a["E"][-100:])); Eb = float(np.mean(b["E"][-100:]))
        dV = float(np.mean(a["Vc"][-100:]) - np.mean(b["Vc"][-100:])); dmu = -m / (1 + Vb / 2) ** 2
        OUT[name] = dict(even=float(even), odd=float(odd), mean_law=mean_law, X_law=X_law, A=A, swing=bV, rest=Ea - Eb - dmu * dV,
                         formula=G / 2 * dth ** 2 * a["rho2"])
        print(f"{name}: field read at the body {Vb:.5f}; written {even:+.4f}, {odd:+.4f}; mean {(even + odd) / 2:.4f} (law {mean_law:.4f}), swing {(odd - even) / 2:.4f} (law {X_law:.4f})\n"
              f"   the field read swings by {bV:+.3e}; g A / 2 = {G * A / 2:+.3e}; ratio {bV / (G * A / 2):.4f}\n"
              f"   phase per step, per-step rule - mean rule, at the same smooth field: {Ea - Eb - dmu * dV:+.3e}; (g/2) theta'^2 sum rho^2 = {G / 2 * dth ** 2 * a['rho2']:.3e}", flush=True)

elif what == "step":
    sys.path.insert(0, os.path.join(HERE, "..", "run1019"))
    import twobody1019 as T
    base = [(1.0, 1.0), (2.0, 1.0), (1.0, 2.0), (4.0, 1.0), (1.0, 4.0), (3.0, 3.0)]
    for nstep in (4000, 8000):
        T.NSTEP_PER_R = nstep; T.DT = T.R0 / nstep
        rows = []
        for b1, b2 in base:
            sim = T.Sim(b1 * 1e-4, b2 * 1e-4, True); n = sim.run()
            a1, a2, dev, Pdot, r = T.measure(sim, n, 1.5, 2.5)
            rows.append((b2 * 1e-4 / r, b1 * 1e-4 / r, a1 - 1, dev))
        rows = np.array(rows)
        co, cs = np.linalg.lstsq(rows[:, :2], rows[:, 2], rcond=None)[0]
        OUT[f"steps{nstep}"] = dict(other=float(co), own=float(cs), dev=float(rows[:, 3].max()))
        print(f"{nstep} steps per r: other mass {co:+.5f}, own mass {cs:+.5f}; largest |a1 - general relativity's| / Newtonian {rows[:, 3].max():.2e}", flush=True)

elif what == "canonical":
    # the model's own momentum, the sum of the canonical p of the two bodies, for other numbers in place of the label's 4
    sys.path.insert(0, os.path.join(HERE, "..", "run1019"))
    import twobody1019 as T
    m1, m2 = 4e-4, 1e-4
    for lam in (2.0, 4.0, 6.0):
        sim = T.Sim(m1, m2, True, lam); n = sim.run()
        i0, i1 = int(1.5 / T.DT), int(2.5 / T.DT)
        own = lambda i: sim.P[0, i] + sim.P[1, i]
        r = lambda i: sim.X[1, i] - sim.X[0, i]
        gr = lambda i: m1 * sim.V[0, i] * (1 + sim.V[0, i] ** 2 / 2 - m2 / r(i)) + m2 * sim.V[1, i] * (1 + sim.V[1, i] ** 2 / 2 - m1 / r(i))
        form = lambda i: (m1 * sim.V[0, i] * (1 + sim.V[0, i] ** 2 / 2 + (3 - lam) * m2 / r(i))
                          + m2 * sim.V[1, i] * (1 + sim.V[1, i] ** 2 / 2 + (3 - lam) * m1 / r(i)))
        unit = m1 * m2 / T.R0 ** 2; dt = (i1 - i0) * T.DT
        OUT[f"lam{lam:g}"] = dict(own=(own(i1) - own(i0)) / dt / unit, gr=(gr(i1) - gr(i0)) / dt / unit, form=(form(i1) - form(i0)) / dt / unit,
                                  own_minus_form=(own(i1) - form(i1)) / (m1 * abs(sim.V[0, i1])))
        o = OUT[f"lam{lam:g}"]
        print(f"label coefficient {lam:g}: rate over m1 m2 / r^2 of the sum of the bodies' own momenta {o['own']:+.2e}; of general relativity's expression {o['gr']:+.2e}; "
              f"of sum m v (1 + v^2/2 + (3 - lam) m_b / r) {o['form']:+.2e}; (own - that form) / (m1 v1) at the end {o['own_minus_form']:+.1e}", flush=True)

elif what == "diagonal":
    def E(p, mu, th):
        c = np.cos(p); s = np.sin(p)
        r = c.prod() + s.prod()
        return math.asin(math.sqrt(math.sin(mu) ** 2 * r * r + math.cos(th) ** 2 * (1 - r * r)))

    def speed(direction, mu, th, pabs, h=1e-6):
        d = np.array(direction, float); d /= np.linalg.norm(d)
        return (E((pabs + h) * d, mu, th) - E((pabs - h) * d, mu, th)) / (2 * h)

    for th in (0.3, 0.0):
        for name, d in (("axis", (1, 0, 0)), ("axis, other sense", (-1, 0, 0)), ("face diagonal", (1, 1, 0)), ("face diagonal, other sense", (-1, -1, 0)),
                        ("body diagonal", (1, 1, 1)), ("body diagonal, other sense", (-1, -1, -1))):
            v = speed(d, 0.0, th, 0.5)
            OUT[f"theta{th}_{name}"] = v
            print(f"light, theta = {th}, |p| = 0.5, {name}: speed {v:.4f} sites per step (long waves: {math.cos(th):.4f})")
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"))
