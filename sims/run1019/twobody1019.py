"""Run 1019: two point bodies on a line with the retarded potential and the label (see lab_notes.md).
usage: twobody1019.py | twobody1019.py coefficient"""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
R0, NSTEP_PER_R, T_END = 1.0, 4000, 2.8
DT = R0 / NSTEP_PER_R


def body(m, U, L, p, lam):
    """velocity, forced amount, and the pieces needed for dp/dt, for paper I's energy with the label"""
    psi = 1 + U / 2; N = (2 - psi) / psi; q = p / psi ** 2; E = math.sqrt(m * m + q * q)
    v = N * p / (psi ** 4 * E) + lam * L / psi ** 4
    c = (E + (2 - psi) * q * q / E) / psi ** 2 + 2 * lam * L * p / psi ** 5
    return v, c, psi


class Sim:
    def __init__(self, m1, m2, label=True, lam=4.0):
        self.m = (m1, m2); self.lam = lam if label else 0.0
        self.x0 = (0.0, R0)
        # static sources while the bodies are held
        s = [m1, m2]
        for _ in range(200):
            s = [m1 / (1 + s[1] / R0 / 2) ** 2, m2 / (1 + s[0] / R0 / 2) ** 2]
        self.s0 = s
        n = int(T_END / DT) + 3
        self.X = np.zeros((2, n)); self.V = np.zeros((2, n)); self.S = np.zeros((2, n)); self.P = np.zeros((2, n))
        self.k = 0

    # the other body's history at time tau (held at rest before the release)
    def hist(self, b, tau):
        if tau <= 0:
            return self.x0[b], 0.0, 0.0, self.s0[b], 0.0
        j = int(tau / DT); f = tau / DT - j
        X, V, S = self.X[b], self.V[b], self.S[b]
        def d(arr, i):                                   # time derivative at grid point i, from stored values
            if i == 0:
                return (arr[1] - arr[0]) / DT
            return (arr[i + 1] - arr[i - 1]) / (2 * DT)
        a0, a1 = d(V, j), d(V, j + 1); sd0, sd1 = d(S, j), d(S, j + 1)
        # position by Hermite interpolation, the rest linear
        h00 = 2 * f ** 3 - 3 * f ** 2 + 1; h10 = f ** 3 - 2 * f ** 2 + f; h01 = -2 * f ** 3 + 3 * f ** 2; h11 = f ** 3 - f ** 2
        x = h00 * X[j] + h10 * DT * V[j] + h01 * X[j + 1] + h11 * DT * V[j + 1]
        return x, V[j] + f * (V[j + 1] - V[j]), a0 + f * (a1 - a0), S[j] + f * (S[j + 1] - S[j]), sd0 + f * (sd1 - sd0)

    def fields(self, a, t, x):
        """potential and label of the other body at (t, x), and their slopes along the line"""
        b = 1 - a
        tau = t - abs(self.x0[b] - x)
        for _ in range(40):
            Xb = self.hist(b, tau)[0]
            new = t - abs(Xb - x)
            if abs(new - tau) < 1e-15:
                tau = new; break
            tau = new
        Xb, Vb, Ab, sb, sdb = self.hist(b, tau)
        sgn = 1.0 if Xb > x else -1.0
        R = abs(Xb - x); kap = 1 + sgn * Vb
        F = sb / (R * kap)
        Ft = sdb / (R * kap) - sb * sgn * Vb / (R * R * kap) - sb * sgn * Ab / (R * kap * kap)
        U = F; Ux = sgn * U / R + Ft * sgn / kap
        L = F * Vb; Lx = sgn * L / R + (Ft * Vb + F * Ab) * sgn / kap
        return U, Ux, L, Lx

    def rhs(self, t, y):
        out = []
        for a in (0, 1):
            x, p = y[2 * a], y[2 * a + 1]
            U, Ux, L, Lx = self.fields(a, t, x)
            v, c, psi = body(self.m[a], U, L, p, self.lam)
            pd = c * Ux - self.lam * p * Lx / psi ** 4
            out += [v, pd]
        return np.array(out)

    def record(self, t, y):
        for a in (0, 1):
            U, Ux, L, Lx = self.fields(a, t, y[2 * a])
            v, c, psi = body(self.m[a], U, L, y[2 * a + 1], self.lam)
            self.X[a, self.k] = y[2 * a]; self.P[a, self.k] = y[2 * a + 1]; self.V[a, self.k] = v; self.S[a, self.k] = c

    def run(self):
        y = np.array([self.x0[0], 0.0, self.x0[1], 0.0]); t = 0.0
        self.record(t, y)
        nsteps = int(T_END / DT)
        for k in range(nsteps):
            # the stages need the history up to t + DT - r only, which is stored
            k1 = self.rhs(t, y); k2 = self.rhs(t + DT / 2, y + DT / 2 * k1)
            k3 = self.rhs(t + DT / 2, y + DT / 2 * k2); k4 = self.rhs(t + DT, y + DT * k3)
            y = y + DT / 6 * (k1 + 2 * k2 + 2 * k3 + k4); t += DT
            self.k = k + 1; self.record(t, y)
        return nsteps


def eih(m1, m2, x1, x2, v1, v2):
    """acceleration of body 1 (at x1 < x2) by the two-body formula of general relativity at first order, on a line"""
    r = x2 - x1; nv1, nv2 = -v1, -v2                     # n = (x1 - x2)/r = -1
    br = 1 - 4 * m2 / r - 5 * m1 / r + v1 * v1 + 2 * v2 * v2 - 4 * v1 * v2 - 1.5 * nv2 * nv2
    return m2 / r ** 2 * br + m2 / r ** 2 * (v1 - v2) * (4 * nv1 - 3 * nv2)


def measure(sim, n, lo, hi, held=False):
    """mean over lo r < t < hi r of the accelerations (in units of the Newtonian value) and of the momentum's rate"""
    m1, m2 = sim.m; i0, i1 = int(lo / DT), int(hi / DT)
    idx = np.arange(i0, i1)
    acc = (sim.V[:, idx + 1] - sim.V[:, idx - 1]) / (2 * DT)
    r = sim.X[1, idx] - sim.X[0, idx]
    if held:                                             # before the news: each body sees the other where it was held
        a1 = acc[0] * (sim.x0[1] - sim.X[0, idx]) ** 2 / m2; a2 = -acc[1] * (sim.X[1, idx] - sim.x0[0]) ** 2 / m1
    else:
        a1 = acc[0] * r ** 2 / m2; a2 = -acc[1] * r ** 2 / m1
    g1 = np.array([eih(m1, m2, sim.X[0, i], sim.X[1, i], sim.V[0, i], sim.V[1, i]) for i in idx]) * r ** 2 / m2
    Pm = lambda i: (m1 * sim.V[0, i] * (1 + sim.V[0, i] ** 2 / 2 - m2 / (sim.X[1, i] - sim.X[0, i]))
                    + m2 * sim.V[1, i] * (1 + sim.V[1, i] ** 2 / 2 - m1 / (sim.X[1, i] - sim.X[0, i])))
    Pdot = (Pm(i1) - Pm(i0)) / ((i1 - i0) * DT) / (m1 * m2 / R0 ** 2)
    return float(a1.mean()), float(a2.mean()), float(np.abs(a1 - g1).max()), float(Pdot), float(r.mean())


if __name__ == "__main__":
    import sys
    base0 = [(1.0, 1.0), (2.0, 1.0), (1.0, 2.0), (4.0, 1.0), (1.0, 4.0), (3.0, 3.0)]
    if len(sys.argv) > 1 and sys.argv[1] == "coefficient":
        OUT = {}
        for lam in (2.0, 4.0, 6.0):
            rows = []
            for b1, b2 in base0:
                sim = Sim(b1 * 1e-4, b2 * 1e-4, True, lam); n = sim.run()
                a1, a2, dev, Pdot, r = measure(sim, n, 1.5, 2.5)
                rows.append(dict(m1=b1 * 1e-4, m2=b2 * 1e-4, a1=a1, Pdot=Pdot, r=r))
            A = np.array([[w["m2"] / w["r"], w["m1"] / w["r"]] for w in rows]); y = np.array([w["a1"] - 1 for w in rows])
            co, cs = np.linalg.lstsq(A, y, rcond=None)[0]
            OUT[f"lam{lam:g}"] = rows
            print(f"label coefficient {lam:g}: other mass {co:+.4f}, own mass {cs:+.4f}; rate of the momentum / (m1 m2 / r^2) for the pair 4:1: {rows[3]['Pdot']:+.3e}", flush=True)
        json.dump(OUT, open(os.path.join(HERE, "res_coefficient.json"), "w"))
        sys.exit()
    base = [(1.0, 1.0), (2.0, 1.0), (1.0, 2.0), (4.0, 1.0), (1.0, 4.0), (3.0, 3.0)]
    OUT = {}
    for label in (True, False):
        for scale in (1e-3, 3e-4, 1e-4):
            rows = {"before": [], "before, from where the other was held": [], "after": []}
            for b1, b2 in base:
                m1, m2 = b1 * scale, b2 * scale
                sim = Sim(m1, m2, label); n = sim.run()
                for name, lo, hi, held in (("before", 0.2, 0.8, False), ("before, from where the other was held", 0.2, 0.8, True), ("after", 1.5, 2.5, False)):
                    a1, a2, dev, Pdot, r = measure(sim, n, lo, hi, held)
                    rows[name].append(dict(m1=m1, m2=m2, a1=a1, a2=a2, dev=dev, Pdot=Pdot, r=r))
            OUT[f"{'label' if label else 'no_label'}_{scale:g}"] = rows
            for name in rows:
                A = np.array([[w["m2"] / w["r"], w["m1"] / w["r"]] for w in rows[name]]); y = np.array([w["a1"] - 1 for w in rows[name]])
                co, cs = np.linalg.lstsq(A, y, rcond=None)[0]
                extra = ""
                if name == "after":
                    extra = (f"; largest |a1 - general relativity's| / Newtonian {max(w['dev'] for w in rows[name]):.1e}; "
                             f"largest rate of the momentum / (m1 m2 / r^2) {max(abs(w['Pdot']) for w in rows[name]):.1e}")
                print(f"{'with the label' if label else 'without the label'}, m/r = {scale:g} to {4 * scale:g}, {name}: other mass {co:+.4f}, own mass {cs:+.4f}{extra}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_twobody.json"), "w"))
