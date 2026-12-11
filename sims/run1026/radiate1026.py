"""Run 1026: what two bodies in orbit radiate (see lab_notes.md). usage: radiate1026.py exact | eccentric | lattice [N]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob, ramp  # noqa: E402
what = sys.argv[1]; OUT = {}


# ---------- the exact retarded sum
def lw_power(bodies, R, omega, r=1e5, nth=24, nph=48, nt=96):
    """power through a sphere of radius r from sources on circles of radius R in the x-y plane, angular speed omega.
    bodies: list of (mass, phase). Returns (field, label) with the label counted like the field (factor -4 not put in)."""
    th, wth = np.polynomial.legendre.leggauss(nth)          # cos(theta) nodes
    ph = 2 * np.pi * (np.arange(nph) + 0.5) / nph
    CT, PH = np.meshgrid(th, ph, indexing="ij"); ST = np.sqrt(1 - CT ** 2)
    n = np.stack([ST * np.cos(PH), ST * np.sin(PH), CT], axis=-1); X = r * n
    Tper = 2 * np.pi / omega; ts = Tper * np.arange(nt) / nt; h = Tper * 1e-4

    def fields(t):
        U = np.zeros(CT.shape); L = np.zeros(CT.shape + (3,))
        for m, p0 in bodies:
            tr = np.full(CT.shape, t - r)
            for _ in range(60):                               # retarded time
                a = omega * tr + p0
                pos = np.stack([R * np.cos(a), R * np.sin(a), np.zeros_like(a)], axis=-1)
                tr = t - np.linalg.norm(X - pos, axis=-1)
            a = omega * tr + p0
            pos = np.stack([R * np.cos(a), R * np.sin(a), np.zeros_like(a)], axis=-1)
            vel = np.stack([-R * omega * np.sin(a), R * omega * np.cos(a), np.zeros_like(a)], axis=-1)
            d = X - pos; D = np.linalg.norm(d, axis=-1); nn = d / D[..., None]
            den = D * (1 - (nn * vel).sum(-1))
            U += m / den; L += m * vel / den[..., None]
        return U, L
    PU = 0.0; PL = 0.0
    for t in ts:
        U1, L1 = fields(t + h); U0, L0 = fields(t - h)
        Ut = (U1 - U0) / (2 * h); Lt = (L1 - L0) / (2 * h)
        w = wth[:, None] * (2 * np.pi / nph)
        PU += float((w * Ut ** 2).sum()) * r * r / (4 * np.pi); PL += float((w * (Lt ** 2).sum(-1)).sum()) * r * r / (4 * np.pi)
    return PU / nt, PL / nt


if what == "exact":
    M, R = 1.0, 1.0
    print("two equal bodies opposite each other on a circle; general relativity: (32/5) mu^2 d^4 omega^6 = (128/5) M^2 R^4 omega^6")
    for v in (0.02, 0.05, 0.1, 0.2, 0.3, 0.4):
        om = v / R; PU, PL = lw_power([(M, 0.0), (M, np.pi)], R, om)
        gr = 128 / 5 * M * M * R ** 4 * om ** 6
        OUT[f"pair_v{v}"] = dict(field=PU / gr, label=-4 * PL / gr, both=(PU - 4 * PL) / gr)
        print(f"   v = {v}: field {PU / gr:+.4f} of general relativity's rate (1/6 = {1 / 6:.4f}); label, counted with -4, {-4 * PL / gr:+.4f} (-5/3 = {-5 / 3:.4f}); "
              f"together {(PU - 4 * PL) / gr:+.4f} (-3/2)", flush=True)
    print("two unequal bodies (masses 1 and 1/3, about their centre of mass)")
    for v in (0.05, 0.2):                                     # v is the relative speed
        m1, m2 = 1.0, 1 / 3; d = 1.0; om = v / d; mu = m1 * m2 / (m1 + m2)
        r1, r2 = d * m2 / (m1 + m2), d * m1 / (m1 + m2)               # each on its own circle about the centre of mass
        def lw2(om, r=1e5, nth=24, nph=48, nt=96):
            xs, wth = np.polynomial.legendre.leggauss(nth); ph = 2 * np.pi * (np.arange(nph) + 0.5) / nph
            CT, PH = np.meshgrid(xs, ph, indexing="ij"); ST = np.sqrt(1 - CT ** 2)
            n = np.stack([ST * np.cos(PH), ST * np.sin(PH), CT], axis=-1); X = r * n
            Tper = 2 * np.pi / om; h = Tper * 1e-4; PU = PL = 0.0
            def fields(t):
                U = np.zeros(CT.shape); L = np.zeros(CT.shape + (3,))
                for m, rad, p0 in ((m1, r1, 0.0), (m2, r2, np.pi)):
                    tr = np.full(CT.shape, t - r)
                    for _ in range(60):
                        a = om * tr + p0; pos = np.stack([rad * np.cos(a), rad * np.sin(a), np.zeros_like(a)], axis=-1)
                        tr = t - np.linalg.norm(X - pos, axis=-1)
                    a = om * tr + p0; pos = np.stack([rad * np.cos(a), rad * np.sin(a), np.zeros_like(a)], axis=-1)
                    vel = np.stack([-rad * om * np.sin(a), rad * om * np.cos(a), np.zeros_like(a)], axis=-1)
                    dd = X - pos; D = np.linalg.norm(dd, axis=-1); nn = dd / D[..., None]; den = D * (1 - (nn * vel).sum(-1))
                    U += m / den; L += m * vel / den[..., None]
                return U, L
            for t in Tper * np.arange(nt) / nt:
                U1, L1 = fields(t + h); U0, L0 = fields(t - h)
                w = wth[:, None] * (2 * np.pi / nph)
                PU += float((w * ((U1 - U0) / (2 * h)) ** 2).sum()) * r * r / (4 * np.pi)
                PL += float((w * (((L1 - L0) / (2 * h)) ** 2).sum(-1)).sum()) * r * r / (4 * np.pi)
            return PU / nt, PL / nt
        PU, PL = lw2(om); gr = 32 / 5 * mu ** 2 * d ** 4 * om ** 6
        OUT[f"unequal_v{v}"] = dict(field=PU / gr, label=-4 * PL / gr)
        print(f"   relative speed {v}: field {PU / gr:+.4f}, label {-4 * PL / gr:+.4f}, together {(PU - 4 * PL) / gr:+.4f} of general relativity's rate", flush=True)
    print("one body forced round a circle: (1/3) M^2 R^2 omega^4")
    for v in (0.02, 0.1, 0.3, 0.4):
        om = v / R; PU, PL = lw_power([(M, 0.0)], R, om); dip = M * M * R * R * om ** 4 / 3
        OUT[f"one_v{v}"] = dict(field=PU / dip, P=PU)
        print(f"   v = {v}: field {PU / dip:.4f} of the dipole formula", flush=True)

elif what == "eccentric":
    a, ecc, Mtot = 1.0, 0.5, 1e-3
    nmean = math.sqrt(Mtot / a ** 3); Tper = 2 * np.pi / nmean

    def orbit(t, m1, m2):
        """positions, velocities and forced sources of the two bodies at times t (array)"""
        Ma = nmean * t; Ea = Ma.copy()
        for _ in range(60):
            Ea = Ea - (Ea - ecc * np.sin(Ea) - Ma) / (1 - ecc * np.cos(Ea))
        b = a * math.sqrt(1 - ecc ** 2); Ed = nmean / (1 - ecc * np.cos(Ea))
        rel = np.stack([a * (np.cos(Ea) - ecc), b * np.sin(Ea), np.zeros_like(Ea)], axis=-1)
        vrel = np.stack([-a * np.sin(Ea) * Ed, b * np.cos(Ea) * Ed, np.zeros_like(Ea)], axis=-1)
        r = np.linalg.norm(rel, axis=-1); out = []
        for m, mo, f in ((m1, m2, m2 / Mtot), (m2, m1, -m1 / Mtot)):
            v = f * vrel
            out.append((f * rel, v, m * (1 + 1.5 * (v ** 2).sum(-1) - mo / r)))
        return out

    xs, wth = np.polynomial.legendre.leggauss(16); nph = 32; ph = 2 * np.pi * (np.arange(nph) + 0.5) / nph
    CT, PH = np.meshgrid(xs, ph, indexing="ij"); ST = np.sqrt(1 - CT ** 2)
    nvec = np.stack([ST * np.cos(PH), ST * np.sin(PH), CT], axis=-1); rr = 1e6; X = rr * nvec; w = wth[:, None] * (2 * np.pi / nph)

    def fields(t, m1, m2):
        U = np.zeros(CT.shape); L = np.zeros(CT.shape + (3,))
        for i in (0, 1):
            tr = np.full(CT.shape, t - rr)
            for _ in range(40):
                pos = orbit(tr, m1, m2)[i][0]; tr = t - np.linalg.norm(X - pos, axis=-1)
            pos, vel, sg = orbit(tr, m1, m2)[i]
            d = X - pos; D = np.linalg.norm(d, axis=-1); nn = d / D[..., None]; den = D * (1 - (nn * vel).sum(-1))
            U += sg / den; L += (sg / den)[..., None] * vel
        return U, L

    for m1, m2 in ((Mtot / 2, Mtot / 2), (0.75 * Mtot, 0.25 * Mtot)):
        nt = 256; ts = Tper * (np.arange(nt) + 0.5) / nt; h = Tper * 2e-4; PU = PL = 0.0
        for t in ts:
            U1, L1 = fields(t + h, m1, m2); U0, L0 = fields(t - h, m1, m2)
            PU += float((w * ((U1 - U0) / (2 * h)) ** 2).sum()) * rr * rr / (4 * np.pi)
            PL += float((w * (((L1 - L0) / (2 * h)) ** 2).sum(-1)).sum()) * rr * rr / (4 * np.pi)
        PU /= nt; PL /= nt
        # the formulas, from the third derivative of Q = sum m x x by differences
        hh = Tper * 1e-3

        def Q(t):
            o = orbit(np.array([t]), m1, m2)
            return sum(m * np.outer(o[i][0][0], o[i][0][0]) for i, m in ((0, m1), (1, m2)))
        qq = tt = 0.0
        for t in ts:
            Q3 = (Q(t + 2 * hh) - 2 * Q(t + hh) + 2 * Q(t - hh) - Q(t - 2 * hh)) / (2 * hh ** 3)
            qq += float((Q3 * Q3).sum()); tt += float(np.trace(Q3) ** 2)
        qq /= nt; tt /= nt
        fU = qq / 30 + 13 * tt / 30; fL = -qq / 3; gr = (qq - tt / 3) / 5
        OUT[f"m{m1 / Mtot}"] = dict(field=PU, field_formula=fU, label=-4 * PL, label_formula=fL, gr=gr, trace_share=tt / qq)
        print(f"masses {m1 / Mtot:.2f} and {m2 / Mtot:.2f} of the total, eccentricity {ecc}: field {PU:.4e} against the formula {fU:.4e} (ratio {PU / fU:.4f}); "
              f"label, counted with -4, {-4 * PL:.4e} against {fL:.4e} (ratio {-4 * PL / fL:.4f}); over general relativity's {gr:.4e}: field {PU / gr:+.4f}, label {-4 * PL / gr:+.4f}, "
              f"together {(PU - 4 * PL) / gr:+.4f}; mean of T^2 over mean of Q3:Q3 = {tt / qq:.4f}", flush=True)

elif what == "lattice":
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 192
    TR, R, SG, K = 48, 8.0, 2.0, 1.0

    def run(v, nb, turns=1.0):
        om = v / R; period = 2 * np.pi / om
        T = int(TR + 40 + turns * period) + 2
        assert T < 2 * N - 2 * R - 20, "the field would come round the box"
        E = np.ones((N,) * 3); Eo = E.copy(); O = np.ones((N,) * 3); Oo = O.copy()
        rows = []; Ef_prev = None
        for t in range(T):
            uO = up(O); dE = down(E)
            En = 2 * uO - Eo; On = 2 * dE - Oo
            a = ramp(t + 1, TR); dEs = np.zeros_like(E); dOs = np.zeros_like(O); Q = []
            for b in range(nb):
                ang = om * (t + 1) + 2 * np.pi * b / nb
                bl = gauss_blob((R * math.cos(ang), R * math.sin(ang), 0.0), SG, K, N)
                idx, k = bl["E"]; d = 2 * a * k * uO[idx]; np.add.at(dEs, idx, d); q = float(d.sum())
                idx, k = bl["O"]; d = 2 * a * k * dE[idx]; np.add.at(dOs, idx, d); q += float(d.sum())
                Q.append(q)
            En -= dEs; On -= dOs
            # in terms of U = 2 - 2u: U(t+1) + U(t-1) = 2 avg U(t) + 2 d;  m = 2 d / pi;  U(t+1) - U(t-1) = -2 (u(t+1) - u(t-1))
            work = float((2 / np.pi) * ((dEs * -(En - Eo)).sum() + (dOs * -(On - Oo)).sum()))
            # the energy of the field between steps t and t+1, in the same units: (1/2pi) sum [U1^2 + U0^2 - 2 U1 avg U0]
            U1E, U1O, U0E, U0O = 2 - 2 * En, 2 - 2 * On, 2 - 2 * E, 2 - 2 * O
            Ef = float(((U1E ** 2).sum() + (U1O ** 2).sum() + (U0E ** 2).sum() + (U0O ** 2).sum()
                        - 2 * (U1E * (2 - 2 * uO)).sum() - 2 * (U1O * (2 - 2 * dE)).sum()) / (2 * np.pi))
            rows.append((t + 1, work, Ef, (Ef - Ef_prev) if Ef_prev is not None else float("nan"), sum(Q)))
            Ef_prev = Ef
            Eo, E, Oo, O = E, En, O, On
        return np.array(rows), period

    for nb, v in ((1, 0.3), (2, 0.3), (2, 0.4)):
        t0 = time.time(); rows, period = run(v, nb)
        om = v / R
        bal = np.abs(rows[2:, 3] - rows[2:, 1]).max() / np.abs(rows[2:, 1]).max()
        t1 = TR + 40; sel = (rows[:, 0] > t1) & (rows[:, 0] <= t1 + int(round(period)))
        W = float(rows[sel, 1].mean()); Qm = float(rows[sel, 4].mean()); M = 2 * Qm / np.pi / nb
        PU, _ = lw_power([(M, 2 * np.pi * b / nb) for b in range(nb)], R, om)
        form = M * M * R * R * om ** 4 / 3 if nb == 1 else 128 / 30 * M * M * R ** 4 * om ** 6
        OUT[f"{nb}_v{v}"] = dict(work=W, exact=PU, formula=form, M=M, balance=float(bal), work_min=float(rows[sel, 1].min()), work_max=float(rows[sel, 1].max()),
                                 Q_swing=float((rows[sel, 4].max() - rows[sel, 4].min()) / Qm), series=rows[::2, :2].tolist())
        print(f"{nb} blob(s), v = {v}, R = {R}, turn of {period:.0f} steps: mass of each {M:.5f} (source strength swings by {OUT[f'{nb}_v{v}']['Q_swing']:.1e}); "
              f"work of the sources per step, mean over one turn {W:.4e} (between {rows[sel, 1].min():.3e} and {rows[sel, 1].max():.3e}); exact retarded sum {PU:.4e} "
              f"(ratio {W / PU:.4f}); lowest-order formula {form:.4e}; energy balance of the field, largest error over the largest work {bal:.1e}   [{time.time() - t0:.0f} s]", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
