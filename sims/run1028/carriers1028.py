"""Run 1028: probing the obvious carriers (see lab_notes.md). usage: carriers1028.py assemble | orbit"""
import itertools, json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob, ramp  # noqa: E402
what = sys.argv[1]; OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3))

if what == "assemble":
    def kepler(a, ecc, Mtot, m1, m2):
        nmean = math.sqrt(Mtot / a ** 3)

        def orbit(t):
            Ma = nmean * t; Ea = Ma.copy()
            for _ in range(60):
                Ea = Ea - (Ea - ecc * np.sin(Ea) - Ma) / (1 - ecc * np.cos(Ea))
            b = a * math.sqrt(1 - ecc ** 2); Ed = nmean / (1 - ecc * np.cos(Ea))
            rel = np.stack([a * (np.cos(Ea) - ecc), b * np.sin(Ea), np.zeros_like(Ea)], axis=-1)
            vrel = np.stack([-a * np.sin(Ea) * Ed, b * np.cos(Ea) * Ed, np.zeros_like(Ea)], axis=-1)
            r = np.linalg.norm(rel, axis=-1); out = []
            for m, mo, f in ((m1, m2, m2 / Mtot), (m2, m1, -m1 / Mtot)):
                v = f * vrel; out.append((f * rel, v, m * (1 + 1.5 * (v ** 2).sum(-1) - mo / r), m))
            force = -(m1 * m2 / r ** 3)[..., None, None] * rel[..., :, None] * rel[..., None, :]      # the stress of the force, summed over space
            return out, force
        return orbit, 2 * np.pi / nmean

    xs, wth = np.polynomial.legendre.leggauss(16); nph = 32; ph = 2 * np.pi * (np.arange(nph) + 0.5) / nph
    CT, PH = np.meshgrid(xs, ph, indexing="ij"); ST = np.sqrt(1 - CT ** 2)
    nvec = np.stack([ST * np.cos(PH), ST * np.sin(PH), CT], axis=-1); rr = 1e7; X = rr * nvec; w = wth[:, None] * (2 * np.pi / nph)

    def powers(orbit, Tper, nt=192):
        def fields(t):
            U = np.zeros(CT.shape); L = np.zeros(CT.shape + (3,)); W = np.zeros(CT.shape + (3, 3))
            for i in (0, 1):
                tr = np.full(CT.shape, t - rr)
                for _ in range(40):
                    pos = orbit(tr)[0][i][0]; tr = t - np.linalg.norm(X - pos, axis=-1)
                pos, vel, sg, m = orbit(tr)[0][i]
                d = X - pos; D = np.linalg.norm(d, axis=-1); nn = d / D[..., None]; den = D * (1 - (nn * vel).sum(-1))
                U += sg / den; L += (sg / den)[..., None] * vel
                W += (m / den)[..., None, None] * vel[..., :, None] * vel[..., None, :]
            W += orbit(np.full(CT.shape, t - rr))[1] / rr
            return U, L, W
        h = Tper * 2e-4; P = np.zeros(3)
        for t in Tper * (np.arange(nt) + 0.5) / nt:
            U1, L1, W1 = fields(t + h); U0, L0, W0 = fields(t - h)
            Ut = (U1 - U0) / (2 * h); Lt = (L1 - L0) / (2 * h); Wt = (W1 - W0) / (2 * h)
            tr = Wt[..., 0, 0] + Wt[..., 1, 1] + Wt[..., 2, 2]
            c = rr * rr / (4 * np.pi)
            P += np.array([float((w * Ut ** 2).sum()) * c, -4 * float((w * (Lt ** 2).sum(-1)).sum()) * c,
                           float((w * (2 * (Wt ** 2).sum((-1, -2)) - 2 * tr ** 2)).sum()) * c])
        return P / nt

    def gr_rate(orbit, Tper, nt=192):
        hh = Tper * 1e-3; qq = tt = 0.0
        def Q(t):
            o = orbit(np.array([t]))[0]
            return sum(b[3] * np.outer(b[0][0], b[0][0]) for b in o)
        for t in Tper * (np.arange(nt) + 0.5) / nt:
            Q3 = (Q(t + 2 * hh) - 2 * Q(t + hh) + 2 * Q(t - hh) - Q(t - 2 * hh)) / (2 * hh ** 3)
            qq += float((Q3 * Q3).sum()); tt += float(np.trace(Q3) ** 2)
        return (qq - tt / 3) / 5 / nt

    for name, a, ecc, Mtot, share in (("circle, v = 0.02", 1.0, 0.0, 4e-4, 0.5), ("circle, v = 0.1", 1.0, 0.0, 1e-2, 0.5), ("eccentricity 0.5", 1.0, 0.5, 1e-3, 0.5),
                                      ("eccentricity 0.5, masses 3 to 1", 1.0, 0.5, 1e-3, 0.75), ("eccentricity 0.8", 1.0, 0.8, 2e-4, 0.5)):
        orbit, Tper = kepler(a, ecc, Mtot, share * Mtot, (1 - share) * Mtot)
        P = powers(orbit, Tper); gr = gr_rate(orbit, Tper)
        OUT[name] = dict(field=P[0] / gr, label=P[1] / gr, stress=P[2] / gr, total=P.sum() / gr)
        print(f"{name}: over general relativity's rate: field {P[0] / gr:+.4f}, label {P[1] / gr:+.4f}, stress potential {P[2] / gr:+.4f}, together {P.sum() / gr:+.4f}", flush=True)

elif what == "orbit":
    N, TR, R, SG, K = 128, 48, 8.0, 2.0, 1.0
    Mpair = 1.0485                                            # the mass of each blob in the pair (run 1026)
    om = math.sqrt(2 * Mpair / (2 * R) ** 3); v = om * R; half = np.pi / om
    T = int(TR + 30 + half) + 2
    ax = np.arange(N); ce = np.where(2 * ax < N, 2 * ax, 2 * ax - 2 * N).astype(float); co = np.where(2 * ax + 1 < N, 2 * ax + 1, 2 * ax + 1 - 2 * N).astype(float)

    def mask(c):
        X, Y, Z = np.meshgrid(c, c, c, indexing="ij"); return (X * X + Y * Y + Z * Z) < 90.0 ** 2
    mE, mO = mask(ce), mask(co)

    def nbE(O, e):
        for a_ in range(3):
            if e[a_] == -1:
                O = np.roll(O, 1, axis=a_)
        return O

    def nbO(E, e):
        for a_ in range(3):
            if e[a_] == 1:
                E = np.roll(E, -1, axis=a_)
        return E

    def counts(st):
        """the second count over the links (xy) and xx - yy from neighbours two sites apart, for one run"""
        E1, O1, E0, O0 = (2 - 2 * F for F in (st["E"], st["O"], st["Eo"], st["Oo"]))
        xy = 0.0
        for e in STEPS:
            q = float(((E1 - nbE(O0, e)) ** 2)[mE].sum()) + float(((O1 - nbO(E0, e)) ** 2)[mO].sum())
            xy += e[0] * e[1] * q / (16 * math.pi)
        g = []
        for i in (0, 1):
            g.append(float((((np.roll(E0, -1, axis=i) - np.roll(E0, 1, axis=i)) / 4) ** 2)[mE].sum()) + float((((np.roll(O0, -1, axis=i) - np.roll(O0, 1, axis=i)) / 4) ** 2)[mO].sum()))
        return xy, (g[0] - g[1]) * 4 / (4 * math.pi)

    runs = {name: dict(E=np.ones((N,) * 3), Eo=np.ones((N,) * 3), O=np.ones((N,) * 3), Oo=np.ones((N,) * 3), which=which) for name, which in (("a", (0,)), ("b", (1,)), ("both", (0, 1)))}
    rows = []; t0 = time.time()
    for t in range(T):
        Q = {}
        for name, st in runs.items():
            uO = up(st["O"]); dE = down(st["E"]); En = 2 * uO - st["Eo"]; On = 2 * dE - st["Oo"]; a = ramp(t + 1, TR); q = []
            for b in st["which"]:
                ang = om * (t + 1) + np.pi * b
                bl = gauss_blob((R * math.cos(ang), R * math.sin(ang), 0.0), SG, K, N)
                idx, k = bl["E"]; d = 2 * a * k * uO[idx]; np.subtract.at(En, idx, d); qq = float(d.sum())
                idx, k = bl["O"]; d = 2 * a * k * dE[idx]; np.subtract.at(On, idx, d); q.append(qq + float(d.sum()))
            st["Eo"], st["E"], st["Oo"], st["O"] = st["E"], En, st["O"], On; Q[name] = q
        if t >= TR + 30 and t % 3 == 0:
            c = {name: counts(st) for name, st in runs.items()}
            Ma, Mb = (2 * x / math.pi for x in Q["both"])
            ang = om * (t + 1)                                 # where the first blob was last placed; the field is one step behind
            rows.append((t + 1, ang, c["both"][0] - c["a"][0] - c["b"][0], c["both"][1] - c["a"][1] - c["b"][1], Ma, Mb))
    rows = np.array(rows); Ma, Mb = rows[:, 4].mean(), rows[:, 5].mean(); d = 2 * R
    amp = Ma * Mb / d * (1 - 6 * SG ** 2 / d ** 2)
    # fit a sin(2 ang) + b cos(2 ang) to each series
    A = np.stack([np.sin(2 * rows[:, 1]), np.cos(2 * rows[:, 1])], axis=1)
    cxy = np.linalg.lstsq(A, rows[:, 2], rcond=None)[0]; cdd = np.linalg.lstsq(A, rows[:, 3], rcond=None)[0]
    kin_xy = (Ma + Mb) / 2 * R * R * om * om                  # sum of M v_x v_y = -M R^2 omega^2 sin(2 ang) for two equal bodies
    OUT = dict(v=v, omega=om, Ma=float(Ma), Mb=float(Mb), xy_fit=cxy.tolist(), dd_fit=cdd.tolist(), expected_xy=-amp / 2, expected_dd=-amp, kinetic_xy=-kin_xy,
               series=rows[:, :4].tolist())
    print(f"speed {v:.4f} (a Kepler orbit for these masses), half a turn of {half:.0f} steps; masses {Ma:.4f}, {Mb:.4f}   [{time.time() - t0:.0f} s]\n"
          f"   xy part of the links' second count that needs both fields = {cxy[0]:+.5f} sin(2 angle) {cxy[1]:+.5f} cos(2 angle); "
          f"expected from the force between the bodies {-amp / 2:+.5f} sin (ratio {cxy[0] / (-amp / 2):.4f}); the bodies' own sum of M v_x v_y = {-kin_xy:+.5f} sin (ratio to the links {(-kin_xy) / cxy[0]:.4f})\n"
          f"   xx - yy from neighbours two sites apart = {cdd[0]:+.5f} sin {cdd[1]:+.5f} cos; expected {-amp:+.5f} cos (ratio {cdd[1] / (-amp):.4f}); the bodies' own M (v_x^2 - v_y^2) = {-2 * kin_xy:+.5f} cos", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
