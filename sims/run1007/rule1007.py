"""Run 1007: paper II's moving-matter results redone with the rule itself (see lab_notes.md).
usage: rule1007.py rest | width | diag | qv | pair | flyby | pulse | clump | stab
"""
import sys, os, json, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob, site  # noqa: E402


def ramp(t, tr):
    return 1.0 if t >= tr else float(np.sin(0.5 * np.pi * t / tr) ** 2)


def sim(N, T, matter, tr, record=None, sponge=None):
    """matter(t) -> list of bodies, each {'E': (idx, k), 'O': (idx, k)}. Returns E, O at step T and Q[t][body]."""
    E = np.ones((N, N, N)); Eo = E.copy(); O = np.ones((N, N, N)); Oo = O.copy()
    Qh = []
    for t in range(T):
        uO = up(O); dE = down(E)
        En = 2 * uO - Eo; On = 2 * dE - Oo
        a = ramp(t + 1, tr); q = []
        for body in matter(t + 1):
            qb = 0.0
            if "E" in body:
                idx, k = body["E"]; d = 2 * a * k * uO[idx]; np.subtract.at(En, idx, d); qb += float(d.sum())
            if "O" in body:
                idx, k = body["O"]; d = 2 * a * k * dE[idx]; np.subtract.at(On, idx, d); qb += float(d.sum())
            q.append(qb)
        Qh.append(q)
        if sponge is not None:
            En = 1 + (En - 1) * sponge; On = 1 + (On - 1) * sponge
            E = 1 + (E - 1) * sponge; O = 1 + (O - 1) * sponge
        Eo, E, Oo, O = E, En, O, On
        if record is not None:
            record(t + 1, E, O)
    return E, O, np.array(Qh)


def blob(center, sigma, K, N):
    b = gauss_blob(center, sigma, K, N)
    return {s: (b[s][0], b[s][1]) for s in b}


def cell(p, k, N):
    s, i = site(p, N)
    return {s: ((np.array([i[0]]), np.array([i[1]]), np.array([i[2]])), np.array([k]))}


def U_at(E, p, N):
    """U at the even site p (site coordinates)."""
    return 2 - 2 * float(E[(p[0] // 2) % N, (p[1] // 2) % N, (p[2] // 2) % N])


OUT = {}
def say(s):
    print(s, flush=True)


def moving_rows(E, N, cT, v, Q, ds=(16, 32, 48)):
    """ahead, behind, side for motion along x; the field is centred at cT + v."""
    M = 2 * Q / math.pi
    rows = []
    for d in ds:
        a = (d - v) * U_at(E, (cT + d, 0, 0), N) / M
        b = (d + v) * U_at(E, (cT - d, 0, 0), N) / M
        s = d * U_at(E, (cT, d, 0), N) / M
        rows.append(dict(d=d, ahead=a, behind=b, side=s))
    return rows


what = sys.argv[1]
if what == "rest":
    N, T, TR = 256, 220, 60
    E, O, Q = sim(N, T, lambda t: [cell((0, 0, 0), 0.5, N)], TR)
    OUT["one"] = dict(Q_last=Q[-2:, 0].tolist(), U_on_cell=U_at(E, (0, 0, 0), N))
    say(f"rest one cell: Q last two steps {Q[-2, 0]:.6f} {Q[-1, 0]:.6f} (proven 0.835700 at every second step); U on the cell {U_at(E, (0, 0, 0), N):.6f} (proven 1.164300)")
    E, O, Q = sim(N, T, lambda t: [cell((0, 0, 0), 0.5, N), cell((12, 0, 0), 0.5, N)], TR)
    OUT["two"] = dict(Q_last=Q[-2:].tolist())
    say(f"rest two cells 12 sites apart: Q last two steps {Q[-2].tolist()} {Q[-1].tolist()} (proven 0.817637 each)")

elif what in ("width", "width2"):
    N, T, TR = 192, 180, 48
    def block(x, K):
        """sharp-edged block: sites with |y|, |z| <= 1 and x within 2 of the centre (linear overlap at the ends)."""
        out = {"E": [[], [], [], []], "O": [[], [], [], []]}
        for xi in range(int(math.floor(x)) - 3, int(math.floor(x)) + 5):
            w = max(0.0, min(xi + 0.5, x + 2) - max(xi - 0.5, x - 2))
            if w <= 1e-12:
                continue
            if xi % 2 == 0:
                o = out["E"]; o[0].append((xi // 2) % N); o[1].append(0); o[2].append(0); o[3].append(w)
            else:
                for y in (-1, 1):
                    for z in (-1, 1):
                        o = out["O"]; o[0].append(((xi - 1) // 2) % N); o[1].append(((y - 1) // 2) % N); o[2].append(((z - 1) // 2) % N); o[3].append(w / 4)
        tot = sum(out["E"][3]) + sum(out["O"][3])
        return {s: ((np.array(o[0]), np.array(o[1]), np.array(o[2])), np.array(o[3]) * K / tot) for s, o in out.items() if o[3]}
    for shape in (("g0.5", "g0.7", "g0.9") if what == "width2" else ("g1.2", "g1.6", "g2.0", "g3.0", "block")):
        for v in (0.3, 0.6):
            cT = 2 * int(round(v * T / 4)); x0 = cT - v * T
            mk = (lambda t: [block(x0 + v * t, 1.0)]) if shape == "block" else (lambda t, sg=float(shape[1:]): [blob((x0 + v * t, 0.0, 0.0), sg, 1.0, N)])
            E, O, Q = sim(N, T, mk, TR)
            Ql = Q[-40:, 0]; rows = moving_rows(E, N, cT, v, float(Ql.mean()), ds=(32,))
            r = rows[0]; g = 1 / math.sqrt(1 - v * v)
            OUT[f"{shape}_v{v}"] = dict(rows=rows, Q_mean=float(Ql.mean()), swing=float((Ql.max() - Ql.min()) / Ql.mean()), u_min=float(E.min()), u_max=float(E.max()))
            say(f"width {shape:5s} v={v}: at 32 sites ahead {r['ahead']:.4f} behind {r['behind']:.4f} side {r['side']:.4f} (1, 1, {g:.4f}); "
                f"Q swing {100 * (Ql.max() - Ql.min()) / Ql.mean():.2f}%; u in [{E.min():.3f}, {E.max():.3f}]")

elif what == "diag":
    N, T, TR = 192, 180, 48
    for name, dirv, vs in (("face", (1, 1, 0), (0.6,)), ("body", (1, 1, 1), (0.3, 0.6, 0.85))):
        L = math.sqrt(sum(c * c for c in dirv)); u = np.array(dirv) / L
        perp = (0, 0, 1) if name == "face" else (1, -1, 0)
        Lp = math.sqrt(sum(c * c for c in perp))
        for v in vs:
            m = 2 * int(round(v * T / L / 4))
            cT = m * np.array(dirv)
            E, O, Q = sim(N, T, lambda t: [blob(tuple(cT - v * (T - t) * u), 3.0, 1.0, N)], TR)
            Qm = float(Q[-40:, 0].mean()); M = 2 * Qm / math.pi; rows = []
            for j in (8, 12, 16, 24):
                if name == "face" and j > 20:
                    pass
                pa = tuple(int(c) for c in cT + j * np.array(dirv)); pb = tuple(int(c) for c in cT - j * np.array(dirv))
                jp = 2 * int(round(j * L / Lp / 2)); ps = tuple(int(c) for c in cT + jp * np.array(perp))
                rows.append(dict(r=j * L, ahead=(j * L - v) * U_at(E, pa, N) / M, behind=(j * L + v) * U_at(E, pb, N) / M,
                                 r_side=jp * Lp, side=jp * Lp * U_at(E, ps, N) / M))
            OUT[f"{name}_v{v}"] = dict(rows=rows, Q=Qm, swing=float((Q[-40:, 0].max() - Q[-40:, 0].min()) / Qm))
            say(f"diag {name} v={v}: Q {Qm:.5f} (swing {100 * OUT[f'{name}_v{v}']['swing']:.2f}%); 1/sqrt(1-v^2) = {1 / math.sqrt(1 - v * v):.4f}")
            for r in rows:
                say(f"      r={r['r']:5.1f}: ahead {r['ahead']:.4f} behind {r['behind']:.4f}  side (r={r['r_side']:.1f}) {r['side']:.4f}")

elif what == "qv":
    N, T, TR = 192, 180, 48
    for K, sg in ((0.2, 3.0), (1.0, 3.0), (4.0, 3.0), (1.0, 2.0), (1.0, 5.0)):
        Qv = {}
        for v in (0.0, 0.3, 0.6):
            cT = 2 * int(round(v * T / 4)); x0 = cT - v * T
            E, O, Q = sim(N, T, lambda t: [blob((x0 + v * t, 0.0, 0.0), sg, K, N)], TR)
            Qv[v] = float(Q[-20:, 0].mean())
        sh = 1 - Qv[0.0] / (2 * K)
        c3 = (1 - Qv[0.3] / Qv[0.0]) / 0.09; c6 = (1 - Qv[0.6] / Qv[0.0]) / 0.36
        OUT[f"K{K}_s{sg}"] = dict(Q=Qv, shielding=sh, coef03=c3, coef06=c6)
        say(f"qv K={K} sigma={sg}: Q(0) = {Qv[0.0]:.6f}, self-shielding {sh:.4f}; (1 - Q(v)/Q(0))/v^2 = {c3:.4f}, {c6:.4f}; over shielding {c3 / sh:.3f}, {c6 / sh:.3f}")

elif what == "pair":
    N, T, TR, sg, K, sep = 192, 180, 48, 2.0, 1.0, 16
    def run(v, offs):
        cT = 2 * int(round(v * T / 4)); x0 = cT - v * T
        E, O, Q = sim(N, T, lambda t: [blob((x0 + v * t + ox, float(oy), 0.0), sg, K, N) for ox, oy in offs], TR)
        return Q[-20:].mean(axis=0)
    res = {}
    for v in (0.0, 0.3, 0.6):
        single = float(run(v, [(0, 0)])[0]); across = run(v, [(0, 0), (0, sep)]).tolist(); along = run(v, [(0, 0), (sep, 0)]).tolist()
        res[v] = dict(single=single, across=across, along=along)
        say(f"pair v={v}: single {single:.6f}; across {across[0]:.6f} {across[1]:.6f}; along rear {along[0]:.6f} front {along[1]:.6f}")
    d0 = res[0.0]["single"] - res[0.0]["across"][0]; d0l = res[0.0]["single"] - res[0.0]["along"][0]
    for v in (0.3, 0.6):
        o = res[v]; g = 1 / math.sqrt(1 - v * v); f = o["single"] / res[0.0]["single"]
        o["ratio_across"] = (o["single"] - o["across"][0]) / d0
        o["ratio_along"] = [(o["single"] - o["along"][0]) / d0l, (o["single"] - o["along"][1]) / d0l]
        say(f"pair v={v}: deficit / deficit at rest: across {o['ratio_across']:.4f} (expected {g * f:.4f}); along rear {o['ratio_along'][0]:.4f}, front {o['ratio_along'][1]:.4f} (expected {f:.4f})")
    OUT.update({str(k): v for k, v in res.items()}); OUT["rest_deficit_across"] = d0; OUT["rest_deficit_along"] = d0l

elif what == "flyby":
    N, T, TR, K, b, tc = 192, 220, 48, 1.0, 16, 140
    def run(v, mover):
        def m(t):
            bodies = [blob((0.0, 0.0, 0.0), 2.0, K, N)]
            if mover:
                bodies.append(blob((v * (t - tc), float(b), 0.0), 2.0, K, N))
            return bodies
        E, O, Q = sim(N, T, m, TR)
        return Q
    Qalone = run(0.0, False)[:, 0]
    Qpair = run(0.0, True)
    c_rest = (Qalone[-1] - Qpair[-1, 0]) / ((2 * Qpair[-1, 1] / math.pi) / b)
    OUT["rest_ratio"] = float(c_rest)
    say(f"flyby: at rest, deficit / field of the other = {c_rest:.4f}")
    for v in (0.3, 0.6):
        Q = run(v, True); rows = []
        for n in (80, 100, 120, 130, 140, 150, 160, 180, 200):
            xi = v * (n - tc + 1)                                   # read on arrival: one step ahead
            Um = (2 * Q[n - 1, 1] / math.pi) / math.sqrt(xi * xi + (1 - v * v) * b * b)
            rows.append(dict(t=n, ratio=float((Qalone[n - 1] - Q[n - 1, 0]) / Um)))
        OUT[f"v{v}"] = rows
        say(f"flyby v={v}: deficit / field of the mover at steps 80..200: " + " ".join(f"{r['ratio']:.4f}" for r in rows))

elif what == "pulse":
    N, T, TR, K, P = 192, 300, 48, 1.0, 40.0
    rec = {d: [] for d in (20, 40, 60, 80)}; tt = []
    def record(t, E, O):
        if t % 2 == 0:
            tt.append(t)
            for d in rec:
                rec[d].append(d * U_at(E, (d, 0, 0), N))
    E, O, Q = sim(N, T, lambda t: [blob((0.0, 0.0, 0.0), 2.0, K * (1 + 0.2 * math.sin(2 * math.pi * t / P)) if t >= TR else K, N)], TR, record=record)
    tt = np.array(tt)
    def phase_amp(t, y):
        w = 2 * math.pi / P; y = np.array(y) - np.mean(y)
        a = 2 * np.mean(y * np.sin(w * t)); bq = 2 * np.mean(y * np.cos(w * t))
        return math.atan2(bq, a), math.hypot(a, bq)
    ts = np.arange(1, T + 1); sel = ts >= 140
    phQ, aQ = phase_amp(ts[sel], 2 * Q[sel, 0] / math.pi)
    say(f"pulse: 2Q/pi swings by {aQ:.5f} about {2 * Q[sel, 0].mean() / math.pi:.5f}")
    for d in rec:
        lo = max(140, d + 60); s2 = (tt >= lo) & (tt < lo + 120)
        ph, am = phase_amp(tt[s2], np.array(rec[d])[s2])
        lag = ((phQ - ph) % (2 * math.pi)) / (2 * math.pi) * P
        OUT[d] = dict(amp_ratio=am / aQ, lag=lag)
        say(f"      d={d}: r U swings by {am:.5f} (ratio to the source {am / aQ:.4f}); lag {lag:.2f} steps modulo {P:.0f} (speed one: {d % P:.2f})")

elif what == "clump":
    N, T, SP = 128, 1400, 20
    a = np.arange(N); dist = np.minimum(a, N - 1 - a)
    m1 = np.where(dist < SP, 1 - 0.15 * ((SP - dist) / SP) ** 2, 1.0)
    sponge = m1[:, None, None] * m1[None, :, None] * m1[None, None, :]
    c = N // 2
    def ball(R):
        b = np.arange(-R // 2 - 1, R // 2 + 2); X, Y, Z = np.meshgrid(b, b, b, indexing="ij")
        mE = 4 * (X * X + Y * Y + Z * Z) <= R * R; mO = (2 * X + 1) ** 2 + (2 * Y + 1) ** 2 + (2 * Z + 1) ** 2 <= R * R
        return (X[mE] + c, Y[mE] + c, Z[mE] + c), (X[mO] + c, Y[mO] + c, Z[mO] + c)
    static = {(8, 0.5): 14.2357, (12, 0.5): 22.3779, (8, 0.99): 14.8904}
    for R, k, tr in ((8, 0.5, 48), (8, 0.99, 48), (12, 0.5, 48), (12, 0.5, 240), (8, 0.99, 240)):
        iE, iO = ball(R)
        body = {"E": (iE, np.full(len(iE[0]), k)), "O": (iO, np.full(len(iO[0]), k))}
        umin = [1.0]
        def record(t, E, O):
            umin[0] = min(umin[0], float(E.min()), float(O.min()))
        E, O, Q = sim(N, T, lambda t: [body], tr, record=record, sponge=sponge)
        M = 2 * Q[:, 0] / math.pi; wins = [(200, 320), (400, 520), (600, 720), (800, 920), (1000, 1120), (1280, 1400)]
        mean = float(M[1000:].mean()); amp = [float((M[a_:b_].max() - M[a_:b_].min()) / 2 / mean) for a_, b_ in wins]
        OUT[f"R{R}_k{k}_ramp{tr}"] = dict(mean_late=mean, static=static[(R, k)], rel_amp=amp, M_series=M[::10].tolist(), u_min=umin[0])
        say(f"clump R={R} k={k} switch-on {tr}: late mean M {mean:.4f} (static {static[(R, k)]:.4f}, ratio {mean / static[(R, k)]:.5f}); "
            f"half swing / mean in six windows: " + " ".join(f"{x:.5f}" for x in amp) + f"; lowest u {umin[0]:.3f}")

elif what == "clump0":
    # no sponge: does a ball reach run 1006's static mass? (the field has not come round the box before step 512)
    N, T, tr = 256, 440, 240
    c = N // 2
    def ball(R):
        b = np.arange(-R // 2 - 1, R // 2 + 2); X, Y, Z = np.meshgrid(b, b, b, indexing="ij")
        mE = 4 * (X * X + Y * Y + Z * Z) <= R * R; mO = (2 * X + 1) ** 2 + (2 * Y + 1) ** 2 + (2 * Z + 1) ** 2 <= R * R
        return (X[mE] + c, Y[mE] + c, Z[mE] + c), (X[mO] + c, Y[mO] + c, Z[mO] + c)
    static = {(8, 0.5): 14.2357, (12, 0.5): 22.3779, (8, 0.99): 14.8904}
    for R, k in ((8, 0.5), (8, 0.99), (12, 0.5)):
        iE, iO = ball(R)
        body = {"E": (iE, np.full(len(iE[0]), k)), "O": (iO, np.full(len(iO[0]), k))}
        E, O, Q = sim(N, T, lambda t: [body], tr)
        M = 2 * Q[:, 0] / math.pi
        OUT[f"R{R}_k{k}"] = dict(M_late=float(M[-60:].mean()), M_min=float(M[-60:].min()), M_max=float(M[-60:].max()), static=static[(R, k)])
        say(f"clump0 R={R} k={k}, switch-on {tr}, no sponge: M over the last 60 steps {M[-60:].mean():.4f} ({M[-60:].min():.4f} to {M[-60:].max():.4f}); static {static[(R, k)]:.4f}; ratio {M[-60:].mean() / static[(R, k)]:.5f}")

elif what.startswith("table"):
    # the blob of paper II's table, matter on every site: N = 256, T = 220, switch-on 60, sigma 3, total conversion 1
    N, T, TR = 256, 220, 60
    v = float(what.split("_")[1])
    cT = 2 * int(round(v * T / 4)); x0 = cT - v * T
    E, O, Q = sim(N, T, lambda t: [blob((x0 + v * t, 0.0, 0.0), 3.0, 1.0, N)], TR)
    Qm = float(Q[-20:, 0].mean())
    rows = []
    for d in (16, 24, 32, 48, 64, 80):
        rows.append(dict(d=d, ahead=(d - v) * U_at(E, (cT + d, 0, 0), N), behind=(d + v) * U_at(E, (cT - d, 0, 0), N), side=d * U_at(E, (cT, d, 0), N)))
    OUT.update(v=v, Q=Qm, twoQ_over_pi=2 * Qm / math.pi, rows=rows, T=T, t_ramp=TR)
    say(f"table v={v}: 2Q/pi = {2 * Qm / math.pi:.5f}; 1/sqrt(1-v^2) = {1 / math.sqrt(1 - v * v):.4f}")
    for r in rows:
        say(f"      d={r['d']:3d}: r U ahead {r['ahead']:.5f} behind {r['behind']:.5f} side {r['side']:.5f}  side/ahead {r['side'] / r['ahead']:.4f} side/behind {r['side'] / r['behind']:.4f}")

elif what == "ring":
    # a ring of matter turning about the z axis: the fields for both senses of rotation and at rest
    N, T, TR, R, nb, K = 192, 240, 48, 16.0, 24, 0.1
    pts = [(0, 0, z) for z in (0, 8, 16, 32)] + [(x, 0, 0) for x in (32, 48, 64)] + [(0, y, 0) for y in (32, 48)] + [(24, 24, 0), (32, 0, 16)]
    res = {}
    for v in (0.0, 0.3, -0.3):
        w = v / R
        def m(t, w=w):
            return [blob((R * math.cos(2 * math.pi * i / nb + w * t), R * math.sin(2 * math.pi * i / nb + w * t), 0.0), 2.0, K, N) for i in range(nb)]
        E, O, Q = sim(N, T, m, TR)
        res[v] = dict(Q=float(Q[-20:].sum(axis=1).mean()), U=[U_at(E, p, N) for p in pts])
        say(f"ring v={v:+.1f}: total Q {res[v]['Q']:.6f}; U at {len(pts)} points: " + " ".join(f"{u:.6f}" for u in res[v]["U"]))
    U0, Up, Um = (np.array(res[v]["U"]) for v in (0.0, 0.3, -0.3))
    say("ring: largest |U(+v) - U(-v)| / U = %.2e;  largest |U(+v) - U(0)| / U = %.2e;  Q(v)/Q(0) = %.5f" % (float(np.abs(Up - Um).max() / U0.mean()), float((np.abs(Up - U0) / U0).max()), res[0.3]["Q"] / res[0.0]["Q"]))
    OUT.update({str(k): v for k, v in res.items()}); OUT["points"] = pts

elif what == "stab":
    N, T = 32, 20000
    for name, mk in (("one cell k=0.5", lambda t: [cell((0, 0, 0), 0.5, N)]), ("blob K=1 sigma 2", None)):
        if mk is None:
            b0 = blob((0.0, 0.0, 0.0), 2.0, 1.0, N); mk = lambda t: [b0]
        top = [0.0]; marks = {}
        def record(t, E, O):
            top[0] = max(top[0], float(np.abs(E).max()), float(np.abs(O).max()))
            if t in (200, 2000, 8000, 20000):
                marks[t] = top[0]
        sim(N, T, mk, 0, record=record)
        OUT[name] = marks
        say(f"stab {name}, switched on at once, {N}^3 even sites periodic: largest |u| so far at steps 200, 2000, 8000, 20000: " + ", ".join(f"{marks[t]:.3f}" for t in sorted(marks)))

json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1, default=float)
say("done " + what)
