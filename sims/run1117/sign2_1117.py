"""Run 1117: strength and sign of the flow: a body at rest dragged by a moving source (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("C = lambda f")[0])
C = lambda f: 0.5 * (f + J.avg8(f)); ZT = [Z, Z, Z]; cell0 = ([Z, Z, Z], [Z + 1.0, Z, Z], Z)
def lawm(p, mm):
    mu = mm * (1 + bg / 2) ** 2; r = math.cos(p[0]) * math.cos(p[1]) * math.cos(p[2]) - math.sin(p[0]) * math.sin(p[1]) * math.sin(p[2]); return math.asin(CD * math.sqrt(1 - (math.cos(mu) * r) ** 2))
print("Q1. E_rest x d^2E/dp^2 at rest (dwell's cos^2 = %.4f)" % CD ** 2); h = 1e-3; kap = {}
for mm in (0.3, 0.1, 0.03):
    e0 = lawm((0, 0, 0), mm); d2 = (lawm((0, h, 0), mm) + lawm((0, -h, 0), mm) - 2 * e0) / h ** 2; kap[mm] = e0 * d2; print("   mass %.2f: rest energy %.5f, d^2E/dp^2 %.4f, product %.5f" % (mm, e0, d2, e0 * d2))
OUT["Q1"] = kap
def startp(pp, centre):
    u, _ = A.spinor(pp, m, bg); P, M, kept = A.project(*A.packet(pp, centre, wd, u), m, bg); P1, M1, _ = stepF(P, M, ZT, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / nrm, M / nrm
def centre_of(P, M): d = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); return np.array([N / (2 * math.pi) * float(np.angle((d * np.exp(2j * math.pi * g_ / N)).sum())) for g_ in (J.GX, J.GY, J.GZ)]), d      # the centre on a box that closes on itself
ps_s = (0.0, 0.3, 0.25); Es = lawm(ps_s, m); Er = lawm((0, 0, 0), m); kr = kap[0.3]; g = 0.3; gF = -4 * g
res = {}
for flow in (False, True):
    Ps, Ms = startp(ps_s, (32, 22, 32)); Pr, Mr = startp((0.0, 0.0, 0.0), (32, 42, 32)); old = [Z.copy() for _ in range(3)]; cur = [Z.copy() for _ in range(3)]; V = [J.avg8(c) for c in cur]; pos = [centre_of(Pr, Mr)[0]]; pred = [np.zeros(3)]
    for t in range(40):
        rd = [C(v) for v in V]; x0, d = centre_of(Pr, Mr); pred.append(pred[-1] + np.array([-kr * float((d * rd[a]).sum()) for a in range(3)]))      # velocity = -(d^2E/dp^2) x phase = -(E_rest d^2E/dp^2) x offset
        Ps, Ms, fl = stepF(Ps, Ms, [Es * r_ for r_ in rd], sgf); Pr, Mr, _ = stepF(Pr, Mr, [Er * r_ for r_ in rd], sgf)
        if flow: new = [2 * V[a] - old[a] + 2 * gF * C(Es * fl[a]) for a in range(3)]; old, cur = cur, new; V = [J.avg8(c) for c in cur]
        pos.append(centre_of(Pr, Mr)[0])
    res[flow] = (np.array(pos) - pos[0], np.array(pred)); print("   %s: second body's centre after 20 and 40 steps moved by %s, %s; offset at its place at the end (x, y, z): %s" % ("with the flow" if flow else "control, no flow", np.array2string(res[flow][0][20], precision=5), np.array2string(res[flow][0][40], precision=5), np.array2string(np.array([float((centre_of(Pr, Mr)[1] * C(v)).sum()) for v in V]), precision=3)), flush=True)
dr = res[True][0] - res[False][0]; pr = res[True][1]
print("Q2/Q3. drift (with flow less control) along y, z after 40 steps: %s; predicted %s; ratio %s; the source moves along +y, +z" % (np.array2string(dr[40, 1:], precision=5), np.array2string(pr[40, 1:], precision=5), np.round(dr[40, 1:] / pr[40, 1:], 3)))
OUT["drift"] = dr.tolist(); OUT["pred"] = pr.tolist(); json.dump(OUT, open(os.path.join(HERE, "res_fixed.json"), "w"), indent=1)
