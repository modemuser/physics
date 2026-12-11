"""Run 1120: precession of a spin at rest in a flow with curl, with and without the extra turn (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("C = lambda f")[0])
ZT = [Z, Z, Z]; cen = (32, 32, 32); X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]; h = 1e-3; EI = np.eye(3)
Er = math.asin(CD * math.sin(MU)); e_ = lambda p_: math.asin(CD * math.sqrt(1 - (math.cos(MU) * math.cos(p_)) ** 2)); kr = Er * (e_(h) + e_(-h) - 2 * e_(0)) / h ** 2
eps = 0.5; q = 2 * math.pi / N; Fz = -eps * np.sin(q * X[1]); curl_x = -eps * q * np.cos(q * X[1]); th = [Z, Z, Er * Fz]
def prepare():
    env = np.exp(-(X[0] ** 2 + X[1] ** 2 + X[2] ** 2) / (4 * 25.0)).astype(complex); zero = np.zeros_like(env); P = np.stack([env, zero]); M = np.stack([zero, zero]); P, M, kept = A.project(P, M, m, bg); P, M = P.astype(complex), M.astype(complex)
    P1, M1, _ = stepF(P, M, ZT, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / nrm, M / nrm
def spin(P, M): return np.array([float(np.real((np.conj(P) * sig(EI[i], P)).sum() + (np.conj(M) * sig(EI[i], M)).sum())) for i in range(3)])
def run_case(kappa, sP, sM, flow=True, steps=30):
    P, M = prepare(); s0 = spin(P, M); ang = [0.0]; dens0 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); wcos = float((dens0 * np.cos(q * X[1])).sum())
    for t in range(steps):
        P, M, _ = stepF(P, M, th if flow else ZT, sgf)
        if kappa: P = rx(P, sP * 2 * kappa * curl_x); M = rx(M, sM * 2 * kappa * curl_x)
        s = spin(P, M); ang.append(math.atan2(s[1], s[2]))
    ang = np.unwrap(np.array(ang)); rate = float(np.polyfit(np.arange(steps + 1)[4:], ang[4:], 1)[0]); return rate, s0, spin(P, M), wcos
r0, s0, s1, wcos = run_case(0, 0, 0, flow=False); frame = 0.5 * kr * eps * q * wcos
print("unit E_rest d^2E/dp^2 = %.5f; packet's spin at the start %s; frame's rate (half the curl of the drift, averaged over the packet) %.5f per step" % (kr, np.round(s0, 4), frame))
print("no flow at all:                rate of turning about x %+.6f (%.2f of the frame's); spin after 30 steps %s" % (r0, r0 / frame, np.round(s1, 3)), flush=True); OUT["none"] = r0
r1, _, s1, _ = run_case(0, 0, 0); print("link phases alone:             rate %+.6f (%.3f of the frame's); spin after 30 steps %s" % (r1, r1 / frame, np.round(s1, 3)), flush=True); OUT["link"] = r1
for sP, sM in ((1, 1), (-1, -1), (1, -1), (-1, 1)):
    r2, _, s2, _ = run_case(kr / 4, sP, sM); print("with the extra turn, signs %+d %+d: rate %+.6f (%.3f of the frame's); spin after 30 steps %s" % (sP, sM, r2, r2 / frame, np.round(s2, 3)), flush=True); OUT["extra_%d_%d" % (sP, sM)] = r2
OUT["frame"] = frame; json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
