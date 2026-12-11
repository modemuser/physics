"""Run 1119, second pass: how many times the spin is counted in what the body writes into the flow."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("C = lambda f")[0])
ZT = [Z, Z, Z]; cen = (32, 32, 32); X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]; h = 1e-3
def prepare(spin_up, turn):
    env = (np.exp(-(X[0] ** 2 + X[1] ** 2 + X[2] ** 2) / (4 * 36.0)) * ((X[0] + 1j * turn * X[1]) if turn else 1.0)).astype(complex); zero = np.zeros_like(env)
    P = np.stack([env, zero]) if spin_up else np.stack([zero, env]); M = np.stack([zero, zero]); P, M, kept = A.project(P, M, m, bg); P, M = P.astype(complex), M.astype(complex)
    P1, M1, _ = stepF(P, M, ZT, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / nrm, M / nrm
for mm in (0.3, 0.1):
    m = mm; MU = m * (1 + bg / 2) ** 2; Er = math.asin(CD * math.sin(MU)); e_ = lambda p_: math.asin(CD * math.sqrt(1 - (math.cos(MU) * math.cos(p_)) ** 2)); kr = Er * (e_(h) + e_(-h) - 2 * e_(0)) / h ** 2; Jv = {}
    for turn, up in ((1, True), (-1, True), (0, True), (0, False), (1, False)):
        P, M = prepare(up, turn); per = []
        for t in range(10): P, M, fl = stepF(P, M, ZT, sgf); per.append(Er * float((X[0] * fl[1] - X[1] * fl[0]).sum()) / kr)
        Jv[(turn, up)] = float(np.mean(per)); print("   mass %.1f, turning %+d, spin %-4s: J_src %.4f (step by step %.3f to %.3f)" % (mm, turn, "up" if up else "down", Jv[(turn, up)], min(per), max(per)), flush=True)
    a = (Jv[(1, True)] - Jv[(-1, True)]) / 2; b = Jv[(0, True)] - Jv[(0, False)]; b2 = Jv[(1, True)] - Jv[(1, False)]
    print("mass %.1f (rest energy %.4f, unit %.4f): one unit of orbital turning writes a = %.4f; flipping the spin writes b = %.4f (at rest), %.4f (while turning); spin counted g = b/a = %.3f, %.3f times" % (mm, Er, kr, a, b, b2, b / a, b2 / a), flush=True)
    OUT[str(mm)] = [{str(k): v for k, v in Jv.items()}, a, b, b2]
json.dump(OUT, open(os.path.join(HERE, "res_g.json"), "w"), indent=1)
