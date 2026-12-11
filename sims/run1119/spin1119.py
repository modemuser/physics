"""Run 1119: what a turning or spinning body writes into the flow, against its angular momentum (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("C = lambda f")[0])
ZT = [Z, Z, Z]; cen = (32, 32, 32); X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]; Er = math.asin(CD * math.sin(MU)); h = 1e-3
e_ = lambda p_: math.asin(CD * math.sqrt(1 - (math.cos(MU) * (math.cos(p_))) ** 2)); kr = Er * (e_(h) + e_(-h) - 2 * e_(0)) / h ** 2
Dc = [lambda f, sh=sh: np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f)) for sh in SHP]
def prepare(spin_up, turn):
    env = np.exp(-(X[0] ** 2 + X[1] ** 2 + X[2] ** 2) / (4 * 36.0)) * ((X[0] + 1j * X[1]) if turn else 1.0); zero = np.zeros_like(env)
    P = np.stack([env, zero]) if spin_up else np.stack([zero, env]); M = np.stack([zero, zero]); P, M, kept = A.project(P, M, m, bg)
    P1, M1, _ = stepF(P, M, ZT, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / nrm, M / nrm
def moments(P, M):
    Lz = sum(float(np.real(np.vdot(f, X[0] * (-1j) * Dc[1](f) - X[1] * (-1j) * Dc[0](f)))) for f in (P[0], P[1], M[0], M[1])); Sz = 0.5 * float((np.abs(P[0]) ** 2 - np.abs(P[1]) ** 2 + np.abs(M[0]) ** 2 - np.abs(M[1]) ** 2).sum()); return Lz, Sz
print("rest energy %.5f; E_rest d^2E/dp^2 = %.5f" % (Er, kr), flush=True)
for name, up, turn in (("(a) orbital turn, spin up", True, True), ("(b) orbital turn, spin down", False, True), ("(c) no orbital turn, spin up", True, False)):
    P, M = prepare(up, turn); Lz, Sz = moments(P, M); acc = [Z.copy() for _ in range(3)]; per = []
    for t in range(10):
        P, M, fl = stepF(P, M, ZT, sgf); acc = [acc[a] + fl[a] / 10 for a in range(3)]; per.append(float((X[0] * fl[1] - X[1] * fl[0]).sum()) * Er / kr)
    Jsrc = Er * float((X[0] * acc[1] - X[1] * acc[0]).sum()) / kr; out_ = Er * float((X[0] * acc[0] + X[1] * acc[1]).sum()) / kr; Lz2, Sz2 = moments(P, M)
    print("%-30s L_z %.4f, S_z %.4f (after 10 steps %.4f, %.4f); J_src in units %.4f (step by step %.3f to %.3f); L + 2S = %.4f, L + S = %.4f; outward part (x s_x + y s_y) %.3f" % (name, Lz, Sz, Lz2, Sz2, Jsrc, min(per), max(per), Lz + 2 * Sz, Lz + Sz, out_), flush=True)
    OUT[name] = [Lz, Sz, Jsrc, per]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
