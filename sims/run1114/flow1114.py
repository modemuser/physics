"""Run 1114: link phases in the body's step (see lab_notes.md)."""
import os, json, math, numpy as np
F11 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1111", "full1111.py"); src = open(F11).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % F11)
exec(src.split("n0 = (2, 3, 3)")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
def tshift(psi, axis, sign, th):
    if axis == 2: a, b = psi[0], psi[1]
    elif axis == 0: a, b = (psi[0] + psi[1]) * R2, (psi[0] - psi[1]) * R2
    else: a, b = (psi[0] - 1j * psi[1]) * R2, (psi[0] + 1j * psi[1]) * R2
    fw = lambda f: np.roll(np.exp(1j * th) * f, 1, axis=axis); bw = lambda f: np.exp(-1j * th) * np.roll(f, -1, axis=axis)
    a, b = (fw(a), bw(b)) if sign == 1 else (bw(a), fw(b)); out = np.empty_like(psi)
    if axis == 2: out[0], out[1] = a, b
    elif axis == 0: out[0], out[1] = (a + b) * R2, (a - b) * R2
    else: out[0], out[1] = (a + b) * R2, 1j * (a - b) * R2
    return out
def stepF(P, M, cell, U, th, sg):
    ph, bh, beta = cell; mu = m * (1 + U / 2) ** 2; cd = A.cl(U); sd_ = np.sqrt(1 - cd * cd)
    for ax in (2, 1, 0): R = TURN[ax]; P = R(tshift(R(P, -ph[ax]), ax, 1, th[ax]), ph[ax])
    for ax in (0, 1, 2): R = TURN[ax]; M = R(tshift(R(M, -ph[ax]), ax, -1, th[ax]), ph[ax])
    P, M = J.flip(P, M, mu / 2); ca, sa = np.cos(sg * beta / 2), np.sin(sg * beta / 2)
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    P, M = cd * P - 1j * sg * sd_ * M, cd * M - 1j * sg * sd_ * P
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    return J.flip(P, M, mu / 2)
def U8F(cell, U, th, n): return np.stack([coefs(*stepF(*build(np.eye(8)[i], n), cell, U, th, sgf), n) for i in range(8)], axis=1)
rT = np.random.default_rng(5); Tr = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.09); U0 = 0.2; T0 = 0.5 * U0 ** 2 * np.eye(3) + Tr; cf0 = rec(T0); cell0 = uni(cf0); n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N; ZT = [Z, Z, Z]
# F1
th0 = np.array([0.03, -0.02, 0.05]); Um = U8F(cell0, U0, [Z + t for t in th0], n0); ph2 = np.sort(-np.angle(np.linalg.eigvals(Um @ Um)) / 2); E = lawf(p - th0, cf0, U0); Eplain = lawf(p, cf0, U0)
print("F1. uniform link phases %s: law at p - theta %.12f (at p: %.12f); lattice differs by %.1e" % (th0, E, Eplain, np.abs(np.abs(ph2) - E).min()), flush=True); OUT["F1"] = float(np.abs(np.abs(ph2) - E).min())
# F2
rs = np.random.default_rng(9); P = rs.normal(size=(2, N, N, N)) + 1j * rs.normal(size=(2, N, N, N)); M = rs.normal(size=(2, N, N, N)) + 1j * rs.normal(size=(2, N, N, N))
tau = 0.3 * np.sin(2 * math.pi * 3 * J.GY / N) + 0.2 * np.cos(2 * math.pi * (2 * J.GX + J.GZ) / N); th = [np.roll(tau, -1, axis=a) - tau for a in range(3)]
cw = recipe([[T0[a][b] + 0.02 * np.cos(2 * math.pi * J.GZ / N) * (a == b) for b in range(3)] for a in range(3)]); cellw = (cw[0], cw[1], cw[2]); Uw = U0 + 0.05 * np.cos(2 * math.pi * J.GY / N)
P1, M1 = stepF(P, M, cellw, Uw, th, sgf); G = np.exp(1j * tau); P2, M2 = stepF(G * P, G * M, cellw, Uw, ZT, sgf); P2, M2 = np.conj(G) * P2, np.conj(G) * M2
d1 = max(np.abs(P1 - P2).max(), np.abs(M1 - M2).max()); P3, M3 = stepF(np.conj(G) * P, np.conj(G) * M, cellw, Uw, ZT, sgf); d2 = max(np.abs(P1 - G * P3).max(), np.abs(M1 - G * M3).max())
print("F2. phases that are differences of a tau: step against the plain step between exp(+-i tau): %.1e one way round, %.1e the other (state's size about 1)" % (d1, d2), flush=True); OUT["F2"] = [float(d1), float(d2)]
# F4
h = 1e-4; sl = []
for a in range(3):
    e = np.zeros(3); e[a] = h; lp, _ = eigpair(U8F(cell0, U0, [Z + t for t in e], n0), Eplain); lm, _ = eigpair(U8F(cell0, U0, [Z - t for t in e], n0), Eplain); sl.append(float((lp.mean() - lm.mean()) / (2 * h)))
vel = [(lawf(p + np.eye(3)[a] * h, cf0, U0) - lawf(p - np.eye(3)[a] * h, cf0, U0)) / (2 * h) for a in range(3)]
print("F4. slope of the lattice phase in the link phase along x, y, z: %s; minus the speed from the law: %s; energy x speed %s against the momentum's sines %s" % (np.round(sl, 8), np.round([-v for v in vel], 8), np.round([Eplain * v for v in vel], 5), np.round(np.sin(p), 5)), flush=True); OUT["F4"] = [sl, vel]
# F3
eps = 1e-4; lam, Qk = eigpair(U8F(cell0, U0, ZT, n0), Eplain)
for nq in (1, 2, 4):
    c = np.cos(2 * math.pi * nq * J.GY / N); n1 = (n0[0], n0[1] + nq, n0[2]); p1 = 2 * math.pi * np.array(n1) / N; l1, Q1 = eigpair(U8F(cell0, U0, ZT, n1), lam[0] + (lawf(p1, cf0, U0) - Eplain)); pm = (p + p1) / 2
    for nm, ax in (("along z (with curl)", 2), ("along x (with curl)", 0), ("along y (no curl)", 1)):
        thw = [Z, Z, Z]; thw[ax] = eps * c; Mb = np.stack([Q1.conj().T @ coefs(*stepF(*build(Qk[:, s], n0), cell0, U0, thw, sgf), n1) for s in range(2)], axis=1); sv = np.linalg.svd(Mb, compute_uv=False) ** 2
        vm = (lawf(pm + np.eye(3)[ax] * h, cf0, U0) - lawf(pm - np.eye(3)[ax] * h, cf0, U0)) / (2 * h); want = (eps / 2 * vm) ** 2
        print("F3. %d wave(s) in 64 cells, phase %-20s strength over the midway slope's: %.4f; spin states apart %.4f" % (nq, nm, sv.mean() / want, (sv[0] - sv[1]) / sv.mean()), flush=True); OUT["F3_%d_%s" % (nq, nm)] = [float(sv.mean() / want), float((sv[0] - sv[1]) / sv.mean())]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
