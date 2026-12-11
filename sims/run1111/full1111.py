"""Run 1111: clock, ruler and table together, on plane waves (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def stepf(P, M, cell, U, sg):
    ph, bh, beta = cell; mu = m * (1 + U / 2) ** 2; cd = A.cl(U); sd_ = np.sqrt(1 - cd * cd)
    for ax in (2, 1, 0): P = tilted(P, ax, 1, ph[ax])
    for ax in (0, 1, 2): M = tilted(M, ax, -1, ph[ax])
    P, M = J.flip(P, M, mu / 2); ca, sa = np.cos(sg * beta / 2), np.sin(sg * beta / 2)
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    P, M = cd * P - 1j * sg * sd_ * M, cd * M - 1j * sg * sd_ * P
    P, M = ca * P - sa * sig(bh, M), ca * M + sa * sig(bh, P)
    return J.flip(P, M, mu / 2)
def lawf(p, cfull, U):
    a, bh, beta, Nf = cfull; r = 1.0; q = [0.0, 0.0, 0.0]; mu = m * (1 + U / 2) ** 2; cd = float(A.cl(U))
    for ax in range(3):
        c0, sv = math.cos(p[ax]), [math.sin(p[ax]) * Nf[..., ax, i] for i in range(3)]
        r, q = r * c0 - sum(q[i] * sv[i] for i in range(3)), [r * sv[i] + c0 * q[i] + (q[(i + 1) % 3] * sv[(i + 2) % 3] - q[(i + 2) % 3] * sv[(i + 1) % 3]) for i in range(3)]
    qb = sum(q[i] * bh[i] for i in range(3)); return float(np.arcsin(cd * np.sqrt(np.sin(mu) ** 2 * r * r + sum(x * x for x in q) - np.sin(beta) ** 2 * qb * qb)))
def waves(n):
    k = 2 * math.pi * np.array(n) / N; ph = np.exp(1j * (k[0] * J.GX + k[1] * J.GY + k[2] * J.GZ)); return [ph, ph * np.exp(1j * math.pi * J.GX)]
def build(c, n):
    w = waves(n); c = np.asarray(c).reshape(2, 4); return np.stack([sum(c[j, i] * w[j] for j in range(2)) for i in (0, 1)]), np.stack([sum(c[j, i] * w[j] for j in range(2)) for i in (2, 3)])
def coefs(P, M, n):
    w = waves(n); return np.array([[complex((np.conj(w[j]) * f).mean()) for f in (P[0], P[1], M[0], M[1])] for j in range(2)]).reshape(8)
def U8(cell, U, n): return np.stack([coefs(*stepf(*build(np.eye(8)[i], n), cell, U, sgf), n) for i in range(8)], axis=1)
def uni(cfull): return ([Z + float(x) for x in cfull[0]], [Z + float(x) for x in cfull[1]], Z + float(cfull[2]))
def rec(T): return recipe([[T[a][b] for b in range(3)] for a in range(3)])
def eigpair(Um, lam_ref):
    ev, V = np.linalg.eig(Um); lam = -np.angle(ev); d = np.abs(np.angle(np.exp(1j * (lam - lam_ref)))); idx = np.argsort(d)[:2]; Q, _ = np.linalg.qr(V[:, idx]); return lam[idx], Q
n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N; rT = np.random.default_rng(5); Tr = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.09)
print("Y1. uniform fields, momentum %s" % np.round(p, 4))
for U0 in (0.02, 0.2, 0.4):
    T0 = 0.5 * U0 ** 2 * np.eye(3) + Tr; cf = rec(T0); Um = U8(uni(cf), U0, n0); ph2 = np.sort(-np.angle(np.linalg.eigvals(Um @ Um)) / 2); E = lawf(p, cf, U0)
    print("   U = %.2f (dwell's cosine %.4f, mass angle %.4f): formula %.12f; lattice differs by %.1e" % (U0, float(A.cl(U0)), m * (1 + U0 / 2) ** 2, E, np.abs(np.abs(ph2) - E).min()), flush=True); OUT["Y1_%s" % U0] = [E, ph2.tolist()]
U0 = 0.2; T0 = 0.5 * U0 ** 2 * np.eye(3) + Tr; Amat = np.array([[0.5, 0.3, -0.2], [0.3, 1.0, 0.4], [-0.2, 0.4, -0.7]]); eps = 1e-4; h = 1e-4; cf0 = rec(T0); E0 = lawf(p, cf0, U0); lam, Qk = eigpair(U8(uni(cf0), U0, n0), E0)
kinds = {"(a) wave in U alone": (1.0, 0.0), "(b) wave in the table alone": (0.0, 1.0), "(c) wave in both": (1.0, 1.0)}
slope = lambda pp, cu, ct: (lawf(pp, rec(T0 + h * ct * Amat), U0 + h * cu) - lawf(pp, rec(T0 - h * ct * Amat), U0 - h * cu)) / (2 * h)
print("Y2/Y3. about U0 = 0.2. Slopes of the energy at k: per unit of U %.5f; per unit of the table along A %.5f" % (slope(p, 1, 0), slope(p, 0, 1)), flush=True); OUT["slopes"] = [slope(p, 1, 0), slope(p, 0, 1)]
for nq in (1, 2):
    c = np.cos(2 * math.pi * nq * J.GY / N); n1 = (n0[0], n0[1] + nq, n0[2]); p1 = 2 * math.pi * np.array(n1) / N; l1, Q1 = eigpair(U8(uni(cf0), U0, n1), lam[0] + (lawf(p1, cf0, U0) - E0))
    for name, (cu, ct) in kinds.items():
        cfw = recipe([[T0[a][b] + eps * ct * Amat[a][b] * c for b in range(3)] for a in range(3)]); cell = (cfw[0], cfw[1], cfw[2]); Uw = U0 + eps * cu * c; tot = []
        for s in range(2):
            Pn, Mn = stepf(*build(Qk[:, s], n0), cell, Uw, sgf); tot.append(float((np.abs(Q1.conj().T @ coefs(Pn, Mn, n1)) ** 2).sum()))
        want = (eps / 2 * slope((p + p1) / 2, cu, ct)) ** 2
        print("   %d wave(s) in 64 cells, %-28s turning strength over the midway slope's: %.4f, %.4f (two spin states)" % (nq, name, tot[0] / want, tot[1] / want), flush=True); OUT["%d_%s" % (nq, name)] = [tot[0] / want, tot[1] / want]
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
