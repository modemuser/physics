"""Run 1113: the recipe's sign patterns (see lab_notes.md)."""
import os, json, math, numpy as np
F11 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1111", "full1111.py"); src = open(F11).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % F11)
exec(src.split("n0 = (2, 3, 3)")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def recipe_s(T, sg3):
    v = [sg3[a] * np.sqrt(T[a][a]) for a in range(3)]; gt = [-T[0][1] + v[0] * v[1], -T[1][2] + v[1] * v[2], -T[2][0] + v[2] * v[0]]; a = [np.arcsin(x) for x in gt]
    for _ in range(60): a = [np.arcsin(gt[0] / np.cos(a[1])), np.arcsin(gt[1] / np.cos(a[2])), np.arcsin(gt[2] / np.cos(a[0]))]
    c, s = [np.cos(x) for x in a], [np.sin(x) for x in a]; zero = 0 * c[0]
    Nf = np.stack([np.stack([c[0], s[0], zero], -1), np.stack([zero, c[1], s[1]], -1), np.stack([s[2], zero, c[2]], -1)], -2)
    bs = np.linalg.solve(Nf, np.stack(v, -1)[..., None])[..., 0]; sn = np.linalg.norm(bs, axis=-1); return a, [bs[..., i] / sn for i in range(3)], np.arcsin(sn), Nf
def frame_of(a): return np.array([[math.cos(a[0]), math.sin(a[0]), 0], [0, math.cos(a[1]), math.sin(a[1])], [math.sin(a[2]), 0, math.cos(a[2])]])
U0 = 0.02; eps = 1e-4; h = 1e-4; n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N; rA = np.random.default_rng(31); As = []
for _ in range(3): Ar = rA.normal(size=(3, 3)); As.append((Ar + Ar.T) / 2)
rT = np.random.default_rng(5); Tr = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.09) + 0.01 * np.eye(3); t1 = np.array([0.28, -0.2, 0.24]); Td = np.outer(t1, t1) + 0.15 * Tr + 0.003 * np.eye(3)
PATS = ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1))
for tname, T0 in (("random table", Tr), ("one dominant part t = (0.28, -0.2, 0.24)", Td)):
    print(tname, flush=True)
    for sg3 in PATS:
        mk = lambda T: recipe_s([[T[a][b] for b in range(3)] for a in range(3)], sg3); cf0 = mk(T0); a0 = np.array([float(x) for x in cf0[0]]); cell0 = uni(cf0)
        E0 = lawf(p, cf0, U0); lam, Qk = eigpair(U8(cell0, U0, n0), E0); Q1s = {}
        for nq in (1, 2):
            n1 = (n0[0], n0[1] + nq, n0[2]); p1 = 2 * math.pi * np.array(n1) / N; Q1s[nq] = (n1, eigpair(U8(cell0, U0, n1), lam[0] + (lawf(p1, cf0, U0) - E0))[1])
        line = []
        for Ai, Am in enumerate(As):
            cp, cm = mk(T0 + h * Am), mk(T0 - h * Am); f = lambda c: (np.array([float(x) for x in c[0]]), np.array([float(x) for x in c[1]]), float(c[2]))
            (ap_, bp_, bep), (am_, bm_, bem) = f(cp), f(cm); b00 = np.array([float(x) for x in cf0[1]]); be00 = float(cf0[2])
            st = (lawf(p, (ap_, b00, be00, frame_of(ap_)), U0) - lawf(p, (am_, b00, be00, frame_of(am_)), U0)) / (2 * h); sdir = (lawf(p, (a0, bp_, bep, frame_of(a0)), U0) - lawf(p, (a0, bm_, bem, frame_of(a0)), U0)) / (2 * h); aps = []
            for nq in (1, 2):
                c = np.cos(2 * math.pi * nq * J.GY / N); cfw = recipe_s([[T0[a][b] + eps * Am[a][b] * c for b in range(3)] for a in range(3)], sg3); n1, Q1 = Q1s[nq]
                Mb = np.stack([Q1.conj().T @ coefs(*stepf(*build(Qk[:, s], n0), (cfw[0], cfw[1], cfw[2]), U0, sgf), n1) for s in range(2)], axis=1); sv = np.linalg.svd(Mb, compute_uv=False) ** 2; aps.append(float((sv[0] - sv[1]) / (0.5 * (sv[0] + sv[1]))))
            line.append((st, sdir, aps)); OUT["%s_%s_%d" % (tname, sg3, Ai)] = [st, sdir, aps]
        print("   signs %-12s tilts %s (sum %.3f), direction's size %.3f" % (sg3, np.round(a0, 3), np.abs(a0).sum(), float(cf0[2])), flush=True)
        for Ai, (st, sdir, aps) in enumerate(line): print("      wave %d: slope from tilts %+.4f, from the direction %+.4f; apart at 1, 2 waves: %.4f, %.4f" % (Ai, st, sdir, aps[0], aps[1]), flush=True)
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
