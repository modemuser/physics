"""Run 1112: the 2 x 2 block of the turning and its singular values (see lab_notes.md)."""
import os, json, math, numpy as np
F11 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1111", "full1111.py"); src = open(F11).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % F11)
exec(src.split("n0 = (2, 3, 3)")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
rT = np.random.default_rng(5); Tr = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.09); U0 = 0.02; T0 = 0.5 * U0 ** 2 * np.eye(3) + Tr + 0.01 * np.eye(3); Amat = np.array([[0.5, 0.3, -0.2], [0.3, 1.0, 0.4], [-0.2, 0.4, -0.7]]); eps = 1e-4
cf0 = rec(T0); a0 = np.array([float(x) for x in cf0[0]]); b0 = np.array([float(x) for x in cf0[1]]); be0 = float(cf0[2]); axv = np.cross(b0, [0.3, 0.2, 0.9]); axv /= np.linalg.norm(axv); perp = np.cross(axv, b0)
def cells(kind, c):
    if kind == "table": cfw = recipe([[T0[a][b] + eps * Amat[a][b] * c for b in range(3)] for a in range(3)]); return (cfw[0], cfw[1], cfw[2]), U0
    if kind == "U": return uni(cf0), U0 + eps * c
    da = eps * c if kind == "tilt" else 0 * c; dbe = eps * c if kind == "size" else 0 * c; dth = eps * c if kind == "pointing" else 0 * c
    return ([a0[0] + da + Z, a0[1] + Z, a0[2] + Z], [b0[i] * np.cos(dth) + perp[i] * np.sin(dth) + Z for i in range(3)], be0 + dbe + Z), U0
def block(n0, kinds, nqs=(1, 2, 4)):
    p = 2 * math.pi * np.array(n0) / N; E0 = lawf(p, cf0, U0); lam, Qk = eigpair(U8(uni(cf0), U0, n0), E0); res = {k: [] for k in kinds}
    for nq in nqs:
        c = np.cos(2 * math.pi * nq * J.GY / N); n1 = (n0[0], n0[1] + nq, n0[2]); p1 = 2 * math.pi * np.array(n1) / N; l1, Q1 = eigpair(U8(uni(cf0), U0, n1), lam[0] + (lawf(p1, cf0, U0) - E0))
        for kind in kinds:
            cell, Uw = cells(kind, c); Mb = np.stack([Q1.conj().T @ coefs(*stepf(*build(Qk[:, s], n0), cell, Uw, sgf), n1) for s in range(2)], axis=1); sv = np.linalg.svd(Mb, compute_uv=False)
            res[kind].append((2 * math.pi * nq / N, float(sv[0] ** 2), float(sv[1] ** 2)))
    return res
def show(tag, res):
    for kind, rows in res.items():
        ap = [(r[1] - r[2]) / (0.5 * (r[1] + r[2])) for r in rows]; print("   %-10s apart at 1, 2, 4 waves: %s; per unit of q: %s" % (kind, np.array2string(np.array(ap), precision=4), np.array2string(np.array(ap) / np.array([r[0] for r in rows]), precision=3)), flush=True); OUT["%s_%s" % (tag, kind)] = rows
m = 0.3; print("momentum (2,3,3) x 2 pi/64, mass 0.3", flush=True); show("base", block((2, 3, 3), ("table", "U", "tilt", "size", "pointing")))
print("momentum doubled (4,6,6), mass 0.3", flush=True); show("p2", block((4, 6, 6), ("table", "tilt")))
m = 0.15; print("momentum (2,3,3), mass halved 0.15", flush=True); show("m2", block((2, 3, 3), ("table", "tilt")))
m = 0.3; print("momentum halved (1,2,1), mass 0.3", flush=True); show("ph", block((1, 2, 1), ("table", "tilt")))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
