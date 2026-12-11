"""Run 1110: the body's step on plane waves as an 8 x 8 matrix (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); B7 = os.path.join(HERE, "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); OUT = {}
def waves(n):
    k = 2 * math.pi * np.array(n) / N; ph = np.exp(1j * (k[0] * J.GX + k[1] * J.GY + k[2] * J.GZ)); return [ph, ph * np.exp(1j * math.pi * J.GX)]
def build(c, n):
    w = waves(n); c = np.asarray(c).reshape(2, 4); P = np.stack([sum(c[j, i] * w[j] for j in range(2)) for i in (0, 1)]); M = np.stack([sum(c[j, i] * w[j] for j in range(2)) for i in (2, 3)]); return P, M
def coefs(P, M, n):
    w = waves(n); return np.array([[complex((np.conj(w[j]) * f).mean()) for f in (P[0], P[1], M[0], M[1])] for j in range(2)]).reshape(8)
def U8(cell, n): return np.stack([coefs(*step(*build(np.eye(8)[i], n), cell, sgf), n) for i in range(8)], axis=1)
def uni(cfull): return ([Z + float(x) for x in cfull[0]], [Z + float(x) for x in cfull[1]], Z + float(cfull[2]))
def phases2(U): return np.sort(-np.angle(np.linalg.eigvals(U @ U)) / 2)
def manual(a, bh, beta):
    Nf = np.array([[math.cos(a[0]), math.sin(a[0]), 0], [0, math.cos(a[1]), math.sin(a[1])], [math.sin(a[2]), 0, math.cos(a[2])]]); return (np.array(a, float), np.array(bh, float), float(beta), Nf)
n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N
print("Part 1. momentum %s" % np.round(p, 4))
rT = np.random.default_rng(5); Tu = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.12) + 0.02 * np.eye(3); bq = np.array([0.5, -0.3, 0.6]); bq /= np.linalg.norm(bq)
cases = [("no table", manual((0, 0, 0), (1, 0, 0), 0.0)), ("tilts only", manual((0.05, -0.04, 0.03), (1, 0, 0), 0.0)), ("direction along z, 0.3", manual((0, 0, 0), (0, 0, 1), 0.3)), ("direction along x, 0.3", manual((0, 0, 0), (1, 0, 0), 0.3)),
         ("direction askew 0.35 and tilts", manual((0.05, -0.04, 0.03), bq, 0.35)), ("recipe of a random table", recipe([[Tu[a][b] for b in range(3)] for a in range(3)]))]
for name, cf in cases:
    U = U8(uni(cf), n0); ph = phases2(U); E = float(law(p, cf)); near = ph[np.argmin(np.abs(np.abs(ph) - E))]
    print("   %-32s formula %.10f; lattice phases (pair of steps, halved) %s; nearest differs by %.2e; unitary to %.0e" % (name, E, np.round(ph, 6), abs(abs(near) - E), np.abs(U.conj().T @ U - np.eye(8)).max()), flush=True)
    OUT["Z1_" + name] = [E, ph.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res1.json"), "w"), indent=1)
