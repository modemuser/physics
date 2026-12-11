"""Run 1051: what one octonion per site can and cannot do (see lab_notes.md)."""
import os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
I8 = np.eye(8); names = ["1", "i", "j", "k", "(0,1)", "(0,i)", "(0,j)", "(0,k)"]; L = [Lm(I8[n]) for n in range(8)]
J = -L[6] @ L[7]
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
move = lambda p: Lm(emb(weyl(p)))
rng = np.random.default_rng(51)
# K1
STEPS = list(itertools.product((1, -1), repeat=3)); best = None
Z = -L[1] @ L[2] @ L[3]                                   # +1 on the first quaternion, -1 on the second
for sgn in (1, -1):
    M = [sgn * L[a + 1] @ L[6] @ L[7] for a in range(3)]; worst = 0.0; worst_plain = 0.0
    for _ in range(50):
        p = rng.uniform(-np.pi, np.pi, 3); S = np.zeros((8, 8)); Sp = np.zeros((8, 8))
        for e in STEPS:
            Px, Py, Pz = ((I8 + e[a] * M[a]) / 2 for a in range(3)); ph = p @ np.array(e); wave = np.cos(ph) * I8 - np.sin(ph) * J
            S += ((I8 + Z) / 2 @ Px @ Py @ Pz + (I8 - Z) / 2 @ Pz @ Py @ Px) @ wave; Sp += Px @ Py @ Pz @ wave
        worst = max(worst, np.abs(S - move(p)).max()); worst_plain = max(worst_plain, np.abs(Sp - move(p)).max())
    if best is None or worst < best[1]:
        best = (sgn, worst, worst_plain)
sgn = best[0]; M = [sgn * L[a + 1] @ L[6] @ L[7] for a in range(3)]
OUT["K1"] = dict(sign=sgn, miss=float(best[1]), miss_one_order=float(best[2]), mirror=float(max(np.abs(m @ m - I8).max() for m in M)), Z=float(np.abs(Z - np.diag([1] * 4 + [-1] * 4)).max()))
print("K1: the move = sum over e of (three mirrors) e^{-J p.e}, M_a = %+d (flip u_a)(flip (0,j))(flip (0,k)):" % sgn)
print("    mirrors in the order x, y, z on both quaternions: miss %.1e;  x, y, z on the first and z, y, x on the second: miss %.1e;  M_a M_a = 1: %.1e" % (best[2], best[1], OUT["K1"]["mirror"]))
print("    -(flip i)(flip j)(flip k) is +1 on the first quaternion and -1 on the second: %.1e" % OUT["K1"]["Z"])
# K2
trip = [(a, b, c) for a in range(1, 8) for b in range(a + 1, 8) for c in range(b + 1, 8)]
T3 = [L[a] @ L[b] @ L[c] for a, b, c in trip]; sym = max(np.abs(t - t.T).max() for t in T3)
rank = np.linalg.matrix_rank(np.array([I8.reshape(-1)] + [t.reshape(-1) for t in T3]))
OUT["K2"] = dict(n=len(trip), symmetric=float(sym), rank=int(rank)); print("K2: %d triples, symmetric to %.1e; with the identity they span %d of 36" % (len(trip), sym, rank))


def waves(p, mu):
    """the waves of the body at momentum p with positive phase per step: columns (complex), in the part where J = +i"""
    S = (np.cos(mu) * I8 + np.sin(mu) * L[4]) @ move(p); ev, vec = np.linalg.eig(S); E = np.arccos(np.clip(np.cos(mu) * weyl(p)[0], -1, 1))
    V = vec[:, np.abs(ev - np.exp(-1j * E)) < 1e-8]; Pj = (I8 - 1j * J) / 2; W = Pj @ V; u, sv, _ = np.linalg.svd(W); return u[:, :len(sv)][:, sv > 1e-8], S, E


def Elaw(p, mu):
    return np.arccos(np.clip(np.cos(mu) * weyl(p)[0], -1, 1))


# K3
print("K3: psi.M_a psi over its size against the speed dE/dp_a (the two spin states give two values; their mean and half difference)")
w3 = {a: 0.0 for a in "xyz"}
for mu in (0.0, 0.3):
    for _ in range(100):
        p = rng.uniform(-1.2, 1.2, 3); B, S, E = waves(p, mu); h = 1e-6
        for a in range(3):
            d = np.zeros(3); d[a] = h; v = (Elaw(p + d, mu) - Elaw(p - d, mu)) / (2 * h)
            m2 = B.conj().T @ M[a] @ B; vals = np.linalg.eigvalsh((m2 + m2.conj().T) / 2); w3["xyz"[a]] = max(w3["xyz"[a]], np.abs(vals - v).max())
for mu, p in ((0.0, np.array([0.3, 0, 0])), (0.0, np.array([0.2, 0.3, 0.1])), (0.3, np.array([0.2, 0.3, 0.1]))):
    B, S, E = waves(p, mu); row = []
    for a in range(3):
        d = np.zeros(3); d[a] = 1e-6; v = (Elaw(p + d, mu) - Elaw(p - d, mu)) / 2e-6; m2 = B.conj().T @ M[a] @ B; row.append((np.linalg.eigvalsh((m2 + m2.conj().T) / 2), v))
    print("   mass %.1f, p = %s: " % (mu, p) + ";  ".join("%s: %s  speed %+.4f" % ("xyz"[a], np.round(r[0], 4), r[1]) for a, r in enumerate(row)))
OUT["K3"] = {k: float(v) for k, v in w3.items()}; print("   largest |psi.M_a psi - speed| over 200 waves: x %.1e, y %.1e, z %.1e" % (w3["x"], w3["y"], w3["z"]))
# K4: the scan
gens = [(names[a], L[a]) for a in range(1, 8)] + [("%s x %s" % (names[a], names[b]), L[a] @ L[b]) for a in range(1, 8) for b in range(a + 1, 8)]
print("K4: change of light's phase per step per unit of an added turn, momentum p along +x / -x, p = 0.02, 0.05, 0.1 (mean over the two spin states; then the half difference between them at p = 0.05)")
res = {}
for name, T in gens:
    row = []; split = 0.0
    for pn in (0.02, 0.05, 0.1):
        pair = []
        for sg in (1, -1):
            p = np.array([sg * pn, 0.0, 0.0]); B, S, E = waves(p, 0.0); m2 = 1j * (B.conj().T @ T @ B); vals = np.linalg.eigvalsh((m2 + m2.conj().T) / 2); pair.append(vals.mean())
            if pn == 0.05:
                split = max(split, (vals.max() - vals.min()) / 2)
        row.append(pair)
    r = np.array(row); kind = "nothing"
    if np.abs(r).max() > 1e-9:
        odd = np.allclose(r[:, 0], -r[:, 1], atol=1e-9); even = np.allclose(r[:, 0], r[:, 1], atol=1e-9)
        prop = odd and abs(r[2, 0]) > 1e-9 and abs(r[0, 0] / r[2, 0] - 0.2) < 0.02
        kind = "DRAG" if prop else ("shift of momentum" if odd else ("same both senses" if even else "mixed"))
    res[name] = dict(values=r.tolist(), split=float(split), kind=kind)
    if kind != "nothing" or split > 1e-9:
        print("   %-16s %s   spin split %.3f   -> %s" % (name, "  ".join("%+.4f/%+.4f" % tuple(x) for x in r), split, kind))
kinds = {}
for v in res.values():
    kinds[v["kind"]] = kinds.get(v["kind"], 0) + 1
print("   of 28 turns:", kinds, "; with no mean effect but a split between the spins: %d" % sum(1 for v in res.values() if v["kind"] == "nothing" and v["split"] > 1e-9))
OUT["K4"] = res
json.dump(OUT, open(os.path.join(HERE, "res_work.json"), "w"), indent=1)
