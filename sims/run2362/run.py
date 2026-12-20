"""run2362: nucleons with spin; each pair's day through the event of two: pair term x SWAP (+1 triplet, -1 singlet)."""
import itertools, json, sys, time
from functools import lru_cache
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from physics.nuclei import census as LN
from physics.nuclei import day_split as DS
t0 = time.time()
def log(*a): print(f"[{time.time()-t0:7.1f}s]", *a, flush=True)
o = LN.nucleus_objects(); PR, NE = [tuple(x) for x in o["protons"]], [tuple(x) for x in o["neutrons"]]
pp = lru_cache(maxsize=None)(DS.pair_parts)
NB = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),(0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]
FV = {"A-W": ((0, 0, 0), True), "A-N": ((0, 0, 0), False), "B-W": ((0, .5, .5), True), "B-N": ((0, .5, .5), False)}
NUC = {"deuteron": (1, 1), "triton": (1, 2), "helium-3": (2, 1), "helium-4": (2, 2)}
sites = [p for p in itertools.product(range(-2, 3), repeat=3) if sum(p) % 2 == 0 and sum(x*x for x in p) <= 2]
ns = len(sites); idx = {s: i for i, s in enumerate(sites)}
A1 = np.zeros((ns, ns))
for s, i in idx.items():
    for d in NB:
        t = (s[0]+d[0], s[1]+d[1], s[2]+d[2])
        if t in idx: A1[i, idx[t]] = 1
E1u = 1 - np.linalg.eigvalsh(A1).max() / 12
def kin(nA):
    T1 = sp.csr_matrix(np.eye(ns) - A1 / 12); I = sp.identity(ns, format="csr"); T = None
    for i in range(nA):
        term = None
        for j in range(nA):
            f = T1 if j == i else I
            term = f if term is None else sp.kron(term, f, format="csr")
        T = term if T is None else T + term
    return T
def swap(nA, i, j):
    n = 2 ** nA; rows = np.arange(n)
    bi = (rows >> (nA - 1 - i)) & 1; bj = (rows >> (nA - 1 - j)) & 1
    cols = rows ^ ((bi ^ bj) << (nA - 1 - i)) ^ ((bi ^ bj) << (nA - 1 - j))
    return sp.csr_matrix((np.ones(n), (rows, cols)), shape=(n, n))
def S2op(nA):
    n = 2 ** nA; M = sp.identity(n) * (3 * nA / 4)
    for i, j in itertools.combinations(range(nA), 2): M = M + (2 * swap(nA, i, j) - sp.identity(n)) / 2
    return M.toarray()
def kern(mu, d): return DS.spread(mu, d)
def pairmats(roots, form, nA):
    """per pair (i,j): site x site matrices of the spin-carried part and the spin-blind part (fold: w = 1)"""
    out = {}
    for i, j in itertools.combinations(range(nA), 2):
        cc, aa, rr = pp(roots[i], roots[j]); Ms = np.zeros((ns, ns)); Mb = np.zeros((ns, ns))
        for a, x in enumerate(sites):
            for b, y in enumerate(sites):
                d = (x[0]-y[0], x[1]-y[1], x[2]-y[2])
                kc, ka, kr = (1.0, 1.0, 1.0) if a == b else (kern(form[0][0], d), kern(form[0][1], d), kern(form[0][2], d))
                if form[1]: Ms[a, b] = 2 * (cc * kc + aa * ka + rr * kr)
                else: Ms[a, b] = 2 * (aa * ka + rr * kr); Mb[a, b] = 2 * cc * kc
        out[(i, j)] = (Ms, Mb)
    return out
def classes(Z, N):
    seen = {}
    for ps in itertools.combinations(PR, Z):
        for nn in itertools.combinations(NE, N):
            roots = list(ps) + list(nn); best = None
            for p1 in itertools.permutations(range(Z)):
                for n1 in itertools.permutations(range(Z, Z + N)):
                    order = list(p1) + list(n1)
                    key = tuple(tuple(np.round(pp(roots[order[a]], roots[order[b]]), 6)) for a, b in itertools.combinations(range(Z + N), 2))
                    best = key if best is None or key < best else best
            seen.setdefault(best, roots)
    return list(seen.values())
MEAS = (3.81, 3.47, 12.72)
res = {}; static_best = {}
# ---------------- static: kappa = 0, a spin problem per placement
for arm in ("S", "F"):
    for fv, form in FV.items():
        row = {}
        for name, (Z, N) in NUC.items():
            nA = Z + N; grids = np.meshgrid(*[np.arange(ns)] * nA, indexing="ij"); grids = [g.ravel() for g in grids]
            keep = np.ones(ns ** nA, bool)
            if arm == "S":
                for i, j in itertools.combinations(range(nA), 2): keep &= grids[i] != grids[j]
            g = [x[keep] for x in grids]
            SW = {ij: swap(nA, *ij).toarray() for ij in itertools.combinations(range(nA), 2)}
            S2 = S2op(nA); scores = []
            for ci, roots in enumerate(classes(Z, N)):
                pm = pairmats(roots, form, nA)
                Hs = np.zeros((len(g[0]), 2 ** nA, 2 ** nA))
                for (i, j), (Ms, Mb) in pm.items():
                    Hs += Ms[g[i], g[j]][:, None, None] * SW[(i, j)][None] + Mb[g[i], g[j]][:, None, None] * np.eye(2 ** nA)[None]
                w, v = np.linalg.eigh(Hs); k = int(np.argmin(w[:, 0])); E = 15 * nA + w[k, 0]
                s2 = float(v[k, :, 0] @ S2 @ v[k, :, 0]); scores.append((15 * nA - E, s2, ci))
            scores.sort(reverse=True); static_best[(arm, fv, name)] = [c for _, _, c in scores[:3]]
            B, s2, _ = scores[0]; S = (-1 + np.sqrt(1 + 4 * s2)) / 2; row[name] = (round(B, 4), round(S, 2))
        d = row["deuteron"][0]
        rat = [round(row[n][0] / d, 2) for n in ("triton", "helium-3", "helium-4")]
        res[f"static|{arm}|{fv}"] = {"B_and_spin": row, "ratios": rat}
        log(f"static {arm} {fv}: (B, S) {row}  ratios t, He-3, He-4 / d {rat}  (measured {MEAS})")
json.dump(res, open("sims/run2362/results.json", "w"), indent=1)
if "static" in sys.argv: sys.exit()
# ---------------- with motion
KAP = {"S": [0.5, 1, 2, 4, 8, 16], "F": [4, 16, 32, 64, 96, 128]}
for arm in ("S", "F"):
    for name, (Z, N) in NUC.items():
        nA = Z + N; grids = [x.ravel() for x in np.meshgrid(*[np.arange(ns)] * nA, indexing="ij")]
        keep = np.ones(ns ** nA, bool)
        if arm == "S":
            for i, j in itertools.combinations(range(nA), 2): keep &= grids[i] != grids[j]
        kk = np.flatnonzero(keep); g = [x[kk] for x in grids]
        T = sp.kron(kin(nA)[kk][:, kk], sp.identity(2 ** nA), format="csr")
        SW = {ij: swap(nA, *ij) for ij in itertools.combinations(range(nA), 2)}; I2 = sp.identity(2 ** nA, format="csr")
        cls = classes(Z, N)
        log(f"{arm} {name}: {T.shape[0]} states")
        for fv, form in FV.items():
            row = {}
            Vs = []
            for ci in static_best[(arm, fv, name)]:
                pm = pairmats(cls[ci], form, nA); V = None
                for (i, j), (Ms, Mb) in pm.items():
                    term = sp.kron(sp.diags(Ms[g[i], g[j]]), SW[(i, j)], format="csr") + sp.kron(sp.diags(Mb[g[i], g[j]]), I2, format="csr")
                    V = term if V is None else V + term
                Vs.append(V)
            for kp in KAP[arm]:
                best = -1e9
                for V in Vs:
                    E = sla.eigsh(kp * T + V, k=1, which="SA", tol=1e-7)[0][0] + 15 * nA
                    best = max(best, nA * (15 + kp * E1u) - E)
                row[kp] = round(float(best), 4)
            res[f"motion|{arm}|{fv}|{name}"] = row
            log(f"   {fv}: B by kappa {row}")
            json.dump(res, open("sims/run2362/results.json", "w"), indent=1)
log("done")
