"""run2359: nucleons that walk: kinetic kappa (1 - Hop/12) plus the day balance D, for d, t, He-3, He-4."""
import itertools, json, sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from physics.nuclei import census as LN
from physics.nuclei import day_split as DS
t0 = time.time()
def log(*a): print(f"[{time.time()-t0:6.1f}s]", *a, flush=True)
from functools import lru_cache
_pp = lru_cache(maxsize=None)(lambda a, b: DS.pair_parts(a, b))
DS_pair = lambda a, b: _pp(tuple(a), tuple(b))
o = LN.nucleus_objects(); PR, NE = list(o["protons"]), list(o["neutrons"])
FORMS = {"A": (0.0, 0.0, 0.0), "B": (0.0, 0.5, 0.5)}
KAPPAS = [0, 1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96]
def region(R2):
    return [p for p in itertools.product(range(-3, 4), repeat=3) if sum(p) % 2 == 0 and sum(x * x for x in p) <= R2]
def hop_1(sites):
    idx = {s: i for i, s in enumerate(sites)}; n = len(sites)
    nb = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),(0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]
    A = np.zeros((n, n))
    for s, i in idx.items():
        for d in nb:
            t = (s[0]+d[0], s[1]+d[1], s[2]+d[2])
            if t in idx: A[i, idx[t]] = 1
    return A
def kin_many(A1, nA):
    n = A1.shape[0]; T1 = sp.csr_matrix(np.eye(n) - A1 / 12); I = sp.identity(n, format="csr"); T = None
    for i in range(nA):
        term = None
        for j in range(nA):
            f = T1 if j == i else I
            term = f if term is None else sp.kron(term, f, format="csr")
        T = term if T is None else T + term
    return T
def diag_D(sites, roots, form):
    n = len(sites); nA = len(roots)
    W = {}
    for i, j in itertools.combinations(range(nA), 2):
        cc, aa, rr = DS_pair(roots[i], roots[j])
        M = np.zeros((n, n))
        for a, x in enumerate(sites):
            for b, y in enumerate(sites):
                d = (x[0]-y[0], x[1]-y[1], x[2]-y[2])
                M[a, b] = 2 * (cc + aa + rr) if a == b else 2 * (cc * DS.spread(form[0], d) + aa * DS.spread(form[1], d) + rr * DS.spread(form[2], d))
        W[(i, j)] = M
    D = np.full((n,) * nA, 15.0 * nA)
    grids = np.meshgrid(*[np.arange(n)] * nA, indexing="ij")
    for (i, j), M in W.items():
        D += M[grids[i], grids[j]]
    return D.ravel()
def classes(Z, N):
    """root choices up to reordering of like nucleons, deduplicated by the pair-part matrix"""
    seen = {}
    for ps in itertools.combinations(PR, Z):
        for ns in itertools.combinations(NE, N):
            roots = list(ps) + list(ns)
            best = None
            for pp in itertools.permutations(range(Z)):
                for nn in itertools.permutations(range(Z, Z + N)):
                    order = list(pp) + list(nn)
                    key = tuple(tuple(np.round(DS_pair(roots[order[a]], roots[order[b]]), 6)) for a, b in itertools.combinations(range(Z + N), 2))
                    best = key if best is None or key < best else best
            seen.setdefault(best, roots)
    return list(seen.values())
NUC = {"deuteron": (1, 1), "triton": (1, 2), "helium-3": (2, 1), "helium-4": (2, 2)}
plan = [("deuteron", 13), ("deuteron", 19), ("deuteron", 43), ("deuteron", 55),
        ("triton", 13), ("helium-3", 13), ("triton", 19), ("helium-3", 19), ("helium-4", 13)]
SINGLES = "singles" in sys.argv
if SINGLES:
    plan = [("deuteron", 13), ("deuteron", 19), ("deuteron", 43), ("triton", 13), ("helium-3", 13), ("triton", 19), ("helium-3", 19), ("helium-4", 13)]
    KAPPAS = [0, 0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8, 12, 16]
res = {}
for name, nsite in plan:
    R2 = {13: 2, 19: 4, 43: 6, 55: 8}[nsite]; sites = region(R2); assert len(sites) == nsite
    Z, N = NUC[name]; nA = Z + N
    A1 = hop_1(sites); E1u = 1 - np.linalg.eigvalsh(A1).max() / 12
    T = kin_many(A1, nA); cls = classes(Z, N)
    grids = np.meshgrid(*[np.arange(nsite)] * nA, indexing="ij")
    keep = np.ones((nsite,) * nA, bool)
    if SINGLES:
        for i, j in itertools.combinations(range(nA), 2): keep &= grids[i] != grids[j]
    keep = np.flatnonzero(keep.ravel()); T = T[keep][:, keep]
    log(f"{name} on {nsite} sites: {nsite**nA} states, {len(cls)} root classes; E1 = {E1u:.4f} kappa")
    for fk, form in FORMS.items():
        Ds = [diag_D(sites, r, form)[keep] for r in cls]
        row = {}
        for kp in KAPPAS:
            best = -1e9
            for D in Ds:
                if kp == 0: E = D.min()
                else:
                    H = kp * T + sp.diags(D)
                    E = sla.eigsh(H, k=1, which="SA", tol=1e-9)[0][0] if H.shape[0] > 400 else np.linalg.eigvalsh(H.toarray())[0]
                best = max(best, nA * (15 + kp * E1u) - E)
            row[kp] = round(float(best), 4)
        res[f"{name}|{nsite}|{fk}"] = row
        log(f"   form {fk}: B by kappa {row}")
    json.dump(res, open("sims/run2359/results_singles.json" if SINGLES else "sims/run2359/results.json", "w"), indent=1)
log("done")
