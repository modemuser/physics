"""run2347 part 2: holons holding one nucleon root or a deuteron (linked p-n pair), the carrier acting as a derivation."""
import itertools, json
import numpy as np
import scipy.sparse as sp, scipy.sparse.csgraph
import importlib.util, os
spec = importlib.util.spec_from_file_location("r1", os.path.join(os.path.dirname(__file__), "run.py"))
src = open(os.path.join(os.path.dirname(__file__), "run.py")).read().split("meas = {")[0]
ns = {}; exec(compile(src, "run.py", "exec"), ns)
NUC, IDX, isP, eps, add, sub, neg, clusters, spectrum = (ns[k] for k in
    ("NUC", "IDX", "isP", "eps", "add", "sub", "neg", "clusters", "spectrum"))
ROOTS = ns["ROOTS"]
PAIRS = [(i, j) for i in range(20) for j in range(20) if isP[i] and not isP[j] and add(NUC[i], NUC[j]) in ROOTS]
print("deuteron pairs that fit one holon:", len(PAIRS))
def contents(kind):
    return [(i,) for i in range(20)] if kind == 1 else PAIRS
def norm(c):
    """A content as a canonical tuple, or None if it does not fit."""
    if len(c) == 1: return c
    a, b = c
    if isP[a] and not isP[b] and (a, b) in PSET: return (a, b)
    if isP[b] and not isP[a] and (b, a) in PSET: return (b, a)
    return None
PSET = set(PAIRS)
def operator(pos, kinds, Z):
    H = len(pos)
    states = [s for s in itertools.product(*[contents(k) for k in kinds]) if sum(isP[x] for c in s for x in c) == Z]
    sidx = {s: k for k, s in enumerate(states)}
    rows, cols, vals = [], [], []
    for k, s in enumerate(states):
        for i, j in itertools.combinations(range(H), 2):
            r = sub(pos[j], pos[i])
            for v, mi, mj in ((v, mi, mj) for v in (r, neg(r)) for mi in range(len(s[i])) for mj in range(len(s[j]))):
                    a, b = NUC[s[i][mi]], NUC[s[j][mj]]
                    a2, b2 = sub(a, v), add(b, v)
                    if a2 not in IDX or b2 not in IDX: continue
                    ci = list(s[i]); ci[mi] = IDX[a2]; cj = list(s[j]); cj[mj] = IDX[b2]
                    ci, cj = norm(tuple(ci)), norm(tuple(cj))
                    if ci is None or cj is None: continue
                    t = list(s); t[i], t[j] = ci, cj; t = tuple(t)
                    if t in sidx:
                        rows.append(sidx[t]); cols.append(k); vals.append(eps(neg(v), a) * eps(v, b))
    return sp.csr_matrix((vals, (rows, cols)), shape=(len(states), len(states)))
res = {}
for name, Z, Nn in (("deuteron", 1, 1), ("triton", 1, 2), ("helium-3", 2, 1), ("helium-4", 2, 2)):
    A = Z + Nn; out = {}
    for k in range(0, min(Z, Nn) + 1):
        H = A - k
        if H < 2: out[k] = 0.0; continue
        best = 0.0
        cls = clusters(H)
        for pos in cls:
            for dk in set(itertools.permutations([2] * k + [1] * (H - k))):
                if H >= 5 and dk != tuple(sorted(dk, reverse=True)): continue
                M = operator(pos, dk, Z)
                if M.shape[0] == 0: continue
                top, bot, asym = spectrum(M); assert asym == 0
                best = max(best, top, -bot)
        out[k] = best
    res[name] = out
    print(f"{name:10s}: gain by number of deuteron holons k: " + ", ".join(f"k={k}: {g:.4f}" for k, g in out.items()))
json.dump(res, open("sims/run2347/results2.json", "w"), indent=1)
