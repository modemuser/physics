"""run2347: swap operator of the bracket on clusters of holons; lightest nuclei."""
import itertools, json
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from physics import e8
from physics.particles.feynman import eps
from physics.nuclei.force import exchange as nf

P, N = list(nf.protons()), list(nf.neutrons()); NUC = P + N
IDX = {r: i for i, r in enumerate(NUC)}; isP = [1] * len(P) + [0] * len(N)
ROOTS = set(e8.ROOTS)
add = lambda a, b: tuple(x + y for x, y in zip(a, b)); sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
neg = lambda a: tuple(-x for x in a)
# carriers that leave both members nucleon roots
CAR = sorted({sub(a, b) for a in NUC for b in NUC if a != b and sub(a, b) in ROOTS})
print("carriers acting between nucleon roots:", len(CAR))

def clusters(A):
    """Mutually adjacent sets containing 0 whose every step is a carrier (other edges carry nothing)."""
    out = set()
    def grow(pts):
        if len(pts) == A:
            out.add(frozenset(pts)); return
        for v in CAR:
            q = v
            if q in pts or any(sub(q, p) not in set(CAR) for p in pts): continue
            if q < max(pts): continue
            grow(pts + [q])
    grow([tuple([0] * 8)])
    return [sorted(c) for c in out]

def operator(pos, Z):
    A = len(pos)
    states = [s for s in itertools.product(range(20), repeat=A) if sum(isP[i] for i in s) == Z]
    sidx = {s: k for k, s in enumerate(states)}
    rows, cols, vals = [], [], []
    for k, s in enumerate(states):
        for i, j in itertools.combinations(range(A), 2):
            r = sub(pos[j], pos[i])
            for v in (r, neg(r)):
                a, b = NUC[s[i]], NUC[s[j]]
                a2, b2 = sub(a, v), add(b, v)
                if a2 in IDX and b2 in IDX:
                    t = list(s); t[i], t[j] = IDX[a2], IDX[b2]; t = tuple(t)
                    if t in sidx:
                        rows.append(sidx[t]); cols.append(k); vals.append(eps(neg(v), a) * eps(v, b))
    M = sp.csr_matrix((vals, (rows, cols)), shape=(len(states), len(states)))
    return M, states

def spectrum(M):
    asym = abs(M - M.T).max() if M.nnz else 0
    n_comp, lab = sp.csgraph.connected_components(M, directed=False)
    top, bot = 0.0, 0.0
    for c in range(n_comp):
        ix = np.where(lab == c)[0]
        if len(ix) == 1: continue
        B = M[ix][:, ix].toarray(); B = (B + B.T) / 2
        w = np.linalg.eigvalsh(B); top = max(top, w[-1]); bot = min(bot, w[0])
    return top, bot, asym

meas = {(1, 1): 2.224, (1, 2): 8.482, (2, 1): 7.718, (2, 2): 28.296}
names = {(1, 1): "deuteron", (1, 2): "triton", (2, 1): "helium-3", (2, 2): "helium-4",
         (2, 0): "pp", (0, 2): "nn", (3, 2): "A=5 Z=3", (2, 3): "A=5 Z=2"}
res = {}
import scipy.sparse.csgraph  # noqa
for (Z, Nn) in ((1, 1), (2, 0), (0, 2), (1, 2), (2, 1), (2, 2)):
    A = Z + Nn
    cl = clusters(A)
    best = None
    for pos in cl:
        M, _ = operator(pos, Z)
        top, bot, asym = spectrum(M)
        g = max(top, -bot)
        if best is None or g > best[0]: best = (g, top, bot, asym, pos)
    print(f"{names[(Z,Nn)]:9s} A={A}: clusters {len(cl):4d}; best gain {best[0]:.4f} (top {best[1]:+.4f}, bottom {best[2]:+.4f}, asym {best[3]})")
    res[names[(Z, Nn)]] = {"clusters": len(cl), "gain": best[0], "top": best[1], "bottom": best[2], "asym": float(best[3])}
d = res["deuteron"]["gain"]
for nm, m in (("triton", 3.813), ("helium-3", 3.469), ("helium-4", 12.720)):
    print(f"  {nm}/deuteron: {res[nm]['gain']/d:.3f}   measured {m}")
json.dump(res, open("sims/run2347/results.json", "w"), indent=1)
