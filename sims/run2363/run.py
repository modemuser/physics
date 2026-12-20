"""run2363: universal curves B_A/kappa against x = g/kappa for a neighbour pull on the raster, relative coordinates."""
import itertools, json, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
t0 = time.time()
def log(*a): print(f"[{time.time()-t0:6.1f}s]", *a, flush=True)
NB = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),(0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]
def ball(R2):
    m = int(np.sqrt(R2)) + 1
    return [p for p in itertools.product(range(-m, m + 1), repeat=3) if sum(p) % 2 == 0 and 0 < sum(x*x for x in p) <= R2]
def build(A, R2):
    pts = ball(R2); ix = {p: i for i, p in enumerate(pts)}
    states = [s for s in itertools.product(range(len(pts)), repeat=A - 1) if len(set(s)) == A - 1]
    code = {s: k for k, s in enumerate(states)}; N = len(states)
    rows, cols, pull = [], [], np.zeros(N)
    P = np.array(pts)
    for k, s in enumerate(states):
        rel = [pts[i] for i in s]; allp = [(0, 0, 0)] + rel
        pull[k] = sum(1 for a, b in itertools.combinations(allp, 2) if sum((a[q]-b[q])**2 for q in range(3)) == 2)
        occ = set(rel)
        for d in NB:
            for i in range(A - 1):  # nucleon i+1 hops
                t = (rel[i][0]+d[0], rel[i][1]+d[1], rel[i][2]+d[2])
                if t in ix and t not in occ:
                    rows.append(k); cols.append(code[s[:i] + (ix[t],) + s[i+1:]])
            sh = [(r[0]-d[0], r[1]-d[1], r[2]-d[2]) for r in rel]  # nucleon 0 hops: all relatives shift
            if all(t in ix for t in sh):
                new = tuple(ix[t] for t in sh); rows.append(k); cols.append(code[new])
    T = sp.identity(N) * A - sp.csr_matrix((np.full(len(rows), 1 / 12), (rows, cols)), shape=(N, N))
    return T.tocsr(), pull
import sys
XS = [round(x, 3) for x in np.arange(1.0, 6.01, 0.25)] if "low" not in sys.argv else [round(x, 3) for x in np.arange(0.40, 1.001, 0.05)]
res = {}
for A, R2s in (((2, [8, 18, 32, 50]), (3, [8, 12, 18]), (4, [6, 8])) if "low" not in sys.argv else ((2, [50, 98, 162]), (3, [18, 32]), (4, [6, 8]))):
    for R2 in R2s:
        T, pull = build(A, R2)
        log(f"A = {A}, relatives within |r|^2 <= {R2}: {T.shape[0]} states")
        row = {}
        for x in XS:
            E = sla.eigsh(T - x * sp.diags(pull), k=1, which="SA", tol=1e-9)[0][0] if T.shape[0] > 300 else np.linalg.eigvalsh((T - x * sp.diags(pull)).toarray())[0]
            row[x] = round(float(-E), 5)
        res[f"{A}|{R2}"] = row
        log(f"   B/kappa by x: {row}")
        json.dump(res, open("sims/run2363/results_low.json" if "low" in sys.argv else "sims/run2363/results.json", "w"), indent=1)
log("done")
