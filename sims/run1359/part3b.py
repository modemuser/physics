"""run 1359, part 3 second pass (the first milp hit its 90 s limit with 36 found, bound 47):
Hoffman/eigenvalue bound, a seeded local search for a big rest set, and the milp again with one
root fixed (the 240 roots are alike under E8's mirrors, so a nonempty set may be taken to hold root 0)."""
import sys, json, random
sys.path.insert(0, '.')
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from tower import e8
R = e8.ROOTS; N = 240; IX = e8.INDEX
Adj = np.array([[1 if e8.pair(R[i], R[j]) == -1 else 0 for j in range(N)] for i in range(N)])
ev = np.linalg.eigvalsh(Adj.astype(float))
lam_min = ev[0]; d = 56
hoff = N * (-lam_min) / (d - lam_min)
res = {"adjacency eigenvalues (rounded, with multiplicity)": {str(round(k, 6)): int(v) for k, v in zip(*np.unique(np.round(ev, 6), return_counts=True))},
       "Hoffman bound n(-lmin)/(d-lmin)": hoff}
# local search: seeded random greedy + swaps
rng = random.Random(1359)
nbr = [set(np.nonzero(Adj[i])[0]) for i in range(N)]
best = []
for trial in range(300):
    order = list(range(N)); rng.shuffle(order)
    S = set()
    for v in order:
        if not (nbr[v] & S): S.add(v)
    improved = True
    while improved:
        improved = False
        for v in rng.sample(range(N), N):
            if v in S: continue
            cl = nbr[v] & S
            if len(cl) == 1:
                u = next(iter(cl)); S2 = (S - {u}) | {v}
                # try to add more after the swap
                for w in rng.sample(range(N), N):
                    if w not in S2 and not (nbr[w] & S2): S2.add(w); 
                if len(S2) > len(S): S = S2; improved = True
    if len(S) > len(best): best = sorted(S)
res["local search best (300 seeded greedy+swap starts)"] = len(best)
# milp with root 0 fixed in, its neighbours out
tri = set()
for i in range(N):
    for j in range(i+1, N):
        if e8.pair(R[i], R[j]) == -1:
            tri.add(tuple(sorted((i, j, IX[e8.neg(e8.add(R[i], R[j]))]))))
tri = sorted(tri)
A = np.zeros((len(tri), N))
for r, t in enumerate(tri):
    for x in t: A[r, x] = 1
lb = np.zeros(N); ub = np.ones(N); lb[0] = 1
for j in nbr[0]: ub[j] = 0
r = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, 1), integrality=np.ones(N), bounds=Bounds(lb, ub), options={'time_limit': 500})
res["milp with root 0 fixed: status"] = str(r.message)
res["milp found"] = int(round(-r.fun)) if r.fun is not None else None
res["milp dual bound (max size <=)"] = -getattr(r, 'mip_dual_bound', 0)
sel = [i for i in range(N) if r.x is not None and r.x[i] > .5]
if len(sel) > len(best): best = sel
res["best set size"] = len(best)
from collections import Counter
res["pairings inside best set"] = dict(Counter(e8.pair(R[a], R[b]) for a in best for b in best if a < b))
res["closed under opposites"] = all(IX[e8.neg(R[i])] in set(best) for i in best)
res["heights"] = sorted(Counter(sum(R[i]) for i in best).items())
res["best set (root indices)"] = best
json.dump(res, open('sims/run1359/results_part3b.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "best set (root indices)"}, indent=1))
