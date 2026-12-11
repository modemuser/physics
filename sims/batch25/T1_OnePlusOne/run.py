"""T1: OnePlusOne - E1 (one node: a chi and its opposite, one product and remainder).
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
b_std = np.array([-3,-6,-8,-15,-10,-6,-3,-1], dtype=np.int64)
dayVec = -b_std # [3,6,8,15,10,6,3,1], c_1 = <a1, dayVec> = -2

# E1: node 1 (alpha_1). Fixed vectors of <s_1> acting on dayVec: {dayVec, s_1 dayVec}
v0 = dayVec
v1 = S[1] @ dayVec # dayVec - (-2)*a1 = dayVec + 2 a1
assert (v1 == dayVec + 2 * I8[0]).all()
G1 = [[ip(a, b) for b in (v0, v1)] for a in (v0, v1)]
det1 = G1[0][0]*G1[1][1] - G1[0][1]*G1[1][0]
print("E1 Gram of {dayVec, s1 dayVec}:", G1, "det=", det1, "c_1=", ip(I8[0], dayVec))
# Check F(s1 v) = F(v) + 2 p_1, so p_1 = (F(s1 v) - F(v)) / 2, R_1 = F(v) + p_1 = (F(v) + F(s1 v)) / 2!
p1_vals = Counter(ip(r, I8[0]) for r in ROOTS)
r1_vals = Counter(ip(r, dayVec) + ip(r, I8[0]) for r in ROOTS) # R_1 = F + p_1 (since mu_1 = -2/2 = -1)
frames_e1 = set((ip(r, v0), ip(r, v1)) for r in ROOTS)
s1_orbs = Counter()
seen = set()
for r in ROOTS:
    t = tuple(r)
    if t in seen: continue
    q = tuple(S[1] @ r)
    seen.add(t); seen.add(q)
    s1_orbs[1 if q == t else 2] += 1
print("E1 <s1> orbits on 240 roots:", dict(s1_orbs))
print("p_1 counts:", dict(sorted(p1_vals.items())))
print("R_1 counts:", dict(sorted(r1_vals.items())), "distinct (F, F(s1 v)) frames:", len(frames_e1))

res = {
    "gram": G1, "det": det1, "orbits": dict(s1_orbs),
    "p1_distinct": len(p1_vals), "r1_distinct": len(r1_vals), "frames_e1": len(frames_e1),
    "p1_vals": dict(sorted(p1_vals.items()))
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({k: ( {str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v ) for k, v in res.items()}, f, indent=2)
print("T1 DONE")
