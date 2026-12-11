"""S8: TheFrameIsALoop - 120-tick trajectory of a root under (C4 W^30)^4.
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
def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)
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
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
Wp = [np.linalg.matrix_power(W, t) for t in range(1, 31)]
C4 = S_TH @ S[8] @ S[7]

assert (np.linalg.matrix_power(C4 @ np.linalg.matrix_power(W, 30), 4) == I8).all()

distinct_visited_cnt = Counter()
sum_120_cnt = Counter()
sum_sq_120_cnt = Counter()

copy_pats = {(1,0,0): 1, (1,1,0): 2, (1,1,1): 3, (-3,-2,-1): 4}
matter_stats = Counter()

for r in ROOTS:
    visited = set()
    bits_120 = []
    for k in range(4):
        rk = np.linalg.matrix_power(C4, k) @ r
        for Wt in Wp:
            rt = Wt @ rk
            visited.add(tuple(rt.tolist()))
            bits_120.append(ip(rt, THETA))
    dv = len(visited)
    s1 = sum(bits_120)
    s2 = sum(g*g for g in bits_120)
    distinct_visited_cnt[dv] += 1
    sum_120_cnt[s1] += 1
    sum_sq_120_cnt[s2] += 1
    cp_t = tuple(int(x) for x in r[5:8])
    if cp_t in copy_pats:
        matter_stats[(dv, s1, s2)] += 1

print("Distinct roots visited in 120-tick loop:", dict(sorted(distinct_visited_cnt.items())))
print("120-bit sum T distribution:", dict(sorted(sum_120_cnt.items())))
print("120-bit sum(g^2) distribution:", dict(sorted(sum_sq_120_cnt.items())))
print("Matter (64 roots) (distinct_visited, T, sum_g2):", dict(sorted(matter_stats.items())))

# Sum of g^2 across all 240 roots per tick (for one day, and over 4 renderings):
# Recall sum_{alpha in rl} <alpha, v>^2 = 60 <v, v> = 120 for EVERY root v!
for t in range(30):
    s_1day = sum(ip(Wp[t] @ r, THETA)**2 for r in ROOTS)
    assert s_1day == 120
print("Verified sum_{r in rl} g(r, t)^2 = 120 at every tick (hence 4*120 = 480 over 4 renderings)!")

res = {
    "distinct_visited": {str(k): v for k, v in distinct_visited_cnt.items()},
    "sum_120": {str(k): v for k, v in sum_120_cnt.items()},
    "sum_sq_120": {str(k): v for k, v in sum_sq_120_cnt.items()}
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S8 DONE")
