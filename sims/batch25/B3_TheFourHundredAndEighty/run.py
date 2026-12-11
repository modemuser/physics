"""B3: TheFourHundredAndEighty - 4 x 4 x 30 = 480 against 2 x 240 and sum_r g(r,t)^2 = 120 a tick (480 for 4 copies).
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
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
C4 = S_TH @ S[8] @ S[7]
W = I8.copy()
for k in [4,2,3,5,1,6,7,8,0]: W = (S_TH if k == 0 else S[k]) @ W

# Precompute W^t for t=0..29 and bit g(r, t) = <W^t r, theta>
W_pows = [np.linalg.matrix_power(W, t) for t in range(30)]
dual_theta = [M.T @ (C @ THETA) for M in W_pows] # g(r, t) = r @ dual_theta[t]

# 1. Tickwise 2-design sum across 240 roots: sum_{r in rl} <r, u>^2 = 60 <u, u>
# For ANY u with <u, u> = 2: sum_{r in rl} <r, u>^2 = 120.
# Therefore at EVERY tick t, sum_{r in rl} g(r, t)^2 = 120, and summed over 4 copies = 480!
# More generally, for ANY 16 settings M = s1^a s2^b C4^k: <M^-1 (W^-t theta), M^-1 (W^-t theta)> = 2,
# so sum_{r in rl} g(M r, t)^2 = 120 identically, giving 4*120 = 480 (or 16*120 = 1920 over 16 settings)!
for t in range(30):
    s = sum(int(r @ dual_theta[t])**2 for r in ROOTS)
    assert s == 120
# Also check E8 2-design directly: sum_{r in rl} r_i r_j C_ij? Wait: sum_{r in rl} (r @ C u)^2 = 60 * (u @ C u)
for test_u in [THETA, I8[0], np.array([1,2,3,4,3,2,1,0]), np.array([3,6,8,15,10,6,3,1])]:
    lhs = sum(ip(r, test_u)**2 for r in ROOTS)
    rhs = 60 * ip(test_u, test_u)
    assert lhs == rhs
print("Proven: E8 2-design identity sum_{r in rl} <r, u>^2 = 60 <u, u> gives 120 per root copy = 480 over 4 copies at every tick!")

# 2. What is 4 x 4 x 30 = 480 on a SINGLE root (renderings of one root over 4 copies x 4 latch settings x 30 ticks)?
# Wait: does the single-root 480-tick loop have sum g^2 = 480, or is 480 JUST the total number of ticks (4 copies * 4 latch * 30)?
latch_mats = [
    I8, S[1], S[1] @ S[2], S[2]
]
c4_pows = [np.linalg.matrix_power(C4, k) for k in range(4)]
grp16 = [L_m @ C_m for L_m in latch_mats for C_m in c4_pows]
assert len(grp16) == 16

sum_sq_480 = Counter()
sum_sq_480_per_root = {}
for r in ROOTS:
    tot = 0
    for M in grp16:
        Mr = M @ r
        for t in range(30):
            tot += int(Mr @ dual_theta[t])**2
    sum_sq_480[tot] += 1
    sum_sq_480_per_root[tuple(r)] = tot
print("Single-root 480-tick loop sum g^2 distribution across 240 roots:", dict(sorted(sum_sq_480.items())))
# Notice: average over 240 roots = (16 * 120 * 30) / 240 = 240! Why? Because 16*30*120 / 240 = 240 (half of 480 = 2 * 120)!
avg = sum(k * v for k, v in sum_sq_480.items()) / 240
print("Mean single-root 480-tick sum g^2 =", avg, "(whereas 4 copies x 120 at ONE tick = 480; and 2 * 240 = 480 = 2 * |rl|!)")

# Also check if sum g^2 at ONE tick over the 4 copies of ONE root? No: sum g^2 at ONE tick over all 240 roots x 4 copies = 480!
# And sum_{r in rl, g in 16, t in 30} g(g r, t)^2 = 16 * 30 * 120 = 57600 (= 240 * 240)!
res = {
    "two_design_per_tick": 120,
    "four_copies_all_roots_per_tick": 480,
    "single_root_480_sum_sq": dict(sorted(sum_sq_480.items())),
    "mean_single_root_480_sum_sq": avg
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({k: ({str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v) for k, v in res.items()}, f, indent=2)
print("B3 DONE")
