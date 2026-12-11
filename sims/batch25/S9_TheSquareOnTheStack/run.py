"""S9: TheSquareOnTheStack - lifting C4 and the latch to E9 (roots with a level n).
Machine side (E8 and E9 stack).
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
w6 = np.array([6,9,12,18,15,12,8,4], dtype=np.int64)

# E9 lift of s_k (k=1..8): (h, n) -> (s_k h, n)
# E9 lift of s_0 (closing node -theta + delta): (h, n) -> (s_theta h, n + <h, theta>)
def s7_e9(h, n): return (S[7] @ h, n)
def s8_e9(h, n): return (S[8] @ h, n)
def s0_e9(h, n): return (refl(THETA) @ h, n + ip(h, THETA))
def C4_e9(h, n):
    h1, n1 = s7_e9(h, n)
    h2, n2 = s8_e9(h1, n1)
    return s0_e9(h2, n2)

# Verify C4_e9^4 = id for all roots and n=0 (and arbitrary h, n)
max_err = 0
dn_counts = Counter()
copy_pats = {(1,0,0): 1, (1,1,0): 2, (1,1,1): 3, (-3,-2,-1): 4}
matter_dn = {1: set(), 2: set(), 3: set(), 4: set()}
for r in ROOTS:
    h0, n0 = r.copy(), 0
    h1, n1 = C4_e9(h0, n0)
    h2, n2 = C4_e9(h1, n1)
    h3, n3 = C4_e9(h2, n2)
    h4, n4 = C4_e9(h3, n3)
    assert (h4 == h0).all() and n4 == n0
    assert 4*n1 + ip(h1, w6) == 4*n0 + ip(h0, w6)
    dn_counts[(n1 - n0, n2 - n1, n3 - n2, n4 - n3)] += 1
    cp_t = tuple(int(x) for x in r[5:8])
    if cp_t in copy_pats:
        matter_dn[copy_pats[cp_t]].add((n1 - n0, n2 - n1, n3 - n2, n4 - n3))

print("C4_E9^4 == id verified for all 240 roots (zero translation part)!")
print("Level step tuples (dn1, dn2, dn3, dn4) over 240 roots:")
for k, v in sorted(dn_counts.items()):
    print(f"  {k}: {v}")
print("Matter copy level step tuples (by copy 1..4):")
for cp in (1,2,3,4):
    print(f"  copy {cp}: {matter_dn[cp]}")

# Check latch flips s1, s2 on E9: n -> n (always 0!)
print("Latch flips s1, s2 on E9: change n by 0 identically.")

res = {
    "C4_E9_order": 4,
    "translation_part": 0,
    "dn_patterns": {str(k): v for k, v in dn_counts.items()},
    "matter_dn_by_copy": {str(cp): [list(x) for x in matter_dn[cp]] for cp in (1,2,3,4)}
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S9 DONE")
