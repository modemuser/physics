"""S3: TheJoint - A3 at the end of the long arm (nodes 7, 8, and closing node 0 = -theta).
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
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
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
            if q not in roots:
                roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)

# Simple roots of the joint A3: alpha_7, alpha_8, -theta
a7, a8, a0 = I8[6], I8[7], -THETA
basis_A3 = [a7, a8, a0]
cartan_A3_neg = [[ip(u, v) for v in basis_A3] for u in basis_A3]
cartan_A3_pos = [[ip(u, v) for v in [a7, a8, THETA]] for u in [a7, a8, THETA]]
print("Cartan(a7, a8, -theta):", cartan_A3_neg)
print("Cartan(a7, a8, +theta):", cartan_A3_pos)
assert cartan_A3_neg == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

# Closure of {a7, a8, -theta} under reflections {s_7, s_8, s_0}
a3_roots = {tuple(a7), tuple(a8), tuple(a0)}
fr = list(a3_roots)
gens = [S[7], S[8], S_TH]
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for g in gens:
            q = tuple(g @ arr)
            if q not in a3_roots:
                a3_roots.add(q); new.append(q)
    fr = new
print("A3 root count:", len(a3_roots))
assert len(a3_roots) == 12

# Compare with the 12 carriers between copies in reading B
copy_pats = {1: (1,0,0), 2: (1,1,0), 3: (1,1,1), 4: (-3,-2,-1)}
cop = {k: [r for r in ROOTS if tuple(int(x) for x in r[5:8]) == copy_pats[k]] for k in (1,2,3,4)}
carriers = {}
for a in (1,2,3,4):
    for b in (1,2,3,4):
        if a == b: continue
        cand = [tuple(int(x) for x in c) for c in ROOTS if all(tuple(v + c) in IDX and tuple(int(x) for x in (v+c)[5:8]) == copy_pats[b] for v in cop[a])]
        assert len(cand) == 1
        carriers[(a, b)] = cand[0]
carrier_set = set(carriers.values())
print("Carrier set count:", len(carrier_set))
assert carrier_set == a3_roots
print("EXACT EQUALITY: 12 A3 roots == 12 carriers between copies!")

# Generate W(A3) = <s_7, s_8, s_0>
W_A3 = {tuple(I8.flatten()): I8.copy()}
fr = [I8.copy()]
while fr:
    new = []
    for M in fr:
        for g in gens:
            N = g @ M
            k = tuple(N.flatten())
            if k not in W_A3:
                W_A3[k] = N; new.append(N)
    fr = new
print("|W(A3)|:", len(W_A3))
assert len(W_A3) == 24

# Action on the 4 copies and on p_1..p_8
perms = set()
fixed_p = [True]*8
for M in W_A3.values():
    perm = []
    for a in (1,2,3,4):
        img_copies = {tuple(int(x) for x in (M @ v)[5:8]) for v in cop[a]}
        assert len(img_copies) == 1
        ic = list(img_copies)[0]
        target = [k for k, pat in copy_pats.items() if pat == ic][0]
        perm.append(target)
    perms.add(tuple(perm))
    for k in range(8):
        if not all(ip(M @ r, I8[k]) == ip(r, I8[k]) for r in ROOTS):
            fixed_p[k] = False

print("Distinct copy permutations induced by W(A3):", len(perms))
assert len(perms) == 24
print("p_k (k=1..8) kept invariant by all of W(A3):", fixed_p)
assert fixed_p == [True, True, True, True, True, False, False, False]

res = {
    "cartan_a7_a8_neg_theta": cartan_A3_neg,
    "a3_roots_count": len(a3_roots),
    "carriers_eq_a3_roots": (carrier_set == a3_roots),
    "W_A3_order": len(W_A3),
    "copy_perms_count": len(perms),
    "p_kept_by_W_A3": fixed_p
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S3 DONE")
