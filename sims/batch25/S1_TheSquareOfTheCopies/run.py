"""S1: Reproduce runs 1912 and 1914 from scratch and compute exact data for S1 Lean.
Machine side (E8 only; no E12, no clocks, no masses).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

# Build E8 Cartan matrix and 240 roots from scratch
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1

I8 = np.eye(8, dtype=np.int64)
def ip(u, v):
    return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))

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
                roots.add(q)
                new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
assert len(ROOTS) == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}

THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
assert tuple(THETA) in IDX

# Standard outward order [4,2,3,5,1,6,7,8,0] (1-based; 0 = affine S_TH)
# In word(order), matrices act on column vectors from the left, so k=4 first -> S[4] rightmost.
def word(order):
    M = I8.copy()
    for k in order:
        M = (S_TH if k == 0 else S[k]) @ M
    return M

def mord(M, cap=100):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all():
            return n
        X = M @ X
    return None

STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
assert mord(W) == 30

# Compute forward day vector dayVec: sum_{t=1}^{30} <W^t alpha, theta> = <alpha, dayVec>
# Since <W^t alpha, theta> = alpha^T (W^t)^T C theta = alpha^T C (W^{-t} theta)
dayVec = np.zeros(8, dtype=np.int64)
W_inv = np.linalg.matrix_power(W, 29)
cur = THETA.copy()
for t in range(1, 31):
    cur = W_inv @ cur
    dayVec += cur
assert (W @ dayVec == dayVec).all()
assert ip(dayVec, dayVec) == 30
print("dayVec:", dayVec.tolist())

# C4 = s_theta s_8 s_7
C4 = S_TH @ S[8] @ S[7]
C4_2 = C4 @ C4
C4_3 = C4_2 @ C4
C4_4 = C4_3 @ C4
assert (C4_4 == I8).all()
assert not (C4_2 == I8).all()
assert (C4.T @ C @ C4 == C).all()
print("C4 order:", mord(C4))
print("C4 commutes with W?", (C4 @ W == W @ C4).all())

# Characteristic polynomial of C4
# Using numpy poly or exact Faddeev-LeVerrier
def charpoly_int(M):
    n = M.shape[0]
    coeffs = [1] # descending powers x^n + c_{n-1} x^{n-1} + ...
    B = np.eye(n, dtype=np.int64)
    for k in range(1, n + 1):
        M_B = M @ B
        ck = -int(np.trace(M_B)) // k
        coeffs.append(ck)
        B = M_B + ck * np.eye(n, dtype=np.int64)
    return coeffs

cp_C4 = charpoly_int(C4)
# Expected (x-1)^5 (x+1) (x^2+1) = (x^2-1)(x-1)^4(x^2+1) = (x^4-1)(x-1)^4
# (x^4-1)(x^4 - 4x^3 + 6x^2 - 4x + 1) = x^8 - 4x^7 + 6x^6 - 4x^5 + 0 x^4 + 4x^3 - 6x^2 + 4x - 1
print("charpoly C4:", cp_C4)
assert cp_C4 == [1, -4, 6, -4, 0, 4, -6, 4, -1]

# Fixed space dimension and explicit basis of ker(C4 - I), ker(C4 + I), ker(C4^2 + I)
# Check simple roots 1..5 are fixed by C4? Wait: theta has node 5 = 5, node 6 = 4, etc.!
# Wait: alpha_1..alpha_5 are orthogonal to alpha_7, alpha_8, theta! Because theta pairs to 0 with 1..7!
for k in range(1, 6):
    assert (C4 @ I8[k-1] == I8[k-1]).all()
print("alphas 1..5 all fixed by C4 (5D +1 eigenspace!)")

# Find -1 eigenvector and C4^2 = -1 plane
# Check vectors in A3: alpha_7, alpha_8, -theta
# Let v_minus = alpha_7 - alpha_8 + (-theta)? Let's check C4 @ v
for a in range(-2, 3):
    for b in range(-2, 3):
        for c in range(-2, 3):
            if a == b == c == 0: continue
            v = a * I8[6] + b * I8[7] + c * (-THETA)
            if (C4 @ v == -v).all() and max(abs(x) for x in v) <= 5:
                print("-1 eigenvector candidate:", v.tolist(), "coeffs:", (a,b,c))

# Roots fixed and orbits
fixed_roots = [r for r in ROOTS if (C4 @ r == r).all()]
print("Fixed roots count:", len(fixed_roots))
assert len(fixed_roots) == 40

seen = set()
orb_sizes = Counter()
for i, r in enumerate(ROOTS):
    if i in seen:
        continue
    orb = []
    cur_r = r.copy()
    for _ in range(4):
        idx = IDX[tuple(cur_r)]
        if idx in seen:
            break
        seen.add(idx)
        orb.append(idx)
        cur_r = C4 @ cur_r
    orb_sizes[len(orb)] += 1
print("Orbit counts (size: num_orbits):", dict(orb_sizes))
assert dict(orb_sizes) == {4: 45, 2: 10, 1: 40}

# C4^2 as product of two commuting reflections in rl
commuting_pairs = []
for i in range(240):
    r1 = ROOTS[i]
    s1 = refl(r1)
    for j in range(i + 1, 240):
        r2 = ROOTS[j]
        if ip(r1, r2) == 0:
            if (s1 @ refl(r2) == C4_2).all():
                commuting_pairs.append((r1.tolist(), r2.tolist()))
print("C4^2 = s_r1 s_r2 pairs (count):", len(commuting_pairs))
for p in commuting_pairs[:4]:
    print("  pair:", p)

# Four fixed vectors b_i = C4^{-i} dayVec
b_vecs = [np.linalg.matrix_power(C4_3, i) @ dayVec for i in range(4)]
for i, bv in enumerate(b_vecs):
    print(f"b_{i}:", bv.tolist(), "norm2:", ip(bv, bv))
Gram = [[ip(b_vecs[i], b_vecs[j]) for j in range(4)] for i in range(4)]
print("Gram:", Gram)
detG = round(np.linalg.det(np.array(Gram, dtype=float)))
print("det(Gram):", detG, "rank:", np.linalg.matrix_rank(np.array(Gram, dtype=float)))
assert Gram == [[30,24,22,24],[24,30,24,22],[22,24,30,24],[24,22,24,30]]

# Distinct frames on ROOTS
frames = [tuple(ip(np.linalg.matrix_power(C4, i) @ r, dayVec) for i in range(4)) for r in ROOTS]
print("Distinct C4 frames on 240 roots:", len(set(frames)))

# Old labels (reading B) reproduction check
# Copy definition from run 1912 / Families.lean:
# node counts (n_6, n_7, n_8) = (r[5], r[6], r[7])
# copy 1: (1,0,0), copy 2: (1,1,0), copy 3: (1,1,1), copy 4: (-3,-2,-1); antiparticle = negative
copy_map = {(1,0,0): 1, (1,1,0): 2, (1,1,1): 3, (-3,-2,-1): 4}
matter_roots = []
anti_roots = []
for r in ROOTS:
    k = (int(r[5]), int(r[6]), int(r[7]))
    if k in copy_map:
        matter_roots.append((r, copy_map[k]))
    elif (-k[0], -k[1], -k[2]) in copy_map:
        anti_roots.append((r, copy_map[(-k[0], -k[1], -k[2])]))
print("Matter roots:", len(matter_roots), "Anti roots:", len(anti_roots))
assert len(matter_roots) == 64 and len(anti_roots) == 64

# Check C4 action on matter + anti copies
for cp_target in [1, 2, 3, 4]:
    diffs_set = set()
    for r, cp in matter_roots:
        if cp == cp_target:
            f = [ip(np.linalg.matrix_power(C4, i) @ r, dayVec) for i in range(4)]
            diffs_set.add(tuple(f[i] - f[0] for i in range(4)))
    print(f"Matter copy {cp_target}: f - f[0] =", sorted(diffs_set))

for r, cp in matter_roots:
    f = [ip(np.linalg.matrix_power(C4, i) @ r, dayVec) for i in range(4)]
    diffs = [(f[(i+1)%4] - f[i]) for i in range(4)]
    assert sorted(diffs) == [-3, 1, 1, 1]
for r, cp in anti_roots:
    f = [ip(np.linalg.matrix_power(C4, i) @ r, dayVec) for i in range(4)]
    diffs = [(f[(i+1)%4] - f[i]) for i in range(4)]
    assert sorted(diffs) == [-1, -1, -1, 3]
print("Matter ladder F, F+1, F+2, F+3 verified for all 64 matter roots (and negatives for 64 anti)!")

# Check 256 orientations (reproducing 1912/1914)
# Topological sorts of the 9-node E9 tree (1..8 + 0 joined to 8)
adj = {i: set() for i in range(9)}
for a, b in edges:
    adj[a-1].add(b-1); adj[b-1].add(a-1)
adj[7].add(8); adj[8].add(7) # node 9 (0-based 8) joins node 8 (0-based 7)

# An orientation of a tree corresponds to choosing a direction for each of the 8 edges.
# Given edge directions, topological sort gives a valid Coxeter order (up to commuting nodes).
# Check bipartite/tree orientations: 2^8 = 256 orientations.
import itertools
def topo_sort_from_edge_bits(bits):
    # edges list: 8 edges
    tree_edges = [(a-1, b-1) for a, b in edges] + [(7, 8)]
    indeg = [0]*9
    dag = {i: [] for i in range(9)}
    for idx_e, (u, v) in enumerate(tree_edges):
        if (bits >> idx_e) & 1:
            dag[u].append(v); indeg[v] += 1
        else:
            dag[v].append(u); indeg[u] += 1
    q = [i for i in range(9) if indeg[i] == 0]
    order = []
    while q:
        q.sort()
        u = q.pop(0)
        order.append(u)
        for v in dag[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(order) == 9
    # Convert 0..7 -> 1..8, 8 -> 0
    return [0 if x == 8 else x + 1 for x in order]

gram_counter = Counter()
for bits in range(256):
    ord1 = topo_sort_from_edge_bits(bits)
    W_o = word(ord1)
    assert mord(W_o) == 30
    W_oi = np.linalg.matrix_power(W_o, 29)
    b_o = np.zeros(8, dtype=np.int64)
    cur = THETA.copy()
    for _ in range(30):
        cur = W_oi @ cur
        b_o += cur
    assert ip(b_o, b_o) == 30
    bv = [np.linalg.matrix_power(C4_3, i) @ b_o for i in range(4)]
    row = tuple(ip(bv[0], bv[j]) for j in range(4))
    gram_counter[row] += 1

print("256 orders Gram row counts:", dict(gram_counter))

res = {
    "dayVec": dayVec.tolist(),
    "charpoly_C4": cp_C4,
    "fixed_roots": len(fixed_roots),
    "orbit_counts": {str(k): v for k, v in orb_sizes.items()},
    "C4_sq_pairs": commuting_pairs,
    "Gram": Gram,
    "det_Gram": detG,
    "distinct_frames": len(set(frames)),
    "gram_256_counts": {str(k): v for k, v in gram_counter.items()}
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S1 DONE")
