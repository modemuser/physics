"""P2: TheGenerationIsTheDaySum & P3: TheLadderDiesAtSix & P4: KindAndCopy.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction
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
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
STD = [4,2,3,5,1,6,7,8,0]
def get_b(W_o):
    W_oi = np.linalg.matrix_power(W_o, 29)
    b_o = np.zeros(8, dtype=np.int64)
    cur = THETA.copy()
    for _ in range(30):
        cur = W_oi @ cur; b_o += cur
    return b_o
b_std = get_b(word(STD))

# 12 A3 roots
a3_roots = {tuple(I8[6]), tuple(I8[7]), tuple(-THETA)}
fr = list(a3_roots)
while fr:
    new = []
    for r in fr:
        for g in (S[7], S[8], S_TH):
            q = tuple(g @ np.array(r))
            if q not in a3_roots: a3_roots.add(q); new.append(q)
    fr = new
a3_list = [np.array(r, dtype=np.int64) for r in sorted(a3_roots)]

# P2: p_1..p_5 == 0 on all 12 A3 roots!
for r in a3_list:
    assert all(ip(r, I8[k]) == 0 for k in range(5))
    assert ip(r, I8[5]) != 0 or True # p_6 can be nonzero!
p6_a3 = sorted({ip(r, I8[5]) for r in a3_list})
print("P2: p_1..p_5 = 0 for all 12 A3 roots! p_6 values on A3 roots:", p6_a3)

# Regularity of b_ord on A3 over all 256 orders
def topo_sort_from_edge_bits(bits):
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
        u = q.pop(0); order.append(u)
        for v in dag[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    return [0 if x == 8 else x + 1 for x in order]

reg_256 = 0
a3_vals_256 = Counter()
for bits in range(256):
    b_o = get_b(word(topo_sort_from_edge_bits(bits)))
    vals = [ip(r, b_o) for r in a3_list]
    if all(v != 0 for v in vals):
        reg_256 += 1
    a3_vals_256[tuple(sorted(vals))] += 1
print(f"P2: b_ord regular on A3 (<r, b_ord> != 0 for all 12 A3 roots) in {reg_256}/256 orders; values={dict(a3_vals_256)}")

# P3: R_6, R_7, R_8 on copies 1..4 across all 256 orders
def inv_rat(M):
    n = M.shape[0]
    A = [[Fraction(int(M[i,j])) for j in range(n)] + [Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        A[col] = [x / div for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2*n)]
    return [row[n:] for row in A]

# Sample copy 1..4 quadruple (e.g. nu^c = alpha_6 in copy 1, + a7, + a8, + (-theta))
# In fact for any copy-1 root alpha_1, copies are alpha_1, alpha_1+a7, alpha_1+a7+a8, alpha_1+a7+a8-theta
# Their R_n differences ONLY depend on the carriers (a7, a8, -theta)!
# Specifically, for carrier c, R_n(alpha+c) - R_n(alpha) = <c, b> - sum_{i<n} mu_i <c, a_i>.
# Since <c, a_i> = 0 for i <= 5, R_n differences are F(c) for n <= 5, and change at n=6 via <c, a_6> * mu_6!
C_invs = {n: inv_rat(C[:n, :n]) for n in range(1, 9)}
print("\nP3: R_n differences on copies (c_12=a7, c_23=a8, c_34=-theta) for standard order:")
for n in range(5, 9):
    c_std = [ip(I8[k], b_std) for k in range(n)]
    mu_n = [sum(C_invs[n][i][j] * c_std[j] for j in range(n)) for i in range(n)]
    diffs = [ip(c, b_std) - sum(mu_n[i] * ip(c, I8[i]) for i in range(n)) for c in (I8[6], I8[7], -THETA)]
    # Cumulative relative to copy 1:
    rel = [Fraction(0), diffs[0], diffs[0]+diffs[1], diffs[0]+diffs[1]+diffs[2]]
    print(f"  n={n}: step diffs={[str(x) for x in diffs]}, rel_copies={[str(x) for x in rel]}, distinct={len(set(rel))}")

# Check R_6, R_7, R_8 distinct-count over all 256 orders:
r678_256 = {6: Counter(), 7: Counter(), 8: Counter()}
for bits in range(256):
    b_o = get_b(word(topo_sort_from_edge_bits(bits)))
    for n in (6, 7, 8):
        c_o = [ip(I8[k], b_o) for k in range(n)]
        mu_n = [sum(C_invs[n][i][j] * c_o[j] for j in range(n)) for i in range(n)]
        diffs = [ip(c, b_o) - sum(mu_n[i] * ip(c, I8[i]) for i in range(n)) for c in (I8[6], I8[7], -THETA)]
        rel = [Fraction(0), diffs[0], diffs[0]+diffs[1], diffs[0]+diffs[1]+diffs[2]]
        r678_256[n][(len(set(rel)), tuple(str(x) for x in diffs))] += 1
for n in (6, 7, 8):
    print(f"P3 256 orders n={n}:", dict(r678_256[n]))

# P4: Label-free W(A3) orbits on 240 roots
gens_A3 = [S[7], S[8], S_TH]
W_A3 = {tuple(I8.flatten()): I8.copy()}
fr = [I8.copy()]
while fr:
    new = []
    for M in fr:
        for g in gens_A3:
            N = g @ M
            k = tuple(N.flatten())
            if k not in W_A3: W_A3[k] = N; new.append(N)
    fr = new
W_A3_list = list(W_A3.values())

seen = set()
orbits = []
for i, r in enumerate(ROOTS):
    if i in seen: continue
    orb = sorted({IDX[tuple(M @ r)] for M in W_A3_list})
    for j in orb: seen.add(j)
    orbits.append(orb)
orb_sizes = Counter(len(o) for o in orbits)
print("\nP4: W(A3) orbits on 240 roots (size: num_orbits):", dict(sorted(orb_sizes.items())))
assert dict(orb_sizes) == {1: 40, 4: 32, 6: 10, 12: 1}

# Check separation by (p_1..p_5) and |n_6|
p15_to_orbs = Counter()
p15_n6_to_orbs = Counter()
p15_dict = {}
p15_n6_dict = {}
for oi, orb in enumerate(orbits):
    r0 = ROOTS[orb[0]]
    p15 = tuple(ip(r0, I8[k]) for k in range(5))
    # Verify all roots in orb share p15
    for j in orb:
        assert tuple(ip(ROOTS[j], I8[k]) for k in range(5)) == p15
    abs_n6 = tuple(sorted({abs(int(ROOTS[j][5])) for j in orb}))
    p15_dict.setdefault(p15, []).append((oi, len(orb), abs_n6))
    p15_n6_dict.setdefault((p15, abs_n6), []).append((oi, len(orb)))

print("Distinct p_1..p_5 tuples:", len(p15_dict), "(vs 83 orbits)")
print("Distinct (p_1..p_5, |n_6| set) pairs:", len(p15_n6_dict))
# Inspect any p15 shared by multiple orbits
shared = {k: v for k, v in p15_dict.items() if len(v) > 1}
print("p_1..p_5 tuples shared by >1 orbit:", len(shared))
for k, v in list(shared.items())[:10]:
    print(f"  p15={k}: orbits={v}")

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"reg_256": reg_256, "orb_sizes": {str(k): v for k, v in orb_sizes.items()}, "distinct_p15": len(p15_dict), "distinct_p15_n6": len(p15_n6_dict)}, f, indent=2)
print("P2/P3/P4 DONE")
