"""P1: ProductsAndRemainder - f(s_k alpha) = F - c_k p_k, storey-n (p_1..p_n, R_n), R_8 = 0, 256 orders.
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
c_std = [ip(I8[k], b_std) for k in range(8)]
print("c_1..c_8 (std):", c_std)
assert c_std == [-2, -3, -2, 6, -1, -1, -1, -1]

# Storey-n remainder R_n(alpha) = <alpha_perp, b_std> = F - p^T C_n^{-1} c_n
# Exact integer/Fraction Cartan inverses for n = 1..8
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

det_En = [2, 4, 6, 5, 4, 3, 2, 1]
storey_counts = []
for n in range(1, 9):
    Cn = C[:n, :n]
    Cn_inv = inv_rat(Cn)
    # mu_n = Cn_inv @ c[:n]
    mu_n = [sum(Cn_inv[i][j] * c_std[j] for j in range(n)) for i in range(n)]
    p_tuples = set()
    r_vals = set()
    pr_pairs = set()
    for r in ROOTS:
        F = ip(r, b_std)
        ps = tuple(ip(r, I8[k]) for k in range(n))
        Rn = F - sum(mu_n[i] * ps[i] for i in range(n))
        if n == 8:
            assert Rn == 0
        p_tuples.add(ps)
        r_vals.add(Rn)
        pr_pairs.add((ps, Rn))
    print(f"n={n}: det(C_n)={det_En[n-1]}, distinct p_1..p_n={len(p_tuples)}, distinct R_n={len(r_vals)}, distinct (p,R)={len(pr_pairs)}")
    storey_counts.append((n, len(p_tuples), len(r_vals), len(pr_pairs)))

# Check f(s_k alpha) = F - c_k p_k for all k=1..8 and all 240 roots
for k in range(8):
    for r in ROOTS:
        assert ip(S[k+1] @ r, b_std) == ip(r, b_std) - c_std[k] * ip(r, I8[k])
print("f(s_k alpha) = F - c_k p_k verified for all k=1..8 and all 240 roots!")

# Check 256 orientations: |c_1|=2, |c_2|=3, c_3 in {-4,-2,2,4}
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

c12_256 = Counter()
c123_256 = Counter()
for bits in range(256):
    b_o = get_b(word(topo_sort_from_edge_bits(bits)))
    cs = [ip(I8[k], b_o) for k in range(8)]
    assert abs(cs[0]) == 2 and abs(cs[1]) == 3
    assert cs[2] in (-4, -2, 2, 4)
    c12_256[(cs[0], cs[1])] += 1
    c123_256[(cs[0], cs[1], cs[2])] += 1
print("256 orders (c_1, c_2):", dict(sorted(c12_256.items())))
print("256 orders (c_1, c_2, c_3):", dict(sorted(c123_256.items())))

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"c_std": c_std, "storey_counts": storey_counts, "c123_256": {str(k): v for k, v in c123_256.items()}}, f, indent=2)
print("P1 DONE")
