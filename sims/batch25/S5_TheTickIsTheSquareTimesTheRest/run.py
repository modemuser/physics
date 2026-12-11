"""S5: TheTickIsTheSquareTimesTheRest - factoring W = C4 * c_6 (E6 Coxeter element on nodes 1..6).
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
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
def mord(M, cap=100):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None

STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
C4 = S_TH @ S[8] @ S[7]
c6 = S[6] @ S[1] @ S[5] @ S[3] @ S[2] @ S[4]
assert (W == C4 @ c6).all()
print("Standard order W == C4 * c6:", (W == C4 @ c6).all())
print("Order of c6 (E6 Coxeter on nodes 1..6):", mord(c6))
assert mord(c6) == 12
print("Do C4 and c6 commute?", (C4 @ c6 == c6 @ C4).all())
print("Order of c6 * C4:", mord(c6 @ C4), "(conjugate to W)")

# Check eigenvalues of c6 on R^8 (6D E6 + 2D perp fixed)
# Wait: does c6 fix a 2D subspace? Look at nodes 7, 8? No, node 6 pairs to -1 with node 7, so c6 moves node 7!
# Wait: what does c6 fix? The 2D orthogonal complement of E6 (nodes 1..6):
# e.g., fundamental coweights omega_7, omega_8!
evals_c6 = np.linalg.eigvals(c6.astype(float))
angles_c6 = sorted([round(np.angle(z)/(2*np.pi), 6) % 1.0 for z in evals_c6])
print("Eigenangles of c6 / (2pi):", angles_c6)
# Note: 12th roots of unity: E6 exponents are 1, 4, 5, 7, 8, 11 (mod 12)! Plus two 1s (angle 0)!

# Check all 256 orientations:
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
        u = q.pop(0)
        order.append(u)
        for v in dag[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    return [0 if x == 8 else x + 1 for x in order]

fact_counts = Counter()
c3_suborders = Counter()
for bits in range(256):
    ord1 = topo_sort_from_edge_bits(bits)
    W_o = word(ord1)
    # Build induced c3 from {7, 8, 0} in ord1 order and c6 from {1..6} in ord1 order
    ord_a3 = [x for x in ord1 if x in (7, 8, 0)]
    ord_e6 = [x for x in ord1 if x in (1,2,3,4,5,6)]
    c3_o = word(ord_a3)
    c6_o = word(ord_e6)
    assert mord(c3_o) == 4 and mord(c6_o) == 12
    is_left = (W_o == c3_o @ c6_o).all()
    is_right = (W_o == c6_o @ c3_o).all()
    assert is_left or is_right
    side = "c3*c6" if is_left else "c6*c3"
    fact_counts[(side, tuple(ord_a3))] += 1
    c3_suborders[tuple(ord_a3)] += 1

print("\nAll 256 orientations factor as c3*c6 or c6*c3:")
for k, v in sorted(fact_counts.items()):
    print(f"  {k}: {v}")

# Also check if W is conjugate to C4 * c6 for ALL 256? Since all Coxeter elements of a tree are conjugate, yes!
# How do clocks of C4 (4 -> 2,4) and c6 (12 -> 2,3,4,6,12) combine into W (30 -> 2,3,5)?
# Note: C4 and c6 do NOT commute because <alpha_6, alpha_7> = -1; so order(C4 * c6) is NOT lcm(4, 12)=12,
# it becomes 30 (clocks 2, 3, 5)!
# Let's check W^15, W^10, W^6 against C4, c6, and check <C4, c6> (subgroups/orders).
print("Note: lcm(4, 12) = 12, NOT 30, because <alpha_6, alpha_7> = -1 twists the product into order 30 (clocks 2,3,5).")

res = {
    "W_eq_C4_c6": True,
    "c6_order": 12,
    "commute": False,
    "fact_256": {str(k): v for k, v in fact_counts.items()}
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S5 DONE")
