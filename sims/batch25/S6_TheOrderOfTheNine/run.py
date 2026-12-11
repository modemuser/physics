"""S6: TheOrderOfTheNine - why the same 3 Gram matrices appear over 256 orders as over 6 turns of four.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json, itertools
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict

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
W_std = word(STD)
def get_b(W_o):
    W_oi = np.linalg.matrix_power(W_o, 29)
    b_o = np.zeros(8, dtype=np.int64)
    cur = THETA.copy()
    for _ in range(30):
        cur = W_oi @ cur; b_o += cur
    return b_o
b_std = get_b(W_std)
C4 = S_TH @ S[8] @ S[7]

# Build all 24 elements of W(A3) = <s_7, s_8, s_0>
gens_A3 = {7: S[7], 8: S[8], 0: S_TH}
W_A3 = {tuple(I8.flatten()): I8.copy()}
fr = [I8.copy()]
while fr:
    new = []
    for M in fr:
        for k in (7, 8, 0):
            N = gens_A3[k] @ M
            key = tuple(N.flatten())
            if key not in W_A3:
                W_A3[key] = N; new.append(N)
    fr = new
W_A3_list = list(W_A3.values())
ord4_A3 = [M for M in W_A3_list if mord(M) == 4]
assert len(ord4_A3) == 6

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

# For each of 256 orders: check A3-projections (<b_o, a7>, <b_o, a8>, <b_o, -theta>)!
# Note: in standard order, (<b_std, a7>, <b_std, a8>, <b_std, -theta>) = (-1, -1, -1)!
# Wait: for any order, what is (<b_o, a7>, <b_o, a8>, <b_o, -theta>)?
# And how many distinct projections occur, and is each mapped to (-1,-1,-1) by a UNIQUE w in W(A3)?
a3_projs = Counter()
conj_classes = Counter()
pair_table = Counter()
own_c3_gram = Counter()

# Label the 6 order-4 elements of W(A3) by their copy perm or name
def name_ord4(M):
    if (M == C4).all(): return "C4 (s0 s8 s7)"
    if (M == np.linalg.matrix_power(C4, 3)).all(): return "C4^-1 (s7 s8 s0)"
    if (M == S[8] @ S_TH @ S[7]).all(): return "Bip+ (s8 s0 s7)"
    if (M == S[7] @ S_TH @ S[8]).all(): return "Bip- (s7 s0 s8)"
    return "NonCox (" + str(M[6,6]) + "," + str(M[7,7]) + ")"

for bits in range(256):
    ord1 = topo_sort_from_edge_bits(bits)
    W_o = word(ord1)
    b_o = get_b(W_o)
    proj = (ip(b_o, I8[6]), ip(b_o, I8[7]), ip(b_o, -THETA))
    a3_projs[proj] += 1
    # Find w in W(A3) such that <w b_o, (a7, a8, -theta)> == (-1, -1, -1)
    ws = [w for w in W_A3_list if (ip(w @ b_o, I8[6]), ip(w @ b_o, I8[7]), ip(w @ b_o, -THETA)) == (-1, -1, -1)]
    assert len(ws) == 1
    w = ws[0]
    w_inv = np.linalg.inv(w).astype(np.int64)
    # Note: <C4^k b_o, C4^l b_o> = <(w C4 w^-1)^k (w b_o), (w C4 w^-1)^l (w b_o)>!
    # Since w b_o agrees with b_std on all of span(A3), and w C4 w^-1 acts ONLY on span(A3)
    # (fixing A3^perp), the Gram of C4 on b_o EQUALS the Gram of (w C4 w^-1) on b_std!!
    C4_conj = w @ C4 @ w_inv
    # Verify Gram equality directly:
    bv_o = [np.linalg.matrix_power(np.linalg.matrix_power(C4, 3), i) @ b_o for i in range(4)]
    row_o = tuple(ip(bv_o[0], bv_o[i]) for i in range(4))
    bv_s = [np.linalg.matrix_power(np.linalg.matrix_power(C4_conj, 3), i) @ b_std for i in range(4)]
    row_s = tuple(ip(bv_s[0], bv_s[i]) for i in range(4))
    assert row_o == row_s
    conj_classes[(proj, row_o, name_ord4(C4_conj))] += 1

    # Also test all 6 order-4 elements against b_o: which pairs (order, turn) give circulant (30,24,22,24)?
    for T4 in ord4_A3:
        bv_t = [np.linalg.matrix_power(np.linalg.matrix_power(T4, 3), i) @ b_o for i in range(4)]
        row_t = tuple(ip(bv_t[0], bv_t[i]) for i in range(4))
        if row_t == (30, 24, 22, 24):
            pair_table[(proj, name_ord4(T4))] += 1

    # Also pair b_o with its own c3 factor from S5!
    ord_a3 = [x for x in ord1 if x in (7, 8, 0)]
    c3_o = word(ord_a3)
    bv_c3 = [np.linalg.matrix_power(np.linalg.matrix_power(c3_o, 3), i) @ b_o for i in range(4)]
    row_c3 = tuple(ip(bv_c3[0], bv_c3[i]) for i in range(4))
    own_c3_gram[(tuple(ord_a3), proj, row_c3)] += 1

print("Distinct A3 projections (<b_o, a7>, <b_o, a8>, <b_o, -theta>) over 256 orders:", len(a3_projs))
for p, cnt in sorted(a3_projs.items()):
    print(f"  proj={p}: {cnt} orders")

print("\nExact equivalence: changing order of the 9 = conjugating C4 in W(A3):")
for k, cnt in sorted(conj_classes.items()):
    print(f"  proj={k[0]} -> row={k[1]} via {k[2]} (x{cnt})")

print("\nPairs (A3_proj, turn) giving Gram (30, 24, 22, 24):")
for k, cnt in sorted(pair_table.items()):
    print(f"  proj={k[0]}, turn={k[1]} (x{cnt})")

print("\nOwn c3 factor paired with its own b_o:")
for k, cnt in sorted(own_c3_gram.items()):
    print(f"  ord_a3={k[0]}, proj={k[1]} -> row={k[2]} (x{cnt})")

res = {
    "distinct_a3_projs": len(a3_projs),
    "conj_classes": [{"proj": list(k[0]), "gram": list(k[1]), "conj_turn": k[2], "count": c} for k, c in sorted(conj_classes.items())],
    "pairs_giving_30_24_22_24": [{"proj": list(k[0]), "turn": k[1], "count": c} for k, c in sorted(pair_table.items())],
    "own_c3_gram": [{"ord_a3": list(k[0]), "proj": list(k[1]), "gram": list(k[2]), "count": c} for k, c in sorted(own_c3_gram.items())]
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S6 DONE")
