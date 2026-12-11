"""B2: TriangleAndJoint - E3's 12 settings (<s1, s2, s3>) with W(A3) (24): commutation, rank, missed storey.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

# W(E3) = <s1, s2, s3> (12) and W(A3) = <s7, s8, s_theta> (24)
def gen_group(gens):
    G = {tuple(I8.flatten()): I8.copy()}
    fr = [I8.copy()]
    while fr:
        new = []
        for M in fr:
            for g in gens:
                N = g @ M
                k = tuple(N.flatten())
                if k not in G: G[k] = N; new.append(N)
        fr = new
    return list(G.values())

W_E3 = gen_group([S[1], S[2], S[3]])
W_A3 = gen_group([S[7], S[8], S_TH])
assert len(W_E3) == 12 and len(W_A3) == 24

# Do they commute? E3 = {1,2,3}, A3 = {7,8,-theta}. Pairings <{a1,a2,a3}, {a7,a8,-theta}> == 0!
for i in (1, 2, 3):
    assert ip(I8[i-1], I8[6]) == 0 and ip(I8[i-1], I8[7]) == 0 and ip(I8[i-1], -THETA) == 0
for M in W_E3:
    for N in W_A3:
        assert (M @ N == N @ M).all()
print("W(E3) (12) and W(A3) (24) commute elementwise! Product group size =", 12 * 24)
# Product group has order 12 * 24 = 288 (since E3 perp A3, W(E3) intersect W(A3) = {1}!).
prod_grp = [M @ N for M in W_E3 for N in W_A3]
assert len({tuple(X.flatten()) for X in prod_grp}) == 288

# All fixed vectors M @ N @ dayVec:
fvs = np.array([X @ dayVec for X in prod_grp], dtype=np.int64)
# What is rank of fvs? span(dayVec, a1, a2, a3, a7, a8, theta) -> 1 + 3 + 3 = 7 directions?
# Wait: does dayVec lie in span(a1..a3, a7, a8, theta)? Let's check!
# Nodes 4, 5, 6 are NOT in {a1,a2,a3,a7,a8,-theta}, and theta has nonzero coefs on nodes 4, 5, 6!
# Wait: if rank <= 7, WHICH direction(s) in R^8 are missed (fixed/annihilated, i.e., 1D or 2D complement)?
basis7 = np.array([dayVec, I8[0], I8[1], I8[2], I8[6], I8[7], THETA], dtype=np.int64)
rk = int(np.linalg.matrix_rank(fvs.astype(float)))
G288 = fvs @ C @ fvs.T
grk = int(np.linalg.matrix_rank(G288.astype(float)))
print("Rank of 288 fixed vectors =", rk, "(Gram rank =", grk, ") == len(basis7):", int(np.linalg.matrix_rank(basis7.astype(float))))
assert rk == grk == 7

# Check which simple/weight direction is orthogonal to all 7 basis vectors (the missed 1D space):
# Any u with <u, a1>=<u,a2>=<u,a3>=<u,a7>=<u,a8>=<u,theta>=<u,dayVec>=0!
# Wait: <u, dayVec> = 0 and u perp {a1,a2,a3,a7,a8,theta} means u lives in span(4, 5, 6) intersected with perp!
# Even simpler: compute exact nullvector of basis7 @ C in Q^8!
nulls = []
# Express in fundamental coweight basis p_i = <alpha_i, u>:
# p_1 = p_2 = p_3 = p_7 = p_8 = 0, <theta, u> = 2 p_1 + 3 p_2 + 4 p_3 + 6 p_4 + 5 p_5 + 4 p_6 + 3 p_7 + 2 p_8 = 6 p_4 + 5 p_5 + 4 p_6 = 0
# AND <dayVec, u> = 3 p_1 + 6 p_2 + 8 p_3 + 15 p_4 + 10 p_5 + 6 p_6 + 3 p_7 + p_8 = 15 p_4 + 10 p_5 + 6 p_6 = 0!
# Solve 6 p_4 + 5 p_5 + 4 p_6 = 0 and 15 p_4 + 10 p_5 + 6 p_6 = 0!
# Set p_6 = 15 (or p_4 = 2):
# From 6 p_4 + 5 p_5 + 4 p_6 = 0 & 15 p_4 + 10 p_5 + 6 p_6 = 0:
# Double 1st - 2nd: -3 p_4 + 2 p_6 = 0 -> p_4 = (2/3) p_6!
# Then 4 p_6 + 5 p_5 + 4 p_6 = 0 -> 5 p_5 = -8 p_6 -> p_5 = -(8/5) p_6!
# Integer p: p_4 = 10, p_5 = -24, p_6 = 15 -> check 60 - 120 + 60 = 0, 150 - 240 + 90 = 0!
p_miss = np.array([0, 0, 0, 10, -24, 15, 0, 0], dtype=float)
u_miss = np.linalg.solve(C.astype(float), p_miss).round().astype(np.int64)
print("Missed 1D vector u_miss (in root basis):", u_miss.tolist(), "p(u_miss):", [ip(u_miss, I8[k]) for k in range(8)])
# Also which storey is missed as a node orthogonal to ALL generators W(E3) and W(A3)?
# Node 5 (a_5, E5!) has <a_5, a_1>=<a_5,a_2>=<a_5,a_3>=<a_5,a_7>=<a_5,a_8>=<a_5,theta>=0!
# Wait: does a_4 join a_2, a_3? YES. Does a_6 join a_7? YES. ONLY node 5 (a_5) commutes with EVERY generator of W(E3) and W(A3) (Wait: <a_5, dayVec> = -1 != 0, so a_5 does NOT pair to 0 with dayVec, whereas p_5 = -24 on the nullvector involves storeys 4, 5, 6!).
# Check which storeys have generators missing: node 4 (E4, hub), node 5 (E5), node 6 (E6)!
# Specifically: u_miss = C^{-1}(0,0,0,10,-24,15,0,0)! Verify!
for row in fvs:
    assert ip(u_miss, row) == 0

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"product_size": 288, "rank": rk, "u_miss": u_miss.tolist(), "p_miss": [0,0,0,10,-24,15,0,0]}, f, indent=2)
print("B2 DONE")
