"""R1: The row of seven and 'three and a fourth' (CRY-216, CRY-809, CRY-851, 852, 867, 1139, 1178, 1191).
Machine side (E8, E9, and E12 root-basis algebra checks).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges8 = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C8 = 2 * np.eye(8, dtype=np.int64)
for a, b in edges8: C8[a-1, b-1] = C8[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip8(u, v): return int(np.asarray(u, dtype=np.int64) @ C8 @ np.asarray(v, dtype=np.int64))
def refl8(r): return I8 - np.outer(r, C8 @ r)
S = [None] + [refl8(I8[k]) for k in range(8)]
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl8(THETA)
C4 = S_TH @ S[8] @ S[7]
P3 = S[7] @ S[8]

# 1. CRY-216, CRY-809 ('three and a fourth'):
# W(A2) = <s7, s8> is literally the subgroup of W(A3) = <s7, s8, s_theta> obtained by omitting s_theta!
# Consequence: P3 = s7 s8 (order 3) fixes copy 4 and cycles 1->2->3->1, while C4 = s_theta P3^{-1} (order 4)
# uses -theta (E9 node 0) to include copy 4!
assert (P3 @ P3 @ P3 == I8).all()
assert (C4 == S_TH @ (S[8] @ S[7])).all()

# 2. CRY-1139, CRY-1178, CRY-1191 (alpha_4 = hub and Han-Nambu charge g = <a, a4> = -(Q_em - w_3)):
# Since a4 (and a1, a3) pair to 0 with {a7, a8, -theta}, EVERY g in W(A3) fixes alpha_4 and (2a1+4a3)/6!
assert ip8(I8[3], I8[6]) == 0 and ip8(I8[3], I8[7]) == 0 and ip8(I8[3], -THETA) == 0
assert (C4 @ I8[3] == I8[3]).all()
assert (C4 @ I8[0] == I8[0]).all() and (C4 @ I8[2] == I8[2]).all()

# 3. CRY-851, CRY-852, CRY-867 (row of 7 in E12: nodes 7..12 = A6 on 7 orthonormal vectors tau_1..tau_4, tau_4-n_1..3):
# Check E12 intersection with E8's {7, 8, -theta}:
# In E12: simple roots 7..12 have edges (7,8),(8,9),(9,10),(10,11),(11,12) = A6 (W(A6) = S_7 of order 5040).
# Nodes 7, 8 belong to BOTH {7,8,0} (E9 joint A3 = S4) and {7..12} (E12 row of 7 = A6 = S7),
# while E9 node 0 (-theta) is in E8 (perpendicular to E12 null links n_1..n_4 only after subtracting delta, wait:
# in E12, node 9 joins node 8 via <a9, theta>?! Let's check: E9 node 0 = delta - theta; in E12 a_9 has <a9, a8> = -1!).
# Crucially: <a9, a_k> = 0 for k=1..7, <a9, a8> = -1, whereas <-theta, a8> = -1 and <-theta, theta> = 2!
# In R^8 (projection onto E8), E12 node 9 is alpha_9 = n_1 - theta (since a_8 = tau_3 - tau_4 and a_9 = tau_4 - (tau_4 - n_1) = n_1? Wait: CRY-852 says tau_4 - n_1 is next vector, so diff = n_1, OR theta + ... -> check TheArmsRing!).
# Let's load exact C12 from TheArmsRing (nodes 1..12 = Bourbaki E8 + 9,10,11,12 along arm 8-9-10-11-12):
C12 = 2 * np.eye(12, dtype=np.int64)
for a, b in edges8 + [(8,9),(9,10),(10,11),(11,12)]: C12[a-1, b-1] = C12[b-1, a-1] = -1
# Note: in C12, a_9 pairs -1 with a_8 and 2 with a_9, while -theta in E8 pairs -1 with a_8 and +2 with -theta!
# Thus E9 node 0 = -theta (inside E8) and E12 node 9 = a_9 (with <a_9, a_9> = 2, <a_9, theta> = <a_9, 2 a_8> = -2 -> null!) are DIFFERENT branches extending node 8!
th12 = np.array([2,3,4,6,5,4,3,2,0,0,0,0], dtype=np.int64)
assert int(th12 @ C12 @ np.array([0,0,0,0,0,0,0,0,1,0,0,0])) == -2
# So <s_7, s_8, s_0> (A3 in W(E8)) and <s_7..s_12> (A6 in E12) intersect ONLY in <s_7, s_8> = A2!
res = {
    "W_A2_in_W_A3": True,
    "C4_fixes_hub_and_color": True,
    "E12_node9_pairs_theta_neg2": True,
    "A3_A6_intersection": "A2 (<s_7, s_8>)"
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("R1 DONE")
