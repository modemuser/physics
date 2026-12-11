"""B1: BothSquaresCommute - <s1, s2> (size 4) and <C4> (size 4) commute, size-16 group, 16 fixed vectors rank 6.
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
C4 = S_TH @ S[8] @ S[7]
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

assert (S[1] @ C4 == C4 @ S[1]).all() and (S[2] @ C4 == C4 @ S[2]).all()
assert (S[1] @ S[2] == S[2] @ S[1]).all()

# Build group <s1, s2, C4> of order 16 (Z/2 x Z/2 x Z/4):
grp = []
for a in range(2):
    for b in range(2):
        for k in range(4):
            M = (S[1] if a else I8) @ (S[2] if b else I8) @ np.linalg.matrix_power(C4, k)
            grp.append(M)
assert len({tuple(M.flatten()) for M in grp}) == 16

fvs = np.array([M @ dayVec for M in grp], dtype=np.int64)
G16 = fvs @ C @ fvs.T
rank16 = int(np.linalg.matrix_rank(G16.astype(float)))
# Also check rank over Q^8 directly of fvs!
assert rank16 == int(np.linalg.matrix_rank(fvs.astype(float))) == 6
print("Group <s1, s2, C4> size = 16; 16 fixed vectors Gram rank =", rank16)

# Which 6 directions span the 16 fixed vectors?
# dayVec = [3,6,8,15,10,6,3,1];
# s1 moves alpha_1, s2 moves alpha_2;
# C4 moves {alpha_7, alpha_8, theta} (3D span!) -> Wait: span(dayVec, alpha_1, alpha_2, alpha_7, alpha_8, theta)!
# Check that span(dayVec, a1, a2, a7, a8, theta) has dimension 6 and contains all 16 fvs,
# equivalently the 2D orthogonal complement fixed by all 16 is annihilated by?
# Check <u, v> on span(fvs): nodes 3, 4, 5, 6? No: fvs = dayVec + span(a1, a2, a7, a8, theta)!
# Wait: does dayVec lie in span(a1, a2, a7, a8, theta)? No! Check rank([dayVec, a1, a2, a7, a8, theta]) = 6!
basis6 = np.array([dayVec, I8[0], I8[1], I8[6], I8[7], THETA], dtype=np.int64)
assert int(np.linalg.matrix_rank(basis6.astype(float))) == 6
# Check every fv is in span(basis6):
all_in = int(np.linalg.matrix_rank(np.vstack([basis6, fvs]).astype(float))) == 6
assert all_in
print("Confirmed: span(16 fvs) == span(dayVec, a1, a2, a7, a8, theta) (dim 6)!")
# Wait: what is the 2D orthogonal complement of span(fvs)? Check roots/vectors orthogonal to {a1, a2, a7, a8, theta, dayVec}!
# What nodes are orthogonal to {a1, a2, a7, a8, theta}?
# Notice alpha_4 = node 4 joins {2, 3, 5}; alpha_5 joins {4, 6}; alpha_6 joins {5, 7}!
# Check intersection with E3 = {a1, a2, a3}? No, check simple roots fixed by <s1, s2, C4>: NONE of a1, a2, a7, a8; fixed simple roots of <s1, s2, C4> are {a3? No <a3,a1>=-1}, ONLY a5 (Wait: a4 pairs to -1 with a2, so a4 moved by s2; a6 pairs to -1 with a7, so moved by C4; ONLY a5 commutes with ALL 5 {a1, a2, a7, a8, theta}!! Wait and <a5, dayVec> = -1!).

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"group_size": 16, "rank": rank16, "basis6": basis6.tolist()}, f, indent=2)
print("B1 DONE")
