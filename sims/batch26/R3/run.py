"""Batch 26 R3: Find exact Lean witnesses for rank 6 (grp16), rank 7 (prod288), and storey counts."""
import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.getcwd())

import numpy as np
from physics import e8, tick, spacetime

C = e8.CARTAN
I8 = e8.I8
b = np.array(tick.day_vector(), dtype=np.int64)
C4 = tick.turn_of_four()
C4_2 = C4 @ C4
C4inv = C4_2 @ C4

# grp16
grp16 = []
for L in [I8, e8.S[1], e8.S[1] @ e8.S[2], e8.S[2]]:
    for R in [I8, C4, C4_2, C4inv]:
        grp16.append(L @ R)

imgs16 = [M @ b for M in grp16]
# Find 6 independent vectors in imgs16
chosen16 = []
for idx, v in enumerate(imgs16):
    cand = chosen16 + [idx]
    G = np.array([[e8.inner(imgs16[i], imgs16[j]) for j in cand] for i in cand], dtype=np.int64)
    if np.linalg.matrix_rank(G) == len(cand):
        chosen16 = cand
    if len(chosen16) == 6:
        break
print("grp16 6 witnesses indices:", chosen16)
G6 = np.array([[e8.inner(imgs16[i], imgs16[j]) for j in chosen16] for i in chosen16], dtype=np.int64)
print("G6 det =", round(np.linalg.det(G6)))

# Find 2 independent vectors orthogonal to all imgs16
# Solve A @ C @ u = 0 where rows of A are imgs16[chosen16]
A6 = np.array([imgs16[i] for i in chosen16], dtype=np.int64) @ C
# Find integer nullspace basis: notice e_4 (node 5, index 4) has s_4 commuting with grp16, wait:
# Let's use sympy/exact rational RREF to get clean integer orthogonal vectors!
from fractions import Fraction
def nullspace_int(M):
    m, n = len(M), len(M[0])
    A = [[Fraction(int(x)) for x in row] for row in M]
    pivs = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        piv = A[r][c]
        A[r] = [x / piv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        pivs.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivs]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            v[pc] = -A[row_idx][fc]
        # clear denominators
        from math import lcm
        d = 1
        for x in v:
            d = lcm(d, x.denominator)
        basis.append([int(x * d) for x in v])
    return basis

null16 = nullspace_int(A6)
print("grp16 nullspace (u1, u2):", null16)
for u in null16:
    assert all(e8.inner(u, v) == 0 for v in imgs16)

# prod288
T3 = e8.S[1] @ e8.S[3]
T3_2 = T3 @ T3
a2 = [I8, T3, T3_2, e8.S[1], e8.S[1] @ T3, e8.S[1] @ T3_2]
we3 = a2 + [e8.S[2] @ M for M in a2]

def gen_weylA3():
    gens = [e8.S[7], e8.S[8], e8.S[0]]
    seen = {tuple(I8.flatten()): I8}
    frontier = [I8]
    while frontier:
        nxt = []
        for M in frontier:
            for g in gens:
                N = g @ M
                k = tuple(N.flatten())
                if k not in seen:
                    seen[k] = N
                    nxt.append(N)
        frontier = nxt
    return list(seen.values())

wa3 = gen_weylA3()
assert len(wa3) == 24
imgs288 = [M @ (N @ b) for M in we3 for N in wa3]
chosen288 = []
for idx, v in enumerate(imgs288):
    cand = chosen288 + [idx]
    G = np.array([[e8.inner(imgs288[i], imgs288[j]) for j in cand] for i in cand], dtype=np.int64)
    if np.linalg.matrix_rank(G) == len(cand):
        chosen288 = cand
    if len(chosen288) == 7:
        break
print("prod288 7 witness indices (in we3 x wa3):", [(idx // 24, idx % 24) for idx in chosen288])
G7 = np.array([[e8.inner(imgs288[i], imgs288[j]) for j in chosen288] for i in chosen288], dtype=np.int64)
print("G7 det =", round(np.linalg.det(G7)))

# Storey counts std
w = [3, 6, 8, 15, 10, 6, 3, 1]
print("\nStorey counts std on 240 roots:")
for n in range(1, 9):
    vals = set()
    for r in e8.ROOTS:
        p = e8.labels_p(r)
        F = e8.inner(r, b)
        Rn = F - sum(w[k] * p[k] for k in range(n))
        vals.add((p[:n], Rn))
    print(f"  n = {n}: {len(vals)} distinct (p_1..p_n, R_n)")
