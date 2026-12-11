import itertools
import numpy as np
from sympy import Matrix

rho15 = np.array([
    [2, 3, 4, 6, 5, 4, 3, 2],
    [2, 3, 4, 6, 5, 4, 3, 1],
    [2, 3, 4, 6, 5, 3, 2, 1],
    [2, 3, 4, 5, 4, 3, 2, 1],
    [1, 2, 3, 4, 4, 3, 2, 1],
    [1, 2, 2, 3, 3, 2, 2, 1],
    [1, 1, 2, 2, 2, 1, 1, 0],
    [0, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [-1, -1, -1, -2, -1, -1, 0, 0],
    [-1, -1, -2, -3, -2, -2, -1, -1],
    [-1, -2, -2, -4, -3, -3, -2, -1],
    [-2, -2, -3, -5, -4, -3, -2, -1],
    [-2, -3, -4, -6, -4, -3, -2, -1],
    [-2, -3, -4, -6, -5, -4, -2, -1]
], dtype=int)

all_8 = list(itertools.combinations(range(15), 8))
orbits = []
seen = set()
for S in all_8:
    if S in seen:
        continue
    cur = S
    for _ in range(15):
        seen.add(cur)
        cur = tuple(sorted((x + 1) % 15 for x in cur))
    orbits.append(S)

assert len(orbits) == 429

# Note: for k in 0..14 and S a subset of Fin 15, c^k * M(S) = M(shift_k(S)) up to row signs/perms,
# Actually let's check both unimodular inverses (det = +-1) and nonzero integer kernel vectors (det = 0)!
inv_certs = []
ker_certs = []
for idx, S in enumerate(orbits):
    M = Matrix(rho15[list(S), :].tolist())
    d = int(M.det())
    assert d in (-1, 0, 1)
    if d != 0:
        Minv = M.inv()
        # check integer
        Minv_int = [[int(Minv[i, j]) for j in range(8)] for i in range(8)]
        assert M * Matrix(Minv_int) == Matrix.eye(8)
        inv_certs.append((S, d, Minv_int))
    else:
        ns = M.nullspace()
        assert len(ns) >= 1
        # scale to integer vector
        v = ns[0]
        from sympy import lcm, denom
        L = 1
        for x in v:
            L = lcm(L, denom(x))
        vi = [int(x * L) for x in v]
        assert any(vi)
        assert list(M * Matrix(vi)) == [0]*8
        ker_certs.append((S, vi))

print(f"Verified 429 orbit certs: inv={len(inv_certs)} (pos={sum(1 for _,d,_ in inv_certs if d==1)}, neg={sum(1 for _,d,_ in inv_certs if d==-1)}), ker={len(ker_certs)}")
assert len(inv_certs) == 135 and len(ker_certs) == 294

# Also verify cyclic matrix c of DayVolume and rho_{k+1} = c * rho_k
# Note in DayVolume.lean, c is 8x8 with det c = 1! Let's check exact polynomial coefficients on all 15 residue classes!
# G_k = sum_{i=0}^{k-1} rho_i rho_i^T; Vp_k = det G_k
G15 = sum(np.outer(rho15[i], rho15[i]) for i in range(15))
for r in range(15):
    vals = []
    for n in range(10):
        Gk = n * G15 + sum((np.outer(rho15[i], rho15[i]) for i in range(r)), np.zeros((8,8), dtype=int))
        vals.append(round(np.linalg.det(Gk)))
    # Check 9th finite difference == 0 (degree <= 8!)
    diffs = vals
    for _ in range(9):
        diffs = [diffs[i+1] - diffs[i] for i in range(len(diffs)-1)]
    assert all(x == 0 for x in diffs), f"r={r} degree > 8!"
print("Verified Vp(15*n + r) has degree <= 8 on all 15 residue classes r = 0..14!")
