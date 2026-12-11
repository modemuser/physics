"""Verify all exact matrices, shells, polynomials, and root sets for Part P (P1-P8, P5b)."""
import sys, json
from pathlib import Path
from collections import Counter
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick, labels, lattice

C8 = np.array(e8.CARTAN, dtype=int)
TH = np.array(e8.THETA, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
W8 = np.array(tick.tick_matrix(), dtype=int)

def cartan_En(n):
    C = np.zeros((n, n), dtype=int)
    C[:8, :8] = C8
    for i in range(8, n):
        C[i, i] = 2
        prev = 7 if i == 8 else i - 1
        C[i, prev] = -1
        C[prev, i] = -1
    return C

# P1: E12 = E8 + M, null links n_1..n_4 from Batch 26 / lattice
C12 = cartan_En(12)
# Null links n_k = delta + sum_{i=9}^{8+k}? No, check NullLinks / ComplementOfE8!
# Complement basis: comp_0 = delta = (TH, 1, 0, 0, 0), comp_1 = e_9 (alpha_10), comp_2 = e_10 (alpha_11), comp_3 = e_11 (alpha_12)
delta12 = np.array(list(e8.THETA) + [1, 0, 0, 0], dtype=int)
# Note in E12: n_1 = delta + alpha_10? No, wait: check NullLinks.lean conventions (e_8..e_11):
# Check E8perp Gram matrix G_comp:
comp = np.zeros((4, 12), dtype=int)
comp[0] = delta12
comp[1, 9] = 1
comp[2, 10] = 1
comp[3, 11] = 1
print("P1 G_comp = comp @ C12 @ comp.T:\n", comp @ C12 @ comp.T)
# Shells of E8: norm^2 = 0, 2, 4, 6, 8 -> correspond to (q = 2 - norm^2)!
# Because for a vector v = a + n_k (root on null link n_k with <v,v> = 2 + ...? Wait: for a_1 in E8 + m in M, <m, m> = 2 - <a, a> or q = <m,m> -> norm^2(a) = 2 - q!)
# When norm^2(a) = 0 -> q = 2 -> 1 vector (0)
# norm^2(a) = 2 -> q = 0 -> 240 roots
# norm^2(a) = 4 -> q = -2 -> 2160 vectors (e.g. a + b for <a, b> = 0: how many distinct sums?)
norm4 = set()
for i in range(240):
    for j in range(i, 240):
        s = tuple((R[i] + R[j]).tolist())
        val = int((R[i] + R[j]) @ C8 @ (R[i] + R[j]))
        if val == 4:
            norm4.add(s)
print("P1 norm-4 distinct sums a+b (<a,b>=0):", len(norm4))
print("P1 lattice.theta_series(3):", lattice.theta_series(3))

# P2 & P3: W12 = (s_10 s_11 s_12) * s_9 * c_8
def refl_En(n, k):
    C = cartan_En(n)
    M = np.eye(n, dtype=int)
    M[k, :] -= C[k, :] # wait! s_k(e_j) = e_j - C_{j k}? Check: s_k(v) = v - <v, alpha_k> alpha_k = v - (C[k] @ v) e_k!
    # Yes: row k gets subtracted by C[k]: (M @ v)_k = v_k - C[k] @ v!
    M = np.eye(n, dtype=int)
    M[k, :] = np.eye(n, dtype=int)[k, :] - C[k, :]
    return M

S12 = [refl_En(12, k) for k in range(12)]
# c_8 in E12 (acting as I on coords 8..11? Or wait: on root coordinates, alpha_1..8 have order (4, 2, 3, 5, 1, 6, 7, 8) i.e. 0-idx [3, 1, 2, 4, 0, 5, 6, 7])
c8_12 = np.eye(12, dtype=int)
for k in [3, 1, 2, 4, 0, 5, 6, 7]:
    c8_12 = S12[k] @ c8_12
# s_9 = S12[8], links' turn s_10 s_11 s_12 = S12[9] @ S12[10] @ S12[11] or reversed? Let's test both!
for name, turn in [("s10*s11*s12", S12[9] @ S12[10] @ S12[11]), ("s12*s11*s10", S12[11] @ S12[10] @ S12[9])]:
    W12 = turn @ S12[8] @ c8_12
    # charpoly coefficients via np.poly (exact up to rounding -> round to int!)
    cp = np.round(np.poly(W12)).astype(int)
    p1 = np.array([1, 1, 1], dtype=int)  # x^2 + x + 1
    p2 = np.array([1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1], dtype=int)  # x^10 - x^8 - x^5 - x^2 + 1
    prod_p = np.convolve(p1, p2)
    print(f"P3 W12 ({name}) charpoly matches (x^2+x+1)(x^10-x^8-x^5-x^2+1)?", np.array_equal(cp, prod_p), cp.tolist())

# P5 & P5b: check sims/run1954/results.json if exists!
r1954 = Path("sims/run1954/results.json")
if r1954.exists():
    d = json.loads(r1954.read_text())
    print("run1954 keys:", list(d.keys())[:20])

# P6: Perpendicular fours of E8 roots
adj0 = (R @ C8 @ R.T == 0)
np.fill_diagonal(adj0, False)
# Count unordered 4-tuples of mutually orthogonal E8 roots!
# Fast count via degree / triangles: for each root i (240), let N0(i) be orthogonal roots (126).
# Better: factor sign! Work modulo +/- (120 lines): each unsigned line has 2 roots (+a, -a);
# any 4-tuple of lines gives 16 root 4-tuples! Let's count orthogonal line 4-tuples!
R120 = []
seen_r = set()
for r in R:
    t = tuple(r.tolist())
    nt = tuple((-r).tolist())
    if t not in seen_r and nt not in seen_r:
        R120.append(r)
        seen_r.add(t)
R120 = np.array(R120, dtype=int)
orth120 = (R120 @ C8 @ R120.T == 0)
np.fill_diagonal(orth120, False)
quads_lines = 0
for i in range(120):
    nbrs_i = [j for j in range(i+1, 120) if orth120[i, j]]
    for idx_j, j in enumerate(nbrs_i):
        for k in nbrs_i[idx_j+1:]:
            if orth120[j, k]:
                for l in range(k+1, 120):
                    if orth120[i, l] and orth120[j, l] and orth120[k, l]:
                        quads_lines += 1
print(f"P6 orthogonal line 4-tuples: {quads_lines}, root 4-tuples (x16): {quads_lines * 16}")

# P8: orders of W * refl(b) for all 240 roots b
def refl_E8_vec(b):
    b_dual = C8 @ b
    M = np.eye(8, dtype=int)
    for i in range(8):
        for j in range(8):
            M[i, j] -= b[i] * b_dual[j]
    return M
def mat_order(M, limit=120):
    cur = M.copy()
    for k in range(1, limit + 1):
        if np.array_equal(cur, np.eye(len(M), dtype=int)):
            return k
        cur = cur @ M
    return -1
b_day = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=int)
by_absf = {}
for b in R:
    af = abs(int(b @ C8 @ b_day))
    ordM = mat_order(W8 @ refl_E8_vec(b))
    by_absf.setdefault(af, Counter())[ordM] += 1
print("P8 orders of W * s_b by |f|:", {k: dict(v) for k, v in sorted(by_absf.items())})
