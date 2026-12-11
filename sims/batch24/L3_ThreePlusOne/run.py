"""Machine side. L3: Three plus one (E8 only; own-time counts and Gram-induced form)."""
import os, json
from collections import Counter, defaultdict
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k].tolist()) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple((S[k] @ np.array(r, dtype=np.int64)).tolist())
            if q not in roots:
                roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
W = I8.copy()
for k in STD:
    W = (S_TH if k == 0 else S[k]) @ W
Wp = [I8]
for _ in range(30):
    Wp.append(W @ Wp[-1])
dv = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))

# Ring lengths and n_bit per root
ring_len = np.zeros(240, dtype=np.int64)
n_bit = np.zeros(240, dtype=np.int64)
g_sq = np.zeros(240, dtype=np.int64)
for i in range(240):
    r = ROOTS[i]
    cur = r.copy()
    L = 0
    while True:
        L += 1
        cur = W @ cur
        if (cur == r).all():
            break
    ring_len[i] = L
    bits = [ip(Wp[t] @ r, THETA) for t in range(1, 31)]
    n_bit[i] = sum(1 for b in bits if b != 0)
    g_sq[i] = sum(b * b for b in bits)

a1, a2 = I8[0], I8[1]
H = [I8, S[1], S[1] @ S[2], S[2]]
c1, c2 = ip(a1, dv), ip(a2, dv)  # -2, -3
p = ROOTS @ C @ a1
q = ROOTS @ C @ a2
F = ROOTS @ C @ dv
twoA = 2 * F - (p * c1 + q * c2)
twoX = p * c1 + q * c2
twoY = q * c2 - p * c1

# Check whether n_bit, g_sq, ring_len, or frame-totals are functions of (A, x, y)
by_Axy = defaultdict(list)
for i in range(240):
    by_Axy[(int(twoA[i]), int(twoX[i]), int(twoY[i]))].append(i)

def fiber_multiplicity(vals):
    return sum(1 for k, idxs in by_Axy.items() if len({int(vals[i]) for i in idxs}) > 1)

frame_nbit = np.array([sum(n_bit[IDX[tuple((h @ ROOTS[i]).tolist())]] for h in H) for i in range(240)])
frame_gsq = np.array([sum(g_sq[IDX[tuple((h @ ROOTS[i]).tolist())]] for h in H) for i in range(240)])
frame_ring_eq = sum(1 for i in range(240) if len({ring_len[IDX[tuple((h @ ROOTS[i]).tolist())]] for h in H}) == 1)

# Gram of basis vA, vx, vy (multiplied by 2 to keep integers: 2vA, 2vx, 2vy)
# b0 = dv, b1 = S1 dv, b2 = S1 S2 dv, b3 = S2 dv
bs = [h @ dv for h in H]
two_vA = bs[0] + bs[2]
two_vx = bs[0] - bs[2]
two_vy = bs[1] - bs[3]
B3 = np.stack([two_vA, two_vx, two_vy], 0)
G_basis_4x = B3 @ C @ B3.T  # 4 * Gram(vA, vx, vy)
# Exact orthogonal decomposition of any alpha: proj onto span(a1, a2, vA):
# <2vA, 2vA> = 94 -> <vA, vA> = 47/2; <vx, vx> = 13/2, <vy, vy> = 13/2, <vx, vy> = 5/2
# In (A, x, y), quadratic form ||proj alpha||^2 = (2/47) A^2 + (13 x^2 - 10 x y + 13 y^2) / 72
# Wait: check (x-y)^2/8 + (x+y)^2/18 = (9(x^2-2xy+y^2) + 4(x^2+2xy+y^2))/72 = (13x^2 - 10xy + 13y^2)/72! Exact!
proj_norm_sq = np.zeros(240, dtype=np.float64)
formula_norm_sq = np.zeros(240, dtype=np.float64)
for i in range(240):
    A = twoA[i] / 2.0
    x = twoX[i] / 2.0
    y = twoY[i] / 2.0
    # exact projection onto span(vA, vx, vy): v_proj = (A / (47/2)) vA + (p/2) a1 + (q/2) a2
    v_proj = (2.0 * A / 47.0) * (two_vA / 2.0) + (p[i] / 2.0) * a1 + (q[i] / 2.0) * a2
    proj_norm_sq[i] = float(v_proj @ C @ v_proj)
    formula_norm_sq[i] = (2.0 / 47.0) * A * A + (13.0 * x * x - 10.0 * x * y + 13.0 * y * y) / 72.0
assert np.allclose(proj_norm_sq, formula_norm_sq)

eucl_sq = (twoA**2 + twoX**2 + twoY**2) / 4.0
perp_mask = (p == 0) & (q == 0)
non_perp_idx = np.where(~perp_mask)[0]
rank_with_nbit = int(np.linalg.matrix_rank(np.stack([twoA, twoX, twoY, n_bit], 1)))
rank_with_f_nbit = int(np.linalg.matrix_rank(np.stack([twoA, twoX, twoY, frame_nbit], 1)))

res = {
    "distinct_Axy": len(by_Axy),
    "fibers_with_multiple_nbit": fiber_multiplicity(n_bit),
    "fibers_with_multiple_frame_nbit": fiber_multiplicity(frame_nbit),
    "fibers_with_multiple_gsq": fiber_multiplicity(g_sq),
    "fibers_with_multiple_frame_gsq": fiber_multiplicity(frame_gsq),
    "fibers_with_multiple_ring_len": fiber_multiplicity(ring_len),
    "roots_equal_ring_across_4_latch": frame_ring_eq,
    "rank_Axy_nbit": rank_with_nbit,
    "rank_Axy_frame_nbit": rank_with_f_nbit,
    "Gram_2vA_2vx_2vy": G_basis_4x.tolist(),
    "eucl_sq_min": float(eucl_sq.min()),
    "eucl_sq_min_count": int((eucl_sq == eucl_sq.min()).sum()),
    "eucl_sq_max": float(eucl_sq.max()),
    "eucl_sq_max_roots": ROOTS[eucl_sq == eucl_sq.max()].tolist(),
    "gram_proj_min": float(proj_norm_sq.min()),
    "gram_proj_min_count": int((np.abs(proj_norm_sq - proj_norm_sq.min()) < 1e-12).sum()),
    "gram_proj_max": float(proj_norm_sq.max()),
    "gram_proj_max_roots": ROOTS[np.abs(proj_norm_sq - proj_norm_sq.max()) < 1e-12].tolist(),
    "perp_count": int(perp_mask.sum()),
    "perp_A_values": sorted(Counter((twoA[perp_mask] // 2).tolist()).items()),
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write(json.dumps(res, indent=2) + "\n")
print("L3 ok:", {k: res[k] for k in ["fibers_with_multiple_nbit", "fibers_with_multiple_frame_nbit", "rank_Axy_nbit", "Gram_2vA_2vx_2vy", "eucl_sq_min", "eucl_sq_max", "perp_count"]})
