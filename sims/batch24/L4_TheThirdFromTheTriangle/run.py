"""Machine side. L4: The third from the triangle (E3 = A2 x A1, cosets of latch, orbit ranks)."""
import os, json
from collections import Counter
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
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
dv = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))

def group(gens):
    G = {I8.tobytes(): I8}
    fr = [I8]
    while fr:
        new = []
        for g in fr:
            for s in gens:
                h = s @ g
                if h.tobytes() not in G:
                    G[h.tobytes()] = h; new.append(h)
        fr = new
    return list(G.values())

H = [I8, S[1], S[1] @ S[2], S[2]]  # W(E2) = {1, s1, s1 s2, s2}
G3 = group([S[1], S[2], S[3]])
assert len(G3) == 12

# Right cosets H g vs Left cosets g H
rcos, used = [], set()
for g in G3:
    if g.tobytes() in used: continue
    cs = [h @ g for h in H]
    rcos.append(cs); used |= {c.tobytes() for c in cs}
lcos, used_l = [], set()
for g in G3:
    if g.tobytes() in used_l: continue
    cs = [g @ h for h in H]
    lcos.append(cs); used_l |= {c.tobytes() for c in cs}

# A2 rotation r = s1 s3 (order 3)
R3 = S[1] @ S[3]
assert (np.linalg.matrix_power(R3, 3) == I8).all()
rcos_explicit = [[h @ I8 for h in H], [h @ R3 for h in H], [h @ (R3 @ R3) for h in H]]
rcos_bytes = [{m.tobytes() for m in cs} for cs in rcos_explicit]
assert len(set().union(*rcos_bytes)) == 12
# Left cosets under R3^k:
lcos_explicit = [[I8 @ h for h in H], [R3 @ h for h in H], [(R3 @ R3) @ h for h in H]]
lcos_bytes = [{m.tobytes() for m in cs} for cs in lcos_explicit]
assert len(set().union(*lcos_bytes)) == 12

# Check what is common across the 3 frames (right cosets H * R3^k: f(h R3^k alpha))
Fc_right = [np.array([[ip(c @ a, dv) for c in cs] for a in ROOTS], dtype=np.int64) for cs in rcos_explicit]
Fc_left = [np.array([[ip(c @ a, dv) for c in cs] for a in ROOTS], dtype=np.int64) for cs in lcos_explicit]
F12_r = np.concatenate(Fc_right, 1)
F12_l = np.concatenate(Fc_left, 1)

# Check common quantities across the 3 right-coset frames:
# In right coset H * R3^k: A_k depends on alpha -> R3^k alpha, wait: S[2] commutes with R3!
# So <R3^k alpha, a2> = <alpha, a2> = q is IDENTICAL across all 3 frames!
# Let's check (x + y) = q c2 across all 3 right-coset frames:
xy_sum_r = [m[:, 0] - m[:, 3] for m in Fc_right]  # f(1 g a) - f(s2 g a) = q(g a) * c2!
same_q_r = bool((xy_sum_r[0] == xy_sum_r[1]).all() and (xy_sum_r[1] == xy_sum_r[2]).all())
# What about left cosets R3^k * H: average A across the 4 elements, or difference?
# Wait: for left cosets, g_k = R3^k, so f(R3^k h alpha) = <h alpha, R3^{-k} dv>.
# Notice R3^{-1} dv = dv - ...
# Orbit of dv under W(E_n) for n=1..8
orb_stats = {}
for n in range(1, 9):
    seen = {tuple(dv.tolist())}
    fr = [dv]
    while fr:
        new = []
        for v in fr:
            for k in range(1, n + 1):
                w = S[k] @ v
                tw = tuple(w.tolist())
                if tw not in seen:
                    seen.add(tw); new.append(w)
        fr = new
    arr = np.array(list(seen), dtype=np.int64)
    orb_stats[n] = {"size": len(seen), "rank": int(np.linalg.matrix_rank(arr))}

res = {
    "W_E3_order": len(G3),
    "right_cosets_by_R3": len(rcos_bytes),
    "left_cosets_by_R3": len(lcos_bytes),
    "R3_fixes_a2": bool((R3 @ I8[1] == I8[1]).all()),
    "right_coset_ranks": [int(np.linalg.matrix_rank(m)) for m in Fc_right],
    "right_coset_rank12": int(np.linalg.matrix_rank(F12_r)),
    "right_coset_distinct_12tuples": len({tuple(r.tolist()) for r in F12_r}),
    "right_coset_common_q_c2": same_q_r,
    "left_coset_ranks": [int(np.linalg.matrix_rank(m)) for m in Fc_left],
    "left_coset_rank12": int(np.linalg.matrix_rank(F12_l)),
    "left_coset_distinct_12tuples": len({tuple(r.tolist()) for r in F12_l}),
    "orbit_dv_W_En": orb_stats,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write(json.dumps(res, indent=2) + "\n")
print("L4 ok:", {k: res[k] for k in ["right_coset_rank12", "left_coset_rank12", "right_coset_common_q_c2", "orbit_dv_W_En"]})
