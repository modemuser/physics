"""Machine side. L2: The latch turns in four (E8 only; all 256 orientations verified)."""
import os, json
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)

def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)

S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k].tolist()) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple((S[k] @ np.array(r, dtype=np.int64)).tolist())
            if q not in roots:
                roots.add(q)
                new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
assert len(ROOTS) == 240
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))

def word(order):
    M = I8.copy()
    for k in order:
        M = (S_TH if k == 0 else S[k]) @ M
    return M

def mord(M, cap=100):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all():
            return n
        X = M @ X
    return None

def day_vec(W):
    """Forward day vector dayVec such that sum_{t=1}^{30} <W^t alpha, theta> = <alpha, dayVec>."""
    Wp = [I8]
    for _ in range(30):
        Wp.append(W @ Wp[-1])
    f = np.array([sum(int((Wp[t] @ I8[k]) @ C @ THETA) for t in range(1, 31)) for k in range(8)], dtype=np.int64)
    return np.rint(np.linalg.inv(C) @ f).astype(np.int64)

STD = [4, 2, 3, 5, 1, 6, 7, 8, 0]
W = word(STD)
dv = day_vec(W)
assert (dv == np.array([3, 6, 8, 15, 10, 6, 3, 1])).all()

a1, a2 = I8[0], I8[1]
S1, S2 = S[1], S[2]
H = [I8, S1, S1 @ S2, S2]
b_list = [h @ dv for h in H]
G4 = np.array([[ip(u, v) for v in b_list] for u in b_list], dtype=np.int64)
c1, c2 = ip(a1, dv), ip(a2, dv)

# Verify 256 acyclic orientations of affine E8 tree
aff = [(0,8),(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
ori_rows = []
ori_summary = Counter()
for mask in range(256):
    before = {k: [] for k in range(9)}
    for bit, (u, v) in enumerate(aff):
        if (mask >> bit) & 1:
            before[v].append(u)
        else:
            before[u].append(v)
    order = []
    left = set(range(9))
    while left:
        for k in sorted(left):
            if all(w not in left for w in before[k]):
                order.append(k)
                left.remove(k)
                break
    Wm = word(order)
    om = mord(Wm)
    dvm = day_vec(Wm)
    d1, d2 = ip(a1, dvm), ip(a2, dvm)
    Gm = np.array([[ip(h @ dvm, g @ dvm) for g in H] for h in H], dtype=np.int64)
    Fm = np.array([[ip(h @ a, dvm) for h in H] for a in ROOTS], dtype=np.int64)
    rk = int(np.linalg.matrix_rank(Fm))
    eq4 = int((Fm.max(1) == Fm.min(1)).sum())
    ori_summary[(om, ip(dvm, dvm), d1, d2, rk, eq4)] += 1
    ori_rows.append({"mask": mask, "order": order, "dayVec": dvm.tolist(), "c1": d1, "c2": d2})

# Frame formulas on standard W
F4 = np.array([[ip(h @ a, dv) for h in H] for a in ROOTS], dtype=np.int64)
p = ROOTS @ C @ a1
q = ROOTS @ C @ a2
twoA = 2 * F4[:, 0] - (p * c1 + q * c2)
twoX = p * c1 + q * c2
twoY = q * c2 - p * c1
distinct_triples = len({(int(twoA[i]), int(twoX[i]), int(twoY[i])) for i in range(240)})
perp_mask = (p == 0) & (q == 0)

res = {
    "dayVec": dv.tolist(),
    "c1": c1,
    "c2": c2,
    "Gram": G4.tolist(),
    "rank_F4": int(np.linalg.matrix_rank(F4)),
    "distinct_Axy": distinct_triples,
    "perp_count": int(perp_mask.sum()),
    "orientations_total": 256,
    "orientations_summary": {str(k): v for k, v in ori_summary.items()},
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "orientations_256.json"), "w") as f:
    json.dump(ori_rows, f)

out_lines = [
    f"dayVec = {dv.tolist()}, <dayVec,dayVec> = {ip(dv, dv)}, c1 = {c1}, c2 = {c2}",
    f"Gram = {G4.tolist()}",
    f"rank = {res['rank_F4']}, distinct (A,x,y) = {distinct_triples}, perp = {res['perp_count']}",
    f"256 orientations summary (order, <b,b>, c1, c2, rank, eq4): {dict(ori_summary)}",
]
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(out_lines) + "\n")
print("\n".join(out_lines))
