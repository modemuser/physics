"""Machine side. L6: Whose latch (one fixed latch vs per-chi perpendicular root)."""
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
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
W = I8.copy()
for k in STD:
    W = (S_TH if k == 0 else S[k]) @ W
dv = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

GR = ROOTS @ C @ ROOTS.T
perp_counts = [int((GR[i] == 0).sum()) for i in range(240)]
assert set(perp_counts) == {126}

# Test whether tower W singles out a unique perpendicular root (or pair +-beta) for each chi
f_vals = ROOTS @ C @ dv
w_chi = ROOTS @ W.T
w_ip = (w_chi @ C @ ROOTS.T)  # <W chi_i, beta_j>

tie_stats = {
    "max_abs_f": [],
    "max_abs_Wchi_beta": [],
    "max_abs_Wchi_beta_and_f": [],
    "in_same_W_ring_and_perp": [],
}
# Rings
IDX = {tuple(r.tolist()): i for i, r in enumerate(ROOTS)}
ring_id = np.zeros(240, dtype=np.int64)
rid = 0
for i in range(240):
    if ring_id[i] != 0: continue
    rid += 1
    cur = ROOTS[i].copy()
    while True:
        j = IDX[tuple(cur.tolist())]
        ring_id[j] = rid
        cur = W @ cur
        if (cur == ROOTS[i]).all(): break

for i in range(240):
    perp_j = np.where(GR[i] == 0)[0]
    abs_f = np.abs(f_vals[perp_j])
    tie_stats["max_abs_f"].append(int((abs_f == abs_f.max()).sum()))
    abs_w = np.abs(w_ip[i, perp_j])
    tie_stats["max_abs_Wchi_beta"].append(int((abs_w == abs_w.max()).sum()))
    pairs_score = [(int(abs_w[k]), int(abs_f[k])) for k in range(len(perp_j))]
    mx = max(pairs_score)
    tie_stats["max_abs_Wchi_beta_and_f"].append(sum(1 for sc in pairs_score if sc == mx))
    same_ring = [j for j in perp_j if ring_id[j] == ring_id[i]]
    tie_stats["in_same_W_ring_and_perp"].append(len(same_ring))

res = {
    "fixed_latch_choices": 0,
    "perp_candidates_per_chi": 126,
    "perp_pairs_per_chi": 63,
    "tie_counts_summary": {k: dict(sorted(Counter(v).items())) for k, v in tie_stats.items()},
    "unique_by_max_abs_Wchi_beta_count": sum(1 for c in tie_stats["max_abs_Wchi_beta"] if c == 2),
    "unique_pair_by_Wchi_and_f_count": sum(1 for c in tie_stats["max_abs_Wchi_beta_and_f"] if c == 2),
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write(json.dumps(res, indent=2) + "\n")
print("L6 ok:", res)
