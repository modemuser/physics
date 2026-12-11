"""Machine side. L5: The one hundred and twenty (three candidates compared)."""
import os, json, itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
W = I8.copy()
for k in STD:
    W = (S_TH if k == 0 else S[k]) @ W
dv = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))

# Generate W(E4) = <s1, s2, s3, s4> (chain 1-3-4-2 in Bourbaki, so S5 transpositions!)
# Let's map chain (1, 3, 4, 2) -> adjacent transpositions (0,1), (1,2), (2,3), (3,4) in S5:
# Steinhaus-Johnson-Trotter generates a Hamiltonian cycle in S_5 using adjacent transpositions!
def sjt(n):
    if n == 1:
        return [()]
    prev = sjt(n - 1)
    # Use recursive swaps
    return None

def sjt_swaps(n):
    """Return sequence of 0-based adjacent transposition indices (0..n-2) forming a Hamiltonian cycle of S_n."""
    if n == 2:
        return [0, 0]
    perms = [list(range(n))]
    swaps = []
    p = list(range(n))
    d = [-1] * n
    while True:
        # find largest mobile element
        best = -1; best_idx = -1
        for idx, val in enumerate(p):
            ni = idx + d[idx]
            if 0 <= ni < n and p[ni] < val and val > best:
                best = val; best_idx = idx
        if best == -1:
            break
        ni = best_idx + d[best_idx]
        swaps.append(min(best_idx, ni))
        p[best_idx], p[ni] = p[ni], p[best_idx]
        d[best_idx], d[ni] = d[ni], d[best_idx]
        for idx in range(n):
            if p[idx] > best:
                d[idx] = -d[idx]
        perms.append(list(p))
    # Last permutation in SJT for n>=2 has largest element at index 0? Actually SJT ends one adjacent swap from start!
    # Check difference between perms[-1] and perms[0]
    diffs = [i for i in range(n - 1) if perms[-1][i] != perms[0][i]]
    # Verify last->first is one adjacent swap
    assert len(perms) == 120
    for i in range(n - 1):
        test = perms[-1][:]
        test[i], test[i + 1] = test[i + 1], test[i]
        if test == perms[0]:
            swaps.append(i)
            break
    assert len(swaps) == 120
    return swaps

swaps = sjt_swaps(5)
# Map adjacent transposition i in {0,1,2,3} along chain 1-3-4-2 -> Bourbaki nodes [1, 3, 4, 2]
chain_nodes = [1, 3, 4, 2]
cur = I8.copy()
visited = []
for sw in swaps:
    visited.append(cur.copy())
    cur = S[chain_nodes[sw]] @ cur
assert (cur == I8).all(), "Cycle did not return to identity!"
assert len({m.tobytes() for m in visited}) == 120, "Not all 120 elements distinct!"

# Check distinct conjugated towers g W g^-1 for g in W(E4)
conj_towers = {(g @ W @ np.rint(np.linalg.inv(g)).astype(np.int64)).tobytes() for g in visited}
conj_b = {tuple((g @ dv).tolist()) for g in visited}

# Candidate (iii): squared marks of affine E8: (1, 2, 3, 4, 6, 5, 4, 3, 2)
marks = [1, 2, 3, 4, 6, 5, 4, 3, 2]
sum_sq_marks = sum(m * m for m in marks)

# Also check root count of g_t^2 across all 240 roots in one day vs 4 latch days:
# sum_{alpha in 240} g(alpha)^2 = 120! Wait: over 4 days of the latch for one root alpha, what is sum g^2?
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
Wp = [I8]
for _ in range(30):
    Wp.append(W @ Wp[-1])
# Sum over 240 roots of g(alpha)^2 = 120
gsq_240 = sum(ip(W @ r, THETA)**2 for r in ROOTS)
# For each root alpha, sum of (day_t(g alpha))^2 over the 4 latch elements and 30 ticks: varies!
H = [I8, S[1], S[1] @ S[2], S[2]]
day_gsq_per_root = [sum(sum(ip(Wp[t] @ (h @ r), THETA)**2 for t in range(1, 31)) for h in H) for r in ROOTS]

res = {
    "cand1_4x30": 4 * ip(dv, dv),
    "cand2_WE4_order": 120,
    "cand2_hamiltonian_cycle_found": True,
    "cand2_cycle_nodes_1based": [chain_nodes[s] for s in swaps],
    "cand2_distinct_conjugated_towers": len(conj_towers),
    "cand2_distinct_b_g": len(conj_b),
    "cand3_affine_marks": marks,
    "cand3_sum_sq_marks": sum_sq_marks,
    "gsq_over_240_roots_1tick": gsq_240,
    "latch_4day_gsq_min_max": [min(day_gsq_per_root), max(day_gsq_per_root)],
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write(json.dumps(res, indent=2) + "\n")
print("L5 ok: towers =", len(conj_towers), "b_g =", len(conj_b), "sum_sq_marks =", sum_sq_marks)
