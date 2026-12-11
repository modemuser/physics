"""S2: TheLadderOfFour - label-free characterization of the 128 ladder roots and 52 other 4-orbit roots.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))

edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots:
                roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
W_inv = np.linalg.matrix_power(W, 29)
dayVec = np.zeros(8, dtype=np.int64)
cur = THETA.copy()
for _ in range(30):
    cur = W_inv @ cur
    dayVec += cur

C4 = S_TH @ S[8] @ S[7]
C4_2 = C4 @ C4
C4_3 = C4_2 @ C4
w6 = np.array([6,9,12,18,15,12,8,4], dtype=np.int64)
for r in ROOTS:
    assert ip(r, w6) == int(r[5])

# Classify all 240 roots by C4 orbit size and day-sum pattern
four_orbit_roots = []
two_orbit_roots = []
one_orbit_roots = []

ladder_fwd = [] # cyclic steps sorted == [-3, 1, 1, 1] and cyclic step +1,+1,+1,-3
ladder_rev = [] # cyclic steps sorted == [-1, -1, -1, 3]
other_4 = []

for r in ROOTS:
    imgs = [r, C4 @ r, C4_2 @ r, C4_3 @ r]
    if (imgs[1] == r).all():
        one_orbit_roots.append(r)
    elif (imgs[2] == r).all():
        two_orbit_roots.append(r)
    else:
        four_orbit_roots.append(r)
        f = [ip(v, dayVec) for v in imgs]
        diffs = [f[(i+1)%4] - f[i] for i in range(4)]
        sdiffs = sorted(diffs)
        if sdiffs == [-3, 1, 1, 1]:
            ladder_fwd.append((r, f, diffs))
        elif sdiffs == [-1, -1, -1, 3]:
            ladder_rev.append((r, f, diffs))
        else:
            other_4.append((r, f, diffs))

print(f"4-orbit: {len(four_orbit_roots)}, 2-orbit: {len(two_orbit_roots)}, 1-orbit: {len(one_orbit_roots)}")
print(f"ladder_fwd: {len(ladder_fwd)}, ladder_rev: {len(ladder_rev)}, other_4: {len(other_4)}")

# Check n_6 = r[5] characterization
odd_n6 = [r for r in ROOTS if int(r[5]) % 2 != 0]
print("Total roots with odd n_6:", len(odd_n6))
assert len(odd_n6) == 128
assert set(tuple(r) for r,_,_ in ladder_fwd + ladder_rev) == set(tuple(r) for r in odd_n6)
assert all(int(r[5]) in (1, -3) for r,_,_ in ladder_fwd)
assert all(int(r[5]) in (-1, 3) for r,_,_ in ladder_rev)
print("EXACT: 128 ladder roots == {r in rl : r[5] odd} == {r in rl : |<r, w6>| in {1, 3}}!")
print("  64 forward (+1,+1,+1,-3) == {r[5] in {1, -3}}, 64 reverse (-1,-1,-1,+3) == {r[5] in {-1, 3}}")

# Check characterization by products with alpha_7, alpha_8, theta
# Let p7 = <r, a7>, p8 = <r, a8>, pt = <r, theta>
sig_fwd = Counter((ip(r, I8[6]), ip(r, I8[7]), ip(r, THETA)) for r,_,_ in ladder_fwd)
sig_rev = Counter((ip(r, I8[6]), ip(r, I8[7]), ip(r, THETA)) for r,_,_ in ladder_rev)
sig_other4 = Counter((ip(r, I8[6]), ip(r, I8[7]), ip(r, THETA)) for r,_,_ in other_4)
sig_2 = Counter((ip(r, I8[6]), ip(r, I8[7]), ip(r, THETA)) for r in two_orbit_roots)
sig_1 = Counter((ip(r, I8[6]), ip(r, I8[7]), ip(r, THETA)) for r in one_orbit_roots)
print("A3 products (p7, p8, pt) for ladder_fwd:", dict(sig_fwd))
print("A3 products (p7, p8, pt) for ladder_rev:", dict(sig_rev))
print("A3 products (p7, p8, pt) for other_4:", dict(sig_other4))
print("A3 products (p7, p8, pt) for 2-orbit:", dict(sig_2))
print("A3 products (p7, p8, pt) for 1-orbit:", dict(sig_1))

# Also check (n_6, n_7, n_8) on each class
n678_fwd = Counter(tuple(int(x) for x in r[5:8]) for r,_,_ in ladder_fwd)
n678_rev = Counter(tuple(int(x) for x in r[5:8]) for r,_,_ in ladder_rev)
n678_other4 = Counter(tuple(int(x) for x in r[5:8]) for r,_,_ in other_4)
n678_2 = Counter(tuple(int(x) for x in r[5:8]) for r in two_orbit_roots)
n678_1 = Counter(tuple(int(x) for x in r[5:8]) for r in one_orbit_roots)
print("(n6,n7,n8) ladder_fwd:", dict(n678_fwd))
print("(n6,n7,n8) ladder_rev:", dict(n678_rev))
print("(n6,n7,n8) other_4:", dict(n678_other4))
print("(n6,n7,n8) 2-orbit:", dict(n678_2))
print("(n6,n7,n8) 1-orbit:", dict(n678_1))

# Examine the 52 other_4 roots' exact day-sum patterns and T, e2
other4_patterns = Counter()
for r, f, diffs in other_4:
    T = sum(f)
    e2 = sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4))
    sf = tuple(sorted(f))
    other4_patterns[(tuple(int(x) for x in r[5:8]), sf, T, e2)] += 1
print("\n52 other_4 roots (n6,n7,n8), sorted_f, T, e2:")
for k, v in sorted(other4_patterns.items()):
    print(f"  {k}: {v}")

# Verify exact T and e2 formulas on ladder_fwd and ladder_rev
for r, f, diffs in ladder_fwd:
    Fmin = min(f)
    assert sorted(f) == [Fmin, Fmin+1, Fmin+2, Fmin+3]
    T = sum(f)
    e2 = sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4))
    assert T == 4*Fmin + 6
    assert e2 == 6*Fmin*Fmin + 18*Fmin + 11
    assert e2 % 2 != 0
for r, f, diffs in ladder_rev:
    Fmin = min(f)
    assert sorted(f) == [Fmin, Fmin+1, Fmin+2, Fmin+3]
    T = sum(f)
    e2 = sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4))
    assert T == 4*Fmin + 6
    assert e2 == 6*Fmin*Fmin + 18*Fmin + 11
    assert e2 % 2 != 0
print("T = 4*F_min + 6 and e2 = 6*F_min^2 + 18*F_min + 11 (always odd) verified for all 128 ladder roots!")

# Check 2-orbit roots
two_patterns = Counter()
for r in two_orbit_roots:
    f = [ip(np.linalg.matrix_power(C4, i) @ r, dayVec) for i in range(4)]
    T = sum(f)
    e2 = sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4))
    two_patterns[(tuple(f), T, e2)] += 1
print("\n20 two-orbit roots patterns:", dict(two_patterns))

# Check all 256 orders: does the 128-root ladder (set of 4 values spaced by 1) hold in ALL 256?
def topo_sort_from_edge_bits(bits):
    tree_edges = [(a-1, b-1) for a, b in edges] + [(7, 8)]
    indeg = [0]*9
    dag = {i: [] for i in range(9)}
    for idx_e, (u, v) in enumerate(tree_edges):
        if (bits >> idx_e) & 1:
            dag[u].append(v); indeg[v] += 1
        else:
            dag[v].append(u); indeg[u] += 1
    q = [i for i in range(9) if indeg[i] == 0]
    order = []
    while q:
        q.sort()
        u = q.pop(0)
        order.append(u)
        for v in dag[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    return [0 if x == 8 else x + 1 for x in order]

ladder_256_ok = 0
other4_256_ladder = 0
for bits in range(256):
    W_o = word(topo_sort_from_edge_bits(bits))
    W_oi = np.linalg.matrix_power(W_o, 29)
    b_o = np.zeros(8, dtype=np.int64)
    cur = THETA.copy()
    for _ in range(30):
        cur = W_oi @ cur; b_o += cur
    ok = True
    for r, _, _ in ladder_fwd + ladder_rev:
        f = sorted([ip(np.linalg.matrix_power(C4, i) @ r, b_o) for i in range(4)])
        if [f[j+1]-f[j] for j in range(3)] != [1,1,1]:
            ok = False; break
    if ok: ladder_256_ok += 1
    for r, _, _ in other_4:
        f = sorted([ip(np.linalg.matrix_power(C4, i) @ r, b_o) for i in range(4)])
        if [f[j+1]-f[j] for j in range(3)] == [1,1,1]:
            other4_256_ladder += 1
print(f"\nOver 256 orders: 128 roots form sorted ladder [1,1,1] in {ladder_256_ok}/256 orders; other_4 ever forms [1,1,1]: {other4_256_ladder} instances")

res = {
    "orbit_counts": {"4": len(four_orbit_roots), "2": len(two_orbit_roots), "1": len(one_orbit_roots)},
    "four_orbit_split": {"ladder_fwd": len(ladder_fwd), "ladder_rev": len(ladder_rev), "other_4": len(other_4)},
    "ladder_256_ok": ladder_256_ok,
    "other4_256_ladder": other4_256_ladder
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S2 DONE")
