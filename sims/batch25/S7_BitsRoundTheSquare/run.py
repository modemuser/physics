"""S7: BitsRoundTheSquare - bit sequences across C4^k alpha.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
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
            if q not in roots: roots.add(q); new.append(q)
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
Wp = [np.linalg.matrix_power(W, t) for t in range(1, 31)] # W^1..W^30
C4 = S_TH @ S[8] @ S[7]

def bitseq(v):
    return np.array([ip(Wt @ v, THETA) for Wt in Wp], dtype=np.int64)

# Bit sequences of the A3 simple roots: alpha_7, alpha_8, -theta
b7 = bitseq(I8[6])
b8 = bitseq(I8[7])
b0 = bitseq(-THETA)
print("sum(b7), sum(b8), sum(b0):", int(b7.sum()), int(b8.sum()), int(b0.sum()))
print("b7:", b7.tolist())
print("b8:", b8.tolist())
print("b0:", b0.tolist())

# Express C4 v - v in basis (alpha_7, alpha_8, -theta):
# Notice for any v:
# s7(v) = v - <v, a7> a7
# s8 s7(v) = v - <v, a7> a7 - <s7 v, a8> a8
# s_th s8 s7(v) = v - <v, a7> a7 - <s7 v, a8> a8 - <s8 s7 v, -theta> (-theta)
# Let's check exact coefficients!
for r in ROOTS[:10]:
    p7 = ip(r, I8[6])
    v1 = S[7] @ r
    p8 = ip(v1, I8[7])
    v2 = S[8] @ v1
    p0 = ip(v2, -THETA)
    diff = C4 @ r - r
    assert (diff == -p7 * I8[6] - p8 * I8[7] - p0 * (-THETA)).all()
    assert (bitseq(C4 @ r) - bitseq(r) == -p7 * b7 - p8 * b8 - p0 * b0).all()
print("Verified bitseq(C4 r) - bitseq(r) == -p7*b7 - p8*(p8+p7)*... exact linear combo of (b7, b8, b0)!")

# Check the 12 roots with constant 4-sum sum_{k=0}^3 bit(C4^k alpha, t)
const_4sum = []
for r in ROOTS:
    s4 = sum(bitseq(np.linalg.matrix_power(C4, k) @ r) for k in range(4))
    if len(set(s4.tolist())) == 1:
        const_4sum.append((r, int(s4[0])))
print("Roots with constant 4-sum across t=1..30:", len(const_4sum))
# Check if these 12 roots are the 12 A3 roots!
a3_roots = {tuple(I8[6]), tuple(I8[7]), tuple(-THETA)}
fr = list(a3_roots)
while fr:
    new = []
    for r in fr:
        for g in (S[7], S[8], S_TH):
            q = tuple(g @ np.array(r))
            if q not in a3_roots: a3_roots.add(q); new.append(q)
    fr = new
assert {tuple(r) for r, _ in const_4sum} == a3_roots
assert all(val == 0 for _, val in const_4sum)
print("EXACT: the 12 roots with constant 4-sum are the 12 A3 carrier roots (constant sum = 0 at every tick)!")
# Why? Because sum_{k=0}^3 C4^k r == 0 for every r in span(A3) (no +1 eigenspace inside A3!),
# and by linearity bitseq(sum C4^k r) = 0 at every tick!

# On matter roots (n_6 in {1, -3}): examine bitseq(C4 r) - bitseq(r) and where the +1 / -3 sits!
copy_pats = {(1,0,0): 1, (1,1,0): 2, (1,1,1): 3, (-3,-2,-1): 4}
matter = [r for r in ROOTS if tuple(int(x) for x in r[5:8]) in copy_pats]
print("\nMatter roots bit differences across C4 step (64 roots, 16 per copy):")
diff_patterns_by_copy = {1: Counter(), 2: Counter(), 3: Counter(), 4: Counter()}
for r in matter:
    cp = copy_pats[tuple(int(x) for x in r[5:8])]
    d = bitseq(C4 @ r) - bitseq(r)
    diff_patterns_by_copy[cp][tuple(d.tolist())] += 1
for cp in (1,2,3,4):
    print(f"  copy {cp}: {len(diff_patterns_by_copy[cp])} distinct diff sequence(s), sum={sum(list(diff_patterns_by_copy[cp].keys())[0])}, nonzeros={[(t+1, v) for t, v in enumerate(list(diff_patterns_by_copy[cp].keys())[0]) if v != 0]}")

# Also check cyclic shifts between bitseq(C4^k r) (run 1914's 46)
shift_cnt = 0
for r in ROOTS:
    seqs = [bitseq(np.linalg.matrix_power(C4, k) @ r).tolist() for k in range(4)]
    if len(set(tuple(s) for s in seqs)) == 1:
        continue
    # check if seqs[(k+1)%4] is a cyclic shift of seqs[k] for some k or all k
    ok_all = True
    for k in range(4):
        s0, s1 = seqs[k], seqs[(k+1)%4]
        if not any(s0[t:] + s0[:t] == s1 for t in range(30)):
            ok_all = False; break
    if ok_all:
        shift_cnt += 1
print("\nRoots where bitseq(C4^{k+1} r) is a cyclic shift of bitseq(C4^k r) for all k (distinct):", shift_cnt)

# Check pairwise cyclic shifts too (like run 1914: 46)
pair_shift_cnt = 0
for r in ROOTS:
    seqs = [bitseq(np.linalg.matrix_power(C4, k) @ r).tolist() for k in range(4)]
    if len(set(tuple(s) for s in seqs)) == 1: continue
    s0, s1 = seqs[0], seqs[1]
    if any(s0[t:] + s0[:t] == s1 for t in range(30)):
        pair_shift_cnt += 1
print("Roots where bitseq(C4 r) is a cyclic shift of bitseq(r) (non-fixed):", pair_shift_cnt)

res = {
    "b7": b7.tolist(), "b8": b8.tolist(), "b0": b0.tolist(),
    "const_4sum_count": len(const_4sum),
    "cyclic_shift_all4": shift_cnt,
    "cyclic_shift_0to1": pair_shift_cnt
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S7 DONE")
