"""Batch 26 R1: One Table, Two Dictionaries."""
import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.getcwd())

import itertools
import json
import numpy as np

from physics import e8, tick, labels

C = e8.CARTAN
I8 = e8.I8

# WordG from HubLessConjugateToTick.lean (0-based node indices, foldl left-to-right:
# M * reflSimple k means first factor in list acts LAST on a column vector?
# Wait: wordMat wd = wd.foldl (fun M k => M * reflSimple k) 1
# So wd = [k0, k1, ...] -> reflSimple k0 * reflSimple k1 * ...
# Acting on v: reflSimple k0 * (reflSimple k1 * ... * v)
WORD_G = [
    3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6,
    7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0,
]

def word_mat_left_to_right(wd):
    M = I8.copy()
    for k in wd:
        M = M @ e8.S[k + 1]
    return M

gMat = word_mat_left_to_right(WORD_G)
gInvMat = word_mat_left_to_right(list(reversed(WORD_G)))
assert (gMat @ gInvMat == I8).all()

W = tick.tick_matrix(tick.STANDARD_ORDER)
b = np.array(tick.day_vector(tick.STANDARD_ORDER), dtype=np.int64)
H = e8.S[2] @ (e8.S[1] @ e8.S[3]) @ (e8.S[8] @ e8.S[7] @ e8.S[6] @ e8.S[5])
assert (gMat @ W @ gInvMat == H).all(), "gMat * W * gInvMat != H"

omega4 = np.array([10, 15, 20, 30, 24, 18, 12, 6], dtype=np.int64)
assert (gMat @ b == omega4).all(), f"gMat @ b = {gMat @ b}"

C4 = tick.turn_of_four()
C4_H = gMat @ C4 @ gInvMat          # C4 in the H-frame (omega4)
C4_A_pulled = gInvMat @ C4 @ gMat   # pullback

# Turning-5 d5 from TwoFivesR.lean
D5 = np.array([
    [-3, -6, -8, -10, -10, -6, -3, -1],
    [-3, -1, -3, -5, -5, -6, -3, -1],
    [2, -1, 2, 0, 0, -1, -3, -1],
    [2, 4, 2, 5, 5, 4, 2, -1],
    [2, 4, 7, 10, 10, 9, 7, 4],
], dtype=np.int64)

# Verify W cycles d5: W * d0 = d4, d4 -> d3 -> d2 -> d1 -> d0
for i, j in [(0, 4), (4, 3), (3, 2), (2, 1), (1, 0)]:
    assert (W @ D5[i] == D5[j]).all()

D5_in_B = np.array([gMat @ D5[i] for i in range(5)], dtype=np.int64)
for i, j in [(0, 4), (4, 3), (3, 2), (2, 1), (1, 0)]:
    assert (H @ D5_in_B[i] == D5_in_B[j]).all()

print("=== 1. Conjugation gMat ===")
print("gMat * dayVec =", (gMat @ b).tolist(), "(equals omega4)")
print("gInvMat * C4 * gMat order =", e8.matrix_order(C4_A_pulled))
print("gMat * C4 * gInvMat order =", e8.matrix_order(C4_H))
# What does C4_H do to omega4?
c4h_om = [int(np.linalg.matrix_power(C4_H, i) @ omega4 @ C @ omega4) for i in range(4)]
print("Gram row of C4_H^(-i) omega4:", [int(omega4 @ C @ (np.linalg.matrix_power(np.linalg.matrix_power(C4_H, 3), i) @ omega4)) for i in range(4)])
print("C4_H fixed roots:", sum(1 for r in e8.ROOTS if e8.act(C4_H, r) == r))
print("C4_A_pulled fixed roots:", sum(1 for r in e8.ROOTS if e8.act(C4_A_pulled, r) == r))

# What does C4_H do to Reading B's nodes 1..8?
for k in range(8):
    v = I8[k]
    img = C4_H @ v
    print(f"  C4_H(a_{k+1}) = {img.tolist()}")

print("\n=== 2. Ring of five in H-frame (gMat * d5) ===")
for i in range(5):
    print(f"  gMat * d5[{i}] = {D5_in_B[i].tolist()}  (<., omega4> = {e8.inner(D5_in_B[i], omega4)})")
# Differences:
print("  Simple-like differences (gMat*d5[i] - gMat*d5[(i+1)%5])/5:")
for i in range(5):
    diff = (D5_in_B[i] - D5_in_B[(i + 1) % 5]) // 5
    print(f"    diff {i}->{(i+1)%5}: {diff.tolist()}, in ROOTS? {tuple(diff) in e8.INDEX}")

# Check ReadingA T4_A
eTurn = [
    np.array([1, 0, 1, 1, 1, 1, 0, 0], dtype=np.int64),
    np.array([0, 1, 1, 1, 1, 0, 0, 0], dtype=np.int64),
    np.array([-1, -2, -3, -4, -4, -3, -2, -1], dtype=np.int64),
]
T4_A = e8.reflection(eTurn[2]) @ e8.reflection(eTurn[1]) @ e8.reflection(eTurn[0])
T4_A_H = gMat @ T4_A @ gInvMat
print("\nT4_A in H-frame fixes omega4?", (T4_A_H @ omega4 == omega4).all())
print("gMat * eTurn roots:")
for i, v in enumerate(eTurn):
    print(f"  gMat * eTurn[{i}] = {(gMat @ v).tolist()}")

# 3. 256 orders with inducedC3
def induced_c3(order):
    sub = [k for k in order if k in (7, 8, 0)]
    return e8.word(sub)

orders = tick.all_orders()
assert len(orders) == 256

R3_f_kept = set()
class_multisets = set()
W_keeps_RB_gen = set()
W_keeps_RB_Y = set()
C4_keeps_RA_Y_std = 0
C4_keeps_RA_T3_std = 0
C4_keeps_RA_tl_std = 0
W_keeps_RB_gen_std = 0
W_keeps_RB_Y_std = 0

old_labs = {r: labels.old_label(r) for r in e8.ROOTS}
tf_labs = {r: labels.tick_frame_label(r) for r in e8.ROOTS}

for r in e8.ROOTS:
    r_c4 = e8.act(C4, r)
    if tf_labs[r_c4].Y == tf_labs[r].Y:
        C4_keeps_RA_Y_std += 1
    if tf_labs[r_c4].T3 == tf_labs[r].T3:
        C4_keeps_RA_T3_std += 1
    if tf_labs[r_c4].generation == tf_labs[r].generation:
        C4_keeps_RA_tl_std += 1
    r_w = e8.act(W, r)
    if old_labs[r_w].generation == old_labs[r].generation:
        W_keeps_RB_gen_std += 1
    if old_labs[r_w].Y == old_labs[r].Y:
        W_keeps_RB_Y_std += 1

print("\n=== 3. Standard order preservation counts ===")
print(f"  C4 keeps RA Y: {C4_keeps_RA_Y_std}/240, T3: {C4_keeps_RA_T3_std}/240, tl: {C4_keeps_RA_tl_std}/240")
print(f"  W  keeps RB gen: {W_keeps_RB_gen_std}/240, Y: {W_keeps_RB_Y_std}/240")

for ord_ in orders:
    ind = induced_c3(ord_)
    bv = tick.day_vector(ord_)
    kept = sum(1 for r in e8.ROOTS if e8.inner(e8.act(ind, r), bv) == e8.inner(r, bv))
    R3_f_kept.add(kept)
    cls_counts = tuple(sorted((k, v) for k, v in
        {c: sum(1 for r in e8.ROOTS if tick.counts(r, ord_) == c)
         for c in set(tick.counts(r, ord_) for r in e8.ROOTS)}.items()))
    class_multisets.add(cls_counts)
    W_o = tick.tick_matrix(ord_)
    W_keeps_RB_gen.add(sum(1 for r in e8.ROOTS if old_labs[e8.act(W_o, r)].generation == old_labs[r].generation))
    W_keeps_RB_Y.add(sum(1 for r in e8.ROOTS if old_labs[e8.act(W_o, r)].Y == old_labs[r].Y))

print("\n=== 4. Across all 256 orders (with inducedC3 and own b_ord) ===")
print("  |{r : F_ord(ind_ord r) = F_ord(r)}| values:", sorted(R3_f_kept))
print("  CRY-1509 (E,Q) class tables across 256 orders:", len(class_multisets), "distinct")
for c in class_multisets:
    print("   ", c)
print("  |{r : gen_RB(W_ord r) = gen_RB(r)}| values:", sorted(W_keeps_RB_gen))
print("  |{r : Y_RB(W_ord r) = Y_RB(r)}| values:", sorted(W_keeps_RB_Y))
