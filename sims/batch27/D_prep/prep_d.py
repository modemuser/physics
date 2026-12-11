import sys
sys.path.insert(0, ".")
from physics import e8, tick, labels
from collections import Counter
import numpy as np

W = np.array(tick.tick_matrix(), dtype=int)
C = np.array(e8.CARTAN, dtype=int)
Wt = [np.linalg.matrix_power(W, t) for t in range(30)]
R = np.array(e8.ROOTS, dtype=int)  # (240, 8)
b_day = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=int)
th = np.array(e8.THETA, dtype=int)
WR = np.array([R @ wt.T for wt in Wt], dtype=int)

# D3: covectors of T3, colour, places vs b_day!
# Wait: tick_frame_label uses c5 (5 places), T3 = (y_4 - y_5)/2 in 1..5 (i.e. indices 3,4 in 0..4),
# colour = (w_1, w_2, w_3) with sum 0 on y_1, y_2, y_3.
# And b_day has inner(b_day, c) == f, whereas in W: P1 + P2 + P3 + P5 = I, and C_tick_frame_dirs lie in P2+P3+P5 (= b_day^\perp)!
# Let's verify in Python that y5 (all 5), T3, colour weights (all 3), and places are orthogonal to b_day in E8!
# Look at ClassesInTheTicksFrame:
# y5_i = <r, cov_i> where cov_i are the rows from LabelsCarried / ClassesInTheTicksFrame!
# Let's check exact c5 vectors:
cs5 = np.array([
    [-1,  1,  4, -2, -3,  2,  2, -3],
    [-1,  1, -1, -2,  2,  2, -3,  2],
    [ 4,  1, -1, -2,  2, -3,  2,  2],
    [-1,  1, -1,  3, -3,  2, -3,  2],
    [-1, -4, -1,  3,  2, -3,  2, -3],
], dtype=int)
for idx in range(5):
    print(f"D3 <b_day, cs5[{idx}]> =", int(b_day @ C @ cs5[idx]))

# D4: W roots
w_roots = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == 'W']
print("D4 tick_frame_label == W:", w_roots)
for wr in w_roots:
    wr_arr = np.array(wr, dtype=int)
    pairs = []
    for i, a in enumerate(e8.ROOTS):
        for j, b in enumerate(e8.ROOTS):
            if np.array_equal(np.array(a) + np.array(b), wr_arr):
                pairs.append((i, j, labels.tick_frame_label(a).kind, labels.tick_frame_label(b).kind))
    print(f"WR {wr} decompositions: {len(pairs)}")
    by_ch = {}
    for i, j, la, lb in pairs:
        a_bits = WR[:, i, :] @ C @ th
        b_bits = WR[:, j, :] @ C @ th
        only_a = int(((a_bits != 0) & (b_bits == 0)).sum())
        only_b = int(((a_bits == 0) & (b_bits != 0)).sum())
        both = int(((a_bits != 0) & (b_bits != 0)).sum())
        neither = int(((a_bits == 0) & (b_bits == 0)).sum())
        ch = (la, lb)
        by_ch.setdefault(ch, set()).add((only_a, only_b, both, neither))
    for ch, stats in sorted(by_ch.items()):
        print("  ch:", ch, "-> (only_a, only_b, both, neither):", stats)

# D5: 10 straight movers (|f| == 6)
ten_sm = [r for r in e8.ROOTS if abs(int(np.array(r) @ C @ b_day)) == 6]
print("D5 10 straight movers count:", len(ten_sm))
for r in ten_sm[:3]:
    bits_r = (WR[:, e8.ROOTS.index(r), :] @ C @ th).tolist()
    bits_nr = (WR[:, e8.ROOTS.index(tuple(-np.array(r))), :] @ C @ th).tolist()
    joint = list(zip(bits_r, bits_nr))
    print("  r=", r, "f=", sum(bits_r), "counts=", Counter(bits_r), "joint(r,-r)=", Counter(joint))
