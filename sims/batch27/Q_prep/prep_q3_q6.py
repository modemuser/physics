"""Verify Q3 (P3 vs colourlessness) and Q6 (gN word in W(E8)) and Q7 (256 orders in <-s0, s1..s7>)."""
import sys, json
from collections import Counter
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from physics.e8 import CARTAN, I8, S, THETA, ROOTS, INDEX as ROOT_IDX, inner, reflection, word, matrix_order
from physics.tick import STANDARD_ORDER, tick_matrix
from physics.labels import tick_frame_label, old_label

W_int = np.array(tick_matrix(), dtype=np.int64)
P3_30 = sum((2 if k % 3 == 0 else -1) * np.linalg.matrix_power(W_int, k) for k in range(30))
assert np.array_equal(P3_30 @ P3_30, 30 * P3_30)

# Q3 check: P3_30 @ r == 0 iff colour == '1' in tick_frame_label
col_vs_p3 = Counter()
for r in ROOTS:
    lbl = tick_frame_label(r)
    is_p3_zero = bool(np.all(P3_30 @ np.array(r, dtype=np.int64) == 0))
    col_vs_p3[(lbl.kind, lbl.colour, is_p3_zero)] += 1
print("Q3 (kind, colour, P3==0):", sorted(col_vs_p3.items()))
mism = [r for r in ROOTS if (tick_frame_label(r).colour == "1") != bool(np.all(P3_30 @ np.array(r, dtype=np.int64) == 0))]
print("Q3 mismatches colour=='1' vs P3==0:", len(mism))

# Q6 check: gN_matrix from sims/run1937/results.json
res = json.loads((Path(__file__).resolve().parents[3] / "sims/run1937/results.json").read_text())
print("run1937 keys:", list(res.keys())[:20])
gN = np.array(res["gN_matrix"], dtype=np.int64)
print("gN:\n", gN)
print("gN^T C gN == C?", np.array_equal(gN.T @ CARTAN @ gN, CARTAN))
print("det(gN):", round(np.linalg.det(gN)))
print("gN maps all ROOTS -> ROOTS?", all(tuple(int(x) for x in gN @ np.array(r)) in ROOT_IDX for r in ROOTS))

# Find simple-reflection word for gN using BFS/conjugation or dominant-chamber reduction
# A chamber vector rho_vec = [1]*8 has <v, a_k> = p_k. For simple-root coords, alpha is pos iff sum(alpha) > 0?
# Wait: Cartan pairing <v, e_k> = (v^T C)_k. Wait: simple reflections s_k on v (acting by S[k] @ v):
# We want w = s_{i_m}...s_{i_1} such that w @ gN = I8, meaning gN = (w)^{-1} = s_{i_1}...s_{i_m}!
# In Weyl chamber coordinates: omega_i = inv(C)_{:, i}; sum_i omega_i = rho (Cartan labels all +1).
# Under W, a Weyl group element M is uniquely determined by M @ rho!
# Wait: take weight vector v = inv(C) @ [1]*8? rho is half sum of pos roots: sum of positive roots * 1/2, or in simple coords, C @ rho_s = [1]*8, i.e. 2*rho_s is integer?
# Actually hub weight * ... let's check integer vector with strictly positive simple pairing: v = sum of positive roots!
pos_roots = [r for r in ROOTS if sum(r) > 0]
rho2 = np.sum(np.array(pos_roots, dtype=np.int64), axis=0)
# Wait: rho2 pairing with each simple root is (rho2 @ CARTAN)_k = 2! Wait let's check:
print("rho2 @ CARTAN:", rho2 @ CARTAN)
# Even better: greedily find k in 1..8 where (w @ v @ CARTAN)_k < 0 and apply S[k]! Wait: gN acts on simple-root vectors, so apply S[k] on LEFT to (gN) to send (gN @ rho2) back to rho2!
M = gN.copy()
v = M @ rho2
steps = []
for _ in range(200):
    pairings = v @ CARTAN
    neg_k = [k + 1 for k in range(8) if pairings[k] < 0]
    if not neg_k:
        break
    k = neg_k[0]
    v = S[k] @ v
    M = S[k] @ M
    steps.append(k)
print("After chamber reduction M == I8?", np.array_equal(M, I8), "word len:", len(steps), "gN = word(steps[::-1]):", steps[::-1])
print("Check word(steps[::-1]) == gN:", np.array_equal(word(steps[::-1]), gN))

# Also save gN word!
# And check Q7: can every acyclic orientation of the 8-node graph be reached by sink/source flips
# AND does replacing s_0 by -s_0 make all flips commute with theta and act via W(E8) fixing theta?
# Check S[0] @ theta and (-S[0]) @ theta:
print("S[0] @ THETA:", S[0] @ np.array(THETA), "-S[0] @ THETA:", -S[0] @ np.array(THETA))
print("For k=1..8, S[k] @ THETA == THETA?", [np.array_equal(S[k] @ np.array(THETA), THETA) for k in range(1, 9)])
