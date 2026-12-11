"""Check exact S_e, S_o, S_mod3, t0, and gN constants for Lean files Q1..Q7."""
import sys, json
from pathlib import Path
from collections import Counter
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from physics.e8 import CARTAN, I8, S, THETA, ROOTS, INDEX, inner, word
from physics.tick import STANDARD_ORDER, tick_matrix, bits, DAY
from physics.labels import tick_frame_label, old_label, CS5

W_int = np.array(tick_matrix(), dtype=np.int64)
th = np.array(THETA, dtype=np.int64)

# Verify Q1 formulas: S_e = sum_{k=0..14} bit r (2k), S_o = sum_{k=0..14} bit r (2k+1)
# Check dual vectors for S_e and S_o!
Se_dual = sum(np.linalg.matrix_power(W_int, 2*k).T @ CARTAN @ th for k in range(15))
So_dual = sum(np.linalg.matrix_power(W_int, 2*k+1).T @ CARTAN @ th for k in range(15))
print("Se_dual:", Se_dual.tolist())
print("So_dual:", So_dual.tolist())
print("Se_dual + So_dual:", (Se_dual + So_dual).tolist())

ok_q1 = 0
for r in ROOTS:
    rv = np.array(r, dtype=np.int64)
    Se = int(Se_dual @ rv)
    So = int(So_dual @ rv)
    lbl = tick_frame_label(r)
    # 6*Y = -(Se + So), 30*T3 = (Se - So), 15*Q = -(2*Se + 3*So)
    if (-(Se + So) == int(6 * lbl.Y) and
        (Se - So) == int(30 * lbl.T3) and
        -(2 * Se + 3 * So) == int(15 * lbl.charge)):
        ok_q1 += 1
print("Q1 exact across all 240:", ok_q1)

# Q2: s_mod3 = (S_0, S_1, S_2) where S_m = sum_{j=0..9} bit r (3j + m)
Sm_duals = [sum(np.linalg.matrix_power(W_int, 3*j + m).T @ CARTAN @ th for j in range(10)) for m in range(3)]
for m in range(3):
    print(f"S_{m}_dual:", Sm_duals[m].tolist())
by_kind = {}
for r in ROOTS:
    rv = np.array(r, dtype=np.int64)
    tup = tuple(int(Sm_duals[m] @ rv) for m in range(3))
    lbl = tick_frame_label(r)
    by_kind.setdefault(lbl.kind, set()).add((lbl.colour, tup))
for k, v in sorted(by_kind.items()):
    print(f"Q2 {k:14s}: {sorted(v)}")

# Q4/Q5: size-2 roots: which t0 in 0..29 and sgn in {+1, -1} give W^t0 r == sgn * theta?
#Wait: bit r t0 = <W^t0 r, theta> = sgn * <theta, theta> = sgn * 2! Wait: or W^{-t0} r = sgn * theta vs W^{t0} r = sgn * theta?
size2 = []
for idx, r in enumerate(ROOTS):
    bs = bits(r)
    twos = [(t, bs[t]) for t in range(30) if abs(bs[t]) == 2]
    if twos:
        assert len(twos) == 1
        t0, val = twos[0]
        sgn = val // 2
        Wt0_r = tuple(int(x) for x in (np.linalg.matrix_power(W_int, t0) @ np.array(r)))
        assert Wt0_r == tuple(sgn * x for x in THETA), f"Failed at t0={t0}, Wt0_r={Wt0_r}"
        size2.append((idx, t0, sgn, tick_frame_label(r).kind))
print("Q4/Q5 size2 count:", len(size2), "distinct (t0, sgn):", len(set((t0, sgn) for _, t0, sgn, _ in size2)),
      "distinct t0:", len(set(t0 for _, t0, _, _ in size2)))
kind_t0 = Counter((k, t0 % 6) for _, t0, _, k in size2)
print("Q4/Q5 by (kind, t0%6):", sorted(kind_t0.items()))
# Which tick is W^t0(r) = ±theta? Wait: t0 = 0 is r = ±theta = W_boson? Wait what is bits(theta)?
print("theta tick_frame_label:", tick_frame_label(THETA))
