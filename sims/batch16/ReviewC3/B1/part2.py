#!/usr/bin/env python3
"""B1 part2: check q!=0 dispersion for N_swap = 1, 2, 3, 4 (all-or-nothing m=pi/2)
and compare with dilute rare meetings (e.g. swap once per k days vs small m_eff)."""
import sys, json, collections
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
seen = set(); rings = []
for i in range(N):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

S8, Rev, X16 = LB.S8, LB.Rev, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def Wlag_1tick(g_val, q, m):
    k = g_val * np.asarray(q, float)
    return Mm(m) @ np.block([[Uh(k, Lq), np.zeros((8, 8))], [np.zeros((8, 8)), S8 @ Uh(k, Rq) @ S8]])

def day_op(seq, gseq, q):
    Wday = np.eye(16, dtype=complex)
    for t in range(len(seq)):
        Wday = Wlag_1tick(gseq[t], q, np.pi/2.0 if seq[t] else 0.0) @ Wday
    return Wday

# Check mass shells (omega(q) - omega(0)) / q^2 for N_swap = 1, 2, 3, 4 on Q ring (gseq from ring 6) and zero-gain g=0!
g_Q = [int(GAIN[i]) for i in rings[6]]
g_L = [int(GAIN[rings[18][t%10]]) for t in range(30)]
g_e = [int(GAIN[rings[8][t%5]]) for t in range(30)]

print("=== Mass shell test for N_swap = 1, 2, 3, 4, 6 (with gains vs g=0) ===")
for name, seq, gseq in [
    ("N=1 (t=0) g_Q", [1]+[0]*29, g_Q),
    ("N=2 (t=0,15) g_Q", [1 if t in (0,15) else 0 for t in range(30)], g_Q),
    ("N=3 (t=0,10,20) g_L", [1 if t%10==0 else 0 for t in range(30)], g_L),
    ("N=4 (t=0,7,15,22) g_Q", [1 if t in (0,7,15,22) else 0 for t in range(30)], g_Q),
    ("N=6 (t%5==0) g_Q", [1 if t%5==0 else 0 for t in range(30)], g_Q),
    ("N=6 (t%5==0) g_e", [1 if t%5==0 else 0 for t in range(30)], g_e),
    ("N=3 (t=0,10,20) g=1", [1 if t%10==0 else 0 for t in range(30)], [1]*30),
]:
    W0 = day_op(seq, gseq, [0,0,0])
    Wx1 = day_op(seq, gseq, [0.01,0,0])
    Wx2 = day_op(seq, gseq, [0.02,0,0])
    Wd1 = day_op(seq, gseq, [0.01/np.sqrt(3)]*3)
    a0 = np.sort(np.angle(np.linalg.eigvals(W0)))
    ax1 = np.sort(np.angle(np.linalg.eigvals(Wx1)))
    ax2 = np.sort(np.angle(np.linalg.eigvals(Wx2)))
    ad1 = np.sort(np.angle(np.linalg.eigvals(Wd1)))
    # Check scaling ratio of |ax2 - a0| / |ax1 - a0|
    diffs1 = np.sort(np.abs(ax1 - a0))
    diffs2 = np.sort(np.abs(ax2 - a0))
    ratios = [round(float(d2/d1), 3) if d1 > 1e-10 else 0.0 for d1, d2 in zip(diffs1, diffs2)]
    print(f"  {name:22s}: a0_uniq={sorted(set(round(float(x),4) for x in a0))} | max_d(qx=0.01)={max(diffs1):.6f}, scaling_x2={sorted(set(ratios))[:6]}")

# Also check: what if a swap happens ONLY once every K ticks (K = 1, 5, 10, 15, 25, 30, 50, 100, 1000) with NO 30-tick modulo wrap?
# Wait: for N_swap = 1 in K ticks (K even): U_day(0) = (-i X16) * U16(0)^K = -i X16 (always angle pi/2!), so per-tick omega_0 = (pi/2)/K = p * pi/2 EXACTLY!!
# Whereas if K is ODD: (-i X16) U16(0) has eigenvalues +-i (angle +-pi/2) too! Because [X16, U16(0)] = 0 and X16 U16(0) has eigenvalues +-1? Wait:
# U16(0) has eigenvalues +1 (mult 8) and -1 (mult 8), and X16 anticommutes? NO, X16 COMMUTES with U16(0), so (-i X16) U16(0) has eigenvalues (-i)*(+-1)*(+-1) = +-i (angle +-pi/2)!
# SO A SINGLE SWAP IN K TICKS ALWAYS HAS TOTAL ANGLE +-pi/2, HENCE PER-TICK REST FREQUENCY EXACTLY (pi/2)/K = p * (pi/2) FOR EVERY K >= 1!!
# Let's verify this directly for K = 1..10 and K = 30, 60, 100!
print("\n=== Single rare swap (1 swap every K ticks) ===")
for K in (1, 2, 3, 5, 10, 15, 30, 60, 100):
    W_K = M_K = Mm(np.pi/2.0) @ U16_0 if False else (Mm(np.pi/2.0) @ np.linalg.matrix_power(Wlag_1tick(0, [0,0,0], 0.0), K))
    per_tick = sorted(set(round(float(abs(x)/K), 8) for x in np.angle(np.linalg.eigvals(W_K))))
    print(f"  1 swap in K={K:3d} ticks (p=1/{K:<3d}): per_tick={per_tick}, p*pi/2={np.pi/(2*K):.8f}, match={abs(per_tick[0] - np.pi/(2*K)) < 1e-7}")
