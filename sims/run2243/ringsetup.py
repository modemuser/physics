# The 23 rings of the turn and their gains: copied from sims/batch13/TheLagBetweenTheHands/run.py (setup lines), not rewritten.
import sys, numpy as np, io, contextlib
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
with contextlib.redirect_stdout(io.StringIO()):
    import lib_batch9 as ln9
    import lib1659 as LB
    import lib03
    from common import R, C8, PR, IDX, Wm, Hm, G as Gm, GI as Gim, perm_of, LA, LB as L_B
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [IDX[tuple(int(x) for x in (Wm @ np.array(r)))] for r in ln9.ROOTS]
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G):
    k = np.asarray(k, float)
    return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
def step(g, q, m, lag=True):
    q = np.asarray(q, float)
    UR = Uh(g*q, Rq); UR = S8 @ UR @ S8 if lag else UR
    return Mm(m) @ blkd(Uh(g*q, Lq), UR)
def day(ring, q, m, lag=True, ndays_to_30=True):
    gs = [int(GAIN[i]) for i in rings[ring]]
    D = np.eye(16, dtype=complex)
    for g in gs: D = step(g, q, m, lag) @ D
    if ndays_to_30:
        D = np.linalg.matrix_power(D, 30 // len(gs))
    return D, gs
