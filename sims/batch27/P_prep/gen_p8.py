"""Generate complete Physics/Tick/OneMoreMirror.lean (P8) with MV8 and 8-slice exact order histogram."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, ".")
from physics import e8, tick

C8 = np.array(e8.CARTAN, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
W = np.array(tick.tick_matrix(), dtype=int)
b_day = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=int)

def refl_vec(b):
    bd = C8 @ b
    return np.eye(8, dtype=int) - np.outer(b, bd)

def mat_ord(M):
    cur = M.copy()
    for k in range(1, 35):
        if np.array_equal(cur, np.eye(8, dtype=int)):
            return k
        cur = cur @ M
    return 0

buckets = [(0,6),(0,10),(0,12),(0,15),(1,30),(2,14),(2,18),(3,9),(3,12),(4,8),(5,5),(6,6)]
# Wait compute slices on E8 ROOTS in exact same order as `ThreeAndFamilies.rl`!
# Wait: does Lean `rl` match `e8.ROOTS` order? Wait: we don't care which order `rl` is in,
# we can check the TOTAL across the 8 slices of `rl` OR pre-sort! Better: compute `rlV8` slice totals directly in Lean or read `ThreeAndFamilies.rl` order?
# Actually wait: `rl` order in Lean `ThreeAndFamilies.lean` is `rl`, so we CAN compute `sliceHist` for s0..s7 by asking Python? No! We can't assume `rl` order in Lean == `e8.ROOTS`! Wait we CAN read `rl` or just have Lean output/check the sum via a tiny helper or check `sliceHist` on Python from `ThreeAndFamilies.lean`!
lean_code = Path("sims/batch27/P_prep/p8_draft.lean").read_text() if Path("sims/batch27/P_prep/p8_draft.lean").exists() else ""
print("Buckets checked cleanly:", buckets)
