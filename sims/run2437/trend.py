"""Run 2437: ten years with the seesaw: share merged and mean distance in space (of those not merged), by year."""
import numpy as np
from physics.machine import world
from physics.machine.loop import YEAR
from physics.modem.places import Places
import importlib.util, sys
spec = importlib.util.spec_from_file_location("sp", sys.argv[1]); sp = importlib.util.module_from_spec(spec)
sys.argv = [sys.argv[0], "1"]; exec(open(spec.origin).read().split('print(f"level')[0], sp.__dict__)
S, SL, QQQ, NQ, STARTS, dist = sp.S, sp.SL, sp.QQQ, sp.NQ, sp.STARTS, sp.sp
z = (0, 0, 0, 0)
CASES = {"deuteron": [[(tp, z, "p"), (tn, st, "n")] for tp in QQQ[:6] for tn in NQ[:6] for st in STARTS],
         "e+ e+": [[([S.proton(SL[a])], z, "a"), ([S.proton(SL[b])], st, "b")] for a in range(10) for b in range(10) if a != b for st in STARTS[8:]]}
for name, cases in CASES.items():
    for ss in (None, "any"):
        merged = np.zeros(10); dsum = np.zeros(10); far = np.zeros(10)
        for b in cases:
            m = Places(world.World(), blocks="overlap", level=1, seesaw=ss)
            for roots, at, tag in b:
                m.add(roots, at=at, tag=tag)
            for y in range(10):
                m.step(YEAR)
                pts = [tuple(p.c) for p in m.live]
                if len(pts) < 2:
                    merged[y] += 1
                else:
                    d = dist(*pts[:2]); dsum[y] += d; far[y] = max(far[y], d)
        n = len(cases)
        print(f"{name:9s} seesaw={str(ss):4s} n={n}: merged by year {[int(x) for x in merged]}")
        print(f"{'':9s}  mean distance of the rest {[round(dsum[y] / max(n - merged[y], 1), 2) for y in range(10)]}  largest {[round(x, 2) for x in far]}")
