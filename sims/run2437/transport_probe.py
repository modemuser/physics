"""Run 2437: the body-level seesaw (run 2434's rule) under the balanced link order: deuteron, two positrons,
hydrogen, p pbar; distance in space at the start and after each year, with and without."""
import sys
from collections import Counter
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world
from physics.machine.loop import YEAR
from physics.modem.places import Places
from physics.modem.modem import SCREEN_LINKS
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
NQ = S.quark_triples(K0, "n")
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
STARTS = UNIT + [tuple(-v for v in u) for u in UNIT] + [(1, -1, 0, 0), (0, 0, 1, -1), (1, 0, -1, 0), (0, 1, 0, -1)]
LEVEL = int(sys.argv[1]) if len(sys.argv) > 1 else 1


def sp(a, b):
    d = SCREEN_LINKS @ (np.array(a, float) - np.array(b, float))
    return round(float(np.linalg.norm(d[1:])), 2)


def run(bodies, ss, years=3):
    m = Places(world.World(), blocks="overlap", level=LEVEL, transport=bool(ss))
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    trace = []
    for _ in range(years):
        m.step(YEAR)
        pts = [tuple(p.c) for p in m.live]
        trace.append("one" if len(pts) < 2 else sp(*pts[:2]))
    rocks = sum(1 for e in m.world.events if e[1] == "exchange")
    return (sp(bodies[0][1], bodies[1][1]), tuple(trace)), rocks


def table(name, cases):
    for ss in (None, "any"):
        c = Counter(); rk = 0
        for b in cases:
            k, r = run(b, ss); c[k] += 1; rk += r
        print(f"  {name:22s} seesaw={str(ss):4s} rocks={rk:6d}  (start, after years 1..3): {dict(sorted(c.items(), key=str))}")


print(f"level {LEVEL} (block side {1 << LEVEL})")
z = (0, 0, 0, 0)
table("deuteron (288 x 12/8)", [[(tp, z, "p"), (tn, st, "n")] for tp in QQQ[:6] for tn in NQ[:6] for st in STARTS])
table("e+ e+", [[([S.proton(SL[a])], z, "a"), ([S.proton(SL[b])], st, "b")] for a in range(10) for b in range(10) if a != b for st in STARTS[8:]])
table("hydrogen ring", [[(t, z, "p"), ([S.electron(SL[l])], st, "e")] for t in QQQ[:3] for l in (1, 2, 3) for st in STARTS])
m = Places(world.World(), blocks="overlap", level=LEVEL, transport=True)
m.add(QQQ[0], tag="p"); m.add(NQ[0], at=(1, 0, 0, 0), tag="n"); m.step(240); m.unstep(240)
print("run back exact:", m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [1, 0, 0, 0]] and not m.world.events)
