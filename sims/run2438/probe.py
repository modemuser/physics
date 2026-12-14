"""Run 2438: carriers in flight: deuteron, two positrons, hydrogen; merged, distance in space by year; carriers
emitted, absorbed, still in flight; and how far a carrier got from its sender."""
from collections import Counter
import numpy as np
from physics import particles as P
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
Z = (0, 0, 0, 0)


def sp(a, b):
    d = SCREEN_LINKS @ (np.array(a, float) - np.array(b, float))
    return float(np.linalg.norm(d[1:]))


def run(bodies, carriers, years=10):
    m = Places(world.World(), blocks="overlap", level=1, carriers=carriers)
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    dist = []
    for _ in range(years):
        m.step(YEAR)
        two = [p for p in m.live if p.tag != "carrier"]
        dist.append(None if len(two) < 2 else sp(two[0].c, two[1].c))
    ev = Counter(e[1] for e in m.world.events)
    flying = sum(1 for p in m.live if p.tag == "carrier")
    reach = max((max(sp(c, p.path[0]) for c in p.path) for p in m.places if p.tag == "carrier"), default=0.0)
    return dist, ev, flying, reach


def table(name, cases):
    for carriers in (False, True):
        merged = np.zeros(10); dsum = np.zeros(10); far = np.zeros(10); ev = Counter(); fly = 0; reach = 0.0
        for b in cases:
            d, e, f, r = run(b, carriers)
            ev += e; fly += f; reach = max(reach, r)
            for y, x in enumerate(d):
                if x is None:
                    merged[y] += 1
                else:
                    dsum[y] += x; far[y] = max(far[y], x)
        n = len(cases)
        print(f"{name} carriers={carriers} n={n}: merged by year {[int(x) for x in merged]}")
        print(f"    mean distance of the rest {[round(dsum[y] / max(n - merged[y], 1), 2) for y in range(10)]}")
        print(f"    largest {[round(x, 2) for x in far]}  events {dict(ev)}  carriers in flight at the end {fly}  reach {reach:.2f}")


table("deuteron", [[(tp, Z, "p"), (tn, st, "n")] for tp in QQQ[:6] for tn in NQ[:6] for st in STARTS])
table("e+ e+", [[([S.proton(SL[a])], Z, "a"), ([S.proton(SL[b])], st, "b")] for a in range(10) for b in range(10) if a != b for st in STARTS[8:]])
table("hydrogen ring", [[(t, Z, "p"), ([S.electron(SL[l])], st, "e")] for t in QQQ[:3] for l in (1, 2, 3) for st in STARTS])
m = Places(world.World(), blocks="overlap", level=1, carriers=True)
m.add(QQQ[0], tag="p"); m.add(NQ[0], at=(1, 0, 0, 0), tag="n"); m.step(240)
nev = len(m.world.events); m.unstep(240)
print("run back exact:", nev > 0 and m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [1, 0, 0, 0]]
      and not m.world.events and len(m.world.chronons) == 6)
