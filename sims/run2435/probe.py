"""Run 2435: bodies on places under three link orders; distance on the links and in space; blocks held by the bond."""
from collections import Counter
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world
from physics.modem.places import Places
from physics.modem.modem import SCREEN_LINKS
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
NQ = S.quark_triples(K0, "n")
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
STARTS = UNIT + [tuple(-v for v in u) for u in UNIT]
RING = [l for l in range(10) if Root(S.proton(K0)) + Root(S.electron(SL[l])) in e8.INDEX]


def space(a, b):
    d = SCREEN_LINKS @ (np.array(a, float) - np.array(b, float))
    return float(np.linalg.norm(d[1:]))


def drift(order, roots, T=240):
    m = Places(world.World(), links=order); m.add(roots, tag="x"); m.step(T)
    return tuple(m.live[0].c), round(space(m.live[0].c, (0, 0, 0, 0)), 3)


def pair(order, blocks, a, b, st, T=240):
    m = Places(world.World(), blocks=blocks, level=1, links=order)
    m.add(a, tag="a"); m.add(b, at=st, tag="b"); m.step(T)
    pts = [tuple(p.c) for p in m.live]
    if len(pts) < 2:
        return ("one place", 0)
    return (max(abs(x - y) for x, y in zip(*pts)), round(space(*pts)))


def table(order, blocks, cases):
    c = Counter(pair(order, blocks, a, b, st) for a, b, st in cases)
    return dict(sorted(c.items(), key=str))


DEUT = [(tp, tn, st) for tp in QQQ[:6] for tn in NQ[:6] for st in STARTS]
POS = [([S.proton(SL[a])], [S.proton(SL[b])], st) for a in range(10) for b in range(10) if a != b for st in STARTS[:4]]
PPB = [(t, [-Root(q) for q in t], st) for t in QQQ[:6] for st in STARTS]
HYD = [(t, [S.electron(SL[l])], st) for t in QQQ[:6] for l in RING for st in STARTS]

for order in ("t mod 4", "forward then mirror", "shifted"):
    print(f"===== {order}")
    print(" lone, after two years (place, distance in space):")
    print("   proton QQQ", drift(order, QQQ[0]), " neutron", drift(order, NQ[0]),
          " positron", drift(order, [S.proton(K0)]), " electron", drift(order, [S.electron(K0)]))
    for blocks in (None, "overlap"):
        print(f" blocks {blocks}  (link distance, space distance): count")
        print("   deuteron (288):", table(order, blocks, DEUT))
        print("   e+ e+ (360):", table(order, blocks, POS))
        print("   p pbar (48):", table(order, blocks, PPB))
        print("   hydrogen ring (288):", table(order, blocks, HYD))
m = Places(world.World(), blocks="overlap", level=1, links="forward then mirror")
m.add(QQQ[0], tag="p"); m.add(NQ[0], at=(1, 0, 0, 0), tag="n"); m.step(240); m.unstep(240)
print("run back exact:", m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [1, 0, 0, 0]] and not m.world.events)
