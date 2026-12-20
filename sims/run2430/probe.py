"""Run 2430: the neighbour exchange on the modem's places; the cases that must come out."""
from collections import Counter
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world, loop as Lp
from physics.modem.places import Places
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
STEPS = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1)]


def d(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def run(bodies, ticks, ex, meeting="annihilate"):
    m = Places(world.World(meeting=meeting), exchange=ex)
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    total0 = None
    m.step(ticks)
    kinds = Counter(e[1] for e in m.world.events)
    return m, kinds


# 1 a lone body
m, k = run([(QQQ[0], (0, 0, 0, 0), "p")], 600, True)
print("1 lone proton, 5 years, exchange on:", k, m.places[0].c)

# 2 two positrons, one slot, one step apart; and of two slots
for name, b2 in (("same slot", S.proton(K0)), ("slot 5", S.proton(SL[5]))):
    for ex in (False, True):
        m, k = run([([S.proton(K0)], (0, 0, 0, 0), "a"), ([b2], (1, 0, 0, 0), "b")], 120, ex)
        pts = [tuple(p.c) for p in m.live]
        print("2 e+e+", name, "exchange" if ex else "none   ", k, "apart after a year:", d(*pts) if len(pts) == 2 else pts)

# 3 a proton and an electron one step apart: all 18 QQQ x 10 electron slots x 8 steps
for ex in (False, True):
    dist = Counter(); kinds = Counter()
    for t in QQQ:
        for l in SL:
            for s in STEPS:
                m, k = run([(t, (0, 0, 0, 0), "p"), ([S.electron(l)], s, "e")], 120, ex)
                kinds.update(k)
                pts = [tuple(p.c) for p in m.live]
                dist[0 if len(pts) == 1 else min(d(*pts), 99)] += 1
    print("3 p beside e, 1440 cases, a year,", "exchange" if ex else "none   ", "distance:", sorted(dist.items())[:12], "events", kinds)

# 4 p and pbar one step apart: 18 x 18 QQQ x 8 steps
for ex in (False, True):
    kinds = Counter(); left = Counter()
    for t1 in QQQ:
        for t2 in QQQ:
            for s in STEPS:
                m, k = run([(t1, (0, 0, 0, 0), "p"), ([-Root(q) for q in t2], s, "pbar")], 120, ex)
                kinds.update(k); left[len(m.world.alive)] += 1
    print("4 p pbar one step apart, 2592 cases,", "exchange" if ex else "none   ", "events", kinds, "chronons left", sorted(left.items()))
