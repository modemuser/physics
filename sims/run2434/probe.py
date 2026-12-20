"""Run 2434: the body-level seesaw; deuteron, positrons, p pbar, hydrogen; distance on the links and in space."""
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


def links(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def space(a, b):
    d = SCREEN_LINKS @ (np.array(a, float) - np.array(b, float))
    return float(np.linalg.norm(d[1:]))


def run(bodies, ticks, ss):
    m = Places(world.World(), blocks="overlap", level=1, seesaw=ss)
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    m.step(ticks)
    pts = [tuple(p.c) for p in m.live]
    rocks = sum(1 for e in m.world.events if e[1] == "seesaw")
    if len(pts) < 2:
        return m, 0, 0.0, rocks
    return m, links(*pts), space(*pts), rocks


def summary(rows):
    lk = Counter(min(r[0], 99) // 10 * 10 for r in rows)
    sp = Counter(round(r[1]) // 5 * 5 for r in rows)
    rk = Counter("rocked every tick" if r[2] >= r[3] - 1 else ("some" if r[2] else "none") for r in rows)
    return f"links {dict(sorted(lk.items()))}  space {dict(sorted(sp.items()))}  {dict(rk)}"


T = 240
for ss in (None, "any", "clock"):
    print(f"=== seesaw {ss}, two years; distances binned (links by 10, space by 5)")
    rows = []
    for tp in QQQ[:6]:
        for tn in NQ[:6]:
            for st in STARTS:
                m, lk, sp, rk = run([(tp, (0, 0, 0, 0), "p"), (tn, st, "n")], T, ss)
                rows.append((lk, sp, rk, T))
    print("deuteron (288):", summary(rows))
    rows = []
    for a in range(10):
        for b in range(10):
            if a != b:
                for st in STARTS[:4]:
                    m, lk, sp, rk = run([([S.proton(SL[a])], (0, 0, 0, 0), "a"), ([S.proton(SL[b])], st, "b")], T, ss)
                    rows.append((lk, sp, rk, T))
    print("e+ e+ (360):", summary(rows))
    rows = []
    for t1 in QQQ[:6]:
        for st in STARTS:
            m, lk, sp, rk = run([(t1, (0, 0, 0, 0), "p"), ([-Root(q) for q in t1], st, "pbar")], T, ss)
            rows.append((lk, sp, rk, T))
    print("p pbar (48):", summary(rows))
    rows = []
    for t in QQQ[:6]:
        for l in RING:
            for st in STARTS:
                m, lk, sp, rk = run([(t, (0, 0, 0, 0), "p"), ([S.electron(SL[l])], st, "e")], T, ss)
                rows.append((lk, sp, rk, T))
    print("hydrogen, ring slots (288):", summary(rows))
m = Places(world.World(), blocks="overlap", level=1, seesaw="any")
m.add(QQQ[0], tag="p"); m.add(NQ[0], at=(1, 0, 0, 0), tag="n")
m.step(240); m.unstep(240)
print("run back exact:", m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [1, 0, 0, 0]] and not m.world.events)
