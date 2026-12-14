"""Run 2432: blocks held by E8's bond; six cases at levels 1 and 2, both versions."""
from collections import Counter
from physics import particles as P
from physics.e8 import Root
from physics.machine import world
from physics.modem.places import Places
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
NQ = [t for t in S.quark_triples(K0, "n")]
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
RING = {l for l in range(10) if Root(S.proton(K0)) + Root(S.electron(SL[l])) in __import__("physics.e8", fromlist=["INDEX"]).INDEX}


def apart(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def run(bodies, ticks, how, K):
    m = Places(world.World(), blocks=how, level=K)
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    far = 0
    for _ in range(ticks):
        m.step(1)
        pts = [tuple(p.c) for p in m.live]
        far = max([far] + [apart(a, b) for a in pts for b in pts])
    return m, far


print("p + e a root for electron slots", sorted(RING))
for K in (1, 2):
    s = 1 << K
    starts = [tuple(s // 2 * v for v in u) for u in UNIT] + [tuple(-s // 2 * v for v in u) for u in UNIT]
    for how in ("overlap", "tiling"):
        print(f"--- level {K}, {how}; bodies start {s // 2} step(s) apart")
        m, _ = run([(QQQ[0], (0, 0, 0, 0), "p")], 600, how, K)
        print("1 lone proton:", m.places[0].c)
        out = Counter()
        for l in SL[:5]:
            for st in starts:
                m, far = run([([S.proton(K0)], (0, 0, 0, 0), "a"), ([S.proton(l)], st, "b")], 120, how, K)
                pts = [tuple(p.c) for p in m.live]
                out[apart(*pts) if len(pts) == 2 else 0] += 1
        print("2 e+ e+ (40), apart after a year:", sorted(out.items()))
        ev = Counter(); out = Counter()
        for t1 in QQQ[:6]:
            for t2 in QQQ[:6]:
                for st in starts:
                    m, far = run([(t1, (0, 0, 0, 0), "p"), ([-Root(q) for q in t2], st, "pbar")], 120, how, K)
                    ev.update(e[1] for e in m.world.events)
                    pts = [tuple(p.c) for p in m.live]
                    out[apart(*pts) if len(pts) == 2 else 0] += 1
        print("3 p pbar (288): events", dict(ev), "apart after a year", sorted(out.items())[:6])
        out = Counter()
        for t in QQQ:
            for l in range(10):
                for st in starts:
                    m, far = run([(t, (0, 0, 0, 0), "p"), ([S.electron(SL[l])], st, "e")], 240, how, K)
                    out[("ring" if l in RING else "other", "bound" if far <= s - 1 else "parted")] += 1
        print("4 p beside e (1440), two years:", dict(sorted(out.items())))
        print("5 carried off: none built")
        out = Counter()
        for tp in QQQ[:6]:
            for tn in NQ[:6]:
                for st in starts:
                    m, far = run([(tp, (0, 0, 0, 0), "p"), (tn, st, "n")], 240, how, K)
                    out["bound" if far <= s - 1 else "parted"] += 1
        print("6 deuteron (288), two years:", dict(out))
