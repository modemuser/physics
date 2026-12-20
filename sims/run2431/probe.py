"""Run 2431: places as nested blocks; the five cases at levels 1 and 2, both versions."""
from collections import Counter
from physics import particles as P
from physics.e8 import Root
from physics.machine import world
from physics.modem.places import Places
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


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


for K in (1, 2):
    s = 1 << K
    starts = [tuple(s // 2 * v for v in u) for u in UNIT] + [tuple(-s // 2 * v for v in u) for u in UNIT]
    for how in ("overlap", "tiling"):
        print(f"--- level {K} ({s}x{s}), {how}; bodies start {s // 2} step(s) apart")
        m, far = run([(QQQ[0], (0, 0, 0, 0), "p")], 600, how, K)
        print("1 lone proton, 5 years:", m.places[0].c, "(without blocks (-90, 60, -90, 60))")
        out = Counter()
        for l in SL[:5]:
            for st in starts:
                m, far = run([([S.proton(K0)], (0, 0, 0, 0), "a"), ([S.proton(l)], st, "b")], 120, how, K)
                pts = [tuple(p.c) for p in m.live]
                out[(apart(*pts) if len(pts) == 2 else 0)] += 1
        print("2 e+ e+ (5 slot pairs x 8 starts), distance after a year:", sorted(out.items()))
        out = Counter(); ev = Counter()
        for t1 in QQQ[:6]:
            for t2 in QQQ[:6]:
                for st in starts:
                    m, far = run([(t1, (0, 0, 0, 0), "p"), ([-Root(q) for q in t2], st, "pbar")], 120, how, K)
                    ev.update(e[1] for e in m.world.events); out[len(m.world.alive)] += 1
        print("3 p pbar (288 cases): events", dict(ev), "chronons left", sorted(out.items()))
        out = Counter(); farc = Counter()
        for t in QQQ:
            for l in SL:
                for st in starts:
                    m, far = run([(t, (0, 0, 0, 0), "p"), ([S.electron(l)], st, "e")], 240, how, K)
                    pts = [tuple(p.c) for p in m.live]
                    d = apart(*pts) if len(pts) == 2 else 0
                    out["bound (never beyond %d)" % (s - 1) if far <= s - 1 else "near (<= %d at the end)" % (2 * s) if d <= 2 * s else "parted"] += 1
        print("4 p beside e (1440 cases), two years:", dict(out))
        m = Places(world.World(), blocks=how, level=K)
        m.add(QQQ[0], tag="p"); m.add([S.electron(SL[1])], at=starts[0], tag="e")
        m.step(240); left = len(m.world.alive); m.unstep(240)
        print("run back exact:", m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], list(starts[0])], " 5 carried off: chronons", left, "of 4")
