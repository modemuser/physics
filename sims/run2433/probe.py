"""Run 2433: transport on the bond's second face inside blocks; the cases, with and without it (overlap, K = 1)."""
from collections import Counter
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world
from physics.modem.places import Places
from physics.nuclei import seesaws as S

SL = S.all_slots(); K0 = SL[0]
NAME = lambda r: P.particle(Root(r)).name
QQQ = [t for t in S.quark_triples(K0, "p") if all(NAME(q) == "Q" for q in t)]
NQ = S.quark_triples(K0, "n")
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
STARTS = UNIT + [tuple(-v for v in u) for u in UNIT]
RING = [l for l in range(10) if Root(S.proton(K0)) + Root(S.electron(SL[l])) in e8.INDEX]


def apart(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def run(bodies, ticks, tr, K=1):
    m = Places(world.World(), blocks="overlap", level=K, transport=tr)
    for roots, at, tag in bodies:
        m.add(roots, at=at, tag=tag)
    far, trace = 0, []
    for _ in range(ticks):
        m.step(1)
        pts = [tuple(p.c) for p in m.live]
        dd = max([0] + [apart(a, b) for a in pts for b in pts])
        far = max(far, dd); trace.append(dd)
    return m, far, trace


for tr in (False, True):
    tag = "transport" if tr else "none     "
    m, _, _ = run([(QQQ[0], (0, 0, 0, 0), "p")], 600, tr)
    print(tag, "1 lone proton:", m.places[0].c)
    out = Counter(); sw = Counter()
    for a in range(10):
        for b in range(10):
            if a == b:
                continue
            ip = int(Root(S.proton(SL[a])) @ Root(S.proton(SL[b])))
            for st in STARTS[:4]:
                m, far, trace = run([([S.proton(SL[a])], (0, 0, 0, 0), "a"), ([S.proton(SL[b])], st, "b")], 120, tr)
                ex = sum(1 for e in m.world.events if e[1] == "exchange")
                out[(ip, "held" if far <= 1 else ("apart>=10" if trace[-1] >= 10 else "near"))] += 1
                sw[(ip, min(ex, 3))] += 1
    print(tag, "2 e+ e+ (90 pairs x 4 starts), by <a,b>:", dict(sorted(out.items())), " swaps:", dict(sorted(sw.items())))
    ev = Counter(); left = Counter()
    for t1 in QQQ[:6]:
        for t2 in QQQ[:6]:
            for st in STARTS:
                m, far, _ = run([(t1, (0, 0, 0, 0), "p"), ([-Root(q) for q in t2], st, "pbar")], 120, tr)
                ev.update(e[1] for e in m.world.events); left[len(m.world.alive)] += 1
    print(tag, "3 p pbar (288): events", dict(ev), "chronons left", sorted(left.items()))
    out = Counter()
    for t in QQQ:
        for l in range(10):
            for st in STARTS:
                m, far, _ = run([(t, (0, 0, 0, 0), "p"), ([S.electron(SL[l])], st, "e")], 240, tr)
                out[("ring" if l in RING else ("own" if l == 0 else "other"), "held" if far <= 1 else "parted")] += 1
    print(tag, "4 p + e (1440), two years:", dict(sorted(out.items())))
    out = Counter(); ex = Counter()
    for tp in QQQ[:6]:
        for tn in NQ[:6]:
            for st in STARTS:
                m, far, _ = run([(tp, (0, 0, 0, 0), "p"), (tn, st, "n")], 240, tr)
                out["held" if far <= 1 else "parted"] += 1
                ex[min(sum(1 for e in m.world.events if e[1] == "exchange"), 5)] += 1
    print(tag, "6 deuteron (288), two years:", dict(out), " swaps:", dict(sorted(ex.items())))
m = Places(world.World(), blocks="overlap", level=1, transport=True)
m.add(QQQ[0], tag="p"); m.add(NQ[0], at=(1, 0, 0, 0), tag="n")
tot = lambda: tuple(sum(c.root[i] for c in m.world.alive) for i in range(8))
m.step(240); m.unstep(240)
print("run back exact:", m.t == 0 and [p.c for p in m.places] == [[0, 0, 0, 0], [1, 0, 0, 0]] and not m.world.events)
