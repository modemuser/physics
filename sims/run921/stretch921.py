"""Run 921 stretch: the NAND valve as four synchronous NOR nodes (each one tick):
n1 = NOR(l1, l1), n2 = NOR(b4, b4), n3 = NOR(n1, n2) (= l1 AND b4), l0 = NOR(n3, n3) (= NAND, 3 ticks late).
13 nodes, all 8,192 starts; compare attractor classes with the one-tick NAND valve."""
import itertools
from collections import Counter
NOR = lambda x, y: int(not (x or y))
def step(s, full):
    a0,a1,a2,b0,b1,b2,b3,b4,l0,l1,n1,n2,n3 = s
    na0 = NOR(a2, l1) if full else 1 - a2
    return (na0, 1-a0, 1-a1, NOR(b4, a2), 1-b0, 1-b1, 1-b2, 1-b3, NOR(n3, n3), 1-l0,
            NOR(l1, l1), NOR(b4, b4), NOR(n1, n2))
def per(xs, P):
    return next(q for q in range(1, P+1) if all(xs[i] == xs[(i+q) % P] for i in range(P)))
for full in (False, True):
    cnt = Counter(); tmax = 0; ncyc = set()
    for s in itertools.product((0,1), repeat=13):
        seen = {}; t = 0
        while s not in seen:
            seen[s] = t; s = step(s, full); t += 1
        P = t - seen[s]; tmax = max(tmax, seen[s])
        cyc = [s]
        for _ in range(P-1): cyc.append(step(cyc[-1], full))
        ncyc.add(min(cyc))
        cp = per([x[:3] for x in cyc], P); lp = per([x[8:10] for x in cyc], P)
        pinned = all(x[8]==1 and x[9]==0 for x in cyc)
        cnt[(P, cp, lp, pinned)] += 1
    print(f"NOR-built NAND valve, {'full' if full else 'one-way'}: {len(ncyc)} cycles, max transient {tmax}")
    for k, v in sorted(cnt.items()):
        print(f"   period {k[0]} colour {k[1]} latch {k[2]} pinned {k[3]}: {v} starts ({v/8192:.4f})")
