"""Run 921: exhaustive classification of the run 679-680 network (our wiring, 2026-11-12)."""
import itertools
from collections import Counter
NOR = lambda x, y: int(not (x or y))
NAND = lambda x, y: int(not (x and y))
def step(s, valve, full):
    a0,a1,a2,b0,b1,b2,b3,b4,l0,l1 = s
    na0 = NOR(a2, l1) if full else 1 - a2
    return (na0, 1-a0, 1-a1, NOR(b4, a2), 1-b0, 1-b1, 1-b2, 1-b3, valve(l1, b4), 1-l0)
def per(seq, P, sl):
    xs = [x[sl] for x in seq]
    return next(q for q in range(1, P+1) if P % q == 0 and all(xs[i] == xs[(i+q) % P] for i in range(P)))
for vname, valve in (("NOR(679)", NOR), ("NAND(680)", NAND)):
    for full in (False, True):
        cyc_of = {}; cnt = Counter(); tmax = 0
        cycles = {}
        for s0 in itertools.product((0,1), repeat=10):
            s = s0; seen = {}; t = 0
            while s not in seen:
                seen[s] = t; s = step(s, valve, full); t += 1
            P = t - seen[s]; tmax = max(tmax, seen[s])
            cyc = [s]
            for _ in range(P-1): cyc.append(step(cyc[-1], valve, full))
            key = min(cyc); cycles[key] = cyc
            cp = per(cyc, P, slice(0,3)); lp = per(cyc, P, slice(8,10)); pp = per(cyc, P, slice(3,8))
            pinned = all(x[8]==1 and x[9]==0 for x in cyc)
            l1zero = all(x[9]==0 for x in cyc)
            cnt[(P, cp, pp, lp, pinned)] += 1
        print(f"{vname} {'full' if full else 'one-way'}: {len(cycles)} limit cycles, max transient {tmax}")
        for k, v in sorted(cnt.items()):
            print(f"   period {k[0]:3d} colour {k[1]} pentagon {k[2]:2d} latch {k[3]} pinned {k[4]}: {v} starts")
