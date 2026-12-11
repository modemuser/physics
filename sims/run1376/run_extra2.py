"""run1376 extra 2: for the chains of Form C2 (slabs 3..8, pair = 1 step), do the sharp ticks form a periodic set?
The gcd of a chain's sharp ticks (with 360), how many chains contain 120 and 240, 30 and 60, 15, and the histogram of the gcd."""
import sys, json
from math import gcd
from collections import Counter
sys.path.insert(0, '.')
import numpy as np
from tower import e8
R = e8.ROOTS; N = 240; IDX = e8.INDEX; P = e8.pair
SL = {n: [IDX[v] for v in e8.slab(n)] for n in range(1, 9)}
PM = np.array([[P(R[a], R[b]) for b in range(N)] for a in range(N)])
def Tn(n, v):
    for j in range(n): v = e8.mirror_node(j, v)
    return v
T = {n: np.array([IDX[Tn(n, R[i])] for i in range(N)]) for n in range(1, 9)}
orb = {n: np.zeros((360, N), dtype=np.int64) for n in range(1, 9)}
for n in range(1, 9):
    orb[n][0] = np.arange(N)
    for t in range(1, 360): orb[n][t] = T[n][orb[n][t - 1]]
chs = [[a] for a in SL[3]]
for n in range(4, 9):
    chs = [c + [j] for c in chs for j in SL[n] if PM[c[-1], j] == 1]
C = np.array(chs)                       # (chains, 6)
ok = np.ones((len(chs), 360), dtype=bool)
for k in range(5):
    a = np.stack([orb[3 + k][:, C[:, k]], orb[4 + k][:, C[:, k + 1]]])   # (2, 360, chains)
    ok &= (PM[a[0], a[1]] == 1).T
S = [np.nonzero(row)[0] for row in ok]
g = Counter()
has = Counter()
for s in S:
    gg = 360
    for t in s: gg = gcd(gg, int(t))
    g[gg] += 1
    st = set(int(x) for x in s)
    if {120, 240} <= st: has['120_and_240'] += 1
    if {30, 60} <= st: has['30_and_60'] += 1
    if 15 in st: has['15'] += 1
    if 180 in st: has['180'] += 1
    if len(st) > 1 and all((t + gg) % 360 in st for t in st) and gg != 360: has['closed_under_adding_gcd'] += 1
out = {"chains": len(chs), "gcd_of_sharp_ticks_histogram": dict(sorted(g.items())), "contains": dict(has),
       "sharp_per_tick_count_top": [[int(t), int(c)] for t, c in sorted(enumerate(ok.sum(axis=0)), key=lambda x: -x[1])[:12]],
       "sharp_per_tick_count_at": {str(t): int(ok[:, t].sum()) for t in (0, 1, 2, 3, 15, 30, 60, 90, 120, 180, 240, 270, 359)}}
json.dump(out, open('sims/run1376/results_extra2.json', 'w'), indent=1)
print(json.dumps(out))
