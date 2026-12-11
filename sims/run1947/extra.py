"""run 1947, extra checks after run.py: the turn of four in the two labellings; hand-overs by place pair; where a B-L vector exists."""
import sys
sys.dont_write_bytecode = True
import os
from collections import Counter
from itertools import combinations, permutations
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick, labels, frame
OUT = open(os.path.join(HERE, "out_extra.txt"), "w")
def pr(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n")
ROOTS = e8.ROOTS; LAB = {r: labels.tick_frame_label(r) for r in ROOTS}; kind = lambda r: LAB[r].kind
BITS = {r: tick.bits(r) for r in ROOTS}
u2 = (1, 2, 2, 3, 2, 2, 1, 1); W = tick.tick_matrix()
# (i) the package's turn of four (older labels) on the W root
C4 = tick.turn_of_four(); x = u2
for i in range(4):
    pr(" C4^%d u2 =" % i, x, kind(x), "day sum", tick.day_sum(x), "counts", tick.counts(x), "| older label:", labels.old_label(x).kind); x = e8.act(C4, x)
pr(" older label of u2:", labels.old_label(u2).kind, labels.old_label(u2).T3, labels.old_label(u2).charge)
# the tick's-frame turns of the places: reflections in the 20 roots of the ring of five ('r', a, b)
sing = [r for r in ROOTS if kind(r) == "nu^c/singlet"]
pr(" the 20 roots of the ring of five: all perpendicular to u2:", all(e8.inner(r, u2) == 0 for r in sing),
   "| labels:", Counter(tuple(LAB[r].generation)[0] for r in sing))
refl = {(tuple(LAB[r].generation)[1], tuple(LAB[r].generation)[2]): e8.reflection(r) for r in sing}
n_fix = 0; n = 0
for cyc in permutations(range(5), 4):
    if cyc[0] != min(cyc): continue
    a, b, c, d = cyc
    T = refl[(a, b)] @ refl[(b, c)] @ refl[(c, d)]
    n += 1; ok = e8.matrix_order(T) == 4 and e8.act(T, u2) == u2
    keeps = all(LAB[e8.act(T, r)].charge == LAB[r].charge and LAB[e8.act(T, r)].kind == LAB[r].kind and tick.counts(e8.act(T, r)) == tick.counts(r) for r in ROOTS)
    n_fix += ok and keeps
pr(" turns of four of the places (a b c d), fifth fixed:", n, "| of order 4, fixing u2, keeping kind, charge and counts of all 240 roots:", n_fix)
pr(" so in the tick's frame a W root's four frames are the same root four times: 120 dots in 120 ticks, alpha = 0")
# (ii) hand-overs by the pair of places
add = lambda a, b: tuple(p + q for p, q in zip(a, b)); sub = lambda a, b: tuple(p - q for p, q in zip(a, b))
res = Counter()
for a in ROOTS:
    b = sub(u2, a)
    if b in e8.INDEX and a < b and kind(a) in ("L", "Lbar"):
        car = ["a" if p else "b" for p, q in zip(BITS[a], BITS[b])]
        ho = sum(1 for t in range(30) if car[t] != car[(t + 1) % 30])
        pl = tuple(LAB[a].generation)[1]
        res[(ho, "neighbours on the ring of five" if (pl[1] - pl[0]) % 5 in (1, 4) else "not neighbours")] += 1
pr(" lepton channels of W+: (hand-overs a day, the pair of places):", dict(res))
# does W move place a to a+1 ?
r = [x for x in ROOTS if kind(x) == "e^c"][0]; seq = []
for i in range(5):
    seq.append(tuple(LAB[r].generation)[1]); r = e8.act(W, r)
pr(" places of an e^c root under the tick:", seq)
# (iii) B - L as a vector: which placements
C = e8.CARTAN
from fractions import Fraction as Fr
Bn = {"Q": Fr(1, 3), "u^c": Fr(-1, 3), "d^c": Fr(-1, 3), "L": 0, "e^c": 0, "Qbar": Fr(-1, 3), "ubar(u)": Fr(1, 3), "dbar": Fr(1, 3), "Lbar": 0, "ebar": 0}
Ln = {"Q": 0, "u^c": 0, "d^c": 0, "L": 1, "e^c": -1, "Qbar": 0, "ubar(u)": 0, "dbar": 0, "Lbar": -1, "ebar": 1}
def rank(rows):
    M = [list(map(Fr, r)) for r in rows]; rk = 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def pl(r):
    g = tuple(LAB[r].generation); return frozenset([g[1]]) if g[0] == "1" else frozenset(g[1])
matter = [r for r in ROOTS if kind(r) in Bn]
shapes = Counter()
for S in combinations(range(5), 3):
    tens = [r for r in matter if kind(r) in ("Q", "u^c", "e^c", "Qbar", "ubar(u)", "ebar") and pl(r) <= frozenset(S)]
    for PP in combinations(list(combinations(range(5), 2)), 3):
        fb = [r for r in matter if kind(r) in ("L", "d^c", "Lbar", "dbar") and tuple(sorted(pl(r))) in PP]
        rs = tens + fb; G = [[int(x) for x in (np.array(r) @ C)] for r in rs]
        for name, tg in (("B-L", lambda r: Bn[kind(r)] - Ln[kind(r)]), ("B", lambda r: Bn[kind(r)]), ("L", lambda r: Ln[kind(r)])):
            if rank(G) == rank([g + [tg(r)] for g, r in zip(G, rs)]):
                inside = sum(1 for p in PP if set(p) <= set(S)); outside = sum(1 for p in PP if not (set(p) & set(S)))
                shapes[(name, "pairs inside the three places: %d, pairs wholly outside: %d, pairs with one foot in: %d" % (inside, outside, 3 - inside - outside))] += 1
pr(" three tens on three places, three five-bars on any three pairs: placements with a fixed vector:", dict(shapes))
OUT.close()
