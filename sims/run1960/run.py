"""Run 1960: are the five places literally five chi? The five roots of one ten-type state, one per place: their products,
their sum against the day vector b, their differences (the movers), the tick on them; uniqueness; all 256 orders.
Exact integers. Preamble (labels, places) taken from run 1956. Writes only into this folder."""
import sys, os, json, itertools, math, cmath
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict, deque
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, CARTAN, act, neg, inner, THETA

OUT = {}; LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
gNi = ginv(gN)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}
W = tick.tick_matrix(); P = tick.turn_of_three(); C4 = tick.turn_of_four()
Pt = gNi @ P @ gN; C4t = gNi @ C4 @ gN            # the turns acting on tick's-frame roots
WP = [np.linalg.matrix_power(W, t) for t in range(30)]
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
DOTS = {r: tuple(inner(x, THETA) for x in ORB[r]) for r in ROOTS}
assert all(DOTS[r] == tuple(tick.bits(r)) for r in ROOTS)
def meet(a, b): return tuple(inner(x, b) for x in ORB[a])
YG = {r: tuple(labels._y(r, labels.CS5)) for r in ROOTS}
YP = {r: tuple(labels._y(r, labels.CSB5)) for r in ROOTS}
PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PN[i] for i in tl[1]))
    if tl[0] == 'r': return (PN[tl[1]], PN[tl[2]])       # p>q: +1 at p, -1 at q
    return ('?',)
def pstr(r):
    tl = TL[r].generation
    if tl is None: return '-'
    if tl[0] == 'r': return PN[tl[1]] + '>' + PN[tl[2]]
    return '{' + ','.join(places(r)) + '}' + ('' if tl[0] == 'r' else ('+' if tl[2] > 0 else '-'))
def pset(r): return frozenset(places(r))
def neigh(pp):
    a, b = [IDX[x] for x in pp]; return (a - b) % 5 in (1, 4)
def sym(seq): return ''.join('+' if v == 1 else '-' if v == -1 else '.' if v == 0 else str(abs(v)) for v in seq)
def comp(seq, m): return sum(x * cmath.exp(-2j * math.pi * m * t / 30) for t, x in enumerate(seq)) / 30
TEN = ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar'); FIVE = ('d^c', 'L', 'dbar', 'Lbar')
def cls(r):
    k = TL[r].kind
    return 'ten' if k in TEN else 'five' if k in FIVE else 'mover' if k == 'nu^c/singlet' else 'gauge'
MOV = [r for r in ROOTS if cls(r) == 'mover']
H40 = [r for r in ROOTS if TL[r].kind in ('L', 'Lbar')]

# ---- run 1960: are the five places literally five chi? ----
from itertools import combinations
B = tick.day_vector()
say('day vector b =', B, ' <b,b> =', inner(B, B))
def gram(rs): return [[inner(a, b) for b in rs] for a in rs]
def vsum(rs):
    s = (0,) * 8
    for r in rs: s = add(s, r)
    return s
# (A) for each ten-type state (kind + gauge weight) the five roots, one per place
groups = defaultdict(dict)
for r in ROOTS:
    if cls(r) == 'ten': groups[(TL[r].kind, YG[r])][places(r)[0]] = r
say('(A) ten-type states (kind, gauge weight):', len(groups), ' each on all five places:', all(len(g) == 5 for g in groups.values()))
res = Counter()
for (k, y), g in groups.items():
    rs = [g[p] for p in PN]; G = gram(rs); off = {G[i][j] for i in range(5) for j in range(5) if i != j}
    s = vsum(rs); rel = 'b' if s == tuple(B) else '-b' if s == tuple(-x for x in B) else 'other'
    res[(k, tuple(sorted(off)), inner(s, s), rel, inner(s, B))] += 1
for k, v in sorted(res.items(), key=str): say('   kind, off-diagonal products, norm of sum, sum vs b, <sum,b>:', k, 'x', v)
# differences are the movers
ec = [g for (k, y), g in groups.items() if k == 'e^c'][0]; rs = [ec[p] for p in PN]
say('(A) the five e^c: day sums', [tick.day_sum(r) for r in rs], 'counts', [tick.counts(r) for r in rs])
say('    coordinates:', rs)
dif = [sub(a, b) for a in rs for b in rs if a != b]
say('    all 20 differences are roots:', all(d in INDEX for d in dif), ' and are exactly the 20 movers:', set(dif) == set(MOV))
allmov = Counter()
for (k, y), g in groups.items():
    d = {sub(g[p], g[q]) for p in PN for q in PN if p != q}; allmov[d == set(MOV)] += 1
say('    for every ten-type state the 20 differences are the 20 movers:', dict(allmov))
# tick on the five
say('(B) the tick on the five e^c: W e^c_k =', [pstr(act(W, r)) + ':' + TL[act(W, r)].kind for r in rs])
W6 = np.linalg.matrix_power(W, 6)
say('    W^6 orbit of e^c_1:', [pstr(act(np.linalg.matrix_power(W, 6 * j), rs[0])) + ':' + TL[act(np.linalg.matrix_power(W, 6 * j), rs[0])].kind for j in range(5)])
orb = Counter()
for r in ROOTS:
    o = [act(np.linalg.matrix_power(W, 6 * j), r) for j in range(5)]
    if len(set(o)) < 5: orb[('fixed by W^6', cls(r))] += 1; continue
    G = gram(o); orb[(cls(r), G[0][1], G[0][2], inner(vsum(o), vsum(o)))] += 1
say('(B) orbits of the turn of five W^6: (class, product with neighbour, with next neighbour, norm of sum):')
for k, v in sorted(orb.items(), key=str): say('   ', k, 'x', v)
# (C) all sets of five roots with all mutual products +1; which sum to +-b; five-type analog
nb = {r: {s for s in ROOTS if inner(r, s) == 1} for r in ROOTS}
cnt = 0; norms = Counter(); tob = []
for a in ROOTS:
    A = [x for x in nb[a] if INDEX[x] > INDEX[a]]
    for b_ in A:
        Bs = [x for x in A if INDEX[x] > INDEX[b_] and x in nb[b_]]
        for c in Bs:
            Cs = [x for x in Bs if INDEX[x] > INDEX[c] and x in nb[c]]
            for d in Cs:
                for e in Cs:
                    if INDEX[e] > INDEX[d] and e in nb[d]:
                        cnt += 1; s = vsum([a, b_, c, d, e]); norms[inner(s, s)] += 1
                        if s == tuple(B) or s == tuple(-x for x in B): tob.append((a, b_, c, d, e))
say('(C) sets of five roots with all mutual products +1:', cnt, ' norm of sum:', dict(norms))
say('    of these summing to +-b:', len(tob), ' kinds:', dict(Counter(tuple(sorted(TL[r].kind for r in q)) for q in tob)),
    ' one per place:', all(sorted(places(r)[0] for r in q if len(places(r)) == 1) == PN for q in tob))
# six pairwise +1?
six = 0
for q in tob:
    six += sum(1 for r in ROOTS if all(inner(r, x) == 1 for x in q))
say('    roots with product +1 to all five of such a set (a sixth):', six)
# (D) the five-bars: ten pairs; a five-type state on the ten pairs
g5 = defaultdict(dict)
for r in ROOTS:
    if cls(r) == 'five': g5[(TL[r].kind, YG[r])][places(r)] = r
r5 = Counter()
for (k, y), g in g5.items():
    rs5 = list(g.values()); G = gram(rs5); s = vsum(rs5)
    r5[(k, len(rs5), tuple(sorted(Counter(G[i][j] for i in range(len(rs5)) for j in range(len(rs5)) if i < j).items())), inner(s, s), inner(s, B))] += 1
say('(D) five-type states on the ten pairs: (kind, how many, products: count, norm of sum, <sum,b>):')
for k, v in sorted(r5.items(), key=str): say('   ', k, 'x', v)
lp = [g for (k, y), g in g5.items() if k == 'L' and TL[list(g.values())[0]].charge == 0][0]
say('    neutral L on pair {i,j} = e^c-type sum? product pattern with the five e^c: ', {''.join(p): [inner(r, x) for x in rs] for p, r in sorted(lp.items())})
# (E) all 256 orders: is b always a sum of five roots pairwise +1 ?
ok = 0; tot = 0
for o in tick.all_orders():
    bo = tick.day_vector(o); tot += 1
    c1 = [r for r in ROOTS if inner(r, bo) == 6]
    found = any(all(inner(x, y) == 1 for x, y in combinations(q, 2)) and vsum(q) == tuple(bo) for q in combinations(c1, 5)) if len(c1) <= 12 else None
    ok += bool(found)
say('(E) orders in which b is a sum of five roots with mutual products +1 (searched among roots with day sum 6):', ok, 'of', tot, ' roots with day sum 6 in the standard order:', len([r for r in ROOTS if inner(r, B) == 6]))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
