"""Run 1962: do the Higgs and the neutrinos take up the same slot? The ten neutral lepton-doublet roots on the ten pairs of places:
who is the Higgs-type root for whom. Exact integers. Preamble from run 1956. Writes only into this folder."""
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
from itertools import combinations
N0 = sorted([r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0], key=places)          # ten neutral doublet roots
LM = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge != 0}                    # charged partners
EC = {places(r)[0]: r for r in ROOTS if TL[r].kind == 'e^c'}
CH = [EC[p] for p in PN]
say('ten neutral doublet roots, pairs:', [''.join(places(r)) for r in N0])
say('all one kind of root: day sums', Counter(tick.day_sum(r) for r in N0), 'counts', Counter(tick.counts(r) for r in N0), 'gauge weights equal:', len({YG[r] for r in N0}) == 1)
# (1) who is Higgs for whom: a (as Higgs) joins e^c_k + charged partner of b
rel = {}
for a in N0:
    for b in N0:
        if a == b: continue
        hits = [k for k in PN if add(add(EC[k], LM[places(b)]), a) == (0,) * 8]
        rel[(places(a), places(b))] = hits
dis = [(p, q) for (p, q), h in rel.items() if h]
say('(1) ordered pairs (a as Higgs-type, b as lepton) with a charged-lepton join:', len(dis), ' all on disjoint pairs:', all(not set(p) & set(q) for p, q in dis),
    ' every disjoint pair joins:', all(bool(rel[(p, q)]) for (p, q) in rel if not set(p) & set(q)), ' symmetric:', all(bool(rel[(q, p)]) for p, q in dis))
say('    each root is Higgs-type for', Counter(sum(1 for (p, q) in dis if p == places(a)) for a in N0), 'leptons, and a lepton for', Counter(sum(1 for (p, q) in dis if q == places(a)) for a in N0), 'Higgs-type roots')
say('    the place of the e^c is the fifth place:', all(set(p) | set(q) | set(rel[(p, q)]) == set(PN) for p, q in dis))
# (2) the other relation: sharing a place -> a mover
sh = [(a, b) for a, b in combinations(N0, 2) if set(places(a)) & set(places(b))]
say('(2) unordered pairs sharing a place:', len(sh), ' difference is a mover:', all(sub(a, b) in INDEX and cls(sub(a, b)) == 'mover' for a, b in sh),
    ' disjoint:', 45 - len(sh), ' products: sharing', Counter(inner(a, b) for a, b in sh), ' disjoint', Counter(inner(a, b) for a, b in combinations(N0, 2) if not set(places(a)) & set(places(b))))
# (3) the up-type side uses the opposite; down-type too
def cnt(kindA, kindB, h):
    return sum(1 for a in ROOTS if TL[a].kind == kindA for b in ROOTS if TL[b].kind == kindB and add(add(a, b), h) == (0,) * 8)
h = N0[-1]; say('(3) joins made by the root on', places(h), ': e^c + L:', cnt('e^c', 'L', h), ' Q + d^c:', cnt('Q', 'd^c', h), ' Q + u^c with its opposite:', cnt('Q', 'u^c', neg(h)),
    ' nu^c/mover + L with its opposite:', sum(1 for m in MOV for b in ROOTS if TL[b].kind == 'L' and add(add(m, b), neg(h)) == (0,) * 8))
# (4) W and Z see every one of the ten alike
Wr = [r for r in ROOTS if TL[r].kind == 'W']
say('(4) each of the ten has a charged partner by a W root:', all(any(add(a, w) == LM[places(a)] for w in Wr) for a in N0), ' products with the two W roots:', Counter(tuple(sorted(inner(a, w) for w in Wr)) for a in N0))
# (5) with the five chi
say('(5) products with the five chi (by place 1,2,3,4,X):', {''.join(places(a)): [inner(a, c) for c in CH] for a in N0})
# (6) bits: do the ten differ only by a shift in time?
bt = {places(a): tick.bits(a) for a in N0}
def shift_of(x, y):
    return [s for s in range(30) if tuple(x[(t + s) % 30] for t in range(30)) == tuple(y)]
ref = bt[('4', 'X')]
say('(6) bits of each as a shift of the root on {4,X} (ticks):', {''.join(p): shift_of(ref, b) for p, b in bt.items()})
for p, b in bt.items(): say('     ', ''.join(p), sym(b))
# (7) symmetry: is there an element of E8's Weyl group fixing the gauge roots and swapping Higgs {4,X} with a neutrino {1,2}?
g = e8.reflection(sub(EC['1'], EC['4'])) @ e8.reflection(sub(EC['2'], EC['X']))
img = act(g, N0[-1])
say('(7) mirrors in the movers 1-4 and 2-X carry the root on {4,X} to', places(img), TL[img].kind, ' keep every gauge root:', all(act(g, r) == r for r in ROOTS if cls(r) == 'gauge'),
    ' keep the kind of every root:', all(TL[act(g, r)].kind == TL[r].kind for r in ROOTS), ' commute with the tick:', np.array_equal(g @ W, W @ g))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
