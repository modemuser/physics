"""Run 1961: the five chi asked further: the six further roots, the five as mirrors, one chi as the reader, the old labels.
Exact integers. Preamble from run 1956. Writes only into this folder."""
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
from itertools import combinations, permutations
B = tuple(tick.day_vector())
CH = sorted([r for r in ROOTS if TL[r].kind == 'e^c'], key=lambda r: IDX[places(r)[0]])
assert tuple(-x for x in B) == tuple(sum(c[i] for c in CH) for i in range(8))
# 1 the six further roots
six = [r for r in ROOTS if all(inner(r, c) == 1 for c in CH)]
say('(1) roots with product +1 to all five:', len(six), Counter((TL[r].kind, pstr(r), tick.day_sum(r), tick.counts(r)) for r in six))
say('    their mutual products:', Counter(inner(a, b) for a, b in combinations(six, 2)), ' old labels:', Counter(OLD[r].kind if hasattr(OLD[r], 'kind') else str(OLD[r]) for r in six))
say('    products of every root with the five, as a sorted pattern -> count:')
pat = Counter((tuple(sorted(inner(r, c) for c in CH)), cls(r)) for r in ROOTS)
for k, v in sorted(pat.items()): say('      ', k, v)
# 2 one chi as the reader
ok5 = all(sum(inner(act(WP[t], r), CH[0]) for t in range(5)) == -tick.day_sum(r) for r in ROOTS)
say('(2) sum over FIVE ticks of <W^t alpha, chi_1> = -(day sum) for all 240:', ok5)
say('    <theta, chi_k> =', [inner(THETA, c) for c in CH], ' theta label:', TL[tuple(THETA)].kind, pstr(tuple(THETA)), ' day sum of theta', tick.day_sum(tuple(THETA)))
dif = Counter()
for r in ROOTS:
    g = tick.bits(r); h = tuple(-inner(act(WP[t], r), CH[0]) for t in range(30))
    dif[(sum(g) * 6 == sum(h) * 1 * 6 // 6 * 6, )] += 1
say('    thirty-tick sum of the chi_1 reading = 6 x day sum:', all(sum(-inner(act(WP[t], r), CH[0]) for t in range(30)) == 6 * tick.day_sum(r) for r in ROOTS))
# theta as a combination: 6 theta + sum? is theta - (-b/5)... solve theta = sum c_k chi_k + rest
say('    <theta, b> =', inner(THETA, B), '  theta + chi_k a root?', [add(tuple(THETA), c) in INDEX for c in CH], ' theta - chi_k a root?', [sub(tuple(THETA), c) in INDEX for c in CH])
# 3 the five as mirrors
def refl(v): return e8.reflection(v)
M = np.eye(8, dtype=np.int64)
for c in CH: M = M @ refl(c)
say('(3) product of the five mirrors in ring order: order', e8.matrix_order(M), ' commutes with W:', np.array_equal(M @ W, W @ M), ' fixes b:', act(M, B) == B if False else tuple(int(x) for x in M @ np.array(B)) == B)
ords = Counter()
for p in permutations(range(5)):
    N = np.eye(8, dtype=np.int64)
    for i in p: N = N @ refl(CH[i])
    ords[e8.matrix_order(N)] += 1
say('    orders over all 120 orderings:', dict(ords))
G = [[inner(a, b) for b in CH] for a in CH]
say('    Gram of the five:', G[0], ' -> mirrors pairwise of order', e8.matrix_order(refl(CH[0]) @ refl(CH[1])))
# with signs alternated can they be a Coxeter diagram? chi_1, -chi_2: product -1
# span and what is perpendicular to all five
perp = [r for r in ROOTS if all(inner(r, c) == 0 for c in CH)]
say('    roots perpendicular to all five:', len(perp), Counter(cls(r) for r in perp), Counter(TL[r].kind for r in perp))
# 4 the old labels: the five in old labels, and the old analog
say('(4) the five chi in the old labels:', [str(OLD[c]) for c in CH])
say('    the six further roots in old labels:', [str(OLD[r]) for r in six])
# 5 thirty = 5*2 + 20*1; the classes of counts as products with the five
tab = defaultdict(Counter)
for r in ROOTS: tab[tick.counts(r)][tuple(sorted(-inner(r, c) for c in CH))] += 1
say('(5) class of counts (E, Q) -> products with the five (sorted, sign as in f) : count')
for k in sorted(tab): say('      ', k, dict(tab[k]))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
