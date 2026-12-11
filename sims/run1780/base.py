"""Run 1780 shared objects (exact integers / fractions).

E8, labels and Tvec from run 1779's common.py (same Cartan matrix as tower/e8.py, checked);
the tick of the nine mirrors and the 256 orders from run 1778's structure.py (copied, not imported,
because those scripts run on import).
"""
import sys, itertools
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from math import gcd
from fractions import Fraction as Fr
from collections import defaultdict, Counter
from common import (roots, RS, pair8, unit, add, neg, theta, Q3, Y6, T2, room, colourless, matter, higgs,
                    Tvec, refl_node)
from tower import e8

def sub(a, b): return tuple(x - y for x, y in zip(a, b))

# ---------------- copies (trip order on nodes 6,7,8; run 1778 and 1779)
COPYLAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
def copy_of(v):
    t = (v[5], v[6], v[7])
    for k, lab in COPYLAB.items():
        if t == lab: return k
    return None
Mp = [v for v in roots if copy_of(v) is not None]          # M+ : the four sixteens (64)
assert len(Mp) == 64
Mpset = set(Mp)

def name(v):
    Q, Y, T = Fr(Q3(v), 3), Fr(Y6(v), 6), Fr(T2(v), 2)
    if T != 0:
        return {(Fr(2, 3), Fr(1, 6)): 'u', (Fr(-1, 3), Fr(1, 6)): 'd', (Fr(0), Fr(-1, 2)): 'nu',
                (Fr(-1), Fr(-1, 2)): 'e'}[(Q, Y)]
    return {(Fr(-2, 3), Fr(-2, 3)): 'uc', (Fr(1, 3), Fr(1, 3)): 'dc', (Fr(1), Fr(1)): 'ec', (Fr(0), Fr(0)): 'nuc'}[(Q, Y)]
def colour(v): return (pair8(unit(8, 0), v), pair8(unit(8, 2), v))
SECTOR = {'u': 'u', 'uc': 'u', 'd': 'd', 'dc': 'd', 'e': 'e', 'ec': 'e', 'nu': 'nu', 'nuc': 'nu'}
LEFT = ('u', 'd', 'e', 'nu'); PARTNER = {'u': 'uc', 'd': 'dc', 'e': 'ec', 'nu': 'nuc'}

def place_set(v):
    r = [x*5 for x in room(v)]
    return frozenset(i for i, x in enumerate(r) if x > 0)
def place_pair(v):
    S = place_set(v)
    if len(S) == 2: return tuple(sorted(S))
    if len(S) == 3: return tuple(sorted(set(range(5)) - S))
    raise ValueError(S)

Hset = set(higgs)
NEUTRAL = [v for v in higgs if Q3(v) == 0]
assert len(NEUTRAL) == 12
def weak_sign(v): return Fr(T2(v), 2)
# r^+_{jk}: neutral, T3 = +1/2 ; r^-_{jk} = -r^+_{jk}
RPLUS = {place_pair(v): v for v in NEUTRAL if weak_sign(v) == Fr(1, 2)}
RMINUS = {place_pair(v): v for v in NEUTRAL if weak_sign(v) == Fr(-1, 2)}
assert len(RPLUS) == 6 and all(RMINUS[p] == neg(RPLUS[p]) for p in RPLUS)

SIDES = [(1, 2), (1, 3), (2, 3)]
def comp(p): return tuple(sorted({1, 2, 3, 4} - set(p)))

# the join root for a left member of type X between copies a, b (run 1779's table), recomputed
def join_root(X, a, b):
    vs = [v for v in Mp if name(v) == X and copy_of(v) == a]
    out = set()
    for v in vs:
        for w in Mp:
            if copy_of(w) == b and name(w) == PARTNER[X]:
                s = add(v, w)
                if s in Hset and Q3(s) == 0: out.add(s)
    assert len(out) == 1, (X, a, b, out)
    return out.pop()
SIDE_ROOT = {X: {sd: join_root(X, *sd) for sd in SIDES + [(1, 4), (2, 4), (3, 4)]} for X in LEFT}

def hub(v): return v[3]          # node 4 coefficient (run 1778's hub level)

# ---------------- kinds of roots
CARRIERS = set()
for i in COPYLAB:
    for j in COPYLAB:
        if i != j:
            ci = [v for v in Mp if copy_of(v) == i]; cj = set(v for v in Mp if copy_of(v) == j)
            c = [r for r in roots if all(add(v, r) in cj for v in ci)]
            assert len(c) == 1; CARRIERS.add(c[0])
def kind(v):
    if v in Mpset: return 'matter+'
    if neg(v) in Mpset: return 'matter-'
    if v in Hset: return 'higgs0' if Q3(v) == 0 else 'higgs+-'
    if abs(v[5]) == 2: return 'triplet'
    if v in CARRIERS: return 'carrier'
    # SO(10) gauge roots (node-6 coefficient 0, not a carrier)
    col = colour(v) != (0, 0)
    if col and Q3(v) == 0 and Y6(v) == 0: return 'gluon'
    if col: return 'leptoquark'
    if T2(v) != 0: return 'W_L'
    return 'colourless-other'

# ---------------- the tick of the nine mirrors (run 1778 structure.py), all 256 orders
C9 = [[0]*9 for _ in range(9)]
for i in range(8):
    for j in range(8): C9[i][j] = e8.CARTAN[i][j]
C9[8][8] = 2; C9[8][7] = C9[7][8] = -1
EDGES9 = [(a-1, b-1) for a, b in e8.EDGES] + [(7, 8)]
def refl9(i, v):
    c = sum(C9[i][j]*v[j] for j in range(9))
    v = list(v); v[i] -= c; return tuple(v)
def order_from_orient(signs):
    before = {k: set() for k in range(9)}
    for (a, b), s in zip(EDGES9, signs):
        if s > 0: before[b].add(a)
        else: before[a].add(b)
    order = []; left = set(range(9))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order))
        order.append(nxt[0]); left.remove(nxt[0])
    return order
def T9(order, v):
    for i in order: v = refl9(i, v)
    return v
DELTA9 = tuple(theta) + (1,)
def frames_and_rings(order, vs):
    """f (frames a day) and ring (ticks until the E8 part first returns) for each root in vs."""
    out = {}
    for v in vs:
        w0 = tuple(v) + (0,); w = w0; ring = None
        for t in range(1, 31):
            w = T9(order, w)
            if ring is None and tuple(w[a] - w[8]*theta[a] for a in range(8)) == tuple(v): ring = t
        d = sub(w, w0); k = d[8]
        assert d == tuple(k*x for x in DELTA9)
        out[v] = (k, ring)
    return out
ALL_SIGNS = list(itertools.product((1, -1), repeat=8))
def hub_signs():
    """the order whose day vector is Tvec (f = <v, Tvec> on all 240)."""
    for s in ALL_SIGNS:
        o = order_from_orient(s)
        fr = frames_and_rings(o, list(roots)[:40])
        if all(fr[v][0] == pair8(Tvec, v) for v in fr):
            fr = frames_and_rings(o, roots)
            if all(fr[v][0] == pair8(Tvec, v) for v in fr): return s
    return None
