"""run1393: all orientations at once. Exact (integers, Fractions). Run from the repo root:
  .venv/bin/python sims/run1393/run.py   (writes sims/run1393/results.json)
COPIED: lines 12 to 183 of sims/run1389/run.py (setup, the two fives' wires, reflect, topo, c_step, translation,
bits_of, matrices), its marks, side(), reduce9 and join vectors; run 1391's stack helpers (smir, copynum, short);
run 1392's where/grp, the members by copy, the ladder loop. All read first.
PUT IN: the nine mirrors, each once a turn; the sign (frames a day of a root = + its pairing with T, T what thirty
turns move every point by); the atlas's names. NOT put in: an order. No mass, no measurements, no gates."""
from fractions import Fraction as F
from collections import Counter, defaultdict
import sys, json, itertools, math
sys.path.insert(0, '.')
from tower import e8, wires, charges, days, standard_model as sm

R = e8.ROOTS
P = e8.pair
C = e8.CARTAN
OUT = {}


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else str(x)


def frv(v):
    return [fr(x) for x in v]


def solve(M, y):
    n = len(M)
    A = [[F(x) for x in M[i]] + [F(y[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))


def rank_of(vs, width=8):
    M = [[F(x) for x in v] for v in vs]
    rk = 0
    for c in range(width):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


M = sm.build()
FL, RL, COPY = M['FL'], M['RL'], M['COPY']
rows = M['rows']
ROW = {R[r['i']]: r for r in rows}

N_F = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]     # chain 1,3,4,2
FW = sm._traceless_wires(N_F)


def labvalue(lab, k):
    kr, (kind, t) = lab
    if kind == 'set':
        return F(1 if k in t else 0) - F(kr, 5)
    if kind == 'pair':
        return F(1) if k == t[0] else (F(-1) if k == t[1] else F(0))
    return F(0)


RV = []
for k in range(5):
    y = [labvalue(RL[e8.node(j)], k) for j in range(8)]
    RV.append(solve(C, y))
for r in R:
    assert all(P(r, RV[k]) == labvalue(RL[r], k) for k in range(5))
    assert all(P(r, FW[k]) == labvalue(FL[r], k) for k in range(5))


def read_forces(d):
    dif = [P(d, n) for n in N_F]
    a0 = F(4 * dif[0] + 3 * dif[1] + 2 * dif[2] + dif[3], 5)
    a = [a0]
    for i in range(4):
        a.append(a[-1] - dif[i])
    assert sum(a) == 0
    return tuple(a)


def read_room(d):
    return tuple(P(d, w) for w in RV)


def d_from_forces(a):
    return tuple(sum(F(a[k]) * FW[k][i] for k in range(5)) for i in range(8))


def d_from_room(b):
    return tuple(sum(F(b[k]) * RV[k][i] for k in range(5)) for i in range(8))


EDGES9 = e8.EDGES + [(0, 8)]       # node 0 = the closing node, hung on node 8


def reflect(j, v):
    return e8.mirror_node(j - 1, v) if j >= 1 else tuple(e8.add(e8.mirror_root(e8.THETA, v), e8.THETA))


def topo(orient):
    nodes = list(range(9)); succ = defaultdict(list); indeg = {n: 0 for n in nodes}
    for (a, b), o in zip(EDGES9, orient):
        u, w = (a, b) if o else (b, a)
        succ[u].append(w); indeg[w] += 1
    order = []; ready = sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        n = ready.pop(0); order.append(n)
        for w in succ[n]:
            indeg[w] -= 1
            if indeg[w] == 0: ready.append(w)
    assert len(order) == 9
    return order


def c_step(order, v):
    for j in order: v = reflect(j, v)
    return v


def translation(order):
    v = (0,) * 8
    for _ in range(30): v = c_step(order, v)
    w = (3, -1, 2, 5, -2, 1, 0, 4); x = w
    for _ in range(30): x = c_step(order, x)
    assert tuple(a - b for a, b in zip(x, w)) == tuple(v)
    return tuple(v)


def bits_of(order):
    pos = {n: i for i, n in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDGES9)


ALL = list(itertools.product((0, 1), repeat=8))


def fund(j): return solve(C, [1 if i == j else 0 for i in range(8)])


H = tuple(int(x) for x in fund(3))
assert P(H, H) == 30
ZERO = (0,) * 8
BASIS = [e8.node(j) for j in range(8)]
ID = [[1 if i == j else 0 for j in range(8)] for i in range(8)]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]


def mat_of_nodes(nodes):
    """the matrix of: apply the mirrors of these nodes (1..8), first listed first."""
    def f(v):
        for j in nodes: v = e8.mirror_node(j - 1, v)
        return v
    return e8.mat_of(f)


def order_of(Mx, limit=400):
    A = Mx; n = 1
    while A != ID:
        A = matmul(A, Mx); n += 1
        if n > limit: return None
    return n


def fixed_dim(Mx):
    return 8 - rank_of([[Mx[i][j] - ID[i][j] for j in range(8)] for i in range(8)])


def neg(v): return tuple(-x for x in v)


# END OF THE PART COPIED FROM sims/run1389/run.py
# ================================================================== run 1393 proper
from tower import stack
from math import gcd
TH = e8.THETA
IDX = e8.INDEX
# ---- marks, sides, join vectors (copied from run 1389)
MARK = {0: 1, 1: 2, 2: 3, 3: 4, 4: 6, 5: 5, 6: 4, 7: 3, 8: 2}
adj = defaultdict(list)
for a, b in EDGES9: adj[a].append(b); adj[b].append(a)


def side(a, b):
    seen = {a}; q = [a]
    for n in q:
        for m in adj[n]:
            if m not in seen and not (n == a and m == b): seen.add(m); q.append(m)
    return seen


def reduce9(x):
    return tuple(F(x.get(k, 0)) - F(x.get(0, 0)) * MARK[k] for k in range(1, 9))


JV = {e: reduce9({k: MARK[k] for k in side(*e)}) for e in EDGES9}
JI = {e: i for i, e in enumerate(EDGES9)}
JSQ = {e: P(JV[e], JV[e]) for e in EDGES9}
assert all(P(JV[e], JV[f]) == (MARK[e[0]] * MARK[e[1]] if e == f else 0) for e in EDGES9 for f in EDGES9)
assert all(x == int(x) for e in EDGES9 for x in JV[e])
JNAME = {(1, 3): 'join 1-3', (3, 4): 'join 3-4', (4, 2): 'join 4-2', (4, 5): 'join 4-5', (5, 6): 'join 5-6', (6, 7): 'join 6-7', (7, 8): 'join 7-8', (0, 8): 'join closing-8'}

# ---- names (copied from runs 1391, 1392)
LAB = sm.LAB
LABN = {t: i + 1 for i, t in enumerate(LAB)}
CAR = M['carrier_root']


def copynum(r):
    t = COPY.get(r)
    if t is None: return None, False
    if t in LABN: return LABN[t], False
    return LABN[tuple(-x for x in t)], True


def short(r):
    row = ROW[r]; g = row['g']; k, mir = copynum(r)
    col = row['col'] or ''
    if g == 'matter':
        s = '%s%s copy %d' % (row['mem'], ('(' + col + ')') if col else '', k)
        return ('mirror of ' + s) if mir else s
    if g == 'carriers': return 'carrier: ' + row['name'].split(' (')[0] + ' [' + (col or '') + '] #%d' % row['i']
    return '%s: %s #%d' % (g, row['name'], row['i'])


GN = {'leptoquark': 'slab 4', 'slab5': 'slab 5', 'weakpair': 'Higgs-shaped', 'coltrip': 'triplet of a ten', 'nocharge': 'carrier between copies'}


def grp(x):
    g = ROW[x]['g']
    if g == 'carriers': return "colour's six" if ROW[x]['name'].startswith('colour') else 'the weak pair'
    return GN.get(g, g)


def where(x):
    k, mir = copynum(x)
    if ROW[x]['g'] == 'matter': return ('mirror ' if mir else '') + 'copy %d' % k
    return grp(x)


mat = {}
for r in R:
    t = COPY.get(r)
    if t in LABN: mat[(LABN[t], ROW[r]['mem'], ROW[r]['col'] or '')] = r
members = sorted({(m, c) for (_, m, c) in mat})
copyset = {k: [mat[(k, m, c)] for (m, c) in members] for k in range(1, 5)}
TWOSLOT = [(m, c) for (m, c) in members if m in ('u', 'd', 'u^c', 'e^c')]
assert len(members) == 16 and len(TWOSLOT) == 10
CARR = {(LABN[a], LABN[b]): R[CAR[(a, b)]] for a, b in itertools.permutations(LAB, 2)}
CARRNAME = {v: 'carrier from copy %d to copy %d' % k for k, v in CARR.items()}

D3Q = d_from_forces((-1, -1, -1, 3, 0))
assert all(P(r, D3Q) == 3 * charges.electric(r) for r in R)
D3Q2 = d_from_forces((-1, -1, -1, 0, 3))          # the other charge-shaped direction


# ---- maps of the stack on points: x -> Mx + t
def lin_of(f): return e8.mat_of(f)
AFF = {j: (lin_of(lambda v, j=j: e8.mirror_node(j - 1, v)), ZERO) for j in range(1, 9)}
AFF[0] = (lin_of(lambda v: e8.mirror_root(TH, v)), tuple(TH))
AID = (ID, ZERO)


def then(f, g):
    """first f, then g."""
    return (matmul(g[0], f[0]), tuple(a + b for a, b in zip(e8.mat_apply(g[0], f[1]), g[1])))


def word(nodes):
    m = AID
    for j in nodes: m = then(m, AFF[j])
    return m


def inv_word(nodes): return word(list(nodes)[::-1])


def aff_order(m, limit=400):
    x = m; n = 1
    while x != AID:
        x = then(x, m); n += 1
        if n > limit: return None
    return n


def apow(m, k):
    x = AID
    for _ in range(k): x = then(x, m)
    return x


def smir(j, v): return stack.mirror(stack.C9, (j - 1) if j >= 1 else 8, v)


def bits_flip(bits, es):
    return tuple((1 - b) if e in es else b for e, b in zip(EDGES9, bits))


