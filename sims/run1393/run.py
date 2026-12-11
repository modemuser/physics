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


ALLB = ALL
OUT = {}
DAT = {}
# =================================================================== 1. WHAT IS THE SAME IN ALL 256
tab = defaultdict(Counter)
rest_count = Counter()
phi_examples = {}
for bits in ALLB:
    order = topo(bits)
    c = word(order)
    L, t0 = c
    assert c_step(order, (3, -1, 2, 5, -2, 1, 0, 4)) == tuple(a + b for a, b in zip(e8.mat_apply(L, (3, -1, 2, 5, -2, 1, 0, 4)), t0))
    T = translation(order)
    d30 = apow(c, 30)
    assert d30 == (ID, T)
    S = tuple(sum(F(1 if bit else -1, 2) * JV[e][i] for e, bit in zip(EDGES9, bits)) for i in range(8))
    assert S == tuple(F(x) for x in T)
    tab['square of T'][P(T, T)] += 1
    # first pure shift
    x = AID; first = None
    for n in range(1, 31):
        x = then(x, c)
        if x[0] == ID and first is None: first = n
    tab['first number of turns that is a pure shift'][first] += 1
    # the turn on roots: the stack mirrors in the reverse order (run 1391's convention: frames = + pairing with T)
    rord = order[::-1]
    def turn_root(v):
        for j in rord: v = smir(j, v)
        return v
    stepf = {}; Wp = {}
    for r in R:
        v = turn_root(stack.of_pair(r, 0))
        Wp[r] = stack.w_of(v); stepf[r] = stack.frame_of(v)
    phi = tuple(int(x) for x in solve(C, [stepf[e8.node(j)] for j in range(8)]))
    assert all(stepf[r] == P(r, phi) for r in R) and phi in e8.ROOTSET
    # after thirty turns the frame is + pairing with T: by linearity sum over the powers
    ring_phi = []; x = phi
    Winv = {v: k for k, v in Wp.items()}
    for _ in range(30): ring_phi.append(x); x = Winv[x]
    okday = True
    for r in R:
        y = r; tot = 0
        for _ in range(30): tot += stepf[y]; y = Wp[y]
        okday &= (y == r and tot == P(r, T))
    tab['thirty turns bring every root back and move it by + its pairing with T'][okday] += 1
    sring = tuple(sum(v[i] for v in ring_phi) for i in range(8))
    tab['T is the sum of the thirty roots of the hop root ring (ring of thirty different roots)'][(sring == tuple(T)) and len(set(ring_phi)) == 30] += 1
    tab['frames a day of the hop root'][P(phi, T)] += 1
    # W keeps frames a day
    tab['the turn keeps every root frames a day'][all(P(Wp[r], T) == P(r, T) for r in R)] += 1
    # which mirror moves a frame number
    mv = set()
    for j in range(9):
        if any(stack.frame_of(smir(j, stack.of_pair(r, 0))) != 0 for r in R): mv.add(j)
    tab['the mirrors that move a frame number (0 is the closing node)'][tuple(sorted(mv))] += 1
    # the hop root by name
    pn = CARRNAME.get(phi) or CARRNAME.get(neg(phi)) and ('minus ' + CARRNAME[neg(phi)]) or short(phi)
    k_removed = tuple(j + 1 for j in range(8) if TH[j] != phi[j]) if all(TH[j] - phi[j] in (0, 1) for j in range(8)) else None
    tab['the hop root seen from the start of a turn'][pn] += 1
    tab['the hop root is the top root less the node roots'][str(k_removed)] += 1
    phi_examples.setdefault(pn, (list(phi), k_removed))
    tab['frame step at the start of a turn, by copy (copies 1 to 4; the set of steps of the sixteen)'][str([sorted({stepf[r] for r in copyset[k]}) for k in range(1, 5)])] += 1
    tab['roots that step at the start of a turn: (+1, -1, +2, -2)'][tuple(sum(1 for r in R if stepf[r] == s) for s in (1, -1, 2, -2))] += 1
    # rings
    seen = set(); lens = Counter(); okring = True
    for r in R:
        if r in seen: continue
        ring = [r]; y = Wp[r]
        while y != r: ring.append(y); y = Wp[y]
        seen.update(ring); lens[len(ring)] += 1
        f = P(r, T)
        okring &= (len(ring) == (30 // gcd(abs(f), 30) if f != 0 else len(ring)) and (f != 0 or len(ring) in (2, 3, 5)))
    tab['rings: (length, how many)'][tuple(sorted(lens.items()))] += 1
    tab['ring length is 30 over the common part of 30 and the frames a day; at rest 2, 3 or 5'][okring] += 1
    tab['how many roots at each frames a day, -6 to 6'][tuple(sum(1 for r in R if P(r, T) == f) for f in range(-6, 7))] += 1
    # powers
    def fixed_after(k):
        n = 0
        for r in R:
            y = r
            for _ in range(k): y = Wp[y]
            n += (y == r)
        return n
    tab['roots fixed by 15, 10, 6 turns'][(fixed_after(15), fixed_after(10), fixed_after(6))] += 1
    # the rest and its pieces
    rest = [r for r in R if P(r, T) == 0]
    for r in rest: rest_count[r] += 1
    comp = []; left = set(rest)
    while left:
        s = [left.pop()]; q = list(s)
        for u in q:
            for w in list(left):
                if P(u, w) != 0: left.discard(w); q.append(w); s.append(w)
        comp.append(len(q))
    tab['roots at rest and their pieces'][(len(rest), tuple(sorted(comp)))] += 1
    tab['the rest by kind'][tuple(sorted(Counter(where(r) for r in rest).items()))] += 1
    # the three parts
    e = {k: (1 if bits[JI[k]] else -1) for k in EDGES9}
    part1 = tuple(F(1, 2) * (e[(4, 5)] * JV[(4, 5)][i] + e[(4, 2)] * JV[(4, 2)][i]) for i in range(8))
    partc = tuple(F(1, 2) * (e[(1, 3)] * JV[(1, 3)][i] + e[(3, 4)] * JV[(3, 4)][i]) for i in range(8))
    partr = tuple(F(1, 2) * sum(e[k] * JV[k][i] for k in [(5, 6), (6, 7), (7, 8), (0, 8)]) for i in range(8))
    assert tuple(a + b + cc for a, b, cc in zip(part1, partc, partr)) == tuple(F(x) for x in T)
    if part1 == tuple(-x for x in D3Q): cls = 'minus the put-in charge direction'
    elif part1 == tuple(D3Q): cls = 'plus the put-in charge direction'
    elif part1 == tuple(-x for x in D3Q2): cls = 'minus the other charge-shaped direction (blind to slot 3)'
    elif part1 == tuple(D3Q2): cls = 'plus the other charge-shaped direction (blind to slot 3)'
    else: cls = 'other'
    tab['the first part of the day (the hub joins to nodes 2 and 5)'][cls] += 1
    tab['squares of the three parts (charge-shaped, colour, room)'][(fr(P(part1, part1)), fr(P(partc, partc)), fr(P(partr, partr)))] += 1
    tab['the colour part on the three colour slots'][tuple(frv(read_forces(partc))[:3])] += 1
    tab['the room part on the five places'][tuple(frv(read_room(partr)))] += 1
    tab['the weak pair reads'][tuple(sorted(abs(x) for x in read_forces(T)[3:]))] += 1
    b = read_room(T)
    ends = tuple(sorted(k for k in range(1, 5) if b[k] in (max(b[1:]), min(b[1:]))))
    tab['the two end copies of the ladder'][ends] += 1
    tab['hub coefficient of T (pairing with the hub direction)'][T[3]] += 1
    tab['mean hub level over a day is half the frames a day (hub coefficient 15)'][T[3] == 15] += 1
    tab['top root frames a day'][P(TH, T)] += 1
    fl = {k: sorted(P(r, T) for r in copyset[k]) for k in range(1, 5)}
    turned = tuple(sorted((j, k) for j in range(1, 5) for k in range(j + 1, 5) if fl[k] == sorted(-x for x in fl[j])))
    tab['pairs of copies whose frames a day are minus one another as lists'][turned] += 1
    tab['members at rest in each copy'][tuple(sum(1 for r in copyset[k] if P(r, T) == 0) for k in range(1, 5))] += 1
    # one turn on the two-slot members
    dest = []
    for k in range(1, 5):
        ds = Counter(where(Wp[mat[(k, m, cc)]]) for (m, cc) in TWOSLOT)
        dest.append(next(iter(ds)) if len(ds) == 1 else 'split')
    tab['after one turn the ten two-slot members of copies 1, 2, 3, 4 stand in'][tuple(dest)] += 1
    names_kept = all(ROW[Wp[mat[(k, m, cc)]]]['g'] == 'matter' and (ROW[Wp[mat[(k, m, cc)]]]['mem'], ROW[Wp[mat[(k, m, cc)]]]['col'] or '') == (m, cc) for k in range(1, 5) for (m, cc) in members)
    tab['one turn keeps every member name'][names_kept] += 1
    DAT[bits] = dict(order=order, c=c, T=T, phi=phi, cls=cls, ends=ends)
OUT['1_same_in_all_256'] = {k: {str(a): n for a, n in sorted(v.items(), key=lambda kv: -kv[1])} for k, v in tab.items()}
OUT['1_hop_roots'] = {k: {'root': v[0], 'top root less nodes': v[1]} for k, v in phi_examples.items()}
bykind = defaultdict(list)
for r in R: bykind[where(r)].append(rest_count[r])
OUT['1_at_rest_over_the_256'] = {
    'total (root, orientation) pairs at rest': sum(rest_count.values()),
    'roots never at rest': sum(1 for r in R if rest_count[r] == 0),
    'roots at rest in all 256': sum(1 for r in R if rest_count[r] == 256),
    'by kind: (roots, least, most, total orientations at rest)': {k: [len(v), min(v), max(v), sum(v)] for k, v in sorted(bykind.items())},
    'how many roots are at rest in n orientations: n -> roots': {str(k): v for k, v in sorted(Counter(rest_count[r] for r in R).items())},
    'members of copies: orientations at rest': {'%s%s copy %d' % (m, ('(' + cc + ')') if cc else '', k): rest_count[mat[(k, m, cc)]] for k in range(1, 5) for (m, cc) in members},
}

# ---- 1b. all 256 are one turn: moving a first node to the end is conjugation by its mirror
HUBOUT = tuple(1 if a == 4 or (a, b) in [(5, 6), (6, 7), (7, 8)] else 0 for a, b in EDGES9)
dist4 = {4: 0}; q = [4]
for n in q:
    for mm in adj[n]:
        if mm not in dist4: dist4[mm] = dist4[n] + 1; q.append(mm)
HUBORD = sorted(range(9), key=lambda n: (dist4[n], n))
assert bits_of(HUBORD) == HUBOUT and DAT[HUBOUT]['T'] == (3, 6, 8, 15, 10, 6, 3, 1)
okflip = 0; nflip = 0; okT = 0
reach = {HUBOUT: 0}; q = [HUBOUT]
for bits in ALLB:
    pos = {n: i for i, n in enumerate(DAT[bits]['order'])}
    for n in range(9):
        firsts = [pos[n] < pos[m] for m in adj[n]]
        if all(firsts) or not any(firsts):
            nb = bits_flip(bits, [e for e in EDGES9 if n in e])
            cc = then(then(AFF[n], DAT[bits]['c']), AFF[n])
            nflip += 1; okflip += (cc == DAT[nb]['c'])
            okT += (e8.mat_apply(AFF[n][0], DAT[bits]['T']) == DAT[nb]['T'])
for bits in q:
    pos = {n: i for i, n in enumerate(DAT[bits]['order'])}
    for n in range(9):
        firsts = [pos[n] < pos[m] for m in adj[n]]
        if all(firsts) or not any(firsts):
            nb = bits_flip(bits, [e for e in EDGES9 if n in e])
            if nb not in reach: reach[nb] = reach[bits] + 1; q.append(nb)
OUT['1b_one_turn'] = {
    'moves tested (an orientation with a node first or last among its neighbours)': nflip,
    'the new turn is the old one conjugated by that node mirror (as maps of the stack)': okflip,
    'the new day vector is the old one mirrored by that node (E8 part)': okT,
    'orientations reached from out from the hub by such moves': len(reach),
    'most moves needed': max(reach.values()),
    'orientations by moves needed': {str(k): v for k, v in sorted(Counter(reach.values()).items())},
}

# =================================================================== 2. THE 256 AS ONE THING
Ts = [DAT[b]['T'] for b in ALLB]
S2 = [[sum(F(t[i]) * t[j] for t in Ts) for j in range(8)] for i in range(8)]
J2 = [[64 * sum(JV[e][i] * JV[e][j] for e in EDGES9) for j in range(8)] for i in range(8)]


def hnf_det(vs):
    Mx = [list(map(int, v)) for v in vs]; n = 8; rk = 0; det = 1
    for cidx in range(n):
        while True:
            nz = [r for r in range(rk, len(Mx)) if Mx[r][cidx] != 0]
            if not nz: break
            p = min(nz, key=lambda r: abs(Mx[r][cidx]))
            Mx[rk], Mx[p] = Mx[p], Mx[rk]
            done = True
            for r in range(rk + 1, len(Mx)):
                if Mx[r][cidx] != 0:
                    qd = Mx[r][cidx] // Mx[rk][cidx]
                    Mx[r] = [a - qd * b for a, b in zip(Mx[r], Mx[rk])]
                    if Mx[r][cidx] != 0: done = False
            if done: break
        if any(Mx[r][cidx] != 0 for r in range(rk, len(Mx))):
            det *= abs(Mx[rk][cidx]); rk += 1
    return rk, det


def Q(x): return F(1, 4) * sum(P(x, JV[e]) ** 2 for e in EDGES9)
def maxf(x): return F(1, 2) * sum(abs(P(x, JV[e])) for e in EDGES9)


for r in R[:240:17]:
    assert Q(r) == F(sum(P(r, t) ** 2 for t in Ts), 256)
qkind = defaultdict(Counter)
for r in R: qkind[where(r) + ((' ' + ROW[r]['mem']) if ROW[r]['g'] == 'matter' else '')][(fr(Q(r)), fr(maxf(r)))] += 1
H_dir = H
box = {
    'different days': len(set(Ts)), 'all of square 30': all(P(t, t) == 30 for t in Ts),
    'sum of the 256 days': [sum(t[i] for t in Ts) for i in range(8)],
    'sum of T times T over the 256 equals 64 times the sum of J times J over the eight joins': S2 == J2,
    'squares of the eight join vectors': {JNAME[e]: fr(JSQ[e]) for e in EDGES9},
    'half-lengths squared of the box (a quarter of those)': {JNAME[e]: fr(F(JSQ[e], 4)) for e in EDGES9},
    'join vectors on the forces five': {JNAME[e]: frv(read_forces(JV[e])) for e in EDGES9},
    'join vectors on the room five': {JNAME[e]: frv(read_room(JV[e])) for e in EDGES9},
    'lattice spanned by the 256 days: (rank, index in the root lattice)': list(hnf_det(Ts)),
    'lattice spanned by the eight join vectors: (rank, index)': list(hnf_det([JV[e] for e in EDGES9])),
    'product of the nine marks': math.prod(MARK.values()),
    'every day has whole coefficients': all(all(x == int(x) for x in t) for t in Ts),
    'mean square of frames a day over the 256, summed over the 240 roots': fr(sum(Q(r) for r in R)),
    'mean square, values over the roots: value -> roots': {str(k): v for k, v in sorted(Counter(fr(Q(r)) for r in R).items(), key=lambda kv: float(F(kv[0])))},
    'by kind: (mean square of frames a day, largest frames a day over the 256) -> roots': {k: {str(a): n for a, n in sorted(v.items(), key=lambda kv: str(kv[0]))} for k, v in sorted(qkind.items())},
    'mean square for the hub direction, the charge direction (3Q), the top root': [fr(Q(H_dir)), fr(Q(D3Q)), fr(Q(TH))],
    'pairings of the top root with the eight join vectors': {JNAME[e]: fr(P(TH, JV[e])) for e in EDGES9},
    'pairings of the hub direction with the eight join vectors': {JNAME[e]: fr(P(H_dir, JV[e])) for e in EDGES9},
}
# frames a day of a few named things over the 256
named = {'the weak root (node 2)': e8.node(1), 'colour: node 1 root': e8.node(0), 'colour: node 3 root': e8.node(2), 'the top root': TH,
         'carrier 1->2 (node 7)': e8.node(6), 'carrier 2->3 (node 8)': e8.node(7), 'nu^c copy 1 (node 6)': e8.node(5), 'node 5 root': e8.node(4), 'the hub root (node 4)': e8.node(3),
         'e copy 1': mat[(1, 'e', '')], 'nu copy 1': mat[(1, 'nu', '')], 'nu copy 4': mat[(4, 'nu', '')], 'e^c copy 1': mat[(1, 'e^c', '')]}
box['frames a day over the 256, value -> orientations'] = {k: {str(a): n for a, n in sorted(Counter(P(v, t) for t in Ts).items())} for k, v in named.items()}
box['pairings with the eight join vectors'] = {k: {JNAME[e]: fr(P(v, JV[e])) for e in EDGES9 if P(v, JV[e]) != 0} for k, v in named.items()}
# sign changes of the box that are symmetries of E8
sym = []
for eps in itertools.product((1, -1), repeat=8):
    def f(x, eps=eps):
        return tuple(sum(F(ep) * F(P(x, JV[e]), JSQ[e]) * JV[e][i] for e, ep in zip(EDGES9, eps)) for i in range(8))
    imgs = [f(e8.node(j)) for j in range(8)]
    if all(all(x.denominator == 1 for x in v) and tuple(int(x) for x in v) in e8.ROOTSET for v in imgs):
        sym.append((eps, e8.mat_of(lambda v, f=f: tuple(int(x) for x in f(v)))))
gens = {'node 1 mirror': lin_of(lambda v: e8.mirror_node(0, v)), 'node 2 mirror': lin_of(lambda v: e8.mirror_node(1, v)),
        'top root mirror': lin_of(lambda v: e8.mirror_root(TH, v)), 'minus one': [[-x for x in row] for row in ID]}
grp16 = [ID]
for g in gens.values(): grp16 = grp16 + [matmul(g, x) for x in grp16]
symflips = [tuple(JNAME[e] for e, ep in zip(EDGES9, eps) if ep == -1) for eps, _ in sym]
box['sign changes of the eight join vectors that carry roots to roots'] = len(sym)
box['those sign changes, as the joins turned over'] = [list(x) for x in symflips]
box['they are exactly the sixteen made of node 1 mirror, node 2 mirror, top root mirror, minus one (the chain sixteen generators)'] = (len(grp16) == 16 and sorted(map(str, grp16)) == sorted(str(mx) for _, mx in sym))
box['single joins whose turning over is a mirror of E8'] = [x[0] for x in symflips if len(x) == 1]
box['classes of the 256 days under those symmetries'] = 256 // max(1, len(sym))
OUT['2_the_256_as_one_thing'] = box

# =================================================================== 3. ONE JOIN TURNED OVER
jt = defaultdict(Counter)
for bits in ALLB:
    d = DAT[bits]; order = d['order']; c = d['c']; T = d['T']
    pos = {n: i for i, n in enumerate(order)}
    cinv = inv_word(order)
    for e in EDGES9:
        a, b = e
        A = [n for n in order if n in side(a, b)]; B = [n for n in order if n not in side(a, b)]
        nb = bits_flip(bits, [e]); c2 = DAT[nb]['c']; T2 = DAT[nb]['T']
        mA, mB = word(A), word(B); iA, iB = inv_word(A), inv_word(B)
        if pos[a] < pos[b]:
            ok = (c == then(mA, mB)) and (c2 == then(mB, mA)) and (c2 == then(then(iA, c), mA)) and (c2 == then(then(mB, c), iB))
            conjT = e8.mat_apply(mA[0], T)
        else:
            ok = (c == then(mB, mA)) and (c2 == then(mA, mB)) and (c2 == then(then(iB, c), mB)) and (c2 == then(then(mA, c), iA))
            conjT = e8.mat_apply(mB[0], T)
        nm = JNAME[e]
        jt[nm + ': the turned-over turn is the old one conjugated by the turn of one side (either side)'][ok] += 1
        jt[nm + ': orders of the two sides own turns (first-named side, other side), as maps of the stack'][(aff_order(mA), aff_order(mB))] += 1
        sgn = 1 if bits[JI[e]] else -1
        jt[nm + ': new day = old day less (sign) the join vector'][tuple(F(x) for x in T2) == tuple(F(T[i]) - sgn * JV[e][i] for i in range(8))] += 1
        mirJ = tuple(F(T[i]) - 2 * F(P(T, JV[e]), JSQ[e]) * JV[e][i] for i in range(8))
        jt[nm + ': new day = old day mirrored in the join vector'][tuple(F(x) for x in T2) == mirJ] += 1
        jt[nm + ': new day = old day carried by the side turn (E8 part)'][tuple(conjT) == tuple(T2)] += 1
        diff = then(cinv, c2)            # first undo the old turn, then do the new
        jt[nm + ': new turn after the old one undone is a pure shift'][diff[0] == ID] += 1
        jt[nm + ': order of (new turn after the old one undone), E8 part'][order_of(diff[0])] += 1
        jt[nm + ': order of (new turn after the old one undone), in the stack (None: never comes round within 400)'][aff_order(diff)] += 1
        jt[nm + ': vectors kept by its E8 part (dimension)'][fixed_dim(diff[0])] += 1
OUT['3_one_join_turned_over'] = {k: {str(a): n for a, n in sorted(v.items(), key=lambda kv: -kv[1])} for k, v in jt.items()}


def lcm(xs):
    n = 1
    for x in xs: n = n * x // gcd(n, x)
    return n


side_orders = {}
for e in EDGES9:
    a, b = e
    A = [n for n in HUBORD if n in side(a, b)]; B = [n for n in HUBORD if n not in side(a, b)]
    side_orders[JNAME[e]] = {'first-named side nodes': sorted(A), 'order': aff_order(word(A)), 'other side nodes': sorted(B), 'order of other': aff_order(word(B)),
                             'join vector': frv(JV[e]), 'join vector is a whole shift of the stack': True}
OUT['3_sides'] = side_orders
long_arm = [(4, 5), (5, 6), (6, 7), (7, 8), (0, 8)]
OUT['3_long_arm'] = {
    'storey side orders along the long arm (joins 4-5, 5-6, 6-7, 7-8, closing-8)': [aff_order(word([n for n in HUBORD if n in (side(*e) if 0 not in side(*e) else set(range(9)) - side(*e))])) for e in long_arm],
    'the other sides (the places above)': [aff_order(word([n for n in HUBORD if n in (side(*e) if 0 in side(*e) else set(range(9)) - side(*e))])) for e in long_arm],
}
OUT['3_long_arm']['least common multiple of the storey sides'] = lcm(OUT['3_long_arm']['storey side orders along the long arm (joins 4-5, 5-6, 6-7, 7-8, closing-8)'])
OUT['3_long_arm']['least common multiple of the other sides'] = lcm(OUT['3_long_arm']['the other sides (the places above)'])
OUT['3_long_arm']['least common multiple of all sixteen side orders'] = lcm([v['order'] for v in side_orders.values()] + [v['order of other'] for v in side_orders.values()])

# =================================================================== 4. IS ONE FORCED: out from each node, and the two classes
NODEWORD = {0: 'the closing node', 1: 'node 1 (the floor, storey 1)', 2: 'node 2 (storey 2)', 3: 'node 3 (storey 3)', 4: 'node 4 (the hub, storey 4)',
            5: 'node 5 (storey 5)', 6: 'node 6 (storey 6)', 7: 'node 7 (storey 7)', 8: 'node 8 (the roof, storey 8)'}


def dist_from(k):
    dd = {k: 0}; q = [k]
    for n in q:
        for mm in adj[n]:
            if mm not in dd: dd[mm] = dd[n] + 1; q.append(mm)
    return dd


def heights(bits):
    """a count for each node: 0 at the closing node, one more for each join crossed to a node taken later, one less to one taken earlier."""
    pos = {n: i for i, n in enumerate(DAT[bits]['order'])}
    h = {0: 0}; q = [0]
    for n in q:
        for mm in adj[n]:
            if mm not in h: h[mm] = h[n] + (1 if pos[mm] > pos[n] else -1); q.append(mm)
    return h


def describe(bits):
    d = DAT[bits]; T = d['T']; b = read_room(T); fo = read_forces(T)
    h = heights(bits)
    Wphi = d['phi']
    return {'order': d['order'], 'T': list(T), 'forces five': frv(fo), 'room five': frv(b), 'first part': d['cls'],
            'weak slot read as nought': 3 if fo[3] == 0 else 4,
            'room places in order of arrival': list(b) == sorted(b) or list(b) == sorted(b, reverse=True),
            'copies 1 to 4 in order of arrival on the ladder': [b[k] for k in range(1, 5)] in (sorted(b[1:]), sorted(b[1:], reverse=True)),
            'end copies of the ladder': list(d['ends']), 'copy furthest from place 0': max(range(1, 5), key=lambda k: abs(b[k] - b[0])),
            'hub coefficient': T[3], 'top root frames a day': P(TH, T),
            'hop root from the start of a turn': CARRNAME.get(Wphi) or (CARRNAME.get(neg(Wphi)) and 'minus ' + CARRNAME[neg(Wphi)]) or short(Wphi),
            'heights (closing, nodes 1 to 8)': [h[k] for k in range(9)], 'height range': max(h.values()) - min(h.values())}


outk = {}
okform = 0
for k in range(9):
    dd = dist_from(k)
    bits = tuple(1 if dd[a] < dd[b] else 0 for a, b in EDGES9)
    T = DAT[bits]['T']
    form = reduce9({j: F(-MARK[j] * dd[j], 2) for j in range(9)})
    okform += (form == tuple(F(x) for x in T))
    de = describe(bits)
    de['in to this node gives minus this day'] = DAT[tuple(1 - x for x in bits)]['T'] == tuple(-x for x in T)
    outk['out from ' + NODEWORD[k]] = de
OUT['4_out_from_each_node'] = outk
OUT['4_out_from_node_k_day_is_minus_half_of_mark_times_distance (of 9)'] = okform
ca = [0, 7, 5, 2, 3]; cb = [8, 6, 4, 1]
X, Y = word(ca), word(cb)
bitsXY = bits_of(ca + cb); bitsYX = bits_of(cb + ca)
TOWERB = bits_of([1, 2, 3, 4, 5, 6, 7, 8, 0])
OUT['4_other_named_orders'] = {
    'the class of five first (closing, 7, 5, 2, 3), then the class of four (8, 6, the hub, 1)': describe(bitsXY),
    'the class of four first (the hub class), then the class of five': describe(bitsYX),
    'the tower numbering 1 to 8, then the closing node': describe(TOWERB),
    'out from the hub': describe(HUBOUT),
}
OUT['4_two_classes'] = {
    'no join inside a class': all((a in ca) != (b in ca) for a, b in EDGES9),
    'the five together are their own inverse (as a map of the stack)': then(X, X) == AID,
    'the four together are their own inverse': then(Y, Y) == AID,
    'five then four is the turn of that orientation': then(X, Y) == DAT[bitsXY]['c'],
    'four then five is the turn of the other': then(Y, X) == DAT[bitsYX]['c'],
    'day of five-then-four': list(DAT[bitsXY]['T']), 'day of four-then-five': list(DAT[bitsYX]['T']),
    'half the marks on the class of four, read in E8': frv(reduce9({j: F(MARK[j], 2) for j in cb})),
    'the five alone: vectors kept (dimension of E8 part)': fixed_dim(X[0]), 'the four alone: vectors kept': fixed_dim(Y[0]),
    'the five alone moves a frame number (it holds the closing mirror)': X[1] != ZERO,
}
hr = Counter(); cnt = defaultdict(Counter)
for bits in ALLB:
    h = heights(bits); rng = max(h.values()) - min(h.values()); hr[rng] += 1
    cnt[rng][DAT[bits]['cls']] += 1
OUT['4_height_range_over_256'] = {str(k): v for k, v in sorted(hr.items())}
OUT['4_first_part_by_height_range'] = {str(k): dict(v) for k, v in sorted(cnt.items())}
# how the properties sit together
both = Counter()
for bits in ALLB:
    d = DAT[bits]; b = read_room(d['T'])
    arr = list(b) == sorted(b) or list(b) == sorted(b, reverse=True)
    both[(d['cls'].split(' the ')[1] if ' the ' in d['cls'] else d['cls'], 'room in order of arrival' if arr else 'room not in order')] += 1
OUT['4_charge_and_arrival'] = {str(k): v for k, v in sorted(both.items())}
single = Counter()
for bits in ALLB:
    pos = {n: i for i, n in enumerate(DAT[bits]['order'])}
    srcs = [n for n in range(9) if all(pos[n] < pos[m] for m in adj[n])]
    snks = [n for n in range(9) if all(pos[n] > pos[m] for m in adj[n])]
    single[(len(srcs), len(snks))] += 1
OUT['4_orientations_by_(nodes first among neighbours, nodes last among neighbours)'] = {str(k): v for k, v in sorted(single.items())}

# =================================================================== appended (second execution): two checks that name what the first showed
# (a) the day is minus half of (mark times height), for every orientation
okh = sum(reduce9({j: F(-MARK[j] * h, 2) for j, h in heights(bits).items()}) == tuple(F(x) for x in DAT[bits]['T']) for bits in ALLB)
# (b) the plane turned by (new turn after the old one undone): how many roots lie in it; by name for out from the hub
planes = Counter(); hubnames = {}
for bits in ALLB:
    d = DAT[bits]; cinv = inv_word(d['order'])
    for e in EDGES9:
        diff = then(cinv, DAT[bits_flip(bits, [e])]['c'])
        Dm = [[diff[0][i][j] - ID[i][j] for j in range(8)] for i in range(8)]
        cols = [tuple(Dm[i][j] for i in range(8)) for j in range(8)]
        rk = rank_of(cols)
        inpl = [r for r in R if rank_of(cols + [r]) == rk]
        fixedpt = None
        planes[(rk, len(inpl), all(P(a, b) in (2, -2, 1, -1) for a in inpl for b in inpl))] += 1
        if bits == HUBOUT: hubnames[JNAME[e]] = sorted(short(r) for r in inpl)
OUT['5_appended'] = {
    'the day is minus half of (mark times height), read in E8 (of 256)': okh,
    'the turn of order three between two neighbouring orientations: (dimension of what it moves, roots in that plane, they are one triangle) -> cases of 2048': {str(k): v for k, v in planes.items()},
    'out from the hub: the six roots of that plane, for each join turned over': hubnames,
}

# =================================================================== appended (third execution): the sixteen classes by name
INNER = [(3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]


def klass(bits):
    pat = tuple(bits[JI[e]] for e in INNER)
    return min(pat, tuple(1 - x for x in pat))


cl = defaultdict(list)
for bits in ALLB: cl[klass(bits)].append(bits)
okcl = True
for k, bl in cl.items():
    T0 = DAT[bl[0]]['T']
    imgs = {tuple(e8.mat_apply(g, T0)) for g in grp16}
    okcl &= (imgs == {tuple(DAT[b]['T']) for b in bl})
namedb = {'out from ' + NODEWORD[k]: tuple(1 if dist_from(k)[a] < dist_from(k)[b] else 0 for a, b in EDGES9) for k in range(9)}
namedb['the tower numbering'] = TOWERB; namedb['the class of four first'] = bitsYX; namedb['the class of five first'] = bitsXY
percl = {}
for k, bl in sorted(cl.items()):
    percl[str(k)] = {'orientations': len(bl), 'named orders in it': sorted(n for n, b in namedb.items() if klass(b) == k),
                     'first part of the day': dict(Counter(DAT[b]['cls'] for b in bl)),
                     'height ranges': dict(Counter(max(heights(b).values()) - min(heights(b).values()) for b in bl)),
                     'end copies of the ladder': dict(Counter(str(DAT[b]['ends']) for b in bl)),
                     'hub coefficient (size)': sorted({abs(DAT[b]['T'][3]) for b in bl}),
                     'room in order of arrival': sum(1 for b in bl if list(read_room(DAT[b]['T'])) in (sorted(read_room(DAT[b]['T'])), sorted(read_room(DAT[b]['T']), reverse=True)))}
OUT['6_appended_classes'] = {
    'classes by the five inner joins (3-4, 4-5, 5-6, 6-7, 7-8) up to turning all five over': len(cl),
    'each class is one day carried by the sixteen symmetries (node 1, node 2, top root mirrors, minus one)': okcl,
    'by class': percl,
}

json.dump(OUT, open('sims/run1393/results.json', 'w'), indent=1, ensure_ascii=False, default=str)
print('written')
