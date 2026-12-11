import sys, json, itertools, math
from fractions import Fraction as F
from collections import Counter, defaultdict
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


# END OF COPIED SETUP

# ================================================================== run 1391 proper: the machine's step
from tower import stack
from math import gcd
OUT = {}
adj = defaultdict(list)
for a, b in EDGES9: adj[a].append(b); adj[b].append(a)
dist = {4: 0}; _q = [4]
for n in _q:
    for mm in adj[n]:
        if mm not in dist: dist[mm] = dist[n] + 1; _q.append(mm)
ORD = sorted(range(9), key=lambda n: (dist[n], n))          # out from the hub: 4; 2,3,5; 1,6; 7; 8; 0 (closing)
assert ORD == [4, 2, 3, 5, 1, 6, 7, 8, 0]
T = translation(ORD)
assert T == (3, 6, 8, 15, 10, 6, 3, 1)
TH = e8.THETA
LAB = sm.LAB
LABN = {t: i + 1 for i, t in enumerate(LAB)}
CAR = M['carrier_root']


def copynum(r):
    t = COPY.get(r)
    if t is None: return None, False
    if t in LABN: return LABN[t], False
    return LABN[tuple(-x for x in t)], True


def short(r):          # copied from run 1390
    row = ROW[r]; g = row['g']; k, mir = copynum(r)
    col = row['col'] or ''
    if g == 'matter':
        s = '%s%s copy %d' % (row['mem'], ('(' + col + ')') if col else '', k)
        return ('mirror of ' + s) if mir else s
    if g == 'carriers': return 'carrier: ' + row['name'].split(' (')[0] + ' [' + (col or '') + '] #%d' % row['i']
    return '%s: %s #%d' % (g, row['name'], row['i'])


def memname(r):
    row = ROW[r]
    return (row['mem'], row['col'] or '') if row['g'] == 'matter' else None


def ip(v, w): return sum(F(v[i]) * F(w[j]) * C[i][j] for i in range(8) for j in range(8))


# ---- the nine mirrors on stack roots (nine-vectors): index 0..7 nodes 1..8, 8 the closing node
def smir(j, v): return stack.mirror(stack.C9, (j - 1) if j >= 1 else 8, v)


def turn_root(v, order):
    for j in order: v = smir(j, v)
    return v


RORD = ORD[::-1]              # on a root: closing first, hub last (see lab notes: the sign of T)
def step(v): return turn_root(v, RORD)


def E(v): return stack.w_of(v)
def fr_(v): return stack.frame_of(v)


# check the convention: thirty steps move a root by + pairing with T
okc = True
for r in R:
    v = stack.of_pair(r, 0)
    for _ in range(30): v = step(v)
    okc &= (E(v) == r and fr_(v) == P(r, T))
assert okc
# and the other order gives minus
okm = True
for r in R[:40]:
    v = stack.of_pair(r, 0)
    for _ in range(30): v = turn_root(v, ORD)
    okm &= (E(v) == r and fr_(v) == -P(r, T))
OUT['0_convention'] = {'root order closing-first..hub-last gives +pairing with T after 30 (240 of 240)': okc,
                       'root order hub-first..closing-last gives minus (40 checked)': okm, 'order on points': ORD, 'T': list(T)}

f_of = {r: P(r, T) for r in R}
hub = {r: r[3] for r in R}


# END OF THE PART COPIED FROM sims/run1391/run.py (lines 1 to 264)

# ================================================================== run 1392 proper: the fourth copy
OUT = {}
GN = {'leptoquark': 'slab 4', 'slab5': 'slab 5', 'weakpair': 'Higgs-shaped', 'coltrip': 'triplet of a ten', 'nocharge': 'carrier between copies'}


def grp(x):
    g = ROW[x]['g']
    if g == 'carriers': return "colour's six" if ROW[x]['name'].startswith('colour') else 'the weak pair'
    return GN.get(g, g)


def where(x):          # copied from run 1391, with plain group names
    k, mir = copynum(x)
    if ROW[x]['g'] == 'matter': return ('mirror ' if mir else '') + 'copy %d' % k
    return grp(x)


def mir9(g, v):        # copied from run 1391
    c = stack.form(stack.C9, v, g)
    return tuple(a - c * b for a, b in zip(v, g))


mat = {}
for r in R:
    t = COPY.get(r)
    if t in LABN: mat[(LABN[t], ROW[r]['mem'], ROW[r]['col'] or '')] = r
members = sorted({(m, c) for (_, m, c) in mat})
copyset = {k: [mat[(k, m, c)] for (m, c) in members] for k in range(1, 5)}
CARR = {(LABN[a], LABN[b]): R[CAR[(a, b)]] for a, b in itertools.permutations(LAB, 2)}
room = {r: read_room(r) for r in R}

# ---------------------------------------------------------------- 1. the fourth copy in the stack
GEN = [7, 8, 0]
def orbit_stack(v0):
    seen = {v0}; todo = [v0]
    while todo:
        v = todo.pop()
        for j in GEN:
            w = smir(j, v)
            if w not in seen: seen.add(w); todo.append(w)
    return seen
def Wturn(v):
    for j in GEN: v = smir(j, v)
    return v
done = set(); orbs = []
for r in R:
    if r in done: continue
    o = orbit_stack(stack.of_pair(r, 0))
    es = [E(v) for v in o]
    assert len(set(es)) == len(es)
    done |= set(es); orbs.append(sorted(o))
one_to_one = all(len({E(v) for v in o}) == len(o) for o in orbs)
def orb_kind(o):
    ws = Counter(where(E(v)) for v in o)
    return ', '.join('%s x%d' % kv for kv in sorted(ws.items()))
# orbits of the turn alone
doneW = set(); orbW = []
for r in R:
    if r in doneW: continue
    v0 = stack.of_pair(r, 0); o = [v0]; v = Wturn(v0)
    while v != v0: o.append(v); v = Wturn(v)
    doneW |= {E(x) for x in o}; orbW.append(o)
# a matter orbit, by copy and frame
def frames_by_copy(o):
    return sorted((where(E(v)), fr_(v)) for v in o)
mo = Counter(); mirro = Counter()
for o in orbs:
    if len(o) == 4 and ROW[E(o[0])]['g'] == 'matter':
        fb = frames_by_copy(o); base = min(f for _, f in fb)
        key = tuple((w, f - dict(fb).get('copy 1', dict(fb).get('mirror copy 1'))) for w, f in fb)
        (mirro if 'mirror' in fb[0][0] else mo)[key] += 1
        names = {memname(E(v)) for v in o}
        assert len(names) == 1
# the tens and carriers: frame against the room's label
def place_word(r):
    b = room[r]
    return 'places ' + ','.join('%s' % fr(x) for x in b)
ten_fr = Counter(); car_fr = {}
for o in orbs:
    if len(o) == 6:
        for v in o:
            b = room[E(v)]; touches4 = (b[4] != b[1] or b[4] != b[2] or b[4] != b[3]) and (sorted(b[1:]).count(b[4]) == 2)
            ten_fr[(grp(E(v)), 'pair holds place 4' if sorted(b[1:]).count(b[4]) == 2 and b[4] != sorted(b[1:])[0] or (sorted(b[1:]).count(b[4]) == 2 and False) else 'x', fr_(v) - min(fr_(x) for x in o))] += 0
    if len(o) == 12:
        for (a, b_), c in CARR.items():
            v = next(x for x in o if E(x) == c); car_fr['%d->%d' % (a, b_)] = fr_(v)
ten_tab = Counter()
for o in orbs:
    if len(o) == 6:
        for v in o:
            b = room[E(v)]
            # which two of places 1..4 stand apart from the other two
            vals = b[1:]; hi = max(vals)
            pair = tuple(i + 1 for i in range(4) if vals[i] == hi)
            if len(pair) != 2: pair = tuple(i + 1 for i in range(4) if vals[i] != hi)
            ten_tab[(grp(E(v)), 'holds place 4' if 4 in pair else 'among places 1, 2, 3', fr_(v))] += 1
# the tilted count
x0 = d_from_room((0, F(1, 4), F(1, 4), F(1, 4), F(-3, 4)))
def tilt_ok(s):
    return all(len({F(fr_(v)) + s * ip(E(v), x0) for v in o}) == 1 for o in orbs)
# no shift moves the fourth alone
difs = []
for k in (1, 2, 3):
    difs += [e8.sub(x, copyset[k][0]) for x in copyset[k][1:]]
difs4 = [e8.sub(x, copyset[4][0]) for x in copyset[4][1:]]
OUT['1_orbits'] = {
    'group of the mirrors of nodes 7, 8, closing: orbits on the 240 (size: count)': dict(sorted(Counter(len(o) for o in orbs).items())),
    'number of orbits': len(orbs),
    'orbit kinds (what: count)': dict(sorted(Counter((len(o), orb_kind(o)) for o in orbs).items(), key=str)) and {str(k): v for k, v in sorted(Counter((len(o), orb_kind(o)) for o in orbs).items(), key=str)},
    'each stack orbit has one root for each E8 part (no two frames of one root joined)': one_to_one,
    'the turn (7, 8, closing) alone: orbits (size: count)': dict(sorted(Counter(len(o) for o in orbW).items())), 'the turn alone: number of orbits': len(orbW),
    'matter orbit: (copy, frame less the frame of copy 1): count of orbits': {str(k): v for k, v in mo.items()},
    'mirror orbit: (copy, frame less the frame of mirror copy 1): count of orbits': {str(k): v for k, v in mirro.items()},
    'orbit of twelve: carrier a->b stands at frame (a->... from frame 0 of 1->2)': car_fr,
    'orbits of six: (kind, pair of places, frame): roots': {str(k): v for k, v in sorted(ten_tab.items(), key=str)},
    'tilted count n + pairing with a quarter of node 6 direction is one number on every orbit': tilt_ok(1),
    'tilted count n - pairing ...': tilt_ok(-1),
    'x0 read on the room': frv(read_room(x0)), 'x0 read on the forces': frv(read_forces(x0)), 'x0 node coefficients': frv(x0),
    'tilted count of the same-named member in copies 1, 2, 3, 4 at frame 0 (two-slot member u, first colour)': None,
    'rank of the differences inside copies 1, 2, 3': rank_of(difs), 'rank of the differences inside all four copies': rank_of(difs + difs4),
}
sgn_t = 1 if tilt_ok(1) else -1
OUT['1_orbits']['tilted count of the same-named member in copies 1, 2, 3, 4 at frame 0 (two-slot member u, first colour)'] = \
    {'%s %s' % (m, c): [fr(sgn_t * ip(mat[(k, m, c)], x0)) for k in range(1, 5)] for (m, c) in members}
# two ways from third to fourth
th9 = stack.of_pair(TH, 0)
okth = Counter()
for (k, m, c), r in mat.items():
    v = mir9(th9, stack.of_pair(r, 0)); x = E(v)
    okth[('copy %d' % k, where(x), 'same name' if memname(x) == (m, c) else 'other', fr_(v))] += 1
pos = [r for r in R if all(x >= 0 for x in r)]
inv = sum(1 for b in pos if any(x < 0 for x in e8.mirror_root(TH, b)))
cl_a = all(smir(0, stack.of_pair(r, n)) == stack.shift_by(e8.neg(TH), mir9(th9, stack.of_pair(r, n))) for r in R for n in (0, 3))
cl_b = all(smir(0, stack.of_pair(r, n)) == stack.shift_by(TH, mir9(th9, stack.of_pair(r, n))) for r in R for n in (0, 3))
OUT['1_two_ways_third_to_fourth'] = {
    'mirror in the top root, in the frame: (from, to, name kept?, frame step): count': {str(k): v for k, v in sorted(okth.items())},
    'least number of node mirrors whose product is the top root mirror (positive roots it turns over)': inv,
    'closing mirror = top-root mirror then shift by minus the top root': cl_a, 'closing mirror = top-root mirror then shift by the top root': cl_b,
    'roots the top-root mirror moves': sum(1 for r in R if e8.mirror_root(TH, r) != r),
}

# ---------------------------------------------------------------- 2. what meets the fourth copy
def role(x, k):
    if ROW[x]['g'] == 'matter':
        k2, mir = copynum(x)
        if k2 == k: return 'own mirror' if mir else 'own copy'
        return 'mirror of another copy' if mir else 'another copy'
    return grp(x)
meet = {}
for k in range(1, 5):
    cnt = Counter()
    for a in copyset[k]:
        ps = [b for b in R if P(a, b) == -1]
        assert len(ps) == 56
        for b in ps: cnt[(role(b, k), role(e8.add(a, b), k))] += 1
    meet[k] = cnt
same_tables = all(meet[k] == meet[1] for k in (2, 3, 4))
# by member name too
def meet_member(k):
    out = {}
    for (m, c) in members:
        a = mat[(k, m, c)]
        out[(m, c)] = Counter((role(b, k), role(e8.add(a, b), k)) for b in R if P(a, b) == -1)
    return out
mm = {k: meet_member(k) for k in range(1, 5)}
same_by_member = all(mm[k] == mm[1] for k in (2, 3, 4))
def labels(x):
    row = ROW[x]; return (tuple(row['c']), row['w2'], row['Y'], row['Q'])
labels_same = all(labels(mat[(k, m, c)]) == labels(mat[(1, m, c)]) for k in (2, 3, 4) for (m, c) in members)
# what turns copy j into copy 4, and the mirror of copy j into copy 4
into4 = {}
for j in (1, 2, 3):
    cnt = Counter(); bs = set()
    for a in copyset[j]:
        for a4 in copyset[4]:
            b = e8.sub(a4, a)
            if e8.is_root(b):
                cnt[(grp(b), 'name kept' if memname(a) == memname(a4) else 'name changed')] += 1; bs.add(b)
    cntm = Counter(); bsm = set()
    for a in copyset[j]:
        am = e8.neg(a)
        for a4 in copyset[4]:
            b = e8.sub(a4, am)
            if e8.is_root(b):
                cntm[grp(b)] += 1; bsm.add(b)
    into4['copy %d' % j] = {
        'copy j member + root = copy 4 member: (kind of root, name): lines': {str(k): v for k, v in cnt.items()},
        'the roots': [{'name': short(b), 'five labels': str(labels(b)), 'hub level': hub[b], 'height': sum(b), 'slab': e8.top(b), 'node coefficients': list(b), 'frames a day': f_of[b], 'count on node 8': P(b, TH)} for b in sorted(bs)],
        'mirror of copy j member + root = copy 4 member: kind of root: lines': dict(cntm),
        'those roots by kind and room reading (places 0..4)': {str(k): v for k, v in sorted(Counter((grp(b), tuple(frv(room[b])), ROW[b]['Q'], hub[b]) for b in bsm).items(), key=str)},
        'number of different roots': len(bsm),
    }
own = Counter()
for a in copyset[4]:
    am = e8.neg(a)
    for a4 in copyset[4]:
        b = e8.sub(a4, am)
        if e8.is_root(b): own[grp(b)] += 1
# the same for copy 2 into copy 3, to set beside
into3 = Counter()
for a in copyset[2]:
    for a3 in copyset[3]:
        b = e8.sub(a3, a)
        if e8.is_root(b): into3[(grp(b), 'name kept' if memname(a) == memname(a3) else 'name changed', hub[b], sum(b), e8.top(b))] += 1
# every root that carries SOME root of the three copies to SOME root of the fourth
# forces' carriers on each copy
forces = {}
for k in range(1, 5):
    forces['copy %d' % k] = dict(Counter(grp(b) for a in copyset[k] for b in R if P(a, b) == -1 and grp(b) in ("colour's six", 'the weak pair')))
cartab = {}
for (a, b), c in sorted(CARR.items()):
    cartab['%d->%d' % (a, b)] = {'hub level': hub[c], 'height': sum(c), 'slab': e8.top(c), 'node coefficients': list(c), 'frames a day': f_of[c], 'count on node 8 (frame step in a turn)': P(c, TH),
                                 'uses node 6 this many times': abs(c[5]), 'five labels': str(labels(c))}
# what a root must be to carry any member of copies 1..3 to any member of copy 4 (all 48 x 16 pairs)
allb = Counter()
for j in (1, 2, 3):
    for a in copyset[j]:
        for a4 in copyset[4]:
            b = e8.sub(a4, a)
            if e8.is_root(b): allb[b] += 1
OUT['2_meetings'] = {
    'each member of each copy meets 56 roots': True,
    'the table of meetings by kind is the same for all four copies': same_tables,
    'and the same member by member': same_by_member,
    'five labels of the same-named member are the same in all four copies': labels_same,
    'copy 4: (kind of root met, kind of the sum): lines over the 16 members': {str(k): v for k, v in sorted(meet[4].items(), key=str)},
    'into the fourth copy': into4,
    'mirror of copy 4 member + root = copy 4 member: kind of root: lines': dict(own),
    'set beside: copy 2 member + root = copy 3 member: (kind, name, hub level, height, slab): lines': {str(k): v for k, v in into3.items()},
    'colour and weak carriers met, by copy (lines over the 16 members)': forces,
    'the twelve carriers between copies': cartab,
    'roots that carry any member of copies 1, 2, 3 to any member of copy 4: how many different roots, and all are carriers into the fourth': [len(allb), all(grp(b) == 'carrier between copies' for b in allb), sorted(set(allb.values()))],
}

# ---------------------------------------------------------------- 3. the day and the hub
rest = [r for r in R if f_of[r] == 0]
bycopy = {}
for k in range(1, 5):
    bycopy['copy %d' % k] = {
        'hub levels (level: members)': dict(sorted(Counter(hub[r] for r in copyset[k]).items())),
        'frames a day, member by member': {'%s %s' % (m, c): f_of[mat[(k, m, c)]] for (m, c) in members},
        'sum, least, most': [sum(f_of[r] for r in copyset[k]), min(f_of[r] for r in copyset[k]), max(f_of[r] for r in copyset[k])],
        'members at rest': ['%s %s' % (m, c) for (m, c) in members if f_of[mat[(k, m, c)]] == 0],
        'room rung': fr(read_room(T)[k]),
        'hub level member by member': {'%s %s' % (m, c): hub[mat[(k, m, c)]] for (m, c) in members},
    }
e1 = mat[(1, 'e', '')]
u4s = [mat[(4, m, c)] for (m, c) in members if m == 'u']
u4 = next(r for r in u4s if f_of[r] == -6)
pp = P(e1, u4)
far = {}
far['frames a day: e of copy 1, u of copy 4'] = [f_of[e1], f_of[u4]]
far['their pairing'] = pp
if pp == -1:
    s = e8.add(e1, u4); far['their sum is a root'] = short(s); far['its frames a day'] = f_of[s]; far['its hub level'] = hub[s]; far['its room reading'] = frv(room[s]); far['opposite by name'] = short(e8.neg(s))
far['the five that move +6'] = [short(r) for r in R if f_of[r] == 6]
far['the five that move -6'] = [short(r) for r in R if f_of[r] == -6]
far['hub levels: e copy 1, u copy 4'] = [hub[e1], hub[u4]]
far['pairings of e of copy 1 with the three colours of u in copies 1..4'] = {('copy %d' % k): [P(e1, mat[(k, m, c)]) for (m, c) in members if m == 'u'] for k in range(1, 5)}
OUT['3_day_and_hub'] = {'by copy': bycopy, 'the furthest movers': far,
                        'the 28 at rest that are members of copies or mirrors': sorted(short(r) for r in rest if ROW[r]['g'] == 'matter')}
# the 256
SIX = None
def chain_wires(rs):          # copied from run 1391
    n = len(rs)
    w0 = tuple(sum(F(n - i, n + 1) * rs[i][k] for i in range(n)) for k in range(8))
    ws = [w0]
    for i in range(n): ws.append(tuple(a - b for a, b in zip(ws[-1], rs[i])))
    return ws
SIX = chain_wires([e8.node(4), e8.node(5), e8.node(6), e8.node(7), e8.neg(TH)])
SIXN = ['a0', 'p0', 'p1', 'p2', 'p3', 'p4']
def mpow(A, k):
    X = ID
    for _ in range(k): X = matmul(X, A)
    return X
pos_tab = Counter(); neigh34 = 0; th_move = Counter(); arrival = 0; sums_tab = Counter(); far_tab = Counter(); rest_tab = Counter()
fixed_w = Counter(); order_tab = Counter(); end_tab = Counter(); copy_sum_by_copy = Counter(); hop_rel = Counter()
for bits in ALL:
    order = topo(bits)
    To = translation(order)
    b = read_room(To)
    assert sorted(b) == [-2, -1, 0, 1, 2] and abs(b[0]) == 2
    for k in range(1, 5): pos_tab[(k, int(abs(b[k] - b[0])))] += 1
    neigh34 += (abs(b[3] - b[4]) == 1)
    th_move[P(TH, To)] += 1
    arrival += (list(b) == sorted(b) or list(b) == sorted(b, reverse=True))
    sums = tuple(sum(P(r, To) for r in copyset[k]) for k in range(1, 5))
    sums_tab[tuple(sorted(sums))] += 1
    for k in range(1, 5): copy_sum_by_copy[(k, abs(sums[k - 1]))] += 1
    order_tab[tuple(sorted(range(1, 5), key=lambda k: abs(b[k] - b[0])))] += 1
    for r in R:
        if abs(P(r, To)) == 6: far_tab[where(r) + ((' ' + ROW[r]['mem']) if ROW[r]['g'] == 'matter' else '')] += 1
    for k in range(1, 5): rest_tab[(k, sum(1 for r in copyset[k] if P(r, To) == 0))] += 1
    # sign of the third-to-fourth step against the ladder: does the fourth stand further from place 0 than the third
    hop_rel['fourth further from place 0 than third' if abs(b[4] - b[0]) > abs(b[3] - b[0]) else 'third further'] += 1
    t0 = c_step(order, ZERO)
    Lo = e8.mat_of(lambda v: e8.sub(c_step(order, v), t0))
    L6 = mpow(Lo, 6)
    fw = tuple(SIXN[i] for i, w in enumerate(SIX) if tuple(e8.mat_apply(L6, w)) == tuple(w))
    fixed_w[fw] += 1
OUT['3_the_256'] = {
    '(copy, steps on the ladder from place 0): orientations': {str(k): v for k, v in sorted(pos_tab.items())},
    'copies in order of distance from place 0: orientations': {str(k): v for k, v in sorted(order_tab.items())},
    'third and fourth copies neighbours on the ladder (of 256)': neigh34,
    'the top root moves this many frames a day: orientations': dict(th_move),
    'which of third and fourth stands further from place 0': dict(hop_rel),
    'places in order of arrival (either way)': arrival,
    'the four copies sums (sorted): orientations': {str(k): v for k, v in sums_tab.items()},
    '(copy, size of its sum): orientations': {str(k): v for k, v in sorted(copy_sum_by_copy.items())},
    'the ten furthest movers (six frames either way) by where, summed over 256': dict(sorted(far_tab.items(), key=lambda kv: -kv[1])),
    '(copy, members at rest): orientations': {str(k): v for k, v in sorted(rest_tab.items())},
    'wires of the six kept by six turns of the nine (the five-turn): orientations': {str(k): v for k, v in fixed_w.items()},
}
# the hub frame: the arms turn keeps p4
def lin(j, v): return e8.mirror_node(j - 1, v) if j >= 1 else e8.mirror_root(TH, v)
def app(word, v):
    for j in word: v = lin(j, v)
    return v
OUT['3_the_256']['in the hub frame the long arm (5, 6, 7, 8) keeps the wires'] = [SIXN[i] for i, w in enumerate(SIX) if tuple(app([5, 6, 7, 8], w)) == tuple(w)]
OUT['3_the_256']['hub direction read on the room and the forces'] = [frv(read_room(H)), frv(read_forces(H))]

# ---------------------------------------------------------------- 4. the seam
cross = [r for r in R if P(r, TH) != 0]
slab8 = [r for r in R if e8.top(r) == 8]
PATH = {}
for r in R:
    v = stack.of_pair(r, 0); p = [(r, 0)]
    for _ in range(30):
        v = step(v); p.append((E(v), fr_(v)))
    PATH[r] = p
steps = {r: [PATH[r][k + 1][1] - PATH[r][k][1] for k in range(30)] for r in R}
rings = []; seen_ = set()
for r in R:
    if r in seen_: continue
    ring = [r]; x = PATH[r][1][0]
    while x != r: ring.append(x); x = PATH[x][1][0]
    seen_ |= set(ring); rings.append(ring)
ring_tab = []
for g in sorted(rings, key=lambda g: (-abs(f_of[g[0]]), -f_of[g[0]], len(g))):
    s = steps[g[0]]
    ring_tab.append({'frames a day': f_of[g[0]], 'ring length': len(g), 'forward steps a day': sum(1 for x in s if x > 0), 'backward steps a day': sum(1 for x in s if x < 0),
                     'sum of sizes': sum(abs(x) for x in s),
                     'holds members of': dict(sorted(Counter(where(x) for x in g).items()))})
seam_names = Counter((where(r), P(r, TH)) for r in cross)
member_cross = {}
for (m, c) in members:
    member_cross['%s %s' % (m, c)] = {('copy %d' % k): [f_of[mat[(k, m, c)]], sum(1 for x in steps[mat[(k, m, c)]] if x > 0), sum(1 for x in steps[mat[(k, m, c)]] if x < 0)] for k in range(1, 5)}
copy_turn = {}
for k in range(1, 5):
    copy_turn['copy %d' % k] = {'members standing to step forward, turn by turn': [sum(1 for r in copyset[k] if steps[r][t] > 0) for t in range(30)],
                                'members standing to step back, turn by turn': [sum(1 for r in copyset[k] if steps[r][t] < 0) for t in range(30)],
                                'forward steps a day, backward steps a day, net': [sum(1 for r in copyset[k] for x in steps[r] if x > 0), sum(1 for r in copyset[k] for x in steps[r] if x < 0), sum(f_of[r] for r in copyset[k])],
                                'where its members stand over the day (16 x 30)': dict(sorted(Counter(where(PATH[r][t][0]) for r in copyset[k] for t in range(30)).items()))}
OUT['4_seam'] = {
    'count on node 8 equals the pairing with the top root (240)': all(P(r, TH) == r[7] for r in R),
    'roots that step in a turn': len(cross), 'by step': dict(sorted(Counter(P(r, TH) for r in cross).items())),
    'they are exactly slab 8': set(cross) == set(slab8),
    'they are exactly the roots that read differently on place 3 and place 4': set(cross) == {r for r in R if room[r][3] != room[r][4]},
    'step equals reading on place 3 less reading on place 4 (or the opposite)': [all(P(r, TH) == room[r][3] - room[r][4] for r in R), all(P(r, TH) == room[r][4] - room[r][3] for r in R)],
    'by name: (where, step): roots': {str(k): v for k, v in sorted(seam_names.items(), key=str)},
    'the carriers that step': {('%d->%d' % ab): P(c, TH) for ab, c in sorted(CARR.items())},
    'Higgs-shaped that step, by room reading': {str(k): v for k, v in sorted(Counter((tuple(frv(room[r])), P(r, TH)) for r in cross if grp(r) == 'Higgs-shaped').items(), key=str)},
    'every root steps at least once in a day': all(any(x != 0 for x in steps[r]) for r in R),
    'sum of the sizes of all steps in a day': sum(abs(x) for r in R for x in steps[r]),
    'number of (root, turn) with a step, a day': sum(1 for r in R for x in steps[r] if x != 0),
    'rings': ring_tab,
    'member by member: copy: [frames a day, forward steps, backward steps]': member_cross,
    'by copy': copy_turn,
    'gross steps a day depend on frames a day only (|f|: set of gross counts)': {str(f): sorted({sum(1 for x in steps[r] if x != 0) for r in R if abs(f_of[r]) == f}) for f in range(0, 7)},
    'what the closing mirror changes: number of node coefficients it changes on a root that steps': sorted({sum(1 for a, b in zip(r, E(smir(0, stack.of_pair(r, 0)))) if a != b) for r in cross}),
    'what a node mirror changes: at most one coefficient': all(sum(1 for a, b in zip(r, e8.mirror_node(j, r)) if a != b) <= 1 for r in R for j in range(8)),
}
json.dump(OUT, open('sims/run1392/results.json', 'w'), indent=1, default=str)
brief = json.loads(json.dumps(OUT, default=str))
print(json.dumps(brief, indent=1)[:70000])

# ---- added in the second execution (names for what the first showed; one classifier corrected; nothing changed above)
X = {}
# (a) the tens' frames, with the pair of copies' places read rightly: the places among 1..4 that read differently from place 0
def ten_pair(r):
    b = room[r]; return tuple(k for k in range(1, 5) if b[k] != b[0])
tt = Counter()
for o in orbs:
    if len(o) == 6:
        base = {}
        for v in o:
            pr = ten_pair(E(v)); assert len(pr) == 2
            base.setdefault(4 in pr, set()).add(fr_(v))
        assert all(len(s) == 1 for s in base.values())
        shape = 'one slot left out (pair reads high)' if room[E(o[0])][ten_pair(E(o[0]))[0]] > room[E(o[0])][0] else 'one slot alone (the opposite shape)'
        tt[(grp(E(o[0])), shape, 'frame of the roots whose pair holds place 4, less the frame of those among places 1, 2, 3', min(base[True]) - min(base[False]))] += 1
X['orbits of six (the tens): frame offset'] = {str(k): v for k, v in sorted(tt.items(), key=str)}
# (b) shifts that move each copy as one piece
# room vectors y with y0 = 0: pairing with a member of copy k is y_k
fam_ok = True
for y in ((0, 1, 0, 0, -1), (0, 0, 1, 0, -1), (0, 0, 0, 1, -1), (0, 1, -1, 0, 0)):
    beta = d_from_room(y)
    for k in range(1, 5):
        fam_ok &= all(ip(r, beta) == y[k] for r in copyset[k])
X['a room vector that reads nought on place 0 moves every member of copy k by its reading on place k (four vectors tried)'] = fam_ok
# the space of all vectors that move each copy as one piece: perpendicular to the differences inside the copies
X['dimension of the space of shifts that move each of the four copies as one piece'] = 8 - rank_of(difs + difs4)
X['the top root shift moves the copies 1..4 by'] = [sorted({P(r, TH) for r in copyset[k]}) for k in range(1, 5)]
X['a carrier a->b as a shift moves the copies 1..4 by (carrier: moves)'] = {('%d->%d' % ab): [sorted({P(r, c) for r in copyset[k]}) for k in range(1, 5)] for ab, c in sorted(CARR.items())}
# (c) the rings at rest by name
restrings = []
for g in rings:
    if f_of[g[0]] == 0:
        restrings.append([[short(x), hub[x], P(x, TH)] for x in g])
X['the rings at rest, turn by turn [name, hub level, frame step taken]'] = restrings
# (d) copy k against copy 5 - k
X['frames a day of copy 5-k are minus those of copy k, as lists'] = all(sorted(f_of[r] for r in copyset[k]) == sorted(-f_of[r] for r in copyset[5 - k]) for k in range(1, 5))
X['own numbers (frames less the copy rung), sorted'] = sorted(f_of[r] - read_room(T)[1] for r in copyset[1])
# is there a mirror image: the day's own turn carries which members of copy 1 into the mirror of copy 4
X['members of copy 1 that stand as a mirror member of copy 4 at some turn (member: [turn, as what])'] = {'%s %s' % (m, c): [[t, short(PATH[mat[(1, m, c)]][t][0])] for t in range(30) if where(PATH[mat[(1, m, c)]][t][0]) == 'mirror copy 4'][:3] for (m, c) in members}
# (e), (f) over the 256
ends_ok = 0; rest_members = Counter(); far_pairs = Counter()
for bits in ALL:
    order = topo(bits); To = translation(order); b = read_room(To)
    sums = {k: sum(P(r, To) for r in copyset[k]) for k in range(1, 5)}
    ends = {k for k in sums if abs(sums[k]) == 24}
    farc = {copynum(r)[0] for r in R if abs(P(r, To)) == 6 and ROW[r]['g'] == 'matter'}
    ends_ok += (ends == farc)
    far_pairs[tuple(sorted(ends))] += 1
    for k in range(1, 5):
        for (m, c) in members:
            if P(mat[(k, m, c)], To) == 0: rest_members[(k, m)] += 1
X['the furthest movers that are members hold exactly the two end copies of the ladder (of 256)'] = ends_ok
X['the two end copies of the four copies ladder: orientations'] = {str(k): v for k, v in sorted(far_pairs.items())}
X['(copy, member) at rest: orientations of 256'] = {str(k): v for k, v in sorted(rest_members.items())}
# (g) e of copy 1 + u of copy 4 = a triplet root at rest: its ten
X['e copy 1 + u copy 4 (first colour): the sum reads on the room'] = frv(room[e8.add(e1, u4)])
X['and it equals minus (a member of copy 2 + a member of copy 3)?'] = any(e8.add(e8.add(e1, u4), e8.add(a, b)) == ZERO for a in copyset[2] for b in copyset[3])
# (h) the closing mirror against the origin: the eight node mirrors keep the origin; the closing mirror moves it to
X['the closing mirror moves the origin of a frame to'] = list(reflect(0, ZERO))
X['points kept by the mirrors of nodes 7, 8 and closing: x0 is one (pairings with node 7, node 8, top root)'] = [fr(ip(e8.node(6), x0)), fr(ip(e8.node(7), x0)), fr(ip(TH, x0))]
OUT['5_added_checks'] = X
json.dump(OUT, open('sims/run1392/results.json', 'w'), indent=1, default=str)
print('ADDED'); print(json.dumps(X, indent=0, default=str))

# ---- added in the third execution: how a thing comes to stand in a copy, and what it does next
Y = {}
arr = {}
for k in range(1, 5):
    cs = set(copyset[k])
    arr['copy %d' % k] = {
        'the thing stood before as (where, frame step it took to arrive): count': {str(kv[0]): kv[1] for kv in sorted(Counter((where(y), P(y, TH)) for y in R if PATH[y][1][0] in cs).items(), key=str)},
        'frame step it takes next, standing as a member (step: members)': dict(Counter(P(x, TH) for x in cs)),
    }
Y['arrivals and next steps by copy'] = arr
Y['names kept on arrival from copy 3 into copy 4'] = sum(1 for (m, c) in members if PATH[mat[(3, m, c)]][1][0] in set(copyset[4]) and memname(PATH[mat[(3, m, c)]][1][0]) == (m, c))
OUT['6_added_arrivals'] = Y
json.dump(OUT, open('sims/run1392/results.json', 'w'), indent=1, default=str)
print('ADDED3'); print(json.dumps(Y, indent=0, default=str))
