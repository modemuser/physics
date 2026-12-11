"""run1394: the five and the four. Exact. Run from the repo root:
  .venv/bin/python sims/run1394/run.py   (writes sims/run1394/results.json)
COPIED: setup_copied.py is lines 1 to 316 of sims/run1393/run.py unchanged. chain_wires, the six wires and wire_perm
are run 1391's (retyped below). PUT IN: the nine mirrors, the stack and its base, the atlas's names, the matter sign,
"the five first" for forward. NOT put in: an order of the nine. No mass, no measurements, no gates."""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '.')
from setup_copied import *          # noqa
from setup_copied import F, Counter, defaultdict, itertools

OUT = {}
FIVE = [0, 7, 5, 2, 3]              # 0 is the closing node
FOUR = [8, 6, 4, 1]
MARKS = MARK                         # node -> mark, closing node 1
NODEROOT = {j: (e8.node(j - 1) if j else tuple(e8.neg(TH))) for j in range(9)}     # E8 parts of the nine roots


def nm(j): return 'closing' if j == 0 else ('hub' if j == 4 else 'node %d' % j)


# ------------------------------------------------------------------ the two halves
def half_stack(nodes, v):
    for j in nodes: v = smir(j, v)
    return v


def lin(j, v): return e8.mirror_node(j - 1, v) if j >= 1 else e8.mirror_root(TH, v)


def half_lin(nodes, v):
    for j in nodes: v = lin(j, v)
    return v


A_ = e8.mat_of(lambda v: half_lin(FIVE, v))
B_ = e8.mat_of(lambda v: half_lin(FOUR, v))
aA = word(FIVE); aB = word(FOUR)     # as maps of points
chk = {}
chk['mirrors inside the five commute (all orders give one map of the stack)'] = len({str(word(p)) for p in itertools.permutations(FIVE)}) == 1
chk['mirrors inside the four commute'] = len({str(word(p)) for p in itertools.permutations(FOUR)}) == 1
chk['each half is its own inverse on points'] = then(aA, aA) == AID and then(aB, aB) == AID
chk['each half is its own inverse on stack roots'] = all(half_stack(FIVE, half_stack(FIVE, stack.of_pair(r, 2))) == stack.of_pair(r, 2) and half_stack(FOUR, half_stack(FOUR, stack.of_pair(r, 2))) == stack.of_pair(r, 2) for r in R)
chk['no join inside a class'] = all(not (a in FIVE and b in FIVE) and not (a in FOUR and b in FOUR) for a, b in EDGES9)
L_ = matmul(B_, A_)                  # first the five, then the four
chk['order of five-then-four on E8 parts'] = order_of(L_)
grp = {str(ID)}; todo = [ID]
while todo:
    X = todo.pop()
    for G in (A_, B_):
        Y = matmul(G, X)
        if str(Y) not in grp: grp.add(str(Y)); todo.append(Y)
chk['size of the group the two halves make on E8 parts'] = len(grp)
chk['five-then-four as a map of points has no finite order (60 tried)'] = aff_order(then(aA, aB), 60) is None
chk['fixed directions: five, four'] = [fixed_dim(A_), fixed_dim(B_)]
OUT['0_checks'] = chk

# ------------------------------------------------------------------ 1. each half by name
# wires (run 1391)
def chain_wires(rs):
    n = len(rs)
    w0 = tuple(sum(F(n - i, n + 1) * rs[i][k] for i in range(n)) for k in range(8))
    ws = [w0]
    for i in range(n): ws.append(tuple(a - b for a, b in zip(ws[-1], rs[i])))
    return ws


NEGTH = e8.neg(TH)
SIX = chain_wires([e8.node(4), e8.node(5), e8.node(6), e8.node(7), NEGTH]); SIXN = ['a0', 'p0', 'p1', 'p2', 'p3', 'p4']
NINE = chain_wires([e8.node(0), e8.node(2), e8.node(3), e8.node(4), e8.node(5), e8.node(6), e8.node(7), NEGTH]); NINEN = ['w%d' % i for i in range(9)]
FN = ['s0', 's1', 's2', 's3', 's4']; RN = ['p0', 'p1', 'p2', 'p3', 'p4']
COL3 = chain_wires([e8.node(0), e8.node(2)]); COLN = ['c0', 'c1', 'c2']
WEAK2 = chain_wires([e8.node(1)]); WEAKN = ['weak+', 'weak-']


def wire_perm(wordn, wires, names):
    out = {}
    for i, w in enumerate(wires):
        x = w
        for j in wordn: x = lin(j, x)
        hit = [k for k, y in enumerate(wires) if tuple(y) == tuple(x)]
        out[names[i]] = names[hit[0]] if hit else None
    return out


wp = {}
for label, nodes in (('five', FIVE), ('four', FOUR)):
    wp[label] = {'forces five slots': wire_perm(nodes, FW, FN), 'room five places (the atlas wires)': wire_perm(nodes, RV, RN),
                 'six wires': wire_perm(nodes, SIX, SIXN), 'colour three': wire_perm(nodes, COL3, COLN), 'weak two': wire_perm(nodes, WEAK2, WEAKN),
                 'line of nine wires (node 2 off)': wire_perm(nodes, NINE, NINEN)}
    wp[label]['each mirror'] = {nm(j): {'forces': wire_perm([j], FW, FN), 'room': wire_perm([j], RV, RN), 'six': wire_perm([j], SIX, SIXN),
                                        'colour': wire_perm([j], COL3, COLN), 'weak': wire_perm([j], WEAK2, WEAKN), 'nine': wire_perm([j], NINE, NINEN)} for j in nodes}
wp['colour wires c0 c1 c2 read on the forces five'] = [[str(P(w, FW[k]) - P(COL3[0], FW[k]) + P(COL3[0], FW[k])) for k in range(5)] for w in COL3]
wp['nine wires read on forces five and room five'] = {NINEN[i]: [[str(P(NINE[i], FW[k])) for k in range(5)], [str(P(NINE[i], RV[k])) for k in range(5)]] for i in range(9)}
wp['node 2 root on the nine wires'] = [str(P(e8.node(1), w)) for w in NINE]
OUT['1_wires'] = wp


def img(nodes, r):
    v = half_stack(nodes, stack.of_pair(r, 0))
    return stack.w_of(v), stack.frame_of(v)


IMG = {'five': {r: img(FIVE, r) for r in R}, 'four': {r: img(FOUR, r) for r in R}}
assert all(IMG['four'][r][1] == 0 for r in R)
assert all(IMG['five'][r][1] == P(r, TH) for r in R)
assert all(IMG['five'][r][0] == tuple(e8.mat_apply(A_, r)) and IMG['four'][r][0] == tuple(e8.mat_apply(B_, r)) for r in R)


def kind(r):
    g = ROW[r]['g']
    if g == 'matter': return where(r)
    return grp_name(r)


def grp_name(x):
    g = ROW[x]['g']
    if g == 'carriers': return "colour's six" if ROW[x]['name'].startswith('colour') else 'the weak pair'
    return GN.get(g, g)


def memname(r):
    row = ROW[r]; k, mir = copynum(r)
    return ('mirror of ' if mir else '') + row['mem'] + (('(' + row['col'] + ')') if row['col'] else '')


def nice(r):
    if r in CARRNAME: return CARRNAME[r]
    if ROW[r]['g'] == 'matter': return short(r)
    extra = ''
    if ROW[r]['g'] in ('weakpair', 'coltrip'):
        extra = ' Q=%s' % ROW[r]['Q']
    return grp_name(r) + extra + ' #%d' % IDX[r]


sec = {}
for label in ('five', 'four'):
    I = IMG[label]
    d = {}
    d['roots kept'] = [nice(r) for r in R if I[r][0] == r]
    d['roots kept: count'] = len(d['roots kept'])
    d['roots turned over'] = [nice(r) for r in R if I[r][0] == neg(r)]
    d['roots moved'] = sum(1 for r in R if I[r][0] not in (r, neg(r)))
    d['kind to kind (counts)'] = {k: dict(v) for k, v in sorted(_ for _ in (lambda t: t.items())(
        (lambda: (lambda t: [t[kind(r)].update([kind(I[r][0]) + ('' if I[r][1] == 0 else ' frame %+d' % I[r][1])]) for r in R] and t)(defaultdict(Counter)))()))}
    # the sixteen names in each copy
    tabm = {}
    for k in range(1, 5):
        tabm['copy %d' % k] = {('%s(%s)' % (m, c) if c else m): nice(I[mat[(k, m, c)]][0]) + ('' if I[mat[(k, m, c)]][1] == 0 else ' [frame %+d]' % I[mat[(k, m, c)]][1]) for (m, c) in members}
    d['members'] = tabm
    # name kept?
    d['members whose name (member and colour) is kept, by copy -> copy'] = dict(Counter('copy %d -> %s' % (k, where(I[mat[(k, m, c)]][0])) for k in range(1, 5) for (m, c) in members
                                                                                       if ROW[I[mat[(k, m, c)]][0]]['g'] == 'matter' and not copynum(I[mat[(k, m, c)]][0])[1] and (ROW[I[mat[(k, m, c)]][0]]['mem'], ROW[I[mat[(k, m, c)]][0]]['col'] or '') == (m, c)))
    d['members: member kept, colour maybe not, by copy -> copy'] = dict(Counter('copy %d -> %s' % (k, where(I[mat[(k, m, c)]][0])) for k in range(1, 5) for (m, c) in members
                                                                                if ROW[I[mat[(k, m, c)]][0]]['g'] == 'matter' and not copynum(I[mat[(k, m, c)]][0])[1] and ROW[I[mat[(k, m, c)]][0]]['mem'] == m))
    d['carriers between copies'] = {CARRNAME[r]: nice(I[r][0]) + ('' if I[r][1] == 0 else ' [frame %+d]' % I[r][1]) for r in sorted(CARRNAME, key=lambda x: CARRNAME[x])}
    d["colour's six and the weak pair"] = {nice(r): nice(I[r][0]) for r in R if ROW[r]['g'] == 'carriers'}
    d['Higgs-shaped'] = {nice(r) + ' places ' + ROW[r]['rl']: nice(I[r][0]) + ('' if ROW[I[r][0]]['g'] != 'weakpair' else ' places ' + ROW[I[r][0]]['rl']) + ('' if I[r][1] == 0 else ' [frame %+d]' % I[r][1]) for r in R if ROW[r]['g'] == 'weakpair'}
    d['labels of kept roots'] = [{'name': nice(r), 'forces': ROW[r]['fl'], 'room': ROW[r]['rl'], 'hub': ROW[r]['hub'], 'slab': e8.top(r), 'Q': ROW[r]['Q']} for r in R if I[r][0] == r]
    sec[label] = d
sec['roots kept by both'] = [nice(r) for r in R if IMG['five'][r][0] == r and IMG['four'][r][0] == r]
sec['kept by one and turned over by the other'] = [nice(r) for r in R if (IMG['five'][r][0] == r and IMG['four'][r][0] == neg(r)) or (IMG['four'][r][0] == r and IMG['five'][r][0] == neg(r))]
sec['the kept roots of one half are pairwise at right angles'] = {lab: all(P(r, s) == 0 for r in R for s in R if IMG[lab][r][0] == r and IMG[lab][s][0] == s and s not in (r, neg(r))) for lab in ('five', 'four')}
sec['frame step under the five = count on node 8'] = all(IMG['five'][r][1] == r[7] for r in R)
OUT['1_each_half_by_name'] = sec

# ------------------------------------------------------------------ the uncut run on stack roots: five, four, five, four ...
HIST = {}
for r in R:
    v = stack.of_pair(r, 0); h = [(r, 0)]
    for k in range(1, 61):
        v = half_stack(FIVE if k % 2 == 1 else FOUR, v)
        h.append((stack.w_of(v), stack.frame_of(v)))
    HIST[r] = h
assert all(HIST[r][60][0] == r for r in R)
fday = {r: HIST[r][60][1] for r in R}
T = tuple(solve(C, [fday[e8.node(j)] for j in range(8)]))
assert all(P(r, T) == fday[r] for r in R)
halfmarks_four = tuple(F(MARKS[j], 2) if j in FOUR else F(0) for j in range(1, 9))
sec = {'T (frames a day = + pairing with T; five first)': frv(T), 'T squared': fr(P(T, T)),
       'T is plus or minus half the marks on the four': 'plus' if T == halfmarks_four else ('minus' if T == neg(halfmarks_four) else 'no'),
       'five turns T over': tuple(e8.mat_apply(A_, T)) == neg(T), 'four turns T over': tuple(e8.mat_apply(B_, T)) == neg(T),
       'T on the forces five': frv([P(T, w) for w in FW]), 'T on the room five': frv([P(T, w) for w in RV]),
       'first part is': None, 'hub coefficient (pairing with the hub direction)': fr(P(T, H)),
       'counts of roots by frames a day -6..6': [sum(1 for r in R if fday[r] == f) for f in range(-6, 7)]}
tf = tuple(P(T, w) for w in FW)
part1 = d_from_forces(tuple(F(sum(tf[3:]), 1) * x for x in (0, 0, 0, 0, 0)))
sec['T: charge-shaped first part candidates: pairing with D3Q, D3Q2'] = [fr(P(T, D3Q)), fr(P(T, D3Q2))]
# the span intersection
sec['rank of the five roots, the four roots, all nine'] = [rank_of([NODEROOT[j] for j in FIVE]), rank_of([NODEROOT[j] for j in FOUR]), rank_of([NODEROOT[j] for j in range(9)])]
sec['half the marks on the four = minus half the marks on the five (E8 parts)'] = tuple(sum(F(MARKS[j], 2) * NODEROOT[j][i] for j in FOUR) for i in range(8)) == tuple(-sum(F(MARKS[j], 2) * NODEROOT[j][i] for j in FIVE) for i in range(8))
# the axis: points x with (five then four)(x) = x + T/30 ; fixed sets of the halves
# a point fixed by the four: pairs to nought with the four roots. a point fixed by the five: pairs to 0 with 7,5,2,3 and to 1 with theta.
# the axis point on the four's fixed set: p with B p = p and (five)(p) = p + T/30  (then four(five p) = p - ... check below)
cands = []
c_ab = then(aA, aB)
# solve (L - 1) x = T/30 - t  restricted: x = p + s T. Take the solution with P(x, T) = 0.
Lm, tv = c_ab
rows_ = [[F(Lm[i][j]) - (1 if i == j else 0) for j in range(8)] for i in range(8)]
d30 = apow(c_ab, 30); assert d30[0] == ID
TP = d30[1]                      # what thirty (five then four) move every point by
rhs = [F(TP[i], 30) - tv[i] for i in range(8)]
# replace the dependent system by adding the condition P(x,T)=0: least squares not needed; append and solve by elimination
Aug = [rows_[i] + [rhs[i]] for i in range(8)] + [[sum(F(C[i][j]) * T[i] for i in range(8)) for j in range(8)] + [F(0)]]
def solve_any(Aug, n=8):
    M_ = [row[:] for row in Aug]; piv = []; rk = 0
    for c in range(n):
        p = next((r for r in range(rk, len(M_)) if M_[r][c] != 0), None)
        if p is None: continue
        M_[rk], M_[p] = M_[p], M_[rk]
        pv = M_[rk][c]; M_[rk] = [x / pv for x in M_[rk]]
        for r in range(len(M_)):
            if r != rk and M_[r][c] != 0:
                f = M_[r][c]; M_[r] = [a - f * b for a, b in zip(M_[r], M_[rk])]
        piv.append(c); rk += 1
    assert all(all(x == 0 for x in row[:n]) and row[n] == 0 for row in M_[rk:]), 'inconsistent'
    x = [F(0)] * n
    for i, c in enumerate(piv): x[c] = M_[i][n]
    return tuple(x), rk
x0, rk = solve_any(Aug)
def ap(m, x): return tuple(a + b for a, b in zip(e8.mat_apply(m[0], x), m[1]))
sec['the axis: a point x0 with (five then four) x0 = x0 + T/30 and x0 at right angles to T'] = frv(x0)
sec['points move a day by (five then four on points)'] = frv(TP); sec['that is minus T'] = tuple(TP) == neg(T)
sec['axis check'] = ap(c_ab, x0) == tuple(a + F(b, 30) for a, b in zip(x0, TP))
pa = ap(aA, x0); pb = ap(aB, x0)
def along(p): return P(tuple(a - b for a, b in zip(p, x0)), T) / P(T, T)    # in units of T
sec['the five sends the axis point x0 + s T to x0 + (u - s) T with u ='] = fr(along(pa)) if tuple(a - b for a, b in zip(pa, x0)) == tuple(along(pa) * t for t in T) else 'off the axis'
sec['the four sends x0 + s T to x0 + (u - s) T with u ='] = fr(along(pb)) if tuple(a - b for a, b in zip(pb, x0)) == tuple(along(pb) * t for t in T) else 'off the axis'
sec['square of the distance between the two flip points'] = fr(((along(pa) - along(pb)) / 2) ** 2 * P(T, T))
OUT['2a_the_day_of_the_uncut_run'] = sec

# ------------------------------------------------------------------ 2. the pieces of the five-then-four turn on E8 parts
POW = [ID]
for _ in range(30): POW.append(matmul(L_, POW[-1]))
assert POW[30] == ID


def proj(weights):
    Mx = [[F(0)] * 8 for _ in range(8)]
    for k in range(30):
        w = weights(k)
        if w:
            for i in range(8):
                for j in range(8): Mx[i][j] += F(w, 30) * POW[k][i][j]
    return Mx


E1 = proj(lambda k: 1)
Em = proj(lambda k: (-1) ** k)
E3 = proj(lambda k: 2 if k % 3 == 0 else -1)
E5 = proj(lambda k: 4 if k % 5 == 0 else -1)
def mrank(Mx): return rank_of([list(row) for row in Mx])
tot = [[E1[i][j] + Em[i][j] + E3[i][j] + E5[i][j] for j in range(8)] for i in range(8)]
sec = {'dimensions: fixed line, half-turn line, third-turn plane, fifth-turn four-space': [mrank(E1), mrank(Em), mrank(E3), mrank(E5)], 'they add to everything': tot == ID}
def mv(Mx, v): return tuple(sum(Mx[i][k] * v[k] for k in range(8)) for i in range(8))
def sq(v): return P(v, v)
sec['fixed line is T'] = all(mv(E1, r) == tuple(F(P(r, T), 30) * t for t in T) for r in R)
ROOT_M = [r for r in R if mv(Em, r) == r]
ROOT_3 = [r for r in R if mv(E3, r) == r]
ROOT_5 = [r for r in R if mv(E5, r) == r]
sec['roots on the half-turn line'] = [nice(r) for r in ROOT_M]
sec['roots in the third-turn plane'] = [nice(r) for r in ROOT_3]
sec['roots in the fifth-turn four-space'] = dict(Counter(kind(r) for r in ROOT_5)); sec['roots in the fifth-turn four-space, named'] = [nice(r) for r in ROOT_5]
sec['at rest = these 2 + 6 + 20'] = sorted(IDX[r] for r in R if fday[r] == 0) == sorted(IDX[r] for r in ROOT_M + ROOT_3 + ROOT_5)
sec['on the half-turn line: five, four act as'] = [('keeps' if tuple(e8.mat_apply(G, ROOT_M[0])) == ROOT_M[0] else 'turns over') for G in (A_, B_)]
sec['in the third-turn plane: roots kept by five, by four'] = [[nice(r) for r in ROOT_3 if tuple(e8.mat_apply(G, r)) == r] for G in (A_, B_)]
sec['in the four-space: roots kept by five, by four'] = [[nice(r) for r in ROOT_5 if tuple(e8.mat_apply(G, r)) == r] for G in (A_, B_)]
# each root's split
def split(r):
    v1 = mv(E1, r); vm = mv(Em, r); v3 = mv(E3, r); v5 = mv(E5, r)
    N5 = sq(v5); D5 = 4 * P(v5, e8.mat_apply(L_, v5)) + N5        # r1^2 - r2^2 = D5 / sqrt5 ; r1^2 + r2^2 = N5
    return (P(r, T), sq(v1), sq(vm), sq(v3), N5, D5)
SPL = {r: split(r) for r in R}
assert all(sum(SPL[r][1:5]) == 2 for r in R)
cls = defaultdict(list)
for r in R: cls[SPL[r]].append(r)
sec['classes of roots by (frames a day, square on T line, on half line, in third plane, in four-space, D5)'] = [
    {'f': fr(k[0]), 'on T': fr(k[1]), 'half line': fr(k[2]), 'third plane': fr(k[3]), 'four-space': fr(k[4]), 'D5 (r1^2-r2^2 = D5/sqrt5)': fr(k[5]), 'roots': len(v), 'kinds': dict(Counter(kind(r) for r in v))}
    for k, v in sorted(cls.items(), key=lambda kv: (kv[0][0], kv[0][2], kv[0][3], kv[0][5]))]
# rings of the five-then-four turn on E8 parts, by name
def Lr(r): return tuple(e8.mat_apply(L_, r))
seen = set(); rings = []
for r in R:
    if r in seen: continue
    ring = [r]; y = Lr(r)
    while y != r: ring.append(y); y = Lr(y)
    seen.update(ring); rings.append(ring)
sec['rings: (length, how many)'] = sorted(Counter(len(x) for x in rings).items())
sec['rings by name'] = [{'length': len(x), 'f': fday[x[0]], 'kinds': dict(Counter(kind(r) for r in x)), 'slabs': dict(sorted(Counter(e8.top(r) for r in x).items())), 'split': [fr(t) for t in SPL[x[0]]]} for x in sorted(rings, key=lambda x: (fday[x[0]], len(x)))]
# the hub direction and named directions split
def splitv(v): return {'on T (pairing with T)': fr(P(v, T)), 'square on T line': fr(sq(mv(E1, v))), 'half line': fr(sq(mv(Em, v))), 'third plane': fr(sq(mv(E3, v))), 'four-space': fr(sq(mv(E5, v))), 'square': fr(sq(v))}
HYP = d_from_forces((-2, -2, -2, 3, 3))
sec['named directions split over the pieces'] = {'the hub direction': splitv(H), 'the put-in charge direction (times 3)': splitv(D3Q), 'the other charge-shaped direction': splitv(D3Q2),
                                                 'hypercharge direction (-2,-2,-2,3,3)': splitv(HYP), 'the top root': splitv(TH),
                                                 'node 6 direction (0,1,1,1,-3 on the places)': splitv(d_from_room((0, 1, 1, 1, -3))),
                                                 'colour ladder (-1,0,1 on slots 0,1,2)': splitv(d_from_forces((-1, 0, 1, 0, 0))), 'room ladder (-2..2)': splitv(d_from_room((-2, -1, 0, 1, 2)))}
for e in EDGES9: sec['named directions split over the pieces'][JNAME[e] + ' vector'] = splitv(JV[e])
sec['kept directions of the five (3) and the four (4): which pieces'] = {
    'five keeps: rank inside half line, third plane, four-space': [mrank(matmul(E, [[(F(A_[i][j]) + (1 if i == j else 0)) / 2 for j in range(8)] for i in range(8)])) for E in (Em, E3, E5)],
    'four keeps: rank inside half line, third plane, four-space': [mrank(matmul(E, [[(F(B_[i][j]) + (1 if i == j else 0)) / 2 for j in range(8)] for i in range(8)])) for E in (Em, E3, E5)]}
OUT['2b_pieces_of_the_nine_step'] = sec

# ------------------------------------------------------------------ 2c. E8's own plane: the eight node mirrors, four and four
# the field Q(lam), lam = 2 cos(pi/30), lam^8 = 7 lam^6 - 14 lam^4 + 8 lam^2 - 1
LAMF = 2 * math.cos(math.pi / 30)
RED = [F(-1), F(0), F(8), F(0), F(-14), F(0), F(7), F(0)]


class K:
    __slots__ = ('c',)
    def __init__(self, c):
        self.c = tuple(F(x) for x in c)
    @staticmethod
    def of(x): return x if isinstance(x, K) else K((x,) + (0,) * 7)
    def __add__(self, o): o = K.of(o); return K(a + b for a, b in zip(self.c, o.c))
    __radd__ = __add__
    def __neg__(self): return K(-a for a in self.c)
    def __sub__(self, o): return self + (-K.of(o))
    def __rsub__(self, o): return K.of(o) - self
    def __mul__(self, o):
        o = K.of(o); p = [F(0)] * 15
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    if b: p[i + j] += a * b
        for d in range(14, 7, -1):
            t = p[d]
            if t:
                p[d] = F(0)
                for i in range(8): p[d - 8 + i] += t * RED[i]
        return K(p[:8])
    __rmul__ = __mul__
    def inv(self):
        cols = []
        for j in range(8):
            cols.append((self * K(tuple(1 if i == j else 0 for i in range(8)))).c)
        Mx = [[cols[j][i] for j in range(8)] for i in range(8)]
        return K(solve(Mx, [1, 0, 0, 0, 0, 0, 0, 0]))
    def __truediv__(self, o): return self * K.of(o).inv()
    def __eq__(self, o): return self.c == K.of(o).c
    def __hash__(self): return hash(self.c)
    def fl(self): return sum(float(a) * LAMF ** i for i, a in enumerate(self.c))
    def s(self): return ' + '.join(('%s' % a if i == 0 else '%s L^%d' % (a, i)) for i, a in enumerate(self.c) if a) or '0'


LAM = K((0, 1, 0, 0, 0, 0, 0, 0))
assert (LAM * LAM * LAM * LAM) * (LAM * LAM * LAM * LAM) == K(RED)
I4 = [8, 6, 4, 1]; J4 = [7, 5, 2, 3]
ADJ = {j: [] for j in range(1, 9)}
for a, b in e8.EDGES: ADJ[a].append(b); ADJ[b].append(a)
cw = {8: K.of(1)}; cw[7] = LAM * cw[8]; cw[6] = LAM * cw[7] - cw[8]; cw[5] = LAM * cw[6] - cw[7]; cw[4] = LAM * cw[5] - cw[6]
cw[2] = cw[4] / LAM
cw[3] = LAM * cw[4] - cw[5] - cw[2]
cw[1] = cw[3] / LAM
assert all(LAM * cw[j] == sum((cw[i] for i in ADJ[j]), K.of(0)) for j in range(1, 9))
assert all(cw[j].fl() > 0 for j in cw)
CINV = [list(fund(j)) for j in range(8)]            # fund(j)[i] = pairing of weights j, i  (inverse of C)
def wpair(u, v): return sum((u[i] * v[j] * CINV[i][j] for i in range(8) for j in range(8)), K.of(0))    # u, v given by their weight coordinates
RHO_I = [cw[j + 1] if (j + 1) in I4 else K.of(0) for j in range(8)]       # sum over the four of c_i w_i  (kept by the other four's mirrors)
SIG_J = [cw[j + 1] if (j + 1) in J4 else K.of(0) for j in range(8)]
g11 = wpair(RHO_I, RHO_I); g12 = wpair(RHO_I, SIG_J); g22 = wpair(SIG_J, SIG_J)
det = g11 * g22 - g12 * g12
def rad2(r):
    x = sum((cw[j] * r[j - 1] for j in I4), K.of(0)); y = sum((cw[j] * r[j - 1] for j in J4), K.of(0))
    return (x * x * g22 - 2 * (x * y * g12) + y * y * g11) / det
def xy(r):
    return (sum((cw[j] * r[j - 1] for j in I4), K.of(0)), sum((cw[j] * r[j - 1] for j in J4), K.of(0)))
A8 = e8.mat_of(lambda v: half_lin(J4, v)); B8 = e8.mat_of(lambda v: half_lin(I4, v))
C8 = matmul(B8, A8)                                   # first 7,5,2,3 then 8,6,hub,1
sec = {'order of E8 own turn (four and four)': order_of(C8)}
grp8 = {str(ID)}; todo = [ID]
while todo:
    X = todo.pop()
    for G in (A8, B8):
        Y = matmul(G, X)
        if str(Y) not in grp8: grp8.add(str(Y)); todo.append(Y)
sec['size of the group of the two fours'] = len(grp8)
seen = set(); rings8 = []
for r in R:
    if r in seen: continue
    ring = [r]; y = tuple(e8.mat_apply(C8, r))
    while y != r: ring.append(y); y = tuple(e8.mat_apply(C8, y))
    seen.update(ring); rings8.append(ring)
sec['rings'] = sorted(Counter(len(x) for x in rings8).items())
R2 = {r: rad2(r) for r in R}
sec['radius squared is one number on each ring'] = all(len({R2[r] for r in ring}) == 1 for ring in rings8)
sec['the eight radii squared are different'] = len({R2[ring[0]] for ring in rings8}) == 8
sec['weights of the nodes in the plane (node 8 = 1)'] = {nm(j): [cw[j].s(), round(cw[j].fl(), 6)] for j in range(1, 9)}
sec['gram of the two directions (four-side, other-side)'] = [round(g11.fl(), 6), round(g12.fl(), 6), round(g22.fl(), 6)]
sec['cosine of the angle between the two kept directions'] = round(g12.fl() / math.sqrt(g11.fl() * g22.fl()), 9); sec['cos(pi/30)'] = round(math.cos(math.pi / 30), 9)
sec['the mirrors 7,5,2,3 send (x4, xJ) to (x4, lam x4 - xJ); the mirrors 8,6,hub,1 send to (lam xJ - x4, xJ)'] = all(
    xy(tuple(e8.mat_apply(A8, r))) == (xy(r)[0], LAM * xy(r)[0] - xy(r)[1]) and xy(tuple(e8.mat_apply(B8, r))) == (LAM * xy(r)[1] - xy(r)[0], xy(r)[1]) for r in R)
ringtab = []
for ring in sorted(rings8, key=lambda x: R2[x[0]].fl()):
    nodes_in = [nm(j + 1) for j in range(8) if e8.node(j) in ring]
    ringtab.append({'radius squared': round(R2[ring[0]].fl(), 6), 'radius': round(math.sqrt(R2[ring[0]].fl()), 6), 'exact': R2[ring[0]].s(),
                    'node roots on it': nodes_in, 'radius squared over (node weight squared)': [round(R2[ring[0]].fl() / cw[j + 1].fl() ** 2, 9) for j in range(8) if e8.node(j) in ring],
                    'slabs': dict(sorted(Counter(e8.top(r) for r in ring).items())), 'kinds': dict(sorted(Counter(kind(r) for r in ring).items())),
                    'matter members by copy (copy: members)': {('mirror ' if mir else '') + 'copy %d' % k: sorted(memname(r).replace('mirror of ', '') for r in ring if copynum(r) == (k, mir)) for k in range(1, 5) for mir in (False, True) if any(copynum(r) == (k, mir) for r in ring)},
                    'hub levels': dict(sorted(Counter(r[3] for r in ring).items())), 'closed under opposites': all(neg(r) in ring for r in ring),
                    'charges (3Q)': dict(sorted(Counter(int(3 * charges.electric(r)) for r in ring).items())),
                    'others, named': sorted(nice(r) for r in ring if ROW[r]['g'] in ('carriers', 'nocharge', 'weakpair'))})
sec['the eight rings, innermost first'] = ringtab
# how the hub direction and the uncut day sit to the plane
def wcoords(v): return [P(v, e8.node(j)) for j in range(8)]            # weight coordinates of a vector
def planepart(v):
    wc = wcoords(v)
    x = sum((cw[j] * CINV[j - 1][i] * wc[i] for j in I4 for i in range(8)), K.of(0)); y = sum((cw[j] * CINV[j - 1][i] * wc[i] for j in J4 for i in range(8)), K.of(0))
    return ((x * x * g22 - 2 * (x * y * g12) + y * y * g11) / det)
sec['share of the square that lies in the plane'] = {'the hub direction': round(planepart(H).fl() / 30, 9), 'the uncut day T': round(planepart(T).fl() / float(P(T, T)), 9), 'the top root': round(planepart(TH).fl() / 2, 9),
                                                     'the put-in charge direction': round(planepart(D3Q).fl() / float(P(D3Q, D3Q)), 9), 'hypercharge': round(planepart(HYP).fl() / float(P(HYP, HYP)), 9),
                                                     'a root of each ring (radius squared over 2)': [round(R2[ring[0]].fl() / 2, 6) for ring in sorted(rings8, key=lambda x: R2[x[0]].fl())]}
x = tuple(H); kk = None
for k in range(30):
    if tuple(x) == tuple(T): kk = k
    if tuple(x) == neg(T): kk = -k
    x = e8.mat_apply(C8, x)
sec['T is the hub direction carried by E8 own turn this many times (None: not on that round)'] = kk
x = tuple(H); kk2 = None
C8i = matmul(A8, B8)
for k in range(30):
    if tuple(x) == tuple(T): kk2 = k
    x = e8.mat_apply(C8i, x)
sec['or by the turn the other way round'] = kk2
OUT['2c_E8_own_plane'] = sec

# ------------------------------------------------------------------ 5/2: the straight line in the stack
def X5(v): return sum(MARKS[j] * v[(j - 1) if j else 8] for j in FIVE)
def X4(v): return sum(MARKS[j] * v[j - 1] for j in FOUR)
ok_a = ok_b = ok_line = True; ok_f = set()
for r in R:
    for n in (0, 3):
        v = stack.of_pair(r, n); va = half_stack(FIVE, v); vb = half_stack(FOUR, v)
        ok_a &= (X5(va), X4(va)) == (2 * X4(v) - X5(v), X4(v))
        ok_b &= (X5(vb), X4(vb)) == (X5(v), 2 * X5(v) - X4(v))
        ok_f.add((X5(v) - X4(v)) == -fday[r]); ok_f.add((X5(v) - X4(v)) == fday[r])
    v = stack.of_pair(r, 0); s0 = X5(v) + X4(v)
    for k in range(1, 61):
        v = half_stack(FIVE if k % 2 == 1 else FOUR, v)
        ok_line &= (X5(v) + X4(v) == s0 + 2 * k * fday[r])
W = tuple(MARKS[j] for j in range(1, 9))           # weight coordinates: the marks
def wcount(r): return sum(MARKS[j] * r[j - 1] for j in range(1, 9))
sec = {'sum of squared marks: five, four': [sum(MARKS[j] ** 2 for j in FIVE), sum(MARKS[j] ** 2 for j in FOUR)],
       'five: (X5, X4) -> (2 X4 - X5, X4)': ok_a, 'four: (X5, X4) -> (X5, 2 X5 - X4)': ok_b,
       'X4 - X5 = frames a day (five first) for every root and frame': all((X4(stack.of_pair(r, n)) - X5(stack.of_pair(r, n))) == fday[r] for r in R for n in (0, 1, 5)),
       'X5 + X4 moves by exactly 2 f at every half-step': ok_line,
       'X5 + X4 = 120 frame + marks-weighted count of the E8 part': all(X5(stack.of_pair(r, n)) + X4(stack.of_pair(r, n)) == 120 * n + wcount(r) for r in R for n in (0, 2)),
       'range of the marks-weighted count over the roots': [min(wcount(r) for r in R), max(wcount(r) for r in R)],
       'frame after k half-steps = (2 k f + count at start - count where it stands) / 120': all(120 * HIST[r][k][1] == 2 * k * fday[r] + wcount(r) - wcount(HIST[r][k][0]) for r in R for k in range(61))}
OUT['2d_the_straight_line_in_the_stack'] = sec

# ------------------------------------------------------------------ 3. frames by half-steps
sec = {}
steps = {r: [HIST[r][k][1] - HIST[r][k - 1][1] for k in range(1, 61)] for r in R}
sec['only odd half-steps (the five) move a frame'] = all(steps[r][k] == 0 for r in R for k in range(1, 60, 2))
per = Counter()
for k in range(0, 60, 2):
    per[tuple(sum(1 for r in R if steps[r][k] == s) for s in (1, -1, 2, -2))] += 1
sec['at each five-half: how many things step (+1, -1, +2, -2): how many of the thirty'] = {str(k): v for k, v in per.items()}
sec['f flips at each half-step (the name stood as has frames a day -f after an odd count)'] = all(fday[HIST[r][k][0]] == (fday[r] if k % 2 == 0 else -fday[r]) for r in R for k in range(61))
byf = defaultdict(list)
for r in R: byf[fday[r]].append(r)
stair = {}
for f in sorted(byf):
    rs = byf[f]
    pats = Counter()
    mono = 0
    for r in rs:
        st = [steps[r][k] for k in range(0, 60, 2)]
        pos = sum(1 for s in st if s > 0); negc = sum(1 for s in st if s < 0)
        mono += (pos == 0 or negc == 0)
        when = [i + 1 for i, s in enumerate(st) if s != 0]
        gaps = sorted(set((when[(i + 1) % len(when)] - when[i]) % 30 or 30 for i in range(len(when)))) if when else []
        pats[(pos, negc, tuple(gaps))] += 1
    stair[f] = {'roots': len(rs), 'never step back': mono, '(steps on, steps back, gaps between steps in five-halves): roots': {str(k): v for k, v in sorted(pats.items())}}
sec['staircases by frames a day'] = stair
# returns
ret = defaultdict(Counter)
oddret_frames = Counter(); oddret_roots = set()
for r in R:
    lst = tuple((k, HIST[r][k][1]) for k in range(1, 61) if HIST[r][k][0] == r)
    ret[fday[r]][str(lst)] += 1
    for k, n in lst:
        if k % 2 == 1: oddret_frames[n] += 1; oddret_roots.add(r)
sec['back as itself: (half-steps, frame) lists, by frames a day'] = {f: dict(v) for f, v in sorted(ret.items())}
sec['back as itself after an odd count: frames then'] = dict(oddret_frames)
sec['things ever back as themselves after an odd count'] = {'count': len(oddret_roots), 'kinds': dict(Counter(kind(r) for r in oddret_roots)), 'by f': dict(sorted(Counter(fday[r] for r in oddret_roots).items()))}
# frame distributions
def dist(rs, k): return dict(sorted(Counter(HIST[r][k][1] for r in rs).items()))
MATTER = [r for r in R if ROW[r]['g'] == 'matter' and not copynum(r)[1]]
sec['frames of the 240 after k half-steps (k: frame: count)'] = {k: dist(R, k) for k in (1, 2, 3, 4, 10, 20, 30, 40, 50, 59, 60)}
sec['frames of the 64 members (matter side) after k half-steps'] = {k: dist(MATTER, k) for k in (1, 2, 3, 4, 10, 20, 30, 40, 50, 59, 60)}
sec['frames a day by copy (sorted), five first'] = {'copy %d' % k: sorted(fday[r] for r in copyset[k]) for k in range(1, 5)}
sec['frames a day sum by copy'] = {'copy %d' % k: sum(fday[r] for r in copyset[k]) for k in range(1, 5)}
sec['frames a day by member, copies 1..4'] = {('%s(%s)' % (m, c) if c else m): [fday[mat[(k, m, c)]] for k in range(1, 5)] for (m, c) in members}
sec['all of one kind at one frame other than nought, at some half-step'] = {}
SETS = {'copy %d' % k: copyset[k] for k in range(1, 5)}
SETS.update({'mirror copy %d' % k: [neg(r) for r in copyset[k]] for k in range(1, 5)})
SETS['the 64 members'] = MATTER; SETS['all 240'] = list(R)
SETS['carriers between copies'] = list(CARRNAME)
for g in ('weakpair', 'coltrip', 'slab5', 'leptoquark'):
    SETS[GN[g]] = [r for r in R if ROW[r]['g'] == g]
together = {}
for name, rs in SETS.items():
    ks = [(k, HIST[rs[0]][k][1]) for k in range(1, 61) if len({HIST[r][k][1] for r in rs}) == 1 and HIST[rs[0]][k][1] != 0]
    together[name] = ks
sec['all of one kind at one frame other than nought, at some half-step'] = {k: str(v) for k, v in together.items()}
stept = defaultdict(list)
for name, rs in SETS.items():
    for k in range(0, 60, 2):
        ss = {steps[r][k] for r in rs}
        if len(ss) == 1 and 0 not in ss: stept[name].append((k + 1, ss.pop()))
sec['a whole set stepping together at a five-half: (half-step, step)'] = {k: str(v) for k, v in stept.items()}
# largest set with one and the same staircase
hc = defaultdict(list)
for r in R: hc[tuple(HIST[r][k][1] for k in range(61))].append(r)
big = sorted(hc.items(), key=lambda kv: -len(kv[1]))
sec['things with one and the same staircase: class sizes'] = dict(sorted(Counter(len(v) for v in hc.values()).items()))
sec['the largest classes'] = [{'size': len(v), 'kinds': dict(Counter(kind(r) for r in v)), 'f': sorted(set(fday[r] for r in v)), 'frames at half-steps 0..60 (odd ones)': [h[k] for k in range(1, 61, 2)]} for h, v in big[:6]]
# among those that end a frame or more on: the first half-step by which all 240 have left frame 0 for good? and the largest set stepping on together, by kind stood as
sec['what steps at any five-half, by the name stood as (always the same 114)'] = dict(Counter(kind(r) + ' %+d' % P(r, TH) for r in R if P(r, TH) != 0))
# by original name: at each five-half the kinds of the 57 that step on
sec['who steps on at five-half 1, 2, 3 (original names)'] = {k: dict(Counter(kind(r) for r in R if steps[r][2 * (k - 1)] > 0)) for k in (1, 2, 3)}
# two rings by name
def path(r, upto=None):
    L = len([1 for k in range(2, 61, 2) if HIST[r][k][0] == r][:1]) and next(k for k in range(2, 61, 2) if HIST[r][k][0] == r)
    return [{'half-step': k, 'by': 'start' if k == 0 else ('five' if k % 2 else 'four'), 'stands as': nice(HIST[r][k][0]), 'frame': HIST[r][k][1], 'hub level': HIST[r][k][0][3]} for k in range(0, (upto or L) + 1)]
fmax = max(fday.values())
tops = [r for r in R if fday[r] == fmax]
sec['the furthest movers (+%d)' % fmax] = [nice(r) for r in tops]
sec['the furthest movers back'] = [nice(r) for r in R if fday[r] == -fmax]
sec['path of the first furthest mover'] = path(tops[0])
e1 = mat[(1, 'e', '')]; n1 = mat[(1, 'nu', '')]
sec['path of the electron of copy 1 (frames a day %d)' % fday[e1]] = path(e1)
sec['path of the pair at rest'] = path(ROOT_M[0])
sec['path of one of the six at rest'] = path(ROOT_3[0])
OUT['3_frames_by_half_steps'] = sec

# ------------------------------------------------------------------ 4. lining up
def arith(xs): return len({xs[i + 1] - xs[i] for i in range(len(xs) - 1)}) == 1
def lined6(v): return arith([v[3], v[4], v[5], v[6], v[7], v[8]])          # hub, 5, 6, 7, 8, closing (nine counts)
def lined5(v): return arith([v[3], v[4], v[5], v[6], v[7]])                # hub .. 8 only
def lined8(v): return arith([v[0], v[2], v[3], v[4], v[5], v[6], v[7], v[8]])   # 1, 3, hub, 5, 6, 7, 8, closing
sec = {}
sec['marks along hub, 5, 6, 7, 8, closing'] = [MARKS[4], MARKS[5], MARKS[6], MARKS[7], MARKS[8], MARKS[0]]
sec['lined up (hub to closing) does not depend on the frame'] = all(len({lined6(stack.of_pair(r, n)) for n in range(-3, 4)}) == 1 for r in R)
LIN6 = [r for r in R if lined6(stack.of_pair(r, 0))]
sec['roots lined up, hub to closing'] = {'count': len(LIN6), 'kinds': dict(Counter(kind(r) for r in LIN6)), 'named': [nice(r) + ' ' + str(list(r)) for r in LIN6], 'common difference': dict(Counter(r[7] for r in LIN6))}
LIN5 = [r for r in R if lined5(stack.of_pair(r, 0))]
sec['roots with an arithmetic row on hub to node 8 only (frame 0; this form depends on the frame? %s)' % (not all(len({lined5(stack.of_pair(r, n)) for n in range(-3, 4)}) == 1 for r in R))] = {'count': len(LIN5), 'kinds': dict(Counter(kind(r) for r in LIN5)), 'rows': dict(Counter(str(list(r[3:8])) for r in LIN5))}
sec['lined up along the whole path 1, 3, hub, ..., closing, by frame n = -2..2'] = {n: [nice(r) for r in R if lined8(stack.of_pair(r, n))] for n in range(-2, 3)}
LSET = set(LIN6)
when = {r: [k for k in range(60) if HIST[r][k][0] in LSET] for r in R}
sec['how many half-steps of the sixty a thing stands lined up: things'] = dict(sorted(Counter(len(when[r]) for r in R).items()))
sec['the same by frames a day (f: {times: things})'] = {f: dict(sorted(Counter(len(when[r]) for r in byf[f]).items())) for f in sorted(byf)}
sec['things lined up at half-step k (k: count), k = 0..59'] = [sum(1 for r in R if k in when[r]) for k in range(60)]
# a thing lined up with difference c (= count on node 8) steps c frames if the next half is the five
sec['lined up just before a five-half: the frame step then equals minus the common difference... (step, node 8 count) pairs'] = dict(Counter(str((steps[r][k], HIST[r][k][0][7])) for r in R for k in when[r] if k % 2 == 0))
sec['by ring of the turn: times lined up in the ring own round'] = [{'length': len(x), 'f': fday[x[0]], 'lined roots on it': [nice(r) for r in x if r in LSET]} for x in sorted(rings, key=lambda x: (fday[x[0]], len(x))) if any(r in LSET for r in x)]
# after a five-half the things stand as five-images: on the odd rings
sec['lined roots: frames a day'] = dict(sorted(Counter(fday[r] for r in LIN6).items()))
sec['lined roots: where the five and the four send them'] = {nice(r): [nice(IMG['five'][r][0]) + (' [frame %+d]' % IMG['five'][r][1] if IMG['five'][r][1] else ''), nice(IMG['four'][r][0])] for r in LIN6}
# two-colour form: the two weighted counts
sec['members of copy 1: (X5, X4) at frame 0'] = {('%s(%s)' % (m, c) if c else m): [X5(stack.of_pair(mat[(1, m, c)], 0)), X4(stack.of_pair(mat[(1, m, c)], 0))] for (m, c) in members}
sec['things with X5 = X4 (at rest): count'] = sum(1 for r in R if X5(stack.of_pair(r, 0)) == X4(stack.of_pair(r, 0)))
# exactly on the straight line: marks-weighted count of the stand equals that at the start (frame = k f / 60 exactly)
on_line = {r: [k for k in range(1, 61) if wcount(HIST[r][k][0]) == wcount(r)] for r in R}
sec['half-steps at which a thing stands exactly on its straight line (weighted count as at the start), by f: {list: things}'] = {f: dict(Counter(str(on_line[r]) for r in byf[f]).most_common(4)) for f in sorted(byf)}
OUT['4_lining_up'] = sec


# ------------------------------------------------------------------ APPENDED (second execution): turnings-over, single mirrors by name
sec = {}
# the 26 roots the five turns over
TO5 = [r for r in R if IMG['five'][r][0] == neg(r)]; TO4 = [r for r in R if IMG['four'][r][0] == neg(r)]
weak = [r for r in TO5 if ROW[r]['g'] == 'carriers' and not ROW[r]['name'].startswith('colour')]
rest24 = [r for r in TO5 if r not in weak]
four_roots = [NODEROOT[j] for j in (0, 7, 5, 3)]
sec['five turns over'] = {'count': len(TO5), 'kinds': dict(Counter(kind(r) for r in TO5)), 'without the weak pair: count, rank': [len(rest24), rank_of(rest24)],
                          'each of those 24 pairs to nought with node 2': all(P(r, e8.node(1)) == 0 for r in rest24),
                          'the 16 Higgs-shaped among them are half of (plus or minus the roots of closing, 7, 5, 3)': all(
                              any(tuple(F(sum(sg[i] * four_roots[i][k] for i in range(4)), 2) for k in range(8)) == tuple(F(x) for x in r) for sg in itertools.product((1, -1), repeat=4))
                              for r in rest24 if ROW[r]['g'] == 'weakpair'),
                          'the Higgs-shaped turned over: places': sorted(ROW[r]['rl'] for r in rest24 if ROW[r]['g'] == 'weakpair'),
                          'the Higgs-shaped not turned over: places': sorted(ROW[r]['rl'] for r in R if ROW[r]['g'] == 'weakpair' and r not in TO5)}
sec['four turns over'] = {'count': len(TO4), 'kinds': dict(Counter(kind(r) for r in TO4))}
# half-step rings: is a thing ever standing as its own opposite; how often is it turned over
tover = {}
for r in R:
    ys = [HIST[r][k][0] for k in range(61)]
    per = next(k for k in range(2, 61, 2) if ys[k] == r)
    by5 = [k + 1 for k in range(0, per, 2) if ys[k + 1] == neg(ys[k])]
    by4 = [k + 1 for k in range(1, per, 2) if ys[k + 1] == neg(ys[k])]
    opp = [k for k in range(1, per) if ys[k] == neg(r)]
    tover[r] = (per, len(by5), len(by4), tuple(opp), tuple(by5), tuple(by4))
sec['by frames a day: (half-steps round, times turned over by the five, by the four, stands as its own opposite at): things'] = {
    f: {str(k): v for k, v in Counter(tover[r][:4] for r in byf[f]).most_common()} for f in sorted(byf)}
sec['things that are turned over at some half-step: count'] = sum(1 for r in R if tover[r][1] + tover[r][2] > 0)
sec['the frame step when the five turns a thing over'] = dict(Counter(steps[r][k - 1] for r in R for k in tover[r][4]))
# the two-sided group: orbits of the 240 under the two halves
seen = set(); orbs = []
for r in R:
    if r in seen: continue
    o = {r}; todo = [r]
    while todo:
        x = todo.pop()
        for lab in ('five', 'four'):
            y = IMG[lab][x][0]
            if y not in o: o.add(y); todo.append(y)
    seen |= o; orbs.append(o)
sec['orbits of the 240 under the two halves: (size, closed under opposites, |f|): how many'] = {str(k): v for k, v in sorted(Counter((len(o), all(neg(x) in o for x in o), abs(fday[next(iter(o))])) for o in orbs).items())}
sec['orbits by name'] = [{'size': len(o), '|f|': abs(fday[next(iter(o))]), 'kinds': dict(sorted(Counter(kind(x) for x in o).items())), 'slabs': dict(sorted(Counter(e8.top(x) for x in o).items()))} for o in sorted(orbs, key=lambda o: (-abs(fday[next(iter(o))]), len(o)))]
# each single mirror on the member names
single = {}
for j in range(9):
    cnt = Counter()
    for k in range(1, 5):
        for (m, c) in members:
            y, n = img([j], mat[(k, m, c)])
            if ROW[y]['g'] == 'matter' and not copynum(y)[1]:
                cnt['%s -> %s, copy %d -> %d%s' % (m, ROW[y]['mem'], k, copynum(y)[0], '' if n == 0 else ' frame %+d' % n) if (y != mat[(k, m, c)]) else 'kept'] += 1
            else: cnt['%s copy %d -> %s' % (m, k, kind(y))] += 1
    single[nm(j)] = dict(sorted(cnt.items()))
sec['each single mirror on the 64 members'] = single
sec['node 5 alone: member -> member (all four copies alike)'] = dict(Counter('%s -> %s' % (m, ROW[img([5], mat[(k, m, c)])[0]]['mem'] if ROW[img([5], mat[(k, m, c)])[0]]['g'] == 'matter' else kind(img([5], mat[(k, m, c)])[0])) for k in range(1, 5) for (m, c) in members).most_common())
sec['T read on the swapped wires of the four: slots (0 1)(2 3) and 4; places (0 1)(2 3) and 4'] = [frv([P(T, w) for w in FW]), frv([P(T, w) for w in RV])]
sec['T on the six wires a0 p0 p1 p2 p3 p4'] = frv([P(T, w) for w in SIX])
sec['T on the nine wires'] = frv([P(T, w) for w in NINE])
sec['T less (minus the put-in charge direction) on the forces five; pairing of T with node 2 root'] = [frv([P(T, w) + P(D3Q, w) for w in FW]), fr(P(T, e8.node(1)))]
sec['hub own root, node roots: frames a day'] = {nm(j): fday[e8.node(j - 1)] for j in range(1, 9)}; sec['top root frames a day'] = fday[tuple(TH)]
sec['names of the roots the four turns over'] = {nm(j): nice(e8.node(j - 1)) for j in FOUR}; sec['names of the roots the five turns over (its own)'] = {nm(j): nice(tuple(NODEROOT[j])) for j in FIVE}
OUT['6_appended_turnings_over'] = sec


# ------------------------------------------------------------------ APPENDED (third execution): which four of the five span the sixteen Higgs-shaped
sec = {}
for quad in itertools.combinations(FIVE, 4):
    qr = [NODEROOT[j] for j in quad]
    halves = {tuple(F(sum(sg[i] * qr[i][k] for i in range(4)), 2) for k in range(8)) for sg in itertools.product((1, -1), repeat=4)}
    hit = [r for r in R if tuple(F(x) for x in r) in halves]
    sec['half-sums of ' + ', '.join(nm(j) for j in quad)] = {'roots among them': len(hit), 'kinds': dict(Counter(kind(r) for r in hit))}
lone = [nm(j) for j in FIVE if all(P(NODEROOT[j], r) == 0 for r in TO5 if r not in (tuple(NODEROOT[j]), neg(tuple(NODEROOT[j]))))]
sec['the one of the five at right angles to the other 24 turned-over roots'] = lone
for quad in itertools.combinations(FOUR, 4):
    qr = [NODEROOT[j] for j in quad]
    halves = {tuple(F(sum(sg[i] * qr[i][k] for i in range(4)), 2) for k in range(8)) for sg in itertools.product((1, -1), repeat=4)}
    sec['half-sums of the four that are roots'] = sum(1 for r in R if tuple(F(x) for x in r) in halves)
sec['node own roots: frames a day equal plus the mark (four) or minus the mark (five)'] = all(fday[tuple(NODEROOT[j])] == (MARKS[j] if j in FOUR else -MARKS[j]) for j in range(9))
sec['the 15 rounds: every moving thing stands as its own opposite at exactly one half-step of its round, an odd one'] = all(len(tover[r][3]) == 1 and tover[r][3][0] % 2 == 1 for r in R if fday[r] != 0)
sec['path is a there-and-back: with m the half-step at which it stands as its own opposite, the stand at m + k is the opposite of the stand at minus k'] = all(
    all(HIST[r][(tover[r][3][0] + k) % tover[r][0]][0] == neg(HIST[r][(-k) % tover[r][0]][0]) for k in range(tover[r][0])) for r in R if fday[r] != 0)
OUT['7_appended_third'] = sec

json.dump(OUT, open('sims/run1394/results.json', 'w'), indent=1, default=str)
print('done', len(json.dumps(OUT, default=str)))
