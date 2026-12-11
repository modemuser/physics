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

# ---- 1. paths and rings
PATH = {}
for r in R:
    v = stack.of_pair(r, 0); p = [(r, 0)]
    for _ in range(30):
        v = step(v); p.append((E(v), fr_(v)))
    PATH[r] = p
# one turn: frame step = pairing with the top root as the thing stands
ok_theta = all(PATH[r][k + 1][1] - PATH[r][k][1] == P(PATH[r][k][0], TH) for r in R for k in range(30))
keeps_f = all(f_of[PATH[r][k][0]] == f_of[r] for r in R for k in range(31))
rings = []; seen_ = set()
for r in R:
    if r in seen_: continue
    ring = [r]; x = PATH[r][1][0]
    while x != r: ring.append(x); x = PATH[x][1][0]
    seen_ |= set(ring); rings.append(ring)
ringlen = {r: len(rg) for rg in rings for r in rg}
ok_len = all(ringlen[r] == 30 // gcd(abs(f_of[r]), 30) for r in R if f_of[r] != 0)
adv = {r: PATH[r][ringlen[r]][1] for r in R}
assert all(PATH[r][ringlen[r]][0] == r for r in R)
ok_adv = all(adv[r] == f_of[r] // gcd(abs(f_of[r]), 30) for r in R if f_of[r] != 0) and all(adv[r] == 0 for r in R if f_of[r] == 0)
ring_sum_theta = tuple(sum(x[i] for x in next(rg for rg in rings if TH in rg)) for i in range(8))
RINGS_OUT = []
for rg in sorted(rings, key=lambda g: (-abs(f_of[g[0]]), f_of[g[0]], len(g))):
    r0 = rg[0]
    RINGS_OUT.append({'frames_a_day': f_of[r0], 'length': len(rg), 'frames_moved_in_one_round_of_the_ring': adv[r0],
                      'turn by turn: [name, hub level as it stands, frame step taken at this turn]':
                          [[short(x), hub[x], P(x, TH)] for x in rg]})
OUT['1_rings'] = {
    'one turn moves the frame by the pairing with the top root as the thing stands (240 x 30)': ok_theta,
    'the turn keeps frames a day (every root, every turn)': keeps_f,
    'number of rings': len(rings), 'ring lengths (length: how many rings)': dict(sorted(Counter(len(g) for g in rings).items())),
    'ring length is 30/gcd(|f|,30) for every moving root': ok_len,
    'frames moved when first back in its own name is f/gcd(|f|,30)': ok_adv,
    'ring lengths by frames a day': {str(f): sorted(Counter(len(g) for g in rings if f_of[g[0]] == f).items()) for f in range(-6, 7)},
    'top root: frames a day, ring length': [f_of[TH], ringlen[TH]],
    'sum of the top root ring equals T': ring_sum_theta == T,
    'frame steps in one turn: value counts over the 240': dict(sorted(Counter(P(r, TH) for r in R).items())),
    'rings': RINGS_OUT,
}
# frame number after each of the thirty turns, a few named things
def path_frames(r): return [p[1] for p in PATH[r]]
mat = {}
for r in R:
    t = COPY.get(r)
    if t in LABN: mat[(LABN[t], ROW[r]['mem'], ROW[r]['col'] or '')] = r
members = sorted({(m, c) for (_, m, c) in mat})
OUT['1_paths_copy_members'] = {'%s %s copy %d' % (m, c, k): {'frames a day': f_of[mat[(k, m, c)]], 'ring': ringlen[mat[(k, m, c)]],
                                                             'frame number after turns 0..30': path_frames(mat[(k, m, c)]),
                                                             'turns at which it stands in its own copy (any name)': [t for t in range(31) if COPY.get(PATH[mat[(k, m, c)]][t][0]) == LAB[k - 1]],
                                                             'turns at which it stands in any of the four copies': [t for t in range(31) if COPY.get(PATH[mat[(k, m, c)]][t][0]) in LABN],
                                                             'turns at which it is itself': [t for t in range(31) if PATH[mat[(k, m, c)]][t][0] == mat[(k, m, c)]]}
                               for (m, c) in members for k in (1, 2, 3, 4)}
# copy to copy: at turn count t, how many of the 16 members of copy a stand as the same-named member of copy b
c2c = {}
for a in range(1, 5):
    for b in range(1, 5):
        if a == b: continue
        c2c['%d->%d' % (a, b)] = {str(t): sum(1 for (m, c) in members if PATH[mat[(a, m, c)]][t][0] == mat[(b, m, c)]) for t in range(1, 30)
                                  if sum(1 for (m, c) in members if PATH[mat[(a, m, c)]][t][0] == mat[(b, m, c)])}
OUT['1_copy_to_copy_same_name_counts_by_turn (only non-zero shown)'] = c2c
# how many of the 16 stand in which copy/group after t turns
def where(x):
    k, mir = copynum(x)
    if ROW[x]['g'] == 'matter': return ('mirror ' if mir else '') + 'copy %d' % k
    return ROW[x]['g']
OUT['1_copy1_members_stand_where_after_t_turns'] = {str(t): dict(sorted(Counter(where(PATH[mat[(1, m, c)]][t][0]) for (m, c) in members).items())) for t in (1, 2, 3, 5, 6, 10, 15, 29, 30)}
# same path one or ten turns apart? compare the frame-step sequences (cyclic) of same-named members of copies 1 and 2
def steps_seq(r): return tuple(PATH[r][k + 1][1] - PATH[r][k][1] for k in range(30))
same_path = {}
for d in range(30):
    same_path[d] = sum(1 for (m, c) in members if steps_seq(mat[(2, m, c)]) == steps_seq(mat[(1, m, c)])[d:] + steps_seq(mat[(1, m, c)])[:d])
OUT['1_same_frame_step_sequence_copy2_vs_copy1_shifted_by_d_turns (count of 16, d: count, non-zero only)'] = {str(d): v for d, v in same_path.items() if v}

# ---- L as a matrix on E8 parts; its powers 15, 10, 6
def Lf(v):
    # the E8 part of one step on a root
    w = e8.mirror_root(TH, v)
    for j in RORD[1:]: w = e8.mirror_node(j - 1, w)
    return w
assert all(Lf(r) == PATH[r][1][0] for r in R)
LM = e8.mat_of(Lf)
def mpow(A, k):
    X = ID
    for _ in range(k): X = matmul(X, A)
    return X
rest = [r for r in R if f_of[r] == 0]
pcs = []; s_ = set()
for r in rest:
    if r in s_: continue
    comp = {r}; st = [r]
    while st:
        x = st.pop()
        for y in rest:
            if y not in comp and (e8.is_root(e8.sub(x, y)) or y == e8.neg(x)):
                comp.add(y); st.append(y)
    s_ |= comp; pcs.append(sorted(comp))
pcs.sort(key=len)
pair_root = pcs[0][0]
L15 = mpow(LM, 15); L10 = mpow(LM, 10); L6 = mpow(LM, 6)
OUT['1_powers'] = {
    'at rest pieces (sizes)': [len(p) for p in pcs],
    'fifteen turns = the mirror in the at-rest pair root (E8 part)': L15 == e8.mat_of(lambda v: e8.mirror_root(pair_root, v)),
    'the at-rest pair': [short(x) for x in pcs[0]],
    'ten turns fix every vector at right angles to the at-rest six': all(e8.mat_apply(L10, v) == v for v in [r for r in R if all(P(r, x) == 0 for x in pcs[1])]),
    'ten turns: order': order_of(L10), 'six turns: order': order_of(L6), 'fifteen turns: order': order_of(L15),
    'roots fixed by ten turns': sum(1 for r in R if e8.mat_apply(L10, r) == r), 'roots fixed by six turns': sum(1 for r in R if e8.mat_apply(L6, r) == r),
    'roots fixed by fifteen turns': sum(1 for r in R if e8.mat_apply(L15, r) == r),
    'the at-rest six': [short(x) for x in pcs[1]],
    'the at-rest twenty': [short(x) for x in pcs[2]],
}

# ---- 2. hops
closing9 = (0,) * 8 + (1,)
assert closing9 == stack.of_pair(e8.neg(TH), 1)
car34 = R[CAR[(LAB[2], LAB[3])]]; car43 = R[CAR[(LAB[3], LAB[2])]]
OUT['2_closing_is_a_hop'] = {
    'E8 part of the closing root is the carrier copy3->copy4': car34 == e8.neg(TH), 'is the carrier copy4->copy3': car43 == e8.neg(TH),
    'which node mirrors move a frame count (of nodes 1..8)': [j for j in range(1, 9) if any(fr_(smir(j, stack.of_pair(r, 3))) != 3 for r in R)],
    'closing mirror moves the frame of how many of the 240': sum(1 for r in R if fr_(smir(0, stack.of_pair(r, 0))) != 0),
    'carriers by node: 0->1 is node 6, 1->2 node 7, 2->3 node 8 (ordered pair of copies: root)': {'%d->%d' % (LABN[a], LABN[b]): list(R[CAR[(a, b)]]) for a, b in itertools.permutations(LAB, 2)},
}
# closing mirror on the copies, by name
cm = Counter()
for (k, m, c), r in mat.items():
    v = smir(0, stack.of_pair(r, 0)); x = E(v)
    cm[('copy %d' % k, where(x), 'same name' if memname(x) == (m, c) else 'other', fr_(v))] += 1
OUT['2_closing_is_a_hop']['closing mirror on members (from, to, name kept?, frame step): count'] = {str(k): v for k, v in sorted(cm.items())}
# a day as thirty hops: step = A after s0 (s0 first), A = eight node mirrors in RORD[1:]
def A9(v):
    for j in RORD[1:]: v = smir(j, v)
    return v
hops = []; g9 = closing9
for j in range(30):
    g9 = A9(g9); hops.append(g9)
def mir9(g, v):
    c = stack.form(stack.C9, v, g)
    return tuple(a - c * b for a, b in zip(v, g))
ok_h = True
for r in R:
    v0 = stack.of_pair(r, 2); v = v0
    for g in reversed(hops): v = mir9(g, v)        # product s_g1 s_g2 ... s_g30 applied to v: s_g30 first
    w = v0
    for _ in range(30): w = step(w)
    ok_h &= (v == w)
hopE = [E(g) for g in hops]
OUT['2_day_is_thirty_hops'] = {
    'the day equals the product of thirty mirrors in the closing root carried round by the eight node mirrors (240 of 240)': ok_h,
    'every one of the thirty stands one frame up': all(fr_(g) == 1 for g in hops),
    'their E8 parts are thirty different roots': len(set(hopE)) == 30,
    'their E8 parts add to nought': tuple(sum(x[i] for x in hopE) for i in range(8)) == ZERO,
    'how many of the thirty are carriers between copies': sum(1 for x in hopE if ROW[x]['g'] != 'matter' and x in {R[i] for i in CAR.values()}),
    'the thirty by name, in order': [short(x) for x in hopE],
    'by group': dict(Counter(ROW[x]['g'] for x in hopE)),
}
# day against hop: pairing of carriers with T
OUT['2_day_against_hop'] = {'carrier a->b pairs with T to': {'%d->%d' % (LABN[a], LABN[b]): P(R[CAR[(a, b)]], T) for a, b in itertools.permutations(LAB, 2)}}
# explicit check: day o hop o day^-1 = mirror in (carrier, 1 + pairing)
def shiftT(v, s=1): return stack.shift_by(tuple(s * x for x in T), v)
sgn = 1 if all(E(shiftT(stack.of_pair(r, 0))) == r and fr_(shiftT(stack.of_pair(r, 0))) == P(r, T) for r in R) else -1
okd = {}
for a, b in itertools.permutations(LAB, 2):
    c_ = R[CAR[(a, b)]]; hop = stack.of_pair(c_, 1)
    img = shiftT(hop, sgn)
    good = all(shiftT(mir9(hop, shiftT(stack.of_pair(r, n), -sgn)), sgn) == mir9(img, stack.of_pair(r, n)) for r in R[::7] for n in (0, 2))
    okd['%d->%d' % (LABN[a], LABN[b])] = {'the hop carried through a day is the mirror in (carrier, frame)': [list(E(img)) == list(c_), fr_(img)], 'checked': good}
OUT['2_day_against_hop']['day, hop, day back'] = okd

# ---- 3. the lines: forces five, room five, the long arm's five, the line of six
def chain_wires(rs):
    n = len(rs)
    w0 = tuple(sum(F(n - i, n + 1) * rs[i][k] for i in range(n)) for k in range(8))
    ws = [w0]
    for i in range(n): ws.append(tuple(a - b for a, b in zip(ws[-1], rs[i])))
    assert all(sum(w[k] for w in ws) == 0 for k in range(8))
    return ws
NEGTH = e8.neg(TH)
SIX = chain_wires([e8.node(4), e8.node(5), e8.node(6), e8.node(7), NEGTH])     # a0, p0, p1, p2, p3, p4
ARM5 = chain_wires([e8.node(4), e8.node(5), e8.node(6), e8.node(7)])           # the long arm's own five
SIXN = ['a0', 'p0', 'p1', 'p2', 'p3', 'p4']
# the room's places are p0..p4: differences agree with the room's wires
ok_room = all(tuple(a - b for a, b in zip(SIX[i + 1], SIX[j + 1])) == tuple(a - b for a, b in zip(RV[i], RV[j])) for i in range(5) for j in range(5))
ok_room_neg = all(tuple(a - b for a, b in zip(SIX[i + 1], SIX[j + 1])) == tuple(b - a for a, b in zip(RV[i], RV[j])) for i in range(5) for j in range(5))
def six_label(r):
    vals = [P(r, w) for w in SIX]
    hi = max(vals); lo = min(vals)
    if hi == lo: return ('none', ())
    if sorted(set(vals)) == [F(-1), F(0), F(1)] and vals.count(1) == 1 and vals.count(-1) == 1:
        return ('from-to', (SIXN[vals.index(-1)], SIXN[vals.index(1)]))
    ups = tuple(SIXN[i] for i in range(6) if vals[i] == hi)
    assert hi - lo == 1 and len(set(vals)) == 2, vals
    return ('on', ups)
SL = {r: six_label(r) for r in R}
tab = defaultdict(Counter)
for r in R:
    row = ROW[r]; k, mir = copynum(r)
    key = (('mirror of ' if mir else '') + row['mem'] if row['g'] == 'matter' else row['g'] + (': slab %d' % e8.top(r)))
    lab = SL[r]
    if row['g'] == 'matter':
        lab = (lab[0], tuple('p(k)' if x == 'p%d' % k else x for x in lab[1]))
    tab[key][str(lab)] += 1
node5 = e8.node(4)
OUT['3_line_of_six'] = {
    'p0..p4 are the room places 0..4 (differences equal)': ok_room, 'or equal with the opposite sign': ok_room_neg,
    'node 5 root by name': short(node5), 'node 5 root charge': fr(charges.electric(node5)),
    'a0 - p(k) by name, k = 0..4': [short(tuple(int(a - b) for a, b in zip(SIX[0], SIX[k + 1]))) for k in range(5)],
    'p0 - p(k) by name, k = 1..4': [short(tuple(int(a - b) for a, b in zip(SIX[1], SIX[k + 1]))) for k in range(1, 5)],
    'labels on the six wires, by thing (p(k): the copy own place)': {k: dict(v) for k, v in sorted(tab.items())},
    'label kinds count': dict(Counter((SL[r][0], len(SL[r][1])) for r in R).items().__iter__()) and {str(k): v for k, v in sorted(Counter((SL[r][0], len(SL[r][1])) for r in R).items())},
    'a0 read on the forces five and on the room five': [frv(read_forces(SIX[0])), frv(read_room(SIX[0]))],
    'p0 read on the forces five and on the room five': [frv(read_forces(SIX[1])), frv(read_room(SIX[1]))],
    'long arm five wires = a0, p0..p3 up to one common vector': len({tuple(a - b for a, b in zip(ARM5[i], SIX[i])) for i in range(5)}) == 1,
    'the roots of the long arm (nodes 5..8) by name': dict(Counter(where(r) + ' ' + (ROW[r]['mem'] or '') if ROW[r]['g'] == 'matter' else ROW[r]['g'] + ' slab %d' % e8.top(r) for r in R if all(r[i] == 0 for i in range(4)))),
}
# each mirror as a swap of neighbours
def lin(j, v): return e8.mirror_node(j - 1, v) if j >= 1 else e8.mirror_root(TH, v)
def wire_perm(word, wires, names):
    out = {}
    for i, w in enumerate(wires):
        x = w
        for j in word: x = lin(j, x)
        hit = [k for k, y in enumerate(wires) if tuple(y) == tuple(x)]
        out[names[i]] = names[hit[0]] if hit else None
    return out
FN = ['s0', 's1', 's2', 's3', 's4']; RN = ['p0', 'p1', 'p2', 'p3', 'p4']
OUT['3_each_mirror_as_a_swap'] = {('node %d' % j if j else 'closing'): {'forces slots': wire_perm([j], FW, FN), 'six wires': wire_perm([j], SIX, SIXN),
                                                                        'moves a frame': j == 0} for j in ORD}
# the arms' turns in the hub's frame
ARMW = {'weak arm (node 2)': [2], 'colour arm (nodes 1, 3)': [1, 3], 'long arm (nodes 5, 6, 7, 8)': [5, 6, 7, 8]}
def perm_of(word):
    def f(v):
        for j in word: v = lin(j, v)
        return v
    return f
def ordf(f):
    Mx = e8.mat_of(f); return order_of(Mx)
arms = {}
for nm, word in ARMW.items():
    f = perm_of(word)
    kept_names = sum(1 for r in mat.values() if memname(f(r)) == memname(r) and ROW[f(r)]['g'] == 'matter')
    arms[nm] = {'order': ordf(f), 'forces slots': wire_perm(word, FW, FN), 'six wires (None: leaves the line)': wire_perm(word, SIX, SIXN),
                'arm five wires': wire_perm(word, ARM5, ['a0', 'p0', 'p1', 'p2', 'p3']),
                'copy members (of 64) sent to a copy member of the same name and colour word': kept_names,
                'copy k members land in': {('copy %d' % k): dict(Counter(where(f(mat[(k, m, c)])) for (m, c) in members)) for k in range(1, 5)},
                'names: copy 1 member -> where': {'%s %s' % (m, c): short(f(mat[(1, m, c)])) for (m, c) in members}}
OUT['3_arms'] = arms
fa = perm_of([2, 1, 3, 5, 6, 7, 8])
OUT['3_arms']['all three together'] = {'order': ordf(fa), 'keeps the hub direction': fa(H) == H, 'rings on the 240 (length: count)': None}
def rings_of(f):
    s = set(); out = []
    for r in R:
        if r in s: continue
        g = [r]; x = f(r)
        while x != r: g.append(x); x = f(x)
        s |= set(g); out.append(g)
    return out
OUT['3_arms']['all three together']['rings on the 240 (length: count)'] = dict(sorted(Counter(len(g) for g in rings_of(fa)).items()))
OUT['3_arms']['all three together']['ring lengths by hub level'] = {str(l): sorted(Counter(len(g) for g in rings_of(fa) if g[0][3] == l).items()) for l in range(-6, 7)}
# one ring of five of the long arm by name, for u of copy 1 (one colour) and e^c of copy 1, nu^c of copy 1, e of copy 1
f5 = perm_of([5, 6, 7, 8])
def ring_names(f, r):
    g = [r]; x = f(r)
    while x != r: g.append(x); x = f(x)
    return [short(x) for x in g]
OUT['3_long_arm_rings_by_name'] = {'%s %s copy 1' % (m, c): ring_names(f5, mat[(1, m, c)]) for (m, c) in members}

# stack turns of the tails
def stack_turn(word):
    def f(v):
        for j in word: v = smir(j, v)
        return v
    return f
def stack_order(f, limit=400):
    vs = [stack.of_pair(r, n) for r in R[::3] for n in (0, 1)]
    cur = list(vs)
    for k in range(1, limit):
        cur = [f(v) for v in cur]
        if cur == vs: return k
    return None
tails = {}
for nm, word in (('room own turn (6,7,8,closing)', [6, 7, 8, 0]), ('nodes 7,8,closing', [7, 8, 0]), ('line of six (5,6,7,8,closing)', [5, 6, 7, 8, 0]),
                 ('nodes 8,closing', [8, 0]), ('nodes 7,8', [7, 8])):
    f = stack_turn(word); o = stack_order(f)
    lf = perm_of(word)
    d = {'order in the stack': o, 'six wires': wire_perm(word, SIX, SIXN)}
    cc = {}
    for k in range(1, 5):
        cnt = Counter()
        for (m, c) in members:
            v = f(stack.of_pair(mat[(k, m, c)], 0)); x = E(v)
            cnt[(where(x), 'same name' if memname(x) == (m, c) else 'other name', fr_(v))] += 1
        cc['copy %d' % k] = {str(a): b for a, b in sorted(cnt.items())}
    d['copy k members after one turn (where, name kept?, frame step): count'] = cc
    d['members of copy 1 whose name is kept into a copy'] = sorted({m for (m, c) in members if memname(E(f(stack.of_pair(mat[(1, m, c)], 0)))) == (m, c)})
    # follow u (first colour) of copy 1 round
    r0 = mat[(1, 'u', members[[m for m, c in members].index('u')][1])]
    v = stack.of_pair(r0, 0); seq = []
    for _ in range(o):
        v = f(v); seq.append([short(E(v)), fr_(v)])
    d['u of copy 1, turn by turn [name, frame]'] = seq
    r0 = mat[(1, 'nu', '')] if (1, 'nu', '') in mat else None
    if r0:
        v = stack.of_pair(r0, 0); seq = []
        for _ in range(o):
            v = f(v); seq.append([short(E(v)), fr_(v)])
        d['nu of copy 1, turn by turn [name, frame]'] = seq
    tails[nm] = d
OUT['3_tails_in_the_stack'] = tails
# the cut family
STO = {4: [1, 2, 3], 5: [1, 2, 3, 4], 6: [1, 2, 3, 4, 5], 7: [1, 2, 3, 4, 5, 6], 8: [1, 2, 3, 4, 5, 6, 7]}
fam = {}
for cut in (4, 5, 6, 7, 8):
    tail = list(range(cut + 1, 9))
    below = ordf(perm_of(STO[cut]))
    t1 = ordf(perm_of(tail)) if tail else 1
    whole1 = ordf(perm_of(STO[cut] + tail))
    t2 = stack_order(stack_turn(tail + [0]))
    whole2 = stack_order(stack_turn(STO[cut] + tail + [0]))
    fam['cut at node %d' % cut] = {'storey below turns in': below, 'tail without the closing node goes round in': t1, 'together': whole1,
                                   'tail with the closing node goes round in (stack)': t2, 'together (stack)': whole2}
def lcm(xs):
    out = 1
    for x in xs: out = out * x // gcd(out, x)
    return out
fam['least common multiple without the closing node'] = lcm([v['together'] for v in fam.values() if isinstance(v, dict)])
fam['least common multiple with the closing node'] = lcm([v['together (stack)'] for v in fam.values() if isinstance(v, dict)])
OUT['3_cut_family'] = fam
f78 = perm_of([7, 8])
prod1 = lambda v: f5(f78(v)); prod2 = lambda v: f78(f5(v))
OUT['3_five_turn_and_three_turn'] = {'commute': all(f5(f78(r)) == f78(f5(r)) for r in R), 'order of five-turn after three-turn': ordf(prod1), 'order of three-turn after five-turn': ordf(prod2),
                                     'three-turn on the six wires': wire_perm([7, 8], SIX, SIXN), 'five-turn on the arm wires': wire_perm([5, 6, 7, 8], ARM5, ['a0', 'p0', 'p1', 'p2', 'p3'])}

# ---- storeys' own turns
st = {}
for n in range(1, 9):
    word = list(range(1, n + 1)); f = perm_of(word)
    rg = rings_of(f)
    copies_kept = {('copy %d' % k): all(COPY.get(f(mat[(k, m, c)])) == LAB[k - 1] for (m, c) in members) for k in range(1, 5)}
    st['storey %d' % n] = {'order': ordf(f), 'forces slots (None: not a permutation of them)': wire_perm(word, FW, FN),
                           'six wires': wire_perm(word, SIX, SIXN),
                           'rings on the 240 (length: count)': dict(sorted(Counter(len(g) for g in rg).items())),
                           'keeps each copy as a set': copies_kept,
                           'keeps the coefficients on nodes above it': True,
                           'names kept (of 64 copy members)': sum(1 for r in mat.values() if f(r) == r),
                           'charge kept on (of 240)': sum(1 for r in R if charges.electric(f(r)) == charges.electric(r)),
                           'first power that keeps the charge of every root': next((k for k in range(1, ordf(f) + 1) if all(charges.electric(e8.mat_apply(mpow(e8.mat_of(f), k), r)) == charges.electric(r) for r in R)), None)}
OUT['3_storeys_turns'] = st

# ---- 4. the hub's aim
Lh = [H]
for _ in range(30): Lh.append(e8.mat_apply(LM, Lh[-1]))
h_ring_L = next(k for k in range(1, 31) if Lh[k] == H)
sumLh = tuple(sum(Lh[k][i] for k in range(30)) for i in range(8))
# hub level of a thing as it stands at turn k
hubseq = {r: [hub[PATH[r][k][0]] for k in range(30)] for r in R}
okp = all(hubseq[r][k] == P(r, Lh[k]) for r in R for k in range(30))
okp2 = all(hubseq[r][k] == P(r, Lh[(30 - k) % 30]) for r in R for k in range(30))
const = [r for r in R if len(set(hubseq[r])) == 1]
mean_ok = all(F(sum(hubseq[r]), 30) == F(f_of[r], 2) for r in R)
zero_counts = Counter(hubseq[r].count(0) for r in R)
OUT['4_hub_aim_under_the_nine_turn'] = {
    'the hub direction comes back after how many turns': h_ring_L, 'pairing of hub direction with T': P(H, T),
    'sum of the hub direction over thirty turns equals 15 T': sumLh == tuple(15 * x for x in T),
    'hub level as it stands at turn k = pairing with hub direction carried k turns forward / backward': [okp, okp2],
    'roots with constant hub level along the path': len(const),
    'mean hub level over a day is half the frames a day (240 of 240)': mean_ok,
    'how many of the thirty turns a root stands at hub level nought (turns: roots)': dict(sorted(zero_counts.items())),
    'cross table: (frames a day, hub level now): roots': {str(k): v for k, v in sorted(Counter((f_of[r], hub[r]) for r in R).items())},
    'range of hub levels visited, by frames a day': {str(f): sorted({(min(hubseq[r]), max(hubseq[r])) for r in R if f_of[r] == f}) for f in range(-6, 7)},
    'hub level sequences of the rings (first root of each ring)': {('f=%d len %d from %s' % (f_of[g[0]], len(g), short(g[0]))): hubseq[g[0]][:len(g)] for g in sorted(rings, key=lambda g: (-abs(f_of[g[0]]), f_of[g[0]]))},
}
# frame steps against the hub level at which they are taken
OUT['4_hub_aim_under_the_nine_turn']['(hub level as it stands, frame step): roots'] = {str(k): v for k, v in sorted(Counter((hub[r], P(r, TH)) for r in R if P(r, TH) != 0).items())}
OUT['4_hub_aim_under_the_nine_turn']['roots that step a frame (pair with the top root) by where'] = dict(sorted(Counter((where(r), P(r, TH)) for r in R if P(r, TH) != 0).items(), key=str))
OUT['4_hub_aim_under_the_nine_turn']['roots that step a frame (pair with the top root) by where'] = {str(k): v for k, v in OUT['4_hub_aim_under_the_nine_turn']['roots that step a frame (pair with the top root) by where'].items()}
# the roof's own turn out from the hub (the eight node mirrors, the hub's first) carrying the hub direction
def Mf(v):
    for j in ORD[:-1]: v = e8.mirror_node(j - 1, v)
    return v
def Mfr(v):
    for j in RORD[1:]: v = e8.mirror_node(j - 1, v)
    return v
res4 = {}
for nm, f in (('eight mirrors, hub first', Mf), ('eight mirrors, hub last', Mfr)):
    hs = [H]
    for _ in range(30): hs.append(f(hs[-1]))
    onT = [k for k in range(30) if hs[k] == T]; onmT = [k for k in range(30) if hs[k] == e8.neg(T)]
    tri = [hs[0], hs[10], hs[20]]
    perp3 = [r for r in R if all(P(r, x) == 0 for x in tri)]
    zc = Counter(sum(1 for k in range(30) if P(r, hs[k]) == 0) for r in R)
    ext = Counter(sum(1 for k in range(30) if abs(P(r, hs[k])) == 6) for r in R)
    res4[nm] = {'order': ordf(f), 'ring of the hub direction': next(k for k in range(1, 31) if hs[k] == H), 'T on the round at': onT, 'minus T at': onmT,
                'corners 0, 10, 20 add to nought': tuple(a + b + c for a, b, c in zip(*tri)) == ZERO,
                'roots at right angles to all three corners': len(perp3), 'their names': sorted(short(r) for r in perp3),
                'roots at right angles to the aim at each turn (should be 28)': sorted(set(sum(1 for r in R if P(r, hs[k]) == 0) for k in range(30))),
                'number of turns (of 30) at which a root is at right angles to the aim: roots': dict(sorted(zc.items())),
                'number of turns at which a root is at level +-6 of the aim: roots': dict(sorted(ext.items())),
                'roots whose pairing with the aim is the same at every turn': sum(1 for r in R if len({P(r, hs[k]) for k in range(30)}) == 1)}
    # things in step with the aim at the three corners: pairing equal at 0,10,20 -> all nought
    # which turns the 28 at rest under the day are at right angles to the aim
    res4[nm]['for the 28 at rest under the day: turns at which each is at right angles to the aim (name: turns)'] = {short(r): [k for k in range(30) if P(r, hs[k]) == 0] for r in rest}
OUT['4_hub_aim_under_the_roofs_own_turn'] = res4
# with the triangle: f = -(pairing with corner at T) ; hub level + level ten on + level twenty on = 0
# 13 x 13 table already above.

# ---- 5. ladders
room_pos = [r for r in R if ROW[r]['g'] != 'matter' or True]
room_roots = [r for r in R if RL[r][1][0] == 'pair' and FL[r][1][0] != 'set' and all(P(r, FW[k]) == 0 for k in range(5))]
up = [r for r in room_roots if P(r, RV[0]) * 0 == 0 and read_room(r).index(1) < read_room(r).index(-1)]
Rv = d_from_room((2, 1, 0, -1, -2))
half_sum = tuple(F(sum(x[i] for x in up), 2) for i in range(8))
col = [e8.node(0), e8.node(2), e8.add(e8.node(0), e8.node(2))]
Kv = d_from_forces((-2, 0, 2, 0, 0))
OUT['5_ladders'] = {'room roots': len(room_roots), 'earlier place to later place': len(up),
                    'room ladder (2,1,0,-1,-2) is half their sum': half_sum == Rv, 'or minus half their sum': tuple(-x for x in half_sum) == Rv,
                    'colour ladder (-2,0,2) is minus the sum of node 1, node 3 and their sum': tuple(-sum(x[i] for x in col) for i in range(8)) == tuple(Kv),
                    'T less the two ladders is minus the charge direction': tuple(F(T[i]) - Rv[i] - Kv[i] for i in range(8)) == tuple(-x for x in d_from_forces((-1, -1, -1, 3, 0)))}

json.dump(OUT, open('sims/run1391/results.json', 'w'), indent=1, default=str)
brief = {k: v for k, v in OUT.items() if k not in ('1_paths_copy_members',)}
brief['1_rings'] = {k: v for k, v in OUT['1_rings'].items() if k != 'rings'}
print(json.dumps(brief, indent=1, default=str)[:60000])

# ---- added in the second execution (checks of what the first showed; nothing changed above)
X = {}
hs = [H]
for _ in range(30): hs.append(Mfr(hs[-1]))
full = {r for r in R if any(abs(P(r, hs[k])) == 6 for k in range(30))}
X['the roots that reach level +-6 of the aim (roof own turn) are exactly the thirty hop roots'] = (full == set(hopE))
X['the thirty hop roots are one ring of the roof own turn through the top root'] = (TH in set(hopE) and len(set(hopE)) == 30)
X['rings of the nine-turn with no frame step at any turn'] = sum(1 for g in rings if all(P(x, TH) == 0 for x in g))
X['roots that step forward stand at hub level >= 0, back at <= 0'] = all((P(r, TH) <= 0 or hub[r] >= 0) and (P(r, TH) >= 0 or hub[r] <= 0) for r in R)
X['copy 1 after one turn: name -> name'] = {'%s %s' % (m, c): [short(PATH[mat[(1, m, c)]][1][0]), PATH[mat[(1, m, c)]][1][1]] for (m, c) in members}
X['copy 3 after one turn: name -> [name, frame]'] = {'%s %s' % (m, c): [short(PATH[mat[(3, m, c)]][1][0]), PATH[mat[(3, m, c)]][1][1]] for (m, c) in members}
X['copy 1 after fifteen turns: name -> [name, frame]'] = {'%s %s' % (m, c): [short(PATH[mat[(1, m, c)]][15][0]), PATH[mat[(1, m, c)]][15][1]] for (m, c) in members}
X['copy k after one turn stands where'] = {('copy %d' % k): dict(sorted(Counter(where(PATH[mat[(k, m, c)]][1][0]) for (m, c) in members).items())) for k in range(1, 5)}
# roots fixed by each storey turn, by name
for n in range(1, 8):
    f = perm_of(list(range(1, n + 1)))
    fx = [r for r in R if f(r) == r]
    X['storey %d turn leaves fixed' % n] = {'count': len(fx), 'six-wire labels': dict(Counter(str(SL[r]) for r in fx)) if len(fx) <= 30 else 'more than the line'}
# six turns, ten turns, fifteen turns of the nine: what they leave fixed
for k, Mx in ((6, L6), (10, L10), (15, L15)):
    fx = [r for r in R if e8.mat_apply(Mx, r) == r]
    X['%d turns of the nine leave fixed (E8 part)' % k] = {'count': len(fx), 'by frames a day': dict(sorted(Counter(f_of[r] for r in fx).items()))}
# the path of a point: where the origin of a frame stands after k turns (sum of the top root carried round)
tk = [ZERO]
for k in range(30): tk.append(c_step(ORD, tk[-1]))
X['the origin after k turns, k = 0..30 (node coefficients)'] = [list(x) for x in tk]
X['each step of the origin is a root (the top root carried round)'] = all(e8.is_root(e8.sub(tk[k + 1], tk[k])) for k in range(30))
X['the thirty steps of the origin by name'] = [short(e8.sub(tk[k + 1], tk[k])) for k in range(30)]
X['the origin after thirty turns is T'] = tk[30] == T
X['square of the origin position after k turns'] = [P(x, x) for x in tk]
OUT['6_added_checks'] = X
json.dump(OUT, open('sims/run1391/results.json', 'w'), indent=1, default=str)
print('ADDED'); print(json.dumps(X, indent=0, default=str))

# ---- added in the third execution: names for two counts of section 4
Y = {}
zc_ = {r: sum(1 for k in range(30) if P(r, hs[k]) == 0) for r in R}
never = {r for r in R if zc_[r] == 0}
Y['roots never at right angles to the aim (roof own turn) are the thirty hop roots'] = (never == set(hopE))
Y['turns at right angles to the aim, by ring of the roof own turn (ring of first root: count for its roots)'] = sorted(Counter(tuple(sorted({zc_[x] for x in g})) for g in rings_of(Mfr)).items())
Y['nine-turn: turns at hub level nought, by frames a day (f: {turns: roots})'] = {str(f): dict(sorted(Counter(hubseq[r].count(0) for r in R if f_of[r] == f).items())) for f in range(-6, 7)}
OUT['7_added_names'] = Y
json.dump(OUT, open('sims/run1391/results.json', 'w'), indent=1, default=str)
print('ADDED3'); print(json.dumps(Y, indent=0, default=str))
