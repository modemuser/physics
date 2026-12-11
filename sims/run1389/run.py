"""run1389: what the day is. Exact (integers, Fractions). Run from the repo root:
  .venv/bin/python sims/run1389/run.py   (writes sims/run1389/results.json)
COPIED from sims/run1387/run.py (which copied the 256 orders from sims/run1378/run.py), both read first:
the setup (imports, standard_model labels, the two fives' wires, read_forces, read_room), reflect, topo,
c_step, translation, bits_of, the hub's direction H, the named orders (a), (c).
PUT IN (names): E8 and its node order; slots 0,1,2 colour, 3,4 weak; room places numbered by arrival;
the put-in charge 3Q = reading (-1,-1,-1,3,0). The closing mirror placed one step out.
Convention: T is what thirty nine-turns move every POINT by (run 1387's T); "frames" of a root r is pair(r, T)
(run 1387's convention; Turn.lean's beta is the opposite sign for the tower's order).
No mass, no measurements, no gates."""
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


# =================================================================== 1. WHY THIRTY
DAY = {}
ord_counts = Counter(); first_shift = Counter(); fixedline = 0; lower_pure = 0
for bits in ALL:
    order = topo(bits)
    t0 = c_step(order, ZERO)
    L = e8.mat_of(lambda v: e8.sub(c_step(order, v), t0))
    # powers: order of the linear part; a power of the nine-turn is a pure shift exactly when the linear part's power is the identity
    A = L; n = 1; pure = []
    while n <= 60:
        if A == ID: pure.append(n)
        A = matmul(A, L); n += 1
    o = pure[0]
    ord_counts[o] += 1
    first_shift[pure[0]] += 1
    T = translation(order)
    okfix = (e8.mat_apply(L, T) == T) and fixed_dim(L) == 1
    fixedline += okfix
    DAY[bits] = dict(order=order, T=T, L=L)
OUT['1_why_thirty'] = {
    'order_of_the_nine_turns_E8_part_over_256': dict(ord_counts),
    'first_power_of_the_nine_turn_that_is_a_pure_shift_over_256': dict(first_shift),
    'fixed_vectors_of_E8_part_are_exactly_the_multiples_of_T_(256)': fixedline,
    'T_never_nought': all(any(d['T']) for d in DAY.values()),
}

# =================================================================== 2. THE CLOSED FORM
MARK = {0: 1, 1: 2, 2: 3, 3: 4, 4: 6, 5: 5, 6: 4, 7: 3, 8: 2}
assert tuple(MARK[k] for k in range(1, 9)) == e8.THETA
adj = defaultdict(list)
for a, b in EDGES9: adj[a].append(b); adj[b].append(a)
assert all(2 * MARK[k] == sum(MARK[j] for j in adj[k]) for k in range(9))     # each mark is half the sum of its neighbours'
OUT['2_marks'] = {'marks_closing_then_nodes_1to8': [MARK[k] for k in range(9)], 'sum_of_squares_of_marks': sum(v * v for v in MARK.values()),
                  'sum_over_joins_of_products_of_marks': sum(MARK[a] * MARK[b] for a, b in EDGES9),
                  'each_mark_is_half_the_sum_of_its_neighbours': True}


def path(a, b):
    prev = {a: None}; q = [a]
    for n in q:
        for m in adj[n]:
            if m not in prev: prev[m] = n; q.append(m)
    p = [b]
    while prev[p[-1]] is not None: p.append(prev[p[-1]])
    return p[::-1]


def side(a, b):
    """nodes on a's side when the join a-b is cut."""
    seen = {a}; q = [a]
    for n in q:
        for m in adj[n]:
            if m not in seen and not (n == a and m == b): seen.add(m); q.append(m)
    return seen


def reduce9(x):
    """a nine-vector (dict node->number) read in E8: drop the closing node by taking off x0 times the marks."""
    return tuple(F(x.get(k, 0)) - F(x.get(0, 0)) * MARK[k] for k in range(1, 9))


JV = {}
for (a, b) in EDGES9:
    JV[(a, b)] = reduce9({k: MARK[k] for k in side(a, b)})          # the marks' vector cut at the join, a's side
gram_ok = all(P(JV[e], JV[f]) == (MARK[e[0]] * MARK[e[1]] if e == f else 0) for e in EDGES9 for f in EDGES9)
# the other side is the opposite vector
other_ok = all(reduce9({k: MARK[k] for k in side(b, a)}) == neg(JV[(a, b)]) for a, b in EDGES9)
okP2 = okP3 = okP4 = 0
for bits, d in DAY.items():
    pos = {n: i for i, n in enumerate(d['order'])}; T = d['T']
    # P2
    ok = all(P(T, e8.node(k - 1)) == F(sum(MARK[j] for j in adj[k] if pos[j] > pos[k]) - sum(MARK[j] for j in adj[k] if pos[j] < pos[k]), 2) for k in range(1, 9))
    okP2 += ok
    # P3
    ok3 = True
    for k in range(1, 9):
        p = path(0, k); cnt = 0
        for near, far in zip(p, p[1:]):
            cnt += 1 if pos[far] < pos[near] else -1
        ok3 &= (F(MARK[k] * cnt, 2) == T[k - 1])
    okP3 += ok3
    # P4
    S = tuple(sum(F(1 if bit else -1, 2) * JV[e][i] for e, bit in zip(EDGES9, bits)) for i in range(8))
    okP4 += (S == tuple(F(x) for x in T))
OUT['2_closed_form'] = {
    'P2_pairing_with_node_k_is_half(marks_after_minus_marks_before)_(256)': okP2,
    'P3_coefficient_on_node_k_is_half_mark_times_path_count_from_closing_(256)': okP3,
    'P4_T_is_half_the_signed_sum_of_the_eight_join_vectors_(256)': okP4,
    'join_vectors_at_right_angles_with_square_product_of_marks': gram_ok,
    'other_side_gives_the_opposite_vector': other_ok,
    'join_vectors(node coefficients)': {str(e): frv(v) for e, v in JV.items()},
    'join_vector_squares': {str(e): fr(P(v, v)) for e, v in JV.items()},
    'square_of_T_by_the_formula_(sum of products)/4': fr(F(sum(MARK[a] * MARK[b] for a, b in EDGES9), 4)),
    'join_vectors_reading_forces_five': {str(e): frv(read_forces(v)) for e, v in JV.items()},
    'join_vectors_reading_room_five': {str(e): frv(read_room(v)) for e, v in JV.items()},
}
# named directions
D3Q = d_from_forces((-1, -1, -1, 3, 0))
assert all(P(r, D3Q) == 3 * charges.electric(r) for r in R)
DY = d_from_forces((2, 2, 2, -3, -3))
yscale = {P(r, DY) / charges.hyper_A(r) for r in R if charges.hyper_A(r) != 0}
DW = e8.node(1)
named_dirs = {'charge_3Q': D3Q, 'hypercharge(2,2,2,-3,-3)': DY, 'weak(node 2 root)': DW, 'colour_node1_root': e8.node(0),
              'colour_second(1,1,-2,0,0)': d_from_forces((1, 1, -2, 0, 0))}
OUT['2_named_directions'] = {k: {'vector': frv(v), 'square': fr(P(v, v)), 'forces': frv(read_forces(v)), 'room': frv(read_room(v))} for k, v in named_dirs.items()}
OUT['2_named_directions']['hypercharge_direction_pairing_over_hyper_A_values'] = [fr(x) for x in yscale]
OUT['2_named_directions']['weak_direction_pairing_is_2T3'] = all(P(r, DW) == 2 * charges.weak(r) for r in R)


def prop(v, w):
    """v = c w for one number c? return c or None."""
    c = None
    for a, b in zip(v, w):
        if b == 0:
            if a != 0: return None
        else:
            q = F(a) / F(b)
            if c is None: c = q
            elif c != q: return None
    return c


OUT['2_joins_are_named_directions'] = {
    'join(4,5) = c x hypercharge direction, c': fr(prop(JV[(4, 5)], DY)),
    'join(4,2) = c x weak root (node 2), c': fr(prop(JV[(4, 2)], DW)),
    'join(1,3) = c x node 1 root, c': fr(prop(JV[(1, 3)], e8.node(0))),
    'join(3,4) = c x colour second direction (1,1,-2,0,0), c': fr(prop(JV[(3, 4)], named_dirs['colour_second(1,1,-2,0,0)'])),
    'half join(4,5) + half join(4,2) = c x charge direction 3Q, c': fr(prop(tuple(F(1, 2) * (x + y) for x, y in zip(JV[(4, 5)], JV[(4, 2)])), D3Q)),
    'half join(4,5) - half join(4,2), forces reading': frv(read_forces(tuple(F(1, 2) * (x - y) for x, y in zip(JV[(4, 5)], JV[(4, 2)])))),
    'room joins are blind to all of storey 4 (nodes 1,2,3,4)': all(P(JV[e], e8.node(j)) == 0 for e in [(5, 6), (6, 7), (7, 8), (0, 8)] for j in range(4)),
    'forces joins are blind to the room': all(read_room(JV[e]) == (0,) * 5 for e in [(1, 3), (3, 4), (4, 2), (4, 5)]),
}
# P5: the closed forms on the two fives, all 256
okF = okR = 0
JI = {e: i for i, e in enumerate(EDGES9)}
for bits, d in DAY.items():
    e = {k: (1 if bits[JI[k]] else -1) for k in EDGES9}
    e1, e2, e4, e5 = e[(1, 3)], e[(3, 4)], e[(4, 2)], e[(4, 5)]
    # signs read off the join vectors' own readings (printed above): T = half sum eps_e JV_e
    a = tuple(sum(F(e[k], 2) * read_forces(JV[k])[s] for k in [(1, 3), (3, 4), (4, 2), (4, 5)]) for s in range(5))
    b = tuple(sum(F(e[k], 2) * read_room(JV[k])[s] for k in [(5, 6), (6, 7), (7, 8), (0, 8)]) for s in range(5))
    d['f'] = read_forces(d['T']); d['r'] = read_room(d['T'])
    okF += (a == d['f']); okR += (b == d['r'])
    # the explicit hand formulas (signs as the run shows them)
    ah = (e5 + e2 + e1, e5 + e2 - e1, e5 - 2 * e2, -F(3, 2) * (e5 + e4), -F(3, 2) * (e5 - e4))      # prediction P5 as written in the lab notes
    d['hand_forces_ok'] = (ah == d['f'])
    g6, g7, g8, g0 = e[(5, 6)], e[(6, 7)], e[(7, 8)], e[(0, 8)]
    bh = tuple(F(1, 2) * (g6 * x6 + g7 * x7 + g8 * x8 + g0 * x0) for x6, x7, x8, x0 in zip((4, -1, -1, -1, -1), (0, 3, -1, -1, -1), (0, 0, 2, -1, -1), (0, 0, 0, -1, 1)))
    d['hand_room_ok'] = (bh == d['r'])
OUT['2_closed_form_on_the_fives'] = {
    'forces_reading = half signed sum of the four forces-side joins readings (256)': okF,
    'room_reading = half signed sum of the four room-side joins readings (256)': okR,
    'hand formula forces (P5): a = e5(1,1,1,-3/2,-3/2) + e4(0,0,0,-3/2,3/2) + e2(1,1,-2,0,0) + e1(1,-1,0,0,0), e=+1 when the first-named node of the join is taken first (256)': sum(d['hand_forces_ok'] for d in DAY.values()),
    'hand formula room: b = half[g6(4,-1,-1,-1,-1) + g7(0,3,-1,-1,-1) + g8(0,0,2,-1,-1) + g0(0,0,0,-1,1)] (256)': sum(d['hand_room_ok'] for d in DAY.values()),
}

# T = own turn^(10-m) h (run 1387's finding, rechecked) and the hub level
okk = 0
for bits, d in DAY.items():
    o8 = [n for n in d['order'] if n != 0]
    M8 = mat_of_nodes(o8); d['M8'] = M8
    m = sum(bits[JI[k]] for k in [(4, 5), (5, 6), (6, 7), (7, 8)]) + (1 - bits[JI[(0, 8)]])
    d['m'] = m
    v = H
    for _ in range(10 - m): v = e8.mat_apply(M8, v)
    okk += (tuple(v) == d['T'] and d['T'][3] == 6 * m - 15)
OUT['2_T_is_own_turn_to_the_(10-m)_on_h_and_hub_level_6m-15_(256)'] = okk

# =================================================================== named orders
dist = {4: 0}; q_ = [4]
for n in q_:
    for mm in adj[n]:
        if mm not in dist: dist[mm] = dist[n] + 1; q_.append(mm)
ORD_A = [1, 2, 3, 4, 5, 6, 7, 8, 0]
ORD_C = sorted(range(9), key=lambda n: (dist[n], n))
ORD_D = sorted(range(9), key=lambda n: (-dist[n], n))
BA, BC, BD = bits_of(ORD_A), bits_of(ORD_C), bits_of(ORD_D)
TC = DAY[BC]['T']; TA = DAY[BA]['T']
assert TC == (3, 6, 8, 15, 10, 6, 3, 1) and TA == (7, 9, 12, 15, 10, 6, 3, 1)
assert DAY[BD]['T'] == neg(TC)
# out from the hub: coefficient = half mark x (5 - distance from the hub)
OUT['3_out_from_the_hub'] = {
    'order': ORD_C, 'bits': ''.join(map(str, BC)), 'T': list(TC), 'forces': frv(DAY[BC]['f']), 'room': frv(DAY[BC]['r']),
    'T_k = half mark_k (5 - distance of k from the hub)': all(F(MARK[k] * (5 - dist[k]), 2) == TC[k - 1] for k in range(1, 9)),
    'distance_from_hub': {str(k): dist[k] for k in range(9)},
}
Tf = d_from_forces(DAY[BC]['f']); Tr = d_from_room(DAY[BC]['r'])
assert tuple(x + y for x, y in zip(Tf, Tr)) == tuple(F(x) for x in TC)
colpart = tuple(x + y for x, y in zip(Tf, D3Q))       # forces part plus the charge direction
# coefficients on nine named directions (charge-free basis: hypercharge, weak, colour's two, room's four)
coef = {str(e): (1 if b else -1) for e, b in zip(EDGES9, BC)}
OUT['3_out_from_the_hub'].update({
    'forces_part_square': fr(P(Tf, Tf)), 'room_part_square': fr(P(Tr, Tr)),
    'forces_part + charge direction (3Q) reads on forces five': frv(read_forces(colpart)),
    'forces_part = -(3Q direction) + colour part, colour part square': fr(P(colpart, colpart)),
    'colour part = c1 x node1 root + c2 x (1,1,-2,0,0): c1, c2': [fr(F(-1, 2) * prop(JV[(1, 3)], e8.node(0))), fr(F(-1, 2) * prop(JV[(3, 4)], named_dirs['colour_second(1,1,-2,0,0)']))],
    'signs of the eight joins (first-named node first = +1)': coef,
    'T = sum over joins of sign/2 x join vector; in named directions: coefficient on hypercharge(2,2,2,-3,-3)': fr(F(coef['(4, 5)'], 2) * prop(JV[(4, 5)], DY)),
    'coefficient on weak root (node 2)': fr(F(coef['(4, 2)'], 2) * prop(JV[(4, 2)], DW)),
    'room ladder vector reading': frv(read_room(Tr)),
})
chk = tuple(-D3Q[i] + colpart[i] + Tr[i] for i in range(8))
assert chk == tuple(F(x) for x in TC)
# hub direction against the day
OUT['3_out_from_the_hub']['hub direction h reads forces, room'] = [frv(read_forces(H)), frv(read_room(H))]
OUT['3_out_from_the_hub']['T - h reads forces, room'] = [frv(read_forces(e8.sub(TC, H))), frv(read_room(e8.sub(TC, H)))]
OUT['3_out_from_the_hub']['pair(T,h), pair(T,3Q dir), pair(T, hyper dir)'] = [fr(P(TC, H)), fr(P(TC, D3Q)), fr(P(TC, DY))]

# the member's own number
COPYPLACE = {(1, 0, 0): 1, (1, 1, 0): 2, (1, 1, 1): 3, (-3, -2, -1): 4}
bC = DAY[BC]['r']; aC = DAY[BC]['f']


def nslots(r):
    kind, t = FL[r][1]
    return len(t) if kind == 'set' else 0


def member_key(r):
    kind, t = FL[r][1]
    return (M['member'](r), tuple(t))


tab = defaultdict(dict)
for r in R:
    t = COPY.get(r)
    if t in COPYPLACE:
        k = COPYPLACE[t]
        tab[member_key(r)][k] = P(r, TC) - bC[k]
own = {}; lin_ok = True; rows16 = []
feat = []
for key, dct in sorted(tab.items(), key=str):
    assert len(dct) == 4 and len(set(dct.values())) == 1, key
    N = dct[1]
    r = next(r for r in R if COPY.get(r) == (1, 0, 0) and member_key(r) == key)
    x = F(nslots(r) - 2, 2)
    q3 = 3 * charges.electric(r); y = charges.hyper_A(r); t3 = charges.weak(r)
    crung = P(r, colpart)
    lin_ok &= (N == -q3 + crung + bC[0] * x)
    rows16.append({'member': key[0], 'slots': list(key[1]), 'own_number': fr(N), '3Q': fr(q3), 'Y': fr(y), 'T3': fr(t3), 'colour_rung': fr(crung), 'x': fr(x),
                   'frames_in_copies_1..4': [fr(N + bC[k]) for k in (1, 2, 3, 4)]})
    feat.append(([F(1), F(q3), F(y), F(t3)], x))
# is x in the span of (1, Q, Y, T3) on the sixteen?
rk1 = rank_of([f for f, _ in feat], 4); rk2 = rank_of([f + [x] for f, x in feat], 5)
OUT['3_member_numbers'] = {
    'own number is the same in all four copies': True,
    'formula own = -3Q + colour rung + b0 * x, x = (number of forces slots - 2)/2, b0 = room reading of place 0 = %s : holds for all 16' % fr(bC[0]): lin_ok,
    'x is a combination of (1, charge, hypercharge, weak) on the sixteen': rk1 == rk2,
    'table': rows16,
    'by name (colours together)': {nm: sorted({fr(x['own_number']) for x in rows16 if x['member'] == nm}, key=lambda z: F(z)) for nm in sorted({x['member'] for x in rows16})},
}
# x as a root-linear form: the room's place-0 wire
OUT['3_member_numbers']['pairing with place 0 wire is -1/5 + (4/5) x on the four copies'] = all(P(r, RV[0]) == F(-1, 5) + F(4, 5) * F(nslots(r) - 2, 2) for r in R if COPY.get(r) in COPYPLACE)
# frames of ANY root: -3Q + colour rung + room reading
OUT['3_member_numbers']['frames of every root = -3Q + pairing with colour part + pairing with room ladder (240)'] = all(P(r, TC) == -3 * charges.electric(r) + P(r, colpart) + P(r, Tr) for r in R)

# =================================================================== 4. THE CLOCKS
S = {k: mat_of_nodes([k]) for k in range(1, 9)}
Tn = {n: mat_of_nodes(list(range(1, n + 1))) for n in range(1, 9)}
clk = {'storey_turn_orders': {str(n): order_of(Tn[n]) for n in Tn}}
arms = mat_of_nodes([2, 1, 3, 5, 6, 7, 8])
A1 = mat_of_nodes([2]); A2 = mat_of_nodes([1, 3]); A4 = mat_of_nodes([5, 6, 7, 8])
clk['arms: orders of the three (node 2; nodes 1,3; nodes 5,6,7,8)'] = [order_of(A1), order_of(A2), order_of(A4)]
clk['arms commute pairwise'] = matmul(A1, A2) == matmul(A2, A1) and matmul(A1, A4) == matmul(A4, A1) and matmul(A2, A4) == matmul(A4, A2)
clk['roof turn with the hub mirror left out (tower order 1,2,3,5,6,7,8) = arms turn'] = mat_of_nodes([1, 2, 3, 5, 6, 7, 8]) == arms
clk['= storey 3 turn beside the turn of nodes 5..8'] = matmul(mat_of_nodes([5, 6, 7, 8]), Tn[3]) == arms and matmul(Tn[3], mat_of_nodes([5, 6, 7, 8])) == arms
clk['its order, fixed dim, fixes h'] = [order_of(arms), fixed_dim(arms), e8.mat_apply(arms, H) == H]
inv4 = None
# T4^-1 T8 is the turn of nodes 5..8
T4inv = mat_of_nodes([4, 3, 2, 1])
assert matmul(T4inv, Tn[4]) == ID
clk['turn of nodes 5..8 = storey 8 turn after undoing storey 4 turn'] = matmul(Tn[8], T4inv) == mat_of_nodes([5, 6, 7, 8])
leave = {}
E8E = e8.EDGES
for k in range(1, 9):
    rest = [n for n in range(1, 9) if n != k]
    Mk = mat_of_nodes(rest)
    low = [n for n in rest if n < k]; high = [n for n in rest if n > k]
    touch = any((a in low and b in high) or (a in high and b in low) for a, b in E8E)
    leave[str(k)] = {'order': order_of(Mk), 'fixed_dim': fixed_dim(Mk), 'storey_below_beside_rest_(no join between them)': not touch,
                     'orders (storey k-1 turn, turn of nodes above k)': [order_of(mat_of_nodes(low)) if low else 1, order_of(mat_of_nodes(high)) if high else 1]}
clk['leave one node out of the eight (tower order)'] = leave
vals = [leave[str(k)]['order'] for k in range(4, 9)]
clk['lcm of the orders with node 4,5,6,7,8 left out'] = math.lcm(*vals)
clk['lcm of all eight leave-one-out orders'] = math.lcm(*[leave[str(k)]['order'] for k in range(1, 9)])
clk['lcm of storey orders'] = math.lcm(*clk['storey_turn_orders'].values())
# eight of the nine mirrors: a turn about a point
def aff_order(order, limit=200):
    pts = [ZERO] + BASIS
    cur = list(pts); n = 0
    while True:
        cur = [c_step(order, v) for v in cur]; n += 1
        if cur == pts: return n
        if n > limit: return None
nine_leave = {}
for k in range(9):
    order = [n for n in ORD_A if n != k]
    nine_leave[str(k) + (' (closing)' if k == 0 else '')] = {'order_as_a_map_of_the_stack': aff_order(order), 'mark_of_left_out_node': MARK[k]}
clk['eight of the nine mirrors (one left out, tower order): order; never a shift'] = nine_leave
clk['lcm of those nine orders'] = math.lcm(*[v['order_as_a_map_of_the_stack'] for v in nine_leave.values()])
# which orientations have the eight-node turn equal to T8
eq8 = [b for b, d in DAY.items() if d['M8'] == Tn[8]]
clk['orientations whose eight-node turn IS storey 8 turn (tower order)'] = {'count': len(eq8), 'bits': [''.join(map(str, b)) for b in eq8]}
clk['distinct eight-node turns over 256'] = len({tuple(map(tuple, d['M8'])) for d in DAY.values()})
clk['all eight-node turns have order 30 and fix nothing'] = all(order_of(d['M8']) == 30 and fixed_dim(d['M8']) == 0 for d in DAY.values())
# out from the hub: the eight-turn = hub mirror first, then the arms each run outward
MC8 = DAY[BC]['M8']
out_arms = mat_of_nodes([2, 3, 1, 5, 6, 7, 8])
clk['out-from-hub eight-turn = (arms run outward) after (hub mirror)'] = matmul(out_arms, S[4]) == MC8
clk['arms run outward = arm-of-2 turned backwards: order, fixes h'] = [order_of(out_arms), e8.mat_apply(out_arms, H) == H]
# nine-turn E8 part for out from the hub: = arms-outward-with-closing ... its relation to arms: conjugate? compare order and fixed line
LC = DAY[BC]['L']
clk['out-from-hub nine-turn E8 part: order, fixed dim'] = [order_of(LC), fixed_dim(LC)]
# is the day's vector tied to the turn of 24 or to storey 7's 18?
P24 = mat_of_nodes([1, 2, 3, 4, 5, 7, 8])
T7 = Tn[7]
def orbit_len(Mx, v, limit=400):
    w = e8.mat_apply(Mx, v); n = 1
    while tuple(w) != tuple(v):
        w = e8.mat_apply(Mx, w); n += 1
        if n > limit: return None
    return n
def pair_list(Mx, v, n):
    out = []; w = v
    for _ in range(n):
        out.append(fr(P(v, w))); w = e8.mat_apply(Mx, w)
    return out
tie = {}
for nm, Tv in (('tower order day', TA), ('out-from-hub day', TC), ('hub direction h', H)):
    tie[nm] = {'ring length under the turn of 24 (node 6 left out)': orbit_len(P24, Tv), 'under its eighth power (order 3)': orbit_len(mat_of_nodes([8, 7] ) if False else matmul(matmul(matmul(P24, P24), matmul(P24, P24)), matmul(matmul(P24, P24), matmul(P24, P24))), Tv),
               'ring length under storey 7 turn (order 18)': orbit_len(T7, Tv),
               'ring length under storey 5 turn (order 8)': orbit_len(Tn[5], Tv), 'under storey 6 turn (12)': orbit_len(Tn[6], Tv),
               'under arms turn (node 4 left out, 30)': orbit_len(arms, Tv), 'under storey 8 turn (30)': orbit_len(Tn[8], Tv),
               'pairings with itself along the turn of 24': pair_list(P24, Tv, 24)}
clk['is the day tied to 24 or 18'] = tie
# ticks 10-m by orientation count, and what fraction of a round
clk['ticks (10-m) counts'] = dict(Counter(10 - d['m'] for d in DAY.values()))
clk['out-from-hub: m, T = own turn^k h with k'] = [DAY[BC]['m'], 10 - DAY[BC]['m']]
# the three corners: h, turn^10 h, turn^20 h add to nought for every orientation? and is T one of them
tri = 0; tri_T = 0
for bits, d in DAY.items():
    v10 = H
    for _ in range(10): v10 = e8.mat_apply(d['M8'], v10)
    v20 = v10
    for _ in range(10): v20 = e8.mat_apply(d['M8'], v20)
    tri += (tuple(a + b + c for a, b, c in zip(H, v10, v20)) == ZERO)
    tri_T += (d['T'] in (tuple(v10), tuple(v20)) or neg(d['T']) in (tuple(v10), tuple(v20)))
clk['h, own turn^10 h, own turn^20 h add to nought (256)'] = tri
clk['T or -T is a corner of that triangle (256)'] = tri_T
OUT['4_clocks'] = clk

# =================================================================== 5. WHAT THE DAY DOES TO A FRAME (out from the hub)
def fr_of(r): return P(r, TC)
lev = Counter(fr_of(r) for r in R)
frame = {'counts of roots by frames moved': {str(k): lev[k] for k in sorted(lev)}}
colour6 = [r for r in R if e8.top(r) <= 3 and r[1] == 0]
frame['colour six'] = sorted(fr(fr_of(r)) for r in colour6)
frame['weak pair'] = sorted(fr(fr_of(r)) for r in (e8.node(1), neg(e8.node(1))))
byg = defaultdict(list)
for r in R: byg[ROW[r]['g']].append(r)
frame['by group: frames moved (value: how many roots)'] = {g: {str(k): v for k, v in sorted(Counter(fr_of(r) for r in rs).items())} for g, rs in byg.items()}
# matter: per copy per member
copies_tab = {}
for t, k in COPYPLACE.items():
    rs = [r for r in R if COPY.get(r) == t]
    d = defaultdict(list)
    for r in rs: d[M['member'](r)].append(fr_of(r))
    copies_tab['copy at place %d' % k] = {'members': {nm: sorted(fr(x) for x in v) for nm, v in sorted(d.items())}, 'sum': fr(sum(fr_of(r) for r in rs)),
                                         'mean': fr(F(sum(fr_of(r) for r in rs), 16)), 'range': [fr(min(fr_of(r) for r in rs)), fr(max(fr_of(r) for r in rs))],
                                         'how many at each value': {str(a): b for a, b in sorted(Counter(fr_of(r) for r in rs).items())}}
frame['copies'] = copies_tab
# mirrors move opposite
frame['every root and its opposite move opposite ways'] = all(fr_of(neg(r)) == -fr_of(r) for r in R)
# others in detail
def describe(r):
    row = ROW[r]
    if row['g'] == 'matter':
        t = COPY[r]
        if t in COPYPLACE: return '%s of copy %d' % (M['member'](r), COPYPLACE[t])
        return 'mirror of %s of copy %d' % (M['member'](neg(r)) if M['member'](neg(r)) else '?', COPYPLACE[tuple(-x for x in t)])
    if row['g'] == 'carriers': return 'colour carrier' if row['c'] != [0, 0] else 'weak carrier'
    if row['g'] == 'leptoquark': return 'slab 4 (%s)' % row['fl']
    if row['g'] == 'slab5': return 'slab 5 (%s)' % row['fl']
    if row['g'] == 'weakpair': return 'Higgs-shaped (slots %s places %s)' % (row['fl'], row['rl'])
    if row['g'] == 'coltrip': return 'triplet of a ten (slots %s places %s)' % (row['fl'], row['rl'])
    return 'carrier between copies (%s)' % row['rl']
together = defaultdict(list)
for r in R: together[fr_of(r)].append(describe(r))
frame['what moves together (frames: things)'] = {str(k): sorted(v) for k, v in sorted(together.items())}
# coarse: at each frames value, how many of each group, and of each copy
frame['what moves together, coarse'] = {str(k): dict(Counter((ROW[r]['g'] if ROW[r]['g'] != 'matter' else ('copy %d' % COPYPLACE[COPY[r]] if COPY[r] in COPYPLACE else 'mirror copy %d' % COPYPLACE[tuple(-x for x in COPY[r])])) for r in R if fr_of(r) == k)) for k in sorted(lev)}
# is a generation a set that stays together? a colour?
frame['a copy stays together (one value)'] = all(len(set(fr_of(r) for r in R if COPY.get(r) == t)) == 1 for t in COPYPLACE)
frame['values a copy spreads over'] = {str(COPYPLACE[t]): len(set(fr_of(r) for r in R if COPY.get(r) == t)) for t in COPYPLACE}
# a member name across the copies: steps of one frame
# a weak pair (u,d), (nu,e): gap; colours of one quark: gaps
frame['forces reading (slots 0..4)'] = frv(aC); frame['room reading (places 0..4)'] = frv(bC)
# classes of same (member-with-colour, copy) pairs moving together: pairs of matter roots of the four copies with equal frames
same = defaultdict(list)
for r in R:
    t = COPY.get(r)
    if t in COPYPLACE:
        kind, sl = FL[r][1]
        col = [s for s in (0, 1, 2) if (s in sl) != (len(sl) == 4)] if kind == 'set' else []
        nm = M['member'](r)
        same[fr_of(r)].append('%s%s/copy%d' % (nm, (' c' + ''.join(map(str, col))) if nm in ('u', 'd', 'u^c', 'd^c') else '', COPYPLACE[t]))
frame['matter of the four copies by frames moved'] = {str(k): sorted(v) for k, v in sorted(same.items())}
# what is at rest
frame['at rest (frames 0)'] = sorted(together[0])
# sets that are whole level sets: check a few natural sets for being constant
natural = {
    'each Higgs-shaped pair members gap': sorted({abs(fr_of(a) - fr_of(b)) for a in byg['weakpair'] for b in byg['weakpair'] if e8.sub(a, b) in (e8.node(1), neg(e8.node(1)))}),
    'u,d of one colour and copy gap': sorted({abs(fr_of(a) - fr_of(b)) for a in R for b in R if M['member'](a) == 'u' and M['member'](b) == 'd' and e8.sub(a, b) in (e8.node(1), neg(e8.node(1)))}),
    'nu,e gap': sorted({abs(fr_of(a) - fr_of(b)) for a in R for b in R if M['member'](a) == 'nu' and M['member'](b) == 'e' and e8.sub(a, b) in (e8.node(1), neg(e8.node(1)))}),
}
frame['gaps'] = {k: [fr(x) for x in v] for k, v in natural.items()}
# carriers between copies; room
frame['carriers between copies (twelve)'] = sorted(fr(fr_of(r)) for r in byg['nocharge'])
# the charge-blind 46: frames = colour rung + room ladder only
blind46 = [r for r in R if charges.electric(r) == 0]
frame['chargeless roots (46): frames moved'] = {str(k): v for k, v in sorted(Counter(fr_of(r) for r in blind46).items())}
# a charge level as a set: values spread
frame['frames + 3Q is the colour rung plus the room rung: values over the 240'] = {str(k): v for k, v in sorted(Counter(fr_of(r) + 3 * charges.electric(r) for r in R).items())}
OUT['5_frame'] = frame

# the 28 roots at rest: their pieces (joined when two of them pair to something not nought), and the classes that travel together
rest = [r for r in R if fr_of(r) == 0]
def pieces_of(vs, linked):
    left = set(vs); out = []
    while left:
        a = left.pop(); comp = {a}; q = [a]
        for x in q:
            for y in list(left):
                if linked(x, y): left.discard(y); comp.add(y); q.append(y)
        out.append(comp)
    return out
pcs = pieces_of(rest, lambda x, y: P(x, y) != 0)
frame['the 28 at rest: pieces (size, rank, what)'] = sorted([[len(c), rank_of(list(c)), sorted(describe(r) for r in c)] for c in pcs], key=lambda z: z[0])
RESTSET = set(rest)
cls = pieces_of(R, lambda x, y: e8.sub(x, y) in RESTSET)
frame['classes of the 240 joined by a root at rest (sizes: how many)'] = {str(k): v for k, v in sorted(Counter(len(c) for c in cls).items())}
frame['classes by frames moved: sizes'] = {str(k): sorted(len(c) for c in cls if fr_of(next(iter(c))) == k) for k in sorted(lev)}
def short(c): return sorted(describe(r) for r in c)
frame['classes listed (frames moved, members)'] = sorted([[fr(fr_of(next(iter(c)))), short(c)] for c in cls], key=lambda z: (F(z[0]), -len(z[1])))
OUT['5_frame'] = frame

# the same headline for the tower order, for comparison (one line)
OUT['tower_order_for_comparison'] = {'T': list(TA), 'forces': frv(DAY[BA]['f']), 'room': frv(DAY[BA]['r'])}
json.dump(OUT, open('sims/run1389/results.json', 'w'), indent=1, default=str)
for k in ('1_why_thirty', '2_marks', '2_closed_form', '2_named_directions', '2_joins_are_named_directions', '2_closed_form_on_the_fives', '2_T_is_own_turn_to_the_(10-m)_on_h_and_hub_level_6m-15_(256)', '3_out_from_the_hub', '3_member_numbers', '4_clocks'):
    print(k, json.dumps(OUT[k], indent=0, default=str)[:6000])
print('done')
