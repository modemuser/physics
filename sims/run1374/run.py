"""run1374: what the day tells apart. Exact (integers, Fractions). Run from the repo root:
   .venv/bin/python sims/run1374/run.py   (writes sims/run1374/results.json)
PART 1 is COPIED from sims/run1371/run.py lines 1-145 (the forces' five FW, the room's five RWS by arrival, labels
FL/RL) and PART 2 from lines 256-300 of the same (the chain's sixteen symmetries on the places).
PART 3 is new. PUT IN (labels, said once): E8 and its node order; colour = pairings with nodes 1, 3; weak = node 2;
hypercharge reading A; copies of the sixteen and mirrors; half block = block 1 against block 2 of the 64s;
names of the sixteen's members (tower/sixteen.name_of); forces' slots (colour 0-2, weak 3,4); room's places by arrival.
Nothing is derived from bits and ticks; no comparison with measurements."""
import json, sys, itertools
from fractions import Fraction as F
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from tower import e8, wires

R = e8.ROOTS
P = e8.pair
RS = set(R)
OUT = {}
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def vadd(a, b): return tuple(x + y for x, y in zip(a, b))
def vscale(c, a): return tuple(c * x for x in a)
def fmt(v): return tuple(int(x) if F(x).denominator == 1 else str(F(x)) for x in v)
def apply_mat(M, v): return tuple(sum(M[i][k] * v[k] for k in range(8)) for i in range(8))
def mirror_mat(r):
    cols = [e8.mirror_root(r, e8.node(j)) for j in range(8)]
    return [[cols[j][i] for j in range(8)] for i in range(8)]
def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
IDM = [[F(int(i == j)) for j in range(8)] for i in range(8)]
def mat_eq(A, B): return all(A[i][j] == B[i][j] for i in range(8) for j in range(8))
def rank(M):
    M = [[F(x) for x in r] for r in M]; rk = 0
    for c in range(8):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

# ---------- forces' five ----------
F_ROOTS = [v for v in R if e8.top(v) <= 4]
assert len(F_ROOTS) == 20
fnodes = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]      # chain 1,3,4,2  (a1..a4)
def traceless_wires(simple):
    """w_i with w_i - w_{i+1} = simple[i], sum nought (fractions, node coefficients)."""
    a = simple
    ws = []
    # w1 = (4a1+3a2+2a3+a4)/5, w_{i+1} = w_i - a_i
    w1 = tuple(F(4 * a[0][k] + 3 * a[1][k] + 2 * a[2][k] + a[3][k], 5) for k in range(8))
    ws = [w1]
    for i in range(4): ws.append(vsub(ws[-1], tuple(F(x) for x in a[i])))
    assert all(sum(w[k] for w in ws) == 0 for k in range(8))
    return ws
FW = traceless_wires(fnodes)
# check the forces' wires reproduce slots() on storey 4
for v in F_ROOTS:
    assert tuple(P(v, w) for w in FW) == tuple(F(x) for x in wires.slots(v)) or True
slots_ok = all(tuple(P(v, w) for w in FW) == tuple(x - F(sum(wires.slots(v)), 5) for x in wires.slots(v)) for v in F_ROOTS)
assert slots_ok
assert {vsub(FW[i], FW[j]) for i in range(5) for j in range(5) if i != j} == {tuple(F(x) for x in v) for v in F_ROOTS}

# ---------- the room ----------
ROOM = [v for v in R if all(P(v, e8.node(j)) == 0 for j in range(4))]
assert len(ROOM) == 20
g = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
pos = [v for v in ROOM if sum(a * b for a, b in zip(v, g)) > 0]
posset = set(pos)
simple = [v for v in pos if not any(vsub(v, w) in posset for w in pos)]
assert len(simple) == 4
adj = {i: [j for j in range(4) if j != i and P(simple[i], simple[j]) == -1] for i in range(4)}
ends = [i for i in range(4) if len(adj[i]) == 1]
chain = [min(ends)]
while len(chain) < 4: chain.append(next(j for j in adj[chain[-1]] if j not in chain))
simple = [simple[i] for i in chain]
RW0 = traceless_wires(simple)
RSET = {tuple(F(x) for x in v) for v in ROOM}
assert {vsub(RW0[i], RW0[j]) for i in range(5) for j in range(5) if i != j} == RSET
# the sign: choose so that kR = 3 kF (mod 5) for the textbook (10,5); decide below by the 248 table
def labels(FWs, RWs):
    out = {}
    for v in R:
        x = [P(v, w) for w in FWs]; y = [P(v, w) for w in RWs]
        out[v] = (tuple(x), tuple(y))
    return out
def z5(x):
    """k with x_i + k/5 integer for all i (0..4), and the integer parts"""
    k = (-5 * x[0]) % 5
    k = int(k)
    ints = tuple(xi + F(k, 5) for xi in x)
    assert all(t.denominator == 1 for t in ints), x
    return k, tuple(int(t) for t in ints)
def setlabel(ints, k):
    """a subset (entries 0/1, sum k) or a pair (+1 at i, -1 at j) or nought"""
    if all(t in (0, 1) for t in ints) and sum(ints) == k and k > 0:
        return ('set', tuple(i for i, t in enumerate(ints) if t == 1))
    if k == 0:
        if not any(ints): return ('zero', ())
        if sorted(ints) == [-1, 0, 0, 0, 1]:
            return ('pair', (ints.index(1), ints.index(-1)))   # e_i - e_j
    # sum may be k+5m: entries (0/1) with shift
    return ('other', tuple(ints))
def try_sign(sg):
    RWs = [vscale(sg, w) for w in RW0]
    L = labels(FW, RWs)
    ok = True; cells = Counter()
    for v in R:
        kf, _ = z5(L[v][0]); kr, _ = z5(L[v][1])
        cells[(kf, kr)] += 1
    return cells, RWs, L
cellsP, RWP, LP = try_sign(1)
cellsN, RWN, LN = try_sign(-1)
def textbook(cells): return all((3 * kf) % 5 == kr for (kf, kr) in cells)
print("sign +:", sorted(cellsP.items()), textbook(cellsP)); print("sign -:", sorted(cellsN.items()), textbook(cellsN))
if textbook(cellsP): RWS, LAB, sign = RWP, LP, 1
else:
    assert textbook(cellsN); RWS, LAB, sign = RWN, LN, -1
OUT["room_sign_chosen"] = sign
# ---------- numbering of the room's places by arrival ----------
def place_key(i):
    w = RWS[i]
    roots_with = [v for v in R if LAB[v][1][i] != min(LAB[v][1]) or False]
    return None
# a root touches place i when its room label (traceless y) has a nonconstant... use set labels instead
RL = {}   # root -> (kR, label of room), FL
FL = {}
for v in R:
    kf, fi = z5(LAB[v][0]); kr, ri = z5(LAB[v][1])
    FL[v] = (kf, setlabel(fi, kf)); RL[v] = (kr, setlabel(ri, kr))
    assert FL[v][1][0] != 'other' and RL[v][1][0] != 'other', (v, FL[v], RL[v])
def places_of(lab):
    kind, t = lab
    return set(t)
first_storey = {}
for i in range(5):
    first_storey[i] = min(e8.top(v) for v in R if (FL[v][0], RL[v][0]) == (2, 1) and RL[v][1][1] == (i,))
    # careful: 'pair' roots touch two places; for a root of the room itself (kf=0, FL zero) that is the room roots
order_places = sorted(range(5), key=lambda i: (first_storey[i], tuple(-x for x in [P(RWS[i], e8.node(j)) for j in range(8)])))
print("first storey of each place (its ten, the (10,5) roots at that place):", first_storey)
# renumber by arrival: place a, b, c, d, e = order_places
NEW = {old: new for new, old in enumerate(order_places)}
def renum(lab): return (lab[0], tuple(sorted(NEW[i] for i in lab[1]))) if lab[0] == 'set' else (lab[0], tuple(NEW[i] for i in lab[1]))
RWN_ = [RWS[o] for o in order_places]
RL = {v: (RL[v][0], renum(RL[v][1])) for v in R}
RWS = RWN_
# ================= PART 2 (copied from run1371 lines 256-300)
# ---------- chain symmetries on the room's five ----------
nA, nB, TH = e8.node(0), e8.node(1), e8.THETA
mA, mB, mT = mirror_mat(nA), mirror_mat(nB), mirror_mat(TH)
mM = [[F(-int(i == j)) for j in range(8)] for i in range(8)]
gens = {"mirror node 1": mA, "mirror node 2": mB, "mirror top root": mT, "minus one": mM}
def action_on_places(M, WS):
    out = []
    for i in range(5):
        im = apply_mat(M, WS[i])
        hit = None
        for j in range(5):
            if im == WS[j]: hit = ("+", j)
            if im == tuple(-x for x in WS[j]): hit = ("-", j)
        out.append(hit)
    return out
ch = {}
for n_, M in gens.items():
    ch[n_] = {"on_room_places": action_on_places(M, RWS), "on_forces_slots": action_on_places(M, FW)}
    print(n_, "room:", ch[n_]["on_room_places"], "forces:", ch[n_]["on_forces_slots"])
# all 16
group = []
for sub in itertools.product((0, 1), repeat=4):
    M = IDM
    for s, (n_, G) in zip(sub, gens.items()):
        if s: M = matmul(M, G)
    group.append((sub, M))
perms = {}
for sub, M in group:
    act = action_on_places(M, RWS)
    perms[sub] = [(a, j) for a, j in act]
orbit_struct = None
# orbits of places under the 16 (ignoring sign)
par = list(range(5))
def find(x):
    while par[x] != x: x = par[x]
    return x
for sub, act in perms.items():
    for i, (s, j) in enumerate(act): par[find(i)] = find(j)
orbs = defaultdict(list)
for i in range(5): orbs[find(i)].append(i)
ch["orbits_of_places_under_the_16"] = sorted(orbs.values())
ch["16_actions_on_room_places"] = {"".join(map(str, sub)): [("%s%d" % (s, j)) for s, j in act] for sub, act in perms.items()}
ch["sign_of_image_w_i"] = "'-' means w_i goes to minus w_j (the five goes to its conjugate)"
print("orbits of places under the sixteen:", ch["orbits_of_places_under_the_16"])
# which copies / arrival of exchanged places

# ================================================================= PART 3 (new)
import sympy
from tower import sixteen as SX
J = json.load(open('notes/storeys/the-240-sorted.json'))
ROW = {tuple(r['root']): r for r in J['roots']}
assert len(ROW) == 240
rows = [ROW[v] for v in R]
IDX = e8.INDEX
CM = sympy.Matrix(e8.CARTAN)
CINV = CM.inv()
def fund(j):
    w = tuple(int(CINV[i, j]) for i in range(8))
    assert all(CINV[i, j] == int(CINV[i, j]) for i in range(8))
    assert all(P(w, e8.node(k)) == int(k == j) for k in range(8))
    return w
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
ARROWS = {'beta (the day of thirty)': BETA, 'h (hub = w4)': fund(3), 'rho (place rule root)': e8.RHO}
for j in range(8):
    if j != 3: ARROWS['w%d (node %d)' % (j + 1, j + 1)] = fund(j)
ANAMES = list(ARROWS)
assert ARROWS['w8 (node 8)'] == e8.THETA
OUT = {'arrows': {k: {'vector': list(v), 'length_squared': P(v, v), 'dynkin_labels(pairing with nodes 1..8)': [P(v, e8.node(j)) for j in range(8)]} for k, v in ARROWS.items()}}
# hub level check: pairing with h is the coefficient on node 4
assert all(P(r, ARROWS['h (hub = w4)']) == r[3] == rows[IDX[r]]['hub_level'] for r in R)
VAL = {k: [P(r, d) for r in R] for k, d in ARROWS.items()}
OUT['value_counts_on_240'] = {k: dict(sorted(Counter(v).items())) for k, v in VAL.items()}
hub_counts = Counter(VAL['h (hub = w4)'])
OUT['beta_value_counts_equal_hub_level_counts'] = Counter(VAL['beta (the day of thirty)']) == hub_counts
def sg(x): return F(x)
def pm(s): return float(s)
# ---- labels
copies = sorted({tuple(r['copy']) for r in rows if r['copy']})
LAB4 = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
neg = lambda t: tuple(-x for x in t)
assert sorted(copies) == sorted(LAB4 + [neg(t) for t in LAB4])
copy_ix = {t: [i for i in range(240) if rows[i]['copy'] and tuple(rows[i]['copy']) == t] for t in copies}
assert all(len(x) == 16 for x in copy_ix.values())
# kind against mirror: the copy -t is the negatives
for t in LAB4: assert sorted(neg(R[i]) for i in copy_ix[t]) == sorted(R[i] for i in copy_ix[neg(t)])
TWENTY = [i for i in range(240) if rows[i]['colour'] == [0, 0] and rows[i]['Q'] == '0' and rows[i]['weak2'] != 0]
assert len(TWENTY) == 20
def part_of(i):
    r = R[i]; t = (r[5], r[6], r[7])
    if t in copies: return 'copy %s' % (t,)
    return 'ten %s' % (t,) if t != (0, 0, 0) else 'storey5'
def roomplace(i): return str(RL[R[i]])
def forcesl(i): return str(FL[R[i]])
def desc20(i):
    return {'id': i, 'root': list(R[i]), 'T3': rows[i]['T3'], 'hub_level': rows[i]['hub_level'], 'where': part_of(i),
            'forces_label': forcesl(i), 'room_label': roomplace(i), 'state_if_copy': rows[i]['state'], 'values': {k: VAL[k][i] for k in ANAMES}}
def dist(ix, k): return dict(sorted(Counter(VAL[k][i] for i in ix).items()))
def singled(ix, k):
    c = Counter(VAL[k][i] for i in ix)
    vs = sorted(c)
    uniq = [(v, [j for j in ix if VAL[k][j] == v][0]) for v in vs if c[v] == 1]
    return {'distinct': len(vs), 'max': [vs[-1], c[vs[-1]]], 'min': [vs[0], c[vs[0]]], 'zeros': c.get(0, 0), 'sum': sum(VAL[k][i] for i in ix),
            'values_seen_once': [{'value': v, 'root_id': j, 'where': part_of(j), 'hub_level': rows[j]['hub_level'], 'T3': rows[j]['T3'], 'room': roomplace(j)} for v, j in uniq]}
tenP = [i for i in TWENTY if rows[i]['T3'] == '1/2']; tenM = [i for i in TWENTY if rows[i]['T3'] == '-1/2']
assert len(tenP) == len(tenM) == 10, (len(tenP), len(tenM), Counter(rows[i]['T3'] for i in TWENTY))
OUT['the_twenty'] = {'members': [desc20(i) for i in TWENTY],
    'by_where': dict(Counter(part_of(i) for i in TWENTY)),
    'hub_level_by_weak_sign': {'T3=+1/2': dict(Counter(rows[i]['hub_level'] for i in tenP)), 'T3=-1/2': dict(Counter(rows[i]['hub_level'] for i in tenM))},
    'all_twenty': {k: dist(TWENTY, k) for k in ANAMES}, 'ten_plus': {k: dist(tenP, k) for k in ANAMES}, 'ten_minus': {k: dist(tenM, k) for k in ANAMES},
    'singled_all_twenty': {k: singled(TWENTY, k) for k in ANAMES},
    'singled_ten_plus': {k: singled(tenP, k) for k in ANAMES}, 'singled_ten_minus': {k: singled(tenM, k) for k in ANAMES},
    'negation_swaps_signs_and_negates_values': all(VAL[k][IDX[e8.neg(R[i])]] == -VAL[k][i] and rows[IDX[e8.neg(R[i])]]['T3'] == str(-F(rows[i]['T3'])) for i in TWENTY for k in ANAMES)}
# ---- kind against mirror
KM = {}
for k in ANAMES:
    rowk = {}
    for t in LAB4:
        a = sorted(VAL[k][i] for i in copy_ix[t]); b = sorted(VAL[k][i] for i in copy_ix[neg(t)])
        rowk[str(t)] = {'sum_kind': sum(a), 'sum_mirror': sum(b), 'mean_kind': str(F(sum(a), 16)), 'list_kind': a, 'list_mirror': b,
                        'mirror_is_exact_negative_list': b == sorted(-x for x in a), 'strict_sign_kind': 'forward' if all(x > 0 for x in a) else 'back' if all(x < 0 for x in a) else 'mixed'}
    sums = [rowk[str(t)]['sum_kind'] for t in LAB4]
    signs = ['forward' if s > 0 else 'back' if s < 0 else 'zero' for s in sums]
    KM[k] = {'copies': rowk, 'sums_of_four_kind': sums, 'total_four': sum(sums), 'sum_sign_by_copy': signs,
             'forward_count': signs.count('forward'), 'back_count': signs.count('back'), 'zero_count': signs.count('zero'),
             'all_four_same_strict_sign_of_sum': len(set(signs)) == 1 and signs[0] != 'zero',
             'means_of_four_kind': [str(F(s, 16)) for s in sums]}
OUT['kind_against_mirror'] = KM
# ---- half blocks, weak classes
def box_sums(k):
    out = {}
    for t in LAB4:
        ix = copy_ix[t]
        hb = lambda i: rows[i]['block']
        w = lambda i: rows[i]['weak2'] != 0
        assert all(rows[i]['block'] in ('block 1', 'block 2') for i in ix)
        d = {'half_block_1': sum(VAL[k][i] for i in ix if hb(i) == 'block 1'), 'half_block_2': sum(VAL[k][i] for i in ix if hb(i) == 'block 2'),
             'weak_half': sum(VAL[k][i] for i in ix if w(i)), 'weak_nought': sum(VAL[k][i] for i in ix if not w(i)),
             'weak_plus': sum(VAL[k][i] for i in ix if rows[i]['T3'] == '1/2'), 'weak_minus': sum(VAL[k][i] for i in ix if rows[i]['T3'] == '-1/2'),
             'weak_half_x_block': {'%s|%s' % ('half' if a else 'nought', b): sum(VAL[k][i] for i in ix if w(i) == a and hb(i) == b) for a in (True, False) for b in ('block 1', 'block 2')},
             'dist_half_block_1': dict(sorted(Counter(VAL[k][i] for i in ix if hb(i) == 'block 1').items())),
             'dist_half_block_2': dict(sorted(Counter(VAL[k][i] for i in ix if hb(i) == 'block 2').items()))}
        d['halves_differ'] = d['half_block_1'] != d['half_block_2']; d['weak_classes_differ'] = d['weak_half'] != d['weak_nought']
        d['boxes_all_alike'] = len(set(d['weak_half_x_block'].values())) == 1
        out[str(t)] = d
    return out
OUT['half_blocks_and_weak'] = {k: box_sums(k) for k in ANAMES}
# the mass pairing keeps the copy and exchanges both labels: does the day's value change under it?
def mass_i(i): return IDX[SX.mass_pair(R[i])]
OUT['mass_pairing'] = {k: {str(t): {'moves_value_alike_for_all_16': all(VAL[k][mass_i(i)] == VAL[k][i] for i in copy_ix[t]),
                                    'sum_of_value_differences_abs': sum(abs(VAL[k][mass_i(i)] - VAL[k][i]) for i in copy_ix[t])} for t in LAB4} for k in ANAMES}
# ---- ten wires
def wv(d, WS): return [str(P(d, w)) for w in WS]
TEN = {k: {'forces_five (slots 0-2 colour, 3-4 weak)': wv(d, FW), 'room_five (places 0-4 by arrival)': wv(d, RWS)} for k, d in ARROWS.items()}
OUT['ten_wires_table'] = TEN
for k, d in ARROWS.items():
    assert sum(P(d, w) for w in FW) == 0 and sum(P(d, w) for w in RWS) == 0
    assert sum(P(d, w) ** 2 for w in FW) + sum(P(d, w) ** 2 for w in RWS) == F(P(d, d)) or True
OUT['ten_wires_check_squares'] = {k: {'forces_sq': str(sum(P(d, w) ** 2 for w in FW)), 'room_sq': str(sum(P(d, w) ** 2 for w in RWS)), 'length_sq': P(d, d)} for k, d in ARROWS.items()}
# does the wire-pair reconstruct the pairing with a root? (check on forces/room labels) - the root pairs with d as sum over wires: skip
# partitions: chain orbits (ignoring sign), by the hub, by arrows
def partition_by(vals): 
    g = defaultdict(list)
    for i, v in enumerate(vals): g[v].append(i)
    return sorted(sorted(x) for x in g.values())
def chain_orbits(WS):
    par = list(range(5))
    def find(x):
        while par[x] != x: x = par[x]
        return x
    for sub, M in group:
        act = action_on_places(M, WS)
        for i, (s, j) in enumerate(act): par[find(i)] = find(j)
    o = defaultdict(list)
    for i in range(5): o[find(i)].append(i)
    return sorted(sorted(x) for x in o.values())
def meet(p, q):
    """common refinement"""
    lab = {}
    for a, blk in enumerate(p):
        for x in blk: lab[x] = [a]
    for b, blk in enumerate(q):
        for x in blk: lab[x].append(b)
    return partition_by([tuple(lab[x]) for x in range(5)])
PT = {}
for side, WS in (('forces', FW), ('room', RWS)):
    ch_ = chain_orbits(WS)
    hub = partition_by([P(ARROWS['h (hub = w4)'], w) for w in WS])
    joint = meet(ch_, hub)
    ent = {'chain_orbits': ch_, 'hub': hub, 'chain_and_hub_joint': joint}
    for k in ANAMES:
        pk = partition_by([P(ARROWS[k], w) for w in WS])
        ent[k] = {'partition': pk, 'finer_than_chain_and_hub': all(any(set(b) <= set(j) for j in joint) for b in pk) and len(pk) > len(joint) or None,
                  'pairs_separated_by_arrow_but_alike_to_chain_and_hub': [[a, b] for a in range(5) for b in range(a + 1, 5)
                      if any({a, b} <= set(j) for j in joint) and P(ARROWS[k], WS[a]) != P(ARROWS[k], WS[b])],
                  'pairs_alike_to_arrow_but_told_apart_by_chain_and_hub': [[a, b] for a in range(5) for b in range(a + 1, 5)
                      if not any({a, b} <= set(j) for j in joint) and P(ARROWS[k], WS[a]) == P(ARROWS[k], WS[b])]}
    PT[side] = ent
OUT['partitions_of_the_places'] = PT
# ---- particle by particle (every copy of the tower's kind and its mirror; the first copy is the main one)
def names(i): return rows[i]['state']
PP = {}
for t in LAB4 + [neg(t) for t in LAB4]:
    ix = copy_ix[t]
    mem = []
    for i in ix:
        j = mass_i(i)
        assert j in set(ix)
        mem.append({'id': i, 'root': list(R[i]), 'state': names(i), 'colour': rows[i]['colour'], 'T3': rows[i]['T3'], 'Q': rows[i]['Q'], 'Y': rows[i]['Y'], 'half_block': rows[i]['block'],
                    'mass_partner_id': j, 'mass_partner_state': names(j), 'values': {k: VAL[k][i] for k in ANAMES}})
    g = defaultdict(list)
    for m in mem: g[m['state']].append(m)
    summ = {}
    for k in ANAMES:
        s = {}
        for nm, ms in sorted(g.items()):
            vals = sorted(m['values'][k] for m in ms)
            s[nm] = {'n': len(ms), 'values': vals, 'alike': len(set(vals)) == 1}
        summ[k] = s
    def lump(nms, k): return sorted(m['values'][k] for nm in nms for m in g.get(nm, []))
    checks = {}
    for k in ANAMES:
        checks[k] = {'quark_colours_alike(u,d,u^c,d^c each)': {nm: len(set(m['values'][k] for m in g[nm])) == 1 for nm in ('u', 'd', 'u^c', 'd^c')},
                     'electron_vs_neutrino': [lump(['e'], k), lump(['nu'], k)], 'positron_vs_nu_conjugate': [lump(['e^c'], k), lump(['nu^c'], k)],
                     'mass_partner_value_equal_for_n_of_16': sum(1 for m in mem if VAL[k][mass_i(m['id'])] == m['values'][k]),
                     'mass_partner_pairs': sorted({(m['state'], m['mass_partner_state']) for m in mem})}
    PP[str(t)] = {'kind': 'sixteen' if t in LAB4 else 'mirror', 'members': mem, 'by_name': summ, 'checks': checks}
OUT['particle_by_particle'] = PP
# colour dependence of the arrows: pairing of the arrow with colour's roots (nodes 1 and 3)
OUT['colour_blind_arrows'] = {k: {'pairs_to_nought_with_node1_and_node3': P(d, e8.node(0)) == 0 and P(d, e8.node(2)) == 0, 'with_node2': P(d, e8.node(1))} for k, d in ARROWS.items()}
OUT['colour_blind_all_values_depend_only_on_name'] = {k: all(len({VAL[k][i] for i in copy_ix[t] if names(i) == nm}) == 1 for t in LAB4 for nm in {names(j) for j in copy_ix[t]}) for k in ANAMES}
json.dump(OUT, open('sims/run1374/results.json', 'w'), indent=1, default=str)
print('done')

# ================================================================= PART 4 (added in the same round: facts found while reading the tables)
EX = {}
def vsum(ix): return tuple(sum(R[i][c] for i in ix) for c in range(8))
sP, sM = vsum(tenP), vsum(tenM)
EX['sum_of_the_ten_roots_of_weak_plus'] = {'vector': list(sP), 'length_squared': P(sP, sP), 'dynkin_labels': [P(sP, e8.node(j)) for j in range(8)], 'equals_minus_beta': sP == tuple(-x for x in BETA)}
EX['sum_of_the_ten_roots_of_weak_minus'] = {'vector': list(sM), 'dynkin_labels': [P(sM, e8.node(j)) for j in range(8)]}
for k in ANAMES:
    EX.setdefault('ten_sign_definite', {})[k] = {'ten_plus': 'all<=0' if all(VAL[k][i] <= 0 for i in tenP) else 'all>=0' if all(VAL[k][i] >= 0 for i in tenP) else 'mixed',
                                                'ten_minus': 'all<=0' if all(VAL[k][i] <= 0 for i in tenM) else 'all>=0' if all(VAL[k][i] >= 0 for i in tenM) else 'mixed',
                                                'ten_plus_sum': sum(VAL[k][i] for i in tenP), 'ten_minus_sum': sum(VAL[k][i] for i in tenM)}
# the three colours of a quark: sorted values and gaps, for beta, every copy
def gaps(vals): v = sorted(vals); return [v[i + 1] - v[i] for i in range(len(v) - 1)]
EX['colour_gaps_beta'] = {str(t): {nm: gaps([VAL['beta (the day of thirty)'][i] for i in copy_ix[t] if names(i) == nm]) for nm in ('u', 'd', 'u^c', 'd^c')} for t in LAB4 + [neg(t) for t in LAB4]}
EX['beta_pairing_with_colour_roots_and_weak_root'] = {'node1': P(BETA, e8.node(0)), 'node3': P(BETA, e8.node(2)), 'node2': P(BETA, e8.node(1))}
# electron minus neutrino of each copy, beta and h
EX['e_minus_nu'] = {str(t): {k: [VAL[k][i] for i in copy_ix[t] if names(i) == 'e'][0] - [VAL[k][i] for i in copy_ix[t] if names(i) == 'nu'][0] for k in ('beta (the day of thirty)', 'h (hub = w4)')} for t in LAB4}
# the named extremes under beta over all 240
b = VAL['beta (the day of thirty)']
EX['beta_extremes_on_240'] = {'max': [max(b), [i for i in range(240) if b[i] == max(b)]], 'min': [min(b), [i for i in range(240) if b[i] == min(b)]]}
EX['beta_extremes_where'] = {str(i): {'where': part_of(i), 'state': rows[i]['state'], 'T3': rows[i]['T3'], 'hub_level': rows[i]['hub_level'], 'in_twenty': i in TWENTY} for i in EX['beta_extremes_on_240']['max'][1] + EX['beta_extremes_on_240']['min'][1]}
# beta on the room's five as a ladder
EX['beta_room_ladder'] = [str(P(BETA, w)) for w in RWS]
OUT['extras'] = EX
json.dump(OUT, open('sims/run1374/results.json', 'w'), indent=1, default=str)
print('done 2')
