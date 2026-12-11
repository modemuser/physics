"""run1387: the 256 days laid out. Exact (integers, Fractions). Run from the repo root:
  .venv/bin/python sims/run1387/run.py   (writes sims/run1387/results.json)
Setup (imports, standard_model labels, the two fives' wires, read_forces/read_room) and the day's code
(reflect, topo, translation) are COPIED from sims/run1378/run.py after reading it.
PUT IN (names): E8 and its node order; slots 0,1,2 colour, 3,4 weak; room places numbered by arrival; the put-in charge 3Q = reading (-1,-1,-1,3,0).
No mass, no measurements, no gates."""
import sys, json, itertools, math
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from tower import e8, wires, charges, days, standard_model as sm

R = e8.ROOTS
P = e8.pair
RS = set(R)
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


def dir_of_form(c):
    """the vector d with pair(v, d) = c . v for every v (c: eight numbers)."""
    return solve(C, c)


def rank_of(vs):
    M = [[F(x) for x in v] for v in vs]
    rk = 0
    for c in range(8):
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
ROW = {e8.ROOTS[r['i']]: r for r in rows} if False else {R[r['i']]: r for r in rows}

# ---------------------------------------------------------------- the two fives as vectors
N_F = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]     # chain 1,3,4,2
FW = sm._traceless_wires(N_F)                              # forces' slot wires, node coefficients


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
    assert all(P(r, RV[k]) == labvalue(RL[r], k) for k in range(5))      # room wires reproduce every root's label
    assert all(P(r, FW[k]) == labvalue(FL[r], k) for k in range(5))      # forces' wires reproduce every label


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
H = tuple(int(x) for x in fund(3))        # the hub's direction: pair(v,H) = coefficient of v on node 4
assert all(P(e8.node(j), H) == (1 if j == 3 else 0) for j in range(8)) and P(H, H) == 30
def turn8(order):
    o8 = [n for n in order if n != 0]
    def f(v):
        for j in o8: v = e8.mirror_node(j - 1, v)
        return v
    return f
def orbit(f, v):
    out = [v]
    for _ in range(40):
        v = f(v)
        if v == out[0]: break
        out.append(v)
    return out

DAY = {}
for bits in ALL:
    order = topo(bits)
    T = translation(order)
    DAY[bits] = dict(order=order, T=T)
# the explicit order and the orientation give the same shift (random permutations that respect nothing: T depends on orientation only)
import random
rng = random.Random(1387)
okperm = 0
for _ in range(300):
    perm = list(range(9)); rng.shuffle(perm)
    assert translation(perm) == DAY[bits_of(perm)]['T']
    okperm += 1
OUT['orders_depend_only_on_orientation_300_random_permutations_checked'] = okperm

# ---- per order quantities
COPYPLACE = {(1, 0, 0): 1, (1, 1, 0): 2, (1, 1, 1): 3, (-3, -2, -1): 4}
roots_of = {t: [r for r in R if COPY.get(r) == t] for t in COPYPLACE}
ROOM_ROOTS = [r for r in R]
roof_turn = days.turn            # class A first then class B (RootsAsPieces)
orb_roof = {v: k for k, v in enumerate(orbit(roof_turn, H))}
OUT['roof_turn_orbit_of_h_size'] = len(orb_roof)
for bits, d in DAY.items():
    T = d['T']
    d['sq'] = P(T, T)
    d['hub_level'] = T[3]
    d['pair_T_h'] = P(T, H)
    d['f'] = read_forces(T)
    d['r'] = read_room(T)
    # own 8-turn
    f8 = turn8(d['order'])
    ob = orbit(f8, H)
    d['own_turn_order'] = len(ob)
    d['own_k_for_T'] = [k for k, v in enumerate(ob) if v == T]
    d['own_k_for_minusT'] = [k for k, v in enumerate(ob) if v == tuple(-x for x in T)]
    d['roof_k_for_T'] = orb_roof.get(T)
    d['frames_per_copy'] = {COPYPLACE[t]: tuple(sorted(Counter(P(r, T) for r in rs).items())) for t, rs in roots_of.items()}
    # nine turn: linear part order
    d['sign_T_vs_h'] = 'T.h=%d' % P(T, H)

def nought_weak(a):
    return 3 if a[3] == 0 else (4 if a[4] == 0 else None)
def mono(xs):
    return all(x < y for x, y in zip(xs, xs[1:])) or all(x > y for x, y in zip(xs, xs[1:]))
def consec(xs):
    s = sorted(xs); return all(y - x == 1 for x, y in zip(s, s[1:]))

# ===== item 1/2: invariants
inv = {}
inv['squares'] = dict(Counter(fr(d['sq']) for d in DAY.values()))
inv['distinct_shift_vectors'] = len({d['T'] for d in DAY.values()})
inv['hub_levels_T[3]_counts'] = dict(Counter(d['hub_level'] for d in DAY.values()))
inv['forces_sorted_readings'] = {str(k): v for k, v in Counter(tuple(sorted(fr(x) for x in d['f'])) for d in DAY.values()).items()}
inv['forces_weak_pair_multiset'] = {str(k): v for k, v in Counter(tuple(sorted(abs(int(d['f'][3])) if False else int(d['f'][i]) for i in (3, 4))) for d in DAY.values()).items()}
inv['forces_colour_set'] = {str(k): v for k, v in Counter(tuple(sorted(int(x) for x in d['f'][:3])) for d in DAY.values()).items()}
inv['room_sorted_readings'] = {str(k): v for k, v in Counter(tuple(sorted(int(x) for x in d['r'])) for d in DAY.values()).items()}
inv['nought_on_colour_slot'] = sum(1 for d in DAY.values() if any(d['f'][k] == 0 for k in range(3)))
inv['nought_weak_slot'] = dict(Counter(nought_weak(d['f']) for d in DAY.values()))
inv['nonzero_weak_value'] = dict(Counter(int(d['f'][4] if d['f'][3] == 0 else d['f'][3]) for d in DAY.values()))
inv['room_copies_places1to3_consecutive'] = sum(1 for d in DAY.values() if consec(d['r'][1:4]))
inv['room_copies_places1to3_monotone_arrival'] = sum(1 for d in DAY.values() if mono(d['r'][1:4]))
inv['room_fourth_place4_at_an_end(-2 or 2)'] = sum(1 for d in DAY.values() if d['r'][4] in (-2, 2))
inv['room_place0_at_an_end'] = sum(1 for d in DAY.values() if d['r'][0] in (-2, 2))
inv['room_fourth_and_place0_values'] = {str(k): v for k, v in Counter((int(d['r'][0]), int(d['r'][4])) for d in DAY.values()).items()}
inv['room_whole_ladder_monotone_over_places_0..4'] = sum(1 for d in DAY.values() if mono(d['r']))
inv['room_reading_distinct_tuples'] = len({tuple(d['r']) for d in DAY.values()})
inv['forces_reading_distinct_tuples'] = len({tuple(d['f']) for d in DAY.values()})
inv['T_in_roof_turn_orbit_of_h'] = sum(1 for d in DAY.values() if d['roof_k_for_T'] is not None)
inv['roof_turn_k_for_T_counts'] = dict(Counter(d['roof_k_for_T'] for d in DAY.values()))
inv['own_8turn_order_counts'] = dict(Counter(d['own_turn_order'] for d in DAY.values()))
inv['T_equals_own_turn^k_h_for_some_k'] = sum(1 for d in DAY.values() if d['own_k_for_T'])
inv['minusT_equals_own_turn^k_h_for_some_k'] = sum(1 for d in DAY.values() if d['own_k_for_minusT'])
inv['own_k_for_T_counts'] = {str(k): v for k, v in Counter(tuple(d['own_k_for_T']) for d in DAY.values()).items()}
inv['own_k_for_minusT_counts'] = {str(k): v for k, v in Counter(tuple(d['own_k_for_minusT']) for d in DAY.values()).items()}
inv['T_equals_own_turn^20_h'] = sum(1 for d in DAY.values() if 20 in d['own_k_for_T'])
inv['T_dot_h_counts'] = dict(Counter(fr(d['pair_T_h']) for d in DAY.values()))
# frames moved per copy
fc = Counter()
for d in DAY.values():
    fc[tuple(sorted((p, v) for p, v in d['frames_per_copy'].items()))] += 1
inv['frames_per_copy_distinct_patterns_over_256'] = len(fc)
# summarise: per copy the set of values
vals_by_place = defaultdict(Counter)
for d in DAY.values():
    for p, v in d['frames_per_copy'].items():
        vals_by_place[p][tuple(x for x, _ in v)] += 1
inv['frames_per_copy_value_sets_by_place'] = {str(p): {str(k): n for k, n in c.items()} for p, c in vals_by_place.items()}
# are the frames each copy moves a constant step apart: the sixteen's frames = r_place * hub-like? check per copy: value set shifts
inv['copy_frame_value_is_single_value_per_copy'] = all(len(v) == 1 for d in DAY.values() for v in d['frames_per_copy'].values())
OUT['invariants_over_256'] = inv

# per copy, sum over the 16 roots of frames moved (equal to 16 x mean) and the relation to room place reading
rel = Counter()
for d in DAY.values():
    for p, v in d['frames_per_copy'].items():
        rel[(p, tuple(x for x, _ in v), int(d['r'][p]))] += 1
OUT['copy_frames_value_set_vs_room_reading_of_its_place'] = {str(k): v for k, v in sorted(rel.items())}

# ===== item 3: which joins decide what
def relevant(fn):
    rel_ = []
    for i in range(8):
        n = 0
        for bits in ALL:
            b2 = list(bits); b2[i] ^= 1
            if fn(bits) != fn(tuple(b2)): n += 1
        if n: rel_.append((str(EDGES9[i]), n))
    return rel_
QUANT = {
  'weak_nought_slot': lambda b: nought_weak(DAY[b]['f']),
  'weak_value_pair(a3,a4)': lambda b: (int(DAY[b]['f'][3]), int(DAY[b]['f'][4])),
  'colour_values(a0,a1,a2)': lambda b: tuple(int(x) for x in DAY[b]['f'][:3]),
  'colour_value_set_is_-3-1-1_or_-1-1-3': lambda b: tuple(sorted(int(x) for x in DAY[b]['f'][:3])),
  'colour_rank_order': lambda b: tuple(sorted(range(3), key=lambda k: DAY[b]['f'][k])),
  'forces_reading_whole': lambda b: tuple(DAY[b]['f']),
  'room_reading_whole': lambda b: tuple(DAY[b]['r']),
  'room_places1to3_reading': lambda b: tuple(DAY[b]['r'][1:4]),
  'room_place0': lambda b: DAY[b]['r'][0],
  'room_place4': lambda b: DAY[b]['r'][4],
  'room_place3': lambda b: DAY[b]['r'][3],
  'room_place1': lambda b: DAY[b]['r'][1],
  'room_place2': lambda b: DAY[b]['r'][2],
  'T_whole': lambda b: DAY[b]['T'],
  'hub_level_T3': lambda b: DAY[b]['T'][3],
  'sign_of_weak_nonzero_value': lambda b: (int(DAY[b]['f'][4] if DAY[b]['f'][3] == 0 else DAY[b]['f'][3]) > 0),
}
which = {}
for k, fn in QUANT.items():
    which[k] = {'distinct_values': len({fn(b) for b in ALL}), 'joins_that_matter(join, flips_that_change)': relevant(fn)}
OUT['which_joins_decide'] = which
# tables over the relevant joins
def table(fn, idxs):
    t = defaultdict(set)
    for b in ALL: t[tuple(b[i] for i in idxs)].add(fn(b))
    return {''.join(map(str, k)): sorted(map(str, v)) for k, v in sorted(t.items())}
JI = {str(e): i for i, e in enumerate(EDGES9)}
OUT['join_index'] = JI
tabs = {}
tabs['weak_nought_slot_by_(4,2),(4,5)'] = table(QUANT['weak_nought_slot'], [JI['(4, 2)'], JI['(4, 5)']])
for k in ('weak_value_pair(a3,a4)', 'colour_values(a0,a1,a2)', 'room_reading_whole', 'forces_reading_whole'):
    idxs = [JI[j] for j, _ in which[k]['joins_that_matter(join, flips_that_change)']]
    t = table(QUANT[k], idxs)
    tabs[k + ' by joins ' + str([j for j, _ in which[k]['joins_that_matter(join, flips_that_change)']])] = t
    tabs[k + ' (is_function_of_those_joins)'] = all(len(v) == 1 for v in t.values())
OUT['tables'] = tabs

# ===== item 4: named orders
def describe(order, name):
    bits = bits_of(order)
    d = DAY[bits]
    T = translation(order); assert T == d['T']
    f, r = d['f'], d['r']
    return {'name': name, 'order': order, 'bits': ''.join(map(str, bits)), 'T': list(T), 'square': fr(d['sq']), 'hub_level_T[3]': T[3],
            'forces_reading': frv(f), 'room_reading_places0to4': frv(r), 'nought_weak_slot': nought_weak(f),
            'gives_put_in_charge(nought on slot 4)': nought_weak(f) == 4,
            'copies_places1to3': frv(r[1:4]), 'copies_consecutive': consec(r[1:4]), 'copies_monotone_by_arrival': mono(r[1:4]),
            'whole_ladder_in_order_of_arrival(0..4 monotone)': mono(r),
            'fourth_copy(place4)_reading': fr(r[4]), 'place0_reading': fr(r[0]),
            'frames_moved_per_copy_values(place:values)': {p: [x for x, _ in v] for p, v in d['frames_per_copy'].items()},
            'T_equals_own_turn^k_h_k': d['own_k_for_T'], 'minusT_equals_own_turn^k_h_k': d['own_k_for_minusT'],
            'T_equals_roof_turn^k_h_k': d['roof_k_for_T'],
            'T_equals_-T_of_(a)': T == tuple(-x for x in DAY[bits_of([1,2,3,4,5,6,7,8,0])]['T'])}
# distances from node 4 in the nine-node tree
adj = defaultdict(list)
for a, b in EDGES9: adj[a].append(b); adj[b].append(a)
dist = {4: 0}; q_ = [4]
for n in q_:
    for m in adj[n]:
        if m not in dist: dist[m] = dist[n] + 1; q_.append(m)
OUT['distance_from_node4'] = dist
def order_by(key):  # sort by key, ties by node number; legal since a join never has equal key
    return sorted(range(9), key=key)
# the two classes (nodes 0..8 with 0 = closing): colours of the tree
cls = {4: 0}
for n in q_:
    for m in adj[n]: cls.setdefault(m, 1 - cls[n])
Aset = sorted(n for n in cls if cls[n] == 0); Bset = sorted(n for n in cls if cls[n] == 1)
OUT['two_classes'] = {'class_with_hub_(node4)': Aset, 'other_class': Bset}
named = {
 '(a) tower order 1..8 then closing': [1,2,3,4,5,6,7,8,0],
 '(b) reverse: closing then 8..1': [0,8,7,6,5,4,3,2,1],
 '(c) out from the hub (nearer node 4 first)': order_by(lambda n: (dist[n], n)),
 '(d) in to the hub (farther first)': order_by(lambda n: (-dist[n], n)),
 '(e1) hub class first, then the other': Aset + Bset,
 '(e2) other class first, then the hub class': Bset + Aset,
 '(f) by storey of first appearance (tower node numbers; same as (a))': [1,2,3,4,5,6,7,8,0],
 '(g) along the diagram: 1,3,4,2,5,6,7,8,closing': [1,3,4,2,5,6,7,8,0],
 '(h) the roof class order of days.nine (1,4,6,8 | 2,3,5,7 | closing)': [1,4,6,8,2,3,5,7,0],
}
OUT['named_orders'] = [describe(o, n) for n, o in named.items()]
for n, o in named.items():
    assert bits_of(o) is not None
# orientation of (a) vs (f)
# both: charge and ladder in order of arrival
def whole_ladder(d): return mono(d['r'])
def copies_arr(d): return mono(d['r'][1:4])
both_strict = [b for b in ALL if nought_weak(DAY[b]['f']) == 4 and whole_ladder(DAY[b])]
both_copies = [b for b in ALL if nought_weak(DAY[b]['f']) == 4 and copies_arr(DAY[b])]
OUT['charge_and_arrival_order'] = {
  'orders_with_put_in_charge': sum(1 for b in ALL if nought_weak(DAY[b]['f']) == 4),
  'orders_whole_ladder_monotone_by_arrival': sum(1 for b in ALL if whole_ladder(DAY[b])),
  'orders_copies_monotone_by_arrival': sum(1 for b in ALL if copies_arr(DAY[b])),
  'both_charge_and_whole_ladder': len(both_strict), 'both_charge_and_copies_monotone': len(both_copies),
  'bits_fixed_in_both_whole': {str(EDGES9[i]): sorted({b[i] for b in both_strict}) for i in range(8)} if both_strict else None,
  'bits_fixed_in_both_copies': {str(EDGES9[i]): sorted({b[i] for b in both_copies}) for i in range(8)} if both_copies else None,
  'whole_ladder_orders_bits': {str(EDGES9[i]): sorted({b[i] for b in ALL if whole_ladder(DAY[b])}) for i in range(8)},
  'copies_monotone_orders_bits': {str(EDGES9[i]): sorted({b[i] for b in ALL if copies_arr(DAY[b])}) for i in range(8)},
  'both_whole_ladder_reading_values': sorted({tuple(frv(DAY[b]['r'])) for b in both_strict}),
  'both_whole_nought_forces_readings': sorted({tuple(frv(DAY[b]['f'])) for b in both_strict}),
  'whole_ladder_orders_directions': dict(Counter(('up' if DAY[b]['r'][0] < DAY[b]['r'][4] else 'down') for b in ALL if whole_ladder(DAY[b]))),
}
# the joins that fix whole-ladder
# ===== item 5: flip the 2/5 bit
def s2v(v): return e8.mirror_node(1, v)
flip = {}
for i, e in enumerate(EDGES9):
    cnt = Counter()
    for b in ALL:
        b2 = list(b); b2[i] ^= 1; b2 = tuple(b2)
        T, T2 = DAY[b]['T'], DAY[b2]['T']
        for j in range(0, 9):
            f = (lambda v, j=j: reflect(j, v)) if j else None
            if j == 0:
                continue
            img = e8.mirror_node(j - 1, T)
            if img == T2: cnt['T2 = mirror of node %d of T' % j] += 1
            if tuple(-x for x in img) == T2: cnt['T2 = - mirror of node %d of T' % j] += 1
        if T2 == T: cnt['unchanged'] += 1
        if T2 == tuple(-x for x in T): cnt['T2 = -T'] += 1
    flip[str(e)] = dict(cnt)
OUT['flipping_one_join_what_it_does_to_T'] = flip
i42, i45 = JI['(4, 2)'], JI['(4, 5)']
res = {}
for nm, i in (('(4,2)', i42), ('(4,5)', i45)):
    ok = 0; swaps = 0; fixrest = 0
    for b in ALL:
        b2 = list(b); b2[i] ^= 1; b2 = tuple(b2)
        T, T2 = DAY[b]['T'], DAY[b2]['T']
        ok += (T2 == s2v(T))
        a, a2 = DAY[b]['f'], DAY[b2]['f']
        sw = list(a); sw[3], sw[4] = sw[4], sw[3]
        swaps += (tuple(a2) == tuple(sw))
        fixrest += (DAY[b]['r'] == DAY[b2]['r'])
    res[nm] = {'T_flipped == mirror_of_node2(T)': ok, 'forces_reading_flipped == slots 3,4 swapped': swaps, 'room reading unchanged': fixrest, 'of': 256}
OUT['the_bit_flip_vs_mirror_of_node2'] = res
# mirror of node 2 acting on readings
OUT['mirror_node2_on_readings_of_T_all_256'] = {'forces_swap_3_4_and_rest_fixed': all(tuple(read_forces(s2v(d['T']))) == tuple(d['f'][:3]) + (d['f'][4], d['f'][3]) for d in DAY.values()),
                                               'room_fixed': all(tuple(read_room(s2v(d['T']))) == tuple(d['r']) for d in DAY.values()),
                                               'is_T_set_closed_under_s2': all(s2v(d['T']) in {x['T'] for x in DAY.values()} for d in DAY.values())}
# which node mirrors keep the set of 256 shifts closed (conjugation)
Tset = {d['T'] for d in DAY.values()}
OUT['set_of_256_shifts_closed_under_mirror_of_node'] = {str(j): all(e8.mirror_node(j - 1, T) in Tset for T in Tset) for j in range(1, 9)}
OUT['set_of_256_shifts_closed_under_negation'] = all(tuple(-x for x in T) in Tset for T in Tset)
# the full table: all 256 rows
OUT['rows'] = [{'bits': ''.join(map(str, b)), 'order': DAY[b]['order'], 'T': list(DAY[b]['T']), 'T3': DAY[b]['T'][3], 'sq': fr(DAY[b]['sq']),
                'forces': frv(DAY[b]['f']), 'room': frv(DAY[b]['r']), 'nought_weak': nought_weak(DAY[b]['f']),
                'own_k': DAY[b]['own_k_for_T'], 'own_k_minus': DAY[b]['own_k_for_minusT'], 'roof_k': DAY[b]['roof_k_for_T'],
                'copy_frames': {p: [x for x, _ in v] for p, v in DAY[b]['frames_per_copy'].items()}} for b in ALL]
json.dump(OUT, open('sims/run1387/results.json', 'w'), indent=1, default=str)
print('done')

# ===== follow-ups (same round): formulas checked, not searched for
EX = {}
ARM = [JI['(4, 5)'], JI['(5, 6)'], JI['(6, 7)'], JI['(7, 8)'], JI['(0, 8)']]
TOW = (1, 1, 1, 1, 0)     # the tower's direction on the arm: 4 before 5, 5 before 6, 6 before 7, 7 before 8, 8 before closing
def m_of(b): return sum(1 for i, t in zip(ARM, TOW) if b[i] == t)
EX['hub_level_T3_equals_6m_minus_15_m=number_of_the_five_arm_joins_run_outward_from_the_hub'] = all(DAY[b]['T'][3] == 6 * m_of(b) - 15 for b in ALL)
EX['T_equals_own_turn^(10-m)_h'] = all(DAY[b]['own_k_for_T'] == [10 - m_of(b)] for b in ALL)
EX['minusT_equals_own_turn^(25-m)_h'] = all(DAY[b]['own_k_for_minusT'] == [25 - m_of(b)] for b in ALL)
EX['m_counts'] = dict(Counter(m_of(b) for b in ALL))
EX['all_8_joins_flipped_gives_minus_T'] = all(DAY[tuple(1 - x for x in b)]['T'] == tuple(-x for x in DAY[b]['T']) for b in ALL)
EX['nodes_with_own_turn: T_equals_h_carried_20_ticks (CRY-242 form)_orders'] = sum(1 for b in ALL if 20 in DAY[b]['own_k_for_T'])
EX['minusT_equals_own_turn^20_h_orders(CRY-242_form, day = minus shift)'] = sum(1 for b in ALL if 20 in DAY[b]['own_k_for_minusT'])
EX['those_orders_are_exactly_m=5'] = {b for b in ALL if 20 in DAY[b]['own_k_for_minusT']} == {b for b in ALL if m_of(b) == 5}
# colours: rank orders, monotone in slot order
EX['colour_rank_orders(slots ascending by value)'] = dict(Counter(str(QUANT['colour_rank_order'](b)) for b in ALL))
EX['colours_monotone_in_slot_order'] = sum(1 for b in ALL if mono(DAY[b]['f'][:3]))
EX['colours_evenly_spaced_by_2_always'] = all(sorted(int(x) for x in DAY[b]['f'][:3])[1] - sorted(int(x) for x in DAY[b]['f'][:3])[0] == 2 and sorted(int(x) for x in DAY[b]['f'][:3])[2] - sorted(int(x) for x in DAY[b]['f'][:3])[1] == 2 for b in ALL)
EX['colour_set_minus3_1_iff_(4,5)_bit_0'] = all((min(DAY[b]['f'][:3]) == -3) == (b[JI['(4, 5)']] == 0) for b in ALL)
EX['weak_nonzero_value_positive_iff_(4,5)_bit_0'] = all(((DAY[b]['f'][4] if DAY[b]['f'][3] == 0 else DAY[b]['f'][3]) > 0) == (b[JI['(4, 5)']] == 0) for b in ALL)
# room places: the 16 patterns over (5,6),(6,7),(7,8),(0,8)
RJ = [JI['(5, 6)'], JI['(6, 7)'], JI['(7, 8)'], JI['(0, 8)']]
rows16 = {}
for b in ALL:
    k = ''.join(str(b[i]) for i in RJ)
    r = tuple(int(x) for x in DAY[b]['r'])
    rows16[k] = (r, mono(r[1:4]), mono(r), consec(r[1:4]))
EX['room_patterns_(5,6)(6,7)(7,8)(0,8)->(places0..4, copies_monotone, whole_monotone, copies_consecutive)'] = {k: [list(v[0])] + list(v[1:]) for k, v in sorted(rows16.items())}
EX['room_place0_is_+2_iff_(5,6)_bit_1'] = all((DAY[b]['r'][0] == 2) == (b[JI['(5, 6)']] == 1) for b in ALL)
EX['whole_ladder_in_arrival_order_iff_(5,6)=(6,7)=(7,8)!=(0,8)'] = all(mono(DAY[b]['r']) == (b[JI['(5, 6)']] == b[JI['(6, 7)']] == b[JI['(7, 8)']] != b[JI['(0, 8)']]) for b in ALL)
EX['whole_ladder_up_(-2..2)_iff_(5,6)=(6,7)=(7,8)=0,(0,8)=1'] = all((tuple(DAY[b]['r']) == (-2, -1, 0, 1, 2)) == (b[JI['(5, 6)']] == b[JI['(6, 7)']] == b[JI['(7, 8)']] == 0 and b[JI['(0, 8)']] == 1) for b in ALL)
# frames moved per copy: total over its 16 roots
tot = Counter()
okrel = True
for b in ALL:
    rr = DAY[b]['r']
    for t, rs in roots_of.items():
        pl = COPYPLACE[t]
        sm_ = sum(P(r_, DAY[b]['T']) for r_ in rs)
        tot[(pl, int(rr[pl]), sm_)] += 1
EX['copy_total_frames_over_16_roots_by_(place,room_reading_of_place,total)'] = {str(k): v for k, v in sorted(tot.items())}
EX['copy_total_is_function_of_room_reading'] = len({(k[0], k[1]) for k in tot}) == len(tot)
EX['copy_total_equals_c*reading_with_c'] = {str(pl): sorted({fr(F(k[2], k[1])) for k in tot if k[0] == pl and k[1] != 0}) for pl in (1, 2, 3, 4)}
EX['copy_frame_mean_range_per_copy_start_and_len'] = {str(pl): sorted({(min(x for x, _ in DAY[b]['frames_per_copy'][pl]), max(x for x, _ in DAY[b]['frames_per_copy'][pl])) for b in ALL}) for pl in (1, 2, 3, 4)}
# fourth copy: at an end? reading of place 4 in {-2,2}: 32 of 256: by which joins
EX['place4_at_an_end_pattern_bits'] = sorted({''.join(str(b[i]) for i in RJ) for b in ALL if DAY[b]['r'][4] in (-2, 2)})
# the three copies get the three values {-1,0,1} (an even ladder) in how many; which room patterns
EX['copies_get_exactly_-1_0_1'] = sorted({''.join(str(b[i]) for i in RJ) for b in ALL if sorted(int(x) for x in DAY[b]['r'][1:4]) == [-1, 0, 1]})
# join groups: arms of 1, 2, 5 around the hub
EX['joins_by_arm'] = {'arm of 1 (node 2)': ['(4, 2)'], 'arm of 2 (nodes 3,1)': ['(3, 4)', '(1, 3)'], 'arm of 5 (nodes 5,6,7,8,closing)': ['(4, 5)', '(5, 6)', '(6, 7)', '(7, 8)', '(0, 8)']}
# every flip of every single join: does T' relate to T by a Weyl-mirror of some node? done above; also: flipping (1,3),(4,2): is the image the mirror of the LEAF node
# joint both-conditions description
bothc = [b for b in ALL if nought_weak(DAY[b]['f']) == 4 and mono(DAY[b]['r'])]
EX['both_charge_and_whole_ladder_rule'] = all(((nought_weak(DAY[b]['f']) == 4 and mono(DAY[b]['r'])) == (b[JI['(4, 2)']] == b[JI['(4, 5)']] and b[JI['(5, 6)']] == b[JI['(6, 7)']] == b[JI['(7, 8)']] != b[JI['(0, 8)']])) for b in ALL)
EX['both_free_joins_(1,3),(3,4)_and_the_common_value_of_(4,2)=(4,5)_and_the_arm_direction'] = len(bothc)
EX['both_orders_forces_readings'] = sorted({tuple(frv(DAY[b]['f'])) for b in bothc})
# charge and copies monotone rule
bc2 = [b for b in ALL if nought_weak(DAY[b]['f']) == 4 and mono(DAY[b]['r'][1:4])]
EX['charge_and_copies_monotone_count'] = len(bc2)
EX['copies_monotone_patterns'] = sorted({''.join(str(b[i]) for i in RJ) for b in ALL if mono(DAY[b]['r'][1:4])})
OUT['followups'] = EX
json.dump(OUT, open('sims/run1387/results.json', 'w'), indent=1, default=str)
print('done2')

# copies' mean frame move (= centre of the 10-run = total/16) per place, in every order
EY = {}
def mean_of(b, pl):
    rs = roots_of[[t for t, q in COPYPLACE.items() if q == pl][0]]
    return F(sum(P(r_, DAY[b]['T']) for r_ in rs), 16)
perm_ok = 0; rank_ok = 0; ten_run = 0
for b in ALL:
    ms = [mean_of(b, pl) for pl in (1, 2, 3, 4)]
    perm_ok += (sorted(ms) == [F(-3, 2), F(-1, 2), F(1, 2), F(3, 2)])
    rd = [DAY[b]['r'][pl] for pl in (1, 2, 3, 4)]
    rank_ok += all((rd[i] < rd[j]) == (ms[i] < ms[j]) for i in range(4) for j in range(4) if i != j)
    ten_run += all(sorted(x for x, _ in DAY[b]['frames_per_copy'][pl]) == list(range(min(x for x, _ in DAY[b]['frames_per_copy'][pl]), min(x for x, _ in DAY[b]['frames_per_copy'][pl]) + 10)) for pl in (1, 2, 3, 4))
EY['copies_means_always_the_even_ladder_-3/2,-1/2,1/2,3/2'] = perm_ok
EY['copies_by_mean_frame_in_same_order_as_by_room_reading'] = rank_ok
EY['each_copy_moves_a_run_of_10_consecutive_frames'] = ten_run
# mean ladder in the tower order and by (a): list means
EY['means_tower_order'] = [fr(mean_of(bits_of([1,2,3,4,5,6,7,8,0]), pl)) for pl in (1,2,3,4)]
# T and the three arms: the 8 joins' groups -> distinct values counts
OUT['followups2'] = EY
json.dump(OUT, open('sims/run1387/results.json', 'w'), indent=1, default=str)
print('done3')
