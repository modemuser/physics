"""run1384: speeds of lines whose ticks are chosen by the machine's own turns. Exact. Predictions in lab_notes.md.
Form copied from run1383 section A: n ticks, tick k = tau + root_k, line = (s, n, n), speed^2 = s.s/(2 n^2)."""
import sys, os, json
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import isqrt
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from tower import e8, days, sixteen
from tower import standard_model as SM

P = e8.pair
R = e8.ROOTS
RS = e8.ROOTSET
Z8 = (0,) * 8
OUT = {}


def add(a, b): return tuple(x + y for x, y in zip(a, b))


def u2_of_sum(s, n): return F(P(s, s), 2 * n * n)


def speed_str(u2):
    u2 = F(u2)
    a, b = u2.numerator, u2.denominator
    ra, rb = isqrt(a), isqrt(b)
    if ra * ra == a and rb * rb == b:
        return str(F(ra, rb))
    return "sqrt(%s)" % u2


def is_third(u2): return F(u2) == F(1, 9)


def seq(f, start, N):
    out, r = [], tuple(start)
    for _ in range(N):
        out.append(r); r = tuple(f(r))
    return out


def table(rs, N):
    """u^2 after n ticks, n=1..N, for ticks using rs[0..N-1]"""
    s, t = Z8, []
    for n in range(1, N + 1):
        s = add(s, rs[n - 1]); t.append(u2_of_sum(s, n))
    return t


def Tn(n):
    def f(v):
        for j in range(n): v = e8.mirror_node(j, v)
        return v
    return f


def compose(*fs):
    def f(v):
        for g in fs: v = g(v)
        return v
    return f


def power(f, k):
    def g(v):
        for _ in range(k): v = f(v)
        return v
    return g


def mirrors(js): return lambda v: _mir(js, v)
def _mir(js, v):
    for j in js: v = e8.mirror_node(j, v)
    return v


def order_of(f):
    M = e8.mat_of(f); I = [[int(i == j) for j in range(8)] for i in range(8)]
    X = [row[:] for row in M]; k = 1
    while X != I:
        X = [[sum(X[i][t] * M[t][j] for t in range(8)) for j in range(8)] for i in range(8)]; k += 1
        if k > 500: return None
    return k


def orbit_of(f, v):
    o = [tuple(v)]
    while True:
        w = tuple(f(o[-1]))
        if w == o[0]: return o
        o.append(w)


def rings(f, roots):
    seen, out = set(), []
    for r in roots:
        if r in seen: continue
        o = orbit_of(f, r); out.append(o); seen |= set(o)
    return out


def share_prod(u2): return (1 - F(u2)) / 4


def fmt_table(t): return [str(x) for x in t]


# ===================================================== 1. Mt, the roof's turn
Mt = Tn(8)
assert order_of(Mt) == 30
# check against days.turn (the bipartite order of mirrors): same order, a conjugate
OUT['Mt_order_and_days_turn_order'] = [order_of(Mt), order_of(days.turn)]
rg = rings(Mt, R)
assert len(rg) == 8 and all(len(o) == 30 for o in rg)
N1 = 120
tabs = {}
for r in R:
    tabs[r] = table(seq(Mt, r, N1), N1)
# round sums
ring_sums = [str(tuple(sum(c) for c in zip(*o))) for o in rg]
A1 = {'rings': [len(o) for o in rg], 'ring_sums_all_nought': all(sum(c) == 0 for o in rg for c in zip(*o)),
      'speed_after_whole_rounds_30_60_90_120': sorted({str(tabs[r][k - 1]) for r in R for k in (30, 60, 90, 120)}),
      'sum_squared_periodic_in_30_for_all_starts_to_120_(s.s = 2 n^2 u2)': all(tabs[r][k] * (k + 1) ** 2 == tabs[r][k + 30] * (k + 31) ** 2 for r in R for k in range(0, 90)),
      'u2_is_not_periodic_because_of_the_n^2_(first-run check on u2 itself was False: a slip)': tabs[R[0]][0] != tabs[R[0]][30],
      'peak_of_s.s_per_ring_at_n=15': sorted({int(tabs[o[0]][14] * 450) for o in rg}),
      'speed_after_1_tick_all': sorted({str(tabs[r][0]) for r in R})}
distinct = defaultdict(list)
for i, r in enumerate(R): distinct[tuple(tabs[r][:30])].append(i)
A1['distinct_tables_over_240_starts'] = len(distinct)
A1['starts_per_table_sizes'] = dict(Counter(len(v) for v in distinct.values()))
A1['opposite_starts_give_equal_tables'] = all(tabs[r] == tabs[e8.neg(r)] for r in R)
per_ring = []
ring_tab_sets = []
for k, o in enumerate(rg):
    ts = {tuple(tabs[r][:30]) for r in o}
    ring_tab_sets.append(ts)
    per_ring.append({'ring': k, 'distinct_tables_among_its_30_starts': len(ts), 'sample_start_group_name': SM.build()['rows'][e8.INDEX[o[0]]]['g']})
A1['per_ring'] = per_ring
# tables identical between different rings?
allsets = [frozenset(s) for s in ring_tab_sets]
A1['rings_with_identical_set_of_tables'] = [[i for i in range(8) if allsets[i] == allsets[j]] for j in range(8)]
# per n: values over 240 starts
pn = {}
for n in range(1, 31):
    c = Counter(tabs[r][n - 1] for r in R)
    pn[str(n)] = {'values_u2:count': {str(k): v for k, v in sorted(c.items())},
                  'n_values': len(c), 'third_count': c.get(F(1, 9), 0), 'u2_2/9_count': c.get(F(2, 9), 0),
                  'max_u2': str(max(c)), 'min_u2': str(min(c))}
A1['per_n'] = pn
A1['n_with_speed_a_third_(u2=1/9)_for_some_start'] = {str(n): pn[str(n)]['third_count'] for n in range(1, 31) if pn[str(n)]['third_count']}
A1['n_with_u2=2/9_for_some_start'] = {str(n): pn[str(n)]['u2_2/9_count'] for n in range(1, 31) if pn[str(n)]['u2_2/9_count']}
A1['n_where_all_240_agree'] = [n for n in range(1, 31) if pn[str(n)]['n_values'] == 1]
A1['rational_speed_counts_per_n(speed itself a fraction)'] = {str(n): sum(1 for r in R if speed_str(tabs[r][n - 1]).startswith('sqrt') is False) for n in range(1, 31)}
# the maximum of u2 over n=2..29 per start (fastest it gets while a round is incomplete)
A1['max_u2_over_n_2..29_distribution'] = {str(k): v for k, v in sorted(Counter(max(tabs[r][1:29]) for r in R).items())}
# tables of 8 sample starts (first of each ring)
A1['table_u2_n=1..30_first_start_of_each_ring'] = [fmt_table(tabs[o[0]][:30]) for o in rg]
A1['ring_start_names'] = [SM.build()['rows'][e8.INDEX[o[0]]]['name'] for o in rg]
OUT['1_roofs_turn'] = A1

# ===================================================== 2. other turns
def study(name, f, roots, N=None, extra=None):
    o = {}
    od = order_of(f)
    o['order'] = od
    rs = rings(f, roots)
    o['ring_lengths'] = dict(Counter(len(x) for x in rs))
    N = N or 2 * od
    tb = {r: table(seq(f, r, N), N) for r in roots}
    dist = defaultdict(list)
    for r in roots: dist[tuple(tb[r])].append(r)
    o['roots_used'] = len(roots)
    o['distinct_tables'] = len(dist)
    o['sum_over_each_ring_nought'] = Counter('zero' if all(sum(c) == 0 for c in zip(*x)) else 'nonzero(' + str(len(x)) + ')' for x in rs)
    o['sum_over_each_ring_nought'] = dict(o['sum_over_each_ring_nought'])
    per = {}
    for n in range(1, min(N, od + 1) + 1):
        c = Counter(tb[r][n - 1] for r in roots)
        per[str(n)] = {str(k): v for k, v in sorted(c.items())}
    o['u2_after_n_ticks_(value:count_of_starts)'] = per
    o['third_hits'] = {str(n): sum(1 for r in roots if tb[r][n - 1] == F(1, 9)) for n in range(1, N + 1) if any(tb[r][n - 1] == F(1, 9) for r in roots)}
    o['u2_2/9_hits'] = {str(n): sum(1 for r in roots if tb[r][n - 1] == F(2, 9)) for n in range(1, N + 1) if any(tb[r][n - 1] == F(2, 9) for r in roots)}
    o['u2_after_whole_rounds'] = sorted({str(tb[r][od - 1]) for r in roots} | {str(tb[r][2 * od - 1]) for r in roots}) if N >= 2 * od else None
    return o, tb


B = {}
for n in range(1, 9):
    f = Tn(n)
    st = e8.storey(n)
    o1, _ = study('T%d on storey %d' % (n, n), f, st)
    o2, _ = study('T%d on all 240' % n, f, R)
    B['T%d' % n] = {'on_roots_of_storey_%d' % n: o1, 'on_all_240': o2}
OUT['2a_storey_turns'] = B

P24f = mirrors([0, 1, 2, 3, 4, 6, 7])
P8 = power(P24f, 8)
A78 = mirrors([6, 7])
T3 = Tn(3)
TRI = days.triangle
C = {}
C['P24_order'] = order_of(P24f)
C['P24^8_order'] = order_of(P8)
Mat = e8.mat_of
def same(f, g): return Mat(f) == Mat(g)
C['P24^8_equals_A78_squared_(mirror 7 then 8, twice)'] = same(P8, power(A78, 2))
C['P24^8_equals_A78'] = same(P8, A78)
C['P24^8_equals_inverse_of_A78'] = same(P8, power(A78, 2)) and order_of(A78) == 3
C['A78_order'] = order_of(A78)
C['triangle_order'] = order_of(TRI)
C['T3_order'] = order_of(T3)
C['triangle_equals_T3^2'] = same(TRI, power(T3, 2))
C['triangle_equals_T3^4'] = same(TRI, power(T3, 4))
C['triangle_equals_T3^-2_(=T3^4)'] = C['triangle_equals_T3^4']
C['triangle_equals_mirror_nodes_1_and_3_either_order'] = [same(TRI, mirrors([0, 2])), same(TRI, mirrors([2, 0]))]
C['Mt^10_order'] = order_of(power(Mt, 10))
C['P24^8_equals_Mt^10'] = same(P8, power(Mt, 10))
C['T3^2_equals_Mt^10'] = same(power(T3, 2), power(Mt, 10))
OUT['2b_identities'] = C

D = {}
def three_ring_study(name, f):
    o, tb = study(name, f, R, N=12)
    rs = rings(f, R)
    o['rings_of_3_count'] = sum(1 for x in rs if len(x) == 3)
    o['fixed_roots_count'] = sum(1 for x in rs if len(x) == 1)
    # speed after 1,2,3 ticks, grouped by ring type
    grp = defaultdict(Counter)
    for x in rs:
        for r in x:
            t = tb[r]
            grp[len(x)][(str(t[0]), str(t[1]), str(t[2]))] += 1
    o['(u2_after_1,2,3)_by_ring_length:count_of_starts'] = {str(L): {str(k): v for k, v in c.items()} for L, c in grp.items()}
    # ninths at three ticks
    c3 = Counter(tb[r][2] for r in R)
    o['u2_after_3_ticks_as_ninths'] = {str(k): v for k, v in sorted(c3.items())}
    o['speed_after_3_ticks_a_third_(u2=1/9)'] = c3.get(F(1, 9), 0)
    o['u2_after_3_ticks_2/9'] = c3.get(F(2, 9), 0)
    o['speed_after_1,2,3_ticks_examples'] = {str(k): [speed_str(x) for x in v] for k, v in {'first_start_of_each_ring_length': None}.items()} if False else None
    return o
for name, f in [('turn of 24, eighth power (order 3)', P8), ('A78 (mirror node 7 then 8)', A78), ('colour triangle turn (mirror 3 then 1)', TRI),
                ('Mt^10 (the roof turn ten ticks at a time)', power(Mt, 10)), ('T3 squared', power(T3, 2))]:
    D[name] = three_ring_study(name, f)
OUT['2c_order_three_turns'] = D
# the turn of 24 itself
o24, _ = study('turn of 24 on all 240', P24f, R, N=48)
OUT['2d_turn_of_24'] = o24
# the triangle ring on the colour six roots only: ring_tick = -triangle
sixroots = [r for r in R if (e8.pair(r, e8.node(0)), e8.pair(r, e8.node(2))) != (0, 0) and e8.top(r) <= 3 and r[1] == 0]
oc, _ = study('triangle turn on the six roots of nodes 1,3', TRI, sixroots, N=12)
OUT['2e_triangle_on_colours_six'] = {'roots': len(sixroots), **oc}

# ===================================================== 3. alternating pairs
def alt_table(a, b, N):
    return table([a if k % 2 == 0 else b for k in range(N)], N)
E = {}
bypair = defaultdict(list)
for a in R:
    for b in R:
        bypair[P(a, b)].append((a, b))
E['pairs_by_pairing_(ordered)'] = {str(p): len(v) for p, v in sorted(bypair.items())}
Nn = 30
for p, lst in sorted(bypair.items()):
    tabset = {tuple(alt_table(a, b, 12)) for a, b in lst}
    a, b = lst[0]
    t = alt_table(a, b, Nn)
    lim = F(2 + p, 4)
    E['pairing %d' % p] = {'distinct_tables_over_all_ordered_pairs_(n=1..12)': len(tabset), 'u2_n=1..30': fmt_table(t),
                           'u2_even_n': sorted({str(t[n - 1]) for n in range(2, 31, 2)}),
                           'formula_u2_even_n_(2+p)/4': str(lim), 'speed_limit': speed_str(lim),
                           'n_with_speed_third': [n for n in range(1, 31) if t[n - 1] == F(1, 9)],
                           'share_product_at_limit': str(share_prod(lim))}
# triples adding to nought
trip = []
for a in R:
    for b in R:
        c = e8.neg(add(a, b))
        if c in RS: trip.append((a, b, c))
E['triples_(ordered)_a+b+c=0'] = len(trip)
E['pairing_inside_triples'] = dict(Counter((P(a, b), P(b, c), P(a, c)) for a, b, c in trip))
tt = {tuple(table([a, b, c] * 3, 9)) for a, b, c in trip}
E['triples_table_u2_n=1..9_distinct'] = [fmt_table(t) for t in tt]
tt2 = {tuple(table([a, a, b, b, c, c], 6)) for a, b, c in trip}
E['triples_each_twice_u2_n=1..6'] = [fmt_table(t) for t in tt2]
E['opposite_pair_(a,-a)_u2_n=1..8'] = fmt_table(table([R[0], e8.neg(R[0])] * 4, 8))
OUT['3_alternating'] = E

# ===================================================== 4. by kind
M = SM.build()
rows = M['rows']
G = {}
G['one_root_every_tick_speed_one_for_all_240'] = all(table([r] * 30, 30) == [F(1)] * 30 for r in R)
N2, = [n for n in R if False] or [e8.node(1)]
mat = [r for r in rows if r['g'] == 'matter']
def partner_mass(r): return tuple(int(x) for x in sixteen.mass_pair(r))
def partner_weak(r):
    w = P(r, N2)
    if w == -1: q = add(r, N2)
    elif w == 1: q = tuple(x - y for x, y in zip(r, N2))
    else: return None
    return q if q in RS else None
cnt = defaultdict(Counter)
for r in mat:
    v = R[r['i']]
    key = (r['mem'])
    m = partner_mass(v)
    cnt[(key, 'mass')][P(v, m)] += 1
    cnt[(key, 'opposite')][P(v, e8.neg(v))] += 1
    w = partner_weak(v)
    cnt[(key, 'weak')][P(v, w) if w else 'no weak partner (singlet or none)'] += 1
G['pairing_p_of_root_with_partner_by_member_(count)'] = {k[0] + ' | ' + k[1]: {str(a): b for a, b in sorted(c.items(), key=str)} for k, c in sorted(cnt.items())}
def speeds_for(p):
    return {'u2_limit_even_n': str(F(2 + p, 4)), 'speed_limit': speed_str(F(2 + p, 4)),
            'u2_after_2_ticks': str(F(2 + p, 4)), 'u2_after_3_ticks': str(F(10 + 4 * p, 18)), 'u2_after_4_ticks': str(F(2 + p, 4))}
G['speed_by_pairing'] = {str(p): speeds_for(p) for p in (-2, -1, 0, 1, 2)}
# mass partner: also by copy and by colour
mc = defaultdict(Counter)
for r in mat:
    v = R[r['i']]
    mc[(r['mem'], tuple(r['cp']) if r['cp'] else None)][P(v, partner_mass(v))] += 1
G['mass_partner_pairing_by_member_and_copy'] = {str(k): {str(a): b for a, b in sorted(c.items())} for k, c in sorted(mc.items(), key=str)}
# is the mass partner a member of the same copy? name of partner
same_copy = Counter()
mem_pair = Counter()
for r in mat:
    v = R[r['i']]; m = partner_mass(v)
    rr = rows[e8.INDEX[m]]
    same_copy[(rr['g'], tuple(rr['cp']) == tuple(r['cp']) if rr['cp'] else None)] += 1
    mem_pair[(r['mem'], rr['mem'] or rr['g'])] += 1
G['mass_partner_lands_in_(group, same_copy)'] = {str(k): v for k, v in same_copy.items()}
G['mass_partner_member_map_(member -> member or group): count'] = {str(k): v for k, v in sorted(mem_pair.items(), key=str)}
# weak pair names
wp = Counter()
for r in mat:
    v = R[r['i']]; w = partner_weak(v)
    if w:
        rr = rows[e8.INDEX[w]]
        wp[(r['mem'], rr['mem'], tuple(rr['cp']) == tuple(r['cp']))] += 1
G['weak_partner_member_map_(member,partner member,same copy): count'] = {str(k): v for k, v in wp.items()}
# all 240 by kind: mass partner pairing
allm = defaultdict(Counter)
for r in rows:
    v = R[r['i']]
    allm[r['g']][P(v, partner_mass(v))] += 1
G['all_groups_mass_partner_pairing'] = {g: {str(a): b for a, b in sorted(c.items())} for g, c in allm.items()}
OUT['4_by_kind'] = G


def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)): return [clean(x) for x in o]
    if isinstance(o, F): return str(o)
    if o is None or isinstance(o, (bool, int, float, str)): return o
    return str(o)

json.dump(clean(OUT), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1)
print('done')
