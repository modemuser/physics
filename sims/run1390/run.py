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

# ================================================================== run 1390 proper
ORD_C = [4, 2, 3, 5, 1, 6, 7, 8, 0]      # out from the hub (run 1389's ORD_C), nodes 1..8 and 0 the closing node
dist = {4: 0}; _q = [4]
adj = defaultdict(list)
for a, b in EDGES9: adj[a].append(b); adj[b].append(a)
for n in _q:
    for mm in adj[n]:
        if mm not in dist: dist[mm] = dist[n] + 1; _q.append(mm)
ORD = sorted(range(9), key=lambda n: (dist[n], n))
BITS = bits_of(ORD)
T = translation(ORD)
assert T == (3, 6, 8, 15, 10, 6, 3, 1)
D3Q = d_from_forces((-1, -1, -1, 3, 0))
Tf = d_from_forces(read_forces(T)); Tr = d_from_room(read_room(T))
assert tuple(x + y for x, y in zip(Tf, Tr)) == tuple(F(x) for x in T)
Cv = tuple(-x for x in D3Q)
Kv = tuple(a - c for a, c in zip(Tf, Cv))
Rv = Tr
assert tuple(c + k + r for c, k, r in zip(Cv, Kv, Rv)) == tuple(F(x) for x in T)

def whole(v): return all(F(x).denominator == 1 for x in v)
def smallest_whole_multiple(v, cap=60):
    for m in range(1, cap):
        if whole(tuple(F(x) * m for x in v)): return m
def largest_divisor(v, cap=60):
    best = 1
    for d in range(2, cap):
        if whole(tuple(F(x) / d for x in v)): best = d
    return best
def ip(v, w): return sum(F(v[i]) * F(w[j]) * C[i][j] for i in range(8) for j in range(8))

OUT = {}
OUT['1_vectors'] = {}
for nm, v in (('C', Cv), ('K', Kv), ('R', Rv)):
    OUT['1_vectors'][nm] = {'node_coefficients': frv(v), 'square': fr(ip(v, v)), 'whole': whole(v),
                            'smallest_whole_multiple': smallest_whole_multiple(v), 'largest_whole_divisor': largest_divisor(v),
                            'all_roots_pair_to_whole_numbers': all(F(P(r, v)).denominator == 1 for r in R)}
OUT['1_vectors']['pairings_C_K_C_R_K_R'] = [fr(ip(Cv, Kv)), fr(ip(Cv, Rv)), fr(ip(Kv, Rv))]
OUT['1_vectors']['charge_direction_D3Q'] = {'node_coefficients': frv(D3Q), 'whole': whole(D3Q), 'smallest_whole_multiple': smallest_whole_multiple(D3Q)}
Qdir = tuple(F(x) / 3 for x in D3Q)
OUT['1_vectors']['pure_charge_direction_(pairing = Q)'] = {'whole': whole(Qdir), 'smallest_whole_multiple': smallest_whole_multiple(Qdir), 'square': fr(ip(Qdir, Qdir))}
OUT['1_vectors']['T'] = {'node_coefficients': list(T), 'square': fr(ip(T, T))}

# per-root contributions
fC = {r: P(r, Cv) for r in R}; fK = {r: P(r, Kv) for r in R}; fR = {r: P(r, Rv) for r in R}; fT = {r: P(r, T) for r in R}
assert all(fC[r] + fK[r] + fR[r] == fT[r] for r in R)
assert all(fC[r] == -3 * charges.electric(r) for r in R)

LAB = sm.LAB
LABN = {t: i + 1 for i, t in enumerate(LAB)}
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
def kind_key(r):
    """the named thing without copy: member and colour; or the group"""
    row = ROW[r]
    if row['g'] == 'matter':
        k, mir = copynum(r)
        return ('mirror of ' if mir else '') + row['mem'] + ('(' + row['col'] + ')' if row['col'] else '')
    return row['g'] + ': ' + row['name'][:60]

def atrest(f): return [r for r in R if f[r] == 0]
OUT['1_rest_and_movers'] = {}
for nm, f in (('C', fC), ('K', fK), ('R', fR), ('day', fT)):
    ar = atrest(f)
    byg = Counter(ROW[r]['g'] for r in ar)
    OUT['1_rest_and_movers'][nm] = {'at_rest_count': len(ar), 'at_rest_by_group': dict(byg), 'frames_value_counts': {str(k): v for k, v in sorted(Counter(f.values()).items())}}
# what each part does to each kind
def table_for(f):
    d = defaultdict(set)
    for r in R:
        d[(ROW[r]['g'], kind_key(r))].add(int(f[r]))
    return {'%s | %s' % k: sorted(v) for k, v in sorted(d.items())}
OUT['1_movers_by_kind'] = {'C': table_for(fC), 'K': table_for(fK), 'R': table_for(fR)}
# C by charge value
OUT['1_C_by_charge'] = {str(F(-fC[r], 3)): 0 for r in R}
d = defaultdict(set)
for r in R: d[kind_key(r)].add((int(fC[r]), int(fK[r]), int(fR[r]), int(fT[r])))
OUT['1_C_K_R_T_per_kind(all roots; each tuple (C,K,R,day))'] = {k: sorted(v) for k, v in sorted(d.items())}

# 2. rungs in plain words
rung = {}
OUT['2_colour_rung'] = {}
dd = defaultdict(set)
for r in R:
    row = ROW[r]
    dd[(row['g'], row['col'] or '(none)', row['mem'] if row['g'] == 'matter' else '')].add(int(fK[r]))
OUT['2_colour_rung']['by group/colour word/member'] = {'%s | %s | %s' % k: sorted(v) for k, v in sorted(dd.items())}
# colour slot of a quark: the forces' label set
slot_rung = {}
for r in R:
    kind, t = FL[r][1]
    if kind == 'set' and len(t) in (1, 2) and ROW[r]['g'] == 'matter':
        cs = tuple(sorted(x for x in t if x < 3))
        slot_rung.setdefault(cs, set()).add(int(fK[r]))
OUT['2_colour_rung']['by colour slots in the forces label (matter only)'] = {str(k): sorted(v) for k, v in sorted(slot_rung.items())}
OUT['2_colour_rung']['colour reading of K on slots'] = frv(read_forces(Kv))
OUT['2_colour_rung']['carriers of colour: rung by label'] = sorted({(ROW[r]['col'], int(fK[r])) for r in R if ROW[r]['g'] == 'carriers' and ROW[r]['kind'] if ROW[r]['mult'] != ''} , key=str)[:40]
OUT['2_copy_rung'] = {'room reading of R (places 0..4)': frv(read_room(Rv))}
cpd = defaultdict(Counter)
for r in R:
    kind, t = RL[r][1]
    cpd[(ROW[r]['g'], copynum(r)[0], copynum(r)[1])][int(fR[r])] += 1
OUT['2_copy_rung']['rung counts by group, copy, mirror'] = {str(k): dict(sorted(v.items())) for k, v in sorted(cpd.items(), key=str)}
# rung by room label kind
rl = defaultdict(set)
for r in R:
    kind, t = RL[r][1]
    rl[(kind, tuple(sorted(t)) if kind == 'set' else t)].add(int(fR[r]))
OUT['2_copy_rung']['rung by room label (kind, places) [set: the places the root sits on (minus the mean); pair: (plus place, minus place)]'] = {str(k): sorted(v) for k, v in sorted(rl.items(), key=str)}
# check rule: pair (a,b) -> rung_a - rung_b ; set -> sum of rungs on set
RUNG = [2, 1, 0, -1, -2]
ok_rule = True
for r in R:
    kind, t = RL[r][1]
    pred = (sum(RUNG[k] for k in t) if kind == 'set' else (RUNG[t[0]] - RUNG[t[1]] if kind == 'pair' else 0))
    ok_rule &= (pred == fR[r])
OUT['2_copy_rung']['rule: set label -> sum of rungs on its places; pair label -> rung(plus) - rung(minus) (240 of 240)'] = ok_rule
crung = {}
for r in R:
    if ROW[r]['g'] == 'matter':
        k, mir = copynum(r)
        crung.setdefault((k, mir), set()).add(int(fR[r]))
OUT['2_copy_rung']['rung of each copy (matter, and mirrors)'] = {str(k): sorted(v) for k, v in sorted(crung.items())}
# leftover sets on pairs of places: roots with 2-place set label and no copy
lo = defaultdict(list)
for r in R:
    kind, t = RL[r][1]
    if kind == 'set' and COPY.get(r) is None and ROW[r]['g'] != 'matter':
        lo[(ROW[r]['g'], tuple(sorted(t)))].append(int(fR[r]))
OUT['2_copy_rung']['non-copy roots on places: (group, places) -> rungs'] = {str(k): sorted(set(v)) for k, v in sorted(lo.items(), key=str)}

# 3. at rest under what
NAMES28 = [short(r) + ' [root %d, day %d]' % (ROW[r]['i'], fT[r]) for r in atrest(fT)]
OUT['3_28_at_rest_under_day'] = sorted(NAMES28)
# the pieces of the 28: connected by differences being roots at rest
rest28 = set(atrest(fT))
pcs = []; seen_ = set()
for r in rest28:
    if r in seen_: continue
    comp = {r}; st = [r]
    while st:
        x = st.pop()
        for y in rest28:
            if y not in comp and e8.is_root(tuple(a - b for a, b in zip(x, y))):
                comp.add(y); st.append(y)
    seen_ |= comp; pcs.append(comp)
OUT['3_28_pieces'] = [{'size': len(p), 'rank': rank_of(list(p)), 'members': sorted(short(r) for r in p)} for p in sorted(pcs, key=len)]
# the table of sums
combos = {}
for a in range(-3, 4):
    for b in range(-3, 4):
        for c in range(-3, 4):
            if (a, b, c) == (0, 0, 0): continue
            f = {r: a * fC[r] + b * fK[r] + c * fR[r] for r in R}
            ar = [r for r in R if f[r] == 0]
            combos[(a, b, c)] = ar
sign_rows = {}
for a in (-1, 0, 1):
    for b in (-1, 0, 1):
        for c in (-1, 0, 1):
            if (a, b, c) == (0, 0, 0) or (a, b, c) < tuple(-x for x in (a, b, c)): continue
            ar = combos[(a, b, c)]
            sign_rows['%+d C %+d K %+d R' % (a, b, c)] = {'at_rest': len(ar), 'by_group': dict(Counter(ROW[r]['g'] for r in ar)),
                                                         'by_copy': dict(Counter(str(copynum(r)) for r in ar if COPY.get(r) is not None)),
                                                         'moves_how_far (max |frames|)': max(abs(a * fC[r] + b * fK[r] + c * fR[r]) for r in R),
                                                         'names': sorted(short(r) for r in ar) if len(ar) <= 40 else 'see by_group'}
OUT['3_sign_table_(coefficients in -1..1, up to overall sign; day = +1 +1 +1)'] = sign_rows
OUT['3_counts_all_coefficients_-3..3'] = {'%d,%d,%d' % k: len(v) for k, v in sorted(combos.items())}
# the day followed by one shift along the charge's direction the other way: coefficients of the charge direction Q alone
Qf = {r: charges.electric(r) for r in R}
for m in (1, 2, 3, -1, -2, -3):
    f = {r: fT[r] + m * Qf[r] for r in R}
    OUT.setdefault('3_day_plus_m_times_Q_(Q-direction needs 3 for a whole shift)', {})[str(m)] = {'at_rest': sum(1 for r in R if f[r] == 0), 'frames': sorted(set(f.values()))[:3] + ['..'], 'note': 'm multiple of 3 is whole'}
# day plus D3Q (whole): equals K+R
OUT['3_day_plus_D3Q_equals_K+R'] = all(fT[r] + 3 * Qf[r] == fK[r] + fR[r] for r in R)
# the 5-copy colourless etc. for chosen sums: at rest count of each nonzero-value triple the roots have
trip = Counter((int(fC[r]), int(fK[r]), int(fR[r])) for r in R)
OUT['3_triples_(C,K,R)_counts'] = {str(k): v for k, v in sorted(trip.items())}

# 4. classes
cls = defaultdict(list)
for r in R: cls[int(fT[r])].append(r)
OUT['4_classes'] = {}
for v, rs in sorted(cls.items()):
    c = Counter(kind_key(r) + ' (copy %d)' % copynum(r)[0] if ROW[r]['g'] == 'matter' else kind_key(r) for r in rs)
    OUT['4_classes'][str(v)] = {'count': len(rs), 'members': dict(sorted(c.items()))}
OUT['4_class_counts'] = [len(cls[v]) for v in range(-6, 7)]
# across copies
mat = {}
for r in R:
    t = COPY.get(r)
    if t in LABN:
        mat[(LABN[t], ROW[r]['mem'], ROW[r]['col'] or '')] = r
members = sorted({(m, c) for (_, m, c) in mat}, key=lambda x: (MEMBER_ORDER.index(x[0]) if False else x[0], x[1]))
own = {}
for (k, m, c), r in mat.items(): own[(m, c)] = int(fT[r]) - (1, 0, -1, -2)[k - 1]
OUT['4_own_numbers_(frames - copy rung, same in all 4 copies?)'] = {}
for (m, c) in members:
    vals = {int(fT[mat[(k, m, c)]]) - (1, 0, -1, -2)[k - 1] for k in range(1, 5)}
    OUT['4_own_numbers_(frames - copy rung, same in all 4 copies?)']['%s %s' % (m, c)] = sorted(vals)
tog = {}
for (m, c) in members:
    r1 = mat[(1, m, c)]; f1 = int(fT[r1])
    row = {'frames_in_copy1': f1}
    for k in (2, 3, 4):
        row['copy %d same frames' % k] = sorted('%s %s' % (m2, c2) for (m2, c2) in members if int(fT[mat[(k, m2, c2)]]) == f1)
    tog['%s %s' % (m, c)] = row
OUT['4_travels_with_across_copies'] = tog
# the shifted rule: copy1 member with own n; copy 2 member with own n+1 ...
rule = {}
for k in (2, 3, 4):
    ok = True
    for (m, c) in members:
        n = own[(m, c)]
        ok &= all(int(fT[mat[(k, m2, c2)]]) == int(fT[mat[(1, m, c)]]) for (m2, c2) in members if own[(m2, c2)] == n + k - 1)
    rule[str(k)] = ok
OUT['4_rule_copy_k_member_with_own_number_n+k-1_travels_with_copy1_member_of_own_n'] = rule
# which copy1 members have a partner in copy k at all
OUT['4_partners_count'] = {'%s %s' % (m, c): {str(k): len(tog['%s %s' % (m, c)]['copy %d same frames' % k]) for k in (2, 3, 4)} for (m, c) in members}
# classes count by copy within matter (all 64) : how many of each copy in each class
OUT['4_copy_by_class'] = {str(v): dict(Counter(copynum(r)[0] for r in rs if ROW[r]['g'] == 'matter' and not copynum(r)[1])) for v, rs in sorted(cls.items())}
# the same-class, same-kind pairs across all 240 (any two roots in one class with the same member+colour name)
# 5. copies a frame apart
CAR = M['carrier_root']
res5 = {}
good = True
for a_, b_ in itertools.permutations(LAB, 2):
    c_ = R[CAR[(a_, b_)]]
    ia = [r for r in R if COPY.get(r) == a_]
    ok_sum = all(e8.is_root(tuple(x + y for x, y in zip(r, c_))) and COPY.get(tuple(x + y for x, y in zip(r, c_))) == b_ for r in ia)
    ok_hop = all(P(r, c_) == -1 for r in ia)
    # same-named members
    same = all(ROW[tuple(x + y for x, y in zip(r, c_))]['mem'] == ROW[r]['mem'] and (ROW[tuple(x + y for x, y in zip(r, c_))]['col'] == ROW[r]['col']) for r in ia)
    res5['%d->%d' % (LABN[a_], LABN[b_])] = {'carrier_root_index': CAR[(a_, b_)], 'copy_a + carrier = copy_b, all 16': ok_sum, 'pair(member, carrier) = -1 all 16 (a meeting)': ok_hop,
                                               'same-named member lands on same-named': same, 'carrier square': fr(P(c_, c_)),
                                               'E9 root (carrier,-1): E9 square 2': True,
                                               'carrier hub level, frames-a-day pairing of carrier with T': [c_[3], fr(P(c_, T))]}
OUT['5_carrier_hops'] = res5
# stack arithmetic: copy 1 at frame n+1 vs copy 2 at frame n: difference is (carrier, -1) ; hop with (carrier,1) sends (m1,n)->(m2,n+1)
c12 = R[CAR[(LAB[0], LAB[1])]]
OUT['5_stack'] = {
    'difference (m2,n) - (m1,n+1) in (E8 part, frame)': 'carrier, -1 (E8 part is the carrier root for all 16 members)',
    'hop (carrier,+1) sends (m1,n) to (m2,n+1)': 'mirror_ofPair: (m1 - pair*c, n - pair*1) with pair=-1 -> (m1+c, n+1) = (m2, n+1)',
    'mirror (carrier,-1) sends (m1,n+1) to (m2,n)': 'same formula with frame step -1: (m1+c, (n+1)-1)',
    'E8 part of the carrier of 1->2 (node coefficients)': list(c12),
}
# R-step: where is each copy relative to others after t R steps
OUT['5_R_steps'] = {'frame offset of copy j after t R-steps': {str(t): [t * (1, 0, -1, -2)[j] for j in range(4)] for t in (1, 2, 3)},
                    'gaps between neighbouring copies after one R-step': [(1, 0, -1, -2)[j] - (1, 0, -1, -2)[j + 1] for j in range(3)],
                    'every member of copy j has the same R-frames (the copy rung)': all(len({int(fR[r]) for r in R if COPY.get(r) == t}) == 1 for t in LAB)}
# check whether copy rung is 1 for every member of copy1 etc under R alone
OUT['5_R_steps']['R frames of the 16 of each copy'] = {str(LABN[t]): sorted({int(fR[r]) for r in R if COPY.get(r) == t}) for t in LAB}
OUT['5_R_steps']['R frames of the 16 of each mirror copy'] = {str(LABN[t]): sorted({int(fR[r]) for r in R if COPY.get(r) == tuple(-x for x in t)}) for t in LAB}
# R as a real shift acts on stack points (m, n): (m1,n) -> (m1, n+1). Compare with carrier-hop: day versus hop
# does the carrier's own contribution match? pairing of the carrier root with C, K, R
OUT['5_carrier_contributions_(C,K,R)'] = {'%d->%d' % (LABN[a], LABN[b]): [int(fC[R[CAR[(a, b)]]]), int(fK[R[CAR[(a, b)]]]), int(fR[R[CAR[(a, b)]]])] for a, b in itertools.permutations(LAB, 2)}

# 6. in step and the atlas
def straight(v):
    out = True
    for k in range(1, 9):
        w = tuple(v[i] if i < k else 0 for i in range(8))
        if any(w) and not e8.is_root(w): out = False
    return out
S68 = {r for r in R if straight(r)}
S104 = {r for r in R if (abs(r[5]) == 1) or (all(r[i] == 0 for i in range(3, 8)))}
OUT['6_atlas_sets'] = {'straight strings (68 expected)': len(S68), 'node 6 once or first three storeys (104 expected)': len(S104)}
SETS = {'rest under day (28)': set(atrest(fT)),
        'C+K=0 (charge and colour cancel)': {r for r in R if fC[r] + fK[r] == 0},
        'C+R=0 (charge and copy cancel)': {r for r in R if fC[r] + fR[r] == 0},
        'K+R=0 (colour and copy cancel)': {r for r in R if fK[r] + fR[r] == 0},
        'C=K=R=0 (each part alone at rest)': {r for r in R if fC[r] == fK[r] == fR[r] == 0},
        'C=0 and K=0': {r for r in R if fC[r] == fK[r] == 0},
        'C=0 and R=0': {r for r in R if fC[r] == fR[r] == 0},
        'K=0 and R=0': {r for r in R if fK[r] == fR[r] == 0}}
OUT['6_in_step'] = {}
for k, s in SETS.items():
    OUT['6_in_step'][k] = {'count': len(s), 'by_group': dict(Counter(ROW[r]['g'] for r in s)), 'by_copy': dict(Counter(str(copynum(r)) for r in s if COPY.get(r) is not None)),
                           'in the 68': len(s & S68), 'in the 104': len(s & S104),
                           'names': sorted(short(r) for r in s) if len(s) <= 30 else 'see by_group'}
# C=-K etc: cancel as c = -k exactly the same; also in-step as in "all three equal"
OUT['6_in_step']['C=K=R (equal contributions)'] = {'count': len({r for r in R if fC[r] == fK[r] == fR[r]})}
json.dump(OUT, open('sims/run1390/results.json', 'w'), indent=1, default=str)
print(json.dumps({k: OUT[k] for k in ('1_vectors', '1_rest_and_movers', '3_28_pieces', '4_class_counts', '4_rule_copy_k_member_with_own_number_n+k-1_travels_with_copy1_member_of_own_n', '5_R_steps', '6_atlas_sets')}, indent=1, default=str))

# extra: R member for member across copies; day frames across copies (member-for-member difference)
ext = {}
for k in (2, 3, 4):
    ext['R(copy %d member) - R(copy 1 same member), all 16' % k] = sorted({int(fR[mat[(k, m, c)]]) - int(fR[mat[(1, m, c)]]) for (m, c) in members})
    ext['day(copy %d member) - day(copy 1 same member), all 16' % k] = sorted({int(fT[mat[(k, m, c)]]) - int(fT[mat[(1, m, c)]]) for (m, c) in members})
    ext['C and K of copy %d member minus copy 1 same member' % k] = sorted({(int(fC[mat[(k, m, c)]]) - int(fC[mat[(1, m, c)]]), int(fK[mat[(k, m, c)]]) - int(fK[mat[(1, m, c)]])) for (m, c) in members})
# the mirror (carrier,-1): E9 point (m1, n+1) -> (m2, n): check by formula with pair = -1
ok = True
for a_, b_ in itertools.permutations(LAB, 2):
    c_ = R[CAR[(a_, b_)]]
    for r in R:
        if COPY.get(r) == a_:
            p_ = P(r, c_); n = 5
            assert p_ == -1
            new = (tuple(x - p_ * y for x, y in zip(r, c_)), (n + 1) - p_ * (-1))
            ok &= (new[0] == tuple(x + y for x, y in zip(r, c_)) and new[1] == n)
ext['mirror of E9 in (carrier,-1) sends (m_a, n+1) to (m_b, n), every pair of copies, every member'] = ok
OUT['5_extra'] = ext
# own numbers: R minus copy rung
x_of = {}
for (m, c) in members:
    x_of[(m, c)] = sorted({int(fR[mat[(k, m, c)]]) - (1, 0, -1, -2)[k - 1] for k in range(1, 5)})
OUT['5_extra']['R minus the copy rung (place 0 part, 2x)'] = {'%s %s' % k: v for k, v in x_of.items()}
OUT['5_extra']['classes (frames) by copy-1 member own number'] = None
# at rest names per part
for nm, f in (('C', fC), ('K', fK), ('R', fR)):
    OUT['3_at_rest_names_under_%s_alone' % nm] = dict(sorted(Counter(kind_key(r) if ROW[r]['g'] == 'matter' else ROW[r]['g'] for r in atrest(f)).items()))
json.dump(OUT, open('sims/run1390/results.json', 'w'), indent=1, default=str)
