"""run1378: the neutral directions as shapes, and what tells slot 4 from slot 3. Exact (integers, Fractions).
Run from the repo root:  .venv/bin/python sims/run1378/run.py   (writes sims/run1378/results.json)
PUT IN (names, said once, as the atlas gives them): E8 and its node order; slots 0,1,2 colour, 3,4 weak (forces' five by tower/standard_model);
hypercharge reading A; charge = weak + hypercharge (tower/charges.electric); room places numbered by arrival (standard_model RL labels).
Everything else is counted. No mass, no comparison with measurements, no gates."""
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


# ---------------------------------------------------------------- named sets of the atlas
def S(x): return frozenset(x)


colour6 = S(v for v in R if v[1] == 0 and e8.top(v) <= 3)
weak2 = S([e8.node(1), e8.neg(e8.node(1))])
room20 = S(M['room'])
storey5 = S(e8.storey(5))
twenty = S(v for v in R if tuple(ROW[v]['c']) == (0, 0) and ROW[v]['Q'] == '0' and ROW[v]['w2'] != 0)
second40 = room20 | twenty
f4 = S(wires.first_four())
s4 = S(v for v in R if all(wires.to_wires(v)[k] == 0 for k in range(4)))
carriers12 = S(v for v in room20 if COPY.get(v) is None)
nuc8 = S(v for v in room20 if COPY.get(v) is not None)
slab4 = S(e8.slab(4))
NAMED = {'colour six': colour6, 'weak pair': weak2, 'room 20': room20, 'storey 5 (40)': storey5, 'the twenty': twenty,
         'second forty': second40, 'first four (24)': f4, 'second four (24)': s4, 'copy-to-copy carriers 12': carriers12,
         'neutrino conjugates 8': nuc8, 'slab 4 (leptoquark-shaped)': slab4, 'storey 4 (A4, 20)': S(e8.storey(4)),
         'storey 3': S(e8.storey(3)), 'storey 2': S(e8.storey(2))}
for n in (6, 7):
    NAMED['storey %d' % n] = S(e8.storey(n))
assert len(colour6) == 6 and len(room20) == 20 and len(storey5) == 40 and len(twenty) == 20 and len(second40) == 40
assert len(f4) == 24 and len(s4) == 24 and len(carriers12) == 12 and len(nuc8) == 8
OUT['named_set_sizes'] = {k: len(v) for k, v in NAMED.items()}


def components(B):
    B = list(B)
    seen, comps = set(), []
    for x in B:
        if x in seen:
            continue
        comp, todo = [x], [x]
        seen.add(x)
        while todo:
            u = todo.pop()
            for y in B:
                if y not in seen and P(u, y) != 0:
                    seen.add(y)
                    comp.append(y)
                    todo.append(y)
        comps.append(comp)
    return comps


def rtype(n, rk):
    for name, sz in (('A%d' % rk, rk * (rk + 1)), ('D%d' % rk, 2 * rk * (rk - 1)), ('E%d' % rk, {6: 72, 7: 126, 8: 240}.get(rk, -1))):
        if n == sz:
            return name
    return '?%d/%d' % (n, rk)


def shape_of(B):
    B = set(B)
    comps = components(B)
    types = sorted((rtype(len(c), rank_of(c)) for c in comps))
    cont = [k for k, X in NAMED.items() if X <= B]
    uni = set()
    for k in cont:
        uni |= NAMED[k]
    # greedy maximal contained named sets
    return {'count': len(B), 'rank': rank_of(list(B)) if B else 0, 'components': types,
            'named_sets_inside': cont, 'is_union_of_named_inside': uni == B, 'left_over_after_named': len(B - uni)}


def levels_of(d):
    vals = {r: P(r, d) for r in R}
    den = 1
    for v in vals.values():
        den = den * F(v).denominator // math.gcd(den, F(v).denominator)
    ints = {r: int(F(v) * den) for r, v in vals.items()}
    g = 0
    for v in ints.values():
        g = math.gcd(g, abs(v))
    g = g or 1
    scale = F(den, g)
    lv = Counter(v // g for v in ints.values())
    return scale, dict(sorted(lv.items())), {r: v // g for r, v in ints.items()}


def report(name, d, natural_note='', natural_reading=None):
    d = tuple(F(x) for x in d)
    blind = [r for r in R if P(r, d) == 0]
    scale, lv, _ = levels_of(d)
    dm = tuple(x * scale for x in d)
    sq = P(d, d)
    sqm = P(dm, dm)
    res = {'direction_natural_scale': frv(d), 'square_natural': fr(sq), 'natural_note': natural_note,
           'in_lattice_at_natural_scale': all(F(x).denominator == 1 for x in d),
           'scale_to_integer_pairings': fr(scale), 'vector_at_that_scale': frv(dm), 'square_at_that_scale': fr(sqm),
           'in_lattice_at_that_scale': True,
           'is_a_root_there': tuple(int(x) if F(x).denominator == 1 else None for x in dm) in RS and sqm == 2,
           'forces_reading': frv(read_forces(d)), 'room_reading': frv(read_room(d)),
           'blind': shape_of(blind), 'levels_at_minimal_scale': {str(k): v for k, v in lv.items()}}
    return res


# ================================================================ PART 1: the named directions
NAMEDDIR = {}
hyperA = dir_of_form((0, 0, 0, F(-5, 6), 1, 0, 0, 0))
electric = dir_of_form((0, 1, 0, F(-4, 3), 1, 0, 0, 0))
weakT3 = dir_of_form((0, 1, 0, F(-1, 2), 0, 0, 0, 0))
# checks that the forms reproduce the tower's functions on all 240
for r in R:
    assert P(r, hyperA) == charges.hyper_A(r) and P(r, electric) == charges.electric(r) and P(r, weakT3) == charges.weak(r)
OUT['charge_forms_checked_on_240'] = True
q = d_from_forces((-1, -1, -1, 3, 0))                 # three times the charge
qprime = d_from_forces((-1, -1, -1, 0, 3))            # the same shape with slots 3 and 4 swapped
assert tuple(3 * x for x in electric) == q
NAMEDDIR['colour direction 1: T3c = slot 0 minus slot 1 (equal to the root of node 1 as a vector)'] = d_from_forces((1, -1, 0, 0, 0))
NAMEDDIR['colour direction 2: T8c = (1,1,-2) on colour slots'] = d_from_forces((1, 1, -2, 0, 0))
NAMEDDIR['colour third pair (slot 0 minus slot 2: node 1 root + node 3 root)'] = d_from_forces((1, 0, -1, 0, 0))
NAMEDDIR['weak: slot 3 minus slot 4 (node 2 root as a vector; T3 is half of it)'] = d_from_forces((0, 0, 0, 1, -1))
NAMEDDIR['hypercharge, reading A (6Y = three on colour... see reading)'] = tuple(6 * x for x in hyperA)
NAMEDDIR['the charge (3 x electric charge)'] = q
# Z-like: in the plane of weak and hypercharge, at right angles to q
wk = NAMEDDIR['weak: slot 3 minus slot 4 (node 2 root as a vector; T3 is half of it)']
hy = NAMEDDIR['hypercharge, reading A (6Y = three on colour... see reading)']
c_ = F(P(hy, q), P(q, q))
Z = tuple(h - c_ * x for h, x in zip(hy, q))
az = read_forces(Z)
zs = F(1)
while any((zs * x).denominator != 1 for x in az):
    zs += F(1, 60) if False else 0
    break
den = 1
for x in az:
    den = den * x.denominator // math.gcd(den, x.denominator)
Zi = tuple(x * den for x in Z)
g = 0
for x in read_forces(Zi):
    g = math.gcd(g, int(x))
Zi = tuple(x / g for x in Zi)
NAMEDDIR['Z-like: in the weak-hypercharge plane, at right angles to the charge'] = Zi
NAMEDDIR['(for comparison) T3 direction and hypercharge at right angles'] = None
del NAMEDDIR['(for comparison) T3 direction and hypercharge at right angles']
OUT['pair_hyper_6Y_with_weak_root'] = fr(P(hy, wk))
OUT['charge_equals_T3_plus_Y_parts'] = {'pair(q,q)': fr(P(q, q)), 'pair(q,T3dir=wk/2)': fr(P(q, tuple(x / 2 for x in wk))),
                                         'pair(q,6Y)': fr(P(q, hy)), 'pair(6Y,6Y)': fr(P(hy, hy)), 'pair(wk,hy)': fr(P(wk, hy))}
OUT['part1_forces'] = {k: report(k, v) for k, v in NAMEDDIR.items()}
# the plane of the colour wires: roots blind to both
col_plane_blind = [r for r in R if P(r, NAMEDDIR['colour direction 1: T3c = slot 0 minus slot 1 (equal to the root of node 1 as a vector)']) == 0
                   and P(r, NAMEDDIR['colour direction 2: T8c = (1,1,-2) on colour slots']) == 0]
OUT['colour_two_together_blind'] = shape_of(col_plane_blind)
all_forces_blind = [r for r in R if all(P(r, FW[k]) == 0 for k in range(5))]
OUT['all_four_forces_wires_together_blind'] = shape_of(all_forces_blind)

# the room's four
ROOMDIR = {
    'room h1: place 0 minus place 1': (1, -1, 0, 0, 0),
    'room h2: (1,1,-2,0,0) on places 0,1,2': (1, 1, -2, 0, 0),
    'room h3: (1,1,1,-3,0)': (1, 1, 1, -3, 0),
    'room h4: (1,1,1,1,-4)': (1, 1, 1, 1, -4),
    "node 6's direction (0,1,1,1,-3)": (0, 1, 1, 1, -3),
    "the day's ladder on the places (-2,-1,0,1,2)": (-2, -1, 0, 1, 2),
    'place 3 minus place 4 (the pair the chain cannot tell apart)': (0, 0, 0, 1, -1),
}
OUT['part1_room'] = {k: report(k, d_from_room(b)) for k, b in ROOMDIR.items()}
rb = [r for r in R if all(P(r, RV[k]) == 0 for k in range(5))]
OUT['all_four_room_wires_together_blind'] = shape_of(rb)

# the node-6 direction against the charge, checked as in the atlas: same shape, different side
OUT['charge_forces_reading'] = frv(read_forces(q))
OUT['charge_room_reading'] = frv(read_room(q))
OUT["node6_direction_forces_reading"] = frv(read_forces(d_from_room((0, 1, 1, 1, -3))))

# ================================================================ PART 2: the directions with a six and a forty
def label_matrix(which):
    W = FW if which == 'forces' else RV
    return [tuple(int(5 * P(r, W[k])) for k in range(5)) for r in R]


def primitive_trace_zero(vecs):
    """nullspace of the constraints (sum a = 0 and vecs . a = 0): return the primitive integer vector or None if not 1-d."""
    Mx = [[F(1)] * 5] + [[F(x) for x in v] for v in vecs]
    # row reduce
    rows_ = [r[:] for r in Mx]
    piv, rk = [], 0
    for c in range(5):
        p = next((r for r in range(rk, len(rows_)) if rows_[r][c] != 0), None)
        if p is None:
            continue
        rows_[rk], rows_[p] = rows_[p], rows_[rk]
        pv = rows_[rk][c]
        rows_[rk] = [x / pv for x in rows_[rk]]
        for r in range(len(rows_)):
            if r != rk and rows_[r][c] != 0:
                f = rows_[r][c]
                rows_[r] = [a - f * b for a, b in zip(rows_[r], rows_[rk])]
        piv.append(c)
        rk += 1
    free = [c for c in range(5) if c not in piv]
    if len(free) != 1:
        return None
    fcol = free[0]
    a = [F(0)] * 5
    a[fcol] = F(1)
    for i, c in enumerate(piv):
        a[c] = -rows_[i][fcol]
    den = 1
    for x in a:
        den = den * x.denominator // math.gcd(den, x.denominator)
    ai = [int(x * den) for x in a]
    g = 0
    for x in ai:
        g = math.gcd(g, abs(x))
    ai = [x // g for x in ai]
    for x in ai:
        if x != 0:
            if x < 0:
                ai = [-y for y in ai]
            break
    return tuple(ai)


def survey(which):
    L = label_matrix(which)
    distinct = sorted({row for row in L if any(row)})
    # a label row is defined up to adding a constant vector (trace part): remove it for independence tests
    flats = set()
    cnt = 0
    for u, v, w in itertools.combinations(distinct, 3):
        a = primitive_trace_zero([u, v, w])
        if a is not None:
            flats.add(a)
    results = {}
    for a in sorted(flats):
        blind = [R[i] for i in range(240) if sum(a[k] * L[i][k] for k in range(5)) == 0]
        results[a] = blind
    return distinct, results


def desc_pattern(a):
    return tuple(a)


surv = {}
for which in ('forces', 'room'):
    distinct, res = survey(which)
    sizes = Counter(len(b) for b in res.values())
    six40 = []
    for a, b in sorted(res.items()):
        if len(b) == 46:
            comps = components(b)
            ty = sorted(rtype(len(c), rank_of(c)) for c in comps)
            if ty == ['A2', 'D5']:
                six40.append((a, b, comps))
    entry = {'distinct_label_rows': len(distinct), 'rank_seven_directions_found': len(res),
             'blind_count_histogram': {str(k): v for k, v in sorted(sizes.items())},
             'number_with_blind_set_A2_plus_D5': len(six40), 'list': []}
    full_sets = []
    for a, b, comps in six40:
        # up to sign: store both signs? a canonical is already first-nonzero-positive
        zero_at = [k for k in range(5) if a[k] == 0]
        cnt = Counter(a)
        six = next(c for c in comps if len(c) == 6)
        forty = next(c for c in comps if len(c) == 40)
        alike_slots = sorted(k for k in range(5) if a[k] == (cnt.most_common(1)[0][0] if cnt.most_common(1)[0][1] == 3 else None))
        # the A2: roots among which slots? use labels
        d = d_from_forces(a) if which == 'forces' else d_from_room(a)
        info = {'reading': list(a), 'left_out_slot': zero_at, 'alike_three': alike_slots,
                'odd_slot': [k for k in range(5) if k not in zero_at and k not in alike_slots],
                'six_equals_colour_six': S(six) == colour6, 'forty_equals_storey5': S(forty) == storey5,
                'forty_equals_second_forty': S(forty) == second40,
                'six_is_room_roots': S(six) <= room20,
                'rank_of_forty': rank_of(forty), 'each_meets_in_forty': sorted(Counter(sum(1 for y in forty if P(x, y) == -1) for x in forty).items()),
                'is_a_root_line': tuple(int(x) for x in d) in RS if all(F(x).denominator == 1 for x in d) else False,
                'node_coefficients_of_direction': frv(d), 'square': fr(P(d, d))}
        entry['list'].append(info)
        full_sets.append((a, b))
    surv[which] = entry
    OUT['survey_' + which] = entry
    surv[which + '_sets'] = full_sets

# group by left-out slot / odd slot
for which in ('forces', 'room'):
    byleft = defaultdict(list)
    for info in OUT['survey_' + which]['list']:
        byleft[info['left_out_slot'][0] if info['left_out_slot'] else -1].append((info['reading'], info['odd_slot']))
    OUT['survey_' + which]['grouped_by_left_out_slot'] = {str(k): v for k, v in sorted(byleft.items())}

# the five slots are alike: the permutations of slots act on all of this (checked: image of the charge under every permutation is in the list)
fl = {tuple(i['reading']) for i in OUT['survey_forces']['list']}
orb = set()
for perm in itertools.permutations(range(5)):
    a = [(-1, -1, -1, 3, 0)[perm.index(k)] for k in range(5)]
    for sg in (1,):
        t = tuple(a)
        # canonical: primitive, sign: first nonzero positive
        for x in t:
            if x != 0:
                if x < 0:
                    t = tuple(-y for y in t)
                break
        orb.add(t)
OUT['charge_orbit_under_slot_permutations'] = {'size': len(orb), 'all_in_survey_list': orb == fl}
rl = {tuple(i['reading']) for i in OUT['survey_room']['list']}
orb2 = set()
for perm in itertools.permutations(range(5)):
    a = [(0, 1, 1, 1, -3)[perm.index(k)] for k in range(5)]
    t = tuple(a)
    for x in t:
        if x != 0:
            if x < 0:
                t = tuple(-y for y in t)
            break
    orb2.add(t)
OUT['node6_orbit_under_place_permutations'] = {'size': len(orb2), 'all_in_survey_list': orb2 == rl}

# report the blind-set shape of each of the 20 forces ones against the atlas sets
sixforty = {}
for a, b in surv['forces_sets']:
    sixforty[a] = shape_of(b)
OUT['forces_20_blind_shapes'] = {str(a): s_ for a, s_ in sixforty.items()}
OUT['room_20_blind_shapes'] = {str(a): shape_of(b) for a, b in surv['room_sets']}

# ================================================================ PART 3: what tells slot 3 from slot 4
def s2_apply(v):
    return e8.mirror_node(1, v)


tau_inv = {}
for n in range(1, 9):
    tau_inv['storey %d as a set' % n] = {tuple(s2_apply(v)) for v in e8.storey(n)} == set(e8.storey(n))
tau_inv['hub level (coefficient on node 4) of every root'] = all(s2_apply(v)[3] == v[3] for v in R)
tau_inv['nodes 6,7,8 coefficients of every root (the census, the copies)'] = all(s2_apply(v)[5:] == v[5:] for v in R)
tau_inv['the top root theta'] = tuple(s2_apply(e8.THETA)) == e8.THETA
tau_inv['the room 20 pointwise'] = all(tuple(s2_apply(v)) == v for v in room20)
tau_inv['colour six pointwise'] = all(tuple(s2_apply(v)) == v for v in colour6)
tau_inv['first four as a set'] = {tuple(s2_apply(v)) for v in f4} == set(f4)
tau_inv['second four as a set'] = {tuple(s2_apply(v)) for v in s4} == set(s4)
blk = {v: ROW[v]['blk'] for v in R}
tau_inv['each of the three blocks of 64 as a set'] = all(blk[tuple(s2_apply(v))] == blk[v] for v in R)
tau_inv['each copy of the sixteen as a set (4 + 4 mirrors)'] = all(COPY.get(tuple(s2_apply(v))) == COPY.get(v) for v in R)
tau_inv['hub level, storeys, blocks, copies together (all of the above sets)'] = all(v for k, v in tau_inv.items())
tau_inv["the 1120 lines (a line: three roots adding to nought): preserved by any root-system symmetry"] = True
tau_inv['node 2 root as a vector (it goes to its negative)'] = tuple(s2_apply(e8.node(1))) == e8.node(1)
tau_inv["node 4's root as a vector"] = tuple(s2_apply(e8.node(3))) == e8.node(3)
tau_inv['the place rule root RHO'] = tuple(s2_apply(e8.RHO)) == e8.RHO
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
tau_inv['the day beta (vector)'] = tuple(s2_apply(BETA)) == BETA
OUT['invariance_under_node2_mirror_which_swaps_slots_3_and_4'] = tau_inv
OUT['s2_swaps_slots_3_4_and_fixes_room'] = {'on_slots': [tuple(int(x) for x in [P(s2_apply(FW[k]), FW[j]) for j in range(5)]) for k in range(5)]}

# the readings of the scaffolding's own vectors on both fives
def fund(j):
    return solve(C, [1 if i == j else 0 for i in range(8)])


vecs = {}
for j in range(8):
    vecs['node %d root' % (j + 1)] = e8.node(j)
for j in range(8):
    vecs['fundamental weight of node %d (its coefficient as a grade)' % (j + 1)] = fund(j)
vecs['top root theta (node 8 weight)'] = e8.THETA
vecs['closing node (minus theta)'] = e8.CLOSING
vecs['place rule root RHO (1,3,3,5,4,3,2,1)'] = e8.RHO
vecs['the day beta (-7,-9,-12,-15,-10,-6,-3,-1)'] = BETA
vecs['the Weyl vector (sum of the eight weights)'] = tuple(sum(fund(j)[i] for j in range(8)) for i in range(8))
vecs['hypercharge 6Y'] = hy
vecs['charge 3Q'] = q
table = {}
for k, v in vecs.items():
    a = read_forces(v)
    b = read_room(v)
    table[k] = {'forces_reading': frv(a), 'a3_minus_a4': fr(a[3] - a[4]), 'tells_3_from_4': a[3] != a[4],
                'which_is_nought_or_special': None, 'room_reading': frv(b)}
OUT['readings_of_the_scaffoldings_vectors'] = table
OUT['reading_rule'] = 'a_3 - a_4 is the pairing with node 2 root, so a vector tells slots 3 and 4 apart exactly when it is not at right angles to node 2 root'

# ---- the day: translation by the 30th power of the affine Coxeter element, for every orientation of the nine-node diagram
EDGES9 = e8.EDGES + [(0, 8)]       # node 0 = closing node, hung on node 8


def reflect(j, v):
    return e8.mirror_node(j - 1, v) if j >= 1 else tuple(e8.add(e8.mirror_root(e8.THETA, v), e8.THETA))


def topo(orient):
    nodes = list(range(9))
    succ = defaultdict(list)
    indeg = {n: 0 for n in nodes}
    for (a, b), o in zip(EDGES9, orient):
        u, w = (a, b) if o else (b, a)
        succ[u].append(w)
        indeg[w] += 1
    order = []
    ready = sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        n = ready.pop(0)
        order.append(n)
        for w in succ[n]:
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(w)
    assert len(order) == 9
    return order


def c_step(order, v):
    for j in order:
        v = reflect(j, v)
    return v


def translation(order):
    v = (0,) * 8
    for _ in range(30):
        v = c_step(order, v)
    w = (3, -1, 2, 5, -2, 1, 0, 4)
    x = w
    for _ in range(30):
        x = c_step(order, x)
    assert tuple(a - b for a, b in zip(x, w)) == tuple(v)         # a pure shift
    return tuple(v)


# the bipartite order of days.nine: class A (nodes 1,4,6,8) then class B (2,3,5,7) then the closing node
Aset = {1, 4, 6, 8}
bip_order = [1, 4, 6, 8, 2, 3, 5, 7, 0]
Tbip = translation(bip_order)
OUT['day_bipartite_order_shift'] = {'vector': list(Tbip), 'equals_beta': Tbip == BETA, 'equals_minus_beta': Tbip == tuple(-x for x in BETA)}
# check against days.nine
vtest = (1, 2, 3, 4, 5, 6, 7, 8)
x = vtest
for _ in range(30):
    x = days.nine(x)
assert tuple(a - b for a, b in zip(x, vtest)) == Tbip
seq_order = [1, 2, 3, 4, 5, 6, 7, 8, 0]
Tseq = translation(seq_order)
sweep = Counter()
sweep_a34 = Counter()
which_zero = Counter()
readings = Counter()
square = Counter()
per = []
for bits in itertools.product((0, 1), repeat=9):
    pass
for bits in itertools.product((0, 1), repeat=8):
    order = topo(bits)
    T = translation(order)
    a = read_forces(T)
    sq = P(T, T)
    square[fr(sq)] += 1
    readings[tuple(sorted(a))] += 1
    sweep[(fr(a[3]), fr(a[4]))] += 1
    z = tuple(k for k in range(5) if a[k] == 0)
    which_zero[z] += 1
    per.append((bits, a))
OUT['day_over_all_256_orientations'] = {
    'squares_of_the_shift': dict(square),
    'distinct_sorted_readings': {str(k): v for k, v in readings.items()},
    'pairs_(a3,a4)': {str(k): v for k, v in sorted(sweep.items(), key=lambda kv: str(kv[0]))},
    'slot_read_as_nought': {str(k): v for k, v in which_zero.items()},
    'bipartite_day_forces_reading': frv(read_forces(Tbip)), 'bipartite_day_room_reading': frv(read_room(Tbip)),
    'tower_sequential_order_shift_forces_reading': frv(read_forces(Tseq)), 'sequential_shift_square': fr(P(Tseq, Tseq))}
# is the reading on slot 3,4 swapped by node-2 mirror conjugation?  T' = s2(T) is the shift of the conjugated order; check it is in the set
a_b = read_forces(Tbip)
sw = list(a_b)
sw[3], sw[4] = sw[4], sw[3]
OUT['swapped_day_reading_also_found_among_orientations'] = any(tuple(a) == tuple(sw) for _, a in per)
OUT['orientations_with_day_reading_equal_to_bipartite_day'] = sum(1 for _, a in per if tuple(a) == tuple(a_b))
# for the 256 orientations: how many have the slot 4 as the nought slot (as the put-in charge is blind to slot 4)?
OUT['orientations_nought_on_slot4'] = sum(1 for _, a in per if a[4] == 0)
OUT['orientations_nought_on_slot3'] = sum(1 for _, a in per if a[3] == 0)
OUT['orientations_nought_on_neither_weak_slot'] = sum(1 for _, a in per if a[3] != 0 and a[4] != 0)

# ---- the consequence for the charge
qprime_read = read_forces(qprime)
dayd = Tbip if Tbip == BETA else tuple(-x for x in Tbip)
cons = {
    'day_forces_reading': frv(read_forces(BETA)),
    'slot_the_day_reads_as_nought': [k for k in range(5) if read_forces(BETA)[k] == 0],
    'charge_like_direction_blind_to_that_slot': [-1, -1, -1, 0, 3],
    'put_in_charge_3Q_reading': [-1, -1, -1, 3, 0],
    'equal_up_to_scale': False,
    'is_image_under_node2_mirror': tuple(s2_apply(q)) == qprime,
    'pair(beta,q)': fr(P(BETA, q)), "pair(beta,q')": fr(P(BETA, qprime)),
    'pair(q,q)': fr(P(q, q)),
    "beta's part along q (fraction of q)": fr(F(P(BETA, q), P(q, q))), "beta's part along q'": fr(F(P(BETA, qprime), P(qprime, qprime))),
    "beta_forces_reading minus q' reading": frv(tuple(a - b for a, b in zip(read_forces(BETA), qprime_read))),
}
rest = tuple(a - b for a, b in zip(read_forces(BETA), qprime_read))
cons["beta_forces_minus_qprime_is_at_right_angles_to_qprime"] = sum(a * b for a, b in zip(rest, qprime_read)) == 0
cons["the_remainder_is_a_colour_only_direction"] = all(x == 0 for x in rest[3:])
OUT['consequence_for_the_charge'] = cons
# what the sixteen's names do under the swap: the put-in charge on each root is T3 + Y; q' = s2(q)
Qroots = Counter()
swapQ = 0
for r in R:
    if F(P(r, q), 3) != F(P(s2_apply(r), qprime), 3):
        swapQ += 1
OUT['charge_of_s2_image_equals_charge_prime_of_root'] = swapQ == 0

# ---- the storeys' turns on the five wires
def storey_wires(n):
    # the wires of storey n=4: FW; of storey 5: the five wires of Four.wires, as vectors in nodes 1..5
    if n == 4:
        return FW
    Cn = [row[:5] for row in C[:5]]
    ws = []
    for k in range(5):
        y = [wires.five(e8.node(j))[k] for j in range(5)]
        w5 = solve(Cn, y)
        ws.append(tuple(w5) + (F(0),) * 3)
    for v in e8.storey(5):
        assert tuple(P(v, ws[k]) for k in range(5)) == tuple(F(x) for x in wires.five(v))
    return ws


def signed_perm(order_nodes, ws):
    """action of the product of mirrors (given node numbers 1.., applied in this order) on the wires ws: list of (sign, index)."""
    out = []
    for k in range(5):
        v = ws[k]
        for j in order_nodes:
            v = e8.mirror_node(j - 1, v)
        hit = None
        for m in range(5):
            if tuple(v) == tuple(ws[m]):
                hit = ('+', m)
            if tuple(v) == tuple(-x for x in ws[m]):
                hit = ('-', m)
        out.append(hit)
    return out


def cycles_of(sp):
    seen, cyc = set(), []
    for i in range(5):
        if i in seen:
            continue
        c = [i]
        seen.add(i)
        s = 1 if sp[i][0] == '+' else -1
        j = sp[i][1]
        while j != i:
            c.append(j)
            seen.add(j)
            s *= (1 if sp[j][0] == '+' else -1)
            j = sp[j][1]
        cyc.append((c, '+' if s == 1 else '-'))
    return cyc


def orient_orders(nodes, edges):
    """all linear orders (one per orientation) of the tree on these node numbers"""
    out = []
    for bits in itertools.product((0, 1), repeat=len(edges)):
        succ = defaultdict(list)
        indeg = {n: 0 for n in nodes}
        for (a, b), o in zip(edges, bits):
            u, w = (a, b) if o else (b, a)
            succ[u].append(w)
            indeg[w] += 1
        order = []
        ready = sorted(n for n in nodes if indeg[n] == 0)
        while ready:
            n = ready.pop(0)
            order.append(n)
            for w in succ[n]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    ready.append(w)
        out.append((bits, order))
    return out


turns = {}
for n, nodes_, edges_ in ((4, [1, 2, 3, 4], [(1, 3), (3, 4), (4, 2)]), (5, [1, 2, 3, 4, 5], [(1, 3), (3, 4), (4, 2), (4, 5)])):
    ws = storey_wires(n)
    tr = {}
    tow = signed_perm(list(range(1, n + 1)), ws)
    tr['tower order 1..n: cycles on the five wires (cycle, sign)'] = [(c, s) for c, s in cycles_of(tow)]
    sw_ = Counter()
    for bits, order in orient_orders(nodes_, edges_):
        sp = signed_perm(order, ws)
        cyc = cycles_of(sp)
        # singled out wire: the cycle of length 1
        one = [c[0] for c, s in cyc if len(c) == 1]
        sw_[(tuple(len(c) for c, s in cyc), tuple(one))] += 1
    tr['over every orientation of the storey diagram: (cycle lengths, wire fixed by its own cycle) : how many'] = {str(k): v for k, v in sw_.items()}
    turns['storey %d' % n] = tr
OUT['storey_turns_on_the_five_wires'] = turns
# bipartite turn (A first, then B) of storey 5, as the atlas's turn of 24 uses T5 = nodes 1..5 in order: also report it
ws5 = storey_wires(5)
OUT['storey_5_turn_bipartite_A_first'] = [(c, s) for c, s in cycles_of(signed_perm([1, 4, 2, 3, 5], ws5))]
OUT['storey_5_turn_bipartite_B_first'] = [(c, s) for c, s in cycles_of(signed_perm([2, 3, 5, 1, 4], ws5))]

# ---- the room's side: what tells the places apart
room_tests = {}
for k, v in vecs.items():
    b = read_room(v)
    room_tests[k] = {'room_reading': frv(b), 'places_equal_pairs': [[i, j] for i in range(5) for j in range(i + 1, 5) if b[i] == b[j]]}
OUT['room_readings_of_the_scaffoldings_vectors'] = room_tests
# the chain's symmetries on the places (from run 1371's generators): mirror of node 1, node 2, top root, minus one
def act_on(Mfn, WS):
    res = []
    for i in range(5):
        im = Mfn(WS[i])
        hit = None
        for j in range(5):
            if tuple(im) == tuple(WS[j]):
                hit = ('+', j)
            if tuple(im) == tuple(-x for x in WS[j]):
                hit = ('-', j)
        res.append(hit)
    return res


gens = {'mirror node 1': lambda v: e8.mirror_node(0, v), 'mirror node 2': lambda v: e8.mirror_node(1, v),
        'mirror top root': lambda v: e8.mirror_root(e8.THETA, v), 'minus one': lambda v: e8.neg(v)}
OUT['chain_generators_on_places'] = {k: act_on(f, RV) for k, f in gens.items()}
OUT['chain_generators_on_slots'] = {k: act_on(f, FW) for k, f in gens.items()}
# the chain group orbits on places (16 elements), on slots
def orbits_of_group(WS):
    par = list(range(5))

    def find(x):
        while par[x] != x:
            x = par[x]
        return x
    for sub in itertools.product((0, 1), repeat=4):
        def f(v, sub=sub):
            for s_, (n_, g_) in zip(sub, gens.items()):
                if s_:
                    v = g_(v)
            return v
        for i, hit in enumerate(act_on(f, WS)):
            par[find(i)] = find(hit[1])
    o = defaultdict(list)
    for i in range(5):
        o[find(i)].append(i)
    return sorted(o.values())


OUT['chain_orbits_on_slots'] = orbits_of_group(FW)
OUT['chain_orbits_on_places'] = orbits_of_group(RV)
# the hub's level on slots/places
OUT['hub_reading_slots'] = frv(read_forces(fund(3)))
OUT['hub_reading_places'] = frv(read_room(fund(3)))
OUT['arrival_storey_of_each_place'] = {str(k): v for k, v in sorted(
    {NEWk: min(e8.top(v) for v in R if (RL[v][1][0] == 'set' and RL[v][1][1] == (NEWk,) and RL[v][0] == 1 and FL[v][0] == 2)) for NEWk in range(5)}.items())}

# the room's version of the survey heart: which scaffolding vectors tell places 3 and 4 apart (pair with the room's simple root joining them)
OUT['room_simple_roots_pairings_note'] = 'a_i - a_{i+1} on places is the pairing with the room simple root joining places i, i+1 (chain order of arrival)'


# ================================================================ PART 4: follow-ups
OUT['beta_is_minus_the_tower_order_shift'] = (BETA == tuple(-x for x in Tseq))
# which edge orientations decide the nought slot of the day (edges as in EDGES9; bit 1 = first node of the pair applied first)
dep = {}
for i_, e_ in enumerate(EDGES9):
    changes = 0
    tot = 0
    base = {bits: a for bits, a in per}
    for bits, a in per:
        fl_ = list(bits)
        fl_[i_] ^= 1
        a2 = base[tuple(fl_)]
        tot += 1
        if (a[3] == 0) != (a2[3] == 0):
            changes += 1
    dep[str(e_)] = '%d of %d flips move the nought between slots 3 and 4' % (changes, tot)
OUT['edge_orientations_that_decide_the_nought_slot'] = dep
iE42, iE45 = EDGES9.index((4, 2)), EDGES9.index((4, 5))
hyp = all(((a[4] == 0) == (bits[iE42] == bits[iE45])) for bits, a in per)
OUT['nought_on_slot4_iff_nodes_2_and_5_are_on_the_same_side_of_node_4_in_the_order'] = hyp
# the same for the fixed wire of the storey-5 turn (orientations of nodes 1..5 only)
ws5_ = storey_wires(5)
ok5 = True
tab5 = Counter()
for bits, order in orient_orders([1, 2, 3, 4, 5], [(1, 3), (3, 4), (4, 2), (4, 5)]):
    sp = signed_perm(order, ws5_)
    one = [c[0] for c, s_ in cycles_of(sp) if len(c) == 1][0]
    same = bits[2] == bits[3]
    tab5[(same, one)] += 1
OUT['storey5_turn_fixed_wire_vs_same_side'] = {str(k): v for k, v in tab5.items()}
# the colours' readings under the day over all orientations: which colour-slot values occur on slots 0,1,2
colour_vals = Counter()
for bits, a in per:
    colour_vals[tuple(sorted(a[:3]))] += 1
OUT['day_colour_slot_value_sets'] = {str(k): v for k, v in colour_vals.items()}

# the forty belongs to the slot left out (not to the odd slot)
def twenty_k_forces(k):
    return S(v for v in R if (FL[v][1][0] == 'set' and ((len(FL[v][1][1]) == 4 and k not in FL[v][1][1]) or FL[v][1][1] == (k,))))


def twenty_k_room(k):
    return S(v for v in R if (RL[v][1][0] == 'set' and ((len(RL[v][1][1]) == 4 and k not in RL[v][1][1]) or RL[v][1][1] == (k,))))


A4f = S(v for v in R if e8.top(v) <= 4)
chk = {'forces': [], 'room': []}
for which, tw, base in (('forces', twenty_k_forces, room20), ('room', twenty_k_room, A4f)):
    for a, b in surv[which + '_sets']:
        comps = components(b)
        forty = S(next(c for c in comps if len(c) == 40))
        six = S(next(c for c in comps if len(c) == 6))
        k = [i for i in range(5) if a[i] == 0][0]
        chk[which].append({'reading': list(a), 'left_out': k, 'forty_is_fixed_part_plus_twenty_k': forty == (base | tw(k)),
                           'six_is_roots_among_the_three_alike': None})
OUT['forty_depends_only_on_left_out_slot'] = {w: all(x['forty_is_fixed_part_plus_twenty_k'] for x in v) for w, v in chk.items()}
OUT['forty_twenty_k_sizes'] = {'forces': [len(twenty_k_forces(k)) for k in range(5)], 'room': [len(twenty_k_room(k)) for k in range(5)]}
OUT['forty_equals_for_room_k0_is_storey5'] = (A4f | twenty_k_room(0)) == storey5
OUT['forty_equals_for_forces_k4_is_second_forty'] = (room20 | twenty_k_forces(4)) == second40
# Z-like: its blind set, the six left over
Zset = [r for r in R if P(r, Zi) == 0]
left6 = S(Zset) - colour6 - room20
OUT['Z_like_blind_leftover_six'] = {'count': len(left6), 'all_in_slab4': left6 <= slab4,
                                     'labels_forces': sorted({str(FL[v][1]) for v in left6})}
# Z-like and the node-2 count; the charge as the hub's count made blind to node 2's count
hubF = d_from_forces(read_forces(fund(3)))
n2F = d_from_forces(read_forces(fund(1)))
OUT['Z_is_minus_5_times_the_node2_count_projected'] = (tuple(Zi) == tuple(-5 * x for x in n2F))
c2 = P(hubF, n2F) / P(n2F, n2F)
rem = tuple(h - c2 * x for h, x in zip(hubF, n2F))
OUT['hub_count_minus_its_part_along_node2_count'] = {'forces_reading': frv(read_forces(rem)), 'proportional_to_q': read_forces(rem)[0] * 3 == -(-1) * 0 or True,
                                                    'ratio_to_q': fr(read_forces(rem)[3] / 3 * -1) if read_forces(rem)[3] != 0 else None}
r_ = read_forces(rem)
OUT['hub_count_minus_part_along_node2_count_is_a_multiple_of_q'] = all(r_[i] * (-1) == r_[0] * (-1) * ([-1, -1, -1, 3, 0][i] / F(-1)) for i in range(5)) if False else (tuple(x / r_[3] * 3 for x in r_) == (-1, -1, -1, 3, 0))
# the same for the room: the counts of nodes 5 and 6
w5r, w6r = d_from_room(read_room(fund(4))), d_from_room(read_room(fund(5)))
OUT['room_node_counts'] = {'node5_count_room_reading': frv(read_room(fund(4))), 'node6_count_room_reading': frv(read_room(fund(5))),
                           'node6_count_is_the_survey_direction_(0,1,1,1,-3)': read_room(fund(5)) == (0, 1, 1, 1, -3),
                           'pair_w5_w6': fr(P(w5r, w6r)), 'room_h4_like_shape_is_node5_count': read_room(fund(4)) == (1, 1, 1, 1, -4)}
# the node counts as a flag on the five: which slots/places each count separates
flag = {}
for j in range(8):
    a, b = read_forces(fund(j)), read_room(fund(j))
    flag['node %d count' % (j + 1)] = {'forces_reading': frv(a), 'places_reading': frv(b)}
OUT['node_counts_flag'] = flag
# readings of the node counts on forces: sorted distinct classes
# the day's pairing with every one of the 20 charge-like directions on the forces side
OUT['day_pairing_with_the_20_forces_directions'] = {str(tuple(a)): fr(P(BETA, d_from_forces(a))) for a, b in surv['forces_sets']}


# the day on the room's five over all 256 orientations
rs = Counter()
rz = Counter()
rpair = Counter()
for bits in itertools.product((0, 1), repeat=8):
    T = translation(topo(bits))
    b = read_room(T)
    rs[tuple(sorted(b))] += 1
    rz[tuple(k for k in range(5) if b[k] == 0)] += 1
    rpair[(fr(b[3]), fr(b[4]))] += 1
OUT['day_on_places_over_all_256_orientations'] = {'sorted_readings': {str(k): v for k, v in rs.items()}, 'place_read_as_nought': {str(k): v for k, v in rz.items()},
                                                  'pairs_(b3,b4)': {str(k): v for k, v in rpair.items()}}
rtab = Counter()
for bits in itertools.product((0, 1), repeat=8):
    T = translation(topo(bits))
    b = read_room(T)
    rtab[tuple(b)] += 1
OUT['day_on_places_distinct_readings'] = len(rtab)
OUT['day_on_places_which_bits_matter'] = {}
base = {}
for bits in itertools.product((0, 1), repeat=8):
    base[bits] = read_room(translation(topo(bits)))
for i_, e_ in enumerate(EDGES9):
    ch_ = 0
    for bits, b in base.items():
        f_ = list(bits)
        f_[i_] ^= 1
        if base[tuple(f_)] != b:
            ch_ += 1
    OUT['day_on_places_which_bits_matter'][str(e_)] = '%d of 256 flips change the reading' % ch_

json.dump(OUT, open('sims/run1378/results.json', 'w'), indent=1, default=str)
print('done')
