"""run1377: neutrino conjugates and the charge's direction as connectors. Exact. Run from repo root:
   .venv/bin/python sims/run1377/run.py   (writes sims/run1377/results.json)
PUT IN: the labels of tower/standard_model.py (copies, members, room, charge reading A). No Lean; no measurements."""
import json, sys
from fractions import Fraction as F
from collections import Counter, defaultdict
import sympy
sys.path.insert(0, '.')
from tower import e8, stack, wires, charges, standard_model as SM

R = e8.ROOTS; P = e8.pair; IDX = e8.INDEX; RS = set(R)
M = SM.build()
rows = M['rows']; LAB = SM.LAB; POC = M['place_of_copy']; COPY = M['COPY']
neg = e8.neg; add = e8.add; sub = e8.sub
OUT = {}

def label(v):
    r = rows[IDX[v]]; g = r['g']; cp = r['cp']
    if g == 'matter':
        t = tuple(cp)
        if t in LAB:
            return '%s%s[c%d]' % (r['mem'], ('(' + r['col'].split()[0] + ')') if r['col'] else '', POC[t])
        return '~%s%s[c%d]' % (r['mem'], ('(' + r['col'].split()[0] + ')') if r['col'] else '', POC[tuple(-x for x in t)])
    if g == 'carriers':
        if r['mult'].startswith('(8') or r['mp'].startswith('colour') and 'octet' in r['mp'] or r['c'] != [0, 0]:
            return 'colour-carrier'
        return 'weak-carrier(%s)' % ('+' if r['w2'] > 0 else '-')
    if g == 'nocharge':
        t = M['ones'].get(tuple(v[5:8]))
        return 'copy-carrier[c%d->c%d]' % (POC[t[0]], POC[t[1]]) if t else 'room-other'
    if g == 'weakpair':
        return 'Higgs-shaped(%s,Q=%s)' % ('+' if r['Y'][0] != '-' else '-', r['Q'])
    return g

def is_neu(v, name):
    r = rows[IDX[v]]; return r['mem'] == name and r['g'] == 'matter'

neu = {}; neuc = {}
for k, t in enumerate(LAB + [tuple(-x for x in t) for t in LAB]):
    for v in R:
        r = rows[IDX[v]]
        if r['g'] == 'matter' and tuple(r['cp']) == t:
            # for mirror copies the member name is that of the negative root
            if r['mem'] == 'nu': neu[t] = v
            if r['mem'] == 'nu^c': neuc[t] = v
assert len(neu) == 8 and len(neuc) == 8
# lines
byneg = defaultdict(list)
for a in R:
    for b in R:
        c = neg(add(a, b))
        if c in RS and IDX[b] < IDX[c]:
            byneg[a].append((b, c))   # unordered pair {b,c} with a+b+c=0
assert all(len(byneg[a]) == 28 for a in R)
def lines_of(v):
    cnt = Counter(); full = []
    for b, c in byneg[v]:
        k = tuple(sorted([label(b), label(c)]))
        cnt[k] += 1
    return {'%s + %s' % k: n for k, n in sorted(cnt.items())}
def place(t): return POC.get(t, 'mirror of %s' % POC.get(tuple(-x for x in t)))
A1 = {}
for t in LAB + [tuple(-x for x in t) for t in LAB]:
    nn, nc = neu[t], neuc[t]
    ent = {'copy': str(t), 'room_place_of_copy': (POC[t] if t in POC else 'mirror of place %d' % POC[tuple(-x for x in t)]),
           'nu': {'index': IDX[nn], 'root': list(nn), 'forces_address': rows[IDX[nn]]['fl'], 'room_address': rows[IDX[nn]]['rl'], 'lines': lines_of(nn)},
           'nu_c': {'index': IDX[nc], 'root': list(nc), 'forces_address': rows[IDX[nc]]['fl'], 'room_address': rows[IDX[nc]]['rl'], 'lines': lines_of(nc)}}
    # conjugate against each member of its copy
    mem = [v for v in R if COPY.get(v) == t]
    rel = []
    for m in mem:
        d1, d2 = sub(m, nc), add(m, nc)
        rel.append({'member': label(m), 'minus': (label(d1) if d1 in RS else None), 'plus': (label(d2) if d2 in RS else None)})
    ent['nu_c_with_members'] = rel
    ent['members_minus_nuc_root'] = sum(1 for x in rel if x['minus']); ent['members_plus_nuc_root'] = sum(1 for x in rel if x['plus'])
    # neutrino as carrying a member
    rel2 = []
    for m in mem:
        d1, d2 = sub(m, nn), add(m, nn)
        rel2.append({'member': label(m), 'minus': (label(d1) if d1 in RS else None), 'plus': (label(d2) if d2 in RS else None)})
    ent['nu_with_members'] = rel2
    A1[str(t)] = ent
OUT['A1'] = A1
# the room's root from place 0 to place k: is the conjugate of copy k, and what the leftover ten are
slab5 = [v for v in R if rows[IDX[v]]['g'] == 'slab5']
OUT['A1_slab5_count'] = len(slab5)
sl5 = {}
for t in LAB:
    nc = neuc[t]
    sl5[str(t)] = {'slab5_plus_nuc_in_copy': sum(1 for s in slab5 if add(s, nc) in RS and COPY.get(add(s, nc)) == t),
                   'slab5_minus_nuc_in_copy': sum(1 for s in slab5 if sub(s, nc) in RS and COPY.get(sub(s, nc)) == t),
                   'copy_members_reached_by_plus_from_slab5': len({add(s, nc) for s in slab5 if add(s, nc) in RS and COPY.get(add(s, nc)) == t}),
                   'copy_members_reached_by_minus_from_slab5': len({sub(s, nc) for s in slab5 if sub(s, nc) in RS and COPY.get(sub(s, nc)) == t}),
                   'copy_members_reached_by_plus_from_anything': len({add(s, nc) for s in R if add(s, nc) in RS and COPY.get(add(s, nc)) == t}),
                   'copy_members_reached_by_minus_from_anything': len({sub(s, nc) for s in R if sub(s, nc) in RS and COPY.get(sub(s, nc)) == t}),
                   'copy_member_images_by_plus_from_outside_copy_kinds': dict(Counter(rows[IDX[s]]['g'] for s in R if add(s, nc) in RS and COPY.get(add(s, nc)) == t and COPY.get(s) != t)),
                   'copy_member_images_by_minus_from_outside_copy_kinds': dict(Counter(rows[IDX[s]]['g'] for s in R if sub(s, nc) in RS and COPY.get(sub(s, nc)) == t and COPY.get(s) != t))}
OUT['A1_slab5_leftover'] = sl5

# ---- A2: graphs
def comps(S, quotient=False):
    S = set(S)
    parent = list(range(240))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for a in R:
        for s in S:
            b = add(a, s)
            if b in RS:
                parent[f(IDX[a])] = f(IDX[b])
    if quotient:
        for a in R: parent[f(IDX[a])] = f(IDX[neg(a)]) if False else parent[f(IDX[a])]
    groups = defaultdict(list)
    for a in R: groups[f(IDX[a])].append(a)
    return list(groups.values())
def comps120(S):
    S = set(S); parent = list(range(240))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for a in R:
        parent[f(IDX[a])] = f(IDX[neg(a)])
        for s in S:
            b = add(a, s)
            if b in RS: parent[f(IDX[a])] = f(IDX[b])
    groups = defaultdict(list)
    for a in R: groups[f(IDX[a])].append(a)
    return list(groups.values())
def describe(cs):
    cs = sorted(cs, key=lambda c: -len(c))
    sizes = Counter(len(c) for c in cs)
    kinds = []
    for c in cs:
        kinds.append({'size': len(c), 'kinds': dict(Counter(rows[IDX[v]]['g'] + ('/in-copy' if rows[IDX[v]]['cp'] is not None else '') for v in c))})
    return {'pieces': len(cs), 'sizes': dict(sorted(sizes.items(), reverse=True)), 'detail_first_6': kinds[:6]}
Q3 = lambda v: charges.q3(v)
room = M['room']
sets = {}
sets['room20'] = set(room)
sets['nu_conjugates8'] = set(neuc.values())
sets['nu_conjugates_4_of_the_four_copies_only(+neg)'] = set(neuc[t] for t in LAB) | {neg(neuc[t]) for t in LAB}
sets['copy_carriers12'] = {v for v in room if rows[IDX[v]]['g'] == 'nocharge'}
col0 = lambda v: tuple(rows[IDX[v]]['c']) == (0, 0)
twenty = {v for v in R if Q3(v) == 0 and col0(v) and rows[IDX[v]]['w2'] != 0}
sets['twenty_chargeless_colourless_weak_half'] = twenty
sets['neutrinos8'] = set(neu.values())
sets['neutrinos8_and_conjugates8'] = set(neu.values()) | set(neuc.values())
chargeless = {v for v in R if Q3(v) == 0}
sets['chargeless46'] = chargeless
sets['room20_plus_twenty'] = set(room) | twenty
sets['all_240'] = set(R)
A2 = {}
for k, S in sets.items():
    A2[k] = {'connector_roots': len(S), 'graph_on_240': describe(comps(S)), 'graph_on_120_chi': describe(comps120(S))}
# greedy: fewest connectors for the fewest pieces, from candidate chargeless 46 and from the room
def greedy(cands, maxn=12):
    chosen = []; best = []
    cur = len(comps({}.keys()) if False else comps(set()))
    seq = [(0, cur)]
    cands = [c for c in cands if IDX[c] < IDX[neg(c)]]  # one of each pair
    for _ in range(maxn):
        bestc, bestn = None, cur
        for c in cands:
            if c in chosen: continue
            n = len(comps(set(chosen) | {c, neg(c)}))
            if n < bestn: bestc, bestn = c, n
        if bestc is None: break
        chosen.append(bestc); cur = bestn; seq.append((len(chosen), cur))
    return {'pairs_chosen': len(chosen), 'pieces_after_each': seq, 'chosen_labels': [label(c) for c in chosen]}
A2['greedy_from_room20'] = greedy(list(room))
A2['greedy_from_conjugates8'] = greedy(list(neuc.values()))
A2['greedy_from_chargeless46'] = greedy(list(chargeless), 12)
# is any one root alone joining nothing: roots not reached = singletons
for k in ['room20', 'nu_conjugates8', 'twenty_chargeless_colourless_weak_half', 'chargeless46']:
    cs = comps(sets[k])
    A2[k]['singletons_by_kind'] = dict(Counter(rows[IDX[c[0]]]['g'] for c in cs if len(c) == 1))
    A2[k]['reach_by_kind'] = {g: {'roots': sum(1 for v in R if rows[IDX[v]]['g'] == g), 'in_pieces_bigger_than_1': sum(1 for c in cs if len(c) > 1 for v in c if rows[IDX[v]]['g'] == g)} for g in sorted({rows[i]['g'] for i in range(240)})}

# lattice generated by each connector set: rank, index, and whether the pieces are exactly the cosets cut by the roots
from sympy.matrices.normalforms import hermite_normal_form
def lat_info(S):
    Mx = sympy.Matrix([list(v) for v in S]).T
    H = hermite_normal_form(Mx)            # columns: a basis of the lattice
    rank = H.shape[1]
    res = {'rank': rank}
    if rank == 8:
        res['index_in_E8'] = abs(H.det())
        Hi = H.inv()
        def key(v):
            x = Hi * sympy.Matrix(list(v))
            # coset: fractional parts of coordinates in the basis
            return tuple(sympy.Rational(c) - sympy.floor(c) for c in x)
        cl = defaultdict(list)
        for v in R: cl[key(v)].append(v)
        pieces = comps(S)
        P1 = {frozenset(c) for c in pieces}; P2 = {frozenset(c) for c in cl.values()}
        res['cosets_cut_by_roots_sizes'] = dict(sorted(Counter(len(c) for c in cl.values()).items(), reverse=True))
        res['pieces_equal_cosets'] = (P1 == P2)
    return res
for k in ['room20', 'twenty_chargeless_colourless_weak_half', 'neutrinos8_and_conjugates8', 'chargeless46', 'neutrinos8', 'copy_carriers12']:
    A2[k]['lattice'] = lat_info(sets[k])

def fibre_info(S):
    """pieces against the fibres of the projection of the 240 onto the complement of the span of the connectors"""
    Mx = sympy.Matrix([list(v) for v in S])
    Cm = sympy.Matrix(e8.CARTAN)
    # vectors n with pair(n, s) = 0 for all s in S: (Mx*C) n = 0
    ns = (Mx * Cm).nullspace()
    Nb = []
    for n in ns:
        den = sympy.ilcm(*[x.q for x in n]); Nb.append(tuple(int(x * den) for x in n))
    cl = defaultdict(list)
    for v in R: cl[tuple(P(v, n) for n in Nb)].append(v)
    P2 = {frozenset(c) for c in cl.values()}
    P1 = {frozenset(c) for c in comps(S)}
    inspan = [v for v in R if all(P(v, n) == 0 for n in Nb)]
    return {'rank_of_span': 8 - len(Nb), 'roots_in_the_span': len(inspan), 'fibre_sizes': dict(sorted(Counter(len(c) for c in cl.values()).items(), reverse=True)), 'pieces_equal_fibres': P1 == P2}
for k in ['room20', 'twenty_chargeless_colourless_weak_half', 'neutrinos8_and_conjugates8', 'chargeless46', 'neutrinos8', 'copy_carriers12']:
    A2[k]['fibres_of_projection_off_the_span'] = fibre_info(sets[k])
OUT['A2'] = A2

# ---- A3: the 46
ch46 = sorted(chargeless, key=lambda v: IDX[v])
OUT['A3'] = {'count': len(ch46),
    'by_kind': dict(Counter(rows[IDX[v]]['g'] for v in ch46)),
    'by_label': dict(sorted(Counter(label(v).split('[')[0] for v in ch46).items())),
    'room_20': 20,
    'no_charge_of_any_of_the_three_forces(room)': sum(1 for v in R if tuple(rows[IDX[v]]['c']) == (0, 0) and rows[IDX[v]]['w2'] == 0 and rows[IDX[v]]['Y'] == '0'),
    'charge_zero_but_some_other_charge': dict(Counter(('colour' if tuple(rows[IDX[v]]['c']) != (0, 0) else '') + ('weak' if rows[IDX[v]]['w2'] != 0 else '') + ('hyper' if rows[IDX[v]]['Y'] != '0' else '') for v in ch46)),
    'neutrino_roots_8_are_the_only_matter_with_charge_zero_and_colour_zero_and_weak_half': sorted({rows[IDX[v]]['mem'] for v in twenty if rows[IDX[v]]['g'] == 'matter'}),
    'twenty_by_kind': dict(Counter(rows[IDX[v]]['g'] for v in twenty)),
    'mirror_keeps_every_charge_check': None}
# mirror keeps every charge exactly when charge of root is 0: check for electric (q3), weak, hyper, colour
def keeps(r, fn): return all(fn(e8.mirror_root(r, v)) == fn(v) for v in R)
fns = {'q3': charges.q3, 'weak': charges.weak, 'hyper_A': charges.hyper_A, 'c1': lambda v: P(v, e8.node(0)), 'c3': lambda v: P(v, e8.node(2))}
OUT['A3']['roots_whose_mirror_keeps_each_charge'] = {k: sum(1 for r in R if keeps(r, f)) for k, f in fns.items()}
OUT['A3']['roots_whose_mirror_keeps_all_five'] = sum(1 for r in R if all(keeps(r, f) for f in fns.values()))
OUT['A3']['roots_whose_mirror_keeps_q3_equals_chargeless'] = {v for v in R if keeps(v, charges.q3)} == chargeless
OUT['A3']['neutrino_unique_property_search'] = {
   'roots_with_Q0_weak_half_colour0': len(twenty),
   'of_which_in_a_copy': sum(1 for v in twenty if rows[IDX[v]]['g'] == 'matter'),
   'of_which_Higgs_shaped': sum(1 for v in twenty if rows[IDX[v]]['g'] == 'weakpair')}
OUT['A3']['neutral_weakpair_member_pairs'] = 'each Higgs-shaped weak pair has one Q=0 and one Q=+-1 member: %s' % dict(Counter(rows[IDX[v]]['Q'] for v in R if rows[IDX[v]]['g'] == 'weakpair'))

# ---- B: directions
C = sympy.Matrix(e8.CARTAN); CI = C.inv()
def direction(fvec):
    d = CI * sympy.Matrix([sympy.Rational(x) for x in fvec])
    return tuple(sympy.Rational(x) for x in d)
def fvec_of(fn):
    return [F(fn(e8.node(j))) for j in range(8)]     # a linear form's value on the nodes... see below
# the forms act on node coefficients, so form(v) = sum fcoef_i v_i ; pairing(v,d)= sum v_i (C d)_i => C d = fcoef
fc = {'q3 (three times the charge)': (0, 3, 0, -4, 3, 0, 0, 0),
      '6 x hypercharge A': (0, 0, 0, -5, 6, 0, 0, 0),
      '2 x T3 (weak)': (0, 2, 0, -1, 0, 0, 0, 0),
      'colour1 (node 1 pairing)': tuple(int(x) for x in e8.CARTAN[0]),
      'colour3 (node 3 pairing)': tuple(int(x) for x in e8.CARTAN[2])}
# check against the charge functions
for v in R:
    assert sum(fc['q3 (three times the charge)'][i] * v[i] for i in range(8)) == charges.q3(v)
    assert F(sum(fc['6 x hypercharge A'][i] * v[i] for i in range(8)), 6) == charges.hyper_A(v)
    assert F(sum(fc['2 x T3 (weak)'][i] * v[i] for i in range(8)), 2) == charges.weak(v)
D = {k: direction(f) for k, f in fc.items()}
def pairq(a, b): return sum(sympy.Rational(a[i]) * sum(sympy.Rational(e8.CARTAN[i][j]) * sympy.Rational(b[j]) for j in range(8)) for i in range(8))
def is_int(d): return all(x.q == 1 for x in d)
B = {'directions': {}}
for k, d in D.items():
    B['directions'][k] = {'node_coordinates': [str(x) for x in d], 'in_lattice': is_int(d), 'length_squared': str(pairq(d, d)),
                          'is_a_root': is_int(d) and e8.is_root(tuple(int(x) for x in d)),
                          'wire_values': [str(x) for x in wires.to_wires(tuple(F(int(x.p), int(x.q)) for x in d))] }
dq = D['q3 (three times the charge)']
dq1 = tuple(x / 3 for x in dq)
B['charge_itself_direction(q3/3)'] = {'node_coordinates': [str(x) for x in dq1], 'in_lattice': is_int(dq1), 'length_squared': str(pairq(dq1, dq1))}
B['q3_content_gcd'] = int(sympy.gcd_list([int(x) for x in dq]))
B['q3_primitive_multiple'] = 'q3 = %s x a primitive vector of length^2 %s' % (B['q3_content_gcd'], pairq(tuple(x / B['q3_content_gcd'] for x in dq), tuple(x / B['q3_content_gcd'] for x in dq)))
# gram of T3, Y, Q directions
dT, dY, dQ6 = D['2 x T3 (weak)'], D['6 x hypercharge A'], dq
dT = tuple(x / 2 for x in dT); dY = tuple(x / 6 for x in dY); dQ = tuple(x / 3 for x in dq)
assert all(dQ[i] == dT[i] + dY[i] for i in range(8))
g = {'<T3,T3>': pairq(dT, dT), '<Y,Y>': pairq(dY, dY), '<T3,Y>': pairq(dT, dY), '<Q,Q>': pairq(dQ, dQ), '<Q,T3>': pairq(dQ, dT), '<Q,Y>': pairq(dQ, dY)}
B['gram_T3_Y_Q'] = {k: str(v) for k, v in g.items()}
# the other combination at right angles to Q in the plane of T3, Y: Z = <Q,Q> T3 - <Q,T3> Q
dZ = tuple(g['<Q,Q>'] * dT[i] - g['<Q,T3>'] * dQ[i] for i in range(8))
B['Z_like_direction_in_plane(T3,Y)_perp_to_Q'] = {'node_coordinates_times_denominators_cleared': None}
den = sympy.ilcm(*[x.q for x in dZ]) if any(x != 0 for x in dZ) else 1
dZi = tuple(int(x * den) for x in dZ)
gc = int(sympy.gcd_list(list(dZi)))
dZp = tuple(x // gc for x in dZi)
B['Z_like_direction_in_plane(T3,Y)_perp_to_Q'] = {'primitive_lattice_vector': list(dZp), 'length_squared': str(pairq(dZp, dZp)), 'is_a_root': e8.is_root(dZp),
    'pairing_with_Q_dir': str(pairq(dZp, dQ)), 'proportional_to': 'Z ~ <Q,Q>T3 - <Q,T3>Q; equivalently the ratio: T3 - (Q-dir coefficient) Q'}
# the pairing tau = <Q,T3>/<Q,Q>
B['T3_fraction_along_Q'] = str(g['<Q,T3>'] / g['<Q,Q>'])
B['Q_perp_T3_value'] = 'sin^2-like ratio <Q,Y>/<Q,Q> = %s' % str(g['<Q,Y>'] / g['<Q,Q>'])
# is Z-like vs the Y direction: angle ... also: T3 dir, Y dir, colour dirs pairwise
names = {'T3': dT, 'Y': dY, 'Q': dQ, 'colour1': D['colour1 (node 1 pairing)'], 'colour3': D['colour3 (node 3 pairing)']}
B['pairings_between_directions'] = {a + ',' + b: str(pairq(names[a], names[b])) for a in names for b in names if a < b}
# q kills which roots: orthogonal complement
ortho = [v for v in R if pairq(v, dq) == 0]
B['roots_at_right_angles_to_q'] = len(ortho)
B['those_equal_chargeless46'] = set(ortho) == chargeless
Mt = sympy.Matrix([list(v) for v in ortho]); B['rank_of_span_of_those'] = Mt.rank()
# wires at right angles to q: wire k direction w_k = UP[k]/2 in node coordinates
wd = [tuple(sympy.Rational(x, 2) for x in u) for u in wires.UP]
# check: wire value of v == pairing with w_k
for v in R[:20]:
    assert [sum(F(0) for _ in [0]) + F(str(pairq(v, w))) for w in wd] == list(wires.to_wires(v)), 'wire convention'
B['roof_wires_pairing_with_q3'] = [str(pairq(w, dq)) for w in wd]
B['roof_wires_pairing_with_Q'] = [str(pairq(w, dQ)) for w in wd]
B['roof_wires_pairing_with_T3'] = [str(pairq(w, dT)) for w in wd]
B['roof_wires_pairing_with_Y'] = [str(pairq(w, dY)) for w in wd]
B['wires_at_right_angles_to_Q'] = [k + 1 for k in range(8) if pairq(wd[k], dq) == 0]
# a lattice vector q' orthogonal to q among wire directions
# the partner: hypercharge direction and weak direction relative to Q
# q as a difference of two roots? differences have length^2 0,2,4,6,8
diffs = {tuple(a[i] - b[i] for i in range(8)) for a in R for b in R}
B['q3_is_a_difference_of_two_roots(a_line)'] = tuple(int(x) for x in dq) in diffs
B['q3_is_a_sum_of_two_roots'] = tuple(int(x) for x in dq) in {add(a, b) for a in R for b in R}
# minimal number of roots summing to q (via search up to 4)
def min_roots_sum(target, kmax=4):
    cur = {tuple([0] * 8)}
    for k in range(1, kmax + 1):
        cur = {add(x, r) for x in cur for r in R}
        if target in cur: return k
    return None
B['q3_minimal_number_of_roots_adding_to_it(<=4)'] = min_roots_sum(tuple(int(x) for x in dq), 4)
# frame moves
def moves(d):
    di = tuple(int(x) for x in d)
    return Counter(stack.frame_move(v, di) for v in R)
def by_label_moves(d):
    di = tuple(int(x) for x in d); res = defaultdict(Counter)
    for v in R:
        res[label(v).split('[')[0].split('(')[0] + ('' if rows[IDX[v]]['g'] != 'matter' else '')][stack.frame_move(v, di)] += 1
    return {k: dict(sorted(c.items())) for k, c in sorted(res.items())}
B['q3_frame_moves_count'] = dict(sorted(moves(dq).items()))
B['q3_frame_move_by_name'] = by_label_moves(dq)
# check with the stack: shift_by really keeps the E8 part and moves by the pairing
qi = tuple(int(x) for x in dq)
ok = True
for v in R:
    w = stack.shift_by(qi, stack.of_pair(v, 0))
    ok &= (stack.w_of(w) == v) and stack.frame_of(w) == stack.frame_move(v, qi) == charges.q3(v)
B['stack_shift_check_q3_moves_each_root_by_three_times_its_charge_and_keeps_root'] = ok
# Y, T3, colour as shifts
for k in ['6 x hypercharge A', '2 x T3 (weak)', 'colour1 (node 1 pairing)', 'colour3 (node 3 pairing)']:
    d = D[k]; di = tuple(int(x) for x in d)
    B['shift_by_' + k] = {'frame_moves_count': dict(sorted(moves(d).items())), 'stay': moves(d)[0]}
# shifts by room roots and conjugates as shifts
n1 = neuc[LAB[0]]
B['shift_by_a_conjugate_neutrino(copy 1)_frame_moves_count'] = dict(sorted(moves(n1).items()))
B['shift_by_each_conjugate_nu_roots_staying'] = {str(t): moves(neuc[t])[0] for t in LAB}
B['shift_by_room_root_stay_counts'] = dict(Counter(moves(r)[0] for r in room))
B['pairing_of_room_roots_with_q3_all_zero'] = all(pairq(r, dq) == 0 for r in room)
B['pairing_of_neutrinos_with_q3_all_zero'] = all(pairq(r, dq) == 0 for r in list(neu.values()) + list(neuc.values()))
B['shift_by_q3_moves_which_of_the_connectors'] = {'room20': sum(1 for r in room if stack.frame_move(r, qi) != 0), 'twenty_chargeless': sum(1 for r in twenty if stack.frame_move(r, qi) != 0)}

# ---- B5: loops with the day beta
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
B['beta_length_squared'] = P(BETA, BETA)
B['beta_pairing_with_q3'] = str(pairq(BETA, dq))
B['beta_pairing_with_Q'] = str(pairq(BETA, dQ))
B['beta_pairing_with_T3'] = str(pairq(BETA, dT)); B['beta_pairing_with_Y'] = str(pairq(BETA, dY))
cpar = pairq(BETA, dq) / pairq(dq, dq)
B['beta_part_along_q3_coefficient'] = str(cpar)
bperp = tuple(BETA[i] - cpar * dq[i] for i in range(8))
B['beta_perp_to_q3_length_squared'] = str(pairq(bperp, bperp))
B['beta_along_q3_length_squared'] = str(cpar * cpar * pairq(dq, dq))
dayv = {v: P(v, BETA) for v in R}
qv = {v: charges.q3(v) for v in R}
B['day_move_by_charge_class'] = {str(c): dict(sorted(Counter(dayv[v] for v in R if qv[v] == c).items())) for c in sorted(set(qv.values()))}
B['day_move_of_the_chargeless_46'] = dict(sorted(Counter(dayv[v] for v in chargeless).items()))
B['day_move_of_neutrinos_8_and_conjugates_8'] = {'nu': sorted(dayv[v] for v in neu.values()), 'nu_c': sorted(dayv[v] for v in neuc.values())}
# loops: n days plus m q-shifts returns a root: n*day(v)+m*q3(v)=0
ret = {}
for n in range(0, 7):
    for m in range(-6, 7):
        if n == 0 and m == 0: continue
        cnt = sum(1 for v in R if n * dayv[v] + m * qv[v] == 0)
        ret[(n, m)] = cnt
B['roots_returned_to_frame0_by_n_days_plus_m_q_shifts(n,m)_top10_by_count'] = {str(k): v for k, v in sorted(ret.items(), key=lambda kv: -kv[1])[:12]}
B['roots_returned_by_m_q_shifts_alone(n=0)'] = {str(m): sum(1 for v in R if m * qv[v] == 0) for m in (1, 2, -1)}
B['roots_returned_by_one_day_alone'] = sum(1 for v in R if dayv[v] == 0)
B['roots_returned_by_one_day_plus_m_q'] = {str(m): sum(1 for v in R if dayv[v] + m * qv[v] == 0) for m in range(-6, 7)}
# a shift by +q followed by -q: trivial; by the conjugation (mirror -v) : v to -v moves by -q3
B['a_root_and_its_negative_move_opposite_ways_under_q3'] = all(qv[neg(v)] == -qv[v] for v in R)
B['shift_composition_is_addition_check'] = all(stack.shift_by(BETA, stack.shift_by(qi, stack.of_pair(v, 0))) == stack.shift_by(tuple(BETA[i] + qi[i] for i in range(8)), stack.of_pair(v, 0)) for v in R[:60])
# smallest lattice vector along q direction that kills every charged root?? none; the loop that returns every root: m*q+n*day=0 for all needs beta parallel q
B['beta_parallel_to_q3'] = all(BETA[i] * dq[0] == dq[i] * BETA[0] for i in range(8))

B['n_days_plus_m_q_best_with_n_ge_1'] = {str(k): v for k, v in sorted(((k, v) for k, v in ret.items() if k[0] >= 1), key=lambda kv: -kv[1])[:8]}
B['q_part_of_the_day_move_is_q3/4_frames_per_root; examples'] = {n: str(F(qv[v], 4)) for n, v in [('e', next(v for v in R if label(v).startswith('e[c1]'))), ('u(first)', next(v for v in R if label(v).startswith('u(first)[c1]'))), ('d', next(v for v in R if label(v).startswith('d(first)[c1]'))), ('nu', neu[LAB[0]])]}
B['day_moves_of_those'] = {n: dayv[v] for n, v in [('e', next(v for v in R if label(v).startswith('e[c1]'))), ('u(first)', next(v for v in R if label(v).startswith('u(first)[c1]'))), ('d', next(v for v in R if label(v).startswith('d(first)[c1]'))), ('nu', neu[LAB[0]])]}
# the pieces of the chargeless 46 are the charge levels (level 0 split in 40 and 6)
pc = comps(chargeless)
lvl = defaultdict(list)
for c in pc:
    lvl[qv[c[0]]].append(len(c))
    assert len({qv[v] for v in c}) == 1
B['pieces_of_the_46_by_charge_level_(3 x charge)'] = {str(k): sorted(v, reverse=True) for k, v in sorted(lvl.items())}
B['level_sizes_of_the_240_by_q3'] = dict(sorted(Counter(qv.values()).items()))
# ---- B6: table pieces
OUT['B'] = B
OUT['summary_counts'] = {'twenty_chargeless_colourless_weak_half': len(twenty), 'chargeless': len(chargeless)}
def clean(x):
    if isinstance(x, dict): return {str(k): clean(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [clean(v) for v in x]
    if isinstance(x, (set, frozenset)): return sorted(clean(v) for v in x)
    if isinstance(x, (sympy.Basic, F)): return str(x)
    return x
json.dump(clean(OUT), open('sims/run1377/results.json', 'w'), indent=1, ensure_ascii=False)
print('done')
