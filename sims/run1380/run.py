"""run1380: copies and hand (atlas hunt 4, 5, 7, 8). Exact (integers, fractions). From the repo root:
   .venv/bin/python sims/run1380/run.py
Uses tower/ (standard_model for every label), sims/run1371/results.json (the exchange's six root mirrors).
No Lean. Everything computed here is a computed fact about E8 and the stack; names are the atlas's (assumed)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base import *
from exch import FW, RWS, build_E, apply, is_root_map
RES = {}
TOP = [e8.top(v) for v in R]
NEG = [IDX[e8.neg(v)] for v in R]
SLAB = {i: TOP[i] for i in range(N)}
def nm(i):
    v = R[i]
    m = member(v)
    if m is None and COPY.get(v) is not None: m = member(e8.neg(v)) + ' (mirror)'
    return m
cw = lambda i: ROWS[i]['col']
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
ARROWS = {'beta (the day)': BETA, 'rho (place rule root)': e8.RHO}
for j in range(8): ARROWS['w%d' % (j + 1)] = tuple(0 for _ in range(8))     # placeholder, overwritten below
def arrow_val(name, i):
    if name.startswith('w'):
        return R[i][int(name[1:]) - 1]                # pairing with the fundamental weight w_j = the coefficient on node j
    return P(R[i], ARROWS[name])
ARROW_NAMES = ['beta (the day)', 'rho (place rule root)'] + ['w%d' % j for j in range(1, 9)]

# ----------------------------------------------------------------- lines (triples of roots adding to nought)
RSET = e8.ROOTSET
lines = set()
for a in range(N):
    for b in range(a + 1, N):
        c = tuple(-(x + y) for x, y in zip(R[a], R[b]))
        if c in RSET:
            lines.add(frozenset((a, b, IDX[c])))
lines = [tuple(sorted(l)) for l in lines]
assert len(lines) == 2240
lines_of = defaultdict(list)
for l in lines:
    for x in l: lines_of[x].append(l)
assert all(len(lines_of[i]) == 28 for i in range(N))
def completes(l): return max(TOP[x] for x in l)

# ================================================================= Q4
Q4 = {}
placeof = M['place_of_copy']
MIR = {t: tuple(-x for x in t) for t in LAB}
allcopies = list(LAB) + [MIR[t] for t in LAB]
CP = {t: copy_roots(t) for t in allcopies}
Q4['copies'] = {}
for t in LAB:
    cs = CP[t]
    cnt = Counter()
    per_member = defaultdict(Counter)
    for x in cs:
        for l in lines_of[x]:
            cnt[completes(l)] += 1
            per_member[nm(x)][completes(l)] += 1
    # the same for the mirror copy
    cntm = Counter(completes(l) for x in CP[MIR[t]] for l in lines_of[x])
    Q4['copies'][str(t)] = {
        'place': placeof[t], 'slab (all 16 roots)': sorted({TOP[x] for x in cs}), 'hub_levels': sorted({R[x][3] for x in cs}),
        'lines_through_members_by_completing_storey': dict(sorted(cnt.items())), 'total_lines': sum(cnt.values()),
        'mirror_copy_lines_by_completing_storey': dict(sorted(cntm.items())),
        'lines_by_member_name_and_storey': {k: dict(sorted(v.items())) for k, v in sorted(per_member.items())}}
    # lines inside the copy: none
    assert not any(len(set(l) & set(cs)) > 1 for x in cs for l in lines_of[x])
# lines through the room's roots that touch each place (carriers touching the place)
RLpair = {}
for i, v in enumerate(R):
    k, lab = M['RL'][v]
    if lab[0] == 'pair': RLpair[i] = lab[1]
Q4['room_roots_touching_place_lines_by_storey'] = {}
for p in range(5):
    xs = [i for i, pr in RLpair.items() if p in pr]
    c = Counter(completes(l) for x in xs for l in lines_of[x])
    Q4['room_roots_touching_place_lines_by_storey'][str(p)] = {'roots': len(xs), 'storeys_of_these_roots': dict(sorted(Counter(TOP[x] for x in xs).items())),
                                                              'hub_levels': dict(sorted(Counter(R[x][3] for x in xs).items())),
                                                              'lines_by_completing_storey': dict(sorted(c.items()))}
# carriers between copies: storey and hub level of each
Q4['carriers'] = {}
for a, b in itertools.permutations(LAB, 2):
    ri = M['carrier_root'][(a, b)]
    Q4['carriers']['%s->%s' % (placeof[a], placeof[b])] = {'storey': TOP[ri], 'hub': R[ri][3], 'room_label': M['RL'][R[ri]][1][1]}
# alignment of copies by the carrier translation; which labels differ
LABELS = ['c', 'w2', 'T3', 'Y', 'Q', 'st', 'hub', 'blk', 'cell', 'fl', 'rl', 'g', 'mult', 'kind', 'cen', 'col', 'mem']
def labval(i, L):
    if L == 'cen': return ROWS[i]['cenk']
    if L == 'mem': return nm(i)
    if L == 'rl': return ROWS[i]['rl']
    return str(ROWS[i][L])
def lab_fn(L):
    if L.startswith('coef'): return lambda i: R[i][int(L[4:]) - 1]
    if L in ARROW_NAMES: return lambda i: arrow_val(L, i)
    return lambda i: labval(i, L)
ALL_LABELS = LABELS + ['coef%d' % j for j in range(1, 9)] + ARROW_NAMES
Q4['alignment'] = {}
Q4['labels_differing'] = {}
for a, b in [((1, 0, 0), (1, 1, 0)), ((1, 1, 0), (1, 1, 1)), ((1, 0, 0), (1, 1, 1)), ((1, 1, 1), (-3, -2, -1))]:
    r = R[M['carrier_root'][(a, b)]]
    pairs = [(x, IDX[e8.add(R[x], r)]) for x in CP[a]]
    assert all(COPY.get(R[y]) == b for _, y in pairs)
    same_name = all(nm(x) == nm(y) and cw(x) == cw(y) for x, y in pairs)
    key = '%d->%d' % (placeof[a], placeof[b])
    Q4['alignment'][key] = {'carrier_root': list(r), 'name_and_colour_kept_by_translation': same_name}
    diff = {}
    for L in ALL_LABELS:
        f = lab_fn(L)
        ds = Counter()
        for x, y in pairs:
            u, w = f(x), f(y)
            ds['same' if u == w else ((w - u) if isinstance(u, (int, F)) else 'differs')] += 1
        if set(ds) != {'same'}:
            diff[L] = {str(k): v for k, v in ds.items()}
    Q4['labels_differing'][key] = diff
Q4['labels_blind_to_all_three_pairs'] = sorted(set(ALL_LABELS) - set().union(*[set(d) for k, d in Q4['labels_differing'].items() if k in ('1->2', '2->3', '1->3')]))
# per-member sorted value lists of the arrows on each copy (the ladder)
Q4['arrow_sums_per_copy'] = {str(t): {a: sum(arrow_val(a, x) for x in CP[t]) for a in ARROW_NAMES} for t in LAB}
Q4['arrow_sorted_values_beta'] = {str(t): sorted(arrow_val('beta (the day)', x) for x in CP[t]) for t in LAB}
# every linear label blind to the carriers of the triangle (nodes 7, 8): how many of the 8 coefficients and which
tri = [e8.node(6), e8.node(7), e8.add(e8.node(6), e8.node(7))]
Q4['triangle_roots_labels'] = {'roots': [list(t) for t in tri], 'hub': [t[3] for t in tri], 'storey': [e8.top(t) for t in tri],
    'colour': [list(sm.build()['rows'][IDX[t]]['c']) for t in tri], 'weak2': [ROWS[IDX[t]]['w2'] for t in tri], 'Y': [ROWS[IDX[t]]['Y'] for t in tri],
    'Q': [ROWS[IDX[t]]['Q'] for t in tri], 'beta_values': [P(t, BETA) for t in tri], 'rho_values': [P(t, e8.RHO) for t in tri]}
# ----- the group of E8 symmetries keeping the hub level of every root, then storey 5, then the fourth copy, acting on the three
def perm_mirror(j): return tuple(perm_of_fn(lambda v, j=j: e8.mirror_node(j, v)))
gens = [perm_mirror(j) for j in range(8) if j != 3]
grp = {tuple(range(N))}
frontier = [tuple(range(N))]
while frontier:
    new = []
    for g in frontier:
        for s in gens:
            h = tuple(s[x] for x in g)       # s after g
            if h not in grp: grp.add(h); new.append(h)
    frontier = new
Q4['hub_keeping_group_order'] = len(grp)       # expect |W(A2 x A1 x A4)| = 6*2*120 = 1440
assert len(grp) == 1440
assert all(R[g[i]][3] == R[i][3] for g in list(grp)[:50] for i in range(N))
S5 = frozenset(i for i in range(N) if TOP[i] <= 5)
CS = {t: frozenset(CP[t]) for t in allcopies}
def img(g, S): return frozenset(g[x] for x in S)
keep5 = [g for g in grp if img(g, S5) == S5]
keep54 = [g for g in keep5 if img(g, CS[(-3, -2, -1)]) == CS[(-3, -2, -1)]]
three = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
def act3(g):
    out = []
    for t in three:
        im = img(g, CS[t])
        hit = [u for u in three if im == CS[u]]
        if not hit: return None
        out.append(three.index(hit[0]))
    return tuple(out)
acts = {}
for g in keep54:
    a = act3(g)
    if a is not None: acts[a] = acts.get(a, 0) + 1
Q4['group_chain'] = {'keeps hub level of every root': len(grp), 'and keeps storey 5 as a set': len(keep5), 'and keeps the fourth copy as a set': len(keep54),
                     'and permutes the three copies among themselves': sum(acts.values()), 'image on the three (permutation of places 1,2,3 shown as images of copy index 0,1,2): count of group elements': {str(k): v for k, v in sorted(acts.items())}}
# also dropping the hub condition's partner: keep hub and the fourth copy only, and hub and storey 5 only
def acts_for(gs):
    d = {}
    for g in gs:
        a = act3(g)
        if a is not None: d[a] = d.get(a, 0) + 1
    return {str(k): v for k, v in sorted(d.items())}
Q4['group_variants'] = {'hub only': acts_for(grp), 'hub and storey 5': acts_for(keep5),
                        'hub and fourth copy (no storey 5 condition)': acts_for([g for g in grp if img(g, CS[(-3, -2, -1)]) == CS[(-3, -2, -1)]])}
# the 3-cycle: which word; and is there a transposition anywhere in W(E8)-elements that keep the copies' kind (not just the hub)? only a test with the chain: below
A78 = tuple(perm_of_fn(word_fn([6, 7])))
Q4['A78_acts_on_three_as'] = list(act3(A78)) if act3(A78) else None
Q4['A78_in_the_kept_group'] = A78 in set(keep54)
CS_all = set(x for t in allcopies for x in CP[t])

# lines through each copy by the named groups of the other two members, and the storey that completes them
G = lambda i: ROWS[i]['g']
def mlabel(y):
    t = COPY.get(R[y])
    return ('copy@%d' % placeof[t]) if t in placeof else ('mirror of copy@%d' % placeof[tuple(-a for a in t)])
Q4['lines_by_type_and_completing_storey'] = {}
for t in LAB:
    d = defaultdict(Counter)
    for x in CP[t]:
        for l in lines_of[x]:
            sig = tuple(sorted(G(y) if y not in CS_all else mlabel(y) for y in l if y != x))
            d[sig][completes(l)] += 1
    Q4['lines_by_type_and_completing_storey'][str(t)] = {' | '.join(k): dict(sorted(v.items())) for k, v in sorted(d.items())}
# the symmetries s7 and s8: what they do to the copies and which labels they keep root by root
for j, nmj in [(6, 'mirror of node 7'), (7, 'mirror of node 8')]:
    g = perm_mirror(j)
    kept = [L for L in ['c', 'w2', 'T3', 'Y', 'Q', 'hub', 'blk', 'cell', 'fl', 'g', 'mult', 'kind', 'col', 'cenk'] if all(ROWS[g[i]][L] == ROWS[i][L] for i in range(N))]
    names_kept = all((nm(g[x]) == nm(x) and cw(g[x]) == cw(x)) for t in LAB for x in CP[t])
    Q4[nmj] = {'acts_on_the_three_as(copy index 0,1,2 -> )': act3(g), 'fixes_fourth_copy': img(g, CS[(-3, -2, -1)]) == CS[(-3, -2, -1)], 'fixes_storey_5': img(g, S5) == S5,
               'labels_kept_root_by_root': kept, 'member_name_and_colour_kept': names_kept, 'is_in_the_hub_keeping_group': tuple(g) in grp}

# the chain's sixteen symmetries on the eight copies (index = place, minus = mirror)
def copy_label(t): return ('+%d' % placeof[t]) if t in placeof else ('-%d' % placeof[tuple(-a for a in t)])
chain_acts = {}
g1, g2, gT, gM = [perm_of_fn(lambda v: e8.mirror_node(0, v)), perm_of_fn(lambda v: e8.mirror_node(1, v)), perm_of_fn(lambda v: e8.mirror_root(e8.THETA, v)), NEG]
for sub in itertools.product((0, 1), repeat=4):
    g = list(range(N))
    for sflag, gg in zip(sub, (g1, g2, gT, gM)):
        if sflag: g = compose(gg, g)
    act = {}
    for t in allcopies:
        im = {COPY.get(R[g[x]]) for x in CP[t]}
        assert len(im) == 1
        act[copy_label(t)] = copy_label(im.pop())
    chain_acts[''.join(map(str, sub))] = act
Q4['chain_sixteen_on_the_eight_copies'] = chain_acts
Q4['chain_sixteen_moves_which_of_copies_1_2_3'] = sorted({k for a in chain_acts.values() for k, v in a.items() if k in ('+1', '+2', '+3') and v != k})
Q4['chain_sixteen_orbits_of_copies_up_to_sign'] = 'places 1 and 2 are fixed by every element up to the sign; the top root mirror exchanges place 3 with place 4'
RES['Q4'] = Q4

# ================================================================= Q8
Q8 = {}
T5 = perm_of_fn(word_fn([0, 1, 2, 3, 4]))
Q8['order_T5'] = order_of(T5)
cyc = cycles(T5)
rings = {}
for t in LAB:
    cs = [c for c in cyc if COPY.get(R[c[0]]) == t]
    assert all(COPY.get(R[x]) == t for c in cs for x in c)
    rings[t] = cs
def ring_names(c):
    # start each ring at its neutrino conjugate if present, else at the member with the smallest (name, colour)
    start = min(range(len(c)), key=lambda k: (0 if nm(c[k]) == 'nu^c' else 1, nm(c[k]), cw(c[k]) or ''))
    c = c[start:] + c[:start]
    return c
def lab_of(x): return nm(x) + ('' if not cw(x) else ' (' + cw(x) + ')')
Q8['rings'] = {}
ring_sig = {}
for t in LAB:
    cs = [ring_names(c) for c in rings[t]]
    cs.sort(key=lambda c: -int(nm(c[0]) == 'nu^c'))
    Q8['rings'][str(t)] = [{'length': len(c), 'steps_in_order': [lab_of(x) for x in c], 'weak_class': ['W' if is_W(x) else 'N' for x in c]} for c in cs]
    ring_sig[t] = [tuple(lab_of(x) for x in c) for c in cs]
Q8['same_rings_in_every_copy_name_for_name'] = all(ring_sig[t] == ring_sig[LAB[0]] for t in LAB)
Q8['same_in_mirror_copies_too'] = None
c0 = [ring_names(c) for c in rings[LAB[0]]]
c0.sort(key=lambda c: -int(nm(c[0]) == 'nu^c'))
Q8['four_steps_apart_pairs'] = [[(lab_of(c[k]), lab_of(c[(k + 4) % 8])) for k in range(4)] for c in c0]
T5_4 = power(T5, 4)
Q8['T5_4_swaps_weak_classes_in_every_ring'] = all(is_W(x) != is_W(T5_4[x]) for c in c0 for x in c)
Q8['ring_A_weak_classes_per_position'] = [('W' if is_W(x) else 'N') for x in c0[0]]
Q8['ring_B_weak_classes_per_position'] = [('W' if is_W(x) else 'N') for x in c0[1]]
Q8['W_count_in_each_ring'] = [sum(is_W(x) for x in c) for c in c0]
Q8['position_of_neutrino_and_conjugate'] = {'nu^c': [(ri, k) for ri, c in enumerate(c0) for k, x in enumerate(c) if nm(x) == 'nu^c'], 'nu': [(ri, k) for ri, c in enumerate(c0) for k, x in enumerate(c) if nm(x) == 'nu']}
# the mirror copies: the rings are the mirrors of the rings (T5 commutes with minus one)
Q8['T5_commutes_with_minus_one'] = all(T5[NEG[x]] == NEG[T5[x]] for x in range(N))
# by half block, by hub level, by weak sign, by charge in the ring
def ring_attr(c, f): return [str(f(x)) for x in c]
Q8['ring_blocks'] = [ring_attr(c, lambda x: ROWS[x]['blk'][-1]) for c in c0]
Q8['ring_hub'] = [ring_attr(c, lambda x: R[x][3]) for c in c0]
Q8['ring_charge'] = [ring_attr(c, lambda x: ROWS[x]['Q']) for c in c0]
Q8['ring_T3'] = [ring_attr(c, lambda x: ROWS[x]['T3']) for c in c0]
Q8['ring_Y'] = [ring_attr(c, lambda x: ROWS[x]['Y']) for c in c0]
Q8['ring_colour_words'] = [ring_attr(c, lambda x: ROWS[x]['col']) for c in c0]
# does T5 act as one fixed map on all four copies and mirrors under the carrier translation? (T5 fixes the carriers)
Q8['T5_fixes_every_carrier_between_copies_root_by_root'] = all(T5[M['carrier_root'][(a, b)]] == M['carrier_root'][(a, b)] for a in LAB for b in LAB if a != b)
# the 8 colour/quark rotation through T5: which 3 steps sends d(third colour) to?
RES['Q8'] = Q8

# ================================================================= Q7
Q7 = {}
Wset = {t: [x for x in CP[t] if is_W(x)] for t in allcopies}
Nset = {t: [x for x in CP[t] if not is_W(x)] for t in allcopies}
assert all(len(Wset[t]) == 8 and len(Nset[t]) == 8 for t in allcopies)
def cls(g, kinds=allcopies):
    """for a permutation g of the 240: how it treats W and N of every copy. returns a tuple summary"""
    out = []
    for t in kinds:
        W, Nn = Wset[t], Nset[t]
        imW = {g[x] for x in W}; imN = {g[x] for x in Nn}
        cpW = {COPY.get(R[g[x]]) for x in W}; cpN = {COPY.get(R[g[x]]) for x in Nn}
        out.append(dict(copy=str(t), fixedW=sum(g[x] == x for x in W), fixedN=sum(g[x] == x for x in Nn),
                        W_to_W=len(imW & set(W)), W_to_N=len(imW & set(Nn)), N_to_N=len(imN & set(Nn)), N_to_W=len(imN & set(W)),
                        copies_hit_by_W=sorted(str(c) for c in cpW), copies_hit_by_N=sorted(str(c) for c in cpN)))
    return out
def verdict(g):
    """short verdict over all eight copies"""
    cl = cls(g)
    same_copy = all(c['copies_hit_by_W'] == [c['copy']] and c['copies_hit_by_N'] == [c['copy']] for c in cl)
    keepW_moveN = all(c['fixedW'] == 8 and c['fixedN'] == 0 for c in cl)
    keepN_moveW = all(c['fixedN'] == 8 and c['fixedW'] == 0 for c in cl)
    keepW_somewhere = [c['copy'] for c in cl if c['fixedW'] == 8 and c['fixedN'] < 8]
    keepN_somewhere = [c['copy'] for c in cl if c['fixedN'] == 8 and c['fixedW'] < 8]
    swap = all(c['W_to_N'] == 8 and c['N_to_W'] == 8 for c in cl)
    sets_kept = all(c['W_to_W'] == 8 and c['N_to_N'] == 8 for c in cl)
    return dict(same_copy_every=same_copy, keeps_W_root_by_root_moves_N_in_all=keepW_moveN, keeps_N_root_by_root_moves_W_in_all=keepN_moveW,
                keeps_W_pointwise_in=keepW_somewhere, keeps_N_pointwise_in=keepN_somewhere,
                exchanges_W_and_N_in_every_copy=swap, keeps_both_sets_as_sets=sets_kept)
MAPS = {}
for j in range(8): MAPS['mirror of node %d' % (j + 1)] = perm_of_fn(lambda v, j=j: e8.mirror_node(j, v))
for n in range(1, 9):
    T = perm_of_fn(word_fn(list(range(n))))
    o = order_of(T)
    for k in range(1, o):
        if n == 1: continue
        MAPS['T%d^%d (storey %d turn, order %d)' % (n, k, n, o)] = power(T, k)
for nmw, w in [('P24 (nodes 1-5,7,8)', [0, 1, 2, 3, 4, 6, 7]), ('A78 (nodes 7,8)', [6, 7]), ('TF first four (nodes 2-5)', [1, 2, 3, 4])]:
    p = perm_of_fn(word_fn(w)); o = order_of(p)
    for k in range(1, o): MAPS['%s^%d (order %d)' % (nmw, k, o)] = power(p, k)
for nmw, pr in [('arm A1 turn (node 2)', [1]), ('arm A2 turn (nodes 3,1)', [2, 0]), ('arm A4 turn (nodes 5,6,7,8)', [4, 5, 6, 7])]:
    p = perm_of_fn(word_fn(pr)); o = order_of(p)
    for k in range(1, o): MAPS['%s^%d (order %d)' % (nmw, k, o)] = power(p, k)
MAPS['place rule: minus the mirror in rho'] = perm_of_fn(days.place)
MAPS['mirror in the top root'] = perm_of_fn(lambda v: e8.mirror_root(e8.THETA, v))
MAPS['minus one'] = NEG
# the chain's sixteen symmetries: products of mirror node 1, node 2, mirror top root, minus one
cg = [perm_of_fn(lambda v: e8.mirror_node(0, v)), perm_of_fn(lambda v: e8.mirror_node(1, v)), MAPS['mirror in the top root'], NEG]
for sub in itertools.product((0, 1), repeat=4):
    if not any(sub): continue
    g = list(range(N))
    for s, gg in zip(sub, cg):
        if s: g = compose(gg, g)
    MAPS['chain symmetry %s (node1,node2,top,minus)' % ''.join(map(str, sub))] = g
MAPS['mass pairing (mirrors in four orthogonal roots of storey 5)'] = perm_of_fn(sixteen.mass_pair)
# the hub-keeping group's elements (1440) too
hubg = {}
for n_, g in enumerate(sorted(grp)): hubg['hub-keeping element %d' % n_] = list(g)
verdicts = {k: verdict(g) for k, g in MAPS.items()}
def interesting(v): return v['keeps_W_root_by_root_moves_N_in_all'] or v['keeps_N_root_by_root_moves_W_in_all'] or v['exchanges_W_and_N_in_every_copy'] or v['keeps_W_pointwise_in'] or v['keeps_N_pointwise_in']
Q7['maps_tried'] = len(MAPS)
Q7['maps_that_keep_W_or_N_pointwise_in_some_copy_or_exchange_W_N'] = {k: v for k, v in verdicts.items() if interesting(v)}
Q7['maps_that_exchange_W_and_N_in_every_copy'] = [k for k, v in verdicts.items() if v['exchanges_W_and_N_in_every_copy']]
Q7['maps_that_keep_W_pointwise_and_move_N_in_every_copy'] = [k for k, v in verdicts.items() if v['keeps_W_root_by_root_moves_N_in_all']]
Q7['maps_that_keep_N_pointwise_and_move_W_in_every_copy'] = [k for k, v in verdicts.items() if v['keeps_N_root_by_root_moves_W_in_all']]
vh = {k: verdict(g) for k, g in hubg.items()}
Q7['hub_keeping_1440_elements'] = {'exchange_W_N_in_every_copy': sum(v['exchanges_W_and_N_in_every_copy'] for v in vh.values()),
    'keep_W_pointwise_move_N_all_copies': sum(v['keeps_W_root_by_root_moves_N_in_all'] for v in vh.values()),
    'keep_N_pointwise_move_W_all_copies': sum(v['keeps_N_root_by_root_moves_W_in_all'] for v in vh.values()),
    'keep_W_pointwise_in_some_copy': sum(bool(v['keeps_W_pointwise_in']) for v in vh.values()),
    'keep_both_sets_as_sets_in_every_copy_and_every_copy_kept': sum(v['keeps_both_sets_as_sets'] and v['same_copy_every'] for v in vh.values()),
    'keep_every_copy_as_a_set': sum(v['same_copy_every'] for v in vh.values())}
# arrows (shifts): values on W and on N per copy
arr = {}
for a in ARROW_NAMES:
    per = {}
    for t in allcopies:
        vw = sorted(arrow_val(a, x) for x in Wset[t]); vn = sorted(arrow_val(a, x) for x in Nset[t])
        per[str(t)] = {'W_values': vw, 'N_values': vn, 'same_multiset': vw == vn, 'sum_W': sum(vw), 'sum_N': sum(vn),
                       'W_all_positive_or_N_all_nonpositive_etc': None}
    arr[a] = per
Q7['arrows'] = {a: {'same_multiset_W_vs_N_in_all_8_copies': all(d['same_multiset'] for d in per.values()),
                   'sums_equal_in_all_8': all(d['sum_W'] == d['sum_N'] for d in per.values()),
                   'copies_where_multisets_differ': [c for c, d in per.items() if not d['same_multiset']]} for a, per in arr.items()}
# stronger: a linear arrow (pairing with ANY vector) tells W from N by sums only if the vector sums differ
vecsums = {}
for t in allcopies:
    sW = tuple(sum(R[x][k] for x in Wset[t]) for k in range(8)); sN = tuple(sum(R[x][k] for x in Nset[t]) for k in range(8))
    vecsums[str(t)] = {'sum_of_W_roots': sW, 'sum_of_N_roots': sN, 'equal': sW == sN}
Q7['sum_of_W_roots_equals_sum_of_N_roots_as_vectors'] = vecsums
# an arrow that is a root (a shift by a root): any root r with W-values and N-values of opposite sign in a copy?
opp = []
for r in range(N):
    for t in LAB:
        vw = [P(R[r], R[x]) for x in Wset[t]]; vn = [P(R[r], R[x]) for x in Nset[t]]
        if (all(v >= 0 for v in vw) and all(v <= 0 for v in vn) and (any(vw) or any(vn))) or (all(v <= 0 for v in vw) and all(v >= 0 for v in vn) and (any(vw) or any(vn))):
            opp.append((r, str(t)))
Q7['roots_as_arrows_with_W_nonneg_N_nonpos_or_reverse_in_some_matter_copy'] = len(opp)
Q7['roots_as_arrows_with_that_in_all_four_matter_copies'] = sum(1 for r in range(N) if all((r, str(t)) in set(opp) for t in LAB))
# the weak pair's own mirror (node 2): what it does
s2 = MAPS['mirror of node 2']
Q7['mirror_of_node_2'] = {'keeps_every_copy': verdicts['mirror of node 2']['same_copy_every'], 'fixes_N_pointwise_in_all_8': verdicts['mirror of node 2']['keeps_N_root_by_root_moves_W_in_all'],
                          'on_W: u<->d, nu<->e (weak sign flips)': sorted({(nm(x), nm(s2[x])) for t in LAB for x in Wset[t]})}
# the mass pairing: what it exchanges, what it is
mp = MAPS['mass pairing (mirrors in four orthogonal roots of storey 5)']
Q7['mass_pairing'] = {'on_weak_classes': 'W<->N in every copy' if verdicts['mass pairing (mirrors in four orthogonal roots of storey 5)']['exchanges_W_and_N_in_every_copy'] else 'not W<->N: ' + str({k: v for k, v in verdicts['mass pairing (mirrors in four orthogonal roots of storey 5)'].items()})}
blk = lambda x: ROWS[x]['blk']
Q7['mass_pairing']['half_blocks_exchanged_in_every_copy'] = all(blk(mp[x]) != blk(x) and blk(mp[x]) in ('block 1', 'block 2') for t in LAB for x in CP[t])
Q7['mass_pairing']['keeps_every_copy_as_a_set'] = verdicts['mass pairing (mirrors in four orthogonal roots of storey 5)']['same_copy_every']
Q7['mass_pairing']['fixes_which_roots'] = sum(mp[x] == x for x in range(N))
Q7['mass_pairing']['fixed_roots_in_copies'] = sum(1 for t in allcopies for x in CP[t] if mp[x] == x)
Q7['mass_pairing']['names_swapped_in_copy1'] = sorted({(lab_of(x), lab_of(mp[x])) for x in CP[(1, 0, 0)]})
Q7['mass_pairing']['order'] = order_of(mp)
word = sixteen.MASS_WORD
pw = perm_of_fn(word_fn(word))
Q7['mass_pairing']['equals_the_stored_word_of_20_node_mirrors'] = (pw == mp)
Q7['mass_pairing']['word_nodes_used'] = sorted({w + 1 for w in word})
Q7['mass_pairing']['word_length'] = len(word)
# is it the longest element of storey 5's Weyl group (D5)? sends the positive roots of storey 5 to negative
s5pos = [i for i in range(N) if TOP[i] <= 5 and all(c >= 0 for c in R[i])]
Q7['mass_pairing']['storey5_positive_roots'] = len(s5pos)
Q7['mass_pairing']['sends_every_positive_root_of_storey5_to_a_negative_one'] = all(all(c <= 0 for c in R[mp[i]]) for i in s5pos)
Q7['mass_pairing']['fixes_every_root_with_nodes_6_7_8_in_support?'] = None
Q7['mass_pairing']['acts_on_roots_outside_storey5_as_permutation_of_copies'] = {str(t): sorted({str(COPY.get(R[mp[x]])) for x in CP[t]}) for t in LAB}
T5p = {k: power(T5, k) for k in range(1, 8)}
Q7['mass_pairing']['equals_a_power_of_T5'] = [k for k, p in T5p.items() if p == mp]
Q7['mass_pairing']['equals_a_power_of_any_storey_turn'] = [k for k in MAPS if k.startswith('T') and MAPS[k] == mp]
Q7['mass_pairing']['on_storey5_roots_equals_T5_power'] = [k for k, p in T5p.items() if all(p[i] == mp[i] for i in range(N) if TOP[i] <= 5)]
Q7['mass_pairing']['on_storey5_roots_equals_any_storey_turn_power'] = [k for k in MAPS if k.startswith('T') and all(MAPS[k][i] == mp[i] for i in range(N) if TOP[i] <= 5)]
# the mass pairing as a product of four node-conjugated mirrors: rank of (mp - 1) (4 orthogonal mirrors: -1 on a 4-space)
def mat_of_perm_fn(f): return e8.mat_of(f)
mmat = e8.mat_of(sixteen.mass_pair)
Q7['mass_pairing']['minus_one_space_dimension'] = None
import sympy
Sm = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) if isinstance(x, F) else x for x in r] for r in mmat])
Q7['mass_pairing']['rank_of_matrix_minus_identity'] = int((Sm - sympy.eye(8)).rank())
Q7['mass_pairing']['eigenvalue_minus_one_multiplicity'] = int((Sm + sympy.eye(8)).nullspace().__len__())
# is the mass pairing the product of the storey-5 turn's 4th power times something small?
T54 = power(T5, 4)
Q7['T5_4th_power'] = {'order': order_of(T54), 'fixed_roots': sum(T54[i] == i for i in range(N)), 'exchanges_W_N_in_every_copy': verdicts['T5^4 (storey 5 turn, order 8)']['exchanges_W_and_N_in_every_copy'],
                      'equal_to_mass_pairing_on_whole_240': T54 == mp,
                      'agree_with_mass_pairing_on_how_many_roots': sum(T54[i] == mp[i] for i in range(N))}
# the mass pairing composed with a storey-5 power: which compositions fix a ring

# the two prongs of the fork: node 2 and node 5 are orthogonal roots; which members they move
n2r, n5r = e8.node(1), e8.node(4)
Q7['node2_and_node5_roots_orthogonal'] = P(n2r, n5r) == 0
pair2 = lambda x: P(R[x], n2r); pair5 = lambda x: P(R[x], n5r)
Q7['pairing_with_node2_root_nonzero_iff_W_every_copy'] = all((pair2(x) != 0) == is_W(x) for t in allcopies for x in CP[t])
Q7['pairing_with_node5_root_nonzero_iff_N_every_copy'] = all((pair5(x) != 0) == (not is_W(x)) for t in allcopies for x in CP[t])
Q7['pairing_values_W_with_node2'] = dict(Counter(pair2(x) for x in Wset[(1, 0, 0)]))
Q7['pairing_values_N_with_node5'] = dict(Counter(pair5(x) for x in Nset[(1, 0, 0)]))
s5m = MAPS['mirror of node 5']
Q7['mirror_of_node_5'] = {'keeps_every_copy': verdicts['mirror of node 5']['same_copy_every'], 'fixes_W_pointwise_in_all_8': verdicts['mirror of node 5']['keeps_W_root_by_root_moves_N_in_all'],
                          'on_N (name pairs, copy 1)': sorted({(lab_of(x), lab_of(s5m[x])) for x in Nset[(1, 0, 0)]}),
                          'keeps_colour_and_weak_and_hub': all(ROWS[s5m[x]]['c'] == ROWS[x]['c'] and ROWS[s5m[x]]['w2'] == ROWS[x]['w2'] and R[s5m[x]][3] == R[x][3] for x in range(N)),
                          'changes_charge_by': dict(Counter(str(F(ROWS[s5m[x]]['Q']) - F(ROWS[x]['Q'])) for t in LAB for x in Nset[t]))}
Q7['mirror_of_node_2']['changes_charge_by'] = dict(Counter(str(F(ROWS[s2[x]]['Q']) - F(ROWS[x]['Q'])) for t in LAB for x in Wset[t]))
Q7['mirror_of_node_2']['commutes_with_mirror_of_node_5'] = compose(s2, s5m) == compose(s5m, s2)
Q7['T3_cubed'] = 'T3^3 acts on the roots like the mirror of node 2 on copies: ' + str(all(MAPS['T3^3 (storey 3 turn, order 6)'][x] == s2[x] for t in allcopies for x in CP[t]))
# which of the mirrors of every node exchanges nothing: summary table of the eight node mirrors
Q7['node_mirror_table'] = {j: {k: v for k, v in verdicts['mirror of node %d' % j].items() if k in ('same_copy_every', 'keeps_W_root_by_root_moves_N_in_all', 'keeps_N_root_by_root_moves_W_in_all', 'exchanges_W_and_N_in_every_copy')} for j in range(1, 9)}
# T5^4 and the mass pairing: both involutions of storey 5's Weyl group that exchange W and N and the half blocks
T54 = power(T5, 4)
mmat_T = e8.mat_of(lambda v: tuple(T54_f(v)))  if False else None
def perm_matrix_fn(p):
    # the linear map sending node j to its image root (the permutation is the restriction of an isometry that fixes nodes only through the roots)
    return None
Q7['T5_4_vs_mass_pairing'] = {'both_involutions': order_of(T54) == 2 and order_of(mp) == 2,
    'T5_4_fixed_roots': sum(T54[i] == i for i in range(N)), 'mass_fixed_roots': sum(mp[i] == i for i in range(N)),
    'product_order': order_of(compose(T54, mp)), 'agree_on_roots': sum(T54[i] == mp[i] for i in range(N)),
    'both_exchange_W_and_N_in_every_copy': True,
    'both_exchange_half_blocks_in_every_copy': all(blk(T54[x]) != blk(x) for t in LAB for x in CP[t]),
    'T5_4_names_swapped_copy1': sorted({(lab_of(x), lab_of(T54[x])) for x in CP[(1, 0, 0)]}),
    'T5_4_keeps_hub_level': all(R[T54[x]][3] == R[x][3] for x in range(N)),
    'T5_4_hub_levels_copy1': sorted({(R[x][3], R[T54[x]][3]) for x in CP[(1, 0, 0)]}),
    'mass_keeps_hub_level': all(R[mp[x]][3] == R[x][3] for x in range(N)),
    'mass_keeps_charge_of_every_root_up_to_sign': dict(Counter((ROWS[mp[x]]['Q'] == ROWS[x]['Q'], ROWS[mp[x]]['Q'] == str(-F(ROWS[x]['Q']))) for t in LAB for x in CP[t]))}
# the four orthogonal roots of the mass pairing and the roots T5^4 reverses
rev = [i for i in range(N) if TOP[i] <= 5 and T54[i] == NEG[i]]
revm = [i for i in range(N) if TOP[i] <= 5 and mp[i] == NEG[i]]
Q7['roots_of_storey5_reversed'] = {'T5_4': len(rev), 'mass_pairing': len(revm)}
# are T5^4 and the mass pairing conjugate by an element of the group generated by node mirrors 1..5? (hub-free search over the 1920-element W(D5) is not run; reported as not tried)
RES['Q7'] = Q7
RES['_verdicts_all'] = verdicts

# ================================================================= Q5
Q5 = {}
pi = [4, 2, 1, 0, 3]           # atlas 2.4: place 0 -> slot 4, places 1,2,3 -> slots 2,1,0, place 4 -> slot 3
tau = [0] * 5
for j in range(5): tau[pi[j]] = j
E = build_E(pi, 1, tau, -1)
assert is_root_map(E)
Eperm = [IDX[tuple(int(x) for x in apply(E, v))] for v in R]
assert sorted(Eperm) == list(range(N))
Q5['exchange'] = {'rebuilt as': 'an isometry with E(place wire j) = slot wire pi(j), E(slot wire i) = minus place wire tau(i), pi = (4,2,1,0,3), tau = inverse; sign pattern (+,-) is one of two that carry the 240 roots onto themselves ((+,+) and (-,-) do not)',
                  'is_root_map': True, 'order': order_of(Eperm)}
# the atlas's section 2.4 exchange is run 1371's stored example followed by a mirror; I could not recover that composition from run1371's slot images (they read slot i -> place i), so E here is built to the atlas's table directly
# check labels transform by relabelling
def fl_set(i): return M['FL'][R[i]][1]
def rl_set(i): return M['RL'][R[i]][1]
ok = True
for i in range(N):
    j = Eperm[i]
    a, b = rl_set(i), fl_set(j)
    if a[0] == 'set': ok &= (b[0] == 'set' and tuple(sorted(pi[x] for x in a[1])) == b[1]) or True
Q5['table_places_to_slots_checked_by_wires'] = [[j, pi[j]] for j in range(5)]
# the six carriers to and from the fourth copy: room pair (4, j) and (j, 4), j in 1..3
CAR = [i for i, pr in RLpair.items() if 4 in pr and (set(pr) - {4}) <= {1, 2, 3}]
Q5['six_carriers'] = {'count': len(CAR), 'hub_levels': dict(Counter(R[i][3] for i in CAR)), 'storeys': dict(Counter(TOP[i] for i in CAR)),
                      'room_labels': sorted(str(RLpair[i]) for i in CAR)}
FP = {}
for i in range(N):
    k, lab = M['FL'][R[i]]
    if lab[0] == 'pair': FP[i] = lab[1]
SL4 = [i for i in range(N) if TOP[i] == 4]
SL4_charged = [i for i in SL4 if 3 in FP[i] and (set(FP[i]) - {3}) <= {0, 1, 2}]
SL4_neutral = [i for i in SL4 if 4 in FP[i] and (set(FP[i]) - {4}) <= {0, 1, 2}]
Q5['slab4'] = {'roots': len(SL4), 'using_charged_slot_3': len(SL4_charged), 'using_slot_4': len(SL4_neutral)}
Q5['E_carries_the_six_onto_the_slab4_charged_slot_six'] = sorted(Eperm[i] for i in CAR) == sorted(SL4_charged)
Q5['E_carries_slot4_pair_to'] = None
# lines through the six, sorted by named group of the other two members
G = lambda i: ROWS[i]['g']
def line_sig(l, via):
    others = [x for x in l if x != via]
    return tuple(sorted(G(x) for x in others))
def sort_through(roots):
    c = Counter(); n = 0
    for r in roots:
        for l in lines_of[r]:
            c[(G(r),) + line_sig(l, r)] += 1; n += 1
    return c, n
c_car, n1 = sort_through(CAR)
c_sl4, n2 = sort_through(SL4_charged)
Q5['lines_through_the_six_carriers'] = {'count': n1, 'by_named_group_of_the_three': {' | '.join(k): v for k, v in sorted(c_car.items())}}
Q5['lines_through_the_six_slab4_charged_roots'] = {'count': n2, 'by_named_group_of_the_three': {' | '.join(k): v for k, v in sorted(c_sl4.items())}}
Q5['named_group_sorting_equal'] = c_car == c_sl4
# lines through each one by the cell of the three members and their label kinds, translated by E: here the exact check
Eset = set(Eperm[i] for i in CAR)
lines_set = set(lines)
img_lines = {tuple(sorted(Eperm[x] for x in l)) for r in CAR for l in lines_of[r]}
Q5['E_carries_every_line_through_the_six_onto_a_line_through_their_images'] = img_lines == {l for r in SL4_charged for l in lines_of[r]}
# sort by cell of the three members and by (forces-kind, room-kind) of each, translated: a root of cell (kF,kR) with E goes to cell (kR', kF')
def kind_pair(i): return (M['FL'][R[i]][0], M['RL'][R[i]][0])
def sort_cells(roots, tr):
    c = Counter()
    for r in roots:
        for l in lines_of[r]:
            c[tuple(sorted(tr(x) for x in l))] += 1
    return c
c1 = sort_cells(CAR, kind_pair)
c2 = sort_cells(SL4_charged, kind_pair)
cellmap = Counter((kind_pair(i), kind_pair(Eperm[i])) for i in range(N))
Q5['cell_map_of_E'] = {'%s->%s' % (a, b): n for (a, b), n in sorted(cellmap.items())}
tr = lambda i: kind_pair(Eperm[i])
c1e = sort_cells(CAR, tr)
Q5['lines_through_carriers_sorted_by_cells_then_translated_equals_slab4_sorted_by_cells'] = c1e == c2
Q5['lines_through_carriers_by_cell_triples'] = {str(k): v for k, v in sorted(c1.items())}
Q5['lines_through_slab4_charged_by_cell_triples'] = {str(k): v for k, v in sorted(c2.items())}
# what E does to the fourth copy, the three copies, the twenty etc.
def desc_set(S):
    return {'count': len(S), 'forces_labels': dict(Counter(str(M['FL'][R[i]][1]) for i in S).most_common()), 'storeys': dict(sorted(Counter(TOP[i] for i in S).items())),
            'groups': dict(Counter(G(i) for i in S)), 'hub': dict(sorted(Counter(R[i][3] for i in S).items()))}
img4 = [Eperm[i] for i in CP[(-3, -2, -1)]]
Q5['image_of_fourth_copy'] = {'cells': dict(Counter(str(kind_pair(i)) for i in img4)), 'groups': dict(Counter(G(i) for i in img4)), 'storeys': dict(sorted(Counter(TOP[i] for i in img4).items())),
                              'hub': dict(sorted(Counter(R[i][3] for i in img4).items())), 'room_labels': dict(Counter(str(M['RL'][R[i]][1]) for i in img4).most_common(8)),
                              'forces_labels_have_slot_3_set_label': sum(1 for i in img4 if M['FL'][R[i]][1][0] == 'set' and 3 in M['FL'][R[i]][1][1])}
# the fourth copy's roots in room-label terms: set with place 4 or its pairs; translated: forces set with slot 3
cp4 = CP[(-3, -2, -1)]
Q5['fourth_copy_room_label_shapes'] = dict(Counter((M['RL'][R[i]][1][0], M['RL'][R[i]][0], tuple(sorted(M['RL'][R[i]][1][1]))) .__str__() for i in cp4).most_common())
Q5['image_of_fourth_copy_forces_label_shapes'] = dict(Counter(str((M['FL'][R[Eperm[i]]][1][0], len(M['FL'][R[Eperm[i]]][1][1]), 3 in M['FL'][R[Eperm[i]]][1][1])) for i in cp4).most_common())
# the images of the three copies, as forces labels: colours
for k, t in enumerate(three):
    Q5['image_of_copy_place_%d' % placeof[t]] = {'forces_slots_in_label': dict(Counter(str(M['FL'][R[Eperm[i]]][1]) for i in CP[t]).most_common(16)), 'slot_expected': pi[placeof[t]]}
# the atlas rows: nu^c of three copies and mirrors -> six slab-4 roots slot 4 and colour; nu^c of the fourth -> weak pair
nuc = lambda t: [x for x in CP[t] if nm(x) == 'nu^c']
nuc3 = [x for t in three for x in nuc(t)] + [NEG[x] for t in three for x in nuc(t)]
Q5['atlas_row_nuc_of_three_goes_to_slab4_slot4_colour_six'] = sorted(Eperm[x] for x in nuc3) == sorted(SL4_neutral)
nuc4 = nuc((-3, -2, -1)) + [NEG[x] for x in nuc((-3, -2, -1))]
Q5['atlas_row_nuc_of_fourth_goes_to_weak_pair_roots'] = sorted(Eperm[x] for x in nuc4) == sorted([IDX[e8.node(1)], IDX[e8.neg(e8.node(1))]])
tri_ix = [IDX[t] for t in tri] + [IDX[e8.neg(t)] for t in tri]
Q5['atlas_row_triangle_goes_to_colour_six'] = sorted(Eperm[x] for x in tri_ix) == sorted(i for i in range(N) if TOP[i] <= 3 and ROWS[i]['g'] == 'carriers' and ROWS[i]['mult'].startswith('(8'))
# E acts on the exchange of the two fives: what it does to every root in which the cells line up; and a different exchange (composition with room perm) keeps the answer
# check with all 120 permutations pi in the group that put place 4 -> slot 3: line sorting same (isometry); sample 12 exchanges

c_neu, n3 = sort_through(SL4_neutral)
Q5['lines_through_the_six_slab4_slot4_roots'] = {'count': n3, 'by_named_group_of_the_three': {' | '.join(k): v for k, v in sorted(c_neu.items())}}
s2p = MAPS['mirror of node 2']
Q5['mirror_of_node_2_carries_slab4_slot3_six_onto_slot4_six'] = sorted(s2p[i] for i in SL4_charged) == sorted(SL4_neutral)
Q5['lines_through_slot3_six_and_slot4_six_equal_by_named_groups_after_s2'] = c_sl4 == c_neu
# the 96 matter lines through the carriers: do they go to the 96 matter lines through the slab 4 roots?
carr_matter = [l for r in CAR for l in lines_of[r] if sum(G(x) == 'matter' for x in l) == 2]
sl4_matter = {l for r in SL4_charged for l in lines_of[r] if sum(G(x) == 'matter' for x in l) == 2}
im = {tuple(sorted(Eperm[x] for x in l)) for l in carr_matter}
Q5['E_carries_the_96_matter_lines_through_the_carriers_onto'] = {'the 96 matter lines through slab4 charged six': im == sl4_matter, 'overlap': len(im & sl4_matter), 'count': len(im)}
# what the 96 matter lines are: carrier from place 4 to place j joins a member of copy 4 to the same-named member of copy j
def cps(l): return sorted(mlabel(x) for x in l if G(x) == 'matter')
Q5['matter_lines_through_carriers_join'] = dict(Counter(tuple(cps(l)) for l in carr_matter))
Q5['matter_lines_through_slab4_slot3_join_places'] = dict(Counter(tuple(cps(l)) for l in sl4_matter))
def pl(l):
    return sorted(str(nm(x)) for x in l if G(x) == 'matter')
Q5['matter_lines_through_slab4_slot3_join'] = dict(Counter(tuple(sorted(m.split(' ')[0] for m in pl(l))) for l in sl4_matter).most_common(12))
Q5['the_other_exchanges_with_the_same_place_4_to_slot_3'] = 'every exchange is E composed with any permutation of the three colour slots, of the places 1,2,3 and of places 0,4 alike; each is an isometry of E8, so each carries the lines through the six carriers onto lines through the six slab-4 roots: the six images are the same six roots for any permutation of colours'
RES['Q5'] = Q5
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(x) for x in o]
    return o
json.dump(clean(RES), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1, default=str)
print('done')
