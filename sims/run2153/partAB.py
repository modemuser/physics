"""run2153 parts A and B: inside one pixel. The five places, growth to eight, the sorting, the tick; the pure tones
against the movers."""
from common import *
from math import comb
res = {}
log('pure tones: period 3:', len(P3), 'period 5 (f = 0):', len(P5), '+-u2:', len(PU), 'no drift (A = B = 0):', len(NODRIFT))
assert len(P3) == 6 and len(P5) == 20 and len(PU) == 2 and len(NODRIFT) == 26
assert sorted(NODRIFT) == sorted(P3 + P5)
# ---- A1. the five: all fives of roots with mutual product +1 kept as a set by W
five_chi = sorted(i for i in range(240) if DAYSUM[i] == -6)          # CRY-1677: the roots with day sum -6
assert len(five_chi) == 5 and all(PR[a, b] == 1 for a, b in itertools.combinations(five_chi, 2))
assert (R[five_chi].sum(0) == -BDAY).all()
# independent of the day sum: every 5-clique of product +1 that W permutes
adj = [set(np.nonzero(PR[i] == 1)[0]) for i in range(240)]
inv5 = set()
for r in range(240):
    o = orbit(r)
    if len(o) == 5 and all(PR[a, b] == 1 for a, b in itertools.combinations(o, 2)):
        inv5.add(frozenset(o))
log('fives of mutual product +1 that are one ring of the tick:', len(inv5), [sorted(s) for s in inv5])
neg5 = frozenset(int(NEG[i]) for i in five_chi)
res['A_fives_kept_by_tick'] = {'count': len(inv5), 'are_five_chi_and_opposites': inv5 == {frozenset(five_chi), neg5},
                               'five_chi_roots': [R[i].tolist() for i in five_chi], 'counts_EQ': cnt(COUNTS[i] for i in five_chi),
                               'day_sum': cnt(DAYSUM[i] for i in five_chi), 'sigma': cnt(SIGMA[i] for i in five_chi)}
H = orbit(five_chi[0]); assert sorted(H) == five_chi                 # h_0..h_4, W h_i = h_(i+1)
# NUCLEUS.md's definition, rebuilt: nucleon roots = product +1 with three places, 0 with two; closed fours; half sums
f3 = [r for r in range(240) if sorted(PR[r, H]) == [0, 0, 1, 1, 1]]
orb_f3 = cnt(RING[r] for r in f3)
# kinds: two rings of ten; a ring alternates kinds; kind = parity along the ring
rings10 = []
seen = set()
for r in f3:
    if r not in seen:
        o = orbit(r); seen |= set(o); rings10.append(o)
res['A_nucleon_roots'] = {'count': len(f3), 'ring_lengths': orb_f3, 'rings': len(rings10), 'day_sum': cnt(DAYSUM[r] for r in f3),
                          'sigma': cnt(SIGMA[r] for r in f3), 'counts_EQ': cnt(COUNTS[r] for r in f3)}
fours = [f for f in itertools.combinations(f3, 4) if all(PR[a, b] == 0 for a, b in itertools.combinations(f, 2))]
half = collections.Counter()
for f in fours:
    v = R[list(f)].sum(0)
    if (v % 2 == 0).all() and tuple(v // 2) in INDEX:
        half[INDEX[tuple(v // 2)]] += 1
res['A_closed_fours'] = {'count': len(fours), 'half_sum_roots': len(half), 'fours_per_root': cnt(half.values()),
                         'half_sums_are_the_five': sorted(half) == five_chi}
log('nucleon roots', len(f3), orb_f3, '| closed fours', len(fours), '| half-sum roots = the five chi:', sorted(half) == five_chi)

# ---- A2. growth
def grow(S):
    return [r for r in range(240) if r not in S and all(PR[r, h] == 1 for h in S)]
level = {frozenset(H)}; growth = {}
while level:
    m = len(next(iter(level)))
    growth[m] = {'sets': len(level), 'roots_that_can_join_one': cnt(len(grow(S)) for S in level)}
    level = {S | {r} for S in level for r in grow(S)}
res['A_growth'] = growth
log('growth', growth)
six = grow(H); ring6 = orbit(six[0]); assert sorted(ring6) == sorted(six)
res['A_joiners'] = {'count': len(six), 'one_ring_of': len(ring6),
                    'product_with_next': [int(PR[ring6[i], ring6[(i + 1) % 6]]) for i in range(6)],
                    'product_with_next_but_one': [int(PR[ring6[i], ring6[(i + 2) % 6]]) for i in range(6)],
                    'product_with_opposite': [int(PR[ring6[i], ring6[(i + 3) % 6]]) for i in range(3)],
                    'day_sum': cnt(DAYSUM[r] for r in six), 'sigma': [int(SIGMA[r]) for r in ring6], 'counts_EQ': cnt(COUNTS[r] for r in six),
                    'roots': [R[r].tolist() for r in ring6]}
S8 = [H + [ring6[0], ring6[2], ring6[4]], H + [ring6[1], ring6[3], ring6[5]]]
for S in S8:
    assert all(PR[a, b] == 1 for a, b in itertools.combinations(S, 2)) and not grow(S)
res['A_sets_of_eight'] = {'tick_sends_set0_to_set1': sorted(int(WPERM[r]) for r in S8[0]) == sorted(S8[1]),
                          'two_ticks_keep_set0': sorted(int(WPERM[WPERM[r]]) for r in S8[0]) == sorted(S8[0])}
# all sets of eight / five in the whole of E8 (count), by backtracking over cliques of the product +1 graph
def count_cliques(k):
    tot = 0
    def rec(cl, cand):
        nonlocal tot
        if len(cl) == k:
            tot += 1; return
        for c in sorted(cand):
            rec(cl + [c], {d for d in cand if d > c and d in adj[c]})
    rec([0], set(adj[0]))            # cliques holding root 0, any order of the rest
    return tot
maxc = {}
for k in (5, 8, 9):
    n0 = count_cliques(k); maxc[k] = {'holding_one_root': n0, 'all': n0 * 240 // k}
res['A_cliques_in_E8'] = maxc
log('sets of k roots with products +1 in all of E8:', maxc)

# ---- A3. the sorting on eight
def classify(S):
    S = list(S); out = {}
    for r in range(240):
        if r in S: out[r] = 'place'; continue
        if NEG[r] in S: out[r] = 'opposite of a place'; continue
        v = collections.Counter(int(x) for x in PR[r, S])
        assert set(v) <= {-1, 0, 1}
        p, n = v.get(1, 0), v.get(-1, 0)
        out[r] = 'mover' if (p, n) == (1, 1) else (f'fills {p}' if n == 0 else (f'against {n}' if p == 0 else f'mixed {p},{n}'))
    return out
sorting = []
for S in S8:
    cl = classify(S)
    by = collections.defaultdict(list)
    for r, c in cl.items(): by[c].append(r)
    movers = {sub(a, b) for a in S for b in S if a != b}
    assert movers == set(by['mover'])
    tab = {}
    for c, rs in sorted(by.items()):
        tab[c] = {'count': len(rs), 'day_sum_f': cnt(DAYSUM[r] for r in rs), 'sigma': cnt(SIGMA[r] for r in rs),
                  'counts_EQ': cnt(COUNTS[r] for r in rs), 'ring_length': cnt(RING[r] for r in rs), 'bit_period': cnt(BPER[r] for r in rs),
                  'tick_sends_to_class_on_this_set': cnt(cl[int(WPERM[r])] for r in rs),
                  'holds_period3': sum(r in P3 for r in rs), 'holds_period5': sum(r in P5 for r in rs), 'holds_u2': sum(r in PU for r in rs),
                  'holds_nucleon_roots': sum(r in f3 for r in rs)}
    sorting.append(tab)
    log('sorting:', {c: t['count'] for c, t in tab.items()})
res['A_sorting_on_eight'] = sorting
# two fill-three add to a fill-six; three to a place
cl = classify(S8[0]); F3 = [r for r in range(240) if cl[r] == 'fills 3']
two = collections.Counter(cl[idx(R[a] + R[b])] for a, b in itertools.combinations(F3, 2) if PR[a, b] == -1)
three = collections.Counter()
for a, b in itertools.combinations(F3, 2):
    if PR[a, b] == -1:
        ab = idx(R[a] + R[b])
        for c in F3:
            if c > b and PR[ab, c] == -1: three[cl[idx(R[ab] + R[c])]] += 1
res['A_sums_of_three_fillers'] = {'two': dict(two), 'three': dict(three)}
# the A8 picture: places and movers together are 72 roots = A8; three-fillers as triples of places
a8 = set(S8[0]) | {int(NEG[r]) for r in S8[0]} | {sub(a, b) for a in S8[0] for b in S8[0] if a != b}
trip = collections.Counter(tuple(i for i, h in enumerate(S8[0]) if PR[r, h] == 1) for r in F3)
res['A_A8_picture'] = {'places_opposites_movers': len(a8), 'three_fillers_are_all_56_triples_once': len(trip) == 56 and set(trip.values()) == {1},
                       'three_filler_formula_checked': all((3 * R[r] == R[[S8[0][i] for i in t]].sum(0) * 3 - R[S8[0]].sum(0)).all() for r in F3 for t in [tuple(i for i, h in enumerate(S8[0]) if PR[r, h] == 1)]),
                       'sum_of_eight_norm': int(R[S8[0]].sum(0) @ C8 @ R[S8[0]].sum(0)), 'sum_of_eight_divisible_by_9': bool((R[S8[0]].sum(0) % 9 == 0).all()),
                       'sum_of_eight_divisible_by_3': bool((R[S8[0]].sum(0) % 3 == 0).all())}
# closed threes on k places (NUCLEUS.md's count): close the set under the bracket, count triples of chronons
def close(S):
    S = set(S)
    while True:
        new = {int(NEG[a]) for a in S}
        for a in S:
            for b in S:
                if PR[a, b] == -1: new.add(idx(R[a] + R[b]))
                elif PR[a, b] == 1: new.add(idx(R[a] - R[b]))
        if new <= S: return S
        S |= new
chi = lambda r: min(r, int(NEG[r]))
def lines(S):
    out = set()
    for a in S:
        for b in S:
            if PR[a, b] == -1:
                c = int(NEG[idx(R[a] + R[b])])
                if c in S: out.add(frozenset((chi(a), chi(b), chi(c))))
    return out
ct = {}
for k in range(2, 9):
    S = S8[0][:k]; cS = close(S)
    ct[k] = {'roots_reached': len(cS), 'closed_threes': len(lines(cS)), 'C(k+1,3)': comb(k + 1, 3), 'C(k,2)+C(k,3)': comb(k, 2) + comb(k, 3)}
res['A_closed_threes_on_k_places'] = ct
log('closed threes', ct)
# reach of the three-fillers by brackets (72, 72, 126, 240)
reach = {}
chain = [H, H + [ring6[0]], H + [ring6[0], ring6[2]], S8[0]]
for S in chain:
    f = [r for r in range(240) if r not in S and sum(PR[r, S] == 1) == 3 and set(PR[r, S].tolist()) <= {0, 1}]
    reach[len(S)] = {'three_fillers': len(f), 'C(m,3)': comb(len(S), 3), 'reach': len(close(f))}
res['A_reach_of_three_fillers'] = reach
log('reach', reach)
# the tick on the eight
res['A_tick_on_places'] = {'W_on_five': [H.index(int(WPERM[h])) for h in H], 'W_on_ring6': [ring6.index(int(WPERM[r])) for r in ring6],
                           'W2_on_three_of_set0': [S8[0].index(int(WPERM[WPERM[r]])) for r in S8[0][5:]],
                           'levels_a_day': {'five': cnt(DAYSUM[h] for h in H), 'six': cnt(DAYSUM[r] for r in ring6)}}

# ---- B. the pure tones against the movers
B = {}
for s, S in enumerate(S8):
    five, three = S[:5], S[5:]
    m55 = {sub(a, b) for a in five for b in five if a != b}
    m33 = {sub(a, b) for a in three for b in three if a != b}
    m53 = {sub(a, b) for a in five for b in three} | {sub(b, a) for a in five for b in three}
    assert len(m55) == 20 and len(m33) == 6 and len(m53) == 30
    desc = lambda rs: {'count': len(rs), 'day_sum_f': cnt(DAYSUM[r] for r in rs), 'sigma': cnt(SIGMA[r] for r in rs), 'counts_EQ': cnt(COUNTS[r] for r in rs),
                       'ring_length': cnt(RING[r] for r in rs), 'bit_period': cnt(BPER[r] for r in rs), 'A_odd,B_even': cnt((int(A_ODD[r]), int(B_EVEN[r])) for r in rs)}
    cl = classify(S)
    B[f'set{s}'] = {'within_five': desc(m55), 'within_three': desc(m33), 'between': desc(m53),
                    'period5_roots_equal_movers_within_five': m55 == set(P5), 'period3_roots_equal_movers_within_three': m33 == set(P3),
                    'no_drift_26_equal_within_five_and_three': (m55 | m33) == set(NODRIFT),
                    'u2_class': {str(R[r].tolist()): cl[r] for r in PU},
                    'u2_products_with_five': [[int(PR[r, h]) for h in five] for r in PU], 'u2_products_with_three': [[int(PR[r, h]) for h in three] for r in PU],
                    'between_signed': {'five_minus_three': desc([sub(a, b) for a in five for b in three]), 'three_minus_five': desc([sub(b, a) for a in five for b in three])}}
    B[f'set{s}']['m33'] = sorted(m33)
B['same_six_within_three_for_both_sets'] = B['set0'].pop('m33') == B['set1'].pop('m33')
B['u2_is_difference_of_opposite_joiners'] = [[R[sub(ring6[i], ring6[(i + 3) % 6])].tolist(), int(SIGMA[sub(ring6[i], ring6[(i + 3) % 6])])] for i in range(6)]
# differences of neighbours on the ring of six are not roots (product 0): norm 4
B['difference_of_neighbouring_joiners_norm'] = int((R[ring6[0]] - R[ring6[1]]) @ C8 @ (R[ring6[0]] - R[ring6[1]]))
# CRY-975: the still A4 = roots orthogonal to all movers within the five
still = [r for r in range(240) if all(PR[r, m] == 0 for m in P5)]
B['still_A4'] = {'count': len(still), 'holds_period3': all(r in still for r in P3), 'holds_u2': all(r in still for r in PU),
                 'holds_joiners_and_opposites': sum((r in still) for r in six) , 'twelve_others_are_joiners_and_opposites': sorted(set(still) - set(P3) - set(PU)) == sorted(six + [int(NEG[r]) for r in six]),
                 'products_with_five': cnt(tuple(PR[r, H].tolist()) for r in still)}
# every class of the sorting: (sigma, f) classes and pure tones are given in A_sorting_on_eight
res['B'] = B
log('B:', json.dumps({k: (v if not isinstance(v, dict) else {kk: vv for kk, vv in v.items() if not isinstance(vv, dict) or kk in ('u2_class',)}) for k, v in B.items()}, default=str)[:3000])
for s in (0, 1):
    for k in ('within_five', 'within_three', 'between'):
        log(s, k, B[f'set{s}'][k])
save('AB', res)
np.save(os.path.join(HERE, 'sets.npy'), np.array(S8))
