"""run2157: eight places inside E8 and the closure series (notes/NUCLEUS.md, sections 4 and 5), one exact run.

Everything is integers on E8's 240 roots, built from physics/ (the tick W, theta); src/python/physics/engine.py is imported only to
assert that its tick and bit are core's.  Run from the repo root:

    PYTHONPATH=. .venv/bin/python sims/run2157/run.py > sims/run2157/out.txt

Words (the discussion's): a PLACE is one of a set of roots with product +1 two by two; a MOVER is the difference of
two places; a root FILLS k places if its product is +1 with k of them and 0 with the rest, and is AGAINST k if -1.
"""
import sys, os, json, time, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, REPO)
from math import comb
import numpy as np
from physics import e8, tick

T0 = time.time()
RES = {}
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
G = (R @ C8 @ R.T).astype(np.int64)                     # <a, b>
INDEX = e8.INDEX
idx = lambda v: INDEX[tuple(int(t) for t in v)]
NEG = [idx(-R[i]) for i in range(240)]
TH = idx(e8.THETA)
N240 = range(240)
assert len(R) == 240 and all(G[i, i] == 2 for i in N240)


def section(t):
    print('\n' + '=' * 110 + '\n' + t + '\n' + '=' * 110)


def grow(S):
    """roots with product +1 with every member of S"""
    return [r for r in N240 if r not in S and all(G[r, h] == 1 for h in S)]


def cls(r, S):
    """class of a root over the set S of places: 'place', 'opp', or (fills, against)"""
    if r in S: return 'place'
    if NEG[r] in S: return 'opp'
    p = [int(G[r, h]) for h in S]
    assert all(x in (-1, 0, 1) for x in p)
    return (p.count(1), p.count(-1))


def profile(S):
    return collections.Counter(cls(r, S) for r in N240)


def fillers(S, k=3):
    return [r for r in N240 if cls(r, S) == (k, 0)]


def close(S):
    """closure under the bracket: product -1 -> the sum, +1 -> the difference, and opposites"""
    S = set(S)
    while True:
        new = set()
        for a in S:
            new.add(NEG[a])
            for b in S:
                g = G[a, b]
                if g == -1: new.add(idx(R[a] + R[b]))
                elif g == 1: new.add(idx(R[a] - R[b]))
        if new <= S: return S
        S |= new


def perp(X):
    return [r for r in N240 if all(G[r, x] == 0 for x in X)]


def tick_tables(order):
    W = np.array(tick.tick_matrix(order), dtype=np.int64)
    WP = [idx(W @ R[i]) for i in N240]
    BITS = np.array([tick.bits(r, order) for r in e8.ROOTS])          # g_t = <W^t a, theta>
    F = BITS.sum(1)                                                    # the day sum f
    return WP, BITS, F


def orbit(WP, r):
    o = [r]
    while WP[o[-1]] != r: o.append(WP[o[-1]])
    return o


# =====================================================================================================================
section('0. The tick, the five places, the kinds (standard order); the engine is core')
WP, BITS, F = tick_tables(tick.STANDARD_ORDER)
assert (BITS[:, 0] == G[:, TH]).all()
try:
    sys.path.insert(0, os.path.join(REPO, 'holodeck'))
    from physics import engine as ENG
    assert [int(v) for v in ENG.WPERM] == WP and [int(v) for v in ENG.BIT] == [int(G[i, TH]) for i in N240]
    assert (np.array(ENG.R, dtype=np.int64) == R).all()
    print('src/python/physics/engine.py: WPERM, BIT and the order of the roots are core\'s: True')
    RES['engine_is_core'] = True
except ImportError as ex:
    print('engine not imported:', ex); RES['engine_is_core'] = None

rings = collections.Counter(len(orbit(WP, r)) for r in N240)
print('rings of the tick on the 240 roots (length: roots):', sorted(rings.items()))
five_rings = [sorted(orbit(WP, r)) for r in N240 if len(orbit(WP, r)) == 5]
five_rings = [list(x) for x in {tuple(x) for x in five_rings}]
plus = [x for x in five_rings if all(G[a, b] == 1 for a, b in itertools.combinations(x, 2))]
print('rings of five:', len(five_rings), '| with product +1 two by two:', len(plus), '| their day sums:', [sorted(set(int(F[r]) for r in x)) for x in plus])
assert len(plus) == 2
H = next(x for x in plus if F[x[0]] < 0)
assert sorted(NEG[h] for h in H) == sorted(next(x for x in plus if F[x[0]] > 0))
assert all(F[h] == -6 for h in H)
print('the five places (day sum -6 each; the other such ring is their opposites):')
for h in orbit(WP, H[0]): print('   ', tuple(int(v) for v in R[h]))
RES['five_places'] = [[int(v) for v in R[h]] for h in orbit(WP, H[0])]

# the discussion's kinds, rebuilt exactly: nucleon roots fill three of the five; kind by the bits on even and odd ticks
NUC = fillers(H, 3)
assert len(NUC) == 20 and profile(H)[(3, 0)] == 20


def EO(r):                                             # as holodeck/nucleus_probes/rates.py: s = W r first
    g = [int(BITS[r][(t + 1) % 30]) for t in range(30)]
    return (sum(g[0::2]), sum(g[1::2]))


eo = collections.Counter(EO(r) for r in NUC)
print('the 20 roots that fill three of the five: (bits on even, on odd ticks, counted from the tick after):', dict(eo))
PR = [r for r in NUC if EO(r) == (-9, 6)]; NR = [r for r in NUC if EO(r) == (6, -9)]
assert len(PR) == 10 and len(NR) == 10
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
u2 = idx(U2); assert WP[u2] == NEG[u2]
SIG = (R @ C8 @ U2).astype(np.int64)
print('sigma = <a, u2> (u2 the root the tick reverses): proton roots', sorted(set(int(SIG[r]) for r in PR)), '| neutron roots', sorted(set(int(SIG[r]) for r in NR)),
      '| day sums: protons', sorted(set(int(F[r]) for r in PR)), 'neutrons', sorted(set(int(F[r]) for r in NR)))
assert len(set(int(SIG[r]) for r in PR)) == 1 and len(set(int(SIG[r]) for r in NR)) == 1 and SIG[PR[0]] == -SIG[NR[0]]
RES['kind_is_sign_of_sigma'] = {'proton': int(SIG[PR[0]]), 'neutron': int(SIG[NR[0]])}
EL = [NEG[r] for r in PR]; NU = [NEG[r] for r in NR]
# the discussion's construction of the places: closed fours (two proton, two neutron roots, product 0 two by two)
fours = [(a, b, c, d) for a, b in itertools.combinations(PR, 2) for c, d in itertools.combinations(NR, 2)
         if all(G[x, y] == 0 for x, y in itertools.combinations((a, b, c, d), 2))]
half = collections.Counter()
for f in fours:
    v = R[list(f)].sum(0); assert (v % 2 == 0).all(); half[idx(v // 2)] += 1
print('closed fours:', len(fours), '| half their sum is a root, the roots:', len(half), '| fours a root:', sorted(set(half.values())), '| they are the five places:', sorted(half) == sorted(H))
assert len(fours) == 30 and sorted(half) == sorted(H) and set(half.values()) == {6}
ch = {tuple(R[p] - R[n]) for p in PR for n in NR if G[p, n] == 1}
print('changer c = proton root - neutron root of the same slot (product +1): distinct roots', len(ch), '| it is +-u2:', {tuple(U2), tuple(-U2)} >= ch)
_c = idx(R[PR[0]] - R[next(n for n in NR if G[PR[0], n] == 1)])
print('   c = p - n is', '+u2' if _c == u2 else '-u2', '| its product with every proton root:', sorted(set(int(G[_c, p]) for p in PR)), '| with every neutron root:', sorted(set(int(G[_c, n]) for n in NR)),
      '| (the write-up has these two signs the other way round)')
RES['changer_products'] = {'with_protons': sorted(set(int(G[_c, p]) for p in PR)), 'with_neutrons': sorted(set(int(G[_c, n]) for n in NR)), 'c_is': '+u2' if _c == u2 else '-u2'}
RES['changer_is_u2'] = bool({tuple(U2), tuple(-U2)} >= ch) and len(ch) == 1

# =====================================================================================================================
section('1. Which roots can join the five places')
levels = {5: {frozenset(H)}}
for m in range(5, 9):
    nxt = set()
    for S in levels[m]:
        for r in grow(S): nxt.add(S | {r})
    levels[m + 1] = nxt
joinc = {m: sorted(collections.Counter(len(grow(S)) for S in levels[m]).items()) for m in range(5, 9)}
for m in range(5, 9):
    print(f'{m} places: {len(levels[m])} sets; roots that can join one set: (how many: sets) {joinc[m]}')
print('sets of nine:', len(levels[9]))
assert len(levels[5]) == 1 and joinc[5] == [(6, 1)]
assert len(levels[6]) == 6 and joinc[6] == [(3, 6)]
assert len(levels[7]) == 9 and joinc[7] == [(0, 3), (1, 6)]
assert len(levels[8]) == 2 and joinc[8] == [(0, 2)] and len(levels[9]) == 0
RES['join'] = {str(m): {'sets': len(levels[m]), 'joiners': joinc[m]} for m in range(5, 9)}
SIX = grow(H)
EIGHTS = sorted(levels[8], key=lambda S: sorted(S))
sevens_ext = [S for S in levels[7] if grow(S)]; sevens_dead = [S for S in levels[7] if not grow(S)]

# =====================================================================================================================
section('2. Three-fillers and all classes, for EVERY set of 5, 6, 7, 8 places grown from the five')
RES['classes'] = {}
for m in range(5, 9):
    profs = collections.Counter()
    for S in levels[m]:
        p = profile(S)
        profs[tuple(sorted((str(k), v) for k, v in p.items()))] += 1
    print(f'{m} places, C({m},3) = {comb(m, 3)}: distinct profiles over the {len(levels[m])} sets: {len(profs)}')
    for pr, n in profs.items():
        d = dict(pr)
        print(f'    {n} set(s): three-fillers {d.get("(3, 0)", 0)} | ' + ', '.join(f'{k}: {v}' for k, v in sorted(d.items())))
    RES['classes'][str(m)] = [{'sets': n, 'profile': dict(pr)} for pr, n in profs.items()]
tf = {m: sorted(set(len(fillers(S)) for S in levels[m])) for m in range(5, 9)}
print('three-fillers by number of places:', tf)
assert tf == {5: [20], 6: [20], 7: [0, 35], 8: [56]}
assert all(len(fillers(S)) == 35 for S in sevens_ext) and all(len(fillers(S)) == 0 for S in sevens_dead)
print('   seven places: 35 on the six sevens that take an eighth place; NONE on the three sevens that take no eighth')
RES['three_fillers'] = {'5': 20, '6': 20, '7 (the six sevens inside an eight)': 35, '7 (the three sevens with no eighth)': 0, '8': 56}
_o6 = orbit(WP, SIX[0])
for S in sevens_dead:
    a, b = sorted(S - set(H)); d = tuple(int(v) for v in R[a] - R[b])
    print('   a seven with no eighth adds two joiners', abs(_o6.index(a) - _o6.index(b)), 'apart on the ring of six; their difference is +-u2:', d in (tuple(U2), tuple(-U2)))
    assert abs(_o6.index(a) - _o6.index(b)) == 3 and d in (tuple(U2), tuple(-U2))
for S in sevens_ext:
    a, b = sorted(S - set(H)); assert abs(_o6.index(a) - _o6.index(b)) in (2, 4)
for S in EIGHTS:
    p = profile(S)
    assert p == {'place': 8, 'opp': 8, (3, 0): 56, (0, 3): 56, (6, 0): 28, (0, 6): 28, (1, 1): 56}, p
print('on both sets of eight: 8 places, 8 opposites, 56 fill three, 56 against three, 28 fill six, 28 against six, 56 with +1 on one and -1 on another: True')
for S in EIGHTS:
    mov = {idx(R[a] - R[b]) for a in S for b in S if a != b}
    assert mov == {r for r in N240 if cls(r, S) == (1, 1)} and len(mov) == 56
    # grade = (1/3) sum_k <a, h_k>
    gr = collections.Counter(int(sum(G[r, h] for h in S)) for r in N240)
    assert all(k % 3 == 0 for k in gr) and {k // 3: v for k, v in gr.items()} == {3: 8, 2: 28, 1: 56, 0: 56, -1: 56, -2: 28, -3: 8}
print('the 56 with one each way are exactly the 56 movers h_i - h_j; grade (1/3) sum_k <a, h_k> = 3, 2, 1, 0, -1, -2, -3 on 8, 28, 56, 56, 56, 28, 8 roots')
print('   (with the 8 of the rank at grade 0: 8 + 28 + 56 + 64 + 56 + 28 + 8 = 248)')
# which grading: w = (1/3) sum of the eight is a lattice vector of norm 8; its dominant image pairs (0,1,0,0,0,0,0,0) with the simple roots
for S in EIGHTS:
    s3 = R[sorted(S)].sum(0); assert (s3 % 3 == 0).all()
    w = s3 // 3; assert int(w @ C8 @ w) == 8
    for _ in range(200):
        pr = [int(w @ C8[k]) for k in range(8)]
        neg = [k for k in range(8) if pr[k] < 0]
        if not neg: break
        w = w - pr[neg[0]] * np.eye(8, dtype=np.int64)[neg[0]]
    print('   w = (1/3)(sum of the eight): norm 8; moved into the dominant chamber its products with the simple roots 1..8 are', pr)
    assert pr == [0, 1, 0, 0, 0, 0, 0, 0]
print('   so grade = <a, w> with w a Weyl image of the fundamental weight of node 2 (the node off the chain; removing it leaves A7; its mark in the highest root is 3)')
RES['grading'] = 'grade = <a, w>, w conjugate to the fundamental weight of node 2 (Bourbaki), the node whose removal leaves A7; grades -3..3'
RES['sorting_on_eight'] = {'movers': 56, 'fill3': 56, 'against3': 56, 'fill6': 28, 'against6': 28, 'places': 8, 'opposites': 8}

# sums of three-fillers
S8 = EIGHTS[0]; f3 = fillers(S8, 3)
pairs = collections.Counter(str(cls(idx(R[a] + R[b]), S8)) for a, b in itertools.combinations(f3, 2) if G[a, b] == -1)
trip = collections.Counter(); prods = collections.Counter(); probe = 0
for a, b, c in itertools.combinations(f3, 3):
    v = tuple(int(t) for t in R[a] + R[b] + R[c])
    if v in INDEX:
        trip[str(cls(INDEX[v], S8))] += 1; prods[tuple(sorted((int(G[a, b]), int(G[a, c]), int(G[b, c]))))] += 1
        if G[a, b] == -1 and G[a, c] + G[b, c] == -1: probe += 1
print('two three-fillers with product -1 add to:', dict(pairs))
print('three three-fillers (unordered) adding to a root: the root is', dict(trip), '| their products two by two:', dict(prods))
print('   the probe e9places.py counts only triples a < b < c with <a,b> = -1 (its loop order):', probe)
assert pairs == {'(6, 0)': 280} and trip == {'place': 840}
RES['sums'] = {'pairs_to_six_fillers': 280, 'triples_to_places_unordered': 840, 'triples_as_probe_counts': probe}

# =====================================================================================================================
section('3. What the three-fillers reach by brackets')
RES['closure_by_brackets'] = {}
reach = {}
for m in range(5, 9):
    out = collections.Counter()
    for S in levels[m]:
        X = close(fillers(S)); P = perp(X)
        if not X: out[(0, 0, False)] += 1; reach[S] = X; continue
        whole = sorted(perp(P)) == sorted(X) if P else len(X) == 240
        out[(len(X), len(P), whole)] += 1
        reach[S] = X
    print(f'{m} places: (roots reached, roots orthogonal to all of them, the reached are ALL roots orthogonal to those): sets', dict(out))
    RES['closure_by_brackets'][str(m)] = [{'reached': k[0], 'orthogonal_roots': k[1], 'is_full_orthogonal_complement': k[2], 'sets': v} for k, v in out.items()]
assert all(len(reach[S]) == 72 for S in levels[5] | levels[6]) and all(len(reach[S]) == 126 for S in sevens_ext) and all(len(reach[S]) == 0 for S in sevens_dead) and all(len(reach[S]) == 240 for S in levels[8])
X5 = reach[frozenset(H)]
print('the 72 on five places: orthogonal roots', sorted(tuple(int(v) for v in R[r]) for r in perp(X5))[:3], '... (6: an A2);',
      'the same 72 as on a six:', [reach[S] == X5 for S in sorted(levels[6], key=sorted)])
for S in sevens_ext:
    P = perp(reach[S]); g = grow(S)
    print('   a seven: the 126 are the roots orthogonal to one root; that root is the eighth place or its opposite:', (g[0] in P) if g else 'no eighth place; it is ' + str(tuple(int(v) for v in R[P[0]])), '| sigma, f of it:', int(SIG[P[0]]), int(F[P[0]]))
print('the 72 = places 5 + opposites 5 + 20 nucleon roots + 20 opposites + 20 movers + 2 (the changer +-u2):',
      sorted(X5) == sorted(set(H) | {NEG[h] for h in H} | set(NUC) | {NEG[r] for r in NUC} | {idx(R[a] - R[b]) for a in H for b in H if a != b} | {u2, NEG[u2]}))

# =====================================================================================================================
section('4. The tick on the joiners and on the two sets of eight; frames a day')
o6 = orbit(WP, SIX[0])
assert sorted(o6) == sorted(SIX)
print('the six joiners are one ring of the tick, length', len(o6))
print('   products with the next', [int(G[o6[i], o6[(i + 1) % 6]]) for i in range(6)], '| next but one', [int(G[o6[i], o6[(i + 2) % 6]]) for i in range(6)], '| the opposite one', [int(G[o6[i], o6[i + 3]]) for i in range(3)])
assert all(G[o6[i], o6[(i + 1) % 6]] == 0 and G[o6[i], o6[(i + 2) % 6]] == 1 for i in range(6)) and all(G[o6[i], o6[i + 3]] == 1 for i in range(3))
for S in EIGHTS:
    add = sorted(o6.index(r) for r in S - set(H))
    img = frozenset(WP[r] for r in S); img2 = frozenset(WP[WP[r]] for r in S)
    three = sorted(S - set(H))
    cyc = len(orbit([WP[WP[r]] for r in N240], three[0]))
    print(f'   a set of eight adds the joiners at ring positions {add} | one tick sends it to the other set: {img in levels[8] and img != S} | two ticks keep it: {img2 == S} | two ticks turn its three added places in a ring of {cyc}')
    assert add in ([0, 2, 4], [1, 3, 5]) and img != S and img in levels[8] and img2 == S and cyc == 3
print('frames moved in a day (day sum f): the five places', sorted(int(F[h]) for h in H), '| the six joiners', sorted(int(F[r]) for r in SIX), '| sigma of the joiners round the ring', [int(SIG[r]) for r in o6])
assert all(F[h] == -6 for h in H) and all(F[r] == -5 for r in SIX)
RES['tick'] = {'ring_of_six': True, 'eights_exchanged_each_tick': True, 'two_ticks_turn_the_three': True, 'frames_a_day_five': -6, 'frames_a_day_six': -5}
# the sum of a set of eight and the grade (CRY-1834's identity, rechecked)
for S in EIGHTS:
    s = R[sorted(S)].sum(0); B = np.array(tick.day_vector(), dtype=np.int64)
    sg = [e for e in (1, -1) if (2 * s == -3 * (B + e * U2)).all()]
    assert len(sg) == 1 and all(2 * int(sum(G[r, h] for h in S)) // 3 == -(int(F[r]) + sg[0] * int(SIG[r])) for r in N240)
print('recheck of CRY-1834: sum of the eight = -(3/2)(b +- u2); grade = -(f +- sigma)/2 on the two sets: True')

# =====================================================================================================================
section('5. The kinds as levels')
RES['kinds'] = []
for S in EIGHTS:
    row = {nm: dict(collections.Counter(str(cls(r, S)) for r in X)) for nm, X in (('proton', PR), ('neutron', NR), ('electron', EL), ('neutrino', NU), ('changer', [u2, NEG[u2]]))}
    print('   a set of eight (sign of sigma of its three added places:', sorted(set(int(SIG[r]) for r in S - set(H))), '):', row)
    RES['kinds'].append(row)
a, b = RES['kinds']
assert {a['neutron'].get('(3, 0)'), a['proton'].get('(3, 0)')} == {10, None} and a['proton'] == b['neutron'] and a['neutron'] == b['proton']
assert all(set(x[k]) <= {'(3, 0)', '(6, 0)'} for x in (a, b) for k in ('proton', 'neutron'))
dp = collections.Counter(idx(R[p] + R[n]) for p in PR for n in NR if G[p, n] == -1)
print('a proton root and a neutron root with product -1 add to a place:', sorted(dp) == sorted(H), '| ways a place:', sorted(set(dp.values())))
assert sorted(dp) == sorted(H) and set(dp.values()) == {6}

# =====================================================================================================================
section('6. The closure series: what is counted')
series = [2 * (comb(m, 3) + m - 1) for m in range(2, 11)]
print('2 [C(m,3) + m - 1], m = 2..10:', series, '| n (n^2 + 5) / 3, n = 1..9:', [n * (n * n + 5) // 3 for n in range(1, 10)])
print('2 [C(n,1) + C(n,2) + C(n,3)], n = 1..9:', [2 * (n + comb(n, 2) + comb(n, 3)) for n in range(1, 10)])
assert series == [n * (n * n + 5) // 3 for n in range(1, 10)] == [2 * (n + comb(n, 2) + comb(n, 3)) for n in range(1, 10)]
assert series[:8] == [2, 6, 14, 28, 50, 82, 126, 184]
print('measured magic numbers (from the write-up; not fitted to): 2, 8, 20, 28, 50, 82, 126; the series has 6 and 14 where the table has 8 and 20')
# (a) the write-up's reading: C(m,3) = three-fillers on m places
print('\n(a) three-fillers on m places against C(m,3):')
for m in range(2, 10):
    if m < 5:
        got = sorted(set(sum(1 for r in NR if all(G[r, h] == 1 for h in T)) for T in itertools.combinations(H, 3)))
        sub = sorted(set(sum(1 for r in NR if sum(1 for h in T if G[r, h] == 1) == 3) for T in itertools.combinations(H, m)))
        note = f'on m of the five: neutron roots with all three filled places among the m: {sub}; proton roots the same: ' + str(sorted(set(sum(1 for r in PR if sum(1 for h in T if G[r, h] == 1) == 3) for T in itertools.combinations(H, m))))
    elif m <= 8:
        note = f'three-fillers {tf[m][-1]}' + (' = 2 C(5,3), ten of each kind' if m == 5 else '') + (' on the six sevens inside an eight, 0 on the three others' if m == 7 else '')
    else:
        note = 'no set of nine places exists; C(9,3) = 84 is not a count of three-fillers on places'
    print(f'    m = {m}: C(m,3) = {comb(m, 3):3d}, m - 1 = {m - 1}, series {2 * (comb(m, 3) + m - 1):3d} | {note}')

# (b) one, two or three places of a set of eight name every root that is not a mover
print('\n(b) roots named by one, two or three places:')
NAMED = {}
for S in EIGHTS:
    lab = {}
    for r in N240:
        c = cls(r, S)
        if c == 'place': lab[r] = frozenset([r])
        elif c == 'opp': lab[r] = frozenset([NEG[r]])
        elif c == (3, 0): lab[r] = frozenset(h for h in S if G[r, h] == 1)
        elif c == (0, 3): lab[r] = frozenset(h for h in S if G[r, h] == -1)
        elif c == (6, 0): lab[r] = frozenset(h for h in S if G[r, h] == 0)       # the pair it leaves empty
        elif c == (0, 6): lab[r] = frozenset(h for h in S if G[r, h] == 0)
    assert len(lab) == 184 == 240 - 56
    by = collections.Counter(lab.values())
    assert set(by.values()) == {2}                                               # each label: one root and its opposite
    assert {len(k) for k in by} == {1, 2, 3} and collections.Counter(len(k) for k in by) == {1: 8, 2: 28, 3: 56}
    # in vectors: place h_i; pair-root +-(h_i + h_j - s/3); triple-root +-(h_i + h_j + h_k - s/3), s the sum of the eight
    s = R[sorted(S)].sum(0)
    for r, L in lab.items():
        v = 3 * R[sorted(L)].sum(0) - (s if len(L) > 1 else 0)
        assert (v == 3 * R[r]).all() or (v == -3 * R[r]).all()
    NAMED[S] = lab
    counts = []
    for n in range(1, 9):
        vals = {sum(1 for r, L in lab.items() if L <= frozenset(T)) for T in itertools.combinations(sorted(S), n)}
        assert len(vals) == 1; counts.append(vals.pop())
    print('   a set of eight: roots whose places all lie in a chosen n of the eight, n = 1..8 (the same for every choice):', counts)
    assert counts == series[:8]
    Tfive = frozenset(H)
    inside = [r for r, L in lab.items() if L <= Tfive]
    kinds = collections.Counter('place' if r in H else 'opposite of a place' if NEG[r] in H else 'proton' if r in PR else 'neutron' if r in NR else 'electron' if r in EL else 'neutrino' if r in NU else '?' for r in inside)
    print('      n = 5, the five places of the tick:', len(inside), 'roots =', dict(kinds))
    assert len(inside) == 50 and '?' not in kinds
print('   every pair of the eight is the empty pair of exactly one six-filler, every triple the filled triple of exactly one three-filler;')
print('   root = h_i | +-(h_i + h_j - s/3) | +-(h_i + h_j + h_k - s/3), s = the sum of the eight places: asserted for all 184')
print('   steps of the series:', [series[0]] + [series[i] - series[i - 1] for i in range(1, 8)], '= N (N + 1) + 2, N = 0..7 =', [N * (N + 1) + 2 for N in range(8)], '(by hand: the textbook shell with spin-orbit, an oscillator shell N (N+1) less its 2N plus the 2N + 2 from above)')
print('   on the eight: the roots named with the n-th place in the name: 2 [1 + (n - 1) + C(n - 1, 2)]')
print('   so 2 [C(n,1) + C(n,2) + C(n,3)] is an exact count for n = 1..8 and 184 = 240 - 56 is every root that is not a mover; 258 > 240')
RES['series'] = {'values_m2_to_9': series[:8], 'named_by_places_n1_to_8': series[:8], 'at_eight': '184 = 240 - 56', 'at_five': '50 = 2 (5 places + 10 + 10 nucleon roots)'}

# (c) the 126 of seven places by brackets is NOT the 126 named by seven places
S = EIGHTS[0]
for S7 in [T for T in levels[7] if T < S][:1]:
    named7 = {r for r, L in NAMED[S].items() if L <= S7}
    X7 = reach[S7]
    cc = collections.Counter(str(cls(r, S)) for r in X7)
    print('\n(c) seven of the eight: the 126 named by them and the 126 reached by brackets (an E7) share', len(named7 & X7), 'roots; the E7 is, by class on the eight:', dict(cc))
    RES['two_126s_share'] = len(named7 & X7)

# (d) candidates for 'm - 1' (and for n = m - 1 read as m places): every class size, ranks, the ring, the stack
print('\n(d) what could count m - 1 on m places (m = 5..8): looked for the values m - 1 and 2 (m - 1)')
import sympy
cand = collections.defaultdict(dict)
for m in range(5, 9):
    for S in sorted(levels[m], key=sorted)[:1] + ([sevens_dead[0]] if m == 7 else []):
        tag = f'{m}' + (' (a seven with no eighth)' if S in sevens_dead else '')
        p = profile(S)
        mov = sorted({idx(R[a] - R[b]) for a in S for b in S if a != b})
        f3 = fillers(S)
        c = cand[tag]
        c['class sizes by (fill, against)'] = sorted(set(p.values()))
        c['rank of the movers'] = int(sympy.Matrix(R[mov].tolist()).rank())
        c['rank of the places'] = int(sympy.Matrix(R[sorted(S)].tolist()).rank())
        c['rank of the three-fillers'] = int(sympy.Matrix(R[f3].tolist()).rank()) if f3 else 0
        c['joiners left'] = len(grow(S))
        c['rings of the tick met by the places'] = len({min(orbit(WP, r)) for r in S})
        c['roots that fill exactly 1, 2, 3, ... places (none against)'] = [p.get((k, 0), 0) for k in range(1, m + 1)]
        c['rings met by the three-fillers'] = len({min(orbit(WP, r)) for r in f3})
        c['rings met by the movers'] = len({min(orbit(WP, r)) for r in mov})
        c['distinct day sums f of the three-fillers'] = sorted(set(int(F[r]) for r in f3))
        c['distinct f of the movers'] = sorted(set(int(F[r]) for r in mov))
        c['sum of f over the places'] = int(sum(F[r] for r in S))
        c['sum of f over the three-fillers'] = int(sum(F[r] for r in f3))
        c['three-fillers with f = 0, -1, -2, -3'] = [sum(1 for r in f3 if F[r] == k) for k in (0, -1, -2, -3)]
        c['three-fillers kept as three-fillers by one tick'] = sum(1 for r in f3 if WP[r] in f3)
        c['three-fillers with product 0 with every joiner left'] = sum(1 for r in f3 if all(G[r, j] == 0 for j in grow(S)))
        c['three-fillers by sigma -2..2'] = [sum(1 for r in f3 if SIG[r] == k) for k in (-2, -1, 0, 1, 2)]
        c['ring-of-six members that are places'] = sum(1 for r in S if r in SIX)
        c['ring-of-six members with product 0 with some added place'] = sum(1 for r in SIX if r not in S and any(G[r, h] == 0 for h in S))
        c['frames of the stack a day crossed by the places, |f| distinct'] = sorted(set(abs(int(F[r])) for r in S))
        c['places stepping a frame on a given tick (min, max over the 30)'] = [int(min(sum(1 for r in S if BITS[r][t] != 0) for t in range(30))), int(max(sum(1 for r in S if BITS[r][t] != 0) for t in range(30)))]
for tag, c in cand.items():
    m = int(tag[0]); hits = []
    print(f'  m = {tag}: looking for {m - 1} or {2 * (m - 1)}')
    for k, v in c.items():
        hit = (v == m - 1 or v == 2 * (m - 1)) if isinstance(v, int) else ((m - 1) in v or 2 * (m - 1) in v)
        print(f'      {k}: {v}' + ('   <-- holds the value' if hit else ''))
        if hit: hits.append(k)
    c['_hits'] = hits
common = set.intersection(*[set(c['_hits']) for t, c in cand.items() if 'no eighth' not in t])
print('  candidates holding m - 1 (or twice it) at EVERY m = 5..8:', sorted(common))
RES['m_minus_1_candidates'] = {t: {k: v for k, v in c.items()} for t, c in cand.items()}
RES['m_minus_1_candidates_all_m'] = sorted(common)

# =====================================================================================================================
section('7. Is the set of five places unique up to symmetry?')
masks = [sum(1 << b for b in N240 if G[a, b] == 1) for a in N240]
assert all(bin(x).count('1') == 56 for x in masks)


def cliques(k):
    """all sets of k roots with product +1 two by two, as sorted tuples"""
    out = []

    def rec(chosen, cand):
        if len(chosen) == k: out.append(tuple(chosen)); return
        c = cand
        while c:
            low = c & -c; i = low.bit_length() - 1; c ^= low
            rec(chosen + [i], cand & masks[i] & ~((1 << (i + 1)) - 1))
    rec([], (1 << 240) - 1)
    return out


fives = cliques(5)
print('sets of five roots with product +1 two by two in all of E8:', len(fives))
assert len(fives) == 483840
jc = collections.Counter()
for f in fives:
    x = masks[f[0]] & masks[f[1]] & masks[f[2]] & masks[f[3]] & masks[f[4]]
    jc[bin(x).count('1')] += 1
print('roots that can join a five (how many: fives):', dict(jc))
assert jc == {6: 483840}
# the orbit of the tick's five under E8's Weyl group (the eight simple reflections as permutations of the roots)
SIMPLE = [idx(np.eye(8, dtype=np.int64)[k]) for k in range(8)]
REFL = [[idx(R[a] - G[a, s] * R[s]) for a in N240] for s in SIMPLE]
start = tuple(sorted(H)); seen = {start}; todo = [start]
while todo:
    cur = todo.pop()
    for P in REFL:
        nx = tuple(sorted(P[a] for a in cur))
        if nx not in seen: seen.add(nx); todo.append(nx)
print('the orbit of the five places under the Weyl group of E8:', len(seen), '| it is every five:', seen == set(fives), '| 696729600 / 483840 =', 696729600 // 483840, '= 5! x 12')
assert seen == set(fives)
PH = perp(list(H) + [idx(R[a] - R[b]) for a in H for b in H if a != b])
print('roots orthogonal to the five places:', len(PH), '(A2 + A1 has 8; its Weyl group has order 12)')
eights = cliques(8); nines = cliques(9) if eights else []
sixes_n = len(fives) * 6 // 6
print('sets of eight in all of E8:', len(eights), '| 696729600 / 8! =', 696729600 // 40320, '| sets of nine:', len(nines))
assert len(eights) == 17280 and len(nines) == 0
e5 = collections.Counter()
em = {}
for e in eights:
    for f in itertools.combinations(e, 5): em[f] = em.get(f, 0) + 1
e5 = collections.Counter(em.get(f, 0) for f in fives)
print('sets of eight that contain a given five (how many: fives):', dict(e5))
assert e5 == {2: 483840}
# a five not kept by the tick: the same counts, the tick statements do not apply
other = next(f for f in fives if set(f) != set(H) and set(f) != {NEG[h] for h in H})
kept = sum(1 for f in fives if tuple(sorted(WP[a] for a in f)) == f)
print('fives kept (as a set) by the tick:', kept, '(the five places and their opposites)')
assert kept == 2
lv = {5: {frozenset(other)}}
for m in range(5, 9):
    lv[m + 1] = {S | {r} for S in lv[m] for r in grow(S)}
print('another five, not kept by the tick: sets of 6, 7, 8, 9:', [len(lv[m]) for m in (6, 7, 8, 9)], '| three-fillers:', [sorted(set(len(fillers(S)) for S in lv[m])) for m in (5, 6, 7, 8)],
      '| reached by brackets:', [sorted(set(len(close(fillers(S))) for S in lv[m])) for m in (5, 6, 7, 8)], '| its six joiners: one ring of the tick?', len(set(orbit(WP, grow(other)[0])) & set(grow(other))) == 6,
      '| day sums of its members', sorted(int(F[r]) for r in other))
RES['uniqueness'] = {'fives': len(fives), 'one_orbit_of_the_weyl_group': True, 'stabiliser': 1440, 'eights': len(eights), 'nines': 0, 'eights_through_each_five': 2, 'fives_kept_by_the_tick': kept}
# the opposite five: everything mirrored
Hm = [NEG[h] for h in H]
print('the opposite five: joiners', len(grow(Hm)), '| they are the opposites of the six:', sorted(grow(Hm)) == sorted(NEG[r] for r in SIX), '| day sums', sorted(set(int(F[r]) for r in Hm)), sorted(set(int(F[r]) for r in grow(Hm))))

# =====================================================================================================================
section('8. The other order of the nine reflections (physics.tick.LITERAL_ORDER): the tick statements again')
WP2, BITS2, F2 = tick_tables(tick.LITERAL_ORDER)
r5 = {tuple(sorted(orbit(WP2, r))) for r in N240 if len(orbit(WP2, r)) == 5}
pl2 = [x for x in r5 if all(G[a, b] == 1 for a, b in itertools.combinations(x, 2))]
H2 = list(next(x for x in pl2 if F2[x[0]] < 0)); six2 = grow(H2); o62 = orbit(WP2, six2[0])
lv2 = {5: {frozenset(H2)}}
for m in range(5, 9): lv2[m + 1] = {S | {r} for S in lv2[m] for r in grow(S)}
ok = dict(
    rings_of_five_with_product_1=len(pl2), day_sum_five=sorted(set(int(F2[h]) for h in H2)), day_sum_six=sorted(set(int(F2[r]) for r in six2)),
    six_one_ring=sorted(o62) == sorted(six2), neighbours_0=all(G[o62[i], o62[(i + 1) % 6]] == 0 for i in range(6)), others_1=all(G[o62[i], o62[(i + 2) % 6]] == 1 for i in range(6)),
    sets=[len(lv2[m]) for m in (6, 7, 8, 9)], eights_exchanged=all(frozenset(WP2[r] for r in S) in lv2[8] and frozenset(WP2[r] for r in S) != S for S in lv2[8]),
    same_five_as_standard=sorted(H2) == sorted(H))
print(ok)
assert ok['day_sum_five'] == [-6] and ok['day_sum_six'] == [-5] and ok['six_one_ring'] and ok['neighbours_0'] and ok['others_1'] and ok['sets'] == [6, 9, 2, 0] and ok['eights_exchanged']
RES['literal_order'] = ok

RES['seconds'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(f'\nall assertions passed; {RES["seconds"]} s')
