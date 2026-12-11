"""Run 1977: a mass term in frames, tick's own labels. Exact. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations
import sympy as sp
R = list(F.ROOTS); Rs = set(R)
fr = {r: tuple(F.frame(r)) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
add = lambda *vs: tuple(map(sum, zip(*vs))); neg = lambda v: tuple(-x for x in v)
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
spat = lambda v: tuple(Fr(4 * x - T(v), 4) for x in v)
s2 = lambda v: sum(x * x for x in spat(v))
e = lambda k: tuple(int(i == k - 1) for i in range(8)); TH = tuple(F.THETA)
D5 = {r for r in R if F.inner(r, e(7)) == 0 and F.inner(r, e(8)) == 0 and F.inner(r, TH) == 0}
def lab(r): return Lb._turning_label(Lb._y(r, Lb.CSB5))
def places(r):
    l = lab(r)
    if l is None: return None
    if l[0] == '1': return frozenset([l[1]])
    if l[0] == '2': return frozenset(l[1])
    return None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
pn = lambda p: ''.join(PN[i] for i in sorted(p))
ALL = frozenset(range(5))
print('check frame linear on random sums and identity m2=(3/4)T^2-|s|^2 on 240 roots, failures:', sum(1 for r in R if Fr(3, 4) * T(fr[r]) ** 2 - s2(fr[r]) != m2(fr[r])))
# ---- 2. the ten neutral lepton-doublet roots (kind L, charge 0)
ten = [r for r in R if tk[r].kind == 'L' and tk[r].charge == 0]
neutralbar = [r for r in R if tk[r].kind == 'Lbar' and tk[r].charge == 0]
print('ten neutral L:', len(ten), ' neutral Lbar:', len(neutralbar), ' opposites of ten = Lbar neutral:', {neg(r) for r in ten} == set(neutralbar))
hp = {pn(places(r)): r for r in ten}; assert len(hp) == 10
print('\n2. the ten joining roots: pair | frame | T | |s|^2 | m2 | D5 | s x4')
for p in sorted(hp):
    r = hp[p]; print('  ', p, fr[r], 'T', T(fr[r]), '|s|^2', s2(fr[r]), 'm2', m2(fr[r]), 'D5', r in D5, 'sx4', tuple(int(4 * x) for x in spat(fr[r])))
M = sp.zeros(5, 5)
for p, r in hp.items():
    i, j = sorted(places(r)); M[i, j] = M[j, i] = m2(fr[r])
print('   5x5 table m2(h) (places 1 2 3 4 X; diagonal 0):'); sp.pprint(M)
print('   symmetric', M == M.T, ' eigenvalues', M.eigenvals(), [sp.N(x, 8) for x in M.eigenvals()])
print('   by value:', {v: sorted(p for p, r in hp.items() if m2(fr[r]) == v) for v in sorted({m2(fr[r]) for r in ten})})
ring = lambda i, j: (i - j) % 5 in (1, 4)   # neighbours in tick's ring of 1,2,3,4,X (cyclic)
print('   ring-neighbour pairs m2:', sorted(Counter(m2(fr[r]) for r in ten if ring(*sorted(places(r)))).items()), ' non-neighbour:', sorted(Counter(m2(fr[r]) for r in ten if not ring(*sorted(places(r)))).items()))
print('   pairs with X m2:', sorted(Counter(m2(fr[r]) for r in ten if 4 in places(r)).items()), ' without X:', sorted(Counter(m2(fr[r]) for r in ten if 4 not in places(r)).items()))
# ---- 1. mass triples
kind = lambda r: tk[r].kind
Lc = [r for r in R if kind(r) == 'L' and tk[r].charge != 0]
nB = {r: tk[r] for r in neutralbar}
Tn = set(ten) | set(neutralbar)
terms = {'lepton (L_ch, e^c)': ([r for r in R if kind(r) == 'L' and tk[r].charge == -1], [r for r in R if kind(r) == 'e^c']),
         'down (Q, d^c)': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(-1, 3)], [r for r in R if kind(r) == 'd^c']),
         'up (Q, u^c)': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(2, 3)], [r for r in R if kind(r) == 'u^c'])}
trip = defaultdict(list)
for tn, (La, Rb) in terms.items():
    for a in La:
        for b in Rb:
            h = neg(add(a, b))
            if h in Tn: trip[tn].append((a, b, h))
print('\n1. triples a+b+h=0 with h a neutral lepton-doublet root of the ten (L) or its opposite (Lbar)')
for tn, tl in trip.items():
    bad = sum(1 for a, b, h in tl if add(fr[a], fr[b], fr[h]) != (0,) * 4)
    print(' ', tn, len(tl), 'triples; h kind', Counter(kind(h) for _, _, h in tl), '; v-sum failures', bad,
          '; places a,b,h always partition the five:', all(sorted(list(places(a)) + list(places(b)) + list(places(h if kind(h) == 'L' else neg(h)))) == [0, 1, 2, 3, 4] for a, b, h in tl))
    print('    distinct (place a, place b, place of h):', len({(pn(places(a)), pn(places(b)), pn(places(h))) for a, b, h in tl}))
print('   rows (one per place triple; colours/weak states merged): term | a places, T, m2 | b places, T, m2 | h pair, T, m2')
for tn, tl in trip.items():
    g = defaultdict(list)
    for a, b, h in tl: g[(pn(places(a)), pn(places(b)), pn(places(h)))].append((a, b, h))
    for k, v in sorted(g.items()):
        f = lambda i, j: sorted({(T(fr[x[i]]), m2(fr[x[i]]), int(s2(fr[x[i]]))) for x in v})
        print('   ', tn.split()[0], k, len(v), '| a (T,m2,|s|^2)', f(0, 0), '| b', f(1, 1), '| h', f(2, 2))
    print('   one example', tn, ':', [(r, fr[r], T(fr[r]), m2(fr[r])) for r in tl[0]])
# ---- 3. five minus two: per h pair, tables over the other three places
print('\n3. five minus two: for each pair P of the ten (h = the neutral L root on P; for the up term its opposite), generations k = the three other places')
spread = {}
for p in sorted(hp):
    P = places(hp[p]); gens = sorted(ALL - P)
    print('  pair', p, 'gens', [PN[k] for k in gens])
    for tn, tl in trip.items():
        row = {}
        for a, b, h in tl:
            hh = h if kind(h) == 'L' else neg(h)
            if places(hh) != P: continue
            k = [i for i in gens if i in places(a) or i in places(b)]
            # the ten-type root (one place) names the generation
            ten_r = a if len(places(a)) == 1 else b
            k = list(places(ten_r))[0]
            row.setdefault(k, set()).add((T(fr[a]), m2(fr[a]), T(fr[b]), m2(fr[b]), T(add(fr[a], fr[b])), m2(add(fr[a], fr[b])), kind(h)))
        if not row: print('    ', tn, 'no triples'); continue
        cols = {'a': [0, 1], 'b': [2, 3], 'ab': [4, 5]}
        vals = {}
        out = []
        for k in gens:
            S = row.get(k, set())
            out.append((PN[k], sorted({x[0] for x in S}), sorted({x[1] for x in S}), sorted({x[2] for x in S}), sorted({x[3] for x in S}), sorted({x[4] for x in S}), sorted({x[5] for x in S})))
        print('    ', tn, ': (gen | T_a | m2_a | T_b | m2_b | T_ab | m2_ab)')
        for o in out: print('        ', o)
        nd = sum(len({tuple(o[i]) for o in out}) > 1 for i in range(1, 7))
        spread[(p, tn)] = nd
print('   number of the six columns (T_a, m2_a, T_b, m2_b, T_ab, m2_ab) that differ across the three generations, per (pair, term):')
for tn in trip: print('   ', tn, {p: spread.get((p, tn)) for p in sorted(hp)})
# ---- 4. places as directions
print('\n4. spatial part (x4) of frames against place, per kind (tick labels)')
for kd in ['Q', 'u^c', 'e^c', 'd^c', 'L']:
    g = defaultdict(set); g2 = defaultdict(set)
    for r in R:
        if kind(r) != kd: continue
        p = places(r); g[pn(p)].add(tuple(int(4 * x) for x in spat(fr[r]))); g2[pn(p)].add(T(fr[r]))
    print('  kind', kd, '(one value per place?', all(len(v) == 1 for v in g.values()), ')')
    for p in sorted(g): print('     place', p, 'spatial x4:', sorted(g[p]), ' T:', sorted(g2[p]))
# what is it a function of?
print('   is the spatial part (x4) a function of (kind, place, charge)? of (kind, place, colour, T3)?')
for key in [lambda r: (kind(r), pn(places(r)), tk[r].charge), lambda r: (kind(r), pn(places(r)), tk[r].colour, tk[r].T3, tk[r].charge)]:
    g = defaultdict(set)
    for r in R:
        if kind(r) in ('Q', 'u^c', 'e^c', 'd^c', 'L'): g[key(r)].add(spat(fr[r]))
    print('   ', all(len(v) == 1 for v in g.values()), len(g))
# spatial part as function of the place alone across kinds
g = defaultdict(set)
for r in R:
    if kind(r) in ('Q', 'u^c', 'e^c'): g[pn(places(r))].add(spat(fr[r]))
print('   ten-type roots: distinct spatial parts per place:', {p: len(v) for p, v in g.items()})
# does it depend on what the frame turn does: f_i = f(C4^i a); check frame of the place from the five-chi products
# ---- 5. partners
print('\n5. each h on a pair: its three disjoint partners and six sharing: (pair m2 T |s|^2 s=0?)')
def row(p): r = hp[p]; return (p, m2(fr[r]), T(fr[r]), int(s2(fr[r])), s2(fr[r]) == 0)
for p in sorted(hp):
    P = places(hp[p]); dis = [q for q in sorted(hp) if not (places(hp[q]) & P)]; sh = [q for q in sorted(hp) if q != p and places(hp[q]) & P]
    print('  h', row(p), '| disjoint', [row(q)[:4] for q in dis], '| sharing', [row(q)[:4] for q in sh])
print('   m2 values unique among ten:', {v: [p for p in hp if m2(fr[hp[p]]) == v] for v in sorted({m2(fr[r]) for r in ten})})
print('   time-like (m2>0):', sorted(p for p in hp if m2(fr[hp[p]]) > 0), ' space-like:', sorted(p for p in hp if m2(fr[hp[p]]) < 0), ' pure time (s=0):', sorted(p for p in hp if s2(fr[hp[p]]) == 0), ' T=0:', sorted(p for p in hp if T(fr[hp[p]]) == 0))
sp_p = [p for p in hp if m2(fr[hp[p]]) < 0][0]; pt = [p for p in hp if s2(fr[hp[p]]) == 0][0]
print('   space-like pair', sp_p, ' pure-time pair', pt, ' disjoint:', not (set(sp_p) & set(pt)))
# invariants for the pair: T, |s|^2, and inner products with e.g. the ring
print('   m2 by pair, ring distance (cyclic 1 2 3 4 X):', {p: ((min(places(hp[p])) - max(places(hp[p]))) % 5) for p in sorted(hp)})

# ================= additions (second pass in the same run, same file) =================
print('\n=== A. char poly of the 5x5 table'); x = sp.symbols('x'); print('  ', sp.factor(M.charpoly(x).as_expr()))
print('   classes: ends {1,4}, middle {2,3}, X:  (end,end)', m2(fr[hp['14']]), ' (mid,mid)', m2(fr[hp['23']]), ' (end,mid)', sorted({m2(fr[hp[p]]) for p in ['12', '13', '24', '34']}), ' (X,end)', sorted({m2(fr[hp[p]]) for p in ['1X', '4X']}), ' (X,mid)', sorted({m2(fr[hp[p]]) for p in ['2X', '3X']}))
perm = {0: 3, 3: 0, 1: 2, 2: 1, 4: 4}
print('   table invariant under (1 4)(2 3):', all(M[perm[i], perm[j]] == M[i, j] for i in range(5) for j in range(5)))
# --- 3b. up term over the three generations of the complement of P
print('\n=== B. up term for each P: Q_i u^c_j for ordered i != j in the complement of P, joining root = opposite of the neutral root on {i,j}; the Higgs-type root on P is a spectator')
for p in sorted(hp):
    P = places(hp[p]); gens = sorted(ALL - P); rowsU = {}
    for a, b, h in trip['up (Q, u^c)']:
        i, j = list(places(a))[0], list(places(b))[0]
        if i in gens and j in gens: rowsU.setdefault((i, j), set()).add((T(fr[a]), m2(fr[a]), T(fr[b]), m2(fr[b]), T(fr[h]), m2(fr[h])))
    print('  P', p, ' (i,j): T_a m2_a | T_b m2_b | T_h m2_h  (sets over colours)')
    for (i, j), S in sorted(rowsU.items()): print('      ', PN[i], PN[j], [sorted({s[k] for s in S}) for k in range(6)])
# --- 3c. lepton: distinct-ness summary per P
print('\n=== C. lepton term: per P the (T_a, T_b) of the three generations and the number of distinct generations')
summ = {}
for p in sorted(hp):
    P = places(hp[p]); gens = sorted(ALL - P); d = {}
    for a, b, h in trip['lepton (L_ch, e^c)']:
        if places(h) == P: d[list(places(b))[0]] = (T(fr[a]), T(fr[b]))
    vals = [d[k] for k in gens]; summ[p] = (len(set(vals)), vals, max(v[0] for v in vals) - min(v[0] for v in vals) , max(v[1] for v in vals) - min(v[1] for v in vals))
    print('  ', p, 'gens', [PN[k] for k in gens], vals, 'distinct', summ[p][0], 'T_a spread', summ[p][2], 'T_b spread', summ[p][3])
# --- 4b. spatial part vs (place, colour index, T3)
print('\n=== D. spatial part against (kind, place, colour state, T3)')
def cstate(r):
    y = Lb._y(r, Lb.CS5); w = [y[i] - sum(y[:3]) / 3 for i in range(3)]; return tuple(w)
for kd in ['Q', 'u^c', 'e^c', 'd^c', 'L']:
    g = defaultdict(set)
    for r in R:
        if tk[r].kind == kd: g[(pn(places(r)), cstate(r), tk[r].T3, tk[r].charge)].add(spat(fr[r]))
    print('  ', kd, 'function of (place, colour state, T3, charge):', all(len(v) == 1 for v in g.values()), len(g))
g = defaultdict(set)
for r in R:
    if tk[r].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L'): g[(pn(places(r)), cstate(r))].add(spat(fr[r]))
print('   function of (place, colour state) over all five kinds:', all(len(v) == 1 for v in g.values()), len(g))
g = defaultdict(set)
for r in R:
    if tk[r].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L'): g[r[:0] or (cstate(r), tk[r].T3, tk[r].charge, tk[r].kind)].add(spat(fr[r]))
print('   function of (colour state, T3, charge, kind) without place:', all(len(v) == 1 for v in g.values()), len(g))
print('   Q: place, colour state, T3 -> (T, spatial x4):')
for r in sorted([r for r in R if tk[r].kind == 'Q' and tk[r].charge == Fr(2, 3)], key=lambda r: (pn(places(r)), cstate(r))):
    print('     ', pn(places(r)), tuple(map(str, cstate(r))), str(tk[r].T3), T(fr[r]), tuple(int(4 * x) for x in spat(fr[r])))
# spatial part = place part + colour part? check additivity on Q
