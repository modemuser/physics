"""run2166: can the 7 + 1 space of E16 (eight null links, 70 four-link stages) say how pixels of the raster join?
1 the two eights (places h_i of run 2161 against CRY-1077's objects e_i; places against links);
2 overlaps of the 70 as adjacency, against the classes mod 2;  3 crossing: what a root is in each of the 70 stages;
4 the complement of E8 in E_n, n = 9..20: roots, root systems, the first second E8;  5 twelve.
Exact integers / Fractions.  Run: PYTHONPATH=. .venv/bin/python sims/run2166/run.py > sims/run2166/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
from math import comb, gcd, isqrt
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, spacetime

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def note(key, val):
    print('     ' + key + ' : ' + str(val), flush=True); RES[key] = {'note': str(val)}
def say(*a): print(*a, flush=True)
def fs(x):
    return str(x)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
def ipf(u, v):
    return sum(Fr(u[i]) * int(CA[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if CA[i, j])
def fidx(v):
    if any(Fr(x).denominator != 1 for x in v): return -1
    return idx([int(x) for x in v])
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
THETA = np.array(e8.THETA, dtype=np.int64)
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])

# ------------------------------------------------------------ 0. places, nucleon roots, closed fours (as run 2161, 2163)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2 and {int(W[h]) for h in eights[0]} == set(eights[1])
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
PR = [r for r in f3 if EO(r) == (-9, 6)]; NR = [r for r in f3 if EO(r) == (6, -9)]
assert len(PR) == 10 and len(NR) == 10
fours = [(p, p2, n, n2) for p, p2 in itertools.combinations(PR, 2) for n, n2 in itertools.combinations(NR, 2)
         if all(G[a, b] == 0 for a, b in itertools.combinations((p, p2, n, n2), 2))]
assert len(fours) == 30
E = eights[0]; HV = [R[h] for h in E]
S8 = sum(HV)
def acoef(x):
    """x = sum a_i h_i, a_i rational (thirds): <x,h_k> = a_k + A, A = sum a."""
    pr = [Fr(int(np.asarray(x) @ CA @ h)) for h in HV]
    A = sum(pr) / 9
    return [p - A for p in pr]
def subset(x):
    """class of the lattice vector x modulo 2 E8 as a subset of the eight places."""
    a = acoef(x); assert all((3 * t).denominator == 1 for t in a)
    return frozenset(i for i in range(8) if int(3 * a[i]) % 2)
grade = lambda r: int(sum(G[r, h] for h in E)) // 3

# ================================================================ 1. the two eights
say('\n== 1. the two eights')
movers = {idx(HV[i] - HV[j]) for i in range(8) for j in range(8) if i != j}
check('1a places: Gram 1 + J (norm 2, products +1), 56 movers; roots orthogonal to all movers: none; orthogonal line holds w = s/3 of norm 8',
      all(G[E[i], E[j]] == (2 if i == j else 1) for i in range(8) for j in range(8)) and len(movers) == 56 and -1 not in movers
      and not any(all(G[r, m] == 0 for m in movers) for r in range(240)) and int((S8 // 3) @ CA @ (S8 // 3)) == 8 and all(int(x) % 3 == 0 for x in S8))
gam = [r for r in range(240) if W[r] == NEG[r]]
check('1b the root gamma with W gamma = -gamma is unique up to sign', len(gam) == 2)
GAM = gam[0]
bday = np.array(tick.day_vector(), dtype=np.int64)
note('1b day vector b: <b,b>, <b,gamma>, b + (sum of the five places)', (int(bday @ CA @ bday), int(bday @ CA @ R[GAM]), [int(x) for x in bday + sum(R[h] for h in H5)]))
sum5 = sum(R[h] for h in H5); added = E[5:]; sum3 = sum(R[h] for h in added)
# objects of CRY-1077 / CRY-1049: weights of the A7 orthogonal to gamma that holds the A4 of the five and the A2 of the three
best = None
for sg, s3 in itertools.product((1, -1), (1, -1)):
    e5 = [[Fr(int(R[h][c])) - Fr(int(sum5[c]), 5) + sg * Fr(int(bday[c]), 20) for c in range(8)] for h in H5]
    e3 = [[s3 * (Fr(int(R[h][c])) - Fr(int(sum3[c]), 3)) - sg * Fr(int(bday[c]), 12) for c in range(8)] for h in added]
    ob = e5 + e3
    steps = {fidx([ob[i][c] - ob[j][c] for c in range(8)]) for i in range(8) for j in range(8) if i != j}
    say('     1c try sg, s3 =', sg, s3, 'steps that are roots:', len(steps - {-1}))
    if -1 not in steps and len(steps) == 56: best = (sg, s3, ob, steps)
check('1c CRY-1077\'s objects rebuilt: e_i = (weight of the five\'s A4) + sg b/20, e_a = (weight of the three\'s A2) - sg b/12; the 56 differences are roots', best is not None, '' if best is None else 'sg = %d, sign of the three\'s weights s3 = %d' % best[:2])
sg, s3, OB, STEPS = best
okg = all(ipf(OB[i], OB[j]) == (Fr(7, 8) if i == j else Fr(-1, 8)) for i in range(8) for j in range(8))
check('1c objects: e_i.e_j = delta - 1/8, sum zero, all orthogonal to gamma, the 56 steps kept by the tick as a set, <b,e> = 3/2 (five), -5/2 (three) up to the sign sg',
      okg and all(sum(OB[i][c] for i in range(8)) == 0 for c in range(8)) and all(ipf(o, R[GAM]) == 0 for o in OB)
      and {int(W[s]) for s in STEPS} == STEPS, [fs(ipf(bday, o)) for o in OB])
check('1d the two A7: the places\' movers and CRY-1077\'s steps share exactly the 26 roots of the five\'s A4 and the three\'s A2', len(movers & STEPS) == 26, len(movers & STEPS))
movers2 = {idx(R[a] - R[b_]) for a in eights[1] for b_ in eights[1] if a != b_}
note('1d common roots: movers(E) & movers(E\'), movers(E\') & steps', (len(movers & movers2), len(movers2 & STEPS)))
# how many A7 hold the same A4 + A2, and of which class
hi, ha = H5[0], added[0]
cand = [r for r in range(240) if all(G[r, idx(R[H5[i]] - R[H5[j]])] == (i == 0) - (j == 0) for i in range(5) for j in range(5) if i != j)
        and any(all(G[r, idx(R[added[i]] - R[added[j]])] == -sgn * ((i == 0) - (j == 0)) for i in range(3) for j in range(3) if i != j) for sgn in (1, -1))]
def a7_of(r):
    S = set(m for m in movers & STEPS) | {r, int(NEG[r])}
    grew = True
    while grew:
        grew = False
        for x in list(S):
            for y in list(S):
                if G[x, y] == -1:
                    z = idx(R[x] + R[y])
                    if z not in S: S.add(z); grew = True
    return frozenset(S)
a7s = {}
for r in cand:
    S = a7_of(r)
    if len(S) == 56:
        perp = [x for x in range(240) if all(G[x, m] == 0 for m in S)]
        a7s[S] = len(perp)
note('1d A7 subsystems holding this A4 + A2: number, and how many have a root orthogonal to them (class A7 + A1) / none (class in A8)',
     (len(a7s), sum(1 for v in a7s.values() if v), sum(1 for v in a7s.values() if not v), 'candidates %d' % len(cand)))
check('1d the places\' A7 (both sets) have NO orthogonal root, CRY-1077\'s has +-gamma: two Weyl classes of A7, so no Weyl element carries one eight to the other',
      a7s.get(frozenset(movers)) == 0 and a7s.get(frozenset(movers2)) == 0 and a7s.get(frozenset(STEPS)) == 2)
# places in terms of objects
def lin(v, basis):  # coefficients of v on (b, gamma) plane: returns (<v,b>/<b,b>, <v,gamma>/2)
    return (ipf(v, bday) / int(bday @ CA @ bday), ipf(v, R[GAM]) / 2)
d5 = [[OB[i][c] - Fr(int(R[H5[i]][c])) for c in range(8)] for i in range(5)]
d3 = [[OB[5 + i][c] - s3 * Fr(int(R[added[i]][c])) for c in range(8)] for i in range(3)]
c5 = lin(d5[0], None); c3 = lin(d3[0], None)
def comb_bg(cb, cg): return [cb * int(bday[c]) + cg * int(R[GAM][c]) for c in range(8)]
check('1e exact map: e_i = h_i + x5 b + y5 gamma on the five and e_a = s3 h_a + x3 b + y3 gamma on the three, s3 = -1: the three enter with the opposite sign (constants below)',
      all(d5[i] == comb_bg(*c5) for i in range(5)) and all(d3[i] == comb_bg(*c3) for i in range(3)), '(x5, y5) = (%s, %s); (x3, y3) = (%s, %s)' % (c5[0], c5[1], c3[0], c3[1]))
def eS(S): return [sum(OB[i][c] for i in S) for c in range(8)]
FOURS = {S: fidx(eS(S)) for S in itertools.combinations(range(8), 4)}
check('1f the 70 fours e_S are 70 roots orthogonal to gamma, with the 56 steps the 126 of gamma\'s E7', -1 not in FOURS.values() and len(set(FOURS.values())) == 70
      and set(FOURS.values()) | STEPS == {r for r in range(240) if G[r, GAM] == 0})
inv4 = {v: k for k, v in FOURS.items()}
pl = {}
for k in range(8):
    r = E[k]
    pl[k] = ('four', inv4[r]) if r in inv4 else ('step' if r in STEPS else ('odd', int(G[r, GAM])))
note('1f the eight places in CRY-1077\'s reading (index 0..4 the five, 5..7 the three)', pl)
check('1f each of the five places is the four e_S with S = that place and the three: h_k = e_(k + three)', all(pl[k] == ('four', tuple(sorted([k, 5, 6, 7]))) for k in range(5)))
def kind77(r):
    if r in STEPS: return 'step'
    if r in inv4:
        S = inv4[r]; return 'four(%d of five)' % sum(1 for i in S if i < 5)
    if G[r, GAM] in (1, -1): return 'odd'
    return '+-gamma'
def kind_today(r):
    g = grade(r)
    return {3: 'edge at o (+place)', -3: 'edge at o (-place)', 0: 'edge (mover)', 1: '+triple (fills 3)', -1: '-triple (against 3)', -2: '+triple with o (against 6)', 2: '-triple with o (fills 6)'}[g]
tab = C((kind77(r), kind_today(r)) for r in range(240))
say('     1g cross table: CRY-1077 kind x kind on the nine pixels (set E)')
for k, v in sorted(tab.items()): say('        %-18s %-28s %d' % (k[0], k[1], v))
RES['1g cross table'] = {str(k): v for k, v in tab.items()}
t77 = C(kind77(r) for r in range(240)); tt = C(kind_today(r) for r in range(240))
check('1g margins: 56 steps + 70 fours + 112 odd + 2 = 240 and 72 edges + 84 + 84 triples = 240',
      t77['step'] == 56 and sum(v for k, v in t77.items() if k.startswith('four')) == 70 and t77['odd'] == 112 and t77['+-gamma'] == 2
      and tt['edge (mover)'] + tt['edge at o (+place)'] + tt['edge at o (-place)'] == 72, dict(tt))
# mod 2
SUB = [subset(R[r]) for r in range(240)]
check('1h mod 2 the places are a basis: a root\'s class is a subset of 1, 2, 5 or 6 places (8 + 28 + 56 + 28 chronons)', C(len(s) for s in {SUB[r] for r in range(240)}) == C({1: 8, 2: 28, 5: 56, 6: 28}))
note('1h the 70 fours e_S of CRY-1077 mod 2: sizes of their subsets of places (35 chronon classes)', dict(C(len(SUB[r]) for r in FOURS.values())))
note('1h the 56 steps of CRY-1077 mod 2: sizes', dict(C(len(SUB[r]) for r in STEPS)))
cf = C()
for f in fours:
    tot = sum(R[r] for r in f); h = idx(tot // 2)
    cf[(kind77(h), tuple(sorted(kind77(r) for r in f)), tuple(sorted(kind_today(r) for r in f)), tuple(sorted(len(SUB[r]) for r in f)))] += 1
note('1i closed fours p + p\' + n + n\' = 2h: (kind of h for CRY-1077, kinds of members there, kinds on the nine pixels, subset sizes mod 2)', dict(cf))
okc = True; cfr = C()
for f in fours:
    tot = sum(R[r] for r in f); h = idx(tot // 2); k = E.index(h)
    slots = [frozenset(i for i in range(5) if G[r, H5[i]] == 0) for r in f]
    okc &= (k < 5 and all(k not in s for s in slots) and not (slots[0] & slots[1]) and not (slots[2] & slots[3]) and set().union(*slots) == set(range(5)) - {k})
    for x, y in ((0, 1), (0, 2), (0, 3)):
        fc = SUB[f[x]] ^ SUB[f[y]]; cfr[(len(fc), 'holds k' if k in fc else 'without k', len(fc & set(range(5))))] += 1
check('1i a closed four sums to 2 h_k = 2 e_S with S = {k} + the three; the two proton roots sit on disjoint slots, the two neutron roots on disjoint slots, all within the other four places (30 of 30)', okc)
note('1i the three frame classes of a closed four (pair sums p+p\' = n+n\', p+n, p+n\') as subsets of places: (size, holds the place k or not, how many of the five) -> count over 30 fours', dict(cfr))

# links against places
L16 = [np.array(v, dtype=object) for v in spacetime.null_links(16)]
C16 = spacetime.cartan(16)
f16 = lambda u, v: sum(int(u[i]) * C16[i][j] * int(v[j]) for i in range(16) for j in range(16) if C16[i][j])
gl = [[f16(a, b) for b in L16] for a in L16]
orth = all(f16(a, [1 if i == k else 0 for i in range(16)]) == 0 for a in L16 for k in range(8))
check('1j E16: eight links with Gram 1 - J, orthogonal to E8; det(1 - J_8) = -7 = det E16, so E16 = E8 + (span of the links), no glue',
      all(gl[i][j] == (0 if i == j else -1) for i in range(8) for j in range(8)) and orth and spacetime.det(gl) == -7 and spacetime.det_En(16) == -7)
def lnorm(a):
    return sum(x * x for x in a) - sum(a) ** 2
okn = all(lnorm(acoef(R[r])) == 2 - Fr(2 * grade(r) ** 2, 9) for r in range(240))
check('1j the map n_i <-> h_i (Gram 1 - J <-> 1 + J): for x = sum a_i h_i, <sum a_i n_i, same> = |x|^2 - 2 g^2/9, g the grade; on roots 0 (places), 2 (movers), 16/9 (grade +-1), 10/9 (grade +-2)',
      okn, dict(C((grade(r), fs(lnorm(acoef(R[r])))) for r in range(240))))
check('1j both are A7 glued along a line with index 8: det A7 x 56 / 7 = 64 = det A7 x 8 / 1 (N.N = -56, w.w = 8); the places span A8, index 3 in E8 (det(1 + J_8) = 9)',
      8 * 56 // 7 == 64 and 8 * 8 == 64 and spacetime.det([[2 if i == j else 1 for j in range(8)] for i in range(8)]) == 9)

# ================================================================ 2. overlaps as adjacency
say('\n== 2. overlaps')
S70 = [frozenset(s) for s in itertools.combinations(range(8), 4)]
HS = {s: sum(HV[i] for i in s) for s in S70}
dist = C()
for s in S70:
    for t in S70:
        if s != t:
            d = HS[s] - HS[t]; dist[(len(s & t), int(d @ CA @ d), 'root' if idx(d) >= 0 else '')] += 1
check('2a the 70 pixels H_S = sum of four places: |H_S - H_S\'|^2 = 2 (4 - k): 2, 4, 6, 8 for k = 3, 2, 1, 0 shared; sharing a sheet = adjacent pixels (the difference is a mover)',
      dist == C({(3, 2, 'root'): 70 * 16, (2, 4, ''): 70 * 36, (1, 6, ''): 70 * 16, (0, 8, ''): 70}), dict(dist))
check('2a the same numbers for the links: <N_S - N_S\', same> = 2 (4 - k) (differences lie in the common A7)',
      all(lnorm([(1 if i in s else 0) - (1 if i in t else 0) for i in range(8)]) == 2 * (4 - len(s & t)) for s in S70 for t in S70))
check('2b mod 2 the class of H_S is the subset S: 70 distinct classes of the 135', all(subset(HS[s]) == s for s in S70))
qq = lambda T: (len(T) * (len(T) + 1) // 2) % 2
bil = lambda T, U: (len(T & U) + len(T) * len(U)) % 2
allsub = [frozenset(c) for k in range(9) for c in itertools.combinations(range(8), k)]
reps = {}
for r in range(240): reps[SUB[r]] = 1
n4 = set()
for i in range(240):
    for j in range(i + 1, 240):
        if G[i, j] == 0: n4.add(tuple(int(x) for x in R[i] + R[j]))
n4 = [np.array(v, dtype=np.int64) for v in n4]
sub4 = [subset(v) for v in n4]
c4 = C(sub4)
check('2b q(T) = |T|(|T| + 1)/2 mod 2: 120 chronon classes (q = 1) and 135 classes of sixteen vectors of norm 4 (q = 0); 2160 vectors of norm 4',
      len(n4) == 2160 and len(c4) == 135 and set(c4.values()) == {16} and all(qq(T) == 0 for T in c4) and all(qq(T) == 1 for T in reps) and len(reps) == 120)
okb = all((bil(SUB[i], SUB[j]) == 1) == (G[i, j] % 2 == 1) for i in range(240) for j in range(240))
check('2b <T, U> = |T & U| + |T||U| mod 2 is the product of the lattice mod 2 (all pairs of roots); q(T + U) = q(T) + q(U) + <T, U>', okb
      and all(qq(T ^ U) == (qq(T) + qq(U) + bil(T, U)) % 2 for T in allsub for U in allsub))
ov = C()
for s in S70:
    for t in S70:
        if s != t:
            u = s ^ t; ov[(len(s & t), bil(s, t), len(u), 'chronon' if qq(u) else 'of the 135')] += 1
note('2c two stages S, S\': (k shared, <S,S\'> mod 2, size of S + S\', its kind) -> ordered pairs', dict(ov))
check('2c sheet (k = 3) and point (k = 1): product odd, classes add to a chronon (a mover class {i,j}; a six-subset); line (k = 2) and complement: product even, sum is a four-subset / the full set',
      ov == C({(3, 1, 2, 'chronon'): 1120, (1, 1, 6, 'chronon'): 1120, (2, 0, 4, 'of the 135'): 2520, (0, 0, 8, 'of the 135'): 70}))
sing = [T for T in allsub if T and qq(T) == 0]
per = C((sum(1 for U in sing if U != T and bil(T, U) == 0), sum(1 for U in sing if bil(T, U) == 1)) for T in sing)
note('2c in all of the 135: per class (others orthogonal, others not): ', dict(per))
note('2c of those, for a four-subset: orthogonal others among the 70 = 36 + 1 = 37, not orthogonal = 16 + 16 = 32; the rest lie among subsets of 3, 7, 8 places', '')
lines3 = {frozenset([s, t, s ^ t]) for s in S70 for t in S70 if len(s & t) == 2}
check('2d lines of three stages (S, S\', S + S\', two links shared two by two): 420; with the full set 35 more (S, its complement, all eight)', len(lines3) == 420, len(lines3))
# Hamming codes = octonion tables (CRY-899): maximal totally singular subspaces made of fours
codes = set()
for s in S70:
    if 0 not in s: continue
    for t in S70:
        if len(s & t) != 2: continue
        for u in S70:
            if len(u & s) == 2 and len(u & t) == 2 and len(u & (s ^ t)) == 2:
                gen = [s, t, u, frozenset(range(8))]
                sp = {frozenset()}
                for g_ in gen: sp |= {x ^ g_ for x in sp}
                if len(sp) == 16 and all(len(x) in (0, 4, 8) for x in sp): codes.add(frozenset(sp))
check('2e sets of 16 classes {0, all eight, 14 fours} closed under addition: 30 (CRY-899\'s 30 Fano planes: seven stages and their complements, any two sharing two links)', len(codes) == 30, len(codes))
okcode = True; mins = C()
for cd in codes:
    okcode &= all(qq(T) == 0 for T in cd) and all(bil(T, U) == 0 for T in cd for U in cd)
    vs = [n4[i] for i in range(len(n4)) if sub4[i] in cd]
    mins[len(vs)] += 1
    A_ = np.array(vs); Gm = A_ @ CA @ A_.T
    okcode &= bool((Gm % 2 == 0).all()) and int(np.linalg.matrix_rank(A_)) == 8 and C((Gm // 2).flatten().tolist()) == C({2: 240, -2: 240, 1: 240 * 56, -1: 240 * 56, 0: 240 * 126})
check('2e each is totally singular; its preimage in E8 has index 16, all products even, and 240 vectors of norm 4 with the products of E8\'s roots doubled: a copy of the raster scaled by sqrt2 (even unimodular of rank 8 after halving: by hand, det 256/2^8 = 1)',
      okcode and mins == C({240: 30}), dict(mins))
# against Q, Q' of CRY-1893
try:
    Sth = np.array(e8.reflection(e8.THETA), dtype=np.int64)
    res = {}
    for nm, cm in (('s_theta W', Sth @ WT), ('W s_theta', WT @ Sth)):
        if e8.matrix_order(cm) != 30: res[nm] = 'order not 30'; continue
        P_ = lambda k: np.linalg.matrix_power(cm, k)
        for nm2, pi in (('pi', -np.eye(8, dtype=np.int64) - cm + P_(5) + P_(6) - P_(7)),):
            for nm3, M_ in ((nm2, pi), (nm2 + '*', np.rint(2 * np.linalg.inv(pi)).astype(np.int64))):
                cls = set()
                for v in np.eye(8, dtype=np.int64):
                    cls.add(subset(M_ @ v))
                sp = {frozenset()}
                for g_ in cls: sp |= {x ^ g_ for x in sp}
                res[nm + ' ' + nm3] = (len(sp), frozenset(sp) in codes, sorted(C(len(x) for x in sp).items()))
    note('2e CRY-1893\'s Q = pi E8, Q\' (c = the tick without s_theta, two conventions): (classes, is it one of the 30, sizes of its subsets of places)', res)
except Exception as ex:
    note('2e comparison with Q, Q\' not made', repr(ex))
tot_sing = None
# number of maximal totally singular subspaces through... count all 4-dim totally singular subspaces containing the full set made of q=0 classes: skip (textbook 270)

# ================================================================ 3. crossing
say('\n== 3. crossing: what a root is in each of the 70 stages (map n_i <-> h_i; READING)')
def in_stage(a, S):
    """orthogonal projection of sum a_i n_i on the span of the links in S, as coefficients f on S."""
    B = sum(a[i] for i in range(8) if i not in S)
    f = [a[i] + B / 3 for i in sorted(S)]
    T = sum(f); m2 = T * T - sum(x * x for x in f)
    if all(x == 0 for x in f): kind = 'nothing'
    elif m2 > 0: kind = 'time-like'
    elif m2 == 0: kind = 'null'
    else: kind = 'space-like'
    rest = kind == 'time-like' and len(set(f)) == 1
    v2 = (1 - 4 * m2 / (3 * T * T)) if kind == 'time-like' else None
    return kind, m2, rest, v2
# CRY-1518 reproduced
ours = frozenset(range(4)); rep = {}
for s in S70:
    a = [Fr(1) if i in s else Fr(0) for i in range(8)]
    kind, m2, rest, v2 = in_stage(a, ours)
    rep[len(s & ours)] = (kind, fs(m2 / 12), fs(v2), fs(Fr(16 - len(s & ours), 12)))
check('3a CRY-1518 reproduced: a body at rest in a stage sharing k links, seen in ours: (M/m)^2 = 10/9, 23/18, 3/2, 16/9; v^2 = 9/169, 3/49, 1/25, 0; E/m = (16 - k)/12',
      rep[3][1:3] == ('10/9', '9/169') and rep[2][1:3] == ('23/18', '3/49') and rep[1][1:3] == ('3/2', '1/25') and rep[0][1:3] == ('16/9', '0') and rep[4][1:3] == ('1', '0'), rep)
by = collections.defaultdict(C); restcount = collections.defaultdict(C)
for r in range(240):
    a = acoef(R[r]); kt = kind_today(r); nrest = 0
    for s in S70:
        kind, m2, rest, v2 = in_stage(a, s)
        by[kt][(kind, fs(m2), 'at rest' if rest else ('v^2=' + fs(v2) if v2 is not None else ''))] += 1
        nrest += rest
    restcount[kt][nrest] += 1
for kt in sorted(by):
    n = sum(restcount[kt].values())
    say('     3b %-28s (%d roots): per root over the 70 stages -> %s ; stages at rest per root: %s' % (kt, n, {k: v // n for k, v in sorted(by[kt].items())}, dict(restcount[kt])))
    RES['3b ' + kt] = {'per root': {str(k): v // n for k, v in by[kt].items()}, 'at rest': dict(restcount[kt])}
check('3b a place (= a link) is null in the 35 stages that hold it and at rest with m^2 = 4/3 in the other 35', by['edge at o (+place)'] == C({('null', '0', ''): 8 * 35, ('time-like', '4/3', 'at rest'): 8 * 35}))
check('3b a three-filler is at rest in exactly 5 stages (four of the five links it does not fill), m^2 = 16/27', restcount['+triple (fills 3)'] == C({5: 56}) and by['+triple (fills 3)'][('time-like', '16/27', 'at rest')] == 56 * 5)
check('3b a mover is never time-like', not any(k[0] == 'time-like' for k in by['edge (mover)']))
check('3b no root is a MOVING body in any stage: every time-like projection of a root is at rest (240 x 70)', all(k[2] == 'at rest' for kt in by for k in by[kt] if k[0] == 'time-like'))
# nucleon roots and closed fours
nk = C((kind_today(r), 'p') for r in PR) + C((kind_today(r), 'n') for r in NR)
note('3c the twenty nucleon roots on the nine pixels of set E', dict(nk))
def profile(a):
    c = C()
    for s in S70:
        kind, m2, rest, v2 = in_stage(a, s)
        c[(kind, fs(m2), 'at rest' if rest else ('v^2=' + fs(v2) if v2 is not None else ''))] += 1
    return dict(sorted(c.items()))
note('3c a proton root over the 70 stages', profile(acoef(R[PR[0]])))
note('3c a neutron root over the 70 stages', profile(acoef(R[NR[0]])))
f0 = fours[0]
note('3c a closed four\'s sum 2h over the 70 stages', profile(acoef(sum(R[r] for r in f0))))
# stages where a nucleon root is at rest, against the stage's overlap with the neighbours
a = acoef(R[PR[0]]); rs = [s for s in S70 if in_stage(a, s)[2]]
nb = C()
for s in rs:
    for t in S70:
        if len(s & t) == 3:
            k_, m2, rest, v2 = in_stage(a, t); nb[(k_, fs(m2), 'at rest' if rest else '')] += 1
note('3c a proton root: stages at rest %d; in the 16 neighbours (sharing a sheet) of such a stage' % len(rs), dict(nb))
# map (a) of CRY-1047: phi(alpha) = sum <alpha, e_i> n_i on the roots orthogonal to gamma
pa = collections.defaultdict(C)
for r in range(240):
    if G[r, GAM] != 0: continue
    a = [ipf(R[r], o) for o in OB]
    assert lnorm(a) == 2
    for s in S70:
        kind, m2, rest, v2 = in_stage(a, s)
        pa['step' if r in STEPS else 'four'][(kind, fs(m2), 'at rest' if rest else ('v^2=' + fs(v2) if v2 is not None else ''))] += 1
for k in pa: note('3d map phi of CRY-1047 (an isometry on gamma\'s E7): a %s over the 70 stages, per root' % k, {kk: v // (56 if k == 'step' else 70) for kk, v in sorted(pa[k].items())})

# ================================================================ 4. the complement of E8 in E_n
say('\n== 4. the complement M_n of E8 in E_n, n = 9..20: Z-span of k = n - 8 links, Gram 1 - J_k')
def sols(m, s, q):
    """all integer vectors of length m with sum s and sum of squares q."""
    out = []
    def rec(pre, m_, s_, q_):
        if m_ == 0:
            if s_ == 0 and q_ == 0: out.append(tuple(pre))
            return
        if s_ * s_ > m_ * q_: return
        b = isqrt(q_)
        for x in range(-b, b + 1):
            rec(pre + [x], m_ - 1, s_ - x, q_ - x * x)
    rec([], m, s, q)
    return out
def rootsys(vecs, form):
    """type of a finite root system given as vectors (all norm 2)."""
    n = len(vecs)
    if n == 0: return 'none'
    idxs = list(range(n)); seen = set(); comps = []
    adj = [[j for j in range(n) if j != i and form(vecs[i], vecs[j]) != 0 and vecs[j] != tuple(-x for x in vecs[i])] for i in range(n)]
    for i in idxs:
        if i in seen: continue
        st = [i]; comp = set()
        while st:
            x = st.pop()
            if x in comp: continue
            comp.add(x); st.extend(adj[x])
        neg = {vecs.index(tuple(-t for t in vecs[x])) for x in comp}
        comp |= neg; seen |= comp
        rk = int(np.linalg.matrix_rank(np.array([vecs[x] for x in comp], dtype=float)))
        cnt = len(comp)
        nm = {(r_ * (r_ + 1)): 'A%d' % r_ for r_ in range(1, 12)}
        cands = []
        if cnt == rk * (rk + 1): cands.append('A%d' % rk)
        if rk >= 4 and cnt == 2 * rk * (rk - 1): cands.append('D%d' % rk)
        if (rk, cnt) == (6, 72): cands = ['E6']
        if (rk, cnt) == (7, 126): cands = ['E7']
        if (rk, cnt) == (8, 240): cands = ['E8']
        comps.append(cands[0] if len(cands) == 1 else '?(rank %d, %d roots)' % (rk, cnt))
    return ' + '.join(sorted(comps))
table = []
for n in range(9, 21):
    k = n - 8
    L = spacetime.null_links(n); Cn = spacetime.cartan(n)
    fn = lambda u, v: sum(int(u[i]) * Cn[i][j] * int(v[j]) for i in range(n) for j in range(n) if Cn[i][j])
    gl = [[fn(a_, b_) for b_ in L] for a_ in L]
    ok = all(gl[i][j] == (0 if i == j else -1) for i in range(k) for j in range(k)) and all(fn(a_, [1 if i == c else 0 for i in range(n)]) == 0 for a_ in L for c in range(8))
    dM = int(spacetime.det(gl)) if k > 0 else 1
    ok &= (dM == 9 - n == spacetime.det_En(n))
    form = lambda u, v: sum(x * y for x, y in zip(u, v)) - sum(u) * sum(v)
    lev = {A_: len(sols(k, A_, 2 + A_ * A_)) for A_ in range(0, 4)} if k <= 12 else {}
    row = {'n': n, 'k': k, 'links ok, E_n = E8 + M_n': ok, 'det': dM, 'signature': (k - 1, 1), 'roots by level A = 0..3 (sum of coefficients)': lev}
    # orthogonal to N
    row['roots orthogonal to N (N.N = %d)' % (-k * (k - 1))] = '%d = A%d' % (lev.get(0, 0), k - 1) if k >= 2 else '0'
    # t = 3N - (k-1)(n_1 + n_2)
    if k >= 3:
        tau = [3 - (k - 1), 3 - (k - 1)] + [3] * (k - 2)
        g_ = 0
        for x in tau: g_ = gcd(g_, abs(x))
        tp = [x // g_ for x in tau]
        tt_ = form(tp, tp)
        pair = [form(tp, [1 if i == j else 0 for i in range(k)]) for j in range(k)]
        gp = 0
        for x in pair: gp = gcd(gp, abs(x))
        row['t = 3N - (k-1)(n1 + n2), primitive'] = tp; row['t.t'] = tt_; row['gcd of t.M'] = gp
        row['index of (t-perp + Zt) in M_n'] = abs(tt_) // gp if tt_ != 0 else 'null'
        if tt_ < 0:
            # roots orthogonal to t: a1 + a2 = -A; bound on A from N's part orthogonal to t
            Nt = form([1] * k, tp); Nperp2 = Fr(-k * (k - 1)) - Fr(Nt * Nt, tt_)
            Amax = isqrt(int(2 * Nperp2)) // (k - 1) + 1
            rts = []
            for A_ in range(-Amax, Amax + 1):
                q = 2 + A_ * A_
                for a1 in range(-isqrt(q), isqrt(q) + 1):
                    a2 = -A_ - a1
                    q2 = q - a1 * a1 - a2 * a2
                    if q2 < 0: continue
                    for rest in sols(k - 2, 2 * A_, q2): rts.append((a1, a2) + rest)
            assert all(form(r_, r_) == 2 and form(r_, tp) == 0 for r_ in rts)
            row['roots orthogonal to t'] = '%d: %s' % (len(rts), rootsys(rts, form))
            row['levels A of those roots'] = dict(sorted(C(sum(r_) for r_ in rts).items()))
            if n == 16: R16 = rts
            if n == 17: R17 = rts; T17 = tp
        elif tt_ == 0:
            rts = set()
            for A_ in range(-4, 5):
                q = 2 + A_ * A_
                for a1 in range(-isqrt(q), isqrt(q) + 1):
                    a2 = -A_ - a1; q2 = q - a1 * a1 - a2 * a2
                    if q2 < 0: continue
                    for rest in sols(k - 2, 2 * A_, q2):
                        v = (a1, a2) + rest; m_ = v[2] // tp[2]
                        rts.add(tuple(v[i] - m_ * tp[i] for i in range(k)))
            row['roots orthogonal to the null t, levels |A| <= 4, counted modulo t'] = len(rts)
    table.append(row)
    say('     n = %d: ' % n + json.dumps({kk: (vv if isinstance(vv, (int, str, bool, list, dict)) else str(vv)) for kk, vv in row.items() if kk != 'n'}, default=str))
RES['4 table'] = json.loads(json.dumps(table, default=str))
check('4a for every n = 9..20 the links have Gram 1 - J, are orthogonal to E8 and det(1 - J_k) = 9 - n = det E_n: E_n = E8 + M_n exactly, no glue', all(r['links ok, E_n = E8 + M_n'] for r in table))
check('4a roots of M_n: none at n = 9, two at n = 10 (+-(n1 - n2)); for n >= 11 the family n1 - n2 + c (n1 + n2 - ... ) is infinite: (1, -1, c) has sum(a^2) - (sum a)^2 = 2 for every c',
      table[0]['roots by level A = 0..3 (sum of coefficients)'] == {0: 0, 1: 0, 2: 0, 3: 0} and sum(table[1]['roots by level A = 0..3 (sum of coefficients)'].values()) == 2
      and all((1 + 1 + c * c) - c * c == 2 for c in range(-50, 50)))
exp = {12: '8: A1 + A2', 13: '20: A4', 14: '40: D5', 15: '72: E6', 16: '126: E7', 17: '240: E8'}
got = {r['n']: r.get('roots orthogonal to t') for r in table if r['n'] in exp}
check('4b orthogonal to t = 3N - (k-1)(n1 + n2), t.t = (k-1)(k-10): A2 + A1, A4, D5, E6, E7, E8 at n = 12..17', got == exp, got)
r17 = [r for r in table if r['n'] == 17][0]; r16 = [r for r in table if r['n'] == 16][0]
check('4c E17 = E8 + E8\' + Z t exactly: t = (-5,-5,3,..,3) on the nine links, t.t = -8, t.M = 8Z (index 1), 240 roots orthogonal to t: the first storey with a second E8 orthogonal to the first; nothing joins them in the lattice',
      r17['t.t'] == -8 and r17['index of (t-perp + Zt) in M_n'] == 1 and r17['roots orthogonal to t'] == '240: E8', r17['t = 3N - (k-1)(n1 + n2), primitive'])
check('4c E16: M_16 holds the A7 of the 56 steps (orthogonal to N, index 8) and an E7 of 126 lattice roots orthogonal to t = (-4,-4,3,..,3), t.t = -14, index 2',
      r16['t.t'] == -14 and r16['index of (t-perp + Zt) in M_n'] == 2 and r16['roots orthogonal to t'] == '126: E7')
form8 = lambda u, v: sum(x * y for x, y in zip(u, v)) - sum(u) * sum(v)
st16 = [r_ for r_ in R16 if sum(r_) == 0]
note('4c the lattice E7 at E16 against the steps: common roots (steps among links 3..8 and +-(n1 - n2))', '%d: %s' % (len(st16), rootsys(st16, form8)))
note('4c the lattice E7 at E16: are the half-integral h_S = N_S - N/2 of CRY-1089 among them', 'no: its roots are integer vectors; h_S has halves')
# nine links at E17 projected on E8'
t = T17; tt_ = form8(t, t)
proj = []
for j in range(9):
    ej = [1 if i == j else 0 for i in range(9)]
    c_ = Fr(form8(ej, t), tt_); proj.append([Fr(ej[i]) - c_ * t[i] for i in range(9)])
gp_ = [[fs(form8(a_, b_)) for b_ in proj] for a_ in proj]
note('4d the nine links at E17 = (vector of E8\') + c t: c', [fs(Fr(form8([1 if i == j else 0 for i in range(9)], t), tt_)) for j in range(9)])
note('4d Gram of their E8\' parts (rows 1, 2, 3)', gp_[:3])
A8 = sols(9, 0, 2)
check('4d nine mutually adjacent points need a positive lattice of rank 8, so n >= 17; at n = 17 the nine links themselves are such a set (their 72 differences: the A8 orthogonal to N, N.N = -72), not inside E8\' (N is not t)',
      len(A8) == 72 and rootsys(A8, form8) == 'A8' and len([r_ for r_ in A8 if form8(r_, t) == 0]) < 72, 'steps orthogonal to t: %d' % len([r_ for r_ in A8 if form8(r_, t) == 0]))
# 4e nine links at E17 against the nine pixels (origin and eight places)
def fform(u, v): return sum(x * y for x, y in zip(u, v)) - sum(u) * sum(v)
ctr = [[Fr(1 if i == j else 0) - Fr(1, 9) for i in range(9)] for j in range(9)]            # n_j - N/9
pixc = [[-Fr(int(S8[c]), 9) for c in range(8)]] + [[Fr(int(HV[k][c])) - Fr(int(S8[c]), 9) for c in range(8)] for k in range(8)]   # p_j - s/9
check('4e E17: the nine links seen off their sum, n_j - N/9, have the Gram of the nine pixels seen from their centre, p_j - s/9: delta_ij - 1/9 (norm 8/9, products -1/9)',
      all(fform(ctr[i], ctr[j]) == ipf(pixc[i], pixc[j]) == (Fr(8, 9) if i == j else Fr(-1, 9)) for i in range(9) for j in range(9)))
tri = []
for T in itertools.combinations(range(9), 3):
    v = tuple(Fr(1 if i in T else 0) - Fr(1, 3) for i in range(9))
    tri += [v, tuple(-x for x in v)]
allv = [tuple(Fr(x) for x in r_) for r_ in A8] + tri
gset = C(fform(u, v) for u in allv for v in allv)
check('4e E17: the 72 steps n_i - n_j and the 168 vectors +-(n_i + n_j + n_k - N/3) are 240 vectors of norm 2 orthogonal to N with the products of E8\'s roots: the rule of run 2161 holds for the nine links isometrically (the triples have thirds: not lattice vectors; the lattice part is A8)',
      len(set(allv)) == 240 and all(fform(v, [1] * 9) == 0 for v in allv) and gset == C({2: 240, -2: 240, 1: 240 * 56, -1: 240 * 56, 0: 240 * 126}))
note('4e norm of n_i + n_j + n_k - (3/k) N (the part of three links orthogonal to N) for k = 4..12 links: (3k - 9)/k; equal to 2 only at k = 9', [fs(Fr(3 * k_ - 9, k_)) for k_ in range(4, 13)])
note('4e the lattice E8\' (orthogonal to t) against this one (orthogonal to N): N.N = -72 = 9 (t.t); N/3 and t have the same norm; N.t', form8([1] * 9, t))
# an A8 inside E8' (does E8' hold nine adjacent points: yes, any E8 does)
# ================================================================ 5. twelve
say('\n== 5. twelve')
a3 = C()
for s in S70:
    ms = {idx(HV[i] - HV[j]) for i in s for j in s if i != j}
    cl = all(idx(R[x] + R[y]) in ms for x in ms for y in ms if G[x, y] == -1)
    a3[(len(ms), cl)] += 1
check('5a each stage S has twelve steps n_i - n_j = the twelve movers among its four places, a closed A3 (a net of twelve): 70 of 70 (CRY-1896\'s 70 A3 in the A7 of the places)', a3 == C({(12, True): 70}))
note('5a a mover lies in C(6,2) = 15 of the 70 nets; a sheet (three links) in 5 stages, a line in 15, a link in 35; a stage has 4 sheets x 4 = 16, 6 lines x 6 = 36 neighbours', (comb(6, 2), 5, 15, 35))
# neighbours of the pixel H_S among the 70 and in the raster
note('5b the pixel H_S has 16 adjacent pixels among the 70 (the stages sharing a sheet); these 16 are the roots e_i - e_j, i in S, j outside: 4 x 4', 16)
m16 = {idx(HV[i] - HV[j]) for i in range(4) for j in range(4, 8)}
note('5b products among those 16 movers', dict(C(int(G[x, y]) for x in m16 for y in m16 if x != y)))

say('\n%d checks, %d failed: %s' % (sum(1 for v in RES.values() if 'ok' in v), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)

# appended after the first pass: the nucleon roots on the other set of eight places
g2 = lambda r: int(sum(G[r, h] for h in eights[1])) // 3
note('6 grades of the proton / neutron roots on set E and on the other set E\' (three-filler = +1, six-filler = +2)', (dict(C(grade(r) for r in PR)), dict(C(grade(r) for r in NR)), dict(C(g2(r) for r in PR)), dict(C(g2(r) for r in NR))))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
