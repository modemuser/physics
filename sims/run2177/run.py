"""run2177: pions and the other light mesons as sums of a quark root and an antiquark root (tick's labels, eight places);
the photon as the Cartan direction of Q on a level of the stack (an imaginary root m delta of affine E8), made where
a root meets its opposite; the neutral partners of the movers; a guide on the pion's mass.
Labels: the tick's frame (CRY-1885), standard order.  Exact integers / Fractions.  Setup copied from sims/run2172/run.py.
Run: PYTHONPATH=. .venv/bin/python sims/run2177/run.py > sims/run2177/out.txt
"""
import sys, os, json, itertools, collections, csv
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, frame as Fm
from physics.labels import tick_frame_label

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def fs(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
BITS = np.array([tick.bits(ROOTS[i]) for i in range(240)], dtype=np.int64)
LAB = [tick_frame_label(ROOTS[i]) for i in range(240)]
FR4 = [tuple(int(x) for x in Fm.frame(ROOTS[r])) for r in range(240)]
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o

# ---------------------------------------------------------------- 0. places, nucleon roots, changer, movers (as runs 2160, 2161)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ np.array(e8.THETA, dtype=np.int64))
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: frozenset(k for k, h in enumerate(H5) if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1 and len(J6) == 6 and len(eights) == 2
CH = next(iter(cset))
MOV = sorted({idx(R[a] - R[b]) for a in H5 for b in H5 if a != b})
MOVPAIR = {idx(R[H5[i]] - R[H5[j]]): (j, i) for i in range(5) for j in range(5) if i != j}   # mover h_i - h_j: 'from place j to place i'
s5 = R[H5].sum(axis=0); cv = R[CH]
kind = {}
for r in range(240): kind[r] = LAB[r].kind
for h in H5: kind[h] = 'place'; kind[NEG[h]] = '-place'
for p in P: kind[p] = 'p'; kind[NEG[p]] = 'e'
for n in N: kind[n] = 'n'; kind[NEG[n]] = 'nu'
for m in MOV: kind[m] = 'mover'
kind[CH] = 'c'; kind[NEG[CH]] = '-c'
for j in J6: kind[j] = 'joiner'; kind[NEG[j]] = '-joiner'
check('0 five places, 10 + 10 nucleon roots, one changer, 20 movers, six joiners, two eights', len(H5) == 5 and len(MOV) == 20)


import random
from physics import spacetime as ST
X3 = eights[0][5:]                                    # the three added places of one eight (the three colours of one member of X)
assert {idx(R[a] - R[b]) for a in X3 for b in X3 if a != b} == {idx(R[a] - R[b]) for a in eights[1][5:] for b in eights[1][5:] if a != b}
GLU = sorted({idx(R[a] - R[b]) for a in X3 for b in X3 if a != b})
qdir = [Fr(int(s5[i]), 6) + Fr(int(cv[i]), 2) for i in range(8)]          # the direction of Q: <x, qdir> = Q(x)
CAF = [[int(x) for x in row] for row in CA]
def ipf(u, v): return sum(Fr(u[i]) * CAF[i][j] * Fr(v[j]) for i in range(8) for j in range(8) if CAF[i][j])
Qof = lambda r: LAB[r].charge
a_of = lambda r: Fr(ip(R[r], s5), 3); nz_of = lambda r: -ip(R[r], cv)
check('0 Y = <x, s5>/6, T3 = <x, c>/2, Q = <x, qdir> on all 240 (tick labels); |qdir|^2 = 4/3',
      all(LAB[r].Y == Fr(ip(R[r], s5), 6) and LAB[r].T3 == Fr(ip(R[r], cv), 2) and ipf(R[r], qdir) == Qof(r) for r in range(240)) and ipf(qdir, qdir) == Fr(4, 3))
def nm(r):
    """the nucleus picture's name of a root, with its places"""
    k = kind[r]
    if k in ('place', '-place'): return k + str([i for i, h in enumerate(H5) if abs(G[r, h]) == 2][0])
    if k == 'mover': return 'mover%d>%d' % MOVPAIR[r]
    if k in ('p', 'n', 'e', 'nu'): return k + ''.join(str(i) for i in sorted(slot[r] if r in slot else slot[NEG[r]]))
    return k

# ================================================================ 1. mesons as sums of a quark root and an antiquark root
say('\n== 1. quark roots, antiquark roots, and their sums')
QK = [r for r in range(240) if LAB[r].colour == '3' and LAB[r].kind != 'X']       # colour 3, not X: the quarks
AQ = [NEG[r] for r in QK]
qtype = {}
for r in QK:
    k = LAB[r].kind; pr = [int(x) for x in G[r, H5]]
    if k == 'Q':
        qtype[r] = ('uL' if LAB[r].T3 == Fr(1, 2) else 'dL', (pr.index(1),))
    elif k == 'ubar(u)':
        qtype[r] = ('uR', (pr.index(0),))
    else:
        qtype[r] = ('dR', tuple(i for i in range(5) if pr[i] == -1))
colour_of = {}
for r in QK:                                           # the colour index: by the product with the three gluon-movers' places
    v = tuple(int(x) for x in G[r, X3]); t = qtype[r][0]
    colour_of[r] = {(-1, 0, 0): 0, (0, -1, 0): 1, (0, 0, -1): 2, (0, 1, 1): 0, (1, 0, 1): 1, (1, 1, 0): 2}[v]
tq = C((qtype[r][0], fs(Qof(r)), fs(LAB[r].T3), fs(LAB[r].Y), len(qtype[r][1])) for r in QK)
say('   quarks (colour 3; name, Q, T3, Y, number of ring places in the name): count', dict(tq))
check('1 quark roots: 75 = 15 u_L + 15 d_L (one ring place each) + 15 u_R (one place) + 30 d_R (a pair of places), three colours each; antiquarks their 75 opposites; 12 X and 6 gluons the other coloured roots',
      len(QK) == 75 and C(qtype[r][0] for r in QK) == C(uL=15, dL=15, uR=15, dR=30) and all(C(colour_of[r] for r in QK if qtype[r][0] == t)[0] * 3 == n for t, n in (('uL', 15), ('dL', 15), ('uR', 15), ('dR', 30)))
      and sum(1 for r in range(240) if LAB[r].colour in ('3', '3b')) == 162)
check('1 u_L(k, a) - d_L(k, a) = the changer for every ring place k and colour a (15 of 15)',
      all(idx(R[u] - R[d]) == CH for u in QK for d in QK if qtype[u][0] == 'uL' and qtype[d][0] == 'dL' and qtype[u][1] == qtype[d][1] and colour_of[u] == colour_of[d]))
sums = C(); ways = collections.defaultdict(C); bytype = C(); examples = {}
hand = {'uL': 'L', 'dL': 'L', 'uR': 'R', 'dR': 'R'}
for q in QK:
    for b in AQ:
        v = R[q] + R[b]; qb = NEG[b]
        tt = (qtype[q][0], qtype[qb][0] + '~')
        if not v.any():
            sums['zero (Cartan h_q)'] += 1; continue
        s = idx(v)
        if s < 0: sums['not a root'] += 1; bytype[tt + ('not a root',)] += 1; continue
        if LAB[s].colour == '1':
            sums['colourless root'] += 1; ways[s][tt] += 1
            bytype[tt + (kind[s].lstrip('-') if kind[s] not in ('p', 'n', 'e', 'nu') else kind[s],)] += 1
            examples.setdefault((tt, kind[s]), (qtype[q], colour_of[q], qtype[qb], colour_of[qb], nm(s)))
        else:
            sums['coloured root (%s)' % LAB[s].kind] += 1
say('   75 x 75 sums q + qbar\':', dict(sums))
colourless = [r for r in range(240) if LAB[r].colour == '1']
check('1 the colourless sums that are roots are ALL 72 colourless roots (the E6 beside colour): 10 places and opposites, 20 movers, +-changer, 10 + 10 + 10 + 10 proton, neutron, electron, neutrino roots',
      set(ways) == set(colourless) and len(colourless) == 72, dict(C(kind[s].lstrip('-') for s in ways)))
JOIN32 = set(H5) | {NEG[h] for h in H5} | set(MOV) | {CH, NEG[CH]}
same = {s for s in ways if all(hand[t[0]] == hand[t[1][:-1]] for t in ways[s])}
flip = {s for s in ways if all(hand[t[0]] != hand[t[1][:-1]] for t in ways[s])}
check('1 by handedness: sums of two of one hand (L with L~, R with R~) are exactly run 2176\'s 32 joining roots (10 places and opposites, 20 movers, +-changer); sums of unlike hands exactly the 40 doublet roots (proton, neutron, electron, neutrino roots); no root is both',
      same == JOIN32 and flip == set(colourless) - JOIN32 and len(same) == 32 and len(flip) == 40)
say('   colourless sums by (quark, antiquark, what the sum is): ways')
for k, v in sorted(bytype.items(), key=str):
    if k[2] != 'not a root': say('     %-5s + %-5s -> %-8s %4d' % (k[0], k[1], k[2], v))
RES['sums_by_type'] = {str(k): v for k, v in bytype.items()}
say('   one root of each kind: ways it is a sum, and (Q, T3, Y, A, N - Z):')
rows = []
for nmk, s in (('place h0 (e^c)', H5[0]), ('-place', NEG[H5[0]]), ('changer (W+)', CH), ('-changer (W-)', NEG[CH]), ('mover', MOV[0]), ('proton root', P[0]), ('neutron root', N[0]), ('electron root', NEG[P[0]]), ('neutrino root', NEG[N[0]])):
    row = (nmk, nm(s), sum(ways[s].values()), dict(ways[s]), fs(Qof(s)), fs(LAB[s].T3), fs(LAB[s].Y), fs(a_of(s)), nz_of(s))
    rows.append(row); say('     %-16s %-10s ways %2d %s | Q %s T3 %s Y %s A %s N-Z %s' % row)
RES['one_of_each'] = [list(map(str, r)) for r in rows]
check('1 every root of a kind is a sum in the same number of ways: place 12, mover 18, changer 15, doublet root 15 (predicted 9, 18, 15, 9: two of four wrong)',
      all(sum(ways[h].values()) == 12 for h in JOIN32 if kind[h] in ('place', '-place')) and all(sum(ways[m].values()) == 18 for m in MOV)
      and sum(ways[CH].values()) == 15 and all(sum(ways[s].values()) == 15 for s in flip),
      dict(C((kind[s].lstrip('-') if kind[s] in ('place', '-place', 'c', '-c') else kind[s], sum(ways[s].values())) for s in ways)))
# the charged pion's three candidates, and the neutral ones
say('   colourless roots of charge +1 (the textbook pi+ = u dbar has Q = 1, colourless): (kind, T3, Y): count',
    dict(C((kind[s], fs(LAB[s].T3), fs(LAB[s].Y)) for s in colourless if Qof(s) == 1)))
say('   of charge 0:', dict(C((kind[s], fs(LAB[s].T3), fs(LAB[s].Y)) for s in colourless if Qof(s) == 0)))
# which places: examples and rules
def rule_LL():
    ok = True
    for q in QK:
        for q2 in QK:
            if qtype[q][0] in ('uL', 'dL') and qtype[q2][0] in ('uL', 'dL'):
                s = idx(R[q] - R[q2]); (i,), (j,) = qtype[q][1], qtype[q2][1]
                same_c = colour_of[q] == colour_of[q2]; same_t = qtype[q][0] == qtype[q2][0]
                if same_c and same_t and i != j: ok &= s >= 0 and kind[s] == 'mover' and set(MOVPAIR[s]) == {i, j}
                if same_c and not same_t and i == j: ok &= s in (CH, NEG[CH])
                if same_c and not same_t and i != j: ok &= s < 0
    return ok
check('1 left with left: q_L(place i) + qbar_L(place j), one colour: same kind, i != j -> the mover between places i and j (u and d give the SAME mover); u with dbar at ONE place -> the changer; u with dbar at two places (changer + mover) -> not a root', rule_LL())
pl_rule = C(); 
for q in QK:
    for q2 in QK:
        if qtype[q][0] == 'uR' and qtype[q2][0] == 'dR' and colour_of[q] == colour_of[q2]:
            s = idx(R[q] - R[q2])
            (k,) = qtype[q][1]
            pl_rule[('root ' + kind[s] if s >= 0 else 'no root', 'k in pair' if k in qtype[q2][1] else 'k outside pair', (int(nm(s)[-1]) in qtype[q2][1] and int(nm(s)[-1]) != k) if s >= 0 else None)] += 1
say('   right with right, u_R(k) + dbar_R({i,j}), one colour (what, k against the pair, the place is the OTHER one of the pair):', dict(pl_rule))
check('1 u_R(k) + dbar_R({k, j}) = the place h_j (Q = +1, Y = 1, T3 = 0); with k outside the pair: no root', set(pl_rule) == {('root place', 'k in pair', True), ('no root', 'k outside pair', None)}, dict(pl_rule))
fl_rule = C()
for q in QK:
    for q2 in QK:
        if hand[qtype[q][0]] != hand[qtype[q2][0]] and colour_of[q] == colour_of[q2]:
            s = idx(R[q] - R[q2])
            if s < 0: continue
            sl = slot[s] if s in slot else slot[NEG[s]]
            fl_rule[(qtype[q][0], qtype[q2][0] + '~', kind[s], 'places of the pair: ' + ('slot = the two' if set(qtype[q][1]) | set(qtype[q2][1]) == set(sl) else 'slot inside' if set(sl) <= set(qtype[q][1]) | set(qtype[q2][1]) else 'slot disjoint' if not set(sl) & (set(qtype[q][1]) | set(qtype[q2][1])) else 'other'), len(set(qtype[q][1]) | set(qtype[q2][1])))] += 1
say('   unlike hands (q, qbar, sum, its slot against the ring places in the two names, number of places named): ways')
for k, v in sorted(fl_rule.items()): say('     ', k, v)
RES['flip_rule'] = {str(k): v for k, v in fl_rule.items()}
# pi0: the zero sums.  h_u - h_d
check('1 pi0 = u ubar - d dbar: the sums that vanish are q + (-q) only (75), i.e. the Cartan element h_q; h_uL - h_dL (one place, one colour) = h_c: the changer\'s own Cartan direction (T3), the same for all 15',
      sums['zero (Cartan h_q)'] == 75)
uL_ = {(qtype[r][1][0], colour_of[r]): r for r in QK if qtype[r][0] == 'uL'}; dL_ = {(qtype[r][1][0], colour_of[r]): r for r in QK if qtype[r][0] == 'dL'}
check('1 summed over the three colours at ring place k: (h_u - h_d) = 3 h_c (colourless, pure T3: the pi0 shape), and (h_u + h_d) = 6 h_k - s5 (colourless: 1/5 of s5 (Y) and 6 P_k, the place\'s own direction: the eta/omega shape); between two places the difference is 6 (h_k - h_l) = 6 h_mover',
      all((sum(R[uL_[k, a]] - R[dL_[k, a]] for a in range(3)) == 3 * cv).all() and (sum(R[uL_[k, a]] + R[dL_[k, a]] for a in range(3)) == 6 * R[H5[k]] - s5).all() for k in range(5)))
check('1 the count behind pi0 -> two photons in the textbook (from memory: the triangle\'s weight is the sum over colours of 2 T3 Q^2 on u_L, d_L): 3 (4/9 - 1/9) = 1 at every ring place, on the tick\'s labels; and <h_c, Qdir> = 1: the pi0 direction is not at right angles to the photon\'s',
      all(sum(2 * LAB[q].T3 * Qof(q) ** 2 for q in [uL_[k, a] for a in range(3)] + [dL_[k, a] for a in range(3)]) == 1 for k in range(5)) and ipf(cv, qdir) == 1)
wv = [(p_, n_) for p_ in P for n_ in N if slot[p_] == slot[n_] and idx(R[p_] - R[n_]) == CH]
check('1 pi+ -> l+ nu by charges: the changer (= u_L + dbar_L) is in ten closed threes c = p_S + (-n_S), one a slot S: a charged anti-doublet root (positron type) and a neutrino root of the same pair of ring places (CRY-1886\'s ten W vertices)', len(wv) == 10)
# components of h_q on the eight directions come in part 2c.  Mesons with generation: movers as flavour changers
say('   ring place = generation in the tick\'s frame (CRY-975): a mover i>j is q_L(i) + qbar_L(j): the textbook\'s shape d sbar (K0), or its right-handed twin; NOT u ubar - d dbar.')
mov_ways = C()
for m in MOV:
    for t, n in ways[m].items(): mov_ways[t] += n
say('   the 20 movers as sums, by type (total ways):', dict(mov_ways), '| per mover:', dict(ways[MOV[0]]))
ch_ways = dict(ways[CH]); say('   the changer as sums:', ch_ways, '| a place:', dict(ways[H5[0]]))
RES['ways'] = dict(mover=dict((str(k), v) for k, v in ways[MOV[0]].items()), changer=dict((str(k), v) for k, v in ch_ways.items()), place=dict((str(k), v) for k, v in ways[H5[0]].items()), proton=dict((str(k), v) for k, v in ways[P[0]].items()), neutron=dict((str(k), v) for k, v in ways[N[0]].items()))

# ================================================================ 2. the affine algebra: a root meets its opposite on another level
say('\n== 2. E8 with its levels (affine E8): [e_(a + m delta), e_(-a + m\' delta)]')
EM = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    EM[i, i] = 1
    for j in range(i): EM[i, j] = CA[i, j]
def eps(r, s): return -1 if int(R[r] @ EM @ R[s]) % 2 else 1
check('2 the sign: eps(a, b) eps(b, a) = (-1)^<a,b> and eps(a, a) = -1 on all pairs of roots', all(eps(r, s) * eps(s, r) == (-1) ** int(G[r, s]) for r in range(240) for s in range(0, 240, 7)) and all(eps(r, r) == -1 for r in range(240)))
# elements: dict {key: coefficient}; keys ('h', i) = the simple root a_i as a Cartan element, ('e', r).  [h, e_a] = <h, a> e_a, [e_a, e_-a] = -a, [e_a, e_b] = eps(a, b) e_(a+b)
def br0(x, y):
    if x[0] == 'h' and y[0] == 'h': return {}
    if x[0] == 'h': 
        c = int(CA[x[1]] @ R[y[1]]); return {y: c} if c else {}
    if y[0] == 'h':
        c = int(CA[y[1]] @ R[x[1]]); return {x: -c} if c else {}
    r, s = x[1], y[1]
    if s == NEG[r]: return {('h', i): -int(R[r][i]) for i in range(8) if R[r][i]}
    if G[r, s] == -1: return {('e', idx(R[r] + R[s])): eps(r, s)}
    return {}
def form0(x, y):
    if x[0] == 'h' and y[0] == 'h': return int(CA[x[1], y[1]])
    if x[0] == 'e' and y[0] == 'e' and y[1] == NEG[x[1]]: return -1
    return 0
def add(d, e, c=1):
    for k, v in e.items():
        d[k] = d.get(k, 0) + c * v
        if d[k] == 0: del d[k]
    return d
def BR(X, Y):
    """affine: keys (key0, level) and 'K' (central).  [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x, y) K"""
    out = {}
    for (kx, cx) in X.items():
        if kx == 'K': continue
        for (ky, cy) in Y.items():
            if ky == 'K': continue
            (x, m), (y, n) = kx, ky
            add(out, {(z, m + n): v for z, v in br0(x, y).items()}, cx * cy)
            if m + n == 0 and m != 0:
                f = form0(x, y)
                if f: add(out, {'K': m * f}, cx * cy)
    return out
BASIS0 = [('h', i) for i in range(8)] + [('e', r) for r in range(240)]
rng = random.Random(2177)
def jac(a, b, c):
    A, B, Cc = {a: 1}, {b: 1}, {c: 1}
    t = {}; add(t, BR(A, BR(B, Cc))); add(t, BR(B, BR(Cc, A))); add(t, BR(Cc, BR(A, B)))
    return not t
ntr = 0; okj = True
for _ in range(30000):
    a, b = rng.choice(BASIS0), rng.choice(BASIS0)
    # bias to triples that do not vanish trivially: third from the roots near the first two
    c = rng.choice(BASIS0)
    m, n = rng.randint(-3, 3), rng.randint(-3, 3); l = rng.choice([-m - n, rng.randint(-3, 3)])
    okj &= jac((a, m), (b, n), (c, l)); ntr += 1
for r in rng.sample(range(240), 60):                   # the triples the statement is about: (e_a, e_-a, anything), levels summing to 0 or not
    for c in BASIS0:
        for (m, n, l) in ((1, -1, 0), (2, 1, -3), (1, 0, -1), (3, -1, 2)):
            okj &= jac((('e', r), m), (('e', NEG[r]), n), (c, l)); ntr += 1
check('2 Jacobi\'s identity for [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x, y) K, with the central term, on %d triples (30000 random; 60 roots with their opposites against all 248 at four sets of levels)' % ntr, okj)
def cartan_of(X, lev):
    """the Cartan part on a level as a vector in root coordinates, or None if X has another part"""
    v = [0] * 8
    for k, c in X.items():
        if k == 'K': continue
        if k[1] != lev or k[0][0] != 'h': return None
        v[k[0][1]] += c
    return v
ok2a = True
for r in range(240):
    for (m, n) in ((0, 0), (1, 0), (0, 1), (2, 3), (1, -1), (-2, 2), (3, -5)):
        X = BR({(('e', r), m): 1}, {(('e', NEG[r]), n): 1})
        v = cartan_of(X, m + n)
        ok2a &= v is not None and v == [-int(x) for x in R[r]] and X.get('K', 0) == (-m if m + n == 0 else 0)
check('2a [e_a t^m, e_-a t^m\'] = -(h_a t^(m+m\') + m delta_(m+m\',0) K) for all 240 roots and seven pairs of levels (h_a = the root a as a Cartan element; the overall sign is the convention (e_a, e_-a) = -1): a root meeting its opposite gives its own Cartan direction on level m + m\', nothing else', ok2a)
# level m + m' is kept by the tick: a climbs -f a day, -a climbs +f
check('2a the level is kept by the day: a root climbs -f(a) levels a day and its opposite +f(a) (physics.tick.level_after_a_day), so m + m\' is the same every day',
      all(tick.level_after_a_day(ROOTS[r]) == -int(F[r]) and F[NEG[r]] == -F[r] for r in range(240)))
# 2b: the component of h_a along Q
def qlevel(k): return {(('h', i), k): qdir[i] for i in range(8) if qdir[i]}
ok2b = all(BR(qlevel(k), {(('e', r), n): 1}) == ({(('e', r), n + k): Qof(r)} if Qof(r) else {}) for r in range(240) for (k, n) in ((0, 0), (1, 0), (2, -1), (-1, 3)))
check('2b [Q t^k, e_b t^n] = Q(b) e_b t^(n+k) for all 240 roots: the direction of Q on a level acts on a root by its electric charge and on nothing else', ok2b)
share = lambda r: Qof(r) ** 2 / Fr(4, 3) / 2
check('2b h_a = (3/4) Q(a) Qdir + (a part perpendicular to Qdir), |h_a|^2 = 2: the share of h_a along Q is 3 Q(a)^2 / 8; it is not 0 exactly for the electrically charged roots',
      all(ipf(R[r], qdir) == Qof(r) for r in range(240)) and sum(1 for r in range(240) if share(r) != 0) == sum(1 for r in range(240) if Qof(r) != 0))
say('   coefficient of Qdir in h_a (= 3Q/4) and share of |h_a|^2 along Q (= 3Q^2/8), by kind:')
tabQ = C((kind[r] if kind[r] in ('place', '-place', 'p', 'n', 'e', 'nu', 'mover', 'c', '-c', 'joiner', '-joiner') else (qtype[r][0] if r in qtype else qtype[NEG[r]][0] + '~' if NEG[r] in qtype else LAB[r].kind), fs(Qof(r)), fs(Fr(3, 4) * Qof(r)), fs(share(r))) for r in range(240))
for k, v in sorted(tabQ.items()): say('     %-9s Q %5s  coefficient %5s  share %5s   (%d roots)' % (k + (v,)))
RES['Q_share'] = {str(k): v for k, v in tabQ.items()}
say('   electrically charged roots: %d of 240; neutral: %d (20 movers, 10 + 10 neutron and neutrino roots, 6 gluons, and the neutral coloured: %s)' % (
    sum(1 for r in range(240) if Qof(r) != 0), sum(1 for r in range(240) if Qof(r) == 0), dict(C(LAB[r].kind for r in range(240) if Qof(r) == 0 and LAB[r].colour != '1' and LAB[r].kind != 'gluon'))))
# 2c: the eight Cartan directions
say('\n   2c. the eight Cartan directions in the tick\'s labels')
Pk = [[Fr(int(R[h][i])) - Fr(int(s5[i]), 5) for i in range(8)] for h in H5]             # P_k = h_k - s5/5
col = [[Fr(int(R[X3[a]][i] - R[X3[b]][i])) for i in range(8)] for a, b in ((0, 1), (1, 2))]
zdir = [Fr(int(s5[i])) - 5 * Fr(int(cv[i])) for i in range(8)]
B8 = [list(map(Fr, s5.tolist())), list(map(Fr, cv.tolist()))] + Pk[:4] + col
import sympy
gram8 = sympy.Matrix(8, 8, lambda i, j: sympy.Rational(ipf(B8[i], B8[j]).numerator, ipf(B8[i], B8[j]).denominator))
blocks_ok = all(gram8[i, j] == 0 for i in range(8) for j in range(8) if (i < 2) + 2 * (2 <= i < 6) + 3 * (i >= 6) != (j < 2) + 2 * (2 <= j < 6) + 3 * (j >= 6)) and gram8[0, 1] == 0
check('2c the eight are four blocks at right angles: Y (along s5, |s5|^2 = 30), T3 (along c), four of the places\' sl(5) (P_k = h_k - s5/5, sum P_k = 0), two of colour (the added three\'s sl(3)); rank 8',
      blocks_ok and gram8.rank() == 8 and all(sum(Pk[k][i] for k in range(5)) == 0 for i in range(8)), 'Gram of P_k: <P_i, P_k> = delta_ik - 1/5: %s' % all(ipf(Pk[i], Pk[k]) == (1 if i == k else 0) - Fr(1, 5) for i in range(5) for k in range(5)))
check('2c photon = s5/6 + c/2 (charge Q = Y + T3, squared length 4/3); the Z-type direction = s5 - 5c at right angles to it in the plane of Y and T3: charge <x, s5 - 5c> = 6Y - 10 T3 = -16 (T3 - (3/8) Q), squared length 80: the textbook\'s Z at sin^2 = 3/8',
      ipf(zdir, qdir) == 0 and ipf(zdir, zdir) == 80 and all(ipf(R[r], zdir) == 6 * LAB[r].Y - 10 * LAB[r].T3 == -16 * (LAB[r].T3 - Fr(3, 8) * Qof(r)) for r in range(240)))
def grp(r):
    k = kind[r]
    if k in ('place', '-place', 'p', 'n', 'e', 'nu', 'mover', 'c', '-c'): return k.lstrip('-') if k in ('-place', '-c') else k
    if r in qtype: return qtype[r][0]
    if NEG[r] in qtype: return qtype[NEG[r]][0] + '~'
    return LAB[r].kind
def shares(r):
    v = R[r]
    y = Fr(ip(v, s5) ** 2, 30); t = Fr(ip(v, cv) ** 2, 2)
    w = sympy.Matrix([sympy.Rational(ipf(v, b).numerator, ipf(v, b).denominator) for b in Pk[:4]]); gp = gram8[2:6, 2:6]
    pl = (w.T * gp.inv() * w)[0]
    w = sympy.Matrix([sympy.Rational(ipf(v, b).numerator, ipf(v, b).denominator) for b in col]); gc = gram8[6:8, 6:8]
    cl = (w.T * gc.inv() * w)[0]
    return (fs(y), fs(t), str(pl), str(cl), str(sympy.Rational(y.numerator, y.denominator) + sympy.Rational(t.numerator, t.denominator) + pl + cl))
sh = collections.defaultdict(C)
for r in range(240): sh[grp(r)][shares(r)] += 1
say('   how |h_a|^2 = 2 of a root divides over (Y, T3, places\' four, colour\'s two) = (6Y^2/5, 2 T3^2, ., .):')
for k in ('place', 'mover', 'c', 'p', 'n', 'e', 'nu', 'uL', 'dL', 'uR', 'dR', 'gluon', 'X'):
    say('     %-6s' % k, dict(sh[k]))
RES['shares'] = {k: {str(a): b for a, b in v.items()} for k, v in sh.items()}
check('2c the four parts add to 2 for every root; a mover lies wholly in the places\' four; the changer wholly in T3; a gluon wholly in colour; a place is 6/5 Y + 4/5 places',
      all(s[4] == '2' for v in sh.values() for s in v) and set(sh['mover']) == {('0', '0', '2', '0', '2')} and set(sh['c']) == {('0', '2', '0', '0', '2')} and set(sh['gluon']) == {('0', '0', '0', '2', '2')} and set(sh['place']) == {('6/5', '0', '4/5', '0', '2')})
# charges of each kind under P_k
pk_tab = collections.defaultdict(C)
for r in range(240): pk_tab[grp(r)][tuple(sorted(fs(ipf(R[r], Pk[k])) for k in range(5)))] += 1
say('   charges under the five P_k (sorted; they add to 0):')
for k in ('place', 'mover', 'c', 'p', 'n', 'e', 'nu', 'uL', 'dL', 'uR', 'dR', 'gluon', 'X'): say('     %-6s' % k, dict(pk_tab[k]))
RES['Pk_charges'] = {k: {str(a): b for a, b in v.items()} for k, v in pk_tab.items()}
check('2c under P_k: a mover i>j has +1 at one place, -1 at the other, 0 else; a nucleon root 2/5 at the three places outside its slot and -3/5 at the two of its slot (so P_k reads the slot); a place 4/5 at itself and -1/5 else; the changer, the gluons and X: 0',
      all(ipf(R[m], Pk[k]) == (1 if k == MOVPAIR[m][1] else -1 if k == MOVPAIR[m][0] else 0) for m in MOV for k in range(5))
      and all(ipf(R[a], Pk[k]) == (Fr(-3, 5) if k in slot[a] else Fr(2, 5)) for a in P + N for k in range(5))
      and all(ipf(R[H5[i]], Pk[k]) == (1 if i == k else 0) - Fr(1, 5) for i in range(5) for k in range(5))
      and all(ipf(R[r], Pk[k]) == 0 for r in [CH] + GLU + J6 for k in range(5)))
# what a mover's own Cartan direction sees
m0 = MOV[0]; seen = C((grp(r), int(G[r, m0])) for r in range(240) if G[r, m0] != 0)
say('   the mover %s meeting its opposite sheds h_m = P_i - P_j; the roots it sees (kind, charge <r, m>):' % nm(m0), dict(seen))
check('2c h_m of a mover i>j: charge on a nucleon root = +1 if j is in its slot and i is not, -1 the other way round, 0 else (6 + 6 of the 20; the same for proton and neutron roots): it reads exactly the slot change the mover makes; on places +1 at i, -1 at j; on the changer 0; electric charge, A and N - Z it does not see',
      all(int(G[a, m]) == ((1 if MOVPAIR[m][0] in slot[a] else 0) - (1 if MOVPAIR[m][1] in slot[a] else 0)) for m in MOV for a in P + N) and all(G[CH, m] == 0 for m in MOV)
      and all(C(int(G[a, m]) for a in P + N) == C({0: 8, 1: 6, -1: 6}) for m in MOV))
seenQ = C(grp(r) for r in range(240) if Qof(r) != 0)
say('   the photon direction sees (kind: roots):', dict(seenQ))
RES['mover_h_sees'] = {str(k): v for k, v in seen.items()}; RES['photon_sees'] = dict(seenQ)

# 2d: at E12
say('\n   2d. the imaginary root at E12')
dl = ST.delta(12); links = ST.null_links(12)
f12 = lambda u, v: ST.form(12, u, v)
check('2d delta = a_9 + theta is null and has product 0 with all eight simple roots of E8; m delta = -m n_1: a whole multiple of ONE link; <n_i, n_j> = -1, <n_i, n_i> = 0',
      f12(dl, dl) == 0 and all(f12(dl, tuple(int(i == k) for i in range(12))) == 0 for k in range(8)) and tuple(-x for x in dl) == links[0]
      and all(f12(links[i], links[j]) == (0 if i == j else -1) for i in range(4) for j in range(4)))
LT = Fm.link_turn(); imgs = [tuple(int(x) for x in np.linalg.matrix_power(LT, k) @ np.array(links[0])) for k in range(4)]
check('2d the other three links are images of -delta under the turn of the links s_10 s_11 s_12 (order 4, a Weyl element of E12 fixing E8): each link is an imaginary root of E12, null, and carries eight directions as delta does (the multiplicity 8 of a null root, CRY-288, is the same on a Weyl orbit)',
      sorted(imgs) == sorted(links) and Fm.link_turn_order() == 4, [links.index(v) + 1 for v in imgs if v in links])
say('   so the Cartan direction h on level k is the vector k delta = -k n_1 of E12 for EVERY h: the eight directions sit on the same null vector; the direction is E8\'s own label (a polarisation in E8), E12 does not see it.')
# the root a + m delta at E12: its part in the complement is m delta
say('   a real root a + m delta has complement part m delta (its E8 part is a); CRY-1613\'s light is f n_i with f a day sum: the same line, the vector c n_1.')
# run 2172's ten pairs of movers
ten = [(a, b) for a in MOV for b in MOV if a != b and sum(1 for x, y in zip(FR4[a], FR4[b]) if x != y) == 1]
tt = C((int(G[a, b]), tuple(x - y for x, y in zip(FR4[a], FR4[b])), 'root' if idx(R[a] - R[b]) >= 0 else 'no root') for a, b in ten)
say('   run 2172\'s pairs of movers whose frames (turn of four) differ on one link: %d ordered; (product, difference of frames, m - m\' a root?):' % len(ten), dict(tt))
check('2d the ten pairs of run 2172 are not a mover with its opposite (product -1, not -2; m - m\' is not a root): they are not the pairs that shed a Cartan direction; and for no root is frame(a) - frame(-a) = 2 frame(a) on one link',
      len(ten) == 20 and all(G[a, b] == -1 for a, b in ten) and not any(sum(1 for x in FR4[r] if x) == 1 for r in range(240)))
tenv = C(tuple(sorted(fs(ipf(R[a] - R[b], Pk[k])) for k in range(5))) for a, b in ten)
say('   m - m\' of those pairs under the P_k:', dict(tenv), '| squared length', set(int(ip(R[a] - R[b], R[a] - R[b])) for a, b in ten))

# ================================================================ 3. the table of carriers
say('\n== 3. charged carriers (roots) and neutral carriers (Cartan directions on delta)')
say('   kind        count  Q      Z=6Y-10T3   P_k                               colour   sheds on meeting its opposite (shares of |h|^2 = 2: Y, T3, places, colour)')
T3rows = []
for k, rs in (('place', H5), ('mover', MOV), ('changer', [CH]), ('proton rt', P), ('neutron rt', N), ('electron rt', [NEG[p] for p in P]), ('neutrino rt', [NEG[n] for n in N]), ('u_L', [r for r in QK if qtype[r][0] == 'uL']), ('d_L', [r for r in QK if qtype[r][0] == 'dL']), ('gluon', GLU), ('X (joiner)', J6)):
    r = rs[0]
    row = (k, len(rs), fs(Qof(r)), fs(ipf(R[r], zdir)), str(sorted(fs(ipf(R[r], Pk[i])) for i in range(5))), LAB[r].colour, str(shares(r)[:4]))
    T3rows.append(row); say('   %-11s %4d   %-5s  %-9s  %-34s %-7s %s' % row)
RES['table3'] = [list(r) for r in T3rows]
neutral_seen = {}
for nmk, d in (('photon Q', qdir), ('Z', zdir), ('P_0', Pk[0]), ('h_mover', [Fr(int(x)) for x in R[MOV[0]]]), ('h_changer (T3)', [Fr(int(x)) for x in cv]), ('Y', [Fr(int(x)) for x in s5])):
    cnt = C(grp(r) for r in range(240) if ipf(R[r], d) != 0); tot = sum(cnt.values())
    neutral_seen[nmk] = dict(cnt); say('   %-15s sees %3d roots:' % (nmk, tot), dict(cnt))
RES['neutral_sees'] = neutral_seen
check('3 the joining roots: a mover is charged under the places\' four ONLY (Q = Z = 0, no colour); the changer under T3 only (Q = 1, Z = -10); a place under Y and the places\' four (Q = 1, Z = 6)',
      all(ipf(R[m], zdir) == 0 and Qof(m) == 0 for m in MOV) and ipf(R[CH], zdir) == -10 and all(ipf(R[h], zdir) == 6 for h in H5))
check('3 neutron and neutrino roots: Q = 0 but Z = +-8 and P_k charges: they shed no Q on meeting their opposite, but Z and the places\' directions; the only roots that shed places\' directions ALONE are the 20 movers',
      all(Qof(n) == 0 and abs(ipf(R[n], zdir)) == 8 for n in N) and sorted(r for r in range(240) if shares(r)[2] == '2') == sorted(MOV))

# ================================================================ 4. GUIDE: frames at E12
say('\n== 4. GUIDE (marked): m^2 = T^2 - sum f_i^2 of the frames at E12 (turn of four, standard order), candidates for the pion against the nucleon roots')
def m2(r): return sum(FR4[r]) ** 2 - sum(x * x for x in FR4[r])
for k, rs in (('changer', [CH]), ('place', H5), ('proton root', P), ('neutron root', N), ('mover', MOV)):
    say('   %-13s (T, m^2): count' % k, dict(sorted(C((sum(FR4[r]), m2(r)) for r in rs).items())))
RES['guide_m2'] = {k: {str(a): b for a, b in C((sum(FR4[r]), m2(r)) for r in rs).items()} for k, rs in (('changer', [CH]), ('place', H5), ('proton', P), ('neutron', N), ('mover', MOV))}
say('   frames: changer', FR4[CH], '| places', [FR4[h] for h in H5], '| mean m^2: proton roots', fs(Fr(sum(m2(r) for r in P), 10)), 'neutron roots', fs(Fr(sum(m2(r) for r in N), 10)), 'places', fs(Fr(sum(m2(r) for r in H5), 5)))
say('   m^2(changer) / m^2(proton root) over the ten slots:', sorted(set(fs(Fr(m2(CH), m2(r))) for r in P)), '| a Cartan direction has weight 0: all day sums 0, the zero frame, m^2 = 0.')
say('   textbook, from memory (no pion mass is in the repo\'s PDG files, sims/run1833/pdg/ holds S004 and S035 only): m_pi+ = 139.570 MeV, m_pi0 = 134.977 MeV, m_p = 938.272 MeV: m_pi/m_N = 0.1488, (m_pi/m_N)^2 = 0.0221, m_pi0/m_pi+ = 0.9671.')

say('\n%d checks, %d failed: %s' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
