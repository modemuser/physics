"""run2183: where spin can sit.  S1 the hand (a grade mod 5) with spin 1/2 put in across the modem; S2 every sl(2) in the
commutant of the standard model in E8 (the places' sl(5)); S3 the D8 half-spinor frame.  Scores against measured
ground-state J-parity (registry/data/iaea_ground_states.csv, column jp); the photon and E1 / E2 as operators; the 56.
Labels: the tick's frame (reading A, CRY-1885), standard order.  Exact integers / Fractions.
Setup executed from sims/run2180/run.py (its section 0 and the quark roots), unchanged.
Run: PYTHONPATH=. .venv/bin/python sims/run2183/run.py > sims/run2183/out.txt
"""
import sys, os, json, itertools, collections, csv
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
SRC = os.path.join(ROOT, 'sims', 'run2180', 'run.py')
src = open(SRC).read().split('# ================================================================ 1. mesons')[0]
g_ = {'__file__': SRC, '__name__': 'setup2180'}
exec(compile(src, SRC, 'exec'), g_)
globals().update({k: v for k, v in g_.items() if not k.startswith('__')})
HERE = os.path.dirname(os.path.abspath(__file__))
C = collections.Counter
half = Fr(1, 2)
def js(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)
def jpeel(cnt):
    """multiset of m -> multiset of J"""
    cnt = C({k: v for k, v in cnt.items() if v}); out = C()
    while cnt:
        J = max(cnt); c = cnt[J]; assert c > 0 and J >= 0, (J, c)
        out[J] += c; m = -J
        while m <= J:
            cnt[m] -= c; assert cnt[m] >= 0
            if cnt[m] == 0: del cnt[m]
            m += 1
    return out
def cs(out):
    return ' + '.join((('%d x ' % v) if v > 1 else '') + js(J) for J, v in sorted(out.items())) or '-'

PKr = [Pk(R[r]) for r in range(240)]                     # <root, P_k>, k = 0..4
SLOTS = sorted(tuple(sorted(slot[p])) for p in P)
Pof = {tuple(sorted(slot[p])): p for p in P}; Nof = {tuple(sorted(slot[n])): n for n in N}

# ================================================================ 1. S1: the hand as a grade mod 5
say('\n== 1. S1: THE HAND.  grade(x) = 5 <x, P_k> mod 5')
grade = [int(5 * PKr[r][0]) % 5 for r in range(240)]
check('1 the grade 5<x, P_k> mod 5 is the same for every place k, and adds: grade(a + b) = grade(a) + grade(b) mod 5 on all pairs of roots whose sum is a root',
      all(len({int(5 * PKr[r][k]) % 5 for k in range(5)}) == 1 for r in range(240))
      and all((grade[a] + grade[b] - grade[idx(R[a] + R[b])]) % 5 == 0 for a in range(240) for b in range(240) if idx(R[a] + R[b]) >= 0))
gq = {t: {grade[r] for (tt, _, _), r in QA.items() if tt == t} for t in ('uL', 'dL', 'uR', 'dR')}
say('   grades of the quark roots:', {t: sorted(v) for t, v in gq.items()})
Lg = gq['uL'] | {(-g) % 5 for g in gq['dR']}; Rg = {(-g) % 5 for g in Lg}
HAND = ['L' if grade[r] in Lg else 'R' if grade[r] in Rg else '0' for r in range(240)]
bykind = collections.defaultdict(C)
for r in range(240): bykind[HAND[r]][kind[r]] += 1
say('   sizes by grade:', dict(sorted(C(grade).items())), '| by hand:', dict(C(HAND)))
for h_ in 'L0R': say('   hand', h_, dict(bykind[h_]))
check('1 the hand is a class of the grade: L = grades %s, R = %s, 0 = the 40 roots of the two sl(5) (20 still: gluons, W, X; 20 movers); 100 L, 100 R; every quark root as run 2177 named it; ALL 20 nucleon roots are R, the places L, electron and neutrino roots L, opposites of places R'
      % (sorted(Lg), sorted(Rg)),
      C(HAND) == C(L=100, R=100, **{'0': 40}) and all(HAND[r] == hand[t] for (t, _, _), r in QA.items())
      and all(HAND[r] == 'R' for r in P + N) and all(HAND[h] == 'L' for h in H5) and all(HAND[m] == '0' for m in MOV))
# no additive helicity
ex = [(a, b, idx(R[a] + R[b])) for a in range(240) if HAND[a] == 'L' for b in range(a) if HAND[b] == 'L' and idx(R[a] + R[b]) >= 0 and HAND[idx(R[a] + R[b])] == 'L']
ex2 = [(a, b) for a in range(240) if HAND[a] == 'L' for b in range(a) if HAND[b] == 'L' and idx(R[a] + R[b]) >= 0 and HAND[idx(R[a] + R[b])] == 'R']
LLL = C()
for (t1, p1, c1), a in QA.items():
    for (t2, p2, c2), b in QA.items():
        for (t3, p3, c3), d in QA.items():
            if t1 == 'uL' and t2 == 'uL' and t3 == 'dL' and (c1, c2, c3) == (0, 1, 2):
                r = idx(R[a] + R[b] + R[d])
                if r >= 0: LLL[(kind[r], HAND[r])] += 1
check('1 no helicity that adds: two L roots sum to an L root in %d cases and to an R root in %d (so no linear function is -1/2 on every L root); three L quark roots u_L u_L d_L of three colours sum to a root in %d cases, always a proton root (hand R), the same root that u_L u_R d_R gives'
      % (len(ex), len(ex2), sum(LLL.values())), len(ex) > 0 and set(LLL) == {('p', 'R')}, dict(LLL))
# partners across a Higgs-type root
say('   partner of a nucleon root a: roots x with the same Q, colourless, a - x a root; by (kind of x, hand of x, kind of a - x):')
for nmk, lst in (('proton root', P), ('neutron root', N)):
    part = C(); per = set()
    for a in lst:
        c_ = C()
        for x in range(240):
            if x != a and colourless(R[x]) and Qv(R[x]) == Qv(R[a]) and idx(R[a] - R[x]) >= 0:
                c_[(kind[x], HAND[x], kind[idx(R[a] - R[x])], HAND[idx(R[a] - R[x])])] += 1
        per.add(tuple(sorted(c_.items()))); part += c_
    say('     %s: %s  (the same for each of the ten: %s)' % (nmk, dict(per.pop()) if len(per) == 1 else dict(part), len(per) == 0))
pp = [(a, h) for a in P for h in H5 if idx(R[a] - R[h]) >= 0]
check('1 a proton root (R) has exactly three L partners of its charge: the three places outside its slot, joined by a neutrino root (a Higgs-type direction); (place, proton root) has the charges of the positron (e^c, and the opposite of the electron root): 30 such pairs = the 30 mass triangles of CRY-1886',
      len(pp) == 30 and all(H5.index(h) not in slot[a] and kind[idx(R[a] - R[h])] == 'nu' for a, h in pp))
nn_ = C((kind[x], HAND[x]) for a in N for x in range(240) if x != a and colourless(R[x]) and Qv(R[x]) == 0 and idx(R[a] - R[x]) >= 0)
check('1 a neutron root has NO L partner: the neutral colourless roots that differ from it by a root are movers (grade 0), other neutron roots (R) and none of hand L',
      all(k[1] != 'L' for k in nn_), dict(nn_))
say('   S1 count: (100 L roots) x (2,1) + (100 R roots) x (1,2) = 400 states = 100 four-component particles with antiparticles; the 40 roots of grade 0 and the 8 Cartan directions carry no hand.')

# ================================================================ 2. S2: every sl(2) in the places' sl(5)
say('\n== 2. S2: sl(2) IN THE COMMUTANT.  The standard model is in the still sl(5); what commutes with it in E8:')
comm = [r for r in range(240) if all(G[r, g] == 0 for g in GLU) and G[r, CH] == 0 and ip(R[r], s5) == 0]
check('2 the roots at right angles to the six gluons, the changer and Y (s5) are exactly the 20 movers: the commutant of su(3) x su(2) x u(1) in E8 is the places\' sl(5) (rank 4) plus Y and the Cartan directions',
      sorted(comm) == sorted(MOV))
def hvec(parts):
    h = []
    for p_ in parts: h += [Fr(p_ - 1, 2) - i for i in range(p_)]
    return h
PARTS = [(5,), (4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)]
def mroot(r, h): return sum(h[k] * PKr[r][k] for k in range(5))
CLS = {}
say('   class    | J of the five places | J of the ten slots (nucleon roots; also d^c, L) | half-whole slots | J of the 24 (movers + 4) | roots with half-whole m (of 240)')
for parts in PARTS:
    h = hvec(parts)
    j5 = jpeel(C(mroot(x, h) for x in H5)); j10 = jpeel(C(mroot(p, h) for p in P)); j10n = jpeel(C(mroot(n, h) for n in N))
    j24 = jpeel(C(mroot(m, h) for m in MOV) + C({Fr(0): 4}))
    hw = sum(1 for p in P if mroot(p, h).denominator == 2); hw240 = sum(1 for r in range(240) if mroot(r, h).denominator == 2)
    assert j10 == j10n
    CLS[parts] = dict(h=h, j5=j5, j10=j10, j24=j24, hw=hw)
    say('   %-9s| %-20s | %-46s | %d | %-34s | %d' % (str(list(parts)), cs(j5), cs(j10), hw, cs(j24), hw240))
hwset = {p_: frozenset(r for r in range(240) if mroot(r, hvec(p_)).denominator == 2) for p_ in PARTS}
mab = idx(R[H5[0]] - R[H5[1]])
d8_4 = frozenset(r for r in range(240) if (Fr(5, 2) * PKr[r][4]).denominator == 2)
e7 = frozenset(r for r in range(240) if G[r, mab] % 2)
check('2 only two kinds of set of roots get half-whole spin under an sl(2) of the commutant: the 128 of a D8 (one place left out: classes [4,1], [2,2,1]) or 112 roots = the (56, 2) of an E7 x sl(2) (classes [2,1,1,1]: the roots with an odd product with one mover; [3,2]: 112 as well); in neither are all 20 nucleon roots (8 and 12 of them)',
      hwset[(4, 1)] == d8_4 and hwset[(2, 2, 1)] == d8_4 and hwset[(2, 1, 1, 1)] == e7 and len(hwset[(3, 2)]) == 112
      and [sum(1 for a in P + N if a in hwset[p_]) for p_ in ((4, 1), (2, 2, 1), (3, 2), (2, 1, 1, 1))] == [8, 8, 12, 12],
      [sum(1 for a in P + N if a in hwset[p_]) for p_ in ((4, 1), (2, 2, 1), (3, 2), (2, 1, 1, 1))])
allh = set()
for hh in itertools.product([Fr(k, 2) for k in range(-4, 5)], repeat=4):
    h5 = list(hh) + [-sum(hh)]
    allh.add(sum(1 for a, b in itertools.combinations(range(5), 2) if (h5[a] + h5[b]).denominator == 2))
check('2 THEOREM (spin and statistics fail inside): for every J_z = diag(h), 2h whole, sum 0 (6561 scanned; by hand: the number t of half-whole h_k is even, and the half-whole slots are t (5 - t)), the number of the ten slots with half-whole m is 0, 6 or 4 and never 10; over the seven classes: %s'
      % {str(list(p_)): CLS[p_]['hw'] for p_ in PARTS}, allh == {0, 4, 6}, sorted(allh))
check('2 contents of the ten slots as predicted (P2): [5]: 1 + 3; [4,1]: 0 + 3/2 + 2; [3,2]: 0 + 1/2 + 1 + 3/2; [3,1,1]: 0 + 3 x 1; [2,2,1]: 3 x 0 + 2 x 1/2 + 1; [2,1,1,1]: 4 x 0 + 3 x 1/2',
      CLS[(5,)]['j10'] == C({Fr(1): 1, Fr(3): 1}) and CLS[(4, 1)]['j10'] == C({Fr(0): 1, Fr(3, 2): 1, Fr(2): 1})
      and CLS[(3, 2)]['j10'] == C({Fr(0): 1, half: 1, Fr(1): 1, Fr(3, 2): 1}) and CLS[(3, 1, 1)]['j10'] == C({Fr(0): 1, Fr(1): 3})
      and CLS[(2, 2, 1)]['j10'] == C({Fr(0): 3, half: 2, Fr(1): 1}) and CLS[(2, 1, 1, 1)]['j10'] == C({Fr(0): 4, half: 3}))
def peel2(cnt):
    cnt = C({k: v for k, v in cnt.items() if v}); out = C()
    while cnt:
        j1, j2 = max(cnt); c = cnt[(j1, j2)]; out[(j1, j2)] += c
        a = -j1
        while a <= j1:
            b = -j2
            while b <= j2:
                cnt[(a, b)] -= c; assert cnt[(a, b)] >= 0
                if cnt[(a, b)] == 0: del cnt[(a, b)]
                b += 1
            a += 1
    return out
def c2s(out): return ' + '.join((('%d x ' % v) if v > 1 else '') + '(%d,%d)' % (2 * j1 + 1, 2 * j2 + 1) for (j1, j2), v in sorted(out.items()))
PAIRS = {'(2,1)+(1,2)+(1,1)': ([half, -half, 0, 0, 0], [0, 0, half, -half, 0]),
         '(2,2)+(1,1)': ([half, half, -half, -half, 0], [half, -half, half, -half, 0]),
         '(3,1)+(1,2)': ([1, 0, -1, 0, 0], [0, 0, 0, half, -half]),
         '(2,1)+(1,3)+... no: (2,1)+(1,1)x3 with (1,2)+(1,1)x3 is the first': None}
say('   two commuting sl(2) (dimensions (2j1+1, 2j2+1)):')
for nm_, hh in PAIRS.items():
    if hh is None: continue
    h1, h2 = [[Fr(x) for x in v] for v in hh]
    f = lambda lst, extra=0: peel2(C((mroot(x, h1), mroot(x, h2)) for x in lst) + C({(Fr(0), Fr(0)): extra}))
    say('     %-18s places: %s | slots: %s | the 24: %s' % (nm_, c2s(f(H5)), c2s(f(P)), c2s(f(MOV, 4))))
sl = peel2(C((mroot(x, [half, -half, 0, 0, 0]), mroot(x, [0, 0, half, -half, 0])) for x in P))
check('2 the brief\'s line: under 5 = (2,1) + (1,2) + (1,1) the ten slots are (1,1) + (1,1) + (2,2) + (2,1) + (1,2): two scalars, a four-vector and two Weyl spinors (four of ten slots are spinors)',
      sl == C({(Fr(0), Fr(0)): 2, (half, half): 1, (half, Fr(0)): 1, (Fr(0), half): 1}))

# ================================================================ 3. S3: the D8 frame is 'one place left out'
say('\n== 3. S3: THE HALF-SPINOR FRAME.  D8(k0) = roots with (5/2) <x, P_k0> whole')
okD = True; nucl = C()
for k0 in range(5):
    I = [r for r in range(240) if (Fr(5, 2) * PKr[r][k0]).denominator == 1]; Hs = [r for r in range(240) if r not in set(I)]
    prof = {tuple(sorted(C(int(G[a, b]) for b in I).items())) for a in I}
    okD &= len(I) == 112 and prof == {((-2, 1), (-1, 24), (0, 62), (1, 24), (2, 1))} and int(np.linalg.matrix_rank(R[I])) == 8
    four = [k for k in range(5) if k != k0]
    h1 = [Fr(0)] * 5; h2 = [Fr(0)] * 5; h1[four[0]] = half; h1[four[1]] = -half; h2[four[2]] = half; h2[four[3]] = -half
    hd = [a + b for a, b in zip(h1, h2)]
    okD &= all(abs(mroot(r, hd)) == half for r in Hs) and all(mroot(r, hd).denominator == 1 for r in I)
    okD &= all(abs(mroot(r, h1)) + abs(mroot(r, h2)) == half for r in Hs)
    nucl[(sum(1 for a in P + N if a in set(Hs)), sum(1 for a in P + N if a in set(I)))] += 1
    if k0 == 0:
        say('   k0 = 0: the 112 whole roots by kind:', dict(C(kind[r] for r in I)))
        say('           the 128 half-whole roots by kind:', dict(C(kind[r] for r in Hs)), '| by hand:', dict(C(HAND[r] for r in Hs)))
        say('           J content of the 112 under the diagonal so(3) (with 8 zeros):', cs(jpeel(C(mroot(r, hd) for r in I) + C({Fr(0): 8}))),
            '| under the two sl(2):', c2s(peel2(C((mroot(r, h1), mroot(r, h2)) for r in I) + C({(Fr(0), Fr(0)): 8}))))
        # the four sixteens of k0 = 0: which sl(2) acts
        sx = {}
        for j in four:
            s = sixteen(k0, j); sx[j] = ({mroot(r, h1) for r in s}, {mroot(r, h2) for r in s}, {HAND[r] for r in s})
            say('           sixteen (k0 = 0, j = %d): m under the first sl(2) %s, under the second %s, hands %s' % (j, sorted(map(js, sx[j][0])), sorted(map(js, sx[j][1])), sorted(sx[j][2])))
        ok16s = all(sx[j][2] == {'L'} for j in four) and sx[four[0]][1] == {0} and sx[four[1]][1] == {0} and sx[four[2]][0] == {0} and sx[four[3]][0] == {0}
check('3 for each of the five places k0: the roots with (5/2)<x, P_k0> whole are 112 of rank 8, each with products (+-2: 1, +-1: 24, 0: 62) inside the set (a D8: CRY-978\'s SO(10) x SU(4) with k0 left out); with so(4) in its SU(4), 4 = (2,1) + (1,2), ALL 128 others have m = +-1/2 under exactly one of the two sl(2) and all 112 whole m',
      okD)
check('3 nucleon roots in this frame: 8 of 20 are in the 128 (slot holds k0: the lepton doublets of the sixteens), 12 are in the 112 (Higgs-type, part of a (2,2) and two scalars): %s' % dict(nucl), set(nucl) == {(8, 12)})
check('3 the price: the four sixteens of one k0 are all of hand L (grade); two of them are the m = +1/2 and m = -1/2 states of ONE family under the first sl(2), the other two the same under the second: (16, (2,1)) + (16, (1,2)), one family and one mirror family; the four copies are spent on spin and the Lorentz hand is not the grade\'s hand',
      ok16s)

# ================================================================ 4. clusters under sl(5): irreps, isospin, J
say('\n== 4. CLUSTERS.  states of (Z, N) = Lambda^Z(10 slots) x Lambda^N(10 slots);  gl(5) weight o_k = slots holding place k')
slotw = [tuple(1 if k in s else 0 for k in range(5)) for s in SLOTS]
@lru_cache(maxsize=None)
def WK(n):
    out = C()
    for cmb in itertools.combinations(range(10), n):
        out[tuple(sum(slotw[i][k] for i in cmb) for k in range(5))] += 1
    return out
@lru_cache(maxsize=None)
def WZN(Z, Nn):
    if Z < 0 or Nn < 0 or Z > 10 or Nn > 10: return C()
    out = C()
    for a, x in WK(Z).items():
        for b, y in WK(Nn).items(): out[tuple(i + j for i, j in zip(a, b))] += x * y
    return out
RHO = (4, 3, 2, 1, 0); PERM = []
for pm in itertools.permutations(range(5)):
    sg = 1
    for i in range(5):
        for j in range(i): sg *= -1 if pm[j] > pm[i] else 1
    PERM.append((sg, tuple(RHO[i] - RHO[pm[i]] for i in range(5))))
def irreps(M):
    out = {}
    for lam in M:
        if all(lam[i] >= lam[i + 1] for i in range(4)):
            mu = sum(sg * M.get(tuple(lam[i] + d[i] for i in range(5)), 0) for sg, d in PERM)
            if mu: out[lam] = mu
    return out
def dimW(lam):
    d = Fr(1)
    for i in range(5):
        for j in range(i + 1, 5): d *= Fr(lam[i] - lam[j] + j - i, j - i)
    return int(d)
def cas(lam):
    n = sum(lam); return sum(x * x for x in lam) - Fr(n * n, 5) + 2 * sum(l * r for l, r in zip(lam, (2, 1, 0, -1, -2)))
@lru_cache(maxsize=None)
def gt(lam):
    if len(lam) == 1: return {(lam[0],): 1}
    out = C(); tot = sum(lam)
    for mu in itertools.product(*[range(lam[i + 1], lam[i] + 1) for i in range(len(lam) - 1)]):
        for w, c in gt(mu).items(): out[w + (tot - sum(mu),)] += c
    return dict(out)
def red(lam): return tuple(x - lam[-1] for x in lam)
def Tirr(Z, Nn):
    if Z < Nn: Z, Nn = Nn, Z
    a = irreps(WZN(Z, Nn)); b = irreps(WZN(Z + 1, Nn - 1))
    out = {l: a.get(l, 0) - b.get(l, 0) for l in set(a) | set(b)}
    assert all(v >= 0 for v in out.values())
    return {l: v for l, v in out.items() if v}, a
# the views: (name, m of a weight, sign of a weight or None)
VIEWS = [(str(list(p_)), (lambda w, h=hvec(p_): sum(h[k] * w[k] for k in range(5))), None) for p_ in PARTS[:-1]]
VIEWS += [('(2,1)+(1,2)+(1,1) with the swap, fifth place even', lambda w: Fr(w[0] + w[1] - w[2] - w[3], 2), lambda w: (-1) ** (w[1] + w[3])),
          ('(2,1)+(1,2)+(1,1) with the swap, fifth place odd', lambda w: Fr(w[0] + w[1] - w[2] - w[3], 2), lambda w: (-1) ** (w[1] + w[3] + w[4])),
          ('(2,2)+(1,1): [3,1,1] with the vector odd', lambda w: Fr(w[0] - w[2]), lambda w: (-1) ** (w[0] + w[1] + w[2]))]
def content(wts, view):
    """wts: weight -> mult; returns Counter of (J, parity or 0)"""
    _, mf, sf = view
    tot = C(); sgn = C()
    for w, c in wts.items():
        m = mf(w); tot[m] += c
        if sf: sgn[m] += c * sf(w)
    if not sf: return C({(J, 0): v for J, v in jpeel(tot).items()})
    plus = C({m: (tot[m] + sgn[m]) // 2 for m in tot}); minus = C({m: (tot[m] - sgn[m]) // 2 for m in tot})
    assert all((tot[m] + sgn[m]) % 2 == 0 for m in tot)
    out = C({(J, 1): v for J, v in jpeel(plus).items()}); out.update({(J, -1): v for J, v in jpeel(minus).items()})
    return out
def cps(out): return ' + '.join((('%d x ' % v) if v > 1 else '') + js(J) + {0: '', 1: '+', -1: '-'}[p_] for (J, p_), v in sorted(out.items())) or '-'

# measured
MEAS = {}
with open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv')) as f:
    for r in csv.DictReader(f): MEAS[(int(r['z']), int(r['n']))] = (r['symbol'], r['jp'], r['isospin'])
NUC = [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (3, 3), (3, 4), (4, 5), (5, 5), (6, 6), (7, 7), (8, 8), (8, 9)]
def pj(s):
    par = 1 if s.endswith('+') else -1; s = s[:-1]
    return Fr(s), par
say('   MEASURED (registry/data/iaea_ground_states.csv, column jp; isospin column where given):')
say('     ' + '   '.join('%s-%d %s' % (MEAS[zn][0] if zn != (0, 1) else 'n', sum(zn), MEAS[zn][1]) for zn in NUC))
# He-4 in full
Tl, al = Tirr(2, 2)
say('   He-4: sl(5) irreps of T = 0 (highest weight less its last entry | Casimir | dimension | how many):')
for l, v in sorted(Tl.items(), key=lambda t: cas(t[0])): say('      %s | %s | %d | %d' % (red(l), js(cas(l)), dimW(l), v))
cf = (2, 2, 2, 2, 0)
low4 = min(Tl, key=cas)
closed = [(p1, p2, n1, n2) for p1, p2 in itertools.combinations(P, 2) for n1, n2 in itertools.combinations(N, 2)
          if all(G[x, y] == 0 for x, y in itertools.combinations((p1, p2, n1, n2), 2))]
cw = C(tuple(sum(1 for x in q if k in slot[x]) for k in range(5)) for q in closed)
check('4 He-4 has no sl(5) singlet (2A = 8 boxes, not a multiple of 5); its T = 0 states (825) are four irreps, 15 + 40 + 210 + 560, once each; the one of LOWEST Casimir is the fifteen (2,2,2,2,0), the symmetric square of the places, and its five extreme weights are exactly the weights of the 30 closed fours (6 for each place left empty, among 21 sets of that weight; the irrep holds that weight once). PREDICTED WRONGLY: I had the ten (2,2,2,1,1) lowest; it is not among the T = 0 irreps',
      all(dimW(l) > 1 for l in Tl) and sorted(dimW(l) for l in Tl) == [15, 40, 210, 560] and low4 == cf and gt(cf)[cf] == 1 and WZN(2, 2)[cf] == 21
      and (2, 2, 2, 1, 1) not in Tl and len(closed) == 30 and all(sorted(w) == [0, 2, 2, 2, 2] and c == 6 for w, c in cw.items()))
say('   the fifteen that holds the closed fours, J content by class:', {v[0]: cps(content(gt(cf), v)) for v in VIEWS})
sing = {zn: Tirr(*zn)[0] for zn in [(5, 5), (2, 3), (3, 2)]}
say('   singlets of sl(5) (PREDICTED WRONGLY for B-10: I expected one): B-10 (T = 0): %d;  A = 5 (T = 1/2): %d' % (sum(v for l, v in sing[(5, 5)].items() if dimW(l) == 1), sum(v for l, v in sing[(3, 2)].items() if dimW(l) == 1)))

SCORE = {v[0]: dict(low=0, low_strict=0, high=0, any=0, cls=0, miss=[], nJ=0) for v in VIEWS}
TAB = {}
DIMCAP = 60000
for zn in NUC:
    Z, Nn = zn; J0, p0 = pj(MEAS[zn][1]); Tl, _ = Tirr(Z, Nn)
    cmin = min(cas(l) for l in Tl); cmax = max(cas(l) for l in Tl)
    lows = {l: v for l, v in Tl.items() if cas(l) == cmin}; highs = {l: v for l, v in Tl.items() if cas(l) == cmax}
    nm_ = ('n' if zn == (0, 1) else MEAS[zn][0]) + '-%d' % (Z + Nn)
    say('   %-6s measured %-5s T = |T_z| irreps: %d kinds, %d in all | lowest Casimir %s: %s | highest %s: %s' % (
        nm_, MEAS[zn][1], len(Tl), sum(Tl.values()), js(cmin), ', '.join('%s dim %d x %d' % (red(l), dimW(l), v) for l, v in lows.items()),
        js(cmax), ', '.join('%s dim %d x %d' % (red(l), dimW(l), v) for l, v in highs.items())))
    # the whole T space as weights
    Zs, Ns = max(Z, Nn), min(Z, Nn)
    MT = C(WZN(Zs, Ns)); MT.subtract(WZN(Zs + 1, Ns - 1)); MT = {w: c for w, c in MT.items() if c}
    for v in VIEWS:
        cl = C(); ch = C()
        for l, mu in lows.items():
            for k_, c in content(gt(red(l)), v).items(): cl[k_] += c * mu
        big = any(dimW(l) > DIMCAP for l in highs)
        if not big:
            for l, mu in highs.items():
                for k_, c in content(gt(red(l)), v).items(): ch[k_] += c * mu
        ca = content(MT, v)
        key = lambda cc: {J for (J, p_) in cc} if v[2] is None else set(cc)
        tgt = J0 if v[2] is None else (J0, p0)
        hl = tgt in key(cl); hs = hl and sum(cl.values()) == 1; hh = tgt in key(ch); ha = tgt in key(ca)
        right = all((J.denominator == 2) == ((Z + Nn) % 2 == 1) for (J, p_) in ca)
        S = SCORE[v[0]]; S['low'] += hl; S['low_strict'] += hs; S['high'] += hh; S['any'] += ha; S['cls'] += right
        if not hl: S['miss'].append(nm_)
        S['nJ'] += len(key(cl))
        TAB[(nm_, v[0])] = dict(low=cps(cl), high=('(not computed: dimension above %d)' % DIMCAP) if big else cps(ch), hit_low=hl, strict=hs, hit_high=hh, anywhere=ha, all_right_class=right)
        say('        %-52s lowest: %-44s %s | highest: %s %s | anywhere: %s | every J of the right class: %s' % (
            v[0], cps(cl)[:44], 'HIT' + (' (only J)' if hs else '') if hl else 'miss', (cps(ch)[:40] if not big else 'not computed'), 'HIT' if hh else 'miss', 'yes' if ha else 'NO', 'yes' if right else 'no'))
say('\n   SCORE of S2 (14 nuclides; J alone for the first six classes, J and parity for the three with a swap):')
say('   class                                                | lowest Casimir: holds the measured J | is the only J | highest Casimir | anywhere in T = |T_z| | nuclides where every J has the right class | different J in the lowest irreps, mean | misses (lowest)')
for v in VIEWS:
    S = SCORE[v[0]]
    say('   %-52s | %2d | %2d | %2d | %2d | %2d | %.1f | %s' % (v[0], S['low'], S['low_strict'], S['high'], S['any'], S['cls'], S['nJ'] / 14, ' '.join(S['miss'])))
RES['score_S2'] = SCORE; RES['table_S2'] = {'%s | %s' % k: v for k, v in TAB.items()}
check('4 no class of sl(2) in the commutant has the right class (whole for even A, half-whole for odd A) on every state of every nuclide; best count of nuclides with it: %d of 14' % max(S['cls'] for S in SCORE.values()),
      max(S['cls'] for S in SCORE.values()) < 14)
check('4 no class gives the measured J as the only J of the lowest-Casimir irreps for ANY of the 14 (P5 said at most 3)', max(S['low_strict'] for S in SCORE.values()) == 0,
      {k: S['low_strict'] for k, S in SCORE.items()})

# ================================================================ 5. S1 score: spin 1/2 per nucleon root, slots carry no J
say('\n== 5. S1 WITH THE SLOTS CARRYING NO J: J = total spin.  Rule (fixed before): like pairs 0; the odd one 1/2; odd p with odd n, T = 0: 1; parity +')
s1 = dict(cls=0, J=0, Jp=0, miss=[])
for zn in NUC:
    Z, Nn = zn; J0, p0 = pj(MEAS[zn][1])
    Jr = Fr(0) if Z % 2 == 0 and Nn % 2 == 0 else Fr(1) if Z % 2 and Nn % 2 else half
    nm_ = ('n' if zn == (0, 1) else MEAS[zn][0]) + '-%d' % (Z + Nn)
    s1['cls'] += (Jr.denominator == J0.denominator); s1['J'] += Jr == J0; s1['Jp'] += (Jr == J0 and p0 == 1)
    if Jr != J0 or p0 != 1: s1['miss'].append('%s (rule %s+, measured %s)' % (nm_, js(Jr), MEAS[zn][1]))
say('   right class (whole / half-whole): %d of 14 | J: %d of 14 | J and parity: %d of 14 | misses: %s' % (s1['cls'], s1['J'], s1['Jp'], '; '.join(s1['miss'])))
RES['score_S1'] = s1
check('5 S1 x pairing: class 14 of 14 (forced once each nucleon root has spin 1/2); J and parity 10 of 14; the misses are Li-7, Be-9 (3/2-), B-10 (3+), O-17 (5/2+) (P6)', s1['cls'] == 14 and s1['Jp'] == 10 and len(s1['miss']) == 4)
say('   scalar slots under the classes with whole J only (where a spin put in from outside could add to an orbital J): [5]: %d, [3,1,1]: %d, [1^5]: %d' % (
    CLS[(5,)]['j10'][Fr(0)], CLS[(3, 1, 1)]['j10'][Fr(0)], CLS[(1, 1, 1, 1, 1)]['j10'][Fr(0)]))

# ================================================================ 6. operators
say('\n== 6. THE PHOTON AND THE MULTIPOLES AS OPERATORS')
Qd = [Fr(int(a), 6) + Fr(int(b), 2) for a, b in zip(s5, cv)]
check('6a Qdir, s5 and c have product 0 with all 20 movers: under EVERY so(3) in the commutant they are J = 0; on a cluster Qdir is diagonal (it counts Z = sum of Q). A Cartan direction of the still five is no J = 1 operator',
      all(ip(R[m], s5) == 0 and ip(R[m], cv) == 0 for m in MOV))
say('   J = 1 triples in the 24 of the places (the only one-body operators of E8 that turn a slot and keep the kind): ' + ', '.join('%s: %d' % (list(p_), CLS[p_]['j24'][Fr(1)]) for p_ in PARTS))
say('   J = 2 in the 24: ' + ', '.join('%s: %d' % (list(p_), CLS[p_]['j24'][Fr(2)]) for p_ in PARTS))
say('   every one of them is the same on a proton root and a neutron root of one slot (isoscalar): E8 itself holds no operator (T = 1) x (J = 1); it is a product, T3 times a mover.')
# E1 identity
okI = all(Yv(R[a]) == half for a in P + N)
import random
random.seed(1); okS = True
for _ in range(2000):
    Z = random.randint(0, 6); Nn = random.randint(0, 6)
    cl_ = random.sample(P, Z) + random.sample(N, Nn)
    for k in range(5):
        D = sum(Qv(R[a]) * PKr[a][k] for a in cl_); X = sum(PKr[a][k] for a in cl_); V = sum(T3v(R[a]) * PKr[a][k] for a in cl_)
        okS &= D == half * X + V
check('6b the identity: Y = 1/2 on all 20 nucleon roots, so for every cluster and place  sum_a Q_a <a, P_k> = (1/2) n_k + sum_a T3_a <a, P_k>: charge-weighted position = half the TOTAL position (the s5/6 part: a generator of the places\' sl(5) acting on the whole cluster) + an isovector (the c/2 part)',
      okI and okS)
# deuteron: T = 0 states and the isovector part
basis = [(p, n) for p in P for n in N]; bi = {b: i for i, b in enumerate(basis)}
T0 = []
for s in SLOTS:
    v = C({bi[(Pof[s], Nof[s])]: 1}); T0.append(v)
for s, t in itertools.combinations(SLOTS, 2):
    T0.append(C({bi[(Pof[s], Nof[t])]: 1, bi[(Pof[t], Nof[s])]: -1}))
okT = True; okX = False
for k in range(5):
    Dk = [half * (PKr[p][k] - PKr[n][k]) for p, n in basis]
    Xk = [PKr[p][k] + PKr[n][k] for p, n in basis]
    for u in T0:
        Du = {i: Dk[i] * c for i, c in u.items()}
        for w in T0:
            okT &= sum(Du.get(i, 0) * c for i, c in w.items()) == 0
            if u is not w and sum(Xk[i] * u[i] * c for i, c in w.items() if i in u) != 0: okX = True
check('6b on the deuteron\'s 55 states of T = 0 (10 in one slot, 45 antisymmetric in the slots) the isovector part sum_a T3_a <a, P_k> has NO matrix element between any two (it maps T = 0 into T = 1): E1 between T = 0 states of N = Z rests on the total-position part alone, which is a generator of sl(5) and cannot leave an sl(5) irrep',
      okT and len(T0) == 55)
say('   mirror ratio of one nucleon outside a closed N = Z core, B(odd proton) / B(odd neutron) = ((e_s + e_v) / (e_s - e_v))^2 with e_s, e_v the two parts:')
say('     bare (e_s = e_v = 1/2):                      infinite')
say('     the two parts added as intensities:          1')
k_ = Fr(5, 6) / Fr(1, 2)
say('     parts weighted by |s5/6|^2 = 5/6, |c/2|^2 = 1/2 (GUIDE, k = 5/3):  %s' % js(((k_ + 1) / (k_ - 1)) ** 2))
say('     measured F-17 / O-17, 1/2+ -> 5/2+:          10.314 (sims/run2181/out.txt, section A2c, from registry/data); it needs k = e_s/e_v = %.3f' % ((10.314 ** .5 + 1) / (10.314 ** .5 - 1)))
say('     textbook effective charges 3/2 and 1/2 (from memory; k = 2): 9')
# first 2+
irr2 = irreps(WZN(2, 0))
check('6c a like pair: Lambda^2 of the ten slots is ONE sl(5) irrep, (2,1,1,0,0) of dimension 45: nothing sl(5)-invariant splits its J = 0 from its J = 2', len(irr2) == 1 and dimW(next(iter(irr2))) == 45 and list(irr2.values()) == [1], {red(l): v for l, v in irr2.items()})
for v in VIEWS: say('     like pair, %-52s %s' % (v[0], cps(content(WZN(2, 0), v))))
dis = [(s, t) for s, t in itertools.combinations(SLOTS, 2) if not set(s) & set(t)]
say('     like pairs on disjoint slots: %d sets, weight (1,1,1,1,0): m = -h_e of the place left out; 3 sets for each place = the whole weight space (3) of the 45' % len(dis))
say('     J = 0 in the 45 by class: ' + ', '.join('%s: %d' % (v[0][:9], sum(c for (J, p_), c in content(WZN(2, 0), v).items() if J == 0)) for v in VIEWS[:6]))

# ================================================================ 7. the zoo with the hand as two states
say('\n== 7. THE 56.  C1: k0 left out, generations j (u, d) and j\' (s); per colour six quark roots {u, d, s} x {L, R}')
def six(k0, j, j2, c):
    return {('u', 'L'): QA[('uL', (j,), c)], ('u', 'R'): QA[('uR', (j,), c)], ('d', 'L'): QA[('dL', (j,), c)],
            ('d', 'R'): QA[('dR', tuple(sorted((j, k0))), c)], ('s', 'L'): QA[('dL', (j2,), c)], ('s', 'R'): QA[('dR', tuple(sorted((j2, k0))), c)]}
hel = {'L': -half, 'R': half}
summ = C(); first = None
for k0 in range(5):
    for j in range(5):
        for j2 in range(5):
            if len({k0, j, j2}) < 3: continue
            S6 = [six(k0, j, j2, c) for c in range(3)]; keys = sorted(S6[0])
            vecs = {}; bycont = collections.defaultdict(C); okc = True
            for ms in itertools.combinations_with_replacement(keys, 3):
                vs = {tuple(int(x) for x in R[S6[pm[0]][ms[0]]] + R[S6[pm[1]][ms[1]]] + R[S6[pm[2]][ms[2]]]) for pm in itertools.permutations(range(3))}
                okc &= len(vs) == 1; v = vs.pop(); vecs[ms] = v
                bycont[''.join(f for f, _ in ms)][sum(hel[h_] for _, h_ in ms)] += 1
            Jc = {cnt: jpeel(c) for cnt, c in bycont.items()}
            nroot = sum(1 for v in vecs.values() if idx(np.array(v)) >= 0)
            summ[(len(vecs), len(set(vecs.values())), nroot, tuple(sorted(C(norm(np.array(v)) for v in vecs.values()).items())),
                  sum(c[Fr(3, 2)] for c in Jc.values()), sum(c[half] for c in Jc.values()), okc)] += 1
            if first is None: first = (k0, j, j2, vecs, Jc)
say('   over the 60 (k0, j, j\'): (multisets, distinct sums, sums that are roots, squared lengths, J = 3/2 multiplets, J = 1/2 multiplets, colour order irrelevant): count')
for k, v in summ.items(): say('     ', k, ':', v)
k0, j, j2, vecs, Jc = first
say('   by content, hand read as helicity (n_R - n_L)/2:', {c: cs(v) for c, v in sorted(Jc.items())})
say('   uud (k0 = %d, j = %d):' % (k0, j))
for ms, v in vecs.items():
    if ''.join(f for f, _ in ms) == 'duu' or sorted(f for f, _ in ms) == ['d', 'u', 'u']:
        say('      %s  helicity %5s   %s' % (' '.join(f + '_' + h_ for f, h_ in ms), js(sum(hel[h_] for _, h_ in ms)), obj(np.array(v), short=False)))
one = next(iter(summ))
check('7 the 56 as a count: three quark roots of three colours drawn from six (three flavours x two hands) are 56 multisets, the sum does not depend on which colour carries which, and with the hand read as helicity the ten flavour contents give ten J = 3/2 and eight J = 1/2: 10 x 4 + 8 x 2 = 56, for all 60 conventions',
      len(summ) == 1 and one[0] == 56 and one[4] == 10 and one[5] == 8 and one[6])
say('   distinct sums: %d of 56; roots among the sums: %d; so the sums alone do not carry the 56' % (one[1], one[2]))
# p against Delta+: helicity +1/2 of uud
uud = {ms: v for ms, v in vecs.items() if sorted(f for f, _ in ms) == ['d', 'u', 'u']}
hp = [v for ms, v in uud.items() if sum(hel[h_] for _, h_ in ms) == half]
check('7 proton against Delta+: uud has 6 hand patterns = helicities (3/2, 1/2, 1/2, -1/2, -1/2, -3/2) = J 3/2 + J 1/2; at helicity +-3/2 (all R or all L) there is only the Delta; at +-1/2 there are two different vectors and the proton is one combination of the two patterns, the Delta+ the other: the vectors do not say which',
      len(uud) == 6 and len(hp) == 2 and hp[0] != hp[1] and Jc['duu'] == C({Fr(3, 2): 1, half: 1}) if 'duu' in Jc else False, {k: cs(v) for k, v in Jc.items() if sorted(k) == ['d', 'u', 'u']})
# mesons
mes = C(); mj = C()
S6 = six(k0, j, j2, 0)
for a in sorted(S6):
    for b in sorted(S6):
        v = R[S6[a]] - R[S6[b]]; h_ = hel[a[1]] - hel[b[1]]
        r = idx(v)
        mes[('keeps the hand' if a[1] == b[1] else 'flips the hand', 'helicity %s' % js(h_), 'zero' if norm(v) == 0 else ('root: ' + kind[r]) if r >= 0 else '|v|^2 = %d' % norm(v))] += 1
        mj[(a[0] + b[0] + '~', h_)] += 1
say('   mesons q + qbar\' of one colour, 6 x 6 = 36; an antiquark has the opposite helicity of its hand:')
for k, v in sorted(mes.items()): say('      ', k, v)
okm = all(jpeel(C({h_: c for (f, h_), c in mj.items() if f == fl})) == C({Fr(1): 1, Fr(0): 1}) for fl in {f for f, _ in mj})
check('7 mesons: 9 flavour pairs x 4 hand patterns = 36 = 9 x (J = 0 + J = 1): the sums that keep the hand have helicity 0 (pion and the rho\'s middle state), those that flip it have helicity +-1 (rho only). So run 2177\'s split (32 joining roots keep the hand, 40 doublet roots flip it) is helicity 0 against +-1',
      okm and sum(mes.values()) == 36)

# ================================================================ 8. counts of S1
say('\n== 8. S1 COUNTS (the put-in: a state = a root x a two-component spinor of E12\'s C^4, the root\'s hand its chirality)')
say('   nucleon roots: 20 (all R) x 2 spin states = 40 single-nucleon states in one E8: 20 protons and 20 neutrons (GUIDE: N = Z = 20).')
say('   their L partners: proton root -> 3 places; neutron root -> none of hand L (movers, grade 0).')

json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
say('\nchecks: %d, failing: %d %s' % (len(RES) - 3, len(FAILS), FAILS))
