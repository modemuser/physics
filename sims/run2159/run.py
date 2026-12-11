"""run2159: how many nucleons m of the eight places hold; the oscillator numbers as a count on places (one exact run).

Integers on E8's 240 roots, built from physics/ as runs 2156 and 2157 build them.  From the repo root:

    PYTHONPATH=. .venv/bin/python sims/run2159/run.py > sims/run2159/out.txt

Words (the discussion's, as run 2157): PLACE = one of a set of roots with product +1 two by two; MOVER = difference of
two places; a root FILLS k places if its product is +1 with k and 0 with the rest.  grade = (1/3) sum_k <a, h_k>.
"""
import sys, os, json, time, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, REPO)
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from physics import e8, tick

T0 = time.time()
RES = {}
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
G = (R @ C8 @ R.T).astype(np.int64)
INDEX = e8.INDEX
idx = lambda v: INDEX[tuple(int(t) for t in v)]
NEG = [idx(-R[i]) for i in range(240)]
N240 = range(240)


def section(t):
    print('\n' + '=' * 110 + '\n' + t + '\n' + '=' * 110)


def grow(S):
    return [r for r in N240 if r not in S and all(G[r, h] == 1 for h in S)]


def close(S):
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


def orbit(WP, r):
    o = [r]
    while WP[o[-1]] != r: o.append(WP[o[-1]])
    return o


# ---------------------------------------------------------------------------------------------------------- setup
section('0. The tick, the five places, the two sets of eight (as run 2157)')
W = np.array(tick.tick_matrix(tick.STANDARD_ORDER), dtype=np.int64)
WP = [idx(W @ R[i]) for i in N240]
BITS = np.array([tick.bits(r, tick.STANDARD_ORDER) for r in e8.ROOTS])
F = BITS.sum(1)
five_rings = {tuple(sorted(orbit(WP, r))) for r in N240 if len(orbit(WP, r)) == 5}
plus = [x for x in five_rings if all(G[a, b] == 1 for a, b in itertools.combinations(x, 2))]
assert len(plus) == 2
H = orbit(WP, next(x for x in plus if F[x[0]] < 0)[0])
assert all(F[h] == -6 for h in H)
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
u2 = idx(U2); assert WP[u2] == NEG[u2]
SIG = (R @ C8 @ U2).astype(np.int64)
lev = {frozenset(H)}
for m in range(5, 8):
    lev = {S | {r} for S in lev for r in grow(S)}
assert len(lev) == 2 and all(len(S) == 8 and not grow(S) for S in lev)
EIGHTS = {}
for S in lev:
    add = sorted(S - set(H))
    sg = {int(SIG[r]) for r in add}; assert len(sg) == 1 and all(F[r] == -5 for r in add)
    EIGHTS[sg.pop()] = H + orbit([WP[WP[i]] for i in N240], add[0])
assert sorted(EIGHTS) == [-1, 1] and all(len(set(E)) == 8 for E in EIGHTS.values())
print('two sets of eight: the five (f = -6, sigma = 0) with three added places (f = -5) of sigma = -1, or of sigma = +1')
print('sigma of the five places:', sorted({int(SIG[h]) for h in H}))


class Eight:
    """one set of eight places E (positions 0..4 the tick's five in ring order, 5..7 the added three)"""
    def __init__(self, E):
        self.E = list(E)
        self.pos = {h: i for i, h in enumerate(self.E)}
        s = R[self.E].sum(0)
        gr3 = (R @ C8 @ s)
        assert (gr3 % 3 == 0).all()
        self.grade = (gr3 // 3).astype(int)
        assert collections.Counter(self.grade.tolist()) == {3: 8, 2: 28, 1: 56, 0: 56, -1: 56, -2: 28, -3: 8}
        self.name = {}                                    # root -> (grade, frozenset of positions)
        for r in N240:
            p = [int(G[r, h]) for h in self.E]
            g = self.grade[r]
            if g == 3: nm = frozenset([self.pos[r]])
            elif g == 2: assert sorted(p) == [0, 0] + [1] * 6; nm = frozenset(i for i in range(8) if p[i] == 0)
            elif g == 1: assert sorted(p) == [0] * 5 + [1] * 3; nm = frozenset(i for i in range(8) if p[i] == 1)
            elif g == 0: assert sorted(p) == [-1] + [0] * 6 + [1]; nm = (p.index(1), p.index(-1))
            else: continue
            self.name[r] = (g, nm)
        assert len({v for v in self.name.values()}) == 8 + 28 + 56 + 56
        self.byname = {v: r for r, v in self.name.items()}
        for (g, nm), r in self.byname.items():            # the names as formulas (run 2157, 7b)
            if g == 1: assert (R[r] * 3 == 3 * R[[self.E[i] for i in nm]].sum(0) - s).all()
            if g == 2: assert (R[r] * 3 == s - 3 * R[[self.E[i] for i in nm]].sum(0)).all()
            if g == 0: assert (R[r] == R[self.E[nm[0]]] - R[self.E[nm[1]]]).all()

    def named(self, S, grades=(1, 2, 3)):
        S = frozenset(S)
        return [r for r, (g, nm) in self.name.items() if g in grades and g > 0 and nm <= S]

    def movers(self, S):
        return [r for r, (g, nm) in self.name.items() if g == 0 and nm[0] in S and nm[1] in S]

    def fill3(self, S):
        """run 2156's definition on a subset: product +1 with exactly three of S, 0 with the rest, not a member"""
        out = []
        for r in N240:
            if any(r == self.E[i] or r == NEG[self.E[i]] for i in S): continue
            p = [int(G[r, self.E[i]]) for i in S]
            if p.count(1) == 3 and p.count(0) == len(p) - 3: out.append(r)
        return out


def fours_of(X, targets):
    """all sets of four roots of X whose sum is twice a root; returns (orthogonal two by two & target in targets,
    orthogonal & any root, all & any root) as lists of (four, halfsum)"""
    X = sorted(X)
    ps = collections.defaultdict(list)
    for a, b in itertools.combinations(X, 2):
        ps[tuple(R[a] + R[b])].append((a, b))
    found = {}
    keys = list(ps)
    for k in keys:
        kv = np.array(k)
        for a, b in ps[k]:
            # want c + d = 2h - (a + b), h a root: loop over the other pair sums
            pass
    # direct: for every root h, pairs of pairs with sums adding to 2h
    for h in N240:
        t = 2 * R[h]
        for k in keys:
            k2 = tuple(t - np.array(k))
            if k2 in ps:
                for a, b in ps[k]:
                    for c, d in ps[k2]:
                        if len({a, b, c, d}) == 4:
                            found[tuple(sorted((a, b, c, d)))] = h
    allf = sorted(found.items())
    orth = [(f, h) for f, h in allf if all(G[x, y] == 0 for x, y in itertools.combinations(f, 2))]
    tg = set(targets)
    return [(f, h) for f, h in orth if h in tg], orth, allf


def max_fours(fours, roots, cap, distinct):
    """largest number of fours with every root in at most cap of them (integer programme, HiGHS)"""
    if not fours: return 0, 'no fours', []
    ri = {r: i for i, r in enumerate(sorted(roots))}
    A = np.zeros((len(ri), len(fours)))
    for j, f in enumerate(fours):
        for r in f: A[ri[r], j] = 1
    res = milp(c=-np.ones(len(fours)), constraints=LinearConstraint(A, -np.inf, cap), integrality=np.ones(len(fours)),
               bounds=Bounds(0, 1 if distinct else cap), options={'time_limit': 120})
    if res.x is None: return None, res.message, []
    x = np.rint(res.x).astype(int)
    assert (A @ x <= cap).all()
    return int(x.sum()), ('optimal' if res.status == 0 else res.message), [fours[j] for j in range(len(fours)) for _ in range(x[j])]


MAGIC = [2, 8, 20, 28, 50, 82, 126]
SERIES = [n * (n * n + 5) // 3 for n in range(1, 9)]
OSC = [n * (n + 1) * (n + 2) // 3 for n in range(1, 9)]
assert SERIES == [2, 6, 14, 28, 50, 82, 126, 184] and OSC == [2, 8, 20, 40, 70, 112, 168, 240]
assert [o - s for o, s in zip(OSC, SERIES)] == [n * (n - 1) for n in range(1, 9)]
assert all(SERIES[n - 1] == (OSC[n - 2] if n > 1 else 0) + 2 * n for n in range(1, 9))

# -------------------------------------------------------------------------------------------- 1. classes of subsets
section('1a. Subsets of m of the eight places: classes')
EM = Eight(EIGHTS[-1]); EP = Eight(EIGHTS[1])
W2 = [WP[WP[i]] for i in N240]
perm = [EM.pos[W2[h]] for h in EM.E]
cyc = sorted(len(c) for c in [orbit({i: perm[i] for i in range(8)}, i) for i in range(8)])
print('two ticks on the eight places (as a permutation of positions):', perm, '| one tick sends the set to the other set:', sorted(WP[h] for h in EP.E) == sorted(EM.E))
assert sorted(WP[h] for h in EP.E) == sorted(EM.E)
RES['classes'] = {}
print(' m | subsets | orbits under two ticks (order 15) | classes (from the five, from the three) kept by f and sigma (S5 x S3)')
for m in range(1, 9):
    subs = [frozenset(c) for c in itertools.combinations(range(8), m)]
    seen, norb = set(), 0
    for S in subs:
        if S in seen: continue
        norb += 1; T = S
        while T not in seen:
            seen.add(T); T = frozenset(perm[i] for i in T)
    ab = sorted({(len([i for i in S if i < 5]), len([i for i in S if i >= 5])) for S in subs})
    print(f' {m} | {len(subs):3d} | {norb:3d} | {len(ab)}: {ab}')
    RES['classes'][m] = {'subsets': len(subs), 'orbits_W2': norb, 'ab': ab}
print('Under the stabiliser of the eight in E8\'s Weyl group (all of S8 on the places; 17,280 = |W|/8!, run 2157) every m has ONE class.')
print('Grades, names, closed fours and capacities are kept by S8: they depend on m only (asserted below on every (a, b) class).')
print('Only sigma and the day sum f tell the classes apart.')

section('1b. Roots available on m places, by grade and by sigma; both sets of eight')
RES['roots'] = {}
print('NAMED = roots whose name lies in the m places: places (grade 3), six-fillers (grade 2: the two EMPTY places named), three-fillers (grade 1).')
print('FILL3 = run 2156\'s definition taken on the subset: roots with product +1 with exactly three of the m, 0 with the rest.')
for tag, EE in (('added sigma=-1', EM), ('added sigma=+1', EP)):
    print(f'\n[{tag}]  m (a,b) | named g3,g2,g1 | sigma of g1 (three-fillers) | sigma of g2 (six-fillers) | FILL3: n, by grade | by sigma')
    for m in range(2, 9):
        for a in range(max(0, m - 3), min(5, m) + 1):
            b = m - a
            S = list(range(a)) + list(range(5, 5 + b))
            nm = EE.named(S)
            byg = collections.Counter(EE.grade[r] for r in nm)
            assert (byg[3], byg[2], byg[1]) == (m, comb(m, 2), comb(m, 3))
            assert 2 * len(nm) == SERIES[m - 1]
            s1 = collections.Counter(int(SIG[r]) for r in nm if EE.grade[r] == 1)
            s2 = collections.Counter(int(SIG[r]) for r in nm if EE.grade[r] == 2)
            f3 = EE.fill3(S)
            f3g = collections.Counter(int(EE.grade[r]) for r in f3); f3s = collections.Counter(int(SIG[r]) for r in f3)
            print(f'  {m} ({a},{b}) | {byg[3]:2d},{byg[2]:3d},{byg[1]:3d} | {dict(sorted(s1.items()))} | {dict(sorted(s2.items()))} | {len(f3)} {dict(sorted(f3g.items()))} | {dict(sorted(f3s.items()))}')
            RES['roots'][f'{tag}|{m}|{a},{b}'] = {'named': [byg[3], byg[2], byg[1]], 'sig_g1': dict(s1), 'sig_g2': dict(s2), 'fill3': len(f3), 'fill3_grade': dict(f3g), 'fill3_sigma': dict(f3s)}
            assert len(f3) == {2: 0, 3: 16, 4: 20, 5: 20, 6: 20, 7: 35, 8: 56}[m]
print('\nsigma of a three-filler = +-(1 - number of added places in its name); of a six-filler = +-(number of added places among its two empty - 1):')
print('on the five alone the sign of sigma IS the grade (run 2157: proton roots three-fillers, neutron roots six-fillers, or the reverse on the other eight);')
print('with an added place in the name sigma = 0 occurs, so the sign of sigma names no kind there. Kind by GRADE is defined on every subset.')

section('1c. Closed fours on m places')
print('Closed four = four roots whose sum is twice a place. Roots of grades 1 and 2 only (the nucleon-like ones).')
print('FORCED by the grade: sum of grades = 2 x 3 = 6 from four grades in {1, 2} is 1 + 1 + 2 + 2: two three-fillers and two six-fillers.')
RES['fours'] = {}
FOURS = {}
print(' m (a,b) | orthogonal two by two, sum twice a place of the m | orthogonal, twice any root | any four with sum twice a root | 6 m C(m-1,4) | fours a place | fours a root (g1; g2)')
for m in range(2, 9):
    for a in range(max(0, m - 3), min(5, m) + 1):
        b = m - a
        S = list(range(a)) + list(range(5, 5 + b))
        X = EM.named(S, grades=(1, 2))
        f_in, f_orth, f_all = fours_of(X, [EM.E[i] for i in S])
        pred = 6 * m * comb(m - 1, 4)
        per_place = sorted(collections.Counter(h for f, h in f_in).values())
        use = collections.Counter(r for f, h in f_in for r in f)
        u1 = sorted({use[r] for r in X if EM.grade[r] == 1}); u2_ = sorted({use[r] for r in X if EM.grade[r] == 2})
        kinds = {tuple(sorted(int(EM.grade[r]) for r in f)) for f, h in f_all}
        print(f' {m} ({a},{b}) | {len(f_in):4d} | {len(f_orth):4d} | {len(f_all):4d} | {pred:4d} | {sorted(set(per_place))} | {u1}; {u2_} | grades in a four: {sorted(kinds)}')
        assert len(f_in) == pred
        # the grade of half the sum is half the sum of grades: 6 -> a place (1,1,2,2); 4 -> a six-filler (1,1,1,1)
        assert kinds <= {(1, 1, 2, 2), (1, 1, 1, 1)}
        assert all((EM.grade[h] == 3) == (tuple(sorted(int(EM.grade[r]) for r in f)) == (1, 1, 2, 2)) for f, h in f_all)
        assert all(EM.grade[h] == 2 for f, h in f_all if EM.grade[h] != 3)
        assert all(h in [EM.E[i] for i in S] for f, h in f_all if EM.grade[h] == 3)
        o6 = sum(1 for f, h in f_orth if EM.grade[h] == 2); a3 = sum(1 for f, h in f_all if EM.grade[h] == 3)
        print(f'          orthogonal fours of four three-fillers, sum twice a six-filler: {o6} | all fours onto a place, orthogonal or not: {a3}')
        assert len(f_orth) == pred + o6
        RES['fours'][f'{m}|{a},{b}'] = {'orth_in': len(f_in), 'orth_any': len(f_orth), 'all': len(f_all), 'formula': pred, 'onto_six_filler_orth': o6, 'onto_place_any': a3}
        FOURS[(m, a, b)] = ([f for f, h in f_in], X, S)
print('Also asked: closed fours among the FILL3 roots of a subset (run 2156\'s roots), sum twice a place of the subset or any root:')
for m in range(3, 9):
    a = min(5, m); b = m - a
    S = list(range(a)) + list(range(5, 5 + b))
    f_in, f_orth, f_all = fours_of(EM.fill3(S), [EM.E[i] for i in S])
    gk = collections.Counter(tuple(sorted(int(EM.grade[r]) for r in f)) for f, h in f_orth)
    print(f'   m = {m} ({a},{b}): orthogonal with sum twice a place of the m: {len(f_in)} | orthogonal, twice any root: {len(f_orth)} {dict(gk)} | any: {len(f_all)}')
    RES['fours'][f'fill3|{m}'] = {'orth_in': len(f_in), 'orth_any': len(f_orth), 'all': len(f_all)}

section('1d. How many nucleons m places hold: plain counting, and closed fours only')
print('kind by grade: three-fillers C(m,3), six-fillers C(m,2). cap = how often a root may be used (1; 2: READING two spin states; 3 = places a root fills, run 2156).')
print('(i) plain counting: cap x roots of the kind.  (ii) closed fours only: largest number of fours with every root in at most cap of them; 2 of each kind a four.')
RES['capacity'] = {}
CAPTAB = {}
for m in range(2, 9):
    row = {}
    for a in range(max(0, m - 3), min(5, m) + 1):
        b = m - a
        fl, X, S = FOURS[(m, a, b)]
        r = {}
        for cap in (1, 2, 3):
            for distinct in (False, True):
                n, st, sol = max_fours(fl, X, cap, distinct)
                bound = cap * comb(m, 2) // 2 if m >= 5 else 0
                sg = collections.Counter(('+' if SIG[x] > 0 else '-' if SIG[x] < 0 else '0') for f in sol for x in f)
                r[(cap, distinct)] = (n, st, bound, dict(sorted(sg.items())))
        row[(a, b)] = r
    vals = {k: {row[ab][k][0] for ab in row} for k in next(iter(row.values()))}
    assert all(len(v) == 1 for v in vals.values()), 'capacity differs between classes of one m'
    CAPTAB[m] = {k: next(iter(v)) for k, v in vals.items()}
    ab0 = (min(5, m), m - min(5, m))
    for k, (n, st, bound, sg) in sorted(row[ab0].items()):
        print(f'   m = {m} cap {k[0]} {"distinct fours" if k[1] else "fours may repeat"}: {n} fours ({st}); bound cap C(m,2)/2 = {bound}; sigma signs of the roots used on class {ab0}: {sg}')
    RES['capacity'][m] = {f'cap{k[0]}{"d" if k[1] else "r"}': {'fours': row[ab0][k][0], 'status': row[ab0][k][1], 'bound': row[ab0][k][2]} for k in row[ab0]}

print('\nTABLE (of a kind = of each of the two grades; every (a, b) class of an m gives the same numbers, asserted)')
print(' m | measured | series n=m | series as (A) reads it 2[C(m,3)+m-1] | plain: 3-fillers x1, x2 | 6-fillers x1, x2 | fours once: of a kind | fours twice: of a kind | fours thrice: of a kind')
for m in range(1, 9):
    A = 2 * (comb(m, 3) + m - 1)
    if m == 1:
        print(f' 1 | {MAGIC[0]:3d} | {SERIES[0]:3d} | {A:3d} | 0, 0 | 0, 0 | - | - | -'); continue
    c = CAPTAB[m]
    print(f' {m} | {MAGIC[m-1] if m <= 7 else "-":>3} | {SERIES[m-1]:3d} | {A:3d} | {comb(m,3)}, {2*comb(m,3)} | {comb(m,2)}, {2*comb(m,2)} | '
          f'{c[(1,False)]} fours: {2*c[(1,False)]} | {c[(2,False)]} (distinct {c[(2,True)]}): {2*c[(2,False)]} | {c[(3,False)]} (distinct {c[(3,True)]}): {2*c[(3,False)]}')
RES['table'] = {m: {'A': 2 * (comb(m, 3) + m - 1), 'B': SERIES[m - 1], 'once': 2 * CAPTAB[m][(1, False)], 'twice': 2 * CAPTAB[m][(2, False)], 'thrice': 2 * CAPTAB[m][(3, False)]} for m in range(2, 9)}
hits = collections.defaultdict(list)
for m in range(2, 9):
    for lab, v in (('3-fillers', comb(m, 3)), ('2x 3-fillers', 2 * comb(m, 3)), ('6-fillers', comb(m, 2)), ('2x 6-fillers', 2 * comb(m, 2)),
                   ('fours once', 2 * CAPTAB[m][(1, False)]), ('fours twice', 2 * CAPTAB[m][(2, False)]), ('fours thrice', 2 * CAPTAB[m][(3, False)]),
                   ('nucleons in fours once (both kinds)', 4 * CAPTAB[m][(1, False)])):
        for name, ser in (('measured', MAGIC), ('series', SERIES)):
            if v in ser and v > 2: hits[name].append((v, m, lab))
for name in hits: print(f'values that fall on the {name} numbers (value, m, count):', sorted(hits[name]))
RES['hits'] = {k: sorted(v) for k, v in hits.items()}

# -------------------------------------------------------------------------------------------- 2. the oscillator numbers
section('2. The oscillator numbers 2, 8, 20, 40, 70, 112, 168 as counts on places')
print('n(n+1)(n+2)/3 - n(n^2+5)/3 = n(n-1) (asserted): the movers within n places are h_i - h_j, i != j: n(n-1).')
print(' n | named (series) | movers within | together | oscillator | closed under brackets? size of the closure | rank | tower E_k roots (2,4,8,20,40,72,126,240)')
TOWER = [2, 4, 8, 20, 40, 72, 126, 240]
RES['oscillator'] = {}
for n in range(1, 9):
    out = set()
    for a in range(max(0, n - 3), min(5, n) + 1):
        b = n - a
        S = list(range(a)) + list(range(5, 5 + b))
        nm = EM.named(S); mv = EM.movers(S)
        sup = set(nm) | {NEG[r] for r in nm} | set(mv)
        assert len(mv) == n * (n - 1) and len(sup) == OSC[n - 1] and len(sup) == SERIES[n - 1] + n * (n - 1)
        cl = close(sup)
        rk = int(np.linalg.matrix_rank(R[sorted(sup)]))
        # the same set without index-9 language: movers and three-fillers within n places, with the places and six-fillers
        osc_prev = set(mv) | {r for r in nm if EM.grade[r] == 1} | {NEG[r] for r in nm if EM.grade[r] == 1}
        assert len(osc_prev) == (OSC[n - 2] if n > 1 else 0)
        clp = close(osc_prev) if osc_prev else set()
        out.add((len(nm) * 2, len(mv), len(sup), len(cl), rk, len(osc_prev), len(clp)))
    assert len(out) == 1
    t = out.pop()
    print(f' {n} | {t[0]:3d} | {t[1]:2d} | {t[2]:3d} | {OSC[n-1]:3d} | {"closed" if t[3] == t[2] else "not closed"}: {t[3]:3d} | {t[4]} | {TOWER[n-1]}'
          f' || movers + three-fillers within n (with opposites): {t[5]} = osc(n-1), closure {t[6]}; + 2n places = {t[5] + 2 * n} = series(n)')
    RES['oscillator'][n] = {'named': t[0], 'movers': t[1], 'together': t[2], 'closure': t[3], 'rank': t[4], 'movers_plus_threefillers': t[5], 'its_closure': t[6]}
# which root systems the closed ones are: by size, rank and the products (number of roots orthogonal etc.)
def components(X):
    X = sorted(X); comp = []
    left = set(X)
    while left:
        st = [left.pop()]; c = set(st)
        while st:
            x = st.pop()
            for y in list(left):
                if G[x, y] != 0: left.discard(y); c.add(y); st.append(y)
        comp.append(c)
    return sorted((len(c), int(np.linalg.matrix_rank(R[sorted(c)]))) for c in comp)
for n in range(1, 8):
    S = list(range(min(5, n))) + list(range(5, 5 + n - min(5, n)))
    nm = EM.named(S)
    cl = close(set(nm) | {NEG[r] for r in nm} | set(EM.movers(S)))
    print(f'   n = {n}: closure has irreducible parts (roots, rank): {components(cl)}')
    RES['oscillator'][n]['parts'] = components(cl)
print('   (2,1) = A1; (6,2) = A2; (20,4) = A4; (40,5) = D5; (72,6) = E6; (126,7) = E7; (240,8) = E8.')
print('   So: roots named within n places WITH the movers within them = n(n+1)(n+2)/3, the oscillator number, for every subset;')
print('   for n = 1..4 that set is a whole root system: A1, A2 + A1, A4, D5 = the E-series E_(n+1) with 2, 8, 20, 40 roots.')

section('2b. Other counts looked at for 8 and 20 (where the series has 6 and 14)')
for n in (2, 3, 4, 5):
    S = list(range(n))
    nm = EM.named(S)
    f3 = EM.fill3(S)
    print(f'   n = {n} (all in the five): named {2*len(nm)}; named without the places {2*(len(nm)-n)}; FILL3 {len(f3)}; movers {n*(n-1)}; '
          f'named of grade 1 with opposites {2*comb(n,3)}; named + movers {2*len(nm)+n*(n-1)}')
print('   2 C(m,3) (three-fillers of m places, twice) = 0, 2, 8, 20, 40, 70, 112 for m = 2..8 = the oscillator number osc(m-2):', [2 * comb(m, 3) for m in range(2, 9)] == [0] + OSC[:6])
print('   so reading (A)\'s 2 [C(m,3) + m - 1] is osc(m-2) + 2 (m-1): the oscillator number and the textbook\'s lowered orbital, on m = n + 1 places.')
print('   8 and 20 appear as: named + movers at n = 2, 3; three-fillers twice at m = 4, 5; FILL3 = 20 at m = 4, 5, 6;')
print('   closed fours on five places once a root (4 fours: 8 of a kind) and twice a root (10 fours: 20 of a kind); fours once a root at seven places = 20.')

# the one capacity below its counting bound, by exhaustion (not the solver's word): five places, every root once
fl5 = [frozenset(f) for f in FOURS[(5, 5, 0)][0]]
dis = [[j for j in range(30) if j > i and not (fl5[i] & fl5[j])] for i in range(30)]
def ext(cl, cand):
    best = len(cl)
    for j in cand:
        best = max(best, ext(cl + [j], [k for k in cand if k in dis[j]]))
    return best
mx5 = ext([], list(range(30)))
npairs = sum(len(d) for d in dis)
print(f'   five places, every root once, by exhaustion: disjoint pairs of fours {npairs}; the most fours two by two disjoint: {mx5} (bound 5 NOT attained)')
assert mx5 == 4 == CAPTAB[5][(1, False)]
RES['five_once_exhaustive'] = mx5

RES['seconds'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('\nseconds:', RES['seconds'])
