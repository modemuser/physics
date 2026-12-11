"""run2164: what E8's algebra gives for the worth of a pair, a three, a closed four, and for what joins next.
1 clusters as root systems; 2 quadratic quantities of the bracket; 3 the fifth root, fours with fours, the coarse layer,
and the measured B - u B(He-4) as a guide; 4 saturation (obtuse sets).
Exact integers / Fractions for all counts; floats only for the measured guide.
Run: PYTHONPATH=. .venv/bin/python sims/run2164/run.py > sims/run2164/out.txt
"""
import sys, os, json, itertools, collections, time, csv
from fractions import Fraction as Fr
from math import factorial, comb
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = [idx(-R[i]) for i in range(240)]
THETA = np.array(e8.THETA, dtype=np.int64)
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
ADD = {}
for i in range(240):
    for j in range(240):
        if G[i, j] == -1: ADD[(i, j)] = idx(R[i] + R[j])
GL = G.tolist()

def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o

# ---------------------------------------------------------------- 0. places, nucleon roots, closed fours (as runs 2160, 2161)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: frozenset(H5.index(h) for h in H5 if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1
CH = next(iter(cset))
NUC = set(P) | set(N); KIND = {r: 'p' for r in P}; KIND.update({r: 'n' for r in N})
MOV = {idx(R[a] - R[b]) for a in H5 for b in H5 if a != b}
def what(r):
    if r in KIND: return KIND[r]
    if NEG[r] in KIND: return '-' + KIND[NEG[r]]
    if r in H5: return 'place'
    if NEG[r] in H5: return '-place'
    if r in MOV: return 'mover'
    if r == CH: return 'c'
    if r == NEG[CH]: return '-c'
    return 'other'
FOURS = []
for k, h in enumerate(H5):
    for pp in itertools.combinations(P, 2):
        for nn in itertools.combinations(N, 2):
            S = pp + nn
            if all(G[a, b] == 0 for a, b in itertools.combinations(S, 2)) and (R[list(S)].sum(axis=0) == 2 * R[h]).all():
                FOURS.append((k, S))
check('0 five places, 10 + 10 nucleon roots, one changer, 30 closed fours p + p\' + n + n\' = 2h (six a place)',
      len(FOURS) == 30 and C(k for k, _ in FOURS) == {k: 6 for k in range(5)})
say('   products among the 20 nucleon roots {(kinds, product): pairs}:',
    dict(sorted(C((''.join(sorted(KIND[a] + KIND[b])), int(G[a, b])) for a, b in itertools.combinations(sorted(NUC), 2)).items())))
say('   products by slot overlap {(kinds, places shared by the two slots, product): pairs}:',
    dict(sorted(C((''.join(sorted(KIND[a] + KIND[b])), len(slot[a] & slot[b]), int(G[a, b])) for a, b in itertools.combinations(sorted(NUC), 2)).items())))

# ---------------------------------------------------------------- tools: closure, type, counts
def closure(S):
    cl = set(S) | {NEG[a] for a in S}; front = list(cl)
    while front:
        a = front.pop()
        for b in list(cl):
            if GL[a][b] == -1:
                c = ADD[(a, b)]
                if c not in cl: cl.add(c); front.append(c)
    return cl
def rank_of(S):
    M = [[Fr(int(x)) for x in R[a]] for a in S]; r = 0
    for col in range(8):
        piv = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col] / M[r][col]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r
TYPE = {(1, 2): 'A1', (2, 6): 'A2', (3, 12): 'A3', (4, 20): 'A4', (5, 30): 'A5', (6, 42): 'A6', (7, 56): 'A7', (8, 72): 'A8',
        (4, 24): 'D4', (5, 40): 'D5', (6, 60): 'D6', (7, 84): 'D7', (8, 112): 'D8', (6, 72): 'E6', (7, 126): 'E7', (8, 240): 'E8'}
def weyl(t):
    n = int(t[1:])
    return {'A': factorial(n + 1), 'D': 2 ** (n - 1) * factorial(n), 'E': {6: 51840, 7: 2903040, 8: 696729600}.get(n, 0)}[t[0]]
def cox(t):
    n = int(t[1:]); return {'A': n + 1, 'D': 2 * n - 2, 'E': {6: 12, 7: 18, 8: 30}.get(n, 0)}[t[0]]
def components(cl):
    left = set(cl); comps = []
    while left:
        a = left.pop(); comp = {a}; st = [a]
        while st:
            x = st.pop()
            for y in list(left):
                if GL[x][y] != 0: left.discard(y); comp.add(y); st.append(y)
        comps.append(comp)
    return comps
def typ(cl):
    out = []
    for comp in components(cl):
        out.append(TYPE[(rank_of(sorted(comp)), len(comp))])
    return sorted(out, key=lambda t: (-weyl(t), t))
def threes(cl):                       # closed threes up to sign (chronon level): unordered {a,b,c} of roots, sum 0, halved
    n = sum(1 for a in cl for b in cl if GL[a][b] == -1)          # ordered pairs with a + b a root (in cl, closed)
    return n // 12                    # each root-level triple gives 6 ordered pairs; two triples a chronon triple
def fours_in(cl):                     # sets of four mutually orthogonal roots whose half sum is a root (root level)
    cl = sorted(cl); n = 0
    for h in cl:
        nb = [a for a in cl if GL[a][h] == 1]
        for a in nb:
            for b in nb:
                if b > a and GL[a][b] == 0:
                    for c in nb:
                        if c > b and GL[a][c] == 0 and GL[b][c] == 0:
                            d = idx(2 * R[h] - R[a] - R[b] - R[c])
                            if d > c: n += 1
    return n
EPS_FIRST = [(i, j) for i in range(8) for j in range(8) if i != j and CA[i][j] == -1 and i < j]
def eps(a, b):                        # Frenkel and Kac's cocycle, standard order (run 2161): eps(a,a) = -1, eps(a,b) eps(b,a) = (-1)^<a,b>
    a, b = ROOTS[a], ROOTS[b]
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in EPS_FIRST)
    return -1 if n % 2 else 1
def cross_range(S):                   # X = sum over roots g of c_g^2, c_g = sum_{a - b = g} l_a l_b eps(a, b), over all signs l
    S = list(S); pairs = collections.defaultdict(list)
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i != j and GL[a][b] == 1: pairs[idx(R[a] - R[b])].append((i, j, eps(a, b)))
    if not pairs: return 0, 0, 0
    vals = set()
    for l in itertools.product((1, -1), repeat=len(S) - 1):
        l = (1,) + l
        vals.add(sum(sum(l[i] * l[j] * e for i, j, e in v) ** 2 for v in pairs.values()))
    return min(vals), max(vals), max(len(v) for v in pairs.values())
def Q(S, full=True):
    S = list(S); cl = closure(S); t = typ(cl); k = len(S)
    nm = sum(1 for a, b in itertools.combinations(S, 2) if GL[a][b] == -1)
    npl = sum(1 for a, b in itertools.combinations(S, 2) if GL[a][b] == 1)
    s = R[S].sum(axis=0); s2 = ip(s, s)
    sub = set()
    for m in range(2, k + 1):
        for T in itertools.combinations(S, m):
            j = idx(R[list(T)].sum(axis=0))
            if j >= 0: sub.add(j)
    d = collections.OrderedDict()
    d['type'] = ' + '.join(t)
    d['rank'] = rank_of(S); d['roots'] = len(cl); d['dimension (roots + rank)'] = len(cl) + d['rank']
    d['closed threes'] = threes(cl); d['closed fours (in the system)'] = fours_in(cl)
    d['brackets among members (-1 pairs)'] = nm; d['exchange pairs (+1 pairs)'] = npl
    d['sub-sums that are roots'] = len(sub)
    d['places in the system'] = sum(1 for h in H5 if h in cl); d['nucleon roots in the system'] = len(cl & NUC)
    d['Weyl order'] = int(np.prod([weyl(x) for x in t], dtype=object)); d['Coxeter number (largest part)'] = max(cox(x) for x in t)
    d['sum of h x dimension (Killing trace)'] = sum(cox(x) * (len(c_) + rank_of(sorted(c_))) for x, c_ in zip([TYPE[(rank_of(sorted(c)), len(c))] for c in components(cl)], components(cl)))
    d['|sum|^2'] = s2; d['pair sum, sum_(i<j) <a_i,a_j>'] = (s2 - 2 * k) // 2
    d['pair sum + exchange (symmetric state)'] = (s2 - 2 * k) // 2 + npl
    d['pair sum - exchange (antisymmetric state)'] = (s2 - 2 * k) // 2 - npl
    if full:
        lo, hi, mult = cross_range(S)
        d['K([v,v~],[v,v~]) least'] = s2 + lo; d['K([v,v~],[v,v~]) most'] = s2 + hi; d['most pairs with one difference'] = mult
        sp = span_system(S); ts = typ(sp)
        d['span: type'] = ' + '.join(ts); d['span: roots'] = len(sp); d['span: dimension'] = len(sp) + d['rank']
        d['span: closed threes'] = threes(sp); d['span: closed fours'] = fours_in(sp)
        d['span: places'] = sum(1 for h in H5 if h in sp); d['span: nucleon roots'] = len(sp & NUC)
        d['span: Weyl order'] = int(np.prod([weyl(x) for x in ts], dtype=object)); d['span: Coxeter number (largest part)'] = max(cox(x) for x in ts)
    return d
def span_system(S):                   # all roots in the rational span of S (the system 'with the places it sums to': a half sum is in the span)
    S = list(S); r0 = rank_of(S)
    return {r for r in range(240) if rank_of(S + [r]) == r0}
def gram_key(S, kinds):               # class of a labelled set: least Gram matrix over orderings that keep the kinds
    best = None
    for perm in itertools.permutations(range(len(S))):
        if any(kinds[perm[i]] != kinds[i] for i in range(len(S))): continue
        key = tuple(GL[S[perm[i]]][S[perm[j]]] for i in range(len(S)) for j in range(i + 1, len(S)))
        if best is None or key < best: best = key
    return best

# ---------------------------------------------------------------- 1. clusters as root systems
say('\n== 1. the small clusters as root systems')
def classes(sets, kinds):
    cls = collections.OrderedDict()
    for S in sets:
        # canonical order: kinds sorted as given
        key = (gram_key(S, kinds), tuple(sorted(C(len(slot[a] & slot[b]) for a, b in itertools.combinations(S, 2)).items())))
        key = key[0]
        cls.setdefault(key, []).append(S)
    return cls
CL = {}
CL['d'] = classes([(p, n) for p in P for n in N], 'pn')
CL['t'] = classes([(p,) + nn for p in P for nn in itertools.combinations(N, 2)], 'pnn')
CL['He-3'] = classes([pp + (n,) for n in N for pp in itertools.combinations(P, 2)], 'ppn')
CL['He-4'] = classes([pp + nn for pp in itertools.combinations(P, 2) for nn in itertools.combinations(N, 2)], 'ppnn')
closed_set = {frozenset(S) for _, S in FOURS}
ROWS = {}
for nm_, cls in CL.items():
    say('\n   %s: %d choices of roots, %d classes (by the table of products, kinds kept)' % (nm_, sum(len(v) for v in cls.values()), len(cls)))
    ROWS[nm_] = []
    for key, sets in cls.items():
        qs = [Q(S, full=False) for S in sets[:6]]
        uniform = all(q == qs[0] for q in qs)
        q = Q(sets[0])
        sums = sorted(what(j) + ('' ) for j in {idx(R[list(T)].sum(axis=0)) for m in range(2, len(sets[0]) + 1) for T in itertools.combinations(sets[0], m)} if j >= 0)
        isclosed = (nm_ == 'He-4' and frozenset(sets[0]) in closed_set)
        q2 = dict(q); q2['_n'] = len(sets); q2['_products'] = key; q2['_closed four'] = isclosed; q2['_sums'] = sums; q2['_uniform'] = uniform
        ROWS[nm_].append(q2)
    ROWS[nm_].sort(key=lambda q: (-q['roots'], -q['closed threes'], q['brackets among members (-1 pairs)'] * -1, q['_products']))
    for q in ROWS[nm_]:
        say('     products %s x%d%s: %s [in its span: %s, roots %d, threes %d, fours %d, places %d, nucleon roots %d], rank %d, roots %d, threes %d, fours %d, -1 pairs %d, +1 pairs %d, sub-sums %s, |sum|^2 %d, pair sum %d, K4 %d..%d%s'
            % (q['_products'], q['_n'], ' CLOSED FOUR' if q['_closed four'] else '', q['type'], q['span: type'], q['span: roots'], q['span: closed threes'], q['span: closed fours'], q['span: places'], q['span: nucleon roots'],
               q['rank'], q['roots'], q['closed threes'], q['closed fours (in the system)'],
               q['brackets among members (-1 pairs)'], q['exchange pairs (+1 pairs)'], q['_sums'], q['|sum|^2'], q['pair sum, sum_(i<j) <a_i,a_j>'],
               q['K([v,v~],[v,v~]) least'], q['K([v,v~],[v,v~]) most'], '' if q['_uniform'] else '  (NOT uniform in the class: first member shown)'))
RES['classes'] = {k: [{kk: (vv if not isinstance(vv, tuple) else list(vv)) for kk, vv in q.items()} for q in v] for k, v in ROWS.items()}
cf = next(q for q in ROWS['He-4'] if q['_closed four'])
check('1 the closed four GENERATES only A1 + A1 + A1 + A1 (four commuting sl2: orthogonal roots do not add; 8 roots, no closed three, the place NOT in it)',
      cf['type'] == 'A1 + A1 + A1 + A1' and cf['roots'] == 8 and cf['closed threes'] == 0 and cf['brackets among members (-1 pairs)'] == 0 and cf['exchange pairs (+1 pairs)'] == 0 and cf['places in the system'] == 0, cf['type'])
check('1 the closed four WITH its place (all roots in its span; h is the half sum) is D4: 24 roots, 16 closed threes, 48 closed fours, one place, 8 nucleon roots',
      cf['span: type'] == 'D4' and cf['span: roots'] == 24 and cf['span: closed threes'] == 16 and cf['span: places'] == 1 and cf['span: nucleon roots'] == 8,
      (cf['span: type'], cf['span: closed fours']))
check('1 for d and t every class has span system = generated system (nothing is added by the span); for He-4 only the closed four differs',
      all(q['span: type'] == q['type'] for nm_ in ('d', 't', 'He-3') for q in ROWS[nm_]) and [q['_closed four'] for q in ROWS['He-4'] if q['span: type'] != q['type']] == [True],
      [(q['type'], q['span: type']) for q in ROWS['He-4'] if q['span: type'] != q['type']])
check('1 all 30 closed fours are one class of the 2025 choices', sum(1 for q in ROWS['He-4'] if q['_closed four']) == 1 and cf['_n'] == 30, cf['_n'])
dm = next(q for q in ROWS['d'] if q['_products'] == (-1,)); ds = next(q for q in ROWS['d'] if q['_products'] == (1,))
check('1 d with <p,n> = -1 (p + n = h) is A2; d of one slot or any <p,n> = +1 (p - n a root) is A2 too', dm['type'] == 'A2' and ds['type'] == 'A2', (dm['_n'], ds['_n']))

# the table against the measured ratios
say('\n   TABLE (GUIDE): every integer of the generated systems against d : t : He-4 = 1 : 3.813 : 12.720')
MEAS_T, MEAS_A = 3.8127, 12.7196      # replaced below by the file's values
B = {}
for r in csv.DictReader(open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv'))):
    try: Z, Nn = int(r['z']), int(r['n'])
    except ValueError: continue
    if Z + Nn < 2 or Z < 1 or Nn < 1 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y': continue
    B[(Z, Nn)] = float(r['binding']) / 1000 * (Z + Nn)
Bd, Bt, Bh, Ba = B[(1, 1)], B[(1, 2)], B[(2, 1)], B[(2, 2)]
MEAS_T, MEAS_3, MEAS_A = Bt / Bd, Bh / Bd, Ba / Bd
say('   measured (run 2162\'s loader): t/d = %.4f, He-3/d = %.4f, He-4/d = %.4f, He-4/t = %.4f' % (MEAS_T, MEAS_3, MEAS_A, MEAS_A / MEAS_T))
QUANT = [k for k in cf if not k.startswith('_') and isinstance(cf[k], int) and not isinstance(cf[k], bool) and k != 'most pairs with one difference']
# (a) the natural triple: d(-1) -> best t -> closed four
tbest = ROWS['t'][0]
say('   (a) the largest systems: d = %s, t = %s (products %s), He-4 = closed four: generated %s, in its span (with the place) %s' % (dm['type'], tbest['type'], tbest['_products'], cf['type'], cf['span: type']))
say('       %-44s %8s %8s %8s   %8s %7s   %8s %7s' % ('quantity', 'd', 't', 'He-4', 't/d', 'dev', 'He-4/d', 'dev'))
nat = []
for k in QUANT:
    a, b, c = dm[k], tbest[k], cf[k]
    if a == 0:
        say('       %-44s %8d %8d %8d   (d is 0: no ratio)' % (k, a, b, c)); continue
    rt, ra = b / a, c / a
    say('       %-44s %8d %8d %8d   %8.3f %+6.1f%%   %8.3f %+6.1f%%' % (k, a, b, c, rt, 100 * (rt / MEAS_T - 1), ra, 100 * (ra / MEAS_A - 1)))
    nat.append((k, a, b, c, rt, ra))
RES['natural_table'] = nat
# (b) every triple of classes, every quantity
hits = []; tried = 0
for k in QUANT:
    for qd in ROWS['d']:
        if qd[k] == 0: continue
        for qt in ROWS['t']:
            for qa in ROWS['He-4']:
                tried += 1
                rt, ra = qt[k] / qd[k], qa[k] / qd[k]
                if abs(rt / MEAS_T - 1) <= 0.10 and abs(ra / MEAS_A - 1) <= 0.10:
                    hits.append((k, qd['_products'], qd[k], qt['_products'], qt[k], qa['_products'], qa[k], qa['_closed four'], rt, ra))
say('   (b) every quantity x every class of d x of t x of He-4: %d combinations tried; within 10 per cent on BOTH ratios: %d' % (tried, len(hits)))
for h in hits: say('       HIT %s: d %s = %d, t %s = %d, He-4 %s = %d%s: %.3f, %.3f' % (h[0], h[1], h[2], h[3], h[4], h[5], h[6], ' (closed four)' if h[7] else '', h[8], h[9]))
RES['hits'] = [list(map(str, h)) for h in hits]; RES['tried'] = tried
# (c) hits on one ratio only, with the closed four and d(-1) fixed
one = []
for k in QUANT:
    if dm[k] == 0: continue
    for qt in ROWS['t']:
        rt, ra = qt[k] / dm[k], cf[k] / dm[k]
        if abs(rt / MEAS_T - 1) <= 0.10 or abs(ra / MEAS_A - 1) <= 0.10:
            one.append((k, qt['type'], qt[k], cf[k], round(rt, 3), round(ra, 3)))
say('   (c) with d = A2 by p + n = h and He-4 = the closed four fixed, quantities within 10 per cent on ONE ratio {quantity, t class: t/d, He-4/d}:')
for o in sorted(set(one)): say('       ', o)
# (d) simple products of two integers of (A2, A3, D4), declared here: roots x rank, threes x rank, roots x Coxeter number
say('   (d) three products of two integers, for the largest systems (declared in the script before looking):')
for name, f in (('span roots x rank', lambda q: q['span: roots'] * q['rank']), ('span closed threes x rank', lambda q: q['span: closed threes'] * q['rank']),
                ('span roots x Coxeter number (= 24 |rho|^2)', lambda q: q['span: roots'] * q['span: Coxeter number (largest part)'])):
    a, b, c = f(dm), f(tbest), f(cf)
    say('       %-44s %8d %8d %8d   %8.3f %+6.1f%%   %8.3f %+6.1f%%' % (name, a, b, c, b / a, 100 * (b / a / MEAS_T - 1), c / a, 100 * (c / a / MEAS_A - 1)))

# ---------------------------------------------------------------- 2. quadratic quantities
say('\n== 2. quadratic quantities of the bracket')
# exchange sign by the cocycle: Omega = -sum_x e_x (x) e_-x + Cartan part (K(e_x, e_-x) = eps(x, -x) = -1)
def Nbr(a, b):                        # [e_a, e_b] = N e_(a+b), a + b a root
    return eps(a, b)
ex = C()
for a in range(240):
    for b in range(240):
        if GL[a][b] == 1:
            x = idx(R[b] - R[a])      # e_x e_a -> e_b ; e_-x e_b -> e_a
            ex[-Nbr(x, a) * Nbr(NEG[x], b)] += 1
check('2 exchange term of the two-body Casimir on e_a (x) e_b with <a,b> = +1 is +1 for all 13,440 ordered pairs: symmetric pair 1 + 1 = 2, antisymmetric 1 - 1 = 0',
      dict(ex) == {1: 240 * 56}, dict(ex))
say('   so on a product state  <Omega> = sum_(i<j) <a_i, a_j> = (|sum a|^2 - 2k)/2 ;  symmetrised: + (number of +1 pairs); antisymmetrised: - (number of +1 pairs)')
say('   Omega on two adjoints (by hand from <l, l + 2 rho>, C(248) = 60): 27000: +2, 30380: 0, 3875: -12, 248: -30, 1: -60')
seq = [('d: p + n = h', dm), ('d: one slot (p - n = c)', ds), ('t (largest)', tbest), ('He-3 (largest)', ROWS['He-3'][0]), ('He-4 closed four', cf)]
for q in ROWS['He-4']:
    if not q['_closed four'] and q['type'] in ('A4', 'D4', 'D5', 'A5'): seq.append(('He-4 not closed, %s %s' % (q['type'], q['_products']), q))
say('   %-44s %7s %9s %9s %9s %11s %9s %9s' % ('cluster', '|sum|^2', 'pair sum', 'sym', 'antisym', 'K4 range', '-1 pairs', '+1 pairs'))
for name, q in seq:
    say('   %-44s %7d %9d %9d %9d %5d..%-5d %9d %9d' % (name[:44], q['|sum|^2'], q['pair sum, sum_(i<j) <a_i,a_j>'], q['pair sum + exchange (symmetric state)'],
        q['pair sum - exchange (antisymmetric state)'], q['K([v,v~],[v,v~]) least'], q['K([v,v~],[v,v~]) most'], q['brackets among members (-1 pairs)'], q['exchange pairs (+1 pairs)']))
check('2 the closed four in every quadratic quantity is four separate roots: pair sum 0, no -1 pair, no +1 pair, K([v,v~],[v,v~]) = |2h|^2 = 8 = 4 x 2',
      cf['pair sum, sum_(i<j) <a_i,a_j>'] == 0 and cf['K([v,v~],[v,v~]) least'] == cf['K([v,v~],[v,v~]) most'] == 8)
# least pair sum over all choices
for nm_ in ('d', 't', 'He-3', 'He-4'):
    vals = C(q['pair sum, sum_(i<j) <a_i,a_j>'] for q in ROWS[nm_] for _ in range(q['_n']))
    say('   pair sums over all choices of %s {value: choices}: %s' % (nm_, dict(sorted(vals.items()))))
# the symmetric pair-state of run 2161 for the four: e_n (x) e_n' + e_n' (x) e_n (orthogonal legs): Omega's diagonal value
say('   the symmetric pair of two orthogonal legs e_a (x) e_b + e_b (x) e_a, <a,b> = 0: diagonal value of Omega is <a,b> = 0 (no exchange term: a - b is no root);')
say('   Omega moves it to other pairs of the same sum: counted below as the number of pairs {c, d} of roots with c + d = a + b')
k0, S0 = FOURS[0]; n1, n2 = [a for a in S0 if KIND[a] == 'n']
prs = {frozenset((c, idx(R[n1] + R[n2] - R[c]))) for c in range(240) if idx(R[n1] + R[n2] - R[c]) >= 0}
say('   pairs of roots with the sum n + n\' (norm 4): %d (one frame class of 2 E8, CRY-1894); with the sum p + n = h (a root): %d' % (len(prs), 56 // 2))

# ---------------------------------------------------------------- 3. what joins next
say('\n== 3a. a fifth root beside a closed four')
pat_all = C(); pat_nuc = C(); uniform = True; first = None
for k, S in FOURS:
    h = H5[k]; pa = C(); pn = C()
    for r in range(240):
        if r in S: continue
        x = tuple(sorted((int(G[r, a]) for a in S), reverse=True))
        pa[(int(G[r, h]), x)] += 1
        if r in NUC: pn[(int(G[r, h]), x)] += 1
        assert sum(x) == 2 * int(G[r, h]) and sum(v * v for v in x) <= 4 or -2 in x
    if first is None: first = (pa, pn)
    uniform &= (pa, pn) == first
pa, pn = first
check('3a the same table of products for all 30 closed fours', uniform)
say('   all 236 other roots {(<r,h>, products with the four members): roots}:', dict(sorted(pa.items(), reverse=True)))
say('   the 16 other nucleon roots:', dict(sorted(pn.items(), reverse=True)))
check('3a sum of the four products = 2 <r,h>, sum of squares <= 4 (opposites of members apart); linked (+-1) to all four: exactly the 16 half sums (+-a+-b+-c+-d)/2 = the other roots of the D4',
      sum(v for (hh, x), v in pa.items() if all(abs(t) == 1 for t in x)) == 16)
part_ok = True
for k, S in FOURS:
    prt = tuple(idx(R[H5[k]] - R[a]) for a in S)
    part_ok &= all(j in NUC and KIND[j] != KIND[a] for j, a in zip(prt, S)) and frozenset(prt) in closed_set and not set(prt) & set(S)
check('3a FOUR of the 16 are nucleon roots: the mass partners h - a of the members (p + n~ = h), of the other kind each; they are the complementary closed four at the same place (the D4 holds 8 nucleon roots = two closed fours)',
      part_ok and pn[(1, (1, 1, 1, -1))] == 4)
check('3a product -1 with all four: only -h; +1 with all four: only h', pa[(-2, (-1, -1, -1, -1))] == 1 and pa[(2, (1, 1, 1, 1))] == 1)
check('3a a fifth nucleon root at the place (<r,h> = 1) has at least two +1 pairs with the members; none is orthogonal to all four',
      all(x.count(1) >= 2 for (hh, x) in pn if hh == 1) and sum(v for (hh, x), v in pn.items() if hh == 1) == 8)
k0, S0 = FOURS[0]
say('   what a fifth nucleon root adds to the closed four (first four; by its products):')
seen5 = {}
for r in sorted(NUC - set(S0)):
    key = (int(G[r, H5[k0]]), tuple(sorted((int(G[r, a]) for a in S0), reverse=True)))
    if key in seen5: continue
    q = Q(S0 + (r,), full=False); seen5[key] = q
    thirds = sorted(what(ADD[(r, a)]) for a in S0 if G[r, a] == -1) + sorted('diff:' + what(idx(R[r] - R[a])) for a in S0 if G[r, a] == 1)
    say('     <r,h> = %d, products %s (%d of the 16): system %s, roots %d (+%d), threes %d (+%d), fours %d (+%d), places %d, pair sum %+d; the closed threes it makes with members go to: %s'
        % (key[0], key[1], pn[key], q['type'], q['roots'], q['roots'] - cf['roots'], q['closed threes'], q['closed threes'] - cf['closed threes'],
           q['closed fours (in the system)'], q['closed fours (in the system)'] - cf['closed fours (in the system)'], q['places in the system'], q['pair sum, sum_(i<j) <a_i,a_j>'], thirds))
RES['fifth'] = {str(k): {kk: vv for kk, vv in v.items()} for k, v in seen5.items()}
say('   a pair\'s worth in the same counts (d = A2): roots 6, threes 1; a lone root: 2 roots; the four itself generates 8 roots, 0 threes (24 and 16 with its place)')
check('3a NO obstruction in the counts of the generated system: every fifth nucleon root raises roots by 8 or 16 and closed threes by 4 or 16, more than a pair\'s worth (6 roots, 1 three)',
      all(q['roots'] - 8 > 6 and q['closed threes'] - 0 > 1 for q in seen5.values()), sorted((q['roots'] - 8, q['closed threes']) for q in seen5.values()))
check('3a every fifth nucleon root has product +1 (an exchange pair: the difference is a mover or the changer) with at least one member', all(1 in x for (hh, x) in pn))
check('3a the signed pair sum never falls with a fifth nucleon root: it rises by 2 <r,h> = 0 or 2', all(q['pair sum, sum_(i<j) <a_i,a_j>'] == 2 * k[0] for k, q in seen5.items()))
# growth along the chain: best systems for 1..8 nucleon roots built on a closed four (greedy by roots), to see where it stops
say('   growth of the generated system, adding nucleon roots one at a time to the closed four (largest system first; one path):')
cur = list(S0)
while True:
    best = None
    for r in sorted(NUC - set(cur)):
        cl = closure(cur + [r])
        if best is None or len(cl) > best[0]: best = (len(cl), r)
    cur.append(best[1]); cl = closure(cur)
    say('     %d nucleon roots: %s, %d roots, %d nucleon roots inside' % (len(cur), ' + '.join(typ(cl)), len(cl), len(cl & NUC)))
    if len(cl & NUC) == 20 or len(cur) >= 9: break
allcl = closure(sorted(NUC))
say('   all 20 nucleon roots generate: %s (%d roots)' % (' + '.join(typ(allcl)), len(allcl)))

say('\n== 3b. fours beside fours (the 30 closed fours of the five places)')
def between(Fs):
    cm = cp = 0; thirds = C()
    for (k1, S1), (k2, S2) in itertools.combinations(Fs, 2):
        for a in S1:
            for b in S2:
                if a == b: continue
                if G[a, b] == -1: cm += 1; thirds['sum:' + what(ADD[(a, b)])] += 1
                if G[a, b] == 1: cp += 1; thirds['diff:' + what(idx(R[a] - R[b])).lstrip('-')] += 1
    return cm, cp, thirds
tab2 = collections.defaultdict(lambda: [0, None])
for F1, F2 in itertools.combinations(FOURS, 2):
    sh = len(set(F1[1]) & set(F2[1])); cm, cp, th = between([F1, F2])
    U = sorted(set(F1[1]) | set(F2[1]))
    key = ('same place' if F1[0] == F2[0] else 'two places', sh, cm, cp, tuple(sorted(th.items())))
    tab2[key][0] += 1
    if tab2[key][1] is None:
        cl = closure(U); extra = sum(1 for _, S in FOURS if set(S) <= set(U)) - 2
        tab2[key][1] = (' + '.join(typ(cl)), len(cl), threes(cl), extra, ip(R[U].sum(axis=0), R[U].sum(axis=0)))
say('   pairs of closed fours {(where, shared roots, -1 pairs between, +1 pairs between, what the threes go to): [how many pairs, (system of the union, roots, threes, further closed fours inside the union, |sum of the union|^2)]}')
for k, v in sorted(tab2.items(), key=lambda kv: (kv[0][0], kv[0][1])): say('     ', k, v)
RES['two_fours'] = {str(k): [v[0], list(v[1])] for k, v in tab2.items()}
dis2 = [(k, v) for k, v in tab2.items() if k[1] == 0]
check('3b two closed fours with no root in common: the signed sum of products between them is <2h, 2h\'> = 4 (two places) or 8 (same place): (+1 pairs) - (-1 pairs)',
      all(k[3] - k[2] == (8 if k[0] == 'same place' else 4) for k, v in dis2), [(k[0], k[2], k[3]) for k, v in dis2])
# three and four fours, root-disjoint
for u in (3, 4, 5):
    tab = collections.defaultdict(lambda: [0, None]); cnt = 0
    for Fs in itertools.combinations(FOURS, u):
        U = set().union(*[set(S) for _, S in Fs])
        if len(U) != 4 * u: continue
        cnt += 1
        cm, cp, th = between(Fs); places = tuple(sorted(C(k for k, _ in Fs).values(), reverse=True))
        extra = sum(1 for _, S in FOURS if set(S) <= U) - u
        key = (places, cm, cp, extra)
        tab[key][0] += 1
        if tab[key][1] is None:
            cl = closure(sorted(U)); tab[key][1] = (' + '.join(typ(cl)), len(cl))
    say('   %d closed fours with no root in common: %d sets {(fours a place, -1 pairs between, +1 pairs between, further closed fours in the union): [sets, (system, roots)]}' % (u, cnt))
    for k, v in sorted(tab.items()): say('     ', k, v)
    RES['fours_%d' % u] = {str(k): [v[0], list(v[1])] for k, v in tab.items()}
three_body = sum(1 for a in NUC for b in NUC for c in NUC if a < b < c and idx(R[a] + R[b] + R[c]) == -1 and (R[a] + R[b] + R[c] == 0).all())
check('3b no closed three of three nucleon roots (day sums -3 -3 -3): between nucleon fours every closed three is a PAIR of members with a place, a mover or the changer',
      three_body == 0 and all(F[r] == -3 for r in NUC))
# pair worths additive? -1 pairs between three fours on three places vs pairs
say('   (so the counts between three fours are sums over their three pairs: nothing is carried by three that two do not carry)')

say('\n== 3c. the coarse layer 2 E8: a closed four as a coarse pixel')
# coarse pixels X_0 = 0, X_i = 2 h_i (the eight places of a simplex give nine); the coarse bracket is the fine one on halves
J = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
E8s = [H5 + list(T) for T in itertools.combinations(J, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))][0]
cpix = [np.zeros(8, dtype=np.int64)] + [2 * R[h] for h in E8s]
okc = all(idx((cpix[i] - cpix[j]) // 2) >= 0 for i in range(9) for j in range(9) if i != j)
check('3c nine coarse pixels 0, 2h_1..2h_8 are mutually coarse-adjacent (differences are twice a root)', okc)
rowsC = []
for u in range(2, 10):
    Pu = list(range(u))
    edges = {(i, j): idx((cpix[j] - cpix[i]) // 2) for i in Pu for j in Pu if i != j}
    und = {frozenset(e) for e in edges}
    tri = [T for T in itertools.combinations(Pu, 3)]
    # a coarse triangle i<j<k: (j-i) + (k-j) + (i-k) = 0: one closed three (and its opposite)
    oktri = all(edges[(T[0], T[1])] in range(240) and ADD.get((edges[(T[0], T[1])], edges[(T[1], T[2])])) == edges[(T[0], T[2])] for T in tri)
    brackets = sum(1 for e1 in edges.values() for e2 in edges.values() if GL[e1][e2] == -1) // 12   # closed threes among the directed edges, up to sign
    intri = len(und) if u >= 3 else 0
    rowsC.append((u, len(und), len(tri), brackets, intri, oktri))
say('   u mutually adjacent coarse pixels | coarse edges (chronons) | coarse triangles | closed threes among the edges (up to sign) | edges lying in a triangle')
for r_ in rowsC: say('   %d | %2d | %2d | %2d | %2d' % r_[:5])
check('3c one coarse edge carries no bracket (one chronon); a coarse triangle carries exactly one closed three; u pixels C(u,3)',
      all(r_[3] == comb(r_[0], 3) and r_[5] for r_ in rowsC) and rowsC[0][3] == 0 and rowsC[1][3] == 1)
# fine roots belonging to a coarse edge 0 -- 2h: the 56 roots with <a,h> = 1 (members of the 630 fours about the edge)
h1, h2 = H5[0], H5[1]; m12 = idx(R[h2] - R[h1])
N1 = {a for a in range(240) if G[a, h1] == 1}; N2 = {a for a in range(240) if G[a, h2] == 1}; N12 = {a for a in range(240) if G[a, m12] == 1}
t3 = sum(1 for a in N1 for g in N12 if GL[a][g] == -1 and ADD[(a, g)] in N2)
say('   fine roots of a coarse edge 0--2h (the 56 with <a,h> = 1; its fours are made of them). Coarse triangle 0, 2h_1, 2h_2:')
say('   roots on two edges at once: %d, %d, %d; on all three: %d; closed threes a + g = b with a on 0--2h_1, g on 2h_1--2h_2, b on 0--2h_2: %d'
    % (len(N1 & N2), len(N1 & N12), len(N2 & N12), len(N1 & N2 & N12), t3))
RES['coarse_triangle_fine'] = dict(two=len(N1 & N2), three=len(N1 & N2 & N12), threes_round=t3)
# for nucleon fours F1 at h_1 and F2 at h_2 (disjoint): how many +1 pairs (a, b) have their difference on the third edge
cnt = C()
for F1 in FOURS:
    for F2 in FOURS:
        if F1[0] != 0 or F2[0] != 1 or set(F1[1]) & set(F2[1]): continue
        n_ = sum(1 for a in F1[1] for b in F2[1] if G[a, b] == 1 and G[idx(R[b] - R[a]), m12] == 1)
        n0 = sum(1 for a in F1[1] for b in F2[1] if G[a, b] == 1)
        cnt[(n0, n_)] += 1
say('   two nucleon fours at h_1 and h_2, no common root {(+1 pairs between, of them with the difference b - a on the edge 2h_1--2h_2): pairs of fours}:', dict(cnt))

say('\n   GUIDE: measured B(N = Z = 2u) - u B(He-4), MeV, against the counts (net of twelve from run 2162 / CRY-1890; simplex from above)')
E12 = {2: 1, 3: 3, 4: 6, 5: 8, 6: 12, 7: 15, 8: 18, 9: 21, 10: 25}; T12 = {2: 0, 3: 1, 4: 4, 5: 5, 6: 8, 7: 11, 8: 14, 9: 17, 10: 20}
say('   u | nucleus A | B - u B(He-4) | ratio to u = 3 | links (net) ratio | triangles (net) ratio | simplex C(u,2)/3 | simplex C(u,3)')
ex3 = B[(6, 6)] - 3 * Ba; guide = []
for u in range(2, 11):
    exu = B[(2 * u, 2 * u)] - u * Ba
    row = (u, 4 * u, exu, exu / ex3, E12[u] / 3 if u >= 3 else 0.0, T12[u] / 1, comb(u, 2) / 3, comb(u, 3))
    guide.append(row)
    say('   %2d | %2d | %8.3f | %6.3f | %6.3f (raw %d; counted only when in a triangle: %d) | %6.3f | %6.3f | %d' % (u, 4 * u, exu, exu / ex3, E12[u] / 3, E12[u], E12[u] if u >= 3 else 0, T12[u], comb(u, 2) / 3, comb(u, 3)))
RES['guide_fours'] = guide
say('   deviations at u = 4 (oxygen-16, measured ratio %.3f): triangles 4 -> %+.0f%%; links in a triangle 6/3 = 2 -> %+.1f%%; raw links give beryllium-8 one link, measured %.3f MeV'
    % (guide[2][3], 100 * (4 / guide[2][3] - 1), 100 * (2 / guide[2][3] - 1), guide[0][2]))

# ---------------------------------------------------------------- 4. saturation
say('\n== 4. saturation: how many roots can be mutually linked')
m3 = sum(1 for (a, b) in ADD for c in range(240) if GL[a][c] == -1 and GL[b][c] == -1)
closed_all = all(NEG[ADD[(a, b)]] == c for (a, b) in ADD for c in range(240) if GL[a][c] == -1 and GL[b][c] == -1)
four = any(GL[a][d] == -1 and GL[b][d] == -1 and GL[NEG[ADD[(a, b)]]][d] == -1 for (a, b) in ADD for d in range(240))
check('4 three roots with product -1 two by two always sum to zero (2240 x 6 ordered = %d); no four roots with all products -1' % m3, closed_all and not four and m3 == 2240 * 6)
# neighbours of a root inside an obtuse set: mutually orthogonal ones
a0 = 0; nb = [b for b in range(240) if GL[a0][b] == -1]
orth = [T for T in itertools.combinations(nb, 4) if all(GL[x][y] == 0 for x, y in itertools.combinations(T, 2))]
orth5 = any(all(GL[x][y] == 0 for x in T) for T in orth for y in nb if y not in T)
sum_ok = all((R[list(T)].sum(axis=0) == -2 * R[a0]).all() for T in orth)
check('4 a root has 56 roots with product -1; of these at most FOUR are mutually orthogonal (%d such fours), never five; four always sum to -2a: a closed four about the opposite root' % len(orth),
      len(nb) == 56 and len(orth) == 630 and not orth5 and sum_ok)
link3 = all(sum(1 for d in nb if d not in (b, c) and GL[d][b] <= 0 and GL[d][c] <= 0 and GL[d][b] != -2 and GL[d][c] != -2) == 0 for b in nb for c in nb if GL[b][c] == -1)
check('4 if two of a root\'s linked neighbours are linked to each other (a closed three), no further neighbour has products in {-1, 0} with both: degree exactly 2', link3)
# largest obtuse sets: construct 12 = four orthogonal closed threes; bound by hand (lab notes); branch and bound with a time limit
def obtuse_max(limit_s):
    adj = [sum(1 << j for j in range(240) if j != i and GL[i][j] in (-1, 0)) for i in range(240)]
    best = [0, None]; t_end = time.time() + limit_s; done = [True]
    def colour_bound(cand):
        order = []; bounds = []; col = 0; c = cand
        while c:
            col += 1; q = c
            while q:
                b = q & -q; j = b.bit_length() - 1
                q &= ~b; q &= ~adj[j]         # same colour class: mutually non-adjacent -> remove neighbours
                c &= ~b; order.append(j); bounds.append(col)
        return order, bounds
    def rec(cur, cand):
        if time.time() > t_end: done[0] = False; return
        if not cand:
            if len(cur) > best[0]: best[0] = len(cur); best[1] = list(cur)
            return
        order, bounds = colour_bound(cand)
        for j, bd in zip(reversed(order), reversed(bounds)):
            if len(cur) + bd <= best[0]: return
            cur.append(j); rec(cur, cand & adj[j]); cur.pop()
            cand &= ~(1 << j)
            if not done[0]: return
    rec([0], adj[0])
    return best, done[0]
# explicit twelve
def find12():
    tri = sorted({frozenset((a, b, NEG[ADD[(a, b)]])) for (a, b) in ADD}, key=sorted)
    t0 = tri[0]
    for t1 in tri:
        if all(GL[x][y] == 0 for x in t0 for y in t1):
            for t2 in tri:
                if all(GL[x][y] == 0 for x in t0 | t1 for y in t2):
                    for t3_ in tri:
                        if all(GL[x][y] == 0 for x in t0 | t1 | t2 for y in t3_): return [t0, t1, t2, t3_]
tw = find12()
check('4 twelve roots with all products in {-1, 0} exist: four mutually orthogonal closed threes (4 A2 inside E8), each root linked to exactly two',
      tw is not None and len(set().union(*tw)) == 12)
(bst, wit), finished = obtuse_max(240)
say('   branch and bound for the largest set of roots with all products in {-1, 0}: best found %d; search %s' % (bst, 'COMPLETE (so this is the maximum)' if finished else 'NOT finished in the time allowed (the bound 12 is then by hand only)'))
RES['obtuse_max'] = dict(best=bst, complete=finished)
if wit:
    degs = sorted(sum(1 for y in wit if GL[x][y] == -1) for x in wit); say('   its numbers of linked neighbours:', degs, '; system generated:', ' + '.join(typ(closure(wit))))
# nucleon roots: links among them
deg = C(sum(1 for b in NUC if GL[a][b] == -1) for a in NUC); degp = C(sum(1 for b in NUC if GL[a][b] == 1) for a in NUC)
say('   a nucleon root among the 20: number with product -1 (p + n = a place) %s, with product +1 (difference a mover or +-c) %s, orthogonal %s'
    % (dict(deg), dict(degp), dict(C(sum(1 for b in NUC if GL[a][b] == 0) for a in NUC))))
mx = 0
for a in sorted(NUC):
    nbn = [b for b in NUC if GL[a][b] == -1]
    for m in range(len(nbn), 0, -1):
        if any(all(GL[x][y] == 0 for x, y in itertools.combinations(T, 2)) for T in itertools.combinations(nbn, m)): mx = max(mx, m); break
say('   the most mutually orthogonal nucleon roots linked (-1) to one nucleon root: %d' % mx)
RES['nucleon_links'] = dict(minus=dict(deg), plus=dict(degp), max_orth_linked=mx)
check('4 two nucleon roots of one kind: product +1 when their slots share one place, 0 when the slots are disjoint; so at most TWO of a kind are free of an exchange pair (five places hold two disjoint slots)',
      all(GL[a][b] == (1 if len(slot[a] & slot[b]) == 1 else 0) for a, b in itertools.combinations(sorted(NUC), 2) if KIND[a] == KIND[b])
      and not any(all(GL[x][y] == 0 for x, y in itertools.combinations(T, 2)) for T in itertools.combinations(P, 3)))
free = C()
for m in range(1, 6):
    for T in itertools.combinations(sorted(NUC), m):
        if all(GL[x][y] in (0, -1) for x, y in itertools.combinations(T, 2)):
            free[(m, sum(1 for a in T if KIND[a] == 'p'), sum(1 for x, y in itertools.combinations(T, 2) if GL[x][y] == -1), frozenset(T) in closed_set)] += 1
say('   sets of nucleon roots with NO exchange pair (all products in {-1, 0}) {(size, protons, links, is a closed four): sets}:', dict(sorted(free.items())))
check('4 the largest sets of nucleon roots without an exchange pair have FOUR members, two of each kind: the 30 closed fours (no link) and 120 others (one link p + n = a place, two apart); no five',
      max(k[0] for k in free) == 4 and {k: v for k, v in free.items() if k[0] == 4} == {(4, 2, 0, True): 30, (4, 2, 1, False): 120}, {k: v for k, v in free.items() if k[0] == 4})
RES['exchange_free'] = {str(k): v for k, v in free.items()}
# largest sets of nucleon roots with products in {-1, 0}
adjn = {a: {b for b in NUC if b != a and GL[a][b] in (-1, 0)} for a in NUC}
bestn = [0, None]
def recn(cur, cand):
    if len(cur) > bestn[0]: bestn[0] = len(cur); bestn[1] = list(cur)
    if len(cur) + len(cand) <= bestn[0]: return
    for j in sorted(cand):
        recn(cur + [j], {x for x in cand if x > j and x in adjn[j]})
recn([], set(NUC))
wn = bestn[1]
say('   the largest set of nucleon roots with all products in {-1, 0} (no exchange pair): %d roots (%d p, %d n), %d links, system %s'
    % (bestn[0], sum(1 for a in wn if KIND[a] == 'p'), sum(1 for a in wn if KIND[a] == 'n'), sum(1 for a, b in itertools.combinations(wn, 2) if GL[a][b] == -1), ' + '.join(typ(closure(wn)))))
RES['nucleon_obtuse_max'] = bestn[0]

say('\n%d checks, %d failed%s   (%.0f s)' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), (': ' + '; '.join(FAILS)) if FAILS else '', time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
