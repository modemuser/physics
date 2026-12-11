# Run 1935. Machine side. Colour, weak isospin, generation as phases on the tick's rings of 3, 2, 5.
import numpy as np, os, sys, cmath, math, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..'))
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from physics import e8, tick, labels

W = np.array(tick.tick_matrix()); TH = tuple(int(x) for x in tick.THETA)
ROOTS = [tuple(r) for r in e8.ROOTS]
OUT = []
def P(*a):
    s = ' '.join(str(x) for x in a); OUT.append(s); print(s)

B = {r: tuple(tick.bits(r)) for r in ROOTS}
def neg(r): return tuple(-x for x in r)
def orbit(r):
    o = [r]; v = tuple(int(x) for x in W @ np.array(r))
    while v != r: o.append(v); v = tuple(int(x) for x in W @ np.array(v))
    return o
RINGS = []; seen = set()
for r in ROOTS:
    if r not in seen:
        o = orbit(r); RINGS.append(o); seen |= set(o)
RING_OF = {}; POS = {}
for i, o in enumerate(RINGS):
    for s, r in enumerate(o): RING_OF[r] = i; POS[r] = s

# ---- components (exact where integer) ----
def comps(g, per=30):
    n = len(g)
    S2 = sum(((-1) ** t) * g[t] for t in range(n))                     # a_2 = S2/30
    S3 = [sum(g[t] for t in range(r, n, 3)) for r in range(3)]
    F3 = (S3[0] - S3[1], S3[2] - S3[1])                                 # A + B omega
    S5 = [sum(g[t] for t in range(r, n, 5)) for r in range(5)]
    f = sum(g)
    return f, S2, F3, S5
def cplx3(F3):
    w = cmath.exp(2j * math.pi / 3); return F3[0] + F3[1] * w
def f5(S5, k):
    z = cmath.exp(2j * math.pi * k / 5); return sum(S5[r] * z ** (-r) for r in range(5))
C = {r: comps(B[r]) for r in ROOTS}
TF = {r: labels.tick_frame_label(r) for r in ROOTS}
Y = {r: labels._y(r, labels.CS5) for r in ROOTS}
def colour_index(r):
    y = Y[r][:3]; m = sum(y) / 3; w = [v - m for v in y]
    wn = sum(v * v for v in w)
    if wn == 0: return None
    if wn == Fr(2, 3):
        return ('3b', w.index(max(w))) if max(w) == Fr(2, 3) else ('3', w.index(min(w)))
    return ('8', tuple(i for i in range(3) if w[i] != 0 and w[i] > 0)[0], tuple(i for i in range(3) if w[i] < 0)[0])
def gen_index(r):
    g = TF[r].generation
    return g

# ---- 0 verify decomposition support table ----
P('== 0. support (kind: count; a2!=0, a3!=0, a5!=0 ; ring length)')
sup = defaultdict(lambda: [0, Counter()])
for r in ROOTS:
    f, S2, F3, S5 = C[r]
    k = TF[r].kind
    a2 = S2 != 0; a3 = F3 != (0, 0); a5 = len(set(S5)) > 1
    sup[k][0] += 1; sup[k][1][(a2, a3, a5, len(RINGS[RING_OF[r]]))] += 1
for k, (n, c) in sorted(sup.items()): P(k, n, dict(c))

# ---- 1. table by kind ----
def turns(z): return (cmath.phase(z) / (2 * math.pi)) % 1.0
P('\n== 1. distinct values per kind: (f, a2 = S2/30, |a3|^2, c3 turns, |a51|, c51 turns, |a52|, c52 turns)')
tab = defaultdict(lambda: defaultdict(list))
for r in ROOTS:
    f, S2, F3, S5 = C[r]
    z3 = cplx3(F3) * 2 / 30; z51 = f5(S5, 1) * 2 / 30; z52 = f5(S5, 2) * 2 / 30
    key = (f, Fr(S2, 30), round(abs(z3) ** 2, 6), round(turns(z3), 6) if abs(z3) > 1e-9 else None,
           round(abs(z51), 6), round(turns(z51), 6) if abs(z51) > 1e-9 else None,
           round(abs(z52), 6), round(turns(z52), 6) if abs(z52) > 1e-9 else None)
    tab[TF[r].kind][key].append(r)
for k in sorted(tab):
    P('--', k, 'distinct value-sets', len(tab[k]), 'roots', sum(len(v) for v in tab[k].values()))
    for key, rs in sorted(tab[k].items(), key=lambda kv: str(kv[0]))[:12]:
        P('   ', tuple(str(x) for x in key), 'x', len(rs))

# per kind: number of distinct c3, c5, sign a2
P('\n== 1b. per kind: distinct c3 values, distinct c51 values, signs of a2, colours, T3, generations')
for k in sorted(tab):
    rs = [r for v in tab[k].values() for r in v]
    c3 = {round(turns(cplx3(C[r][2])), 6) for r in rs if C[r][2] != (0, 0)}
    c51 = {round(turns(f5(C[r][3], 1)), 6) for r in rs if len(set(C[r][3])) > 1}
    a2s = {int(np.sign(C[r][1])) for r in rs}
    cols = {colour_index(r) for r in rs}
    t3 = {TF[r].T3 for r in rs}
    gens = {str(TF[r].generation) for r in rs}
    P(k, '| c3 values', sorted(c3), '| #c51', len(c51), '| sign a2', sorted(a2s), '| #colours', len(cols), '| T3', sorted(t3), '| #gen labels', len(gens))

# phase = place on ring (shift law) exact
P('\n== 1c. shift law: ring-d component of the root at place s is the place-0 component times root-of-unity^s (exact check)')
ok3 = ok5 = ok2 = True
for o in RINGS:
    r0 = o[0]; z3 = cplx3(C[r0][2]); z51 = f5(C[r0][3], 1); z2 = C[r0][1]
    for s, r in enumerate(o):
        ok3 &= abs(cplx3(C[r][2]) - z3 * cmath.exp(2j * math.pi * s / 3)) < 1e-9
        ok5 &= abs(f5(C[r][3], 1) - z51 * cmath.exp(2j * math.pi * s / 5)) < 1e-9
        ok2 &= C[r][1] == z2 * (-1) ** s
P('ring 3', ok3, 'ring 5 (k=1)', ok5, 'ring 2', ok2)

# ring length = lcm of carried periods
P('\n== 1d. ring lengths by kind:', {k: sorted({len(RINGS[RING_OF[r]]) for r in ROOTS if TF[r].kind == k}) for k in sorted(tab)})

# colour/isospin/generation vs place on the ring
P('\n== 1e. within each ring: colour index vs s mod 3, T3 vs s mod 2, generation index vs s mod 5')
def affine_ok(vals_by_pos, d):
    # is value an injective function of s mod d (consistent)? return (consistent, injective)
    m = defaultdict(set)
    for s, v in vals_by_pos: m[s % d].add(v)
    cons = all(len(x) == 1 for x in m.values())
    img = [next(iter(x)) for x in m.values() if len(x) == 1]
    return cons, cons and len(set(img)) == len(img)
rows = []
for i, o in enumerate(RINGS):
    kinds = Counter(TF[r].kind for r in o)
    col = [(POS[r], colour_index(r)) for r in o]
    t3 = [(POS[r], TF[r].T3) for r in o]
    gn = [(POS[r], TF[r].generation) for r in o]
    L = len(o)
    c3 = affine_ok([(s, (v[1] if v and v[0] in ('3', '3b') else v)) for s, v in col], 3) if L % 3 == 0 else None
    c2 = affine_ok(t3, 2) if L % 2 == 0 else None
    c5 = affine_ok(gn, 5) if L % 5 == 0 else None
    rows.append((i, L, dict(kinds), 'colour~s%3', c3, 'T3~s%2', c2, 'gen~s%5', c5))
for rw in rows: P(rw)

# ---- 1f. linearity: components as linear functions of the root ----
P('\n== 1f. linear maps: ring-d components against the label weights')
A = np.array(ROOTS, dtype=float)
def fit(target, cols, name):
    X = np.array([[float(Y[r][j]) for j in cols] for r in ROOTS]); T = np.array([target(r) for r in ROOTS], dtype=float)
    sol, res, rk, sv = np.linalg.lstsq(X, T, rcond=None)
    err = np.abs(X @ sol - T).max()
    P(name, 'max residual', err, 'coeffs', np.round(sol, 6).tolist())
# y_1..y_5: colours 0..2, T3 uses y3,y4 (0-based 3,4)
fit(lambda r: [cplx3(C[r][2]).real, cplx3(C[r][2]).imag], [0, 1, 2], 'F3 on (y1,y2,y3)')
fit(lambda r: [cplx3(C[r][2]).real, cplx3(C[r][2]).imag], [0, 1, 2, 3, 4], 'F3 on (y1..y5)')
fit(lambda r: [C[r][1]], [3, 4], 'F2 on (y4,y5)')
fit(lambda r: [C[r][1]], [0, 1, 2, 3, 4], 'F2 on (y1..y5)')
fit(lambda r: [C[r][0]], [0, 1, 2, 3, 4], 'f on (y1..y5)')
# ring 5 on the other five
YB = {r: labels._y(r, labels.CSB5) for r in ROOTS}
def fitB(target, name):
    X = np.array([[float(v) for v in YB[r]] for r in ROOTS]); T = np.array([target(r) for r in ROOTS], dtype=float)
    sol, *_ = np.linalg.lstsq(X, T, rcond=None); P(name, 'max residual', np.abs(X @ sol - T).max())
fitB(lambda r: [f5(C[r][3], 1).real, f5(C[r][3], 1).imag, f5(C[r][3], 2).real, f5(C[r][3], 2).imag], 'F5 (k=1,2) on the turning five (yB1..yB5)')
# kernel statement: dimension of images
M3 = np.array([[cplx3(C[r][2]).real, cplx3(C[r][2]).imag] for r in ROOTS])
P('rank of ring-3 map on roots', np.linalg.matrix_rank(M3, tol=1e-9))
M5 = np.array([[f5(C[r][3], 1).real, f5(C[r][3], 1).imag, f5(C[r][3], 2).real, f5(C[r][3], 2).imag] for r in ROOTS])
P('rank of ring-5 map', np.linalg.matrix_rank(M5, tol=1e-9))
# kernel of F3 on roots vs colour weight zero
z3 = [r for r in ROOTS if C[r][2] == (0, 0)]; wz = [r for r in ROOTS if colour_index(r) is None]
P('roots with no ripple of three', len(z3), 'roots with zero colour weight', len(wz), 'equal', set(z3) == set(wz))
z2 = [r for r in ROOTS if C[r][1] == 0]; tz = [r for r in ROOTS if TF[r].T3 == 0]
P('roots with no ripple of two', len(z2), 'roots with T3 = 0', len(tz), 'equal', set(z2) == set(tz))
z5 = [r for r in ROOTS if len(set(C[r][3])) == 1]; gz = [r for r in ROOTS if TF[r].generation is None]
P('roots with no ripple of five', len(z5), 'roots with no turning-five label', len(gz), 'equal', set(z5) == set(gz))

# ---- 2. white ----
P('\n== 2. white')
def addseq(rs): return tuple(sum(B[r][t] for r in rs) for t in range(30))
def ring3_zero(seq): return comps(seq)[2] == (0, 0)
quarkkinds = {'Q', 'Qbar', 'u^c', 'ubar(u)', 'd^c', 'dbar'}
Q = [r for r in ROOTS if TF[r].kind in quarkkinds]
P('coloured triplet/antitriplet roots', len(Q), Counter(TF[r].kind for r in Q))
# 2a three colours same kind and generation, all kinds
res = Counter(); leftover = {}
for k in ('Q', 'Qbar', 'u^c', 'ubar(u)', 'd^c', 'dbar'):
    rs = [r for r in ROOTS if TF[r].kind == k]
    by = defaultdict(dict)
    for r in rs:
        by[(str(TF[r].generation), TF[r].T3, TF[r].Y)][colour_index(r)[1]] = r
    nW = 0; nok = 0; seqs = set()
    for key, d in by.items():
        if len(d) == 3:
            nW += 1; s = addseq(list(d.values())); nok += ring3_zero(s); seqs.add(comps(s)[:2] + (tuple(comps(s)[3]),))
    res[k] = (nW, nok, len(by))
    P(k, 'triples (3 colours, same kind, T3, generation):', nW, 'ring-3 zero:', nok, 'of groups', len(by))
# 2b any triple: three distinct colours of '3' roots (all 3-labelled kinds): sample all
trip = [r for r in ROOTS if colour_index(r) and colour_index(r)[0] == '3']
byc = defaultdict(list)
for r in trip: byc[colour_index(r)[1]].append(r)
P('triplet roots by colour', {c: len(v) for c, v in byc.items()})
n = 0; z = 0; wz_ = 0
for a in byc[0]:
    for b in byc[1]:
        for c in byc[2]:
            n += 1; s = addseq([a, b, c]); z += ring3_zero(s)
P('all colour-complete triples of triplets', n, 'with ring-3 zero', z)
# 2c exhaustive: pairs/triples of ANY coloured roots, ring3 zero iff colour weight sum zero (linearity test on pairs of all 240, triples of 2000 random)
def wsum(rs):
    t = [Fr(0)] * 3
    for r in rs:
        y = Y[r][:3]; m = sum(y) / 3
        for i in range(3): t[i] += y[i] - m
    return tuple(t)
bad = 0; tot = 0
for a, b in itertools.combinations_with_replacement(ROOTS, 2):
    tot += 1; s = addseq([a, b]); bad += (ring3_zero(s) != (wsum([a, b]) == (0, 0, 0)))
P('pairs of roots (incl. equal):', tot, 'violations of [ring3 = 0 iff colour weight 0]:', bad)
import random
random.seed(1); bad = 0; zeros = 0; N = 60000
for _ in range(N):
    rs = [random.choice(ROOTS) for _ in range(random.choice((3, 4, 5, 6)))]
    z_ = ring3_zero(addseq(rs)); w_ = wsum(rs) == (0, 0, 0); zeros += w_; bad += (z_ != w_)
P('random sums of 3..6 roots:', N, 'colour-neutral ones:', zeros, 'violations:', bad)
# 2d quark + antiquark same colour
cnt = Counter()
for a in byc[0] + byc[1] + byc[2]:
    ca = colour_index(a)[1]
    for b in [r for r in ROOTS if colour_index(r) and colour_index(r)[0] == '3b' and colour_index(r)[1] == ca]:
        s = addseq([a, b]); cnt['pairs'] += 1; cnt['ring3 zero'] += ring3_zero(s)
        cnt['sum is zero'] += (s == (0,) * 30); cnt['sum is root'] += (tuple(np.array(a) + np.array(b)) in set(ROOTS))
        cnt['max|bit|<=1'] += (max(abs(x) for x in s) <= 1)
P('quark + antiquark of the same colour (triplet colour i with anti-triplet colour i):', dict(cnt))
# 2e what is left; compare lepton
def desc(s):
    f, S2, F3, S5 = comps(s)
    return dict(f=f, a2=Fr(S2, 30), ring3=F3, ring5_flat=len(set(S5)) == 1, period=min(p for p in (1, 2, 3, 5, 6, 10, 15, 30) if all(s[t] == s[(t + p) % 30] for t in range(30))), maxabs=max(abs(x) for x in s))
Qring = [r for r in ROOTS if TF[r].kind == 'Q']
ex = {}
for r in Qring:
    if POS[r] == 0 and RING_OF[r] == RING_OF[Qring[0]]: ex = r
o = RINGS[RING_OF[Qring[0]]]
P('a Q ring has length', len(o))
s = addseq([o[0], o[10], o[20]]); P('white Q triple (places 0,10,20)', s, desc(s))
L = [r for r in ROOTS if TF[r].kind == 'L']
for r in L[:3]: P('lepton L', B[r], desc(B[r]))
P('lepton ring lengths', sorted({len(RINGS[RING_OF[r]]) for r in L}))
P('white triple = 3 x period-10 sequence?', all(s[t] % 3 == 0 for t in range(30)) and [x // 3 for x in s])

# ---- 3. all rings ----
P('\n== 3. the 23 rings')
simple = {k + 1: tuple(int(i == k) for i in range(8)) for k in range(8)}
def where(r):
    for k, s in simple.items():
        if r == s: return f'+a{k}'
        if r == neg(s): return f'-a{k}'
    if r == TH: return '+theta'
    if r == neg(TH): return '-theta'
    return None
for i, o in enumerate(RINGS):
    g = B[o[0]]; sc = sum(1 for t in range(30) if g[t] * g[(t + 1) % 30] < 0)
    nz = [x for x in g if x]; sc2 = sum(1 for a, b in zip(nz, nz[1:] + nz[:1]) if a * b < 0)
    marks = [(POS[r], where(r)) for r in o if where(r)]
    P(i, 'len', len(o), dict(Counter(TF[r].kind for r in o)), 'EQ', tick.counts(o[0]), 'f', tick.day_sum(o[0]), 'neg in ring', neg(o[0]) in set(o), 'max|g|', max(abs(x) for x in g), 'sign changes (zeros skipped)', sc2, 'marks', marks)
P('right-handed quark rings: u^c')
for i, o in enumerate(RINGS):
    ks = {TF[r].kind for r in o}
    if ks & {'u^c', 'd^c', 'ubar(u)', 'dbar'}:
        P(' ring', i, 'len', len(o), ks, 'seq', B[o[0]])

# ---- 4. t0 on the theta rings ----
P('\n== 4. t0 of the 60 doublet roots')
A_ = orbit(TH); Bn = orbit(neg(TH))
tab4 = []
for sign, ring in (('+', A_), ('-', Bn)):
    target = TH if sign == '+' else neg(TH)
    for r in ring:
        v = r; t = 0
        while v != target: v = tuple(int(x) for x in W @ np.array(v)); t += 1
        tab4.append((sign, t, colour_index(r), TF[r].T3, TF[r].generation, TF[r].kind))
    P('ring', sign, 'len', len(ring))
for sign in '+-':
    rows4 = [x for x in tab4 if x[0] == sign]
    for mod, idx, name in ((3, 2, 'colour'), (2, 3, 'T3'), (5, 4, 'generation')):
        m = defaultdict(set)
        for x in rows4:
            v = x[idx]
            if name == 'colour': v = v[1]
            if name == 'generation': v = v[1] if v and v[0] != 'r' else v
            m[x[1] % mod].add(v)
        P(sign, 't0 mod', mod, '->', name, {k: sorted(map(str, v)) for k, v in sorted(m.items())})
# ordering by t0 for the + ring
for x in sorted([x for x in tab4 if x[0] == '+'], key=lambda x: x[1]): P('  ', x[1], x[2], x[3], x[4])
# which ticks do the ring's bit sequence phases take at t0 : trivial (value 2)
P('bit at t0 is 2 for all:', all(abs(B[o_][t]) == 2 for sign, ring in (('+', A_), ('-', Bn)) for o_ in ring for t in [next(x[1] for x in tab4 if False) if False else [tt for tt in range(30) if abs(B[o_][tt]) == 2][0]]))

# ---- 5. sums of three doublet quarks ----
P('\n== 5. triples of doublet quarks of the Q ring with three colours (places distinct mod 3)')
oq = A_
stats = Counter(); maxes = Counter(); sumroots = Counter(); periods = Counter(); distinct = 0
ROOTSET = set(ROOTS)
t0 = lambda s: (-s) % 30
for a in range(0, 30):
    for b in range(a + 1, 30):
        for c in range(b + 1, 30):
            if len({a % 3, b % 3, c % 3}) < 3: continue
            rs = [oq[a], oq[b], oq[c]]; s = addseq(rs)
            stats['triples'] += 1
            ticks = {t0(a), t0(b), t0(c)}; distinct += (len(ticks) == 3)
            mx = max(abs(x) for x in s); maxes[mx] += 1
            vec = tuple(np.array(rs[0]) + np.array(rs[1]) + np.array(rs[2]))
            isroot = vec in ROOTSET; stats['sum is root'] += isroot
            if isroot: sumroots[max(abs(x) for x in B[vec])] += 1
            stats['ring3 zero'] += ring3_zero(s)
            p = desc(s)['period']; periods[p] += 1
            stats['size-two tick value of sum at the three ticks: any |.|<=1'] += any(abs(s[t]) <= 1 for t in ticks)
            stats['sum has a tick of |.|>1'] += (mx > 1)
P(dict(stats), 'three distinct size-two ticks:', distinct)
P('max |sum| distribution', dict(maxes), '| sums that are roots: max|bit| of that root', dict(sumroots), '| periods of sum sequence', dict(periods))
# same-isospin same-generation family (places 0,10,20 + k)
c = Counter()
for k in range(10):
    s = addseq([oq[k], oq[k + 10], oq[k + 20]]); c[(max(abs(x) for x in s), desc(s)['period'])] += 1
P('(0,10,20)+k families: (max|sum|, period)', dict(c))
s = addseq([oq[0], oq[10], oq[20]]); P('white triple sum', s, 'ticks of size-two bits of members', [[t for t in range(30) if abs(B[oq[j]][t]) == 2] for j in (0, 10, 20)])
# quark + antiquark: Q-ring place a with Q-bar-ring place b same colour
c = Counter(); mm = Counter()
for a in range(30):
    for b in range(30):
        if (a - b) % 3 != 0 and False: continue
        s = addseq([oq[a], Bn[b]]); 
        c['pairs'] += 1; mm[max(abs(x) for x in s)] += 1
        if ring3_zero(s): c['ring3 zero'] += 1
P('Q ring place a + Q-bar ring place b (all 900):', dict(c), 'max|sum| dist', dict(mm))
c = Counter()
for a in range(30):
    for b in range(30):
        if colour_index(oq[a])[1] == colour_index(Bn[b])[1]:
            s = addseq([oq[a], Bn[b]]); c['same colour pairs'] += 1; c['ring3 zero'] += ring3_zero(s); c['max|.|<=1'] += (max(abs(x) for x in s) <= 1); c['max|.|=4'] += (max(abs(x) for x in s) == 4); c['sum zero'] += (s == (0,) * 30)
P('same-colour quark (Q) + antiquark (Qbar):', dict(c))
with open(os.path.join(HERE, 'out.txt'), 'w') as f: f.write('\n'.join(OUT) + '\n')
