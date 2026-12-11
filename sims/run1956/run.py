"""Run 1956: three from ten. The neutral doublet members on the ten pairs of the five places; the place-movers; the coordinator's
argument T1..T7 (item 0). Exact (integers, Fractions, sympy). Uses src/python/physics/ and run 1937's gN. Writes only into this folder."""
import sys, os, json, itertools, math, cmath
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict, deque
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, CARTAN, act, neg, inner, THETA

OUT = {}; LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
gNi = ginv(gN)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}
W = tick.tick_matrix(); P = tick.turn_of_three(); C4 = tick.turn_of_four()
Pt = gNi @ P @ gN; C4t = gNi @ C4 @ gN            # the turns acting on tick's-frame roots
WP = [np.linalg.matrix_power(W, t) for t in range(30)]
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
DOTS = {r: tuple(inner(x, THETA) for x in ORB[r]) for r in ROOTS}
assert all(DOTS[r] == tuple(tick.bits(r)) for r in ROOTS)
def meet(a, b): return tuple(inner(x, b) for x in ORB[a])
YG = {r: tuple(labels._y(r, labels.CS5)) for r in ROOTS}
YP = {r: tuple(labels._y(r, labels.CSB5)) for r in ROOTS}
PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PN[i] for i in tl[1]))
    if tl[0] == 'r': return (PN[tl[1]], PN[tl[2]])       # p>q: +1 at p, -1 at q
    return ('?',)
def pstr(r):
    tl = TL[r].generation
    if tl is None: return '-'
    if tl[0] == 'r': return PN[tl[1]] + '>' + PN[tl[2]]
    return '{' + ','.join(places(r)) + '}' + ('' if tl[0] == 'r' else ('+' if tl[2] > 0 else '-'))
def pset(r): return frozenset(places(r))
def neigh(pp):
    a, b = [IDX[x] for x in pp]; return (a - b) % 5 in (1, 4)
def sym(seq): return ''.join('+' if v == 1 else '-' if v == -1 else '.' if v == 0 else str(abs(v)) for v in seq)
def comp(seq, m): return sum(x * cmath.exp(-2j * math.pi * m * t / 30) for t, x in enumerate(seq)) / 30
TEN = ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar'); FIVE = ('d^c', 'L', 'dbar', 'Lbar')
def cls(r):
    k = TL[r].kind
    return 'ten' if k in TEN else 'five' if k in FIVE else 'mover' if k == 'nu^c/singlet' else 'gauge'
MOV = [r for r in ROOTS if cls(r) == 'mover']
H40 = [r for r in ROOTS if TL[r].kind in ('L', 'Lbar')]
NU = sorted([r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0], key=lambda r: places(r))     # the ten
NUB = [neg(r) for r in NU]
WR = [r for r in ROOTS if TL[r].kind == 'W']
PAIRS = [tuple(sorted(c, key=lambda n: IDX[n])) for c in itertools.combinations(PN, 2)]
def pair(a, v): return sum(Fr(int(a[i])) * int(CARTAN[i][j]) * Fr(v[j]) for i in range(8) for j in range(8))
c5 = labels.CS5
t3v = tuple(Fr(c5[3][i] - c5[4][i], 10) for i in range(8))
yv = tuple(sum(Fr(labels.X5[k] * c5[k][i], 30) for k in range(5)) for i in range(8))
assert all(pair(a, t3v) == TL[a].T3 and pair(a, yv) == TL[a].Y for a in ROOTS)
qv = tuple(t3v[i] + yv[i] for i in range(8)); zv = tuple(t3v[i] - Fr(3, 8) * qv[i] for i in range(8))

def perm_on_places(M):
    return {places(a)[0]: places(act(M, a))[0] for a in ROOTS if TL[a].kind == 'e^c'}
PERM = {'tick': perm_on_places(W), 'turn of three': perm_on_places(Pt), 'turn of four': perm_on_places(C4t)}
def orbits_on_pairs(perms):
    seen = set(); out = []
    for p in PAIRS:
        if p in seen: continue
        orb = {p}; q = deque([p])
        while q:
            x = q.popleft()
            for pm in perms:
                y = tuple(sorted((pm[x[0]], pm[x[1]]), key=lambda n: IDX[n]))
                if y not in orb: orb.add(y); q.append(y)
        seen |= orb; out.append(sorted(orb, key=lambda p: (IDX[p[0]], IDX[p[1]])))
    return out
def group_order(perms):
    gens = [tuple(IDX[pm[n]] for n in PN) for pm in perms]
    G = {tuple(range(5))}; q = deque(G)
    while q:
        x = q.popleft()
        for g in gens:
            y = tuple(g[i] for i in x)
            if y not in G: G.add(y); q.append(y)
    return len(G)
ps = lambda p: '{' + ','.join(p) + '}'

# S1, S2 of run 1952 (copied)
def S_of(a, b, h):
    l, r, hh = DOTS[a], DOTS[b], DOTS[h]; M = meet(a, b)
    assert all(l[t] + r[t] + hh[t] == 0 for t in range(30)) and M[0] == -1
    S1 = sum(1 for t in range(30) if hh[t] and M[t] != 0)
    S2 = sum(hh[t] * M[t] for t in range(30))
    return dict(S1=S1, S2=S2, nM=(sum(1 for v in M if v < 0), sum(1 for v in M if v == 0), sum(1 for v in M if v > 0)))

# =====================================================================================================
say('=== ITEM 0. The coordinator\'s argument, step by step ===')
say('places: tick', PERM['tick'], '| turn of three', PERM['turn of three'], '| turn of four', PERM['turn of four'])
# T1
c1 = Counter((cls(r), len(places(r)), TL[r].generation[0] if TL[r].generation else '-') for r in ROOTS)
say('T1 counts (class, number of places, label type):', dict(c1))
say('T1 kinds:', dict(Counter(TL[r].kind for r in ROOTS)))
okg = all(inner(a, b) == sum(x * y for x, y in zip(YG[a], YG[b])) + sum(x * y for x, y in zip(YP[a], YP[b])) for a in ROOTS for b in ROOTS)
def cen(v): m = sum(v) / 5; return [x - m for x in v]
okc = all(inner(a, b) == sum(x * y for x, y in zip(cen(YG[a]), cen(YG[b]))) + sum(x * y for x, y in zip(cen(YP[a]), cen(YP[b]))) for a in ROOTS for b in ROOTS)
say('T1 product of two roots = sum of products of gauge and place weights: plain', okg, ' centred', okc)
say('T1 weight vectors by class: gauge weights (sorted) and place weights (sorted):')
for k in ('ten', 'five', 'mover', 'gauge'):
    say('   ', k, dict(Counter((tuple(sorted(str(x) for x in YG[r])), tuple(sorted(str(x) for x in YP[r]))) for r in ROOTS if cls(r) == k)))
tens_per_place = Counter((places(r)[0], TL[r].generation[2]) for r in ROOTS if cls(r) == 'ten')
fives_per_pair = Counter((places(r), TL[r].generation[2]) for r in ROOTS if cls(r) == 'five')
say('T1 ten-type roots per (place, sign):', dict(tens_per_place)); say('T1 five-type roots per (pair, sign):', {ps(k[0]) + ('+' if k[1] > 0 else '-'): v for k, v in fives_per_pair.items()})
sgn = Counter((TL[r].kind, TL[r].generation[2]) for r in ROOTS if cls(r) in ('ten', 'five'))
say('T1 sign of the place label by kind:', dict(sgn))
OUT['T1'] = dict(counts={str(k): v for k, v in c1.items()}, product_rule_plain=okg, product_rule_centred=okc)
# T2
t2 = Counter((places(r), TL[r].kind, str(TL[r].charge)) for r in H40)
say('T2 doublet roots on each pair: all pairs carry {L 0, L -1, Lbar 0, Lbar +1} once:',
    all(t2[(p, k, q)] == 1 for p in PAIRS for k, q in (('L', '0'), ('L', '-1'), ('Lbar', '0'), ('Lbar', '1'))), len(H40))
say('T2 a five-bar on a pair = 3 d^c + 2 L, same sign of label:', all(sum(1 for r in ROOTS if TL[r].kind == 'd^c' and places(r) == p) == 3 and
    sum(1 for r in ROOTS if TL[r].kind == 'L' and places(r) == p) == 2 for p in PAIRS),
    ' the L on a pair differ from each d^c on it by an X or gauge root:', dict(Counter(TL[sub(a, b)].kind for a in ROOTS if TL[a].kind == 'L' for b in ROOTS if TL[b].kind == 'd^c' and places(b) == places(a) and sub(a, b) in INDEX)))
# T3: all closed triples
trip = []
for i, a in enumerate(ROOTS):
    for b in ROOTS[i + 1:]:
        if inner(a, b) == -1:
            c = neg(add(a, b))
            if INDEX[c] > INDEX[b]: trip.append((a, b, c))
say('T3 closed triples a + b + c = 0 among the 240:', len(trip))
def pattern(t):
    cs = sorted((cls(r), r) for r in t); names = tuple(c for c, _ in cs); rs = [r for _, r in cs]
    if names == ('five', 'five', 'ten'):
        allp = sorted(places(rs[0]) + places(rs[1]) + places(rs[2]))
        return 'all five places, each once' if allp == sorted(PN) else 'OTHER ' + str(allp)
    if names == ('five', 'ten', 'ten'):
        return 'five on the pair of the two tens' if pset(rs[0]) == pset(rs[1]) | pset(rs[2]) and len(pset(rs[0])) == 2 else 'OTHER'
    if names == ('five', 'five', 'mover'):
        A, B, m = pset(rs[0]), pset(rs[1]), pset(rs[2])
        return 'pairs share one place, the mover joins the other two' if len(A & B) == 1 and (A ^ B) == m else 'OTHER'
    if names == ('mover', 'ten', 'ten'):
        return 'tens at the mover\'s two places' if pset(rs[1]) | pset(rs[2]) == pset(rs[0]) else 'OTHER'
    if names == ('mover', 'mover', 'mover'):
        return 'triangle on three places' if len(pset(rs[0]) | pset(rs[1]) | pset(rs[2])) == 3 else 'OTHER'
    if 'gauge' in names:
        others = [r for c, r in cs if c != 'gauge']
        return 'same places' if len(others) == 2 and pset(others[0]) == pset(others[1]) else ('gauge only' if not others else 'OTHER')
    return 'UNCLASSIFIED'
pc = Counter()
for t in trip: pc[(tuple(sorted(cls(r) for r in t)), pattern(t))] += 1
for k, v in sorted(pc.items()): say('   ', k, v)
OUT['T3_patterns'] = {str(k): v for k, v in pc.items()}
# with a Higgs-type (L or Lbar) member, by kinds
hk = Counter()
for t in trip:
    if any(TL[r].kind in ('L', 'Lbar') for r in t):
        hk[(tuple(sorted(TL[r].kind for r in t)), pattern(t))] += 1
say('T3 triples holding a colourless doublet, by kinds:'); [say('   ', k, v) for k, v in sorted(hk.items())]
# T4: for each neutral doublet root h: the joins it makes
KIN = {'e': (lambda r: TL[r].kind == 'L' and TL[r].charge == -1, lambda r: TL[r].kind == 'e^c'),
       'd': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3), lambda r: TL[r].kind == 'd^c'),
       'u': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3), lambda r: TL[r].kind == 'u^c'),
       'nu': (lambda r: TL[r].kind == 'L' and TL[r].charge == 0, lambda r: TL[r].kind == 'nu^c/singlet')}
JO = {}
for kind, (isL, isR) in KIN.items():
    j = []
    for a in ROOTS:
        if not isL(a): continue
        for b in ROOTS:
            if isR(b) and inner(a, b) == -1:
                h = neg(add(a, b))
                if TL[h].kind in ('L', 'Lbar'): j.append((a, b, h))
    JO[kind] = j
t4 = {}
for kind in KIN:
    per = defaultdict(list)
    for a, b, h in JO[kind]: per[h].append((a, b))
    t4[kind] = Counter((TL[h].kind, len(v), len(set((places(a), places(b)) for a, b in v))) for h, v in per.items())
    say(f'T4 {kind}: joins {len(JO[kind])}; per joining root (kind, joins, distinct (left place, right place)):', dict(t4[kind]))
ex = [(pstr(a), pstr(b), pstr(h)) for a, b, h in JO['e'] if places(h) == ('4', 'X')]
say('T4 example, the charged-lepton joins of the root on {4,X}: (L charged, e^c, joiner):', sorted(ex))
exu = sorted(set((pstr(a), pstr(b), pstr(h)) for a, b, h in JO['u'] if places(h) == ('4', 'X')))
say('T4 up-type joins of the root on {4,X}:', exu)
say('T4 does a ten at k ever join a five-bar whose pair holds k:', any(places(b)[0] in places(a) for a, b, h in JO['e']) or any(places(a)[0] in places(b) for a, b, h in JO['d']))
# T5
for nm in ('tick', 'turn of three', 'turn of four'):
    ob = orbits_on_pairs([PERM[nm]])
    say(f'T5 orbits of the {nm} on the ten pairs:', [[ps(p) for p in o] for o in ob])
fixed3 = [o[0] for o in orbits_on_pairs([PERM['turn of three']]) if len(o) == 1]
say('T5 pairs fixed by the turn of three:', [ps(p) for p in fixed3], ' by the turn of four:', [ps(o[0]) for o in orbits_on_pairs([PERM['turn of four']]) if len(o) == 1])
h4X = [r for r in NU if places(r) == ('4', 'X')][0]
say('T5 the neutral doublet root on {4,X}:', h4X, 'older name:', OLD[h4X].kind, OLD[h4X].generation, '| fixed root by root by the turn of three:', act(Pt, h4X) == h4X,
    '| all four doublet roots on {4,X} fixed:', all(act(Pt, r) == r for r in H40 if places(r) == ('4', 'X')))
GEN = {'1': ('2', '3'), '2': ('1', '3'), '3': ('1', '2')}
say('T5 assignment: generation p = ten at p with the five-bar on', GEN, '; the turn of three carries generation p to', {p: (PERM['turn of three'][p], tuple(sorted(PERM['turn of three'][x] for x in GEN[p]))) for p in GEN})
# T6
left6 = [p for p in PAIRS if p not in (('1', '2'), ('1', '3'), ('2', '3'), ('4', 'X'))]
say('T6 leftover pairs:', [ps(p) for p in left6])
rel = defaultdict(list)
for a in NU:
    for b in NU:
        d = sub(a, b)
        if d in INDEX and cls(d) == 'mover': rel[pstr(d)].append((ps(places(a)), ps(places(b))))
say('T6 all relations nu{A} - nu{B} = mover (A, B):')
for k in sorted(rel): say('    mover', k, ':', sorted(rel[k]))
m4X = [m for m in MOV if places(m) == ('4', 'X')][0]; mX4 = neg(m4X)
say('T6 the mover 4>X:', m4X, 'older name:', OLD[m4X].kind, OLD[m4X].generation, '; fixed by the turn of three:', act(Pt, m4X) == m4X, '; by the turn of four:', act(C4t, m4X) == m4X,
    '; movers fixed by the turn of three:', sorted(pstr(m) for m in MOV if act(Pt, m) == m))
tm = Counter()
touch = Counter()
for t in trip:
    if m4X in t or mX4 in t:
        others = [r for r in t if r not in (m4X, mX4)]
        tm[tuple(sorted((cls(r), ps(places(r)) if cls(r) != 'mover' else 'mover') for r in others))] += 1
say('T6 closed triples holding the mover between 4 and X (either direction), by the two partners (class, places):')
for k, v in sorted(tm.items()): say('    ', k, v)
gen3_roots = [r for r in ROOTS if (cls(r) == 'ten' and places(r)[0] in '123') or (cls(r) == 'five' and places(r) in (('1', '2'), ('1', '3'), ('2', '3')))]
say('T6 roots of the three generations (and opposites):', len(gen3_roots), '; with nonzero product with the mover 4>X:', sum(1 for r in gen3_roots if inner(r, m4X) != 0),
    '; doublet roots on {4,X} with nonzero product:', sum(1 for r in H40 if places(r) == ('4', 'X') and inner(r, m4X) != 0))
prodm = Counter((cls(r), ps(places(r)) if cls(r) in ('ten', 'five') else '', inner(r, m4X)) for r in ROOTS if inner(r, m4X) != 0 and cls(r) in ('ten', 'five'))
say('T6 matter-type roots with nonzero product with 4>X: (class, places, product): count', dict(prodm))
# what else joins the leftover six: Higgs-type joiners
lj = Counter()
for a, b, h in JO['e']:
    if places(a) in left6: lj[('charged lepton on ' + ps(places(a)), 'e^c at ' + places(b)[0], 'joiner on ' + ps(places(h)))] += 1
say('T6 charged-lepton joins of the leftover five-bars: the joiner\'s pair:', dict(Counter(k[2] for k in lj)), ' (never {4,X}:', all('{4,X}' not in k[2] for k in lj), ')')
# two-step paths from a generation's neutrino to the opposite of the root on {4,X}
paths = defaultdict(list)
for a in NU:
    if places(a) not in (('1', '2'), ('1', '3'), ('2', '3')): continue
    for m1 in MOV:
        if inner(a, m1) != -1: continue
        mid = add(a, m1)
        for m2 in MOV:
            if inner(mid, m2) == -1 and add(mid, m2) == h4X:
                paths[ps(places(a))].append((pstr(m1), ps(places(mid)), pstr(m2)))
say('T6 nu{q,r} + mover + mover = the root on {4,X}: paths:', {k: v for k, v in paths.items()})
say('T6 one-step: is nu{q,r} + mover + (opposite of the root on {4,X}) = 0 for any mover:', any(add(add(a, m), neg(h4X)) == (0,) * 8 for a in NU if places(a) in (('1', '2'), ('1', '3'), ('2', '3')) for m in MOV))
# T7
wplus = [w for w in WR if TL[w].charge == 1][0]
ch = Counter()
chl = []
for a in ROOTS:
    b = sub(wplus, a)
    if b in INDEX and INDEX[a] < INDEX[b]:
        ka = tuple(sorted((TL[a].kind, TL[b].kind)))
        plc = tuple(sorted(set(places(a)) | set(places(b)), key=lambda n: IDX[n]))
        ch[(ka, len(plc))] += 1; chl.append((ka, plc))
say('T7 the W root as a sum of two roots:', sum(ch.values()), dict(ch))
inside = lambda plc, S: all(x in S for x in plc)
S123 = ('1', '2', '3')
nl = sum(1 for ka, plc in chl if 'L' in ka[0] + ka[1] and ka[0][0] == 'L' and inside(plc, S123)); nq = sum(1 for ka, plc in chl if ka[0][0] == 'Q' and inside(plc, S123))
say(f'T7 channels inside places 1, 2, 3: lepton {nl} on pairs', sorted(ps(plc) for ka, plc in chl if ka[0][0] == 'L' and inside(plc, S123)), f'; quark {nq}; each lepton {Fr(1, nl + nq)}; with one quark place closed: {Fr(1, nl + nq - 3)}, hadrons {Fr(nq - 3, nl + nq - 3)}')
say('T7 neutral doublet members pairing with the Z at 1/2:', sum(1 for r in NU if pair(r, zv) == Fr(1, 2)), ': three generations 3, leftover 6, the pair {4,X} 1')
t7 = {}
for kind in ('e', 'd'):
    rows = []
    for a, b, h in JO[kind]:
        if places(h) != ('4', 'X'): continue
        ten = b if kind == 'e' else a; five = a if kind == 'e' else b
        s = S_of(a, b, h)
        rows.append((places(ten)[0], ps(places(five)), s['S1'], s['S2'], s['nM']))
    rows = sorted(set(rows)); t7[kind] = rows
    say(f'T7 {kind}: joins through the root on {{4,X}}: (ten at, five-bar on, S1, S2, M counts):', rows)
    say(f'     diagonal (ten at p with the five-bar on the other two of 1, 2, 3):', all(set(r[0]) | set(r[1].strip("{}").split(",")) == set(S123) for r in rows),
        '; S1 equal:', len(set(r[2] for r in rows)) == 1, '; S2 equal:', len(set(r[3] for r in rows)) == 1)
# the same for every pair as the Higgs pair
say('T7 for each choice of the pair carrying the amount: e: (S1, S2) of its three joins; d likewise:')
for p in PAIRS:
    o = {}
    for kind in ('e', 'd'):
        o[kind] = sorted(set(((places(b)[0] if kind == 'e' else places(a)[0]), S_of(a, b, h)['S1'], S_of(a, b, h)['S2']) for a, b, h in JO[kind] if places(h) == p and TL[h].kind == 'L'))
    say('    ', ps(p), 'neighbours' if neigh(p) else 'not neighbours', '| e', o['e'], '| d', o['d'])
OUT['T7'] = {k: [list(map(str, r)) for r in v] for k, v in t7.items()}

# =====================================================================================================
say('\n=== ITEM 1. The cast ===')
say('pair | neighbours on the ring | root | older name | dots over the day | (E,Q) f | steady, ring 2, ring 5 amplitudes, phases (twentieths) | Z, photon, W+ | charged partner')
cast = []
for r in NU:
    d = DOTS[r]; c2 = comp(d, 15).real; c3 = abs(comp(d, 10)); c51 = comp(d, 6); c52 = comp(d, 12)
    partner = sub(r, wplus) if sub(r, wplus) in INDEX else add(r, wplus)
    row = dict(pair=ps(places(r)), neighbours=neigh(places(r)), root=list(r), older=f'{OLD[r].kind} {OLD[r].generation}', dots=sym(d), counts=tick.counts(r), f=tick.day_sum(r),
               steady=str(Fr(tick.day_sum(r), 30)), a2=round(c2, 9), a3=round(c3, 9), a51=round(2 * abs(c51), 9), a52=round(2 * abs(c52), 9),
               ph51=round(cmath.phase(c51) / (2 * math.pi) * 20, 6) % 20, ph52=round(cmath.phase(c52) / (2 * math.pi) * 20, 6) % 20,
               Z=str(pair(r, zv)), photon=str(pair(r, qv)), Wp=inner(r, wplus), T3=str(TL[r].T3),
               partner=f'{TL[partner].kind} q={TL[partner].charge} {ps(places(partner))}', level=sorted(set(np.cumsum(d).tolist())))
    cast.append(row)
    say(f"  {row['pair']:6s} {'n' if row['neighbours'] else 'x'} {r} {row['older']:14s} {row['dots']} {row['counts']} f={row['f']} | {row['steady']} {row['a2']} a3={row['a3']} {row['a51']:.6f} {row['a52']:.6f} ph {row['ph51']:5.2f} {row['ph52']:5.2f} | Z {row['Z']} q {row['photon']} W+ {row['Wp']} T3 {row['T3']} | {row['partner']}")
say('  amplitudes: (1+sqrt5)/5 =', round((1 + 5 ** .5) / 5, 6), ' (sqrt5-1)/5 =', round((5 ** .5 - 1) / 5, 6))
say('  the ten opposites: Z', dict(Counter(str(pair(r, zv)) for r in NUB)), ' kind', dict(Counter(TL[r].kind for r in NUB)))
say('  phases name the pair: distinct (ph51, ph52):', len(set((x['ph51'], x['ph52']) for x in cast)))
OUT['cast'] = cast
say('the 20 place-movers p>q (place weight +1 at p, -1 at q): root | older name | dots | f | level visits | ring 2, 3 parts | Z, photon')
mcast = []
for m in sorted(MOV, key=lambda r: (('X' not in places(r)), places(r))):
    d = DOTS[m]
    row = dict(mover=pstr(m), root=list(m), older=f'{OLD[m].kind} {OLD[m].generation}', dots=sym(d), f=tick.day_sum(m), counts=tick.counts(m), level=sorted(set(np.cumsum(d).tolist())),
               a2=round(abs(comp(d, 15)), 9), a3=round(abs(comp(d, 10)), 9), Z=str(pair(m, zv)), q=str(pair(m, qv)), neighbours=neigh(places(m)), with_X='X' in places(m))
    mcast.append(row)
    say(f"  {row['mover']} {'n' if row['neighbours'] else 'x'} {m} {row['older']:10s} {row['dots']} f={row['f']} {row['counts']} level {row['level']} a2={row['a2']} a3={row['a3']} Z {row['Z']} q {row['q']}")
OUT['movers'] = mcast
say('  with X:', sum(1 for x in mcast if x['with_X']), ' among the four generation places:', sum(1 for x in mcast if not x['with_X']))

# =====================================================================================================
say('\n=== ITEM 2. What distinguishes the ten ===')
say('(a) pairs with X:', [ps(p) for p in PAIRS if 'X' in p], ' without:', [ps(p) for p in PAIRS if 'X' not in p])
say('(b) tick orbits: neighbours', [ps(p) for p in PAIRS if neigh(p)], ' non-neighbours', [ps(p) for p in PAIRS if not neigh(p)])
say('    cross table (with X, neighbours):', dict(Counter(('X' in p, neigh(p)) for p in PAIRS)))
ob3 = orbits_on_pairs([PERM['turn of three']]); ob4 = orbits_on_pairs([PERM['turn of four']])
ob34 = orbits_on_pairs([PERM['turn of three'], PERM['turn of four']]); oball = orbits_on_pairs(list(PERM.values()))
say('(c) turn of three:', [[ps(p) for p in o] for o in ob3]); say('    turn of four:', [[ps(p) for p in o] for o in ob4])
say('(d) both turns: group of order', group_order([PERM['turn of three'], PERM['turn of four']]), 'orbits', [[ps(p) for p in o] for o in ob34],
    '; with the tick: order', group_order(list(PERM.values())), 'orbits', [len(o) for o in oball],
    '; tick and turn of three: order', group_order([PERM['tick'], PERM['turn of three']]), '; tick and turn of four:', group_order([PERM['tick'], PERM['turn of four']]))
say('    neighbour type inside the orbits of the turn of three:', [[('n' if neigh(p) else 'x') for p in o] for o in ob3], ' of the turn of four:', [[('n' if neigh(p) else 'x') for p in o] for o in ob4])
OUT['orbits'] = dict(three=[[ps(p) for p in o] for o in ob3], four=[[ps(p) for p in o] for o in ob4], both=[[ps(p) for p in o] for o in ob34])
# (e) meetings
me = {}
for a in NU:
    for m in MOV:
        M = meet(a, m); me[(ps(places(a)), pstr(m))] = ((sum(1 for v in M if v == -1), sum(1 for v in M if v == 0), sum(1 for v in M if v == 1)), sum(M), max(abs(v) for v in M))
say('(e) meetings of the ten with the 20 movers: values of (counts of -1, 0, +1):', dict(Counter(v[0] for v in me.values())), ' signed sums:', dict(Counter(v[1] for v in me.values())), ' largest |M|:', max(v[2] for v in me.values()))
ty = Counter()
for a in NU:
    for m in MOV: ty[(neigh(places(a)) == neigh(places(m)), me[(ps(places(a)), pstr(m))][0])] += 1
say('    by (pair and mover of the same neighbour type, counts):', dict(ty))
say('    so each of the ten meets the 20 movers alike up to its type: per neutral member, the multiset of counts:', dict(Counter(tuple(sorted(Counter(me[(ps(places(a)), pstr(m))][0] for m in MOV).items())) for a in NU)))
OUT['meet_types'] = {str(k): v for k, v in ty.items()}
# (f) the graph
edges = set(); edge_m = defaultdict(list)
for a in NU:
    for b in NUB:
        if inner(a, b) == -1:
            m = neg(add(a, b))
            if cls(m) == 'mover':
                e = frozenset((places(a), places(neg(b)))); edges.add(e); edge_m[e].append(pstr(m))
deg = Counter()
for e in edges:
    for p in e: deg[p] += 1
share1 = all(len(set(x) & set(y)) == 1 for x, y in (tuple(e) for e in edges))
say('(f) graph on the ten pairs with an edge when nu{A} + (opposite of nu{B}) + mover = 0: edges', len(edges), ' degrees', dict(Counter(deg.values())), ' every edge joins pairs sharing one place:', share1,
    ' = the line graph of K5 (30 edges):', share1 and len(edges) == 30, '; movers per edge:', dict(Counter(len(v) for v in edge_m.values())),
    '; edges per mover:', dict(Counter(Counter(m for v in edge_m.values() for m in v).values())))
say('    Petersen\'s graph is the complement (disjoint pairs, 15 edges): disjoint pairs joined by a mover:', sum(1 for e in edges if len(set(tuple(e)[0]) & set(tuple(e)[1])) == 0))
# (g) Dirac and Majorana type
dj = Counter(); djl = []
for a in NU:
    if 'X' not in places(a): continue
    for m in MOV:
        if 'X' not in places(m): continue
        if inner(a, m) == -1:
            h = neg(add(a, m)); djl.append((ps(places(a)), pstr(m), TL[h].kind, ps(places(h))))
say('(g) nu on {k,X} + mover with X + h = 0:', len(djl)); [say('    ', x) for x in sorted(djl)]
mm = Counter();
for m1 in MOV:
    for m2 in MOV:
        if 'X' in places(m1) and 'X' in places(m2) and places(m1)[0] == 'X' and places(m2)[0] == 'X' and m1 != m2:
            d = sub(m1, m2); s = add(m1, m2)
            mm[('difference is a mover' if d in INDEX and cls(d) == 'mover' else 'difference no root', 'sum is a root' if s in INDEX else 'sum no root')] += 1
            if places(m1) == ('X', '1') and places(m2) == ('X', '2'): say('    example: (X>1) - (X>2) =', pstr(sub(m1, m2)))
say('    two movers X>j, X>k (j != k):', dict(mm))
simple = [[m for m in MOV if places(m) == (PN[i], PN[i + 1])][0] for i in range(4)]
G4 = [[inner(a, b) for b in simple] for a in simple]
say('    the movers 1>2, 2>3, 3>4, 4>X have Gram matrix', G4, '= A4:', G4 == [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]],
    '; all 20 movers are whole combinations of them with coefficients of one sign:', all(any(tuple(sum(c * s[i] for c, s in zip(cc, simple)) for i in range(8)) == m for cc in itertools.product((0, 1, -1), repeat=4)) for m in MOV))
Phi5 = sum(np.linalg.matrix_power(W, k) for k in range(5))
say('    movers lie in the tick\'s ring of five (1 + W + W^2 + W^3 + W^4 kills them):', all(not np.any(Phi5.T @ np.array(m) if False else np.array(act(Phi5, m) if False else (np.array(m) @ Phi5.T))) for m in MOV) if False else
    all(all(sum(ORB[m][k][i] for k in range(5)) == 0 for i in range(8)) for m in MOV), '; rank of the movers:', np.linalg.matrix_rank(np.array(MOV)),
    '; the tick on the movers is the cycle of the five places: (1>2) ->', pstr(act(W, simple[0])))

# =====================================================================================================
say('\n=== ITEM 3. Three from ten: the candidates ===')
say('(i) meeting sums with the right-handed neutrinos (movers with X): nonzero sums:', sum(1 for (a, m), v in me.items() if 'X' in m and v[1] != 0), 'of', sum(1 for (a, m) in me if 'X' in m))
for o in ob3:
    say('    orbit', [ps(p) for p in o], ': counts with the 8 movers with X:', dict(Counter(me[(ps(p), pstr(m))][0] for p in o for m in MOV if 'X' in places(m))),
        '; joined to a mover with X (root sum):', sum(1 for a in NU if places(a) in o for m in MOV if 'X' in places(m) and inner(a, m) == -1))
tri = [t for t in trip if all(cls(r) == 'mover' for r in t)]
per_m = Counter(r for t in tri for r in t)
say('(ii) closed triples among the 20 movers:', len(tri), '; triples per mover:', dict(Counter(per_m.values())), '; movers with X in no triple with carriers:', sum(1 for m in MOV if 'X' in places(m) and per_m[m] == 0))
say('     triples by number of members with X:', dict(Counter(sum(1 for r in t if 'X' in places(r)) for t in tri)))
say('(iii) W channels inside a set S of places: (size, has X): lepton pairs, of them {k,X}, quark channels, lepton share, with one quark place closed:')
iii = []
for s in range(2, 6):
    for S in itertools.combinations(PN, s):
        lp = [plc for ka, plc in chl if ka[0][0] == 'L' and inside(plc, S)]; nq_ = sum(1 for ka, plc in chl if ka[0][0] == 'Q' and inside(plc, S))
        iii.append((s, 'X' in S, len(lp), sum(1 for p in lp if 'X' in p), nq_))
for k, v in sorted(Counter(iii).items()):
    s, hx, l, lx, q = k
    say(f'    size {s}, with X {hx}: {v} sets: lepton pairs {l} (with X: {lx}), quark {q}, each lepton {Fr(1, l + q)} = {100 / (l + q):.2f} %; top closed: {100 / (l + q - 3):.2f} %, hadrons {100 * (q - 3) / (l + q - 3):.1f} %')
say('     stars (a place p with three others q: pairs {p,q}; quarks on the three q): 20 stars: lepton 3, quark 9: the same count as a triangle; the turn of three keeps: star at X on 1,2,3; star at 4 on 1,2,3; triangle 1,2,3')
say('     s(s-1)/2 = s only at s = 3:', [s for s in range(1, 6) if s * (s - 1) // 2 == s])
# (iv) bracket
def eps(a, b):
    s = 0
    for i in range(8):
        s += a[i] * b[i]
        for j in range(i + 1, 8):
            if CARTAN[i, j] == -1: s += a[i] * b[j]
    return -1 if s % 2 else 1
x_ = sp.symbols('x')
def gen(r):
    g = OLD[r].generation
    return None if g is None else abs(g)
Ls = sorted([r for r in NU if 'X' in places(r)], key=lambda r: places(r)); Rs = sorted([m for m in MOV if places(m)[0] == 'X'], key=lambda r: places(r))
say('(iv) neutrino matrix with E8\'s bracket: rows nu on', [ps(places(r)) for r in Ls], ' columns', [pstr(m) for m in Rs])
vs = {}
def build(Ls, Rs):
    N = sp.zeros(len(Ls), len(Rs))
    for i, a in enumerate(Ls):
        for j, b in enumerate(Rs):
            if inner(a, b) == -1:
                h = neg(add(a, b)); key = ''.join(places(h)); vs.setdefault(key, sp.Symbol('v' + key))
                N[i, j] = eps(a, b) * vs[key]
    return N
N4 = build(Ls, Rs); say('     N =', N4.tolist())
cp4 = sp.factor((N4 * N4.T).charpoly(x_).as_expr()); say('     char. polynomial of N N^T (four generation places):', cp4)
anti = any((sp.diag(*sl) * N4 * sp.diag(*sr)) == -(sp.diag(*sl) * N4 * sp.diag(*sr)).T for sl in itertools.product((1, -1), repeat=4) for sr in itertools.product((1, -1), repeat=4))
say('     antisymmetric after sign changes of the basis:', anti, '; det N =', sp.factor(N4.det()))
N3 = N4[:3, :3]; say('     three places 1, 2, 3 only: char. polynomial of N N^T:', sp.factor((N3 * N3.T).charpoly(x_).as_expr()))
OUT['iv'] = dict(charpoly4=str(cp4), antisym=anti, det=str(sp.factor(N4.det())))
# the triangle reading: nu on pairs of 1,2,3; movers among 1,2,3; amounts on the doublet roots on 12, 13, 23
Lt = sorted([r for r in NU if places(r) in (('1', '2'), ('1', '3'), ('2', '3'))], key=lambda r: places(r)); Rt = sorted([m for m in MOV if set(places(m)) <= set('123')], key=lambda r: places(r))
Nt = build(Lt, Rt); say('     triangle: rows nu on', [ps(places(r)) for r in Lt], 'columns', [pstr(m) for m in Rt], ' N =', Nt.tolist())
say('     triangle: char. polynomial of N N^T:', sp.factor((Nt * Nt.T).charpoly(x_).as_expr()), '; at equal amounts:', sp.factor((Nt * Nt.T).subs({v: 1 for v in vs.values()}).charpoly(x_).as_expr()))
say('(v) of the ten, those whose signed meeting sum is zero with every mover with X:', sum(1 for a in NU if all(me[(ps(places(a)), pstr(m))][1] == 0 for m in MOV if 'X' in places(m))),
    '; with every one of the 20:', sum(1 for a in NU if all(me[(ps(places(a)), pstr(m))][1] == 0 for m in MOV)))

# =====================================================================================================
say('\n=== ITEM 4. The neutrino as a link: the two A4 ===')
def closure_pos(nodes):
    out = set()
    for i in range(len(nodes)):
        for j in range(i, len(nodes)):
            v = [0] * 8
            for k in nodes[i:j + 1]: v[k - 1] = 1
            out.add(tuple(v)); out.add(tuple(-x for x in v))
    return out
LONG = closure_pos([5, 6, 7, 8]); MOVS = set(MOV); GAUGE = set(r for r in ROOTS if cls(r) == 'gauge')
say('long arm\'s A4 (nodes 5..8): roots', len(LONG), '; of them movers:', len(LONG & MOVS), '; gauge-type:', len(LONG & GAUGE), '; kinds:', dict(Counter(TL[r].kind for r in LONG)))
say('simple roots in the tick\'s frame:', {i + 1: (TL[tuple(int(j == i) for j in range(8))].kind, pstr(tuple(int(j == i) for j in range(8)))) for i in range(8)}, ' theta:', TL[tuple(THETA)].kind, pstr(tuple(THETA)))
img = set(act(gN, m) for m in MOV)
perp = all(inner(r, tuple(int(j == i) for j in range(8))) == 0 for r in img for i in range(4))
A678t = set()
base = [tuple(int(j == i) for j in range(8)) for i in (5, 6, 7)] + [tuple(-x for x in THETA)]
say('through gN the movers are perpendicular to nodes 1, 2, 3, 4:', perp, '; alpha_6, alpha_7, alpha_8, -theta among the images:', [b in img for b in base],
    '; Gram of (6, 7, 8, -theta):', [[inner(a, b) for b in base] for a in base])
say('   so gN(places\' A4) = the A4 on nodes 6, 7, 8 and the affine node:', perp and all(b in img for b in base), '; the gauge A4 through gN contains nodes 1, 2, 3, 4:',
    all(tuple(int(j == i) for j in range(8)) in set(act(gN, r) for r in GAUGE) for i in range(4)))
say('   in the tick\'s frame: nodes perpendicular to all movers:', [i + 1 for i in range(8) if all(inner(m, tuple(int(j == i) for j in range(8))) == 0 for m in MOV)],
    '; products of each simple root with the movers (count nonzero):', {i + 1: sum(1 for m in MOV if inner(m, tuple(int(j == i) for j in range(8))) != 0) for i in range(8)})
# conjugacy: BFS over A4 subsystems from the long arm
REFL = [np.array(e8.S[k]) for k in range(9)]
def img_set(M, S): return frozenset(act(M, r) for r in S)
start = frozenset(LONG); target = frozenset(MOVS); gtarget = frozenset(GAUGE)
par = {start: None}; q = deque([start]); found = {}
while q and len(found) < 2:
    S = q.popleft()
    for k in range(9):
        T = img_set(REFL[k], S)
        if T not in par:
            par[T] = (S, k); q.append(T)
            if T == target: found['places'] = T
            if T == gtarget: found['gauge'] = T
def word_to(T):
    w = []
    while par[T] is not None: S, k = par[T]; w.append(k); T = S
    return w[::-1]
say('A4 subsystems reached from the long arm by the nine reflections (search stopped when both found):', len(par))
for nm in ('places', 'gauge'):
    if nm in found:
        w = word_to(found[nm]); say(f'   the long arm\'s A4 is carried onto the {nm}\' A4 by the reflections (first applied first)', w, 'length', len(w))
        OUT['word_long_to_' + nm] = w
# the tick on each
cyc = lambda M, S: sorted(Counter(len(o) for o in [set(act(np.linalg.matrix_power(M, t), r) for t in range(30)) for r in S]).items())
say('   the tick maps the movers to movers:', img_set(W, MOVS) == target, ' ring lengths', cyc(W, MOVS), '; maps the long arm\'s A4 to itself:', img_set(W, LONG) == start)
cA4 = e8.word([5, 6, 7, 8])
say('   the long arm\'s own turn c_A4 = s5 s6 s7 s8: order', e8.matrix_order(cA4), '; on the movers: maps them to themselves:', img_set(cA4, MOVS) == target)
hub = (0, 0, 0, 1, 0, 0, 0, 0)
say('the hub\'s root alpha_4:', TL[hub].kind, pstr(hub), 'older (through gN):', OLD[hub].kind, OLD[hub].generation, '; dots', sym(DOTS[hub]), 'f', tick.day_sum(hub))
say('   products with the 20 movers:', dict(Counter(inner(hub, m) for m in MOV)), '; alpha_4 + mover is a root for', sorted((pstr(m), TL[add(hub, m)].kind, pstr(add(hub, m))) for m in MOV if inner(hub, m) == -1))
say('   alpha_4 - mover is a root for', sorted((pstr(m), pstr(sub(hub, m))) for m in MOV if inner(hub, m) == 1))
say('   movers as sums of simple roots: coefficient on node 4 (the hub) for each mover:', dict(Counter(m[3] for m in MOV)), '; movers with coefficient 0 on the hub:', sorted(pstr(m) for m in MOV if m[3] == 0))
say('   mover coordinates:', {pstr(m): m for m in simple})
s4 = REFL[4]; s0 = REFL[0]
for nm, M in (('s4', s4), ('s0', s0), ('s4 then s0', s0 @ s4), ('s0 then s4', s4 @ s0)):
    T = img_set(M, LONG); say(f'   {nm} applied to the long arm\'s A4: movers among the images:', len(T & target))

# =====================================================================================================
say('\n=== ITEM 5. Mixing (candidates named in the notes before evaluating) ===')
w3 = sp.exp(2 * sp.pi * sp.I / 3)
F = sp.Matrix(3, 3, lambda i, j: w3 ** (i * j)) / sp.sqrt(3)
say('M1 the turn of three\'s modes against the places: |U|^2 =', [[sp.simplify(sp.Abs(F[i, j]) ** 2) for j in range(3)] for i in range(3)], ': sin^2 = 1/2, 1/2, 1/3 in the standard parametrisation')
x, y = sp.symbols('x y', positive=True)
K = sp.Matrix([[0, y, x], [y, 0, x], [x, x, 0]])       # basis: pairs {1,2}, {2,3}, {1,3}; x: joined by a mover between ring-neighbours, y: by the mover between 1 and 3
say('M2/M3 basis nu{1,2}, nu{2,3}, nu{1,3} (triangle); joins by movers: {1,2}-{2,3} by 1<>3 (not neighbours: y); the other two by neighbours (x). K =', K.tolist())
say('   eigenvalues at x = y:', sp.Matrix(K.subs(y, x)).eigenvals(), ' vectors:', [(ev, [list(v) for v in vecs]) for ev, mult, vecs in K.subs({x: 1, y: 1}).eigenvects()])
say('   general: eigenvalues', {sp.simplify(k): v for k, v in K.eigenvals().items()}, '; odd vector (1, -1, 0): K v =', list(K * sp.Matrix([1, -1, 0])))
# weights from the meeting shares
def share(p, m): c = me[(ps(p), m)][0]; return Fr(c[0] + c[2], 30)
xw = share(('1', '2'), '2>3') * share(('1', '3'), '2>3'); yw = share(('1', '2'), '1>3') * share(('2', '3'), '1>3')
say('   weights from unsigned meeting shares (pair with the joining mover, both ends multiplied): x =', xw, ' y =', yw, ' x/y =', xw / yw)
def angles(Kn):
    ev = Kn.eigenvects(); cols = []
    for val, mult, vecs in ev:
        for v in vecs: cols.append((sp.nsimplify(val), (v / v.norm()).applyfunc(sp.simplify)))
    return cols
for nm, sub_ in (('x = y', {x: 1, y: 1}), ('meeting shares', {x: xw, y: yw})):
    Kn = K.subs(sub_); cols = angles(sp.Matrix(Kn))
    say(f'   {nm}: eigenvalue, |components|^2 on ({{1,2}}, {{2,3}}, {{1,3}}):', [(str(v), [str(sp.simplify(c ** 2)) for c in vec], [round(float(c ** 2), 4) for c in vec]) for v, vec in cols])
th = sp.atan(2 * sp.sqrt(2) * (xw / yw)) / 2
say('   M3: even plane angle: tan 2 theta = 2 sqrt2 x/y: theta =', float(th * 180 / sp.pi), 'degrees at the meeting shares; at x = y:', float(sp.atan(2 * sp.sqrt(2)) / 2 * 180 / sp.pi), '(tribimaximal: sin^2 = 1/3: 35.26)')
say('   read with {1,3} as the row holding the zero (the electron\'s) and the odd vector as the third column: sin^2 theta_13 = 0, sin^2 theta_23 = 1/2, sin^2 theta_12 = sin^2 theta =', float(sp.sin(th) ** 2), '(GUIDE, from memory: 0.022, 0.55, 0.31)')
# star at X
Ks = sp.Matrix([[0, x, y], [x, 0, x], [y, x, 0]])
xs1 = share(('1', 'X'), '1>2') * share(('2', 'X'), '1>2'); xs2 = share(('2', 'X'), '2>3') * share(('3', 'X'), '2>3'); ys = share(('1', 'X'), '1>3') * share(('3', 'X'), '1>3')
say('   star at X (nu{1,X}, nu{2,X}, nu{3,X}): joins by movers 1<>2, 2<>3 (neighbours), 1<>3; weights from meeting shares:', xs1, xs2, ys)
Kst = sp.Matrix([[0, xs1, ys], [xs1, 0, xs2], [ys, xs2, 0]])
say('   star: eigen:', [(str(v), [round(float(c ** 2), 4) for c in vec]) for v, vec in angles(Kst)])
OUT['mixing'] = dict(x=str(xw), y=str(yw), theta_deg=float(th * 180 / sp.pi))

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
