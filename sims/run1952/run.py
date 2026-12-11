"""Run 1952: the Higgs blinks. Dots of the Higgs-type roots against the meetings of the pairs they join.
Counted side exact (integers, Fractions; sympy for exact singular values). Uses src/python/physics/ and run 1937's gN. Writes only into this folder."""
import sys, os, json, itertools, math, cmath
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, act, neg, inner, THETA

OUT = {}; LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s)

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}          # older name of a tick-frame root
W = tick.tick_matrix()
WP = [np.linalg.matrix_power(W, t) for t in range(30)]
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
DOTS = {r: tuple(inner(x, THETA) for x in ORB[r]) for r in ROOTS}
assert all(DOTS[r] == tuple(tick.bits(r)) for r in ROOTS)
def meet(a, b):
    return tuple(inner(x, b) for x in ORB[a])
PLACE = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PLACE[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PLACE[i] for i in tl[1]))
    if tl[0] == 'r': return (PLACE[tl[1]] + '>' + PLACE[tl[2]],)
    return (str(tl),)
def pl(r): return '{' + ','.join(places(r)) + '}'
def gen(r):
    g = OLD[r].generation
    return None if g is None else abs(g)
def comp(seq, m):      # (1/30) sum_t x_t e^(-2 pi i m t/30)
    return sum(x * cmath.exp(-2j * math.pi * m * t / 30) for t, x in enumerate(seq)) / 30
def ringlen(r):
    for n in range(1, 31):
        if ORB[r][n % 30] == r: return n

# check the place map against the older copies: e^c at place k is copy k
chk = sorted((places(r)[0], OLD[r].kind, OLD[r].generation) for r in ROOTS if TL[r].kind == 'e^c')
say('e^c: place, older kind, copy:', chk)
say('tick on places:', {places(r)[0]: places(act(W, r))[0] for r in ROOTS if TL[r].kind == 'e^c'})

# ================= ITEM 1: the Higgs-type roots ==================================================
say('\n=== ITEM 1. Higgs-type roots (colourless, weak doublet, |Y| = 1/2) ===')
H40 = [r for r in ROOTS if TL[r].kind in ('L', 'Lbar')]
say('tick frame: count', len(H40), ' by kind and charge:', dict(Counter((TL[r].kind, str(TL[r].charge)) for r in H40)))
say('older names:', dict(Counter(OLD[r].kind for r in H40)))
say('older Higgs_10_6 among all 240:', sum(1 for r in ROOTS if OLD[r].kind == 'Higgs_10_6'), ' all of them in H40:',
    all(TL[r].kind in ('L', 'Lbar') for r in ROOTS if OLD[r].kind == 'Higgs_10_6'))
say('per pair of places: number of Higgs-type roots:', dict(Counter(pl(r) for r in H40)))
say('pairs holding older Higgs_10_6:', sorted(set(pl(r) for r in H40 if OLD[r].kind == 'Higgs_10_6')))
say('classes of counts:', dict(Counter(tick.counts(r) for r in H40)), ' ring lengths:', dict(Counter(ringlen(r) for r in H40)),
    ' day sums:', dict(Counter(tick.day_sum(r) for r in H40)))
# rings of ten
seen = set(); rings = []
for r in H40:
    if r in seen: continue
    ring = [ORB[r][t] for t in range(10)]; seen.update(ring); rings.append(ring)
say('rings of the tick among the 40:', len(rings), 'lengths', [len(set(x)) for x in rings])
for i, ring in enumerate(rings):
    say(f'  ring {i}:', ' '.join(f"{TL[x].kind}{pl(x)}q{TL[x].charge}" for x in ring),
        '| older:', dict(Counter(OLD[x].kind for x in ring)))
adj = lambda p: (ord(p[0]) if 0 else 0)
IDX = {'1': 0, '2': 1, '3': 2, '4': 3, 'X': 4}
def adjacent(pp): d = (IDX[pp[0]] - IDX[pp[1]]) % 5; return d in (1, 4)
H_table = []
GOLD = {'(1+sqrt5)/5': (1 + 5 ** .5) / 5, '(sqrt5-1)/5': (5 ** .5 - 1) / 5}
def nameamp(x):
    for k, v in GOLD.items():
        if abs(x - v) < 1e-12: return k
    return f'{x:.6f}'
for r in H40:
    d = DOTS[r]; c2 = comp(d, 15); c3 = comp(d, 10); c51 = comp(d, 6); c52 = comp(d, 12)
    row = dict(root=list(r), kind=TL[r].kind, charge=str(TL[r].charge), T3=str(TL[r].T3), Y=str(TL[r].Y), places=pl(r), adjacent=adjacent(places(r)),
               older=OLD[r].kind, older_copy=OLD[r].generation, dots=list(d), counts=list(tick.counts(r)), f=tick.day_sum(r), ring=ringlen(r),
               steady=str(Fr(tick.day_sum(r), 30)), a2=round(c2.real, 12), a3=round(abs(c3) * 2, 12),
               a51=nameamp(2 * abs(c51)), a52=nameamp(2 * abs(c52)),
               ph51_twentieths=round(cmath.phase(c51) / (2 * math.pi) * 20, 6) % 20, ph52_twentieths=round(cmath.phase(c52) / (2 * math.pi) * 20, 6) % 20)
    H_table.append(row)
say('components: steady', dict(Counter(x['steady'] for x in H_table)), ' ring two a2', dict(Counter(x['a2'] for x in H_table)),
    ' ring three', dict(Counter(x['a3'] for x in H_table)), ' fives', dict(Counter((x['a51'], x['a52']) for x in H_table)))
say('neutral Higgs-type roots (charge 0 at t = 0):', sum(1 for r in H40 if TL[r].charge == 0),
    ' of them older Higgs_10_6:', sum(1 for r in H40 if TL[r].charge == 0 and OLD[r].kind == 'Higgs_10_6'))
say('kind places charge older | dots | phase ring five k=1, k=2 (twentieths of a turn)')
for x in sorted(H_table, key=lambda x: (x['kind'], x['charge'], x['places'])):
    say(f"  {x['kind']:4s} {x['places']:6s} q={x['charge']:>2s} {x['older']:11s} adj={int(x['adjacent'])} |", ''.join('+' if v > 0 else '-' if v < 0 else '.' for v in x['dots']),
        f"| {x['ph51_twentieths']:5.2f} {x['ph52_twentieths']:5.2f}")
# does the phase on the ring of five tell the pair of places?
ph = defaultdict(set)
for x in H_table: ph[(x['kind'], x['charge'], x['ph51_twentieths'], x['ph52_twentieths'])].add(x['places'])
say('phase pair (k=1, k=2) -> pair of places is a function:', all(len(v) == 1 for v in ph.values()), ' distinct phase pairs per kind and charge:',
    dict(Counter((k[0], k[1]) for k in ph)))
OUT['higgs_roots'] = H_table
OUT['higgs_counts'] = dict(tick_frame=len(H40), older_Higgs_10_6=sum(1 for r in H40 if OLD[r].kind == 'Higgs_10_6'),
                           neutral_tick_frame=sum(1 for r in H40 if TL[r].charge == 0),
                           neutral_older=sum(1 for r in H40 if TL[r].charge == 0 and OLD[r].kind == 'Higgs_10_6'), rings_of_ten=len(rings))

# ================= ITEM 2: joins ====================================================================
say('\n=== ITEM 2. joins a + b + h = 0 ===')
KIN = {'e': (lambda r: TL[r].kind == 'L' and TL[r].charge == -1, lambda r: TL[r].kind == 'e^c'),
       'nu': (lambda r: TL[r].kind == 'L' and TL[r].charge == 0, lambda r: TL[r].kind == 'nu^c/singlet'),
       'd': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3), lambda r: TL[r].kind == 'd^c'),
       'u': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3), lambda r: TL[r].kind == 'u^c')}
def S_of(a, b, h):
    l, r, hh = DOTS[a], DOTS[b], DOTS[h]; M = meet(a, b)
    assert all(l[t] + r[t] + hh[t] == 0 for t in range(30)) and M[0] == -1
    S1m = sum(1 for t in range(30) if hh[t] and M[t] == -1); S1p = sum(1 for t in range(30) if hh[t] and M[t] == 1)
    S1x = sum(1 for t in range(30) if hh[t] and abs(M[t]) == 2)
    S2 = sum(hh[t] * M[t] for t in range(30)); S2p = sum(abs(hh[t]) * M[t] for t in range(30))
    S3 = sum(1 for t in range(30) if l[t] and r[t] and hh[t]); S4 = sum(l[t] * r[t] * hh[t] for t in range(30))
    S5 = []
    for k in (1, 2):
        ch, cm = comp(hh, 6 * k), comp(M, 6 * k)
        S5.append(None if abs(ch) < 1e-12 or abs(cm) < 1e-12 else round((cmath.phase(ch) - cmath.phase(cm)) / (2 * math.pi) * 20, 6) % 20)
    # closed form of S2 by rings
    parts = {m: 30 * (comp(hh, m) * comp(M, m).conjugate()).real for m in range(30)}
    steady = parts[0]; r2 = parts[15]; r3 = parts[10] + parts[20]; r5 = parts[6] + parts[12] + parts[18] + parts[24]
    rest = sum(parts.values()) - steady - r2 - r3 - r5
    assert abs(sum(parts.values()) - S2) < 1e-9
    fa, fb, fh = tick.day_sum(a), tick.day_sum(b), tick.day_sum(h)
    assert abs(steady - fa * fb * fh / 30) < 1e-9
    return dict(S1=S1m + S1p + S1x, S1m=S1m, S1p=S1p, S2=S2, S2p=S2p, S3=S3, S4=S4, S5_1=S5[0], S5_2=S5[1],
                steady=str(Fr(fa * fb * fh, 30)), ring2=round(r2, 9), ring3=round(r3, 9), ring5=round(r5, 9), rest=round(rest, 9),
                M=''.join('-' if v == -1 else '+' if v == 1 else '.' if v == 0 else str(v) for v in M), nM=(sum(1 for v in M if v < 0), sum(1 for v in M if v == 0), sum(1 for v in M if v > 0)),
                h_dots=sum(1 for v in hh if v))
JO = {}
for kind, (isL, isR) in KIN.items():
    Ls = [r for r in ROOTS if isL(r)]; Rs = [r for r in ROOTS if isR(r)]
    joins = []; other = Counter()
    for a in Ls:
        for b in Rs:
            s = tuple(-(x + y) for x, y in zip(a, b))
            if s in INDEX:
                if TL[s].kind in ('L', 'Lbar'): joins.append((a, b, s))
                else: other[TL[s].kind] += 1
    JO[kind] = joins
    say(f'\n{kind}: left roots {len(Ls)}, right roots {len(Rs)}, pairs {len(Ls) * len(Rs)}, joins with a Higgs-type root {len(joins)}; sums that are roots of another kind: {dict(other)}')
    say('  joiner: kind, charge:', dict(Counter((TL[h].kind, str(TL[h].charge)) for _, _, h in joins)), ' older:', dict(Counter(OLD[h].kind for _, _, h in joins)))
    # rule in places
    rule = Counter()
    for a, b, h in joins:
        pa, pb, ph_ = set(places(a)), set(places(b)), set(places(h))
        rule[(len(pa), len(pb), 'L,R disjoint' if not (pa & pb) else 'L,R overlap', 'h=union' if ph_ == (pa | pb) else 'h=complement of union' if ph_ == set('1234X') - (pa | pb) else 'h other')] += 1
    say('  rule in places (sizes of L, R place sets; relation):', dict(rule) if kind != 'nu' else 'see table')
    # generation matrix: which entries exist
    ex = defaultdict(list)
    for a, b, h in joins:
        ex[(gen(a), gen(b))].append((a, b, h))
    mat = [[len(ex.get((j, k), [])) for k in (1, 2, 3, 4)] for j in (1, 2, 3, 4)]
    say('  number of joins by (generation of left j = row, generation of right k = column), 1..4:', mat)
    say('  joins with a member without a generation (place X or a pair inside 1..4):', sum(len(v) for kk, v in ex.items() if None in kk), 'of', len(joins))
    say('  (left places; right places) -> joiner places, older name of joiner [generation entries only]:')
    tab = defaultdict(set)
    for (j, k), v in ex.items():
        if j is None or k is None: continue
        for a, b, h in v: tab[(j, k)].add((pl(a), pl(b), pl(h), OLD[h].kind, TL[h].kind))
    for jk in sorted(tab): say('    ', jk, sorted(tab[jk]))
    OUT[f'joins_{kind}'] = dict(count=len(joins), exists_matrix=mat, table={str(k): sorted(map(list, v)) for k, v in tab.items()})
allh = set(h for k in JO for _, _, h in JO[k])
allh_gen = set(h for k in JO for a, b, h in JO[k] if gen(a) and gen(b))
say('\ndistinct joining roots over all kinds:', len(allh), ' with both members of a generation 1..4:', len(allh_gen), ' older names:', dict(Counter(OLD[h].kind for h in allh_gen)),
    ' all neutral:', all(TL[h].charge == 0 for h in allh))
for kind in JO:
    hs = set(h for a, b, h in JO[kind] if gen(a) and gen(b))
    say(f'  {kind}: distinct joiners between generations: {len(hs)}; kinds {dict(Counter(TL[h].kind for h in hs))}; older {dict(Counter(OLD[h].kind for h in hs))}')
OUT['joining_roots'] = dict(all=len(allh), between_generations=len(allh_gen))

# ================= ITEM 3: blinking in step ==========================================================
say('\n=== ITEM 3. blinking in step: values per join ===')
DEFS = ['S1', 'S1m', 'S1p', 'S2', 'S2p', 'S3', 'S4', 'S5_1', 'S5_2']
MATS = {}; FULL = {}
for kind, joins in JO.items():
    vals = defaultdict(lambda: defaultdict(set)); fullv = defaultdict(lambda: defaultdict(set)); seqs = defaultdict(set); parts = defaultdict(set)
    for a, b, h in joins:
        s = S_of(a, b, h)
        key = (gen(a), gen(b)); fkey = (pl(a), pl(b))
        for d in DEFS:
            fullv[d][fkey].add(s[d])
            if None not in key: vals[d][key].add(s[d])
        seqs[fkey].add((s['M'], s['nM'], s['h_dots'])); parts[fkey].add((s['steady'], s['ring2'], s['ring3'], s['ring5'], s['rest']))
    say(f'\n--- {kind} ---')
    say('  meeting counts (M=-1, 0, +1) over all joins:', dict(Counter(x[1] for v in seqs.values() for x in v)), ' dots of h a day:', set(x[2] for v in seqs.values() for x in v))
    say('  S2 by rings (steady, ring two, ring three, ring five, rest) distinct:', sorted(set(x for v in parts.values() for x in v)))
    MATS[kind] = {}
    for d in DEFS:
        single = all(len(v) == 1 for v in vals[d].values())
        M4 = [[(sorted(vals[d][(j, k)], key=str)[0] if len(vals[d].get((j, k), ())) == 1 else (None if (j, k) not in vals[d] else sorted(vals[d][(j, k)], key=str))) for k in (1, 2, 3, 4)] for j in (1, 2, 3, 4)]
        MATS[kind][d] = M4
        say(f'  {d:5s} one value per entry: {single}; values over all generation entries: {dict(Counter(str(x) for v in vals[d].values() for x in v))}')
        say('        4 x 4 (row = generation of left, column = generation of right):', M4)
    FULL[kind] = {d: {str(k): sorted(v, key=str) for k, v in fullv[d].items()} for d in DEFS}
    say('  on all places: (left places, right places) -> S1, S1-, S1+, S2, S2\', S5_1, S5_2, meeting sequence')
    for fk in sorted(fullv['S2']):
        say('    ', fk[0], fk[1], [sorted(fullv[d][fk], key=str) for d in ('S1', 'S1m', 'S1p', 'S2', 'S2p', 'S5_1', 'S5_2')], sorted(x[0] for x in seqs[fk])[0] if kind != 'nu' else '')
OUT['matrices_4x4'] = MATS; OUT['full_place_values'] = FULL

# ================= ITEM 4: structure of the matrices =================================================
say('\n=== ITEM 4. structure, singular values (exact), eigenvalues ===')
def num(M): return [[0 if (x is None or isinstance(x, list)) else x for x in row] for row in M]
def svals_exact(M):
    """Singular values: exact where the characteristic polynomial of M M^T factors into pieces of degree <= 2; else digits."""
    A = sp.Matrix(M); G = A * A.T
    lam = sp.symbols('x'); cp = sp.factor(G.charpoly(lam).as_expr())
    out = []
    for fac, mult in sp.factor_list(G.charpoly(lam).as_expr())[1]:
        pf = sp.Poly(fac, lam)
        if pf.degree() <= 2:
            for v, m in sp.roots(pf).items(): out += [sp.sqrt(sp.radsimp(v))] * (m * mult)
        else:
            for v in pf.nroots(n=12): out += [sp.Float(math.sqrt(max(0.0, float(sp.re(v)))), 8)] * mult
    out = sorted(out, key=lambda z: -float(sp.re(sp.N(z))))
    return out, cp
STRUCT = {}
for kind in JO:
    STRUCT[kind] = {}
    for d in ('S1', 'S1m', 'S2', 'S2p'):
        M4 = num(MATS[kind][d]); A = np.array(M4, dtype=float)
        sv4, cp4 = svals_exact(M4); M3 = [row[:3] for row in M4[:3]]; sv3, cp3 = svals_exact(M3)
        sym = M4 == [list(x) for x in zip(*M4)]; anti = M4 == [[-v for v in x] for x in zip(*M4)]
        circ3 = all(M3[j][k] == M3[(j + 1) % 3][(k + 1) % 3] for j in range(3) for k in range(3))
        ev4 = sorted(np.linalg.eigvals(A), key=lambda z: -abs(z)); ev3 = sorted(np.linalg.eigvals(np.array(M3, dtype=float)), key=lambda z: -abs(z))
        f4 = [float(x) for x in sv4]; f3 = [float(x) for x in sv3]
        nz4 = [x for x in f4 if x > 1e-9]; nz3 = [x for x in f3 if x > 1e-9]
        say(f'\n{kind} {d}: 4 x 4 = {M4}  symmetric {sym}, antisymmetric {anti}, rank {len(nz4)}')
        say('   singular values (4 generations):', [str(x) for x in sv4], '=', [round(x, 5) for x in f4], ' largest/smallest non-zero:', round(nz4[0] / nz4[-1], 4) if nz4 else None)
        say('   char. polynomial of M M^T:', cp4)
        say('   eigenvalues (4):', [complex(round(z.real, 5), round(z.imag, 5)) for z in ev4])
        say(f'   three generations 1, 2, 3 = {M3}: circulant under the turn of three {circ3}; rank {len(nz3)}; singular values', [str(x) for x in sv3], '=', [round(x, 5) for x in f3],
            ' ratio:', round(nz3[0] / nz3[-1], 4) if nz3 else None, ' eigenvalues:', [complex(round(z.real, 5), round(z.imag, 5)) for z in ev3])
        STRUCT[kind][d] = dict(M4=M4, sv4=[str(x) for x in sv4], sv4_float=f4, rank4=len(nz4), symmetric=sym, antisymmetric=anti, M3=M3, sv3=[str(x) for x in sv3], sv3_float=f3, rank3=len(nz3),
                               circulant3=circ3, charpoly4=str(cp4), eig4=[[z.real, z.imag] for z in ev4], eig3=[[z.real, z.imag] for z in ev3])
# the u matrix on all five places: circulant?
say('\nall five places:')
P5 = ['1', '2', '3', '4', 'X']
FIVE = {}
for d in ('S1', 'S1m', 'S2', 'S2p'):
    fv = FULL['u'][d]
    M5 = [[(fv.get(str(('{' + p + '}', '{' + q + '}')), [0])) for q in P5] for p in P5]
    single = all(len(x) == 1 for row in M5 for x in row); M5n = [[x[0] for x in row] for row in M5]
    circ = all(M5n[p][q] == M5n[(p + 1) % 5][(q + 1) % 5] for p in range(5) for q in range(5))
    c = M5n[0]
    lam = [sum(c[dd] * sp.exp(2 * sp.pi * sp.I * dd * k / 5) for dd in range(5)) for k in range(5)]
    lam = [sp.nsimplify(sp.simplify(sp.expand_complex(x)), [sp.sqrt(5)]) for x in lam]
    sv5, cp5 = svals_exact(M5n)
    say(f' u {d}: one value per entry {single}; 5 x 5 = {M5n}; circulant {circ}; first row c_d = {c}; symmetric {M5n == [list(x) for x in zip(*M5n)]}')
    say('    eigenvalues sum_d c_d zeta^(d k), k = 0..4:', [str(x) for x in lam], ' singular values:', [str(x) for x in sv5], [round(float(x), 5) for x in sv5])
    FIVE[f'u_{d}'] = dict(M5=M5n, circulant=circ, eig=[str(x) for x in lam], sv=[str(x) for x in sv5])
PAIRS = ['{' + ','.join(sorted([a, b])) + '}' for a, b in itertools.combinations(P5, 2)]
for kind, rows, cols, lr in (('e', PAIRS, ['{' + p + '}' for p in P5], True), ('d', ['{' + p + '}' for p in P5], PAIRS, True)):
    for d in ('S1', 'S1m', 'S2', 'S2p'):
        fv = FULL[kind][d]
        Mf = [[fv.get(str((r_, c_)), [0]) for c_ in cols] for r_ in rows]
        single = all(len(x) == 1 for row in Mf for x in row); Mn = [[x[0] for x in row] for row in Mf]
        sv, cp = svals_exact(Mn if len(Mn) <= len(Mn[0]) else [list(x) for x in zip(*Mn)])
        # shift equivariance
        sh = lambda s: '{' + ','.join(sorted(P5[(IDX[x] + 1) % 5] for x in s.strip('{}').split(','))) + '}'
        eq = all(fv.get(str((r_, c_)), [0]) == fv.get(str((sh(r_), sh(c_))), [0]) for r_ in rows for c_ in cols)
        say(f' {kind} {d}: {len(rows)} x {len(cols)}; one value per entry {single}; unchanged under the shift of all places {eq}; non-zero entries {sum(1 for row in Mn for x in row if x)};')
        say('    singular values:', [str(x) for x in sv], [round(float(x), 5) for x in sv])
        say('    char. polynomial:', cp)
        FIVE[f'{kind}_{d}'] = dict(M=Mn, rows=rows, cols=cols, sv=[str(x) for x in sv], shift_invariant=eq)
OUT['structure'] = STRUCT; OUT['five_places'] = FIVE
# the form on five places analogous to Koide's
say('\nKoide-like form on five places: a Hermitian circulant has lambda_k = c0 (1 + A1 cos(2 pi k/5 + d1) + A2 cos(4 pi k/5 + d2)), k = 0..4;')
say('  sum lambda = 5 c0, sum lambda^2 = 5 c0^2 (1 + (A1^2 + A2^2)/2): Q5 = sum lambda^2/(sum lambda)^2 = (1 + (A1^2 + A2^2)/2)/5; on three places Q = (1 + A^2/2)/3 (2/3 at A = sqrt2).')

# ================= ITEM 5: guide comparison ==========================================================
say('\n=== ITEM 5. guide comparison (measured values from the cache sims/run1926/pdg; GUIDES) ===')
def pdg(node, want):
    d = json.load(open(os.path.join(ROOT, 'sims/run1926/pdg', node + '.json')))
    for p in d['summaries']['properties']:
        if p['pdgid'] == want:
            v = p['pdg_values'][0]; return v['value'], v.get('unit_text') or v.get('unit') or '', p['description']
    raise KeyError(want)
MEAS = {}
for name, node, want in (('e', 'S003', 'S003M'), ('mu', 'S004', 'S004M'), ('tau', 'S035', 'S035M'), ('d', 'Q001', 'Q001M'), ('u', 'Q002', 'Q002M'), ('s', 'Q003', 'Q003M'),
                         ('c', 'Q004', 'Q004M'), ('b', 'Q005', 'Q005M'), ('t', 'Q007', 'Q007TP')):
    try:
        v, u, desc = pdg(node, want)
    except KeyError:
        d = json.load(open(os.path.join(ROOT, 'sims/run1926/pdg', node + '.json'))); say('  ids in', node, [p['pdgid'] for p in d['summaries']['properties']]); raise
    mev = v * (1000 if 'GeV' in str(u) else 1)
    MEAS[name] = mev; say(f'  {name}: {v} {u} ({desc}) -> {mev} MeV')
TRI = {'e': ('e', 'mu', 'tau'), 'd': ('d', 's', 'b'), 'u': ('u', 'c', 't')}
GUIDE = {}
for kind, (a, b, c) in TRI.items():
    r21, r31 = MEAS[b] / MEAS[a], MEAS[c] / MEAS[a]
    say(f'\n{kind}: measured 1 : {r21:.2f} : {r31:.1f}  (log10 of heaviest/lightest {math.log10(r31):.2f})')
    for d in ('S1', 'S1m', 'S2', 'S2p'):
        for n, key in ((4, 'sv4_float'), (3, 'sv3_float')):
            sv = STRUCT[kind][d][key]; nz = [x for x in sv if x > 1e-9]
            if not nz: say(f'   {d} ({n} generations): all zero'); continue
            ratio = nz[0] / nz[-1]; zeros = len(sv) - len(nz)
            mis = math.log10(r31) - math.log10(ratio); mis2 = math.log10(r31) - 2 * math.log10(ratio)
            say(f'   {d} ({n} generations): singular values {[round(x, 4) for x in sv]}; largest/smallest non-zero {ratio:.4f} (squared {ratio ** 2:.4f}); zeros {zeros}; '
                f'misfit in orders of magnitude {mis:.2f} (with squares {mis2:.2f})')
            GUIDE[f'{kind}_{d}_{n}'] = dict(ratio=ratio, zeros=zeros, misfit_orders=mis, misfit_orders_squares=mis2)
OUT['measured_MeV'] = MEAS; OUT['guide'] = GUIDE
say('\nany definition with a ratio beyond ten:', {k: round(v['ratio'], 3) for k, v in GUIDE.items() if v['ratio'] > 10} or 'none')

# ================= ITEM 6: mixing =====================================================================
say('\n=== ITEM 6. mixing: mismatch of the turns that diagonalise the up-type and down-type matrices ===')
MIX = {}
for d in ('S2', 'S1', 'S1m', 'S2p'):
    for n in (3, 4):
        Mu = np.array(num(MATS['u'][d]), dtype=float)[:n, :n]; Md = np.array(num(MATS['d'][d]), dtype=float)[:n, :n]
        wu, Uu = np.linalg.eigh(Mu @ Mu.T); wd, Ud = np.linalg.eigh(Md @ Md.T)
        V = Uu.T @ Ud
        degu = any(abs(wu[i] - wu[i + 1]) < 1e-9 for i in range(n - 1)); degd = any(abs(wd[i] - wd[i + 1]) < 1e-9 for i in range(n - 1))
        comm = np.abs((Mu @ Mu.T) @ (Md @ Md.T) - (Md @ Md.T) @ (Mu @ Mu.T)).max()
        isperm = bool(np.allclose(np.sort(np.abs(V), axis=1)[:, :-1], 0, atol=1e-9))
        say(f'\n{d}, {n} generations: masses^2 up {np.round(wu, 4).tolist()} (degenerate {degu}); down {np.round(wd, 4).tolist()} (degenerate {degd}); '
            f'[M_u M_u^T, M_d M_d^T] max entry {comm:.4g}; |V| a permutation: {isperm}')
        say('   |V| (rows: up-type by rising mass; columns: down-type by rising mass):')
        for row in np.abs(V): say('     ', np.round(row, 4).tolist())
        ang = None
        if n == 3 and not degu and not degd:
            s13 = abs(V[0, 2]); t13 = math.asin(min(1, s13)); c13 = math.cos(t13)
            t12 = math.atan2(abs(V[0, 1]), abs(V[0, 0])); t23 = math.atan2(abs(V[1, 2]), abs(V[2, 2]))
            ang = [math.degrees(t12), math.degrees(t23), math.degrees(t13)]
            say('   angles theta12, theta23, theta13 (degrees):', [round(x, 3) for x in ang], ' measured (from memory): 13.0, 2.4, 0.2')
        MIX[f'{d}_{n}'] = dict(absV=np.abs(V).tolist(), degenerate_up=degu, degenerate_down=degd, commutator=float(comm), permutation=isperm, angles=ang)
OUT['mixing'] = MIX

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
