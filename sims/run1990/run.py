"""Run 1990: frames above twelve. The construction of a body at E12 (day sums of a root under the turn of a chain,
laid on null links) repeated with the longer chains: k = 4, 5, 6, 7, 8, 9 day sums.  Exact.  src/python/physics/ read-only.
Frame: f_i(a) = f(C_k^i a) = <a, C_k^-i b>, the older day vector b = (3,6,8,15,10,6,3,1) (physics.tick, standard order)
and the chain's turn C_k in E8's own coordinates.  Labels: older (physics.labels.old_label) and the tick's own
(physics.labels.tick_frame_label) are used only to NAME roots; every frame is the same vector in both."""
import sys; sys.dont_write_bytecode = True
import json, os
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from itertools import combinations
import physics.tick as Tk, physics.labels as Lb, physics.spacetime as St
from physics.e8 import ROOTS, inner, CARTAN, S, THETA, I8, word
P = lambda *a, **kw: print(*a, flush=True, **kw)
R = [tuple(int(x) for x in r) for r in ROOTS]; RA = np.array(R, dtype=np.int64); NR = len(R); RIDX = {r: i for i, r in enumerate(R)}
Cm = CARTAN.astype(np.int64); RC = RA @ Cm                      # <a, v> = RC @ v
b = np.array(Tk.day_vector(), dtype=np.int64)
inv = lambda M: np.rint(np.linalg.inv(M)).astype(np.int64)
pw = np.linalg.matrix_power
neg = lambda v: tuple(-x for x in v); add = lambda *vs: tuple(map(sum, zip(*vs)))
def order(M, cap=400):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None
def sr(n): return I8[n - 1].copy() if n else -np.array(THETA, dtype=np.int64)     # simple root of node n; node 0: -theta
old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
matter = [tuple(r) for r in Lb.matter_roots()]; mset = set(matter)
gN = np.array(json.load(open('sims/run1937/results.json'))['gN_matrix'], dtype=np.int64); gNi = inv(gN)

CHAINS = [('k4', (7, 8, 0)), ('k5', (6, 7, 8, 0)), ('k6', (5, 6, 7, 8, 0)), ('k7', (4, 5, 6, 7, 8, 0)),
          ('k8a', (3, 4, 5, 6, 7, 8, 0)), ('k8b', (2, 4, 5, 6, 7, 8, 0)), ('k8c', (1, 3, 4, 5, 6, 7, 8)),
          ('k9', (1, 3, 4, 5, 6, 7, 8, 0))]
P('Run 1990. b =', tuple(b), ' <b,b> =', inner(b, b))
P('day sums of b on the nine simple roots (node: f): ', {n: inner(sr(n), b) for n in (1, 2, 3, 4, 5, 6, 7, 8, 0)}, ' (node 0 is -theta)')

# older five chi, tick chi, the tick's own fives
o5 = [np.array(x, dtype=np.int64) for x in (I8[4], I8[4] + I8[5], I8[4] + I8[5] + I8[6], I8[4] + I8[5] + I8[6] + I8[7],
                                           I8[4] + I8[5] + I8[6] + I8[7] - np.array(THETA))]
ONM = ['X', '1', '2', '3', '4']
chi_t = [gNi @ x for x in o5]
CS = [np.array(c, dtype=np.int64) for c in Lb.CS5]; CB = [np.array(c, dtype=np.int64) for c in Lb.CSB5]
def perm_of(C, vs):
    out = []
    for x in vs:
        im = C @ x; out.append(next((j for j, c in enumerate(vs) if (c == im).all()), None))
    return out
def places(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    if l is None: return None
    if l[0] == '1': return frozenset([l[1]])
    if l[0] == '2': return frozenset(l[1])
    return None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
pn = lambda p: '-' if p is None else ''.join(PN[i] for i in sorted(p))

# functionals of the older labels as row vectors on simple-root coordinates
rowY = np.array([Fr(0)] * 8); rowY[4] = Fr(1); rowY[3] = Fr(-5, 6)
rowT3 = np.array([Fr(int(x), 2) for x in Cm[1]]); rowp1 = np.array([Fr(int(x)) for x in Cm[0]]); rowp3 = np.array([Fr(int(x)) for x in Cm[2]])
def BLk(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    base = {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(k)
    return None if base is None else s * base
cols = sp.symbols('x1:9')
Bm = sp.Matrix([[sp.Integer(x) for x in r] for r in matter]); Bv = sp.Matrix([sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator) for r in matter])
solB = list(sp.linsolve((Bm, Bv), list(cols)))
assert len(solB) == 1 and not any(v.free_symbols for v in solB[0])
rowBL = [sp.nsimplify(v) for v in solB[0]]
P('B - L on the 128 matter roots is the linear form with coefficients on (c1..c8):', rowBL)
def unit(i): v = [0] * 8; v[i] = 1; return v
FUN = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in rowY], [sp.Rational(x.numerator, x.denominator) for x in rowT3],
                 [sp.Rational(x.numerator, x.denominator) for x in rowp1], [sp.Rational(x.numerator, x.denominator) for x in rowp3],
                 rowBL, unit(5), unit(6), unit(7)])
FNAMES = ['Y', 'T3', 'p1', 'p3', 'B-L', 'c6', 'c7', 'c8']
P('the eight forms (Y, T3, p1, p3, B-L, c6, c7, c8) are independent:', FUN.rank() == 8)
# the tick's two fives as spans
SPF = sp.Matrix([[int(x) for x in c] for c in Lb.CS5]); SPR = sp.Matrix([[int(x) for x in c] for c in Lb.CSB5]); CmS = sp.Matrix(Cm.tolist())
P("tick's fives: rank of span(c_i) =", SPF.rank(), ', of span(c\'_a) =', SPR.rank(), ', mutually perpendicular:', (SPF * CmS * SPR.T).is_zero_matrix,
  '; Gram of c\'_a / 25:', (SPR * CmS * SPR.T / 25).tolist()[0])

kind_old = lambda r: old[r].kind.lstrip('-')
RES = {}
def refl(v): v = np.array(v, dtype=np.int64); return I8 - np.outer(v, v @ Cm)
def analyse(tag, chain, roots=None, verbose=True):
    k = len(chain) + 1; sroots = [sr(n) for n in chain] if roots is None else [np.array(x, dtype=np.int64) for x in roots]
    G = [[inner(x, y) for y in sroots] for x in sroots]
    isA = all(G[i][j] == (2 if i == j else -1 if abs(i - j) == 1 else 0) for i in range(k - 1) for j in range(k - 1))
    C = I8.copy()
    for x in sroots: C = refl(x) @ C
    if roots is None: assert (C == word(chain)).all()
    Ci = inv(C); od = order(C)
    fs = [inner(x, b) for x in sroots]
    M = sum((pw(Ci, i) @ b for i in range(od)), np.zeros(8, dtype=np.int64))        # M = od * m
    Y = od * b - M                                                                # od * y
    m2v, y2v = Fr(inner(M, M), od * od), Fr(inner(Y, Y), od * od)
    Ga = sp.Matrix(G); coef = Ga.inv() * sp.Matrix(fs); y_from_plane = sum((coef[j] * sp.Matrix([int(x) for x in sroots[j]]) for j in range(k - 1)), sp.zeros(8, 1))
    y_ok = all(sp.Rational(int(Y[i]), od) == y_from_plane[i] for i in range(8))
    rho2 = Fr(k * (k * k - 1), 12)
    F = np.stack([RC @ (pw(Ci, i) @ b) for i in range(k)], axis=1)                # 240 x k: f(C^i a)
    T = F.sum(1); msq = T * T - (F * F).sum(1)                                    # m^2 = -<v,v>
    s_k = k * F - T[:, None]                                                      # k * spatial part
    s2 = [Fr(int((s_k[i] ** 2).sum()), k * k) for i in range(NR)]
    ident = all(Fr(k - 1, k) * int(T[i]) ** 2 - s2[i] == int(msq[i]) for i in range(NR))
    lad = (np.diff(np.sort(F, 1), axis=1) == 1).all(1); zero = (F == 0).all(1)
    kinds = dict(ladder=int(lad.sum()), time=int(((msq > 0) & ~zero).sum()), space=int(((msq < 0) & ~zero).sum()), null=int(((msq == 0) & ~zero).sum()), zero=int(zero.sum()))
    fixed = [R[i] for i in range(NR) if (C @ RA[i] == RA[i]).all()]
    perp = [r for r in R if all(inner(r, x) == 0 for x in sroots)]
    res = dict(tag=tag, k=k, chain=chain, C=C, Ci=Ci, order=od, F=F, T=T, msq=msq, s_k=s_k, s2=s2, lad=lad, M=M, Y=Y, m2=m2v, y2=y2v, fixed=fixed, kinds=kinds, fs=fs)
    RES[tag] = res
    if not verbose: return res
    P(f'\n================ {tag}: chain of nodes {chain} (A{k-1}: {isA}), k = {k} day sums, links of E{8+k} ================')
    P(' 1. C = product of the chain\'s reflections (first listed first); order', od, '; fixes b:', bool((C @ b == b).all()), '; day sums on the chain\'s simple roots:', fs)
    P('    k m =', tuple(int(x) for x in M), ' k y =', tuple(int(x) for x in Y), ' |m|^2 =', m2v, ' |y|^2 =', y2v, ' <m,y> =', Fr(inner(M, Y), od * od),
      ' ; |rho(A_(k-1))|^2 = k(k^2-1)/12 =', rho2, '; y = projection of b on the chain\'s plane:', y_ok, '; y = -rho (all day sums -1):', all(f == -1 for f in fs))
    P('    Gram <y, C^-i y>, i = 0..k-1:', [str(Fr(inner(Y, pw(Ci, i) @ Y), od * od)) for i in range(k)])
    P('    older five chi (X,1,2,3,4) -> index:', perm_of(C, o5), ' ; tick chi (gN^-1 older) ->', perm_of(C, chi_t), ' ; tick force five c_i ->', perm_of(C, CS), " ; tick ring five c'_a ->", perm_of(C, CB))
    P('    older five chi restricted to the chain (frames):', {ONM[j]: tuple(int(v) for v in (RC[RIDX[tuple(int(t) for t in x)]] @ np.stack([pw(Ci, i) @ b for i in range(k)], axis=1))) for j, x in enumerate(o5)})
    gm = Counter()
    for r in matter:
        g = old[r].generation
        if g > 0:
            im = tuple(int(x) for x in C @ np.array(r)); gm[(g, old[im].generation if im in mset else 'not matter: ' + old[im].kind)] += 1
    P('    older generations under C (generation -> generation of the image: number of roots):', sorted(gm.items(), key=str))
    pm = Counter()
    for r in R:
        if tk[r].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L'):
            im = tuple(int(x) for x in C @ np.array(r)); pm[(tk[r].kind, pn(places(r)), tk[im].kind, pn(places(im)))] += 1
    tot = sum(pm.values()); kept = sum(v for a, v in pm.items() if a[0] == a[2]); same = sum(v for a, v in pm.items() if a[0] == a[2] and a[1] == a[3])
    fn = defaultdict(set)
    for a in pm: fn[a[1]].add(a[3])
    P("    tick's places under C: of", tot, "ten-type and five-type roots the image has the same kind for", kept, "and the same kind and place(s) for", same, "; place -> place is a function:", all(len(v) == 1 for v in fn.values()))
    P(' 2. frames on all 240: identity m^2 = ((k-1)/k) T^2 - |s|^2 holds:', ident, ';', kinds)
    P('    ladders F..F+k-1 by older kind:', sorted(Counter((kind_old(R[i]) if R[i] in mset else old[R[i]].kind) for i in range(NR) if lad[i]).items()))
    P('    ladders by tick kind:', sorted(Counter(tk[R[i]].kind for i in range(NR) if lad[i]).items()))
    P('    |s|^2 over 240 (value: roots):', sorted(Counter(s2).items()))
    P('    (T, m^2): roots, all 240:', sorted(Counter((int(T[i]), int(msq[i])) for i in range(NR) if T[i] >= 0).items()), ' (T >= 0 half)')
    byk = defaultdict(set)
    for i in range(NR): byk[kind_old(R[i]) if R[i] in mset else old[R[i]].kind].add(int(msq[i]))
    P('    m^2 by older kind:', {kd: sorted(v) for kd, v in sorted(byk.items())})
    byt = defaultdict(set)
    for i in range(NR): byt[tk[R[i]].kind].add(int(msq[i]))
    P('    m^2 by tick kind:', {kd: sorted(v) for kd, v in sorted(byt.items())})
    # 3 own time as a charge
    lhs = sp.Matrix([[int(x) for x in (M @ Cm)]]) * sp.Rational(k, od)             # T(a) = <a, k m> = row . a
    x = sp.symbols('q0:8'); sol = sp.linsolve((FUN.T, lhs.T), list(x)); sol = list(sol)[0]
    P(' 3. own time T = k <a, m> on all 240 roots =', ' + '.join(f'({c}) {n}' for c, n in zip(sol, FNAMES) if c != 0), '   [generation terms c6, c7, c8:', sol[5:], ']')
    Ms = sp.Matrix([int(v) for v in M]) * sp.Rational(k, od)
    pf = [sp.Rational(1, 5) * (sp.Matrix([[int(v) for v in c]]) * CmS * Ms)[0] for c in Lb.CS5]; pr = [sp.Rational(1, 5) * (sp.Matrix([[int(v) for v in c]]) * CmS * Ms)[0] for c in Lb.CSB5]
    P("    tick's own: <k m, c_i> (three colour, two weak) =", pf, " ; <k m, c'_a> (places 1,2,3,4,X) =", pr, ' ; own time sees the place iff these are not all equal:', len(set(pr)) > 1)
    P('    own times of the sixteen states by older generation 1..4 (kind, colour (p1,p3): T per generation):')
    tab = defaultdict(dict)
    for r in matter:
        l = old[r]
        if l.generation > 0: tab[(l.kind, l.colour)][l.generation] = (int(T[RIDX[r]]), int(msq[RIDX[r]]), str(s2[RIDX[r]]))
    dep_T = dep_m = 0
    for key in sorted(tab, key=str):
        row = tab[key]; ts = [row[g][0] for g in (1, 2, 3, 4)]; ms = [row[g][1] for g in (1, 2, 3, 4)]
        dep_T += len(set(ts)) > 1; dep_m += len(set(ms)) > 1
        P('      ', key, 'T', ts, ' m^2', ms, ' |s|^2', [row[g][2] for g in (1, 2, 3, 4)])
    P('    older labels: states (of 16) whose own time differs between generations:', dep_T, '; whose m^2 differs between generations:', dep_m)
    tt = defaultdict(dict)
    for r in R:
        if tk[r].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L'):
            y = Lb._y(r, Lb.CS5); tt[(tk[r].kind, tuple(str(v) for v in y))][pn(places(r))] = (int(T[RIDX[r]]), int(msq[RIDX[r]]))
    dT = sum(len({v[0] for v in row.values()}) > 1 for row in tt.values()); dm = sum(len({v[1] for v in row.values()}) > 1 for row in tt.values())
    P("    tick's own labels: states (kind, force weights):", len(tt), '; own time differs between places in', dT, '; m^2 differs between places in', dm)
    for kd in ('Q', 'u^c', 'e^c', 'd^c', 'L'):
        agg = defaultdict(set)
        for (kk, yy), row in tt.items():
            if kk == kd:
                for p, v in row.items(): agg[p].add(v)
        P('      ', kd, '(place: set of (T, m^2) over colour and weak states):', {p: sorted(v) for p, v in sorted(agg.items())})
    P('    roots fixed by C:', len(fixed), '= roots perpendicular to the chain:', set(fixed) == set(perp), '; older kinds:', sorted(Counter(old[r].kind for r in fixed).items()), '; tick kinds:', sorted(Counter(tk[r].kind for r in fixed).items()))
    for nodes in ((1, 2, 3, 4, 5), (1, 2, 3, 4), (1, 3, 2), (1, 3), (2,), (1,)):
        sub = [r for r in R if all(r[i] == 0 for i in range(8) if (i + 1) not in nodes)]
        if set(sub) == set(fixed): P('      the fixed roots are exactly the roots on nodes', nodes)
    # 4 spatial parts
    P(' 4. spatial parts (times k) by older generation:')
    sg = defaultdict(lambda: defaultdict(set))
    for r in matter:
        l = old[r]
        if l.generation > 0: sg[kind_old(r)][l.generation].add(tuple(int(v) for v in s_k[RIDX[r]]))
    allg = defaultdict(set)
    for kd in sorted(sg):
        P('      ', kd, {g: sorted(v) for g, v in sorted(sg[kd].items())})
        for g, v in sg[kd].items(): allg[g] |= v
    P('    distinct spatial parts per generation over the sixteen states:', {g: len(v) for g, v in sorted(allg.items())})
    lr = [r for r in matter if lad[RIDX[r]] and old[r].generation == 1]
    if lr:
        a0 = lr[0]; orb = [a0]
        for _ in range(od - 1): orb.append(tuple(int(x) for x in C @ np.array(orb[-1])))
        sv = [s_k[RIDX[r]] for r in orb]
        P('    the turn\'s orbit of a ladder root', a0, '(', old[a0].kind, '):')
        for r, v in zip(orb, sv): P('        ', r, 'older:', old[r].kind, old[r].generation, '| tick:', tk[r].kind, pn(places(r)), '| frame', tuple(int(x) for x in F[RIDX[r]]), '| k s =', tuple(int(x) for x in v))
        P('    products of the vertices s_0 . s_j, j = 0..k-1:', [str(Fr(int(sv[0] @ sv[j]), k * k)) for j in range(len(sv))], '; rank of the k vertices:', sp.Matrix([list(map(int, v)) for v in sv]).rank())
    P("    tick's own: spatial parts (times k) by place, ten-type kinds Q, u^c, e^c: distinct per place:", end=' ')
    g = defaultdict(set)
    for r in R:
        if tk[r].kind in ('Q', 'u^c', 'e^c'): g[pn(places(r))].add(tuple(int(v) for v in s_k[RIDX[r]]))
    P({p: len(v) for p, v in sorted(g.items())}, '; five-type kinds d^c, L: distinct per pair of places:', end=' ')
    g = defaultdict(set)
    for r in R:
        if tk[r].kind in ('d^c', 'L'): g[pn(places(r))].add(tuple(int(v) for v in s_k[RIDX[r]]))
    P({p: len(v) for p, v in sorted(g.items())})
    # 6 colour and weak
    P(' 6. is the reflection in node n a shift along time only, v(s_n a) = v(a) - <a, alpha_n> f(alpha_n) w, on all 240 roots?')
    out = {}
    for n in (1, 3, 2, 4, 5, 6, 7, 8, 0):
        g_ = sr(n); fg = inner(g_, b); ok = True
        for i in range(NR):
            im = RIDX[tuple(int(x) for x in S[n] @ RA[i])]
            if not (F[im] == F[i] - inner(R[i], g_) * fg).all(): ok = False; break
        out[n] = ok
    P('    ', out, ' (colour: nodes 1, 3; weak: node 2)')
    for kd in ('u', 'd', 'u^c', 'd^c'):
        rows = sorted((old[r].colour, int(T[RIDX[r]]), int(msq[RIDX[r]])) for r in matter if old[r].kind == kd and old[r].generation == 1)
        P('     older', kd, 'generation 1, three colours (colour, T, m^2):', rows, '; space-like colours:', sum(x[2] < 0 for x in rows), '; spacing of own times:', sorted({abs(x[1] - y[1]) for x in rows for y in rows if x != y}))
    rows = sorted((kind_old(r), int(T[RIDX[r]]), int(msq[RIDX[r]])) for r in matter if old[r].kind in ('e', 'nu') and old[r].generation == 1)
    P('     older weak pair (e, nu) generation 1:', rows)
    return res

for tag, chain in CHAINS: analyse(tag, chain)
# k = 7 by the recipe (every day sum -1): the chain of five lengthened by one root at either end
GAM_H = tuple(int(x) for x in (np.array(THETA) - I8[3] - I8[4] - I8[5] - I8[6] - I8[7]))      # theta - a4 - a5 - a6 - a7 - a8, joined to -theta
GAM_G = (1, 1, 1, 1, 0, 0, 0, 0)                                                               # a1 + a2 + a3 + a4, joined to a5
P('\nthe two roots that lengthen the chain of five with day sum -1: gamma_h = theta - a4 - .. - a8 =', GAM_H, 'f =', inner(GAM_H, b), '; gamma_g = a1 + a2 + a3 + a4 =', GAM_G, 'f =', inner(GAM_G, b))
ext = [r for r in R if inner(r, b) == -1 and sorted(inner(r, sr(n)) for n in (5, 6, 7, 8, 0)) == [-1, 0, 0, 0, 0]]
P('all roots with day sum -1 that lengthen the chain 5, 6, 7, 8, 0 at one end:', [(r, [inner(r, sr(n)) for n in (5, 6, 7, 8, 0)], 'older: ' + old[r].kind, 'tick: ' + tk[r].kind) for r in ext])
analyse('k7h', ('5', '6', '7', '8', '0', 'gamma_h'), roots=[sr(5), sr(6), sr(7), sr(8), sr(0), GAM_H])
analyse('k7g', ('gamma_g', '5', '6', '7', '8', '0'), roots=[GAM_G, sr(5), sr(6), sr(7), sr(8), sr(0)])

# ---------------------------------------------------------------- where the recipe stops, without the diagram
P('\n================ where the recipe stops (no diagram used) ================')
m1 = [r for r in R if inner(r, b) == -1]
P('roots with day sum -1:', len(m1), ' ; day sums over the 240 (value: roots):', sorted(Counter(inner(r, b) for r in R).items()))
ip = {(x, y): inner(x, y) for x in m1 for y in m1}
best = Counter(); example = {}
def grow(path):
    L = len(path); best[L] += 1; example.setdefault(L, list(path))
    for z in m1:
        if z in path: continue
        if ip[(path[-1], z)] != -1: continue
        if any(ip[(q, z)] != 0 for q in path[:-1]): continue
        grow(path + [z])
for x in m1: grow([x])
P('chains (paths with products -1 between neighbours, 0 otherwise) of roots that ALL have day sum -1: length: number (ordered, each chain counted twice for length > 1):', sorted(best.items()))
Lmax = max(best)
P('longest chain: ', Lmax, 'roots, a turn of order', Lmax + 1, '; bound from lengths: k(k^2-1)/12 <= 30 allows k <= 7:', [(k, str(Fr(k * (k * k - 1), 12))) for k in range(4, 10)])
P('an example of the longest:', example[Lmax])
for L in (3, 4, 5):
    # is every chain of this length the image of the diagram's one under an element fixing b? compare invariants (ladder count, kinds)
    pass
if Lmax >= 6:
    ch = example[6]
    C = I8.copy()
    for x in ch: C = (I8 - np.outer(np.array(x), np.array(x) @ Cm)) @ C
    P('k = 7 from a chain off the diagram: order', order(C))

# number of distinct turn classes among the chains of each length: by (ladder count, time, space, null, zero)
def chain_stats(ch):
    k = len(ch) + 1; C = I8.copy()
    for x in ch: C = (I8 - np.outer(np.array(x), np.array(x) @ Cm)) @ C
    Ci = inv(C); F = np.stack([RC @ (pw(Ci, i) @ b) for i in range(k)], axis=1); T = F.sum(1); msq = T * T - (F * F).sum(1); z = (F == 0).all(1)
    lad = (np.diff(np.sort(F, 1), axis=1) == 1).all(1)
    return (int(lad.sum()), int(((msq > 0) & ~z).sum()), int(((msq < 0) & ~z).sum()), int(((msq == 0) & ~z).sum()), int(z.sum()))
allch = defaultdict(list)
def grow2(path):
    allch[len(path)].append(list(path))
    for z in m1:
        if z in path or ip[(path[-1], z)] != -1 or any(ip[(q, z)] != 0 for q in path[:-1]): continue
        grow2(path + [z])
for x in m1: grow2([x])
for L in sorted(allch):
    if L < 3: continue
    st = Counter(chain_stats(ch) for ch in allch[L])
    P(f'   chains of {L} roots with day sums -1 (k = {L+1}): (ladders, time, space, null, zero): number of ordered chains:', sorted(st.items()))

# lengthenings of each diagram chain by one root of day sum -1 at an end
for nodes in ((7, 8, 0), (6, 7, 8, 0), (5, 6, 7, 8, 0)):
    sroots_ = [sr(n) for n in nodes]; opts = []
    for r in m1:
        pr_ = [inner(r, x) for x in sroots_]
        if pr_ == [-1] + [0] * (len(nodes) - 1): opts.append((r, 'at the end of node %d' % nodes[0], 'older: %s gen %s' % (old[r].kind, old[r].generation), 'tick: %s %s' % (tk[r].kind, pn(places(r)))))
        if pr_ == [0] * (len(nodes) - 1) + [-1]: opts.append((r, 'at the affine end', 'older: %s gen %s' % (old[r].kind, old[r].generation), 'tick: %s %s' % (tk[r].kind, pn(places(r)))))
    P('lengthenings of the chain', nodes, 'by one root of day sum -1:', len(opts))
    for o in opts:
        perpn = [n for n in (1, 3, 2) if inner(o[0], sr(n)) == 0]
        P('     ', o, '; perpendicular to colour and weak nodes:', perpn)
# the symmetries of the day vector: the group generated by the reflections in the 28 roots with day sum 0
z0 = [r for r in R if inner(r, b) == 0]; gens0 = [refl(r) for r in z0]
grp = {I8.tobytes(): I8.copy()}; front = [I8.copy()]
while front:
    new = []
    for g in front:
        for s_ in gens0:
            h = s_ @ g
            if h.tobytes() not in grp: grp[h.tobytes()] = h; new.append(h)
    front = new
P('group generated by the reflections in the', len(z0), 'roots with day sum 0 (it fixes b): order', len(grp))
for L in sorted(allch):
    if L < 3: continue
    ch0 = allch[L][0]; orb = {tuple(tuple(int(x) for x in g @ np.array(r)) for r in ch0) for g in grp.values()}
    P(f'   chains of {L} roots: the orbit of one under that group has', len(orb), 'ordered chains of', len(allch[L]), ': one orbit:', orb == {tuple(c) for c in allch[L]})

# ---------------------------------------------------------------- 5. mass triples
P('\n================ 5. a mass term above twelve ================')
def frame_of(res, r): return tuple(int(x) for x in res['F'][RIDX[r]])
def Tm(res, r): i = RIDX[r]; return (int(res['T'][i]), int(res['msq'][i]))
# older labels (run 1974): a in {e, nu, u, d} positive copies, b in the conjugates of the same kind
Lo = defaultdict(list); Ro = defaultdict(list)
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in ('e', 'nu', 'u', 'd'): Lo[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in ('e', 'nu', 'u', 'd'): Ro[l.kind[:-2]].append(r)
trip_o = []
for kd in Lo:
    for a in Lo[kd]:
        for bb in Ro[kd]:
            h = neg(add(a, bb))
            if h in RIDX: trip_o.append((kd, old[a].generation, old[bb].generation, a, bb, h))
P('older labels: triples', len(trip_o), '; distinct joining roots', len({t[5] for t in trip_o}))
hsets = {kd: {(t[1], t[2]): set() for t in trip_o if t[0] == kd} for kd in Lo}
for t in trip_o: hsets[t[0]][(t[1], t[2])].add(t[5])
P('   is the joining root of (e, i, j) the same root as that of (d, i, j) for every pair?', all(hsets['e'][p] == hsets['d'][p] for p in hsets['e']), '; (nu, i, j) and (u, i, j)?', all(hsets['nu'][p] == hsets['u'][p] for p in hsets['nu']))
# tick labels (run 1977)
kindt = lambda r: tk[r].kind
ten = [r for r in R if kindt(r) == 'L' and tk[r].charge == 0]; nbar = [r for r in R if kindt(r) == 'Lbar' and tk[r].charge == 0]; Tn = set(ten) | set(nbar)
terms = {'lepton': ([r for r in R if kindt(r) == 'L' and tk[r].charge == -1], [r for r in R if kindt(r) == 'e^c']),
         'down': ([r for r in R if kindt(r) == 'Q' and tk[r].charge == Fr(-1, 3)], [r for r in R if kindt(r) == 'd^c']),
         'up': ([r for r in R if kindt(r) == 'Q' and tk[r].charge == Fr(2, 3)], [r for r in R if kindt(r) == 'u^c'])}
trip_t = defaultdict(list)
for tn, (La, Rb) in terms.items():
    for a in La:
        for bb in Rb:
            h = neg(add(a, bb))
            if h in Tn: trip_t[tn].append((a, bb, h))
P("tick's labels: triples", {tn: len(v) for tn, v in trip_t.items()}, '; joining roots: lepton', len({t[2] for t in trip_t['lepton']}), 'down', len({t[2] for t in trip_t['down']}), 'up', len({t[2] for t in trip_t['up']}),
  '; lepton and down use the same set of joining roots:', {t[2] for t in trip_t['lepton']} == {t[2] for t in trip_t['down']})
SUMMARY5 = {}
for tag in ('k4', 'k5', 'k6', 'k7h', 'k7g'):
    res = RES[tag]; k = res['k']
    P(f'\n--- {tag} (k = {k})')
    bad = sum(1 for t in trip_o if add(frame_of(res, t[3]), frame_of(res, t[4]), frame_of(res, t[5])) != (0,) * k)
    bad += sum(1 for tl in trip_t.values() for a, bb, h in tl if add(frame_of(res, a), frame_of(res, bb), frame_of(res, h)) != (0,) * k)
    P('   frames close, v(a) + v(b) + v(h) = 0: failures', bad)
    P('   OLDER labels: joining root (T_h, m^2_h) by (generation of a, generation of b); then left (T_a, m^2_a) and right (T_b, m^2_b) by generation')
    tabs = {}
    for kd in ('e', 'd', 'u', 'nu'):
        tb = defaultdict(set); ta = defaultdict(set); tr = defaultdict(set)
        for t in trip_o:
            if t[0] != kd: continue
            tb[(t[1], t[2])].add(Tm(res, t[5])); ta[t[1]].add(Tm(res, t[3])); tr[t[2]].add(Tm(res, t[4]))
        tabs[kd] = tb
        P('    ', kd, ' h:', {p: sorted(v) for p, v in sorted(tb.items())})
        P('        distinct m^2_h:', sorted({x[1] for v in tb.values() for x in v}), '| left a by generation:', {g: sorted(v) for g, v in sorted(ta.items())}, '| right b by generation:', {g: sorted(v) for g, v in sorted(tr.items())})
    P('    lepton (e) and down (d) joining tables equal:', tabs['e'] == tabs['d'], '; up (u) equal to down (d):', tabs['u'] == tabs['d'])
    P("   TICK'S labels: joining root by its pair of places (T_h, m^2_h, |s|^2):")
    hp = {pn(places(r)): r for r in ten}
    P('    ', {p: Tm(res, r) + (str(res['s2'][RIDX[r]]),) for p, r in sorted(hp.items())})
    vals = sorted({Tm(res, r)[1] for r in ten}); P('     distinct m^2 over the ten:', vals, '; distinct own times:', sorted({Tm(res, r)[0] for r in ten}))
    tabt = {}
    for tn, tl in trip_t.items():
        g = defaultdict(lambda: [set(), set(), set()])
        for a, bb, h in tl:
            key = (pn(places(a)), pn(places(bb)), pn(places(h)))
            g[key][0].add(Tm(res, a)); g[key][1].add(Tm(res, bb)); g[key][2].add(Tm(res, h if kindt(h) == 'L' else neg(h)))
        tabt[tn] = g
        hv = defaultdict(set)
        for key, v in g.items(): hv[key[2]] |= v[2]
        P('    ', tn, ': place triples', len(g), '; joining (T, m^2) by pair:', {p: sorted(v) for p, v in sorted(hv.items())})
        P('         left a (T, m^2) by its place(s):', {p: sorted(set().union(*[v[0] for kk, v in g.items() if kk[0] == p])) for p in sorted({kk[0] for kk in g})})
        P('         right b (T, m^2) by its place(s):', {p: sorted(set().union(*[v[1] for kk, v in g.items() if kk[1] == p])) for p in sorted({kk[1] for kk in g})})
    lj = {key[2]: v[2] for key, v in tabt['lepton'].items()}; dj = {key[2]: v[2] for key, v in tabt['down'].items()}
    P('     lepton and down: same joining numbers pair by pair:', lj == dj)
    # per joining pair: the three generations (the other three places): what differs
    P('     five minus two: for each joining pair, over the three other places: number of distinct (T_a, m2_a, T_b, m2_b) rows, lepton / down / up')
    spread = {}
    for p, hr in sorted(hp.items()):
        rowp = {}
        for tn, tl in trip_t.items():
            d = defaultdict(set)
            for a, bb, h in tl:
                hh = h if kindt(h) == 'L' else neg(h)
                if hh != hr: continue
                ten_r = a if len(places(a)) == 1 else bb
                d[pn(places(ten_r))].add((Tm(res, a), Tm(res, bb)))
            rowp[tn] = {g_: sorted(v) for g_, v in sorted(d.items())}
        spread[p] = rowp
        P('       pair', p, {tn: (len({str(v) for v in d.values()}), d) for tn, d in rowp.items()})
    SUMMARY5[tag] = dict(old_equal=tabs['e'] == tabs['d'], tick_equal=lj == dj, m2_ten=vals)

# ---------------------------------------------------------------- 7. the step and the links
P('\n================ 7. links and the step ================')
for n in (12, 13, 14, 15, 16, 17):
    k = n - 8; G = St.link_gram(n)
    okg = all(G[i][j] == (0 if i == j else -1) for i in range(k) for j in range(k))
    P(f'  E{n}: {k} null links with mutual products -1: {okg}; signature of the complement {St.signature(n)}; turns available {St.turns_available(k)} of {k-1} needed; step: {St.has_step(k)}')

# ---------------------------------------------------------------- measured, as a guide only, after the computation
P('\n================ measured ratios (a guide only; files of the repo; nothing adjusted) ================')
ROOT = os.getcwd(); PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    d = json.load(open(os.path.join(PD, f + '.json')))
    for p in d['summaries']['properties']:
        if p['description'] == desc:
            v = p['pdg_values'][0]; sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]; return v['value'] * sc
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
P('  masses (MeV), sims/run1926/pdg:', {k: float(f'{v:.6g}') for k, v in MEAS.items()})
for nm, (x, y, z) in {'lepton': ('e', 'mu', 'tau'), 'down': ('d', 's', 'b'), 'up': ('u', 'c', 't')}.items():
    P(f'  {nm}: m2/m1 = {MEAS[y]/MEAS[x]:.4g}, m3/m2 = {MEAS[z]/MEAS[y]:.4g}, m3/m1 = {MEAS[z]/MEAS[x]:.5g}; squared: {(MEAS[y]/MEAS[x])**2:.4g}, {(MEAS[z]/MEAS[y])**2:.4g}')
P('  lepton against down (third): m_tau/m_b =', f"{MEAS['tau']/MEAS['b']:.4g}", ' (second): m_mu/m_s =', f"{MEAS['mu']/MEAS['s']:.4g}", ' (first): m_e/m_d =', f"{MEAS['e']/MEAS['d']:.4g}")
P('  frames: largest ratio of |m^2| among the joining roots per k (tick ten):', {tag: (max(abs(v) for v in d['m2_ten'] if v) , min(abs(v) for v in d['m2_ten'] if v)) for tag, d in SUMMARY5.items()})
