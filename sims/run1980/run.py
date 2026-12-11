"""Run 1980: the ring of two as a second frame. Exact. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import physics.tick as Tk, physics.frame as F, physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, inner, S, THETA
R = list(ROOTS); IDX = {r: i for i, r in enumerate(R)}
ap = lambda M, r: tuple(int(x) for x in M @ np.array(r))
add = lambda *vs: tuple(map(sum, zip(*vs))); neg = lambda v: tuple(-x for x in v)
W = Tk.tick_matrix(); Wi = np.rint(np.linalg.inv(W)).astype(np.int64); assert (W @ Wi == np.eye(8, dtype=np.int64)).all()
C4 = Tk.turn_of_four(); C4i = np.rint(np.linalg.inv(C4)).astype(np.int64)
th = [np.array(THETA, dtype=np.int64)]
for t in range(1, 30): th.append(Wi @ th[-1])
G = {r: Tk.bits(r) for r in R}
assert all(G[r][t] == inner(r, th[t]) for r in R for t in range(30))
vec = lambda w: sum((int(w[t]) * th[t] for t in range(30)), np.zeros(8, dtype=np.int64))
ip = lambda u, v: int(np.asarray(u) @ CARTAN @ np.asarray(v))
b = vec([1] * 30); assert tuple(b) == Tk.day_vector() and (W @ b == b).all()
# ---------------- 1. the eight forms
w2 = [(-1) ** t for t in range(30)]
q3 = lambda j: [3 * (t % 3 == j) - 1 for t in range(30)]
q5 = lambda j: [5 * (t % 5 == j) - 1 for t in range(30)]
b2 = vec(w2); b3 = [vec(q3(j)) for j in range(3)]; b5 = [vec(q5(j)) for j in range(5)]
b3c = vec(q3(0)); b3s = vec([(0, 1, -1)[t % 3] for t in range(30)])   # 2cos(2 pi t/3), sin(2 pi t/3)/(sqrt3/2)
u2 = np.array((1, 2, 2, 3, 2, 2, 1, 1))
print('1. b =', tuple(b), ' <b,b> =', ip(b, b))
print('   W b2 = -b2:', (W @ b2 == -b2).all(), ' b2 =', tuple(b2), ' <b2,b2> =', ip(b2, b2), ' <u2,u2> =', ip(u2, u2), ' W u2 = -u2:', (W @ u2 == -u2).all())
k = sp.Rational(int(b2[0]), int(u2[0])); print('   b2 = k u2 with k =', k, ' proportional:', all(sp.Rational(int(x)) == k * int(y) for x, y in zip(b2, u2)))
f2 = {r: ip(r, b2) for r in R}
print('   f2 = S_even - S_odd on all 240 roots:', all(f2[r] == sum(G[r][0::2]) - sum(G[r][1::2]) for r in R))
tk = {r: Lb.tick_frame_label(r) for r in R}; old = {r: Lb.old_label(r) for r in R}
print('   f2 = 30 T3 (tick labels) on all 240:', all(f2[r] == 30 * tk[r].T3 for r in R), ' f2 values:', sorted(Counter(f2.values()).items()))
print('   f2 = 30 T3 (older labels)?', sum(f2[r] == 30 * old[r].T3 for r in R), 'of 240;  f2 = <a,b2> = ', k * 1, '* <a,u2>, <a,u2> values', sorted(Counter(ip(r, u2) for r in R).items()))
print('   W^3 b3_0 = b3_0:', (np.linalg.matrix_power(W, 3) @ b3[0] == b3[0]).all(), ' (1+W+W^2) b3_0 = 0:', ((np.eye(8, dtype=np.int64) + W + W @ W) @ b3[0] == 0).all(),
      ' W^5 b5_0 = b5_0:', (np.linalg.matrix_power(W, 5) @ b5[0] == b5[0]).all(), ' sum_j W^j b5_0 = 0:', (sum(np.linalg.matrix_power(W, j) for j in range(5)) @ b5[0] == 0).all())
B8 = [b, b2, b3[0], b3[1]] + b5[:4]
M8 = sp.Matrix([[int(x) for x in v] for v in B8]); print('   the eight vectors b, b2, b3_0, b3_1, b5_0..b5_3: rank', M8.rank(), ' det', M8.det())
Cs = sp.Matrix(CARTAN.tolist())
print('   Gram of the eight (rings are mutually orthogonal?): off-diagonal block norms:', {(i, j): ip(B8[i], B8[j]) for i in range(8) for j in range(i) if ip(B8[i], B8[j]) != 0 and (i, j) not in [(3, 2)] and not (i >= 4 and j >= 4)})
# reconstruction of g_t
def form(r, v): return ip(r, v)
bad = 0
for r in R:
    f, ff2 = form(r, b), form(r, b2); f3 = [form(r, v) for v in b3]; f5 = [form(r, v) for v in b5]
    for t in range(30):
        val = Fr(f + (-1) ** t * ff2 + f3[t % 3] + f5[t % 5], 30)
        if val != G[r][t]: bad += 1
print('   g_t = (f + (-1)^t f2 + f3_(t mod 3) + f5_(t mod 5))/30 on 240 x 30 bits: failures', bad)
for nm, v in [('b', b), ('b2', b2), ('b3c', b3c), ('b3s', b3s)] + [('b5_%d' % j, b5[j]) for j in range(4)]: print('   ', nm, tuple(int(x) for x in v), '<,> =', ip(v, v))
# 30 P_k theta and the norm budget
Bk = {'1': b, '2': b2, '3': b3[0], '5': b5[0]}
print('   30 P_k theta (k = 1,2,3,5): norms', {k: ip(v, v) for k, v in Bk.items()}, ' sum |30 P_k theta|^2/900 =', Fr(sum(ip(v, v) for v in Bk.values()), 900), '(= <theta,theta> = 2)')
# ---------------- 2. C4 acts on the forms: fixed and moving parts
def split(v):
    m = [Fr(int(x), 4) for x in sum((np.linalg.matrix_power(C4i, i) @ v for i in range(4)), np.zeros(8, dtype=np.int64))]
    y = [Fr(int(a)) - c for a, c in zip(v, m)]
    nn = lambda p, q: sum(Fr(p[i]) * CARTAN[i][j] * q[j] for i in range(8) for j in range(8))
    return m, y, nn(m, m), nn(y, y), nn(m, y)
print('\n2. C4 on the forms: B = m + y, m fixed (average of C4^-i B), y moving; |m|^2, |y|^2, <m,y>')
SP = {}
for nm, v in [('b (steady)', b), ('b2 (ring 2)', b2), ('b3c', b3c), ('b3s', b3s), ('b3_0', b3[0]), ('b3_1', b3[1])] + [('b5_%d' % j, b5[j]) for j in range(4)]:
    m, y, mm, yy, my = split(v); SP[nm] = (m, y)
    print('   %-12s |B|^2 = %-5s  |fixed|^2 = %-8s |moving|^2 = %-8s <m,y> = %s   m = %s' % (nm, ip(v, v), mm, yy, my, tuple(map(str, m))))
print('   one table, ring: |fixed|^2, |moving|^2 of 30 P_k theta:')
for kk, v in Bk.items():
    m, y, mm, yy, my = split(v); print('     ring %s: |30 P theta|^2 = %s  fixed %s  moving %s' % (kk, ip(v, v), mm, yy))
print('   is C4 b2 = +-b2?', (C4 @ b2 == b2).all(), (C4 @ b2 == -b2).all(), '  <b2, u2>/..: C4 u2 =', tuple(C4 @ u2), '   <C4 b2, b2> =', ip(C4 @ b2, b2))
gens = {r: Tk.generations(r) for r in R}
def fr_of(r, B): return tuple(ip(x, B) for x in gens[r])
fr1 = {r: fr_of(r, b) for r in R}; fr2 = {r: fr_of(r, b2) for r in R}
assert all(fr1[r] == tuple(F.frame(r)) for r in R)
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
spat = lambda v: tuple(Fr(4 * x - T(v), 4) for x in v); s2 = lambda v: sum(x * x for x in spat(v))
kind3 = lambda v: 'time' if m2(v) > 0 else 'space' if m2(v) < 0 else 'null'
dot = lambda u, v: sum(x * y for x, y in zip(u, v)) - T(u) * T(v)     # <v,v'> on the four null links
# check the form against E12 for a few
import random; random.seed(1)
for r in random.sample(R, 5):
    assert dot(fr1[r], fr2[r]) == F.form(12, F.on_links(fr1[r]), F.on_links(fr2[r])) if hasattr(F, 'form') else True
matter = [r for r in R if sorted(fr1[r]) == list(range(min(fr1[r]), min(fr1[r]) + 4))]
print('   matter roots (ladder in v):', len(matter))
print('   v2 on all 240: T2 = sum f2_i = 4<a,m2>: values', sorted(Counter(T(fr2[r]) for r in R).items()))
def ladder(v): s = sorted(v); d = {s[i + 1] - s[i] for i in range(3)}; return len(d) == 1
print('   v2 a ladder (equal steps of the four f2_i)? count over 240:', sum(ladder(fr2[r]) for r in R), ' over matter:', sum(ladder(fr2[r]) for r in matter))
print('   shapes of the f2_i, sorted, over 240:', Counter(tuple(sorted(fr2[r])) for r in R).most_common(12))
print('   v2 kinds over 240:', Counter(kind3(fr2[r]) for r in R), ' over matter:', Counter(kind3(fr2[r]) for r in matter))
print('   |s2|^2 (spatial part of v2, x1) values', sorted(Counter(s2(fr2[r]) for r in R).items()), ' m2(v2) values', sorted(Counter(m2(fr2[r]) for r in R).items()))
# by kind
def tkey(r): l = tk[r]; return (l.kind, str(l.T3), str(l.charge))
print('   by tick kind (kind, T3, charge): (f2_i multiset, T2, m2, |s|^2) sets, and the v values (T, m2):')
g = defaultdict(lambda: defaultdict(set))
for r in R:
    kk = tk[r].kind
    g[kk]['f2'].add(tuple(sorted(fr2[r]))); g[kk]['T2'].add(T(fr2[r])); g[kk]['m2'].add(m2(fr2[r])); g[kk]['s2'].add(s2(fr2[r])); g[kk]['T'].add(T(fr1[r])); g[kk]['m2v'].add(m2(fr1[r])); g[kk]['n'].add(0)
for kk in sorted(g):
    n = sum(1 for r in R if tk[r].kind == kk)
    print('    %-14s n=%3d T2 %s m2(v2) %s |s2|^2 %s | T %s m2(v) %s' % (kk, n, sorted(g[kk]['T2']), sorted(g[kk]['m2']), sorted(map(str, g[kk]['s2'])), sorted(g[kk]['T']), sorted(g[kk]['m2v'])))
print('   v2 by older kind (matter roots), T2, m2(v2):')
g = defaultdict(lambda: [set(), set(), set()])
for r in matter:
    g[old[r].kind][0].add(T(fr2[r])); g[old[r].kind][1].add(m2(fr2[r])); g[old[r].kind][2].add(tuple(sorted(fr2[r])))
for kk in sorted(g): print('    %-8s T2 %s m2(v2) %s shapes %s' % (kk, sorted(g[kk][0]), sorted(g[kk][1]), sorted(g[kk][2])))
# the frames of the rings 3 and 5
print('   other rings: own time part (sum of the four f_i) of frames of b3c, b3s, b5_j:')
for nm, v in [('b3c', b3c), ('b3s', b3s)] + [('b5_%d' % j, b5[j]) for j in range(4)]:
    fs = {r: fr_of(r, v) for r in R}
    print('    %-5s T values %s ; kinds over 240 %s ; m2 values %s' % (nm, sorted(Counter(T(fs[r]) for r in R).items()), dict(Counter(kind3(fs[r]) for r in R)), sorted(Counter(m2(fs[r]) for r in R).items())[:8]))
# ---------------- 3. two frames of one root
print('\n3. Gram (v, v2): (m2(v), <v,v2>, m2(v2)) with <v,w> = sum f_i g_i - T_v T_w; invariance under C4:')
gram = lambda r: (dot(fr1[r], fr1[r]), dot(fr1[r], fr2[r]), dot(fr2[r], fr2[r]))
print('   same for a, C4 a, C4^2 a, C4^3 a on all 240:', all(len({gram(x) for x in gens[r]}) == 1 for r in R))
print('   T2 under C4: T2(C4 a) == T2(a):', all(T(fr2[x]) == T(fr2[r]) for r in R for x in gens[r]))
print('   Gram (m2 sign conv: <v,v> = -m2) values over 240:', sorted(Counter(gram(r) for r in R).items())[:40])
cls = lambda r, key: key(r)
def sep(name, key):
    # classes by label key; count distinct invariants
    gg = defaultdict(set)
    for r in R: gg[key(r)].add(r)
    inv = {'T': lambda r: T(fr1[r]), 'G': gram, '(T,T2)': lambda r: (T(fr1[r]), T(fr2[r])), '(T,T2,G)': lambda r: (T(fr1[r]), T(fr2[r]), gram(r))}
    print('   %s: %d label classes; distinct invariant values over 240 roots: %s' % (name, len(gg), {k: len({f(r) for r in R}) for k, f in inv.items()}))
sep('tick (kind, colour class, T3, Y)', lambda r: (tk[r].kind, tk[r].colour, tk[r].T3, tk[r].Y))
for A, B_ in [('Q', 'Qbar'), ('L', 'Lbar'), ('u^c', 'ubar(u)'), ('d^c', 'dbar'), ('e^c', 'ebar')]:
    SA = [r for r in R if tk[r].kind == A]; SB = [r for r in R if tk[r].kind == B_]
    for nm, f in [('T', lambda r: T(fr1[r])), ('G', gram), ('(T,T2)', lambda r: (T(fr1[r]), T(fr2[r])))]:
        va, vb = {f(r) for r in SA}, {f(r) for r in SB}
        print('     kind %s vs conjugate %s, invariant %s: overlap %d of %d / %d' % (A, B_, nm, len(va & vb), len(va), len(vb)))
print('   doublet members (tick labels), T3 = +1/2 against -1/2 within one kind and one colour class:')
for kk in ['Q', 'L', 'Qbar', 'Lbar']:
    for nm, f in [('T', lambda r: T(fr1[r])), ('T2', lambda r: T(fr2[r])), ('G', gram), ('(T,T2)', lambda r: (T(fr1[r]), T(fr2[r]))), ('(T,T2,G)', lambda r: (T(fr1[r]), T(fr2[r]), gram(r)))]:
        ov = 0; tot = 0
        for cl_ in {tk[r].colour for r in R if tk[r].kind == kk}:
            up = {f(r) for r in R if tk[r].kind == kk and tk[r].colour == cl_ and tk[r].T3 > 0}; dn = {f(r) for r in R if tk[r].kind == kk and tk[r].colour == cl_ and tk[r].T3 < 0}
            ov += len(up & dn); tot += len(up) + len(dn)
        print('     %-5s invariant %-9s: values shared between the two members: %d (of %d distinct)' % (kk, nm, ov, tot))
print('   left vs right (tick): Q vs (u^c, d^c) and L vs e^c, overlaps of the value sets:')
for nm, f in [('T', lambda r: T(fr1[r])), ('G', gram), ('(T,T2)', lambda r: (T(fr1[r]), T(fr2[r])))]:
    for A, Bs in [('Q', ('u^c', 'd^c')), ('L', ('e^c',))]:
        va = {f(r) for r in R if tk[r].kind == A}; vb = {f(r) for r in R if tk[r].kind in Bs}
        print('     %-7s %s vs %s: overlap %d (of %d / %d)' % (nm, A, Bs, len(va & vb), len(va), len(vb)))
print('   per tick kind: Gram values (m2(v), <v,v2>, m2(v2)):')
g = defaultdict(set)
for r in R: g[(tk[r].kind, str(tk[r].T3))].add(gram(r))
for kk in sorted(g): print('     ', kk, sorted(g[kk]))

# ---- T2 as a charge
print('\n2b. T2 = 4<a, m2> = 30 (p2 - p5)?', all(T(fr2[r]) == 30 * (inner(r, np.eye(8, dtype=np.int64)[1]) - inner(r, np.eye(8, dtype=np.int64)[4])) for r in R))
Yo = lambda r: old[r].Y; T3o = lambda r: old[r].T3; pp = lambda r: Lb.labels_p(r)
BLf = lambda l: None
# express T2 on matter roots through the older charges (Y, T3, w1, w2, B-L): solve exactly on the 128 matter roots
def BL(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    bb = {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}.get(k)
    return None if bb is None else s * bb
rows = [[sp.Rational(x.numerator, x.denominator) for x in (Fr(old[r].Y), Fr(old[r].T3), Fr(old[r].colour[0]), Fr(old[r].colour[1]), Fr(BL(old[r])))] for r in matter]
for nm, fn in [('T', lambda r: T(fr1[r])), ('T2', lambda r: T(fr2[r]))]:
    A_ = sp.Matrix(rows); y_ = sp.Matrix([fn(r) for r in matter])
    sol = (A_.T * A_).inv() * A_.T * y_
    print('   %s on the 128 matter roots = %s . (Y, T3, w1, w2, B-L), residual %s' % (nm, list(sol), (A_ * sol - y_).norm()))
# which pair of links carries v2 (matter), by older kind and generation
print('   matter: pair of links with f2 != 0 (positions i of the four f2_i = f2(C4^i a)) by (older kind, generation):')
g = defaultdict(set)
for r in matter:
    g[(old[r].kind, old[r].generation)].add((tuple(i for i in range(4) if fr2[r][i] != 0), fr2[r][[i for i in range(4) if fr2[r][i] != 0][0]]))
for kk in sorted(g, key=str)[:32]: print('     ', kk, sorted(g[kk]))
print('   v (day sums) positions of F..F+3 and v2 positions, example kind u, gen 1..4 (f_i; f2_i):', [(old[r].generation, fr1[r], fr2[r]) for r in matter if old[r].kind == 'u'][:8])
# ---------------- 4. a joining root: mass triples
print('\n4. mass triples. Products of the joining root h with a and b through the two frames; <v,w> = sum f_i g_i - T T\' (time-like squares negative)')
def prods(a, h):
    return (dot(fr1[a], fr1[h]), dot(fr2[a], fr2[h]), dot(fr1[a], fr2[h]), dot(fr2[a], fr1[h]))
def places(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    if l is None: return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}; pn = lambda p: ''.join(PN[i] for i in sorted(p))
kind = lambda r: tk[r].kind
ten = [r for r in R if kind(r) == 'L' and tk[r].charge == 0]; neutralbar = [r for r in R if kind(r) == 'Lbar' and tk[r].charge == 0]
hp = {pn(places(r)): r for r in ten}; assert len(hp) == 10; Tn = set(ten) | set(neutralbar)
terms = {'lepton': ([r for r in R if kind(r) == 'L' and tk[r].charge == -1], [r for r in R if kind(r) == 'e^c']),
         'down': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(-1, 3)], [r for r in R if kind(r) == 'd^c']),
         'up': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(2, 3)], [r for r in R if kind(r) == 'u^c'])}
trip = defaultdict(list)
for tn, (La, Rb) in terms.items():
    for a in La:
        for b_ in Rb:
            h = neg(add(a, b_))
            if h in Tn: trip[tn].append((a, b_, h))
print('   (tick labels) triples:', {k_: len(v) for k_, v in trip.items()}, ' v2 sums to zero on all:', all(add(fr2[a], fr2[b_], fr2[h]) == (0,) * 4 for v in trip.values() for a, b_, h in v))
ALL = frozenset(range(5))
def ratio(vals):
    vals = [abs(x) for x in vals]
    return None if 0 in vals else float(max(vals)) / float(min(vals))
summary = []
names = ['<v(a),v(h)>', '<v2(a),v2(h)>', '<v(a),v2(h)>', '<v2(a),v(h)>']
for tn in trip:
    print('  -- term', tn, ': per pair P of the joining root, per generation (place k of the three left), the values (set over colours / weak states) of the four products for a (first) and b (second); ratio = max|.|/min|.| over the three generations when each is a single value')
    for p in sorted(hp):
        P = places(hp[p]); gens_ = sorted(ALL - P); row = defaultdict(lambda: [set(), set(), set(), set(), set(), set(), set(), set()])
        for a, b_, h in trip[tn]:
            hh = h if kind(h) == 'L' else neg(h)
            if places(hh) != P: continue
            ten_r = a if len(places(a)) == 1 else b_; kk = list(places(ten_r))[0]
            pa, pb = prods(a, h), prods(b_, h)
            for i in range(4): row[kk][i].add(pa[i]); row[kk][4 + i].add(pb[i])
        if not row: continue
        line = []
        for i in range(8):
            vs = [sorted(row[k_][i]) for k_ in gens_ if k_ in row]
            single = len(vs) == 3 and all(len(x) == 1 for x in vs)
            line.append((vs, single))
        print('    P=%s gens %s' % (p, [PN[k_] for k_ in gens_]))
        for i in range(8):
            vs, single = line[i]
            nm_ = ('a: ' if i < 4 else 'b: ') + names[i % 4]
            print('        %-18s %s%s' % (nm_, vs, ('   distinct %d ratio %s' % (len({x[0] for x in vs}), ratio([x[0] for x in vs]))) if single else ''))
            if single: summary.append((tn, p, nm_, tuple(x[0] for x in vs), len({x[0] for x in vs}), ratio([x[0] for x in vs])))
print('   SUMMARY (tick labels): single-valued triples over the three generations; counts of triples with 3 distinct values; largest ratios')
for nm_ in sorted({s_[2] for s_ in summary}):
    ss = [s_ for s_ in summary if s_[2] == nm_]
    print('     %-18s single-valued %d; 3 distinct %d; 2 distinct %d; 1 value %d; all-nonzero ratios: max %s, median %s' % (nm_, len(ss), sum(1 for s_ in ss if s_[4] == 3), sum(1 for s_ in ss if s_[4] == 2), sum(1 for s_ in ss if s_[4] == 1), max([s_[5] for s_ in ss if s_[5]] or [None]), sorted([s_[5] for s_ in ss if s_[5]])[len([s_ for s_ in ss if s_[5]]) // 2] if any(s_[5] for s_ in ss) else None))
three = [s_ for s_ in summary if s_[4] == 3]
print('   entries with three different values (term, pair, product, values, ratio):'); [print('     ', s_[:3], s_[3], s_[5]) for s_ in three[:60]]
# ---- older labels: run 1974's triples
L = {'e': [], 'nu': [], 'u': [], 'd': []}; Rt = {'e': [], 'nu': [], 'u': [], 'd': []}
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in L: L[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Rt: Rt[l.kind[:-2]].append(r)
Rset = set(R); otrip = []
for k_ in L:
    for a in L[k_]:
        for b_ in Rt[k_]:
            h = neg(add(a, b_))
            if h in Rset: otrip.append((k_, old[a].generation, old[b_].generation, a, b_, h))
print('\n   (older labels) triples:', len(otrip), ' distinct joining roots:', len({t[5] for t in otrip}), ' (kind, gi, gj) combos:', len({t[:3] for t in otrip}))
hg = defaultdict(lambda: defaultdict(set))
for k_, gi, gj, a, b_, h in otrip: hg[(k_, h)][(gi, gj)].add((prods(a, h), prods(b_, h)))
print('   per (kind, joining root h): number of (gi,gj) combos:', Counter(len(v) for v in hg.values()), ' number of (kind,h):', len(hg))
print('   per kind: distinct h, combos per h:', {k_: (len({h for (kk, h) in hg if kk == k_}), sorted(Counter(len(v) for (kk, h), v in hg.items() if kk == k_).items())) for k_ in L})
for k_ in L:
    print('   kind', k_, ': joining root h -> (gi,gj): (<v(a),v(h)>, <v2(a),v2(h)>, <v(a),v2(h)>, <v2(a),v(h)>) for a; same for b  [first 6 h]')
    shown = 0
    for (kk, h), v in sorted(hg.items(), key=lambda x: str(x)):
        if kk != k_: continue
        if shown >= 6: break
        shown += 1
        print('     h', h, 'T,T2,<v,v>', T(fr1[h]), T(fr2[h]), dot(fr1[h], fr1[h]), '; ', {c: sorted(s_)[:2] for c, s_ in sorted(v.items())})
# spread across (gi,gj) for a fixed h: single-valued values and ratios
rat_old = []
for (k_, h), v in hg.items():
    for i in range(8):
        vals = []
        for c, s_ in v.items():
            xs = {(x[0][i] if i < 4 else x[1][i - 4]) for x in s_}
            vals.append(xs)
        if len(vals) >= 3 and all(len(x) == 1 for x in vals):
            vv = [next(iter(x)) for x in vals]; rat_old.append((k_, i, len(vals), len(set(vv)), ratio(vv)))
print('   older labels, fixed h with >=3 (gi,gj) combos, single-valued per combo:', len(rat_old), ' of which distinct values >= 3:', sum(1 for x in rat_old if x[3] >= 3), ' max ratio', max([x[4] for x in rat_old if x[4]] or [None]))
for k_ in L:
    sub = [x for x in rat_old if x[0] == k_]
    print('     kind', k_, ': cases', len(sub), ' combos per h', Counter(x[2] for x in sub), ' distinct values', Counter(x[3] for x in sub), ' ratios (sorted unique)', sorted({round(x[4], 3) for x in sub if x[4]})[:12])
# measured guide
M_ = {'e': 0.51099895069, 'mu': 105.6583755, 'tau': 1776.93, 'd': 4.70, 's': 92.9, 'b': 4186.0, 'u': 2.16, 'c': 1272.9, 't': 172600.0}   # from sims/run1832/p7.py
print('   guide only (values from sims/run1832/p7.py): tau:mu:e = %.3f : %.3f : 1;  b:s:d = %.1f : %.1f : 1;  t:c:u = %.0f : %.0f : 1' % (M_['tau'] / M_['e'], M_['mu'] / M_['e'], M_['b'] / M_['d'], M_['s'] / M_['d'], M_['t'] / M_['u'], M_['c'] / M_['u']))
print('   older labels: pair of generations (unordered) of the joining root h -> value classes (per kind): ')
for k_ in L:
    cl_ = defaultdict(set)
    for kk, gi, gj, a, b_, h in otrip:
        if kk == k_: cl_[tuple(sorted((abs(gi), abs(gj))))].add((prods(a, h), prods(b_, h)))
    cls_ = defaultdict(list)
    for pr, v in cl_.items(): cls_[tuple(sorted(v))].append(pr)
    print('     kind', k_, ':', [(pr, [sorted(x)[:2] for x in [vv]][0]) for vv, pr in cls_.items()])
# ---------------- 5. W^15
print('\n5. the half day J = W^15')
J = np.linalg.matrix_power(W, 15); sU = np.eye(8, dtype=np.int64) - np.outer(u2, u2 @ CARTAN)
print('   J == reflection in u2:', (J == sU).all(), ' J^2 = 1:', (J @ J == np.eye(8, dtype=np.int64)).all(), ' u2 a root:', tuple(u2) in IDX, ' <u2,b> =', ip(u2, b), ' f2(u2) =', ip(u2, b2))
print('   u2 labels: tick', (tk[tuple(u2)].kind, str(tk[tuple(u2)].T3), str(tk[tuple(u2)].Y), tk[tuple(u2)].colour), ' older', (old[tuple(u2)].kind, str(old[tuple(u2)].T3), str(old[tuple(u2)].Y), old[tuple(u2)].colour))
com = (J @ C4 == C4 @ J).all(); print('   J commutes with C4:', com, ' (J C4)^k = 1 for k =', next(k_ for k_ in range(1, 200) if (np.linalg.matrix_power(J @ C4, k_) == np.eye(8, dtype=np.int64)).all()), ' order of C4 J C4^-1 J:', next(k_ for k_ in range(1, 200) if (np.linalg.matrix_power(C4 @ J @ C4i @ J, k_) == np.eye(8, dtype=np.int64)).all()))
from sympy.combinatorics import Permutation, PermutationGroup
perm = lambda M: Permutation([IDX[ap(M, r)] for r in R])
pJ, pC = perm(J), perm(C4)
Grp = PermutationGroup([pJ, pC]); print('   order of the group generated by J and C4 (acting on the 240 roots):', Grp.order(), ' ; W(E8) order 696729600;  C4 alone', PermutationGroup([pC]).order(), ' the normal closure of C4 in it:', Grp.normal_closure(PermutationGroup([pC])).order() if False else '')
C4p = J @ C4 @ J
print('   C4p = J C4 J has order', next(k_ for k_ in range(1, 200) if (np.linalg.matrix_power(C4p, k_) == np.eye(8, dtype=np.int64)).all()), ' fixes pointwise: C4 fixes', sum(1 for r in R if ap(C4, r) == r), 'roots, C4p fixes', sum(1 for r in R if ap(C4p, r) == r), ' common to both', sum(1 for r in R if ap(C4p, r) == r and ap(C4, r) == r))
# labels
def lt(r): l = tk[r]; return (l.kind, l.T3, l.charge)
def lo(r): l = old[r]; return (l.kind, l.T3, l.charge)
Jr = {r: ap(J, r) for r in R}
mv = [r for r in R if Jr[r] != r]; print('   J moves', len(mv), 'roots, fixes', 240 - len(mv), '(those with <a,u2> = 0)')
print('   tick labels: kind(a) -> kind(Ja), count:', sorted(Counter((tk[r].kind, tk[Jr[r]].kind) for r in mv).items()))
print('   tick labels: T3 flips sign on moved roots (T3 -> -T3):', sum(tk[Jr[r]].T3 == -tk[r].T3 for r in mv), 'of', len(mv), '; charge kept (Q):', sum(tk[Jr[r]].charge == tk[r].charge for r in mv), '; colour class kept:', sum(tk[Jr[r]].colour == tk[r].colour for r in mv), '; Y kept:', sum(tk[Jr[r]].Y == tk[r].Y for r in mv))
print('   tick: J on doublets (kind Q, L, Qbar, Lbar): exchanges the two members with the same colour, Y: ', {kk: sum(1 for r in mv if tk[r].kind == kk and tk[Jr[r]].kind == kk and tk[Jr[r]].T3 == -tk[r].T3 and tk[Jr[r]].Y == tk[r].Y) for kk in ['Q', 'L', 'Qbar', 'Lbar']}, ' of ', {kk: sum(1 for r in mv if tk[r].kind == kk) for kk in ['Q', 'L', 'Qbar', 'Lbar']})
print('   tick: left <-> right (Q,L moved to u^c,d^c,e^c) or kind with conjugate (Q->Qbar):', sum(1 for r in mv if tk[r].kind in ('Q', 'L') and tk[Jr[r]].kind in ('u^c', 'd^c', 'e^c', 'nu^c/singlet')), sum(1 for r in mv if tk[Jr[r]].kind == tk[r].kind + 'bar' or tk[r].kind == tk[Jr[r]].kind + 'bar'))
print('   older labels: kind(a) -> kind(Ja), count:', sorted(Counter((old[r].kind, old[Jr[r]].kind) for r in mv).items(), key=str)[:60])
print('   older: T3 flips', sum(old[Jr[r]].T3 == -old[r].T3 for r in mv), ' Y kept', sum(old[Jr[r]].Y == old[r].Y for r in mv), ' charge kept', sum(old[Jr[r]].charge == old[r].charge for r in mv), ' of', len(mv), ' ;  on matter roots moved:', sum(1 for r in mv if r in set(matter)), ' of which stays matter:', sum(1 for r in mv if r in set(matter) and Jr[r] in set(matter)), ' generation kept:', sum(1 for r in mv if r in set(matter) and Jr[r] in set(matter) and old[Jr[r]].generation == old[r].generation))
print('   older: matter kinds changed by J (matter -> matter):', sorted(Counter((old[r].kind, old[r].generation, old[Jr[r]].kind, old[Jr[r]].generation) for r in mv if r in set(matter) and Jr[r] in set(matter)).items(), key=str)[:24])
# places
pl = {r: places(r) for r in R}
mapP = defaultdict(Counter)
for r in R:
    if pl[r] is not None and pl[Jr[r]] is not None: mapP[pn(pl[r])][pn(pl[Jr[r]])] += 1
print('   places: J sends a root on places P to a root on places Q; P -> {Q: n}:', {p: dict(v) for p, v in sorted(mapP.items())})
print('   places: roots with a place label that J sends to one without:', sum(1 for r in R if pl[r] is not None and pl[Jr[r]] is None))
print('   the ten joining roots h_P (neutral L): J h_P is', {p: (pn(places(Jr[hp[p]])) if places(Jr[hp[p]]) else None, tk[Jr[hp[p]]].kind, str(tk[Jr[hp[p]]].charge)) for p in sorted(hp)})
for nm, M in [('C4', C4), ('C4p = J C4 J', C4p)]:
    print('   %s on the ten h_P:' % nm, {p: (pn(places(ap(M, hp[p]))) if places(ap(M, hp[p])) else None, tk[ap(M, hp[p])].kind, str(tk[ap(M, hp[p])].charge)) for p in sorted(hp)})
    mp = defaultdict(Counter)
    for r in R:
        s_ = ap(M, r)
        if pl[r] is not None and len(pl[r]) == 1 and pl[s_] is not None: mp[pn(pl[r])][pn(pl[s_])] += 1
    print('       single places -> places under', nm, ':', {p: dict(v) for p, v in sorted(mp.items())})
    mp = defaultdict(Counter)
    for r in R:
        s_ = ap(M, r)
        if pl[r] is not None and len(pl[r]) == 2 and pl[s_] is not None: mp[pn(pl[r])][pn(pl[s_])] += 1
    print('       pairs of places -> places under', nm, ':', {p: dict(v) for p, v in sorted(mp.items())})
# frames under J
dT = Counter(); same_s = 0; sameT = 0; same_m = 0
for r in mv:
    a_, j_ = fr1[r], fr1[Jr[r]]
    sameT += T(a_) == T(j_); same_s += spat(a_) == spat(j_); same_m += m2(a_) == m2(j_)
print('   frames: v(Ja) vs v(a) on the', len(mv), 'moved roots: own time T equal', sameT, ' spatial part equal', same_s, ' m2 equal', same_m)
print('   f(Ja) - f(a) = -<a,u2> f(u2) with f(u2) =', ip(u2, b), '; T(Ja) - T(a) values:', sorted(Counter(T(fr1[Jr[r]]) - T(fr1[r]) for r in R).items()))
print('   by tick kind: (T, |s|^2) -> (T, |s|^2) of Ja, counts (first 24):', sorted(Counter(((tk[r].kind, T(fr1[r]), int(s2(fr1[r]))), (T(fr1[Jr[r]]), int(s2(fr1[Jr[r]])))) for r in mv).items(), key=str)[:24])
print('   f2 under J: f2(Ja) = -f2(a)?', all(f2[Jr[r]] == -f2[r] for r in R), ' T2(Ja) vs T2(a): sum', Counter((T(fr2[r]), T(fr2[Jr[r]])) for r in R).most_common(8))
# ---------------- 6. blind to colour and weak in both frames
print('\n6. frames blind to colour and weak choices, v and v2')
e8 = np.eye(8, dtype=np.int64); Dm = set(matter)
D5 = [r for r in R if inner(r, e8[6]) == 0 and inner(r, e8[7]) == 0 and inner(r, THETA) == 0]
print('   D5 roots:', len(D5), ' older kinds:', Counter(old[r].kind for r in D5))
print('   f(g), f2(g) over D5 by older kind: ', sorted({(old[r].kind, ip(r, b), ip(r, b2)) for r in D5}, key=str))
print('   f(g), f2(g) over D5 by tick kind: ', sorted({(tk[r].kind, ip(r, b), ip(r, b2)) for r in D5}, key=str))
colg = [r for r in D5 if old[r].kind == 'gluon']; wkg = [r for r in D5 if old[r].kind == 'W_boson']
print('   colour roots', len(colg), 'weak roots', len(wkg), '; f on colour:', sorted({ip(r, b) for r in colg}), 'f2 on colour:', sorted({ip(r, b2) for r in colg}), '; f on weak:', sorted({ip(r, b) for r in wkg}), 'f2 on weak:', sorted({ip(r, b2) for r in wkg}))
def blind(Sset, gl, which):
    for g_ in gl:
        dc = sum(inner(r, g_) for r in Sset)
        fv = ip(g_, b) * dc; fv2 = ip(g_, b2) * dc
        if which == 'v' and fv != 0: return False
        if which == 'v2' and fv2 != 0: return False
        if which == 'both' and (fv != 0 or fv2 != 0): return False
    return True
quarks = [r for r in matter if old[r].kind in ('u', 'd', '-u^c', '-d^c')]
col = lambda r: tuple(old[r].colour) if isinstance(old[r].colour, tuple) else (0, 0)
byc = defaultdict(list)
for r in quarks: byc[col(r)].append(r)
cl3 = list(byc.values()); threes = [(a, b_, c) for a in cl3[0] for b_ in cl3[1] for c in cl3[2]]
pairs = [(matter[i], matter[j]) for i in range(len(matter)) for j in range(i + 1, len(matter))]
print('   sets: single roots 240, pairs of matter roots', len(pairs), ', colourless threes of quarks', len(threes))
for nm, fam in [('single roots (all 240)', [(r,) for r in R]), ('single matter roots', [(r,) for r in matter]), ('pairs of matter roots', pairs), ('colourless threes', threes)]:
    out = {}
    for gl_nm, gl in [('colour', colg), ('weak', wkg), ('colour+weak', colg + wkg)]:
        out[gl_nm] = tuple(sum(blind(s_, gl, w_) for s_ in fam) for w_ in ('v', 'v2', 'both'))
    diff = sum(1 for s_ in fam if blind(s_, colg + wkg, 'v') != blind(s_, colg + wkg, 'both'))
    print('   %-26s n=%5d blind (v, v2, both):  %s ;  sets where v-blind differs from both-blind: %d' % (nm, len(fam), out, diff))
# what remains
def content(s_): return tuple(sorted(old[r].kind for r in s_))
for nm, fam in [('pairs', pairs), ('colourless threes', threes)]:
    rem = [s_ for s_ in fam if blind(s_, colg + wkg, 'both')]
    print('   %s blind to colour and weak in both frames: %d; by content (top 14):' % (nm, len(rem)), Counter(content(s_) for s_ in rem).most_common(14))
    print('        T and T2 and m2(v), m2(v2) of the remaining sets:', Counter((T(add(*[fr1[r] for r in s_])), T(add(*[fr2[r] for r in s_]))) for s_ in rem).most_common(10))
    cw = [s_ for s_ in fam if sum(old[r].T3 for r in s_) == 0 and all(sum(col(r)[i] for r in s_) == 0 for i in (0, 1))]
    print('        colourless and T3 = 0:', len(cw), ' equal to the blind sets:', set(map(tuple, cw)) == set(map(tuple, rem)) if nm == 'pairs' else (len(cw), len(rem)))
# v2 as an extra quantity on the remaining threes
V2 = lambda st: add(*[fr2[r] for r in st]); V1 = lambda st: add(*[fr1[r] for r in st])
rem3 = [st for st in threes if blind(st, colg + wkg, 'both')]
print('   colourless threes with T3 = 0 (the weak-blind ones):', len(rem3), ' T2 values', Counter(T(V2(st)) for st in rem3), ' m2(v2) values', Counter(m2(V2(st)) for st in rem3))
print('   all colourless threes: T2 values', sorted(Counter(T(V2(st)) for st in threes).items()), ' m2(v2) values', sorted(Counter(m2(V2(st)) for st in threes).items()))
print('   (content, T, T2, m2(v), m2(v2)) of the weak-blind colourless threes:', sorted({(content(st), T(V1(st)), T(V2(st)), m2(V1(st)), m2(V2(st))) for st in rem3}))
# single roots blind to colour and weak (both frames): which kinds
sing = [r for r in R if blind((r,), colg + wkg, 'both')]
print('   single roots blind to colour and weak (both frames):', len(sing), Counter(tk[r].kind for r in sing), ' older kinds', Counter(old[r].kind for r in sing))
# ---------------- 4b. down and up terms: ratio over the three generations
print('\n4b. down and up (tick labels): per pair and product, the ratio of the largest to the smallest nonzero |value| over the three generations (all colour / weak states included)')
for tn in ['lepton', 'down', 'up']:
    for i in range(8):
        rs = []
        for p in sorted(hp):
            P = places(hp[p]); vals = []
            for a, b_, h in trip[tn]:
                hh = h if kind(h) == 'L' else neg(h)
                if places(hh) != P: continue
                pa, pb = prods(a, h), prods(b_, h)
                vals.append((pa if i < 4 else pb)[i % 4])
            nz = [abs(x) for x in vals if x != 0]
            rs.append(round(max(nz) / min(nz), 2) if nz else None)
        print('   %-7s %-18s per pair ratio (max|.|/min nonzero |.|): %s' % (tn, ('a: ' if i < 4 else 'b: ') + names[i % 4], rs))
# ---------------- J on the ten
print('\n5b. fixed points among the ten neutral joining roots:')
print('   fixed by C4:', [p for p in sorted(hp) if ap(C4, hp[p]) == hp[p]], ' fixed by C4p = J C4 J:', [p for p in sorted(hp) if ap(C4p, hp[p]) == hp[p]], ' charged partners J h_P fixed by C4:', [p for p in sorted(hp) if ap(C4, Jr[hp[p]]) == Jr[hp[p]]])
print('   frames of the ten: pair, (T, m2(v), T2, m2(v2)), and of J h_P:', {p: ((T(fr1[hp[p]]), m2(fr1[hp[p]]), T(fr2[hp[p]]), m2(fr2[hp[p]])), (T(fr1[Jr[hp[p]]]), m2(fr1[Jr[hp[p]]]), T(fr2[Jr[hp[p]]]), m2(fr2[Jr[hp[p]]]))) for p in sorted(hp)})
print('   the pairs singled out by m2(v) of the ten (run 1977): {1,4} pure time, {2,3} space-like; m2(v2) of the ten by pair:', {p: m2(fr2[hp[p]]) for p in sorted(hp)}, ' |s2|^2:', {p: int(s2(fr2[hp[p]])) for p in sorted(hp)})
