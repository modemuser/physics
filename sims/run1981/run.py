"""Run 1981: the ring of three and the ring of five as frames; three generations. Exact. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import physics.tick as Tk, physics.frame as F, physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, inner, THETA
R = list(ROOTS)
ap = lambda M, r: tuple(int(x) for x in M @ np.array(r))
add = lambda *vs: tuple(map(sum, zip(*vs))); neg = lambda v: tuple(-x for x in v)
W = Tk.tick_matrix(); Wi = np.rint(np.linalg.inv(W)).astype(np.int64)
C4 = Tk.turn_of_four()
th = [np.array(THETA, dtype=np.int64)]
for t in range(1, 30): th.append(Wi @ th[-1])
G = {r: Tk.bits(r) for r in R}
vec = lambda w: sum((int(w[t]) * th[t] for t in range(30)), np.zeros(8, dtype=np.int64))
ip = lambda u, v: int(np.asarray(u) @ CARTAN @ np.asarray(v))
q = lambda N, j: [N * (t % N == j) - 1 for t in range(30)]
B1 = vec([1] * 30); B2 = vec([(-1) ** t for t in range(30)])
B3 = [vec(q(3, j)) for j in range(3)]; B5 = [vec(q(5, j)) for j in range(5)]
B3s = vec([(0, 1, -1)[t % 3] for t in range(30)])
gens = {r: Tk.generations(r) for r in R}
fr_of = lambda r, B: tuple(ip(x, B) for x in gens[r])
tk = {r: Lb.tick_frame_label(r) for r in R}; old = {r: Lb.old_label(r) for r in R}
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
dot = lambda u, v: sum(x * y for x, y in zip(u, v)) - T(u) * T(v)
def kind3(v):
    if not any(v): return 'zero'
    return 'time' if m2(v) > 0 else 'space' if m2(v) < 0 else 'null'
def ladder(v): s = sorted(v); return len({s[i + 1] - s[i] for i in range(3)}) == 1 and len(set(v)) == 4
# frames of every form on every root
FR = {'v1': {r: fr_of(r, B1) for r in R}, 'v2': {r: fr_of(r, B2) for r in R}}
for j in range(3): FR['v3_%d' % j] = {r: fr_of(r, B3[j]) for r in R}
FR['v3s'] = {r: fr_of(r, B3s) for r in R}
for j in range(5): FR['v5_%d' % j] = {r: fr_of(r, B5[j]) for r in R}
V3 = lambda r: [FR['v3_%d' % j][r] for j in range(3)]; V5 = lambda r: [FR['v5_%d' % j][r] for j in range(5)]
# --- Q(sqrt5) numbers as (a, b) = a + b sqrt5
c1 = (Fr(-1, 4), Fr(1, 4)); c2 = (Fr(-1, 4), Fr(-1, 4))        # cos 72, cos 144
def qs(x): return str(x[0]) if x[1] == 0 else '%s%s%s*sqrt5' % (x[0] if x[0] != 0 else '', '+' if x[1] > 0 and x[0] != 0 else '', x[1])
fl = lambda x: float(x[0]) + float(x[1]) * 5 ** .5
def herm(Va, Vb, N, m, f=dot):
    A = [0, 0, 0]
    for j in range(N):
        for k in range(N):
            d = min((j - k) % N, (k - j) % N); A[d] += f(Va[j], Vb[k])
    if N == 3: return (Fr(A[0]) - Fr(A[1], 2), Fr(0))
    cc = [c1, c2] if m == 1 else [c2, c1]
    return (Fr(A[0]) + A[1] * cc[0][0] + A[2] * cc[1][0], A[1] * cc[0][1] + A[2] * cc[1][1])
fM = lambda u, v: -dot(u, v)     # m^2-type: T T' - sum f g
def herm_m2(V, N, m): return herm(V, V, N, m, fM)
sgn = lambda x: 0 if x == (0, 0) else (1 if fl(x) > 0 else -1)
kindH = lambda r, VV, N, m: 'zero' if all(not any(v) for v in VV(r)) else {1: 'time', 0: 'null', -1: 'space'}[sgn(herm_m2(VV(r), N, m))]
print('1. frames of the ring of three and the ring of five on all 240 roots')
for nm in ['v1', 'v2', 'v3_0', 'v3s', 'v5_0', 'v5_1', 'v5_2', 'v5_3']:
    fs = FR[nm]
    print('  real form %-5s: kinds %s; ladders %d; own time T values %s; zero frames %d' % (nm, dict(Counter(kind3(fs[r]) for r in R)), sum(ladder(fs[r]) for r in R), sorted(Counter(T(fs[r]) for r in R).items()), sum(1 for r in R if not any(fs[r]))))
print('  Hermitian (sum over lags with cos(2 pi m lag/N); m^2_H = T T - sum f f summed that way), kinds over 240:')
print('    ring 3, m=1:', dict(Counter(kindH(r, V3, 3, 1) for r in R)), ' ladders in any component:', sum(any(ladder(v) for v in V3(r)) for r in R))
for m in (1, 2): print('    ring 5, m=%d:' % m, dict(Counter(kindH(r, V5, 5, m) for r in R)), ' ladders in any component:', sum(any(ladder(v) for v in V5(r)) for r in R))
print('    m^2_H values ring 3:', sorted(Counter(qs(herm_m2(V3(r), 3, 1)) for r in R).items())[:20])
for m in (1, 2): print('    m^2_H values ring 5 m=%d:' % m, sorted(Counter(qs(herm_m2(V5(r), 5, m)) for r in R).items(), key=lambda x: x[0])[:24])
# C4 fixed/moving check: own time T_j and its Hermitian
print('  ring 3 own times T_j (j=0,1,2): values over 240:', sorted(Counter(tuple(T(v) for v in V3(r)) for r in R).items())[:20])
# colour
print('  ring of three against the tick colour class (kind of colour: 1 colourless, 3, 3b, 8): frames zero / values')
byc = defaultdict(list)
for r in R: byc[tk[r].colour].append(r)
for c_, rs in sorted(byc.items()):
    print('    colour %-3s n=%3d: ring-3 frame zero for %d; Hermitian kinds %s; m^2_H %s; T_j patterns %s' % (c_, len(rs), sum(all(not any(v) for v in V3(r)) for r in rs), dict(Counter(kindH(r, V3, 3, 1) for r in rs)), sorted({qs(herm_m2(V3(r), 3, 1)) for r in rs}), sorted({tuple(T(v) for v in V3(r)) for r in rs})[:8]))
    print('         ring-5 frame zero for %d; ring-5 T_j patterns (first 6) %s' % (sum(all(not any(v) for v in V5(r)) for r in rs), sorted({tuple(T(v) for v in V5(r)) for r in rs})[:6]))
# places
def places(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    if l is None: return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}; pn = lambda p: ''.join(PN[i] for i in sorted(p))
pl = {r: places(r) for r in R}
single = [r for r in R if pl[r] is not None and len(pl[r]) == 1]
print('  roots with a single-place label:', len(single), ' pair label:', sum(1 for r in R if pl[r] is not None and len(pl[r]) == 2), ' none:', sum(1 for r in R if pl[r] is None))
print('  ring 5 against the place: for each (tick kind, T3, Y) class with single places, is (T_j pattern, m^2_H1, m^2_H2) a function of the place?')
cls = defaultdict(lambda: defaultdict(set))
for r in single:
    l = tk[r]; cls[(l.kind, str(l.T3), str(l.Y), l.colour)][pn(pl[r])].add((tuple(T(v) for v in V5(r)), qs(herm_m2(V5(r), 5, 1)), qs(herm_m2(V5(r), 5, 2))))
for k_, d in sorted(cls.items())[:60]:
    allv = [s for s in d.values()]
    print('    %-30s places %s; per place #values %s; same value-set at all places: %s; example %s' % (k_, sorted(d), [len(s) for s in d.values()], len({frozenset(s) for s in allv}) == 1, [(p, sorted(s)[:1]) for p, s in sorted(d.items())][:5]))
# ---- 3. clock
print('\n3. the ring of five as a clock on the places')
W6 = np.linalg.matrix_power(W, 6)
print('  f5_j(W^6 a) = f5_(j+1)(a) on all 240 and j:', all(ip(ap(W6, r), B5[j]) == ip(r, B5[(j + 1) % 5]) for r in R for j in range(5)), '; f3_j(W^6 a) = f3_j(a) (6 = 0 mod 3):', all(ip(ap(W6, r), B3[j]) == ip(r, B3[j]) for r in R for j in range(3)))
mv = Counter()
for r in single:
    s_ = ap(W6, r)
    if pl[s_] is not None and len(pl[s_]) == 1: mv[(pn(pl[r]), pn(pl[s_]))] += 1
print('  W^6 on single places (place -> place: count):', sorted(mv.items()))
mv1 = Counter()
Wm = np.linalg.matrix_power(W, 1)
for r in single:
    s_ = ap(W, r)
    if pl[s_] is not None and len(pl[s_]) == 1: mv1[(pn(pl[r]), pn(pl[s_]))] += 1
print('  W (one tick) on single places:', sorted(mv1.items()))
print('  W^6 commutes with C4:', (W6 @ C4 == C4 @ W6).all(), ' W commutes with C4:', (W @ C4 == C4 @ W).all())
# own time of ring-5 complex form: Z = sum_j zeta^j f5_j; shift
print('  own-time 5-vector T5(a) = (T of v5_j, j=0..4): for the 5 W^6-images of a root a in place 0 (is the 5-vector cyclically shifted? place in the image):')
shown = 0
for r in single:
    if pl[r] == frozenset([0]) and tk[r].kind == 'L' and shown < 2:
        shown += 1; x = r
        for s in range(5):
            print('     W^%d: place %s, T5 =' % (6 * s, pn(pl[x]) if pl[x] else None), tuple(T(v) for v in V5(x)), ' kind', tk[x].kind, 'charge', tk[x].charge)
            x = ap(W6, x)
# generation-resolved: T5(a)[j] as a function of (j - place)?

# is T5 (own-time 5-vector of the frame) covariant under the clock? compare the sets of T5 vectors of one class between places, up to a cyclic shift or a reflection
def cls_of(r): l = tk[r]; return (l.kind, str(l.T3), str(l.Y), l.colour)
bycp = defaultdict(lambda: defaultdict(set))
for r in single: bycp[cls_of(r)][list(pl[r])[0]].add(tuple(T(v) for v in V5(r)))
shift = lambda v, s: tuple(v[(i - s) % 5] for i in range(5)); refl = lambda v, s: tuple(v[(s - i) % 5] for i in range(5))
cnt = Counter()
for c_, d in bycp.items():
    for p in range(5):
        q_ = (p + 1) % 5
        if p in d and q_ in d:
            sh = [s for s in range(5) if {shift(v, s) for v in d[p]} == d[q_]]
            rf = [s for s in range(5) if {refl(v, s) for v in d[p]} == d[q_]]
            cnt[('cyclic shift' if sh else 'reflection' if rf else 'neither')] += 1
print('  T5 vectors of a class at place p vs place p+1: related by', dict(cnt))
sh_by = Counter()
for c_, d in bycp.items():
    for p in range(5):
        q_ = (p + 1) % 5
        if p in d and q_ in d:
            sh_by[(c_[0], tuple(s for s in range(5) if {shift(v, s) for v in d[p]} == d[q_]))] += 1
print('  shift amounts found (kind, shifts): ', sorted(sh_by.items(), key=str))
# the unframed ring-5 phase: Z = sum zeta^j f5_j; under W: f5_j(W a) = f5_(j+1)(a) and place(Wa) = place(a) + 1
print('  f5_j(W a) = f5_(j+1)(a):', all(ip(ap(W, r), B5[j]) == ip(r, B5[(j + 1) % 5]) for r in R for j in range(5)), ' (one tick moves the ring index and the place by one; N = 5)')
print('  ring 5 components f5_j(a) of the roots with place p: is f5_(j+p) (j = 0..4) one 5-vector for all places of one class?')
byfp = defaultdict(lambda: defaultdict(set))
for r in single:
    p = list(pl[r])[0]; f5 = tuple(ip(r, B5[j]) for j in range(5))
    byfp[cls_of(r)][p].add(f5)
okc = Counter()
for c_, d in byfp.items():
    for sgn_ in (1, -1):
        base = None; ok = True
        for p, s_ in d.items():
            sh_ = {tuple(v[(j + sgn_ * p) % 5] for j in range(5)) for v in s_}
            if base is None: base = sh_
            elif sh_ != base: ok = False
        okc[(sgn_, ok)] += 1
print('  classes where f5_(j + p) (sign +1) or f5_(j - p) (sign -1) is the same set at all places:', dict(okc))
# --- 2. mass triples
print('\n2. three generations: triples a + b + h = 0 on the pairs holding X (tick labels)')
kind = lambda r: tk[r].kind
ten = [r for r in R if kind(r) == 'L' and tk[r].charge == 0]; nbar = [r for r in R if kind(r) == 'Lbar' and tk[r].charge == 0]
hp = {pn(pl[r]): r for r in ten}; assert len(hp) == 10; Tn = set(ten) | set(nbar)
terms = {'lepton': ([r for r in R if kind(r) == 'L' and tk[r].charge == -1], [r for r in R if kind(r) == 'e^c']),
         'down': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(-1, 3)], [r for r in R if kind(r) == 'd^c']),
         'up': ([r for r in R if kind(r) == 'Q' and tk[r].charge == Fr(2, 3)], [r for r in R if kind(r) == 'u^c'])}
trip = defaultdict(list)
for tn, (La, Rb) in terms.items():
    for a in La:
        for b_ in Rb:
            h = neg(add(a, b_))
            if h in Tn: trip[tn].append((a, b_, h))
print('  triples:', {k_: len(v) for k_, v in trip.items()})
def cidx(r):
    y = Lb._y(r, Lb.CS5); w = [y[i] - sum(y[:3]) / 3 for i in range(3)]
    return max(range(3), key=lambda i: w[i]) if tk[r].colour == '3' else min(range(3), key=lambda i: w[i]) if tk[r].colour == '3b' else None
PRODN = ['steady', 'two', 'three', 'five_m1', 'five_m2']
def prods(a, h):
    return (dot(FR['v1'][a], FR['v1'][h]), dot(FR['v2'][a], FR['v2'][h]), herm(V3(a), V3(h), 3, 1), herm(V5(a), V5(h), 5, 1), herm(V5(a), V5(h), 5, 2))
Q5 = lambda x: x if isinstance(x, tuple) else (Fr(x), Fr(0))
def q5mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def q5inv(x): n = x[0] ** 2 - 5 * x[1] ** 2; return (x[0] / n, -x[1] / n)
phi = (Fr(1, 2), Fr(1, 2))
def phipow(n):
    x = (Fr(1), Fr(0)); base = phi if n >= 0 else q5inv(phi)
    for _ in range(abs(n)): x = q5mul(x, base)
    return x
def phi_power(x):
    if x == (0, 0): return None
    for n in range(-12, 13):
        for s in (1, -1):
            if x == tuple(s * y for y in phipow(n)): return ('+' if s > 0 else '-', n)
    return None
ALL = frozenset(range(5)); X = 4
mirr = {0: 'm14', 3: 'm14', 1: 'm23', 2: 'm23', 4: 'X'}
# collect: key (term, pair name, colour index of a) -> {generation place: [10 value sets]}
tab = defaultdict(lambda: defaultdict(lambda: [set() for _ in range(10)])); ex = {}
for tn in ('lepton', 'down'):
    for a, b_, h in trip[tn]:
        hh = h if kind(h) == 'L' else neg(h); P = pl[hh]
        if X not in P: continue
        kk = list(pl[a])[0] if len(pl[a]) == 1 else list(pl[b_])[0]
        pa, pb = prods(a, h), prods(b_, h); key = (tn, pn(P), cidx(a) if tn == 'down' else None)
        for i in range(5): tab[key][kk][i].add(Q5(pa[i])); tab[key][kk][5 + i].add(Q5(pb[i]))
        ex[(key, kk)] = (a, b_, h)
sep1 = []; seen_pairs = defaultdict(list)
print('  (lepton: no colour; down: colour index of the left state c). Per product: value on each generation; SEP3 = three different values.')
for key in sorted(tab, key=str):
    tn, p, c = key; gl = sorted(tab[key])
    print('  -- %s, h on pair %s, colour %s, generations %s: values of products (a=left, b=right)' % (tn, p, c, [PN[g] for g in gl]))
    for i in range(10):
        role = ('a ' if i < 5 else 'b ') + PRODN[i % 5]
        vs = [sorted(tab[key][g][i]) for g in gl]; one = all(len(v) == 1 for v in vs)
        txt = '  '.join('%s:{%s}' % (PN[g], ','.join(qs(x) for x in v)) for g, v in zip(gl, vs))
        flag = ''
        if one:
            vv = [v[0] for v in vs]; flag = '  distinct=%d' % len(set(vv))
            if len(set(vv)) == 3: flag += ' SEP3'; sep1.append((tn, p, c, role, tuple(gl), tuple(vv)))
        print('      %-14s %s%s' % (role, txt, flag))
    singles = [i for i in range(10) if all(len(tab[key][g][i]) == 1 for g in gl)]
    pf = []
    for ii in range(len(singles)):
        for jj in range(ii + 1, len(singles)):
            i, j = singles[ii], singles[jj]
            tups = [(next(iter(tab[key][g][i])), next(iter(tab[key][g][j]))) for g in gl]
            if len(set(tups)) == 3 and len({x[0] for x in tups}) < 3 and len({x[1] for x in tups}) < 3: pf.append((i, j))
    seen_pairs[key] = pf
print('\n  pairs of products (neither separating alone) whose pair of values takes 3 different values on the generations, per key:')
for k_, v in seen_pairs.items(): print('    ', k_, [(PRODN[i % 5] + ('a' if i < 5 else 'b'), PRODN[j % 5] + ('a' if j < 5 else 'b')) for i, j in v][:20], 'count', len(v))
print('\n  SEP3 products (term, pair, colour, product, gens, values, max/min |value|, ratios that are +-phi^n):')
for tn, p, c, role, gl, vv in sep1:
    nz = all(x != (0, 0) for x in vv)
    rat = round(max(abs(fl(x)) for x in vv) / min(abs(fl(x)) for x in vv), 4) if nz else 'has 0'
    pw = [(i, j, phi_power(q5mul(vv[i], q5inv(vv[j])))) for i in range(3) for j in range(3) if i != j and nz]
    print('    %-6s %-3s c=%s %-14s %s %s ratio %s phi-ratios %s' % (tn, p, c, role, [PN[g] for g in gl], [qs(x) for x in vv], rat, [(PN[gl[i]], PN[gl[j]], w) for i, j, w in pw if w and w[1] != 0]))
print('\n  by kind, how many (pair, colour) cases have a single product with 3 different values:', Counter((tn, role) for tn, p, c, role, gl, vv in sep1))
print('  cases per kind in total:', Counter(k_[0] for k_ in tab))
# mirror
print('\n  mirrors 1~4, 2~3: per case, products whose value SET is the same on the two mirror-identified generations (and differs between classes):')
for key in sorted(tab, key=str):
    gl = sorted(tab[key]); out = []
    for i in range(10):
        cl = defaultdict(set)
        for g in gl: cl[mirr[g]].add(frozenset(tab[key][g][i]))
        if all(len(s) == 1 for s in cl.values()): out.append((i, len({next(iter(s)) for s in cl.values()})))
    print('    %-22s gens %s mirror-constant products (index, distinct classes): %s' % (key, [PN[g] for g in gl], out))
# up
print('\n  up: left on place p, right on place q, h on the pair {p, q} (the generations are the pair); values per ordered (p, q), per colour of left:')
upt = defaultdict(lambda: [set() for _ in range(10)])
for a, b_, h in trip['up']:
    hh = neg(h); pa, pb = prods(a, h), prods(b_, h)
    key = (list(pl[a])[0], list(pl[b_])[0], cidx(a))
    for i in range(5): upt[key][i].add(Q5(pa[i])); upt[key][5 + i].add(Q5(pb[i]))
print('   ordered (p,q) cases:', len({(k_[0], k_[1]) for k_ in upt}), ' with colour:', len(upt), ' single-valued per case:', all(len(s) == 1 for v in upt.values() for s in v))
for (p, q) in [(a_, X) for a_ in range(4)] + [(X, a_) for a_ in range(4)]:
    print('    left %s right %s (colour 0):' % (PN[p], PN[q]), {PRODN[i % 5] + ('a' if i < 5 else 'b'): qs(next(iter(upt[(p, q, 0)][i]))) for i in range(10) if (p, q, 0) in upt})
for rl, pairs_ in (('left on g, right on X', [(g, X) for g in range(4)]), ('left on X, right on g', [(X, g) for g in range(4)])):
    print('   ', rl, ': per product, values over g = 1,2,3,4, distinct count, mirror classes (1~4),(2~3) equal?')
    for i in range(10):
        vv = [next(iter(upt[(p, q, 0)][i])) if (p, q, 0) in upt else None for p, q in pairs_]
        if None in vv: continue
        print('       %-14s %s distinct %d; 1=4: %s, 2=3: %s' % (('a ' if i < 5 else 'b ') + PRODN[i % 5], [qs(x) for x in vv], len(set(vv)), vv[0] == vv[3], vv[1] == vv[2]))
# frames of L, R, h
print('\n  ring-5 frames (components j=0..4, each the four f_i) and own times of left a, right b, joining h; lepton, h on pair 1X, one triple per generation:')
for (key, g), (a, b_, h) in sorted(ex.items(), key=str):
    if key[0] == 'lepton' and key[1] == '1X':
        print('    generation', PN[g], ': a', tk[a].kind, ' b', tk[b_].kind, ' h', h)
        for nm_, x in (('a', a), ('b', b_), ('h', h)):
            print('       %s: T5 = %s ; v5_j = %s ; v1 = %s ; v2 = %s ; m2H5(m=1,2) = %s, %s ; m2H3 = %s' % (nm_, tuple(T(v) for v in V5(x)), V5(x), FR['v1'][x], FR['v2'][x], qs(herm_m2(V5(x), 5, 1)), qs(herm_m2(V5(x), 5, 2)), qs(herm_m2(V3(x), 3, 1))))
# ---- 4. Gram
print('\n4. Gram of the eight real frames (v1, v2, v3_0, v3s, v5_0..v5_3) of a root')
names = ['v1', 'v2', 'v3_0', 'v3s', 'v5_0', 'v5_1', 'v5_2', 'v5_3']
gram = lambda r: tuple(dot(FR[names[i]][r], FR[names[j]][r]) for i in range(8) for j in range(i, 8))
ent = [(names[i], names[j]) for i in range(8) for j in range(i, 8)]
print('  entries same for the four generations C4^i a on all 240:', all(len({gram(x) for x in gens[r]}) == 1 for r in R))
print('  entries constant over all 240 roots:', [ent[k] for k in range(36) if len({gram(r)[k] for r in R}) == 1])
# places
print('  within a (tick kind, T3, Y, colour) class of single-place roots: entries not constant over the places, by kind')
byk = defaultdict(lambda: defaultdict(set))
for r in single: byk[(tk[r].kind)][(tk[r].T3, tk[r].Y, tk[r].colour)].add(r)
for kd, cs in sorted(byk.items()):
    varies = set(); const_all = set(range(36))
    for cl_, rs in cs.items():
        byp = defaultdict(set)
        for r in rs: byp[list(pl[r])[0]].add(gram(r))
        if len(byp) < 2: continue
        for k in range(36):
            sets = [frozenset(x[k] for x in s) for s in byp.values()]
            if len(set(sets)) > 1: varies.add(k)
    print('    %-12s classes %2d: varies with place: %s' % (kd, len(cs), [ent[k] for k in sorted(varies)]))
# generation structure under older labels: check constant over the 4 generations (older labels) per kind: done by C4 invariance above.
# ---- 5
print('\n5. sizes: golden ratio and geometric ratios among the SEP3 values:')
geo = []
for tn, p, c, role, gl, vv in sep1:
    if any(x == (0, 0) for x in vv): continue
    for perm in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]:
        x, y, z = (vv[i] for i in perm)
        if q5mul(y, y) == q5mul(x, z): geo.append((tn, p, c, role, [PN[gl[i]] for i in perm], [qs(vv[i]) for i in perm]))
print('  geometric triples (y^2 = x z) among SEP3 values:', len(geo), geo[:6])
allv = {x for key in tab for g in tab[key] for i in range(10) for x in tab[key][g][i] if x != (0, 0)} | {x for v in upt.values() for s_ in v for x in s_ if x != (0, 0)}
irr = [x for x in allv if x[1] != 0]
print('  distinct nonzero product values:', len(allv), ' with sqrt5 part:', len(irr))
print('  products (x, y) of values with a ratio +-phi^n, n != 0 (over all pairs of values in one case):')
cnt = Counter()
for key in tab:
    for i in range(10):
        vs = [x for g in tab[key] for x in tab[key][g][i] if x != (0, 0)]
        for x in vs:
            for y in vs:
                w = phi_power(q5mul(x, q5inv(y)))
                if w and w[1] != 0: cnt[(key[0], PRODN[i % 5], w)] += 1
print('  ', sorted(cnt.items(), key=str)[:30])
print('  norms a^2 - 5 b^2 of the sqrt5-values (a unit has norm +-1 times a rational square factor):', sorted({str(x[0] ** 2 - 5 * x[1] ** 2) for x in irr})[:20])
print('  m^2_H ring 5 over 240 roots: ratios that are +-phi^n:', sum(1 for r in R for r2 in R[:0]))
# ---------------- 6. supplements
print('\n6. supplements')
matter = set(Lb.matter_roots())
for nm in ('v5_1', 'v5_2', 'v3_0'):
    lad = {r for r in R if ladder(FR[nm][r])}
    print('  ladders of %s: %d; equal to the 128 matter roots (older labels): %s; subset of matter: %s; steps %s; ladder of v1 = same set as v5_1: %s' % (nm, len(lad), lad == matter, lad <= matter, Counter(sorted(FR[nm][r])[1] - sorted(FR[nm][r])[0] for r in lad), lad == {r for r in R if ladder(FR['v1'][r])}))
for r in [r for r in R if ladder(FR['v5_1'][r])][:3]: print('     example', old[r].kind, old[r].generation, 'v1', FR['v1'][r], 'v5_1', FR['v5_1'][r], 'v5_2', FR['v5_2'][r], 'v5_0', FR['v5_0'][r], 'v5_3', FR['v5_3'][r])
print('  v5_1 + v5_2 + v5_0 + v5_3 + v5_4 = 0 so v5_4 is dependent; relation of v5_1, v5_2 to v1 on the matter roots (v5_j = a v1 + b?):', Counter(tuple(x - 5 * y for x, y in zip(FR['v5_1'][r], FR['v1'][r])) == tuple(FR['v5_1'][r][0] - 5 * FR['v1'][r][0] for _ in range(4)) for r in matter))
print('  null v3s count', sum(kind3(FR['v3s'][r]) == 'null' for r in R), ' kinds by tick colour:', Counter((tk[r].colour, kind3(FR['v3s'][r])) for r in R))
print('  raw ring-3 components f3_j(a) = <a,b3_j> by tick colour (values of the triple (f3_0, f3_1, f3_2)):')
for c_, rs in sorted(byc.items()): print('     colour', c_, sorted(Counter(tuple(ip(r, B3[j]) for j in range(3)) for r in rs).items())[:12])
print('  ring-3 frame zero on which roots (tick kind, colour):', Counter((tk[r].kind, tk[r].colour) for r in R if all(not any(v) for v in V3(r))))
print('  colourless roots with ring-3 frame nonzero:', sum(1 for r in R if tk[r].colour == '1' and any(any(v) for v in V3(r))), 'by kind', Counter(tk[r].kind for r in R if tk[r].colour == '1' and any(any(v) for v in V3(r))))
print('  f3_j(a) for colourless roots is constant in j? (i.e. ring-3 blind):', Counter(len({ip(r, B3[j]) for j in range(3)}) for r in R if tk[r].colour == '1'))
print('  f3_j on colour roots: is f3_j(a) a clock on the three colour states? sample: for the 3 colour states of u^c at place 4(X), (f3_0,f3_1,f3_2) and own times T3_j:')
for r in R:
    if tk[r].kind == 'u^c' and pl[r] == frozenset([4]): print('     colour idx', cidx(r), 'f3', tuple(ip(r, B3[j]) for j in range(3)), 'T3_j', tuple(T(v) for v in V3(r)), 'm2H3', qs(herm_m2(V3(r), 3, 1)))
# ring-level invariants varying with place inside a class
print('  ring-level invariants (m2 of v1, v2, ring-3 Hermitian, ring-5 Hermitian m=1,2) by place inside each class (single places): varies?')
inv = {'m2(v1)': lambda r: m2(FR['v1'][r]), 'm2(v2)': lambda r: m2(FR['v2'][r]), 'm2H3': lambda r: herm_m2(V3(r), 3, 1), 'm2H5_1': lambda r: herm_m2(V5(r), 5, 1), 'm2H5_2': lambda r: herm_m2(V5(r), 5, 2), 'T(v1)': lambda r: T(FR['v1'][r]), 'T(v2)': lambda r: T(FR['v2'][r]), 'sum T5': lambda r: tuple(sorted(T(v) for v in V5(r)))}
for nm, f in inv.items():
    var = 0; tot = 0
    for c_, d in bycp.items():
        pass
    byc2 = defaultdict(lambda: defaultdict(set))
    for r in single: byc2[cls_of(r)][list(pl[r])[0]].add(f(r))
    for c_, d in byc2.items():
        if len({frozenset(s) for s in d.values()}) > 1: var += 1
        tot += 1
    print('     %-8s varies with place in %d of %d classes' % (nm, var, tot))
print('  entries of the 8x8 Gram constant over places within a class, per kind (complement of the long list above):')
for kd, cs in sorted(byk.items()):
    const = set(range(36))
    for cl_, rs in cs.items():
        byp = defaultdict(set)
        for r in rs: byp[list(pl[r])[0]].add(gram(r))
        for k in range(36):
            if len({frozenset(x[k] for x in s) for s in byp.values()}) > 1: const.discard(k)
    print('     %-8s constant over places: %s' % (kd, [ent[k] for k in sorted(const)]))
