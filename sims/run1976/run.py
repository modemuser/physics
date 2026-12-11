"""Run 1976: the machine's day in the observer's charges and in the tick's own labels. Exact. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import json, itertools
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import physics.frame as F, physics.labels as Lb, physics.tick as Tk
from physics.e8 import ROOTS, inner, act, CARTAN, S
R = list(ROOTS); IDX = {r: i for i, r in enumerate(R)}
b = np.array(Tk.day_vector(), dtype=np.int64); print('b =', tuple(b), '<b,b> =', inner(b, b))
gN = np.array(json.load(open('sims/run1937/results.json'))['gN_matrix'], dtype=np.int64)
gNi = np.rint(np.linalg.inv(gN)).astype(np.int64)
assert (gN @ gNi == np.eye(8, dtype=np.int64)).all()
ap = lambda M, r: tuple(int(x) for x in M @ np.array(r))
old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
f = {r: inner(r, b) for r in R}
# which direction carries? old(M r) == tick(r) in Y, T3, colour class
def agree(M):
    ok = 0
    for r in R:
        s = ap(M, r); o = old[s]; t = tk[r]
        col = {(0,0):'1'}.get(o.colour)
        ok += (o.Y == t.Y and o.T3 == t.T3)
    return ok
print('agreement Y,T3: old(gN r)~tick(r):', agree(gN), ' old(gN^-1 r):', agree(gNi))
G = gN if agree(gN) == 240 else gNi
# colour class check
def cclass(l):
    p = l.colour
    if p == (0,0): return '1'
    return 'c'
print('gN maps roots to roots:', all(ap(G, r) in IDX for r in R))
# ---------- 1. b in older charges
e = lambda k: np.array([int(i == k-1) for i in range(8)])
Cn = np.array(CARTAN, dtype=np.int64)
# linear forms as vectors in the root space (inner(x, u) = x^T CARTAN u); find u from values on basis roots
def vec_of_form(fn, basis=[e(k) for k in range(1,9)]):
    vals = [fn(tuple(int(x) for x in v)) for v in basis]
    # form(x) = c . x ; vector u with CARTAN u = c  -> u = CARTAN^-1 c
    c = sp.Matrix([sp.Rational(v.numerator, v.denominator) if isinstance(v, Fr) else sp.Integer(v) for v in vals])
    return sp.Matrix(Cn.tolist()).inv() * c
Cs = sp.Matrix(Cn.tolist())
ip = lambda u, v: (sp.Matrix(u).T * Cs * sp.Matrix(v))[0]
def lin_check(fn):  # is fn linear on the 240 roots? compare with its linear extension from simple roots
    c = [fn(tuple(int(x) for x in e(k))) for k in range(1, 9)]
    return all(sum(Fr(ci) * x for ci, x in zip(c, r)) == fn(r) for r in R)
Yf = lambda r: old[r].Y; T3f = lambda r: old[r].T3; p1 = lambda r: Lb.labels_p(r)[0]; p2 = lambda r: Lb.labels_p(r)[1]; p3 = lambda r: Lb.labels_p(r)[2]
print('linear on all 240 roots (older Y, T3, p1, p3):', [lin_check(g) for g in (Yf, T3f, p1, p3)])
matter = Lb.matter_roots()
def BL(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    base = {'u': Fr(1,3), 'd': Fr(1,3), 'u^c': Fr(-1,3), 'd^c': Fr(-1,3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(k)
    return None if base is None else s * base
BLd = {r: BL(old[r]) for r in matter}
print('B-L known on', sum(v is not None for v in BLd.values()), 'of', len(matter), 'matter roots')
gen = lambda r: old[r].generation
# fit f = a Y + b T3 + c1 p1 + c3 p3 + d BL + generation part (as linear in c6,c7,c8 = node coefficients) on the 128 matter roots
a_, b_, c1, c3, d_, g6, g7, g8 = sp.symbols('a b c1 c3 d g6 g7 g8')
rows = []; rhs = []
for r in matter:
    if BLd[r] is None: continue
    q = lambda x: sp.Rational(x.numerator, x.denominator) if isinstance(x, Fr) else sp.Integer(x)
    rows.append([q(Yf(r)), q(T3f(r)), q(p1(r)), q(p3(r)), q(BLd[r]), r[5], r[6], r[7]]); rhs.append(f[r])
A = sp.Matrix(rows); y = sp.Matrix(rhs)
print('matter fit matrix rank', A.rank(), 'of 8 columns (Y, T3, p1, p3, B-L, c6, c7, c8)')
sol = sp.linsolve((A, y), [a_, b_, c1, c3, d_, g6, g7, g8]); print('f on 128 matter roots = a Y + b T3 + c1 p1 + c3 p3 + d (B-L) + g6 c6 + g7 c7 + g8 c8 :', sol)
# are w1,w2 (colour weights) = p1,p3? colour weight of the older labels: (p1,p3)
# Same fit on all 240 roots without B-L: Y,T3,p1,p3,c4?,... 
# B-L as a vector: from the fit of BL on matter in (Y,T3,p1,p3,c6,c7,c8 ... ) -- find a linear form agreeing with BL on matter
cols = sp.symbols('k0:8')
Bm = sp.Matrix([[sp.Integer(x) for x in r] for r in matter if BLd[r] is not None]); Bv = sp.Matrix([sp.Rational(BLd[r].numerator, BLd[r].denominator) for r in matter if BLd[r] is not None])
solB = sp.linsolve((Bm, Bv), list(cols)); print('B-L on matter is linear in the root coefficients:', solB)
cBL = list(solB)[0] if solB else None
# directions (vectors u, form(x) = <x,u>)
omega = lambda k: Cs.inv()[:, k-1]       # <x, omega_k> = c_k(x)  (coefficient of simple root k)
u_Y = omega(5) - sp.Rational(5,6)*omega(4)
u_T3 = sp.Matrix(e(2).tolist())/2 * 1   # T3 = p2/2 = <x, alpha_2>/2
u_c1 = sp.Matrix(e(1).tolist()); u_c3 = sp.Matrix(e(3).tolist())
u_BL = sum((cBL[k] * omega(k+1) for k in range(8)), sp.zeros(8, 1)) if cBL else None
bs = sp.Matrix(b.tolist())
print('<b,b> =', ip(bs, bs))
print('Gram of directions Y, alpha2, alpha1, alpha3, B-L:'); U = {'Y': u_Y, 'a2': u_T3*2, 'a1': u_c1, 'a3': u_c3, 'BL': u_BL}
for k1, v1 in U.items(): print('  ', k1, [ip(v1, v2) for v2 in U.values()])
# orthogonal decomposition: hyper (Y), alpha2 line, colour plane (a1,a3), B-L direction (orthogonalised), rest
def proj_sq(vs, x):
    M = sp.Matrix.hstack(*vs); G_ = M.T * Cs * M; rhs_ = M.T * Cs * x
    c = G_.inv() * rhs_; p = M * c; return ip(p, p), p
tot = 0; used = []
for name, vs in [('hypercharge Y', [u_Y]), ('weak alpha2', [U['a2']]), ('colour plane', [u_c1, u_c3]), ('B-L (after the above)', [u_BL])]:
    # orthogonalise the new directions against used ones
    new = []
    for v in vs:
        w = v
        for u_ in used + new:
            w = w - ip(w, u_)/ip(u_, u_) * u_ if ip(u_, u_) != 0 else w
        if ip(w, w) != 0: new.append(w)
    s, p = proj_sq(new, bs); used += new; tot += s
    print('  part of b along', name, ': squared length', s, ' fraction of 30:', s/30)
print('  rest:', 30 - tot, 'fraction', (30 - tot)/30)
s_, p_ = proj_sq([u_Y], bs); print('cos^2(b, older hypercharge) =', s_/30, ' <b,u_Y>=', ip(bs, u_Y), ' <u_Y,u_Y>=', ip(u_Y, u_Y))
# tick's own hypercharge direction: f = -6 Y_tick, so b/(-6) is its vector
uYt = bs/(-6); print('tick Y vector = -b/6; <.,.> =', ip(uYt, uYt))
# angle between tick hypercharge as carried by gN: gN b in the older labels?
bC = G @ b; print('gN b =', tuple(bC), ' <gN b, gN b> =', inner(bC, bC), ' (gN preserves the form)')
# the older Y direction vs gN-carried tick Y direction: old_label(G r).Y == tick(r).Y  => <G r, u_Y> = -<r,b>/6 => G^-1 u_Y = -b/6
chk = sp.Matrix((np.linalg.inv(G) @ np.array(u_Y.tolist(), dtype=object).astype(float).flatten()).tolist())
print('G^-1 u_Y vs -b/6 (float):', [float(x) for x in chk], [float(x) for x in uYt])
# T in the older charges vs f: sum over the four generations
Tl = lambda r: sum(F.frame(r))
# ---------- tick's own labels: T in tick charges. place = turning label tl
def ticklab(r):
    l = tk[r]; return (l.colour, l.T3, l.Y, str(l.generation))
Tt = Counter((tk[r].colour, tk[r].T3, tk[r].Y, Tl(r)) for r in matter)
print('tick labels: (colour class, T3, Y) -> own times on matter, number of distinct T per (class,T3,Y):')
byc = defaultdict(set)
for r in matter: byc[(tk[r].colour, tk[r].T3, tk[r].Y)].add(Tl(r))
for k, v in sorted(byc.items(), key=str): print('   ', k, sorted(v))
# linear fit of T in tick Y, T3 and colour weights w (from the five chi) and place
cs5 = [np.array(c) for c in Lb.CS5]; csb = [np.array(c) for c in Lb.CSB5]
y5 = lambda r: [Fr(inner(r, tuple(c)), 5) for c in Lb.CS5]
yb = lambda r: [Fr(inner(r, tuple(c)), 5) for c in Lb.CSB5]
q = lambda x: sp.Rational(x.numerator, x.denominator) if isinstance(x, Fr) else sp.Integer(x)
rows = [[q(v) for v in y5(r)] + [q(v) for v in yb(r)] for r in R]
rowsm = [[q(v) for v in y5(r)] + [q(v) for v in yb(r)] for r in matter]
print('(y_0..y_4, y\'_0..y\'_4) rank on 240 roots:', sp.Matrix(rows).rank(), '(ten forms in an 8-dim space: relations)')
# T on matter as linear form in the root coordinates -> express in the tick's ten forms; use Y, T3, w0,w1 (colour), and y'_a - mean
Ym = lambda r: tk[r].Y
def basis_tick(r):
    y = y5(r); yp = yb(r); w = [y[i] - sum(y[:3])/3 for i in range(3)]
    return [tk[r].Y, tk[r].T3, w[0], w[1]] + [yp[i] for i in range(5)]
Bt = sp.Matrix([[q(v) for v in basis_tick(r)] for r in R])
print('tick charge forms (Y, T3, w0, w1, y\'_0..y\'_4) rank on 240 roots:', Bt.rank())
yT = sp.Matrix([sp.Integer(Tl(r)) for r in matter]); Bm_ = sp.Matrix([[q(v) for v in basis_tick(r)] for r in matter])
cT = sp.symbols('t0:9'); solT = sp.linsolve((Bm_, yT), list(cT)); print('T on 128 matter = linear in (Y,T3,w0,w1,y\'_0..4)? :', solT)
# f on all 240 in the tick charges
print('f = -6 Y on all 240:', all(f[r] == -6*tk[r].Y for r in R))
# which linear forms: simplest: T = sum_i f(C4^i a) = <a, sum C4^-i b> = <a, 4 m>, m the part of b fixed by C4
C4 = Tk.turn_of_four(); C4i = np.rint(np.linalg.inv(C4)).astype(np.int64)
m4 = sum((np.linalg.matrix_power(C4i, i) @ b for i in range(4)), np.zeros(8, dtype=np.int64))
print('4m = sum C4^-i b =', tuple(m4), ' <4m,4m> =', inner(m4, m4), ' (T = <a, 4m> on every root)')
print('T = <a,4m> on 240 roots:', all(Tl(r) == inner(r, m4) for r in R))
# the vector 4m in tick's charge directions: components along b and the five chi's
print('<4m, b> =', inner(m4, b), ' cos^2(4m, b) =', Fr(inner(m4, b)**2, inner(m4, m4) * 30))
# expand T in tick charges on all 240 roots via the ten forms by least solution
Tfull = sp.Matrix([sp.Integer(Tl(r)) for r in R]); cT2 = sp.symbols('s0:9'); print('T on all 240 in (Y,T3,w0,w1,y\'_a):', sp.linsolve((Bt, Tfull), list(cT2)))
# ---------- 3. C4' both ways
W = Tk.tick_matrix(); W10 = np.linalg.matrix_power(W, 10)
cands = {"C4' = gN^-1 C4 gN": gNi @ C4 @ gN, "C4'' = gN C4 gN^-1": gN @ C4 @ gNi}
chi5 = [tuple(c) for c in Lb.CS5]
def perm_chi(M):  # does M permute the five chi (up to the scaling: vectors are 5 c_i)
    ims = [tuple(int(x) for x in M @ np.array(c)) for c in chi5]
    return all(i in chi5 for i in ims), [chi5.index(i) if i in chi5 else None for i in ims]
res3 = {}
for name, C4p in cands.items():
    print('---', name)
    o = 1; X = C4p.copy()
    while not (X == np.eye(8, dtype=np.int64)).all(): X = C4p @ X; o += 1
    print('  order', o, ' fixes b:', (C4p @ b == b).all(), ' permutes five chi:', perm_chi(C4p), ' C4p b =', tuple(C4p @ b))
    fr_ = {r: tuple(inner(ap(np.linalg.matrix_power(C4p, i), r), b) for i in range(4)) for r in R}
    cnst = [r for r in R if len(set(fr_[r])) == 1]; mat_c = [r for r in matter if len(set(fr_[r])) == 1]
    print('  frames of the form (f,f,f,f): all', len(cnst), 'of 240; matter', len(mat_c), 'of 128')
    non = [r for r in R if len(set(fr_[r])) != 1]
    print('  not of that form:', len(non), 'roots; tick kinds', sorted(Counter(tk[r].kind for r in non).items()), ' old kinds', sorted(Counter(old[r].kind for r in non).items()))
    print('  m^2 = T^2 - sum f^2 on the constant ones (12 f^2 expected for T=4f):', Counter((sum(fr_[r])**2 - sum(x*x for x in fr_[r]), fr_[r][0]) for r in mat_c).most_common(6))
    # W^10 on frames
    for lab, Cuse in (('C4', C4), (name, C4p)):
        d = Counter(); sp_ = Counter()
        for r in R:
            r2 = ap(W10, r)
            f1 = tuple(inner(ap(np.linalg.matrix_power(Cuse, i), r), b) for i in range(4)); f2 = tuple(inner(ap(np.linalg.matrix_power(Cuse, i), r2), b) for i in range(4))
            d[tuple(x - y for x, y in zip(f2, f1))] += 1
        print('  W^10 against frames under', lab, ': changes (f2-f1) distinct:', len(d), ' of which pure time (all four equal):', sum(v for k, v in d.items() if len(set(k)) == 1), 'of 240;', 'zero:', d.get((0,0,0,0), 0))
    res3[name] = C4p
print('W^10 order:', end=' ')
o = 1; X = W10.copy()
while not (X == np.eye(8, dtype=np.int64)).all(): X = W10 @ X; o += 1
print(o, ' fixes five chi:', perm_chi(W10))
# ---------- 4. W^10 against C4 on matter: time part and spatial part of the change
print('--- 4: W^10 against C4, matter roots: change of frame (time part dT, spatial part d(f_i - T/4))')
tab = Counter(); ex = {}
for r in matter:
    r2 = ap(W10, r); f1 = F.frame(r); f2 = F.frame(r2)
    dT = sum(f2) - sum(f1); ds = tuple(Fr(4*x - sum(f2), 4) - Fr(4*y - sum(f1), 4) for x, y in zip(f2, f1))
    tab[(dT, any(ds))] += 1
print('   (dT, spatial part changes?) counts:', sorted(tab.items()))
# orbit of a matter root under W^10 (3 roots) : own times
orb = Counter()
for r in matter:
    r2 = ap(W10, r); r3 = ap(W10, r2)
    orb[tuple(sorted((sum(F.frame(x)) for x in (r, r2, r3))))] += 1
print('   own times of the three roots of a W^10 orbit (matter):', sorted(orb.items())[:12], '...', len(orb), 'distinct')
spat = lambda r: tuple(Fr(4*x - sum(F.frame(r)), 4) for x in F.frame(r))
print('   spatial part equal across the W^10 orbit:', sum(1 for r in matter if spat(r) == spat(ap(W10, r))), 'of 128')
print('   W^10 keeps matter set:', all(ap(W10, r) in set(matter) for r in matter))
# clock and shift: exp(2 pi i T/24): T mod 24 along an orbit
mods = Counter(tuple((sum(F.frame(x)) - sum(F.frame(r))) % 24 for x in (ap(W10, r), ap(W10, ap(W10, r)))) for r in matter)
print('   (T(Wr)-T(r), T(W^2 r)-T(r)) mod 24 over matter:', sorted(mods.items()))
# ---------- 5. generations as directions (older labels)
print('--- 5: spatial vectors')
x_ = lambda n: n[0]+n[1]-n[2]-n[3]; y_ = lambda n: n[0]-n[1]+n[2]-n[3]; z_ = lambda n: n[0]-n[1]-n[2]+n[3]
sv = {}
for r in matter:
    fr = F.frame(r); T = sum(fr); s = tuple(Fr(4*v - T, 4) for v in fr)
    sv.setdefault((str(old[r].generation)), set()).add(s)
for g, s in sorted(sv.items()): print('  generation', g, 'spatial parts (n1..n4)', s)
vec = {}
for g, s in sv.items():
    (s0,) = s; vec[g] = (x_(s0), y_(s0), z_(s0))
print('  (x,y,z) per generation (x=n1+n2-n3-n4 ...):', vec)
pos = [g for g in vec if not g.startswith('-')]
print('  Gram (products) of the four:', [[sum(a*b2 for a, b2 in zip(vec[g], vec[h])) for h in pos] for g in pos], ' squared lengths', [sum(a*a for a in vec[g]) for g in pos])
# C4 on (x,y,z): through generation: C4 maps copy k -> k+1 ; check from roots
cm = {}
for r in matter:
    r2 = act(C4, r); cm[(str(old[r].generation), str(old[r2].generation))] = cm.get((str(old[r].generation), str(old[r2].generation)), 0) + 1
print('  C4 on generations (copy -> copy):', sorted(cm))
# tick places 1..4 X: via gN place->copy
pl = json.load(open('sims/run1937/results.json'))['gN_place_to_copy']; print('  tick place -> older copy (gN_place_to_copy):', pl)
print('  so places 1,2,3,4 sit on vertices', {k: vec.get(v) for k, v in pl.items() if v in vec}, ' X ->', pl.get('4'), '(no vertex: copy X is not a generation)')
print('  sum of the four vectors:', tuple(sum(vec[g][i] for g in pos) for i in range(3)))
# C4's action on (x,y,z) as 3x3 matrix
order = ['1', '2', '3', '4']; Vs = sp.Matrix([list(vec[g]) for g in order]).T
Mc = sp.Matrix([list(vec[order[(i+1) % 4]]) for i in range(4)]).T * Vs.pinv() if Vs.rank() == 3 else None
print('  C4 as a map on (x,y,z) taking vertex k to vertex k+1 (with 4->-1?):', Mc)
# check the vertices as sign pattern
print('  distinct (x,y,z) of all 8 spatial parts:', sorted(set(vec.values())))
# ---------- supplement: colour agreement of gN on all 240; the part of b fixed by C4
print('--- supplement')
cmap = defaultdict(Counter)
for r in R:
    o = old[ap(G, r)]; t = tk[r]
    cmap[t.colour][('trivial' if o.colour == (0,0) else 'nonzero', o.colour if t.colour in ('1','8') else None)] += 1
print('colour class of the tick label -> older colour weight (p1,p3) at gN r:', {k: dict(v) for k, v in cmap.items()})
ok = all(((tk[r].colour == '1') == (old[ap(G, r)].colour == (0,0))) for r in R); print('colour-singlet <-> older colour weight (0,0) on all 240:', ok)
m_ = [Fr(int(x), 4) for x in m4]; print('b = m + y: |m|^2 =', Fr(inner(m4, m4), 16), ' |y|^2 =', 30 - Fr(inner(m4, m4), 16), ' (m the part of b fixed by C4, y in the A3 of the carriers)')
# T = -24 Y under C4'
print("under C4': T = 4 f = -24 Y on all 240:", all(4*f[r] == -24*tk[r].Y for r in R), "; exp(2 pi i T/24) = exp(-2 pi i Y)")
print("C4' fixes each of the five chi:", all(tuple(int(x) for x in (gNi @ C4 @ gN) @ np.array(c)) == c for c in chi5))
print('gN b in simple-root coordinates', tuple(int(x) for x in G @ b), '; <b, gN b> =', inner(b, G @ b), ' cos^2 =', Fr(inner(b, G @ b)**2, 900))
Cp = gNi @ C4 @ gN
print("frames under C4' by f (matter, count per f):", sorted(Counter(F_ for F_ in (inner(r, b) for r in matter)).items()))
print("not-matter roots with f != 0 :", sum(1 for r in R if r not in set(matter) and f[r] != 0), ' f values on the 112:', sorted(Counter(f[r] for r in R if r not in set(matter)).items()))
