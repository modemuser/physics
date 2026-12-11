"""run2184: the two time axes of E17's mirrored E8s: the plane of N and t, the pair of mirrors and its orbit ('a straight
part and a coil'), the swap r between the two holons on the nucleon roots, the pair written in the modem's form, and
whether the exchange splits a level (symmetric / antisymmetric combinations) against run 2174's measured classes.
Objects: M_17 = Z^9 on the nine links, <a,b> = a.b - AB; N, t = (-5,-5,3^7); E8'' = N-perp, E8' = t-perp = r E8''
(runs 2168, 2182).  Labels: the tick's frame (CRY-1885) carried to the links by run 2168's isometry phi.
Exact integers, Fractions, sympy; nothing fitted.  Objects, group, measured loader: run 2174's code, executed unchanged;
the placements and classes are run 2182's section 1d, copied.
Run: PYTHONPATH=. .venv/bin/python sims/run2184/run.py > sims/run2184/out.txt
"""
import sys, os, io, json, itertools, collections, contextlib, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
T0 = time.time()
SRC = open(os.path.join(ROOT, 'sims/run2174/run.py')).read()
MARK = '# ================================================================ 4. the structure side'
assert MARK in SRC
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(SRC.split(MARK)[0], 'run2174_prefix', 'exec'))
assert not FAILS
RES = {}; FAILS = []
import numpy as np, sympy as sp
from physics.labels import tick_frame_label, _y, CS5, X5
C = collections.Counter

def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def idet(M):
    M = [list(r) for r in M]; n = len(M); sign = 1; prev = 1
    if n == 0: return 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if p is None: return 0
            M[k], M[p] = M[p], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]
def rank(M):
    M = [[Fr(x) for x in row] for row in M]; r = 0; n = len(M); m = len(M[0]) if n else 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, n):
            f = M[i][c] / M[r][c]
            if f:
                for k in range(c, m): M[i][k] -= f * M[r][k]
        r += 1
    return r
G20l = [[int(x) for x in row] for row in G20]
def sub(Mx, mem): return [[Mx[i][j] for j in mem] for i in mem]
ALL = list(range(240))
def q(a, b): return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)
def add(a, b, c=1): return tuple(x + c * y for x, y in zip(a, b))
def sc(c, a): return tuple(c * x for x in a)
def refl(v):
    vv = q(v, v)
    return lambda x: add(x, v, -Fr(2 * q(x, v)) / vv)
N9 = tuple(Fr(1) for _ in range(9)); N3 = sc(Fr(1, 3), N9)
E9 = [tuple(Fr(1 if m == k else 0) for m in range(9)) for k in range(9)]
def mat(f): return sp.Matrix(9, 9, lambda i, j: sp.Rational(f(E9[j])[i]))
def vec(v): return sp.Matrix([sp.Rational(x) for x in v])
def fs(x): return str(x)

# ================================================================ 1. the plane of the two time axes
say('== 1. the plane of the two time axes (pair of links 1, 2: t = (-5,-5,3^7), d_0 = (-2,-2,1^7), tau_0 = d_0 - N/3)')
tt = tuple(Fr(-5 if m < 2 else 3) for m in range(9)); d0 = tuple(Fr(-2 if m < 2 else 1) for m in range(9))
tau0 = add(d0, N3, -1); r = refl(d0); rN = refl(N9); rt = refl(tt)
nu0 = r(tau0)
check('1 norms and products: <N,N> = -72, <t,t> = -8, <t,N> = -88, <d_0,d_0> = 6 = 14 - 8, <tau_0,tau_0> = 14, <tau_0,N> = 0, d_0 = tau_0 + N/3, r(N/3) = t, r(tau_0) = nu_0 = (7,7,-4^7) = -(11/3) tau_0 - (14/9) N',
      q(N9, N9) == -72 and q(tt, tt) == -8 and q(tt, N9) == -88 and q(d0, d0) == 6 and q(tau0, tau0) == 14 and q(tau0, N9) == 0 and r(N3) == tt
      and nu0 == tuple(Fr(7 if m < 2 else -4) for m in range(9)) and nu0 == add(sc(Fr(-11, 3), tau0), N9, Fr(-14, 9)))
s7 = sp.sqrt(7); eeta = (11 + 4 * s7) / 3
check('1 cosh eta = 11/3:  e^eta = (11 + 4 sqrt7)/3 = (2 + sqrt7)^2/3,  e^(eta/2) = (2 + sqrt7)/sqrt3,  cosh(eta/2) = sqrt(7/3),  sinh(eta/2) = 2/sqrt3,  sinh eta = 4 sqrt7/3,  tanh eta = 4 sqrt7/11,  tanh(eta/2) = 2/sqrt7',
      sp.simplify((eeta + 1 / eeta) / 2 - sp.Rational(11, 3)) == 0 and sp.simplify(eeta - (2 + s7) ** 2 / 3) == 0
      and sp.simplify(((2 + s7) / sp.sqrt(3) + sp.sqrt(3) / (2 + s7)) / 2 - sp.sqrt(sp.Rational(7, 3))) == 0
      and sp.simplify(((2 + s7) / sp.sqrt(3) - sp.sqrt(3) / (2 + s7)) / 2 - 2 / sp.sqrt(3)) == 0
      and sp.simplify((eeta - 1 / eeta) / 2 - 4 * s7 / 3) == 0)
check('1 cosh eta = 5/3:   e^eta = 3,  e^(eta/2) = sqrt3,  cosh(eta/2) = 2/sqrt3,  sinh(eta/2) = 1/sqrt3,  sinh eta = 4/3,  tanh eta = 4/5,  tanh(eta/2) = 1/2',
      Fr(3 + Fr(1, 3), 2) == Fr(5, 3) and Fr(3 - Fr(1, 3), 2) == Fr(4, 3) and Fr(3 - 1, 3 + 1) == Fr(1, 2))
# the two isometries of the plane sending N/3 to t: the mirror r, and the boost B = r s (s: tau_0 -> -tau_0, N fixed)
s_tau = refl(tau0); B = lambda x: r(s_tau(x))
check('1 the boost B = r s_tau (s_tau the mirror in tau_0): B(N/3) = t, B(tau_0) = -nu_0, B = identity on the seven dimensions at right angles to the plane; on the plane its trace is 2 cosh eta = 22/3, determinant 1',
      B(N3) == tt and B(tau0) == sc(-1, nu0) and mat(B).trace() == 7 + sp.Rational(22, 3) and mat(B).det() == 1)
# E8'' roots on the links
EDG = [add(E9[i], E9[j], -1) for i in range(9) for j in range(9) if i != j]
TRI = [add(add(add(E9[i], E9[j]), E9[k]), N3, -1) for i, j, k in itertools.combinations(range(9), 3)]
E8pp = EDG + TRI + [sc(-1, v) for v in TRI]
E8ppS = set(E8pp)
check('1 E8\'\': 72 edges and 168 triangles, 240 vectors of norm 2 at right angles to N, products in {-2,-1,0,1,2}',
      len(E8ppS) == 240 and all(q(v, v) == 2 and q(v, N9) == 0 for v in E8pp) and {q(a, b) for a in E8pp[::7] for b in E8pp} == {-2, -1, 0, 1, 2})
E8p = {r(v) for v in E8pp}
imgB = {B(v) for v in E8pp}
check('1 the mirror carries the lattice, the boost only the axis: r(E8\'\') = E8\' is whole and at right angles to t; B(E8\'\') is at right angles to t too but shares only 44 roots with E8\' (those fixed by both)',
      all(q(v, tt) == 0 and all(x.denominator == 1 for x in v) for v in E8p) and all(q(v, tt) == 0 for v in imgB) and len(imgB & E8p) == 44 and len(E8ppS & E8p) == 44,
      'B(E8\'\') whole vectors: %d of 240' % sum(1 for v in imgB if all(x.denominator == 1 for x in v)))
say('   so: the hyperbolic turn by eta carries one holon\'s time axis to the other\'s; the holon itself is carried by the MIRROR r (the turn followed by tau_0 -> -tau_0).')
say('   half the boost (rapidity eta/2, cosh sqrt(7/3)) is not rational: no lattice map; r is the mirror about the axis at rapidity eta/2.')
# quarter turn: cos theta = 11/3
say('   eta -> i theta: cos theta = cosh eta = 11/3 (5/3) > 1: no real angle; the pair has no partner on the circle by the quarter turn.')
ch = {Fr(11, 3): None, Fr(5, 3): None}
for c in ch: ch[c] = 6 * (c - 1)
stage = sorted({Fr(4 - k, 2) for k in range(4)})
check('1 chord (run 2173: 12 sinh^2(eta/2) = |P|^2 sin^2(theta/2) = (4-k)/2 for two stages sharing k links): for 11/3 it is 16, for 5/3 it is 4; the stages reach 1/2, 1, 3/2, 2 only (|P|^2 = 4(K-4)/K < 4): no pair of stages has it',
      ch[Fr(11, 3)] == 16 and ch[Fr(5, 3)] == 4 and max(stage) == 2, 'stage values %s' % [fs(x) for x in stage])
dd = add(N3, tt, -1)
say('   own chord: |N/3 - t|^2 = %s = 4 x 8 sinh^2(eta/2) = (64/9) <d_0,d_0>;   as 2(4-k) it would need k = -4 (16) or, for 5/3, k = 2 with radius^2 12 (cosh 7/6 there, not 5/3).' % q(dd, dd))
# the other 35 time axes t_(ij)
def tij(i, j): return tuple(Fr(-5 if m in (i, j) else 3) for m in range(9))
cc = C(Fr(-q(tt, tij(i, j)), 8) for i, j in itertools.combinations(range(9), 2))
say('   cosh between t = t_(12) and the 36 axes t_(ij): %s (one link shared: 9; none: 17; |t - t\'|^2 = 128, 256: eight times an edge, a doubled edge)' % {fs(k): v for k, v in sorted(cc.items())})
RES['1_cosh_t_tij'] = {fs(k): v for k, v in cc.items()}

# ================================================================ 2. the pair of mirrors and its orbit
say('\n== 2. coil around each other: the two mirrors r (in d_0: exchanges the holons) and r_N (in N: fixes E8\'\' pointwise, reverses its time)')
Mr, MN, Mt = mat(r), mat(rN), mat(rt)
Mc = Mr * MN
check('2 r r_N r = r_t;  (r r_N)^2 = r_t r_N;  r r_N = -B on the plane and the identity on the seven fixed dimensions: trace 7 - 22/3 = -1/3, determinant 1;  (r r_N)^2 = the boost by 2 eta: trace 7 + 466/9',
      Mr * MN * Mr == Mt and Mc * Mc == Mt * MN and Mc.trace() == sp.Rational(-1, 3) and Mc.det() == 1 and (Mc * Mc).trace() == 7 + sp.Rational(466, 9)
      and Mc * vec(tau0) == -mat(B) * vec(tau0) and Mc * vec(N9) == -mat(B) * vec(N9) and (Mc - sp.eye(9)).rank() == 2)
ev = sorted(set(Mc.eigenvals().keys()), key=lambda z: sp.N(z))
check('2 eigenvalues of r r_N: 1 (seven times), -e^eta, -e^(-eta) = -(11 +- 4 sqrt7)/3: no root of unity but 1, so the pair of mirrors has INFINITE order',
      set(sp.simplify(e) for e in ev) == {sp.Integer(1), sp.simplify(-eeta), sp.simplify(-1 / eeta)}, [str(sp.nsimplify(e)) for e in ev])
# the ladder of time axes and of E8s
sm = [Fr(0), Fr(1)]
for m in range(2, 8): sm.append(Fr(22, 3) * sm[-1] - sm[-2])
Tm = [Fr(1), Fr(11, 3)]
for m in range(2, 8): Tm.append(Fr(22, 3) * Tm[-1] - Tm[-2])
u = [N3, tt]
for m in range(2, 6): u.append(add(sc(Fr(22, 3), u[-1]), u[-2], -1))
okl = True; g = lambda x: x
Bm = [N3]
x = N3
for m in range(1, 6):
    x = B(x); Bm.append(x)
okl = all(Bm[m] == u[m] == add(sc(sm[m], tt), N3, -sm[m - 1]) for m in range(1, 6)) and all(q(u[0], u[m]) == -8 * Tm[m] for m in range(6))
check('2 the ladder of time axes: u_m = B^m(N/3) = s_m t - s_(m-1) N/3, s_m = sinh(m eta)/sinh(eta) = 0, 1, 22/3, 475/9, .. (s_(m+1) = (22/3) s_m - s_(m-1)); cosh between u_0 and u_m = cosh(m eta) = T_m(11/3) = 1, 11/3, 233/9, 5027/27, ..',
      okl and sm[2] == Fr(22, 3) and sm[3] == Fr(475, 9) and Tm[2] == Fr(233, 9) and Tm[3] == Fr(5027, 27), 's: %s | cosh: %s' % ([fs(v) for v in sm[:6]], [fs(v) for v in Tm[:6]]))
# lattices of the ladder: L_m = (r r_N)^m E8'' = perp of u_m (up to sign); denominators
L = [E8ppS]
cur = E8ppS
for m in range(1, 4):
    cur = {r(rN(v)) for v in cur}; L.append(cur)
den = [max(x.denominator for v in Lm for x in v) for Lm in L]
check('2 the ladder of holons L_m = (r r_N)^m E8\'\': L_0 = E8\'\', L_1 = E8\', each at right angles to u_m, all sharing the same 44 roots (A6 + A1), any two sharing no other root',
      L[1] == E8p and all(all(q(v, u[m]) == 0 for v in L[m]) for m in range(4)) and all(len(L[a] & L[b]) == 44 for a in range(4) for b in range(a)) and len(L[0] & L[1] & L[2] & L[3]) == 44,
      'largest denominators of the coordinates on the links, m = 0..3: %s' % den)
# roots of E8'' by lambda and the split of the norm
lamf = lambda v: v[0] + v[1]
bylam = C(lamf(v) for v in E8pp)
check('2 r(a) = a + lambda(a) d_0, lambda = a_1 + a_2;  the 240 roots of E8\'\' by lambda: 0: 44, +-1: 14 + 14 (edges), +-1/3: 42 + 42, +-2/3: 35 + 35, +-4/3: 7 + 7 (triangles)',
      all(r(v) == add(v, d0, lamf(v)) for v in E8pp) and dict(bylam) == {Fr(0): 44, Fr(1): 14, Fr(-1): 14, Fr(1, 3): 42, Fr(-1, 3): 42, Fr(2, 3): 35, Fr(-2, 3): 35, Fr(4, 3): 7, Fr(-4, 3): 7},
      {fs(k): v for k, v in sorted(bylam.items())})
say('   STRAIGHT and COIL:  a = a_0 + c tau_0,  c = <a,tau_0>/14 = -3 lambda/14;  a_0 is fixed by both mirrors (the straight part, in the span of A6 + A1);')
say('   (r r_N)^m a = a_0 + c (-1)^m B^m tau_0,   B^m tau_0 = (3/8) u_(m+1) - (11/8) u_m = cosh(m eta) tau_0 + (14/9) s_m N   (sinh(m eta) = (4 sqrt7/3) s_m)')
okm = True
for v in E8pp[::5]:
    c = Fr(q(v, tau0), 14); a0 = add(v, tau0, -c); x = v
    okm &= (c == -3 * lamf(v) / 14) and q(a0, tau0) == 0 and q(a0, N9) == 0 and r(a0) == a0 and q(a0, a0) == 2 - 9 * lamf(v) ** 2 / 14
    for m in range(1, 5):
        x = r(rN(x))
        pl_ = add(sc(Fr(3, 8), u[m + 1]), u[m], Fr(-11, 8))                 # B^m tau_0 in the two axes t-like u_(m+1), u_m
        okm &= x == add(a0, pl_, c * (-1) ** m)
        okm &= pl_ == add(sc(Tm[m], tau0), N9, Fr(14, 9) * sm[m])               # = cosh(m eta) tau_0 + (14/9) s_m N
        okm &= pl_ == add(sc(Fr(3, 8) * sm[m + 1] - Fr(11, 8) * sm[m], tt), N3, -(Fr(3, 8) * sm[m] - Fr(11, 8) * sm[m - 1]))
check('2 orbit: (r r_N)^m a = a_0 + c (-1)^m [cosh(m eta) tau_0 + (14/9) s_m N] = a_0 + c (-1)^m [x_m t - y_m N/3], x_m = (3 s_(m+1) - 11 s_m)/8, y_m = (3 s_m - 11 s_(m-1))/8;  |a_0|^2 = 2 - 9 lambda^2/14, plane part 9 lambda^2/14 for every m',
      okm)
say('   split of the norm 2 = fixed + plane, by |lambda|:  ' + ';  '.join('%s: %s + %s' % (fs(l), fs(2 - 9 * l * l / 14), fs(9 * l * l / 14)) for l in (Fr(0), Fr(1, 3), Fr(2, 3), Fr(1), Fr(4, 3))))
say('   coefficients along t and N/3 for m = 0..4 (times c (-1)^m):  ' + '  '.join('m=%d: %s t - %s N/3' % (m, fs(Fr(3, 8) * sm[m + 1] - Fr(11, 8) * sm[m]), fs((Fr(3, 8) * sm[m] - Fr(11, 8) * sm[m - 1]) if m else Fr(11, 8))) for m in range(5)))
say('   the only compact part of the pair is the sign (-1)^m: a turn of period 2 on the plane part; the rest grows as cosh(m eta), sinh(m eta). A circle appears only after eta -> i theta, and cos theta = 11/3 has no real theta.')

# ================================================================ 3. the swap on the nucleon roots
say('\n== 3. swap states between the two holons: r on the labelled roots (tick\'s frame carried by phi; 72 placements = 2 eights x 36 pairs of links; classes of run 2182)')
J6 = [r_ for r_ in ALL if all(G[r_, h] == 1 for h in H5)]
eights = [list(H5) + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2
def make_phi(E):
    HV = [R[h] for h in E]
    def phi(xv):
        pr = [Fr(int(np.asarray(xv) @ CA @ h)) for h in HV]; s9 = sum(pr) / 9
        return tuple(p - s9 for p in pr) + (-s9,)
    return phi
def lab(r_):
    Lb = tick_frame_label(ROOTS[r_]); return (Lb.kind, str(Lb.colour), str(Lb.T3), str(Lb.Y), str(Lb.charge))
def kindname(r_): return 'p' if r_ in Pset else 'n' if r_ in Nset else 'pbar' if int(NEG[r_]) in Pset else 'nbar' if int(NEG[r_]) in Nset else lab(r_)[0]
Pset, Nset = set(P), set(N)
# linear label functionals on root coordinates
SIM = [tuple(1 if m == k else 0 for m in range(8)) for k in range(8)]
assert all(s in IDX for s in SIM)
YS = [_y(s, CS5) for s in SIM]
def ylin(xv): return [sum(Fr(xv[k]) * YS[k][i] for k in range(8)) for i in range(5)]
def charges(xv):
    y = ylin(xv); Y = sum(a * b for a, b in zip(y, X5)) / 6; T3 = (y[3] - y[4]) / 2
    w = [y[i] - sum(y[:3]) / 3 for i in range(3)]
    return Y, T3, Y + T3, w
check('3 the labels are linear: Y, T3, Q and the colour weights of all 240 roots from the values on the eight simple roots',
      all((lambda ch_, Lb: ch_[0] == Lb.Y and ch_[1] == Lb.T3 and ch_[2] == Lb.charge)(charges(ROOTS[i]), tick_frame_label(ROOTS[i])) for i in range(240)))
PLC = []
for ei, E in enumerate(eights):
    phi = make_phi(E); PH = [phi(R[i]) for i in range(240)]
    PHI = sp.Matrix(9, 8, lambda i, j: sp.Rational(phi(SIM[j])[i]))
    for i, j in itertools.combinations(range(9), 2):
        d0_ = tuple(Fr(-2 if m in (i, j) else 1) for m in range(9)); t_ = tuple(Fr(-5 if m in (i, j) else 3) for m in range(9))
        lam = [v[i] + v[j] for v in PH]
        PLC.append(dict(ei=ei, ij=(i, j), d0=d0_, t=t_, PH=PH, lam=lam, PHI=PHI, E=E))
def share(pl):
    Bv = [pl['PH'][r_] for r_ in NUC]; tau = add(pl['d0'], N3, -1)
    bas = []
    for v in Bv:
        if rank([list(x) for x in bas] + [list(v)]) > len(bas): bas.append(v)
    Gm = sp.Matrix([[sp.Rational(q(a, b)) for b in bas] for a in bas]); gv = sp.Matrix([sp.Rational(q(tau, a)) for a in bas])
    return Fr(str((gv.T * Gm.inv() * gv)[0, 0] / 14))
CLSd = collections.defaultdict(list)
for pl in PLC:
    pl['p'] = share(pl)
    lp = tuple(sorted(C(str(3 * pl['lam'][r_]) for r_ in P).items())); ln = tuple(sorted(C(str(3 * pl['lam'][r_]) for r_ in N).items()))
    pl['sig'] = (str(pl['p']), lp, ln); CLSd[pl['sig']].append(pl)
CL = [(ci, sig, pls) for ci, (sig, pls) in enumerate(sorted(CLSd.items(), key=lambda kv: (Fr(kv[0][0]), kv[0][1:])))]
check('3 the ten classes of run 2182 (sizes 15, 3, 15, 3, 3, 3 with p = 4/7; 10, 5, 10, 5 with p = 1)', [len(pls) for _, _, pls in CL] == [15, 3, 15, 3, 3, 3, 10, 5, 10, 5] and [sig[0] for _, sig, _ in CL] == ['4/7'] * 6 + ['1'] * 4)
slots = sorted({tuple(sorted(slot[r_])) for r_ in P})
Pby = {tuple(sorted(slot[r_])): r_ for r_ in P}; Nby = {tuple(sorted(slot[r_])): r_ for r_ in N}
movers = [idx(R[H5[a]] - R[H5[b]]) for a in range(5) for b in range(5) if a != b]
say('   3a. which nucleon roots are FIXED by the swap (lie in the shared A6 + A1, lambda = 0): counted over all 72 placements')
fixn = C(sum(1 for r_ in NUC if pl['lam'][r_] == 0) for pl in PLC)
check('3a no nucleon root is fixed in any placement: every nucleon root is a triangle of the links, and a triangle has lambda = -2/3, 1/3 or 4/3 (never 0); the shared A6 + A1 holds no nucleon root',
      dict(fixn) == {0: 72} and all(set(abs(pl['lam'][r_]) for r_ in NUC) <= {Fr(1, 3), Fr(2, 3), Fr(4, 3)} for pl in PLC))
say('   what IS shared (the 44 roots with lambda = 0), by kind in the tick\'s labels, and lambda of the changer c = p - n, per class (one representative):')
say('   class | pair of links (eight; i, j) | the 44 shared roots by kind | 3 lambda of the changer | movers h_a - h_b fixed (of 20) | gluons fixed (of 6)')
for ci, sig, pls in CL:
    pl = pls[0]; fx = [r_ for r_ in ALL if pl['lam'][r_] == 0]
    kd = C(kindname(r_) if kindname(r_) not in ('?',) else '?' for r_ in fx)
    mv = sum(1 for m_ in movers if pl['lam'][m_] == 0); gf = sum(1 for g_ in gl if pl['lam'][g_] == 0)
    say('   c%d | %d; %d,%d | %s | %s | %d | %d' % (ci, pl['ei'], pl['ij'][0] + 1, pl['ij'][1] + 1, dict(sorted(kd.items())), fs(3 * pl['lam'][CH]), mv, gf))
    RES['3a_c%d' % ci] = dict(shared={k: v for k, v in kd.items()}, changer3lam=fs(3 * pl['lam'][CH]), movers_fixed=mv, gluons_fixed=gf)
    assert len(fx) == 44
say('\n   3b. the swap by slot and kind: 3 lambda(a) for the proton root and the neutron root of each slot (slot = the two places at right angles to the root); r(a) = a + lambda d_0 lies in E8\' at level 3 lambda')
say('   class | slots ' + ' '.join('%d%d' % (s[0] + 1, s[1] + 1) for s in slots) + ' | (3 lambda_p, 3 lambda_n) per slot')
for ci, sig, pls in CL:
    pl = pls[0]
    say('   c%d (p = %s, links %d,%d) | ' % (ci, sig[0], pl['ij'][0] + 1, pl['ij'][1] + 1) + ' '.join('(%s,%s)' % (fs(3 * pl['lam'][Pby[s]]), fs(3 * pl['lam'][Nby[s]])) for s in slots))
    RES['3b_c%d' % ci] = {'%d%d' % (s[0] + 1, s[1] + 1): (fs(3 * pl['lam'][Pby[s]]), fs(3 * pl['lam'][Nby[s]])) for s in slots}
# does r exchange kinds or slots?
ok_never = True; cen = C(); proj_norm = C()
for ci, sig, pls in CL:
    pl = pls[0]; tau = add(pl['d0'], N3, -1); rr = refl(pl['d0'])
    for a in NUC:
        ra = rr(pl['PH'][a]); pr_ = add(ra, N9, Fr(q(ra, N9), 72))         # projection of r(a) on N-perp
        ok_never &= pr_ == add(pl['PH'][a], tau, pl['lam'][a]) and q(pr_, pr_) == 2 + 8 * pl['lam'][a] ** 2 and pr_ not in E8ppS and ra not in E8ppS
        proj_norm[q(pr_, pr_)] += 1
        for b in NUC:
            v = q(pl['PH'][a], rr(pl['PH'][b]))
            rel = 'same root' if a == b else 'same slot, other kind' if slot[a] == slot[b] else 'same kind' if (a in Pset) == (b in Pset) else 'other kind'
            cen[(rel, v)] += 1
            ok_never &= abs(v) != 2 or True
check('3b the swap exchanges NEITHER kinds NOR slots: r(a) is no root of E8\'\'; projected back on E8\'\' it is a + lambda tau_0 of norm 2 + 8 lambda^2 = 26/9, 50/9, 146/9 (no root, no lattice vector); <a, r b> is never 2 for two nucleon roots (r b is never a itself)',
      ok_never and not any(v == 2 for (_, v) in cen), {fs(k): v for k, v in sorted(proj_norm.items())})
say('   <a, r b> over the ten representatives, by relation of a and b: ' + ' | '.join('%s: %s' % (rel, ' '.join('%s:%d' % (fs(v), n_) for (rl, v), n_ in sorted(cen.items()) if rl == rel)) for rel in ('same root', 'same slot, other kind', 'same kind', 'other kind')))
say('   <a, r a> = 2 - 3 lambda^2 = 5/3, 2/3, -10/3 for |lambda| = 1/3, 2/3, 4/3.')
# what d_0 is in our labels
say('\n   3c. r(a) - a = lambda(a) d_0 for EVERY root: one direction. d_0 = tau_0 + N/3; read in the labels of E8\'\' it is tau_0 (N carries no label): pulled back through phi')
say('   class | tau_0: Y | T3 | Q | colour weights (norm) | products with the five places | norm 14 = colourless part + colour part | kinds of the seven triangles through both links (-2 tau_0 = their sum)')
D0 = {}
for ci, sig, pls in CL:
    pl = pls[0]; tau = add(pl['d0'], N3, -1); i, j = pl['ij']
    xs = sp.symbols('x0:8'); sol = sp.solve(list(pl['PHI'] * sp.Matrix(xs) - vec(tau)), xs, dict=True)
    assert len(sol) == 1
    xv = [Fr(str(sol[0][s])) for s in xs]
    Y, T3, Q, w = charges(xv); wn = sum(v * v for v in w)
    prh = [sum(Fr(int(CA[a_][b_])) * xv[a_] * int(R[h][b_]) for a_ in range(8) for b_ in range(8)) for h in H5]
    PHd = {v: k for k, v in enumerate(pl['PH'])}
    tri7 = [add(add(add(E9[i], E9[j]), E9[k]), N3, -1) for k in range(9) if k not in (i, j)]
    assert sc(Fr(-1, 2), tuple(sum(c_) for c_ in zip(*tri7))) == tau
    k7 = C(kindname(PHd[v]) for v in tri7)
    D0[ci] = dict(Y=Y, T3=T3, Q=Q, wn=wn)
    say('   c%d | %s | %s | %s | (%s) (%s) | %s | %s + %s | %s' % (ci, fs(Y), fs(T3), fs(Q), ', '.join(fs(v) for v in w), fs(wn), ' '.join(fs(v) for v in prh),
        fs(14 * pl['p']), fs(14 - 14 * pl['p']), dict(sorted(k7.items()))))
    RES['3c_c%d' % ci] = dict(Y=fs(Y), T3=fs(T3), Q=fs(Q), colour=[fs(v) for v in w], places=[fs(v) for v in prh], kinds7=dict(k7))
check('3c tau_0 is colourless exactly in the classes with p = 1 and coloured (colour part of norm 14 - 8 = 6) in those with p = 4/7; it is a lattice vector of E8\'\' of norm 14, no root, the roots at right angles to it an A6 + A1',
      all((D0[ci]['wn'] == 0) == (sig[0] == '1') for ci, sig, _ in CL) and q(tau0, tau0) == 14 and sum(1 for v in E8pp if q(v, tau0) == 0) == 44)
say('   charge carried across by the swap of root a: lambda(a) x (Y, T3, Q of tau_0): in thirds of the row above; a whole charge only for 3 lambda a multiple of 3 (edges: movers, W, gluons .. with lambda = +-1).')

# ================================================================ 4. the pair in the modem's form
say('\n== 4. against the modem: u = sin theta = tanh phi')
a_, b_ = sp.symbols('a b', positive=True)
cosh_L = 1 - 2 * (-b_) / (a_ - b_)      # <n, r n>/<n,n>, n of norm -b, mirror vector tau + n of norm a - b, <n, tau + n> = -b
cos_E = 1 - 2 * b_ / (a_ + b_)          # the same with n of norm +b
check('4 IDENTITY (by hand, checked by sympy): the mirror in tau + n, |tau|^2 = a, sends n to r n with  <n, r n>/<n,n> = (a + b)/(a - b) = cosh eta  when |n|^2 = -b (time-like), and = (a - b)/(a + b) = cos theta when |n|^2 = +b (the time axis turned by a quarter): cos theta cosh eta = 1, sin theta = tanh eta = 2 sqrt(ab)/(a + b), tan(theta/2) = tanh(eta/2) = sqrt(b/a)',
      sp.simplify(cosh_L - (a_ + b_) / (a_ - b_)) == 0 and sp.simplify(cos_E - (a_ - b_) / (a_ + b_)) == 0 and sp.simplify(cosh_L * cos_E - 1) == 0
      and sp.simplify((1 - cos_E ** 2) - (1 - 1 / cosh_L ** 2)) == 0 and sp.simplify((1 - cos_E) / (1 + cos_E) - b_ / a_) == 0 and sp.simplify((cosh_L - 1) / (cosh_L + 1) - b_ / a_) == 0)
# explicit on the links: the form with the sign of N turned
def qE(x, y):
    xn, yn = Fr(q(x, N9), -72), Fr(q(y, N9), -72)
    xp, yp = add(x, N9, -xn), add(y, N9, -yn)
    return q(xp, yp) + 72 * xn * yn
def reflE(v): return lambda x: add(x, v, -Fr(2 * qE(x, v)) / qE(v, v))
rE = reflE(d0)
cosE = Fr(qE(N3, rE(N3)), qE(N3, N3))
check('4 on the links, with <N,N> turned from -72 to +72 (the form a.b - AB + 2AB/9 .. definite): d_0 has norm 14 + 8 = 22, the mirror in it turns N/3 by cos theta = 3/11 = 1/cosh eta, fixes the same A6 + A1, and the block is R(theta), B(eta) with u = 4 sqrt7/11: tr R tr B = (6/11)(22/3) = 4',
      qE(d0, d0) == 22 and cosE == Fr(3, 11) and all(rE(v) == v for v in E8pp if q(v, tau0) == 0) and Fr(6, 11) * Fr(22, 3) == 4
      and all(qE(v, v) > 0 for v in E9), 'cos theta = %s' % cosE)
say('   the pair in the modem\'s form:   u = tanh eta = sin theta = 2 sqrt(ab)/(a + b);   tanh(eta/2) = tan(theta/2) = sqrt(b/a) = |time part| / |space part| of the mirror vector d_0 = tau + n')
say('     N against t (a = 14, b = 8):                       cosh eta = 11/3, cos theta = 3/11, u = 4 sqrt7/11, half: 2/sqrt7')
say('     inside the seven nucleon dimensions, p = 4/7 (8, 2):  cosh eta = 5/3,  cos theta = 3/5,  u = 4/5,          half: 1/2')
Uday = [Fr(-3, 5), Fr(-1, 5), Fr(-1, 15), Fr(0), Fr(1, 15), Fr(1, 3), Fr(1)]
check('4 against the days\' values u in {-3/5, -1/5, -1/15, 0, 1/15, 1/3, 1} (CRY-1922): neither 4/5 nor 1/2 is one (2/sqrt7 and 4 sqrt7/11 are irrational); the one meeting: cos theta = sech eta = 3/5 = |u| of a place\'s day, i.e. u_pair^2 + u_place^2 = 1, sinh eta sinh phi = (4/3)(3/4) = 1, e^(-eta) = 1/3 = tanh(phi/2) with e^phi = 2',
      Fr(4, 5) not in Uday and Fr(1, 2) not in Uday and Fr(3, 5) in [abs(x) for x in Uday] and Fr(4, 5) ** 2 + Fr(3, 5) ** 2 == 1 and Fr(4, 3) * Fr(3, 4) == 1 and Fr(2 - 1, 2 + 1) == Fr(1, 3))
phi_ = (1 + sp.sqrt(5)) / 2
part = lambda s: sp.simplify((1 + s) / (1 - s))
check('4 the storey equation sin 54 = sin 30 + sin 18 (CRY-1913) is phi/2 = 1/2 + 1/(2 phi); the Mercator partners e^(2x) = (1 + sin)/(1 - sin) of its three angles are phi^3/(2 phi - 1), 3, (2 phi - 1) phi^3 (product of the outer two phi^6, ratio 5): the middle one is e^eta = 3 of the 5/3 pair',
      sp.simplify(sp.sin(3 * sp.pi / 10) - phi_ / 2) == 0 and sp.simplify(sp.sin(sp.pi / 10) - 1 / (2 * phi_)) == 0
      and sp.simplify(part(1 / (2 * phi_)) - phi_ ** 3 / (2 * phi_ - 1)) == 0 and part(sp.Rational(1, 2)) == 3 and sp.simplify(part(phi_ / 2) - (2 * phi_ - 1) * phi_ ** 3) == 0)
say('   BUT the same 1/2 enters the two places differently: in the storey equation 1/2 = sin(5z/2) is a u (theta = 30 degrees, partner rapidity (1/2) ln 3);')
say('   in the pair 1/2 = tanh(eta/2) = tan(theta/2) = sqrt(2/8) is the HALF-angle form (theta = 2 arctan(1/2) = 53.13 degrees, cos theta = 3/5), from the norms 8 and -2 alone.')
import math
check('4 the pair\'s rapidity is no storey\'s: eta = ln 3 = 1.0986 (and 1.9733 for 11/3) against ln lambda_n < ln(plastic) = 0.2812 for every n >= 10; so the storey function (CRY-1913) never takes it',
      math.log(3) > 0.2812 and math.acosh(11 / 3) > 0.2812, '%.4f, %.4f' % (math.log(3), math.acosh(11 / 3)))
say('   VERDICT: sin theta = tanh eta for the two time axes is an IDENTITY with a derivation (turn the time axis by a quarter in the mirror construction); the meeting with sin 30 and with a place\'s 3/5 are coincidences of values so far: nothing computed ties them.')

# ================================================================ 5. does the exchange split a level
say('\n== 5. the exchange as a doublet (textbook picture, from memory: a state shared between two wells splits into an even and an odd combination)')
say('   one member a:  (a +- r a)/sqrt2 have norms 2 +- <a, r a> = 4 - 3 lambda^2 (even) and 3 lambda^2 (odd; = lambda^2 <d_0,d_0>/2, along d_0):')
say('     |lambda| = 1/3: even 11/3, odd 1/3;   2/3: even 8/3, odd 4/3;   4/3: even -4/3 (time-like), odd 16/3;   1 (edges): even 1, odd 3;   0: even 4, odd 0 (shared roots have no odd part)')
okd = all(q(add(v, r(v)), add(v, r(v))) == 2 * (4 - 3 * lamf(v) ** 2) and q(add(v, r(v), -1), add(v, r(v), -1)) == 2 * 3 * lamf(v) ** 2 for v in E8pp)
check('5 one member: |a + r a|^2/2 = 4 - 3 lambda^2, |a - r a|^2/2 = 3 lambda^2 for all 240 roots; the odd combination is the lower one for |lambda| = 1/3, 2/3 (every nucleon root of the classes with p = 4/7), the even one (negative) for 4/3', okd)
POSN = {r_: i for i, r_ in enumerate(NUC)}
orthsets = {0: [()]}
for m in range(1, 5):
    orthsets[m] = [s + (x,) for s in orthsets[m - 1] for x in range((s[-1] + 1) if s else 0, 20) if all(G20l[x][y] == 0 for y in s)]
FOURS = orthsets[4]; assert len(FOURS) == 30
typ = lambda s: (sum(1 for x in s if x < 10), sum(1 for x in s if x >= 10))
VC = {}
def V1(s):
    if s not in VC: VC[s] = idet(sub(G20l, s))
    return VC[s]
def mats(l3, c1, c2):
    """integer matrices (times 3): VX = Gram of C1 u r C2; K = <x_i, r x_j>; KP = <y_i, x_j>, y = C1 u C2."""
    m = list(c1) + list(c2); n1 = len(c1); n = len(m)
    G3 = [[3 * G20l[a][b] for b in m] for a in m]
    LL = [[int(l3[a] * l3[b]) for b in m] for a in m]
    VX = [[G3[i][j] - (LL[i][j] if (i < n1) != (j < n1) else 0) for j in range(n)] for i in range(n)]
    K = [[G3[i][j] - (LL[i][j] if (i < n1) == (j < n1) else 0) for j in range(n)] for i in range(n)]
    KP = [[G3[i][j] - (LL[i][j] if j >= n1 else 0) for j in range(n)] for i in range(n)]
    return VX, K, KP
sgn = lambda x: (x > 0) - (x < 0)
RULES = ['split', 'plus', 'minus', 'neg']
GU = {}          # (class, doublet, rule) -> set of types (Z, N) called bound
STAT = {}
for ci, sig, pls in CL:
    pl = pls[0]; l3 = [3 * pl['lam'][NUC[x]] for x in range(20)]
    for k in (1, 2, 3):
        pat = C(); patH = C(); relK = C(); vals = C(); valsH = C()
        for c2 in itertools.combinations(range(20), k):
            v2 = V1(c2)
            if v2 <= 0: continue
            tp2 = typ(c2)
            for f in FOURS:
                VXm, Km, KPm = mats(l3, f, c2); n = 4 + k; den = 3 ** n
                VX = Fr(idet(VXm), den); K = Fr(idet(Km), den); KP = Fr(idet(KPm), den)
                VY = V1(tuple(sorted(f + c2))) if not set(f) & set(c2) else 0
                Np, Nm = VX + K, VX - K
                Hp, Hm = Fr(VY + VX, 2) + KP, Fr(VY + VX, 2) - KP
                pat[(sgn(VX), sgn(Np), sgn(Nm))] += 1; patH[(sgn(VY), sgn(VX), sgn(Hp), sgn(Hm))] += 1
                relK['K = -V' if (K == -VX and VX != 0) else 'K = +V' if (K == VX and VX != 0) else 'K = V = 0' if (K == 0 and VX == 0) else 'K = 0, V != 0' if K == 0 else 'other'] += 1
                if k == 1: vals[(Fr(VX, 16 * v2), Fr(K, 16 * v2))] += 1; valsH[(Fr(VY, 16 * v2), Fr(VX, 16 * v2), Fr(KP, 16 * v2))] += 1
                t = (2 + tp2[0], 2 + tp2[1])
                for dn, (A_, B_, Kk) in (('swap', (Np, Nm, K)), ('hop', (Hp, Hm, KP))):
                    if Kk != 0: GU.setdefault((ci, dn, 'split'), set()).add(t)
                    if A_ > 0: GU.setdefault((ci, dn, 'plus'), set()).add(t)
                    if B_ > 0: GU.setdefault((ci, dn, 'minus'), set()).add(t)
                    if min(A_, B_) < 0: GU.setdefault((ci, dn, 'neg'), set()).add(t)
        STAT[(ci, k)] = dict(pat=pat, patH=patH, relK=relK, vals=vals, valsH=valsH)
    # k = 4 by the rank: sample
    z4 = True
    for f in FOURS[:3]:
        for c2 in itertools.islice(itertools.combinations(range(20), 4), 0, 4845, 97):
            VXm, Km, KPm = mats(l3, f, c2); z4 &= idet(VXm) == 0 and idet(Km) == 0 and idet(KPm) == 0
    STAT[(ci, 4)] = z4
say('\n   5a. SWAP doublet: X = C1 u r C2 (a closed four here, k members there) against r X (the four there, the k here);  N+- = V(X) +- K,  K = det[<x_i, r x_j>]')
say('   class k | share of cases by (sign V, sign N+, sign N-) | how K sits against V')
sg = {1: '+', 0: '0', -1: '-'}
for ci, sig, pls in CL:
    for k in (1, 2, 3):
        st = STAT[(ci, k)]; tot = sum(st['pat'].values())
        say('   c%d k=%d | %s | %s' % (ci, k, '  '.join('%s%s%s: %.1f%%' % (sg[a], sg[b], sg[c_], 100 * v / tot) for (a, b, c_), v in sorted(st['pat'].items(), key=lambda kv: -kv[1])),
                                 '  '.join('%s: %.1f%%' % (kk, 100 * v / tot) for kk, v in sorted(st['relK'].items(), key=lambda kv: -kv[1]))))
        RES['5a_c%d_k%d' % (ci, k)] = dict(pat={''.join(sg[x] for x in kk): v for kk, v in st['pat'].items()}, relK=dict(st['relK']))
    say('   c%d k=4 | V = K = K\' = 0 on the sample (rank 7 < 8): %s' % (ci, STAT[(ci, 4)]))
check('5a k = 3 (A = 7): wherever V != 0 the seven span d_0, r has determinant -1 on their span, K = -V: the EVEN combination is 0 and the ODD one is 2V < 0, in every class; k = 4 (A = 8): everything 0',
      all(set(STAT[(ci, 3)]['relK']) <= {'K = -V', 'K = V = 0'} for ci, _, _ in CL) and all(a <= 0 and b == 0 and c_ <= 0 for ci, _, _ in CL for (a, b, c_) in STAT[(ci, 3)]['pat'])
      and all(STAT[(ci, 4)] for ci, _, _ in CL))
k1 = {ci: STAT[(ci, 1)]['relK'] for ci, _, _ in CL}
k2 = {ci: STAT[(ci, 2)]['relK'] for ci, _, _ in CL}
say('   k = 1 (A = 5), values (V, K)/(V(C1) V(C2)) with counts, classes c0 and c6:')
for ci in (0, 6):
    say('     c%d: ' % ci + '  '.join('(%s, %s):%d' % (fs(a), fs(b), v) for (a, b), v in sorted(STAT[(ci, 1)]['vals'].items())))
    RES['5a_vals_c%d' % ci] = {'%s,%s' % (fs(a), fs(b)): v for (a, b), v in STAT[(ci, 1)]['vals'].items()}
# closed form for k = 1 if there is one: K against V
say('\n   5b. HOP doublet: Y = C1 u C2 in ONE holon against X = C1 u r C2;  N+- = (V(Y) + V(X))/2 +- K\',  K\' = det[<y_i, x_j>]')
say('   class k | share of cases by (sign V(Y), sign V(X), sign N+, sign N-)')
for ci, sig, pls in CL:
    for k in (1, 2, 3):
        st = STAT[(ci, k)]; tot = sum(st['patH'].values())
        say('   c%d k=%d | %s' % (ci, k, '  '.join('%s%s%s%s: %.1f%%' % (sg[a], sg[b], sg[c_], sg[d_], 100 * v / tot) for (a, b, c_, d_), v in sorted(st['patH'].items(), key=lambda kv: -kv[1])[:8])))
        RES['5b_c%d_k%d' % (ci, k)] = {''.join(sg[x] for x in kk): v for kk, v in st['patH'].items()}

say('   k = 1 (A = 5), values (V(Y), V(X), K\')/(V(C1) V(C2)) with counts [added after the first pass: the same objects printed in full], classes c0, c4, c6:')
for ci in (0, 4, 6):
    say('     c%d: ' % ci + '  '.join('(%s, %s, %s):%d' % (fs(a), fs(b), fs(c_), v) for (a, b, c_), v in sorted(STAT[(ci, 1)]['valsH'].items())))
    say('         N+, N-: ' + '  '.join('(%s, %s)' % (fs((a + b) / 2 + c_), fs((a + b) / 2 - c_)) for (a, b, c_), v in sorted(STAT[(ci, 1)]['valsH'].items())))
check('5b in the classes c0 to c3 (p = 4/7, one of the two links a place or the origin, the other an added place) a four with ONE member hopping (A = 5) has both combinations positive in every case, although V(X) < 0 in a fifth of them; with two or three members (A = 6, 7) negative combinations occur; in the other six classes A = 5 has negative ones too',
      all(all(c_ > 0 and d_ > 0 for (a, b, c_, d_) in STAT[(ci, 1)]['patH']) for ci in range(4)) and all(any(min(c_, d_) < 0 for (a, b, c_, d_) in STAT[(ci, k)]['patH']) for ci in range(4) for k in (2, 3))
      and all(any(min(c_, d_) < 0 for (a, b, c_, d_) in STAT[(ci, 1)]['patH']) for ci in range(4, 10)))

# GUIDE
say('\n   5c. GUIDE (measured side: run 2174\'s loader, bound = at least one level below the lowest break-up threshold; nothing fitted). Rules fixed in predictions.md:')
say('   a nuclide (Z, N), 5 <= A <= 8, Z, N >= 2, is called bound iff SOME closed four C1 and SOME C2 of (Z-2, N-2) nucleon roots with V(C2) > 0 has: split: K != 0; plus: N+ > 0; minus: N- > 0; neg: min(N+, N-) < 0')
NUCL = [k for k in sorted(MEAS, key=lambda k: (k[0] + k[1], k[0])) if 5 <= k[0] + k[1] <= 8 and k[0] >= 2 and k[1] >= 2 and MEAS[k]['n'] is not None]
say('   the %d nuclides: ' % len(NUCL) + ', '.join('%s %s' % (nm(k), 'bound' if MEAS[k]['n'] >= 1 else 'unbound') for k in NUCL))
out = collections.defaultdict(list)
for dn in ('swap', 'hop'):
    for rl in RULES:
        for ci, _, _ in CL:
            s = GU.get((ci, dn, rl), set())
            key = tuple(k in s for k in NUCL)
            out[(dn, rl, key)].append(ci)
say('   doublet rule | classes | hits of %d | called bound | misses' % len(NUCL))
BEST = {}
for (dn, rl, key), cis in sorted(out.items(), key=lambda kv: (kv[0][0], RULES.index(kv[0][1]), kv[1])):
    hit = sum(1 for k, b in zip(NUCL, key) if b == (MEAS[k]['n'] >= 1))
    miss = [nm(k) + (' b' if b else ' u') for k, b in zip(NUCL, key) if b != (MEAS[k]['n'] >= 1)]
    say('   %-4s %-5s | %s | %2d | %s | %s' % (dn, rl, ' '.join('c%d' % c for c in cis), hit, ' '.join(nm(k) for k, b in zip(NUCL, key) if b) or '-', '; '.join(miss) or '-'))
    BEST[(dn, rl, tuple(cis))] = hit
    RES['5c_%s_%s_%s' % (dn, rl, '_'.join(map(str, cis)))] = dict(hits=hit, miss=miss)
base = sum(1 for k in NUCL if MEAS[k]['n'] == 0)
say('   baseline (nothing bound): %d of %d;  the measured classes by A: ' % (base, len(NUCL)) + ' | '.join('A=%d: %s' % (A, ', '.join('%s %s' % (nm(k), 'b' if MEAS[k]['n'] >= 1 else 'u') for k in NUCL if sum(k) == A)) for A in (5, 6, 7, 8)))
RES['5c_baseline'] = base
def qn(dn, rl, ci):
    s = GU.get((ci, dn, rl), set())
    return ((3, 3) in s and (3, 4) in s) and not ((2, 3) in s or (3, 2) in s) and (4, 4) not in s
yes = [(dn, rl, ci) for dn in ('swap', 'hop') for rl in RULES for ci, _, _ in CL if qn(dn, rl, ci)]
say('   THE ONE QUESTION (Li-6, Li-7 bound; He-5, Li-5, Be-8 not): rules and classes that say yes: %s' % (yes or 'none'))
RES['5c_question_yes'] = [list(map(str, y)) for y in yes]

say('\nchecks: %d, failing: %d %s   (%.0f s)' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
