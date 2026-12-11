import os, json, math
from collections import Counter, defaultdict
import sympy as sp
import mpmath as mp
mp.mp.dps = 60
from lib import *
out = open(os.path.join(HERE, 'out3.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n')
x, r = sp.symbols('x r')
L = sp.Poly(x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1, x)
Lr = L.as_expr().subs(x, r)
def red(e):  # reduce polynomial in r mod L
    return sp.rem(sp.expand(e), Lr, r)
def inv(e):
    return sp.invert(red(e), Lr, r)
roots = e8_roots()
rho_n = [z for z in sp.Poly(L, x).nroots(n=60, maxsteps=2000) if abs(sp.im(z)) < 1e-40 and sp.re(z) > 1][0]
rho_n = mp.mpf(str(sp.re(rho_n)))
P('rho (Lehmer) =', mp.nstr(rho_n, 30))
# matrices
def mat(order):
    cols = []
    for j in range(10):
        e = [0]*10; e[j] = 1; cols.append(apply(e, order))
    return sp.Matrix(10, 10, lambda i, j: cols[j][i])
Gm = sp.Matrix(10, 10, lambda i, j: C[i][j])
def eigvec(T, lam):
    """right eigenvector for root lam (a symbol-reduced element) via projector q(T) e0, lam given as poly in r (mod L)"""
    # q(x) = L(x)/(x - lam), coefficients in Z[r]
    co = sp.Poly(L, x).all_coeffs()  # high to low
    n = len(co)-1
    q = []  # Horner: b_{n-1} = c_n, b_{j-1} = c_j + lam b_j
    b = co[0]; q.append(b)
    for c in co[1:-1]:
        b = red(c + lam*b); q.append(b)
    # q[0] x^{n-1} + ... 
    res = []
    for e0 in range(10):
        ev = sp.zeros(10, 1); ev[e0] = 1
        acc = sp.zeros(10, 1); pw = sp.eye(10)
        for coef in reversed(q):
            acc += coef*(pw*ev); pw = T*pw
        acc = acc.applyfunc(red)
        if any(z != 0 for z in acc): return acc
    raise Exception
def ipv(u, v): return red(sum(u[i]*Gm[i, j]*v[j] for i in range(10) for j in range(10)))
rinv = inv(r)   # 1/rho as polynomial in rho
P('1/rho =', sp.expand(rinv))
def decv(v):
    k = red(v[8]-v[9]); m = red(v[9])
    a = [red(v[i]-v[8]*delta9[i]) for i in range(8)]
    return a, k, m
def run(name, order):
    P('\n==========', name)
    T = mat(order)
    assert sp.expand(T.charpoly(x).as_expr() - L.as_expr()) == 0
    u = eigvec(T, r); w = eigvec(T, rinv)
    assert all(red(sum(T[i, j]*u[j] for j in range(10)) - r*u[i]) == 0 for i in range(10))
    assert all(red(sum(T[i, j]*w[j] for j in range(10)) - rinv*w[i]) == 0 for i in range(10))
    P('<u,u> =', ipv(u, u), '<w,w> =', ipv(w, w), '<u,w> =', sp.factor(ipv(u, w)) if False else ipv(u, w))
    au, ku, mu = decv(u); aw, kw, mw = decv(w)
    # normalise u,w so k = 1
    ik = inv(ku); u = u.applyfunc(lambda z: red(z*ik)); au, ku, mu = decv(u)
    ikw = inv(kw); w = w.applyfunc(lambda z: red(z*ikw)); aw, kw, mw = decv(w)
    P('u normalised k_u = 1: m_u =', sp.expand(mu), '(= rho? ', red(mu - r) == 0, ' = 1/rho? ', red(mu - rinv) == 0, ')')
    P('w normalised k_w = 1: m_w =', sp.expand(mw), '(= rho? ', red(mw - r) == 0, ' = 1/rho? ', red(mw - rinv) == 0, ')')
    # E8 part vs Tvec
    rat = []
    for i in range(8):
        rat.append(sp.expand(red(au[i]*inv(TVEC[i]))) if False else au[i])
    P('E8 part of u (coords in node basis, polynomials in rho):')
    for i in range(8): P('   a_u[%d] =' % i, sp.expand(au[i]))
    # proportional to Tvec?
    cross = [red(au[i]*TVEC[j] - au[j]*TVEC[i]) for i in range(8) for j in range(i+1, 8)]
    P('E8 part of u proportional to b = Tvec?', all(z == 0 for z in cross), '(number of nonzero 2x2 minors: %d of %d)' % (sum(1 for z in cross if z != 0), len(cross)))
    bb = pair8(TVEC, TVEC)
    lam = red(sum(au[i]*C[i][j]*TVEC[j] for i in range(8) for j in range(8)) * sp.Rational(1, bb)); 
    P('<a_u, b>/<b,b> =', sp.expand(lam), '   <b,b> =', bb)
    aperp = [red(au[i]-lam*TVEC[i]) for i in range(8)]
    P('a_u - lam b == 0 ?', all(z == 0 for z in aperp))
    # u in span(delta, delta') only if a_u = 0
    P('a_u == 0 (u inside U)?', all(z == 0 for z in au))
    # is plane span(u,w) = U ? i.e. delta in span(u,w): rank test numerically (exact)
    M = sp.Matrix([list(u), list(w), DELTA, DELTAP]).T
    P('rank of [u,w,delta,delta\'] over Q(rho) (2 would mean plane = U):', 'computed numerically ->', None)
    return T, u, w, au, aw
res = {}
for name, order in [('V1 W10 = s9 o W9 (tick order, s9 last)', TICK9+[9]), ('V3 Lean T10 (0..9)', list(range(10)))]:
    res[name] = run(name, order)
# numeric rank / angles
import pickle

# ---- per-root pair (c_+, c_-) and projection norm, V1
P('\n==== 3. the pair (c_+, c_-) of every root, lift (a,0,0), V1 turn; u,w normalised k=1')
name = 'V1 W10 = s9 o W9 (tick order, s9 last)'
T, u, w, au, aw = res[name]
uw = ipv(u, w)
f_ = lambda e: mp.mpf(str(sp.N(e.subs(r, sp.Float(str(rho_n), 55)), 55)))
uwN = f_(uw)
auN = [f_(z) for z in au]; awN = [f_(z) for z in aw]
def pair_n(vec, a): return sum(vec[i]*C[i][j]*a[j] for i in range(8) for j in range(8))
# E classes
rec = {}
for a in roots:
    v = lift(a,0,0); g=[]
    for t in range(30):
        v2 = apply(v, TICK9); g.append(-(dec(v2)[1]-dec(v)[1])); v = v2
    E_ = g.count(0); rec[a] = dict(g=g, E=E_, Q=30-E_, f=sum(g), sq=sum(z*z for z in g))
data = {}
for a in roots:
    cp = pair_n(awN, a)/uwN        # c_+ = <w,v>/<w,u>
    cm = pair_n(auN, a)/uwN        # c_- = <u,v>/<u,w>
    Pn = 2*cp*cm*uwN
    data[a] = (cp, cm, Pn)
P('<u,w> numerically =', mp.nstr(uwN, 20), ' (sign: u,w future/past null pair)')
byc = defaultdict(list)
for a in roots: byc[(rec[a]['E'], rec[a]['Q'])].append(a)
P('class (E,Q): n | distinct P(a) | P min..max | distinct c_+/c_- | c_+/c_- min..max | N=E/Q | 4EQ/900')
for cl in sorted(byc):
    L_ = byc[cl]
    Ps = [data[a][2] for a in L_]; Rs = [data[a][0]/data[a][1] if data[a][1] != 0 else mp.inf for a in L_]
    dp = len(set(mp.nstr(z, 15) for z in Ps)); dr = len(set(mp.nstr(z, 15) for z in Rs))
    P('  ', cl, len(L_), dp, mp.nstr(min(Ps), 8), mp.nstr(max(Ps), 8), '|', dr, mp.nstr(min(Rs), 6), mp.nstr(max(Rs), 6), '| N=%.5f' % (cl[0]/cl[1]), ' 4EQ/900=%.5f' % (4*cl[0]*cl[1]/900))
P('c_+ = 0 for any root:', sum(1 for a in roots if abs(data[a][0]) < 1e-40), ' c_- = 0:', sum(1 for a in roots if abs(data[a][1]) < 1e-40))
Pall = [data[a][2] for a in roots]
P('P(a) over all 240: distinct values', len(set(mp.nstr(z, 15) for z in Pall)), ' min', mp.nstr(min(Pall), 10), ' max', mp.nstr(max(Pall), 10), ' (root norm is 2: P is the plane part; the rest is the other 8 dims)')
# is P a function of f?
byf = defaultdict(set)
for a in roots: byf[rec[a]['f']].add(mp.nstr(data[a][2], 12))
P('distinct P per signed f:', {k: len(v) for k, v in sorted(byf.items())})
# correlation of log|c+/c-|/2 with artanh(u_class) and of P with class
import numpy as np
xs=[]; ys=[]
for a in roots:
    E_,Q_ = rec[a]['E'], rec[a]['Q']
    if E_ and data[a][1] != 0 and data[a][0]/data[a][1] > 0:
        xs.append(0.5*math.log(Q_/E_)); ys.append(float(0.5*mp.log(data[a][0]/data[a][1])))
if len(xs) > 3: P('corr(phi_class, (1/2)ln(c_+/c_-)) over', len(xs), 'roots with positive ratio:', np.corrcoef(xs, ys)[0, 1])
P('roots with c_+/c_- > 0:', sum(1 for a in roots if data[a][1] != 0 and data[a][0]/data[a][1] > 0), 'of 240')
# exact: the pair as elements of Q(rho): compute P exactly for one root and show the fixed-field coefficients, check sigma invariance
a0 = roots[17]
cpx = red(sum(aw[i]*C[i][j]*a0[j] for i in range(8) for j in range(8)))
cmx = red(sum(au[i]*C[i][j]*a0[j] for i in range(8) for j in range(8)))
Pex = red(2*cpx*cmx*inv(uw))
sig = lambda e: red(e.subs(r, rinv))
P('exact P(a0) in Q(rho): sigma-invariant (rho -> 1/rho)?', red(sig(Pex) - Pex) == 0, ' P =', sp.expand(Pex))
# exact: all 240 are sigma-invariant
allinv = all(red(sig(red(2*sum(aw[i]*C[i][j]*a[j] for i in range(8) for j in range(8))*sum(au[i]*C[i][j]*a[j] for i in range(8) for j in range(8))*inv(uw))) - red(2*sum(aw[i]*C[i][j]*a[j] for i in range(8) for j in range(8))*sum(au[i]*C[i][j]*a[j] for i in range(8) for j in range(8))*inv(uw))) == 0 for a in roots[:40])
P('sigma-invariance of P(a) exactly, first 40 roots:', allinv)
