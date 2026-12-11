"""Run 1998: the two light-cone numbers of a root at E_n: k+, k-, the invariant mu^2 = 2 k+ k- <u+,u-> and the rapidity
y = (1/2) ln|k+/k-|; the state m turns later and its frame; H (mass ratios = e^(dy)) as a guide.
Exact: integer matrices; Q(lambda_n) as integer vectors modulo the Salem factor (code of run 1996).  Digits (mpmath) for display
and for pre-screens only; every statement called exact is tested in integers.  src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import os, json, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np, sympy as sp, mpmath as mp
import physics.spacetime as ST, physics.tick as Tk, physics.labels as Lb, physics.frame as Fm
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
x = sp.symbols('x')
R = list(ROOTS); Rs = set(R)
STD = list(Tk.STANDARD_ORDER)
LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a); print(s); LOG.append(s); sys.stdout.flush()
def nf(v, d=8): return mp.nstr(v, d)
OUT = {}

# ------------------------------------------------------------------ storey, orders, field (run 1996)
def storey(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n)); L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8): Bm[i, i] = 1
    for j in range(k):
        for i in range(n): Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == sp.Matrix(CARTAN.tolist()) and G[:8, 8:].is_zero_matrix and G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1); e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * C)) * Bm).tolist(), dtype=object)
    def word(order):
        M = np.array(sp.eye(n).tolist(), dtype=object)
        for i in order: M = Sx[9 if i == 0 else i].dot(M)
        return M
    return dict(n=n, k=k, G=np.array(G.tolist(), dtype=object), word=word)

def orders(n):
    up = list(range(10, n + 1)); dn = up[::-1]
    return {'c': STD + up, "c'": STD + dn, 'b': dn + STD, 'lit': list(range(n, 0, -1)),
            'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)]}
ORDTXT = {'c': 'c  = tick(std) then s_10..s_n (run 1996\'s c_n)', "c'": "c' = tick(std) then s_n..s_10", 'b': 'b  = s_n..s_10 then tick(std)',
          'lit': 'lit = s_n first .. s_1 last', 'bip': 'bip = bipartite'}

class Field:
    def __init__(self, S):
        self.S = S; self.d = len(S) - 1; assert S[-1] == 1 and S[0] == 1
        inv = self.red([-c for c in S[1:]])                       # 1/lambda
        assert self.mul(inv, self.red([0, 1])) == self.red([1])
        self.ipw = [self.red([1])]
        for _ in range(self.d - 1): self.ipw.append(self.mul(self.ipw[-1], inv))
        self.inv = inv
    def red(self, p):
        p = list(p)
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d): p[len(p) - self.d + i] -= c * self.S[i]
        return p + [0] * (self.d - len(p))
    def mul(self, a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b): out[i + j] += u * v
        return self.red(out)
    def lampow(self, r):
        base = self.red([0, 1]) if r >= 0 else self.inv
        p = self.red([1])
        for _ in range(abs(r)): p = self.mul(p, base)
        return p
    def sig(self, p):                                             # lambda -> 1/lambda
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d): out[j] += c * self.ipw[i][j]
        return out
def ev(p, lam): return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def analyse(n, T, G):
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
    fac = sp.factor_list(P.as_expr())[1]
    cyc, sal = [], []
    for f, e in fac:
        fp = sp.Poly(f, x); rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]; S = [int(c) for c in reversed(Sp.all_coeffs())]; d = len(S) - 1
    assert S == S[::-1]
    Cy = sp.Poly(1, x)
    for f, e in cyc: Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    F = Field(S)
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))): pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x); Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]; Dc = Dc + [0] * (d - len(Dc))
    for i in range(8, 10):                                         # spot check (run 1996 checked all entries): rows of two links
        for j in range(n):
            assert [int(T[i, :].dot(A[m][:, j])) for m in range(d)] == F.red([0] + [int(A[m][i, j]) for m in range(d)])
    assert [int(sum(A[m][i, i] for i in range(n))) for m in range(d)] == Dc
    lam = mp.findroot(lambda z: ev(S, z), max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20), tol=mp.mpf(10)**(-60))
    return dict(cycl=[(str(f.as_expr()), e) for f, e in cyc], Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam)

# ------------------------------------------------------------------ labels
old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
matter = Lb.matter_roots()
C8 = np.array(CARTAN.tolist(), dtype=object)
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    l = tk[r].generation
    if l is None: return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
def pn(p): return ''.join(PN[i] for i in sorted(p)) if p else '-'
def cstate(r):
    y = Lb._y(r, Lb.CS5); return tuple(y[i] - sum(y[:3]) / 3 for i in range(3))
W = Tk.tick_matrix(STD); Wp = [np.eye(8, dtype=np.int64)]
for _ in range(30): Wp.append(W @ Wp[-1])
def act(M, r): return tuple(int(v) for v in M @ np.array(r, dtype=np.int64))
bits = {r: Tk.bits(r) for r in R}
def sto(r): return max(i + 1 for i in range(8) if r[i] != 0)
# W^6 orbits (the tick's places)
seen = set(); ORB = []
for r in R:
    if r in seen: continue
    o = [r]; yy = act(Wp[6], r)
    while yy != r: o.append(yy); yy = act(Wp[6], yy)
    seen.update(o); ORB.append(o)
ORB5 = [o for o in ORB if len(o) == 5]
# older states on the four copies
BYOLD = defaultdict(dict)
for r in matter:
    l = old[r]
    if l.generation > 0: BYOLD[(l.kind, str(l.colour), str(l.T3))][l.generation] = r
# the day-sum frame as a linear map E8 -> four links
FR = np.array([[Fm.frame(tuple(1 if j == i else 0 for j in range(8)))[q] for i in range(8)] for q in range(4)], dtype=object)
assert all(tuple(int(v) for v in FR.dot(np.array(r, dtype=object))) == tuple(Fm.frame(r)) for r in R)

say('Run 1998.  Normalisation: u+ and u- have coordinate 1 on the link n_1; mu^2 = 2 k+ k- <u+,u-> (free of it); y = (1/2) ln|k+/k-| (one constant per storey).')
say('Sign: the form of E_n has signature (n-1, 1); mu^2 is the squared length of the part of the root in the plane of u+, u-; mu^2 < 0 is time-like, mu^2 = 2 - |a_perp|^2 <= 2.')

DATA = {}      # (n, order) -> dict of per-root numbers
def compute(n, name, order, st):
    G = st['G']; T = st['word'](order)
    assert (T.T.dot(G).dot(T) == G).all()
    an = analyse(n, T, G); F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
    mu_ = 1 / lam
    Dp, Dm = ev(D, lam), ev(D, mu_)
    def Ncol(z, j): return [ev([int(A[m][i, j]) for m in range(d)], z) for i in range(n)]
    cp, cm = Ncol(lam, 8), Ncol(mu_, 8)
    up = [v / cp[8] for v in cp]; um = [v / cm[8] for v in cm]
    Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n) if G[i, j] != 0)
    upum = Gf(up, um)
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    num = {r: [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)] for r in R}
    snum = {r: F.sig(num[r]) for r in R}
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object); Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    sD = F.sig(D)
    kp = {r: ev(num[r], lam) / Dp for r in R}; km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    # exact: mu^2 = 2 q / D is fixed by sigma ; k- = sigma(k+) is how km is computed
    fixed = all(F.mul(q[r], sD) == F.mul(F.sig(q[r]), D) for r in R)
    idn = max(abs(mu2[r] - 2 * kp[r] * km[r] * upum) for r in R)
    return dict(n=n, name=name, T=T, G=G, F=F, A=A, D=D, lam=lam, d=d, up=up, um=um, upum=upum, num=num, snum=snum, q=q, kp=kp, km=km, mu2=mu2, y=y,
                fixed=fixed, idn=idn, cycl=an['cycl'], Sp=an['Sp'], Dp=Dp, Dm=Dm, st=st)

def exact_turns(X, a, b):
    """2 (y_a - y_b) / ln lambda as an exact integer t if num_a sig(num_b) = +- lambda^t sig(num_a) num_b, else None (pre-screen in digits)."""
    F = X['F']; lam = X['lam']
    t = 2 * (X['y'][a] - X['y'][b]) / mp.log(lam); ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30): return None
    lhs = F.mul(X['num'][a], X['snum'][b]); rhs = F.mul(F.lampow(ti), F.mul(X['snum'][a], X['num'][b]))
    if lhs == rhs or lhs == [-v for v in rhs]: return ti
    return None

def section1(X):
    n, name = X['n'], X['name']; lam = X['lam']; F = X['F']; mu2, y, kp, km, q = X['mu2'], X['y'], X['kp'], X['km'], X['q']
    say('\n' + '-' * 100); say('E%d, order %s : lambda = %s ; cyclotomic part %s ; Salem degree %d ; <u+,u-> = %s' % (n, ORDTXT[name], nf(lam, 20), X['cycl'], X['d'], nf(X['upum'], 12)))
    say(' 1. k-, mu^2, y on the 240 roots')
    say('   exact: mu^2 = 2 <a, Pi_lambda a> is fixed by lambda -> 1/lambda (lies in Q(lambda + 1/lambda)) on 240 roots: %s ; |mu^2 - 2 k+ k- <u+,u->| max = %s' % (X['fixed'], nf(X['idn'], 3)))
    vals = defaultdict(list)
    for r in R: vals[tuple(q[r])].append(r)
    mv = sorted(mu2[v[0]] for v in vals.values())
    rat = sum(1 for kq in vals if sp.Matrix([kq, X['D']]).rank() < 2)
    neg_ = sum(1 for r in R if mu2[r] < 0); zero = sum(1 for r in R if not any(q[r]))
    say('   mu^2: distinct values %d (classes of size %s) ; rational values: %d ; time-like (mu^2 < 0): %d, zero: %d, space-like: %d ; min %s, max %s' % (
        len(vals), dict(sorted(Counter(len(v) for v in vals.values()).items())), rat, neg_, zero, 240 - neg_ - zero, nf(mv[0], 8), nf(mv[-1], 8)))
    say('   sum of mu^2 over the 240 roots = %s (= 60 x 2 x 2/8 x ... : 240 x 2 x 2/8 = 120 if the plane were inside E8; here %s of |plane|) ; |a_perp|^2 = 2 - mu^2 in [%s, %s]' % (
        nf(sum(mu2.values()), 12), nf(sum(mu2.values()) / 120, 8), nf(2 - mv[-1], 6), nf(2 - mv[0], 6)))
    def is_fn(keyf, rootset):
        dd = defaultdict(set)
        for r in rootset: dd[keyf(r)].add(tuple(q[r]))
        return all(len(v) == 1 for v in dd.values()), len(dd), sum(1 for v in dd.values() if len(v) == 1)
    mat_pos = [r for r in matter if old[r].generation > 0]
    say('   older labels (128 matter roots; a and -a have the same mu^2): one value per kind: %s ; per generation: %s ; per (kind, generation): %s ; per (kind, colour, T3, generation) trivially' % (
        is_fn(lambda r: old[r].kind, mat_pos)[0], is_fn(lambda r: old[r].generation, mat_pos)[0], '%s (%d classes, %d with one value)' % is_fn(lambda r: (old[r].kind, old[r].generation), mat_pos)))
    say('   tick labels (240 roots): one value per kind: %s ; per place: %s ; per (kind, place): %s ; constant along the five places of one state (W^6 orbits): %d of %d orbits' % (
        is_fn(lambda r: tk[r].kind, R)[0], is_fn(lambda r: pn(places(r)), R)[0], '%s (%d classes, %d with one value)' % is_fn(lambda r: (tk[r].kind, pn(places(r))), R),
        sum(1 for o in ORB5 if len({tuple(q[v]) for v in o}) == 1), len(ORB5)))
    say('   sign of mu^2 by older copy (time-like, space-like): %s' % {g: (sum(1 for r in mat_pos if old[r].generation == g and mu2[r] < 0), sum(1 for r in mat_pos if old[r].generation == g and mu2[r] > 0)) for g in (1, 2, 3, 4)})
    say('   sign of mu^2 by tick kind (time-like, space-like): %s' % {kk: (sum(1 for r in R if tk[r].kind == kk and mu2[r] < 0), sum(1 for r in R if tk[r].kind == kk and mu2[r] > 0)) for kk in sorted({tk[r].kind for r in R})})
    say('   mu^2(W a) = mu^2(a) exactly on %d of 240 roots (roots with g_1(a) = 0: %d)' % (sum(1 for r in R if q[act(W, r)] == q[r]), sum(1 for r in R if bits[r][1] == 0)))
    # y: range, symmetry
    ys = sorted(y.values()); ll = mp.log(lam)
    sym = max(abs((ys[i] + ys[-1 - i]) - (ys[0] + ys[-1])) for i in range(len(ys)))
    say('   y: range %s .. %s (width %s turns of ln lambda = %s) ; multiset of y symmetric about its middle (y -> const - y): max deviation %s' % (nf(ys[0], 8), nf(ys[-1], 8), nf((ys[-1] - ys[0]) / ll, 8), nf(ll, 10), nf(sym, 3)))
    OUT.setdefault('mu2_summary', {})['E%d %s' % (n, name)] = dict(distinct=len(vals), timelike=neg_, spacelike=240 - neg_ - zero, min=nf(mv[0], 12), max=nf(mv[-1], 12), ywidth_turns=nf((ys[-1] - ys[0]) / ll, 10), ysym=nf(sym, 3))
    if name != 'c': return
    # ---- only for c_n: the bits formulas
    numk = None
    # kappa = k+(n_k): c(a) = W a + g_1(a) n_k
    T = X['T']; k = n - 8
    fed = Counter(); e8ok = True
    for r in R:
        v = T[:, :8].dot(np.array(r, dtype=object)); e8ok &= tuple(int(t) for t in v[:8]) == act(W, r)
        for jx, t in enumerate(v[8:]):
            if t: fed[(jx + 1, int(t) // bits[r][1])] += 1
    (jf, sg), = list(fed)
    numk = [sg * int(X['A'][m][8, 8 + jf - 1]) for m in range(X['d'])]
    kap = ev(numk, lam) / X['Dp']; kapm = ev(numk, 1 / lam) / X['Dm']
    say('   c(a) = W a + g_1(a) x (%s n_%d) on 240 roots: %s ; kappa = %s, sigma(kappa) = %s' % ('+' if sg > 0 else '-', jf, e8ok and len(fed) == 1, nf(kap, 14), nf(kapm, 14)))
    # k- formula, exact: (lambda^-30 - 1) k- = sigma(kappa) sum lambda^-(30-t) g_t   <=> sigma of CRY-1760's identity; and the two series
    L30 = F.lampow(30); L30m1 = list(L30); L30m1[0] -= 1
    okp = all(F.mul(L30m1, X['num'][r]) == F.mul(numk, F.red([bits[r][t % 30] for t in range(30, 0, -1)])) for r in R)
    okm = all(F.mul(F.sig(L30m1), X['snum'][r]) == F.mul(F.sig(numk), F.sig(F.red([bits[r][t % 30] for t in range(30, 0, -1)]))) for r in R)
    ser_p = max(abs(kp[r] - kap * sum(lam**(-t) * bits[r][t % 30] for t in range(1, 31)) / (1 - lam**(-30))) for r in R)
    ser_m = max(abs(km[r] + kapm * sum(lam**(-s) * bits[r][(-s) % 30] for s in range(0, 30)) / (1 - lam**(-30))) for r in R)
    say('   EXACT: (lambda^30 - 1) k+(a) = kappa sum_t lambda^(30-t) g_t(a): %s ; (lambda^-30 - 1) k-(a) = sigma(kappa) sum_t lambda^-(30-t) g_t(a): %s' % (okp, okm))
    say('   as series (digits): k+ = kappa sum_(t>=1) lambda^-t g_t (the bits to come): max dev %s ; k- = -sigma(kappa) sum_(s>=0) lambda^-s g_(-s) (the bits behind): max dev %s' % (nf(ser_p, 3), nf(ser_m, 3)))
    # mu^2 = C B(lambda) B(1/lambda) = C sum_l a_l lambda^l, a_l the aperiodic autocorrelation of g_1..g_30
    def auto(r):
        g = [bits[r][t % 30] for t in range(1, 31)]
        return tuple(sum(g[i] * g[i + l] for i in range(30 - l)) for l in range(30))
    Cs = []
    for r in R:
        au = auto(r); bb = au[0] + sum(au[l] * (lam**l + lam**(-l)) for l in range(1, 30))
        if bb != 0: Cs.append(mu2[r] / bb)
    autos = defaultdict(set)
    for r in R: autos[auto(r)].add(tuple(q[r]))
    say('   mu^2(a) = C sum_l a_l(a) lambda^l with a_l = sum_t g_t g_(t+l) (autocorrelation of the day\'s bits cut at t = 1), C = 2 <u+,u-> kappa sigma(kappa) / ((lambda^30-1)(lambda^-30-1)) = %s : spread of C over roots %s ; distinct autocorrelations %d against distinct mu^2 %d' % (
        nf(Cs[0], 12), nf(max(Cs) - min(Cs), 3), len(autos), len(vals)))
    say('     check C: %s' % nf(2 * X['upum'] * kap * kapm / ((lam**30 - 1) * (lam**(-30) - 1)), 12))
    # the reversal: a root map R_s with g_t(R a) = eps g_(s-t)(a)
    bmap = defaultdict(list)
    for r in R: bmap[tuple(bits[r])].append(r)
    say('   bit strings distinct on the 240 roots: %s' % (len(bmap) == 240))
    found = []
    for s in range(30):
        for eps in (1, -1):
            img = {}
            for r in R:
                h = tuple(eps * bits[r][(s - t) % 30] for t in range(30))
                if h in bmap and len(bmap[h]) == 1: img[r] = bmap[h][0]
            if len(img) == 240: found.append((s, eps, img))
    say('   reversal of the bits g_t(R a) = eps g_(s-t)(a) is a map of the 240 roots for (s, eps) in: %s' % [(s, e) for s, e, _ in found])
    for s, eps, img in found:
        iso = all(inner(img[a], img[b]) == inner(a, b) for a in R[:40] for b in R)
        r0 = R[0]
        ex = all(F.mul(X['num'][img[a]], X['snum'][r0]) == F.mul(X['num'][img[r0]], X['snum'][a]) for a in R)
        if s in (0, 1, 2) or ex:
            c0 = kp[img[r0]] / km[r0]
            yy = [y[img[a]] + y[a] for a in R]
            say('     (s = %d, eps = %+d): isometry of E8: %s ; involution: %s ; k+(R a) = c0 k-(a) exactly with one c0 for all roots: %s (c0 = %s) ; mu^2(R a) = mu^2(a): %s ; y(R a) + y(a): min %s max %s' % (
                s, eps, iso, all(img[img[a]] == a for a in R), ex, nf(c0, 10), all(q[img[a]] == q[a] for a in R), nf(min(yy), 10), nf(max(yy), 10)))
            if ex:
                X['Rmap'] = img
                say('       R on labels: older copy -> copy of R a (128 matter roots, signs dropped): %s ; tick kind kept (up to conjugation): %d of 240 ; tick place sets kept: %d of 240' % (
                    dict(sorted(Counter((abs(old[a].generation), abs(old[img[a]].generation) if old[img[a]].generation else 0) for a in matter).items())),
                    sum(1 for a in R if tk[a].kind.lstrip('-') == tk[img[a]].kind.lstrip('-') or tk[a].kind == tk[img[a]].kind), sum(1 for a in R if places(a) == places(img[a]))))
    X['kap'] = kap; X['numk'] = numk

def section2(X, full):
    n, name = X['n'], X['name']; lam = X['lam']; ll = mp.log(lam); y, mu2, q, kp = X['y'], X['mu2'], X['q'], X['kp']
    say(' 2. y by kind and generation   (dy in turns = dy / ln lambda ; * = exact whole or half number of turns, tested in Q(lambda))')
    # older labels
    hits = Counter(); spread3 = []; spread4 = []; rows_ = []
    for key in sorted(BYOLD):
        rr = BYOLD[key]; yv = [y[rr[j]] for j in (1, 2, 3, 4)]
        dy = [(yv[j] - yv[0]) / ll for j in (1, 2, 3)]
        ex = [exact_turns(X, rr[j], rr[1]) for j in (2, 3, 4)]
        for i_, j_ in itertools.combinations((1, 2, 3, 4), 2):
            t = exact_turns(X, rr[j_], rr[i_])
            if t is not None: hits[Fr(t, 2)] += 1
        spread3.append((max(yv[:3]) - min(yv[:3])) / ll); spread4.append((max(yv) - min(yv)) / ll)
        rows_.append((key, yv, dy, ex, [mu2[rr[j]] for j in (1, 2, 3, 4)]))
    if full:
        say('   older labels: state (kind, colour, T3): y on copies 1..4 | dy to copy 1 in turns | mu^2 on copies 1..4')
        for key, yv, dy, ex, m2 in rows_:
            say('     %-5s %-9s %-5s y = %s | dy = %s | mu^2 = %s' % (key[0], key[1], key[2], [nf(v, 5) for v in yv], ['%s%s' % (nf(v, 6), '*' if e is not None else '') for v, e in zip(dy, ex)], [nf(v, 5) for v in m2]))
    say('   older labels: spread of y over copies 1, 2, 3 of one state: %s .. %s turns (median %s) ; over all four: %s .. %s ; exact whole/half steps between copies (96 pairs): %s' % (
        nf(min(spread3), 5), nf(max(spread3), 5), nf(sorted(spread3)[8], 5), nf(min(spread4), 5), nf(max(spread4), 5), dict(hits) if hits else 'none'))
    # is dy between copies the same for all states (as k+ is additive, it should not be)
    dset = {tuple(nf(v, 8) for v in r_[2]) for r_ in rows_}
    lad = []
    for key in sorted(BYOLD):
        rr = BYOLD[key]; t12 = exact_turns(X, rr[2], rr[1]); t23 = exact_turns(X, rr[3], rr[2])
        if t12 is not None and t12 == t23: lad.append(('%s %s' % (key[0], key[1]), str(Fr(t12, 2)), [nf(mu2[rr[j]], 5) for j in (1, 2, 3)]))
    say('   older labels: states whose copies 1 -> 2 -> 3 (storeys 6, 7, 8) are two EQUAL exact steps (state, turns per copy, mu^2 on the three): %d of 16: %s' % (len(lad), lad))
    say('   older labels: dy between copies is the same for all 16 states: %s (%d different triples)' % (len(dset) == 1, len(dset)))
    # tick labels
    stepc = Counter(); pairc = Counter(); spreads = []; mu_const = 0; tab = []
    for o in ORB5:
        yv = [y[v] for v in o]; spreads.append((max(yv) - min(yv)) / ll)
        mu_const += len({tuple(q[v]) for v in o}) == 1
        st_ = []
        for i in range(5):
            t = exact_turns(X, o[(i + 1) % 5], o[i]); st_.append(t)
            if t is not None: stepc[Fr(t, 2)] += 1
        for i, j in itertools.combinations(range(5), 2):
            t = exact_turns(X, o[j], o[i])
            if t is not None: pairc[abs(Fr(t, 2))] += 1
        tab.append((tk[o[0]].kind, str(tk[o[0]].T3), o, yv, st_))
    say('   tick labels: the 44 states on five places (W^6): exact whole/half steps place -> next place (220 steps), by turns: %s' % dict(sorted(stepc.items())))
    say('     exact whole/half differences over all 440 unordered pairs of places of one state, by |turns|: %s' % dict(sorted(pairc.items())))
    say('     spread of y over the five places of one state: min %s, median %s, max %s turns ; states with one mu^2 on all five places: %d of 44' % (nf(min(spreads), 5), nf(sorted(spreads)[22], 5), nf(max(spreads), 5), mu_const))
    if full:
        for kind, t3, o, yv, st_ in sorted(tab, key=lambda t: (t[0], t[1])):
            say('     %-10s T3 %-5s places %s storeys %s  y = %s  steps(turns) = %s  mu^2 = %s' % (kind, t3, [pn(places(v)) for v in o], [sto(v) for v in o], [nf(v, 5) for v in yv],
                ['%s%s' % (nf((yv[(i + 1) % 5] - yv[i]) / ll, 5), '*' if st_[i] is not None else '') for i in range(5)], [nf(mu2[v], 5) for v in o]))
    # e^c
    ec = [r for r in R if tk[r].kind == 'e^c']
    ecs = sorted(ec, key=sto); ref = ecs[0]
    say('   e^c (the five of one sign, by storey): storey, place, first bit t0 (1..5), turns to the e^c of storey %d (exact), mu^2:' % sto(ref))
    info = []
    for v in ecs:
        t0 = min(t for t in range(1, 31) if bits[v][t % 30] != 0); t = exact_turns(X, v, ref)
        info.append((sto(v), pn(places(v)), t0, None if t is None else Fr(t, 2), nf(mu2[v], 12), nf(kp[v], 8), [bits[v][tt % 30] for tt in range(1, 6)]))
        say('     storey %d  place %s  t0 = %d  turns = %s  mu^2 = %s  k+ = %s  bits 1..5 %s' % info[-1])
    say('     one mu^2 on the five e^c: %s ; e^c bits have period five: %s' % (len({tuple(q[v]) for v in ec}) <= 2 and len({tuple(q[v]) for v in ecs}) == 1, all(bits[v][t % 30] == bits[v][(t + 5) % 30] for v in ec for t in range(30))))
    OUT.setdefault('ec', {})['E%d %s' % (n, name)] = [dict(storey=i[0], place=i[1], t0=i[2], turns=str(i[3]), mu2=i[4]) for i in info]
    if name == 'c':
        kap = X['kap']
        say('     closed forms for c_n: k+(e^c, first bit at t0) = eps kappa lambda^(5-t0)/(lambda^5 - 1) ; mu^2(e^c) = 2 <u+,u-> kappa sigma(kappa) / ((lambda^5-1)(lambda^-5-1)) = %s' % nf(
            2 * X['upum'] * kap * (ev(X['numk'], 1 / lam) / X['Dm']) / ((lam**5 - 1) * (lam**(-5) - 1)), 12))
    # every root: is y - (something of the storey) simple?  storey against y, all roots: mean y by storey
    bys = defaultdict(list)
    for r in R: bys[sto(r)].append(y[r] / ll)
    say('   all 240 roots: y in turns by storey of the root (min, mean, max): %s' % {s: (nf(min(v), 4), nf(sum(v) / len(v), 4), nf(max(v), 4)) for s, v in sorted(bys.items())})

def section2b(X):
    """the symmetric zero of y (from the reversal R of c_n): y_sym(a) = (y(a) - y(R a)) / 2"""
    Rm = X.get('Rmap')
    if Rm is None: say(' 2b. no exact reversal found'); return
    n = X['n']; lam = X['lam']; ll = mp.log(lam); y = X['y']
    const = (y[R[0]] + y[Rm[R[0]]]) / ll
    fixed = sum(1 for a in R if Rm[a] == a); anti = sum(1 for a in R if Rm[a] == neg(a))
    cnt = Counter(); irr = Counter()
    for a in R:
        t = exact_turns(X, a, Rm[a])
        if t is not None: cnt[Fr(t, 4)] += 1
        else: irr[nf((y[a] - y[Rm[a]]) / (2 * ll), 5)] += 1
    ysym = sorted((y[a] - y[Rm[a]]) / (2 * ll) for a in R)
    say(' 2b. the symmetric zero: y(R a) + y(a) = %s turns for all roots (n - 9 = %d) ; y_sym = y + %s turns ; R a = a on %d roots, R a = -a on %d' % (nf(const, 12), n - 9, nf(-const / 2, 6), fixed, anti))
    say('   y_sym range %s .. %s turns ((n + 2)/2 = %s) ; exactly a whole, half or quarter number of turns (tested in Q(lambda)) on %d of 240 roots ; values: %s' % (
        nf(ysym[0], 8), nf(ysym[-1], 8), (n + 2) / 2, sum(cnt.values()), {str(k): v for k, v in sorted(cnt.items())}))
    say('   the other %d roots, y_sym in turns (value: roots): %s' % (sum(irr.values()), dict(sorted(irr.items(), key=lambda t: float(t[0])))))
    OUT.setdefault('ysym', {})['E%d' % n] = dict(const_turns=nf(const, 12), exact=sum(cnt.values()), values={str(k): v for k, v in sorted(cnt.items())})

def section3(X):
    n, name = X['n'], X['name']; lam = X['lam']; T = X['T']; k = n - 8; kp, km, y, mu2 = X['kp'], X['km'], X['y'], X['mu2']
    say(' 3. the same state m turns later, v_m = c^m a, m = 0..60 (integers)')
    M = 60
    upL = X['up'][8:]; umL = X['um'][8:]; upE = X['up'][:8]
    def lnorm(l): return sum(l)**2 - sum(v * v for v in l)          # -<L, L> on the links = T^2 - sum f^2
    Aco = lnorm(upL); Bco = lnorm(umL)
    cross = -(sum(upL) * sum(umL) - sum(a * b for a, b in zip(upL, umL)))   # <u+L, u-L>
    e8w = Counter(); rows_ = {}; maxrem = [mp.mpf(0), mp.mpf(0)]; lead_dev = mp.mpf(0); Tdev = mp.mpf(0)
    sample = [BYOLD[kk][g] for kk in sorted(BYOLD)[:2] for g in (1, 2, 3)] + [r for r in R if tk[r].kind == 'e^c'][:2]
    grow = []
    for r in R:
        v = np.array(list(r) + [0] * k, dtype=object); wv = r; seq = []
        for m in range(M + 1):
            e = tuple(int(t) for t in v[:8]); l = [int(t) for t in v[8:]]
            if e == wv: e8w[m] += 1
            if n == 12:
                f = [int(t) for t in FR.dot(np.array(e, dtype=object))]; ftot = [a + b for a, b in zip(f, l)]
            else: ftot = None
            seq.append((e, l, ftot))
            # remainder of the link part after the two growing/shrinking parts
            rem = [mp.mpf(l[i]) - kp[r] * lam**m * upL[i] - km[r] * lam**(-m) * umL[i] for i in range(k)]
            mr = max(abs(t) for t in rem)
            if m <= 30: maxrem[0] = max(maxrem[0], mr)
            else: maxrem[1] = max(maxrem[1], mr)
            v = T.dot(v); wv = act(W, wv)
        rows_[r] = seq
        m2L = [lnorm(s[1]) for s in seq]
        lead = kp[r]**2 * Aco
        lead_dev = max(lead_dev, abs(m2L[M] / lam**(2 * M) / lead - 1))
        Tdev = max(Tdev, abs(sum(seq[M][1]) / (kp[r] * lam**M * sum(upL)) - 1))
        grow.append(m2L[M])
    say('   E8 part of v_m equals W^m a on (m: roots of 240): %s' % {m: e8w[m] for m in (0, 1, 2, 3, 4, 5, 10, 30, 60)})
    say('   <v_m, v_m> = 2 and mu^2 unchanged for every m (c is an isometry); k+(v_m) = lambda^m k+(a), k-(v_m) = lambda^-m k-(a): y(v_m) = y(a) + m ln lambda.')
    say('   link part: l(m) = k+ lambda^m u+_L + k- lambda^-m u-_L + p(m), u+_L = (1, lambda, ..), u-_L = (1, 1/lambda, ..): max |p(m)| over 240 roots, m <= 30: %s ; m = 31..60: %s (bounded: the Salem conjugates on the unit circle and the cyclotomic part %s)' % (
        nf(maxrem[0], 6), nf(maxrem[1], 6), X['cycl']))
    say('   m^2 of the link part = T^2 - sum l_i^2 = -<l, l>:  leading term k+^2 lambda^(2m) A, A = 2 sum_(i<j) lambda^(i+j) = |E8 part of u+|^2 = %s ; max relative deviation of m^2(60)/lambda^120 from k+^2 A over 240 roots: %s' % (nf(Aco, 12), nf(lead_dev, 3)))
    say('     own time of the link part T(m) -> k+ lambda^m (1 + lambda + ..) : max relative deviation at m = 60: %s ; B = -<u-_L,u-_L> = %s ; <u+_L, u-_L> = %s (whole <u+,u-> = %s)' % (nf(Tdev, 3), nf(Bco, 10), nf(cross, 10), nf(X['upum'], 10)))
    say('     m^2 of the link part at m = 60 over the 240 roots: min %s, max %s (it grows as lambda^(2m) = %s) : NOT mu^2 plus oscillation (|mu^2| <= %s)' % (nf(min(grow), 6), nf(max(grow), 6), nf(lam**120, 6), nf(max(abs(v) for v in mu2.values()), 4)))
    # limiting speed of the link frame against the observer's time w = sum n_i (k = 4 only meaningful)
    Tt = sum(upL); s2 = sum((v - Tt / k)**2 for v in upL)
    say('     limiting direction (1, lambda, .., lambda^(k-1)): |s|^2 / ((1 - 1/k) T^2) = tanh^2 = %s (speed %s of light against the observer\'s time)' % (nf(s2 / ((1 - mp.mpf(1) / k) * Tt**2), 10), nf(mp.sqrt(s2 / ((1 - mp.mpf(1) / k) * Tt**2)), 10)))
    if n == 12:
        U = [sum(mp.mpf(int(FR[q_, j])) * upE[j] for j in range(8)) + upL[q_] for q_ in range(4)]
        AF = lnorm(U)
        devF = max(abs(lnorm(rows_[r][M][2]) / lam**(2 * M) / (kp[r]**2 * AF) - 1) for r in R)
        say('   whole frame (E8 part read through the day-sum frame F of CRY-1512, plus the link part), E12: leading term k+^2 lambda^(2m) A_F, A_F = m^2 of F(u+_E8) + u+_L = %s (%s) ; max relative deviation at m = 60: %s' % (
            nf(AF, 12), 'time-like' if AF > 0 else 'space-like', nf(devF, 3)))
        say('     F(u+_E8) + u+_L = %s' % [nf(v, 8) for v in U])
        say('   samples (E12): root, labels, then m: [link days l], T, m^2(link) | whole frame f, T, m^2')
        for r in sample:
            say('     %s older %s copy %s | tick %s place %s | k+ = %s, k- = %s, mu^2 = %s, y = %s turns' % (r, old[r].kind, old[r].generation, tk[r].kind, pn(places(r)), nf(kp[r], 6), nf(km[r], 6), nf(mu2[r], 6), nf(y[r] / mp.log(lam), 6)))
            for m in (0, 1, 2, 3, 4, 5, 6, 10, 20, 30, 31, 32, 33, 40, 50, 60):
                e, l, f = rows_[r][m]
                say('        m = %2d: l = %s T = %d m^2 = %d | f = %s T = %d m^2 = %d | m^2(link)/(k+^2 A lambda^2m) = %s' % (m, l, sum(l), lnorm(l), f, sum(f), lnorm(f), nf(lnorm(l) / (kp[r]**2 * Aco * lam**(2 * m)), 6)))
        # ratio between two roots tends to (k+ ratio)^2
        a, b = sample[0], sample[1]
        say('   ratio of m^2(link) of two roots at m = 60: %s ; (k+_a/k+_b)^2 = %s ; e^(2(y_a - y_b)) = %s' % (nf(mp.mpf(lnorm(rows_[a][M][1])) / lnorm(rows_[b][M][1]), 10), nf((kp[a] / kp[b])**2, 10), nf(mp.exp(2 * (y[a] - y[b])), 10)))
        # sign of m^2 link by m: how many roots time-like
        say('   time-like link part (m^2 > 0) among 240 roots at m = 0, 1, 2, 3, 5, 10, 20, 30, 60: %s' % [sum(1 for r in R if lnorm(rows_[r][m][1]) > 0) for m in (0, 1, 2, 3, 5, 10, 20, 30, 60)])
        say('   time-like whole frame among 240 roots at the same m: %s' % [sum(1 for r in R if lnorm(rows_[r][m][2]) > 0) for m in (0, 1, 2, 3, 5, 10, 20, 30, 60)])

# ================================================================== run
NS = [12, 13, 14, 38]
PRED = []     # predicted ratio tables for section 4, filled before the measured values are read
def pred_tables(X):
    n, name = X['n'], X['name']; y = X['y']; ll = mp.log(X['lam'])
    tag = 'E%d %s' % (n, name)
    # older labels: charged lepton, up, down; left and right states; copies (1,2,3) and the other triples of the four copies
    for fam, kinds in (('lepton', ('e', 'e^c')), ('up', ('u', 'u^c')), ('down', ('d', 'd^c'))):
        for key in sorted(BYOLD):
            if key[0] not in kinds: continue
            for trip in ((1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)):
                ys = sorted(y[BYOLD[key][g]] for g in trip)
                PRED.append(dict(tag=tag, lab='older', fam=fam, state='%s %s' % (key[0], key[1]), trip=trip, r1=mp.exp(ys[1] - ys[0]), r2=mp.exp(ys[2] - ys[1])))
    # tick labels: e^c, L(T3=-1/2), Q(+1/2) up, Q(-1/2) down, u^c, d^c ; all triples of the five places
    for o in ORB5:
        l = tk[o[0]]; kk = l.kind
        fam = {'e^c': 'lepton', 'u^c': 'up', 'd^c': 'down'}.get(kk)
        if kk == 'L' and l.T3 == Fr(-1, 2): fam = 'lepton'
        if kk == 'Q': fam = 'up' if l.T3 == Fr(1, 2) else 'down'
        if fam is None: continue
        for trip in itertools.combinations(range(5), 3):
            ys = sorted(y[o[i]] for i in trip)
            PRED.append(dict(tag=tag, lab='tick', fam=fam, state='%s T3 %s col %s' % (kk, l.T3, tuple(str(t) for t in cstate(o[0]))), trip=tuple(pn(places(o[i])) for i in trip), r1=mp.exp(ys[1] - ys[0]), r2=mp.exp(ys[2] - ys[1])))

XS = {}
for n in NS:
    st = storey(n)
    say('\n' + '=' * 110); say('E%d  (%d links)' % (n, n - 8))
    for name, order in orders(n).items():
        if n == 38 and name not in ('c', "c'"): continue
        X = compute(n, name, order, st)
        section1(X)
        section2(X, full=(n == 12 and name in ('c',)))
        if name == 'c': section2b(X)
        if n in (12, 13, 14) and name in ('c', "c'", 'bip'): section3(X)
        pred_tables(X)
        XS[(n, name)] = dict(lam=X['lam'], y=X['y'], mu2=X['mu2'], kp=X['kp'])
        # what survives the change of order: collected below
        del X

# ---- survives the order?  compare c with the other orders, root by root
say('\n' + '=' * 110); say('ORDER: which statements survive (compared with c at the same storey)')
for n in NS:
    base = XS[(n, 'c')]
    for name in ("c'", 'b', 'lit', 'bip'):
        if (n, name) not in XS: continue
        o_ = XS[(n, name)]
        dm = max(abs(base['mu2'][r] - o_['mu2'][r]) for r in R)
        ms = max(abs(a - b) for a, b in zip(sorted(base['mu2'].values()), sorted(o_['mu2'].values())))
        dyv = [o_['y'][r] - base['y'][r] for r in R]
        say('   E%d %-4s: mu^2 root by root max difference %s ; as a multiset max difference %s ; y - y(c) over roots: min %s max %s (a constant would be a change of normalisation only)' % (n, name, nf(dm, 4), nf(ms, 4), nf(min(dyv), 5), nf(max(dyv), 5)))

# ---- the mirrors: y of copy g read at its own mirror storey (older labels: copy 1 -> E18, copy 2 -> E25, copies 3, 4 -> E38), order c, n_1 normalisation
say('\n' + '=' * 110); say('MIRROR reading (stated in predictions.md): y of copy 1 at E18, copy 2 at E25, copies 3 and 4 at E38; order c; the n_1 normalisation at each storey (a put-in)')
YM = {38: XS[(38, 'c')]}
for n in (18, 25):
    st = storey(n); X = compute(n, 'c', orders(n)['c'], st)
    say('   E%d: lambda = %s, cyclotomic part %s, <u+,u-> = %s ; y range %s .. %s ; time-like mu^2: %d' % (n, nf(X['lam'], 15), X['cycl'], nf(X['upum'], 8), nf(min(X['y'].values()), 6), nf(max(X['y'].values()), 6), sum(1 for r in R if X['mu2'][r] < 0)))
    YM[n] = dict(lam=X['lam'], y=X['y'], mu2=X['mu2'], kp=X['kp']); del X
MIR = {1: 18, 2: 25, 3: 38, 4: 38}
for fam, kinds in (('lepton', ('e', 'e^c')), ('up', ('u', 'u^c')), ('down', ('d', 'd^c'))):
    for key in sorted(BYOLD):
        if key[0] not in kinds: continue
        yv = {g: YM[MIR[g]]['y'][BYOLD[key][g]] for g in (1, 2, 3, 4)}
        tv = {g: yv[g] / mp.log(YM[MIR[g]]['lam']) for g in yv}
        for trip in ((1, 2, 3), (1, 2, 4)):
            ys = sorted(yv[g] for g in trip)
            PRED.append(dict(tag='mirror', lab='older', fam=fam, state='%s %s' % (key[0], key[1]), trip=trip, r1=mp.exp(ys[1] - ys[0]), r2=mp.exp(ys[2] - ys[1])))
        say('   %-4s %-9s y at own mirror (copies 1..4) = %s ; in turns of the own storey = %s ; with the symmetric zero (+ (N - 9)/2 turns) = %s' % (key[0], key[1], [nf(yv[g], 6) for g in (1, 2, 3, 4)], [nf(tv[g], 6) for g in (1, 2, 3, 4)], [nf(tv[g] + mp.mpf(MIR[g] - 9) / 2, 6) for g in (1, 2, 3, 4)]))

# ================================================================== 4. H as a guide
say('\n' + '=' * 110)
say('4. H AS A GUIDE: predicted ratios e^(dy) FIRST (written before the measured files are opened), then the comparison.')
say('   For each storey, order, labelling and state: the three states sorted by y; r1 = e^(y_mid - y_low), r2 = e^(y_high - y_mid). No state chosen by fit: every triple listed is used.')
grp = defaultdict(list)
for p in PRED: grp[(p['tag'], p['lab'], p['fam'])].append(p)
for key in sorted(grp, key=lambda t: (t[0] != 'mirror', t)):
    ps = grp[key]
    r1 = [p['r1'] for p in ps]; r2 = [p['r2'] for p in ps]; tot = [p['r1'] * p['r2'] for p in ps]
    say('   %-10s %-6s %-7s: %3d triples ; r1 in [%s, %s] ; r2 in [%s, %s] ; r1 r2 (heaviest/lightest) in [%s, %s]' % (key[0], key[1], key[2], len(ps), nf(min(r1), 5), nf(max(r1), 5), nf(min(r2), 5), nf(max(r2), 5), nf(min(tot), 5), nf(max(tot), 5)))
say('   full list for E12 c, older labels, copies (1,2,3):')
for p in PRED:
    if p['tag'] == 'E12 c' and p['lab'] == 'older' and p['trip'] == (1, 2, 3): say('     %-7s %-16s r1 = %s  r2 = %s' % (p['fam'], p['state'], nf(p['r1'], 6), nf(p['r2'], 6)))
say('   full list for the mirror reading, copies (1,2,3):')
for p in PRED:
    if p['tag'] == 'mirror' and p['trip'] == (1, 2, 3): say('     %-7s %-16s r1 = %s  r2 = %s' % (p['fam'], p['state'], nf(p['r1'], 6), nf(p['r2'], 6)))
open(os.path.join(HERE, 'predicted_ratios.json'), 'w').write(json.dumps([dict(tag=p['tag'], lab=p['lab'], fam=p['fam'], state=p['state'], trip=[str(t) for t in p['trip']], r1=nf(p['r1'], 15), r2=nf(p['r2'], 15)) for p in PRED]))
say('   (all %d triples in predicted_ratios.json, written now.)' % len(PRED))

# ---- only now: the measured values
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from walk(v)
        elif isinstance(o, list):
            for v in o: yield from walk(v)
    p = next(walk(dd)); v = p['pdg_values'][0]; sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    return v['value'] * sc, max(v['error_positive'], v.get('error_negative', 0) or 0) * sc
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
def ratio(h, l):
    a, b = MEAS[h], MEAS[l]; return a[0] / b[0], a[0] / b[0] * ((a[1] / a[0])**2 + (b[1] / b[0])**2) ** 0.5
TARGET = {'lepton': (ratio('mu', 'e'), ratio('tau', 'mu')), 'up': (ratio('c', 'u'), ratio('t', 'c')), 'down': (ratio('s', 'd'), ratio('b', 's'))}
say('\n   measured (sims/run1926/pdg; errors from the files; quark masses at their own scales, not one scale):')
for fam, (a, b) in TARGET.items(): say('     %-7s mid/light = %.6g +- %.2g ; heavy/mid = %.6g +- %.2g' % (fam, a[0], a[1], b[0], b[1]))
say('   comparison: for each group the triple closest to the measured pair, distance = max(|ln(r1/meas1)|, |ln(r2/meas2)|); pass = both within 3 errors')
npass = 0; best_all = {}
for key in sorted(grp, key=lambda t: (t[0] != 'mirror', t)):
    ps = grp[key]; (m1, e1), (m2, e2) = TARGET[key[2]]
    def dist(p): return max(abs(mp.log(p['r1'] / m1)), abs(mp.log(p['r2'] / m2)))
    b = min(ps, key=dist)
    ok = [p for p in ps if abs(p['r1'] - m1) < 3 * e1 and abs(p['r2'] - m2) < 3 * e2]; npass += len(ok)
    reach = sum(1 for p in ps if p['r1'] * p['r2'] >= m1 * m2)
    say('   %-10s %-6s %-7s: pass %d of %d ; triples whose whole spread reaches the measured %s: %d ; closest: %s %s r1 = %s (meas %.5g), r2 = %s (meas %.5g), distance %s in ln' % (
        key[0], key[1], key[2], len(ok), len(ps), nf(m1 * m2, 5), reach, b['state'], b['trip'], nf(b['r1'], 5), m1, nf(b['r2'], 5), m2, nf(dist(b), 4)))
    best_all[key] = float(dist(b))
say('   TOTAL passes: %d of %d triples.' % (npass, len(PRED)))
OUT['H'] = dict(passes=npass, triples=len(PRED), best={' | '.join(k): v for k, v in best_all.items()})
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
