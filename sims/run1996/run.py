"""Run 1996: is the generation carried by the growing (Salem) part of the Coxeter element of E_n?
Exact: integer matrices and integer polynomials in lambda modulo the Salem factor (elements of Q(lambda_n) as integer vectors).
Digits (mpmath, 50) for display only.  src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import os, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np, sympy as sp, mpmath as mp
import physics.spacetime as ST, physics.tick as Tk, physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg

mp.mp.dps = 60
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
x = sp.symbols('x')
R = list(ROOTS); Rs = set(R)
STD = list(Tk.STANDARD_ORDER)
LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a); print(s); LOG.append(s); sys.stdout.flush()
def nf(v, d=12): return mp.nstr(v, d)
OUT = {}

# ------------------------------------------------------------------ the storey in the split basis (as run 1989)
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
    return {'c  tick(std) then s_10..s_n': STD + up, "c' tick(std) then s_n..s_10": STD + dn, 'b  s_n..s_10 then tick(std)': dn + STD,
            'lit s_n first .. s_1 last': list(range(n, 0, -1)),
            'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)]}

# ------------------------------------------------------------------ Q(lambda) as integer vectors modulo the Salem factor
class Field:
    def __init__(self, S):               # S: integer coefficients, lowest first, monic
        self.S = S; self.d = len(S) - 1; assert S[-1] == 1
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
    def lampow(self, r):                 # lambda^r, r >= 0
        p = [1]
        for _ in range(r): p = self.red([0] + p)
        return self.red(p)
def ev(p, lam): return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def analyse(n, T, G):
    """the Salem factor, lambda, and the integer matrices A_m with  Pi_lambda = sum_m lambda^m A_m / D(lambda)  (the projector on the lambda line)"""
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
    fac = sp.factor_list(P.as_expr())[1]
    cyc, sal = [], []
    for f, e in fac:
        fp = sp.Poly(f, x); rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]; S = [int(c) for c in reversed(Sp.all_coeffs())]; d = len(S) - 1
    assert S == S[::-1]                                         # reciprocal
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
    # exact checks: T N = lambda N (mod S), trace N = D, with D = Cyc(lambda) S'(lambda)
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x); Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]; Dc = Dc + [0] * (d - len(Dc))
    for i in range(n):
        for j in range(n):
            lhs = [int(T[i, :].dot(A[m][:, j])) for m in range(d)]
            rhs = F.red([0] + [int(A[m][i, j]) for m in range(d)])
            assert lhs == rhs
    assert [int(sum(A[m][i, i] for i in range(n))) for m in range(d)] == Dc
    lam = mp.findroot(lambda z: ev(S, z), max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20), tol=mp.mpf(10)**(-55))
    return dict(P=P, cycl=[(str(f.as_expr()), e) for f, e in cyc], Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam, cy=cy)

# ------------------------------------------------------------------ labels
old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
def BL(l):
    kk = l.kind.lstrip('-'); s = -1 if l.kind.startswith('-') else 1
    return s * {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}[kk]
matter = Lb.matter_roots()
# B-L as a linear form on E8 (in the simple-root coefficients), fitted on the 128 matter roots
Am = sp.Matrix([list(r) for r in matter]); bm = sp.Matrix([sp.Rational(BL(old[r]).numerator, BL(old[r]).denominator) for r in matter])
sol = (Am.T * Am).inv() * Am.T * bm
assert Am * sol == bm
BLrow = [sp.nsimplify(v) for v in sol]
C8 = sp.Matrix(CARTAN.tolist()); C8i = C8.inv()
# older forms as rows on simple-root coordinates: Y, T3, p1, p3, B-L, c6, c7, c8
E = sp.eye(8)
FORMS_OLD = {'Y': [0, 0, 0, sp.Rational(-5, 6), 1, 0, 0, 0], 'T3': list(C8[1, :] / 2), 'p1': list(C8[0, :]), 'p3': list(C8[2, :]), 'B-L': BLrow,
             'c6': list(E[5, :]), 'c7': list(E[6, :]), 'c8': list(E[7, :])}
FO = sp.Matrix([FORMS_OLD[k] for k in FORMS_OLD])
say('0. labels.  B-L is a linear form on E8 on the 128 matter roots (exact fit): B-L =', BLrow, '. c ;  the eight older forms Y, T3, p1, p3, B-L, c6, c7, c8 have rank', FO.rank())
for r in matter:
    l = old[r]
    assert sp.Rational(l.Y.numerator, l.Y.denominator) == sum(a * b for a, b in zip(FORMS_OLD['Y'], r))
FOi = FO.inv() if FO.rank() == 8 else None
# tick's forms: y_i = <a, c_i>, y'_p = <a, c'_p>  (rows on coordinates)
CS = [sp.Matrix(c) / 5 for c in Lb.CS5]; CB = [sp.Matrix(c) / 5 for c in Lb.CSB5]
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

# measured masses (guide, used only in section 5)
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
    return v['value'] * sc, max(v['error_positive'], v.get('error_negative', 0) or 0) * sc, 'sims/run1926/pdg/%s.json "%s"' % (f, desc)

# ================================================================== main loop over storeys
NS = [10, 11, 12, 13, 14, 38]
SUM = {}
for n in NS:
    st = storey(n); k = st['k']; G = st['G']
    say('\n' + '=' * 110); say('E%d  (%d links)' % (n, k))
    res_by_order = {}
    for name, order in orders(n).items():
        if n == 38 and not name.startswith('c '): continue
        T = st['word'](order)
        assert (T.T.dot(G).dot(T) == G).all()
        an = analyse(n, T, G); F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
        mu = 1 / lam
        # u+ : a column of N(lambda); normalise n_1 coordinate = 1.  u- likewise at mu.
        def Nmat(z): return mp.matrix([[ev([int(A[m][i, j]) for m in range(d)], z) for j in range(n)] for i in range(n)])
        Np, Nm = Nmat(lam), Nmat(mu); Dp, Dm = ev(D, lam), ev(D, mu)
        j0 = 8
        up = [Np[i, j0] / Np[8, j0] for i in range(n)]; um = [Nm[i, j0] / Nm[8, j0] for i in range(n)]
        Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n))
        upum = Gf(up, um)
        # k+(a) = (Pi a)[n_1] = sum_m lambda^m (A_m[8,:8] . a) / D : exact numerators
        rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]                    # d integer forms on E8 coordinates
        def num(a): return [sum(rows[m][j] * a[j] for j in range(8)) for m in range(d)]
        kp = {r: ev(num(r), lam) / Dp for r in R}; km = {r: ev(num(r), mu) / Dm for r in R}
        # the form l (row on coordinates) and the vector ell with k+(a) = <a, ell>
        lrow = [ev([rows[m][j] for m in range(d)], lam) / Dp for j in range(8)]
        ell = [sum(mp.mpf(sp.Rational(C8i[i, j]).p) / mp.mpf(sp.Rational(C8i[i, j]).q) * lrow[j] for j in range(8)) for i in range(8)]
        # check: ell = E8 part of u- / <u+, u->
        chk = max(abs(ell[i] - um[i] / upum) for i in range(8))
        nullp, nullm = Gf(up, up), Gf(um, um)
        e8share = sum(up[i] * mp.mpf(int(G[i, j])) * um[j] for i in range(8) for j in range(8)) / upum
        sgn = Counter()
        for r in matter:
            g = old[r].generation
            if g > 0: sgn[(g, '+' if kp[r] > 0 else '-')] += 1
        res_by_order[name] = dict(lam=lam, e8share=e8share)
        say('\n-- order: %s  %s' % (name, order if n < 20 else ''))
        say('   char poly: cyclotomic part', an['cycl'], '; Salem factor', an['Sp'].as_expr(), ' degree', d)
        say('   lambda_%d = %s   (exact checks passed: c N = lambda N mod S on all entries, trace N = Cyc(lambda) S\'(lambda))' % (n, mp.nstr(lam, 50)))
        say('   u+ (n_1 coordinate 1): link part', [nf(v, 10) for v in up[8:8 + min(k, 6)]], ' ratios link(j+1)/link(j):', [nf(up[9 + j] / up[8 + j], 12) for j in range(min(k - 1, 4))])
        say('   u- (n_1 coordinate 1): link part', [nf(v, 10) for v in um[8:8 + min(k, 6)]])
        say('   <u+,u+> = %s, <u-,u-> = %s (null), <u+,u-> = %s ; E8 share of <u+,u->: %s ; |ell - E8(u-)/<u+,u->| max = %s' % (nf(nullp, 3), nf(nullm, 3), nf(upum, 20), nf(e8share, 15), nf(chk, 3)))
        say('   k+ on the 240 roots: zero for', sum(1 for r in R if num(r) == [0] * d), '; min |k+| %s, max |k+| %s ; sign by older copy (copy, sign): %s' % (
            nf(min(abs(v) for v in kp.values()), 8), nf(max(abs(v) for v in kp.values()), 8), dict(sorted(sgn.items()))))
        if not name.startswith('c '): continue

        # ---------- everything below: the element c = tick then s_10..s_n
        # (2a) the closed formula from the bits: c(a) = W a + g_1(a) * (a link vector);  k+(a) = kappa/(lambda^30-1) sum_{t=1..30} lambda^(30-t) g_t(a)
        fed = Counter(); ok = True
        for r in R:
            v = T[:, :8].dot(np.array(r, dtype=object)); e = tuple(int(t) for t in v[:8]); lk = [int(t) for t in v[8:]]
            g1 = bits[r][1]
            ok &= (e == act(W, r)) and sum(1 for t in lk if t) <= 1 and sum(lk) == (g1 if True else 0) * (1 if sum(lk) == g1 else 1) and (sum(lk) in (g1, -g1))
            for jx, t in enumerate(lk):
                if t: fed[(jx + 1, t // g1 if g1 else 0)] += 1
        say('\n   (2a) c(a) = W a + (bit) on one link: E8 part = W a on 240 of 240 and one link coordinate = +-g_1(a):', ok, ' (link, sign): count', dict(fed))
        (jf, sg), = [kk for kk in fed] if len(fed) == 1 else [(None, None)]
        numk = [sg * int(A[m][8, 8 + jf - 1]) for m in range(d)]             # numerator of kappa = k+(sg * n_jf)
        L30 = F.lampow(30); L30m1 = list(L30); L30m1[0] -= 1
        okf = True
        for r in R:
            poly = [0] * 30
            for t in range(1, 31): poly[30 - t] = bits[r][t % 30]
            okf &= F.mul(L30m1, num(r)) == F.mul(numk, F.red(poly))
        kappa = ev(numk, lam) / Dp
        say('   EXACT in Q(lambda): (lambda^30 - 1) k+(a) = kappa * sum_{t=1..30} lambda^(30-t) g_t(a) on all 240 roots:', okf, ' ; kappa = k+(%s n_%d) = %s' % ('+' if sg > 0 else '-', jf, nf(kappa, 20)))
        say('     i.e.  ell = kappa (lambda W - 1)^(-1) theta : the day\'s thirty bits read as a polynomial in lambda (the resolvent of the tick at 1/lambda).')
        # ring parts of ell (W's rings: fixed line, two, three, five) by the resolvent
        Wm = sp.Matrix(W.tolist()); I8 = sp.eye(8); Wq = [I8]
        for _ in range(30): Wq.append(Wm * Wq[-1])
        Pr = {'1': sum(Wq[:30], sp.zeros(8)) / 30, '2': (I8 - Wq[15]) / 2, '3': (2 * I8 - Wq[10] - Wq[20]) / 3, '5': (4 * I8 - Wq[6] - Wq[12] - Wq[18] - Wq[24]) / 5}
        def mpm(Mx): return mp.matrix([[mp.mpf(sp.Rational(v).p) / mp.mpf(sp.Rational(v).q) for v in row] for row in Mx.tolist()])
        ellv = mp.matrix(ell); C8m = mpm(C8)
        n2 = lambda v: (v.T * C8m * v)[0]
        tot = n2(ellv); parts = {a: n2(mpm(Pr[a]) * ellv) for a in Pr}
        say('   squared length of ell: %s ; parts on the tick\'s rings (fixed line, two, three, five): %s ; shares: %s' % (
            nf(tot, 12), {a: nf(v, 10) for a, v in parts.items()}, {a: nf(v / tot, 6) for a, v in parts.items()}))
        say('     (by the resolvent: the fixed line is weighted 1/(lambda-1) = %s, the ring of two 1/(lambda+1) = %s, of three 1/|lambda zeta_3 - 1| = %s, of five 1/|lambda zeta_5^j - 1| = %s, %s)' % (
            nf(1 / (lam - 1), 6), nf(1 / (lam + 1), 6), nf(1 / abs(lam * mp.expjpi(mp.mpf(2) / 3) - 1), 6), nf(1 / abs(lam * mp.expjpi(mp.mpf(2) / 5) - 1), 6), nf(1 / abs(lam * mp.expjpi(mp.mpf(4) / 5) - 1), 6)))

        # (2b) ell in the older labels
        if FOi is not None:
            # k+(a) = lrow . a = w . (FO a)  ->  w = lrow FO^-1
            FOim = mpm(FOi); w = [sum(lrow[j] * FOim[j, i] for j in range(8)) for i in range(8)]
            say('\n   (2b) older labels:  k+(a) = ' + ' + '.join('(%s) %s' % (nf(w[i], 10), nm) for i, nm in enumerate(FORMS_OLD)))
            OUT.setdefault('ell_old', {})[n] = {nm: nf(w[i], 30) for i, nm in enumerate(FORMS_OLD)}
        # label-free split: D5 of one generation (nodes 1..5) and its complement (the span of alpha_7, alpha_8, theta)
        D5 = sp.Matrix.hstack(*[E[:, i] for i in range(5)]); Pd5 = D5 * (D5.T * C8 * D5).inv() * D5.T * C8
        ed5 = mpm(Pd5) * ellv; egen = ellv - ed5
        say('   label-free: ell = (part in the D5 of one generation, nodes 1..5) + (part in the span of alpha_7, alpha_8, theta): squared lengths %s + %s = %s ; generation share %s' % (
            nf(n2(ed5), 10), nf(n2(egen), 10), nf(tot, 10), nf(n2(egen) / tot, 8)))
        car = {}
        for nm, v in (('alpha_6', E[:, 5]), ('alpha_7', E[:, 6]), ('alpha_8', E[:, 7]), ('theta', sp.Matrix(THETA))):
            car[nm] = sum(lrow[j] * mp.mpf(int(v[j])) for j in range(8))
        say('   k+ on the roots that move the generation: ' + ', '.join('%s: %s' % (a, nf(b, 12)) for a, b in car.items()))
        # (2c) the tick's labels
        yv = [sum(lrow[j] * mp.mpf(int(Lb.CS5[i][j])) / 5 for j in range(8)) for i in range(5)]
        yp = [sum(lrow[j] * mp.mpf(int(Lb.CSB5[i][j])) / 5 for j in range(8)) for i in range(5)]
        say('   (2c) tick\'s labels: ell = sum_i m_i c_i + sum_p q_p c\'_p with m_i = <ell, c_i> (still five: colour 0,1,2; weak 3,4) = %s' % [nf(v, 10) for v in yv])
        say('        and q_p = <ell, c\'_p> (the ring of five, places 1,2,3,4,X) = %s ; sums %s, %s' % ([nf(v, 10) for v in yp], nf(sum(yv), 3), nf(sum(yp), 3)))
        say('        so k+(a) = sum_i m_i y_i(a) + sum_p q_p y\'_p(a);  Y-part (2,2,2,-3,-3)/30 . m = %s per unit of f_A/... ; squared share of the ring-of-five places: %s' % (
            nf(sum(a * b for a, b in zip(yv, (2, 2, 2, -3, -3))) / 30, 10), nf(sum(v * v for v in yp) / tot, 8)))
        OUT.setdefault('ell_tick', {})[n] = dict(still=[nf(v, 30) for v in yv], ring=[nf(v, 30) for v in yp])

        # (3a) older labels: the four seats.  seat j = seat 1 + carrier_j
        say('\n   (3a) older labels, the 16 states on the four seats (copies 1..4): k+ and log_lambda |ratio to seat 1|')
        by = defaultdict(dict)
        for r in matter:
            l = old[r]
            if l.generation > 0: by[(l.kind, l.colour, str(l.T3))][l.generation] = r
        shifts = set(); allr = []
        hits = []
        for key in sorted(by, key=str):
            rr = by[key]; v = [kp[rr[j]] for j in (1, 2, 3, 4)]
            shifts.add(tuple(tuple(a - b for a, b in zip(rr[j], rr[1])) for j in (2, 3, 4)))
            lg = [mp.log(abs(v[j] / v[0])) / mp.log(lam) for j in (1, 2, 3)]
            allr += [abs(v[j] / v[i]) for i in range(4) for j in range(4) if i != j]
            say('      %-5s col %-8s T3 %-5s  k+ = %s   log_lam|k_j/k_1| = %s' % (key[0], key[1], key[2], [nf(t, 7) for t in v], [nf(t, 5) for t in lg]))
            for i in range(4):
                for j in range(4):
                    if i == j: continue
                    for rpow in range(0, 61):
                        for s in (1, -1):
                            if num(rr[j + 1]) == [s * t for t in F.mul(F.lampow(rpow), num(rr[i + 1]))]: hits.append((key, i + 1, j + 1, s, rpow))
        say('      the three shifts seat j - seat 1 are the same roots for all 16 states:', len(shifts) == 1, '; additive constants k+(carrier_j), j = 2,3,4:', [nf(sum(lrow[t] * c[t] for t in range(8)), 10) for c in list(shifts)[0]])
        say('      EXACT test k+(seat j) = +-lambda^r k+(seat i), r = 0..60, all 16 states, all ordered seat pairs: hits:', hits if hits else 'none')
        say('      largest ratio between two seats of one state: %s ; smallest: %s' % (nf(max(allr), 8), nf(min(allr), 8)))

        # (3b) tick's labels: the ring of five's places; W^6 moves the place by one and keeps kind, colour state and T3
        say('\n   (3b) tick\'s labels: orbits of W^6 (place -> next place; kind, colour state, T3 kept); k+ on the five places and log_lambda|k(next)/k|')
        seen = set(); orb = []
        for r in R:
            if r in seen: continue
            o = [r]; y = act(Wp[6], r)
            while y != r: o.append(y); y = act(Wp[6], y)
            seen.update(o); orb.append(o)
        say('      orbits of W^6:', Counter(len(o) for o in orb))
        exact6 = 0; exact_any = Counter(); spread = []; table = []; zero_runs = Counter()
        for o in orb:
            if len(o) != 5: continue
            l = tk[o[0]]
            assert all(tk[y].kind == l.kind and cstate(y) == cstate(o[0]) and tk[y].T3 == l.T3 for y in o)
            v = [kp[y] for y in o]
            lg = [mp.log(abs(v[(i + 1) % 5] / v[i])) / mp.log(lam) for i in range(5)]
            spread.append(max(abs(t) for t in v) / min(abs(t) for t in v))
            for i in range(5):
                a, b = o[i], o[(i + 1) % 5]
                for rpow in range(0, 31):
                    for s in (1, -1):
                        if num(b) == [s * t for t in F.mul(F.lampow(rpow), num(a))]: exact_any[(s, rpow)] += 1
                # run of empty ticks t = 1..6 after a (needed for an exact lambda^6)
                if all(bits[a][t] == 0 for t in range(1, 7)): zero_runs['six empty ticks'] += 1
            table.append((l.kind, pn(places(o[0])), str(l.T3), tuple(str(t) for t in cstate(o[0])), Tk.counts(o[0]), v, lg))
        table.sort(key=lambda t: (t[0], t[2], t[3], t[1]))
        shown = set()
        for t in table:
            keyk = (t[0], t[2])
            if n in (12,) or keyk not in shown:
                shown.add(keyk)
                say('      %-12s T3 %-5s col %-22s from place %-3s (E,Q)=%s  k+ = %s  log_lam|next/this| = %s  sum = %s' % (
                    t[0], t[2], t[3], t[1], t[4], [nf(u, 6) for u in t[5]], [nf(u, 4) for u in t[6]], nf(sum(t[6]), 2)))
        say('      (E%d: %s)' % (n, 'all orbits listed' if n == 12 else 'one orbit per (kind, T3) listed'))
        say('      EXACT test k+(next place) = +-lambda^r k+(this place), r = 0..30, all %d steps: hits by (sign, r): %s ; steps with six empty ticks in a row: %s' % (
            5 * len(table), dict(exact_any) if exact_any else 'none', dict(zero_runs) if zero_runs else 'none'))
        say('      spread max|k+|/min|k+| over the five places of one state: min %s, median %s, max %s  (lambda^6 = %s, lambda^24 = %s, lambda^30 = %s)' % (
            nf(min(spread), 6), nf(sorted(spread)[len(spread) // 2], 6), nf(max(spread), 6), nf(lam**6, 8), nf(lam**24, 8), nf(lam**30, 10)))
        # (3c) the steps with an exact power other than 1 and 6: which roots, and the identity behind them
        xs = sp.symbols('x')
        def Bpoly(r): return sp.Poly(sum(bits[r][t % 30] * xs**(30 - t) for t in range(1, 31)), xs)
        special = []
        for o in orb:
            if len(o) != 5: continue
            for i in range(5):
                a, b = o[i], o[(i + 1) % 5]
                if num(b) == F.mul(F.lampow(n - 3), num(a)): special.append((a, b))
        say('      (3c) steps with k+(next) = lambda^(n-3) k+(this) exactly (n - 3 = %d = the length of E_n\'s long arm, E_n = T(2,3,n-3)): %d' % (n - 3, len(special)))
        ident = all((Bpoly(b) * sp.Poly(xs * (xs**3 - xs - 1), xs) + Bpoly(a) * sp.Poly(xs**3 + xs**2 - 1, xs)).is_zero for a, b in special)
        divs = all(sp.rem(Bpoly(a).as_expr(), xs**3 - xs - 1, xs) == 0 for a, b in special)
        alld = [r for r in R if sp.rem(Bpoly(r).as_expr(), xs**3 - xs - 1, xs) == 0]
        say('          polynomial identity (no lambda put in): B_this(x) (x^3 + x^2 - 1) + B_next(x) x (x^3 - x - 1) = 0, B_a(x) = sum_{t=1..30} g_t(a) x^(30-t): %s ; x^3 - x - 1 divides B_this: %s ; roots of E8 whose bit polynomial x^3 - x - 1 divides: %d' % (ident, divs, len(alld)))
        if n == 12:
            A_ = [a for a, b in special]
            say('          the %d roots (this): kinds %s ; places %s ; closed under a -> -a: %s ; rank %d ; products among them: %s' % (
                len(A_), dict(Counter(tk[a].kind for a in A_)), dict(Counter(pn(places(a)) for a in A_)), set(A_) == {neg(a) for a in A_},
                sp.Matrix([list(a) for a in A_]).rank(), dict(sorted(Counter(inner(a, b) for a in A_ for b in A_).items()))))
            say('          (E,Q) classes: %s ; older-label kinds: %s ; day sums f: %s' % (dict(Counter(Tk.counts(a) for a in A_)), dict(Counter(old[a].kind for a in A_)), dict(sorted(Counter(Tk.day_sum(a) for a in A_).items()))))
            a0, b0 = special[0]
            say('          example: this = %s %s place %s, bits g_1..g_30 = %s' % (a0, tk[a0].kind, pn(places(a0)), [bits[a0][t % 30] for t in range(1, 31)]))
            say('                   B_this = %s' % sp.factor(Bpoly(a0).as_expr()))
            say('                   next = %s, bits = %s' % (b0, [bits[b0][t % 30] for t in range(1, 31)]))
            say('                   B_next = %s' % sp.factor(Bpoly(b0).as_expr()))
            ec = [r for r in R if tk[r].kind == 'e^c'][0]
            say('          e^c: bits %s ; B = %s' % ([bits[ec][t % 30] for t in range(1, 31)], sp.factor(Bpoly(ec).as_expr())))
        # all ordered pairs of places of one state, exact powers r = 0..80
        allp = Counter()
        for o in orb:
            if len(o) != 5: continue
            for i in range(5):
                for j in range(5):
                    if i == j: continue
                    for rpow in range(0, 81):
                        if num(o[j]) == F.mul(F.lampow(rpow), num(o[i])): allp[rpow] += 1
        say('      all ordered pairs of places of one state (880 pairs), exact k+(q) = +lambda^r k+(p), r = 0..80: by r: %s' % dict(sorted(allp.items())))
        # one tick: k+(W a) = lambda k+(a) - g_1(a) kappa: exact factor lambda where the bit is empty
        e1 = sum(1 for r in R if num(act(W, r)) == F.red([0] + num(r)))
        say('      one tick: k+(W a) = lambda k+(a) exactly on %d of 240 roots (= the roots with g_1 = 0: %d)' % (e1, sum(1 for r in R if bits[r][1] == 0)))
        # longest run of exact lambda-steps along a ring of thirty = longest run of empty ticks in the day
        runs = Counter()
        for r in R:
            g = bits[r]; best = 0
            for s0 in range(30):
                c0 = 0
                while c0 < 30 and g[(s0 + c0) % 30] == 0: c0 += 1
                best = max(best, c0)
            runs[best] += 1
        say('      longest run of empty ticks in a root\'s day (= longest exact geometric ladder k+, lambda k+, lambda^2 k+, ... along the tick): %s (run length: roots)' % dict(sorted(runs.items())))

        # (4) the triangle
        say('\n   (4) the mass triangle a + b + h = 0')
        for lab_, lab, Lk, Rk in (('older', old, ('e', 'd'), ('e^c', 'd^c')),):
            tri = {'e': {}, 'd': defaultdict(list)}
            for kk, rk in zip(Lk, Rk):
                for a in [r for r in R if lab[r].kind == kk and lab[r].generation > 0]:
                    for b in [r for r in R if lab[r].kind == rk and lab[r].generation > 0]:
                        h = neg(tuple(u + v for u, v in zip(a, b)))
                        if h in Rs:
                            key = (lab[a].generation, lab[b].generation)
                            if kk == 'e': tri['e'][key] = (a, b, h)
                            else: tri['d'][key].append((a, b, h))
            ok_sum = all(num(a)[m] + num(b)[m] + num(h)[m] == 0 for a, b, h in list(tri['e'].values()) + [t for v in tri['d'].values() for t in v] for m in range(d))
            same_h = all(t[2] == tri['e'][key][2] for key in tri['e'] for t in tri['d'][key])
            dset = defaultdict(set); anti = True; prod = []
            for key, (a, b, h) in tri['e'].items():
                for ad, bd, hd in tri['d'][key]:
                    da = [u - v for u, v in zip(num(a), num(ad))]; db = [u - v for u, v in zip(num(b), num(bd))]
                    anti &= all(u + v == 0 for u, v in zip(da, db))
                    dset[old[ad].colour].add(nf(ev(da, lam) / Dp, 12))
                    prod.append((kp[a] * kp[b], kp[ad] * kp[bd], kp[a] * km[b] + km[a] * kp[b], kp[ad] * km[bd] + km[ad] * kp[bd]))
            say('      %s labels: %d lepton and %d down triangles; k+(a) + k+(b) + k+(h) = 0 exactly: %s ; lepton and down share h on all: %s' % (lab_, len(tri['e']), sum(len(v) for v in tri['d'].values()), ok_sum, same_h))
            say('      k+(a_L) - k+(a_D) = -(k+(b_L) - k+(b_D)) exactly: %s ; values by the quark\'s colour (p1,p3): %s' % (anti, {str(c): sorted(v) for c, v in dset.items()}))
            dvec = defaultdict(set)
            for key, (a, b, h) in tri['e'].items():
                for ad, bd, hd in tri['d'][key]: dvec[old[ad].colour].add(tuple(u - v for u, v in zip(a, ad)))
            say('      the vector a_L - a_D by colour (one for each colour, the same for every generation pair): %s' % {str(c): sorted(v) for c, v in dvec.items()})
            kh = sorted({nf(kp[h], 10) for (a, b, h) in tri['e'].values()}, key=float)
            say('      k+(h) over the %d joining roots (older labels): %s' % (len({t[2] for t in tri['e'].values()}), kh))
            pr = [(nf(p[0] / p[1], 6), nf(p[2] / p[3], 6)) for p in prod[:6]]
            say('      what is NOT linear does tell them apart, e.g. the products of the legs k+(a) k+(b) and the boost-plane product k+(a) k-(b) + k-(a) k+(b): lepton/down, first six pairs: %s' % pr)
            rall = [abs(p[2] / p[3]) for p in prod if p[3] != 0]
            say('      |lepton/down| of the boost-plane product of the legs over all %d pairs: min %s, max %s' % (len(rall), nf(min(rall), 6), nf(max(rall), 6)))
        SUM[n] = dict(lam=lam, kappa=kappa)

    if len(res_by_order) > 1:
        say('\n   orders compared at E%d: lambda equal for all: %s ; E8 share of <u+,u-> by order: %s' % (n, len({nf(v['lam'], 40) for v in res_by_order.values()}) == 1, {nm.split()[0]: nf(v['e8share'], 10) for nm, v in res_by_order.items()}))

# ================================================================== 5. guide only
say('\n' + '=' * 110)
say('5. GUIDE ONLY (not a result, nothing fitted): measured spreads as numbers of turns, log(ratio)/log(lambda_n).  Read after sections 1 to 4 were written.')
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
for kq, v in MEAS.items(): say('   %-3s %.8g +- %.3g MeV   %s' % (kq, v[0], v[1], v[2]))
say('   (the quark masses are the PDG running masses at their own scales, u, d, s at 2 GeV, c and b at their own mass, t direct: the ratios are not at one scale.)')
plastic = mp.findroot(lambda z: z**3 - z - 1, 1.32, tol=mp.mpf(10)**(-50))
rates = [(('E%d' % n), SUM[n]['lam']) for n in NS] + [('plastic', plastic)]
pairs = [('c', 'u'), ('t', 'c'), ('t', 'u'), ('s', 'd'), ('b', 's'), ('b', 'd'), ('mu', 'e'), ('tau', 'mu'), ('tau', 'e')]
say('   turns = ln(m_heavy/m_light)/ln(lambda); error from the two masses\' errors (quadrature); * marks |turns - nearest whole| < 2 errors, + the same for halves')
say('   %-8s' % 'pair' + ''.join('%-22s' % nm for nm, _ in rates))
cnt = Counter(); tot_c = Counter()
for hv, lt in pairs:
    mh, ml = MEAS[hv], MEAS[lt]; L = mp.log(mh[0] / ml[0]); eL = mp.sqrt((mh[1] / mh[0])**2 + (ml[1] / ml[0])**2)
    line = '   %-8s' % (hv + '/' + lt)
    for nm, lm in rates:
        tv = L / mp.log(lm); et = eL / mp.log(lm)
        near = abs(tv - mp.nint(tv)); nearh = abs(2 * tv - mp.nint(2 * tv)) / 2
        mark = '*' if near < 2 * et else '+' if nearh < 2 * et else ' '
        tot_c[nm] += 1; cnt[nm] += mark == '*'
        line += '%-22s' % ('%s +- %s %s' % (nf(tv, 6), nf(et, 2), mark))
    say(line)
say('   whole-number hits (within 2 errors) by storey: %s of %d each.  NOTE: where the error in turns is of order 1/4 or more a hit says nothing (chance of a hit ~ 4 errors).' % (dict(cnt), len(pairs)))
say('   the same in mass squared doubles every entry.')
say('   one line, a guide, not built on: log10(plastic) = %s, so 122 orders of ten = %s turns at the plastic number.' % (nf(mp.log10(plastic), 8), nf(122 / mp.log10(plastic), 8)))

open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
