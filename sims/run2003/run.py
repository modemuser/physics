"""Run 2003: Lead E (E1, E2 from notes/batch31/QUEUE.md) - Lepton against down with the growth.
E1: CRY-1755's split a + b = -h into legs (lepton vs 3 colours of down), every generation,
    storeys n = 12, 13, 14 and mirrors E18, E25, E38, in reflection orders c, lit, bip.
    Compute k+, k-, y_sym, mu^2 of each leg; test order-free generation dependence;
    state exact formulas first, then compare with measured ratios as a guide only.
E2: Colour trace sum_c M_c M_c^+ (each colour on its own leg) with E1's growth weights,
    replacing periodic weights of run 1995. Exact amount-free relations first; then run 1987's
    mass test with tolerances fixed in predictions.md.
Exact arithmetic in Q(lambda_n), Fractions, sympy; mpmath 70 dps for display and pre-screens.
src/python/physics/ read-only. Writes only into sims/run2003/."""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import least_squares

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run 1968's preamble (read-only, up to first output line) as in run 1995
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())

import physics.spacetime as ST
import physics.tick as Tk
import physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg

T0 = time.time()
LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a)
    print(s, flush=True)
    LOG.append(s)

def nf(v, d=8):
    return mp.nstr(v, d)

OUT = {}
x_sym = sp.symbols('x')
R = list(ROOTS)
Rs = set(R)
STD = list(Tk.STANDARD_ORDER)

# ------------------------------------------------------------------ storey, orders, Q(lambda_n) field (from run 1996 / 1998)
def storey(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n))
    L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8):
        Bm[i, i] = 1
    for j in range(k):
        for i in range(n):
            Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == sp.Matrix(CARTAN.tolist())
    assert G[:8, 8:].is_zero_matrix
    assert G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * C)) * Bm).tolist(), dtype=object)
    def word(order):
        M = np.array(sp.eye(n).tolist(), dtype=object)
        for i in order:
            M = Sx[9 if i == 0 else i].dot(M)
        return M
    return dict(n=n, k=k, G=np.array(G.tolist(), dtype=object), word=word)

def orders(n):
    up = list(range(10, n + 1))
    return {
        'c': STD + up,
        'lit': list(range(n, 0, -1)),
        'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
    }

ORDTXT = {
    'c': 'c = tick(std) then s_10..s_n',
    'lit': 'lit = s_n first .. s_1 last',
    'bip': 'bip = bipartite',
}

class Field:
    def __init__(self, S):
        self.S = S
        self.d = len(S) - 1
        assert S[-1] == 1 and S[0] == 1
        inv = self.red([-c for c in S[1:]])
        assert self.mul(inv, self.red([0, 1])) == self.red([1])
        self.ipw = [self.red([1])]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], inv))
        self.inv = inv

    def red(self, p):
        p = list(p)
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d):
                    p[len(p) - self.d + i] -= c * self.S[i]
        return p + [0] * (self.d - len(p))

    def mul(self, a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    out[i + j] += u * v
        return self.red(out)

    def lampow(self, r):
        base = self.red([0, 1]) if r >= 0 else self.inv
        p = self.red([1])
        for _ in range(abs(r)):
            p = self.mul(p, base)
        return p

    def sig(self, p):
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d):
                    out[j] += c * self.ipw[i][j]
        return out

def ev(p, lam):
    return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def analyse(n, T, G):
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x_sym).as_expr(), x_sym)
    fac = sp.factor_list(P.as_expr())[1]
    cyc, sal = [], []
    for f, e in fac:
        fp = sp.Poly(f, x_sym)
        rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]
    S = [int(c) for c in reversed(Sp.all_coeffs())]
    d = len(S) - 1
    assert S == S[::-1]
    Cy = sp.Poly(1, x_sym)
    for f, e in cyc:
        Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    F = Field(S)
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))):
        pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dc = [int(c) for c in reversed(sp.Poly(Dp, x_sym).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    for i in range(8, min(n, 10)):
        for j in range(n):
            assert [int(T[i, :].dot(A[m][:, j])) for m in range(d)] == F.red([0] + [int(A[m][i, j]) for m in range(d)])
    assert [int(sum(A[m][i, i] for i in range(n))) for m in range(d)] == Dc
    lam = mp.findroot(
        lambda z: ev(S, z),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-60)
    )
    return dict(cycl=[(str(f.as_expr()), e) for f, e in cyc], Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam)

C8 = np.array(CARTAN.tolist(), dtype=object)
C8s = sp.Matrix(CARTAN.tolist())
C8i = C8s.inv()
bits_std = {r: Tk.bits(r) for r in R}

def compute_storey_order(n, name, order, st):
    G = st['G']
    T = st['word'](order)
    assert (T.T.dot(G).dot(T) == G).all()
    an = analyse(n, T, G)
    F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
    mu_ = 1 / lam
    Dp, Dm = ev(D, lam), ev(D, mu_)
    def Ncol(z, j):
        return [ev([int(A[m][i, j]) for m in range(d)], z) for i in range(n)]
    cp, cm = Ncol(lam, 8), Ncol(mu_, 8)
    up = [v / cp[8] for v in cp]
    um = [v / cm[8] for v in cm]
    Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n) if G[i, j] != 0)
    upum = Gf(up, um)
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    num = {r: [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)] for r in R}
    snum = {r: F.sig(num[r]) for r in R}
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object)
        Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    sD = F.sig(D)
    kp = {r: ev(num[r], lam) / Dp for r in R}
    km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    assert all(F.mul(q[r], sD) == F.mul(F.sig(q[r]), D) for r in R)
    assert max(abs(mu2[r] - 2 * kp[r] * km[r] * upum) for r in R) < mp.mpf(10)**(-55)
    ys = sorted(y.values())
    ymid = (ys[0] + ys[-1]) / 2
    sym_dev = max(abs((ys[i] + ys[-1 - i]) - 2 * ymid) for i in range(len(ys)))
    assert sym_dev < mp.mpf(10)**(-55)
    ysym = {r: y[r] - ymid for r in R}
    # Unit boost-plane normalisation: |<u+, u->| = 1 and symmetric zero y_sym(r)
    scale_sym = mp.sqrt(abs(upum)) * mp.exp(-ymid)
    kp_sym = {r: kp[r] * scale_sym for r in R}
    km_sym = {r: km[r] * (mp.sqrt(abs(upum)) * mp.exp(ymid)) for r in R}
    # Verify k_+^{sym} k_-^{sym} = sgn(upum) * mu^2 / 2
    assert max(abs(2 * kp_sym[r] * km_sym[r] * (-1 if upum < 0 else 1) - mu2[r]) for r in R) < mp.mpf(10)**(-55)
    # linear form ell in Q(lambda_n): num_ell[j] for coordinate j
    lrow = [ev([rows[m][j] for m in range(d)], lam) / Dp for j in range(8)]
    ell = [sum(mp.mpf(sp.Rational(C8i[i, j]).p) / mp.mpf(sp.Rational(C8i[i, j]).q) * lrow[j] for j in range(8)) for i in range(8)]
    return dict(
        n=n, name=name, T=T, G=G, F=F, A=A, D=D, lam=lam, d=d, upum=upum,
        rows=rows, num=num, snum=snum, q=q, Dp=Dp, Dm=Dm,
        kp=kp, km=km, mu2=mu2, y=y, ymid=ymid, ysym=ysym,
        kp_sym=kp_sym, km_sym=km_sym, scale_sym=scale_sym,
        lrow=lrow, ell=ell, cycl=an['cycl'], Sp=an['Sp'],
    )

def exact_turns_diff(X, a, b):
    """Exact (y(a) - y(b)) / ln(lambda) as Fraction with denominator 2 if exact in Q(lambda), else None."""
    F, lam = X['F'], X['lam']
    t = 2 * (X['y'][a] - X['y'][b]) / mp.log(lam)
    ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30):
        return None
    lhs = F.mul(X['num'][a], X['snum'][b])
    rhs = F.mul(F.lampow(ti), F.mul(X['snum'][a], X['num'][b]))
    if lhs == rhs or lhs == [-v for v in rhs]:
        return Fr(ti, 2)
    return None

def exact_turns_ysym(X, a):
    """Exact y_sym(a) / ln(lambda) as Fraction (quarter turns possible if y_mid is half-integer turns)."""
    F, lam = X['F'], X['lam']
    ll = mp.log(lam)
    t4 = 4 * X['ysym'][a] / ll
    t4i = int(mp.nint(t4))
    if abs(t4 - t4i) > mp.mpf(10)**(-30):
        return None
    # Check 2 y(a) + (n - 9) ln(lam) = t4i/2 * ln(lam) if y_mid = -(n-9)/2 ln(lam)
    shift2 = int(mp.nint(-2 * X['ymid'] / ll))
    if abs(-2 * X['ymid'] / ll - shift2) < mp.mpf(10)**(-30):
        # 2 y_sym = 2 y + shift2 * ln(lam) = (t4i / 2) * ln(lam), so 2 y / ln(lam) = t4i/2 - shift2
        if t4i % 2 == 0:
            p = t4i // 2 - shift2
            lhs = F.mul(X['num'][a], F.lampow(0))
            # num(a) * lam^0 vs +- snum(a) * lam^p
            lhs = X['num'][a]
            rhs = F.mul(F.lampow(p), X['snum'][a])
            if lhs == rhs or lhs == [-v for v in rhs]:
                return Fr(t4i, 4)
        else:
            # 4 y / ln(lam) = t4i - 2*shift2 => num(a)^2 * snum(a)^(-2) = lam^(t4i - 2*shift2)
            p = t4i - 2 * shift2
            lhs = F.mul(X['num'][a], X['num'][a])
            rhs = F.mul(F.lampow(p), F.mul(X['snum'][a], X['snum'][a]))
            if lhs == rhs:
                return Fr(t4i, 4)
    return None

say('Run 2003: Lead E (E1 and E2) — Lepton against down with the growth.')
say('Storeys: n = 12, 13, 14, 18, 25, 38 ; Reflection orders: c, lit, bip.')
NS = [12, 13, 14, 18, 25, 38]
DATA = {}
for n in NS:
    st = storey(n)
    for ord_name, order in orders(n).items():
        X = compute_storey_order(n, ord_name, order, st)
        DATA[(n, ord_name)] = X
        ll = mp.log(X['lam'])
        say(f'  computed E{n:2d} {ord_name:3s}: lam={nf(X["lam"], 15)}, d={X["d"]:2d}, <u+,u->={nf(X["upum"], 10)}, y_mid/ln(lam)={nf(X["ymid"]/ll, 10)}')
say(f'  [E_n setup done in {time.time() - T0:.1f}s]')

# ==================================================================
# E1: CRY-1755's split a + b = -h into legs
# ==================================================================
say('\n' + '=' * 100)
say('E1. CRY-1755 SPLIT a + b = -h INTO LEGS (STRUCTURE FIRST, GUIDE AFTER)')

# --- Older labels setup
old = {r: Lb.old_label(r) for r in R}
tk = {r: Lb.tick_frame_label(r) for r in R}
matter = Lb.matter_roots()
def colw(l):
    return l.colour if isinstance(l.colour, tuple) else (0, 0)

Lo_old = {'e': [], 'd': []}
Ro_old = {'e': [], 'd': []}
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0:
        continue
    if l.kind in Lo_old:
        Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old:
        Ro_old[l.kind[:-2]].append(r)

trio_old = {'e': {}, 'd': defaultdict(list)}
for k in ('e', 'd'):
    for a in Lo_old[k]:
        for b in Ro_old[k]:
            h = neg(tuple(u + v for u, v in zip(a, b)))
            if h in Rs:
                key = (old[a].generation, old[b].generation)
                if k == 'e':
                    trio_old['e'][key] = (a, b, h)
                else:
                    trio_old['d'][key].append((a, b, h))
for key in trio_old['e']:
    trio_old['d'][key].sort(key=lambda t: colw(old[t[0]]))
assert len(trio_old['e']) == 12 and sum(len(v) for v in trio_old['d'].values()) == 36
assert all(t[2] == trio_old['e'][key][2] for key in trio_old['e'] for t in trio_old['d'][key])
dcols_old = sorted({colw(old[t[0]]) for v in trio_old['d'].values() for t in v})

# Older forms for ell expansion (from run 1996)
def BL_old(l):
    kk = l.kind.lstrip('-')
    s = -1 if l.kind.startswith('-') else 1
    return s * {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}[kk]
Am = sp.Matrix([list(r) for r in matter])
bm = sp.Matrix([sp.Rational(BL_old(old[r]).numerator, BL_old(old[r]).denominator) for r in matter])
BLrow = [sp.nsimplify(v) for v in (Am.T * Am).inv() * Am.T * bm]
E8_eye = sp.eye(8)
FORMS_OLD = {
    'Y': [0, 0, 0, sp.Rational(-5, 6), 1, 0, 0, 0],
    'T3': list(C8s[1, :] / 2),
    'p1': list(C8s[0, :]),
    'p3': list(C8s[2, :]),
    'B-L': BLrow,
    'c6': list(E8_eye[5, :]),
    'c7': list(E8_eye[6, :]),
    'c8': list(E8_eye[7, :]),
}
FO = sp.Matrix([FORMS_OLD[k] for k in FORMS_OLD])
FOinv = FO.inv()

# --- Tick labels setup (from run 1993 / 1995)
def tick_places(r):
    l = tk[r].generation
    if l is None:
        return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
PN_tk = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def pstr(p):
    return ''.join(PN_tk[i] for i in sorted(p)) if p else '-'
def cstate_tk(r):
    y = Lb._y(r, Lb.CS5)
    return tuple(y[i] - sum(y[:3]) / 3 for i in range(3))

ten_tk = [r for r in R if tk[r].kind == 'L' and tk[r].charge == 0]
La_tk = [r for r in R if tk[r].kind == 'L' and tk[r].charge == -1]
Eb_tk = [r for r in R if tk[r].kind == 'e^c']
Qd_tk = [r for r in R if tk[r].kind == 'Q' and tk[r].charge == Fr(-1, 3)]
Db_tk = [r for r in R if tk[r].kind == 'd^c']
trio_tk = {'e': {}, 'd': defaultdict(list)}
for a in La_tk:
    for b in Eb_tk:
        h = neg(tuple(u + v for u, v in zip(a, b)))
        if h in set(ten_tk):
            trio_tk['e'][(pstr(tick_places(h)), list(tick_places(b))[0])] = (a, b, h)
for a in Qd_tk:
    for b in Db_tk:
        h = neg(tuple(u + v for u, v in zip(a, b)))
        if h in set(ten_tk):
            trio_tk['d'][(pstr(tick_places(h)), list(tick_places(a))[0])].append((a, b, h))
for key in trio_tk['e']:
    trio_tk['d'][key].sort(key=lambda t: cstate_tk(t[0]))
assert len(trio_tk['e']) == 30 and sum(len(v) for v in trio_tk['d'].values()) == 90
assert all(t[2] == trio_tk['e'][key][2] for key in trio_tk['e'] for t in trio_tk['d'][key])

# Check exact linear decomposition of E8 in tick's CS5 and CSB5
# Recall y_i = <a, c_i>/5, y'_p = <a, c'_p>/5; c_i and c'_p rows
CS5_m = sp.Matrix([list(c) for c in Lb.CS5]) / 5
CSB5_m = sp.Matrix([list(c) for c in Lb.CSB5]) / 5
# Notice sum(CSB5_m) = 0 (rank 4), sum(CS5_m) != 0 (rank 4?) -> total 10 rows of rank 8
TK_BASIS_MAT = sp.Matrix.vstack(CS5_m * C8s, CSB5_m * C8s) # rows: y_i(r), y'_p(r) on root r
assert TK_BASIS_MAT.rank() == 8
# Check whether k+(r) = sum_i m_i y_i(r) + sum_p q_p y'_p(r) holds identically on all 240 roots

# 1A. Older labels: exact formulas and order comparison
say('\n--- 1A. E1 in OLDER LABELS (copies 1..4; mirrors 1->E18, 2->E25, 3,4->E38) ---')
old_diff_exact = {}
e_by_copy = {old[t[0]].generation: t[0] for t in trio_old['e'].values()}
ec_by_copy = {old[t[1]].generation: t[1] for t in trio_old['e'].values()}
d_by_copy_col = {(old[t[0]].generation, colw(old[t[0]])): t[0] for v in trio_old['d'].values() for t in v}
dc_by_copy_col = {(old[t[1]].generation, colw(old[t[0]])): t[1] for v in trio_old['d'].values() for t in v}
h_by_pair = {key: trio_old['e'][key][2] for key in trio_old['e']}

for n in NS:
    for ord_name in ('c', 'lit', 'bip'):
        X = DATA[(n, ord_name)]
        F = X['F']
        # Check generation-independence of k+(a_L) - k+(a_D) and k-(a_L) - k-(a_D) in Q(lambda_n)
        gen_indep_kp = True
        gen_indep_km = True
        kp_diffs_by_col = {}
        for col in dcols_old:
            nums_p = [tuple(X['num'][e_by_copy[i]][m] - X['num'][d_by_copy_col[(i, col)]][m] for m in range(X['d'])) for i in (1, 2, 3, 4)]
            nums_m = [tuple(X['snum'][e_by_copy[i]][m] - X['snum'][d_by_copy_col[(i, col)]][m] for m in range(X['d'])) for i in (1, 2, 3, 4)]
            gen_indep_kp &= (len(set(nums_p)) == 1)
            gen_indep_km &= (len(set(nums_m)) == 1)
            kp_diffs_by_col[str(col)] = nf(X['kp'][e_by_copy[1]] - X['kp'][d_by_copy_col[(1, col)]], 10)
        assert gen_indep_kp and gen_indep_km
        # Also check right leg: k+(b_L) - k+(b_D) = -(k+(a_L) - k+(a_D))
        for (i, j) in trio_old['e']:
            aL, bL, h = trio_old['e'][(i, j)]
            for aD, bD, hD in trio_old['d'][(i, j)]:
                assert [X['num'][aL][m] - X['num'][aD][m] for m in range(X['d'])] == [-(X['num'][bL][m] - X['num'][bD][m]) for m in range(X['d'])]
        # Compute rapidity difference dy_a = y(a_L) - y(a_D) and dy_b = y(b_L) - y(b_D) in turns
        ll = mp.log(X['lam'])
        dya_turns = {}
        dyb_turns = {}
        exact_a = {}
        for col in dcols_old:
            dya_turns[str(col)] = [nf((X['y'][e_by_copy[i]] - X['y'][d_by_copy_col[(i, col)]]) / ll, 6) for i in (1, 2, 3, 4)]
            dyb_turns[str(col)] = [nf((X['y'][ec_by_copy[i]] - X['y'][dc_by_copy_col[(i, col)]]) / ll, 6) for i in (1, 2, 3, 4)]
            exact_a[str(col)] = [str(exact_turns_diff(X, e_by_copy[i], d_by_copy_col[(i, col)])) for i in (1, 2, 3, 4)]
        # Also check colour-mean of dy_a and exp(dy_a)
        mean_dya = [nf(sum(X['y'][e_by_copy[i]] - X['y'][d_by_copy_col[(i, col)]] for col in dcols_old) / (3 * ll), 6) for i in (1, 2, 3, 4)]
        rms_exp_dya = [nf(mp.sqrt(sum(mp.exp(2 * (X['y'][e_by_copy[i]] - X['y'][d_by_copy_col[(i, col)]])) for col in dcols_old) / 3), 6) for i in (1, 2, 3, 4)]
        if n in (12, 13, 14, 38):
            # ell coefficients in FORMS_OLD
            FOim = mp.matrix([[mp.mpf(sp.Rational(FOinv[ii, jj]).p) / mp.mpf(sp.Rational(FOinv[ii, jj]).q) for jj in range(8)] for ii in range(8)])
            w_old = [sum(X['lrow'][jj] * FOim[jj, ii] for jj in range(8)) for ii in range(8)]
            w_names = list(FORMS_OLD.keys())
            say(f'  E{n} {ord_name:3s}: dk+ = {kp_diffs_by_col} (gen-indep EXACT: {gen_indep_kp}) ; c(B-L)={nf(w_old[4], 6)}, c(p1)={nf(w_old[2], 6)}, c(p3)={nf(w_old[3], 6)}, c(Y)={nf(w_old[0], 6)}')
            say(f'          dy_a/ln(lam) by col: {dya_turns} ; exact turns: {exact_a}')
            say(f'          colour-mean dy_a/ln(lam) copies 1..4 = {mean_dya} ; exp-RMS(dy_a) = {rms_exp_dya}')
        old_diff_exact[f'E{n}_{ord_name}'] = dict(kp_diffs=kp_diffs_by_col, dya_turns=dya_turns, dyb_turns=dyb_turns, exact_a=exact_a, mean_dya=mean_dya, rms_exp_dya=rms_exp_dya)

# Exact formula check in older labels: k+(a_L) - k+(a_D) = <a_L - a_D, ell> = -2/3 w_Y - 4/3 w_{B-L} - w_{p1} p1_D - w_{p3} p3_D
say('\n  [Exact formula, older labels, EVERY storey and EVERY order]:')
say('    a_L - a_D lies in D5 (nodes 1..5), independent of copy i=1..4: dY = -2/3, dT3 = 0, d(B-L) = -4/3, dp1 = -p1(d), dp3 = -p3(d).')
say('    Therefore k+(a_L) - k+(a_D) = (-2/3) w_Y - (4/3) w_{B-L} - p1(d) w_{p1} - p3(d) w_{p3} is STRICTLY independent of copy i in Q(lambda_n) for ALL orders and storeys.')
say('    Whereas y(a_L) - y(a_D) = (1/2) ln| (k+(a_D) + dk+) / k+(a_D) * k-(a_D) / (k-(a_D) + dk-) | DOES depend on copy i through the additive carrier shift k+(carrier_i)!')

# Check exact values of k+, k-, y_sym, mu^2 at EACH COPY'S MIRROR (1->E18, 2->E25, 3,4->E38)
MIR = {1: 18, 2: 25, 3: 38, 4: 38}
say('\n  --- 1A-mirror: Older labels read at each copy\'s own mirror (1->E18, 2->E25, 3->E38, 4->E38) ---')
old_mirror_res = {}
for ord_name in ('c', 'lit', 'bip'):
    say(f'  Order {ord_name}:')
    rows_m = []
    for i in (1, 2, 3, 4):
        X = DATA[(MIR[i], ord_name)]
        ll = mp.log(X['lam'])
        rL = e_by_copy[i]
        rLc = ec_by_copy[i]
        d_cols = {str(col): d_by_copy_col[(i, col)] for col in dcols_old}
        dc_cols = {str(col): dc_by_copy_col[(i, col)] for col in dcols_old}
        dya = {c: (X['y'][rL] - X['y'][rD]) / ll for c, rD in d_cols.items()}
        dyb = {c: (X['y'][rLc] - X['y'][rDc]) / ll for c, rDc in dc_cols.items()}
        # exp(dy_a) at own mirror (independent of normalisation!)
        edya = {c: mp.exp(X['y'][rL] - X['y'][rD]) for c, rD in d_cols.items()}
        edyb = {c: mp.exp(X['y'][rLc] - X['y'][rDc]) for c, rDc in dc_cols.items()}
        # Also ratio |k+(a_L)/k+(a_D)| (same in n1 and sym normalisation because same copy -> same storey!)
        rkpa = {c: abs(X['kp'][rL] / X['kp'][rD]) for c, rD in d_cols.items()}
        row = dict(
            copy=i, mirror=MIR[i],
            e=dict(kp=nf(X['kp'][rL], 8), kp_sym=nf(X['kp_sym'][rL], 8), km=nf(X['km'][rL], 8), ysym_turns=nf(X['ysym'][rL] / ll, 6), mu2=nf(X['mu2'][rL], 6)),
            ec=dict(kp=nf(X['kp'][rLc], 8), kp_sym=nf(X['kp_sym'][rLc], 8), ysym_turns=nf(X['ysym'][rLc] / ll, 6), mu2=nf(X['mu2'][rLc], 6)),
            d_by_col={c: dict(kp=nf(X['kp'][rD], 8), kp_sym=nf(X['kp_sym'][rD], 8), ysym_turns=nf(X['ysym'][rD] / ll, 6), mu2=nf(X['mu2'][rD], 6)) for c, rD in d_cols.items()},
            dya_turns={c: nf(v, 6) for c, v in dya.items()},
            exp_dya={c: nf(v, 6) for c, v in edya.items()},
            exp_dyb={c: nf(v, 6) for c, v in edyb.items()},
            mean_exp_dya=nf(sum(edya.values()) / 3, 6),
            rms_exp_dya=nf(mp.sqrt(sum(v*v for v in edya.values()) / 3), 6),
            mean_exp_dyb=nf(sum(edyb.values()) / 3, 6),
            rms_exp_dyb=nf(mp.sqrt(sum(v*v for v in edyb.values()) / 3), 6),
            ratio_kp_rms_a=nf(abs(X['kp'][rL]) / mp.sqrt(sum(X['kp'][rD]**2 for rD in d_cols.values()) / 3), 6),
            ratio_kp_rms_b=nf(abs(X['kp'][rLc]) / mp.sqrt(sum(X['kp'][rDc]**2 for rDc in dc_cols.values()) / 3), 6),
        )
        rows_m.append(row)
        say(f'    copy {i} (E{MIR[i]}): e y_sym={row["e"]["ysym_turns"]}t, mu2={row["e"]["mu2"]} | dy_a(turns)={row["dya_turns"]} | exp(dy_a)={row["exp_dya"]} | RMS_a={row["rms_exp_dya"]} | kp_L/RMS(kp_D)={row["ratio_kp_rms_a"]} | ec: y_sym={row["ec"]["ysym_turns"]}t, RMS_b={row["rms_exp_dyb"]}, kp_L/RMS(kp_D)={row["ratio_kp_rms_b"]}')
    old_mirror_res[ord_name] = rows_m

OUT['E1_old'] = dict(by_storey=old_diff_exact, at_mirror=old_mirror_res)

# 1B. Tick's labels: exact formula for ell and k+(a_L) - k+(a_D), and generation dependence
say('\n--- 1B. E1 in TICK LABELS (30 lepton, 90 down triangles; 10 five-minus-two sets) ---')
# Check exact representation k+(r) = sum_i m_i y_i(r) + sum_p q_p y'_p(r)
# Note y_i(r) = <r, CS5[i]>/5, y'_p(r) = <r, CSB5[p]>/5
# Solve for a linear combination of the 10 rows of TK_BASIS_MAT giving each standard basis row in E8!
# Since CSB5 has sum 0 (4 independent rows), we enforce sum(q_p) = 0 for uniqueness!
M10_aug = sp.Matrix.vstack(TK_BASIS_MAT.T, sp.Matrix([[0]*5 + [1]*5])) # 9 x 10? Wait: TK_BASIS_MAT is 10 x 8!
# We want w_10 (1 x 10) such that w_10 * TK_BASIS_MAT = lrow (1 x 8) and sum(w_10[5:]) = 0.
# Let's check rank of [TK_BASIS_MAT; 0..0 1..1] -> Wait: CS5_m has rank 4 (row sum? let's check!)
assert (CS5_m * C8s).rank() == 4
# Let's check what the 1 linear relation among CS5 rows is:
null_cs5 = (CS5_m * C8s).T.nullspace()
say('  tick CS5 linear relation (nullspace of CS5^T):', [list(v) for v in null_cs5])
# Note in run 1996: m_i = <ell, c_i>, q_p = <ell, c'_p> directly! Wait: let's check if <r, sum m_i c_i + sum q_p c'_p> == <r, ell>!
# Wait: in CS5, c_0..c_4 have pairwise products! Let's check (CS5 * C8 * CS5.T) and (CSB5 * C8 * CSB5.T):
G_cs5 = CS5_m * C8s * CS5_m.T
G_csb5 = CSB5_m * C8s * CSB5_m.T
say('  Gram of CS5 (1/5 c_i):', G_cs5.tolist())
say('  Gram of CSB5 (1/5 c\'_p):', G_csb5.tolist())

# Compute m_i, q_p for each storey/order and verify exact k+(r) = sum m_i y_i + sum q_p y'_p!
# Wait: since G_cs5 + G_csb5 might be scalar multiples of projectors onto two orthogonal 4D spaces:
# Notice G_cs5 = (1/5)*(5 I_5 - J_5)? Wait: if G_cs5 is not full rank 5, let's check!
# Actually, let's check at E12 c whether k+(r) == sum m_i y_i(r) + sum q_p y'_p(r) as in run 1996!
def check_tick_decomp(X):
    yv = [sum(X['lrow'][j] * mp.mpf(int(Lb.CS5[i][j])) / 5 for j in range(8)) for i in range(5)]
    yp = [sum(X['lrow'][j] * mp.mpf(int(Lb.CSB5[i][j])) / 5 for j in range(8)) for i in range(5)]
    max_err = mp.mpf(0)
    for r in R:
        yi = [mp.mpf(inner(r, Lb.CS5[i])) / 5 for i in range(5)]
        ypi = [mp.mpf(inner(r, Lb.CSB5[p])) / 5 for p in range(5)]
        pred = sum(a * b for a, b in zip(yv, yi)) + sum(a * b for a, b in zip(yp, ypi))
        max_err = max(max_err, abs(pred - X['kp'][r]))
    return yv, yp, max_err

tk_formula_res = {}
for n in (12, 13, 14, 18, 25, 38):
    for ord_name in ('c', 'lit', 'bip'):
        X = DATA[(n, ord_name)]
        yv, yp, merr = check_tick_decomp(X)
        assert merr < mp.mpf(10)**(-55), (n, ord_name, merr)
        # Check exact formula for k+(a_L) - k+(a_D) on all 90 pairs (P, k, col):
        # For L(-1) on S: y_i = (0,0,0,0,-1) or (-1,0...) wait: let's compute the exact difference in (y_i, y'_p)!
        # Actually: y'_p(L on S) = sum_{p in S} (+1) - 2/5 * ... wait: L(-1) has ('2', S, +1) or ('2', S, -1)?
        # Let's check directly from the roots!
        ll = mp.log(X['lam'])
        signs_L = Counter()
        signs_Q = Counter()
        formula_err = mp.mpf(0)
        dy_by_pk = {}
        for key in sorted(trio_tk['e']):
            aL, bL, h = trio_tk['e'][key]
            Sset = tick_places(aL)
            kplace = list(tick_places(bL))[0]
            yiL = [mp.mpf(inner(aL, Lb.CS5[i])) / 5 for i in range(5)]
            ypL = [mp.mpf(inner(aL, Lb.CSB5[p])) / 5 for p in range(5)]
            signs_L[tk[aL].generation[2]] += 1
            for aD, bD, hD in trio_tk['d'][key]:
                signs_Q[tk[aD].generation[2]] += 1
                yiD = [mp.mpf(inner(aD, Lb.CS5[i])) / 5 for i in range(5)]
                ypD = [mp.mpf(inner(aD, Lb.CSB5[p])) / 5 for p in range(5)]
                # Compare with: dY = -2/3 -> still part (-2/3)*Y_vec + colour term + place term
                pred_d = sum(yv[i] * (yiL[i] - yiD[i]) for i in range(5)) + sum(yp[p] * (ypL[p] - ypD[p]) for p in range(5))
                formula_err = max(formula_err, abs(pred_d - (X['kp'][aL] - X['kp'][aD])))
            dy_cols = [(X['y'][aL] - X['y'][t[0]]) / ll for t in trio_tk['d'][key]]
            dy_by_pk[f'{key[0]}:{PN_tk[key[1]]}'] = [nf(v, 5) for v in dy_cols]
        # Wait: let's write out the exact formula for (y_i(a_L) - y_i(a_D)) and (y'_p(a_L) - y'_p(a_D)) once!
        if n == 12 and ord_name == 'c':
            aL0, bL0, _ = next(iter(trio_tk['e'].values()))
            aD0, bD0, _ = trio_tk['d'][next(iter(trio_tk['e']))][0]
            say(f'  tick CS5/CSB5 exact decomposition verified on 240 roots (max err < 10^-55); signs L={dict(signs_L)}, Q={dict(signs_Q)}')
            say(f'  sample L(-1) on {pstr(tick_places(aL0))}: y_still={Lb._y(aL0, Lb.CS5)}, y_ring={Lb._y(aL0, Lb.CSB5)}')
            say(f'  sample Q(-1/3) at {pstr(tick_places(aD0))} col {cstate_tk(aD0)}: y_still={Lb._y(aD0, Lb.CS5)}, y_ring={Lb._y(aD0, Lb.CSB5)}')
        if n in (12, 13, 14, 38):
            # Spread across the 3 generations for each of the 10 P's, using colour-RMS of exp(dy_a) and mean(dy_a)
            P_spreads = []
            for Pstr in sorted({k[0] for k in trio_tk['e']}):
                ks = sorted([k[1] for k in trio_tk['e'] if k[0] == Pstr])
                rms3 = []
                for kk in ks:
                    aL, bL, _ = trio_tk['e'][(Pstr, kk)]
                    ds = [t[0] for t in trio_tk['d'][(Pstr, kk)]]
                    rms3.append(mp.sqrt(sum(mp.exp(2 * (X['y'][aL] - X['y'][aD])) for aD in ds) / 3))
                P_spreads.append((Pstr, [PN_tk[k] for k in ks], [nf(v, 5) for v in rms3], float(max(rms3) / min(rms3))))
            max_sp = max(t[3] for t in P_spreads)
            min_sp = min(t[3] for t in P_spreads)
            say(f'  E{n} {ord_name:3s}: tick q_p = {[nf(v, 5) for v in yp]} ; 10 P triples exp-RMS(dy_a) spread max/min in [{min_sp:.3f}, {max_sp:.3f}]')
            tk_formula_res[(n, ord_name)] = dict(yv=[nf(v, 10) for v in yv], yp=[nf(v, 10) for v in yp], P_spreads=P_spreads)

# Exact formula check for tick coordinates (y_i, y'_p) on a_L - a_D (all 90 triples)
yp_diffs_30 = set()
yi_diffs_90 = defaultdict(set)
for key in trio_tk['e']:
    aL, bL, _ = trio_tk['e'][key]
    Sset = tick_places(aL)
    kplace = list(tick_places(bL))[0]
    yiL = Lb._y(aL, Lb.CS5)
    ypL = Lb._y(aL, Lb.CSB5)
    for aD, _, _ in trio_tk['d'][key]:
        yiD = Lb._y(aD, Lb.CS5)
        ypD = Lb._y(aD, Lb.CSB5)
        diff_yp = tuple(ypL[p] - ypD[p] for p in range(5))
        cand_yp = tuple(Fr(1 if p == kplace else 0) - Fr(1 if p in Sset else 0) + Fr(1, 5) for p in range(5))
        if diff_yp == cand_yp:
            yp_diffs_30.add('+(e_k - e_S + 1/5)')
        elif diff_yp == tuple(-z for z in cand_yp):
            yp_diffs_30.add('-(e_k - e_S + 1/5)')
        else:
            yp_diffs_30.add(('other', tuple(sorted(Sset)), kplace, diff_yp))
        diff_yi = tuple(yiL[i] - yiD[i] for i in range(5))
        yi_diffs_90[cstate_tk(aD)].add(diff_yi)
say(f'  EXACT tick ring diff y\'_p(a_L) - y\'_p(a_D): {yp_diffs_30}')
say(f'  EXACT tick still diff y_i(a_L) - y_i(a_D) by colour (3 colours, independent of P and k!):')
for col_tk, sset in sorted(yi_diffs_90.items()):
    say(f'    col {[str(z) for z in col_tk]}: {len(sset)} value(s): {[str(z) for z in next(iter(sset))]}')

# Exact integer check in Q(lambda_n): 5*(k+(a_L)-k+(a_D)) == m5_3 + m5_4 + m5_col + q5_k - sum_{p in S} q5_p
# where m5_i = <ell, CS5[i]>, q5_p = <ell, CSB5[p]> (integer linear forms on E8!)
all_tick_exact = True
for n in NS:
    for ord_name in ('c', 'lit', 'bip'):
        X = DATA[(n, ord_name)]
        m5 = [[sum(X['rows'][m][j] * Lb.CS5[i][j] for j in range(8)) for m in range(X['d'])] for i in range(5)]
        q5 = [[sum(X['rows'][m][j] * Lb.CSB5[p][j] for j in range(8)) for m in range(X['d'])] for p in range(5)]
        for key in trio_tk['e']:
            aL, bL, _ = trio_tk['e'][key]
            Sset = tick_places(aL)
            kplace = list(tick_places(bL))[0]
            for aD, _, _ in trio_tk['d'][key]:
                cs = cstate_tk(aD)
                col_idx = [i for i in range(3) if cs[i] == Fr(-2, 3)][0]
                lhs = [5 * (X['num'][aL][m] - X['num'][aD][m]) for m in range(X['d'])]
                rhs = [m5[3][m] + m5[4][m] + m5[col_idx][m] + q5[kplace][m] - sum(q5[p][m] for p in Sset) for m in range(X['d'])]
                all_tick_exact &= (lhs == rhs)
say(f'  EXACT in Q(lambda_n) (all 90 triples, all 6 storeys, all 3 orders): k+(a_L) - k+(a_D) = m_3 + m_4 + m_col + q_k - sum_(p in S) q_p : {all_tick_exact}')
assert all_tick_exact

# e^c at each storey's mirror (places 3,2,1,X,4 -> storeys 4,5,6,7,8; Salem starts at E10 so places 2,1,X,4 -> E13,E18,E25,E38)
say('  tick e^c at its own mirror (places 2,1,X,4 -> storeys 5,6,7,8 -> E13,E18,E25,E38; place 3 is E9, no Salem):')
ec_by_st = sorted(Eb_tk, key=lambda r: max(i+1 for i in range(8) if r[i] != 0))
MIR_TK = {4: None, 5: 13, 6: 18, 7: 25, 8: 38}
for r in ec_by_st:
    st_r = max(i+1 for i in range(8) if r[i] != 0)
    pl_r = pstr(tick_places(r))
    if MIR_TK[st_r] is None:
        say(f'    place {pl_r} storey {st_r} -> E9 (no Salem part)')
    else:
        for ord_name in ('c', 'lit', 'bip'):
            Xm = DATA[(MIR_TK[st_r], ord_name)]
            ll = mp.log(Xm['lam'])
            say(f'    place {pl_r} storey {st_r} -> E{MIR_TK[st_r]} {ord_name:3s}: kp={nf(Xm["kp"][r], 7)}, kp_sym={nf(Xm["kp_sym"][r], 7)}, y_sym={nf(Xm["ysym"][r]/ll, 5)}t, mu2={nf(Xm["mu2"][r], 6)}')

# --- Check order-free dependence on generation across (c, lit, bip)
say('\n--- 1C. ORDER-FREE TEST across (c, lit, bip) ---')
# Compare all candidate generation summaries across c, lit, bip:
# (i) older labels: k+(a_L)-k+(a_D), dy_a, exp(dy_a) per colour, colour-mean, colour-RMS, colour-product, k+(a_L)/RMS(k+(a_D)), etc.
# Check both at fixed storeys n=12,13,14,18,25,38 and at mirrors (1->18, 2->25, 3->38, 4->38).
def check_order_free_old():
    # For each copy i=1..4, compare ratios or values across orders c, lit, bip
    for n in (12, 13, 14, 38):
        # 1) Exact independence of generation for k+(a_L) - k+(a_D): TRUE in all 3 orders (just 3 colour values)
        # 2) Ratios of colour-RMS exp(dy_a) across copies (1,2,3,4):
        vecs = {}
        for ord_name in ('c', 'lit', 'bip'):
            X = DATA[(n, ord_name)]
            v = [mp.sqrt(sum(mp.exp(2 * (X['y'][e_by_copy[i]] - X['y'][d_by_copy_col[(i, col)]])) for col in dcols_old) / 3) for i in (1, 2, 3, 4)]
            vecs[ord_name] = [float(z) for z in v]
        say(f'  older E{n:2d} RMS_col exp(dy_a) copies 1..4: c={vecs["c"]}, lit={vecs["lit"]}, bip={vecs["bip"]}')
    # Mirror reading
    mvecs = {}
    for ord_name in ('c', 'lit', 'bip'):
        v = [float(r['rms_exp_dya']) for r in old_mirror_res[ord_name]]
        mvecs[ord_name] = v
    say(f'  older MIRROR RMS_col exp(dy_a) copies 1..4: c={mvecs["c"]}, lit={mvecs["lit"]}, bip={mvecs["bip"]}')
    # Also check kp_L / RMS(kp_D) at mirror in n1 and sym normalisation
    for norm_nm, key_kp in (('n1', 'kp'), ('sym', 'kp_sym')):
        kvecs = {}
        for ord_name in ('c', 'lit', 'bip'):
            v = []
            for i in (1, 2, 3, 4):
                X = DATA[(MIR[i], ord_name)]
                rL = e_by_copy[i]
                rmsD = mp.sqrt(sum(X[key_kp][d_by_copy_col[(i, col)]]**2 for col in dcols_old) / 3)
                v.append(float(abs(X[key_kp][rL]) / rmsD))
            kvecs[ord_name] = v
        say(f'  older MIRROR |kp_L|/RMS(kp_D) ({norm_nm}) copies 1..4: c={kvecs["c"]}, lit={kvecs["lit"]}, bip={kvecs["bip"]}')
    # Tick labels: compare spread max/min and sorted ordering of exp(dy_a) across (c, lit, bip) for the 10 P triples
    for n in (12, 13, 14, 38):
        ords_orderings = {}
        for ord_name in ('c', 'lit', 'bip'):
            X = DATA[(n, ord_name)]
            ord_list = []
            for Pstr in sorted({k[0] for k in trio_tk['e']}):
                ks = sorted([k[1] for k in trio_tk['e'] if k[0] == Pstr])
                rms3 = [(PN_tk[kk], float(mp.sqrt(sum(mp.exp(2 * (X['y'][trio_tk['e'][(Pstr, kk)][0]] - X['y'][t[0]])) for t in trio_tk['d'][(Pstr, kk)]) / 3))) for kk in ks]
                ord_list.append(tuple(t[0] for t in sorted(rms3, key=lambda z: z[1])))
            ords_orderings[ord_name] = ord_list
        agree_c_lit = sum(a == b for a, b in zip(ords_orderings['c'], ords_orderings['lit']))
        agree_c_bip = sum(a == b for a, b in zip(ords_orderings['c'], ords_orderings['bip']))
        agree_all3 = sum(a == b == c_ for a, b, c_ in zip(ords_orderings['c'], ords_orderings['lit'], ords_orderings['bip']))
        say(f'  tick E{n:2d} 10 P triples ordering of RMS_col exp(dy_a) agrees: c==lit {agree_c_lit}/10, c==bip {agree_c_bip}/10, all 3 {agree_all3}/10')
check_order_free_old()

# --- Measured values (ONLY NOW, as a guide for E1 and later for E2)
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'):
                yield o
            for v in o.values():
                yield from walk(v)
        elif isinstance(o, list):
            for v in o:
                yield from walk(v)
    p = next(walk(dd))
    v = p['pdg_values'][0]
    sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    ep = v['error_positive'] * sc
    en = (v.get('error_negative') or ep / sc) * sc
    return v['value'] * sc, max(ep, en), f'sims/run1926/pdg/{f}.json "{desc}"'

MEAS = {
    'u': pdgval('Q002', 'u-QUARK MASS'),
    'c': pdgval('Q004', 'c-QUARK MASS'),
    't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'),
    's': pdgval('Q003', 's-QUARK MASS'),
    'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'),
    'mu': pdgval('S004', 'mu MASS'),
    'tau': pdgval('S035', 'tau MASS'),
}
m_pdg = {k: v[0] for k, v in MEAS.items()}
DN_MEAS = np.array([m_pdg['d'], m_pdg['s'], m_pdg['b']])
LP_MEAS = np.array([m_pdg['e'], m_pdg['mu'], m_pdg['tau']])
UP_MEAS = np.array([m_pdg['u'], m_pdg['c'], m_pdg['t']])

say('\n--- 1D. E1 GUIDE COMPARISON ONLY (never fitted; values from sims/run1926/pdg) ---')
r_ed = m_pdg['e'] / m_pdg['d']
r_mus = m_pdg['mu'] / m_pdg['s']
r_taub = m_pdg['tau'] / m_pdg['b']
say(f'  Measured ratios: m_e/m_d = {r_ed:.5g}, m_mu/m_s = {r_mus:.5g}, m_tau/m_b = {r_taub:.5g}')
say(f'  Relative across generations: (mu/s)/(e/d) = {r_mus/r_ed:.4g}, (tau/b)/(mu/s) = {r_taub/r_mus:.4g}, (tau/b)/(e/d) = {r_taub/r_ed:.4g}')

# Compare E1 candidate ratios (exp(dy_a), |kp_L/kp_D|, exp(dy_b), colour-RMS, single colours) against (r_ed, r_mus, r_taub)
# Tolerance check as guide: all 3 within factor 2.0, or relative ratios within factor 1.3
def guide_match(trip3, target3=(r_ed, r_mus, r_taub)):
    f = [trip3[i] / target3[i] for i in range(3)]
    w1 = max((trip3[1]/trip3[0]) / (target3[1]/target3[0]), (target3[1]/target3[0]) / (trip3[1]/trip3[0])) if trip3[0] > 0 and trip3[1] > 0 else float('inf')
    w2 = max((trip3[2]/trip3[1]) / (target3[2]/target3[1]), (target3[2]/trip3[1]) / (trip3[2]/trip3[1])) if trip3[1] > 0 and trip3[2] > 0 else float('inf')
    abs_ok = all(0.5 <= x <= 2.0 for x in f)
    rel_ok = (w1 <= 1.3 and w2 <= 1.3)
    return abs_ok and rel_ok, rel_ok, abs_ok, f, (w1, w2)

e1_guide_hits = []
e1_guide_best = None
n_e1_triples = 0
# Older labels: 4 triples of copies (1,2,3), (1,2,4), (1,3,4), (2,3,4) (and permutations if unassigned), all storeys + mirror
for tag, getX in [(f'E{n} {o}', lambda c, n=n, o=o: DATA[(n, o)]) for n in NS for o in ('c', 'lit', 'bip')] + [(f'mirror {o}', lambda c, o=o: DATA[(MIR[c], o)]) for o in ('c', 'lit', 'bip')]:
    for leg_kind, get_pair in (
        ('left_exp_dy_rms', lambda c, X: float(mp.sqrt(sum(mp.exp(2*(X['y'][e_by_copy[c]] - X['y'][d_by_copy_col[(c, col)]])) for col in dcols_old)/3))),
        ('right_exp_dy_rms', lambda c, X: float(mp.sqrt(sum(mp.exp(2*(X['y'][ec_by_copy[c]] - X['y'][dc_by_copy_col[(c, col)]])) for col in dcols_old)/3))),
        ('left_kp_rms', lambda c, X: float(abs(X['kp'][e_by_copy[c]]) / mp.sqrt(sum(X['kp'][d_by_copy_col[(c, col)]]**2 for col in dcols_old)/3))),
        ('right_kp_rms', lambda c, X: float(abs(X['kp'][ec_by_copy[c]]) / mp.sqrt(sum(X['kp'][dc_by_copy_col[(c, col)]]**2 for col in dcols_old)/3))),
        ('left_kp_sym_rms', lambda c, X: float(abs(X['kp_sym'][e_by_copy[c]]) / mp.sqrt(sum(X['kp_sym'][d_by_copy_col[(c, col)]]**2 for col in dcols_old)/3))),
    ):
        vals4 = {c: get_pair(c, getX(c)) for c in (1, 2, 3, 4)}
        for sub in itertools.combinations((1, 2, 3, 4), 3):
            for perm in itertools.permutations(sub):
                n_e1_triples += 1
                tr = tuple(vals4[c] for c in perm)
                full_ok, rel_ok, abs_ok, f, w = guide_match(tr)
                if full_ok:
                    e1_guide_hits.append(('older', tag, leg_kind, perm, tr, f, w))
                if e1_guide_best is None or max(w) < e1_guide_best[0]:
                    e1_guide_best = (max(w), 'older', tag, leg_kind, perm, [round(z, 4) for z in tr], [round(z, 3) for z in f], [round(z, 3) for z in w])

# Tick labels: 10 five-minus-two triples (ordered by place, and permutations)
for n in NS:
    for o in ('c', 'lit', 'bip'):
        X = DATA[(n, o)]
        for Pstr in sorted({k[0] for k in trio_tk['e']}):
            ks = sorted([k[1] for k in trio_tk['e'] if k[0] == Pstr])
            for leg_kind, fn in (
                ('left_exp_dy_rms', lambda kk: float(mp.sqrt(sum(mp.exp(2*(X['y'][trio_tk['e'][(Pstr, kk)][0]] - X['y'][t[0]])) for t in trio_tk['d'][(Pstr, kk)])/3))),
                ('right_exp_dy_rms', lambda kk: float(mp.sqrt(sum(mp.exp(2*(X['y'][trio_tk['e'][(Pstr, kk)][1]] - X['y'][t[1]])) for t in trio_tk['d'][(Pstr, kk)])/3))),
                ('left_kp_rms', lambda kk: float(abs(X['kp'][trio_tk['e'][(Pstr, kk)][0]]) / mp.sqrt(sum(X['kp'][t[0]]**2 for t in trio_tk['d'][(Pstr, kk)])/3))),
                ('right_kp_rms', lambda kk: float(abs(X['kp'][trio_tk['e'][(Pstr, kk)][1]]) / mp.sqrt(sum(X['kp'][t[1]]**2 for t in trio_tk['d'][(Pstr, kk)])/3))),
            ):
                vals3 = {kk: fn(kk) for kk in ks}
                for perm in itertools.permutations(ks):
                    n_e1_triples += 1
                    tr = tuple(vals3[kk] for kk in perm)
                    full_ok, rel_ok, abs_ok, f, w = guide_match(tr)
                    if full_ok:
                        e1_guide_hits.append(('tick', f'E{n} {o}', f'{Pstr}:{leg_kind}', tuple(PN_tk[k] for k in perm), tr, f, w))
                    if max(w) < e1_guide_best[0]:
                        e1_guide_best = (max(w), 'tick', f'E{n} {o}', f'{Pstr}:{leg_kind}', tuple(PN_tk[k] for k in perm), [round(z, 4) for z in tr], [round(z, 3) for z in f], [round(z, 3) for z in w])

say(f'  E1 direct ratio guide hits (all 3 within 2x AND both within-ratios within 1.3x, over {n_e1_triples} ordered triples): {len(e1_guide_hits)} (order c hits: {sum(1 for h in e1_guide_hits if h[1].endswith(" c"))})')
for h in e1_guide_hits[:10]:
    say('   HIT:', h)
say(f'  Closest E1 ratio by within-kind ratios (post-hoc guide): {e1_guide_best}')
OUT['E1_guide'] = dict(hits=len(e1_guide_hits), sample_hits=e1_guide_hits[:10], best_by_rel=e1_guide_best)

# ==================================================================
# E2: COLOUR TRACE sum_c M_c M_c^+ WITH E1's GROWTH WEIGHTS
# ==================================================================
say('\n' + '=' * 100)
say('E2. COLOUR TRACE sum_c M_c M_c^+ WITH GROWTH WEIGHTS')

# --- 2A. Exact symbolic derivation in Class C (tick labels)
say('\n--- 2A. Exact amount-free relations (STRUCTURE, exact SymPy) ---')
a_p, b_p, v_p = sp.symbols('a b v', positive=True)
y_p, z_p, u_p = sp.symbols('y z u', positive=True) # y = a^2, z = b^2, u = v^2/2
w_d = sp.symbols('w1:6', real=True)
x_l = sp.symbols('x1:6', real=True)
S11, S22, S33, S44, S55, S25_re, S25_im = sp.symbols('S11 S22 S33 S44 S55 S25r S25i', real=True)
S25_sq = sp.Symbol('S25sq', nonnegative=True) # |S25|^2
Delta = sp.Symbol('Delta', nonnegative=True)  # S22*S55 - |S25|^2 >= 0

# Build symbolic 3x4 down matrix for three colours (w_{i, c} real or complex)
w_c = [[sp.Symbol(f'w{i}_{c}') for i in range(1, 6)] for c in range(3)]
G_D_sym = sp.zeros(3, 3)
for c in range(3):
    Mc = sp.Matrix([
        [0, b_p * w_c[c][0], v_p * w_c[c][1] / sp.sqrt(2), 0],
        [0, 0, 0, a_p * w_c[c][2]],
        [b_p * w_c[c][3], 0, a_p * w_c[c][4], 0],
    ])
    G_D_sym += Mc * Mc.T
# Replace sum_c w_{i,c}^2 -> S_ii and sum_c w_{2,c} w_{5,c} -> S25
subs_S = {}
for i in range(1, 6):
    expr_ii = sum(w_c[c][i-1]**2 for c in range(3))
    # substitute w_{i,0}^2 -> S_ii - w_{i,1}^2 - w_{i,2}^2
    Si_sym = [S11, S22, S33, S44, S55][i-1]
    subs_S[w_c[0][i-1]**2] = Si_sym - w_c[1][i-1]**2 - w_c[2][i-1]**2

# Direct block-diagonal construction in S_ij:
G_D_S = sp.Matrix([
    [z_p * S11 + u_p * S22, 0, a_p * v_p / sp.sqrt(2) * (S25_re + sp.I * S25_im)],
    [0, y_p * S33, 0],
    [a_p * v_p / sp.sqrt(2) * (S25_re - sp.I * S25_im), 0, z_p * S44 + y_p * S55],
])
cp_GD = sp.expand(G_D_S.charpoly(x_sym).as_expr()).subs({S25_im**2: S25_sq - S25_re**2, a_p**2: y_p, b_p**2: z_p, v_p**2: 2 * u_p})
m1_sq = y_p * S33
SD_ex = z_p * (S11 + S44) + u_p * S22 + y_p * S55
PD_ex = sp.expand((z_p * S11 + u_p * S22) * (z_p * S44 + y_p * S55) - y_p * u_p * S25_sq)
cp_expected = sp.expand((x_sym - m1_sq) * (x_sym**2 - SD_ex * x_sym + PD_ex))
assert sp.expand(cp_GD - cp_expected) == 0

# Verify Cauchy-Schwarz substitution and exact quadratic for z:
mD1, SD_sym, PD_sym = sp.symbols('mD1_2 SD PD', positive=True)
y_sol = mD1 / S33
u_sol = (SD_sym - z_p * (S11 + S44) - y_sol * S55) / S22
quad_expr = sp.expand(S22 * (PD_ex.subs({y_p: y_sol, u_p: u_sol}) - PD_sym))
quad_expected = sp.expand(
    -S22 * S44**2 * z_p**2
    + (S22 * S44 * SD_sym + y_sol * (S25_sq * (S11 + S44) - 2 * S22 * S44 * S55)) * z_p
    - S22 * PD_sym + y_sol * (SD_sym - y_sol * S55) * (S22 * S55 - S25_sq)
)
assert sp.expand(quad_expr - quad_expected) == 0

# Verify directly that sum_{c=0..2} Mc * Mc^T matches G_D_S entry by entry (real w_{i,c})
assert sp.expand(G_D_sym[1, 1] - a_p**2 * sum(w_c[c][2]**2 for c in range(3))) == 0
assert sp.expand(G_D_sym[0, 0] - (b_p**2 * sum(w_c[c][0]**2 for c in range(3)) + v_p**2 / 2 * sum(w_c[c][1]**2 for c in range(3)))) == 0
assert sp.expand(G_D_sym[2, 2] - (b_p**2 * sum(w_c[c][3]**2 for c in range(3)) + a_p**2 * sum(w_c[c][4]**2 for c in range(3)))) == 0
assert sp.expand(G_D_sym[0, 2] - a_p * v_p / sp.sqrt(2) * sum(w_c[c][1] * w_c[c][4] for c in range(3))) == 0

# Verify exact up-type colour trace polynomial in SymPy:
S14_re, S14_im, S14_sq = sp.symbols('S14r S14i S14sq', real=True)
G_U_S = sp.Matrix([
    [y_p * S11 + u_p * S22, 0, a_p * v_p / sp.sqrt(2) * (S14_re + sp.I * S14_im)],
    [0, z_p * S33, 0],
    [a_p * v_p / sp.sqrt(2) * (S14_re - sp.I * S14_im), 0, u_p * S44],
])
cp_GU = sp.expand(G_U_S.charpoly(x_sym).as_expr()).subs({S14_im**2: S14_sq - S14_re**2, a_p**2: y_p, v_p**2: 2 * u_p})
SU_ex = y_p * S11 + u_p * (S22 + S44)
PU_ex = u_p**2 * S22 * S44 + y_p * u_p * (S11 * S44 - S14_sq)
assert sp.expand(cp_GU - sp.expand((x_sym - z_p * S33) * (x_sym**2 - SU_ex * x_sym + PU_ex))) == 0
SU_sym, PU_sym = sp.symbols('SU PU', positive=True)
yU_sol = (SU_sym - u_p * (S22 + S44)) / S11
DeltaU_sym = S11 * S44 - S14_sq
quad_U = sp.expand(S11 * (PU_ex.subs(y_p, yU_sol) - PU_sym))
assert sp.expand(quad_U - ((S11 * S22 * S44 - (S22 + S44) * DeltaU_sym) * u_p**2 + SU_sym * DeltaU_sym * u_p - S11 * PU_sym)) == 0

say('  [P] Exact colour-trace polynomial verified in SymPy:')
say('      m1^2 = y * S33')
say('      m2^2 + m3^2 = z * (S11 + S44) + u * S22 + y * S55')
say('      m2^2 * m3^2 = z^2 * S11 * S44 + y * z * S11 * S55 + z * u * S22 * S44 + y * u * Delta,   Delta = S22*S55 - |S25|^2 >= 0')
say('      Quadratic for z = b^2:  S22*S44^2 * z^2 - [ S22*S44*S_D + y*(|S25|^2*(S11+S44) - 2*S22*S44*S55) ] * z + S22*P_D - y*(S_D - y*S55)*Delta = 0')
say('      Notice: when Delta = 0 (single colour or proportional colour weights), divides by S22 to give run 1995\'s exact quadratic!')

# Check all 5 placements in Class C for the EXACT pattern!
def qset(kind, charge, c, opp=False):
    if opp:
        rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:
        rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
KQ = {('i', '1'), ('1', 'i'), ('1', '1')}
KU = {('-i', '1'), ('1', '-i'), ('1', '1')}

CONFIGS = [
    ('frame 14,23 J=1X', ('1', '4'), ('2', '3'), ('1', 'X')),
    ('frame 14,23 J=4X', ('1', '4'), ('2', '3'), ('4', 'X')),
    ('frame 14,23 J=2X', ('1', '4'), ('2', '3'), ('2', 'X')),
    ('frame 14,23 J=3X', ('1', '4'), ('2', '3'), ('3', 'X')),
    ('run1968 12,34 J=1X', ('1', '2'), ('3', '4'), ('1', 'X')),
]

def extract_terms(Rk, Ck, phi):
    """Return list of (row_p, col_q, sym_idx (0=a,1=b,2=v), complex_coeff, x_root, y_root)."""
    sym_map = {a_: 0, b_: 1, v_: 2}
    out = []
    for p, (_, vv) in enumerate(Rk):
        for q, (_, uu) in enumerate(Ck):
            for x, cv in vv.items():
                for y, cu in uu.items():
                    if inner(x, y) == -1:
                        h = neg(add(x, y))
                        if h in phi:
                            expr = sp.expand(cv * cu * eps(x, y) * sgm(eps, h) * phi[h])
                            for s_sym, s_idx in sym_map.items():
                                c_s = expr.coeff(s_sym)
                                if c_s != 0:
                                    out.append((p, q, s_idx, complex(sp.N(c_s, 30)), x, y))
    return out

CFG_C = []
for nmc, P1, P2, Jp in CONFIGS:
    n1, n2 = mirror(*P1), mirror(*P2)
    two = [(n1, 4), (n2, 4)]
    Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
    phiB = {LB0[Jp]: v_, LB0[Pa]: a_, LB0[Pb]: b_}
    ph0 = conj_field(phiB, eps)
    ECk, LMk = keep(sector_basis(two, EC), KQ), keep(sector_basis(two, LM), KU)
    t_lep = extract_terms(ECk, LMk, ph0)
    t_down, t_up = [], []
    for c in range(3):
        Qk, Dk = keep(sector_basis(two, QDc[c]), KQ), keep(sector_basis(two, DCc[c]), KU)
        t_down.append(extract_terms(Qk, Dk, ph0))
        QkU, Uk = keep(sector_basis(two, QUc[c]), KQ), keep(sector_basis(two, UCc[c]), KU)
        t_up.append(extract_terms(QkU, Uk, phiB))
    # Verify exact block structure dynamically for each placement!
    # Check nonzero (p, q) positions and symbol indices for down and up:
    def inspect_pattern(tm_list, nrows, ncols):
        slots = {}
        for p, q, si, cf, _, _ in tm_list:
            slots.setdefault((p, q), set()).add(si)
        assert all(len(v) == 1 for v in slots.values())
        slots = {k: next(iter(v)) for k, v in slots.items()}
        by_row = defaultdict(list)
        by_col = defaultdict(list)
        for (p, q), si in slots.items():
            by_row[p].append((q, si))
            by_col[q].append((p, si))
        return slots, by_row, by_col

    sl_L, br_L, bc_L = inspect_pattern(t_lep, 3, 4)
    for c in range(3):
        sl_Dc, _, _ = inspect_pattern(t_down[c], 3, 4)
        assert sl_Dc == sl_L
    # Identify r_solo (row with 1 entry), r_A, r_B (rows with 2 entries sharing c_shared):
    r_solo = [r for r in range(3) if len(br_L[r]) == 1]
    assert len(r_solo) == 1
    r_solo = r_solo[0]
    r_pair = [r for r in range(3) if r != r_solo]
    rA, rB = r_pair[0], r_pair[1]
    c_sh = [q for q in range(4) if len(bc_L[q]) == 2]
    assert len(c_sh) == 1
    c_sh = c_sh[0]
    # Note in the 2x2 block: each row rA, rB has (q_private, sym_priv) and (c_sh, sym_sh).
    # Verify which symbols appear where!
    (c_A, s_A) = [t for t in br_L[rA] if t[0] != c_sh][0]
    (c_A_sh, s_A_sh) = [t for t in br_L[rA] if t[0] == c_sh][0]
    (c_B, s_B) = [t for t in br_L[rB] if t[0] != c_sh][0]
    (c_B_sh, s_B_sh) = [t for t in br_L[rB] if t[0] == c_sh][0]
    (c_S, s_S) = br_L[r_solo][0]
    # Check up pattern too
    sl_U, br_U, bc_U = inspect_pattern(t_up[0], 3, 3)
    for c in (1, 2):
        assert inspect_pattern(t_up[c], 3, 3)[0] == sl_U
    u_solo = [r for r in range(3) if len(br_U[r]) == 1 and len(bc_U[br_U[r][0][0]]) == 1]
    assert len(u_solo) == 1
    u_solo = u_solo[0]
    u_pair = [r for r in range(3) if r != u_solo]
    uc_sh = [q for q in range(3) if len(bc_U[q]) == 2]
    assert len(uc_sh) == 1
    uc_sh = uc_sh[0]
    # Check also up row with 1 entry sharing column uc_sh
    uA, uB = (u_pair[0], u_pair[1]) if len(br_U[u_pair[0]]) == 2 else (u_pair[1], u_pair[0])
    assert len(br_U[uA]) == 2 and len(br_U[uB]) == 1 and br_U[uB][0][0] == uc_sh

    CFG_C.append(dict(
        name=nmc, t_lep=t_lep, t_down=t_down, t_up=t_up,
        d_info=dict(r_solo=r_solo, c_S=c_S, s_S=s_S, rA=rA, c_A=c_A, s_A=s_A, c_sh=c_sh, s_A_sh=s_A_sh, rB=rB, c_B=c_B, s_B=s_B, s_B_sh=s_B_sh),
        u_info=dict(u_solo=u_solo, uc_S=br_U[u_solo][0][0], us_S=br_U[u_solo][0][1], uA=uA, uc_A=[t[0] for t in br_U[uA] if t[0] != uc_sh][0], us_A=[t[1] for t in br_U[uA] if t[0] != uc_sh][0], uc_sh=uc_sh, us_A_sh=[t[1] for t in br_U[uA] if t[0] == uc_sh][0], uB=uB, us_B_sh=br_U[uB][0][1]),
    ))
    say(f'  Placement {nmc}: down 1+2 block solo=({r_solo},{c_S}) sym={s_S}; block rows=({rA},{rB}) shared col={c_sh} syms={(s_A, s_A_sh, s_B, s_B_sh)} | up solo=({u_solo}) syms={(br_U[u_solo][0][1], br_U[uA], br_U[uB])}')

# Check that for EVERY placement, s_S == 0 (a), s_A == 1 (b), s_B == 1 (b), {s_A_sh, s_B_sh} == {0 (a), 2 (v)}!
for d in CFG_C:
    di = d['d_info']
    assert di['s_S'] == 0 and di['s_A'] == 1 and di['s_B'] == 1 and {di['s_A_sh'], di['s_B_sh']} == {0, 2}
    # Normalize rA to hold (b, v) and rB to hold (b, a) just like [0, b, v/sqrt2, 0] and [b, 0, a, 0]!
    if di['s_A_sh'] == 0:
        di['rA'], di['rB'] = di['rB'], di['rA']
        di['c_A'], di['c_B'] = di['c_B'], di['c_A']
        di['s_A_sh'], di['s_B_sh'] = di['s_B_sh'], di['s_A_sh']
    assert di['s_A_sh'] == 2 and di['s_B_sh'] == 0
    ui = d['u_info']
    assert ui['us_S'] == 1 and ui['us_A'] == 2 and ui['us_A_sh'] == 0 and ui['us_B_sh'] == 2
say('  [P] ALL 5 placements have IDENTICAL algebraic block structure up to row/col permutation!')

# --- Define the E1 growth weight variants (no free parameters)
def build_weight_funcs(X):
    """Return list of (name, w_func(L_root, R_root, ten_root, five_root)) using X's E1 values."""
    kp = {r: float(X['kp'][r]) for r in R}
    km = {r: float(X['km'][r]) for r in R}
    mu2 = {r: float(X['mu2'][r]) for r in R}
    ys = {r: float(X['ysym'][r]) for r in R}
    ey = {r: float(mp.exp(X['ysym'][r])) for r in R}
    e2y = {r: float(mp.exp(2 * X['ysym'][r])) for r in R}

    SINGLE = [
        ('kp', lambda r: kp[r]),
        ('abs_kp', lambda r: abs(kp[r])),
        ('km', lambda r: km[r]),
        ('exp_y', lambda r: ey[r]),
        ('exp_2y', lambda r: e2y[r]),
        ('y_sym', lambda r: ys[r]),
        ('mu2', lambda r: mu2[r]),
    ]
    VARS = []
    for nmq, fn in SINGLE:
        VARS.append((f'{nmq}(left)', lambda L, Rr, t, f, fn=fn: fn(L)))
        VARS.append((f'{nmq}(right)', lambda L, Rr, t, f, fn=fn: fn(Rr)))
        VARS.append((f'{nmq}(ten)', lambda L, Rr, t, f, fn=fn: fn(t)))
        VARS.append((f'{nmq}(five)', lambda L, Rr, t, f, fn=fn: fn(f)))
    VARS += [
        ('kp_L*kp_R', lambda L, Rr, t, f: kp[L] * kp[Rr]),
        ('kp_L-kp_R', lambda L, Rr, t, f: kp[L] - kp[Rr]),
        ('kp_L*km_R+km_L*kp_R', lambda L, Rr, t, f: kp[L] * km[Rr] + km[L] * kp[Rr]),
        ('kp_L*km_R-km_L*kp_R', lambda L, Rr, t, f: kp[L] * km[Rr] - km[L] * kp[Rr]),
        ('exp(y_L+y_R)', lambda L, Rr, t, f: ey[L] * ey[Rr]),
        ('exp(y_L-y_R)', lambda L, Rr, t, f: ey[L] / ey[Rr]),
        ('y_L-y_R', lambda L, Rr, t, f: ys[L] - ys[Rr]),
        ('mu2_L*mu2_R', lambda L, Rr, t, f: mu2[L] * mu2[Rr]),
        ('mu2_L-mu2_R', lambda L, Rr, t, f: mu2[L] - mu2[Rr]),
    ]
    return VARS

def eval_3matrices(tm_list, nrows, ncols, W, is_lepton):
    """Return [Ma, Mb, Mv] each (nrows, ncols) complex array."""
    mats = [np.zeros((nrows, ncols), dtype=complex) for _ in range(3)]
    for p, q, si, cf, x, y in tm_list:
        L, Rr = (y, x) if is_lepton else (x, y)
        mats[si][p, q] += cf * W(L, Rr, x, y)
    return mats

def solve_classC_down_exact(G_mats, di, target_m, tol=1e-12):
    """Exact algebraic solver for (a^2, b^2, v^2/2) giving eigenvalues target_m^2 of sum_c M_c M_c^+!
    Here G_mats is a list of M_c = [Ma, Mb, Mv] (1 matrix for lepton, 3 for colour trace).
    Returns list of real positive tuples (a, b, v)."""
    r_solo, c_S = di['r_solo'], di['c_S']
    rA, c_A, c_sh = di['rA'], di['c_A'], di['c_sh']
    rB, c_B = di['rB'], di['c_B']
    # Extract weights from M_c (recall entry [rA, c_sh] has factor v/sqrt(2), so v^2/2 = u multiplies 2*|entry|^2!)
    S11 = sum(abs(M[1][rA, c_A])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][rA, c_sh])**2 for M in G_mats)
    S33 = sum(abs(M[0][r_solo, c_S])**2 for M in G_mats)
    S44 = sum(abs(M[1][rB, c_B])**2 for M in G_mats)
    S55 = sum(abs(M[0][rB, c_sh])**2 for M in G_mats)
    S25 = sum(np.sqrt(2.0) * M[2][rA, c_sh] * np.conj(M[0][rB, c_sh]) for M in G_mats)
    # Check pattern kept (all other entries zero, S11..S55 > 0)
    if min(S11, S22, S33, S44, S55) < 1e-18:
        return None  # signal degenerate/broken pattern -> use numerical solver
    S25sq = abs(S25)**2
    Delta = S22 * S55 - S25sq
    # Also check off-pattern zeros
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SD = others[0] + others[1]
        PD = others[0] * others[1]
        y = m1_sq / S33
        if y < -1e-15:
            continue
        y = max(0.0, y)
        # Quadratic: A_q z^2 + B_q z + C_q = 0
        A_q = S22 * (S44**2)
        B_q = -(S22 * S44 * SD + y * (S25sq * (S11 + S44) - 2.0 * S22 * S44 * S55))
        C_q = S22 * PD - y * (SD - y * S55) * Delta
        disc = B_q**2 - 4.0 * A_q * C_q
        if disc < -1e-14 * (B_q**2 + abs(A_q * C_q) + 1e-30):
            continue
        sqd = math.sqrt(max(0.0, disc))
        z_cands = [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]
        for z in z_cands:
            if z < -1e-14 * max(1.0, SD / S44):
                continue
            z = max(0.0, z)
            u = (SD - z * (S11 + S44) - y * S55) / S22
            if u < -1e-14 * max(1.0, SD / S22):
                continue
            u = max(0.0, u)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            # Verify eigenvalues of sum_c M_c M_c^+ match target_m!
            G_chk = np.zeros((3, 3), dtype=complex)
            for M in G_mats:
                Mc = a * M[0] + b * M[1] + v * M[2]
                G_chk += Mc @ Mc.conj().T
            ev_chk = np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_chk).real)))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-6, atol=1e-9):
                if not any(np.allclose((a, b, v), s, rtol=1e-5, atol=1e-8) for s in sols):
                    sols.append((a, b, v))
    return sols

def solve_classC_up_exact(G_mats, ui, target_m):
    """Exact algebraic solver for (a^2, b^2, v^2/2) on up-type colour trace sum_c U_c U_c^+."""
    u_solo, uc_S = ui['u_solo'], ui['uc_S']
    uA, uc_A, uc_sh = ui['uA'], ui['uc_A'], ui['uc_sh']
    uB = ui['uB']
    S11 = sum(abs(M[0][uA, uc_sh])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][uA, uc_A])**2 for M in G_mats)
    S33 = sum(abs(M[1][u_solo, uc_S])**2 for M in G_mats)
    S44 = sum(2.0 * abs(M[2][uB, uc_sh])**2 for M in G_mats)
    S14 = sum(np.sqrt(2.0) * M[0][uA, uc_sh] * np.conj(M[2][uB, uc_sh]) for M in G_mats)
    if min(S11, S22, S33, S44) < 1e-18:
        return None
    S14sq = abs(S14)**2
    DeltaU = S11 * S44 - S14sq
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SU = others[0] + others[1]
        PU = others[0] * others[1]
        z = m1_sq / S33
        if z < -1e-15:
            continue
        z = max(0.0, z)
        A_q = S11 * S22 * S44 - (S22 + S44) * DeltaU
        B_q = SU * DeltaU
        C_q = -S11 * PU
        if abs(A_q) < 1e-18 * (abs(B_q) + abs(C_q) + 1.0):
            u_cands = [-C_q / B_q] if abs(B_q) > 1e-30 else []
        else:
            disc = B_q**2 - 4.0 * A_q * C_q
            if disc < -1e-14 * (B_q**2 + abs(A_q * C_q) + 1e-30):
                continue
            sqd = math.sqrt(max(0.0, disc))
            u_cands = [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]
        for u in u_cands:
            if u < -1e-14 * max(1.0, SU / max(S22, S44)):
                continue
            u = max(0.0, u)
            y = (SU - u * (S22 + S44)) / S11
            if y < -1e-14 * max(1.0, SU / S11):
                continue
            y = max(0.0, y)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            G_chk = np.zeros((3, 3), dtype=complex)
            for M in G_mats:
                Mc = a * M[0] + b * M[1] + v * M[2]
                G_chk += Mc @ Mc.conj().T
            ev_chk = np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_chk).real)))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-6, atol=1e-9):
                if not any(np.allclose((a, b, v), s, rtol=1e-5, atol=1e-8) for s in sols):
                    sols.append((a, b, v))
    return sols

rng = np.random.default_rng(2003)
def trace_svs(G_mats, p):
    G_tot = np.zeros((G_mats[0][0].shape[0], G_mats[0][0].shape[0]), dtype=complex)
    for M_list in G_mats:
        M = sum(p[k] * M_list[k] for k in range(len(p)))
        G_tot += M @ M.conj().T
    return np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_tot).real)))

def solve_amounts_num(G_mats, target, nstart=24):
    lt = np.log(target)
    npar = len(G_mats[0])
    sols = []
    def res(p):
        s = trace_svs(G_mats, np.exp(p))
        if s[0] <= 1e-15:
            return np.full(len(target), 50.0)
        return np.log(s) - lt
    for _ in range(nstart):
        p0 = rng.uniform(lt[0] - 5, lt[-1] + 5, size=npar)
        try:
            r = least_squares(res, p0, xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=300)
        except Exception:
            continue
        if r.cost < 1e-16:
            cand = np.exp(r.x)
            if not any(np.allclose(cand, s, rtol=1e-4, atol=1e-8) for s in sols):
                sols.append(cand)
    return sols

def fac(x, y):
    return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else float('inf')

def judge(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [pred[i] / meas[i] for i in range(3)]
    w1 = fac(pred[0] / pred[1], meas[0] / meas[1]) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = fac(pred[1] / pred[2], meas[1] / meas[2]) if pred[1] > 0 and pred[2] > 0 else float('inf')
    worst_abs = max(fac(pred[i], meas[i]) for i in range(3))
    ok = all(fac(pred[i], meas[i]) <= tol_across for i in range(3)) and w1 <= tol_within and w2 <= tol_within
    return ok, f, (w1, w2), worst_abs

# --- 2B. Run Class C colour trace across all storeys (12, 13, 14, 18, 25, 38) and orders (c, lit, bip)
say('\n--- 2B. Class C (tick labels): structural checks & run 1987 test across storeys and orders ---')
classC_stats = Counter()
classC_zero_vns = Counter()
classC_broken_vns = Counter()
classC_passes_trace = []
classC_passes_mean = []
classC_passes_up_trace = []
classC_near_within = []  # within-kind ratios <= 1.3 (even if overall scale differs)
classC_delta_nonzero = 0
classC_total = 0
PTS_RAND = [(3.0, 5.0, 7.0), (0.37, 2.9, 11.3), (41.0, 0.6, 1.7)]

for n in NS:
    for ord_name in ('c', 'lit', 'bip'):
        X = DATA[(n, ord_name)]
        VARS = build_weight_funcs(X)
        for vn, W in VARS:
            for d in CFG_C:
                classC_total += 1
                ML_mats = eval_3matrices(d['t_lep'], 3, 4, W, is_lepton=True)
                MD_mats = [eval_3matrices(d['t_down'][c], 3, 4, W, is_lepton=False) for c in range(3)]
                MU_mats = [eval_3matrices(d['t_up'][c], 3, 3, W, is_lepton=False) for c in range(3)]
                # Structural properties at PTS_RAND
                sl = [trace_svs([ML_mats], p) for p in PTS_RAND]
                sd = [trace_svs(MD_mats, p) for p in PTS_RAND]
                su = [trace_svs(MU_mats, p) for p in PTS_RAND]
                zl = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sl)
                zd = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sd)
                zu = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in su)
                eq = all(np.allclose(a, b, rtol=1e-7, atol=1e-11) for a, b in zip(sl, sd))
                rat = [a[i] / b[i] for a, b in zip(sl, sd) for i in range(3) if b[i] > 1e-11]
                prop = (not zd) and len(rat) == 9 and np.allclose(rat, rat[0], rtol=1e-7)
                if eq: classC_stats['lepton = down'] += 1
                if prop: classC_stats['lepton = c*down'] += 1
                if zl: classC_stats['zero_lep'] += 1; classC_zero_vns[vn] += 1
                if zd: classC_stats['zero_down'] += 1
                if zu: classC_stats['zero_up'] += 1

                # Check pattern & Cauchy-Schwarz Delta
                di = d['d_info']
                S22 = sum(2.0 * abs(M[2][di['rA'], di['c_sh']])**2 for M in MD_mats)
                S55 = sum(abs(M[0][di['rB'], di['c_sh']])**2 for M in MD_mats)
                S25 = sum(math.sqrt(2.0) * M[2][di['rA'], di['c_sh']] * np.conj(M[0][di['rB'], di['c_sh']]) for M in MD_mats)
                if S22 * S55 > 1e-18 and (S22 * S55 - abs(S25)**2) / (S22 * S55) > 1e-9:
                    classC_delta_nonzero += 1

                if not zd and not zl:
                    sols = solve_classC_down_exact(MD_mats, di, DN_MEAS)
                    if sols is None:
                        classC_stats['pattern_broken_down'] += 1
                        classC_broken_vns[vn] += 1
                        sols = solve_amounts_num(MD_mats, DN_MEAS, nstart=20)
                    if not sols:
                        classC_stats['no_sol_down'] += 1
                    else:
                        best_w = None
                        for s in sols:
                            pred_tr = trace_svs([ML_mats], s)
                            if pred_tr[0] <= 1e-15:
                                continue
                            j_tr = judge(pred_tr, LP_MEAS)
                            pred_mn = pred_tr * math.sqrt(3.0) # colour-mean (1/3) sum_c => amounts scale sqrt(3)
                            j_mn = judge(pred_mn, LP_MEAS)
                            if j_tr[0]:
                                classC_passes_trace.append((f'E{n}', ord_name, vn, d['name'], [float(z) for z in j_tr[1]], [float(z) for z in j_tr[2]]))
                            if j_mn[0]:
                                classC_passes_mean.append((f'E{n}', ord_name, vn, d['name'], [float(z) for z in j_mn[1]], [float(z) for z in j_mn[2]]))
                            key_w = float(max(j_tr[2]))
                            if best_w is None or key_w < best_w[0]:
                                best_w = (key_w, j_tr, j_mn, s)
                        if best_w is not None and best_w[0] <= 1.3:
                            classC_near_within.append((f'E{n}', ord_name, vn, d['name'], float(best_w[0]), [round(float(z), 3) for z in best_w[1][1]], [round(float(z), 3) for z in best_w[2][1]], [round(float(z), 3) for z in best_w[1][2]]))

                if not zu and not zd:
                    sols_u = solve_classC_up_exact(MU_mats, d['u_info'], UP_MEAS)
                    if sols_u is None:
                        sols_u = solve_amounts_num(MU_mats, UP_MEAS, nstart=16)
                    for s in sols_u:
                        pred_d = trace_svs(MD_mats, s)
                        if pred_d[0] > 1e-15:
                            j_u = judge(pred_d, DN_MEAS)
                            if j_u[0]:
                                classC_passes_up_trace.append((f'E{n}', ord_name, vn, d['name'], j_u[1], j_u[2]))

say(f'  Class C total (storeys x orders x variants x placements): {classC_total}')
say(f'  Class C structural counts: {dict(classC_stats)} ; zero_lep by variant: {dict(classC_zero_vns)} ; pattern_broken by variant: {dict(classC_broken_vns)} ; Delta > 0: {classC_delta_nonzero} of {classC_total}')
say(f'  Class C PASSES (trace sum_c M_c M_c^+): {len(classC_passes_trace)} of {classC_total}')
for p in classC_passes_trace: say('    TRACE PASS:', p[0], p[1], p[2], p[3], [round(z, 4) for z in p[4]], [round(z, 4) for z in p[5]])
say(f'  Class C PASSES (colour mean (1/3) sum_c M_c M_c^+): {len(classC_passes_mean)} of {classC_total}')
for p in classC_passes_mean: say('    MEAN PASS:', p[0], p[1], p[2], p[3], [round(z, 4) for z in p[4]], [round(z, 4) for z in p[5]])
say(f'  Class C PASSES (tied up -> down trace): {len(classC_passes_up_trace)} of {classC_total}')
say(f'  Class C within-kind ratios <= 1.3 (any scale): {len(classC_near_within)}')
for p in sorted(classC_near_within, key=lambda t: t[4]): say('    WITHIN<=1.3:', p[0], p[1], p[2], p[3], round(p[4], 4), p[5], p[6], p[7])

# Inspect details for key cases: E12 c km(left) run1968 12,34 J=1X, plus E13..E38 c km(left), and E12 lit kp_L*kp_R, E12 bip y_sym(ten)
say('\n  --- Detailed weights & amounts on key Class C cases ---')
for n_d, ord_d, vn_d, cfg_d in [
    (12, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (13, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (14, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (18, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (25, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (38, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (12, 'lit', 'kp_L*kp_R', 'frame 14,23 J=1X'),
    (12, 'bip', 'y_sym(ten)', 'frame 14,23 J=1X'),
]:
    Wd = dict(build_weight_funcs(DATA[(n_d, ord_d)]))[vn_d]
    dd = [c for c in CFG_C if c['name'] == cfg_d][0]
    di = dd['d_info']
    ML_m = eval_3matrices(dd['t_lep'], 3, 4, Wd, is_lepton=True)
    MD_m = [eval_3matrices(dd['t_down'][c], 3, 4, Wd, is_lepton=False) for c in range(3)]
    x_lep = [
        float(abs(ML_m[1][di['rA'], di['c_A']])**2),
        float(2.0 * abs(ML_m[2][di['rA'], di['c_sh']])**2),
        float(abs(ML_m[0][di['r_solo'], di['c_S']])**2),
        float(abs(ML_m[1][di['rB'], di['c_B']])**2),
        float(abs(ML_m[0][di['rB'], di['c_sh']])**2),
    ]
    S_dn = [
        float(sum(abs(M[1][di['rA'], di['c_A']])**2 for M in MD_m)),
        float(sum(2.0 * abs(M[2][di['rA'], di['c_sh']])**2 for M in MD_m)),
        float(sum(abs(M[0][di['r_solo'], di['c_S']])**2 for M in MD_m)),
        float(sum(abs(M[1][di['rB'], di['c_B']])**2 for M in MD_m)),
        float(sum(abs(M[0][di['rB'], di['c_sh']])**2 for M in MD_m)),
    ]
    S25v = sum(math.sqrt(2.0) * M[2][di['rA'], di['c_sh']] * np.conj(M[0][di['rB'], di['c_sh']]) for M in MD_m)
    Delta_v = float(S_dn[1] * S_dn[4] - abs(S25v)**2)
    sols_d = solve_classC_down_exact(MD_m, di, DN_MEAS)
    msg_s = 'no sol' if not sols_d else f'n_sol={len(sols_d)}, sols_abv={[[round(float(z), 2) for z in s] for s in sols_d]}, mean_pred/meas={[[round(float(z), 4) for z in judge(trace_svs([ML_m], s)*math.sqrt(3.0), LP_MEAS)[1]] for s in sols_d]}'
    say(f'    E{n_d:2d} {ord_d:3s} {vn_d:11s} ({cfg_d}): x_lep^2={[round(z, 5) for z in x_lep]} ; S_dn={[round(z, 5) for z in S_dn]} ; Delta/(S22*S55)={Delta_v/(S_dn[1]*S_dn[4]):.4f} ; {msg_s}')

# Cross-check exact solver vs least_squares on E12 c first 10 variants
chk_ok = 0
for vn, W in build_weight_funcs(DATA[(12, 'c')])[:10]:
    d = CFG_C[0]
    MD_mats = [eval_3matrices(d['t_down'][c], 3, 4, W, is_lepton=False) for c in range(3)]
    sols_ex = solve_classC_down_exact(MD_mats, d['d_info'], DN_MEAS)
    sols_num = solve_amounts_num(MD_mats, DN_MEAS, nstart=20)
    if sols_ex is not None:
        for s in sols_num:
            assert any(np.allclose(s, sx, rtol=1e-4) for sx in sols_ex), (vn, s, sols_ex)
        chk_ok += 1
say(f'  Exact quadratic solver cross-checked against 20-start least_squares on {chk_ok} variants (0 discrepancies).')

# --- 2C. Older labels (4x4 and 3x3 copy subtables), colour trace sum_c M_c M_c^+
say('\n--- 2C. Older labels (4x4 and 3x3 copy tables): colour trace sum_c M_c M_c^+ ---')
Eo_4 = sorted(Lo_old['e'], key=lambda r: old[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: old[r].generation)
Do_4 = [sorted([r for r in Lo_old['d'] if colw(old[r]) == c], key=lambda r: old[r].generation) for c in dcols_old]
DCo_4 = []
for dl in Do_4:
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in Ro_old['d'] if old[b].generation == g and any(neg(add(a, b)) in INDEX for a in dl)]
        assert len(cand) == 1
        out.append(cand[0])
    DCo_4.append(out)
HJ_old = sorted({neg(add(a, b)) for a in Eo_4 for b in ECo_4 if neg(add(a, b)) in INDEX})
H_IDX = {h: idx for idx, h in enumerate(HJ_old)}
assert len(HJ_old) == 6

# Verify all 3 colours of D have same HJ_old and extract coefficients for 6 basis matrices
def old_6mats(rows, cols, W_fn):
    mats = [np.zeros((len(rows), len(cols)), dtype=complex) for _ in range(6)]
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                h = neg(add(a, b))
                if h in H_IDX:
                    mats[H_IDX[h]][i, j] += float(eps(a, b) * sgm(eps, h)) * W_fn(a, b)
    return mats

def old_weight_funcs(getX):
    """Build 23 weight functions for older labels: W(a, b) where getX(r) returns X for root's copy."""
    def qval(r, key):
        X = getX(r)
        if key == 'kp': return float(X['kp'][r])
        if key == 'kp_sym': return float(X['kp_sym'][r])
        if key == 'km': return float(X['km'][r])
        if key == 'exp_y': return float(mp.exp(X['ysym'][r]))
        if key == 'exp_2y': return float(mp.exp(2 * X['ysym'][r]))
        if key == 'y_sym': return float(X['ysym'][r])
        if key == 'mu2': return float(X['mu2'][r])
    VARS = []
    for nm in ('kp', 'kp_sym', 'km', 'exp_y', 'exp_2y', 'y_sym', 'mu2'):
        VARS.append((f'{nm}(left)', lambda a, b, nm=nm: qval(a, nm)))
        VARS.append((f'{nm}(right)', lambda a, b, nm=nm: qval(b, nm)))
    VARS += [
        ('kp_L*kp_R', lambda a, b: qval(a, 'kp') * qval(b, 'kp')),
        ('kp_L-kp_R', lambda a, b: qval(a, 'kp') - qval(b, 'kp')),
        ('kp_sym_L-kp_sym_R', lambda a, b: qval(a, 'kp_sym') - qval(b, 'kp_sym')),
        ('kp_L*km_R+km_L*kp_R', lambda a, b: qval(a, 'kp') * qval(b, 'km') + qval(a, 'km') * qval(b, 'kp')),
        ('kp_L*km_R-km_L*kp_R', lambda a, b: qval(a, 'kp') * qval(b, 'km') - qval(a, 'km') * qval(b, 'kp')),
        ('exp(y_L+y_R)', lambda a, b: qval(a, 'exp_y') * qval(b, 'exp_y')),
        ('exp(y_L-y_R)', lambda a, b: qval(a, 'exp_y') / qval(b, 'exp_y')),
        ('y_L-y_R', lambda a, b: qval(a, 'y_sym') - qval(b, 'y_sym')),
        ('mu2_L*mu2_R', lambda a, b: qval(a, 'mu2') * qval(b, 'mu2')),
        ('mu2_L-mu2_R', lambda a, b: qval(a, 'mu2') - qval(b, 'mu2')),
    ]
    return VARS

# Check rank of 4x4 (equal pairs?) and 3x3 (zero mass?) for older labels, then run 1987 test on rank-3 cases
OPTS4 = [rng.uniform(0.3, 8.0, size=6) for _ in range(2)]
OPTS3 = [rng.uniform(0.3, 8.0, size=3) for _ in range(2)]
old_rank_stats = Counter()
old_passes_trace = []
old_passes_mean = []
old_near_within = []

configs_old = [(f'E{n}', lambda r, n=n, o=o: DATA[(n, o)], o) for n in (12, 13, 14, 38) for o in ('c', 'lit', 'bip')]
configs_old += [('mirror', lambda r, o=o: DATA[(MIR[old[r].generation], o)], o) for o in ('c', 'lit', 'bip')]
BASE_ML4 = old_6mats(Eo_4, ECo_4, lambda a, b: 1.0)

old_zero_reasons = Counter()
for tag, getX, ord_name in configs_old:
    # Deduplicate kp vs kp_sym at fixed storey
    is_mirror = (tag == 'mirror')
    VARS_O = old_weight_funcs(getX)
    for vn, W_fn in VARS_O:
        if not is_mirror and 'kp_sym' in vn:
            continue
        ML4 = old_6mats(Eo_4, ECo_4, W_fn)
        MD4 = [old_6mats(Do_4[c], DCo_4[c], W_fn) for c in range(3)]
        # 4x4 equal pairs check
        sl4 = [trace_svs([ML4], p) for p in OPTS4]
        sd4 = [trace_svs(MD4, p) for p in OPTS4]
        eq_pair_L = all(abs(s[0] - s[1]) < 1e-8 and abs(s[2] - s[3]) < 1e-8 for s in sl4)
        eq_pair_D = all(abs(s[0] - s[1]) < 1e-8 and abs(s[2] - s[3]) < 1e-8 for s in sd4)
        if eq_pair_L: old_rank_stats['4x4_eq_pair_L'] += 1
        if eq_pair_D: old_rank_stats['4x4_eq_pair_D'] += 1

        # 3x3 subtables
        for tr in itertools.combinations(range(4), 3):
            idx = list(tr)
            # Active h from BASE table (always 3 joining roots for 3 copies)
            active_h = [k for k in range(6) if np.any(np.abs(BASE_ML4[k][np.ix_(idx, idx)]) > 1e-15)]
            assert len(active_h) == 3
            ML3 = [ML4[k][np.ix_(idx, idx)] for k in active_h]
            MD3 = [[MD4[c][k][np.ix_(idx, idx)] for k in active_h] for c in range(3)]
            sl3 = [trace_svs([ML3], p) for p in OPTS3]
            sd3 = [trace_svs(MD3, p) for p in OPTS3]
            zL3 = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sl3)
            zD3 = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sd3)
            if zL3 and not zD3: old_rank_stats['3x3_zeroL_nonzeroD'] += 1
            elif zL3 and zD3:
                old_rank_stats['3x3_zeroL_zeroD'] += 1
                old_zero_reasons[vn] += 1
            elif not zL3 and not zD3: old_rank_stats['3x3_both_rank3'] += 1
            if zL3 or zD3:
                continue
            # Run 1987 test on 3x3 rank-3 subtable
            sols = solve_amounts_num(MD3, DN_MEAS, nstart=16)
            best_w = None
            for s in sols:
                pred_tr = trace_svs([ML3], s)
                if pred_tr[0] <= 1e-15:
                    continue
                j_tr = judge(pred_tr, LP_MEAS)
                pred_mn = pred_tr * math.sqrt(3.0)
                j_mn = judge(pred_mn, LP_MEAS)
                if j_tr[0]:
                    old_passes_trace.append((tag, ord_name, vn, tuple(i+1 for i in tr), j_tr[1], j_tr[2]))
                if j_mn[0]:
                    old_passes_mean.append((tag, ord_name, vn, tuple(i+1 for i in tr), j_mn[1], j_mn[2]))
                key_w = max(j_tr[2])
                if best_w is None or key_w < best_w[0]:
                    best_w = (key_w, j_tr, j_mn)
            if best_w is not None and best_w[0] <= 1.3:
                old_near_within.append((tag, ord_name, vn, tuple(i+1 for i in tr), best_w[0], [round(z, 3) for z in best_w[1][1]], [round(z, 3) for z in best_w[2][1]], [round(z, 3) for z in best_w[1][2]]))

say(f'  Older labels rank/pair summary: {dict(old_rank_stats)}')
say(f'  Older 3x3 zeroL_zeroD breakdown: {dict(old_zero_reasons)}')
say(f'  Older 3x3 PASSES (trace): {len(old_passes_trace)} ; (mean): {len(old_passes_mean)}')
for p in old_passes_trace[:10]: say('    OLD TRACE PASS:', p)
for p in old_passes_mean[:10]: say('    OLD MEAN PASS:', p)
say(f'  Older 3x3 within-kind ratios <= 1.3: {len(old_near_within)}')
for p in sorted(old_near_within, key=lambda t: t[4])[:10]: say('    OLD WITHIN<=1.3:', p)

OUT['E2'] = dict(
    classC_total=classC_total,
    classC_stats=dict(classC_stats),
    classC_delta_nonzero=classC_delta_nonzero,
    classC_passes_trace=classC_passes_trace,
    classC_passes_mean=classC_passes_mean,
    classC_passes_up_trace=classC_passes_up_trace,
    classC_near_within=classC_near_within,
    old_rank_stats=dict(old_rank_stats),
    old_zero_reasons={str(k): v for k, v in old_zero_reasons.items()},
    old_passes_trace=[[str(x) if isinstance(x, tuple) else x for x in p] for p in old_passes_trace],
    old_passes_mean=[[str(x) if isinstance(x, tuple) else x for x in p] for p in old_passes_mean],
    old_near_within=old_near_within,
)

say(f'\nTotal elapsed: {time.time() - T0:.1f}s')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
