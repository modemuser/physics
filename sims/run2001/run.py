"""Run 2001: Lead C — Each generation at its own mirror (C1, C2, C3, C4).

Exact arithmetic: integer matrices, Q(lambda_n) modulo the Salem factor (run 1998's Field),
Q(kappa) modulo E38's pocket quartic, sympy Rationals, Fraction.
mpmath (70 dps) for display and pre-screens only; exact algebraic tests in integers / Q(lambda_n) / Q(kappa).
src/python/physics/ strictly read-only.

PYTHONPATH=. .venv/bin/python sims/run2001/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np, sympy as sp, mpmath as mp

import physics.spacetime as ST, physics.tick as Tk, physics.labels as Lb, physics.frame as Fm
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg, labels_p, act

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
x = sp.symbols('x')
R = list(ROOTS)
STD = list(Tk.STANDARD_ORDER)
C8 = np.array(CARTAN.tolist(), dtype=object)
C8_sp = sp.Matrix(CARTAN.tolist())
R8_sp = [sp.Matrix(8, 1, list(r)) for r in R]

LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a)
    print(s, flush=True)
    LOG.append(s)

def nf(v, d=8):
    return mp.nstr(v, d)

def sto(r):
    return max(i + 1 for i in range(8) if r[i] != 0)

# ------------------------------------------------------------------ Labels (both systems)
old = {r: Lb.old_label(r) for r in R}
tk = {r: Lb.tick_frame_label(r) for r in R}
matter = Lb.matter_roots()
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    l = tk[r].generation
    if l is None: return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
def pn(p): return ''.join(PN[i] for i in sorted(p)) if p else '-'

BYOLD = defaultdict(dict)
for r in matter:
    l = old[r]
    if l.generation > 0:
        BYOLD[(l.kind, str(l.colour), str(l.T3))][l.generation] = r
assert len(BYOLD) == 16

# Sort key for the 16 states in older labels
KIND_ORD = {'nu': 0, 'e': 1, 'u': 2, 'd': 3, 'nu^c': 4, 'e^c': 5, 'u^c': 6, 'd^c': 7}
OLD_KEYS = sorted(BYOLD.keys(), key=lambda k: (KIND_ORD[k[0]], k[1], k[2]))

# ------------------------------------------------------------------ Exact machinery from run 1998 & run 1997
def storey_basis(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n))
    L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8): Bm[i, i] = 1
    for j in range(k):
        for i in range(n): Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == C8_sp and G[:8, 8:].is_zero_matrix and G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1); e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * C)) * Bm).tolist(), dtype=object)
    def word(order):
        M = np.array(sp.eye(n).tolist(), dtype=object)
        for i in order:
            M = Sx[9 if i == 0 else i].dot(M)
        return M
    def word_cartan(order):
        M = sp.eye(n)
        for i in order:
            idx = (9 if i == 0 else i) - 1
            R_ = sp.eye(n); R_[idx, :] = R_[idx, :] - C[idx, :]
            M = R_ * M
        return M
    return dict(n=n, k=k, C=C, Bm=Bm, Bi=Bi, G=np.array(G.tolist(), dtype=object), G_sp=G, word=word, word_cartan=word_cartan)

def orders(n):
    up = list(range(10, n + 1))
    return {
        'c': STD + up,
        'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
    }

class Field:
    """Q[x]/(S(x)) arithmetic with integer vectors (from run 1998)."""
    def __init__(self, S):
        self.S = S; self.d = len(S) - 1; assert S[-1] == 1 and S[0] == 1
        inv = self.red([-c for c in S[1:]])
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
    def sig(self, p):
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d): out[j] += c * self.ipw[i][j]
        return out

def ev(p, lam):
    return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def coxeter_poly_known(n):
    # (x-1) * charpoly(c_n) = x^(n+1) - x^(n-1) - x^(n-2) + x^3 + x^2 - 1 (CRY-1753 / run 1998)
    expr = x**(n + 1) - x**(n - 1) - x**(n - 2) + x**3 + x**2 - 1
    q, rem = sp.div(sp.Poly(expr, x), sp.Poly(x - 1, x))
    assert rem.is_zero
    return q

def analyse(n, T, G):
    # Compute exact charpoly via sympy for n <= 25; for n == 38 verify against known Coxeter poly by direct Cayley-Hamilton / trace or direct charpoly
    t0 = time.time()
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
    assert P == coxeter_poly_known(n)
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
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x)
    Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    assert [int(sum(A[m][i, i] for i in range(n))) for m in range(d)] == Dc
    lam = mp.findroot(lambda z: ev(S, z), max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20), tol=mp.mpf(10)**(-60))
    return dict(cycl=[(str(f.as_expr()), e) for f, e in cyc], cyc_fac=cyc, P=P, Cy=Cy, Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam, elapsed=time.time() - t0)

def compute_salem_data(n, name, order, st):
    G = st['G']; T = st['word'](order)
    assert (T.T.dot(G).dot(T) == G).all()
    an = analyse(n, T, G)
    F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
    mu_ = 1 / lam
    Dp, Dm = ev(D, lam), ev(D, mu_)
    def Ncol(z, j): return [ev([int(A[m][i, j]) for m in range(d)], z) for i in range(n)]
    cp, cm = Ncol(lam, 8), Ncol(mu_, 8)
    up = [v / cp[8] for v in cp]
    um = [v / cm[8] for v in cm]
    Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n) if G[i, j] != 0)
    upum = Gf(up, um)
    # Exact <u+, u-> in Q(lam): note cp[8] = sum_m A[m][8,8] lam^m, and <cp, cm> = sum_ij G_ij cp_i cm_j
    # We keep num[r] / D for k+, snum[r] / sD for k-, and q[r] / D for mu^2 / 2
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    num = {r: [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)] for r in R}
    snum = {r: F.sig(num[r]) for r in R}
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object); Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    sD = F.sig(D)
    kp = {r: ev(num[r], lam) / Dp for r in R}
    km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    idn = max(abs(mu2[r] - 2 * kp[r] * km[r] * upum) for r in R)
    assert idn < mp.mpf(10)**(-55)
    assert all(F.mul(q[r], sD) == F.mul(F.sig(q[r]), D) for r in R)
    return dict(n=n, name=name, order=order, T=T, G=G, st=st, F=F, A=A, D=D, sD=sD, lam=lam, d=d,
                up=up, um=um, upum=upum, Dp=Dp, Dm=Dm, num=num, snum=snum, q=q, kp=kp, km=km, mu2=mu2, y=y,
                cycl=an['cycl'], Cy=an['Cy'], Sp=an['Sp'], P=an['P'])

def exact_turns(X, a, b):
    """2*(y_a - y_b)/ln(lam) as exact integer t if num_a sig(num_b) = +- lam^t sig(num_a) num_b."""
    F = X['F']; lam = X['lam']
    t = 2 * (X['y'][a] - X['y'][b]) / mp.log(lam)
    ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30): return None
    lhs = F.mul(X['num'][a], X['snum'][b])
    rhs = F.mul(F.lampow(ti), F.mul(X['snum'][a], X['num'][b]))
    if lhs == rhs or lhs == [-v for v in rhs]: return ti
    return None

def exact_sum_turns(X, a, b):
    """2*(y_a + y_b)/ln(lam) as exact integer t if kp_a kp_b = +- lam^t km_a km_b, i.e. num_a num_b sD^2 = +- lam^t snum_a snum_b D^2."""
    F = X['F']; lam = X['lam']
    t = 2 * (X['y'][a] + X['y'][b]) / mp.log(lam)
    ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30): return None
    D2 = F.mul(X['D'], X['D']); sD2 = F.mul(X['sD'], X['sD'])
    lhs = F.mul(F.mul(X['num'][a], X['num'][b]), sD2)
    rhs = F.mul(F.lampow(ti), F.mul(F.mul(X['snum'][a], X['snum'][b]), D2))
    if lhs == rhs or lhs == [-v for v in rhs]: return ti
    return None

def exact_poly_div(n, a_num, b_den, F):
    """Exact polynomial p in Q(lam) representing a_num/b_den via sympy Poly inversion."""
    Sp = sp.Poly(list(reversed(F.S)), x)
    pa = sp.Poly(list(reversed(a_num)), x)
    pb = sp.Poly(list(reversed(b_den)), x)
    inv_b = sp.invert(pb, Sp, domain='QQ')
    res = (pa * inv_b) % Sp
    return res

# ------------------------------------------------------------------ Precompute storeys
say('Run 2001: Lead C — Each generation at its own mirror (C1, C2, C3, C4)')
say('Computing exact Salem & pocket data for storeys N = 12, 13, 18, 25, 38 (orders c, bip)...')
ST_MAP = {n: storey_basis(n) for n in (9, 12, 13, 18, 25, 38)}
XS = {}
for n in (12, 13, 18, 25, 38):
    for nm, od in orders(n).items():
        if n == 12 and nm == 'bip':
            continue
        t0 = time.time()
        XS[(n, nm)] = compute_salem_data(n, nm, od, ST_MAP[n])
        say(f'  computed E{n} {nm:3s}: lam = {nf(XS[(n,nm)]["lam"], 15)}, d = {XS[(n,nm)]["d"]}, <u+,u-> = {nf(XS[(n,nm)]["upum"], 10)} ({time.time()-t0:.2f}s)')

# Also build exact E9 (for e^c storey 4 mirror and C2 control) and E12 link machinery
C12 = sp.Matrix(ST.cartan(12))
LK12 = [sp.Matrix(12, 1, list(v)) for v in ST.null_links(12)]
LG12 = sp.Matrix(4, 4, lambda i, j: (LK12[i].T * C12 * LK12[j])[0])
LG12inv = LG12.inv()

OUT = {}

# ==================================================================
# C1: Each generation at its own mirror
# ==================================================================
say('\n' + '=' * 100)
say('C1: Each copy read at its own mirror (older labels: copy 1 -> E18, copy 2 -> E25, copies 3,4 -> E38)')
say('=' * 100)

MIR = {1: 18, 2: 25, 3: 38, 4: 38}
OUT['C1'] = {}

for ord_name in ('c', 'bip'):
    say(f'\n--- Order: {ord_name} ---')
    # Check y symmetry and exact midpoint at E18, E25, E38
    mid_turns = {}
    for n in (18, 25, 38):
        X = XS[(n, ord_name)]
        ll = mp.log(X['lam'])
        r_min = min(R, key=lambda r: X['y'][r])
        r_max = max(R, key=lambda r: X['y'][r])
        ys = sorted(X['y'].values())
        sym_dev = max(abs((ys[i] + ys[-1 - i]) - (ys[0] + ys[-1])) for i in range(len(ys)))
        t_sum = exact_sum_turns(X, r_min, r_max)
        mid_t = Fr(t_sum, 4) if t_sum is not None else None
        mid_turns[n] = mid_t
        say(f'  E{n}: <u+,u-> = {nf(X["upum"], 12)}; y in [{nf(ys[0], 6)}, {nf(ys[-1], 6)}] '
            f'([{nf(ys[0]/ll, 6)}, {nf(ys[-1]/ll, 6)}] turns); '
            f'midpoint = {nf((ys[0]+ys[-1])/(2*ll), 10)} turns (exact {mid_t}, vs -(N-9)/2 = {-(n-9)/2}); '
            f'multiset sym dev = {nf(sym_dev, 3)}')

    # Build per-state table for all 16 states
    c1_rows = []
    say('\n  16 states at own mirrors (n_1 normalisation: k+, k-, y, mu^2; and symmetric zero y_sym = y + (N-9)/2 ln lam):')
    say('  state               | copy 1 (E18): k+, k-, y(t), y_sym(t), mu2 | copy 2 (E25) | copy 3 (E38) | copy 4 (E38)')
    for key in OLD_KEYS:
        st_label = f'{key[0]} {key[1]}'
        rec = {'state': st_label, 'kind': key[0], 'colour': key[1], 'T3': key[2], 'copies': {}}
        parts = []
        for g in (1, 2, 3, 4):
            n = MIR[g]; X = XS[(n, ord_name)]; r = BYOLD[key][g]
            lam = X['lam']; ll = mp.log(lam)
            kp = X['kp'][r]; km = X['km'][r]; y = X['y'][r]; mu2 = X['mu2'][r]
            shift_turns = mp.mpf(n - 9) / 2
            y_sym = y + shift_turns * ll
            # rescaled k+_sym, k-_sym so 1/2 ln|k+_sym/k-_sym| = y_sym and 2 k+_sym k-_sym <u+,u-> = mu^2
            kp_sym = kp * (lam ** shift_turns)
            km_sym = km * (lam ** (-shift_turns))
            # unit-norm <u+,u-> = -1 scaling: multiply both kp and km by sqrt(|<u+,u->|)
            sc_u = mp.sqrt(abs(X['upum']))
            kp_unit = kp * sc_u; km_unit = km * sc_u
            kp_sym_unit = kp_sym * sc_u; km_sym_unit = km_sym * sc_u
            # also check exact midpoint sym zero if mid_turns[n] != -(n-9)/2
            y_midsym = y - (mp.mpf(mid_turns[n].numerator) / mid_turns[n].denominator) * ll if mid_turns[n] is not None else y - (sorted(X['y'].values())[0] + sorted(X['y'].values())[-1]) / 2
            rec['copies'][str(g)] = dict(
                mirror=n, root=list(r),
                kp=nf(kp, 12), km=nf(km, 12), y=nf(y, 12), y_turns=nf(y/ll, 10),
                y_sym=nf(y_sym, 12), y_sym_turns=nf(y_sym/ll, 10),
                y_midsym=nf(y_midsym, 12), y_midsym_turns=nf(y_midsym/ll, 10),
                kp_sym=nf(kp_sym, 12), km_sym=nf(km_sym, 12),
                kp_unit=nf(kp_unit, 12), km_unit=nf(km_unit, 12),
                kp_sym_unit=nf(kp_sym_unit, 12), km_sym_unit=nf(km_sym_unit, 12),
                mu2=nf(mu2, 12),
                _vals=(kp, km, y, y_sym, y_midsym, kp_sym, km_sym, kp_unit, km_unit, kp_sym_unit, km_sym_unit, mu2)
            )
            parts.append(f'({nf(kp,4)}, {nf(km,4)}, {nf(y/ll,4)}t, {nf(y_sym/ll,4)}t, {nf(mu2,4)})')
        say(f'  {st_label:18s}  | ' + ' | '.join(parts))
        c1_rows.append(rec)

    # Ratios between copies (2/1, 3/2, 3/1, 4/3, 4/2, 4/1)
    say(f'\n  Ratios between copies for all 16 states (order {ord_name}):')
    say('  state               | e^(dy) [2/1, 3/2, 4/3, 4/1] | e^(dy_sym) [2/1, 3/2, 4/3, 4/1] | kp_n1 [2/1, 3/2, 4/3] | kp_sym_u [2/1, 3/2, 4/3] | mu2 [2/1, 3/2, 4/3]')
    kind_ratios = defaultdict(list)
    pair_list = ((2, 1), (3, 2), (3, 1), (4, 3), (4, 2), (4, 1))
    all_r = {p: defaultdict(list) for p in pair_list}
    for rec in c1_rows:
        cp = rec['copies']
        ratios = {}
        for a, b in pair_list:
            va = cp[str(a)]['_vals']; vb = cp[str(b)]['_vals']
            # indices: 0 kp, 1 km, 2 y, 3 y_sym, 4 y_midsym, 5 kp_sym, 6 km_sym, 7 kp_unit, 8 km_unit, 9 kp_sym_unit, 10 km_sym_unit, 11 mu2
            ratios[f'{a}/{b}'] = dict(
                kp=nf(va[0]/vb[0], 10), km=nf(va[1]/vb[1], 10),
                kp_sym=nf(va[5]/vb[5], 10), km_sym=nf(va[6]/vb[6], 10),
                kp_unit=nf(va[7]/vb[7], 10), km_unit=nf(va[8]/vb[8], 10),
                kp_sym_unit=nf(va[9]/vb[9], 10), km_sym_unit=nf(va[10]/vb[10], 10),
                exp_dy=nf(mp.exp(va[2]-vb[2]), 10),
                exp_dy_sym=nf(mp.exp(va[3]-vb[3]), 10),
                exp_dy_midsym=nf(mp.exp(va[4]-vb[4]), 10),
                mu2=nf(va[11]/vb[11], 10),
            )
            all_r[(a, b)]['exp_dy'].append(abs(mp.exp(va[2]-vb[2])))
            all_r[(a, b)]['exp_dy_sym'].append(abs(mp.exp(va[3]-vb[3])))
            all_r[(a, b)]['exp_dy_midsym'].append(abs(mp.exp(va[4]-vb[4])))
            all_r[(a, b)]['kp'].append(abs(va[0]/vb[0]))
            all_r[(a, b)]['km'].append(abs(va[1]/vb[1]))
            all_r[(a, b)]['kp_sym'].append(abs(va[5]/vb[5]))
            all_r[(a, b)]['kp_sym_unit'].append(abs(va[9]/vb[9]))
            all_r[(a, b)]['mu2'].append(abs(va[11]/vb[11]))
        rec['ratios'] = ratios
        kind_ratios[rec['kind']].append(ratios)
        # print compact line
        e_dy = [nf(mp.exp(cp[str(a)]['_vals'][2] - cp[str(b)]['_vals'][2]), 5) for a, b in ((2,1),(3,2),(4,3),(4,1))]
        e_dys = [nf(mp.exp(cp[str(a)]['_vals'][3] - cp[str(b)]['_vals'][3]), 5) for a, b in ((2,1),(3,2),(4,3),(4,1))]
        kpr = [nf(cp[str(a)]['_vals'][0] / cp[str(b)]['_vals'][0], 5) for a, b in ((2,1),(3,2),(4,3))]
        kpsu = [nf(cp[str(a)]['_vals'][9] / cp[str(b)]['_vals'][9], 5) for a, b in ((2,1),(3,2),(4,3))]
        m2r = [nf(cp[str(a)]['_vals'][11] / cp[str(b)]['_vals'][11], 5) for a, b in ((2,1),(3,2),(4,3))]
        say(f'  {rec["state"]:18s}  | {e_dy} | {e_dys} | {kpr} | {kpsu} | {m2r}')
        # Clean _vals before storing json
        for g in ('1', '2', '3', '4'):
            del cp[g]['_vals']

    say(f'\n  Summary of ratio spreads over 16 states (order {ord_name}):')
    for p in ((2,1),(3,2),(3,1),(4,3),(4,1)):
        say(f'    pair {p[0]}/{p[1]}:')
        for metric in ('exp_dy', 'exp_dy_sym', 'exp_dy_midsym', 'kp', 'km', 'kp_sym', 'kp_sym_unit', 'mu2'):
            vals = all_r[p][metric]
            say(f'      |{metric:11s}| in [{nf(min(vals), 5)}, {nf(max(vals), 5)}]')

    # Are ratios the same for all states of a kind (coloured quarks u, d, u^c, d^c)?
    same_by_kind = {}
    for kd in ('u', 'd', 'u^c', 'd^c'):
        rs = kind_ratios[kd]
        same_by_kind[kd] = {}
        for metric in ('exp_dy', 'exp_dy_sym', 'kp', 'km', 'mu2'):
            s_vals = [{p: round(float(r_[p][metric]), 8) for p in ('2/1', '3/2', '4/3')} for r_ in rs]
            same_by_kind[kd][metric] = (len(set(tuple(d.items()) for d in s_vals)) == 1)
    say(f'  Same ratios across 3 colours of a kind (order {ord_name}): {same_by_kind}')

    # Exact turns check for y_sym (and y_midsym for bip) of all 16 states at own mirrors
    say(f'  y_sym (and y_midsym = y - y_mid) in exact turns at own mirrors (order {ord_name}):')
    for rec in c1_rows:
        ts = [rec['copies'][str(g)]['y_sym_turns'] for g in (1, 2, 3, 4)]
        tms = [rec['copies'][str(g)]['y_midsym_turns'] for g in (1, 2, 3, 4)]
        if ord_name == 'c':
            say(f'    {rec["state"]:18s}: y_sym={ts}')
        else:
            say(f'    {rec["state"]:18s}: y_sym={ts} | y_midsym={tms}')

    OUT['C1'][ord_name] = dict(mid_turns={str(k): str(v) for k, v in mid_turns.items()}, states=c1_rows, same_by_kind=same_by_kind)

# Also check tick's e^c at its own mirrors (E13, E18, E25, E38 for storeys 5..8)
ec_roots = sorted((r for r in R if tk[r].kind == 'e^c'), key=sto)
say('\n  Tick\'s labels e^c at its own mirrors (storeys 5, 6, 7, 8 -> E13, E18, E25, E38; storey 4 -> E9 has lambda=1):')
ec_own = {}
for ord_name in ('c', 'bip'):
    ec_own[ord_name] = []
    for r, mir in zip(ec_roots[1:], (13, 18, 25, 38)):
        X = XS[(mir, ord_name)]
        ll = mp.log(X['lam'])
        y_sym = X['y'][r] + mp.mpf(mir - 9) / 2 * ll
        ec_own[ord_name].append(dict(storey=sto(r), place=pn(places(r)), mirror=mir,
                                     kp=nf(X['kp'][r], 8), km=nf(X['km'][r], 8),
                                     y_turns=nf(X['y'][r]/ll, 6), y_sym_turns=nf(y_sym/ll, 6), mu2=nf(X['mu2'][r], 8)))
    say(f'    {ord_name}: ' + ' | '.join(f's{d["storey"]}(E{d["mirror"]}): y={d["y_turns"]}t, y_sym={d["y_sym_turns"]}t, mu2={d["mu2"]}' for d in ec_own[ord_name]))
OUT['C1']['tick_ec_own'] = ec_own

# ==================================================================
# C2: The chain's own turn at E_(k+h) with the growing part
# ==================================================================
say('\n' + '=' * 100)
say('C2: Chain\'s own turn at E_(k+h) acting on what is returned to E12 together with the growing part')
say('=' * 100)

def exact_pocket_projector(N, k, h, order):
    """Exact rational projectors onto P = ker Phi_h(c_N) and ker Sp(c_N), plus E12 embedding/projection."""
    st = ST_MAP[N]
    C = st['C']
    # Work in simple-root coordinates of E_N for clarity, and relate to Bm-coordinates
    M = st['word_cartan'](order) # n x n exact integer matrix acting on E_N simple-root coords
    X = XS[(N, 'c' if order == orders(N)['c'] else 'bip')]
    Pchar = X['P']
    Phi_h = sp.Poly(sp.cyclotomic_poly(h, x), x)
    Q_rest, rem = sp.div(Pchar, Phi_h)
    assert rem.is_zero
    # Bezout: U(x) * Q_rest(x) + V(x) * Phi_h(x) = 1
    U_poly, V_poly, g = sp.gcdex(Q_rest, Phi_h)
    assert g == 1
    # Projectors as exact polynomials in M
    def mat_poly(poly_expr, Mat):
        coeffs = sp.Poly(poly_expr, x).all_coeffs()
        out = sp.zeros(*Mat.shape)
        for c in coeffs:
            out = out * Mat + c * sp.eye(Mat.shape[0])
        return out
    Pi_P = mat_poly((U_poly * Q_rest).as_expr(), M)
    assert (mat_poly(Phi_h.as_expr(), M) * Pi_P).is_zero_matrix
    assert Pi_P * Pi_P == Pi_P

    # Salem projector: Pchar = Cy * Sp
    Cy, Sp = X['Cy'], X['Sp']
    U_sal, V_sal, g_sal = sp.gcdex(Cy, Sp)
    assert g_sal == 1
    Pi_Sal = mat_poly((U_sal * Cy).as_expr(), M)
    assert (mat_poly(Sp.as_expr(), M) * Pi_Sal).is_zero_matrix
    assert Pi_Sal * Pi_Sal == Pi_Sal

    # Orthogonal projector onto E12 inside E_N (simple-root coordinates)
    # E12 is nodes 1..12, so Pi_12(v) has first 12 coords = C12^-1 * (C * v)[:12] and coords 12..N = 0
    C12_inv = C12.inv()
    Pi_12 = sp.zeros(N, N)
    Pi_12[:12, :] = C12_inv * C[:12, :]
    assert Pi_12 * Pi_12 == Pi_12
    # Also exact link-coordinate matrix: v in E_N -> f = (f_1..f_4) of Pi_12(v) on E12's 4 links
    # Note <n_j, Pi_12(v)>_12 = <n_j, v>_N since n_j lives in E12!
    L_N = sp.Matrix([list(v) + [0]*(N-12) for v in ST.null_links(12)]) # 4 x N
    F_from_N = LG12inv * (L_N * C) # 4 x N exact rational matrix!
    # Verify on Pi_12
    F_from_12 = LG12inv * (sp.Matrix([list(v) for v in ST.null_links(12)]) * C12) # 4 x 12
    assert F_from_12 * Pi_12[:12, :] == F_from_N

    # Also verify exact split (u, 0, w) on Pi_P
    assert all(Pi_P[k, j] == 0 for j in range(N)) # node k+1 (0-indexed k) is zero on P!
    return dict(N=N, k=k, h=h, M=M, C=C, Pi_P=Pi_P, Pi_Sal=Pi_Sal, Pi_12=Pi_12, F_from_N=F_from_N, Phi_h=Phi_h, Pchar=Pchar)

# Compute C2 for (N, k, h) = (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30) in standard order c (and check bip at E13, E18)
C2_OUT = {}
sample_roots = [
    ('copy1_e', BYOLD[('e', '(0, 0)', '-1/2')][1]),
    ('copy2_e', BYOLD[('e', '(0, 0)', '-1/2')][2]),
    ('copy3_e', BYOLD[('e', '(0, 0)', '-1/2')][3]),
    ('copy4_e', BYOLD[('e', '(0, 0)', '-1/2')][4]),
    ('copy1_ec', BYOLD[('e^c', '(0, 0)', '0')][1]),
    ('copy4_d1', BYOLD[('d', '(1, 0)', '-1/2')][4]),
]

for ord_name in ('c', 'bip'):
    say(f'\n--- C2 Order: {ord_name} ---')
    C2_OUT[ord_name] = {}
    for N, k, h in ((13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)):
        if ord_name == 'bip' and N in (25, 38):
            continue # do E13, E18 for bip (exact check that same algebraic theorem holds)
        X = XS[(N, ord_name)]
        lam = X['lam']
        Pdata = exact_pocket_projector(N, k, h, orders(N)[ord_name])
        M, C, Pi_P, Pi_Sal, Pi_12, F_from_N = Pdata['M'], Pdata['C'], Pdata['Pi_P'], Pdata['Pi_Sal'], Pdata['Pi_12'], Pdata['F_from_N']

        # Precompute M^t for t = 0..h
        Mpows = [sp.eye(N)]
        for _ in range(h): Mpows.append(M * Mpows[-1])
        # Check exact Phi_h(M) * Pi_P == 0 and sum_{t=0}^{h-1} M^t * Pi_P == 0
        assert sum((Mpows[t] * Pi_P for t in range(h)), sp.zeros(N, N)).is_zero_matrix
        # Check 1 is NOT an eigenvalue of M (det(I - M) = +- (9 - N))
        det_ImM = (sp.eye(N) - M).det()
        assert det_ImM != 0

        # Check all 240 roots for k+(y_0), k-(y_0) where y_0 = Pi_12(Pi_P(r))
        # Recall in X, k+ is computed in Bm coordinates; Bm * x_Bm = x_cartan, so x_Bm = Bi * x_cartan
        Bi = ST_MAP[N]['Bi']
        # Row vector for k+ in simple-root coords: num_row_Bm * Bi[:8, :] ? Wait: y_0 has non-zero coords on 0..11!
        # Full row vector for k+ on ALL N coordinates in Bm-basis is A[m][8, :]!
        # Let's build the exact k+_vec and k-_vec on E_N (in simple-root coords) using X['A'] and X['D']!
        #Wait: k+(v) = sum_m (A[m][8, :] * Bi * v) lam^m / D(lam).
        # Let's check on E8 roots first to verify 100% agreement with X['kp']!
        A_row8 = [sp.Matrix(1, N, [int(X['A'][m][8, j]) for j in range(N)]) * Bi for m in range(X['d'])]
        def kp_any(v_sp):
            num_poly = [int((A_row8[m] * v_sp)[0]) if isinstance((A_row8[m] * v_sp)[0], (int, sp.Integer)) else sp.Rational((A_row8[m] * v_sp)[0]) for m in range(X['d'])]
            # evaluate in mpmath
            val_p = sum(mp.mpf(str(sp.Rational(c).numerator)) / mp.mpf(str(sp.Rational(c).denominator)) * (lam**m) for m, c in enumerate(num_poly)) / X['Dp']
            val_m = sum(mp.mpf(str(sp.Rational(c).numerator)) / mp.mpf(str(sp.Rational(c).denominator)) * (lam**(-m)) for m, c in enumerate(num_poly)) / X['Dm']
            return val_p, val_m

        # Verify kp_any agrees with X['kp'] on R[0], R[10]
        for idx_t in (0, 10):
            vtest = sp.Matrix(list(R[idx_t]) + [0]*(N-8))
            kp_t, km_t = kp_any(vtest)
            assert abs(kp_t - X['kp'][R[idx_t]]) < mp.mpf(10)**(-50)
            assert abs(km_t - X['km'][R[idx_t]]) < mp.mpf(10)**(-50)

        # Also check Pi_Sal(y_0) and k+(y_0) across all 240 roots
        nz_kp_y0 = 0
        nz_sal_y0 = 0
        max_T_C2A = mp.mpf(0); max_T_C2B = mp.mpf(0); max_T_C2C = mp.mpf(0)
        # Matrix for sum_{t=0}^{h-1} M^t acting on y_0 = Pi_12 * Pi_P
        Sum_M = sum(Mpows[:h], sp.zeros(N, N))
        Sum_C2A_links = F_from_N * Sum_M * Pi_12 * Pi_P # 4 x N exact rational matrix!
        Sum_C2B_links = F_from_N * Sum_M               # 4 x N exact rational matrix on r (since Sum_M * Pi_P == 0, this is identically Sum_M * (I - Pi_P)!)
        assert (Sum_M * Pi_P).is_zero_matrix
        assert Sum_C2B_links == F_from_N * Sum_M * (sp.eye(N) - Pi_P)

        # Evaluate E12 link part of u+ and u- in E_N:
        up_cart = ST_MAP[N]['Bm'] * sp.Matrix([mp.nstr(v, 50) for v in X['up']])
        # Wait: exact via mpmath from Bm * up
        Bm_f = np.array(ST_MAP[N]['Bm'].tolist(), dtype=float)
        # Keep exact in mpmath:
        F_from_N_mp = [[mp.mpf(int(F_from_N[i, j].p)) / mp.mpf(int(F_from_N[i, j].q)) for j in range(N)] for i in range(4)]
        Bm_int = [[int(ST_MAP[N]['Bm'][i, j]) for j in range(N)] for i in range(N)]
        def links_mp(vec_Bm_mp):
            vec_cart = [sum(Bm_int[i][j] * vec_Bm_mp[j] for j in range(N)) for i in range(N)]
            return [sum(F_from_N_mp[q_][j] * vec_cart[j] for j in range(N)) for q_ in range(4)]
        uplus_links = links_mp(X['up'])
        uminus_links = links_mp(X['um'])
        T_uplus = sum(uplus_links)
        T_uminus = sum(uminus_links)

        # Check all 240 roots for exact nonzero counts and sample details
        all_y0_kp_nz = 0; all_r_kp_nz = 0
        for r in R:
            rN = sp.Matrix(list(r) + [0]*(N-8))
            y0 = Pi_12 * (Pi_P * rN)
            kpy, kmy = kp_any(y0)
            if abs(kpy) > mp.mpf(10)**(-40): all_y0_kp_nz += 1
            if abs(X['kp'][r]) > mp.mpf(10)**(-40): all_r_kp_nz += 1

        # Exact C12 action on y0 (Model C2-D)
        M12 = ST_MAP[12]['word_cartan'](orders(12)['c'])
        F12_mat = LG12inv * (sp.Matrix([list(v) for v in ST.null_links(12)]) * C12)

        say(f'\n  E{N} (k={k}, h={h}, lam={nf(lam, 10)}, lam^h={nf(lam**h, 8)}, sum lam^t={nf((lam**h-1)/(lam-1), 8)}, det(I-M)={det_ImM}):')
        say(f'    Exact check: sum_(t=0..h-1) c_N^t Pi_P == 0: True ; 1 is eigenvalue of c_N: False (det(I-c_N) = {det_ImM})')
        say(f'    Roots with k+(y_0) != 0: {all_y0_kp_nz}/240 ; k+(r) != 0: {all_r_kp_nz}/240')
        say(f'    E12 link image of u+ (per unit in n_1 norm): f(u+) = {[nf(v, 5) for v in uplus_links]}, T(u+) = {nf(T_uplus, 6)}')
        say(f'    E12 link image of u- (per unit in n_1 norm): f(u-) = {[nf(v, 5) for v in uminus_links]}, T(u-) = {nf(T_uminus, 6)}')

        samples_out = []
        for sname, r in sample_roots:
            rN = sp.Matrix(list(r) + [0]*(N-8))
            p0 = Pi_P * rN
            y0 = Pi_12 * p0
            # Note: p0, y0, and M^t are EXACT RATIONALS in E_N!
            # Wait: let's compute exact sequences for t = 0..h-1 and t = h!
            # C2-0 (pure pocket turn projected to E12): f_P(t) = F_from_N * M^t * p0
            seq_P = [F_from_N * (Mpows[t] * p0) for t in range(h + 1)]
            # C2-A (c_N^t acting on y_0 = Pi_12(p0)): f_A(t) = F_from_N * M^t * y0
            seq_A = [F_from_N * (Mpows[t] * y0) for t in range(h + 1)]
            # C2-B (c_N^t acting on r itself = pocket + Salem + other): f_B(t) = F_from_N * M^t * rN
            seq_B = [F_from_N * (Mpows[t] * rN) for t in range(h + 1)]
            # C2-B_Sal (c_N^t acting on p0 + Pi_Sal(r)): f_BS(t) = F_from_N * M^t * (p0 + Pi_Sal * rN)
            seq_BS = [F_from_N * (Mpows[t] * (p0 + Pi_Sal * rN)) for t in range(h + 1)]
            # C2-C (pocket turn weighted by lam^t): lam^t * f_P(t)
            seq_lamP = [[mp.mpf(int(v.p))/mp.mpf(int(v.q)) * (lam**t) for v in seq_P[t]] for t in range(h + 1)]
            # C2-C2 ((lam * c_N)^t acting on y_0 and r, where u- becomes steady!):
            seq_lamA = [[mp.mpf(int(v.p))/mp.mpf(int(v.q)) * (lam**t) for v in seq_A[t]] for t in range(h + 1)]
            # C2-C3 ((lam^-1 * c_N)^t acting on y_0 and r, where u+ becomes steady!):
            seq_inlamA = [[mp.mpf(int(v.p))/mp.mpf(int(v.q)) * (lam**(-t)) for v in seq_A[t]] for t in range(h + 1)]
            # C2-D (c_12^t acting on y_0[:12]):
            y0_12 = y0[:12, :]
            seq_D = []
            cur12 = y0_12
            for t in range(h + 1):
                seq_D.append(F12_mat * cur12)
                cur12 = M12 * cur12

            def T_of(v): return sum(v)
            def m2_of(v): T_ = sum(v); return T_*T_ - sum(c*c for c in v)

            sum_P = sum((seq_P[t] for t in range(h)), sp.zeros(4, 1))
            assert sum_P.is_zero_matrix
            sum_A = sum((seq_A[t] for t in range(h)), sp.zeros(4, 1))
            sum_B = sum((seq_B[t] for t in range(h)), sp.zeros(4, 1))
            sum_BS = sum((seq_BS[t] for t in range(h)), sp.zeros(4, 1))
            sum_D = sum((seq_D[t] for t in range(h)), sp.zeros(4, 1))

            # Largest term over t = 0..h-1 by |T| and Euclidean link norm sqrt(sum f_i^2)
            def max_term(seq_list, is_mp=False):
                best_t = max(range(h), key=lambda t: abs(sum(seq_list[t])))
                best_T = sum(seq_list[best_t])
                best_l2 = math.sqrt(sum(float(c)**2 for c in seq_list[best_t]))
                return best_t, best_T, best_l2

            kpy, kmy = kp_any(y0)
            # Steady term in (lam * c_N)^t y_0 is k-(y_0) * u-_links; in (lam^-1 * c_N)^t y_0 is k+(y_0) * u+_links
            steady_uplus_T = kpy * T_uplus
            steady_uminus_T = kmy * T_uminus

            if sname in ('copy1_e', 'copy3_e', 'copy4_e'):
                T_P_seq = [float(T_of(v)) for v in seq_P[:h]]
                T_A_seq = [float(T_of(v)) for v in seq_A[:h]]
                T_B_seq = [float(T_of(v)) for v in seq_B[:h]]
                T_lamP_seq = [float(T_of(v)) for v in seq_lamP[:h]]
                say(f'    [{sname}] root {r}:')
                say(f'      pure pocket T(0..h-1) [sum={float(T_of(sum_P)):.1e}]: {[round(z, 4) for z in T_P_seq[:min(8, h)]]}...')
                say(f'      C2-A (c_N^t y_0) T(0..h-1): {[round(z, 4) for z in T_A_seq[:min(8, h)]]}... | sum T = {float(T_of(sum_A)):.6g} (exact {T_of(sum_A)}), m^2(sum)={float(m2_of(sum_A)):.6g} | max |T| at t={max_term(seq_A)[0]} ({float(max_term(seq_A)[1]):.6g}) | k+(y0)={nf(kpy,6)}, k-(y0)={nf(kmy,6)}')
                say(f'      C2-B (c_N^t r)   T(0..h-1): {[int(T_of(v)) for v in seq_B[:min(8, h)]]}... | sum T = {int(T_of(sum_B))}, m^2(sum)={int(m2_of(sum_B))} | max |T| at t={max_term(seq_B)[0]} ({float(max_term(seq_B)[1]):.6g}) | k+(r)={nf(X["kp"][r],6)}, k-(r)={nf(X["km"][r],6)}')
                say(f'      C2-C (lam^t c_N^t p_0) sum T = {nf(sum(T_of(v) for v in seq_lamP[:h]), 6)} | max |T| at t={max_term(seq_lamP, True)[0]} ({nf(max_term(seq_lamP, True)[1], 6)})')
                say(f'      steady part if scaled by lam^-t (giving k+ u+): T_steady(y0) = {nf(steady_uplus_T, 6)}, T_steady(r) = {nf(X["kp"][r]*T_uplus, 6)}')
                say(f'      steady part if scaled by lam^+t (giving k- u-): T_steady(y0) = {nf(steady_uminus_T, 6)}, T_steady(r) = {nf(X["km"][r]*T_uminus, 6)}')
                say(f'      C2-D (c_12^t y_0) sum T = {float(T_of(sum_D)):.6g} | max |T| at t={max_term(seq_D)[0]} ({float(max_term(seq_D)[1]):.6g})')

            samples_out.append(dict(
                name=sname, root=list(r),
                kpy=nf(kpy, 10), kmy=nf(kmy, 10), kpr=nf(X['kp'][r], 10), kmr=nf(X['km'][r], 10),
                C2A_sum_T=str(T_of(sum_A)), C2A_sum_T_float=float(T_of(sum_A)),
                C2A_max_t=max_term(seq_A)[0], C2A_max_T=float(max_term(seq_A)[1]),
                C2B_sum_T=int(T_of(sum_B)), C2B_max_t=max_term(seq_B)[0], C2B_max_T=int(max_term(seq_B)[1]),
                C2BS_sum_T=str(T_of(sum_BS)), C2BS_sum_T_float=float(T_of(sum_BS)),
                C2lamP_sum_T=nf(sum(T_of(v) for v in seq_lamP[:h]), 10),
                C2lamP_max_t=max_term(seq_lamP, True)[0], C2lamP_max_T=nf(max_term(seq_lamP, True)[1], 10),
                C2D_sum_T=float(T_of(sum_D)), C2D_max_t=max_term(seq_D)[0], C2D_max_T=float(max_term(seq_D)[1]),
                steady_uplus_y0=nf(steady_uplus_T, 10), steady_uminus_y0=nf(steady_uminus_T, 10),
                steady_uplus_r=nf(X['kp'][r]*T_uplus, 10), steady_uminus_r=nf(X['km'][r]*T_uminus, 10),
                seq_A_T=[float(T_of(v)) for v in seq_A],
                seq_B_T=[int(T_of(v)) for v in seq_B],
                seq_P_T=[float(T_of(v)) for v in seq_P],
            ))
        C2_OUT[ord_name][f'E{N}'] = dict(
            k=k, h=h, lam=nf(lam, 15), lam_h=nf(lam**h, 12), det_I_minus_M=int(det_ImM),
            roots_kp_y0_nonzero=all_y0_kp_nz, roots_kp_r_nonzero=all_r_kp_nz,
            uplus_T=nf(T_uplus, 10), uminus_T=nf(T_uminus, 10),
            samples=samples_out
        )
OUT['C2'] = C2_OUT

# ==================================================================
# C3: E38's four pocket factors on copies 3 and 4 and all 16 states
# ==================================================================
say('\n' + '=' * 100)
say('C3: E38\'s four pocket factors (kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711 = 0)')
say('=' * 100)

Q_poly = sp.Poly(x**4 - 34*x**3 + 336*x**2 - 1294*x + 1711, x, domain='QQ')
Qp_poly = sp.diff(Q_poly, x)
# Exact inverse of Q'(x) modulo Q(x) in Q[x]
inv_Qp, _, g_q = sp.gcdex(Qp_poly, Q_poly)
assert g_q == 1
inv_Qp = inv_Qp % Q_poly
# Synthetic division polynomials q_m(x) for Q(x)/(x - kappa) = sum_{m=0}^3 q_m(kappa) x^m
# Q(x) = x^4 - 34 x^3 + 336 x^2 - 1294 x + 1711
c3, c2, c1, c0 = -34, 336, -1294, 1711
q_syn = [
    sp.Poly(x**3 + c3*x**2 + c2*x + c1, x, domain='QQ'),  # coeff of M_0
    sp.Poly(x**2 + c3*x + c2, x, domain='QQ'),             # coeff of M_1
    sp.Poly(x + c3, x, domain='QQ'),                       # coeff of M_2
    sp.Poly(1, x, domain='QQ'),                            # coeff of M_3
]
# Sorted real roots of Q(x): kappa_1 < kappa_2 < kappa_3 < kappa_4
kap_roots = sorted(mp.mpf(str(r)) for r in sp.Poly(Q_poly, x).nroots(n=70))
say('  Four roots of E38 quartic:', [nf(k_, 12) for k_ in kap_roots])

# Also compute Q(x) factorisation in Q[x] and verify which E8 Coxeter exponent m in {1,7,11,13} corresponds to each kappa_j!
C38 = ST_MAP[38]['C']
C8_adj = 2 * np.eye(8, dtype=float) - CARTAN.astype(float)
ev8, evec8 = np.linalg.eigh(C8_adj)
kap_by_m = []
for m in (1, 7, 11, 13, 17, 19, 23, 29):
    target_ev = 2 * math.cos(math.pi * m / 30)
    idx_ = min(range(8), key=lambda i: abs(ev8[i] - target_ev))
    val_ = 1 + 30 * (evec8[7, idx_]**2) / (2 * math.sin(math.pi * m / 30)**2)
    kap_by_m.append((m, val_))
say('  E8 Coxeter exponents m (2 cos(pi m/30) of adjacency matrix) -> kappa_m:', [(m, round(v, 6)) for m, v in kap_by_m])

OUT['C3'] = {'kappa_roots': [nf(k_, 14) for k_ in kap_roots], 'quartic': str(Q_poly.as_expr())}

for ord_name in ('c', 'bip'):
    say(f'\n--- C3 Order: {ord_name} ---')
    X38 = XS[(38, ord_name)]
    M38 = ST_MAP[38]['word_cartan'](orders(38)[ord_name])
    Phi30 = sp.Poly(sp.cyclotomic_poly(30, x), x)
    # Build integer basis B of ker Phi_30(M38) (as in run1997)
    # Using exact projector from Pchar / Phi_30 is fast and avoids nullspace of 38x38? Actually nullspace of 38x38 integer is fast too, let's check both!
    Q30_rest, rem30 = sp.div(X38['P'], Phi30)
    assert rem30.is_zero
    U30, _, g30 = sp.gcdex(Q30_rest, Phi30)
    assert g30 == 1
    # Apply (U30 * Q30_rest)(M38) via Horner
    def mat_poly38(poly_expr, Mat):
        coeffs = sp.Poly(poly_expr, x).all_coeffs()
        out = sp.zeros(38, 38)
        for c_ in coeffs:
            out = out * Mat + c_ * sp.eye(38)
        return out
    Pi_P38 = mat_poly38((U30 * Q30_rest).as_expr(), M38)
    # Basis of P: the columns of Pi_P38 restricted to first 8 cols form an 8-dim basis! Let's take cols 0..7 of Pi_P38, verify rank 8!
    B_cols = Pi_P38[:, :8]
    assert B_cols.rank() == 8
    B = B_cols.T # 8 x 38 rational basis of P
    G_P = B * C38 * B.T
    Rk = B[:, :8]
    assert Rk.rank() == 8
    Gk = Rk * C8_sp * Rk.T
    K = Gk.inv() * G_P
    assert K.charpoly(x).as_expr() == sp.expand(Q_poly.as_expr()**2)
    # Check minimal polynomial Q(K) == 0 and G-self-adjointness G_P * K == K.T * G_P
    QK = mat_poly38(Q_poly.as_expr(), K) if False else None
    def mat_poly8(poly_expr, Mat):
        coeffs = sp.Poly(poly_expr, x).all_coeffs()
        out = sp.zeros(8, 8)
        for c_ in coeffs:
            out = out * Mat + c_ * sp.eye(8)
        return out
    assert mat_poly8(Q_poly.as_expr(), K).is_zero_matrix
    assert G_P * K == K.T * G_P

    # Verify relation between K and c_8 + c_8^-1 on E8:
    c8_ord = [i for i in orders(38)[ord_name] if 1 <= i <= 8]
    c8_cart = sp.eye(8)
    for i in c8_ord:
        R_ = sp.eye(8); R_[i - 1, :] = R_[i - 1, :] - C8_sp[i - 1, :]
        c8_cart = R_ * c8_cart
    assert (M38 * B.T)[:8, :] == c8_cart * Rk.T # intertwining CRY-1759 verified directly!
    # So on E8 restriction u = Rk^T coeff, K_8 = Rk.T * K * (Rk.T)^-1 commutes with c8_cart and is a poly in c8_cart + c8_cart^-1!
    K8 = Rk.T * K * (Rk.T).inv()
    J8 = c8_cart + c8_cart.inv()
    # Solve K8 = a0 I + a1 J8 + a2 J8^2 + a3 J8^3
    J_mats = [sp.eye(8), J8, J8*J8, J8*J8*J8]
    # Flatten first 8 entries of first col or full 64 entries
    J_eq = sp.Matrix([[int(M_[i, j]) for M_ in J_mats] for i in range(8) for j in range(8)])
    K_rhs = sp.Matrix([K8[i, j] for i in range(8) for j in range(8)])
    poly_J_coeff = list(sp.linsolve((J_eq, K_rhs)))[0]
    assert not any(v.free_symbols for v in poly_J_coeff)
    say(f'  Exact relation K_8 = f(c_8 + c_8^-1): {poly_J_coeff[0]} + {poly_J_coeff[1]} J + {poly_J_coeff[2]} J^2 + {poly_J_coeff[3]} J^3')
    # Check which cos(2 pi m / 30) gives which kappa
    m_to_kap = {}
    for m in (1, 7, 11, 13):
        jv = 2 * mp.cos(2 * mp.pi * m / 30)
        kv = sum(mp.mpf(int(poly_J_coeff[i].p))/mp.mpf(int(poly_J_coeff[i].q)) * (jv**i) for i in range(4))
        idx_k = min(range(4), key=lambda j: abs(kap_roots[j] - kv))
        m_to_kap[idx_k] = (m, kv)
    say('  Plane mapping (Coxeter exponent m -> eigenangle 2*pi*m/30 -> kappa):',
        [(f'P{j+1}', f'm={m_to_kap[j][0]}', f'angle={12*m_to_kap[j][0]}deg', nf(kap_roots[j], 8)) for j in range(4)])

    # Exact projections p_j(r) and E8-plane weights |r_j|^2_8 = kappa_j * p_j(r) for ALL 240 roots!
    # Moments M_m(r) = v(r)^T G_P K^m v(r), where v(r) = G_P^-1 Rk C8 r
    # Notice v(r)^T G_P K^m v(r) = r^T C8 Rk^T G_P^-1 (G_P K^m) G_P^-1 Rk C8 r = r^T Q_m r!
    G_P_inv = G_P.inv()
    K_pows = [sp.eye(8), K, K*K, K*K*K]
    Qmats = [C8_sp * Rk.T * G_P_inv * K_pows[m] * Rk * C8_sp for m in range(4)]
    #Wait: check Q_0: v(r) = G_P^-1 Rk C8 r, so v^T G_P v = r^T C8 Rk^T G_P^-1 Rk C8 r!
    #And v^T G_P K^m v = r^T C8 Rk^T G_P^-1 (G_P K^m G_P^-1) Rk C8 r = r^T C8 Rk^T K^m G_P^-1 Rk C8 r!
    #Let's check carefully: v^T G_P K^m v = (G_P^-1 Rk C8 r)^T G_P K^m (G_P^-1 Rk C8 r)
    # = r^T C8 Rk^T G_P^-1 G_P K^m G_P^-1 Rk C8 r = r^T C8 Rk^T K^m G_P^-1 Rk C8 r!
    Qmats = [C8_sp * Rk.T * K_pows[m] * G_P_inv * Rk * C8_sp for m in range(4)]
    for Qm in Qmats:
        assert Qm == Qm.T

    # Compute exact Q(kappa) polynomial f_r(x) for each root r, plus numeric tuple (p1..p4) and (|r1|^2..|r4|^2)
    f_poly = {}
    pj_num = {}
    rj2_num = {}
    for r, vr in zip(R, R8_sp):
        Ms = [(vr.T * Qmats[m] * vr)[0] for m in range(4)]
        # num_poly(x) = sum_m Ms[m] * q_syn[m](x)
        num_p = sp.Poly(0, x, domain='QQ')
        for m in range(4):
            num_p = num_p + Ms[m] * q_syn[m]
        fr = (num_p * inv_Qp) % Q_poly
        # Exact identity checks in Q(kappa):
        # 1. Tr(fr) == M_0(r) (sum of p_j == n(r))
        # Note: sum_{j=1}^4 kappa_j^t for t=0,1,2,3 (Newton sums of Q):
        # s0 = 4, s1 = 34, s2 = 34^2 - 2*336 = 484, s3 = 34*484 - 336*34 + 3*1294 = 8914
        # Better: check (x * fr) % Q_poly trace == 2!
        fr_coeffs = [sp.Rational(c) for c in reversed(fr.all_coeffs())] + [sp.Rational(0)] * (4 - len(fr.all_coeffs()))
        fr_coeffs = fr_coeffs[:4]
        # Pad correctly: all_coeffs is highest degree first!
        d_fr = fr.degree()
        coeffs_asc = [sp.Rational(0)] * 4
        for idx_c, c_ in enumerate(reversed(fr.all_coeffs())):
            coeffs_asc[idx_c] = sp.Rational(c_)
        newton = [sp.Rational(4), sp.Rational(34), sp.Rational(484), sp.Rational(8914)]
        assert sum(coeffs_asc[t] * newton[t] for t in range(4)) == Ms[0]
        xfr = (sp.Poly(x, x, domain='QQ') * fr) % Q_poly
        xcoeffs_asc = [sp.Rational(0)] * 4
        for idx_c, c_ in enumerate(reversed(xfr.all_coeffs())):
            xcoeffs_asc[idx_c] = sp.Rational(c_)
        assert sum(xcoeffs_asc[t] * newton[t] for t in range(4)) == 2

        f_poly[r] = (coeffs_asc, xcoeffs_asc)
        pj = [sum(mp.mpf(c_.p)/mp.mpf(c_.q) * (kv**t) for t, c_ in enumerate(coeffs_asc)) for kv in kap_roots]
        rj2 = [pj[j] * kap_roots[j] for j in range(4)]
        assert abs(sum(pj) - mp.mpf(Ms[0].p)/mp.mpf(Ms[0].q)) < mp.mpf(10)**(-50)
        assert abs(sum(rj2) - 2) < mp.mpf(10)**(-50)
        pj_num[r] = pj
        rj2_num[r] = rj2

    # Print summary by copy (1..4) and state-by-state for copies 3 & 4 (and 1 & 2)
    say('  Copy means of pocket projections p_j(r) and E8-plane squared weights |r_j|^2 = kappa_j p_j(r) (sum p_j = n(r), sum |r_j|^2 = 2):')
    copy_means = {}
    for g in (1, 2, 3, 4):
        roots_g = [BYOLD[key][g] for key in OLD_KEYS]
        mpj = [sum(pj_num[r][j] for r in roots_g) / 16 for j in range(4)]
        mr2 = [sum(rj2_num[r][j] for r in roots_g) / 16 for j in range(4)]
        mn = sum(mpj)
        copy_means[str(g)] = dict(mean_n=nf(mn, 8), mean_pj=[nf(v, 8) for v in mpj], mean_r2=[nf(v, 8) for v in mr2])
        say(f'    Copy {g}: mean n(r) = {nf(mn, 6)} | p_j = {[nf(v, 5) for v in mpj]} | |r_j|^2 = {[nf(v, 5) for v in mr2]}')

    say('\n  All 16 states: Copy 3 vs Copy 4 (E8-plane weights |r_j|^2 on factors 1..4, and pocket proj p_j, plus n(r)):')
    say('    Note: kappa = [3.229, 4.368, 5.924, 20.479]')
    states_c3 = []
    for key in OLD_KEYS:
        st_label = f'{key[0]} {key[1]}'
        r3, r4 = BYOLD[key][3], BYOLD[key][4]
        r1, r2 = BYOLD[key][1], BYOLD[key][2]
        say(f'    {st_label:16s} | C3: n={nf(sum(pj_num[r3]),5)} |r_j|^2={[round(float(z),4) for z in rj2_num[r3]]} | C4: n={nf(sum(pj_num[r4]),5)} |r_j|^2={[round(float(z),4) for z in rj2_num[r4]]}')
        states_c3.append(dict(
            state=st_label,
            c1=dict(n=nf(sum(pj_num[r1]), 10), pj=[nf(z, 10) for z in pj_num[r1]], r2=[nf(z, 10) for z in rj2_num[r1]]),
            c2=dict(n=nf(sum(pj_num[r2]), 10), pj=[nf(z, 10) for z in pj_num[r2]], r2=[nf(z, 10) for z in rj2_num[r2]]),
            c3=dict(n=nf(sum(pj_num[r3]), 10), pj=[nf(z, 10) for z in pj_num[r3]], r2=[nf(z, 10) for z in rj2_num[r3]],
                    poly_p=[str(c) for c in f_poly[r3][0]], poly_r2=[str(c) for c in f_poly[r3][1]]),
            c4=dict(n=nf(sum(pj_num[r4]), 10), pj=[nf(z, 10) for z in pj_num[r4]], r2=[nf(z, 10) for z in rj2_num[r4]],
                    poly_p=[str(c) for c in f_poly[r4][0]], poly_r2=[str(c) for c in f_poly[r4][1]]),
        ))

    # Also check max/min |r_j|^2 per copy and on tick's e^c
    for g in (1, 2, 3, 4):
        roots_g = [BYOLD[key][g] for key in OLD_KEYS]
        r2_ranges = [(min(float(rj2_num[r][j]) for r in roots_g), max(float(rj2_num[r][j]) for r in roots_g)) for j in range(4)]
        say(f'    Copy {g} range of |r_j|^2: {[(round(a,4), round(b,4)) for a,b in r2_ranges]}')
    # Check if copy 4 always has largest |r_4|^2 (index 3) state-by-state vs copy 3
    c4_gt_c3_on_large = sum(1 for key in OLD_KEYS if rj2_num[BYOLD[key][4]][3] > rj2_num[BYOLD[key][3]][3])
    say(f'    States where Copy 4 has larger weight on kappa_4 (20.48) than Copy 3: {c4_gt_c3_on_large}/16')
    # Check correlation with <r, theta> = c_8 (CRY-684)
    say('    Roof reading <r, theta> = c_8 on copies 1..4:', [[r[7] for r in [BYOLD[key][g] for key in OLD_KEYS][:1]] for g in (1, 2, 3, 4)])
    # Mean |r_j|^2 across all 240 roots by <r, theta> in {-2, -1, 0, 1, 2}
    by_th = defaultdict(list)
    for r in R: by_th[abs(r[7])].append(rj2_num[r])
    for th_val in sorted(by_th):
        L_ = by_th[th_val]
        say(f'    |<r, theta>| = {th_val} ({len(L_):3d} roots): mean |r_j|^2 = {[round(float(sum(v[j] for v in L_)/len(L_)), 5) for j in range(4)]}, mean n = {round(float(sum(sum(v[j]/kap_roots[j] for j in range(4)) for v in L_)/len(L_)), 5)}')

    # Tick e^c on the 4 factors
    say('  Tick e^c (5 roots, storeys 4..8) on the 4 factors:')
    for r in ec_roots:
        say(f'    s{sto(r)} place {pn(places(r))}: n={nf(sum(pj_num[r]),6)}, |r_j|^2 = {[round(float(z),4) for z in rj2_num[r]]}')

    OUT['C3'][ord_name] = dict(
        poly_J_coeff=[str(c) for c in poly_J_coeff],
        plane_map={f'P{j+1}': dict(m=m_to_kap[j][0], kappa=nf(kap_roots[j], 12)) for j in range(4)},
        copy_means=copy_means,
        c4_gt_c3_on_large=c4_gt_c3_on_large,
        states=states_c3,
    )

# ==================================================================
# C4: Label-free function of the root alone for 'generation', and the 16 states
# ==================================================================
say('\n' + '=' * 100)
say('C4: Label-free function of the root alone for \'generation\', and the 16 states')
say('=' * 100)

C4_mat = Tk.turn_of_four()
P3_mat = Tk.turn_of_three()

# Check C4 and P3 on older copies
c4_perm = defaultdict(set)
p3_perm = defaultdict(set)
c4_p15_kept = True
for r in matter:
    q = act(C4_mat, r)
    q3 = act(P3_mat, r)
    if old[r].generation > 0:
        c4_perm[old[r].generation].add(old[q].generation)
        p3_perm[old[r].generation].add(old[q3].generation)
        if labels_p(r)[:5] != labels_p(q)[:5]:
            c4_p15_kept = False
say('  C4 = s_theta s_8 s_7 on older copies:', {k: list(v) for k, v in sorted(c4_perm.items())}, '; keeps D5 weights (p_1..p_5):', c4_p15_kept)
say('  P3 = s_7 s_8 on older copies:', {k: list(v) for k, v in sorted(p3_perm.items())})

# Diagram-fixed label-free census of all 240 roots:
# 1. Storey(r) = max {i : r[i-1] != 0}
# 2. |c_6(r)| = |r[5]| (CRY-231)
# 3. D5 weight w5(r) = (p_1..p_5) = labels_p(r)[:5]
# 4. A3 coordinates (r[5], r[6], r[7]) = (c_6, c_7, c_8) and A3 weights (<r,a_7>, <r,a_8>, <r,-theta>) = (p_7, p_8, -c_8)
c6_abs_counts = Counter(abs(r[5]) for r in R)
say('  |c_6(r)| counts over 240 roots:', dict(sorted(c6_abs_counts.items())))
odd_c6_roots = {r for r in R if abs(r[5]) in (1, 3)}
assert odd_c6_roots == set(matter)
say('  |c_6(r)| odd (1 or 3) equals the 128 matter roots of older labels: True')

# D5 weight classification (completely label-free from nodes 1..5 of E8's diagram!)
d5_roots = {r for r in R if sto(r) <= 5}
assert len(d5_roots) == 40
d5_pos = [r for r in d5_roots if sum(r) > 0]
d5_w_45 = {labels_p(r)[:5] for r in d5_roots} # 40 nonzero weights
d5_zero = {r for r in R if labels_p(r)[:5] == (0, 0, 0, 0, 0)} # 12 roots of A3!
assert len(d5_zero) == 12
# Remaining 240 - 40 - 12 = 188? Wait: 40 + 12 + 60 + 128 = 240!
# What distinguishes D5's 10 (60 roots) from D5's 16 + 16bar (128 roots)?
# Check norm of D5 projection, or simply |c_6| even (0,2,4 -> 45, 10, 1) vs odd (1,3 -> 16, 16bar)!
C5_inv = sp.Matrix(ST.cartan(5)).inv()
def d5_norm2(r):
    p5 = sp.Matrix(5, 1, list(labels_p(r)[:5]))
    return (p5.T * C5_inv * p5)[0]
d5_norms = Counter(d5_norm2(r) for r in R)
say('  Squared length of orthogonal projection onto D5 (E5, nodes 1..5) over 240 roots:', {str(k): v for k, v in sorted(d5_norms.items())})
# Wait: |pi_D5(r)|^2: 0 (12 roots of A3), 1 (60 roots = 6 x 10!), 5/4 (128 roots = 8 x 16!), 2 (40 roots = D5 itself)!
assert d5_norms[sp.Rational(5, 4)] == 128 and d5_norms[1] == 60 and d5_norms[2] == 40 and d5_norms[0] == 12

# How do the 128 spinor roots (|pi_D5|^2 = 5/4, equivalently |c_6| odd) split by D5 chirality?
# In D5, 16 and 16bar are conjugate: r -> -r swaps them! Notice: pick ONE of the two D5 spinor orbits of W(D5) on the 128/4? Wait:
# For a fixed (c_6, c_7, c_8), the 16 roots are a single W(D5)-orbit! And r -> -r negates (p_1..p_5).
# Check whether the 4 positive-copy 16s have the EXACT same set of 16 D5 weights (p_1..p_5)!
w16_sets = {g: {labels_p(BYOLD[key][g])[:5] for key in OLD_KEYS} for g in (1, 2, 3, 4)}
assert all(w16_sets[g] == w16_sets[1] for g in (2, 3, 4)) and len(w16_sets[1]) == 16
# And check the opposite set (-1..-4) has the negated weights, disjoint from w16_sets[1]!
w16bar_set = {tuple(-v for v in w) for w in w16_sets[1]}
assert w16_sets[1].isdisjoint(w16bar_set)
say('  The 128 D5-spinor roots split purely by D5 weight sign (16 vs 16bar) into 64 + 64 (disjoint weight sets of size 16): True')

# On these 64 roots (the 16-chirality spinors of D5):
roots_16 = [r for r in R if d5_norm2(r) == sp.Rational(5, 4) and labels_p(r)[:5] in w16_sets[1]]
assert len(roots_16) == 64

# Compare candidate label-free functions on roots_16 and on all 240 roots:
say('\n  Candidate label-free diagram functions on the 64 D5-spinor (16) roots (and on all 240 roots):')
by_sto_64 = Counter(sto(r) for r in roots_16)
by_sto_240 = Counter(sto(r) for r in R)
by_sto_c6_64 = Counter((sto(r), abs(r[5])) for r in roots_16)
by_sto_sgn_64 = Counter((sto(r), '+' if sum(r) > 0 else '-') for r in roots_16)
by_a3_64 = Counter((r[5], r[6], r[7]) for r in roots_16)
by_a3p_64 = Counter((labels_p(r)[6], labels_p(r)[7], -r[7]) for r in roots_16)

say(f'    1. storey alone on 240 roots: {dict(sorted(by_sto_240.items()))}')
say(f'    2. storey alone on 64 (16-roots): {dict(sorted(by_sto_64.items()))} -> merges copies 3 & 4 at storey 8!')
say(f'    3. (storey, |c_6|) on 64 (16-roots): {dict(sorted(by_sto_c6_64.items()))}')
say(f'    4. (storey, sign(r)) on 64 (16-roots): {dict(sorted(by_sto_sgn_64.items()))}')
say(f'    5. (c_6, c_7, c_8) on 64 (16-roots): {dict(sorted(by_a3_64.items()))}')
say(f'    6. A3 weights (p_7, p_8, -c_8) on 64 (16-roots): {dict(sorted(by_a3p_64.items()))}')

# Check each storey 6, 7, 8 in all 240 roots: what D5 reps live there?
say('\n  Composition of every storey 1..8 of E8 by D5 (nodes 1..5) representation (label-free):')
def d5_rep(r):
    n2 = d5_norm2(r)
    if n2 == 2: return '45 (D5)'
    if n2 == 0: return '1 (A3)'
    if n2 == 1: return '10'
    return '16' if labels_p(r)[:5] in w16_sets[1] else '16bar'
for s in range(1, 9):
    L_s = [r for r in R if sto(r) == s]
    say(f'    storey {s} ({len(L_s):3d} roots): {dict(sorted(Counter(d5_rep(r) for r in L_s).items()))}')

# What are the 16 states then (purely from D5 weights p_1..p_5, fixed by diagram nodes 1..5)?
say('\n  The 16 states as pure D5 weights (p_1, p_2, p_3, p_4, p_5) fixed by E8\'s diagram (nodes 1..5), beside older labels:')
say('  (E8 diagram has no nontrivial automorphism, so p_1..p_5 are individually fixed; edges 1-3-4-2, 4-5-6-7-8)')
states_16_table = []
for key in OLD_KEYS:
    r1 = BYOLD[key][1]
    p15 = labels_p(r1)[:5]
    # Also note simple root coeffs (c_1..c_5) on copy 1, and D5 height <w, rho_D5> or A2(1,3) x A1(2) x A1(5) decomposition
    # Note: nodes 1,3 form A2; node 2 forms A1; node 5 joins to node 6!
    a2_13 = (p15[0], p15[2])
    a1_2 = p15[1]
    p4_hub = p15[3]
    p5_leg = p15[4]
    say(f'    D5 (p1..p5) = {str(p15):18s} | A2(1,3)={str(a2_13):7s} p2={a1_2:+2d} p4={p4_hub:+2d} p5={p5_leg:+2d} | older: {key[0]:4s} col={key[1]:7s} T3={key[2]:4s} Y={str(old[r1].Y):5s} | storeys of copies 1..4 = [6,7,8,8]')
    states_16_table.append(dict(p15=list(p15), old_kind=key[0], old_colour=key[1], old_T3=key[2], old_Y=str(old[r1].Y)))

# Also check tick's-frame labels vs diagram storey and |c_6|
say('\n  Tick\'s-frame labels against diagram storey and |c_6| (showing why diagram storey is not tick generation):')
tk_sto = defaultdict(Counter)
for r in R:
    tk_sto[tk[r].kind][(sto(r), abs(r[5]))] += 1
for kd in ('Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/singlet', 'W', 'gluon', 'X'):
    say(f'    tick {kd:13s}: (storey, |c_6|) counts = {dict(sorted(tk_sto[kd].items()))}')

OUT['C4'] = dict(
    c4_on_copies={str(k): list(v) for k, v in sorted(c4_perm.items())},
    p3_on_copies={str(k): list(v) for k, v in sorted(p3_perm.items())},
    c4_keeps_D5_weights=c4_p15_kept,
    d5_norm2_counts={str(k): v for k, v in sorted(d5_norms.items())},
    storey_16_counts={str(k): v for k, v in sorted(by_sto_64.items())},
    storey_c6_16_counts={str(k): v for k, v in sorted(by_sto_c6_64.items())},
    a3_coords_16={str(k): v for k, v in sorted(by_a3_64.items())},
    a3_weights_16={str(k): v for k, v in sorted(by_a3p_64.items())},
    states_16=states_16_table,
)

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(OUT, f, indent=1)
say('\nSaved out.txt and results.json successfully.')
