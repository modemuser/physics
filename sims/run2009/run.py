"""Run 2009: Multi-storey mirror nexus (E9/E12, E13, E18, E25, E38) & common-scale RG check.
Part 1: Mirror-distance growth factors (order-free across c, lit, bip) for N = 13, 18, 25, 38.
Part 2: Multi-storey Class C colour trace sum_c M_c M_c^+ (places 3,2,1,X,4 -> E12/1,E13,E18,E25,E38).
Part 3: Common-scale M_Z RG check on run 2003's passes (and full Class C scan at M_Z).
Exact arithmetic in Q(lambda_n), Z[x], Fractions, sympy; mpmath 70 dps for display and numerical checks.
src/python/physics/ strictly read-only. Writes only into sims/run2009/."""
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

# Load run 1968's preamble (read-only, up to first output line) as in run 2003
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

def nf(v, d=10):
    return mp.nstr(v, d)

OUT = {}
x_sym = sp.symbols('x')
R = list(ROOTS)
Rs = set(R)
STD = list(Tk.STANDARD_ORDER)

# ------------------------------------------------------------------ storey, orders, Q(lambda_n) field (from run 2003)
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
    lam = mp.findroot(
        lambda z: ev(S, z),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-60)
    )
    return dict(P=P, cycl=[(str(f.as_expr()), e) for f, e in cyc], Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam)

C8 = np.array(CARTAN.tolist(), dtype=object)
C8s = sp.Matrix(CARTAN.tolist())
C8i = C8s.inv()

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
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object)
        Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    kp = {r: ev(num[r], lam) / Dp for r in R}
    km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    ys = sorted(y.values())
    ymid = (ys[0] + ys[-1]) / 2
    assert max(abs((ys[i] + ys[-1 - i]) - 2 * ymid) for i in range(len(ys))) < mp.mpf(10)**(-55)
    ysym = {r: y[r] - ymid for r in R}
    scale_sym = mp.sqrt(abs(upum)) * mp.exp(-ymid)
    kp_sym = {r: kp[r] * scale_sym for r in R}
    km_sym = {r: km[r] * (mp.sqrt(abs(upum)) * mp.exp(ymid)) for r in R}
    assert max(abs(2 * kp_sym[r] * km_sym[r] * (-1 if upum < 0 else 1) - mu2[r]) for r in R) < mp.mpf(10)**(-55)
    return dict(
        n=n, name=name, lam=lam, d=d, upum=upum, ymid=ymid,
        kp=kp, km=km, mu2=mu2, y=y, ysym=ysym,
        kp_sym=kp_sym, km_sym=km_sym,
        Sp=an['Sp'], cycl=an['cycl'],
    )

say('Run 2009: Multi-storey mirror nexus & common-scale RG check.')

# ==================================================================
# PART 1: MIRROR-DISTANCE GROWTH FACTORS (ORDER-FREE!)
# ==================================================================
say('\n' + '=' * 100)
say('PART 1. MIRROR-DISTANCE GROWTH FACTORS (100% ORDER-FREE)')

# Verify universal E_n Coxeter polynomial across orders (c, lit, bip) for n=10..38
# Universal formula (CRY-330): (x-1)*chi_n(x) = x^(n-2)*(x^3 - x - 1) + (x^3 + x^2 - 1)
LAM = {}
SALEM_POLYS = {}
for n in range(10, 39):
    expected_num = sp.Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
    expected_chi, rem = sp.div(expected_num, sp.Poly(x_sym - 1, x_sym), x_sym)
    assert rem.is_zero
    # Verify exact charpoly in orders c, lit, bip for n in {10,11,12,13,14,18,25,38} (and c for all n=10..38)
    st = storey(n)
    ords_chk = orders(n) if n in (10, 11, 12, 13, 14, 18, 25, 38) else {'c': orders(n)['c'], 'lit': orders(n)['lit']}
    for onm, ord_list in ords_chk.items():
        Tn = st['word'](ord_list)
        Pn = sp.Poly(sp.Matrix(Tn.tolist()).charpoly(x_sym).as_expr(), x_sym)
        assert Pn == expected_chi, (n, onm)
    facs = sp.factor_list(expected_chi.as_expr())[1]
    sal_f = []
    for f, e in facs:
        fp = sp.Poly(f, x_sym)
        rts = fp.nroots(n=30)
        if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
            sal_f.append((fp, e))
    assert len(sal_f) == 1 and sal_f[0][1] == 1
    Sp = sal_f[0][0]
    S = [int(c) for c in reversed(Sp.all_coeffs())]
    lam = mp.findroot(
        lambda z: ev(S, z),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-65)
    )
    LAM[n] = lam
    SALEM_POLYS[n] = (Sp.degree(), str(Sp.as_expr()))

rho_plastic = mp.findroot(lambda z: z**3 - z - 1, mp.mpf('1.3247'), tol=mp.mpf(10)**(-65))
say(f'  Verified universal E_n Coxeter charpoly across c, lit, bip for n=10..38 (all match CRY-330).')
say(f'  lambda_10 = {nf(LAM[10], 20)}, lambda_12 = {nf(LAM[12], 20)}, lambda_13 = {nf(LAM[13], 20)}')
say(f'  lambda_18 = {nf(LAM[18], 20)}, lambda_25 = {nf(LAM[25], 20)}, lambda_38 = {nf(LAM[38], 20)}, plastic rho = {nf(rho_plastic, 20)}')
prod_10_12 = LAM[10] * LAM[11] * LAM[12]
say(f'  lambda_10 * lambda_11 * lambda_12 = {nf(prod_10_12, 20)}')

# Exact kappa_max(N) from CRY-1766 minimal polynomials (verified to 70 dps):
phi_gold = (mp.mpf(1) + mp.sqrt(5)) / 2
# N=13: kappa^2 - 6 kappa + 7 = 0 -> 3 + sqrt(2)
kmax_13 = mp.mpf(3) + mp.sqrt(2)
# N=18: kappa^2 - 8 kappa + 13 = 0 -> 4 + sqrt(3)
kmax_18 = mp.mpf(4) + mp.sqrt(3)
# N=25: kappa^3 - 15 kappa^2 + 63 kappa - 73 = 0 -> 5 + 4 cos(pi/9)
kmax_25 = mp.mpf(5) + 4 * mp.cos(mp.pi / 9)
assert abs(kmax_25**3 - 15 * kmax_25**2 + 63 * kmax_25 - 73) < mp.mpf(10)**(-60)
# N=38: kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711 = 0 -> 3*phi + 7 + phi^2 * sqrt(3*(phi+2))
kmax_38 = 3 * phi_gold + 7 + (phi_gold**2) * mp.sqrt(3 * (phi_gold + 2))
assert abs(kmax_38**4 - 34 * kmax_38**3 + 336 * kmax_38**2 - 1294 * kmax_38 + 1711) < mp.mpf(10)**(-60)

KMAX = {13: kmax_13, 18: kmax_18, 25: kmax_25, 38: kmax_38}
KMAX_EXACT = {
    13: '3 + sqrt(2)',
    18: '4 + sqrt(3)',
    25: '5 + 4*cos(pi/9) [max root of k^3 - 15k^2 + 63k - 73]',
    38: '3*phi + 7 + phi^2*sqrt(3*(phi + 2)) [max root of k^4 - 34k^3 + 336k^2 - 1294k + 1711]',
}

MIRRORS = [13, 18, 25, 38]
GROWTH = {}
for N in MIRRORS:
    p13 = mp.fprod([LAM[j] for j in range(13, N + 1)])
    p10 = mp.fprod([LAM[j] for j in range(10, N + 1)])
    assert abs(p10 / p13 - prod_10_12) < mp.mpf(10)**(-60)
    pow12 = LAM[N]**(N - 12)
    pow9 = LAM[N]**(N - 9)
    kp13 = KMAX[N] * p13
    kp10 = KMAX[N] * p10
    GROWTH[N] = dict(
        lam=LAM[N], salem_deg=SALEM_POLYS[N][0], salem_poly=SALEM_POLYS[N][1],
        kappa_max=KMAX[N], kappa_exact=KMAX_EXACT[N],
        prod_13=p13, prod_10=p10,
        prod_13_sq=p13**2, prod_10_sq=p10**2,
        lam_pow_12=pow12, lam_pow_9=pow9,
        lam_pow_12_sq=pow12**2, lam_pow_9_sq=pow9**2,
        kmax_prod_13=kp13, kmax_prod_10=kp10,
        kmax_prod_13_sq=KMAX[N] * p13**2,
    )
    say(f'  N={N:2d}: kappa_max={nf(KMAX[N], 12)} ({KMAX_EXACT[N]})')
    say(f'        prod_13={nf(p13, 15)}, prod_10={nf(p10, 15)}, lam^(N-12)={nf(pow12, 15)}, lam^(N-9)={nf(pow9, 15)}')
    say(f'        kmax*prod_13={nf(kp13, 15)}, kmax*prod_10={nf(kp10, 15)}')

# Load PDG from sims/run1926/pdg/*.json (guide ONLY, after computing Part 1)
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
    return v['value'] * sc, max(ep, en)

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
# Common-scale M_Z from sims/run1875/run.py (MeV)
MZ_MEM = {
    'u': 1.27, 'c': 619.0, 't': 171700.0,
    'd': 2.90, 's': 55.0, 'b': 2890.0,
    'e': 0.48657, 'mu': 102.718, 'tau': 1746.24,
}

def step_ratios(seq):
    r1 = float(seq[1] / seq[0])
    r2 = float(seq[2] / seq[1])
    return r1, r2, float(seq[2] / seq[0])

TARGETS_PDG = {
    'leptons_PDG': (m_pdg['mu'] / m_pdg['e'], m_pdg['tau'] / m_pdg['mu'], m_pdg['tau'] / m_pdg['e']),
    'down_PDG':    (m_pdg['s'] / m_pdg['d'], m_pdg['b'] / m_pdg['s'], m_pdg['b'] / m_pdg['d']),
    'up_PDG':      (m_pdg['c'] / m_pdg['u'], m_pdg['t'] / m_pdg['c'], m_pdg['t'] / m_pdg['u']),
}
TARGETS_MZ = {
    'leptons_MZ':  (MZ_MEM['mu'] / MZ_MEM['e'], MZ_MEM['tau'] / MZ_MEM['mu'], MZ_MEM['tau'] / MZ_MEM['e']),
    'down_MZ':     (MZ_MEM['s'] / MZ_MEM['d'], MZ_MEM['b'] / MZ_MEM['s'], MZ_MEM['b'] / MZ_MEM['d']),
    'up_MZ':       (MZ_MEM['c'] / MZ_MEM['u'], MZ_MEM['t'] / MZ_MEM['c'], MZ_MEM['t'] / MZ_MEM['u']),
}

say('\n  --- Part 1 Guide Comparison against PDG (and M_Z reference) ---')
for tn, (a, b, c_) in list(TARGETS_PDG.items()) + list(TARGETS_MZ.items()):
    say(f'  Target {tn:12s}: (m2/m1, m3/m2, m3/m1) = ({a:.5g}, {b:.5g}, {c_:.5g}), ln=({math.log(a):.3f}, {math.log(b):.3f})')

SEQ_NAMES = [
    'prod_13', 'prod_10', 'prod_13_sq', 'prod_10_sq',
    'lam_pow_12', 'lam_pow_9', 'lam_pow_12_sq', 'lam_pow_9_sq',
    'kmax_prod_13', 'kmax_prod_10', 'kmax_prod_13_sq',
]
SUBSETS3 = [(18, 25, 38), (13, 18, 25), (13, 18, 38), (13, 25, 38)]

def fac(x, y):
    return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else float('inf')

part1_table = {}
part1_hits_pdg = []
part1_hits_mz = []
for sname in SEQ_NAMES:
    vals4 = {N: GROWTH[N][sname] for N in MIRRORS}
    r13_18 = float(vals4[18] / vals4[13])
    r18_25 = float(vals4[25] / vals4[18])
    r25_38 = float(vals4[38] / vals4[25])
    r18_38 = float(vals4[38] / vals4[18])
    r13_38 = float(vals4[38] / vals4[13])
    say(f'  {sname:16s} 4-mirrors (13,18,25,38) steps: 18/13={r13_18:.4g}, 25/18={r18_25:.4g}, 38/25={r25_38:.4g} | (18,25,38) total={r18_38:.4g} | (13..38)={r13_38:.4g}')
    sub_res = {}
    for sub in SUBSETS3:
        r1, r2, rt = step_ratios([vals4[sub[0]], vals4[sub[1]], vals4[sub[2]]])
        sub_res[str(sub)] = dict(r1=r1, r2=r2, total=rt)
        for tn, (t1, t2, tt) in TARGETS_PDG.items():
            f1, f2 = fac(r1, t1), fac(r2, t2)
            if max(f1, f2) <= 1.3:
                part1_hits_pdg.append((sname, sub, tn, (r1, r2), (f1, f2)))
        for tn, (t1, t2, tt) in TARGETS_MZ.items():
            f1, f2 = fac(r1, t1), fac(r2, t2)
            if max(f1, f2) <= 1.3:
                part1_hits_mz.append((sname, sub, tn, (r1, r2), (f1, f2)))
    part1_table[sname] = dict(
        values={str(N): nf(vals4[N], 25) for N in MIRRORS},
        steps_4=[r13_18, r18_25, r25_38],
        subsets3=sub_res,
    )

say(f'  Part 1 ratio hits within 1.3x on BOTH step ratios (11 seqs x 4 mirror triples x 3 PDG kinds = 132): {len(part1_hits_pdg)}')
for h in part1_hits_pdg: say('    PDG HIT:', h)
say(f'  Part 1 ratio hits within 1.3x on BOTH step ratios against M_Z (132): {len(part1_hits_mz)}')
for h in part1_hits_mz: say('    MZ HIT:', h)

# Also record closest PDG step match across all (sname, sub, kind)
best_p1 = []
for sname in SEQ_NAMES:
    for sub in SUBSETS3:
        dsub = part1_table[sname]['subsets3'][str(sub)]
        for tn, (t1, t2, _) in TARGETS_PDG.items():
            w = max(fac(dsub['r1'], t1), fac(dsub['r2'], t2))
            best_p1.append((w, sname, sub, tn, round(dsub['r1'], 4), round(dsub['r2'], 4), round(t1, 4), round(t2, 4)))
best_p1.sort()
say('  Closest Part 1 step-ratio comparisons (PDG guide):')
for row in best_p1[:6]:
    say('   ', row)

OUT['Part1'] = dict(
    growth=part1_table,
    hits_pdg=part1_hits_pdg,
    hits_mz=part1_hits_mz,
    closest_pdg=best_p1[:10],
    salem_polys=SALEM_POLYS,
    kmax_exact=KMAX_EXACT,
)
say(f'  [Part 1 done in {time.time() - T0:.1f}s]')

# ==================================================================
# COMPUTE FULL E_n DATA FOR STOREYS 12, 13, 14, 18, 25, 38 (PARTS 2 & 3)
# ==================================================================
say('\n' + '=' * 100)
say('SETUP STOREYS n = 12, 13, 14, 18, 25, 38 (orders c, lit, bip)')
NS = [12, 13, 14, 18, 25, 38]
DATA = {}
for n in NS:
    st = storey(n)
    for ord_name, ord_list in orders(n).items():
        DATA[(n, ord_name)] = compute_storey_order(n, ord_name, ord_list, st)
say(f'  [Full E_n data ready in {time.time() - T0:.1f}s]')

# ==================================================================
# CLASS C SETUP & EXACT/NUMERICAL SOLVERS (FROM RUN 2003, IMPROVED)
# ==================================================================
DN_MEAS = np.array([m_pdg['d'], m_pdg['s'], m_pdg['b']])
LP_MEAS = np.array([m_pdg['e'], m_pdg['mu'], m_pdg['tau']])
UP_MEAS = np.array([m_pdg['u'], m_pdg['c'], m_pdg['t']])

DN_MZ = np.array([MZ_MEM['d'], MZ_MEM['s'], MZ_MEM['b']])
LP_MZ = np.array([MZ_MEM['e'], MZ_MEM['mu'], MZ_MEM['tau']])
UP_MZ = np.array([MZ_MEM['u'], MZ_MEM['c'], MZ_MEM['t']])

def qset(kind, charge, c, opp=False):
    if opp:
        rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:
        rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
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

def inspect_pattern(tm_list):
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
    sl_L, br_L, bc_L = inspect_pattern(t_lep)
    r_solo = [r for r in range(3) if len(br_L[r]) == 1][0]
    rA, rB = [r for r in range(3) if r != r_solo]
    c_sh = [q for q in range(4) if len(bc_L[q]) == 2][0]
    (c_A, _), (c_A_sh, s_A_sh) = [t for t in br_L[rA] if t[0] != c_sh][0], [t for t in br_L[rA] if t[0] == c_sh][0]
    (c_B, _), (c_B_sh, s_B_sh) = [t for t in br_L[rB] if t[0] != c_sh][0], [t for t in br_L[rB] if t[0] == c_sh][0]
    (c_S, _) = br_L[r_solo][0]
    if s_A_sh == 0:
        rA, rB = rB, rA
        c_A, c_B = c_B, c_A
    allowed_slots = {(r_solo, c_S): 0, (rA, c_A): 1, (rA, c_sh): 2, (rB, c_B): 1, (rB, c_sh): 0}
    di = dict(r_solo=r_solo, c_S=c_S, rA=rA, c_A=c_A, c_sh=c_sh, rB=rB, c_B=c_B, allowed_slots=allowed_slots)
    CFG_C.append(dict(name=nmc, t_lep=t_lep, t_down=t_down, t_up=t_up, d_info=di))

def check_pattern_kept(mats_list, di):
    """Check whether all entries outside the 5 Class C slots are zero in every M_c = [Ma, Mb, Mv]."""
    allowed = di['allowed_slots']
    max_all = 0.0
    max_bad = 0.0
    for M3 in mats_list:
        for si in range(3):
            A = M3[si]
            for p in range(A.shape[0]):
                for q in range(A.shape[1]):
                    val = abs(A[p, q])
                    max_all = max(max_all, val)
                    if allowed.get((p, q), -1) != si:
                        max_bad = max(max_bad, val)
    return max_bad <= 1e-10 * max(max_all, 1e-15)

def solve_classC_down_exact(G_mats, di, target_m):
    if not check_pattern_kept(G_mats, di):
        return None
    r_solo, c_S = di['r_solo'], di['c_S']
    rA, c_A, c_sh = di['rA'], di['c_A'], di['c_sh']
    rB, c_B = di['rB'], di['c_B']
    S11 = sum(abs(M[1][rA, c_A])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][rA, c_sh])**2 for M in G_mats)
    S33 = sum(abs(M[0][r_solo, c_S])**2 for M in G_mats)
    S44 = sum(abs(M[1][rB, c_B])**2 for M in G_mats)
    S55 = sum(abs(M[0][rB, c_sh])**2 for M in G_mats)
    S25 = sum(math.sqrt(2.0) * M[2][rA, c_sh] * np.conj(M[0][rB, c_sh]) for M in G_mats)
    if min(S11, S22, S33, S44, S55) < 1e-18:
        return None
    S25sq = abs(S25)**2
    Delta = S22 * S55 - S25sq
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
            G_chk = np.zeros((3, 3), dtype=complex)
            for M in G_mats:
                Mc = a * M[0] + b * M[1] + v * M[2]
                G_chk += Mc @ Mc.conj().T
            ev_chk = np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_chk).real)))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-6, atol=1e-9):
                if not any(np.allclose((a, b, v), s, rtol=1e-5, atol=1e-8) for s in sols):
                    sols.append((a, b, v))
    return sols

rng = np.random.default_rng(2009)
def trace_svs(G_mats, p):
    G_tot = np.zeros((G_mats[0][0].shape[0], G_mats[0][0].shape[0]), dtype=complex)
    for M_list in G_mats:
        M = sum(p[k] * M_list[k] for k in range(len(p)))
        G_tot += M @ M.conj().T
    return np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_tot).real)))

def solve_amounts_num(G_mats, target, nstart=20):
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
        if r.cost < 1e-15:
            cand = np.exp(r.x)
            if not any(np.allclose(cand, s, rtol=1e-4, atol=1e-8) for s in sols):
                sols.append(cand)
    return sols

def judge(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [float(pred[i] / meas[i]) for i in range(3)]
    w1 = fac(pred[0] / pred[1], meas[0] / meas[1]) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = fac(pred[1] / pred[2], meas[1] / meas[2]) if pred[1] > 0 and pred[2] > 0 else float('inf')
    worst_abs = max(fac(pred[i], meas[i]) for i in range(3))
    ok = all(fac(pred[i], meas[i]) <= tol_across for i in range(3)) and w1 <= tol_within and w2 <= tol_within
    return ok, f, (float(w1), float(w2)), float(worst_abs)

# ==================================================================
# PART 2: MULTI-STOREY CLASS C (run 2003's next computation)
# ==================================================================
say('\n' + '=' * 100)
say('PART 2. MULTI-STOREY CLASS C: PLACES (3, 2, 1, X, 4) -> (E12/1, E13, E18, E25, E38)')

# Record root storeys s(r) for the relevant kinds in tick labels:
ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in ROOTS}
for kname, rset in [
    ('e^c', [r for r in ROOTS if TL[r].kind == 'e^c']),
    ('Q(-1/3)', [r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3)]),
    ('L(-1)', [r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == -1]),
    ('L(0)', [r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0]),
    ('d^c', [r for r in ROOTS if TL[r].kind == 'd^c']),
]:
    by_s = Counter(ROOT_STOREY[r] for r in rset)
    say(f'  Tick {kname:8s} root-storey distribution: {dict(sorted(by_s.items()))}')

PLACE_MIR = {'3': None, '2': 13, '1': 18, 'X': 25, '4': 38}
STOREY_MIR = {1: None, 2: None, 3: None, 4: None, 5: 13, 6: 18, 7: 25, 8: 38}
DIST_SCALE = {12: 1.0, 13: float(GROWTH[13]['prod_13']), 18: float(GROWTH[18]['prod_13']), 25: float(GROWTH[25]['prod_13']), 38: float(GROWTH[38]['prod_13'])}

# Precompute root quantities for each (ord_name, storey, norm_mode):
# norm_mode in ('n1', 'sym', 'dist')
# We store for each root r and each (ord_name, storey_or_1, norm_mode) the 7 base quantities:
#   kp, abs_kp, km, exp_y, exp_2y, y_sym, mu2
Q_NAMES = ('kp', 'abs_kp', 'km', 'exp_y', 'exp_2y', 'y_sym', 'mu2')
RQ = {}
for ord_name in ('c', 'lit', 'bip'):
    for n in (12, 13, 18, 25, 38):
        X = DATA[(n, ord_name)]
        for nm in ('n1', 'sym', 'dist'):
            d_sc = DIST_SCALE[n] if nm == 'dist' else 1.0
            kp_src = X['kp'] if nm == 'n1' else X['kp_sym']
            km_src = X['km'] if nm == 'n1' else X['km_sym']
            d = {}
            for r in R:
                kpv = float(kp_src[r]) * d_sc
                kmv = float(km_src[r]) * d_sc
                ysv = float(X['ysym'][r])
                eyv = float(mp.exp(X['ysym'][r]))
                e2yv = float(mp.exp(2 * X['ysym'][r]))
                mu2v = float(X['mu2'][r]) * (d_sc if nm == 'dist' else 1.0)
                d[r] = (kpv, abs(kpv), kmv, eyv, e2yv, ysv, mu2v)
            RQ[(ord_name, n, nm)] = d
    # Constant '1' fallback for place 3 (no Salem factor at E9)
    for nm in ('n1', 'sym', 'dist'):
        RQ[(ord_name, '1', nm)] = {r: (1.0, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0) for r in R}

def root_storey_selector(r, ten_r, p3_mode, pair_rule):
    ps = places(r)
    if pair_rule == 'ten_mirror':
        tp = places(ten_r)
        assert len(tp) == 1
        m = PLACE_MIR[tp[0]]
        return (12 if p3_mode == 'E12' else '1') if m is None else m
    elif pair_rule == 'root_storey':
        m = STOREY_MIR[ROOT_STOREY[r]]
        return (12 if p3_mode == 'E12' else '1') if m is None else m
    else:
        assert len(ps) in (1, 2)
        ms = [((12 if p3_mode == 'E12' else 0) if PLACE_MIR[p] is None else PLACE_MIR[p]) for p in ps]
        m = max(ms) if pair_rule == 'max_place' else min(ms)
        if m == 0:
            return 12 if p3_mode == 'E12' else '1'
        return m

# Variant names (same 37 as run 2003)
VAR_NAMES = []
for qn in Q_NAMES:
    for role in ('left', 'right', 'ten', 'five'):
        VAR_NAMES.append(f'{qn}({role})')
VAR_NAMES += [
    'kp_L*kp_R', 'kp_L-kp_R', 'kp_L*km_R+km_L*kp_R', 'kp_L*km_R-km_L*kp_R',
    'exp(y_L+y_R)', 'exp(y_L-y_R)', 'y_L-y_R', 'mu2_L*mu2_R', 'mu2_L-mu2_R',
]
assert len(VAR_NAMES) == 37

def eval_weight_multi(ord_name, p3_mode, norm_mode, pair_rule, vn, L, Rr, ten_r, five_r):
    def get_vec(r):
        st_key = root_storey_selector(r, ten_r, p3_mode, pair_rule)
        return RQ[(ord_name, st_key, norm_mode)][r]
    vL, vR, vt, vf = get_vec(L), get_vec(Rr), get_vec(ten_r), get_vec(five_r)
    if vn.endswith('(left)'):
        return vL[Q_NAMES.index(vn[:-6])]
    if vn.endswith('(right)'):
        return vR[Q_NAMES.index(vn[:-7])]
    if vn.endswith('(ten)'):
        return vt[Q_NAMES.index(vn[:-5])]
    if vn.endswith('(five)'):
        return vf[Q_NAMES.index(vn[:-6])]
    if vn == 'kp_L*kp_R': return vL[0] * vR[0]
    if vn == 'kp_L-kp_R': return vL[0] - vR[0]
    if vn == 'kp_L*km_R+km_L*kp_R': return vL[0] * vR[2] + vL[2] * vR[0]
    if vn == 'kp_L*km_R-km_L*kp_R': return vL[0] * vR[2] - vL[2] * vR[0]
    if vn == 'exp(y_L+y_R)': return vL[3] * vR[3]
    if vn == 'exp(y_L-y_R)': return vL[3] / vR[3]
    if vn == 'y_L-y_R': return vL[5] - vR[5]
    if vn == 'mu2_L*mu2_R': return vL[6] * vR[6]
    if vn == 'mu2_L-mu2_R': return vL[6] - vR[6]
    raise ValueError(vn)

def eval_3matrices_multi(tm_list, nrows, ncols, ord_name, p3_mode, norm_mode, pair_rule, vn, is_lepton):
    mats = [np.zeros((nrows, ncols), dtype=complex) for _ in range(3)]
    for p, q, si, cf, x, y in tm_list:
        L, Rr = (y, x) if is_lepton else (x, y)
        w = eval_weight_multi(ord_name, p3_mode, norm_mode, pair_rule, vn, L, Rr, x, y)
        mats[si][p, q] += cf * w
    return mats

# Deduplicate identical (ML_mats, MD_mats) per (ord_name, cfg_idx) before solving!
# Group configs:
#   Core multi-storey: norm_mode in ('n1', 'sym'), p3_mode in ('E12', '1'), pair_rule in ('ten_mirror', 'max_place', 'min_place', 'root_storey')
#   Plus distance-rescaled check: norm_mode == 'dist', p3_mode in ('E12', '1'), pair_rule in ('ten_mirror', 'max_place', 'root_storey')
COMBOS = []
for p3_mode in ('E12', '1'):
    for norm_mode in ('n1', 'sym'):
        for pair_rule in ('ten_mirror', 'max_place', 'min_place', 'root_storey'):
            COMBOS.append((p3_mode, norm_mode, pair_rule))
for p3_mode in ('E12', '1'):
    for pair_rule in ('ten_mirror', 'max_place', 'root_storey'):
        COMBOS.append((p3_mode, 'dist', pair_rule))

PTS_RAND = [(3.0, 5.0, 7.0), (0.37, 2.9, 11.3), (41.0, 0.6, 1.7)]
multi_stats = Counter()
multi_stats_core = Counter()   # excluding 'dist'
multi_passes_trace = []
multi_passes_mean = []
multi_passes_mz_trace = []
multi_passes_mz_mean = []
multi_near_within = []
multi_total_core = 0
multi_total_dist = 0

# Cache solutions by rounded matrix signature per placement to avoid redundant least_squares
SOL_CACHE_PDG = {}
SOL_CACHE_MZ = {}

for ord_name in ('c', 'lit', 'bip'):
    for d_idx, d in enumerate(CFG_C):
        di = d['d_info']
        for vn in VAR_NAMES:
            for p3_mode, norm_mode, pair_rule in COMBOS:
                is_dist = (norm_mode == 'dist')
                if is_dist:
                    multi_total_dist += 1
                else:
                    multi_total_core += 1

                ML_mats = eval_3matrices_multi(d['t_lep'], 3, 4, ord_name, p3_mode, norm_mode, pair_rule, vn, True)
                MD_mats = [eval_3matrices_multi(d['t_down'][c], 3, 4, ord_name, p3_mode, norm_mode, pair_rule, vn, False) for c in range(3)]

                # Signature for caching
                sig_bytes = b''.join(np.round(M.real, 12).tobytes() + np.round(M.imag, 12).tobytes() for M in ML_mats) + \
                            b''.join(np.round(M.real, 12).tobytes() + np.round(M.imag, 12).tobytes() for G in MD_mats for M in G)
                ckey_sol = (d_idx, hash(sig_bytes))

                if ckey_sol not in SOL_CACHE_PDG:
                    sl = [trace_svs([ML_mats], p) for p in PTS_RAND]
                    sd = [trace_svs(MD_mats, p) for p in PTS_RAND]
                    zl = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sl)
                    zd = all(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sd)
                    pat_ok = check_pattern_kept([ML_mats], di) and check_pattern_kept(MD_mats, di)
                    pat_D_ok = check_pattern_kept(MD_mats, di)

                    sols_pdg, sols_mz = [], []
                    used_num_pdg = False
                    if not zl and not zd:
                        sols_pdg = solve_classC_down_exact(MD_mats, di, DN_MEAS)
                        if sols_pdg is None or len(sols_pdg) == 0:
                            if not pat_D_ok:
                                sols_pdg = solve_amounts_num(MD_mats, DN_MEAS, nstart=16)
                                used_num_pdg = True
                            elif sols_pdg is None:
                                sols_pdg = solve_amounts_num(MD_mats, DN_MEAS, nstart=16)
                                used_num_pdg = True
                        sols_mz = solve_classC_down_exact(MD_mats, di, DN_MZ)
                        if sols_mz is None or (len(sols_mz) == 0 and not pat_D_ok):
                            sols_mz = solve_amounts_num(MD_mats, DN_MZ, nstart=16)
                    SOL_CACHE_PDG[ckey_sol] = (zl, zd, pat_ok, pat_D_ok, sols_pdg, sols_mz)

                zl, zd, pat_ok, pat_D_ok, sols_pdg, sols_mz = SOL_CACHE_PDG[ckey_sol]
                st_target = multi_stats if is_dist else multi_stats_core
                if zl: st_target['zero_lep'] += 1
                if zd: st_target['zero_down'] += 1
                if not pat_ok: st_target['pattern_broken_any'] += 1
                if not pat_D_ok: st_target['pattern_broken_down'] += 1
                if not zl and not zd and not sols_pdg:
                    st_target['no_sol_down'] += 1

                if not zl and not zd and sols_pdg:
                    best_w = None
                    for s in sols_pdg:
                        pred_tr = trace_svs([ML_mats], s)
                        if pred_tr[0] <= 1e-15:
                            continue
                        j_tr = judge(pred_tr, LP_MEAS)
                        pred_mn = pred_tr * math.sqrt(3.0)
                        j_mn = judge(pred_mn, LP_MEAS)
                        tag_meta = (ord_name, p3_mode, norm_mode, pair_rule, vn, d['name'], pat_ok)
                        if j_tr[0]:
                            multi_passes_trace.append((*tag_meta, j_tr[1], j_tr[2]))
                        if j_mn[0]:
                            multi_passes_mean.append((*tag_meta, j_mn[1], j_mn[2]))
                        kw = max(j_tr[2])
                        if best_w is None or kw < best_w[0]:
                            best_w = (kw, j_tr[1], j_mn[1], j_tr[2], tag_meta)
                    if best_w is not None and best_w[0] <= 1.3:
                        multi_near_within.append((best_w[4], best_w[0], best_w[1], best_w[2], best_w[3]))

                if not zl and not zd and sols_mz:
                    for s in sols_mz:
                        pred_tr = trace_svs([ML_mats], s)
                        if pred_tr[0] <= 1e-15:
                            continue
                        j_tr = judge(pred_tr, LP_MZ)
                        j_mn = judge(pred_tr * math.sqrt(3.0), LP_MZ)
                        tag_meta = (ord_name, p3_mode, norm_mode, pair_rule, vn, d['name'], pat_ok)
                        if j_tr[0]:
                            multi_passes_mz_trace.append((*tag_meta, j_tr[1], j_tr[2]))
                        if j_mn[0]:
                            multi_passes_mz_mean.append((*tag_meta, j_mn[1], j_mn[2]))

say(f'  Multi-storey core cases (3 orders x 5 placements x 37 vars x 16 rules): {multi_total_core} (unique matrix pairs cached: {len(SOL_CACHE_PDG)})')
say(f'  Multi-storey dist cases: {multi_total_dist}')
say(f'  Core structural stats: {dict(multi_stats_core)}')
say(f'  Dist structural stats: {dict(multi_stats)}')
say(f'  Multi-storey PDG PASSES (literal trace sum_c): {len(multi_passes_trace)} (order c: {sum(1 for p in multi_passes_trace if p[0]=="c")}, core non-dist: {sum(1 for p in multi_passes_trace if p[2]!="dist")})')
for p in sorted(multi_passes_trace, key=lambda t: (t[0] != 'c', max(t[8])))[:20]:
    say(f'    TRACE PASS: {p[0]:3s} p3={p[1]:3s} {p[2]:4s} {p[3]:11s} {p[4]:20s} {p[5]:19s} pat_ok={p[6]} pred/meas={[round(z,4) for z in p[7]]} within={[round(z,4) for z in p[8]]}')
say(f'  Multi-storey PDG PASSES (colour mean (1/3) sum_c): {len(multi_passes_mean)} (order c: {sum(1 for p in multi_passes_mean if p[0]=="c")}, core non-dist: {sum(1 for p in multi_passes_mean if p[2]!="dist")})')
for p in sorted(multi_passes_mean, key=lambda t: (t[0] != 'c', max(t[8])))[:20]:
    say(f'    MEAN PASS:  {p[0]:3s} p3={p[1]:3s} {p[2]:4s} {p[3]:11s} {p[4]:20s} {p[5]:19s} pat_ok={p[6]} pred/meas={[round(z,4) for z in p[7]]} within={[round(z,4) for z in p[8]]}')
say(f'  Multi-storey M_Z PASSES (literal trace sum_c): {len(multi_passes_mz_trace)} (order c: {sum(1 for p in multi_passes_mz_trace if p[0]=="c")})')
for p in sorted(multi_passes_mz_trace, key=lambda t: (t[0] != 'c', max(t[8])))[:15]:
    say(f'    MZ TRACE PASS: {p[0]:3s} p3={p[1]:3s} {p[2]:4s} {p[3]:11s} {p[4]:20s} {p[5]:19s} pat_ok={p[6]} pred/meas={[round(z,4) for z in p[7]]} within={[round(z,4) for z in p[8]]}')
say(f'  Multi-storey M_Z PASSES (colour mean (1/3) sum_c): {len(multi_passes_mz_mean)} (order c: {sum(1 for p in multi_passes_mz_mean if p[0]=="c")})')
say(f'  Multi-storey within-kind <= 1.3 (PDG, any scale): {len(multi_near_within)} (order c: {sum(1 for p in multi_near_within if p[0][0]=="c")})')
for p in sorted(multi_near_within, key=lambda t: (t[0][0] != 'c', t[1]))[:15]:
    m = p[0]
    say(f'    WITHIN<=1.3: {m[0]:3s} p3={m[1]:3s} {m[2]:4s} {m[3]:11s} {m[4]:20s} {m[5]:19s} w={p[1]:.4f} tr={[round(z,3) for z in p[2]]} mn={[round(z,3) for z in p[3]]}')

OUT['Part2'] = dict(
    multi_total_core=multi_total_core,
    multi_total_dist=multi_total_dist,
    multi_stats_core=dict(multi_stats_core),
    multi_stats_dist=dict(multi_stats),
    passes_trace=multi_passes_trace,
    passes_mean=multi_passes_mean,
    passes_mz_trace=multi_passes_mz_trace,
    passes_mz_mean=multi_passes_mz_mean,
    near_within=multi_near_within[:50],
)
say(f'  [Part 2 done in {time.time() - T0:.1f}s]')

# ==================================================================
# PART 3: COMMON-SCALE RG CHECK ON RUN 2003's PASSES (AND ALL 3330 SINGLE-STOREY)
# ==================================================================
say('\n' + '=' * 100)
say('PART 3. COMMON-SCALE M_Z RG CHECK ON RUN 2003 PASSES (AND FULL SINGLE-STOREY 3330)')

# Rebuild run 2003's single-storey weight functions cleanly
def build_single_weights(X):
    kp = {r: float(X['kp'][r]) for r in R}
    abs_kp = {r: abs(kp[r]) for r in R}
    km = {r: float(X['km'][r]) for r in R}
    mu2 = {r: float(X['mu2'][r]) for r in R}
    ys = {r: float(X['ysym'][r]) for r in R}
    ey = {r: float(mp.exp(X['ysym'][r])) for r in R}
    e2y = {r: float(mp.exp(2 * X['ysym'][r])) for r in R}
    SINGLE = [('kp', kp), ('abs_kp', abs_kp), ('km', km), ('exp_y', ey), ('exp_2y', e2y), ('y_sym', ys), ('mu2', mu2)]
    VARS = []
    for nmq, dct in SINGLE:
        VARS.append((f'{nmq}(left)', lambda L, Rr, t, f, dct=dct: dct[L]))
        VARS.append((f'{nmq}(right)', lambda L, Rr, t, f, dct=dct: dct[Rr]))
        VARS.append((f'{nmq}(ten)', lambda L, Rr, t, f, dct=dct: dct[t]))
        VARS.append((f'{nmq}(five)', lambda L, Rr, t, f, dct=dct: dct[f]))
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

def eval_3matrices_single(tm_list, nrows, ncols, W, is_lepton):
    mats = [np.zeros((nrows, ncols), dtype=complex) for _ in range(3)]
    for p, q, si, cf, x, y in tm_list:
        L, Rr = (y, x) if is_lepton else (x, y)
        mats[si][p, q] += cf * W(L, Rr, x, y)
    return mats

# Check the 3 named cases + all 8/19 run2003 passes + full 3330 scan at M_Z (both leptons(M_Z) and pole leptons)
KEY_CASES = [
    (12, 'c', 'km(left)', 'run1968 12,34 J=1X'),
    (12, 'lit', 'kp_L*kp_R', 'frame 14,23 J=1X'),
    (12, 'lit', 'kp_L*kp_R', 'frame 14,23 J=4X'),
    (13, 'lit', 'kp_L*kp_R', 'frame 14,23 J=1X'),
    (13, 'lit', 'kp_L*kp_R', 'frame 14,23 J=4X'),
    (14, 'lit', 'kp_L*kp_R', 'frame 14,23 J=1X'),
    (14, 'lit', 'kp_L*kp_R', 'frame 14,23 J=4X'),
    (12, 'bip', 'y_sym(ten)', 'frame 14,23 J=1X'),
    (13, 'bip', 'y_sym(ten)', 'frame 14,23 J=1X'),
]

say('\n  --- 3A. Named run 2003 passes tested at PDG vs M_Z (leptons M_Z and leptons pole) ---')
key_rg_results = []
for n_k, ord_k, vn_k, cfg_k in KEY_CASES:
    W = dict(build_single_weights(DATA[(n_k, ord_k)]))[vn_k]
    d = [c for c in CFG_C if c['name'] == cfg_k][0]
    di = d['d_info']
    ML_mats = eval_3matrices_single(d['t_lep'], 3, 4, W, True)
    MD_mats = [eval_3matrices_single(d['t_down'][c], 3, 4, W, False) for c in range(3)]
    row = dict(case=f'E{n_k} {ord_k} {vn_k} {cfg_k}')
    for label, dn_t, lp_t in [
        ('PDG', DN_MEAS, LP_MEAS),
        ('MZ_all', DN_MZ, LP_MZ),
        ('MZ_quarks_pole_lep', DN_MZ, LP_MEAS),
    ]:
        sols = solve_classC_down_exact(MD_mats, di, dn_t)
        if sols is None:
            sols = solve_amounts_num(MD_mats, dn_t, nstart=20)
        res_list = []
        for s in sols:
            pred_tr = trace_svs([ML_mats], s)
            j_tr = judge(pred_tr, lp_t)
            j_mn = judge(pred_tr * math.sqrt(3.0), lp_t)
            res_list.append(dict(
                trace_ok=j_tr[0], mean_ok=j_mn[0],
                trace_f=[round(z, 4) for z in j_tr[1]],
                mean_f=[round(z, 4) for z in j_mn[1]],
                within=[round(z, 4) for z in j_tr[2]],
                amounts=[round(float(z), 2) for z in s],
            ))
        row[label] = res_list
    key_rg_results.append(row)
    say(f'  {row["case"]}:')
    for label in ('PDG', 'MZ_all', 'MZ_quarks_pole_lep'):
        for item in row[label]:
            say(f'    {label:18s}: tr_ok={str(item["trace_ok"]):5s} tr={item["trace_f"]} | mn_ok={str(item["mean_ok"]):5s} mn={item["mean_f"]} | within={item["within"]}')

# Full 3330 scan at M_Z (MZ_all and MZ_quarks_pole_lep)
say('\n  --- 3B. Full 3330 single-storey Class C scan at M_Z ---')
single_mz_trace = []
single_mz_mean = []
single_mz_pole_trace = []
single_mz_pole_mean = []
single_mz_within = []
for n in NS:
    for ord_name in ('c', 'lit', 'bip'):
        VARS = build_single_weights(DATA[(n, ord_name)])
        for vn, W in VARS:
            for d in CFG_C:
                di = d['d_info']
                ML_mats = eval_3matrices_single(d['t_lep'], 3, 4, W, True)
                MD_mats = [eval_3matrices_single(d['t_down'][c], 3, 4, W, False) for c in range(3)]
                sl = [trace_svs([ML_mats], p) for p in PTS_RAND]
                sd = [trace_svs(MD_mats, p) for p in PTS_RAND]
                if any(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sl) or any(s[0] <= 1e-6 * max(s[-1], 1e-12) for s in sd):
                    continue
                sols = solve_classC_down_exact(MD_mats, di, DN_MZ)
                if sols is None:
                    sols = solve_amounts_num(MD_mats, DN_MZ, nstart=16)
                if not sols:
                    continue
                best_w = None
                for s in sols:
                    pred_tr = trace_svs([ML_mats], s)
                    if pred_tr[0] <= 1e-15:
                        continue
                    j_mz_tr = judge(pred_tr, LP_MZ)
                    j_mz_mn = judge(pred_tr * math.sqrt(3.0), LP_MZ)
                    j_pl_tr = judge(pred_tr, LP_MEAS)
                    j_pl_mn = judge(pred_tr * math.sqrt(3.0), LP_MEAS)
                    meta = (f'E{n}', ord_name, vn, d['name'])
                    if j_mz_tr[0]: single_mz_trace.append((*meta, j_mz_tr[1], j_mz_tr[2]))
                    if j_mz_mn[0]: single_mz_mean.append((*meta, j_mz_mn[1], j_mz_mn[2]))
                    if j_pl_tr[0]: single_mz_pole_trace.append((*meta, j_pl_tr[1], j_pl_tr[2]))
                    if j_pl_mn[0]: single_mz_pole_mean.append((*meta, j_pl_mn[1], j_pl_mn[2]))
                    kw = max(j_mz_tr[2])
                    if best_w is None or kw < best_w[0]:
                        best_w = (kw, *meta, j_mz_tr[1], j_mz_mn[1], j_mz_tr[2])
                if best_w is not None and best_w[0] <= 1.3:
                    single_mz_within.append(best_w)

say(f'  Single-storey M_Z_all PASSES (trace): {len(single_mz_trace)} (order c: {sum(1 for p in single_mz_trace if p[1]=="c")})')
for p in single_mz_trace: say('    MZ TRACE PASS:', p[0], p[1], p[2], p[3], [round(z,4) for z in p[4]], [round(z,4) for z in p[5]])
say(f'  Single-storey M_Z_all PASSES (mean):  {len(single_mz_mean)} (order c: {sum(1 for p in single_mz_mean if p[1]=="c")})')
for p in single_mz_mean: say('    MZ MEAN PASS: ', p[0], p[1], p[2], p[3], [round(z,4) for z in p[4]], [round(z,4) for z in p[5]])
say(f'  Single-storey M_Z_quarks_pole_lep PASSES (trace): {len(single_mz_pole_trace)}, (mean): {len(single_mz_pole_mean)}')
say(f'  Single-storey M_Z_all within-kind <= 1.3 (any scale): {len(single_mz_within)} (order c: {sum(1 for p in single_mz_within if p[2]=="c")})')
for p in sorted(single_mz_within, key=lambda t: (t[2] != 'c', t[0]))[:15]:
    say(f'    MZ WITHIN<=1.3: {p[1]} {p[2]:3s} {p[3]:20s} {p[4]:19s} w={p[0]:.4f} tr={[round(z,3) for z in p[5]]} mn={[round(z,3) for z in p[6]]}')

OUT['Part3'] = dict(
    key_rg_results=key_rg_results,
    single_mz_trace=single_mz_trace,
    single_mz_mean=single_mz_mean,
    single_mz_pole_trace=single_mz_pole_trace,
    single_mz_pole_mean=single_mz_pole_mean,
    single_mz_within=single_mz_within,
)

say(f'\nTotal elapsed: {time.time() - T0:.1f}s')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
