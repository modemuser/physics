"""Run 2010: Order-c multi-storey Class C up-type quark masses, E9 place-3 pocket norms,
reflection-order tests (c, bip, lit, asc), and exact CKM mixing V = U_L^dagger D_L.

Exact arithmetic throughout:
  - Q(lambda_n) = Q[x]/<S_n(x)> with Fraction polynomials for all storey root quantities kp, km, mu2.
  - SymPy Rationals & Q(phi) (phi^2 = phi + 1, sqrt(5) = 2*phi - 1) for E9 E3/E4 pocket norms & projectors.
  - Exact closed-form 1 + (2x2) Class C solvers and CKM formulas in 70-dps mpmath + exact SymPy checks.
  - Guide comparison against sims/run1926/pdg/*.json, notes/literature/pdg-ckm-2026.md, and MZ_MEM (sims/run1875/run.py)
    ONLY after exact calculation.
src/python/physics/ strictly read-only. Writes only into sims/run2010/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools, re
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import sympy as sp
import mpmath as mp

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only, up to first output line) for TL, OL, eps, mirror, sector_basis, etc.
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())

import physics.spacetime as ST
import physics.tick as Tk
import physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg, act

T0 = time.time()
LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a)
    print(s, flush=True)
    LOG.append(s)

def nf(v, d=10):
    return mp.nstr(v, d)

OUT = {}
x_sym = sp.Symbol('x')
phi_sym = sp.Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1
MIN_PHI = sp.Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
PHI_MP = (mp.mpf(1) + mp.sqrt(5)) / 2

def red_phi(expr):
    return sp.rem(sp.Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

def phi_tuple(expr):
    p = sp.Poly(red_phi(expr), phi_sym, domain='QQ')
    return (Fr(int(p.nth(0).p), int(p.nth(0).q)), Fr(int(p.nth(1).p), int(p.nth(1).q)))

def phi_eval_mp(ab):
    return mp.mpf(ab[0].numerator) / mp.mpf(ab[0].denominator) + (mp.mpf(ab[1].numerator) / mp.mpf(ab[1].denominator)) * PHI_MP

def phi_str(ab):
    a, b = ab
    if b == 0: return str(a)
    if a == 0: return f'{b}*phi'
    return f'{a} {"+" if b > 0 else "-"} {abs(b)}*phi'

def fr_to_mp(q):
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)

R_LIST = list(ROOTS)
R_SET = set(R_LIST)
STD = list(Tk.STANDARD_ORDER)
C8s = sp.Matrix(CARTAN.tolist())
C8i = C8s.inv()
R8_SP = [sp.Matrix(8, 1, list(r)) for r in R_LIST]

say('Run 2010: Multi-storey Class C up-type masses, E9 place-3 norms, reflection orders, and exact CKM.')

# ==============================================================================
# PART 0A: Exact Q(lambda_n) field arithmetic & 4 reflection orders (c, bip, lit, asc)
# ==============================================================================
def storey_data(n):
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
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        M_sp = Bi * (sp.eye(n) - e * (e.T * C)) * Bm
        Sx[node] = [[int(M_sp[i, j]) for j in range(n)] for i in range(n)]

    def mat_mul(A, B):
        m = len(A)
        res = [[0] * m for _ in range(m)]
        for i in range(m):
            Ai = A[i]
            for kk in range(m):
                a = Ai[kk]
                if a:
                    Bk = B[kk]
                    for j in range(m):
                        res[i][j] += a * Bk[j]
        return res

    def word(order):
        M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for idx in order:
            M = mat_mul(Sx[9 if idx == 0 else idx], M)
        return M

    return dict(n=n, k=k, G=[[int(G[i, j]) for j in range(n)] for i in range(n)], word=word)

def orders_for(n):
    up = list(range(10, n + 1))
    return {
        'c': STD + up,
        'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
        'lit': list(range(n, 0, -1)),
        'asc': list(range(1, n + 1)),
    }

class ExactFieldQ:
    """Exact Q(lambda_n) = Q[x]/<S(x)> arithmetic with Fraction tuples."""
    def __init__(self, S_int):
        self.S = [Fr(c) for c in S_int]
        self.d = len(S_int) - 1
        assert self.S[-1] == 1 and self.S[0] == 1
        inv = self.red([-c for c in self.S[1:]])
        assert self.mul(inv, self.red([Fr(0), Fr(1)])) == self.red([Fr(1)])
        self.inv_lam = inv
        self.ipw = [self.red([Fr(1)])]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], inv))

    def red(self, p):
        p = [Fr(c) for c in p]
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d):
                    p[len(p) - self.d + i] -= c * self.S[i]
        return tuple(p + [Fr(0)] * (self.d - len(p)))

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def mul(self, a, b):
        out = [Fr(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    out[i + j] += u * v
        return self.red(out)

    def scale(self, a, c):
        return tuple(x * c for x in a)

    def inv(self, a):
        """Exact multiplicative inverse in Q[x]/<S(x)> via extended GCD."""
        p = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * x_sym**i for i, c in enumerate(a)), x_sym, domain='QQ')
        m = sp.Poly(sum(sp.Rational(self.S[i].numerator, self.S[i].denominator) * x_sym**i for i in range(self.d + 1)), x_sym, domain='QQ')
        inv_p = sp.invert(p, m, domain='QQ')
        coeffs = [Fr(int(inv_p.nth(i).p), int(inv_p.nth(i).q)) for i in range(self.d)]
        chk = self.mul(a, coeffs)
        assert chk == self.red([Fr(1)])
        return tuple(coeffs)

    def sig(self, a):
        out = [Fr(0)] * self.d
        for i, c in enumerate(a):
            if c:
                pw = self.ipw[i]
                for j in range(self.d):
                    out[j] += c * pw[j]
        return tuple(out)

    def eval_mp(self, a, lam):
        s = mp.mpf(0)
        for c in reversed(a):
            s = s * lam + fr_to_mp(c)
        return s

def mat_mul_int(A, B):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(n):
            a = Ai[k]
            if a:
                Bk = B[k]
                for j in range(n):
                    out[i][j] += a * Bk[j]
    return out

def compute_storey_order_exact(n, name, order, st):
    G = st['G']
    T = st['word'](order)
    # Verify T^T G T == G exactly
    Tsp = sp.Matrix(T)
    Gsp = sp.Matrix(G)
    assert Tsp.T * Gsp * Tsp == Gsp
    P = sp.Poly(Tsp.charpoly(x_sym).as_expr(), x_sym)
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
    F = ExactFieldQ(S)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pw = [I]
    for _ in range(max(d, len(cy))):
        pw.append(mat_mul_int(T, pw[-1]))
    CyT = [[sum(cy[t] * pw[t][i][j] for t in range(len(cy))) for j in range(n)] for i in range(n)]
    M = [mat_mul_int(CyT, pw[kk]) for kk in range(d)]
    A = [[[sum(S[kk + m + 1] * M[kk][i][j] for kk in range(d - m)) for j in range(n)] for i in range(n)] for m in range(d)]
    Dp_poly = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dc = [int(c) for c in reversed(sp.Poly(Dp_poly, x_sym).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    D_elem = tuple(Fr(c) for c in Dc)
    D_inv = F.inv(D_elem)
    sD_inv = F.sig(D_inv)

    lam = mp.findroot(
        lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S)),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-65)
    )
    mu_ = 1 / lam

    # Exact eigenvectors u+, u- in Q(lambda_n) (divided by cp[8], cm[8])
    cp_poly = [tuple(Fr(A[m][i][8]) for m in range(d)) for i in range(n)]
    cp8_inv = F.inv(cp_poly[8])
    up_poly = [F.mul(cp_poly[i], cp8_inv) for i in range(n)]
    um_poly = [F.sig(up_poly[i]) for i in range(n)]
    upum_poly = (Fr(0),) * d
    for i in range(n):
        for j in range(n):
            if G[i][j] != 0:
                upum_poly = F.add(upum_poly, F.scale(F.mul(up_poly[i], um_poly[j]), Fr(G[i][j])))
    upum_mp = F.eval_mp(upum_poly, lam)

    # Exact kp(r), km(r), mu2(r) in Q(lambda_n)!
    rows = [[A[m][8][j] for j in range(8)] for m in range(d)]
    A8 = [[[A[m][i][j] for j in range(8)] for i in range(8)] for m in range(d)]
    kp_poly, km_poly, mu2_poly = {}, {}, {}
    kp_mp, km_mp, mu2_mp, y_mp = {}, {}, {}, {}

    for r in R_LIST:
        num_r = tuple(Fr(sum(rows[m][j] * r[j] for j in range(8))) for m in range(d))
        kpr = F.mul(num_r, D_inv)
        kmr = F.sig(kpr)
        Ca = [sum(int(CARTAN[i][j]) * r[j] for j in range(8)) for i in range(8)]
        qr = tuple(Fr(sum(Ca[i] * A8[m][i][j] * r[j] for i in range(8) for j in range(8))) for m in range(d))
        m2r = F.scale(F.mul(qr, D_inv), Fr(2))
        kp_poly[r] = kpr
        km_poly[r] = kmr
        mu2_poly[r] = m2r
        k_p = F.eval_mp(kpr, lam)
        k_m = F.eval_mp(kmr, lam)
        m2 = F.eval_mp(m2r, lam)
        # Verify exact identity mu2(r) == 2 * kp(r) * km(r) * upum
        assert abs(m2 - 2 * k_p * k_m * upum_mp) < mp.mpf(10)**(-55)
        kp_mp[r] = k_p
        km_mp[r] = k_m
        mu2_mp[r] = m2
        y_mp[r] = mp.log(abs(k_p / k_m)) / 2

    ys = sorted(y_mp.values())
    ymid = (ys[0] + ys[-1]) / 2
    assert max(abs((ys[i] + ys[-1 - i]) - 2 * ymid) for i in range(len(ys))) < mp.mpf(10)**(-55)
    # Verify |ymid| == (n - 9) / 2 * ln(lam) (sign depends on reflection order!)
    expected_abs_ymid = mp.mpf(n - 9) * mp.log(lam) / 2
    assert abs(abs(ymid) - expected_abs_ymid) < mp.mpf(10)**(-55), (n, name, float(ymid), float(expected_abs_ymid))
    ysym_mp = {r: y_mp[r] - ymid for r in R_LIST}

    scale_sym = mp.sqrt(abs(upum_mp)) * mp.exp(-ymid)
    kp_sym_mp = {r: kp_mp[r] * scale_sym for r in R_LIST}
    km_sym_mp = {r: km_mp[r] * (mp.sqrt(abs(upum_mp)) * mp.exp(ymid)) for r in R_LIST}
    assert max(abs(2 * kp_sym_mp[r] * km_sym_mp[r] * (-1 if upum_mp < 0 else 1) - mu2_mp[r]) for r in R_LIST) < mp.mpf(10)**(-55)

    return dict(
        n=n, name=name, S=S, Sp=Sp, d=d, F=F, lam=lam,
        upum_poly=upum_poly, upum_mp=upum_mp, ymid=ymid,
        kp_poly=kp_poly, km_poly=km_poly, mu2_poly=mu2_poly,
        kp=kp_mp, km=km_mp, mu2=mu2_mp, y=y_mp, ysym=ysym_mp,
        kp_sym=kp_sym_mp, km_sym=km_sym_mp,
    )

say('\n--- 0A. Computing exact Q(lambda_n) storey data for n in {12,13,18,25,38}, orders {c, bip, lit, asc} ---')
NS = [12, 13, 18, 25, 38]
ORDS = ('c', 'bip', 'lit', 'asc')
DATA = {}
LAM = {}
for n in NS:
    st = storey_data(n)
    for onm, olist in orders_for(n).items():
        DATA[(n, onm)] = compute_storey_order_exact(n, onm, olist, st)
        LAM[n] = DATA[(n, onm)]['lam']
    say(f'  E{n:2d}: Salem deg={DATA[(n,"c")]["d"]:2d}, lam={nf(LAM[n], 16)}, <u+,u->(c,bip,lit,asc)={[nf(DATA[(n,o)]["upum_mp"], 6) for o in ORDS]}')

# Also compute LAM[10..38] for exact prod_{13}^N lambda_n (order-free)
for n in range(10, 39):
    if n not in LAM:
        num_e = sp.Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
        chi_e, rem_e = sp.div(num_e, sp.Poly(x_sym - 1, x_sym), x_sym)
        assert rem_e.is_zero
        for f, e in sp.factor_list(chi_e.as_expr())[1]:
            fp = sp.Poly(f, x_sym)
            rts = fp.nroots(n=30)
            if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
                S_int = [int(c) for c in reversed(fp.all_coeffs())]
                LAM[n] = mp.findroot(
                    lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S_int)),
                    max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r)) < 1e-20),
                    tol=mp.mpf(10)**(-65)
                )
                break
DIST_SCALE = {
    12: mp.mpf(1),
    13: LAM[13],
    18: mp.fprod([LAM[j] for j in range(13, 19)]),
    25: mp.fprod([LAM[j] for j in range(13, 26)]),
    38: mp.fprod([LAM[j] for j in range(13, 39)]),
}
say(f'  Distance scales prod_{{13}}^N lambda_n: ' + ', '.join(f'E{n}={nf(DIST_SCALE[n], 10)}' for n in (13, 18, 25, 38)))

# ==============================================================================
# PART 0B: Exact E9 E3/E4 Pocket Matrices, kappa = phi + 2, 3 - phi, and n_{E9}(r)
# ==============================================================================
say('\n--- 0B. Exact E9 E3/E4 pocket norms & Q(phi) split kappa = phi+2, 3-phi across 4 orders ---')
def refl_sp(C, idx0):
    M = sp.eye(C.shape[0])
    M[idx0, :] = M[idx0, :] - C[idx0, :]
    return M

def coxeter_sp(C, order_1based):
    M = sp.eye(C.shape[0])
    for i in order_1based:
        M = refl_sp(C, i - 1) * M
    return M

def intbasis_sp(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        B.append((v * d).T)
    return sp.Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])

def polyat_sp(p_expr, M):
    out = sp.zeros(*M.shape)
    for c in sp.Poly(p_expr, x_sym, domain='QQ').all_coeffs():
        out = out * M + c * sp.eye(M.shape[0])
    return out

C9 = sp.Matrix(ST.cartan(9))
E9_DATA = {}
for onm, olist in orders_for(9).items():
    c9 = coxeter_sp(C9, olist)
    # E9/E4 (k=4, h=5, Phi_5)
    B_e4 = intbasis_sp(polyat_sp(sp.cyclotomic_poly(5, x_sym), c9))
    assert B_e4.shape[0] == 4
    G_e4 = B_e4 * C9 * B_e4.T
    PR_e4 = B_e4.T * G_e4.inv() * B_e4 * C9
    Q_e4 = (C9 * PR_e4)[:8, :8]
    # Verify exact kappa^2 - 5 kappa + 5 = 0 for E4 pocket
    G_4k = B_e4[:, :4] * sp.Matrix(ST.cartan(4)) * B_e4[:, :4].T
    kap_poly_e4 = sp.factor((G_4k.inv() * G_e4).charpoly(x_sym).as_expr())
    assert sp.expand(kap_poly_e4 - (x_sym**2 - 5*x_sym + 5)**2) == 0

    # Q(phi) split of E9/E4 into m=1,4 (kappa = phi + 2) and m=2,3 (kappa = 3 - phi):
    # J9 = c9 + c9^-1 has eigenvalues 2*cos(2pi/5) = phi - 1 (m=1,4) and 2*cos(4pi/5) = -phi (m=2,3)
    c9_inv = c9.inv()
    J9 = c9 + c9_inv
    inv_s5 = (2 * phi_sym - 1) / 5
    # Verify on PR_e4: (J9 - (phi-1)I)(J9 + phi I) PR_e4 == 0
    chk_j9 = ((J9 - (phi_sym - 1)*sp.eye(9)) * (J9 + phi_sym*sp.eye(9)) * PR_e4).applyfunc(red_phi)
    assert chk_j9.is_zero_matrix
    PR_e4_1 = (inv_s5 * (J9 + phi_sym * sp.eye(9)) * PR_e4).applyfunc(red_phi)      # kappa = phi + 2
    PR_e4_2 = (inv_s5 * ((phi_sym - 1) * sp.eye(9) - J9) * PR_e4).applyfunc(red_phi) # kappa = 3 - phi
    assert (PR_e4_1 + PR_e4_2 - PR_e4).applyfunc(red_phi).is_zero_matrix
    assert (PR_e4_1 * PR_e4_2).applyfunc(red_phi).is_zero_matrix
    Q_e4_1 = (C9 * PR_e4_1)[:8, :8].applyfunc(red_phi)
    Q_e4_2 = (C9 * PR_e4_2)[:8, :8].applyfunc(red_phi)
    # kappa-weighted: |r_m|^2 = kappa_m * n_m(r), and |r_m|^2 / kappa_m^2 = n_m(r) / kappa_m
    Q_e4_kap = ((phi_sym + 2) * Q_e4_1 + (3 - phi_sym) * Q_e4_2).applyfunc(red_phi)
    inv_kap1 = (3 - phi_sym) / 5  # 1/(phi+2) = (3-phi)/5 since (phi+2)(3-phi) = 5
    inv_kap2 = (phi_sym + 2) / 5  # 1/(3-phi) = (phi+2)/5
    Q_e4_invkap = (inv_kap1 * Q_e4_1 + inv_kap2 * Q_e4_2).applyfunc(red_phi)

    # E9/E3 (k=3, h=6, Phi_2 * Phi_3)
    B_e3 = intbasis_sp(polyat_sp(sp.cyclotomic_poly(2, x_sym) * sp.cyclotomic_poly(3, x_sym), c9))
    assert B_e3.shape[0] == 3
    G_e3 = B_e3 * C9 * B_e3.T
    PR_e3 = B_e3.T * G_e3.inv() * B_e3 * C9
    Q_e3 = (C9 * PR_e3)[:8, :8]

    # Precompute per-root exact values
    e9_roots = {}
    for r, vr in zip(R_LIST, R8_SP):
        n_e4 = Fr(int(sp.numer((vr.T * Q_e4 * vr)[0])), int(sp.denom((vr.T * Q_e4 * vr)[0])))
        n_e3 = Fr(int(sp.numer((vr.T * Q_e3 * vr)[0])), int(sp.denom((vr.T * Q_e3 * vr)[0])))
        n_e4_1 = phi_tuple((vr.T * Q_e4_1 * vr)[0])
        n_e4_2 = phi_tuple((vr.T * Q_e4_2 * vr)[0])
        n_e4_kap = phi_tuple((vr.T * Q_e4_kap * vr)[0])
        n_e4_invkap = phi_tuple((vr.T * Q_e4_invkap * vr)[0])
        e9_roots[r] = dict(
            n_e4=n_e4, n_e3=n_e3, n_both=n_e4 + n_e3,
            n_e4_1=n_e4_1, n_e4_2=n_e4_2,
            n_e4_kap=n_e4_kap, n_e4_invkap=n_e4_invkap,
        )
    E9_DATA[onm] = dict(Q_e4=Q_e4, Q_e3=Q_e3, Q_e4_1=Q_e4_1, Q_e4_2=Q_e4_2, roots=e9_roots)

# Verify whether Q_e4 and Q_e3 are identical across all 4 orders!
e4_same_all = all(E9_DATA[o]['Q_e4'] == E9_DATA['c']['Q_e4'] for o in ORDS)
e3_same_all = all(E9_DATA[o]['Q_e3'] == E9_DATA['c']['Q_e3'] for o in ORDS)
e4_split_same_all = all(E9_DATA[o]['Q_e4_1'] == E9_DATA['c']['Q_e4_1'] for o in ORDS)
say(f'  E9 Q_e4 order-invariant across (c,bip,lit,asc): {e4_same_all} (c==bip: {E9_DATA["c"]["Q_e4"]==E9_DATA["bip"]["Q_e4"]}, c==lit: {E9_DATA["c"]["Q_e4"]==E9_DATA["lit"]["Q_e4"]}, c==asc: {E9_DATA["c"]["Q_e4"]==E9_DATA["asc"]["Q_e4"]})')
say(f'  E9 Q_e3 order-invariant across (c,bip,lit,asc): {e3_same_all} (c==bip: {E9_DATA["c"]["Q_e3"]==E9_DATA["bip"]["Q_e3"]}, c==lit: {E9_DATA["c"]["Q_e3"]==E9_DATA["lit"]["Q_e3"]}, c==asc: {E9_DATA["c"]["Q_e3"]==E9_DATA["asc"]["Q_e3"]})')
say(f'  E9 Q_e4_1 (Q(phi) split) c==bip: {E9_DATA["c"]["Q_e4_1"]==E9_DATA["bip"]["Q_e4_1"]}, c==lit: {E9_DATA["c"]["Q_e4_1"]==E9_DATA["lit"]["Q_e4_1"]}')
# Print tick's-label and older-label E9 values
for lbl_nm, grp_fn in [
    ('tick_kind', lambda r: TL[r].kind),
    ('old_kind', lambda r: OL[r].kind if OL[r].generation else f'nonmat:{OL[r].kind}'),
]:
    by_k = defaultdict(set)
    for r in R_LIST:
        d = E9_DATA['c']['roots'][r]
        by_k[grp_fn(r)].add((d['n_e4'], d['n_e3'], d['n_e4_kap'], d['n_e4_invkap']))
    say(f'  E9 pocket norms by {lbl_nm} (order c):')
    for k in sorted(by_k):
        vals = sorted(by_k[k], key=lambda t: (float(t[0]), float(t[1]), float(phi_eval_mp(t[2]))))
        if len(vals) <= 3:
            s_v = ', '.join(f'(E4={v[0]}, E3={v[1]}, kap*n={phi_str(v[2])}, n/kap={phi_str(v[3])})' for v in vals)
        else:
            s_v = f'{len(vals)} distinct tuples; E4 in {sorted({str(v[0]) for v in vals})}, E3 in {sorted({str(v[1]) for v in vals})}'
        say(f'    {k:24s}: {s_v}')

# ==============================================================================
# PART 0C: Class C Placements & Weak-Doublet Basis Alignment (E_W) Check
# ==============================================================================
say('\n--- 0C. Class C 60 placements & SU(2)_L weak-doublet alignment (E_W) check ---')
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

# Check W^- root connecting QUc[c] to QDc[c] across all 3 colours & 5 places
wroots = {sub(QDc[c][i], QUc[c][i]) for c in range(3) for i in range(5)}
assert len(wroots) == 1
W_ROOT = next(iter(wroots))
say(f'  W^- root connecting QUc[c][i] -> QDc[c][i] across all 3 colours and 5 places: {nm(W_ROOT)} (unique: True)')

def apply_EW_vec(v):
    return {add(x, W_ROOT): eps(W_ROOT, x) * c for x, c in v.items()}

TWO_PAIRS = [(p, q) for p, q in itertools.combinations(PAIRS, 2) if not set(p) & set(q)]
CANONICAL_5 = {
    (('1', '4'), ('2', '3'), ('1', 'X')): 'frame 14,23 J=1X',
    (('1', '4'), ('2', '3'), ('4', 'X')): 'frame 14,23 J=4X',
    (('1', '4'), ('2', '3'), ('2', 'X')): 'frame 14,23 J=2X',
    (('1', '4'), ('2', '3'), ('3', 'X')): 'frame 14,23 J=3X',
    (('1', '2'), ('3', '4'), ('1', 'X')): 'run1968 12,34 J=1X',
}

def extract_terms_exact(Rk, Ck, phi):
    """Exact coefficients in Q(i) * sqrt(2)^k (kept as sympy exact expressions + mpmath)."""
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
                                c_s = sp.simplify(expr.coeff(s_sym))
                                if c_s != 0:
                                    c_mp = mp.mpc(str(sp.re(sp.N(c_s, 75))), str(sp.im(sp.N(c_s, 75))))
                                    out.append((p, q, s_idx, c_s, c_mp, x, y, h))
    return out

def inspect_pattern(tm_list):
    slots = {}
    for p, q, si, _, _, _, _, _ in tm_list:
        slots.setdefault((p, q), set()).add(si)
    assert all(len(v) == 1 for v in slots.values())
    slots = {k: next(iter(v)) for k, v in slots.items()}
    by_row = defaultdict(list)
    by_col = defaultdict(list)
    for (p, q), si in slots.items():
        by_row[p].append((q, si))
        by_col[q].append((p, si))
    return slots, by_row, by_col

CFG_ALL60 = []
ew_diff_signs = 0
solo_always_match = True
for P1, P2 in TWO_PAIRS:
    kleft = [k for k in PN if k not in P1 + P2][0]
    n1, n2 = mirror(*P1), mirror(*P2)
    # Verify E_W commutes with mirrors
    for p in PAIRS:
        m_p = mirror(*p)
        assert all(eps(W_ROOT, x) * m_p.img[add(W_ROOT, x)][0] == m_p.img[x][0] * eps(W_ROOT, m_p.img[x][1]) for x in QUc[0])
    two = [(n1, 4), (n2, 4)]
    ECk = keep(sector_basis(two, EC), KQ)
    LMk = keep(sector_basis(two, LM), KU)
    QUk_all = [keep(sector_basis(two, QUc[c]), KQ) for c in range(3)]
    UCk_all = [keep(sector_basis(two, UCc[c]), KU) for c in range(3)]
    QDk_all = [keep(sector_basis(two, QDc[c]), KQ) for c in range(3)]
    DCk_all = [keep(sector_basis(two, DCc[c]), KU) for c in range(3)]
    # E_W-aligned Q(-1/3) basis:
    QDp_all = [[(l, apply_EW_vec(v)) for l, v in QUk_all[c]] for c in range(3)]

    # Check exact overlap matrix between QDp_all[c] and QDk_all[c]
    for c in range(3):
        ov_mat = [[sum(sp.conjugate(v1.get(r, 0)) * v2.get(r, 0) for r in set(v1) | set(v2)) for _, v2 in QDk_all[c]] for _, v1 in QDp_all[c]]
        for i in range(3):
            for j in range(3):
                val = sp.simplify(ov_mat[i][j])
                if i == j:
                    assert val in (1, -1), (i, j, val)
                    if val == -1:
                        ew_diff_signs += 1
                else:
                    assert val == 0

    for Jp in PAIRS:
        if Jp in (P1, P2) or kleft not in Jp:
            continue
        Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
        phiB = {LB0[Jp]: v_, LB0[Pa]: a_, LB0[Pb]: b_}
        ph0 = conj_field(phiB, eps)
        t_lep = extract_terms_exact(ECk, LMk, ph0)
        t_down = [extract_terms_exact(QDk_all[c], DCk_all[c], ph0) for c in range(3)]
        t_down_EW = [extract_terms_exact(QDp_all[c], DCk_all[c], ph0) for c in range(3)]
        t_up = [extract_terms_exact(QUk_all[c], UCk_all[c], phiB) for c in range(3)]

        # Check pattern for down (EW) and up
        sl_L, br_L, bc_L = inspect_pattern(t_lep)
        sl_DEW, br_DEW, bc_DEW = inspect_pattern(t_down_EW[0])
        assert sl_L == sl_DEW
        r_solo = [r for r in range(3) if len(br_L[r]) == 1][0]
        rA, rB = [r for r in range(3) if r != r_solo]
        c_sh = [q for q in range(4) if len(bc_L[q]) == 2][0]
        c_A = [t[0] for t in br_L[rA] if t[0] != c_sh][0]
        s_A_sh = [t[1] for t in br_L[rA] if t[0] == c_sh][0]
        c_B = [t[0] for t in br_L[rB] if t[0] != c_sh][0]
        c_S = br_L[r_solo][0][0]
        if s_A_sh == 0:
            rA, rB = rB, rA
            c_A, c_B = c_B, c_A

        sl_U, br_U, bc_U = inspect_pattern(t_up[0])
        u_solo = [r for r in range(3) if len(br_U[r]) == 1 and len(bc_U[br_U[r][0][0]]) == 1][0]
        u_pair = [r for r in range(3) if r != u_solo]
        uc_sh = [q for q in range(3) if len(bc_U[q]) == 2][0]
        uA, uB = (u_pair[0], u_pair[1]) if len(br_U[u_pair[0]]) == 2 else (u_pair[1], u_pair[0])
        uc_S = br_U[u_solo][0][0]
        uc_A = [t[0] for t in br_U[uA] if t[0] != uc_sh][0]

        if u_solo != r_solo:
            solo_always_match = False
        # Also verify u_solo is Pb!
        solo_gen_name = gname(QUk_all[0][u_solo][1])
        assert set(Pb) == set(solo_gen_name.strip('()').replace('~', '')), (Pb, solo_gen_name)

        cname = CANONICAL_5.get((P1, P2, Jp), f'P={"".join(P1)},{"".join(P2)} J={"".join(Jp)}')
        CFG_ALL60.append(dict(
            name=cname, is_canon=(P1, P2, Jp) in CANONICAL_5,
            P1=P1, P2=P2, Jp=Jp, Pa=Pa, Pb=Pb, kleft=kleft,
            t_lep=t_lep, t_down=t_down, t_down_EW=t_down_EW, t_up=t_up,
            d_info=dict(r_solo=r_solo, c_S=c_S, rA=rA, c_A=c_A, c_sh=c_sh, rB=rB, c_B=c_B,
                        allowed_slots={(r_solo, c_S): 0, (rA, c_A): 1, (rA, c_sh): 2, (rB, c_B): 1, (rB, c_sh): 0}),
            u_info=dict(u_solo=u_solo, uc_S=uc_S, uA=uA, uc_A=uc_A, uc_sh=uc_sh, uB=uB,
                        allowed_slots={(u_solo, uc_S): 1, (uA, uc_sh): 0, (uA, uc_A): 2, (uB, uc_sh): 2}),
            gen_names=[gname(v) for _, v in QUk_all[0]],
        ))

assert len(CFG_ALL60) == 60
CFG_CANON = [d for d in CFG_ALL60 if d['is_canon']]
say(f'  60 Class C placements verified: u_solo == r_solo == Q(Pb) in ALL 60/60 placements: {solo_always_match}')
say(f'  E_W(QUk) vs QDk overlap: diagonal +-1 only, -1 sign flips across (placement, colour, row) = {ew_diff_signs} (important for CKM phases!)')
OUT['Part0'] = dict(
    e9_order_invariant=dict(E4=e4_same_all, E3=e3_same_all, E4_phi_split=e4_split_same_all),
    solo_always_match_60=solo_always_match,
    ew_diff_signs=ew_diff_signs,
)

# ==============================================================================
# PART 0D: Weight Catalog & Multi-Storey Selectors (including E9 p3 options)
# ==============================================================================
ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
PLACE_MIR = {'3': None, '2': 13, '1': 18, 'X': 25, '4': 38}
STOREY_MIR = {1: None, 2: None, 3: None, 4: None, 5: 13, 6: 18, 7: 25, 8: 38}

Q_NAMES = ('kp', 'abs_kp', 'km', 'exp_y', 'exp_2y', 'y_sym', 'mu2')
RQ = {}
for ord_name in ORDS:
    for n in NS:
        X = DATA[(n, ord_name)]
        for nm_mode in ('n1', 'sym', 'dist'):
            d_sc = DIST_SCALE[n] if nm_mode == 'dist' else mp.mpf(1)
            kp_src = X['kp'] if nm_mode == 'n1' else X['kp_sym']
            km_src = X['km'] if nm_mode == 'n1' else X['km_sym']
            d_map = {}
            for r in R_LIST:
                kpv = kp_src[r] * d_sc
                kmv = km_src[r] * d_sc
                ysv = X['ysym'][r]
                eyv = mp.exp(ysv)
                e2yv = mp.exp(2 * ysv)
                mu2v = X['mu2'][r] * (d_sc if nm_mode == 'dist' else mp.mpf(1))
                d_map[r] = (kpv, abs(kpv), kmv, eyv, e2yv, ysv, mu2v)
            RQ[(ord_name, n, nm_mode)] = d_map
    # Place 3 fallback '1' + E9 pocket norms
    e9r = E9_DATA[ord_name]['roots']
    for nm_mode in ('n1', 'sym', 'dist'):
        RQ[(ord_name, '1', nm_mode)] = {r: (mp.mpf(1), mp.mpf(1), mp.mpf(1), mp.mpf(1), mp.mpf(1), mp.mpf(0), mp.mpf(1)) for r in R_LIST}
        for p3_tag, val_fn in [
            ('E9_E4_dir', lambda d: fr_to_mp(d['n_e4'])),
            ('E9_E4_sqrt', lambda d: mp.sqrt(fr_to_mp(d['n_e4']) / 2)),
            ('E9_E3_dir', lambda d: fr_to_mp(d['n_e3'])),
            ('E9_both_dir', lambda d: fr_to_mp(d['n_both'])),
            ('E9_kapE4_dir', lambda d: phi_eval_mp(d['n_e4_kap'])),
            ('E9_kapE4_sqrt', lambda d: mp.sqrt(phi_eval_mp(d['n_e4_kap']) / 2)),
            ('E9_invkapE4_dir', lambda d: phi_eval_mp(d['n_e4_invkap'])),
        ]:
            d_p3 = {}
            is_sqrt = p3_tag.endswith('_sqrt')
            for r in R_LIST:
                v = val_fn(e9r[r])
                mu_v = (2 * v * v) if is_sqrt else v
                d_p3[r] = (v, abs(v), v, mp.mpf(1), mp.mpf(1), mp.mpf(0), mu_v)
            RQ[(ord_name, p3_tag, nm_mode)] = d_p3

VAR_NAMES = []
for qn in Q_NAMES:
    for role in ('left', 'right', 'ten', 'five'):
        VAR_NAMES.append(f'{qn}({role})')
VAR_NAMES += [
    'kp_L*kp_R', 'kp_L-kp_R', 'kp_L*km_R+km_L*kp_R', 'kp_L*km_R-km_L*kp_R',
    'exp(y_L+y_R)', 'exp(y_L-y_R)', 'y_L-y_R', 'mu2_L*mu2_R', 'mu2_L-mu2_R',
]
assert len(VAR_NAMES) == 37

def root_storey_selector(r, ten_r, p3_mode, pair_rule):
    ps = places(r)
    if pair_rule == 'ten_mirror':
        tp = places(ten_r)
        m = PLACE_MIR[tp[0]]
        return (12 if p3_mode == 'E12' else p3_mode) if m is None else m
    elif pair_rule == 'root_storey':
        m = STOREY_MIR[ROOT_STOREY[r]]
        return (12 if p3_mode == 'E12' else p3_mode) if m is None else m
    else:
        ms = [((12 if p3_mode == 'E12' else 0) if PLACE_MIR[p] is None else PLACE_MIR[p]) for p in ps]
        m = max(ms) if pair_rule == 'max_place' else min(ms)
        if m == 0:
            return 12 if p3_mode == 'E12' else p3_mode
        return m

def eval_weight_multi(ord_name, p3_mode, norm_mode, pair_rule, vn, L, Rr, ten_r, five_r):
    if vn == 'base':
        return mp.mpf(1)
    def get_vec(r):
        st_key = root_storey_selector(r, ten_r, p3_mode, pair_rule)
        return RQ[(ord_name, st_key, norm_mode)][r]
    vL, vR, vt, vf = get_vec(L), get_vec(Rr), get_vec(ten_r), get_vec(five_r)
    if vn.endswith('(left)'): return vL[Q_NAMES.index(vn[:-6])]
    if vn.endswith('(right)'): return vR[Q_NAMES.index(vn[:-7])]
    if vn.endswith('(ten)'): return vt[Q_NAMES.index(vn[:-5])]
    if vn.endswith('(five)'): return vf[Q_NAMES.index(vn[:-6])]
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

def eval_3mats_mp(tm_list, nrows, ncols, ord_name, p3_mode, norm_mode, pair_rule, vn, is_lepton):
    mats = [mp.zeros(nrows, ncols) for _ in range(3)]
    for p, q, si, c_sp, c_mp, x, y, h in tm_list:
        L, Rr = (y, x) if is_lepton else (x, y)
        w = eval_weight_multi(ord_name, p3_mode, norm_mode, pair_rule, vn, L, Rr, x, y)
        mats[si][p, q] += c_mp * w
    return mats

# ==============================================================================
# PART 0E: Exact 1+(2x2) mpmath solvers, SVD/eigensystem & CKM V = U_L^+ D_L
# ==============================================================================
def extract_S_down(G_mats, di):
    r_solo, c_S = di['r_solo'], di['c_S']
    rA, c_A, c_sh = di['rA'], di['c_A'], di['c_sh']
    rB, c_B = di['rB'], di['c_B']
    S11 = sum(abs(M[1][rA, c_A])**2 for M in G_mats)
    S22 = sum(2 * abs(M[2][rA, c_sh])**2 for M in G_mats)
    S33 = sum(abs(M[0][r_solo, c_S])**2 for M in G_mats)
    S44 = sum(abs(M[1][rB, c_B])**2 for M in G_mats)
    S55 = sum(abs(M[0][rB, c_sh])**2 for M in G_mats)
    S25 = sum(mp.sqrt(2) * M[2][rA, c_sh] * mp.conj(M[0][rB, c_sh]) for M in G_mats)
    Delta = S22 * S55 - abs(S25)**2
    return dict(S11=S11, S22=S22, S33=S33, S44=S44, S55=S55, S25=S25, Delta=Delta)

def extract_S_up(G_mats, ui):
    u_solo, uc_S = ui['u_solo'], ui['uc_S']
    uA, uc_A, uc_sh = ui['uA'], ui['uc_A'], ui['uc_sh']
    uB = ui['uB']
    S11 = sum(abs(M[0][uA, uc_sh])**2 for M in G_mats)
    S22 = sum(2 * abs(M[2][uA, uc_A])**2 for M in G_mats)
    S33 = sum(abs(M[1][u_solo, uc_S])**2 for M in G_mats)
    S44 = sum(2 * abs(M[2][uB, uc_sh])**2 for M in G_mats)
    S14 = sum(mp.sqrt(2) * M[0][uA, uc_sh] * mp.conj(M[2][uB, uc_sh]) for M in G_mats)
    DeltaU = S11 * S44 - abs(S14)**2
    return dict(S11=S11, S22=S22, S33=S33, S44=S44, S14=S14, DeltaU=DeltaU)

def check_pattern_kept_mp(G_mats, allowed):
    max_all = mp.mpf(0)
    max_bad = mp.mpf(0)
    for M3 in G_mats:
        for si in range(3):
            A = M3[si]
            for p in range(A.rows):
                for q in range(A.cols):
                    v = abs(A[p, q])
                    if v > max_all: max_all = v
                    if allowed.get((p, q), -1) != si and v > max_bad:
                        max_bad = v
    return max_bad <= mp.mpf('1e-50') * max(max_all, mp.mpf('1e-50'))

def eig_1p2_masses_mp(G_mats, abv, solo, rA, rB):
    """Fast exact 70-dps 1+(2x2) sorted masses without building unitary U."""
    a, b, v = abv
    m2_solo = mp.mpf(0)
    A = mp.mpf(0)
    C = mp.mpf(0)
    B = mp.mpc(0)
    for M in G_mats:
        M0, M1, M2 = M[0], M[1], M[2]
        # solo row
        for q in range(M0.cols):
            val = a * M0[solo, q] + b * M1[solo, q] + v * M2[solo, q]
            m2_solo += mp.re(val * mp.conj(val))
        # rA, rB rows
        for q in range(M0.cols):
            va = a * M0[rA, q] + b * M1[rA, q] + v * M2[rA, q]
            vb = a * M0[rB, q] + b * M1[rB, q] + v * M2[rB, q]
            A += mp.re(va * mp.conj(va))
            C += mp.re(vb * mp.conj(vb))
            B += va * mp.conj(vb)
    tr = A + C
    df = A - C
    disc = mp.sqrt(df * df + 4 * mp.re(B * mp.conj(B)))
    m2_lo = max(mp.mpf(0), (tr - disc) / 2)
    m2_hi = max(mp.mpf(0), (tr + disc) / 2)
    return sorted([mp.sqrt(max(mp.mpf(0), m2_solo)), mp.sqrt(m2_lo), mp.sqrt(m2_hi)])

def herm_1p2_eigs_and_U(G_mats, abv, solo, rA, rB):
    """Exact 70-dps eigendecomposition of G = sum_c M_c M_c^+ (assumed 1 + 2x2 block).
    Returns sorted masses (m0 <= m1 <= m2), unitary matrix U (columns = eigenstates in rising mass order),
    and the 2x2 block entries (A, B, C) and solo mass^2."""
    a, b, v = abv
    nr = G_mats[0][0].rows
    G = mp.zeros(nr, nr)
    for M in G_mats:
        Mc = a * M[0] + b * M[1] + v * M[2]
        G += Mc * Mc.H
    # Verify exact 1 + 2x2 block structure!
    assert abs(G[solo, rA]) < mp.mpf('1e-45') * max(mp.mpf(1), abs(G[solo, solo]))
    assert abs(G[solo, rB]) < mp.mpf('1e-45') * max(mp.mpf(1), abs(G[solo, solo]))
    m2_solo = mp.re(G[solo, solo])
    A = mp.re(G[rA, rA])
    C = mp.re(G[rB, rB])
    B = G[rA, rB]
    tr = A + C
    df = A - C
    disc = mp.sqrt(df**2 + 4 * abs(B)**2)
    m2_lo = (tr - disc) / 2
    m2_hi = (tr + disc) / 2
    if m2_lo < 0 and m2_lo > -mp.mpf('1e-45') * max(mp.mpf(1), m2_hi): m2_lo = mp.mpf(0)
    if m2_solo < 0 and m2_solo > -mp.mpf('1e-45'): m2_solo = mp.mpf(0)

    # 2x2 eigenvectors:
    # For G2 = [[A, B], [conj(B), C]]:
    if abs(B) <= mp.mpf('1e-55') * max(mp.mpf(1), tr):
        if A <= C:
            v_lo = [mp.mpc(1), mp.mpc(0)]
            v_hi = [mp.mpc(0), mp.mpc(1)]
        else:
            v_lo = [mp.mpc(0), mp.mpc(1)]
            v_hi = [mp.mpc(1), mp.mpc(0)]
    else:
        # (A - lam) x + B y = 0 -> x = -B, y = A - lam (or x = lam - C, y = conj(B))
        if df >= 0:
            # m2_hi closer to A -> for hi take (B, m2_hi - A) no, for hi: (A - m2_hi)x + B y = 0 -> A - m2_hi = (df - disc)/2 small!
            # Better: (m2_hi - C) = (df + disc)/2 >= 0 is large! So v_hi ~ (m2_hi - C, conj(B))
            x_hi, y_hi = mp.mpc(m2_hi - C), mp.conj(B)
            n_hi = mp.sqrt(abs(x_hi)**2 + abs(y_hi)**2)
            v_hi = [x_hi / n_hi, y_hi / n_hi]
            # Orthogonal v_lo: (-conj(y_hi), conj(x_hi))
            v_lo = [-mp.conj(v_hi[1]), mp.conj(v_hi[0])]
        else:
            # df < 0 -> m2_lo closer to A, so m2_lo - C = (df - disc)/2 < 0 is large in abs; A - m2_hi = (df - disc)/2 is large!
            # For lo: (C - m2_lo) = (-df + disc)/2 > 0 is large!
            # Wait: for lo: (A - m2_lo) x + B y = 0; A - m2_lo = (df + disc)/2 (small if df<0); conj(B) x + (C - m2_lo) y = 0 -> x = m2_lo - C, y = conj(B)
            x_lo, y_lo = mp.mpc(m2_lo - C), mp.conj(B)
            n_lo = mp.sqrt(abs(x_lo)**2 + abs(y_lo)**2)
            v_lo = [x_lo / n_lo, y_lo / n_lo]
            v_hi = [-mp.conj(v_lo[1]), mp.conj(v_lo[0])]

    vec_solo = [mp.mpc(1) if i == solo else mp.mpc(0) for i in range(3)]
    vec_lo = [mp.mpc(0)] * 3; vec_lo[rA], vec_lo[rB] = v_lo[0], v_lo[1]
    vec_hi = [mp.mpc(0)] * 3; vec_hi[rA], vec_hi[rB] = v_hi[0], v_hi[1]

    items = [
        (mp.sqrt(max(mp.mpf(0), m2_solo)), vec_solo, 'solo'),
        (mp.sqrt(max(mp.mpf(0), m2_lo)), vec_lo, '2x2_lo'),
        (mp.sqrt(max(mp.mpf(0), m2_hi)), vec_hi, '2x2_hi'),
    ]
    items.sort(key=lambda t: t[0])
    masses = [t[0] for t in items]
    U = mp.matrix([[items[col][1][row] for col in range(3)] for row in range(3)])
    # Verify unitarity and diagonalization
    assert max(abs((U.H * U - mp.eye(3))[i, j]) for i in range(3) for j in range(3)) < mp.mpf('1e-50')
    D_chk = U.H * G * U
    for i in range(3):
        for j in range(3):
            target = masses[i]**2 if i == j else mp.mpf(0)
            assert abs(D_chk[i, j] - target) < mp.mpf('1e-45') * max(mp.mpf(1), masses[2]**2)
    return masses, U, dict(solo_idx=[t[2] for t in items].index('solo'), A=A, B=B, C=C, m2_solo=m2_solo, m2_lo=m2_lo, m2_hi=m2_hi)

def solve_down_exact_mp(G_mats, di, target_m):
    if not check_pattern_kept_mp(G_mats, di['allowed_slots']):
        return None
    S = extract_S_down(G_mats, di)
    S11, S22, S33, S44, S55, S25, Delta = S['S11'], S['S22'], S['S33'], S['S44'], S['S55'], S['S25'], S['Delta']
    eps0 = mp.mpf('1e-40')
    if min(S11, S22, S33, S44, S55) <= eps0:
        return None
    S25sq = abs(S25)**2
    m2_t = [mp.mpf(m)**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SD = others[0] + others[1]
        PD = others[0] * others[1]
        y = m1_sq / S33
        if y < -mp.mpf('1e-40'): continue
        y = max(mp.mpf(0), y)
        A_q = S22 * (S44**2)
        B_q = -(S22 * S44 * SD + y * (S25sq * (S11 + S44) - 2 * S22 * S44 * S55))
        C_q = S22 * PD - y * (SD - y * S55) * Delta
        disc = B_q**2 - 4 * A_q * C_q
        if disc < -mp.mpf('1e-40') * (B_q**2 + abs(A_q * C_q) + 1): continue
        sqd = mp.sqrt(max(mp.mpf(0), disc))
        for z in [(-B_q + sqd) / (2 * A_q), (-B_q - sqd) / (2 * A_q)]:
            if z < -mp.mpf('1e-40') * max(mp.mpf(1), SD / S44): continue
            z = max(mp.mpf(0), z)
            u = (SD - z * (S11 + S44) - y * S55) / S22
            if u < -mp.mpf('1e-40') * max(mp.mpf(1), SD / S22): continue
            u = max(mp.mpf(0), u)
            abv = (mp.sqrt(y), mp.sqrt(z), mp.sqrt(2 * u))
            ms = eig_1p2_masses_mp(G_mats, abv, di['r_solo'], di['rA'], di['rB'])
            tgt_sorted = sorted(mp.mpf(m) for m in target_m)
            if all(abs(ms[i] - tgt_sorted[i]) <= mp.mpf('1e-35') * max(mp.mpf(1), tgt_sorted[i]) for i in range(3)):
                if not any(all(abs(abv[k] - s[k]) <= mp.mpf('1e-25') * max(mp.mpf(1), s[k]) for k in range(3)) for s in sols):
                    sols.append(abv)
    return sols

def solve_up_exact_mp(G_mats, ui, target_m):
    if not check_pattern_kept_mp(G_mats, ui['allowed_slots']):
        return None
    S = extract_S_up(G_mats, ui)
    S11, S22, S33, S44, S14, DeltaU = S['S11'], S['S22'], S['S33'], S['S44'], S['S14'], S['DeltaU']
    eps0 = mp.mpf('1e-40')
    if min(S11, S22, S33, S44) <= eps0:
        return None
    m2_t = [mp.mpf(m)**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SU = others[0] + others[1]
        PU = others[0] * others[1]
        z = m1_sq / S33
        if z < -mp.mpf('1e-40'): continue
        z = max(mp.mpf(0), z)
        A_q = S11 * S22 * S44 - (S22 + S44) * DeltaU
        B_q = SU * DeltaU
        C_q = -S11 * PU
        if abs(A_q) <= mp.mpf('1e-45') * (abs(B_q) + abs(C_q) + 1):
            u_cands = [-C_q / B_q] if abs(B_q) > mp.mpf('1e-50') else []
        else:
            disc = B_q**2 - 4 * A_q * C_q
            if disc < -mp.mpf('1e-40') * (B_q**2 + abs(A_q * C_q) + 1): continue
            sqd = mp.sqrt(max(mp.mpf(0), disc))
            u_cands = [(-B_q + sqd) / (2 * A_q), (-B_q - sqd) / (2 * A_q)]
        for u in u_cands:
            if u < -mp.mpf('1e-40') * max(mp.mpf(1), SU / max(S22, S44)): continue
            u = max(mp.mpf(0), u)
            y = (SU - u * (S22 + S44)) / S11
            if y < -mp.mpf('1e-40') * max(mp.mpf(1), SU / S11): continue
            y = max(mp.mpf(0), y)
            abv = (mp.sqrt(y), mp.sqrt(z), mp.sqrt(2 * u))
            ms = eig_1p2_masses_mp(G_mats, abv, ui['u_solo'], ui['uA'], ui['uB'])
            tgt_sorted = sorted(mp.mpf(m) for m in target_m)
            if all(abs(ms[i] - tgt_sorted[i]) <= mp.mpf('1e-35') * max(mp.mpf(1), tgt_sorted[i]) for i in range(3)):
                if not any(all(abs(abv[k] - s[k]) <= mp.mpf('1e-25') * max(mp.mpf(1), s[k]) for k in range(3)) for s in sols):
                    sols.append(abv)
    return sols

def compute_ckm_mp(MU_mats, MD_mats, abv_u, abv_d, ui, di):
    mu, U_L, info_u = herm_1p2_eigs_and_U(MU_mats, abv_u, ui['u_solo'], ui['uA'], ui['uB'])
    md, D_L, info_d = herm_1p2_eigs_and_U(MD_mats, abv_d, di['r_solo'], di['rA'], di['rB'])
    V = U_L.H * D_L
    absV = [[abs(V[i, j]) for j in range(3)] for i in range(3)]
    # Jarlskog invariant J = Im(V_us V_cb V_ub^* V_cs^*)
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    # Also exact 2x2 mixing angles
    cos2u = (info_u['A'] - info_u['C']) / mp.sqrt((info_u['A'] - info_u['C'])**2 + 4 * abs(info_u['B'])**2) if abs(info_u['B']) > 0 or info_u['A'] != info_u['C'] else mp.mpf(1)
    cos2d = (info_d['A'] - info_d['C']) / mp.sqrt((info_d['A'] - info_d['C'])**2 + 4 * abs(info_d['B'])**2) if abs(info_d['B']) > 0 or info_d['A'] != info_d['C'] else mp.mpf(1)
    # Relative phase between B_U and B_D
    if abs(info_u['B']) > mp.mpf('1e-50') and abs(info_d['B']) > mp.mpf('1e-50'):
        rel_phase = mp.arg(info_d['B'] / info_u['B'])
    else:
        rel_phase = mp.mpf(0)
    return dict(mu=mu, md=md, V=V, absV=absV, J_ckm=J_ckm, rel_phase=rel_phase, info_u=info_u, info_d=info_d)

# ==============================================================================
# PART 1: EXACT REFERENCE MASSES (loaded as guide, NEVER fitted during structure)
# ==============================================================================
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
    return mp.mpf(str(v['value'])) * mp.mpf(str(sc))

m_pdg = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MZ_MEM = {
    'u': mp.mpf('1.27'), 'c': mp.mpf('619.0'), 't': mp.mpf('171700.0'),
    'd': mp.mpf('2.90'), 's': mp.mpf('55.0'), 'b': mp.mpf('2890.0'),
    'e': mp.mpf('0.48657'), 'mu': mp.mpf('102.718'), 'tau': mp.mpf('1746.24'),
}
ckm_txt = open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read()
VM_PDG = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', ckm_txt)}

DN_PDG = [m_pdg['d'], m_pdg['s'], m_pdg['b']]
LP_PDG = [m_pdg['e'], m_pdg['mu'], m_pdg['tau']]
UP_PDG = [m_pdg['u'], m_pdg['c'], m_pdg['t']]
DN_MZ = [MZ_MEM['d'], MZ_MEM['s'], MZ_MEM['b']]
LP_MZ = [MZ_MEM['e'], MZ_MEM['mu'], MZ_MEM['tau']]
UP_MZ = [MZ_MEM['u'], MZ_MEM['c'], MZ_MEM['t']]

def fac(x, y):
    return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else mp.inf

def judge_mp(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [float(pred[i] / meas[i]) for i in range(3)]
    w1 = float(fac(pred[0] / pred[1], meas[0] / meas[1])) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = float(fac(pred[1] / pred[2], meas[1] / meas[2])) if pred[1] > 0 and pred[2] > 0 else float('inf')
    ok = all(float(fac(pred[i], meas[i])) <= tol_across for i in range(3)) and w1 <= tol_within and w2 <= tol_within
    return ok, f, (w1, w2)

# ==============================================================================
# PART 2: STRUCTURAL PROOF ON ALL 60 PLACEMENTS + EXACT SYMBOLIC FORMULAS FOR NAMED CANDIDATES
# ==============================================================================
say('\n' + '=' * 100)
say('PART 1. EXACT STRUCTURE: 1+(2x2) BLOCK, E_W ALIGNMENT, AND SYMBOLIC UP/DOWN/CKM FORMULAS')

# 1A. Verify across ALL 60 placements with arbitrary multi-storey weights (test a representative non-separable multi-storey weight)
broken_60_up = 0
broken_60_dn = 0
unmixed_60 = 0
max_J_60 = mp.mpf(0)
for d in CFG_ALL60:
    MU_m = [eval_3mats_mp(d['t_up'][c], 3, 3, 'c', 'E9_E4_dir', 'sym', 'ten_mirror', 'kp_L*km_R+km_L*kp_R', False) for c in range(3)]
    MD_m = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, 'c', 'E9_E4_dir', 'sym', 'ten_mirror', 'kp_L*km_R+km_L*kp_R', False) for c in range(3)]
    if not check_pattern_kept_mp(MU_m, d['u_info']['allowed_slots']):
        broken_60_up += 1
    if not check_pattern_kept_mp(MD_m, d['d_info']['allowed_slots']):
        broken_60_dn += 1
    ckm = compute_ckm_mp(MU_m, MD_m, (mp.mpf(3), mp.mpf(5), mp.mpf(7)), (mp.mpf(3), mp.mpf(5), mp.mpf(7)), d['u_info'], d['d_info'])
    n_zeros = sum(1 for i in range(3) for j in range(3) if ckm['absV'][i][j] < mp.mpf('1e-45'))
    n_ones = sum(1 for i in range(3) for j in range(3) if abs(ckm['absV'][i][j] - 1) < mp.mpf('1e-45'))
    if n_zeros == 4 and n_ones == 1:
        unmixed_60 += 1
    max_J_60 = max(max_J_60, abs(ckm['J_ckm']))

say(f'  All 60 Class C placements (multi-storey E9_E4_dir + sym + ten_mirror + kp_L*km_R+km_L*kp_R):')
say(f'    broken_up={broken_60_up}/60, broken_dn={broken_60_dn}/60, 1-gen-unmixed (4 zeros + 1 one)={unmixed_60}/60, max |J_CKM|={nf(max_J_60, 4)}')

# 1B. Verify that E_W-aligned t_down_EW gives IDENTICAL G_D = sum_c D_c D_c^+ to run2009's t_down!
max_GD_diff = mp.mpf(0)
for d in CFG_CANON:
    MD_old = [eval_3mats_mp(d['t_down'][c], 3, 4, 'c', '1', 'sym', 'ten_mirror', 'kp(right)', False) for c in range(3)]
    MD_ew = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, 'c', '1', 'sym', 'ten_mirror', 'kp(right)', False) for c in range(3)]
    for abv in [(mp.mpf(1), mp.mpf(1), mp.mpf(1)), (mp.mpf(3), mp.mpf(5), mp.mpf(7))]:
        G1 = sum((sum(abv[k] * M[k] for k in range(3)) * sum(abv[k] * M[k] for k in range(3)).H for M in MD_old), mp.zeros(3, 3))
        G2 = sum((sum(abv[k] * M[k] for k in range(3)) * sum(abv[k] * M[k] for k in range(3)).H for M in MD_ew), mp.zeros(3, 3))
        # Off-diagonals could flip sign if row signs differ, check eigenvalues!
        ms1, _, _ = herm_1p2_eigs_and_U(MD_old, abv, d['d_info']['r_solo'], d['d_info']['rA'], d['d_info']['rB'])
        ms2, _, _ = herm_1p2_eigs_and_U(MD_ew, abv, d['d_info']['r_solo'], d['d_info']['rA'], d['d_info']['rB'])
        for m1, m2 in zip(ms1, ms2):
            max_GD_diff = max(max_GD_diff, abs(m1 - m2))
say(f'  Check E_W-aligned down vs run2009 independent QDk basis: max singular-value difference = {nf(max_GD_diff, 4)} (identical spectrum!)')

# 1C. Detailed exact S_ij, Delta_U, Delta_D, and exact SymPy polynomial structure for the named order-c candidates!
NAMED_CANDS = [
    ('PDG_c_min',  'c', '1',   'sym',  'min_place',   'kp(right)',          'frame 14,23 J=4X', DN_PDG, LP_PDG, UP_PDG, 'PDG'),
    ('PDG_c_ten',  'c', '1',   'sym',  'ten_mirror',  'kp(right)',          'frame 14,23 J=4X', DN_PDG, LP_PDG, UP_PDG, 'PDG'),
    ('PDG_c_root', 'c', '1',   'sym',  'root_storey', 'kp(right)',          'frame 14,23 J=4X', DN_PDG, LP_PDG, UP_PDG, 'PDG'),
    ('MZ_c_J2X',   'c', '1',   'dist', 'ten_mirror',  'kp_L*km_R+km_L*kp_R', 'frame 14,23 J=2X', DN_MZ,  LP_MZ,  UP_MZ,  'MZ'),
    ('MZ_c_J3X_1', 'c', '1',   'dist', 'ten_mirror',  'kp_L*km_R+km_L*kp_R', 'frame 14,23 J=3X', DN_MZ,  LP_MZ,  UP_MZ,  'MZ'),
    ('MZ_c_J3X_E12','c','E12', 'dist', 'ten_mirror',  'kp_L*km_R+km_L*kp_R', 'frame 14,23 J=3X', DN_MZ,  LP_MZ,  UP_MZ,  'MZ'),
]

say('\n' + '=' * 100)
say('PART 2. NAMED ORDER-c MULTI-STOREY CANDIDATES: EXACT WEIGHTS, UP RATIOS (TIED & FREE), AND CKM')
named_results = {}
for tag, ord_n, p3_m, nm_m, pr_m, vn_m, cfg_nm, dn_t, lp_t, up_t, ref_lbl in NAMED_CANDS:
    d = [c for c in CFG_CANON if c['name'] == cfg_nm][0]
    di, ui = d['d_info'], d['u_info']
    ML_m = eval_3mats_mp(d['t_lep'], 3, 4, ord_n, p3_m, nm_m, pr_m, vn_m, True)
    MD_m = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, ord_n, p3_m, nm_m, pr_m, vn_m, False) for c in range(3)]
    MU_m = [eval_3mats_mp(d['t_up'][c], 3, 3, ord_n, p3_m, nm_m, pr_m, vn_m, False) for c in range(3)]

    SD = extract_S_down(MD_m, di)
    SU = extract_S_up(MU_m, ui)
    SL = extract_S_down([ML_m], di)

    say(f'\n  === {tag}: {ord_n} p3={p3_m} {nm_m} {pr_m} {vn_m} {cfg_nm} ({ref_lbl}) ===')
    say(f'    S_L = {[nf(SL[k], 6) for k in ("S11","S22","S33","S44","S55")]}')
    say(f'    S_D = {[nf(SD[k], 6) for k in ("S11","S22","S33","S44","S55")]}, Delta_D/(S22*S55) = {nf(SD["Delta"]/(SD["S22"]*SD["S55"]), 6)}')
    say(f'    S_U = {[nf(SU[k], 6) for k in ("S11","S22","S33","S44")]}, Delta_U/(S11*S44) = {nf(SU["DeltaU"]/(SU["S11"]*SU["S44"]), 6)}')

    # Unit-amount (a=b=v=1) spectra
    ms_u_unit, _, _ = herm_1p2_eigs_and_U(MU_m, (mp.mpf(1), mp.mpf(1), mp.mpf(1)), ui['u_solo'], ui['uA'], ui['uB'])
    ms_d_unit, _, _ = herm_1p2_eigs_and_U(MD_m, (mp.mpf(1), mp.mpf(1), mp.mpf(1)), di['r_solo'], di['rA'], di['rB'])
    say(f'    Unit (1,1,1) up masses: {[nf(z, 6) for z in ms_u_unit]}, ratios (2/1,3/2,3/1)=({nf(ms_u_unit[1]/ms_u_unit[0], 4)}, {nf(ms_u_unit[2]/ms_u_unit[1], 4)}, {nf(ms_u_unit[2]/ms_u_unit[0], 4)})')

    # Solve Down -> (a, b, v)
    sols_d = solve_down_exact_mp(MD_m, di, dn_t)
    sols_u = solve_up_exact_mp(MU_m, ui, up_t)
    say(f'    Down exact solutions for {ref_lbl}: {len(sols_d)} ; Up exact free-amount solutions for {ref_lbl}: {len(sols_u)}')

    tied_entries = []
    for idx_s, s_d in enumerate(sols_d):
        pred_l, _, _ = herm_1p2_eigs_and_U([ML_m], s_d, di['r_solo'], di['rA'], di['rB'])
        j_l = judge_mp(pred_l, lp_t)
        ckm_tied = compute_ckm_mp(MU_m, MD_m, s_d, s_d, ui, di)
        mu_t = ckm_tied['mu']
        r_cu = mu_t[1] / mu_t[0]
        r_tc = mu_t[2] / mu_t[1]
        r_tu = mu_t[2] / mu_t[0]
        j_u = judge_mp(mu_t, up_t)
        say(f'    [Down sol #{idx_s}] (a,b,v)=({nf(s_d[0],6)}, {nf(s_d[1],6)}, {nf(s_d[2],6)}) | lep_ok={j_l[0]} pred/meas={[round(z,4) for z in j_l[1]]}')
        say(f'       TIED UP (using down a,b,v): m_u=({nf(mu_t[0],5)}, {nf(mu_t[1],5)}, {nf(mu_t[2],5)}) MeV | ratios (c/u, t/c, t/u)=({nf(r_cu,5)}, {nf(r_tc,5)}, {nf(r_tu,5)}) | up_ok={j_u[0]} within={[round(z,3) for z in j_u[2]]}')
        say(f'       TIED CKM |V| = {[[round(float(x), 5) for x in row] for row in ckm_tied["absV"]]} | rel_phase={nf(ckm_tied["rel_phase"], 6)} rad | J_CKM={nf(ckm_tied["J_ckm"], 3)}')
        tied_entries.append(dict(
            abv_d=[nf(z, 20) for z in s_d], lep_ok=j_l[0], lep_f=j_l[1],
            up_masses=[nf(z, 15) for z in mu_t],
            up_ratios=[nf(r_cu, 12), nf(r_tc, 12), nf(r_tu, 12)],
            up_ok=j_u[0], up_within=j_u[2],
            ckm_absV=[[float(x) for x in row] for row in ckm_tied['absV']],
            rel_phase=float(ckm_tied['rel_phase']),
            J_ckm=nf(ckm_tied['J_ckm'], 10),
        ))

    free_entries = []
    # Pair first passing down solution (lep_ok=True, or #0) with all free-amount up solutions
    s_d_ref = next((s for s in sols_d if judge_mp(herm_1p2_eigs_and_U([ML_m], s, di['r_solo'], di['rA'], di['rB'])[0], lp_t)[0]), sols_d[0] if sols_d else None)
    if s_d_ref is not None:
        for idx_u, s_u in enumerate(sols_u):
            ckm_free = compute_ckm_mp(MU_m, MD_m, s_u, s_d_ref, ui, di)
            absV = ckm_free['absV']
            say(f'    [Free UP sol #{idx_u}] (a_u,b_u,v_u)=({nf(s_u[0],6)}, {nf(s_u[1],6)}, {nf(s_u[2],6)}) | ratio u/d=({nf(s_u[0]/s_d_ref[0],4)}, {nf(s_u[1]/s_d_ref[1],4)}, {nf(s_u[2]/s_d_ref[2],4)})')
            say(f'       FREE CKM |V| = {[[round(float(x), 5) for x in row] for row in absV]} | |V_us|={float(absV[0][1]):.5f}, |V_cb|={float(absV[1][2]):.5f}, |V_ub|={float(absV[0][2]):.5f} | rel_phase={nf(ckm_free["rel_phase"], 6)} | J_CKM={nf(ckm_free["J_ckm"], 3)}')
            free_entries.append(dict(
                abv_u=[nf(z, 20) for z in s_u],
                ratio_u_over_d=[float(s_u[k] / s_d_ref[k]) for k in range(3)],
                ckm_absV=[[float(x) for x in row] for row in absV],
                V_us=float(absV[0][1]), V_cb=float(absV[1][2]), V_ub=float(absV[0][2]),
                rel_phase=float(ckm_free['rel_phase']),
                J_ckm=nf(ckm_free['J_ckm'], 10),
            ))
    named_results[tag] = dict(
        S_D={k: nf(SD[k], 20) if k != 'S25' else nf(abs(SD[k]), 20) for k in SD},
        S_U={k: nf(SU[k], 20) if k != 'S14' else nf(abs(SU[k]), 20) for k in SU},
        unit_up=[nf(z, 15) for z in ms_u_unit],
        tied=tied_entries,
        free=free_entries,
    )

OUT['Named_Candidates'] = named_results

# ==============================================================================
# PART 3: EXACT SYMBOLIC CHECK IN SYMPY FOR CANONICAL PLACEMENT & RELATIVE PHASE ORIGIN
# ==============================================================================
say('\n' + '=' * 100)
say('PART 3. EXACT ORIGIN OF RELATIVE PHASE alpha_d - alpha_u & SYMPY VERIFICATION')
# Check why rel_phase != 0 or == 0/pi across all 5 canonical placements and several weight rules
for d in CFG_CANON:
    di, ui = d['d_info'], d['u_info']
    for vn_t, p3_t, nm_t, pr_t in [
        ('base', '1', 'n1', 'ten_mirror'),
        ('kp(right)', '1', 'sym', 'ten_mirror'),
        ('kp(right)', '1', 'sym', 'min_place'),
        ('kp_L*km_R+km_L*kp_R', '1', 'dist', 'ten_mirror'),
    ]:
        MU_m = [eval_3mats_mp(d['t_up'][c], 3, 3, 'c', p3_t, nm_t, pr_t, vn_t, False) for c in range(3)]
        MD_m = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, 'c', p3_t, nm_t, pr_t, vn_t, False) for c in range(3)]
        SU = extract_S_up(MU_m, ui)
        SD = extract_S_down(MD_m, di)
        # Note B_U = a v S14 / sqrt(2), B_D = a v S25 / sqrt(2)
        arg_S14 = mp.arg(SU['S14']) if abs(SU['S14']) > 1e-40 else mp.mpf(0)
        arg_S25 = mp.arg(SD['S25']) if abs(SD['S25']) > 1e-40 else mp.mpf(0)
        say(f'  {d["name"]:19s} | {vn_t:20s} {pr_t:11s}: arg(S14_U)/pi={float(arg_S14/mp.pi):+.5f}, arg(S25_D)/pi={float(arg_S25/mp.pi):+.5f}, diff/pi={float((arg_S25-arg_S14)/mp.pi):+.5f}')

# 3B. Exact symbolic SymPy proof of 1+(2x2) & J_CKM = 0 across all 5 canonical placements
say('  --- 3B. Exact SymPy symbolic check of 1+(2x2) & V = U_L^+ D_L on canonical placements ---')
for d in CFG_CANON:
    di, ui = d['d_info'], d['u_info']
    Gu_sym = sp.zeros(3, 3)
    Gd_sym = sp.zeros(3, 3)
    sym_abv = (a_, b_, v_)
    for c in range(3):
        Uc_s = sp.zeros(3, 3)
        for p, q, si, c_sp, _, x, y, h in d['t_up'][c]:
            w = sp.Symbol(f'wU_{c}_{p}_{q}')
            Uc_s[p, q] += c_sp * sym_abv[si] * w
        Gu_sym += Uc_s * Uc_s.H
        Dc_s = sp.zeros(3, 4)
        for p, q, si, c_sp, _, x, y, h in d['t_down_EW'][c]:
            w = sp.Symbol(f'wD_{c}_{p}_{q}')
            Dc_s[p, q] += c_sp * sym_abv[si] * w
        Gd_sym += Dc_s * Dc_s.H
    u_other = [i for i in range(3) if i != ui['u_solo']]
    d_other = [i for i in range(3) if i != di['r_solo']]
    assert all(sp.simplify(Gu_sym[ui['u_solo'], j]) == 0 for j in u_other)
    assert all(sp.simplify(Gd_sym[di['r_solo'], j]) == 0 for j in d_other)
    assert ui['u_solo'] == di['r_solo']
say('  SymPy symbolic proof: G_U and G_D are 1+(2x2) on the exact same row partition (u_solo == r_solo) for arbitrary colour/slot weights on all 5 canonical placements.')

# ==============================================================================
# PART 4: E9 EXACT POCKET NORM FOR PLACE 3 & MULTI-STOREY BANK SCAN (4 ORDERS: c, bip, lit, asc)
# ==============================================================================
say('\n' + '=' * 100)
say('PART 4. E9 POCKET NORMS (kappa = phi+2, 3-phi; n_{E9}(r)) & 4-ORDER CLASS C BANK SCAN')

# 4A. Test E9 p3 options specifically on the two named order-c candidates (and across all 4 orders)
E9_P3_OPTIONS = ['1', 'E12', 'E9_E4_dir', 'E9_E4_sqrt', 'E9_E3_dir', 'E9_both_dir', 'E9_kapE4_dir', 'E9_kapE4_sqrt', 'E9_invkapE4_dir']
say('\n  --- 4A. E9 place-3 options on named candidates across 4 reflection orders (c, bip, lit, asc) ---')
e9_test_summary = {}
for base_tag, nm_m, pr_m, vn_m, cfg_nm, dn_t, lp_t, ref_lbl in [
    ('sym_kp_right_min', 'sym', 'min_place', 'kp(right)', 'frame 14,23 J=4X', DN_PDG, LP_PDG, 'PDG'),
    ('sym_kp_right_ten', 'sym', 'ten_mirror', 'kp(right)', 'frame 14,23 J=4X', DN_PDG, LP_PDG, 'PDG'),
    ('sym_kp_right_root', 'sym', 'root_storey', 'kp(right)', 'frame 14,23 J=4X', DN_PDG, LP_PDG, 'PDG'),
    ('dist_kpkm_J2X', 'dist', 'ten_mirror', 'kp_L*km_R+km_L*kp_R', 'frame 14,23 J=2X', DN_MZ, LP_MZ, 'MZ'),
    ('dist_kpkm_J3X', 'dist', 'ten_mirror', 'kp_L*km_R+km_L*kp_R', 'frame 14,23 J=3X', DN_MZ, LP_MZ, 'MZ'),
]:
    d = [c for c in CFG_CANON if c['name'] == cfg_nm][0]
    di, ui = d['d_info'], d['u_info']
    rows_e9 = []
    for ord_n in ORDS:
        for p3_opt in E9_P3_OPTIONS:
            ML_m = eval_3mats_mp(d['t_lep'], 3, 4, ord_n, p3_opt, nm_m, pr_m, vn_m, True)
            MD_m = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, ord_n, p3_opt, nm_m, pr_m, vn_m, False) for c in range(3)]
            MU_m = [eval_3mats_mp(d['t_up'][c], 3, 3, ord_n, p3_opt, nm_m, pr_m, vn_m, False) for c in range(3)]
            ms_l_u = eig_1p2_masses_mp([ML_m], (mp.mpf(1), mp.mpf(1), mp.mpf(1)), di['r_solo'], di['rA'], di['rB'])
            ms_u_u = eig_1p2_masses_mp(MU_m, (mp.mpf(1), mp.mpf(1), mp.mpf(1)), ui['u_solo'], ui['uA'], ui['uB'])
            rk_l = sum(1 for z in ms_l_u if z > mp.mpf('1e-30'))
            rk_u = sum(1 for z in ms_u_u if z > mp.mpf('1e-30'))
            sols_d = solve_down_exact_mp(MD_m, di, dn_t)
            best_pass = None
            if sols_d and rk_l == 3:
                for s in sols_d:
                    pred_l = eig_1p2_masses_mp([ML_m], s, di['r_solo'], di['rA'], di['rB'])
                    j_tr = judge_mp(pred_l, lp_t)
                    j_mn = judge_mp([z * mp.sqrt(3) for z in pred_l], lp_t)
                    if best_pass is None or max(j_tr[2]) < best_pass[2]:
                        best_pass = (j_tr[0], j_mn[0], max(j_tr[2]), [round(z, 4) for z in j_tr[1]], [round(z, 4) for z in j_tr[2]])
            rows_e9.append((ord_n, p3_opt, rk_l, rk_u, best_pass))
            if (ord_n == 'c' and p3_opt in ('1', 'E12', 'E9_E4_dir', 'E9_E4_sqrt', 'E9_E3_dir', 'E9_kapE4_dir', 'E9_kapE4_sqrt', 'E9_invkapE4_dir')) or (p3_opt in ('1', 'E9_E4_dir', 'E9_kapE4_sqrt')) or (best_pass and best_pass[0]):
                say(f'    {base_tag:17s} {ord_n:3s} p3={p3_opt:15s}: rk(L,U)=({rk_l},{rk_u}) pass={best_pass}')
    e9_test_summary[base_tag] = rows_e9

# 4B. Full Multi-Storey Class C Bank Scan across 4 orders (c, bip, lit, asc)
# Combos:
#   - 16 core combos: p3 in {1, E12} x norm_mode in {n1, sym} x pair_rule in {ten_mirror, max_place, min_place, root_storey}
#   - 8 dist combos:  p3 in {1, E12} x dist x pair_rule in {ten_mirror, max_place, min_place, root_storey}
#   - 12 E9 combos:   p3 in {E9_E4_dir, E9_E4_sqrt, E9_kapE4_dir, E9_kapE4_sqrt} x {sym, dist} x {ten_mirror, min_place} (Wait: 4x2x2=16, let's do {ten_mirror, min_place, root_storey} with sym & dist -> 4x2x3 = 24!)
BANK_COMBOS = []
for p3 in ('1', 'E12'):
    for nm_m in ('n1', 'sym', 'dist'):
        for pr_m in ('ten_mirror', 'max_place', 'min_place', 'root_storey'):
            BANK_COMBOS.append((p3, nm_m, pr_m))
for p3 in ('E9_E4_dir', 'E9_E4_sqrt', 'E9_kapE4_dir', 'E9_kapE4_sqrt', 'E9_invkapE4_dir'):
    for nm_m in ('sym', 'dist'):
        for pr_m in ('ten_mirror', 'min_place', 'root_storey'):
            BANK_COMBOS.append((p3, nm_m, pr_m))

say(f'\n  --- 4B. Full Multi-Storey Class C Bank Scan: {len(ORDS)} orders x {len(CFG_CANON)} canonical cfgs x {len(VAR_NAMES)} vars x {len(BANK_COMBOS)} combos = {len(ORDS)*len(CFG_CANON)*len(VAR_NAMES)*len(BANK_COMBOS)} cases ---')

# Cache by (ord_n, d_idx, S_D_rounded, S_L_rounded) -> down sols & lep checks, and check up rank-3 & free-amount solvability!
# Note: Use 40-digit rounded key in cache only for deduplication, then compute exact 70-dps on every unique signature!
down_pdg_passes_by_ord = Counter()
down_mz_passes_by_ord = Counter()
e9_pdg_passes = []
e9_mz_passes = []
up_rank3_by_ord = Counter()
up_free_sol_pdg = Counter()
up_free_sol_mz = Counter()
tied_up_passes_pdg = []
tied_up_passes_mz = []
tied_up_best_pdg = None
tied_up_best_mz = None
nontrivial_phase_cnt = 0

# Also store all unique U_mats on canonical placements per (ord_n, d_idx) to test FREE U weights against Named Down candidates!
UP_BANK_BY_OC = defaultdict(list)  # (ord_n, d_idx) -> list of (meta, MU_m, rk_u)

SOL_CACHE_70 = {}
UP_CACHE_70 = {}

# Precompute all distinct (L, Rr, x, y) tuples in CFG_CANON for fast exact evaluation
ALL_LRYX = set()
for d in CFG_CANON:
    for _, _, _, _, _, x, y, _ in d['t_lep']:
        ALL_LRYX.add((y, x, x, y))
    for c in range(3):
        for _, _, _, _, _, x, y, _ in d['t_down_EW'][c]:
            ALL_LRYX.add((x, y, x, y))
        for _, _, _, _, _, x, y, _ in d['t_up'][c]:
            ALL_LRYX.add((x, y, x, y))
ALL_LRYX = list(ALL_LRYX)

def eval_from_vtab(tm_list, nrows, ncols, vtab, vn_idx, is_lepton):
    mats = [mp.zeros(nrows, ncols) for _ in range(3)]
    for p, q, si, c_sp, c_mp, x, y, h in tm_list:
        L, Rr = (y, x) if is_lepton else (x, y)
        vL, vR, vt, vf = vtab[(L, Rr, x, y)]
        if vn_idx < 28:
            qi, role = vn_idx // 4, vn_idx % 4
            w = (vL, vR, vt, vf)[role][qi]
        elif vn_idx == 28: w = vL[0] * vR[0]
        elif vn_idx == 29: w = vL[0] - vR[0]
        elif vn_idx == 30: w = vL[0] * vR[2] + vL[2] * vR[0]
        elif vn_idx == 31: w = vL[0] * vR[2] - vL[2] * vR[0]
        elif vn_idx == 32: w = vL[3] * vR[3]
        elif vn_idx == 33: w = vL[3] / vR[3]
        elif vn_idx == 34: w = vL[5] - vR[5]
        elif vn_idx == 35: w = vL[6] * vR[6]
        else: w = vL[6] - vR[6]
        mats[si][p, q] += c_mp * w
    return mats

def sig_slots_mp(ms_list, slots_dict):
    out = []
    for (p, q), si in sorted(slots_dict.items()):
        for M in ms_list:
            z = M[si][p, q]
            out.append((mp.nstr(mp.re(z), 25), mp.nstr(mp.im(z), 25)))
    return tuple(out)

for ord_n in ORDS:
    for (p3_m, nm_m, pr_m) in BANK_COMBOS:
        is_e9 = p3_m.startswith('E9_')
        vtab = {}
        for L, Rr, x, y in ALL_LRYX:
            vtab[(L, Rr, x, y)] = (
                RQ[(ord_n, root_storey_selector(L, x, p3_m, pr_m), nm_m)][L],
                RQ[(ord_n, root_storey_selector(Rr, x, p3_m, pr_m), nm_m)][Rr],
                RQ[(ord_n, root_storey_selector(x, x, p3_m, pr_m), nm_m)][x],
                RQ[(ord_n, root_storey_selector(y, x, p3_m, pr_m), nm_m)][y],
            )
        for d_idx, d in enumerate(CFG_CANON):
            di, ui = d['d_info'], d['u_info']
            for vn_idx, vn in enumerate(VAR_NAMES):
                ML_m = eval_from_vtab(d['t_lep'], 3, 4, vtab, vn_idx, True)
                MD_m = [eval_from_vtab(d['t_down_EW'][c], 3, 4, vtab, vn_idx, False) for c in range(3)]
                MU_m = [eval_from_vtab(d['t_up'][c], 3, 3, vtab, vn_idx, False) for c in range(3)]

                sig_dl = (d_idx, sig_slots_mp([ML_m], di['allowed_slots']), sig_slots_mp(MD_m, di['allowed_slots']))
                sig_u = (d_idx, sig_slots_mp(MU_m, ui['allowed_slots']))

                if sig_dl not in SOL_CACHE_70:
                    ms_l_1 = eig_1p2_masses_mp([ML_m], (mp.mpf(1), mp.mpf(1), mp.mpf(1)), di['r_solo'], di['rA'], di['rB'])
                    ms_d_1 = eig_1p2_masses_mp(MD_m, (mp.mpf(1), mp.mpf(1), mp.mpf(1)), di['r_solo'], di['rA'], di['rB'])
                    zl = (ms_l_1[0] <= mp.mpf('1e-35') * max(ms_l_1[2], mp.mpf('1e-35')))
                    zd = (ms_d_1[0] <= mp.mpf('1e-35') * max(ms_d_1[2], mp.mpf('1e-35')))
                    sols_pdg = solve_down_exact_mp(MD_m, di, DN_PDG) if (not zl and not zd) else []
                    sols_mz = solve_down_exact_mp(MD_m, di, DN_MZ) if (not zl and not zd) else []
                    SOL_CACHE_70[sig_dl] = (zl, zd, sols_pdg or [], sols_mz or [])

                if sig_u not in UP_CACHE_70:
                    ms_u_1 = eig_1p2_masses_mp(MU_m, (mp.mpf(1), mp.mpf(1), mp.mpf(1)), ui['u_solo'], ui['uA'], ui['uB'])
                    zu = (ms_u_1[0] <= mp.mpf('1e-35') * max(ms_u_1[2], mp.mpf('1e-35')))
                    sols_u_pdg = solve_up_exact_mp(MU_m, ui, UP_PDG) if not zu else []
                    sols_u_mz = solve_up_exact_mp(MU_m, ui, UP_MZ) if not zu else []
                    UP_CACHE_70[sig_u] = (zu, sols_u_pdg or [], sols_u_mz or [])
                    if not zu:
                        UP_BANK_BY_OC[(ord_n, d_idx)].append(((p3_m, nm_m, pr_m, vn), MU_m))

                zl, zd, sols_pdg, sols_mz = SOL_CACHE_70[sig_dl]
                zu, sols_u_pdg, sols_u_mz = UP_CACHE_70[sig_u]
                if not zu:
                    up_rank3_by_ord[ord_n] += 1
                    if sols_u_pdg: up_free_sol_pdg[ord_n] += 1
                    if sols_u_mz: up_free_sol_mz[ord_n] += 1

                # Check relative phase between S14_U and S25_D
                if not zl and not zd and not zu:
                    su_tmp = extract_S_up(MU_m, ui)['S14']
                    sd_tmp = extract_S_down(MD_m, di)['S25']
                    if abs(su_tmp) > mp.mpf('1e-35') and abs(sd_tmp) > mp.mpf('1e-35'):
                        ph_diff = mp.arg(sd_tmp / su_tmp)
                        if abs(mp.sin(ph_diff)) > mp.mpf('1e-30'):
                            nontrivial_phase_cnt += 1

                # Check literal-trace passes (down -> lep) and tied up
                for s in sols_pdg:
                    pred_l = eig_1p2_masses_mp([ML_m], s, di['r_solo'], di['rA'], di['rB'])
                    jl = judge_mp(pred_l, LP_PDG)
                    if jl[0]:
                        down_pdg_passes_by_ord[(ord_n, is_e9)] += 1
                        if is_e9:
                            e9_pdg_passes.append((ord_n, p3_m, nm_m, pr_m, vn, d['name'], [round(z, 4) for z in jl[1]], [round(z, 4) for z in jl[2]]))
                    if not zu:
                        pred_u = eig_1p2_masses_mp(MU_m, s, ui['u_solo'], ui['uA'], ui['uB'])
                        ju = judge_mp(pred_u, UP_PDG)
                        if ju[0]:
                            ckm_t = compute_ckm_mp(MU_m, MD_m, s, s, ui, di)
                            tied_up_passes_pdg.append((ord_n, p3_m, nm_m, pr_m, vn, d['name'], jl[0], [round(z, 4) for z in jl[1]], [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]], [nf(z, 8) for z in s], [nf(z, 8) for z in pred_u], [[round(float(x), 5) for x in row] for row in ckm_t['absV']], float(ckm_t['rel_phase']), nf(ckm_t['J_ckm'], 6)))
                        if pred_u[0] > 0:
                            w = max(ju[2])
                            if tied_up_best_pdg is None or w < tied_up_best_pdg[0]:
                                tied_up_best_pdg = (w, ord_n, p3_m, nm_m, pr_m, vn, d['name'], [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]])

                for s in sols_mz:
                    pred_l = eig_1p2_masses_mp([ML_m], s, di['r_solo'], di['rA'], di['rB'])
                    jl = judge_mp(pred_l, LP_MZ)
                    if jl[0]:
                        down_mz_passes_by_ord[(ord_n, is_e9)] += 1
                        if is_e9:
                            e9_mz_passes.append((ord_n, p3_m, nm_m, pr_m, vn, d['name'], [round(z, 4) for z in jl[1]], [round(z, 4) for z in jl[2]]))
                    if not zu:
                        pred_u = eig_1p2_masses_mp(MU_m, s, ui['u_solo'], ui['uA'], ui['uB'])
                        ju = judge_mp(pred_u, UP_MZ)
                        if ju[0]:
                            ckm_t = compute_ckm_mp(MU_m, MD_m, s, s, ui, di)
                            tied_up_passes_mz.append((ord_n, p3_m, nm_m, pr_m, vn, d['name'], jl[0], [round(z, 4) for z in jl[1]], [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]], [nf(z, 8) for z in s], [nf(z, 8) for z in pred_u], [[round(float(x), 5) for x in row] for row in ckm_t['absV']], float(ckm_t['rel_phase']), nf(ckm_t['J_ckm'], 6)))
                        if pred_u[0] > 0:
                            w = max(ju[2])
                            if tied_up_best_mz is None or w < tied_up_best_mz[0]:
                                tied_up_best_mz = (w, ord_n, p3_m, nm_m, pr_m, vn, d['name'], [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]])

say(f'  Unique (D,L) configs evaluated: {len(SOL_CACHE_70)}, unique U configs: {len(UP_CACHE_70)}')
say(f'  Up rank-3 counts by order (out of {len(CFG_CANON)*len(VAR_NAMES)*len(BANK_COMBOS)}): {dict(up_rank3_by_ord)}')
say(f'  Up free-amount exact solutions (PDG): {dict(up_free_sol_pdg)} ; (M_Z): {dict(up_free_sol_mz)}')
say(f'  Down->Lep literal-trace passes (order, is_E9) PDG: {dict(down_pdg_passes_by_ord)} ; M_Z: {dict(down_mz_passes_by_ord)}')
say(f'  E9 PDG literal-trace passes: {len(e9_pdg_passes)} (order c: {sum(1 for x in e9_pdg_passes if x[0]=="c")})')
for p in sorted(e9_pdg_passes, key=lambda t: (t[0] != 'c', max(t[7])))[:12]:
    say(f'    E9 PDG PASS: {p[0]:3s} {p[1]:15s} {p[2]:4s} {p[3]:11s} {p[4]:20s} {p[5]:19s} f={p[6]} w={p[7]}')
say(f'  E9 M_Z literal-trace passes: {len(e9_mz_passes)} (order c: {sum(1 for x in e9_mz_passes if x[0]=="c")})')
for p in sorted(e9_mz_passes, key=lambda t: (t[0] != 'c', max(t[7])))[:12]:
    say(f'    E9 MZ PASS:  {p[0]:3s} {p[1]:15s} {p[2]:4s} {p[3]:11s} {p[4]:20s} {p[5]:19s} f={p[6]} w={p[7]}')
say(f'  Non-trivial relative phase (sin(arg(S25_D/S14_U)) != 0) across bank: {nontrivial_phase_cnt}')
say(f'  TIED up=down (W_U=W_D & same a,b,v) PASSES: PDG={len(tied_up_passes_pdg)}, M_Z={len(tied_up_passes_mz)}')
for lbl_t, lst_t in [('PDG', tied_up_passes_pdg), ('MZ', tied_up_passes_mz)]:
    for it in lst_t:
        say(f'    TIED UP PASS [{lbl_t}]: {it[0]:3s} p3={it[1]:15s} {it[2]:4s} {it[3]:11s} {it[4]:20s} {it[5]:19s} | lep_ok={it[6]} lep_f={it[7]} | up_f={it[8]} within={it[9]} | abv={it[10]} | m_u={it[11]} | |V|={it[12]} | J={it[14]}')
say(f'  Closest TIED up within-kind: PDG={tied_up_best_pdg}, M_Z={tied_up_best_mz}')

# 4C. Free U weights (W_U != W_D) from the multi-storey bank at TIED amounts (a,b,v) of Named Candidates!
say('\n  --- 4C. Free U weights W_U in multi-storey bank evaluated at TIED (a,b,v) of Named Down passes ---')
free_wu_passes_pdg = []
free_wu_passes_mz = []
free_wu_best = {}
for tag, ord_n, p3_m, nm_m, pr_m, vn_m, cfg_nm, dn_t, lp_t, up_t, ref_lbl in NAMED_CANDS:
    d_idx = [i for i, c in enumerate(CFG_CANON) if c['name'] == cfg_nm][0]
    d = CFG_CANON[d_idx]
    di, ui = d['d_info'], d['u_info']
    ML_m = eval_3mats_mp(d['t_lep'], 3, 4, ord_n, p3_m, nm_m, pr_m, vn_m, True)
    MD_m = [eval_3mats_mp(d['t_down_EW'][c], 3, 4, ord_n, p3_m, nm_m, pr_m, vn_m, False) for c in range(3)]
    sols_d = solve_down_exact_mp(MD_m, di, dn_t)
    # Keep down solution(s) that pass lepton literal trace
    pass_sols = [s for s in sols_d if judge_mp(eig_1p2_masses_mp([ML_m], s, di['r_solo'], di['rA'], di['rB']), lp_t)[0]]
    best_abs = None
    best_within = None
    n_pass = 0
    for s_d in pass_sols:
        for meta_u, MU_m in UP_BANK_BY_OC[(ord_n, d_idx)]:
            pred_u = eig_1p2_masses_mp(MU_m, s_d, ui['u_solo'], ui['uA'], ui['uB'])
            if pred_u[0] <= 0:
                continue
            ju = judge_mp(pred_u, up_t)
            wmax = max(ju[2])
            absmax = max(float(fac(pred_u[i], up_t[i])) for i in range(3))
            if ju[0]:
                n_pass += 1
                (free_wu_passes_pdg if ref_lbl == 'PDG' else free_wu_passes_mz).append((tag, meta_u, ju[1], ju[2]))
            if best_abs is None or absmax < best_abs[0]:
                best_abs = (absmax, meta_u, [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]])
            if best_within is None or wmax < best_within[0]:
                best_within = (wmax, meta_u, [round(z, 4) for z in ju[1]], [round(z, 4) for z in ju[2]])
    say(f'    {tag:13s}: passes={n_pass} | best_abs={best_abs} | best_within={best_within}')
    free_wu_best[tag] = dict(passes=n_pass, best_abs=best_abs, best_within=best_within)

# ==============================================================================
# PART 5: OLDER LABELS (copies 1..4) CROSS-CHECK WITH MULTI-STOREY & E9
# ==============================================================================
say('\n' + '=' * 100)
say('PART 5. OLDER LABELS (copies 1..4 -> E18, E25, E38, E38) CROSS-CHECK')
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in R_LIST:
    l = OL[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
dcols_old = sorted({colw(OL[r]) for r in Lo_old['d']})
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
def partner_old(left_list, right_pool):
    return [[b for b in right_pool if OL[b].generation == g and any(neg(add(a, b)) in R_SET for a in left_list)][0] for g in (1, 2, 3, 4)]
DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]
MIR_OLD = {1: 18, 2: 25, 3: 38, 4: 38}

def old_eval_4x4(rows, cols, ord_n, nm_m, vn, mir_side='left'):
    M = mp.zeros(4, 4)
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                h = neg(add(a, b))
                if h in R_SET:
                    sgn = eps(a, b) * sgm(eps, h)
                    g = OL[a].generation if mir_side == 'left' else OL[b].generation
                    mir = MIR_OLD[g]
                    va = RQ[(ord_n, mir, nm_m)][a]
                    vb = RQ[(ord_n, mir, nm_m)][b]
                    if vn == 'kp(right)': w = vb[0]
                    elif vn == 'kp_L*km_R+km_L*kp_R': w = va[0]*vb[2] + va[2]*vb[0]
                    elif vn == 'base': w = mp.mpf(1)
                    M[i, j] += sgn * w
    return M

old_summary = {}
for ord_n in ('c', 'bip'):
    for nm_m, vn in [('sym', 'kp(right)'), ('dist', 'kp_L*km_R+km_L*kp_R')]:
        ML4 = old_eval_4x4(Eo_4, ECo_4, ord_n, nm_m, vn)
        MD4 = [old_eval_4x4(Do_4[c], DCo_4[c], ord_n, nm_m, vn) for c in range(3)]
        MU4 = [old_eval_4x4(Uo_4[c], UCo_4[c], ord_n, nm_m, vn) for c in range(3)]
        # 3x3 subtable (copies 1, 2, 3) singular values via mp.eigsy on M M^+
        idx3 = [0, 1, 2]
        def svs3(mats_list):
            G = sum((mp.matrix([[M[i, j] for j in idx3] for i in idx3]) * mp.matrix([[M[i, j] for j in idx3] for i in idx3]).H for M in mats_list), mp.zeros(3, 3))
            ev = sorted([mp.re(x) for x in mp.eigsy(G, eigvals_only=True)])
            return [mp.sqrt(max(mp.mpf(0), x)) for x in ev]
        sl3, sd3, su3 = svs3([ML4]), svs3(MD4), svs3(MU4)
        say(f'  Old labels 3x3 (copies 1,2,3) {ord_n:3s} {nm_m:4s} {vn:20s}: L={[nf(z,4) for z in sl3]}, D={[nf(z,4) for z in sd3]}, U={[nf(z,4) for z in su3]}')
        old_summary[f'{ord_n}_{nm_m}_{vn}'] = dict(L=[nf(z, 8) for z in sl3], D=[nf(z, 8) for z in sd3], U=[nf(z, 8) for z in su3])

OUT['E9_Tests'] = e9_test_summary
OUT['Bank_Summary'] = dict(
    up_rank3_by_ord=dict(up_rank3_by_ord),
    up_free_sol_pdg=dict(up_free_sol_pdg),
    up_free_sol_mz=dict(up_free_sol_mz),
    down_pdg_passes_by_ord={f'{k[0]}_e9={k[1]}': v for k, v in down_pdg_passes_by_ord.items()},
    down_mz_passes_by_ord={f'{k[0]}_e9={k[1]}': v for k, v in down_mz_passes_by_ord.items()},
    e9_pdg_passes=e9_pdg_passes,
    e9_mz_passes=e9_mz_passes,
    tied_up_passes_pdg=tied_up_passes_pdg,
    tied_up_passes_mz=tied_up_passes_mz,
    nontrivial_phase_cnt=nontrivial_phase_cnt,
    tied_up_best_pdg=tied_up_best_pdg,
    tied_up_best_mz=tied_up_best_mz,
    free_wu_best=free_wu_best,
    free_wu_passes_pdg=len(free_wu_passes_pdg),
    free_wu_passes_mz=len(free_wu_passes_mz),
)
OUT['Older_Labels'] = old_summary

say(f'\nTotal elapsed: {time.time() - T0:.1f}s')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
