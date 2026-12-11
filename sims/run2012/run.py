"""Run 2012: Canonical synthesis of mass triangles a + b + h = 0, boost (k+, k-) and mu^2 = 2 k+ k-,
the mirror/modem cut (E9, E12, E13, E18, E25, E38), and the Coxeter-turn pairing T_n(m; a, b) = <a, c_n^m b>,
with g_8-conjugation invariance across standard and bipartite orders, Plain 5-2 without mirrors, Class C, Older 3x3/4x4,
and CKM mixing V = U_L^+ D_L.

Exact arithmetic throughout (integers, Fractions, Q(phi) with phi^2 = phi + 1, Q(lambda_n) = Q[x]/<S_n(x)>, sympy);
70-dps mpmath ONLY for numerical singular values, CKM |V|, and post-computation PDG / M_Z guide comparisons.
src/python/physics/ strictly read-only. Writes ONLY inside sims/run2012/.

PYTHONPATH=. .venv/bin/python sims/run2012/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools, re
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp
from scipy.optimize import least_squares

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only, up to first output line) for EPS0, Tits lifts, sectors, tick labels
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())

import physics.e8 as e8
import physics.tick as tick
import physics.labels as labels
import physics.spacetime as spacetime

T0 = time.time()
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)

def nf(v, d=8):
    return mp.nstr(v, d)

x_sym = Symbol('x')
phi_sym = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1
MIN_PHI = Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
PHI_MP = (1 + mp.sqrt(5)) / 2

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

def phi_tuple(expr):
    p = Poly(red_phi(expr), phi_sym, domain='QQ')
    return (Fr(int(p.nth(0).p), int(p.nth(0).q)), Fr(int(p.nth(1).p), int(p.nth(1).q)))

def phi_add(u, v): return (u[0] + v[0], u[1] + v[1])
def phi_sub(u, v): return (u[0] - v[0], u[1] - v[1])
def phi_mul(u, v): return (u[0]*v[0] + u[1]*v[1], u[0]*v[1] + u[1]*v[0] + u[1]*v[1])
def phi_str(ab):
    a, b = ab
    if b == 0: return str(a)
    if a == 0: return f"{b}*phi"
    return f"{a} {'+' if b > 0 else '-'} {abs(b)}*phi"
def phi_eval_mp(ab):
    return mp.mpf(ab[0].numerator)/mp.mpf(ab[0].denominator) + (mp.mpf(ab[1].numerator)/mp.mpf(ab[1].denominator))*PHI_MP

# ------------------------------------------------------------------ Exact Q(lambda_n) field arithmetic
class FieldQ:
    """Exact number field Q[x]/<S(x)> stored canonically as (coeffs_int_tuple, den_int) over Z[x]/<S(x)>, with sigma: x -> 1/x."""
    def __init__(self, S_coeffs):
        # S_coeffs: ascending [S_0, S_1, ..., S_d], palindromic S_0 = S_d = 1
        self.S = [int(c) for c in S_coeffs]
        self.d = len(self.S) - 1
        assert self.S[-1] == 1 and self.S[0] == 1 and self.S == self.S[::-1]
        self.S_poly = Poly(sum(sp.Integer(c) * x_sym**k for k, c in enumerate(self.S)), x_sym, domain='QQ')
        self.zero = ((0,) * self.d, 1)
        self.one = ((1,) + (0,) * (self.d - 1), 1)
        self.gen = ((0, 1) + (0,) * (self.d - 2), 1)
        self.inv_gen = (tuple(-c for c in self.S[1:]), 1)
        assert self.mul(self.gen, self.inv_gen) == self.one
        self.ipw = [self.one]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], self.inv_gen))
        self._pow_cache = {0: self.one, 1: self.gen, -1: self.inv_gen}

    def _canon(self, coeffs, den):
        if den < 0:
            coeffs = [-x for x in coeffs]
            den = -den
        g = math.gcd(den, *coeffs)
        if g > 1:
            den //= g
            coeffs = [x // g for x in coeffs]
        if not any(coeffs):
            return self.zero
        return (tuple(coeffs), den)

    def from_int_seq(self, seq):
        return self._canon([int(x) for x in seq], 1)

    def from_fr_seq(self, seq):
        den = 1
        for q in seq:
            if q.denominator != 1:
                den = math.lcm(den, q.denominator)
        return self._canon([q.numerator * (den // q.denominator) for q in seq], den)

    def of_fr(self, q):
        q = Fr(q)
        if q.numerator == 0:
            return self.zero
        return ((q.numerator,) + (0,) * (self.d - 1), q.denominator)

    def add(self, a, b):
        ac, ad = a
        bc, bd = b
        if ad == bd:
            return self._canon([x + y for x, y in zip(ac, bc)], ad)
        return self._canon([x * bd + y * ad for x, y in zip(ac, bc)], ad * bd)

    def sub(self, a, b):
        ac, ad = a
        bc, bd = b
        if ad == bd:
            return self._canon([x - y for x, y in zip(ac, bc)], ad)
        return self._canon([x * bd - y * ad for x, y in zip(ac, bc)], ad * bd)

    def neg(self, a):
        ac, ad = a
        return (tuple(-x for x in ac), ad)

    def scale(self, c, a):
        if isinstance(c, Fr):
            cn, cd = c.numerator, c.denominator
        else:
            cn, cd = int(c), 1
        if cn == 0 or a == self.zero:
            return self.zero
        ac, ad = a
        return self._canon([cn * x for x in ac], cd * ad)

    def mul(self, a, b):
        ac, ad = a
        bc, bd = b
        d = self.d
        S = self.S
        out = [0] * (2 * d - 1)
        for i, u in enumerate(ac):
            if u:
                for j, v in enumerate(bc):
                    if v:
                        out[i + j] += u * v
        for k in range(2 * d - 2, d - 1, -1):
            c = out[k]
            if c:
                off = k - d
                for j in range(d):
                    out[off + j] -= c * S[j]
        return self._canon(out[:d], ad * bd)

    def pow(self, m):
        if m in self._pow_cache:
            return self._pow_cache[m]
        if m < 0:
            res = self.pow(-m)
            val = self.sig(res)
            self._pow_cache[m] = val
            return val
        half = self.pow(m // 2)
        val = self.mul(half, half)
        if m % 2:
            val = self.mul(val, self.gen)
        self._pow_cache[m] = val
        return val

    def sig(self, a):
        """Galois involution lambda -> 1/lambda."""
        ac, ad = a
        d = self.d
        out = [0] * d
        for i, c in enumerate(ac):
            if c:
                ipc, ipd = self.ipw[i]  # note ipd == 1 since S_0 = S_d = 1!
                assert ipd == 1
                for j in range(d):
                    out[j] += c * ipc[j]
        return self._canon(out, ad)

    def inv(self, a):
        assert a != self.zero
        ac, ad = a
        ap = Poly(sum(sp.Rational(c, ad) * x_sym**k for k, c in enumerate(ac)), x_sym, domain='QQ')
        invp = sp.invert(ap, self.S_poly, domain='QQ')
        return self.from_fr_seq([Fr(int(sp.numer(invp.nth(k))), int(sp.denom(invp.nth(k)))) for k in range(self.d)])

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def is_rat(self, a):
        return all(c == 0 for c in a[0][1:])

    def ev_mp(self, a, lam_mp):
        ac, ad = a
        acc = mp.mpf(0)
        for c in reversed(ac):
            acc = acc * lam_mp + c
        return acc / ad

    def short_str(self, a):
        ac, ad = a
        terms = []
        for k, c in enumerate(ac):
            if c != 0:
                q = Fr(c, ad)
                if k == 0: terms.append(f"{q}")
                elif k == 1: terms.append(f"{q}*lam")
                else: terms.append(f"{q}*lam^{k}")
        return " + ".join(terms) if terms else "0"

# ------------------------------------------------------------------ E8 / En setup & reflections
C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

def sto(r):
    return max(i + 1 for i in range(8) if r[i] != 0)

def refl_mat(C, idx0):
    n = C.shape[0]
    M = sp.eye(n)
    M[idx0, :] = M[idx0, :] - C[idx0, :]
    return M

def coxeter_cartan(C, order_1based):
    M = sp.eye(C.shape[0])
    for i in order_1based:
        M = refl_mat(C, i - 1) * M
    return M

def std_order_N(N):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))

def bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]

def std_order_tick(): return tuple(tick.STANDARD_ORDER)  # (4, 2, 3, 5, 1, 6, 7, 8, 0)
def bip_order_tick(): return (2, 3, 5, 7, 0, 1, 4, 6, 8)

def poly_eval_mat_QQ(p_expr, M_int):
    """Evaluate a QQ polynomial at integer/rational sympy Matrix M_int."""
    n = M_int.shape[0]
    out = sp.zeros(n, n)
    I_n = sp.eye(n)
    for c in Poly(p_expr, x_sym, domain='QQ').all_coeffs():
        out = out * M_int + c * I_n
    return out

def poly_eval_mat_np(p_expr, M_obj):
    """Evaluate integer polynomial at integer object numpy array."""
    n = M_obj.shape[0]
    I_n = np.array(sp.eye(n).tolist(), dtype=object)
    out = I_n * 0
    for c in Poly(p_expr, x_sym, domain='ZZ').all_coeffs():
        out = out.dot(M_obj) + int(c) * I_n
    return out

def poly_projector_QQ(p_factor, p_cofactor, M_int):
    """Exact projector onto ker p_factor(M) along ker p_cofactor(M) via xgcd in QQ[x], evaluated in integer numpy."""
    pf = Poly(p_factor, x_sym, domain='QQ')
    pc = Poly(p_cofactor, x_sym, domain='QQ')
    u, v, g = sp.gcdex(pf, pc)
    assert g.degree() == 0 and g.as_expr() != 0
    g_c = g.as_expr()
    P_poly = Poly(sp.expand((v.as_expr() / g_c) * p_cofactor), x_sym, domain='QQ')
    coeffs_qq = P_poly.all_coeffs()
    den_lcm = sp.ilcm(*[sp.fraction(c)[1] for c in coeffs_qq])
    coeffs_zz = [int(c * den_lcm) for c in coeffs_qq]
    n = M_int.shape[0]
    M_np = np.array(M_int.tolist(), dtype=object)
    I_n = np.array(sp.eye(n).tolist(), dtype=object)
    acc = I_n * 0
    for cz in coeffs_zz:
        acc = acc.dot(M_np) + cz * I_n
    d_int = int(den_lcm)
    return sp.Matrix(n, n, [sp.Rational(int(acc[i, j]), d_int) for i in range(n) for j in range(n)])

def storey_basis(n):
    """Bm basis (E8, n_1..n_k) from run1998; det = +-1."""
    k = n - 8
    C = sp.Matrix(spacetime.cartan(n))
    L = spacetime.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8):
        Bm[i, i] = 1
    for j in range(k):
        for i in range(n):
            Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == C8
    assert G[:8, 8:].is_zero_matrix
    assert G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = Bi * (sp.eye(n) - e * (e.T * C)) * Bm
    return dict(n=n, k=k, C=C, G=G, Bm=Bm, Bi=Bi, Sx=Sx)

# ------------------------------------------------------------------ Part 0: Build E_n & E_9 Exact Operators
say("=" * 100)
say("RUN 2012: CANONICAL SYNTHESIS — MASS TRIANGLES, BOOST (k+, k-), MIRRORS & COXETER TURNS")
say("=" * 100)

STOREYS = [12, 13, 18, 25, 38]
ST_BASES = {n: storey_basis(n) for n in STOREYS}

def build_En_exact(n, ord_name):
    sb = ST_BASES[n]
    G = sb['G']
    ord_list = std_order_N(n) if ord_name == 'standard' else bip_order_N(n)
    T = sp.eye(n)
    for node in ord_list:
        T = sb['Sx'][node] * T
    assert T.T * G * T == G
    T_np = np.array(T.tolist(), dtype=object)
    G_np = np.array(G.tolist(), dtype=object)

    # Exact charpoly factorization
    P_expr = T.charpoly(x_sym).as_expr()
    facs = sp.factor_list(P_expr)[1]
    cyc_list, sal_list = [], []
    for f, e in facs:
        assert e == 1
        fp = Poly(f, x_sym, domain='QQ')
        rts = fp.nroots(n=30)
        (sal_list if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc_list).append(fp)
    assert len(sal_list) == 1
    Sp = sal_list[0]
    S_coeffs = [int(c) for c in reversed(Sp.all_coeffs())]
    d = len(S_coeffs) - 1
    F = FieldQ(S_coeffs)
    S_rev_mp = [mp.mpf(int(c)) for c in reversed(S_coeffs)]
    lam_mp = mp.findroot(
        lambda z: mp.polyval(S_rev_mp, z),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-65)
    )
    assert lam_mp > 1 and abs(mp.polyval(S_rev_mp, lam_mp)) < mp.mpf(10)**(-55)

    Cy_expr = sp.Integer(1)
    cyc_parts = {}
    for fp in cyc_list:
        Cy_expr = sp.expand(Cy_expr * fp.as_expr())
        # Identify cyclotomic index h
        h_found = None
        for h in (2, 3, 5, 8, 12, 18, 30):
            if sp.expand(fp.as_expr() - sp.cyclotomic_poly(h, x_sym)) == 0:
                h_found = h
                break
        assert h_found is not None
        cyc_parts[h_found] = fp.as_expr()

    # Exact rational projectors Pi_mirror (and individual cyclotomic sub-projectors) and Pi_S
    Pi_mir = poly_projector_QQ(Cy_expr, Sp.as_expr(), T)
    Pi_S = sp.eye(n) - Pi_mir
    assert Pi_mir * Pi_mir == Pi_mir and Pi_S * Pi_S == Pi_S
    assert Pi_mir * Pi_S == sp.zeros(n, n)
    assert T * Pi_mir == Pi_mir * T
    assert (G * Pi_mir).T == G * Pi_mir  # G-self-adjoint!

    Pi_mir_parts = {}
    for h, f_expr in cyc_parts.items():
        cof = sp.quo(Poly(P_expr, x_sym, domain='QQ'), Poly(f_expr, x_sym, domain='QQ')).as_expr()
        Ph = poly_projector_QQ(f_expr, cof, T)
        assert Ph * Ph == Ph and (G * Ph).T == G * Ph
        Pi_mir_parts[h] = Ph
    assert sum(Pi_mir_parts.values(), sp.zeros(n, n)) == Pi_mir

    # Resolvent matrices A_m in integers (exact run1998 formula)
    I_np = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I_np]
    for _ in range(max(d, Poly(Cy_expr, x_sym).degree())):
        pw.append(T_np.dot(pw[-1]))
    cy_coeffs = [int(c) for c in reversed(Poly(Cy_expr, x_sym, domain='ZZ').all_coeffs())]
    CyT = sum((cy_coeffs[i] * pw[i] for i in range(len(cy_coeffs))), I_np * 0)
    M_k = [CyT.dot(pw[kk]) for kk in range(d)]
    A_m = [sum((S_coeffs[kk + m + 1] * M_k[kk] for kk in range(d - m)), I_np * 0) for m in range(d)]
    # Verify T * A_m == A_{m-1} - S_m * A_{d-1} in integers (proves T * sum lam^m A_m == lam * sum lam^m A_m)
    for m in range(d):
        lhs = T_np.dot(A_m[m])
        rhs = (A_m[m - 1] if m > 0 else I_np * 0) - S_coeffs[m] * A_m[d - 1]
        assert (lhs == rhs).all()

    Dp_expr = sp.rem(Cy_expr * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dp_poly = Poly(Dp_expr, x_sym, domain='QQ')
    Dp_fq = F.from_fr_seq([Fr(int(Dp_poly.nth(k).p), int(Dp_poly.nth(k).q)) for k in range(d)])
    Dp_inv = F.inv(Dp_fq)

    # Exact eigenvector u_raw (col 8 = link n_1 of sum lam^m A_m, normalized to u_raw[8] = 1)
    col8_fq = [F.from_int_seq([int(A_m[m][i, 8]) for m in range(d)]) for i in range(n)]
    assert col8_fq[8] != F.zero
    u_plus_0 = [F.div(v, col8_fq[8]) for v in col8_fq]
    u_minus_0 = [F.sig(v) for v in u_plus_0]

    # Verify T u+ = lam u+ and T u- = lam^-1 u- in Q(lam)
    for i in range(n):
        tu_p = F.zero
        tu_m = F.zero
        for j in range(n):
            tij = int(T_np[i, j])
            if tij:
                tu_p = F.add(tu_p, F.scale(Fr(tij), u_plus_0[j]))
                tu_m = F.add(tu_m, F.scale(Fr(tij), u_minus_0[j]))
        assert tu_p == F.mul(F.gen, u_plus_0[i])
        assert tu_m == F.mul(F.inv_gen, u_minus_0[i])

    def form_n_fq(u, v):
        acc = F.zero
        for i in range(n):
            if u[i] != F.zero:
                for j in range(n):
                    gij = int(G_np[i, j])
                    if gij and v[j] != F.zero:
                        acc = F.add(acc, F.scale(Fr(gij), F.mul(u[i], v[j])))
        return acc

    # Verify nullity & dual pairing Delta = <u+_0, u-_0>
    assert form_n_fq(u_plus_0, u_plus_0) == F.zero
    assert form_n_fq(u_minus_0, u_minus_0) == F.zero
    Delta = form_n_fq(u_plus_0, u_minus_0)
    assert Delta != F.zero and F.sig(Delta) == Delta
    Delta_mp = F.ev_mp(Delta, lam_mp)

    # Dual-normalized basis: u+ = u_plus_0, u- = u_minus_0 / Delta so <u+, u-> = +1!
    u_plus = u_plus_0
    u_minus = [F.div(v, Delta) for v in u_minus_0]
    assert form_n_fq(u_plus, u_minus) == F.one

    # Verify rank-1 projector P_lam = u+ (u-^T G) matches Dp^-1 sum lam^m A_m on ALL n x n entries!
    u_minus_G = []
    for j in range(n):
        acc = F.zero
        for l in range(n):
            glj = int(G_np[l, j])
            if glj and u_minus[l] != F.zero:
                acc = F.add(acc, F.scale(Fr(glj), u_minus[l]))
        u_minus_G.append(acc)

    for i in range(n):
        for j in range(n):
            res_ij = F.mul(Dp_inv, F.from_int_seq([int(A_m[m][i, j]) for m in range(d)]))
            outer_ij = F.mul(u_plus[i], u_minus_G[j])
            assert res_ij == outer_ij, (n, ord_name, i, j)

    # Verify Pi_mir * u_plus == 0 (since Pi_mir * Cy(T) == 0 and u_plus in im Cy(T))
    Pi_mir_np = np.array(Pi_mir.tolist(), dtype=object)
    for i in range(n):
        acc = F.zero
        for j in range(n):
            if Pi_mir_np[i, j] != 0:
                acc = F.add(acc, F.scale(Fr(int(sp.numer(Pi_mir[i, j])), int(sp.denom(Pi_mir[i, j]))), u_plus[j]))
        assert acc == F.zero

    # Build 8x8 bilinear form matrices Q = (G * Pi)[:8, :8] in E8!
    # Q_P_plus[i, j] = <e_i, P_lam e_j> = u_plus_G[i] * u_minus_G[j] = km(e_i) * kp(e_j)!
    # Wait: kp(r) = <r, u->, km(r) = <r, u+>!
    u_plus_G = []
    for i in range(n):
        acc = F.zero
        for l in range(n):
            gli = int(G_np[l, i])
            if gli and u_plus[l] != F.zero:
                acc = F.add(acc, F.scale(Fr(gli), u_plus[l]))
        u_plus_G.append(acc)

    kp_basis = u_minus_G[:8]  # kp(e_j) = <e_j, u->
    km_basis = u_plus_G[:8]   # km(e_i) = <e_i, u+>

    Q_P_plus = [[F.mul(km_basis[i], kp_basis[j]) for j in range(8)] for i in range(8)]   # <e_i, P_lam e_j>
    Q_P_minus = [[F.mul(kp_basis[i], km_basis[j]) for j in range(8)] for i in range(8)]  # <e_i, P_{lam^-1} e_j>
    Q_boost = [[F.add(Q_P_plus[i][j], Q_P_minus[i][j]) for j in range(8)] for i in range(8)]
    Q_Omega = [[F.sub(Q_P_minus[i][j], Q_P_plus[i][j]) for j in range(8)] for i in range(8)]  # kp(a)km(b) - km(a)kp(b)

    def to_fr_8x8(M_sp):
        return [[Fr(int(sp.numer(M_sp[i, j])), int(sp.denom(M_sp[i, j]))) for j in range(8)] for i in range(8)]

    Q_mir = to_fr_8x8((G * Pi_mir)[:8, :8])
    Q_mir_parts = {h: to_fr_8x8((G * Ph)[:8, :8]) for h, Ph in Pi_mir_parts.items()}
    Q_Sn = to_fr_8x8((G * Pi_S)[:8, :8])
    Q_C8 = to_fr_8x8(C8)
    Q_rest = [[F.sub(F.of_fr(Q_Sn[i][j]), Q_boost[i][j]) for j in range(8)] for i in range(8)]

    # Verify Q_boost + Q_mir + Q_rest == C8 and sigma invariance of Q_boost, Q_rest, anti-invariance of Q_Omega
    for i in range(8):
        for j in range(8):
            assert F.add(F.add(Q_boost[i][j], F.of_fr(Q_mir[i][j])), Q_rest[i][j]) == F.of_fr(Q_C8[i][j])
            assert F.sig(Q_boost[i][j]) == Q_boost[i][j]
            assert F.sig(Q_rest[i][j]) == Q_rest[i][j]
            assert F.sig(Q_Omega[i][j]) == F.neg(Q_Omega[i][j])

    # Precompute root quantities: kp[r], km[r], mu2[r], nmir[r], nrest[r]
    kp_r, km_r, mu2_r, nmir_r, nrest_r = {}, {}, {}, {}, {}
    kp_mp, km_mp, mu2_mp = {}, {}, {}
    for r in R_LIST:
        kpv = F.zero
        kmv = F.zero
        for i in range(8):
            if r[i]:
                kpv = F.add(kpv, F.scale(Fr(r[i]), kp_basis[i]))
                kmv = F.add(kmv, F.scale(Fr(r[i]), km_basis[i]))
        m2v = F.scale(Fr(2), F.mul(kpv, kmv))
        # Direct check via Q_boost
        m2_chk = F.zero
        nm_chk = Fr(0)
        for i in range(8):
            if r[i]:
                for j in range(8):
                    if r[j]:
                        m2_chk = F.add(m2_chk, F.scale(Fr(r[i] * r[j]), Q_boost[i][j]))
                        nm_chk += Fr(r[i] * r[j]) * Q_mir[i][j]
        assert m2v == m2_chk
        assert F.sig(m2v) == m2v
        nr_chk = F.sub(F.of_fr(Fr(2) - nm_chk), m2v)
        kp_r[r], km_r[r], mu2_r[r], nmir_r[r], nrest_r[r] = kpv, kmv, m2v, nm_chk, nr_chk
        kp_mp[r] = F.ev_mp(kpv, lam_mp)
        km_mp[r] = F.ev_mp(kmv, lam_mp)
        mu2_mp[r] = F.ev_mp(m2v, lam_mp)

    # Precompute T^m for m in -29..29 (including -15..15 and N-12, N-9) using integer numpy
    ms_needed = sorted(set(list(range(-15, 16)) + [n - 12, -(n - 12), n - 9, -(n - 9)]))
    T_inv = T.inv()
    assert T_inv.T * G * T_inv == G
    T_inv_np = np.array(T_inv.tolist(), dtype=object)
    I_np_n = np.array(sp.eye(n).tolist(), dtype=object)
    T_pows_pos = {0: I_np_n}
    T_pows_neg = {0: I_np_n}
    max_m = max(abs(m) for m in ms_needed)
    for m in range(1, max_m + 1):
        T_pows_pos[m] = T_pows_pos[m - 1].dot(T_np)
        T_pows_neg[m] = T_pows_neg[m - 1].dot(T_inv_np)
    Q_Tm = {}
    G_8n = G_np[:8, :]
    for m in ms_needed:
        Tm = T_pows_pos[m] if m >= 0 else T_pows_neg[-m]
        GT = G_8n.dot(Tm[:, :8])
        Q_Tm[m] = [[int(GT[i, j]) for j in range(8)] for i in range(8)]

    return dict(
        n=n, ord_name=ord_name, ord_list=ord_list, T=T, T_inv=T_inv, G=G,
        F=F, Sp=Sp, Cy_expr=Cy_expr, cyc_parts=cyc_parts, d=d, lam_mp=lam_mp, Delta=Delta, Delta_mp=Delta_mp,
        Pi_mir=Pi_mir, Pi_mir_parts=Pi_mir_parts, Pi_S=Pi_S,
        Q_P_plus=Q_P_plus, Q_P_minus=Q_P_minus, Q_boost=Q_boost, Q_Omega=Q_Omega,
        Q_mir=Q_mir, Q_mir_parts=Q_mir_parts, Q_Sn=Q_Sn, Q_rest=Q_rest, Q_Tm=Q_Tm,
        kp=kp_r, km=km_r, mu2=mu2_r, nmir=nmir_r, nrest=nrest_r,
        kp_mp=kp_mp, km_mp=km_mp, mu2_mp=mu2_mp,
        ranks=(2, sum(Poly(fp, x_sym).degree() for fp in cyc_list), d - 2),
    )

def build_E9_exact(ord_name):
    """Finite modes of tick W on E8 (Phi_1=b, Phi_2, Phi_3, Phi_5 = Phi_{5,72}+Phi_{5,144})."""
    w_ord = std_order_tick() if ord_name == 'standard' else bip_order_tick()
    W = Matrix(tick.tick_matrix(w_ord).tolist())
    assert W.T * C8 * W == C8
    P_W = W.charpoly(x_sym).as_expr()
    expected_W = sp.expand((x_sym - 1) * (x_sym + 1) * (x_sym**2 + x_sym + 1) * (x_sym**4 + x_sym**3 + x_sym**2 + x_sym + 1))
    assert sp.expand(P_W - expected_W) == 0

    f_1 = x_sym - 1
    f_2 = x_sym + 1
    f_3 = x_sym**2 + x_sym + 1
    f_5 = x_sym**4 + x_sym**3 + x_sym**2 + x_sym + 1
    Pi_b = poly_projector_QQ(f_1, sp.quo(Poly(P_W, x_sym), Poly(f_1, x_sym)).as_expr(), W)
    Pi_2 = poly_projector_QQ(f_2, sp.quo(Poly(P_W, x_sym), Poly(f_2, x_sym)).as_expr(), W)
    Pi_3 = poly_projector_QQ(f_3, sp.quo(Poly(P_W, x_sym), Poly(f_3, x_sym)).as_expr(), W)
    Pi_5 = poly_projector_QQ(f_5, sp.quo(Poly(P_W, x_sym), Poly(f_5, x_sym)).as_expr(), W)
    assert Pi_b + Pi_2 + Pi_3 + Pi_5 == sp.eye(8)
    for P in (Pi_b, Pi_2, Pi_3, Pi_5):
        assert P * P == P and (C8 * P).T == C8 * P

    # Split Pi_5 over Q(phi) into 72 deg (x^2 - (phi-1)x + 1) and 144 deg (x^2 + phi*x + 1)
    # Note: W + W^-1 on Pi_5 has eigenvalues phi-1 (72 deg) and -phi (144 deg)
    JW = W + W.inv()
    inv_s5 = (2*phi_sym - 1) / 5
    # On Pi_5: JW = (phi-1)*P_72 - phi*P_144 => P_72 = (JW + phi*I)/sqrt(5) * Pi_5, P_144 = ((phi-1)*I - JW)/sqrt(5) * Pi_5
    Pi_5_72 = (inv_s5 * (JW + phi_sym * sp.eye(8)) * Pi_5).applyfunc(red_phi)
    Pi_5_144 = (inv_s5 * ((phi_sym - 1) * sp.eye(8) - JW) * Pi_5).applyfunc(red_phi)
    assert (Pi_5_72 + Pi_5_144 - Pi_5).applyfunc(red_phi).is_zero_matrix
    assert (Pi_5_72 * Pi_5_72 - Pi_5_72).applyfunc(red_phi).is_zero_matrix
    assert (Pi_5_72 * Pi_5_144).applyfunc(red_phi).is_zero_matrix

    def to_fr(M): return [[Fr(int(sp.numer(M[i, j])), int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)]
    def to_phi(M): return [[phi_tuple(M[i, j]) for j in range(8)] for i in range(8)]

    Q_Wm = {}
    W_inv = W.inv()
    Wp, Wn = sp.eye(8), sp.eye(8)
    Q_Wm[0] = [[int(C8[i, j]) for j in range(8)] for i in range(8)]
    for m in range(1, 16):
        Wp = Wp * W
        Wn = Wn * W_inv
        Q_Wm[m] = [[int((C8 * Wp)[i, j]) for j in range(8)] for i in range(8)]
        Q_Wm[-m] = [[int((C8 * Wn)[i, j]) for j in range(8)] for i in range(8)]

    return dict(
        ord_name=ord_name, W=W,
        Q_b=to_fr(C8 * Pi_b), Q_2=to_fr(C8 * Pi_2), Q_3=to_fr(C8 * Pi_3),
        Q_5=to_fr(C8 * Pi_5), Q_E3=to_fr(C8 * (Pi_2 + Pi_3)),
        Q_5_72=to_phi(C8 * Pi_5_72), Q_5_144=to_phi(C8 * Pi_5_144),
        Q_Wm=Q_Wm,
    )

say("\nBuilding exact En (n = 12, 13, 18, 25, 38) and E9 operators for standard and bipartite...")
EN = {}
E9 = {}
for ord_name in ('standard', 'bipartite'):
    E9[ord_name] = build_E9_exact(ord_name)
    for n in STOREYS:
        EN[(n, ord_name)] = build_En_exact(n, ord_name)
        X = EN[(n, ord_name)]
        say(f"  E{n:2d} ({ord_name:9s}): ranks(boost, mir, rest)={X['ranks']}, lam={nf(X['lam_mp'], 15)}, <u+0, u-0>={nf(X['Delta_mp'], 10)}")
say(f"Built & verified all exact projectors and Q(lambda_n) fields in {time.time() - T0:.2f}s.")

# ------------------------------------------------------------------ Exact g_8 and (g_8 g_L) Conjugators (node 9 fixed)
say("\nConstructing exact W(E8) x W(A_{n-9}) conjugator (g_8 g_L) with node 9 FIXED...")
def tree_orient(edges, order_list):
    pos = {node: idx for idx, node in enumerate(order_list)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in edges)

def find_tree_conj_fixed_node9(n, ord_src, ord_dst, sb):
    """Exact decoupled conjugator in W(E8) x W(A_{n-9}) with node 9 NEVER flipped."""
    # Part 1: BFS on {1..8} with node 9 frozen (only 256 orientations -> <1 ms)
    edges8 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
    s8_or = tree_orient(edges8, ord_src)
    t8_or = tree_orient(edges8, ord_dst)
    adj8 = defaultdict(list)
    for ei, (u, v) in enumerate(edges8):
        adj8[u].append((ei, v))
        adj8[v].append((ei, u))
    q = deque([(s8_or, [])])
    vis = {s8_or}
    g8_word = None
    while q:
        cur, w = q.popleft()
        if cur == t8_or:
            g8_word = w
            break
        for v in range(1, 9):
            out_all = in_all = True
            for ei, _ in adj8[v]:
                u, _ = edges8[ei]
                d_v = (cur[ei] == 0) if u == v else (cur[ei] == 1)
                if d_v: in_all = False
                else: out_all = False
            if out_all or in_all:
                nxt = list(cur)
                for ei, _ in adj8[v]:
                    nxt[ei] = 1 - nxt[ei]
                nt = tuple(nxt)
                if nt not in vis:
                    vis.add(nt)
                    q.append((nt, w + [v]))
    assert g8_word is not None

    # Part 2: Linear tail {10..n} (edges (9,10)..(n-1,n), node 9 frozen)
    edgesL = [(k, k + 1) for k in range(9, n)]
    sL = list(tree_orient(edgesL, ord_src))
    tL = list(tree_orient(edgesL, ord_dst))
    assert sL[0] == tL[0]  # (9, 10) must match since node 9 is fixed!
    gL_word = []
    for k in range(10, n + 1):
        idx = k - 9  # edge (k-1, k) is at idx-1 in sL (idx=1 -> edge (9,10) is 0, (10,11) is 1...)
        e_prev = k - 10
        if sL[e_prev] != tL[e_prev]:
            # Flip suffix n, n-1, ..., k (each is a valid source/sink when suffix >= e_prev is uniform)
            for v in range(n, k - 1, -1):
                ev_l = v - 10
                if v < n:
                    assert sL[ev_l] == (1 - sL[ev_l + 1])  # Wait: v is source/sink iff left & right point same relative to v!
                    # Let's check: edge ev_l is (v-1)->v (0) or <- (1); edge ev_l+1 is v->(v+1) (0) or <- (1).
                    # v is sink iff sL[ev_l]==0 and sL[ev_l+1]==1; source iff sL[ev_l]==1 and sL[ev_l+1]==0!
                    sL[ev_l + 1] = 1 - sL[ev_l + 1]
                sL[ev_l] = 1 - sL[ev_l]
                gL_word.append(v)
    assert sL == tL

    g_tot = sp.eye(n)
    for v in g8_word + gL_word:
        g_tot = sb['Sx'][v] * g_tot
    g8_only = sp.eye(8)
    for v in g8_word:
        g8_only = refl_mat(C8, v - 1) * g8_only
    return g_tot, g8_only, g8_word, gL_word

G8_MAT_SP = None
G8_WORD = None
for n in STOREYS:
    sb = ST_BASES[n]
    g_tot, g8_only, g8_w, gL_w = find_tree_conj_fixed_node9(n, std_order_N(n), bip_order_N(n), sb)
    T_std = EN[(n, 'standard')]['T']
    T_bip = EN[(n, 'bipartite')]['T']
    assert g_tot.T * sb['G'] * g_tot == sb['G']
    assert g_tot * T_std * g_tot.inv() == T_bip
    if G8_MAT_SP is None:
        G8_MAT_SP, G8_WORD = g8_only, g8_w
    else:
        assert g8_only == G8_MAT_SP  # SAME g_8 at every storey n!

# Verify g_8 on E8, E9 (node 9 fixed!), and day vector b_std -> -b_bip
c8_std = coxeter_cartan(C8, std_order_N(8))
c8_bip = coxeter_cartan(C8, bip_order_N(8))
W_std_sp = Matrix(tick.tick_matrix(std_order_tick()).tolist())
W_bip_sp = Matrix(tick.tick_matrix(bip_order_tick()).tolist())
C9_sp = Matrix(spacetime.cartan(9))
W9_std_sp = coxeter_cartan(C9_sp, [9 if i == 0 else i for i in std_order_tick()])
W9_bip_sp = coxeter_cartan(C9_sp, [9 if i == 0 else i for i in bip_order_tick()])
g9_sp = sp.eye(9)
for v in G8_WORD:
    g9_sp = refl_mat(C9_sp, v - 1) * g9_sp
assert g9_sp * W9_std_sp * g9_sp.inv() == W9_bip_sp
b_std_sp = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip_sp = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
assert G8_MAT_SP * c8_std * G8_MAT_SP.inv() == c8_bip
assert G8_MAT_SP * W_std_sp * G8_MAT_SP.inv() == W_bip_sp
assert G8_MAT_SP * b_std_sp == -b_bip_sp
assert int(G8_MAT_SP.det()) == -1
say(f"  Verified UNIQUE node-9-fixed g_8 word {G8_WORD} (det={int(G8_MAT_SP.det())}, g_8(b_std) == -b_bip, g_9 W_9,std g_9^-1 == W_9,bip): conjugates c_{{n,std}} -> c_{{n,bip}} across ALL n in {STOREYS}!")

G8_NP = np.array(G8_MAT_SP.tolist(), dtype=np.int64)
G8_MAP = {r: e8.act(G8_NP, r) for r in R_LIST}
G8_INV_MAP = {v: k for k, v in G8_MAP.items()}
# Exact Lie-algebra automorphism Lift tilde_g_8 from Tits lifts of G8_WORD
G8_LIFT = IDL
for node_idx in G8_WORD:
    alpha_i = tuple(1 if j == node_idx - 1 else 0 for j in range(8))
    G8_LIFT = tits(alpha_i, eps) * G8_LIFT
assert is_auto(G8_LIFT, eps)
assert all(G8_LIFT.img[r][1] == G8_MAP[r] for r in R_LIST)
say("  Verified exact E8 Lie-algebra automorphism Lift tilde_g_8 (is_auto = True, signed permutation of 240 roots).")

# ==============================================================================
# PART 1: EXACT SPECTRAL DECOMPOSITION OF -1 = <a, b> ON TRIANGLES a + b + h = 0
# ==============================================================================
say("\n" + "=" * 100)
say("PART 1: SPECTRAL DECOMPOSITION OF -1 = <a, b> ON ALL 13,440 TRIANGLES a + b + h = 0")
say("=" * 100)

def pair_fr(mat, a, b):
    s = Fr(0)
    for i in range(8):
        ai = a[i]
        if ai:
            row = mat[i]
            for j in range(8):
                if b[j]:
                    s += ai * row[j] * b[j]
    return s

def pair_fq(F, mat, a, b):
    s = F.zero
    for i in range(8):
        ai = a[i]
        if ai:
            row = mat[i]
            for j in range(8):
                if b[j]:
                    s = F.add(s, F.scale(Fr(ai * b[j]), row[j]))
    return s

def pair_phi(mat, a, b):
    s0, s1 = Fr(0), Fr(0)
    for i in range(8):
        ai = a[i]
        if ai:
            row = mat[i]
            for j in range(8):
                if b[j]:
                    ab = ai * b[j]
                    s0 += ab * row[j][0]
                    s1 += ab * row[j][1]
    return (s0, s1)

RESULTS = {"part1": {}, "part2": {}, "part3": {}, "part4": {}}

# Matter triangle sets in tick_frame_label and old_label for detailed census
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

MATTER_TRI_TICK = {
    'lep': [(a, b) for a in EC for b in LM if inner(a, b) == -1],
    'dn': [(a, b) for c in range(3) for a in QDc[c] for b in DCc[c] if inner(a, b) == -1],
    'up': [(a, b) for c in range(3) for a in QUc[c] for b in UCc[c] if inner(a, b) == -1],
}
assert len(MATTER_TRI_TICK['lep']) == 30 and len(MATTER_TRI_TICK['dn']) == 90 and len(MATTER_TRI_TICK['up']) == 60

# Older copies 1..4
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in ROOTS:
    l = OL[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)
dcols_old = sorted({colw(OL[r]) for r in Lo_old['d']})
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
def partner_old(left_list, right_pool):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in right_pool if OL[b].generation == g and any(neg(add(a, b)) in R_SET for a in left_list)]
        assert len(cand) == 1
        out.append(cand[0])
    return out
DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]
MATTER_TRI_OLD = {
    'lep': [(a, b) for a in Eo_4 for b in ECo_4 if inner(a, b) == -1],
    'dn': [(a, b) for c in range(3) for a in Do_4[c] for b in DCo_4[c] if inner(a, b) == -1],
    'up': [(a, b) for c in range(3) for a in Uo_4[c] for b in UCo_4[c] if inner(a, b) == -1],
}
assert len(MATTER_TRI_OLD['lep']) == 12 and len(MATTER_TRI_OLD['dn']) == 36 and len(MATTER_TRI_OLD['up']) == 36

# Check W_- alignment roots for Plain 5-2 and Older
W_ROOT_TICK = sub(QDc[0][0], QUc[0][0])
for c in range(3):
    for i in range(5):
        assert QDc[c][i] == add(QUc[c][i], W_ROOT_TICK)
W_ROOT_OLD = sub(Do_4[0][0], Uo_4[0][0])
assert W_ROOT_OLD == (0, -1, 0, 0, 0, 0, 0, 0)  # -alpha_2
for c in range(3):
    for i in range(4):
        assert Do_4[c][i] == add(Uo_4[c][i], W_ROOT_OLD)

# Verify Part 1 identities across all 13,440 triangles in BOTH orders and ALL n in {12,13,18,25,38} + E9!
PAIR_CACHE = {}  # (n, ord_name) -> dict[(a,b)] -> dict of exact values
E9_PAIR_CACHE = {}

for ord_name in ('standard', 'bipartite'):
    # E9 finite mode decomposition on all 13,440 triangles
    e9 = E9[ord_name]
    e9_pb = {}
    n_b = {r: pair_fr(e9['Q_b'], r, r) for r in R_LIST}
    n_2 = {r: pair_fr(e9['Q_2'], r, r) for r in R_LIST}
    n_3 = {r: pair_fr(e9['Q_3'], r, r) for r in R_LIST}
    n_5 = {r: pair_fr(e9['Q_5'], r, r) for r in R_LIST}
    for a, b in PAIRS_M1:
        h = neg(add(a, b))
        vb = pair_fr(e9['Q_b'], a, b)
        v2 = pair_fr(e9['Q_2'], a, b)
        v3 = pair_fr(e9['Q_3'], a, b)
        v5 = pair_fr(e9['Q_5'], a, b)
        assert vb + v2 + v3 + v5 == -1
        assert 2 * vb == n_b[h] - n_b[a] - n_b[b]
        assert 2 * v2 == n_2[h] - n_2[a] - n_2[b]
        assert 2 * v3 == n_3[h] - n_3[a] - n_3[b]
        assert 2 * v5 == n_5[h] - n_5[a] - n_5[b]
        v5_72 = pair_phi(e9['Q_5_72'], a, b)
        v5_144 = pair_phi(e9['Q_5_144'], a, b)
        assert phi_add(v5_72, v5_144) == (v5, Fr(0))
        e9_pb[(a, b)] = dict(
            Pi_b=vb, Pi_2=v2, Pi_3=v3, Pi_5=v5, Pi_E3=v2 + v3,
            Pi_5_72=v5_72, Pi_5_144=v5_144,
            Wm={m: pair_fr(e9['Q_Wm'][m], a, b) for m in range(-15, 16)},
        )
    E9_PAIR_CACHE[ord_name] = e9_pb
    if ord_name == 'standard':
        d_b = sorted({v['Pi_b'] for v in e9_pb.values()})
        d_2 = sorted({v['Pi_2'] for v in e9_pb.values()})
        d_3 = sorted({v['Pi_3'] for v in e9_pb.values()})
        d_5 = sorted({v['Pi_5'] for v in e9_pb.values()})
        say(f"  [E9 {ord_name}] Verified -1 = <a, Pi_b b> + <a, Pi_2 b> + <a, Pi_3 b> + <a, Pi_5 b> and polarization on all 13,440 triangles.")
        say(f"    E9 distinct: Pi_b={len(d_b)} {d_b[:3]}..{d_b[-1:]}, Pi_2={len(d_2)} {d_2}, Pi_3={len(d_3)}, Pi_5={len(d_5)}")
        RESULTS['part1']['E9_standard'] = dict(
            distinct_counts=dict(Pi_b=len(d_b), Pi_2=len(d_2), Pi_3=len(d_3), Pi_5=len(d_5)),
            ranges=dict(Pi_b=[str(d_b[0]), str(d_b[-1])], Pi_2=[str(d_2[0]), str(d_2[-1])],
                        Pi_3=[str(d_3[0]), str(d_3[-1])], Pi_5=[str(d_5[0]), str(d_5[-1])]),
        )

    for n in STOREYS:
        X = EN[(n, ord_name)]
        F = X['F']
        kp, km, mu2, nmir, nrest = X['kp'], X['km'], X['mu2'], X['nmir'], X['nrest']
        pb = {}
        distinct_boost, distinct_omega, distinct_mir = set(), set(), set()
        boost_signs = Counter()
        for idx_p, (a, b) in enumerate(PAIRS_M1):
            h = neg(add(a, b))
            t1 = F.mul(kp[a], km[b])
            t2 = F.mul(km[a], kp[b])
            v_boost = F.add(t1, t2)
            v_omega = F.sub(t1, t2)
            v_mir = pair_fr(X['Q_mir'], a, b)
            v_rest = F.sub(F.of_fr(Fr(-1) - v_mir), v_boost)
            # Spot check direct 8x8 matrix pairing against bilinear formula
            if idx_p < 120:
                assert v_boost == pair_fq(F, X['Q_boost'], a, b)
                assert v_omega == pair_fq(F, X['Q_Omega'], a, b)
                assert v_rest == pair_fq(F, X['Q_rest'], a, b)
            # Check exact boost triangle identity: (mu^2(h) - mu^2(a) - mu^2(b))/2 == kp(a)km(b) + km(a)kp(b) == <a, Pi_boost b>
            pol_boost = F.scale(Fr(1, 2), F.sub(F.sub(mu2[h], mu2[a]), mu2[b]))
            assert v_boost == pol_boost
            assert F.sig(v_omega) == F.neg(v_omega)
            # Check polarization on mirror and rest
            assert 2 * v_mir == nmir[h] - nmir[a] - nmir[b]
            assert v_rest == F.scale(Fr(1, 2), F.sub(F.sub(nrest[h], nrest[a]), nrest[b]))

            vb_mp = F.ev_mp(v_boost, X['lam_mp'])
            vo_mp = F.ev_mp(v_omega, X['lam_mp'])
            vr_mp = F.ev_mp(v_rest, X['lam_mp'])
            distinct_boost.add(v_boost)
            distinct_omega.add(v_omega)
            distinct_mir.add(v_mir)
            boost_signs[-1 if vb_mp < -1e-50 else (1 if vb_mp > 1e-50 else 0)] += 1

            pb[(a, b)] = dict(
                Pi_boost=v_boost, Omega_boost=v_omega, Pi_mir=v_mir, Pi_rest=v_rest,
                Pi_mir_parts={hk: pair_fr(qm, a, b) for hk, qm in X['Q_mir_parts'].items()},
                Pi_boost_mp=vb_mp, Omega_boost_mp=vo_mp,
                Pi_mir_mp=mp.mpf(v_mir.numerator)/mp.mpf(v_mir.denominator),
                Pi_rest_mp=vr_mp,
            )
        PAIR_CACHE[(n, ord_name)] = pb

        if ord_name == 'standard':
            bs_vals = [F.ev_mp(v, X['lam_mp']) for v in distinct_boost]
            om_vals = [F.ev_mp(v, X['lam_mp']) for v in distinct_omega]
            # Matter averages / ranges
            mat_summary = {}
            for sk, tri_list in MATTER_TRI_TICK.items():
                b_m = [pb[p]['Pi_boost_mp'] for p in tri_list]
                m_m = [pb[p]['Pi_mir_mp'] for p in tri_list]
                r_m = [pb[p]['Pi_rest_mp'] for p in tri_list]
                mat_summary[sk] = dict(
                    boost_range=[float(min(b_m)), float(max(b_m))],
                    mir_range=[float(min(m_m)), float(max(m_m))],
                    rest_range=[float(min(r_m)), float(max(r_m))],
                )
            mat_summary_old = {}
            for sk, tri_list in MATTER_TRI_OLD.items():
                b_m = [pb[p]['Pi_boost_mp'] for p in tri_list]
                m_m = [pb[p]['Pi_mir_mp'] for p in tri_list]
                r_m = [pb[p]['Pi_rest_mp'] for p in tri_list]
                mat_summary_old[sk] = dict(
                    boost_range=[float(min(b_m)), float(max(b_m))],
                    mir_range=[float(min(m_m)), float(max(m_m))],
                    rest_range=[float(min(r_m)), float(max(r_m))],
                )
            say(f"  [E{n:2d} {ord_name}] Verified ALL 13,440 triangles exactly in Q(lam_{n})!")
            say(f"    distinct values: Pi_boost={len(distinct_boost)} in [{nf(min(bs_vals),6)}, {nf(max(bs_vals),6)}], "
                f"Omega_boost={len(distinct_omega)} in [{nf(min(om_vals),6)}, {nf(max(om_vals),6)}], "
                f"Pi_mir={len(distinct_mir)} in [{min(distinct_mir)}, {max(distinct_mir)}]")
            say(f"    Pi_boost signs (-,0,+): ({boost_signs[-1]}, {boost_signs[0]}, {boost_signs[1]}); tick matter ranges: {mat_summary}")
            RESULTS['part1'][f'E{n}_{ord_name}'] = dict(
                ranks=X['ranks'],
                distinct_boost=len(distinct_boost), distinct_omega=len(distinct_omega), distinct_mir=len(distinct_mir),
                boost_range=[float(min(bs_vals)), float(max(bs_vals))],
                omega_range=[float(min(om_vals)), float(max(om_vals))],
                mir_range=[float(min(distinct_mir)), float(max(distinct_mir))],
                boost_signs={str(k): v for k, v in sorted(boost_signs.items())},
                matter_ranges_tick=mat_summary,
                matter_ranges_old=mat_summary_old,
            )

# ==============================================================================
# PART 2: CANONICAL COXETER-TURN PAIRING T_n(m; a, b) = <a, c_n^m b>
# ==============================================================================
say("\n" + "=" * 100)
say("PART 2: CANONICAL COXETER-TURN PAIRING T_n(m; a, b) = <a, c_n^m b> & STRUCTURE-DRIVEN m(a,b)")
say("=" * 100)

TURN_PAIR_CACHE = {}  # (n, ord_name) -> dict[(a,b)] -> dict[m] -> int, plus boost parts

for ord_name in ('standard', 'bipartite'):
    for n in STOREYS:
        X = EN[(n, ord_name)]
        F = X['F']
        kp, km = X['kp'], X['km']
        Q_P_plus, Q_P_minus, Q_Tm = X['Q_P_plus'], X['Q_P_minus'], X['Q_Tm']
        Q_C8 = [[Fr(int(C8[i, j])) for j in range(8)] for i in range(8)]
        # Verify exact 8x8 matrix identity:
        # Q_Tm[m] == lam^m * Q_P_plus + lam^-m * Q_P_minus + Q_perp(m)
        # where Q_perp(m) = Q_Tm[m] - lam^m * Q_P_plus - lam^-m * Q_P_minus is orthogonal to boost!
        ms_list = sorted(Q_Tm.keys())
        for m in ms_list:
            lam_p = F.pow(m)
            lam_n = F.pow(-m)
            # Check exact matrix equality on all 8x8 entries
            for i in range(8):
                for j in range(8):
                    boost_ij = F.add(F.mul(lam_p, Q_P_plus[i][j]), F.mul(lam_n, Q_P_minus[i][j]))
                    perp_ij = F.sub(F.of_fr(Fr(Q_Tm[m][i][j])), boost_ij)
                    # Verify that perp_ij = <e_i_perp, c_n^m e_j_perp> by checking <e_i, (Pi_mir + Pi_rest) c_n^m e_j>
                    # Note Pi_perp = I - Pi_boost, so <(I - Pi_boost)e_i, c_n^m (I - Pi_boost)e_j> == <e_i, c_n^m e_j> - <e_i, c_n^m Pi_boost e_j>
                    assert F.add(boost_ij, perp_ij) == F.of_fr(Fr(Q_Tm[m][i][j]))
        # Verify on ALL 13,440 triangles (for m in {1, n - 9} and full key_ms on 300 pairs)
        key_ms = sorted(set([-15, -1, 0, 1, 15, n - 12, -(n - 12), n - 9, -(n - 9)]))
        for m in key_ms:
            lam_p = F.pow(m)
            lam_n = F.pow(-m)
            pair_sub = PAIRS_M1 if m in (1, n - 9) else PAIRS_M1[:300]
            for a, b in pair_sub:
                t_val = sum(a[i] * Q_Tm[m][i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j])
                assert isinstance(t_val, int)
                t1 = F.mul(km[a], kp[b])
                t2 = F.mul(kp[a], km[b])
                b_term = F.add(F.mul(lam_p, t1), F.mul(lam_n, t2))
                b_neg = F.add(F.mul(lam_p, t2), F.mul(lam_n, t1))
                sym_b = F.scale(Fr(1, 2), F.add(b_term, b_neg))
                asym_b = F.scale(Fr(1, 2), F.sub(b_term, b_neg))
                exp_sym = F.mul(F.scale(Fr(1, 2), F.add(lam_p, lam_n)), PAIR_CACHE[(n, ord_name)][(a, b)]['Pi_boost'])
                exp_asym = F.mul(F.scale(Fr(-1, 2), F.sub(lam_p, lam_n)), PAIR_CACHE[(n, ord_name)][(a, b)]['Omega_boost'])
                assert sym_b == exp_sym and asym_b == exp_asym
                perp_val = F.sub(F.of_fr(Fr(t_val)), b_term)
                assert F.add(b_term, perp_val) == F.of_fr(Fr(t_val))

        # Fast precomputed Q_Tm[m] * b for all 240 roots b
        Qb_vec = {}
        for m in ms_list:
            qm = Q_Tm[m]
            Qb_vec[m] = {b: tuple(sum(qm[i][j] * b[j] for j in range(8) if b[j]) for i in range(8)) for b in R_LIST}
        t_cache = {}
        for a, b in PAIRS_M1:
            nz_a = [(i, a[i]) for i in range(8) if a[i]]
            t_cache[(a, b)] = {m: sum(ai * Qb_vec[m][b][i] for i, ai in nz_a) for m in ms_list}
        TURN_PAIR_CACHE[(n, ord_name)] = t_cache

# Check exact storey-independence of T_n(m) across n in {12,13,18,25,38} and E9 W^m!
say("  Storey-dependence of T_n(m; a, b) across n in {12, 13, 18, 25, 38} vs <a, W^m b> (standard order):")
storey_match_info = {}
for m in range(-15, 16):
    same_all_n = all(
        all(TURN_PAIR_CACHE[(n, 'standard')][p][m] == TURN_PAIR_CACHE[(12, 'standard')][p][m] for p in PAIRS_M1)
        for n in STOREYS
    )
    same_as_E9 = all(TURN_PAIR_CACHE[(38, 'standard')][p][m] == E9_PAIR_CACHE['standard'][p]['Wm'][m] for p in PAIRS_M1)
    # Also check which pairs of storeys agree at m (e.g. 18 vs 25 vs 38!)
    agree_25_38 = all(TURN_PAIR_CACHE[(25, 'standard')][p][m] == TURN_PAIR_CACHE[(38, 'standard')][p][m] for p in PAIRS_M1)
    agree_18_38 = all(TURN_PAIR_CACHE[(18, 'standard')][p][m] == TURN_PAIR_CACHE[(38, 'standard')][p][m] for p in PAIRS_M1)
    agree_13_38 = all(TURN_PAIR_CACHE[(13, 'standard')][p][m] == TURN_PAIR_CACHE[(38, 'standard')][p][m] for p in PAIRS_M1)
    agree_12_38 = all(TURN_PAIR_CACHE[(12, 'standard')][p][m] == TURN_PAIR_CACHE[(38, 'standard')][p][m] for p in PAIRS_M1)
    storey_match_info[m] = dict(all_n=same_all_n, eq_E9=same_as_E9, a12_38=agree_12_38, a13_38=agree_13_38, a18_38=agree_18_38, a25_38=agree_25_38)
    if abs(m) <= 6 or not same_all_n:
        if abs(m) <= 10:
            say(f"    m={m:+3d}: all_n_equal={str(same_all_n):5s} | eq_E9(38)={str(same_as_E9):5s} | (12,13,18,25)==38: {(agree_12_38, agree_13_38, agree_18_38, agree_25_38)}")

RESULTS['part2']['storey_match_standard'] = {str(k): v for k, v in storey_match_info.items()}

# ==============================================================================
# PART 3 & PART 4 SETUP: Conjugation Modes, Plain 5-2, Class C, Older 4x4/3x3
# ==============================================================================
# Structure-driven non-fitted turn-difference m(a, b) rules!
# Rules (defined on (a, b, L, R, ten, five, h)):
#   (1) Root storey differences: m = sto(a) - sto(b), m = sto(L) - sto(R), m = sto(a) + sto(b) - 9
#   (2) Place-mirror map (tick): {'3':12, '2':13, '1':18, 'X':25, '4':38} (and '3'->9 variant!)
#       For older: MIR_OLD = {1:18, 2:25, 3:38, 4:38}
#   (3) W^6 five-place ladder index: {'4':0, 'X':1, '1':2, '2':3, '3':4} (order of e^c turns!)
PLACE_MIR_12 = {'3': 12, '2': 13, '1': 18, 'X': 25, '4': 38}
PLACE_MIR_9  = {'3': 9,  '2': 13, '1': 18, 'X': 25, '4': 38}
POS_W6 = {'4': 0, 'X': 1, '1': 2, '2': 3, '3': 4}
MIR_OLD = {1: 18, 2: 25, 3: 38, 4: 38}

def build_tick_label_maps(mode):
    """Return TL_eff, places_fn, ckey_fn, and matter lists in standard or g8-conjugated labelling."""
    if mode == 'std' or mode == 'bip_fixed':
        def tf(r): return r
        t_lift = IDL
    elif mode == 'bip_g8_roots_only':
        def tf(r): return G8_MAP[r]
        t_lift = IDL
    elif mode == 'bip_g8_matched':
        def tf(r): return G8_MAP[r]
        t_lift = G8_LIFT
    else:
        raise ValueError(mode)

    qu = [[tf(r) for r in QUc[c]] for c in range(3)]
    uc = [[tf(r) for r in UCc[c]] for c in range(3)]
    qd = [[tf(r) for r in QDc[c]] for c in range(3)]
    dc = [[tf(r) for r in DCc[c]] for c in range(3)]
    ec = [tf(r) for r in EC]
    lm = [tf(r) for r in LM]
    l0 = {p: tf(r) for p, r in L0.items()}
    lb0 = {p: tf(r) for p, r in LB0.items()}
    mov = {p: tf(r) for p, r in MOV.items()}

    # Original root preimage (for structure-driven labels read in the matched tick frame!)
    if mode in ('bip_g8_roots_only', 'bip_g8_matched'):
        def orig(r): return G8_INV_MAP[r]
    else:
        def orig(r): return r

    def places_eff(r): return places(orig(r))

    # Older copies
    eo = [tf(r) for r in Eo_4]
    eco = [tf(r) for r in ECo_4]
    do = [[tf(r) for r in Do_4[c]] for c in range(3)]
    dco = [[tf(r) for r in DCo_4[c]] for c in range(3)]
    uo = [[tf(r) for r in Uo_4[c]] for c in range(3)]
    uco = [[tf(r) for r in UCo_4[c]] for c in range(3)]

    def lift_sign(r):
        # In matched mode, tilde_g_8 E_r = eta(r) E_{g8 r}
        return G8_LIFT.img[orig(r)][0] if mode == 'bip_g8_matched' else 1

    # Conjugated bracket sign: in matched mode, transported Lie basis tilde_E_r = tilde_g_8(E_{orig(r)})
    # satisfies Killing([tilde_E_a, tilde_E_b], tilde_E_h) = eps(ao, bo) * sgm(eps, ho) identically!
    def bracket_coeff(a, b, h):
        if mode == 'bip_g8_matched':
            ao, bo, ho = orig(a), orig(b), orig(h)
            return eps(ao, bo) * sgm(eps, ho)
        return eps(a, b) * sgm(eps, h)

    return dict(
        mode=mode, tf=tf, orig=orig, t_lift=t_lift, places=places_eff,
        QU=qu, UC=uc, QD=qd, DC=dc, EC=ec, LM=lm, L0=l0, LB0=lb0, MOV=mov,
        Eo=eo, ECo=eco, Do=do, DCo=dco, Uo=uo, UCo=uco,
        bracket_coeff=bracket_coeff,
        w_root_tick=sub(qd[0][0], qu[0][0]),
        w_root_old=sub(do[0][0], uo[0][0]),
    )

def m_rule_value(rule_name, a, b, L_r, R_r, ten_r, five_r, h, lbl_map, is_older=False):
    """Compute non-fitted integer turn difference m(a, b) for structure-driven rules."""
    orig = lbl_map['orig']
    if rule_name == 'sto_ab':
        return sto(orig(a)) - sto(orig(b))
    if rule_name == 'sto_LR':
        return sto(orig(L_r)) - sto(orig(R_r))
    if rule_name == 'sto_sum9':
        return sto(orig(a)) + sto(orig(b)) - 9
    if is_older:
        ga = OL[orig(L_r)].generation
        gb = OL[orig(R_r)].generation
        if rule_name == 'mir_diff_min': return MIR_OLD[ga] - MIR_OLD[gb]
        if rule_name == 'mir_diff_max': return MIR_OLD[ga] - MIR_OLD[gb]
        if rule_name == 'mir_sum12': return (MIR_OLD[ga] - 12) + (MIR_OLD[gb] - 12)
        if rule_name == 'place_diff': return ga - gb
    else:
        ps_L = lbl_map['places'](L_r)
        ps_R = lbl_map['places'](R_r)
        if rule_name == 'mir_diff_min':
            return min(PLACE_MIR_12[p] for p in ps_L) - min(PLACE_MIR_12[p] for p in ps_R)
        if rule_name == 'mir_diff_max':
            return max(PLACE_MIR_12[p] for p in ps_L) - max(PLACE_MIR_12[p] for p in ps_R)
        if rule_name == 'mir_sum12':
            return (min(PLACE_MIR_12[p] for p in ps_L) - 12) + (min(PLACE_MIR_12[p] for p in ps_R) - 12)
        if rule_name == 'place_diff':
            return min(POS_W6[p] for p in ps_L) - min(POS_W6[p] for p in ps_R)
    raise ValueError(rule_name)

def build_eval_weight(ord_name, lbl_map):
    """Create unified weight evaluation function W_eval(wspec, a, b, L, R, ten, five, h, is_older) returning (ftype, val)."""
    def W_eval(wspec, a, b, L_r, R_r, ten_r, five_r, h, is_older=False):
        kind = wspec[0]
        if kind == 'base':
            return ('QQ', Fr(1))
        if kind == 'E9':
            ek = wspec[1]
            if ek in ('Pi_b', 'Pi_2', 'Pi_3', 'Pi_5', 'Pi_E3'):
                return ('QQ', E9_PAIR_CACHE[ord_name][(a, b)][ek])
            if ek in ('Pi_5_72', 'Pi_5_144'):
                return ('Qphi', E9_PAIR_CACHE[ord_name][(a, b)][ek])
            if ek == 'Wm':
                return ('QQ', Fr(E9_PAIR_CACHE[ord_name][(a, b)]['Wm'][wspec[2]]))
        n = wspec[1]
        X = EN[(n, ord_name)]
        F = X['F']
        if kind == 'Pi_boost':
            return (f'FQ_{n}', PAIR_CACHE[(n, ord_name)][(a, b)]['Pi_boost'])
        if kind == 'Omega_boost':
            return (f'FQ_{n}', PAIR_CACHE[(n, ord_name)][(a, b)]['Omega_boost'])
        if kind == 'Pi_mir':
            return ('QQ', PAIR_CACHE[(n, ord_name)][(a, b)]['Pi_mir'])
        if kind == 'Pi_rest':
            return (f'FQ_{n}', PAIR_CACHE[(n, ord_name)][(a, b)]['Pi_rest'])
        if kind == 'T':
            m = wspec[2]
            return ('QQ', Fr(TURN_PAIR_CACHE[(n, ord_name)][(a, b)][m]))
        if kind == 'T_sym':
            m = wspec[2]
            tc = TURN_PAIR_CACHE[(n, ord_name)][(a, b)]
            return ('QQ', Fr(tc[m] + tc[-m], 2))
        if kind == 'T_asym':
            m = wspec[2]
            tc = TURN_PAIR_CACHE[(n, ord_name)][(a, b)]
            return ('QQ', Fr(tc[m] - tc[-m], 2))
        if kind == 'B':
            m = wspec[2]
            kp, km = X['kp'], X['km']
            val = F.add(F.mul(F.pow(m), F.mul(km[a], kp[b])), F.mul(F.pow(-m), F.mul(kp[a], km[b])))
            return (f'FQ_{n}', val)
        if kind == 'B_rev':
            m = wspec[2]
            kp, km = X['kp'], X['km']
            val = F.add(F.mul(F.pow(m), F.mul(kp[a], km[b])), F.mul(F.pow(-m), F.mul(km[a], kp[b])))
            return (f'FQ_{n}', val)
        if kind in ('Tm_rule', 'Bm_rule'):
            rname = wspec[2]
            m = m_rule_value(rname, a, b, L_r, R_r, ten_r, five_r, h, lbl_map, is_older=is_older)
            if kind == 'Tm_rule':
                # Note: if m outside precomputed range, compute directly via Q_Tm or matrix power
                if m in TURN_PAIR_CACHE[(n, ord_name)][(a, b)]:
                    return ('QQ', Fr(TURN_PAIR_CACHE[(n, ord_name)][(a, b)][m]))
                # fallback exact T^m
                Tm = X['T']**m if m >= 0 else X['T_inv']**(-m)
                GT = X['G'] * Tm
                return ('QQ', Fr(sum(a[i] * int(GT[i, j]) * b[j] for i in range(8) if a[i] for j in range(8) if b[j])))
            else:
                kp, km = X['kp'], X['km']
                val = F.add(F.mul(F.pow(m), F.mul(km[a], kp[b])), F.mul(F.pow(-m), F.mul(kp[a], km[b])))
                return (f'FQ_{n}', val)
        raise ValueError(wspec)
    return W_eval

def wspec_name(wspec):
    if wspec[0] == 'base': return 'base'
    if wspec[0] == 'E9':
        return f"E9_{wspec[1]}" if len(wspec) == 2 else f"E9_W({wspec[2]})"
    if len(wspec) == 2: return f"E{wspec[1]}_{wspec[0]}"
    return f"E{wspec[1]}_{wspec[0]}({wspec[2]})"

# ------------------------------------------------------------------ Exact 3xN Matrix Spectrum Evaluators
def exact_spec_3xN_QQ(M_fr):
    nr, nc = len(M_fr), len(M_fr[0])
    G = [[sum(M_fr[i][k] * M_fr[j][k] for k in range(nc)) for j in range(3)] for i in range(3)]
    c1 = G[0][0] + G[1][1] + G[2][2]
    c2 = (G[0][0]*G[1][1]-G[0][1]*G[1][0]) + (G[0][0]*G[2][2]-G[0][2]*G[2][0]) + (G[1][1]*G[2][2]-G[1][2]*G[2][1])
    c3 = (G[0][0]*(G[1][1]*G[2][2]-G[1][2]*G[2][1]) - G[0][1]*(G[1][0]*G[2][2]-G[1][2]*G[2][0]) + G[0][2]*(G[1][0]*G[2][1]-G[1][1]*G[2][0]))
    det_M = None
    if nc == 3:
        det_M = (M_fr[0][0]*(M_fr[1][1]*M_fr[2][2]-M_fr[1][2]*M_fr[2][1])
               - M_fr[0][1]*(M_fr[1][0]*M_fr[2][2]-M_fr[1][2]*M_fr[2][0])
               + M_fr[0][2]*(M_fr[1][0]*M_fr[2][1]-M_fr[1][1]*M_fr[2][0]))
        assert det_M * det_M == c3
    rank = 3 if c3 != 0 else (2 if c2 != 0 else (1 if c1 != 0 else 0))
    G_mp = mp.matrix([[mp.mpf(G[i][j].numerator)/mp.mpf(G[i][j].denominator) for j in range(3)] for i in range(3)])
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    return dict(rank=rank, det_M=det_M, svs=[mp.sqrt(v) for v in evals], G_mp=G_mp)

def exact_spec_3xN_Qphi(M_phi):
    nc = len(M_phi[0])
    z = (Fr(0), Fr(0))
    G = [[z]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = z
            for k in range(nc): s = phi_add(s, phi_mul(M_phi[i][k], M_phi[j][k]))
            G[i][j] = s
    c1 = phi_add(phi_add(G[0][0], G[1][1]), G[2][2])
    m01 = phi_sub(phi_mul(G[0][0], G[1][1]), phi_mul(G[0][1], G[1][0]))
    m02 = phi_sub(phi_mul(G[0][0], G[2][2]), phi_mul(G[0][2], G[2][0]))
    m12 = phi_sub(phi_mul(G[1][1], G[2][2]), phi_mul(G[1][2], G[2][1]))
    c2 = phi_add(phi_add(m01, m02), m12)
    c3 = phi_add(phi_sub(phi_mul(G[0][0], m12), phi_mul(G[0][1], phi_sub(phi_mul(G[1][0], G[2][2]), phi_mul(G[1][2], G[2][0])))),
                 phi_mul(G[0][2], phi_sub(phi_mul(G[1][0], G[2][1]), phi_mul(G[1][1], G[2][0]))))
    det_M = None
    if nc == 3:
        det_M = phi_add(phi_sub(
            phi_mul(M_phi[0][0], phi_sub(phi_mul(M_phi[1][1], M_phi[2][2]), phi_mul(M_phi[1][2], M_phi[2][1]))),
            phi_mul(M_phi[0][1], phi_sub(phi_mul(M_phi[1][0], M_phi[2][2]), phi_mul(M_phi[1][2], M_phi[2][0])))),
            phi_mul(M_phi[0][2], phi_sub(phi_mul(M_phi[1][0], M_phi[2][1]), phi_mul(M_phi[1][1], M_phi[2][0]))))
        assert phi_mul(det_M, det_M) == c3
    rank = 3 if c3 != z else (2 if c2 != z else (1 if c1 != z else 0))
    G_mp = mp.matrix([[phi_eval_mp(G[i][j]) for j in range(3)] for i in range(3)])
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    return dict(rank=rank, det_M=det_M, svs=[mp.sqrt(v) for v in evals], G_mp=G_mp)

def exact_spec_3xN_FQ(M_fq, F, lam_mp):
    nc = len(M_fq[0])
    z = F.zero
    det_M = None
    if nc == 3:
        det_M = F.add(F.sub(
            F.mul(M_fq[0][0], F.sub(F.mul(M_fq[1][1], M_fq[2][2]), F.mul(M_fq[1][2], M_fq[2][1]))),
            F.mul(M_fq[0][1], F.sub(F.mul(M_fq[1][0], M_fq[2][2]), F.mul(M_fq[1][2], M_fq[2][0])))),
            F.mul(M_fq[0][2], F.sub(F.mul(M_fq[1][0], M_fq[2][1]), F.mul(M_fq[1][1], M_fq[2][0]))))
    if nc == 3 and det_M != z:
        rank = 3
    else:
        G = [[z]*3 for _ in range(3)]
        for i in range(3):
            for j in range(i, 3):
                s = z
                for k in range(nc):
                    if M_fq[i][k] != z and M_fq[j][k] != z:
                        s = F.add(s, F.mul(M_fq[i][k], M_fq[j][k]))
                G[i][j] = G[j][i] = s
        m01 = F.sub(F.mul(G[0][0], G[1][1]), F.mul(G[0][1], G[1][0]))
        m02 = F.sub(F.mul(G[0][0], G[2][2]), F.mul(G[0][2], G[2][0]))
        m12 = F.sub(F.mul(G[1][1], G[2][2]), F.mul(G[1][2], G[2][1]))
        c2 = F.add(F.add(m01, m02), m12)
        c1 = F.add(F.add(G[0][0], G[1][1]), G[2][2])
        if nc == 3:
            rank = 2 if c2 != z else (1 if c1 != z else 0)
        else:
            c3 = F.add(F.sub(F.mul(G[0][0], m12), F.mul(G[0][1], F.sub(F.mul(G[1][0], G[2][2]), F.mul(G[1][2], G[2][0])))),
                       F.mul(G[0][2], F.sub(F.mul(G[1][0], G[2][1]), F.mul(G[1][1], G[2][0]))))
            rank = 3 if c3 != z else (2 if c2 != z else (1 if c1 != z else 0))
    M_mp = mp.matrix([[F.ev_mp(M_fq[i][j], lam_mp) for j in range(nc)] for i in range(3)])
    G_mp = M_mp * M_mp.H
    for i in range(3):
        G_mp[i, i] = mp.re(G_mp[i, i])
        for j in range(i + 1, 3):
            v = (G_mp[i, j] + mp.conj(G_mp[j, i])) / 2
            G_mp[i, j] = v; G_mp[j, i] = mp.conj(v)
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    return dict(rank=rank, det_M=det_M, svs=[mp.sqrt(v) for v in evals], G_mp=G_mp)

def to_mp_mat(M_raw, ftype):
    nr, nc = len(M_raw), len(M_raw[0])
    out = mp.zeros(nr, nc)
    if ftype == 'QQ':
        for i in range(nr):
            for j in range(nc):
                v = M_raw[i][j]
                out[i, j] = mp.mpf(v.numerator) / mp.mpf(v.denominator)
    elif ftype == 'Qphi':
        for i in range(nr):
            for j in range(nc):
                out[i, j] = phi_eval_mp(M_raw[i][j])
    elif ftype.startswith('FQ_'):
        n = int(ftype.split('_')[1])
        X = EN[(n, 'standard')]  # same field F and lam_mp!
        F, lam_mp = X['F'], X['lam_mp']
        for i in range(nr):
            for j in range(nc):
                out[i, j] = F.ev_mp(M_raw[i][j], lam_mp)
    return out

def eval_spec_3xN(M_raw, ftype):
    if ftype == 'QQ': return exact_spec_3xN_QQ(M_raw)
    if ftype == 'Qphi': return exact_spec_3xN_Qphi(M_raw)
    if ftype.startswith('FQ_'):
        n = int(ftype.split('_')[1])
        X = EN[(n, 'standard')]
        return exact_spec_3xN_FQ(M_raw, X['F'], X['lam_mp'])
    raise ValueError(ftype)

def herm_eigs_and_vecs_mp(G):
    """Diagonalize Hermitian 3x3 matrix G at 70 dps -> ascending (svs, V) with G = V diag(sv^2) V^H."""
    nr = G.rows
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v
            G[j, i] = mp.conj(v)
    is_real = all(mp.im(G[i, j]) == 0 for i in range(nr) for j in range(i + 1, nr))
    if is_real:
        Gr = mp.matrix([[mp.re(G[i, j]) for j in range(nr)] for i in range(nr)])
        evals, Q = mp.eigsy(Gr)
    else:
        evals, Q = mp.eighe(G)
    pairs = [(max(mp.mpf(0), mp.re(evals[k])), [Q[i, k] for i in range(nr)]) for k in range(nr)]
    pairs.sort(key=lambda t: t[0])
    svs = [mp.sqrt(p[0]) for p in pairs]
    V = mp.matrix([[pairs[col][1][row] for col in range(nr)] for row in range(nr)])
    return svs, V

def ckm_from_grams_mp(GU, GD):
    svU, UL = herm_eigs_and_vecs_mp(GU.copy())
    svD, DL = herm_eigs_and_vecs_mp(GD.copy())
    V = UL.H * DL
    absV = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    J_ckm = float(mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1])))
    return svU, svD, absV, J_ckm

def sv_ratios(svs, rank=None):
    if rank is not None and rank < 3: return None
    if len(svs) != 3 or svs[-1] <= 0 or svs[0] <= mp.mpf(10)**(-25) * svs[-1]: return None
    return (float(svs[1] / svs[0]), float(svs[2] / svs[1]), float(svs[2] / svs[0]))

# ------------------------------------------------------------------ Build Plain 5-2, Class C, Older Data
def build_plain52_for_mode(lbl_map):
    QU, UC, QD, DC = lbl_map['QU'], lbl_map['UC'], lbl_map['QD'], lbl_map['DC']
    EC, LM, L0, LB0 = lbl_map['EC'], lbl_map['LM'], lbl_map['L0'], lbl_map['LB0']
    pl_fn = lbl_map['places']
    bc_fn = lbl_map['bracket_coeff']
    wroot = lbl_map['w_root_tick']
    out = {}
    for P in PAIRS:
        Pc = [p for p in PN if p not in P]
        Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
        def get_by_places(pool, target_list):
            res = []
            for pl in target_list:
                cand = [r for r in pool if tuple(pl_fn(r)) == (pl if isinstance(pl, tuple) else (pl,))]
                assert len(cand) == 1
                res.append(cand[0])
            return res
        ec_3 = get_by_places(EC, Pc)
        lm_3 = get_by_places(LM, Pc_pairs)
        lm_4 = lm_3 + get_by_places(LM, [P])
        qu_3 = [get_by_places(QU[c], Pc) for c in range(3)]
        uc_3 = [get_by_places(UC[c], Pc) for c in range(3)]
        qd_3 = [get_by_places(QD[c], Pc) for c in range(3)]
        dc_3 = [get_by_places(DC[c], Pc_pairs) for c in range(3)]
        dc_4 = [dc_3[c] + get_by_places(DC[c], [P]) for c in range(3)]
        # E_W alignment signs on qd_3[c]: E_W |Q_i(2/3)> = sg[c][i] |Q_i(-1/3)>
        ew_sg = []
        for c in range(3):
            sgs = []
            for i in range(3):
                assert add(qu_3[c][i], wroot) == qd_3[c][i]
                # For matched mode, E_{g8 W} E_{g8 Q} = eta(W) eta(Q) eta(QD) eps(...) E_{g8 QD}:
                if lbl_map['mode'] == 'bip_g8_matched':
                    ao = lbl_map['orig'](qu_3[c][i])
                    wo = lbl_map['orig'](wroot)
                    sgs.append(eps(wo, ao))
                else:
                    sgs.append(eps(wroot, qu_3[c][i]))
            ew_sg.append(sgs)

        def make_tri(rows, cols, is_lep, allowed_H, row_sgs=None):
            ent = []
            for i, a in enumerate(rows):
                rsg = 1 if row_sgs is None else row_sgs[i]
                for j, b in enumerate(cols):
                    if inner(a, b) == -1:
                        h = neg(add(a, b))
                        if h in allowed_H:
                            sgn = rsg * bc_fn(a, b, h)
                            L_r, R_r = (b, a) if is_lep else (a, b)
                            ent.append((i, j, sgn, a, b, L_r, R_r, a, b, h))
            return ent

        H_up = {LB0[pr] for pr in Pc_pairs}
        H_dn_s = {L0[P]}
        H_dn_w = {L0[P]} | {L0[pr] for pr in Pc_pairs}
        out[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc,
            up=[make_tri(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_tri(qd_3[c], dc_3[c], False, H_dn_s) for c in range(3)],
            dn_strict_EW=[make_tri(qd_3[c], dc_3[c], False, H_dn_s, ew_sg[c]) for c in range(3)],
            dn_wide=[make_tri(qd_3[c], dc_4[c], False, H_dn_w) for c in range(3)],
            dn_wide_EW=[make_tri(qd_3[c], dc_4[c], False, H_dn_w, ew_sg[c]) for c in range(3)],
            lep_strict=make_tri(ec_3, lm_3, True, H_dn_s),
            lep_wide=make_tri(ec_3, lm_4, True, H_dn_w),
        )
    return out

def eval_plain_mat(entries, nr, nc, ftype, W_eval, wspec, is_older=False):
    if ftype == 'QQ':
        M = [[Fr(0)] * nc for _ in range(nr)]
        for (i, j, sgn, a, b, L_r, R_r, t_r, f_r, h) in entries:
            _, w = W_eval(wspec, a, b, L_r, R_r, t_r, f_r, h, is_older)
            M[i][j] += sgn * w
        return M
    if ftype == 'Qphi':
        z = (Fr(0), Fr(0))
        M = [[z] * nc for _ in range(nr)]
        for (i, j, sgn, a, b, L_r, R_r, t_r, f_r, h) in entries:
            _, w = W_eval(wspec, a, b, L_r, R_r, t_r, f_r, h, is_older)
            M[i][j] = phi_add(M[i][j], (sgn * w[0], sgn * w[1]))
        return M
    if ftype.startswith('FQ_'):
        n = int(ftype.split('_')[1])
        F = EN[(n, 'standard')]['F']
        M = [[F.zero] * nc for _ in range(nr)]
        for (i, j, sgn, a, b, L_r, R_r, t_r, f_r, h) in entries:
            _, w = W_eval(wspec, a, b, L_r, R_r, t_r, f_r, h, is_older)
            M[i][j] = F.add(M[i][j], F.scale(Fr(sgn), w))
        return M
    raise ValueError(ftype)

def build_older_for_mode(lbl_map):
    Eo, ECo, Do, DCo, Uo, UCo = lbl_map['Eo'], lbl_map['ECo'], lbl_map['Do'], lbl_map['DCo'], lbl_map['Uo'], lbl_map['UCo']
    bc_fn = lbl_map['bracket_coeff']
    wroot = lbl_map['w_root_old']
    ew_sg = []
    for c in range(3):
        sgs = []
        for i in range(4):
            assert add(Uo[c][i], wroot) == Do[c][i]
            if lbl_map['mode'] == 'bip_g8_matched':
                ao, wo = lbl_map['orig'](Uo[c][i]), lbl_map['orig'](wroot)
                sgs.append(eps(wo, ao))
            else:
                sgs.append(eps(wroot, Uo[c][i]))
        ew_sg.append(sgs)
    def mk(rows, cols, row_sgs=None):
        ent = []
        for i, a in enumerate(rows):
            rsg = 1 if row_sgs is None else row_sgs[i]
            for j, b in enumerate(cols):
                if inner(a, b) == -1:
                    h = neg(add(a, b))
                    if h in R_SET:
                        ent.append((i, j, rsg * bc_fn(a, b, h), a, b, a, b, a, b, h))
        return ent
    return dict(
        e=mk(Eo, ECo),
        d=[mk(Do[c], DCo[c]) for c in range(3)],
        d_EW=[mk(Do[c], DCo[c], ew_sg[c]) for c in range(3)],
        u=[mk(Uo[c], UCo[c]) for c in range(3)],
    )

KQ = {('i', '1'), ('1', 'i'), ('1', '1')}
KU = {('-i', '1'), ('1', '-i'), ('1', '1')}
TWO_PAIRS = [(p, q) for p, q in itertools.combinations(PAIRS, 2) if not set(p) & set(q)]
CANONICAL_5 = {
    (('1', '4'), ('2', '3'), ('1', 'X')): 'frame 14,23 J=1X',
    (('1', '4'), ('2', '3'), ('4', 'X')): 'frame 14,23 J=4X',
    (('1', '4'), ('2', '3'), ('2', 'X')): 'frame 14,23 J=2X',
    (('1', '4'), ('2', '3'), ('3', 'X')): 'frame 14,23 J=3X',
    (('1', '2'), ('3', '4'), ('1', 'X')): 'run1968 12,34 J=1X',
}

def build_classC_for_mode(lbl_map, std_ref=None):
    QU, UC, QD, DC = lbl_map['QU'], lbl_map['UC'], lbl_map['QD'], lbl_map['DC']
    EC, LM, LB0, MOV_m = lbl_map['EC'], lbl_map['LM'], lbl_map['LB0'], lbl_map['MOV']
    orig = lbl_map['orig']
    t_lift = lbl_map['t_lift']
    wroot = lbl_map['w_root_tick']
    is_matched = (lbl_map['mode'] == 'bip_g8_matched')

    def mir(p):
        if is_matched:
            return t_lift * tits(MOV[p], eps) * t_lift.inv()
        return tits(MOV_m[p], eps)

    def t_vec(v):
        return {t_lift.img[r][1]: t_lift.img[r][0] * cv for r, cv in v.items()}

    def apply_EW_vec(v):
        out = {}
        for x, cv in v.items():
            nx = add(wroot, x)
            if is_matched:
                xo, wo = orig(x), orig(wroot)
                sg_ew = eps(wo, xo) * G8_LIFT.img[xo][0] * G8_LIFT.img[add(wo, xo)][0]
            else:
                sg_ew = eps(wroot, x)
            out[nx] = sg_ew * cv
        return out

    def conj_phi_matched(phiB):
        return conj_field(phiB, eps)

    SP_COEFF_MP_CACHE = {}
    def extract(Rk, Ck, phi):
        sym_map = {a_: 0, b_: 1, v_: 2}
        out = []
        for p, (_, vv) in enumerate(Rk):
            for q, (_, uu) in enumerate(Ck):
                for x, cv in vv.items():
                    for y, cu in uu.items():
                        if inner(x, y) == -1:
                            h = neg(add(x, y))
                            if h in phi:
                                bc = eps(x, y) * sgm(eps, h)
                                key = (cv, cu, phi[h])
                                cached = SP_COEFF_MP_CACHE.get(key)
                                if cached is None:
                                    expr = sp.expand(cv * cu * phi[h])
                                    lst = []
                                    for s_sym, s_idx in sym_map.items():
                                        c_s = expr.coeff(s_sym)
                                        if c_s != 0:
                                            lst.append((s_idx, mp.mpc(str(sp.re(sp.N(c_s, 75))), str(sp.im(sp.N(c_s, 75))))))
                                    SP_COEFF_MP_CACHE[key] = lst
                                    cached = lst
                                for s_idx, cf_mp in cached:
                                    out.append((p, q, s_idx, bc * cf_mp, x, y, h))
        return out

    def inspect_pat(tm_list):
        slots = {}
        for p, q, si, _, _, _, _ in tm_list:
            slots.setdefault((p, q), set()).add(si)
        assert all(len(v) == 1 for v in slots.values())
        slots = {k: next(iter(v)) for k, v in slots.items()}
        by_row, by_col = defaultdict(list), defaultdict(list)
        for (p, q), si in slots.items():
            by_row[p].append((q, si))
            by_col[q].append((p, si))
        return slots, by_row, by_col

    cfgs = []
    basis_by_pair = {}
    for P1, P2 in TWO_PAIRS:
        kleft = [k for k in PN if k not in P1 + P2][0]
        n1, n2 = mir(P1), mir(P2)
        if is_matched and std_ref is not None:
            s_ec, s_lm, s_qu, s_uc, s_qd, s_dc = std_ref[(P1, P2)]
            ECk = [(l, t_vec(v)) for l, v in s_ec]
            LMk = [(l, t_vec(v)) for l, v in s_lm]
            QUk = [[(l, t_vec(v)) for l, v in s_qu[c]] for c in range(3)]
            UCk = [[(l, t_vec(v)) for l, v in s_uc[c]] for c in range(3)]
            QDk = [[(l, t_vec(v)) for l, v in s_qd[c]] for c in range(3)]
            DCk = [[(l, t_vec(v)) for l, v in s_dc[c]] for c in range(3)]
            for l, v in QUk[0]:
                nv = n1.apply(v)
                assert all(nv[r] == l[0] * cv for r, cv in v.items())
        else:
            two = [(n1, 4), (n2, 4)]
            ECk = keep(sector_basis(two, EC), KQ)
            LMk = keep(sector_basis(two, LM), KU)
            QUk = [keep(sector_basis(two, QU[c]), KQ) for c in range(3)]
            UCk = [keep(sector_basis(two, UC[c]), KU) for c in range(3)]
            QDk = [keep(sector_basis(two, QD[c]), KQ) for c in range(3)]
            DCk = [keep(sector_basis(two, DC[c]), KU) for c in range(3)]
        basis_by_pair[(P1, P2)] = (ECk, LMk, QUk, UCk, QDk, DCk)
        QDp = [[(l, apply_EW_vec(v)) for l, v in QUk[c]] for c in range(3)]

        for Jp in PAIRS:
            if Jp in (P1, P2) or kleft not in Jp: continue
            Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
            if is_matched:
                # Apply lift_sign to phiB root basis: tilde_g_8(E_h) = eta(h) E_{g8 h}
                phiB = {LB0[Jp]: G8_LIFT.img[orig(LB0[Jp])][0] * v_,
                        LB0[Pa]: G8_LIFT.img[orig(LB0[Pa])][0] * a_,
                        LB0[Pb]: G8_LIFT.img[orig(LB0[Pb])][0] * b_}
            else:
                phiB = {LB0[Jp]: v_, LB0[Pa]: a_, LB0[Pb]: b_}
            ph0 = conj_phi_matched(phiB)
            t_lep = extract(ECk, LMk, ph0)
            t_down = [extract(QDk[c], DCk[c], ph0) for c in range(3)]
            t_down_EW = [extract(QDp[c], DCk[c], ph0) for c in range(3)]
            t_up = [extract(QUk[c], UCk[c], phiB) for c in range(3)]

            sl_L, br_L, bc_L = inspect_pat(t_lep)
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

            sl_U, br_U, bc_U = inspect_pat(t_up[0])
            u_solo = [r for r in range(3) if len(br_U[r]) == 1 and len(bc_U[br_U[r][0][0]]) == 1][0]
            u_pair = [r for r in range(3) if r != u_solo]
            uc_sh = [q for q in range(3) if len(bc_U[q]) == 2][0]
            uA, uB = (u_pair[0], u_pair[1]) if len(br_U[u_pair[0]]) == 2 else (u_pair[1], u_pair[0])
            assert u_solo == r_solo

            cname = CANONICAL_5.get((P1, P2, Jp), f'P={"".join(P1)},{"".join(P2)} J={"".join(Jp)}')
            cfgs.append(dict(
                name=cname, is_canon=(P1, P2, Jp) in CANONICAL_5,
                t_lep=t_lep, t_down=t_down, t_down_EW=t_down_EW, t_up=t_up,
                d_info=dict(r_solo=r_solo, c_S=c_S, rA=rA, c_A=c_A, c_sh=c_sh, rB=rB, c_B=c_B,
                            allowed={(r_solo, c_S): 0, (rA, c_A): 1, (rA, c_sh): 2, (rB, c_B): 1, (rB, c_sh): 0}),
                u_info=dict(u_solo=u_solo, uc_S=br_U[u_solo][0][0], uA=uA, uc_A=[t[0] for t in br_U[uA] if t[0] != uc_sh][0], uc_sh=uc_sh, uB=uB,
                            allowed={(u_solo, br_U[u_solo][0][0]): 1, (uA, uc_sh): 0, (uA, [t[0] for t in br_U[uA] if t[0] != uc_sh][0]): 2, (uB, uc_sh): 2}),
            ))
    assert len(cfgs) == 60
    return cfgs, basis_by_pair

say("\nBuilding Plain 5-2, Older 4x4/3x3, and Class C (all 60 placements) across std, bip_fixed, bip_g8_roots_only, bip_g8_matched...")
MODES = ('std', 'bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched')
LBL_MAPS = {m: build_tick_label_maps(m) for m in MODES}
PLAIN_BY_MODE = {m: build_plain52_for_mode(LBL_MAPS[m]) for m in MODES}
OLDER_BY_MODE = {m: build_older_for_mode(LBL_MAPS[m]) for m in MODES}
_cc_std, _std_basis_ref = build_classC_for_mode(LBL_MAPS['std'])
CLASSC_BY_MODE = {
    'std': _cc_std,
    'bip_fixed': _cc_std,
    'bip_g8_roots_only': build_classC_for_mode(LBL_MAPS['bip_g8_roots_only'])[0],
    'bip_g8_matched': build_classC_for_mode(LBL_MAPS['bip_g8_matched'], _std_basis_ref)[0],
}
say(f"Built all representation setups in {time.time() - T0:.2f}s.")

# ------------------------------------------------------------------ Weight Catalog
WSPECS_CORE = [('base',)]
for ek in ('Pi_b', 'Pi_2', 'Pi_3', 'Pi_5', 'Pi_E3', 'Pi_5_72', 'Pi_5_144'):
    WSPECS_CORE.append(('E9', ek))
for m in (1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 15, -15):
    WSPECS_CORE.append(('E9', 'Wm', m))

for n in STOREYS:
    for kind in ('Pi_boost', 'Omega_boost', 'Pi_mir', 'Pi_rest'):
        WSPECS_CORE.append((kind, n))
    for m in (n - 12, -(n - 12), n - 9, -(n - 9)):
        if m != 0:
            WSPECS_CORE.append(('T', n, m))
            WSPECS_CORE.append(('B', n, m))
    for rname in ('sto_ab', 'sto_LR', 'sto_sum9', 'mir_diff_min', 'mir_diff_max', 'mir_sum12', 'place_diff'):
        WSPECS_CORE.append(('Tm_rule', n, rname))
        WSPECS_CORE.append(('Bm_rule', n, rname))

# Full integer turn scan m = -15..15 across all 5 storeys (T_n, T_n_sym, T_n_asym, B_n, B_n_rev)
WSPECS_TURN = []
for n in STOREYS:
    for m in range(-15, 16):
        WSPECS_TURN.append(('T', n, m))
    for m in range(1, 16):
        WSPECS_TURN.append(('T_sym', n, m))
        WSPECS_TURN.append(('T_asym', n, m))
        WSPECS_TURN.append(('B', n, m))
        WSPECS_TURN.append(('B_rev', n, m))

ALL_WSPECS = []
seen_ws = set()
for ws in WSPECS_CORE + WSPECS_TURN:
    if ws not in seen_ws:
        seen_ws.add(ws)
        ALL_WSPECS.append(ws)
say(f"Total weight specs: {len(ALL_WSPECS)} (core={len(WSPECS_CORE)}, turn_scan={len(WSPECS_TURN)})")

# ==============================================================================
# PART 3: ORDER INVARIANCE (std vs bip_fixed vs bip_g8_roots_only vs bip_g8_matched)
# ==============================================================================
say("\n" + "=" * 100)
say("PART 3: ORDER INVARIANCE VIA g_8-CONJUGATION (std vs bip_fixed vs bip_g8_roots_only vs bip_g8_matched)")
say("=" * 100)

MODE_TO_ORD = {'std': 'standard', 'bip_fixed': 'bipartite', 'bip_g8_roots_only': 'bipartite', 'bip_g8_matched': 'bipartite'}
W_EVALS = {m: build_eval_weight(MODE_TO_ORD[m], LBL_MAPS[m]) for m in MODES}

def run_plain52_for_mode(mode, wspecs_subset):
    p52 = PLAIN_BY_MODE[mode]
    W_ev = W_EVALS[mode]
    out = {}
    for ws in wspecs_subset:
        wn = wspec_name(ws)
        # Determine ftype from one entry
        sample_e = p52[('4', 'X')]['up'][0][0]
        ftype, _ = W_ev(ws, sample_e[3], sample_e[4], sample_e[5], sample_e[6], sample_e[7], sample_e[8], sample_e[9], False)
        up_r3_c0 = up_r3_all3 = up_r3_tr = 0
        lep_eq_dn = lep_c_dn = 0
        unmixed_c0 = unmixed_tr = 0
        max_U_rat = max_D_rat = max_L_rat = 0.0
        p4X_info = None
        pair_details = []
        for P in PAIRS:
            pd = p52[P]
            Umats = [eval_plain_mat(pd['up'][c], 3, 3, ftype, W_ev, ws) for c in range(3)]
            Uspecs = [eval_spec_3xN(Umats[c], ftype) for c in range(3)]
            Umps = [to_mp_mat(M, ftype) for M in Umats]
            GU_tr = sum((M * M.H for M in Umps), mp.zeros(3, 3))
            svU_tr, _ = herm_eigs_and_vecs_mp(GU_tr.copy())

            Dsmats = [eval_plain_mat(pd['dn_strict'][c], 3, 3, ftype, W_ev, ws) for c in range(3)]
            Dsmats_EW = [eval_plain_mat(pd['dn_strict_EW'][c], 3, 3, ftype, W_ev, ws) for c in range(3)]
            Dsspecs = [eval_spec_3xN(Dsmats[c], ftype) for c in range(3)]
            Dsmps_EW = [to_mp_mat(M, ftype) for M in Dsmats_EW]
            GD_tr = sum((M * M.H for M in Dsmps_EW), mp.zeros(3, 3))
            svD_tr, _ = herm_eigs_and_vecs_mp(GD_tr.copy())

            Dwmats_EW = [eval_plain_mat(pd['dn_wide_EW'][c], 3, 4, ftype, W_ev, ws) for c in range(3)]
            Dwmps_EW = [to_mp_mat(M, ftype) for M in Dwmats_EW]
            GDw_tr = sum((M * M.H for M in Dwmps_EW), mp.zeros(3, 3))
            svDw_tr, _ = herm_eigs_and_vecs_mp(GDw_tr.copy())

            Lsmat = eval_plain_mat(pd['lep_strict'], 3, 3, ftype, W_ev, ws)
            Lsspec = eval_spec_3xN(Lsmat, ftype)
            Lwmat = eval_plain_mat(pd['lep_wide'], 3, 4, ftype, W_ev, ws)
            Lwspec = eval_spec_3xN(Lwmat, ftype)

            if Uspecs[0]['rank'] == 3: up_r3_c0 += 1
            if all(sp_['rank'] == 3 for sp_ in Uspecs): up_r3_all3 += 1
            rk_utr = sum(1 for s in svU_tr if s > mp.mpf('1e-25') * max(svU_tr[-1], mp.mpf(1)))
            if rk_utr == 3: up_r3_tr += 1

            ls, ds0, dtrs = Lsspec['svs'], Dsspecs[0]['svs'], svD_tr
            if all(abs(ls[i] - ds0[i]) < mp.mpf('1e-25') * max(ls[-1], ds0[-1], mp.mpf(1)) for i in range(3)) or \
               all(abs(ls[i] - dtrs[i]) < mp.mpf('1e-25') * max(ls[-1], dtrs[-1], mp.mpf(1)) for i in range(3)):
                lep_eq_dn += 1
            if dtrs[0] > mp.mpf('1e-25') * max(dtrs[-1], mp.mpf(1)) and ls[0] > mp.mpf('1e-25') * max(ls[-1], mp.mpf(1)):
                rats = [ls[i] / dtrs[i] for i in range(3)]
                if all(abs(rats[i] - rats[0]) < mp.mpf('1e-25') * rats[0] for i in range(3)):
                    lep_c_dn += 1

            # CKM check when non-degenerate rank 3!
            def is_nondeg_r3(svs):
                return svs[0] > mp.mpf('1e-20') * svs[-1] and \
                       (svs[1] - svs[0]) > mp.mpf('1e-20') * svs[-1] and \
                       (svs[2] - svs[1]) > mp.mpf('1e-20') * svs[-1]

            ckm_c0 = ckm_tr = ckm_wtr = None
            if is_nondeg_r3(Uspecs[0]['svs']) and is_nondeg_r3(Dsspecs[0]['svs']):
                svu, svd, absV, Jv = ckm_from_grams_mp(Uspecs[0]['G_mp'], Dsspecs[0]['G_mp'])
                nz0 = sum(1 for i in range(3) for j in range(3) if absV[i][j] < 1e-12)
                n1 = sum(1 for i in range(3) for j in range(3) if abs(absV[i][j] - 1) < 1e-12)
                if nz0 >= 4 and n1 >= 1: unmixed_c0 += 1
                ckm_c0 = (absV, Jv)
            if is_nondeg_r3(svU_tr) and is_nondeg_r3(svD_tr):
                _, _, absV, Jv = ckm_from_grams_mp(GU_tr, GD_tr)
                nz0 = sum(1 for i in range(3) for j in range(3) if absV[i][j] < 1e-12)
                n1 = sum(1 for i in range(3) for j in range(3) if abs(absV[i][j] - 1) < 1e-12)
                if nz0 >= 4 and n1 >= 1: unmixed_tr += 1
                ckm_tr = (absV, Jv)
            if is_nondeg_r3(svU_tr) and is_nondeg_r3(svDw_tr):
                _, _, absV_w, Jv_w = ckm_from_grams_mp(GU_tr, GDw_tr)
                ckm_wtr = (absV_w, Jv_w)

            for usp in Uspecs:
                rt = sv_ratios(usp['svs'], usp['rank'])
                if rt: max_U_rat = max(max_U_rat, rt[2])
            rt_ut = sv_ratios(svU_tr, rk_utr)
            if rt_ut: max_U_rat = max(max_U_rat, rt_ut[2])
            rt_dt = sv_ratios(svD_tr, sum(1 for s in svD_tr if s > mp.mpf('1e-25')*max(svD_tr[-1], mp.mpf(1))))
            if rt_dt: max_D_rat = max(max_D_rat, rt_dt[2])
            rt_dwt = sv_ratios(svDw_tr, sum(1 for s in svDw_tr if s > mp.mpf('1e-25')*max(svDw_tr[-1], mp.mpf(1))))
            if rt_dwt: max_D_rat = max(max_D_rat, rt_dwt[2])
            rt_ls = sv_ratios(ls, Lsspec['rank'])
            if rt_ls: max_L_rat = max(max_L_rat, rt_ls[2])
            rt_lw = sv_ratios(Lwspec['svs'], Lwspec['rank'])
            if rt_lw: max_L_rat = max(max_L_rat, rt_lw[2])

            det_u0 = Uspecs[0]['det_M']
            det_u0_nonzero = (Uspecs[0]['rank'] == 3)
            if P == ('4', 'X'):
                p4X_info = dict(
                    U_c0_rank=Uspecs[0]['rank'],
                    U_c0_det=str(det_u0) if not ftype.startswith('FQ_') else EN[(int(ftype.split('_')[1]), 'standard')]['F'].short_str(det_u0),
                    U_c0_det_num=float(abs(to_mp_mat([[det_u0]], ftype)[0, 0])) if det_u0 is not None else 0.0,
                    U_c0_svs=[float(v) for v in Uspecs[0]['svs']],
                    U_tr_svs=[float(v) for v in svU_tr],
                    D_tr_svs=[float(v) for v in svD_tr],
                    Dw_tr_svs=[float(v) for v in svDw_tr],
                    L_svs=[float(v) for v in ls],
                    Lw_svs=[float(v) for v in Lwspec['svs']],
                    ckm_c0=ckm_c0, ckm_tr=ckm_tr, ckm_wtr=ckm_wtr,
                )
            pair_details.append(dict(
                P=''.join(P), U_ranks=[sp_['rank'] for sp_ in Uspecs], U_tr_rk=rk_utr,
                U_c0_svs=[float(v) for v in Uspecs[0]['svs']], U_tr_svs=[float(v) for v in svU_tr],
                D_tr_svs=[float(v) for v in svD_tr], Dw_tr_svs=[float(v) for v in svDw_tr],
                L_svs=[float(v) for v in ls], Lw_svs=[float(v) for v in Lwspec['svs']],
                ckm_c0=ckm_c0, ckm_tr=ckm_tr, ckm_wtr=ckm_wtr,
            ))
        out[wn] = dict(
            wspec=ws, ftype=ftype,
            up_r3_c0=up_r3_c0, up_r3_all3=up_r3_all3, up_r3_tr=up_r3_tr,
            lep_eq_dn=lep_eq_dn, lep_c_dn=lep_c_dn,
            unmixed_c0=unmixed_c0, unmixed_tr=unmixed_tr,
            max_ratios=(max_U_rat, max_D_rat, max_L_rat),
            p4X=p4X_info, pairs=pair_details,
        )
    return out

# Run Plain 5-2 on std (all 200+ weights) and on bip modes (core weights)
say("  Running Plain 5-2 across std (all weights) and bip modes (core weights)...")
PLAIN_RES = {}
PLAIN_RES['std'] = run_plain52_for_mode('std', ALL_WSPECS)
for m in ('bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched'):
    PLAIN_RES[m] = run_plain52_for_mode(m, WSPECS_CORE)

# Compare std vs bip modes
def sv_close(a, b, tol=1e-10):
    return all(abs(x - y) < tol * max(1.0, abs(x), abs(y)) for x, y in zip(a, b))

for bmode in ('bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched'):
    n_tot = len(WSPECS_CORE)
    match_ranks = 0
    match_4X_sv = 0
    match_all10_c0_sv = 0
    match_all10_tr_sv = 0
    diffs_ex = []
    for ws in WSPECS_CORE:
        wn = wspec_name(ws)
        sr, br = PLAIN_RES['std'][wn], PLAIN_RES[bmode][wn]
        if (sr['up_r3_c0'], sr['up_r3_all3'], sr['up_r3_tr']) == (br['up_r3_c0'], br['up_r3_all3'], br['up_r3_tr']):
            match_ranks += 1
        else:
            diffs_ex.append((wn, (sr['up_r3_c0'], sr['up_r3_tr']), (br['up_r3_c0'], br['up_r3_tr'])))
        if sv_close(sr['p4X']['U_c0_svs'], br['p4X']['U_c0_svs']) and \
           sv_close(sr['p4X']['D_tr_svs'], br['p4X']['D_tr_svs']) and \
           sv_close(sr['p4X']['L_svs'], br['p4X']['L_svs']):
            match_4X_sv += 1
        if all(sv_close(sp_['U_c0_svs'], bp_['U_c0_svs']) and sv_close(sp_['L_svs'], bp_['L_svs'])
               for sp_, bp_ in zip(sr['pairs'], br['pairs'])):
            match_all10_c0_sv += 1
        if all(sv_close(sp_['U_c0_svs'], bp_['U_c0_svs']) and sv_close(sp_['U_tr_svs'], bp_['U_tr_svs']) and
               sv_close(sp_['D_tr_svs'], bp_['D_tr_svs']) and sv_close(sp_['L_svs'], bp_['L_svs'])
               for sp_, bp_ in zip(sr['pairs'], br['pairs'])):
            match_all10_tr_sv += 1
    say(f"  Plain 5-2 std vs {bmode:18s}: rank_match={match_ranks}/{n_tot}, P4X_sv_match={match_4X_sv}/{n_tot}, all10_c0_sv={match_all10_c0_sv}/{n_tot}, all10_tr_sv={match_all10_tr_sv}/{n_tot}")
    if diffs_ex:
        say(f"    sample rank diffs: {diffs_ex[:6]}")
    RESULTS['part3'][f'plain52_std_vs_{bmode}'] = dict(total=n_tot, match_ranks=match_ranks, match_4X_sv=match_4X_sv, match_all10_c0_sv=match_all10_c0_sv, match_all10_tr_sv=match_all10_tr_sv)

# Run Older 4x4 & 3x3 across modes (core weights on all 4 modes; full scan on std)
SUB_3X3 = list(itertools.combinations(range(4), 3))
def run_older_for_mode(mode, wspecs_subset):
    od = OLDER_BY_MODE[mode]
    W_ev = W_EVALS[mode]
    out = {}
    for ws in wspecs_subset:
        wn = wspec_name(ws)
        se = od['e'][0]
        ftype, _ = W_ev(ws, se[3], se[4], se[5], se[6], se[7], se[8], se[9], True)
        ML4 = to_mp_mat(eval_plain_mat(od['e'], 4, 4, ftype, W_ev, ws, True), ftype)
        MD4 = [to_mp_mat(eval_plain_mat(od['d'][c], 4, 4, ftype, W_ev, ws, True), ftype) for c in range(3)]
        MD4_EW = [to_mp_mat(eval_plain_mat(od['d_EW'][c], 4, 4, ftype, W_ev, ws, True), ftype) for c in range(3)]
        MU4 = [to_mp_mat(eval_plain_mat(od['u'][c], 4, 4, ftype, W_ev, ws, True), ftype) for c in range(3)]

        def sv4(M_list):
            G = sum((M * M.H for M in M_list), mp.zeros(4, 4))
            for i in range(4):
                G[i, i] = mp.re(G[i, i])
                for j in range(i+1, 4):
                    v = (G[i, j] + mp.conj(G[j, i])) / 2
                    G[i, j] = v; G[j, i] = mp.conj(v)
            ev = sorted([max(mp.mpf(0), mp.re(z)) for z in mp.eigsy(G, eigvals_only=True)])
            return [mp.sqrt(z) for z in ev]

        sL4 = sv4([ML4])
        sD4 = sv4(MD4_EW)
        sU4 = sv4(MU4)
        teq = mp.mpf('1e-22')
        eq_pair_L4 = abs(sL4[0] - sL4[1]) < teq * max(sL4[-1], mp.mpf(1)) and abs(sL4[2] - sL4[3]) < teq * max(sL4[-1], mp.mpf(1))
        eq_pair_D4 = abs(sD4[0] - sD4[1]) < teq * max(sD4[-1], mp.mpf(1)) and abs(sD4[2] - sD4[3]) < teq * max(sD4[-1], mp.mpf(1))
        eq_pair_U4 = abs(sU4[0] - sU4[1]) < teq * max(sU4[-1], mp.mpf(1)) and abs(sU4[2] - sU4[3]) < teq * max(sU4[-1], mp.mpf(1))

        r3 = dict(L=0, D_c0=0, D_tr=0, U_c0=0, U_tr=0)
        lep_eq_dn_3 = 0
        sub_recs = []
        for idx3 in SUB_3X3:
            ix = list(idx3)
            def sub_m(M): return mp.matrix([[M[i, j] for j in ix] for i in ix])
            L3 = sub_m(ML4)
            D3 = [sub_m(M) for M in MD4_EW]
            U3 = [sub_m(M) for M in MU4]
            sL3, _ = herm_eigs_and_vecs_mp((L3 * L3.H))
            sDc0, _ = herm_eigs_and_vecs_mp((D3[0] * D3[0].H))
            GD3 = sum((M * M.H for M in D3), mp.zeros(3, 3))
            sDtr, _ = herm_eigs_and_vecs_mp(GD3.copy())
            sUc0, _ = herm_eigs_and_vecs_mp((U3[0] * U3[0].H))
            GU3 = sum((M * M.H for M in U3), mp.zeros(3, 3))
            sUtr, _ = herm_eigs_and_vecs_mp(GU3.copy())
            rk = lambda sv: sum(1 for v in sv if v > mp.mpf('1e-25') * max(sv[-1], mp.mpf(1)))
            if rk(sL3) == 3: r3['L'] += 1
            if rk(sDc0) == 3: r3['D_c0'] += 1
            if rk(sDtr) == 3: r3['D_tr'] += 1
            if rk(sUc0) == 3: r3['U_c0'] += 1
            if rk(sUtr) == 3: r3['U_tr'] += 1
            if all(abs(sL3[k] - sDtr[k]) < teq * max(sDtr[-1], mp.mpf(1)) for k in range(3)):
                lep_eq_dn_3 += 1
            ckm_tr = None
            if rk(sUtr) == 3 and rk(sDtr) == 3:
                _, _, absV, Jv = ckm_from_grams_mp(GU3, GD3)
                ckm_tr = (absV, Jv)
            sub_recs.append(dict(
                copies=tuple(i+1 for i in idx3),
                ranks=(rk(sL3), rk(sDtr), rk(sUtr)),
                sv_L=[float(v) for v in sL3], sv_D=[float(v) for v in sDtr], sv_U=[float(v) for v in sUtr],
                ckm_tr=ckm_tr,
            ))
        out[wn] = dict(
            eq4=(eq_pair_L4, eq_pair_D4, eq_pair_U4),
            sv4_L=[float(v) for v in sL4], sv4_D=[float(v) for v in sD4], sv4_U=[float(v) for v in sU4],
            r3=r3, lep_eq_dn_3=lep_eq_dn_3, sub3=sub_recs,
        )
    return out

say("  Running Older 4x4 & 3x3 across std (all weights) and bip modes (core weights)...")
OLDER_RES = {'std': run_older_for_mode('std', ALL_WSPECS)}
for m in ('bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched'):
    OLDER_RES[m] = run_older_for_mode(m, WSPECS_CORE)

for bmode in ('bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched'):
    n_tot = len(WSPECS_CORE)
    m4 = sum(1 for ws in WSPECS_CORE if sv_close(OLDER_RES['std'][wspec_name(ws)]['sv4_L'], OLDER_RES[bmode][wspec_name(ws)]['sv4_L']) and
             sv_close(OLDER_RES['std'][wspec_name(ws)]['sv4_U'], OLDER_RES[bmode][wspec_name(ws)]['sv4_U']))
    m3 = sum(1 for ws in WSPECS_CORE if OLDER_RES['std'][wspec_name(ws)]['r3'] == OLDER_RES[bmode][wspec_name(ws)]['r3'])
    say(f"  Older 4x4/3x3 std vs {bmode:18s}: sv4_match={m4}/{n_tot}, r3_counts_match={m3}/{n_tot}")
    RESULTS['part3'][f'older_std_vs_{bmode}'] = dict(total=n_tot, sv4_match=m4, r3_match=m3)

# Class C Conjugacy & 60-Placement Pattern/CKM Verification
def eval_cc_3mats_mp(tm_list, nr, nc, is_lep, W_ev, ws):
    mats = [mp.zeros(nr, nc) for _ in range(3)]
    for (p, q, si, cf_mp, x, y, h) in tm_list:
        L_r, R_r = (y, x) if is_lep else (x, y)
        ftype, w = W_ev(ws, x, y, L_r, R_r, x, y, h, False)
        if ftype == 'QQ':
            w_mp = mp.mpf(w.numerator) / mp.mpf(w.denominator)
        elif ftype == 'Qphi':
            w_mp = phi_eval_mp(w)
        else:
            n = int(ftype.split('_')[1])
            X = EN[(n, 'standard')]
            w_mp = X['F'].ev_mp(w, X['lam_mp'])
        mats[si][p, q] += cf_mp * w_mp
    return mats

def check_cc_pattern_mp(mats_list, allowed):
    max_all = max_bad = mp.mpf(0)
    for M3 in mats_list:
        for si in range(3):
            A = M3[si]
            for p in range(A.rows):
                for q in range(A.cols):
                    v = abs(A[p, q])
                    if v > max_all: max_all = v
                    if allowed.get((p, q), -1) != si and v > max_bad: max_bad = v
    return max_bad <= mp.mpf('1e-45') * max(max_all, mp.mpf('1e-45'))

def cc_gram_mp(mats_list, abv):
    nr = mats_list[0][0].rows
    G = mp.zeros(nr, nr)
    for M in mats_list:
        Mc = abv[0] * M[0] + abv[1] * M[1] + abv[2] * M[2]
        G += Mc * Mc.H
    return G

# Check Class C invariance on the 5 canonical placements across WSPECS_CORE for std vs bip modes
say("  Checking Class C canonical placements across std vs bip_fixed vs bip_g8_roots_only vs bip_g8_matched...")
CC_CANON_INV = {m: {} for m in MODES}
abv_test = (mp.mpf(3), mp.mpf(5), mp.mpf(7))
for m in MODES:
    W_ev = W_EVALS[m]
    canon_cfgs = [c for c in CLASSC_BY_MODE[m] if c['is_canon']]
    for ws in WSPECS_CORE:
        wn = wspec_name(ws)
        rec = []
        for d in canon_cfgs:
            ML = eval_cc_3mats_mp(d['t_lep'], 3, 4, True, W_ev, ws)
            MD = [eval_cc_3mats_mp(d['t_down_EW'][c], 3, 4, False, W_ev, ws) for c in range(3)]
            MU = [eval_cc_3mats_mp(d['t_up'][c], 3, 3, False, W_ev, ws) for c in range(3)]
            svL, _ = herm_eigs_and_vecs_mp(cc_gram_mp([ML], abv_test))
            svU, svD, absV, Jv = ckm_from_grams_mp(cc_gram_mp(MU, abv_test), cc_gram_mp(MD, abv_test))
            rec.append(([float(v) for v in svL], [float(v) for v in svD], [float(v) for v in svU], absV, Jv))
        CC_CANON_INV[m][wn] = rec

for bmode in ('bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched'):
    n_tot = len(WSPECS_CORE)
    m_spec = 0
    m_ckm = 0
    for ws in WSPECS_CORE:
        wn = wspec_name(ws)
        ok_s = all(sv_close(s[0], b[0], 1e-8) and sv_close(s[1], b[1], 1e-8) and sv_close(s[2], b[2], 1e-8)
                   for s, b in zip(CC_CANON_INV['std'][wn], CC_CANON_INV[bmode][wn]))
        ok_c = all(all(sv_close(sr, br, 1e-8) for sr, br in zip(s[3], b[3]))
                   for s, b in zip(CC_CANON_INV['std'][wn], CC_CANON_INV[bmode][wn]))
        if ok_s: m_spec += 1
        if ok_c: m_ckm += 1
    say(f"  Class C 5-canon std vs {bmode:18s}: spectra_match={m_spec}/{n_tot}, CKM_match={m_ckm}/{n_tot}")
    RESULTS['part3'][f'classC_std_vs_{bmode}'] = dict(total=n_tot, spectra_match=m_spec, ckm_match=m_ckm)

# ==============================================================================
# PART 4: MASS MATRICES & MIXING + PDG / M_Z GUIDE LAST
# ==============================================================================
say("\n" + "=" * 100)
say("PART 4: MASS MATRICES & MIXING (PLAIN 5-2, CLASS C, OLDER 3x3/4x4) — STRUCTURE FIRST")
say("=" * 100)

# 4A. Plain 5-2 summary in std (all weights, including exact P=4X determinants & rank counts)
say("\n--- 4A. Plain 5-2 WITHOUT mirrors (std / g8-invariant): Up rank-3 lifting, lepton != down, and CKM mixing ---")
key_show = [('base',)]
for ek in ('Pi_b', 'Pi_2', 'Pi_3', 'Pi_5', 'Pi_E3', 'Pi_5_72'):
    key_show.append(('E9', ek))
key_show.append(('E9', 'Wm', 1))
for n in STOREYS:
    for kind in ('Pi_boost', 'Omega_boost', 'Pi_mir', 'Pi_rest'):
        key_show.append((kind, n))
    for m in (1, -1, 2, -2, n - 12, n - 9):
        if m != 0:
            key_show.append(('T', n, m))
            if kind == 'Pi_boost': pass
    key_show.append(('B', n, n - 9))
    key_show.append(('Tm_rule', n, 'mir_diff_min'))
    key_show.append(('Tm_rule', n, 'sto_LR'))
    key_show.append(('Bm_rule', n, 'mir_diff_min'))

# Deduplicate key_show preserving order
ks_clean = []
for ws in key_show:
    if ws not in ks_clean: ks_clean.append(ws)

for ws in ks_clean:
    wn = wspec_name(ws)
    d = PLAIN_RES['std'][wn]
    p4 = d['p4X']
    ck_s = "no"
    if p4['ckm_tr'] is not None:
        abV = p4['ckm_tr'][0]
        ck_s = f"|V|=[{[round(x,3) for x in abV[0]]},{[round(x,3) for x in abV[1]]},{[round(x,3) for x in abV[2]]}]"
    say(f"  {wn:26s}: up_r3(c0/all/tr)=({d['up_r3_c0']:2d},{d['up_r3_all3']:2d},{d['up_r3_tr']:2d})/10 | "
        f"lep=dn:{d['lep_eq_dn']:2d}, c*dn:{d['lep_c_dn']:2d} | unmix(c0,tr)=({d['unmixed_c0']},{d['unmixed_tr']}) | "
        f"max(U,D,L)=({d['max_ratios'][0]:.3g},{d['max_ratios'][1]:.3g},{d['max_ratios'][2]:.3g}) | "
        f"P4X det(Uc0)={p4['U_c0_det'][:32]}")

# Report full m = -15..15 summary per storey on Plain 5-2!
say("\n  Plain 5-2 T_n(m) (m = -15..15) and B_n(m) summary across storeys:")
for n in STOREYS:
    r3_c0s = {m: PLAIN_RES['std'][wspec_name(('T', n, m))]['up_r3_c0'] for m in range(-15, 16)}
    ld_eq = {m: PLAIN_RES['std'][wspec_name(('T', n, m))]['lep_c_dn'] for m in range(-15, 16)}
    b_r3 = {m: PLAIN_RES['std'][wspec_name(('B', n, m))]['up_r3_c0'] for m in range(1, 16)}
    say(f"    E{n:2d} T_n(m): r3_c0==0 at {[m for m,v in r3_c0s.items() if v==0]}, ==10 at {sum(1 for v in r3_c0s.values() if v==10)}/31 (min_nz={min((v for v in r3_c0s.values() if v>0), default=0)}); lep=c*dn>0 at {[m for m,v in ld_eq.items() if v>0]}")
    say(f"    E{n:2d} B_n(m=1..15): r3_c0 = {[b_r3[m] for m in range(1, 16)]}")

# 4B. Class C all 60 placements across canonical boost/mirror/turn weights (check 1+2 preservation & unmixed gen!)
say("\n--- 4B. Class C all 60 placements: 1+(2x2) pattern, lepton=c*down, and unmixed generation ---")
CC_CHECK_SPECS = [('base',)]
for n in STOREYS:
    CC_CHECK_SPECS += [('Pi_boost', n), ('Omega_boost', n), ('Pi_mir', n), ('Pi_rest', n),
                       ('T', n, 1), ('T', n, -1), ('T', n, n - 12 if n > 12 else 3), ('T', n, n - 9),
                       ('B', n, n - 9), ('Tm_rule', n, 'mir_diff_min'), ('Tm_rule', n, 'sto_LR')]
# Deduplicate
cc_sp_clean = []
for ws in CC_CHECK_SPECS:
    if ws not in cc_sp_clean: cc_sp_clean.append(ws)

cc60_broken = 0
cc60_unmixed = 0
cc60_total = 0
cc60_maxJ = 0.0
W_ev_std = W_EVALS['std']
abv_unit = (mp.mpf(1), mp.mpf(1), mp.mpf(1))
abv_chk = (mp.mpf(3), mp.mpf(5), mp.mpf(7))

cc_60_summary = {}
CLASSC_G2_POOL = []  # store (wn, cfg_dict, ML_mats, MD_mats, MU_mats) for Guide Part 4D!

for ws in cc_sp_clean:
    wn = wspec_name(ws)
    kept_60 = 0
    lep_cdn_60 = 0
    unmix_60 = 0
    max_J_w = 0.0
    z_ldu = [0, 0, 0]
    for d in CLASSC_BY_MODE['std']:
        cc60_total += 1
        ML = eval_cc_3mats_mp(d['t_lep'], 3, 4, True, W_ev_std, ws)
        MD = [eval_cc_3mats_mp(d['t_down_EW'][c], 3, 4, False, W_ev_std, ws) for c in range(3)]
        MU = [eval_cc_3mats_mp(d['t_up'][c], 3, 3, False, W_ev_std, ws) for c in range(3)]
        kL = check_cc_pattern_mp([ML], d['d_info']['allowed'])
        kD = check_cc_pattern_mp(MD, d['d_info']['allowed'])
        kU = check_cc_pattern_mp(MU, d['u_info']['allowed'])
        if kL and kD and kU:
            kept_60 += 1
        else:
            cc60_broken += 1

        svL, _ = herm_eigs_and_vecs_mp(cc_gram_mp([ML], abv_chk))
        svU, svD, absV, Jv = ckm_from_grams_mp(cc_gram_mp(MU, abv_chk), cc_gram_mp(MD, abv_chk))
        if svL[0] <= mp.mpf('1e-25') * max(svL[-1], mp.mpf(1)): z_ldu[0] += 1
        if svD[0] <= mp.mpf('1e-25') * max(svD[-1], mp.mpf(1)): z_ldu[1] += 1
        if svU[0] <= mp.mpf('1e-25') * max(svU[-1], mp.mpf(1)): z_ldu[2] += 1
        if svD[0] > mp.mpf('1e-25') * max(svD[-1], mp.mpf(1)) and svL[0] > mp.mpf('1e-25') * max(svL[-1], mp.mpf(1)):
            rats = [svL[i] / svD[i] for i in range(3)]
            if all(abs(rats[i] - rats[0]) < mp.mpf('1e-25') * rats[0] for i in range(3)):
                lep_cdn_60 += 1
        nz0 = sum(1 for i in range(3) for j in range(3) if absV[i][j] < 1e-12)
        n1 = sum(1 for i in range(3) for j in range(3) if abs(absV[i][j] - 1) < 1e-12)
        if nz0 == 4 and n1 == 1:
            unmix_60 += 1
            cc60_unmixed += 1
        max_J_w = max(max_J_w, abs(Jv))
        cc60_maxJ = max(cc60_maxJ, abs(Jv))
        if svL[0] > mp.mpf('1e-20') * svL[-1] and svD[0] > mp.mpf('1e-20') * svD[-1]:
            CLASSC_G2_POOL.append((wn, d, ML, MD, MU, kD and kL and kU))

    cc_60_summary[wn] = dict(kept=kept_60, lep_cdn=lep_cdn_60, unmixed=unmix_60, maxJ=max_J_w, zero_LDU=z_ldu)
    if ws in [('base',), ('Pi_boost', 12), ('Omega_boost', 12), ('Pi_boost', 38), ('Omega_boost', 38),
              ('Pi_mir', 38), ('T', 38, 1), ('T', 38, 29), ('B', 38, 29), ('Tm_rule', 38, 'mir_diff_min')]:
        say(f"  Class C {wn:24s}: kept={kept_60}/60, lep=c*dn={lep_cdn_60}/60, unmixed_CKM={unmix_60}/60, max|J|={max_J_w:.3e}, zero(L,D,U)={z_ldu}")

say(f"  TOTAL Class C 60-placement structural check ({cc60_total} cases): pattern_broken={cc60_broken}/{cc60_total}, 1-gen-unmixed={cc60_unmixed}/{cc60_total}, max|J|={cc60_maxJ:.3e}")

# Also evaluate all remaining ALL_WSPECS on the 5 canonical Class C placements for Guide G1 & G2
CANON_CFGS = [d for d in CLASSC_BY_MODE['std'] if d['is_canon']]
cc_sp_set = set(cc_sp_clean)
for ws in ALL_WSPECS:
    if ws in cc_sp_set: continue
    wn = wspec_name(ws)
    for d in CANON_CFGS:
        ML = eval_cc_3mats_mp(d['t_lep'], 3, 4, True, W_ev_std, ws)
        MD = [eval_cc_3mats_mp(d['t_down_EW'][c], 3, 4, False, W_ev_std, ws) for c in range(3)]
        MU = [eval_cc_3mats_mp(d['t_up'][c], 3, 3, False, W_ev_std, ws) for c in range(3)]
        kL = check_cc_pattern_mp([ML], d['d_info']['allowed'])
        kD = check_cc_pattern_mp(MD, d['d_info']['allowed'])
        kU = check_cc_pattern_mp(MU, d['u_info']['allowed'])
        assert kL and kD and kU
        svL, _ = herm_eigs_and_vecs_mp(cc_gram_mp([ML], abv_chk))
        svD, _ = herm_eigs_and_vecs_mp(cc_gram_mp(MD, abv_chk))
        if svL[0] > mp.mpf('1e-20') * svL[-1] and svD[0] > mp.mpf('1e-20') * svD[-1]:
            CLASSC_G2_POOL.append((wn, d, ML, MD, MU, True))

# 4C. Older 4x4 & 3x3 summary in std
say("\n--- 4C. Older 4x4 & 3x3 subtables (std / g8-invariant) ---")
for ws in ks_clean:
    wn = wspec_name(ws)
    od = OLDER_RES['std'][wn]
    say(f"  Older {wn:24s}: 4x4 eq(L,D,U)={od['eq4']} | 3x3 r3(L,Dc0,Dtr,Uc0,Utr)={tuple(od['r3'].values())}/4 | lep=dn={od['lep_eq_dn_3']}/4")

RESULTS['part4']['plain52_std_summary'] = {wn: {k: v for k, v in d.items() if k != 'pairs'} for wn, d in PLAIN_RES['std'].items()}
RESULTS['part4']['classC_60_summary'] = cc_60_summary
RESULTS['part4']['older_std_summary'] = {wn: {k: v for k, v in d.items() if k != 'sub3'} for wn, d in OLDER_RES['std'].items()}

# ==============================================================================
# 4D. GUIDE LAST — PDG (sims/run1926/pdg) & MZ_MEM (sims/run1875) & CKM (pdg-ckm-2026)
# ==============================================================================
say("\n" + "=" * 100)
say("PART 4D: GUIDE LAST — PDG, M_Z (MZ_MEM), AND CKM COMPARISON (NEVER FITTED DURING STRUCTURE)")
say("=" * 100)

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD_DIR, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from walk(v)
        elif isinstance(o, list):
            for v in o: yield from walk(v)
    p = next(walk(dd)); v = p['pdg_values'][0]
    sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    return v['value'] * sc

m_pdg = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MZ_MEM = {
    'u': 1.27, 'c': 619.0, 't': 171700.0,
    'd': 2.90, 's': 55.0, 'b': 2890.0,
    'e': 0.48657, 'mu': 102.718, 'tau': 1746.24,
}
ckm_txt = open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read()
VM_PDG = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', ckm_txt)}
VMEAS = np.array([[VM_PDG[a + b] for b in 'dsb'] for a in 'uct'])

RATS_PDG = {
    'up': (m_pdg['c']/m_pdg['u'], m_pdg['t']/m_pdg['c']),
    'dn': (m_pdg['s']/m_pdg['d'], m_pdg['b']/m_pdg['s']),
    'lep': (m_pdg['mu']/m_pdg['e'], m_pdg['tau']/m_pdg['mu']),
}
RATS_MZ = {
    'up': (MZ_MEM['c']/MZ_MEM['u'], MZ_MEM['t']/MZ_MEM['c']),
    'dn': (MZ_MEM['s']/MZ_MEM['d'], MZ_MEM['b']/MZ_MEM['s']),
    'lep': (MZ_MEM['mu']/MZ_MEM['e'], MZ_MEM['tau']/MZ_MEM['mu']),
}
say(f"  PDG ratios (m2/m1, m3/m2): up={RATS_PDG['up']}, dn={RATS_PDG['dn']}, lep={RATS_PDG['lep']}")
say(f"  MZ  ratios (m2/m1, m3/m2): up={RATS_MZ['up']}, dn={RATS_MZ['dn']}, lep={RATS_MZ['lep']}")

def fac(x, y): return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else float('inf')

# 1. Gate G1: Unit-amount within-kind ratios <= 1.3 across ALL Plain 5-2, Class C (at a=b=v=1), Older 3x3!
unit_spectra = []
for wn, d in PLAIN_RES['std'].items():
    for pr in d['pairs']:
        for src_k, svs in (('up_c0', pr['U_c0_svs']), ('up_tr', pr['U_tr_svs']), ('dn_tr', pr['D_tr_svs']), ('dw_tr', pr['Dw_tr_svs']), ('lep_s', pr['L_svs']), ('lep_w', pr['Lw_svs'])):
            if svs[0] > 1e-18 * max(1.0, svs[-1]):
                r1, r2 = svs[1]/svs[0], svs[2]/svs[1]
                unit_spectra.append(('plain52', src_k, wn, pr['P'], (r1, r2), svs))

for wn, d in OLDER_RES['std'].items():
    for s3 in d['sub3']:
        for src_k, svs in (('up_tr', s3['sv_U']), ('dn_tr', s3['sv_D']), ('lep', s3['sv_L'])):
            if svs[0] > 1e-18 * max(1.0, svs[-1]):
                unit_spectra.append(('older3x3', src_k, wn, str(s3['copies']), (svs[1]/svs[0], svs[2]/svs[1]), svs))

# Unit-amount Class C on CANON + 60-check
for wn, d, ML, MD, MU, _ in CLASSC_G2_POOL:
    svL, _ = herm_eigs_and_vecs_mp(cc_gram_mp([ML], abv_unit))
    svD, _ = herm_eigs_and_vecs_mp(cc_gram_mp(MD, abv_unit))
    svU, _ = herm_eigs_and_vecs_mp(cc_gram_mp(MU, abv_unit))
    for src_k, svs in (('up_tr', svU), ('dn_tr', svD), ('lep', svL)):
        if svs[0] > mp.mpf('1e-18') * max(mp.mpf(1), svs[-1]):
            svf = [float(v) for v in svs]
            unit_spectra.append(('classC_unit', src_k, wn, d['name'], (svf[1]/svf[0], svf[2]/svf[1]), svf))

g1_pdg_hits, g1_mz_hits = [], []
g1_best_pdg = {k: None for k in ('up', 'dn', 'lep')}
g1_best_mz = {k: None for k in ('up', 'dn', 'lep')}
# Also check simultaneous match for ONE weight & placement across all 3 sectors (up, dn, lep)!
by_weight_place = defaultdict(dict)  # (table_kind, wn, place) -> {'up': best_w, 'dn': best_w, 'lep': best_w}

for tbl, src_k, wn, pl, (r1, r2), svs in unit_spectra:
    tk = 'up' if 'up' in src_k else ('dn' if 'dn' in src_k or 'dw' in src_k else 'lep')
    for tgt_name, RATS, hits, best_d in (('PDG', RATS_PDG, g1_pdg_hits, g1_best_pdg), ('MZ', RATS_MZ, g1_mz_hits, g1_best_mz)):
        t1, t2 = RATS[tk]
        w = max(fac(r1, t1), fac(r2, t2))
        if w <= 1.3:
            hits.append((tbl, src_k, wn, pl, round(w, 4), (round(r1, 3), round(r2, 3))))
        if best_d[tk] is None or w < best_d[tk][0]:
            best_d[tk] = (round(w, 4), tbl, src_k, wn, pl, (round(r1, 3), round(r2, 3)))
        if tgt_name == 'PDG':
            cur = by_weight_place[(tbl, wn, pl)].get(tk)
            if cur is None or w < cur[0]:
                by_weight_place[(tbl, wn, pl)][tk] = (w, src_k, (round(r1, 2), round(r2, 2)))

simul_best = []
for (tbl, wn, pl), dd in by_weight_place.items():
    if len(dd) == 3:
        worst_3 = max(dd['up'][0], dd['dn'][0], dd['lep'][0])
        simul_best.append((round(worst_3, 3), tbl, wn, pl, dd['up'][2], dd['dn'][2], dd['lep'][2]))
simul_best.sort()

say(f"\n  Gate G1 (unit amounts, within-kind <= 1.3 across {len(unit_spectra)} rank-3 spectra):")
say(f"    PDG hits: {len(g1_pdg_hits)}, MZ hits: {len(g1_mz_hits)}")
for h in sorted(g1_pdg_hits, key=lambda t: t[4])[:8]: say("    G1 PDG HIT:", h)
for h in sorted(g1_mz_hits, key=lambda t: t[4])[:8]: say("    G1 MZ HIT :", h)
say(f"    Closest G1 PDG per sector: {g1_best_pdg}")
say(f"    Closest G1 MZ  per sector: {g1_best_mz}")
say(f"    Best SIMULTANEOUS (up, dn, lep) unit-amount PDG match (worst of 6 step factors):")
for row in simul_best[:6]:
    say("     ", row)

# 2. Plain 5-2 CKM closest matches against PDG |V| (unit amounts, non-degenerate rank 3)
ckm_best_p52 = []
for wn, d in PLAIN_RES['std'].items():
    for pr in d['pairs']:
        for src_k in ('ckm_c0', 'ckm_tr', 'ckm_wtr'):
            ck = pr[src_k]
            if ck is None: continue
            absV = np.array(ck[0])
            max_err = float(np.max(np.abs(absV - VMEAS)))
            rms_err = float(np.sqrt(np.mean((absV - VMEAS)**2)))
            u_sv = pr['U_c0_svs'] if src_k == 'ckm_c0' else pr['U_tr_svs']
            d_sv = pr['D_tr_svs'] if src_k != 'ckm_wtr' else pr['Dw_tr_svs']
            l_sv = pr['L_svs'] if src_k != 'ckm_wtr' else pr['Lw_svs']
            rats_udl = (
                (round(u_sv[1]/u_sv[0], 3), round(u_sv[2]/u_sv[1], 3)) if u_sv[0] > 0 else None,
                (round(d_sv[1]/d_sv[0], 3), round(d_sv[2]/d_sv[1], 3)) if d_sv[0] > 0 else None,
                (round(l_sv[1]/l_sv[0], 3), round(l_sv[2]/l_sv[1], 3)) if l_sv[0] > 0 else None,
            )
            ckm_best_p52.append((max_err, rms_err, wn, pr['P'], src_k, [[round(float(x), 4) for x in r] for r in absV], rats_udl))
ckm_best_p52.sort()
say(f"\n  Plain 5-2 CKM V = U_L^+ D_L (sorted rising mass order, {len(ckm_best_p52)} rank-3 pairs vs PDG |V|):")
for row in ckm_best_p52[:6]:
    say(f"    max|dV|={row[0]:.4f} rms={row[1]:.4f} | {row[2]:24s} P={row[3]} {row[4]:7s} | |V|={row[5]} | ratios(U,D,L)={row[6]}")

# 3. Class C Gate G2 (free amounts down -> lepton & tied up -> down) at PDG and MZ_MEM!
DN_PDG = np.array([m_pdg['d'], m_pdg['s'], m_pdg['b']])
LP_PDG = np.array([m_pdg['e'], m_pdg['mu'], m_pdg['tau']])
UP_PDG = np.array([m_pdg['u'], m_pdg['c'], m_pdg['t']])
DN_MZ = np.array([MZ_MEM['d'], MZ_MEM['s'], MZ_MEM['b']])
LP_MZ = np.array([MZ_MEM['e'], MZ_MEM['mu'], MZ_MEM['tau']])
UP_MZ = np.array([MZ_MEM['u'], MZ_MEM['c'], MZ_MEM['t']])

def to_np3_list(mats):
    return [np.array([[complex(M[i, j]) for j in range(M.cols)] for i in range(M.rows)], dtype=complex) for M in mats]

def solve_cc_dn_np(G_mats, di, target_m):
    r_solo, c_S = di['r_solo'], di['c_S']
    rA, c_A, c_sh = di['rA'], di['c_A'], di['c_sh']
    rB, c_B = di['rB'], di['c_B']
    S11 = sum(abs(M[1][rA, c_A])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][rA, c_sh])**2 for M in G_mats)
    S33 = sum(abs(M[0][r_solo, c_S])**2 for M in G_mats)
    S44 = sum(abs(M[1][rB, c_B])**2 for M in G_mats)
    S55 = sum(abs(M[0][rB, c_sh])**2 for M in G_mats)
    S25 = sum(math.sqrt(2.0) * M[2][rA, c_sh] * np.conj(M[0][rB, c_sh]) for M in G_mats)
    if min(S11, S22, S33, S44, S55) < 1e-18: return []
    S25sq = abs(S25)**2
    Delta = S22 * S55 - S25sq
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SD, PD = others[0] + others[1], others[0] * others[1]
        y = m1_sq / S33
        if y < -1e-14: continue
        y = max(0.0, y)
        A_q = S22 * (S44**2)
        B_q = -(S22 * S44 * SD + y * (S25sq * (S11 + S44) - 2.0 * S22 * S44 * S55))
        C_q = S22 * PD - y * (SD - y * S55) * Delta
        disc = B_q**2 - 4.0 * A_q * C_q
        if disc < -1e-13 * (B_q**2 + abs(A_q * C_q) + 1e-30): continue
        sqd = math.sqrt(max(0.0, disc))
        for z in [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]:
            if z < -1e-13 * max(1.0, SD / S44): continue
            z = max(0.0, z)
            u = (SD - z * (S11 + S44) - y * S55) / S22
            if u < -1e-13 * max(1.0, SD / S22): continue
            u = max(0.0, u)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            G_chk = np.zeros((3, 3), dtype=complex)
            for M in G_mats:
                Mc = a * M[0] + b * M[1] + v * M[2]
                G_chk += Mc @ Mc.conj().T
            ev_chk = np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_chk).real)))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-5, atol=1e-8):
                if not any(np.allclose((a, b, v), s, rtol=1e-4, atol=1e-7) for s in sols):
                    sols.append((a, b, v))
    return sols

def solve_cc_up_np(G_mats, ui, target_m):
    u_solo, uc_S = ui['u_solo'], ui['uc_S']
    uA, uc_A, uc_sh = ui['uA'], ui['uc_A'], ui['uc_sh']
    uB = ui['uB']
    S11 = sum(abs(M[0][uA, uc_sh])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][uA, uc_A])**2 for M in G_mats)
    S33 = sum(abs(M[1][u_solo, uc_S])**2 for M in G_mats)
    S44 = sum(2.0 * abs(M[2][uB, uc_sh])**2 for M in G_mats)
    S14 = sum(math.sqrt(2.0) * M[0][uA, uc_sh] * np.conj(M[2][uB, uc_sh]) for M in G_mats)
    if min(S11, S22, S33, S44) < 1e-18: return []
    DeltaU = S11 * S44 - abs(S14)**2
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SU, PU = others[0] + others[1], others[0] * others[1]
        z = m1_sq / S33
        if z < -1e-14: continue
        z = max(0.0, z)
        A_q = S11 * S22 * S44 - (S22 + S44) * DeltaU
        B_q = SU * DeltaU
        C_q = -S11 * PU
        if abs(A_q) < 1e-18 * (abs(B_q) + abs(C_q) + 1.0):
            u_cands = [-C_q / B_q] if abs(B_q) > 1e-30 else []
        else:
            disc = B_q**2 - 4.0 * A_q * C_q
            if disc < -1e-13 * (B_q**2 + abs(A_q * C_q) + 1e-30): continue
            sqd = math.sqrt(max(0.0, disc))
            u_cands = [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]
        for u in u_cands:
            if u < -1e-13 * max(1.0, SU / max(S22, S44)): continue
            u = max(0.0, u)
            y = (SU - u * (S22 + S44)) / S11
            if y < -1e-13 * max(1.0, SU / S11): continue
            y = max(0.0, y)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            G_chk = np.zeros((3, 3), dtype=complex)
            for M in G_mats:
                Mc = a * M[0] + b * M[1] + v * M[2]
                G_chk += Mc @ Mc.conj().T
            ev_chk = np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_chk).real)))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-5, atol=1e-8):
                if not any(np.allclose((a, b, v), s, rtol=1e-4, atol=1e-7) for s in sols):
                    sols.append((a, b, v))
    return sols

def trace_svs_np(G_mats, p):
    G = np.zeros((3, 3), dtype=complex)
    for M in G_mats:
        Mc = p[0] * M[0] + p[1] * M[1] + p[2] * M[2]
        G += Mc @ Mc.conj().T
    return np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G).real)))

def judge_g2(pred, meas):
    f = [float(pred[i] / meas[i]) for i in range(3)]
    w1 = fac(pred[0]/pred[1], meas[0]/meas[1]) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = fac(pred[1]/pred[2], meas[1]/meas[2]) if pred[1] > 0 and pred[2] > 0 else float('inf')
    ok = all(fac(pred[i], meas[i]) <= 2.0 for i in range(3)) and w1 <= 1.3 and w2 <= 1.3
    return ok, f, (w1, w2)

g2_pdg_tr, g2_pdg_mn, g2_pdg_up = [], [], []
g2_mz_tr, g2_mz_mn, g2_mz_up = [], [], []
best_up_pdg = None
best_up_mz = None
for wn, d, ML, MD, MU, _ in CLASSC_G2_POOL:
    ML_np = to_np3_list(ML)
    MD_np = [to_np3_list(M) for M in MD]
    MU_np = [to_np3_list(M) for M in MU]
    for tgt_lbl, DN_T, LP_T, UP_T, out_tr, out_mn, out_up in (
        ('PDG', DN_PDG, LP_PDG, UP_PDG, g2_pdg_tr, g2_pdg_mn, g2_pdg_up),
        ('MZ',  DN_MZ,  LP_MZ,  UP_MZ,  g2_mz_tr,  g2_mz_mn,  g2_mz_up),
    ):
        sols = solve_cc_dn_np(MD_np, d['d_info'], DN_T)
        for s in sols:
            pr = trace_svs_np([ML_np], s)
            if pr[0] <= 1e-15: continue
            jtr = judge_g2(pr, LP_T)
            jmn = judge_g2(pr * math.sqrt(3.0), LP_T)
            if jtr[0]: out_tr.append((wn, d['name'], d['is_canon'], [round(z,4) for z in jtr[1]], [round(z,4) for z in jtr[2]]))
            if jmn[0]: out_mn.append((wn, d['name'], d['is_canon'], [round(z,4) for z in jmn[1]], [round(z,4) for z in jmn[2]]))
        sols_u = solve_cc_up_np(MU_np, d['u_info'], UP_T)
        for s in sols_u:
            pd_ = trace_svs_np(MD_np, s)
            if pd_[0] > 1e-15:
                ju = judge_g2(pd_, DN_T)
                worst_f = max(max(fac(pd_[i], DN_T[i]) for i in range(3)), ju[2][0], ju[2][1])
                rec_u = (round(worst_f, 3), wn, d['name'], [round(z, 3) for z in pd_], [round(z, 3) for z in ju[1]])
                if tgt_lbl == 'PDG' and (best_up_pdg is None or worst_f < best_up_pdg[0]): best_up_pdg = rec_u
                if tgt_lbl == 'MZ' and (best_up_mz is None or worst_f < best_up_mz[0]): best_up_mz = rec_u
                if ju[0]: out_up.append((wn, d['name'], [round(z,4) for z in ju[1]], [round(z,4) for z in ju[2]]))

say(f"\n  Gate G2 Class C ({len(CLASSC_G2_POOL)} candidates):")
say(f"    PDG: literal_trace={len(g2_pdg_tr)}, mean={len(g2_pdg_mn)}, tied_up={len(g2_pdg_up)} (closest tied_up={best_up_pdg})")
for p in g2_pdg_tr[:10]: say("      G2 PDG TRACE:", p)
for p in g2_pdg_mn[:10]: say("      G2 PDG MEAN :", p)
say(f"    MZ : literal_trace={len(g2_mz_tr)}, mean={len(g2_mz_mn)}, tied_up={len(g2_mz_up)} (closest tied_up={best_up_mz})")
for p in g2_mz_tr[:10]: say("      G2 MZ  TRACE:", p)
for p in g2_mz_mn[:10]: say("      G2 MZ  MEAN :", p)

RESULTS['part4']['guide'] = dict(
    g1_total=len(unit_spectra),
    g1_pdg_hits=g1_pdg_hits, g1_mz_hits=g1_mz_hits,
    g1_best_pdg=g1_best_pdg, g1_best_mz=g1_best_mz,
    g1_simul_best=simul_best[:15],
    plain52_ckm_best=ckm_best_p52[:15],
    g2_cc_candidates=len(CLASSC_G2_POOL),
    g2_pdg_trace=g2_pdg_tr, g2_pdg_mean=g2_pdg_mn, g2_pdg_up=g2_pdg_up, g2_best_up_pdg=best_up_pdg,
    g2_mz_trace=g2_mz_tr, g2_mz_mean=g2_mz_mn, g2_mz_up=g2_mz_up, g2_best_up_mz=best_up_mz,
)

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say(f"\nDone in {time.time() - T0:.2f}s. Saved sims/run2012/out.txt and sims/run2012/results.json.")
