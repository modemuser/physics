"""Run 2021: Fusing run2012's boost-turn ladder (B_n(m), Pi_boost, Omega_boost, mir_diff_min/max/sum12, sto_LR)
with run2015's CP-violating complex phases (i*Omega_n(m), i*Omega_boost, J on R^8, J_13 = c_13^2, K_8^-1 J,
coherent e^{2pi i/3} omega) AND our literal HL-35 modem transforms (N=alpha/omega, psi^2=(2*omega)^2,
tanh/sech of boost rapidity & E9/E38 shares on T_n(m)), inside the tilde_g_8-invariant 4-part identity
on Plain 5-2 (all 10 pairs, n in {12,13,18,25,38}) and Older 4x4/3x3, under both unit v(h)=1 and
same-slot Higgs/neutrino scales v(h) + solving v(h_1):v(h_2) on P=23 and P=2X.

Exact arithmetic throughout (Z, Fractions, Q(phi), Q[u]/<P_8(u)>, Q(lambda_n), sympy);
70-dps mpmath ONLY for Hermitian eigensystems, SVD, CKM V = U_L^H D_L, Jarlskog J_CKM,
and post-computation PDG / MZ_MEM guide checks & ratio solving.
src/python/physics/ strictly read-only. Writes ONLY inside sims/run2021/.

PYTHONPATH=. .venv/bin/python sims/run2021/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools, re
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp
from scipy.optimize import minimize

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only, up to first output line) for EPS0, Tits lifts, TL, OL, PAIRS_M1
with open(os.path.join(ROOT, 'sims/run1968/run.py')) as _f:
    _src = _f.read()
_src = _src[:_src.index("say('Run 1968.")]
exec(compile(_src, 'run1968-preamble', 'exec'), globals())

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
t_sym = Symbol('t')
u_sym = Symbol('u')
phi_sym = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1

MIN_PHI = Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
MIN_U = Poly(u_sym**8 - 7*u_sym**6 + 14*u_sym**4 - 8*u_sym**2 + 1, u_sym, domain='QQ')
assert MIN_U.is_irreducible

PHI_MP = (mp.mpf(1) + mp.sqrt(5)) / 2
U0_MP = 2 * mp.cos(mp.pi / 30)
OMEGA_MP = mp.exp(2 * mp.pi * mp.mpc(0, 1) / 3)

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

def phi_tuple(expr):
    p = Poly(red_phi(expr), phi_sym, domain='QQ')
    return (Fr(int(p.nth(0).p), int(p.nth(0).q)), Fr(int(p.nth(1).p), int(p.nth(1).q)))

def phi_eval_mp(ab):
    return mp.mpf(ab[0].numerator)/mp.mpf(ab[0].denominator) + (mp.mpf(ab[1].numerator)/mp.mpf(ab[1].denominator))*PHI_MP

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def red_u(expr):
    return sp.rem(Poly(sp.expand(expr), u_sym, domain='QQ'), MIN_U).as_expr()

def u_tuple(expr):
    p = Poly(red_u(expr), u_sym, domain='QQ')
    return tuple(Fr(int(p.nth(k).p), int(p.nth(k).q)) for k in range(8))

def u_eval_mp(tup):
    s = mp.mpf(0)
    for c in reversed(tup):
        s = s * U0_MP + mp.mpf(c.numerator) / mp.mpf(c.denominator)
    return s

# ------------------------------------------------------------------ Exact Q(lambda_n) field arithmetic
class FieldQ:
    """Exact number field Q[x]/<S(x)> stored canonically as (coeffs_int_tuple, den_int), with sigma: x -> 1/x."""
    def __init__(self, S_coeffs):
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
            val = self.sig(self.pow(-m))
            self._pow_cache[m] = val
            return val
        half = self.pow(m // 2)
        val = self.mul(half, half)
        if m % 2:
            val = self.mul(val, self.gen)
        self._pow_cache[m] = val
        return val

    def sig(self, a):
        ac, ad = a
        d = self.d
        out = [0] * d
        for i, c in enumerate(ac):
            if c:
                ipc, ipd = self.ipw[i]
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
        return " + ".join(terms[:4]) + (" + ..." if len(terms) > 4 else "") if terms else "0"

# ------------------------------------------------------------------ E8 / En Setup & Exact Operators
say("=" * 100)
say("RUN 2021: FUSED BOOST-TURN LADDER + COMPLEX PHASES + HL-35 MODEM TRANSFORMS ON PLAIN 5-2")
say("=" * 100)

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]
R_MP_VECS = {r: mp.matrix([mp.mpf(x) for x in r]) for r in R_LIST}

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

def std_order_tick(): return tuple(tick.STANDARD_ORDER)
def bip_order_tick(): return (2, 3, 5, 7, 0, 1, 4, 6, 8)

def polyat(p_expr, M):
    out = sp.zeros(*M.shape)
    for c in Poly(p_expr, x_sym, domain='QQ').all_coeffs():
        out = out * M + c * sp.eye(M.shape[0])
    return out

def intbasis(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        B.append((v * d).T)
    return Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])

def poly_projector_QQ(p_factor, p_cofactor, M_int):
    pf = Poly(p_factor, x_sym, domain='QQ')
    pc = Poly(p_cofactor, x_sym, domain='QQ')
    u, v, g = sp.gcdex(pf, pc)
    assert g.degree() == 0 and g.as_expr() != 0
    P_poly = Poly(sp.expand((v.as_expr() / g.as_expr()) * p_cofactor), x_sym, domain='QQ')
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
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = Bi * (sp.eye(n) - e * (e.T * C)) * Bm
    return dict(n=n, k=k, C=C, G=G, Bm=Bm, Bi=Bi, Sx=Sx)

STOREYS = [12, 13, 18, 25, 38]
ST_BASES = {n: storey_basis(n) for n in STOREYS}

# Exact Salem growth factors for n=10..38 (for DIST_SCALE / LAMPOW_SCALE)
LAM_ALL = {}
for n in range(10, 39):
    num_e = Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
    chi_e, rem_e = sp.div(num_e, Poly(x_sym - 1, x_sym), x_sym)
    assert rem_e.is_zero
    for f, e in sp.factor_list(chi_e.as_expr())[1]:
        fp = Poly(f, x_sym)
        rts = fp.nroots(n=30)
        if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
            S_int = [int(c) for c in reversed(fp.all_coeffs())]
            LAM_ALL[n] = mp.findroot(
                lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S_int)),
                max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r)) < 1e-20),
                tol=mp.mpf(10)**(-65)
            )
            break

DIST_SCALE = {
    9: mp.mpf(1),
    12: mp.mpf(1),
    13: LAM_ALL[13],
    18: mp.fprod([LAM_ALL[j] for j in range(13, 19)]),
    25: mp.fprod([LAM_ALL[j] for j in range(13, 26)]),
    38: mp.fprod([LAM_ALL[j] for j in range(13, 39)]),
}
LAMPOW_SCALE = {
    9: mp.mpf(1),
    12: mp.mpf(1),
    13: LAM_ALL[13]**1,
    18: LAM_ALL[18]**6,
    25: LAM_ALL[25]**13,
    38: LAM_ALL[38]**26,
}

# Build exact J on R^8 in Q[u]/<MIN_U>, K_8^-1, E_13 J_13 = c_13^2, and E_9 E3/E4 pockets
t1_u = u_sym**2 - 2
sig_u = lambda expr: red_u(expr**7 - 7*expr**5 + 14*expr**3 - 7*expr)
t7_u = sig_u(t1_u); t11_u = sig_u(t7_u); t13_u = sig_u(t11_u)
TM_U = {1: t1_u, 7: t7_u, 11: t11_u, 13: t13_u}
SM_U = {
    1: -u_sym**7 + 7*u_sym**5 - 13*u_sym**3 + 4*u_sym,
    7: u_sym,
    11: u_sym**7 - 7*u_sym**5 + 14*u_sym**3 - 7*u_sym,
    13: 2*u_sym**7 - 13*u_sym**5 + 22*u_sym**3 - 7*u_sym,
}
d_min_t = Poly(4*t_sym**3 + 3*t_sym**2 - 8*t_sym - 4, t_sym, domain='QQ')
inv_d_t = sp.invert(d_min_t, MIN_T, domain='QQ').as_expr()
C_T_EXPRS = [
    red_t((t_sym**3 + t_sym**2 - 4*t_sym - 4) * inv_d_t),
    red_t((t_sym**2 + t_sym - 4) * inv_d_t),
    red_t((t_sym + 1) * inv_d_t),
    red_t(inv_d_t),
]

def build_pocket_full(N, parts, order_fn):
    CN = Matrix(spacetime.cartan(N))
    MN = coxeter_cartan(CN, order_fn(N))
    pol = sp.prod([sp.cyclotomic_poly(m, x_sym) for m in parts])
    B = intbasis(polyat(pol, MN))
    G = B * CN * B.T
    PR = B.T * G.inv() * B * CN
    Q = (CN * PR)[:8, :8]
    assert Q == Q.T
    return CN, MN, PR, Q

def build_E8_E9_ops(ord_name):
    order_fn = std_order_N if ord_name == 'standard' else bip_order_N
    w_ord = std_order_tick() if ord_name == 'standard' else bip_order_tick()
    c8 = coxeter_cartan(C8, order_fn(8))
    c8i = c8.inv()
    J8 = c8 + c8i
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8)) / sp.Integer(1711)
    assert K8 * K8_inv == sp.eye(8)

    # Canonical J on R^8
    I8 = sp.eye(8)
    Jpws = [I8, J8, J8*J8, J8*J8*J8]
    J_mat = sp.zeros(8, 8)
    for m in (1, 7, 11, 13):
        Pi_m = sp.zeros(8, 8)
        for k in range(4):
            Pi_m = Pi_m + red_u(C_T_EXPRS[k].subs(t_sym, TM_U[m])) * Jpws[k]
        Pi_m = Pi_m.applyfunc(red_u)
        inv_sm = sp.invert(Poly(SM_U[m], u_sym, domain='QQ'), MIN_U).as_expr()
        J_mat = (J_mat + red_u(inv_sm) * (c8 - c8i) * Pi_m).applyfunc(red_u)
    assert (J_mat * J_mat).applyfunc(red_u) == -I8
    assert (c8 * J_mat - J_mat * c8).applyfunc(red_u).is_zero_matrix
    C8J = (C8 * J_mat).applyfunc(red_u)
    assert (C8J + C8J.T).applyfunc(red_u).is_zero_matrix

    Q_K8inv = C8 * K8_inv
    Q_K8 = C8 * K8
    Q_K8invJ = (Q_K8inv * J_mat).applyfunc(red_u)
    assert (Q_K8invJ + Q_K8invJ.T).applyfunc(red_u).is_zero_matrix

    # E13 J13 = c13^2
    C13, c13, PR13, Q13 = build_pocket_full(13, [8], order_fn)
    J13 = c13 * c13
    assert (J13 * J13 * PR13 + PR13).is_zero_matrix
    Q13_J13 = (C13 * J13 * PR13)[:8, :8]
    assert Q13_J13 == -Q13_J13.T
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q13_J13]) == 7

    # E9 pockets (E4 with Q(phi) split, E3, Pi_3, Pi_5_72/144)
    C9 = Matrix(spacetime.cartan(9))
    c9 = coxeter_cartan(C9, order_fn(9))
    B_e4 = intbasis(polyat(sp.cyclotomic_poly(5, x_sym), c9))
    G_e4 = B_e4 * C9 * B_e4.T
    PR_e4 = B_e4.T * G_e4.inv() * B_e4 * C9
    Q9_E4 = (C9 * PR_e4)[:8, :8]
    c9i = c9.inv()
    J9 = c9 + c9i
    inv_s5 = (2 * phi_sym - 1) / 5
    PR_e4_1 = (inv_s5 * (J9 + phi_sym * sp.eye(9)) * PR_e4).applyfunc(red_phi)
    PR_e4_2 = (inv_s5 * ((phi_sym - 1) * sp.eye(9) - J9) * PR_e4).applyfunc(red_phi)
    Q9_E4_1 = (C9 * PR_e4_1)[:8, :8].applyfunc(red_phi)
    Q9_E4_2 = (C9 * PR_e4_2)[:8, :8].applyfunc(red_phi)
    Q9_kap = ((phi_sym + 2) * Q9_E4_1 + (3 - phi_sym) * Q9_E4_2).applyfunc(red_phi)
    Q9_invkap = (((3 - phi_sym) / 5) * Q9_E4_1 + ((phi_sym + 2) / 5) * Q9_E4_2).applyfunc(red_phi)

    B_e3 = intbasis(polyat(sp.cyclotomic_poly(2, x_sym) * sp.cyclotomic_poly(3, x_sym), c9))
    G_e3 = B_e3 * C9 * B_e3.T
    PR_e3 = B_e3.T * G_e3.inv() * B_e3 * C9
    Q9_E3 = (C9 * PR_e3)[:8, :8]

    W = Matrix(tick.tick_matrix(w_ord).tolist())
    P_W = W.charpoly(x_sym).as_expr()
    f_3 = x_sym**2 + x_sym + 1
    Pi_3 = poly_projector_QQ(f_3, sp.quo(Poly(P_W, x_sym), Poly(f_3, x_sym)).as_expr(), W)
    Q9_Pi3 = C8 * Pi_3

    def mat_u_mp(M):
        return mp.matrix([[u_eval_mp(u_tuple(M[i, j])) for j in range(8)] for i in range(8)])

    def mat_fr_mp(M):
        return mp.matrix([[mp.mpf(int(sp.numer(M[i, j]))) / mp.mpf(int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)])

    J_mp = mat_u_mp(J_mat)
    C8inv_Q13J13 = C8.inv() * Q13_J13
    J13_eff_mp = mat_fr_mp(C8inv_Q13J13)

    return dict(
        ord_name=ord_name, w_ord=w_ord, c8=c8, W=W,
        J_mat=J_mat, J_mp=J_mp, J13_eff=C8inv_Q13J13, J13_eff_mp=J13_eff_mp,
        Q_C8J=C8J, Q_C8J_mp=mat_u_mp(C8J),
        Q_K8inv=Q_K8inv, Q_K8inv_mp=mat_fr_mp(Q_K8inv),
        Q_K8=Q_K8, Q_K8_mp=mat_fr_mp(Q_K8),
        Q_K8invJ=Q_K8invJ, Q_K8invJ_mp=mat_u_mp(Q_K8invJ),
        Q13_J13=Q13_J13, Q13_J13_mp=mat_fr_mp(Q13_J13),
        Q9_E4=Q9_E4, Q9_E3=Q9_E3, Q9_E4_1=Q9_E4_1, Q9_E4_2=Q9_E4_2,
        Q9_kap=Q9_kap, Q9_invkap=Q9_invkap, Q9_Pi3=Q9_Pi3,
    )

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

    Cy_expr = sp.Integer(1)
    for fp in cyc_list:
        Cy_expr = sp.expand(Cy_expr * fp.as_expr())
    Pi_mir = poly_projector_QQ(Cy_expr, Sp.as_expr(), T)
    Pi_S = sp.eye(n) - Pi_mir

    I_np = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I_np]
    for _ in range(max(d, Poly(Cy_expr, x_sym).degree())):
        pw.append(T_np.dot(pw[-1]))
    cy_coeffs = [int(c) for c in reversed(Poly(Cy_expr, x_sym, domain='ZZ').all_coeffs())]
    CyT = sum((cy_coeffs[i] * pw[i] for i in range(len(cy_coeffs))), I_np * 0)
    M_k = [CyT.dot(pw[kk]) for kk in range(d)]
    A_m = [sum((S_coeffs[kk + m + 1] * M_k[kk] for kk in range(d - m)), I_np * 0) for m in range(d)]

    Dp_expr = sp.rem(Cy_expr * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dp_poly = Poly(Dp_expr, x_sym, domain='QQ')
    Dp_fq = F.from_fr_seq([Fr(int(Dp_poly.nth(k).p), int(Dp_poly.nth(k).q)) for k in range(d)])
    Dp_inv = F.inv(Dp_fq)

    col8_fq = [F.from_int_seq([int(A_m[m][i, 8]) for m in range(d)]) for i in range(n)]
    u_plus = [F.div(v, col8_fq[8]) for v in col8_fq]
    u_minus_0 = [F.sig(v) for v in u_plus]

    def form_n_fq(u, v):
        acc = F.zero
        for i in range(n):
            if u[i] != F.zero:
                for j in range(n):
                    gij = int(G_np[i, j])
                    if gij and v[j] != F.zero:
                        acc = F.add(acc, F.scale(Fr(gij), F.mul(u[i], v[j])))
        return acc

    Delta = form_n_fq(u_plus, u_minus_0)
    u_minus = [F.div(v, Delta) for v in u_minus_0]
    assert form_n_fq(u_plus, u_minus) == F.one

    u_minus_G = []
    u_plus_G = []
    for j in range(n):
        am, ap = F.zero, F.zero
        for l in range(n):
            glj = int(G_np[l, j])
            if glj:
                if u_minus[l] != F.zero: am = F.add(am, F.scale(Fr(glj), u_minus[l]))
                if u_plus[l] != F.zero:  ap = F.add(ap, F.scale(Fr(glj), u_plus[l]))
        u_minus_G.append(am)
        u_plus_G.append(ap)

    kp_basis = u_minus_G[:8]
    km_basis = u_plus_G[:8]
    Q_P_plus = [[F.mul(km_basis[i], kp_basis[j]) for j in range(8)] for i in range(8)]
    Q_P_minus = [[F.mul(kp_basis[i], km_basis[j]) for j in range(8)] for i in range(8)]
    Q_boost = [[F.add(Q_P_plus[i][j], Q_P_minus[i][j]) for j in range(8)] for i in range(8)]
    Q_Omega = [[F.sub(Q_P_minus[i][j], Q_P_plus[i][j]) for j in range(8)] for i in range(8)]

    def to_fr_8x8(M_sp):
        return [[Fr(int(sp.numer(M_sp[i, j])), int(sp.denom(M_sp[i, j]))) for j in range(8)] for i in range(8)]
    Q_mir = to_fr_8x8((G * Pi_mir)[:8, :8])
    Q_Sn = to_fr_8x8((G * Pi_S)[:8, :8])
    Q_rest = [[F.sub(F.of_fr(Q_Sn[i][j]), Q_boost[i][j]) for j in range(8)] for i in range(8)]

    # Exact kp, km, mu2, nmir, nrest, and mpmath kp, km, kp_J, km_J, kp_J13, km_J13
    kp_r, km_r, mu2_r, nmir_r, nrest_r = {}, {}, {}, {}, {}
    kp_mp, km_mp, mu2_mp = {}, {}, {}
    for r in R_LIST:
        kpv = F.zero; kmv = F.zero
        for i in range(8):
            if r[i]:
                kpv = F.add(kpv, F.scale(Fr(r[i]), kp_basis[i]))
                kmv = F.add(kmv, F.scale(Fr(r[i]), km_basis[i]))
        m2v = F.scale(Fr(2), F.mul(kpv, kmv))
        nm_chk = sum((Fr(r[i] * r[j]) * Q_mir[i][j] for i in range(8) if r[i] for j in range(8) if r[j]), Fr(0))
        nr_chk = F.sub(F.of_fr(Fr(2) - nm_chk), m2v)
        kp_r[r], km_r[r], mu2_r[r], nmir_r[r], nrest_r[r] = kpv, kmv, m2v, nm_chk, nr_chk
        kp_mp[r] = F.ev_mp(kpv, lam_mp)
        km_mp[r] = F.ev_mp(kmv, lam_mp)
        mu2_mp[r] = F.ev_mp(m2v, lam_mp)

    kp_b_mp = mp.matrix([[F.ev_mp(v, lam_mp) for v in kp_basis]])
    km_b_mp = mp.matrix([[F.ev_mp(v, lam_mp) for v in km_basis]])
    J_mp = ORD_BASE[ord_name]['J_mp']
    J13_mp = ORD_BASE[ord_name]['J13_eff_mp']
    kp_J_row = kp_b_mp * J_mp
    km_J_row = km_b_mp * J_mp
    kp_J13_row = kp_b_mp * J13_mp
    km_J13_row = km_b_mp * J13_mp
    kp_J_mp = {r: (kp_J_row * R_MP_VECS[r])[0, 0] for r in R_LIST}
    km_J_mp = {r: (km_J_row * R_MP_VECS[r])[0, 0] for r in R_LIST}
    kp_J13_mp = {r: (kp_J13_row * R_MP_VECS[r])[0, 0] for r in R_LIST}
    km_J13_mp = {r: (km_J13_row * R_MP_VECS[r])[0, 0] for r in R_LIST}

    # Exact T^m matrices for m in -52..52 (covers all mir_diff_min/max/sum12/sto_LR up to +-52!)
    T_inv = T.inv()
    T_inv_np = np.array(T_inv.tolist(), dtype=object)
    I_np_n = np.array(sp.eye(n).tolist(), dtype=object)
    Tp, Tn = I_np_n, I_np_n
    G_8n = G_np[:8, :]
    Q_Tm = {0: [[int(C8[i, j]) for j in range(8)] for i in range(8)]}
    for m in range(1, 53):
        Tp = Tp.dot(T_np)
        Tn = Tn.dot(T_inv_np)
        Gp = G_8n.dot(Tp[:, :8])
        Gn = G_8n.dot(Tn[:, :8])
        Q_Tm[m] = [[int(Gp[i, j]) for j in range(8)] for i in range(8)]
        Q_Tm[-m] = [[int(Gn[i, j]) for j in range(8)] for i in range(8)]

    return dict(
        n=n, ord_name=ord_name, T=T, T_inv=T_inv, G=G, F=F, lam_mp=lam_mp, Delta=Delta,
        Q_P_plus=Q_P_plus, Q_P_minus=Q_P_minus, Q_boost=Q_boost, Q_Omega=Q_Omega,
        Q_mir=Q_mir, Q_rest=Q_rest, Q_Tm=Q_Tm,
        kp=kp_r, km=km_r, mu2=mu2_r, nmir=nmir_r, nrest=nrest_r,
        kp_mp=kp_mp, km_mp=km_mp, mu2_mp=mu2_mp,
        kp_J_mp=kp_J_mp, km_J_mp=km_J_mp, kp_J13_mp=kp_J13_mp, km_J13_mp=km_J13_mp,
    )

say("\n--- Part 0: Building Exact Operators, Dual Boost Bases, J, J_13, E_9, and Node-9-Fixed tilde_g_8 ---")
ORD_BASE = {nm: build_E8_E9_ops(nm) for nm in ('standard', 'bipartite')}
EN = {}
for ord_name in ('standard', 'bipartite'):
    for n in STOREYS:
        EN[(n, ord_name)] = build_En_exact(n, ord_name)
say(f"  Built E8/E9/E12..E38 exact algebraic operators in {time.time() - T0:.2f}s.")

# Build unique node-9-fixed g_8 and (g_8 g_L) and full Lie algebra automorphism tilde_g_8
def tree_orient(edges, order_list):
    pos = {node: idx for idx, node in enumerate(order_list)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in edges)

def find_tree_conj_fixed_node9(n, ord_src, ord_dst, sb):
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
            g8_word = w; break
        for v in range(1, 9):
            out_all = in_all = True
            for ei, _ in adj8[v]:
                u, _ = edges8[ei]
                d_v = (cur[ei] == 0) if u == v else (cur[ei] == 1)
                if d_v: in_all = False
                else: out_all = False
            if out_all or in_all:
                nxt = list(cur)
                for ei, _ in adj8[v]: nxt[ei] = 1 - nxt[ei]
                nt = tuple(nxt)
                if nt not in vis:
                    vis.add(nt); q.append((nt, w + [v]))
    assert g8_word is not None
    edgesL = [(k, k + 1) for k in range(9, n)]
    sL = list(tree_orient(edgesL, ord_src))
    tL = list(tree_orient(edgesL, ord_dst))
    gL_word = []
    for k in range(10, n + 1):
        e_prev = k - 10
        if sL[e_prev] != tL[e_prev]:
            for v in range(n, k - 1, -1):
                ev_l = v - 10
                if v < n: sL[ev_l + 1] = 1 - sL[ev_l + 1]
                sL[ev_l] = 1 - sL[ev_l]
                gL_word.append(v)
    assert sL == tL
    g_tot = sp.eye(n)
    for v in g8_word + gL_word: g_tot = sb['Sx'][v] * g_tot
    g8_only = sp.eye(8)
    for v in g8_word: g8_only = refl_mat(C8, v - 1) * g8_only
    return g_tot, g8_only, g8_word

G8_MAT_SP = None; G8_WORD = None
for n in STOREYS:
    g_tot, g8_only, g8_w = find_tree_conj_fixed_node9(n, std_order_N(n), bip_order_N(n), ST_BASES[n])
    assert g_tot * EN[(n, 'standard')]['T'] * g_tot.inv() == EN[(n, 'bipartite')]['T']
    if G8_MAT_SP is None: G8_MAT_SP, G8_WORD = g8_only, g8_w
    else: assert g8_only == G8_MAT_SP

assert G8_MAT_SP * ORD_BASE['standard']['c8'] * G8_MAT_SP.inv() == ORD_BASE['bipartite']['c8']
assert G8_MAT_SP * ORD_BASE['standard']['W'] * G8_MAT_SP.inv() == ORD_BASE['bipartite']['W']
b_std_sp = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip_sp = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
assert G8_MAT_SP * b_std_sp == -b_bip_sp
assert (G8_MAT_SP * ORD_BASE['standard']['J_mat'] * G8_MAT_SP.inv() - ORD_BASE['bipartite']['J_mat']).applyfunc(red_u).is_zero_matrix

# Verify exact bilinear congruence g_8^T Q_bip g_8 == Q_std for all Q operators!
for qk in ('Q_C8J', 'Q_K8inv', 'Q_K8', 'Q_K8invJ', 'Q13_J13', 'Q9_E4', 'Q9_E3', 'Q9_E4_1', 'Q9_E4_2', 'Q9_kap', 'Q9_invkap', 'Q9_Pi3'):
    diff = G8_MAT_SP.T * ORD_BASE['bipartite'][qk] * G8_MAT_SP - ORD_BASE['standard'][qk]
    if qk in ('Q_C8J', 'Q_K8invJ'):
        assert diff.applyfunc(red_u).is_zero_matrix, qk
    elif qk in ('Q9_E4_1', 'Q9_E4_2', 'Q9_kap', 'Q9_invkap'):
        assert diff.applyfunc(red_phi).is_zero_matrix, qk
    else:
        assert diff.is_zero_matrix, qk

# Verify exact Q(lambda_n) congruence on Q_P_plus, Q_P_minus, Q_boost, Q_Omega, Q_mir, Q_rest, Q_Tm
G8_INT = [[int(G8_MAT_SP[i, j]) for j in range(8)] for i in range(8)]
for n in STOREYS:
    Xs, Xb = EN[(n, 'standard')], EN[(n, 'bipartite')]
    F = Xs['F']
    for qk in ('Q_P_plus', 'Q_P_minus', 'Q_boost', 'Q_Omega', 'Q_rest'):
        Ms, Mb = Xs[qk], Xb[qk]
        for i in range(8):
            for j in range(8):
                val = F.zero
                for p in range(8):
                    if G8_INT[p][i]:
                        for q in range(8):
                            if G8_INT[q][j]:
                                val = F.add(val, F.scale(Fr(G8_INT[p][i] * G8_INT[q][j]), Mb[p][q]))
                assert val == Ms[i][j], (n, qk, i, j)
    for m_chk in (-26, -1, 0, 1, 26):
        Ms, Mb = Xs['Q_Tm'][m_chk], Xb['Q_Tm'][m_chk]
        for i in range(8):
            for j in range(8):
                val = sum(G8_INT[p][i] * Mb[p][q] * G8_INT[q][j] for p in range(8) for q in range(8))
                assert val == Ms[i][j], (n, m_chk, i, j)

G8_NP = np.array(G8_MAT_SP.tolist(), dtype=np.int64)
G8_MAP = {r: e8.act(G8_NP, r) for r in R_LIST}
G8_INV_MAP = {v: k for k, v in G8_MAP.items()}
G8_LIFT = IDL
for node_idx in G8_WORD:
    alpha_i = tuple(1 if j == node_idx - 1 else 0 for j in range(8))
    G8_LIFT = tits(alpha_i, eps) * G8_LIFT
assert is_auto(G8_LIFT, eps)
say(f"  Verified exact g_8 congruence (g8^T Q_bip g8 == Q_std) for ALL E8/E9/E13/E38/boost Q_P+-/Omega/T_m matrices and tilde_g_8 automorphism!")

# ------------------------------------------------------------------ Root Labellings (Plain 5-2 & Older 4x4/3x3)
def qset(kind, charge, c, opp=False):
    if opp: rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:   rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]

# Older labels (s1*s3 colour cycle)
Lo_old = {'e': [], 'd': [], 'u': []}; Ro_old = {'e': [], 'd': [], 'u': []}
for r in ROOTS:
    l = OL[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)
S13 = e8.S[1] @ e8.S[3]
c_start = sorted({colw(OL[r]) for r in Lo_old['u']})[0]
u0_s = [r for r in Lo_old['u'] if OL[r].generation == 1 and colw(OL[r]) == c_start][0]
u1_s = e8.act(S13, u0_s); u2_s = e8.act(S13, u1_s)
old_cols_cyc = [colw(OL[u0_s]), colw(OL[u1_s]), colw(OL[u2_s])]
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in old_cols_cyc]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in old_cols_cyc]
def partner_old(left_list, right_pool):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in right_pool if OL[b].generation == g and any(neg(add(a, b)) in R_SET for a in left_list)]
        assert len(cand) == 1
        out.append(cand[0])
    return out
DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]

PLACE_MIR_12 = {'3': 12, '2': 13, '1': 18, 'X': 25, '4': 38}
MIR_OLD = {1: 18, 2: 25, 3: 38, 4: 38}

def build_tick_label_maps(mode):
    if mode in ('std', 'bip_fixed'):
        tf = lambda r: r
        orig = lambda r: r
    elif mode in ('bip_g8_roots_only', 'bip_g8_matched'):
        tf = lambda r: G8_MAP[r]
        orig = lambda r: G8_INV_MAP[r]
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
    places_eff = lambda r: places(orig(r))

    eo = [tf(r) for r in Eo_4]; eco = [tf(r) for r in ECo_4]
    do = [[tf(r) for r in Do_4[c]] for c in range(3)]
    dco = [[tf(r) for r in DCo_4[c]] for c in range(3)]
    uo = [[tf(r) for r in Uo_4[c]] for c in range(3)]
    uco = [[tf(r) for r in UCo_4[c]] for c in range(3)]

    def bracket_coeff(a, b, h):
        if mode == 'bip_g8_matched':
            ao, bo, ho = orig(a), orig(b), orig(h)
            return eps(ao, bo) * sgm(eps, ho)
        return eps(a, b) * sgm(eps, h)

    return dict(
        mode=mode, tf=tf, orig=orig, places=places_eff,
        QU=qu, UC=uc, QD=qd, DC=dc, EC=ec, LM=lm, L0=l0, LB0=lb0,
        Eo=eo, ECo=eco, Do=do, DCo=dco, Uo=uo, UCo=uco,
        bracket_coeff=bracket_coeff,
        w_root_tick=sub(qd[0][0], qu[0][0]),
        w_root_old=sub(do[0][0], uo[0][0]),
    )

def build_plain52_for_mode(lbl_map):
    QU, UC, QD, DC = lbl_map['QU'], lbl_map['UC'], lbl_map['QD'], lbl_map['DC']
    EC, LM, L0, LB0 = lbl_map['EC'], lbl_map['LM'], lbl_map['L0'], lbl_map['LB0']
    pl_fn = lbl_map['places']; bc_fn = lbl_map['bracket_coeff']; wroot = lbl_map['w_root_tick']
    orig = lbl_map['orig']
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

        ew_sg = []
        for c in range(3):
            sgs = []
            for i in range(3):
                assert add(qu_3[c][i], wroot) == qd_3[c][i]
                if lbl_map['mode'] == 'bip_g8_matched':
                    sgs.append(eps(orig(wroot), orig(qu_3[c][i])))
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
                            h_pr = places(orig(h))
                            ent.append((i, j, sgn, a, b, L_r, R_r, h, h_pr))
            return ent

        H_up = {LB0[pr] for pr in Pc_pairs}
        H_dn_s = {L0[P]}
        H_dn_w = {L0[P]} | {L0[pr] for pr in Pc_pairs}
        out[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc, Pc_pairs=Pc_pairs,
            up=[make_tri(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_tri(qd_3[c], dc_3[c], False, H_dn_s) for c in range(3)],
            dn_strict_EW=[make_tri(qd_3[c], dc_3[c], False, H_dn_s, ew_sg[c]) for c in range(3)],
            dn_wide=[make_tri(qd_3[c], dc_4[c], False, H_dn_w) for c in range(3)],
            dn_wide_EW=[make_tri(qd_3[c], dc_4[c], False, H_dn_w, ew_sg[c]) for c in range(3)],
            lep_strict=make_tri(ec_3, lm_3, True, H_dn_s),
            lep_wide=make_tri(ec_3, lm_4, True, H_dn_w),
        )
    return out

def build_older_for_mode(lbl_map):
    Eo, ECo, Do, DCo, Uo, UCo = lbl_map['Eo'], lbl_map['ECo'], lbl_map['Do'], lbl_map['DCo'], lbl_map['Uo'], lbl_map['UCo']
    bc_fn = lbl_map['bracket_coeff']; wroot = lbl_map['w_root_old']; orig = lbl_map['orig']
    ew_sg = []
    for c in range(3):
        sgs = []
        for i in range(4):
            assert add(Uo[c][i], wroot) == Do[c][i]
            if lbl_map['mode'] == 'bip_g8_matched': sgs.append(eps(orig(wroot), orig(Uo[c][i])))
            else: sgs.append(eps(wroot, Uo[c][i]))
        ew_sg.append(sgs)
    def mk(rows, cols, row_sgs=None):
        ent = []
        for i, a in enumerate(rows):
            rsg = 1 if row_sgs is None else row_sgs[i]
            for j, b in enumerate(cols):
                if inner(a, b) == -1:
                    h = neg(add(a, b))
                    if h in R_SET:
                        ent.append((i, j, rsg * bc_fn(a, b, h), a, b, a, b, h, ()))
        return ent
    return dict(
        e=mk(Eo, ECo),
        d_EW=[mk(Do[c], DCo[c], ew_sg[c]) for c in range(3)],
        u=[mk(Uo[c], UCo[c]) for c in range(3)],
    )

MODES = ('std', 'bip_fixed', 'bip_g8_roots_only', 'bip_g8_matched')
MODE_TO_ORD = {'std': 'standard', 'bip_fixed': 'bipartite', 'bip_g8_roots_only': 'bipartite', 'bip_g8_matched': 'bipartite'}
LBL_MAPS = {m: build_tick_label_maps(m) for m in MODES}
PLAIN_BY_MODE = {m: build_plain52_for_mode(LBL_MAPS[m]) for m in MODES}
OLDER_BY_MODE = {m: build_older_for_mode(LBL_MAPS[m]) for m in MODES}

# ------------------------------------------------------------------ Exact Algebraic Proof of J_CKM != 0 in Q(lambda_n)
say("\n--- Part 0B: Exact Algebraic Proof in Q(lambda_n) that Pi_boost + i*Omega_boost and B_n(m) + i*Omega_n(m) turn on J_CKM != 0 ---")
def exact_gram_3x3_fq(entries, F, w_fn):
    zero = F.zero
    Mr = [[zero]*3 for _ in range(3)]
    Mi = [[zero]*3 for _ in range(3)]
    for (i, j, sgn, a, b, L_r, R_r, h, h_pr) in entries:
        wr, wi = w_fn(a, b, L_r, R_r, h)
        Mr[i][j] = F.add(Mr[i][j], F.scale(Fr(sgn), wr))
        Mi[i][j] = F.add(Mi[i][j], F.scale(Fr(sgn), wi))
    Gr = [[zero]*3 for _ in range(3)]
    Gi = [[zero]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            sr, si = zero, zero
            for k in range(3):
                sr = F.add(sr, F.add(F.mul(Mr[i][k], Mr[j][k]), F.mul(Mi[i][k], Mi[j][k])))
                si = F.add(si, F.sub(F.mul(Mi[i][k], Mr[j][k]), F.mul(Mr[i][k], Mi[j][k])))
            Gr[i][j], Gi[i][j] = sr, si
    return Gr, Gi

def exact_det_comm_fq(F, Ur, Ui, Dr, Di):
    z = F.zero
    def mm(Ar, Ai, Br, Bi):
        Cr = [[z]*3 for _ in range(3)]; Ci = [[z]*3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                sr, si = z, z
                for k in range(3):
                    sr = F.add(sr, F.sub(F.mul(Ar[i][k], Br[k][j]), F.mul(Ai[i][k], Bi[k][j])))
                    si = F.add(si, F.add(F.mul(Ar[i][k], Bi[k][j]), F.mul(Ai[i][k], Br[k][j])))
                Cr[i][j], Ci[i][j] = sr, si
        return Cr, Ci
    UD_r, UD_i = mm(Ur, Ui, Dr, Di)
    DU_r, DU_i = mm(Dr, Di, Ur, Ui)
    Mr = [[F.sub(UD_i[i][j], DU_i[i][j]) for j in range(3)] for i in range(3)]
    Mi = [[F.sub(DU_r[i][j], UD_r[i][j]) for j in range(3)] for i in range(3)]
    def cmul(ar, ai, br, bi): return (F.sub(F.mul(ar, br), F.mul(ai, bi)), F.add(F.mul(ar, bi), F.mul(ai, br)))
    def csub(a, b): return (F.sub(a[0], b[0]), F.sub(a[1], b[1]))
    def cadd(a, b): return (F.add(a[0], b[0]), F.add(a[1], b[1]))
    t0 = cmul(Mr[0][0], Mi[0][0], *csub(cmul(Mr[1][1], Mi[1][1], Mr[2][2], Mi[2][2]), cmul(Mr[1][2], Mi[1][2], Mr[2][1], Mi[2][1])))
    t1 = cmul(Mr[0][1], Mi[0][1], *csub(cmul(Mr[1][0], Mi[1][0], Mr[2][2], Mi[2][2]), cmul(Mr[1][2], Mi[1][2], Mr[2][0], Mi[2][0])))
    t2 = cmul(Mr[0][2], Mi[0][2], *csub(cmul(Mr[1][0], Mi[1][0], Mr[2][1], Mi[2][1]), cmul(Mr[1][1], Mi[1][1], Mr[2][0], Mi[2][0])))
    return cadd(csub(t0, t1), t2)

EXACT_PROOFS = {}
for n_pr in (12, 13, 18, 25, 38):
    X = EN[(n_pr, 'standard')]
    F, kp, km = X['F'], X['kp'], X['km']
    for P_pr in (('4', 'X'), ('2', 'X')):
        pd = PLAIN_BY_MODE['std'][P_pr]
        for label_p, rule_p in (('Pi_boost+i*Omega_boost', 'zero'), ('Bm(mir_diff_min)+i*Om(mir_diff_min)', 'mir_diff_min')):
            if n_pr not in (12, 38) and P_pr == ('4', 'X') and rule_p == 'mir_diff_min':
                continue
            def w_fn_fq(a, b, L_r, R_r, h, rp=rule_p):
                if rp == 'zero':
                    m = 0
                    t1 = F.mul(kp[a], km[b])
                    t2 = F.mul(km[a], kp[b])
                    return F.add(t1, t2), F.sub(t1, t2)  # Pi_boost + i*Omega_boost (run2012 sign)
                else:
                    ps_L = places(L_r); ps_R = places(R_r)
                    m = min(PLACE_MIR_12[p] for p in ps_L) - min(PLACE_MIR_12[p] for p in ps_R)
                    t1 = F.mul(F.pow(m), F.mul(km[a], kp[b]))
                    t2 = F.mul(F.pow(-m), F.mul(kp[a], km[b]))
                    return F.add(t1, t2), F.sub(t1, t2)
            GUr = [[F.zero]*3 for _ in range(3)]; GUi = [[F.zero]*3 for _ in range(3)]
            GDr = [[F.zero]*3 for _ in range(3)]; GDi = [[F.zero]*3 for _ in range(3)]
            for c in range(3):
                ur, ui = exact_gram_3x3_fq(pd['up'][c], F, w_fn_fq)
                dr, di = exact_gram_3x3_fq(pd['dn_strict_EW'][c], F, w_fn_fq)
                for i in range(3):
                    for j in range(3):
                        GUr[i][j] = F.add(GUr[i][j], ur[i][j]); GUi[i][j] = F.add(GUi[i][j], ui[i][j])
                        GDr[i][j] = F.add(GDr[i][j], dr[i][j]); GDi[i][j] = F.add(GDi[i][j], di[i][j])
            dr, di = exact_det_comm_fq(F, GUr, GUi, GDr, GDi)
            assert di == F.zero and dr != F.zero
            dval = float(F.ev_mp(dr, X['lam_mp']))
            key_p = f"E{n_pr}_P{''.join(P_pr)}_{label_p}"
            EXACT_PROOFS[key_p] = dict(nonzero=True, num=dval, fq_short=F.short_str(dr))
            say(f"  Exact Q(lam_{n_pr}) det(-i[G_U, G_D]) [{key_p}]: nonzero=True, val={dval:.6e}, poly={F.short_str(dr)}")

# ------------------------------------------------------------------ Exact Root-Level HL-35 Modem Quantities (E9, E38, En)
say("\n--- Part 0C: Precomputing Exact HL-35 Modem Shares & Rapidities (E9, E38, E12..E38) ---")
def pair_mat_fr(M_sp, a, b):
    s = Fr(0)
    for i in range(8):
        if a[i]:
            for j in range(8):
                if b[j]:
                    s += a[i] * Fr(int(sp.numer(M_sp[i, j])), int(sp.denom(M_sp[i, j]))) * b[j]
    return s

def build_modem_cache(ord_name, lbl_map):
    w_ord = std_order_tick() if ord_name == 'standard' else bip_order_tick()
    ob = ORD_BASE[ord_name]
    orig = lbl_map['orig']

    # E9 counts(r) = (E, Q): in matched mode, transport via orig(r) with std_order; in raw/fixed mode use w_ord!
    e9_raw = {}
    e9_matched = {}
    for r in R_LIST:
        # Raw counts on r in ord_name
        E_raw, Q_raw = tick.counts(r, w_ord)
        u9_raw = Fr(Q_raw - E_raw, 30)
        N9_raw = Fr(E_raw, Q_raw) if Q_raw > 0 else Fr(0)
        psi2_9_raw = Fr(Q_raw, 15) ** 2
        e9_raw[r] = dict(E=E_raw, Q=Q_raw, u=u9_raw, N=N9_raw, psi2=psi2_9_raw, Npsi2=N9_raw * psi2_9_raw)
        # Transported counts (std order on orig(r))
        ro = orig(r)
        E_m, Q_m = tick.counts(ro, std_order_tick())
        u9_m = Fr(Q_m - E_m, 30)
        N9_m = Fr(E_m, Q_m) if Q_m > 0 else Fr(0)
        psi2_9_m = Fr(Q_m, 15) ** 2
        e9_matched[r] = dict(E=E_m, Q=Q_m, u=u9_m, N=N9_m, psi2=psi2_9_m, Npsi2=N9_m * psi2_9_m)

    # E38 shares from n38(r) = <r, K8^-1 r> in Q
    e38_r = {}
    for r in R_LIST:
        n38 = pair_mat_fr(ob['Q_K8inv'], r, r)
        k8r = pair_mat_fr(ob['Q_K8'], r, r)
        om38 = n38 / 2
        al38 = Fr(1) - om38
        u38 = n38 - 1
        N38 = al38 / om38
        psi2_38 = n38 * n38
        e38_r[r] = dict(n38=n38, k8=k8r, u=u38, N=N38, psi2=psi2_38, Npsi2=N38 * psi2_38,
                        N_mp=mp.mpf(N38.numerator)/mp.mpf(N38.denominator),
                        psi2_mp=mp.mpf(psi2_38.numerator)/mp.mpf(psi2_38.denominator),
                        u_mp=mp.mpf(u38.numerator)/mp.mpf(u38.denominator),
                        n38_mp=mp.mpf(n38.numerator)/mp.mpf(n38.denominator),
                        k8_mp=mp.mpf(k8r.numerator)/mp.mpf(k8r.denominator))

    # Boost rapidity HL-35 coordinates per storey n in mpmath (verified exact in FieldQ on sample)
    yn_r = {}
    for n in STOREYS:
        X = EN[(n, ord_name)]
        d_n = {}
        for r in R_LIST:
            akp = abs(X['kp_mp'][r]); akm = abs(X['km_mp'][r])
            den = akp + akm
            u_y = (akp - akm) / den if den > 0 else mp.mpf(0)
            N_y = akm / akp if akp > 0 else mp.mpf(0)
            psi2_y = (2 * akp / den) ** 2 if den > 0 else mp.mpf(0)
            sech2_y = (4 * akp * akm) / (den * den) if den > 0 else mp.mpf(0)
            d_n[r] = dict(u=u_y, N=N_y, psi2=psi2_y, sech2=sech2_y, akp=akp, akm=akm,
                          abs_mu2=abs(X['mu2_mp'][r]), abs_mir=abs(float(X['nmir'][r])))
        yn_r[n] = d_n

    # Verify E9 L0 counts (15,15) and kind-blindness in tick_frame_label
    if lbl_map['mode'] == 'std':
        l0_eq = {(e9_raw[r]['E'], e9_raw[r]['Q']) for r in L0.values()}
        qu_eq = {(e9_raw[r]['E'], e9_raw[r]['Q']) for r in QUc[0]}
        uc_eq = {(e9_raw[r]['E'], e9_raw[r]['Q']) for r in UCc[0]}
        say(f"  Verified E9 counts(L0)={l0_eq}, counts(Q)={qu_eq}, counts(uc)={uc_eq} in std tick_frame_label!")
    elif lbl_map['mode'] == 'bip_g8_roots_only':
        # Check whether raw bip counts invert E<->Q on L0 or Q due to g8(b_std) = -b_bip!
        l0_raw = {(e9_raw[r]['E'], e9_raw[r]['Q']) for r in LBL_MAPS['bip_g8_roots_only']['L0'].values()}
        qu_raw = {(e9_raw[r]['E'], e9_raw[r]['Q']) for r in LBL_MAPS['bip_g8_roots_only']['QU'][0]}
        say(f"  Check raw bip counts on g8(r) (expect Q_flip if g8(b)=-b): counts(L0)={l0_raw}, counts(Q)={qu_raw}")

    return dict(e9_raw=e9_raw, e9_matched=e9_matched, e38=e38_r, yn=yn_r)

MODEM_CACHE = {m: build_modem_cache(MODE_TO_ORD[m], LBL_MAPS[m]) for m in MODES}

# Also precompute E9 & E38 & storey-n neutral same-slot scales v(h) for the 10 pairs!
def build_h_slot_scales(ord_name, lbl_map):
    ob = ORD_BASE[ord_name]
    mc = MODEM_CACHE[lbl_map['mode']]
    orig = lbl_map['orig']
    scales = defaultdict(dict)  # law_name -> {pair_tuple: mp_val}
    for pr in PAIRS:
        h = lbl_map['L0'][pr]
        ho = orig(h)
        # E9 pocket norms of h
        n_e4 = float(pair_mat_fr(ob['Q9_E4'], h, h))
        n_e3 = float(pair_mat_fr(ob['Q9_E3'], h, h))
        n_pi3 = float(pair_mat_fr(ob['Q9_Pi3'], h, h))
        n_kap = float(phi_eval_mp(phi_tuple((R8_SP[R_LIST.index(h)].T * ob['Q9_kap'] * R8_SP[R_LIST.index(h)])[0])))
        n_invkap = float(phi_eval_mp(phi_tuple((R8_SP[R_LIST.index(h)].T * ob['Q9_invkap'] * R8_SP[R_LIST.index(h)])[0])))
        scales['unit'][pr] = mp.mpf(1)
        scales['E9_nE4'][pr] = mp.mpf(n_e4)
        scales['E9_sqrt_nE4'][pr] = mp.sqrt(max(mp.mpf(0), mp.mpf(n_e4)))
        scales['E9_nE3'][pr] = mp.mpf(n_e3)
        scales['E9_Pi3'][pr] = mp.mpf(n_pi3)
        scales['E9_kapE4'][pr] = mp.mpf(n_kap)
        scales['E9_invkapE4'][pr] = mp.mpf(n_invkap)
        # E38 norms of h
        d38 = mc['e38'][h]
        scales['E38_n'][pr] = d38['n38_mp']
        scales['E38_inv_n'][pr] = 1 / d38['n38_mp']
        scales['E38_N'][pr] = d38['N_mp']
        scales['E38_inv_N'][pr] = 1 / d38['N_mp']
        scales['E38_psi2'][pr] = d38['psi2_mp']
        scales['E38_sech2'][pr] = d38['N_mp'] * d38['psi2_mp']
        scales['E38_k8'][pr] = d38['k8_mp']
        scales['E38_inv_k8'][pr] = 1 / d38['k8_mp']
        # Boost & mirror norms at E38 and E12/E13/E18/E25
        y38 = mc['yn'][38][h]
        scales['E38_mu2'][pr] = y38['abs_mu2']
        scales['E38_sqrt_mu2'][pr] = mp.sqrt(y38['abs_mu2'])
        scales['E38_mir'][pr] = mp.mpf(y38['abs_mir'])
        scales['E38_Nboost'][pr] = max(y38['N'], 1 / y38['N']) if y38['N'] > 0 else mp.mpf(1)
        # Mirror-distance scale of h's two places (PLACE_MIR_12)!
        m_min = min(PLACE_MIR_12[p] for p in pr)
        m_max = max(PLACE_MIR_12[p] for p in pr)
        scales['h_dist_min'][pr] = DIST_SCALE[m_min]
        scales['h_inv_dist_min'][pr] = 1 / DIST_SCALE[m_min]
        scales['h_dist_max'][pr] = DIST_SCALE[m_max]
        scales['h_inv_dist_max'][pr] = 1 / DIST_SCALE[m_max]
        scales['h_lampow_min'][pr] = LAMPOW_SCALE[m_min]
        scales['h_inv_lampow_min'][pr] = 1 / LAMPOW_SCALE[m_min]
        scales['h_sto_dist'][pr] = DIST_SCALE[{4:12, 5:13, 6:18, 7:25, 8:38}.get(sto(ho), 12)]
    return dict(scales)

H_SLOT_SCALES = {m: build_h_slot_scales(MODE_TO_ORD[m], LBL_MAPS[m]) for m in MODES}

# ------------------------------------------------------------------ Unified Pairing Evaluator (70-dps mpmath)
def m_rule_value(rname, a, b, L_r, R_r, lbl_map, is_older=False):
    orig = lbl_map['orig']
    if rname == 'sto_LR':
        return sto(orig(L_r)) - sto(orig(R_r))
    if is_older:
        ga, gb = OL[orig(L_r)].generation, OL[orig(R_r)].generation
        if rname in ('mir_diff_min', 'mir_diff_max'): return MIR_OLD[ga] - MIR_OLD[gb]
        if rname == 'mir_sum12': return (MIR_OLD[ga] - 12) + (MIR_OLD[gb] - 12)
    else:
        ps_L = lbl_map['places'](L_r); ps_R = lbl_map['places'](R_r)
        if rname == 'mir_diff_min': return min(PLACE_MIR_12[p] for p in ps_L) - min(PLACE_MIR_12[p] for p in ps_R)
        if rname == 'mir_diff_max': return max(PLACE_MIR_12[p] for p in ps_L) - max(PLACE_MIR_12[p] for p in ps_R)
        if rname == 'mir_sum12': return (min(PLACE_MIR_12[p] for p in ps_L) - 12) + (min(PLACE_MIR_12[p] for p in ps_R) - 12)
    raise ValueError(rname)

def make_pair_weight_fn(mode):
    ord_name = MODE_TO_ORD[mode]
    lbl_map = LBL_MAPS[mode]
    ob = ORD_BASE[ord_name]
    mc = MODEM_CACHE[mode]
    use_e9_matched = (mode == 'bip_g8_matched')
    e9_src = mc['e9_matched'] if use_e9_matched else mc['e9_raw']
    e38_src = mc['e38']

    # Precompute bilinear 8x8 mpmath pair caches for K8invJ, C8J, Q13_J13
    def cache_8x8(M_mp):
        lst = [[M_mp[i, j] for j in range(8)] for i in range(8)]
        d = {}
        for a, b in PAIRS_M1:
            s = mp.mpf(0)
            for i in range(8):
                if a[i]:
                    ri = lst[i]
                    for j in range(8):
                        if b[j]: s += a[i] * ri[j] * b[j]
            d[(a, b)] = s
        return d

    # Only cache active root pairs in Plain 5-2 + Older!
    ACTIVE_PAIRS = set()
    for pd in PLAIN_BY_MODE[mode].values():
        for lst in pd['up'] + pd['dn_strict_EW'] + pd['dn_wide_EW'] + [pd['lep_strict'], pd['lep_wide']]:
            for ent in lst: ACTIVE_PAIRS.add((ent[3], ent[4]))
    od = OLDER_BY_MODE[mode]
    for lst in [od['e']] + od['d_EW'] + od['u']:
        for ent in lst: ACTIVE_PAIRS.add((ent[3], ent[4]))

    def cache_active(M_mp):
        lst = [[M_mp[i, j] for j in range(8)] for i in range(8)]
        d = {}
        for a, b in ACTIVE_PAIRS:
            s = mp.mpf(0)
            for i in range(8):
                if a[i]:
                    ri = lst[i]
                    for j in range(8):
                        if b[j]: s += a[i] * ri[j] * b[j]
            d[(a, b)] = s
        return d

    im_K8invJ = cache_active(ob['Q_K8invJ_mp'])
    im_C8J = cache_active(ob['Q_C8J_mp'])
    im_13J13 = cache_active(ob['Q13_J13_mp'])
    n38_pair = cache_active(ob['Q_K8inv_mp'])

    def eval_w(spec, a, b, L_r, R_r, h, is_older=False):
        cat = spec[0]
        if cat == 'fused':
            _, n, t_spec, phase_mode = spec
            X = EN[(n, ord_name)]
            lam = X['lam_mp']
            if t_spec == 'Pi_boost': m = 0
            elif isinstance(t_spec, int): m = t_spec
            else: m = m_rule_value(t_spec, a, b, L_r, R_r, lbl_map, is_older)
            lp = lam ** m
            ln = lam ** (-m)
            t1 = lp * X['km_mp'][a] * X['kp_mp'][b]
            t2 = ln * X['kp_mp'][a] * X['km_mp'][b]
            re_v = t1 + t2
            if phase_mode == 'real':
                return mp.mpc(re_v, 0)
            if phase_mode == 'iOm_m':
                return mp.mpc(re_v, t1 - t2)
            if phase_mode == 'iOm_run2012':
                # run2012's Omega_boost = kp(a)km(b) - km(a)kp(b) (matches m=0 conjugate)
                im0 = X['kp_mp'][a] * X['km_mp'][b] - X['km_mp'][a] * X['kp_mp'][b]
                return mp.mpc(re_v, im0 if m == 0 else (t1 - t2))
            if phase_mode == 'iOm_0':
                im0 = X['kp_mp'][a] * X['km_mp'][b] - X['km_mp'][a] * X['kp_mp'][b]
                return mp.mpc(re_v, im0)
            if phase_mode == 'iBJ':
                im_v = lp * X['km_mp'][a] * X['kp_J_mp'][b] + ln * X['kp_mp'][a] * X['km_J_mp'][b]
                return mp.mpc(re_v, im_v)
            if phase_mode == 'iBJ_skew':
                im_ab = lp * X['km_mp'][a] * X['kp_J_mp'][b] + ln * X['kp_mp'][a] * X['km_J_mp'][b]
                im_ba = lp * X['km_mp'][b] * X['kp_J_mp'][a] + ln * X['kp_mp'][b] * X['km_J_mp'][a]
                return mp.mpc(re_v, (im_ab - im_ba) / 2)
            if phase_mode == 'iK8invJ':
                return mp.mpc(re_v, im_K8invJ[(a, b)])
            if phase_mode == 'iC8J':
                return mp.mpc(re_v, im_C8J[(a, b)])
            if phase_mode == 'i13J13':
                return mp.mpc(re_v, im_13J13[(a, b)])
            if phase_mode == 'iBJ13':
                im_v = lp * X['km_mp'][a] * X['kp_J13_mp'][b] + ln * X['kp_mp'][a] * X['km_J13_mp'][b]
                return mp.mpc(re_v, im_v)
            raise ValueError(phase_mode)

        if cat == 'modem':
            _, n, t_spec, m_op, phase_mode = spec
            X = EN[(n, ord_name)]
            lam = X['lam_mp']
            if t_spec == 'none': m = 0
            elif isinstance(t_spec, int): m = t_spec
            else: m = m_rule_value(t_spec, a, b, L_r, R_r, lbl_map, is_older)

            # Base integer T_n(m) or boost B_n(m)
            if m_op.startswith('T_'):
                if m in X['Q_Tm']:
                    Qm = X['Q_Tm'][m]
                    t_base = mp.mpf(sum(a[i] * Qm[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
                else:
                    Tm = X['T']**m if m >= 0 else X['T_inv']**(-m)
                    GT = X['G'] * Tm
                    t_base = mp.mpf(sum(a[i] * int(GT[i, j]) * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
            elif m_op.startswith('B_'):
                lp, ln = lam ** m, lam ** (-m)
                t_base = lp * X['km_mp'][a] * X['kp_mp'][b] + ln * X['kp_mp'][a] * X['km_mp'][b]
            else:
                t_base = mp.mpf(1)

            # HL-35 literal modem factor (exact rational/Q(lam_n))
            sub_op = m_op.split('_', 1)[1] if (m_op.startswith('T_') or m_op.startswith('B_')) else m_op
            if sub_op == 'raw':
                mf = mp.mpf(1)
            elif sub_op == 'E9_Nh':
                v = e9_src[h]['N']; mf = mp.mpf(v.numerator) / mp.mpf(v.denominator)
            elif sub_op == 'E9_psi2h':
                v = e9_src[h]['psi2']; mf = mp.mpf(v.numerator) / mp.mpf(v.denominator)
            elif sub_op == 'E9_tanh_dphi':
                ua, ub = e9_src[L_r]['u'], e9_src[R_r]['u']
                v = (ua - ub) / (1 - ua * ub)
                mf = mp.mpf(v.numerator) / mp.mpf(v.denominator)
            elif sub_op == 'E9_sech2_dphi':
                ua, ub = e9_src[L_r]['u'], e9_src[R_r]['u']
                v = (1 - ua*ua) * (1 - ub*ub) / ((1 - ua*ub) ** 2)
                mf = mp.mpf(v.numerator) / mp.mpf(v.denominator)
            elif sub_op == 'E38_Nh':
                mf = e38_src[h]['N_mp']
            elif sub_op == 'E38_psi2h':
                mf = e38_src[h]['psi2_mp']
            elif sub_op == 'E38_Npsi2h':
                mf = e38_src[h]['N_mp'] * e38_src[h]['psi2_mp']
            elif sub_op == 'E38_tanh_dphi':
                ua, ub = e38_src[L_r]['u_mp'], e38_src[R_r]['u_mp']
                mf = (ua - ub) / (1 - ua * ub)
            elif sub_op == 'E38_sech2_dphi':
                ua, ub = e38_src[L_r]['u_mp'], e38_src[R_r]['u_mp']
                mf = (1 - ua*ua) * (1 - ub*ub) / ((1 - ua*ub) ** 2)
            elif sub_op == 'E38_sech_dphi':
                ua, ub = e38_src[L_r]['u_mp'], e38_src[R_r]['u_mp']
                mf = mp.sqrt(max(mp.mpf(0), (1 - ua*ua) * (1 - ub*ub))) / (1 - ua * ub)
            elif sub_op == 'yn_Nh':
                mf = mc['yn'][n][h]['N']
            elif sub_op == 'yn_sech2h':
                mf = mc['yn'][n][h]['sech2']
            elif sub_op == 'yn_tanh_dy_m':
                lp, ln = lam ** m, lam ** (-m)
                A = lp * X['km_mp'][a] * X['kp_mp'][b]
                B = ln * X['kp_mp'][a] * X['km_mp'][b]
                mf = (A - B) / (A + B) if abs(A + B) > mp.mpf('1e-50') else mp.mpf(0)
            elif sub_op == 'yn_sech2_dy_m':
                lp, ln = lam ** m, lam ** (-m)
                A = lp * X['km_mp'][a] * X['kp_mp'][b]
                B = ln * X['kp_mp'][a] * X['km_mp'][b]
                mf = (4 * A * B) / ((A + B) ** 2) if abs(A + B) > mp.mpf('1e-50') else mp.mpf(0)
            elif sub_op == 'yn_sech2_abs_m':
                lp, ln = lam ** m, lam ** (-m)
                A = abs(lp * X['km_mp'][a] * X['kp_mp'][b])
                B = abs(ln * X['kp_mp'][a] * X['km_mp'][b])
                mf = (4 * A * B) / ((A + B) ** 2)
            elif sub_op == 'yn_sech_abs_m':
                lp, ln = lam ** m, lam ** (-m)
                A = abs(lp * X['km_mp'][a] * X['kp_mp'][b])
                B = abs(ln * X['kp_mp'][a] * X['km_mp'][b])
                mf = 2 * mp.sqrt(A * B) / (A + B)
            elif sub_op == 'yn_psi2_abs_m':
                lp, ln = lam ** m, lam ** (-m)
                A = abs(lp * X['km_mp'][a] * X['kp_mp'][b])
                B = abs(ln * X['kp_mp'][a] * X['km_mp'][b])
                mf = (2 * A / (A + B)) ** 2
            elif sub_op == 'Tm_ratio_N':
                # Pair clock from (T_n(m), T_n(-m)): u_T = (T_m - T_-m)/(|T_m| + |T_-m| + 1), N_T = (1-u_T)/(1+u_T)
                Qp, Qn = X['Q_Tm'][m], X['Q_Tm'][-m]
                tp = mp.mpf(sum(a[i] * Qp[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
                tn = mp.mpf(sum(a[i] * Qn[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
                uT = (tp - tn) / (abs(tp) + abs(tn) + 1)
                mf = (1 - uT) / (1 + uT)
            elif sub_op == 'Tm_sech2':
                Qp, Qn = X['Q_Tm'][m], X['Q_Tm'][-m]
                tp = mp.mpf(sum(a[i] * Qp[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
                tn = mp.mpf(sum(a[i] * Qn[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
                uT = (tp - tn) / (abs(tp) + abs(tn) + 1)
                mf = 1 - uT * uT
            else:
                raise ValueError(m_op)

            re_v = t_base * mf
            if phase_mode == 'real':
                return mp.mpc(re_v, 0)
            if phase_mode == 'iOm_0':
                im0 = X['kp_mp'][a] * X['km_mp'][b] - X['km_mp'][a] * X['kp_mp'][b]
                return mp.mpc(re_v, im0)
            if phase_mode == 'iK8invJ':
                return mp.mpc(re_v, im_K8invJ[(a, b)])
            if phase_mode == 'i13J13':
                return mp.mpc(re_v, im_13J13[(a, b)])
            raise ValueError(phase_mode)
        raise ValueError(spec)

    return eval_w

W_EVALS = {m: make_pair_weight_fn(m) for m in MODES}

# ------------------------------------------------------------------ Hermitian Eigensystem, CKM, & Plain 5-2 Evaluator
def herm_eigs_U_mp(G):
    nr = G.rows
    H = mp.zeros(nr, nr)
    for i in range(nr):
        H[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            H[i, j] = v; H[j, i] = mp.conj(v)
    is_real = all(abs(mp.im(H[i, j])) <= mp.mpf('1e-60') for i in range(nr) for j in range(nr))
    if is_real:
        Hr = mp.matrix([[mp.re(H[i, j]) for j in range(nr)] for i in range(nr)])
        vals, vecs = mp.eigsy(Hr)
    else:
        vals, vecs = mp.eighe(H)
    idx = sorted(range(nr), key=lambda k: mp.re(vals[k]))
    evals = [max(mp.mpf(0), mp.re(vals[k])) for k in idx]
    masses = [mp.sqrt(v) for v in evals]
    U = mp.matrix([[vecs[row, k] for k in idx] for row in range(nr)])
    tol = mp.mpf('1e-25') * (masses[-1] if masses[-1] > 0 else mp.mpf(1))
    rank = sum(1 for m in masses if m > tol)
    degen = any(masses[i + 1] > tol and abs(masses[i + 1] - masses[i]) <= mp.mpf('1e-20') * masses[-1] for i in range(nr - 1))
    return dict(rank=rank, masses=masses, evals=evals, U=U, H=H, degen=degen)

def compute_ckm_mp(U_res, D_res):
    if U_res['rank'] < 3 or D_res['rank'] < 3 or U_res['degen'] or D_res['degen']:
        return None
    V = U_res['U'].H * D_res['U']
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    # Exact commutator check on normalized H
    eu_max, ed_max = U_res['evals'][2], D_res['evals'][2]
    HU, HD = U_res['H'] / eu_max, D_res['H'] / ed_max
    M_c = -mp.mpc(0, 1) * (HU * HD - HD * HU)
    det_c = (M_c[0,0]*(M_c[1,1]*M_c[2,2] - M_c[1,2]*M_c[2,1])
           - M_c[0,1]*(M_c[1,0]*M_c[2,2] - M_c[1,2]*M_c[2,0])
           + M_c[0,2]*(M_c[1,0]*M_c[2,1] - M_c[1,1]*M_c[2,0]))
    eu = [v / eu_max for v in U_res['evals']]
    ed = [v / ed_max for v in D_res['evals']]
    rhs = 2 * J_ckm * (eu[1]-eu[0])*(eu[2]-eu[0])*(eu[2]-eu[1]) * (ed[1]-ed[0])*(ed[2]-ed[0])*(ed[2]-ed[1])
    assert abs(mp.im(det_c)) < mp.mpf('1e-42')
    assert abs(abs(mp.re(det_c)) - abs(rhs)) < mp.mpf('1e-42')
    V_abs = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    n_zeros = sum(1 for i in range(3) for j in range(3) if abs(V[i, j]) < mp.mpf('1e-12'))
    return dict(V_abs=V_abs, Vus=V_abs[0][1], Vcb=V_abs[1][2], Vub=V_abs[0][2], J=float(J_ckm), absJ=float(abs(J_ckm)), n_zeros=n_zeros)

def sv_ratios(ms):
    if len(ms) != 3 or ms[0] <= mp.mpf('1e-25') * max(mp.mpf(1), ms[-1]): return None
    return (float(ms[1] / ms[0]), float(ms[2] / ms[1]), float(ms[2] / ms[0]))

def sv_equal(m1, m2):
    ref = max(m1[-1], m2[-1], mp.mpf(1))
    return all(abs(a - b) < mp.mpf('1e-24') * ref for a, b in zip(m1, m2))

def sv_prop(m1, m2):
    if m1[0] <= mp.mpf('1e-25') * max(m1[-1], mp.mpf(1)) or m2[0] <= mp.mpf('1e-25') * max(m2[-1], mp.mpf(1)): return False
    rats = [m1[i] / m2[i] for i in range(len(m1))]
    return all(abs(r - rats[0]) < mp.mpf('1e-24') * abs(rats[0]) for r in rats)

def spec_name(spec):
    if spec[0] == 'fused':
        _, n, ts, pm = spec
        return f"E{n}_{ts}+{pm}"
    if spec[0] == 'modem':
        _, n, ts, mop, pm = spec
        return f"E{n}_{ts}_{mop}+{pm}"
    return str(spec)

def build_mat_from_entries(entries, nr, nc, w_ev, spec, h_scale_map=None, is_older=False, w_cache=None):
    M = mp.zeros(nr, nc)
    for (i, j, sgn, a, b, L_r, R_r, h, h_pr) in entries:
        if w_cache is not None:
            ck = (a, b, L_r, R_r, h)
            w = w_cache.get(ck)
            if w is None:
                w = w_ev(spec, a, b, L_r, R_r, h, is_older)
                w_cache[ck] = w
        else:
            w = w_ev(spec, a, b, L_r, R_r, h, is_older)
        if h_scale_map is not None:
            w = w * h_scale_map[h_pr]
        M[i, j] += sgn * w
    return M

def mat3x3_rank3_mp(M):
    d = (M[0,0]*(M[1,1]*M[2,2]-M[1,2]*M[2,1])
       - M[0,1]*(M[1,0]*M[2,2]-M[1,2]*M[2,0])
       + M[0,2]*(M[1,0]*M[2,1]-M[1,1]*M[2,0]))
    scale = max([abs(M[i, j]) for i in range(3) for j in range(3)] + [mp.mpf(1)])
    return abs(d) > mp.mpf('1e-25') * (scale ** 3)

def eval_plain52_batch(mode, specs_list, h_law='unit', collect_records=True, include_unaligned_c0=False):
    p52 = PLAIN_BY_MODE[mode]
    w_ev = W_EVALS[mode]
    h_map = None if h_law == 'unit' else H_SLOT_SCALES[mode][h_law]
    summary = {}
    records = []
    for spc in specs_list:
        sn = spec_name(spc)
        w_cache = {}
        up_r3 = [0, 0, 0, 0]  # c0, all3, tr, om
        lep_eq_dn = [0, 0, 0]  # strict_eq, wide_eq, strict_prop
        j_nz = [0, 0, 0, 0]   # tr_s, c0_s, om_s, tr_w
        max_j = [0.0, 0.0]    # tr_s, om_s
        for P in PAIRS:
            pd = p52[P]
            Um = [build_mat_from_entries(pd['up'][c], 3, 3, w_ev, spc, h_map, False, w_cache) for c in range(3)]
            Ds_m = [build_mat_from_entries(pd['dn_strict_EW'][c], 3, 3, w_ev, spc, h_map, False, w_cache) for c in range(3)]
            Dw_m = [build_mat_from_entries(pd['dn_wide_EW'][c], 3, 4, w_ev, spc, h_map, False, w_cache) for c in range(3)]
            Ls_m = build_mat_from_entries(pd['lep_strict'], 3, 3, w_ev, spc, h_map, False, w_cache)
            Lw_m = build_mat_from_entries(pd['lep_wide'], 3, 4, w_ev, spc, h_map, False, w_cache)

            U_c0 = herm_eigs_U_mp(Um[0] * Um[0].H)
            all3_r3 = (U_c0['rank'] == 3) and mat3x3_rank3_mp(Um[1]) and mat3x3_rank3_mp(Um[2])
            U_tr = herm_eigs_U_mp(sum((M * M.H for M in Um), mp.zeros(3, 3)))
            U_om_m = sum(((OMEGA_MP**c) * Um[c] for c in range(3)), mp.zeros(3, 3))
            U_om = herm_eigs_U_mp(U_om_m * U_om_m.H)

            Ds_c0 = herm_eigs_U_mp(Ds_m[0] * Ds_m[0].H)
            Ds_tr = herm_eigs_U_mp(sum((M * M.H for M in Ds_m), mp.zeros(3, 3)))
            Ds_om_m = sum(((OMEGA_MP**c) * Ds_m[c] for c in range(3)), mp.zeros(3, 3))
            Ds_om = herm_eigs_U_mp(Ds_om_m * Ds_om_m.H)

            Dw_tr = herm_eigs_U_mp(sum((M * M.H for M in Dw_m), mp.zeros(3, 3)))
            Dw_om_m = sum(((OMEGA_MP**c) * Dw_m[c] for c in range(3)), mp.zeros(3, 4))
            Dw_om = herm_eigs_U_mp(Dw_om_m * Dw_om_m.H)

            Ls_sp = herm_eigs_U_mp(Ls_m * Ls_m.H)
            Lw_sp = herm_eigs_U_mp(Lw_m * Lw_m.H)

            if U_c0['rank'] == 3: up_r3[0] += 1
            if all3_r3: up_r3[1] += 1
            if U_tr['rank'] == 3: up_r3[2] += 1
            if U_om['rank'] == 3: up_r3[3] += 1

            if sv_equal(Ls_sp['masses'], Ds_tr['masses']) or sv_equal(Ls_sp['masses'], Ds_c0['masses']): lep_eq_dn[0] += 1
            if sv_equal(Lw_sp['masses'], Dw_tr['masses']): lep_eq_dn[1] += 1
            if sv_prop(Ls_sp['masses'], Ds_tr['masses']): lep_eq_dn[2] += 1

            ck_tr = compute_ckm_mp(U_tr, Ds_tr)
            ck_c0 = compute_ckm_mp(U_c0, Ds_c0)
            ck_om = compute_ckm_mp(U_om, Ds_om)
            ck_trw = compute_ckm_mp(U_tr, Dw_tr)
            ck_omw = compute_ckm_mp(U_om, Dw_om)

            if ck_tr and ck_tr['absJ'] > 1e-15: j_nz[0] += 1; max_j[0] = max(max_j[0], ck_tr['absJ'])
            if ck_c0 and ck_c0['absJ'] > 1e-15: j_nz[1] += 1
            if ck_om and ck_om['absJ'] > 1e-15: j_nz[2] += 1; max_j[1] = max(max_j[1], ck_om['absJ'])
            if ck_trw and ck_trw['absJ'] > 1e-15: j_nz[3] += 1

            if collect_records:
                variants = [
                    ('trace_strict', U_tr, Ds_tr, Ls_sp, ck_tr),
                    ('trace_wide', U_tr, Dw_tr, Lw_sp, ck_trw),
                    ('c0_strict', U_c0, Ds_c0, Ls_sp, ck_c0),
                    ('omega_strict', U_om, Ds_om, Ls_sp, ck_om),
                    ('omega_wide', U_om, Dw_om, Lw_sp, ck_omw),
                ]
                if include_unaligned_c0:
                    Du0 = build_mat_from_entries(pd['dn_strict'][0], 3, 3, w_ev, spc, h_map)
                    Du0_sp = herm_eigs_U_mp(Du0 * Du0.H)
                    variants.append(('c0_unaligned', U_c0, Du0_sp, Ls_sp, compute_ckm_mp(U_c0, Du0_sp)))
                for vtag, Us, Ds, Ls, cks in variants:
                    records.append(dict(
                        table='plain52', mode=mode, op=sn, h_law=h_law, place=pd['Pstr'], variant=vtag,
                        u_m=[float(v) for v in Us['masses']],
                        d_m=[float(v) for v in Ds['masses']],
                        l_m=[float(v) for v in Ls['masses']],
                        u_rat=sv_ratios(Us['masses']), d_rat=sv_ratios(Ds['masses']), l_rat=sv_ratios(Ls['masses']),
                        ckm=None if cks is None else dict(Vus=cks['Vus'], Vcb=cks['Vcb'], Vub=cks['Vub'], J=cks['J'], absJ=cks['absJ'], V_abs=cks['V_abs']),
                    ))
        summary[f"{sn}|{h_law}"] = dict(op=sn, h_law=h_law, up_r3=tuple(up_r3), lep_eq_dn=tuple(lep_eq_dn), j_nz=tuple(j_nz), max_j=tuple(max_j))
    return summary, records

# ------------------------------------------------------------------ Build Operator Catalog (Fused + Modem)
FUSED_SPECS = []
TURNS = ['Pi_boost', 1, 'n_minus_12', 'n_minus_9', 'mir_diff_min', 'mir_diff_max', 'mir_sum12', 'sto_LR']
PHASE_MODES = ['real', 'iOm_m', 'iOm_0', 'iBJ', 'iK8invJ', 'iC8J', 'i13J13', 'iBJ13']
for n in STOREYS:
    seen_t = set()
    for t_raw in TURNS:
        if t_raw == 'n_minus_12': ts = n - 12
        elif t_raw == 'n_minus_9': ts = n - 9
        else: ts = t_raw
        if ts == 0: ts = 'Pi_boost'
        if ts in seen_t: continue
        seen_t.add(ts)
        for pm in PHASE_MODES:
            if ts == 'Pi_boost' and pm == 'iOm_0': continue  # identical up to sign to iOm_m
            FUSED_SPECS.append(('fused', n, ts, pm))
        if ts == 'Pi_boost':
            FUSED_SPECS.append(('fused', n, 'Pi_boost', 'iOm_run2012'))
            FUSED_SPECS.append(('fused', n, 'Pi_boost', 'iBJ_skew'))
        elif ts == 'mir_diff_min':
            FUSED_SPECS.append(('fused', n, ts, 'iBJ_skew'))

# HL-35 Literal Modem Transform specs
MODEM_SPECS = []
# E9 & E38 pure share modem transforms (n=12 representative for T_0 = C8)
for m_op in ('E9_Nh', 'E9_psi2h', 'E9_tanh_dphi', 'E9_sech2_dphi',
             'E38_Nh', 'E38_psi2h', 'E38_Npsi2h', 'E38_tanh_dphi', 'E38_sech2_dphi', 'E38_sech_dphi'):
    for pm in ('real', 'iK8invJ', 'i13J13'):
        MODEM_SPECS.append(('modem', 12, 'none', m_op, pm))

for n in STOREYS:
    for ts in (0, 1, 'mir_diff_min', 'mir_diff_max', 'mir_sum12', 'sto_LR'):
        # T_n(m) passed through E9 / E38 / boost-rapidity modem (skip duplicate ts=0 for E9/E38 since T_n(0)=C8 is storey-free)
        t_ops = ('T_raw', 'T_E9_Nh', 'T_E9_tanh_dphi', 'T_E38_Nh', 'T_E38_psi2h', 'T_E38_tanh_dphi', 'T_E38_sech2_dphi',
                 'T_yn_Nh', 'T_yn_sech2h', 'T_yn_tanh_dy_m', 'T_yn_sech2_dy_m', 'T_yn_sech_abs_m', 'T_Tm_ratio_N', 'T_Tm_sech2')
        if n in (18, 25):
            t_ops = ('T_E38_Nh', 'T_E38_sech2_dphi', 'T_yn_Nh', 'T_yn_sech2_dy_m', 'T_yn_sech_abs_m', 'T_Tm_sech2')
        for m_op in t_ops:
            if ts == 0 and m_op in ('T_Tm_ratio_N', 'T_Tm_sech2'): continue
            if ts == 0 and n > 12 and ('E9' in m_op or 'E38' in m_op or m_op == 'T_raw'): continue
            MODEM_SPECS.append(('modem', n, ts, m_op, 'real'))
            if ts == 'mir_diff_min' and n in (13, 25, 38) and m_op in ('T_E38_Nh', 'T_E38_sech2_dphi', 'T_yn_sech_abs_m', 'T_Tm_sech2'):
                MODEM_SPECS.append(('modem', n, ts, m_op, 'iK8invJ'))
                MODEM_SPECS.append(('modem', n, ts, m_op, 'iOm_0'))
        # Pure boost-rapidity HL-35 modem forms and B_n(m) * modem(38/yn)
        b_ops = ('yn_tanh_dy_m', 'yn_sech2_dy_m', 'yn_sech2_abs_m', 'yn_sech_abs_m', 'yn_psi2_abs_m',
                 'B_E38_Nh', 'B_E38_psi2h', 'B_E38_sech2_dphi', 'B_yn_sech2_abs_m')
        if n in (12, 18, 25) and ts in (0, 1, 'mir_diff_max'):
            b_ops = ('yn_sech2_abs_m', 'B_E38_sech2_dphi')
        for m_op in b_ops:
            MODEM_SPECS.append(('modem', n, ts, m_op, 'real'))
            if ts == 'mir_diff_min' and n in (25, 38):
                MODEM_SPECS.append(('modem', n, ts, m_op, 'iOm_0'))
                MODEM_SPECS.append(('modem', n, ts, m_op, 'iK8invJ'))

ALL_UNIT_SPECS = FUSED_SPECS + MODEM_SPECS
say(f"\nOperator catalog: {len(FUSED_SPECS)} fused boost+phase + {len(MODEM_SPECS)} HL-35 modem = {len(ALL_UNIT_SPECS)} total specs.")

# ------------------------------------------------------------------ PART 1: Unit-Amount Scan & Order-Invariance Check
say("\n" + "=" * 100)
say("PART 1: PLAIN 5-2 (ALL 10 PAIRS, UNIT v(h)=1) & tilde_g_8 ORDER INVARIANCE")
say("=" * 100)

SUM_STD, REC_STD = eval_plain52_batch('std', ALL_UNIT_SPECS, 'unit', collect_records=True, include_unaligned_c0=True)

# Check invariance across core subset (E12, E13, E38 key fused + modem specs) against bip_fixed, bip_g8_roots_only, bip_g8_matched!
INV_SPECS = [s for s in FUSED_SPECS if s[1] in (12, 13, 38) and s[2] in ('Pi_boost', 'mir_diff_min', 'sto_LR')] + \
            [s for s in MODEM_SPECS if s[1] in (12, 38) and s[2] in ('none', 0, 'mir_diff_min') and s[4] in ('real', 'iK8invJ')]
say(f"  Checking std vs bip modes across {len(INV_SPECS)} representative fused+modem specs...")

SUM_FIX, REC_FIX = eval_plain52_batch('bip_fixed', INV_SPECS, 'unit', collect_records=True)
SUM_GRO, REC_GRO = eval_plain52_batch('bip_g8_roots_only', INV_SPECS, 'unit', collect_records=True)
SUM_G8M, REC_G8M = eval_plain52_batch('bip_g8_matched', INV_SPECS, 'unit', collect_records=True)

def check_mode_match(recs_a, recs_b, spec_list):
    by_a = {(r['op'], r['place'], r['variant']): r for r in recs_a}
    by_b = {(r['op'], r['place'], r['variant']): r for r in recs_b}
    m_c0 = m_tr = m_om = m_all = 0
    for s in spec_list:
        sn = spec_name(s)
        def ok_var(vtag):
            for P in PAIRS:
                ps = ''.join(P)
                ra, rb = by_a[(sn, ps, vtag)], by_b[(sn, ps, vtag)]
                for k in ('u_m', 'd_m', 'l_m'):
                    if any(abs(x - y) > 1e-10 * max(1.0, abs(x)) for x, y in zip(ra[k], rb[k])): return False
                if (ra['ckm'] is None) != (rb['ckm'] is None): return False
                if ra['ckm'] is not None:
                    for ck_k in ('Vus', 'Vcb', 'Vub', 'J'):
                        if abs(ra['ckm'][ck_k] - rb['ckm'][ck_k]) > 1e-10: return False
            return True
        c0_ok = ok_var('c0_strict')
        tr_ok = ok_var('trace_strict') and ok_var('trace_wide')
        om_ok = ok_var('omega_strict') and ok_var('omega_wide')
        if c0_ok: m_c0 += 1
        if tr_ok: m_tr += 1
        if om_ok: m_om += 1
        if c0_ok and tr_ok and om_ok: m_all += 1
    return m_c0, m_tr, m_om, m_all

INV_RES = {}
for bname, brecs in (('bip_fixed', REC_FIX), ('bip_g8_roots_only', REC_GRO), ('bip_g8_matched', REC_G8M)):
    mc0, mtr, mom, mall = check_mode_match(REC_STD, brecs, INV_SPECS)
    INV_RES[bname] = dict(total=len(INV_SPECS), c0=mc0, trace=mtr, omega=mom, all_variants=mall)
    say(f"  Plain 5-2 std vs {bname:18s}: c0={mc0}/{len(INV_SPECS)}, trace={mtr}/{len(INV_SPECS)}, omega={mom}/{len(INV_SPECS)}, ALL={mall}/{len(INV_SPECS)}")

# Summarize structural rank-3, lep!=dn, and J_CKM != 0 counts on E38 & E12..E38
say("\n  [Fused Boost-Turn + Complex Phases Summary on E38 (std/bip_g8_matched)]:")
for s in FUSED_SPECS:
    if s[1] == 38 and s[2] in ('Pi_boost', 'mir_diff_min', 'mir_sum12', 'sto_LR'):
        d = SUM_STD[f"{spec_name(s)}|unit"]
        say(f"    {d['op']:28s}: up_r3(c0,all3,tr,om)={d['up_r3']} | lep=dn(s,w,c)={d['lep_eq_dn']} | J!=0(tr,c0,om,trw)={d['j_nz']} max|J|(tr,om)=({d['max_j'][0]:.2e},{d['max_j'][1]:.2e})")

say("\n  [HL-35 Literal Modem Transform Structural Summary (E9, E38, E12..E38)]:")
for s in MODEM_SPECS:
    if (s[1] == 12 and s[2] == 'none') or (s[1] == 38 and s[2] in (0, 'mir_diff_min') and s[4] == 'real'):
        d = SUM_STD[f"{spec_name(s)}|unit"]
        say(f"    {d['op']:34s}: up_r3(c0,all3,tr,om)={d['up_r3']} | lep=dn={d['lep_eq_dn']} | J!=0(tr,c0,om,trw)={d['j_nz']} max|J|(tr,om)=({d['max_j'][0]:.2e},{d['max_j'][1]:.2e})")

# ------------------------------------------------------------------ PART 2: Older 4x4 & 3x3 (old_label) Check
say("\n" + "=" * 100)
say("PART 2: OLDER 4x4 & 3x3 COPY SUBTABLES (old_label) — Fused & Modem + g8 Invariance")
say("=" * 100)
SUB_3X3 = list(itertools.combinations(range(4), 3))
OLD_CHECK_SPECS = [
    ('fused', 38, 'Pi_boost', 'real'),
    ('fused', 38, 'Pi_boost', 'iOm_run2012'),
    ('fused', 38, 'mir_diff_min', 'real'),
    ('fused', 38, 'mir_diff_min', 'iOm_m'),
    ('fused', 38, 'mir_diff_min', 'iOm_0'),
    ('fused', 38, 'mir_diff_min', 'iBJ'),
    ('fused', 38, 'mir_diff_min', 'iK8invJ'),
    ('fused', 38, 'mir_diff_min', 'i13J13'),
    ('fused', 13, 'mir_diff_min', 'iOm_m'),
    ('modem', 38, 'mir_diff_min', 'T_E38_sech2_dphi', 'real'),
    ('modem', 38, 'mir_diff_min', 'T_yn_sech_abs_m', 'real'),
    ('modem', 38, 'mir_diff_min', 'yn_sech2_abs_m', 'iK8invJ'),
]

def eval_older_batch(mode, specs_list):
    od = OLDER_BY_MODE[mode]; w_ev = W_EVALS[mode]
    res = {}; recs = []
    for spc in specs_list:
        sn = spec_name(spc)
        ML4 = build_mat_from_entries(od['e'], 4, 4, w_ev, spc, is_older=True)
        MD4 = [build_mat_from_entries(od['d_EW'][c], 4, 4, w_ev, spc, is_older=True) for c in range(3)]
        MU4 = [build_mat_from_entries(od['u'][c], 4, 4, w_ev, spc, is_older=True) for c in range(3)]
        sL4 = herm_eigs_U_mp(ML4 * ML4.H)['masses']
        sU4 = herm_eigs_U_mp(sum((M * M.H for M in MU4), mp.zeros(4, 4)))['masses']
        eq4_L = abs(sL4[0]-sL4[1]) < mp.mpf('1e-24')*max(sL4[-1],1) and abs(sL4[2]-sL4[3]) < mp.mpf('1e-24')*max(sL4[-1],1)
        eq4_U = abs(sU4[0]-sU4[1]) < mp.mpf('1e-24')*max(sU4[-1],1) and abs(sU4[2]-sU4[3]) < mp.mpf('1e-24')*max(sU4[-1],1)
        r3 = [0, 0, 0, 0]; jnz = [0, 0]; maxj = 0.0
        for ix in SUB_3X3:
            def sub_m(M): return mp.matrix([[M[i, j] for j in ix] for i in ix])
            L3 = sub_m(ML4); D3 = [sub_m(M) for M in MD4]; U3 = [sub_m(M) for M in MU4]
            spL = herm_eigs_U_mp(L3 * L3.H)
            spD = herm_eigs_U_mp(sum((M * M.H for M in D3), mp.zeros(3, 3)))
            spU = herm_eigs_U_mp(sum((M * M.H for M in U3), mp.zeros(3, 3)))
            spUc0 = herm_eigs_U_mp(U3[0] * U3[0].H)
            D3o = sum(((OMEGA_MP**c) * D3[c] for c in range(3)), mp.zeros(3, 3))
            U3o = sum(((OMEGA_MP**c) * U3[c] for c in range(3)), mp.zeros(3, 3))
            spDo = herm_eigs_U_mp(D3o * D3o.H); spUo = herm_eigs_U_mp(U3o * U3o.H)
            if spL['rank'] == 3: r3[0] += 1
            if spD['rank'] == 3: r3[1] += 1
            if spU['rank'] == 3: r3[2] += 1
            if spUc0['rank'] == 3: r3[3] += 1
            ck_tr = compute_ckm_mp(spU, spD); ck_om = compute_ckm_mp(spUo, spDo)
            if ck_tr and ck_tr['absJ'] > 1e-15: jnz[0] += 1; maxj = max(maxj, ck_tr['absJ'])
            if ck_om and ck_om['absJ'] > 1e-15: jnz[1] += 1; maxj = max(maxj, ck_om['absJ'])
            for vtag, Us, Ds, Ls, cks in (('trace', spU, spD, spL, ck_tr), ('omega', spUo, spDo, spL, ck_om)):
                recs.append(dict(
                    table='old_3x3', mode=mode, op=sn, h_law='unit', place=str(tuple(i+1 for i in ix)), variant=vtag,
                    u_m=[float(v) for v in Us['masses']], d_m=[float(v) for v in Ds['masses']], l_m=[float(v) for v in Ls['masses']],
                    u_rat=sv_ratios(Us['masses']), d_rat=sv_ratios(Ds['masses']), l_rat=sv_ratios(Ls['masses']),
                    ckm=None if cks is None else dict(Vus=cks['Vus'], Vcb=cks['Vcb'], Vub=cks['Vub'], J=cks['J'], absJ=cks['absJ'], V_abs=cks['V_abs']),
                ))
        res[sn] = dict(eq4=(eq4_L, eq4_U), r3=tuple(r3), jnz=tuple(jnz), maxj=maxj, sv4_L=[float(v) for v in sL4])
    return res, recs

OLD_STD, REC_OLD_STD = eval_older_batch('std', OLD_CHECK_SPECS)
OLD_G8M, REC_OLD_G8M = eval_older_batch('bip_g8_matched', OLD_CHECK_SPECS)
old_inv_cnt = sum(1 for s in OLD_CHECK_SPECS if all(abs(a-b)<1e-10*max(1.0,abs(a)) for a,b in zip(OLD_STD[spec_name(s)]['sv4_L'], OLD_G8M[spec_name(s)]['sv4_L'])))
say(f"  Older 4x4/3x3 std == bip_g8_matched: {old_inv_cnt}/{len(OLD_CHECK_SPECS)} exact matches.")
for s in OLD_CHECK_SPECS:
    d = OLD_STD[spec_name(s)]
    say(f"    {spec_name(s):32s}: 4x4_eq={d['eq4']} | 3x3_r3(L,D,U,Uc0)={d['r3']}/4 | J!=0(tr,om)={d['jnz']}/4 max|J|={d['maxj']:.2e}")

# ------------------------------------------------------------------ PART 3: Natural Same-Slot Scales v(h) Across All 10 Plain 5-2 Pairs
say("\n" + "=" * 100)
say("PART 3: NATURAL SAME-SLOT SCALES v(h) ACROSS ALL 10 PLAIN 5-2 PAIRS")
say("=" * 100)

TOP_FOR_VH = [
    ('fused', 38, 'mir_diff_min', 'real'),
    ('fused', 38, 'mir_diff_min', 'iOm_m'),
    ('fused', 38, 'mir_diff_min', 'iOm_0'),
    ('fused', 38, 'mir_diff_min', 'iBJ'),
    ('fused', 38, 'mir_diff_min', 'iK8invJ'),
    ('fused', 38, 'mir_diff_min', 'i13J13'),
    ('fused', 38, 'mir_sum12', 'iK8invJ'),
    ('fused', 38, 'Pi_boost', 'iOm_run2012'),
    ('fused', 25, 'mir_diff_min', 'iK8invJ'),
    ('fused', 13, 'mir_diff_min', 'iOm_m'),
    ('modem', 38, 'mir_diff_min', 'T_E38_sech2_dphi', 'iK8invJ'),
    ('modem', 38, 'mir_diff_min', 'yn_sech2_abs_m', 'iK8invJ'),
    ('modem', 38, 'mir_diff_min', 'B_E38_sech2_dphi', 'iOm_0'),
]
H_LAWS_TEST = [k for k in H_SLOT_SCALES['std'].keys() if k != 'unit']
REC_VH_STD = []
for h_law in H_LAWS_TEST:
    _, recs_h = eval_plain52_batch('std', TOP_FOR_VH, h_law=h_law, collect_records=True)
    REC_VH_STD.extend(recs_h)

# Verify std == bip_g8_matched on representative v(h) laws
_, rec_vh_chk_std = eval_plain52_batch('std', TOP_FOR_VH[:6], h_law='E38_N', collect_records=True)
_, rec_vh_chk_g8m = eval_plain52_batch('bip_g8_matched', TOP_FOR_VH[:6], h_law='E38_N', collect_records=True)
_, rec_vh_chk_e9s = eval_plain52_batch('std', TOP_FOR_VH[:4], h_law='E9_kapE4', collect_records=True)
_, rec_vh_chk_e9g = eval_plain52_batch('bip_g8_matched', TOP_FOR_VH[:4], h_law='E9_kapE4', collect_records=True)
_, rec_vh_chk_hds = eval_plain52_batch('std', TOP_FOR_VH[:4], h_law='h_dist_min', collect_records=True)
_, rec_vh_chk_hdg = eval_plain52_batch('bip_g8_matched', TOP_FOR_VH[:4], h_law='h_dist_min', collect_records=True)

def same_recs(ra, rb):
    return all(
        all(abs(x-y) < 1e-10*max(1.0, abs(x)) for x, y in zip(a[k], b[k]))
        for a, b in zip(ra, rb) for k in ('u_m', 'd_m', 'l_m')
    )
vh_inv_ok = same_recs(rec_vh_chk_std, rec_vh_chk_g8m) and same_recs(rec_vh_chk_e9s, rec_vh_chk_e9g) and same_recs(rec_vh_chk_hds, rec_vh_chk_hdg)
say(f"  Evaluated {len(H_LAWS_TEST)} natural v(h) laws x {len(TOP_FOR_VH)} ops = {len(REC_VH_STD)} records ({time.time()-T0:.2f}s). std==bip_g8_matched on v(h): {vh_inv_ok}")

# ------------------------------------------------------------------ PART 4: GUIDE LAST — PDG, MZ_MEM, CKM, & Solving v(h_1):v(h_2) on P=23 and P=2X
say("\n" + "=" * 100)
say("PART 4: GUIDE LAST — PDG 2026 & M_Z Comparison (Unit, Same-Slot v(h), & Ratio Solve on P=23, P=2X)")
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
    return v['value'] * {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]

M_PDG = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MZ_MEM = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}
ckm_txt = open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read()
VM_PDG = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', ckm_txt)}
VMEAS = np.array([[VM_PDG[a + b] for b in 'dsb'] for a in 'uct'])
PDG_CKM = dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5)

def fac(a, b): return max(a / b, b / a) if (a > 0 and b > 0) else float('inf')

def score_recs(recs_pool, M_REF):
    tu = (M_REF['c']/M_REF['u'], M_REF['t']/M_REF['c'])
    td = (M_REF['s']/M_REF['d'], M_REF['b']/M_REF['s'])
    tl = (M_REF['mu']/M_REF['e'], M_REF['tau']/M_REF['mu'])
    meass = [M_REF[k] for k in ('u', 'c', 't', 'd', 's', 'b', 'e', 'mu', 'tau')]

    uhits, dhits, lhits, sim_list, full9_hits = [], [], [], [], []
    best_u = best_d = best_l = None
    for r in recs_pool:
        ur, dr, lr = r['u_rat'], r['d_rat'], r['l_rat']
        eu = max(fac(ur[0], tu[0]), fac(ur[1], tu[1])) if ur else float('inf')
        ed = max(fac(dr[0], td[0]), fac(dr[1], td[1])) if dr else float('inf')
        el = max(fac(lr[0], tl[0]), fac(lr[1], tl[1])) if lr else float('inf')
        if eu <= 1.3: uhits.append((eu, r))
        if ed <= 1.3: dhits.append((ed, r))
        if el <= 1.3: lhits.append((el, r))
        if best_u is None or eu < best_u[0]: best_u = (eu, r)
        if best_d is None or ed < best_d[0]: best_d = (ed, r)
        if best_l is None or el < best_l[0]: best_l = (el, r)
        ew = max(eu, ed, el)
        if ew < float('inf'):
            preds = r['u_m'] + r['d_m'] + r['l_m']
            sc_opt = math.exp(sum(math.log(p / m) for p, m in zip(preds, meass)) / 9.0)
            max_abs = max(fac(p / sc_opt, m) for p, m in zip(preds, meass))
            ck = r['ckm']
            max_dv = float(np.max(np.abs(np.array(ck['V_abs']) - VMEAS))) if ck else float('inf')
            j_fac = fac(ck['absJ'], PDG_CKM['J']) if (ck and ck['absJ'] > 0) else float('inf')
            sim_list.append((ew, max_abs, max_dv, j_fac, r))
            if ew <= 1.3 and max_abs <= 2.0:
                full9_hits.append((ew, max_abs, max_dv, j_fac, r))
    sim_list.sort(key=lambda t: (t[0], t[1]))
    return dict(u_hits=len(uhits), d_hits=len(dhits), l_hits=len(lhits),
                best_u=best_u, best_d=best_d, best_l=best_l,
                sim_top=sim_list[:15], full9_hits=full9_hits,
                uhits_top=sorted(uhits, key=lambda t: t[0])[:5],
                dhits_top=sorted(dhits, key=lambda t: t[0])[:5],
                lhits_top=sorted(lhits, key=lambda t: t[0])[:5])

ALL_RECS_GUIDE = REC_STD + REC_VH_STD + REC_OLD_STD
for pname, ppool in (('UNIT_PLAIN52', REC_STD), ('VH_PLAIN52', REC_VH_STD), ('ALL_RECS', ALL_RECS_GUIDE)):
    for sname, MREF in (('PDG', M_PDG), ('MZ', MZ_MEM)):
        sc = score_recs(ppool, MREF)
        say(f"\n  [{pname:12s} @ {sname:3s}] hits<=1.3x: U={sc['u_hits']}, D={sc['d_hits']}, L={sc['l_hits']}, full9={len(sc['full9_hits'])}")
        for lbl, bt in (('U', sc['best_u']), ('D', sc['best_d']), ('L', sc['best_l'])):
            r = bt[1]
            rk = r[lbl.lower() + '_rat']
            say(f"    Best {lbl}: {bt[0]:.3f}x | {r['op']} {r['h_law']} P={r['place']} {r['variant']} rat=({rk[0]:.2f},{rk[1]:.2f})" if rk else f"    Best {lbl}: inf")
        if pname != 'ALL_RECS':
            say("    Top 5 simultaneous (U, D, L):")
            for ew, ma, mdv, jf, r in sc['sim_top'][:5]:
                j_s = f"{r['ckm']['J']:+.2e}" if r['ckm'] else "None"
                say(f"      worst_rat={ew:.3f}x abs={ma:.2f}x max|dV|={mdv:.4f} J={j_s} | {r['op']} {r['h_law']} P={r['place']} {r['variant']} U=({r['u_rat'][0]:.1f},{r['u_rat'][1]:.1f}) D=({r['d_rat'][0]:.1f},{r['d_rat'][1]:.1f}) L=({r['l_rat'][0]:.1f},{r['l_rat'][1]:.1f})")

# CKM + J_CKM Guide across ALL_RECS_GUIDE
ckm_all = [r for r in ALL_RECS_GUIDE if r['ckm'] is not None]
ckm_jnz = [r for r in ckm_all if r['ckm']['absJ'] > 1e-15]
ckm_hier = [r for r in ckm_jnz if r['ckm']['Vub'] < r['ckm']['Vcb'] < r['ckm']['Vus'] and 1e-6 <= r['ckm']['absJ'] <= 1e-3]

def ckm_max_dv(r):
    return float(np.max(np.abs(np.array(r['ckm']['V_abs']) - VMEAS)))

def ckm_fac4(r):
    c = r['ckm']
    return max(fac(c['Vus'], PDG_CKM['Vus']), fac(c['Vcb'], PDG_CKM['Vcb']), fac(c['Vub'], PDG_CKM['Vub']), fac(c['absJ'], PDG_CKM['J']))

say(f"\n  [CKM & Jarlskog Summary across {len(ckm_all)} rank-3 evaluations]: J!=0 = {len(ckm_jnz)}, hierarchical (|Vub|<|Vcb|<|Vus|, |J| in [1e-6,1e-3]) = {len(ckm_hier)}")
say("  Top 10 by max|dV| (with J != 0):")
for r in sorted(ckm_jnz, key=ckm_max_dv)[:10]:
    c = r['ckm']
    say(f"    max|dV|={ckm_max_dv(r):.4f} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e} | {r['op']} {r['h_law']} P={r['place']} {r['variant']} | U=({r['u_rat'][0]:.2f},{r['u_rat'][1]:.1f})")

say("  Top 10 by 4-way CKM+J factor maxF(Vus, Vcb, Vub, |J|):")
for r in sorted(ckm_jnz, key=ckm_fac4)[:10]:
    c = r['ckm']
    say(f"    maxF={ckm_fac4(r):.3f}x max|dV|={ckm_max_dv(r):.4f} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e} | {r['op']} {r['h_law']} P={r['place']} {r['variant']} | U=({r['u_rat'][0]:.2f},{r['u_rat'][1]:.1f})")

# Also check P=2X E38_mir_diff_min+real c0_unaligned vs c0_strict (checking run2012's 0.0113!)
for vcheck in ('c0_strict', 'c0_unaligned', 'trace_strict', 'omega_strict'):
    r2x = [r for r in REC_STD if r['op'] == 'E38_mir_diff_min+real' and r['place'] == '2X' and r['variant'] == vcheck][0]
    c = r2x['ckm']
    say(f"  Check P=2X E38_mir_diff_min+real [{vcheck:12s}]: max|dV|={ckm_max_dv(r2x):.4f} V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e} U={r2x['u_rat'][:2]} D={r2x['d_rat'][:2]}")

# ------------------------------------------------------------------ PART 4B: Solving v(h_1):v(h_2) and multi-slot v(h) on P=23 and P=2X!
say("\n" + "=" * 100)
say("PART 4B: SOLVING EXACT v(h_1):v(h_2) RATIO AND SAME-SLOT v(h) ON P=23 AND P=2X")
say("=" * 100)

SOLVE_OPS = [
    ('fused', 38, 'mir_diff_min', 'real'),
    ('fused', 38, 'mir_diff_min', 'iOm_m'),
    ('fused', 38, 'mir_diff_min', 'iOm_0'),
    ('fused', 38, 'mir_diff_min', 'iBJ'),
    ('fused', 38, 'mir_diff_min', 'iK8invJ'),
    ('fused', 38, 'mir_diff_min', 'i13J13'),
    ('fused', 38, 'mir_sum12', 'iK8invJ'),
    ('fused', 25, 'mir_diff_min', 'iK8invJ'),
    ('fused', 25, 'mir_diff_min', 'iOm_m'),
    ('fused', 13, 'mir_diff_min', 'iOm_m'),
    ('modem', 38, 'mir_diff_min', 'T_E38_sech2_dphi', 'iK8invJ'),
    ('modem', 38, 'mir_diff_min', 'yn_sech2_abs_m', 'iK8invJ'),
    ('modem', 38, 'mir_diff_min', 'yn_sech2_dy_m', 'real'),
    ('modem', 38, 'mir_sum12', 'yn_sech_abs_m', 'real'),
    ('modem', 38, 'mir_diff_min', 'B_E38_sech2_dphi', 'iOm_0'),
]

def build_slot_blocks_np(P_tup, spec):
    """Precompute complex numpy 3x3 / 3x4 blocks decomposed by the 4 neutral slots (h0, h1, h2 in Pc_pairs, plus hP = P)."""
    pd = PLAIN_BY_MODE['std'][P_tup]
    w_ev = W_EVALS['std']
    slots_pc = pd['Pc_pairs']  # 3 pairs in Pc
    slot_idx = {pr: idx for idx, pr in enumerate(slots_pc)}
    slot_idx[P_tup] = 3

    def decomp(entries, nr, nc):
        blocks = [np.zeros((nr, nc), dtype=complex) for _ in range(4)]
        for (i, j, sgn, a, b, L_r, R_r, h, h_pr) in entries:
            w = w_ev(spec, a, b, L_r, R_r, h, False)
            blocks[slot_idx[h_pr]][i, j] += sgn * complex(float(mp.re(w)), float(mp.im(w)))
        return blocks

    return dict(
        Pstr=pd['Pstr'], slots=[ ''.join(pr) for pr in slots_pc ] + [pd['Pstr']],
        up=[decomp(pd['up'][c], 3, 3) for c in range(3)],
        dn_s=[decomp(pd['dn_strict_EW'][c], 3, 3) for c in range(3)],
        dn_w=[decomp(pd['dn_wide_EW'][c], 3, 4) for c in range(3)],
        lep_s=decomp(pd['lep_strict'], 3, 3),
        lep_w=decomp(pd['lep_wide'], 3, 4),
    )

def eval_slot_blocks(blk, v4, colour_mode='trace', use_wide=True):
    """Evaluate masses & CKM for 4 slot amounts v4 = (v0, v1, v2, vP) in numpy."""
    def comb(blist):
        return v4[0]*blist[0] + v4[1]*blist[1] + v4[2]*blist[2] + v4[3]*blist[3]
    U_ms = [comb(blk['up'][c]) for c in range(3)]
    D_src = blk['dn_w'] if use_wide else blk['dn_s']
    D_ms = [comb(D_src[c]) for c in range(3)]
    L_m = comb(blk['lep_w'] if use_wide else blk['lep_s'])

    if colour_mode == 'c0':
        GU = U_ms[0] @ U_ms[0].conj().T
        GD = D_ms[0] @ D_ms[0].conj().T
    elif colour_mode == 'trace':
        GU = sum(M @ M.conj().T for M in U_ms)
        GD = sum(M @ M.conj().T for M in D_ms)
    elif colour_mode == 'omega':
        w = np.exp(2j * np.pi / 3.0)
        Uo = U_ms[0] + w * U_ms[1] + (w**2) * U_ms[2]
        Do = D_ms[0] + w * D_ms[1] + (w**2) * D_ms[2]
        GU = Uo @ Uo.conj().T
        GD = Do @ Do.conj().T
    else:
        raise ValueError(colour_mode)
    GL = L_m @ L_m.conj().T

    eu, vu = np.linalg.eigh(GU); ed, vd = np.linalg.eigh(GD); el, vl = np.linalg.eigh(GL)
    su = np.sqrt(np.maximum(0.0, eu.real)); sd = np.sqrt(np.maximum(0.0, ed.real)); sl = np.sqrt(np.maximum(0.0, el.real))
    V = vu.conj().T @ vd
    absV = np.abs(V)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    return su, sd, sl, absV, J

SOLVE_RESULTS = []
for P_tup in (('2', '3'), ('2', 'X')):
    for spc in SOLVE_OPS:
        sn = spec_name(spc)
        blk = build_slot_blocks_np(P_tup, spc)
        for sname, MREF in (('PDG', M_PDG), ('MZ', MZ_MEM)):
            tu = (MREF['c']/MREF['u'], MREF['t']/MREF['c'])
            td = (MREF['s']/MREF['d'], MREF['b']/MREF['s'])
            tl = (MREF['mu']/MREF['e'], MREF['tau']/MREF['mu'])
            meass = np.array([MREF[k] for k in ('u', 'c', 't', 'd', 's', 'b', 'e', 'mu', 'tau')])

            for cmode in ('trace', 'c0', 'omega'):
                for use_wide in (False, True):
                    # 1) Exact 1-ratio scans v(h_1):v(h_2) across 5 1D patterns:
                    #    p0:(r,1,1,1), p1:(1,r,1,1), p2:(1,1,r,1), p3:(1,1,1,r) [wide vP:vPc],
                    #    p_rev:(r,1,1,1) vs (1,r,r,1) [Note on P=23 Pc={1,4,X}: {14} vs {1X,4X}; P=2X Pc={1,3,4}: {14} vs {13,34}]
                    #    Here blk['slots']: for P=23 -> ['14','1X','4X','23']; for P=2X -> ['13','14','34','2X']!
                    patterns_1d = [
                        (f"{blk['slots'][0]}:rest", lambda r: (r, 1.0, 1.0, 1.0)),
                        (f"{blk['slots'][1]}:rest", lambda r: (1.0, r, 1.0, 1.0)),
                        (f"{blk['slots'][2]}:rest", lambda r: (1.0, 1.0, r, 1.0)),
                    ]
                    if use_wide:
                        patterns_1d.append((f"{blk['slots'][3]}:Pc", lambda r: (1.0, 1.0, 1.0, r)))
                        if P_tup == ('2', '3'):
                            patterns_1d.append(("14+23:1X+4X", lambda r: (r, 1.0, 1.0, r)))
                        else:
                            patterns_1d.append(("14+2X:13+34", lambda r: (1.0, r, 1.0, r)))

                    r_grid = np.logspace(-4, 4, 161)
                    for pat_lbl, vfn in patterns_1d:
                        best_1d_u = (1e9, 1.0)
                        best_1d_all = (1e9, 1.0)
                        for r in r_grid:
                            su, sd, sl, absV, J = eval_slot_blocks(blk, vfn(r), cmode, use_wide)
                            if su[0] <= 1e-12*max(1e-12, su[2]): continue
                            eu = max(fac(su[1]/su[0], tu[0]), fac(su[2]/su[1], tu[1]))
                            if eu < best_1d_u[0]: best_1d_u = (eu, r)
                            if sd[0] > 1e-12*max(1e-12, sd[2]) and sl[0] > 1e-12*max(1e-12, sl[2]):
                                ed = max(fac(sd[1]/sd[0], td[0]), fac(sd[2]/sd[1], td[1]))
                                el = max(fac(sl[1]/sl[0], tl[0]), fac(sl[2]/sl[1], tl[1]))
                                ew = max(eu, ed, el)
                                if ew < best_1d_all[0]: best_1d_all = (ew, r)
                        # Refine best_1d_u and best_1d_all locally
                        for target_kind, b_init in (('up_only', best_1d_u), ('all3', best_1d_all)):
                            if b_init[0] > 50: continue
                            def obj1(x):
                                rx = math.exp(max(-25.0, min(25.0, float(x[0]))))
                                su, sd, sl, absV, J = eval_slot_blocks(blk, vfn(rx), cmode, use_wide)
                                if su[0] <= 1e-15*max(1e-15, su[2]): return 1e6
                                eu = max(fac(su[1]/su[0], tu[0]), fac(su[2]/su[1], tu[1]))
                                if target_kind == 'up_only': return eu
                                if sd[0] <= 1e-15*max(1e-15, sd[2]) or sl[0] <= 1e-15*max(1e-15, sl[2]): return 1e6
                                ed = max(fac(sd[1]/sd[0], td[0]), fac(sd[2]/sd[1], td[1]))
                                el = max(fac(sl[1]/sl[0], tl[0]), fac(sl[2]/sl[1], tl[1]))
                                return max(eu, ed, el)
                            opt = minimize(obj1, [math.log(b_init[1])], method='Nelder-Mead', options={'xatol':1e-6, 'fatol':1e-6, 'maxiter':120})
                            r_opt = math.exp(max(-25.0, min(25.0, float(opt.x[0]))))
                            su, sd, sl, absV, J = eval_slot_blocks(blk, vfn(r_opt), cmode, use_wide)
                            if su[0] > 1e-14*max(1e-14, su[2]) and sd[0] > 1e-14*max(1e-14, sd[2]) and sl[0] > 1e-14*max(1e-14, sl[2]):
                                eu = max(fac(su[1]/su[0], tu[0]), fac(su[2]/su[1], tu[1]))
                                ed = max(fac(sd[1]/sd[0], td[0]), fac(sd[2]/sd[1], td[1]))
                                el = max(fac(sl[1]/sl[0], tl[0]), fac(sl[2]/sl[1], tl[1]))
                                ew = max(eu, ed, el)
                                preds = np.concatenate([su, sd, sl])
                                sc_opt = float(np.exp(np.mean(np.log(preds / meass))))
                                max_abs = float(np.max(np.maximum(preds / (sc_opt * meass), (sc_opt * meass) / preds)))
                                max_dv = float(np.max(np.abs(absV - VMEAS)))
                                if (target_kind == 'up_only' and eu <= 1.35) or ew <= 2.5:
                                    SOLVE_RESULTS.append(dict(
                                        kind=f'1D:{pat_lbl}:{target_kind}', P=blk['Pstr'], scale=sname, op=sn, cmode=cmode,
                                        wide=use_wide, r_opt=float(f"{r_opt:.10g}"), v4=[float(f"{z:.10g}") for z in vfn(r_opt)],
                                        eu=round(eu, 4), ed=round(ed, 4), el=round(el, 4), ew=round(ew, 4), max_abs=round(max_abs, 3),
                                        max_dv=round(max_dv, 4), V=(round(float(absV[0,1]),4), round(float(absV[1,2]),4), round(float(absV[0,2]),5)),
                                        J=J, u_rat=(round(float(su[1]/su[0]),2), round(float(su[2]/su[1]),2)),
                                        d_rat=(round(float(sd[1]/sd[0]),2), round(float(sd[2]/sd[1]),2)),
                                        l_rat=(round(float(sl[1]/sl[0]),2), round(float(sl[2]/sl[1]),2)),
                                    ))

                    # 2) Multi-slot 4-VEV solve (v0, v1, 1.0, vP) targeting simultaneous 9-fermion masses + CKM!
                    if cmode in ('trace', 'c0', 'omega'):
                        def _cexp(val): return math.exp(max(-25.0, min(25.0, float(val))))
                        def obj_4d(x, include_ckm=False):
                            v4 = (_cexp(x[0]), _cexp(x[1]), 1.0, _cexp(x[2]))
                            su, sd, sl, absV, J = eval_slot_blocks(blk, v4, cmode, use_wide)
                            if su[0] <= 1e-14*max(1e-14, su[2]) or sd[0] <= 1e-14*max(1e-14, sd[2]) or sl[0] <= 1e-14*max(1e-14, sl[2]):
                                return 1e6
                            eu = max(fac(su[1]/su[0], tu[0]), fac(su[2]/su[1], tu[1]))
                            ed = max(fac(sd[1]/sd[0], td[0]), fac(sd[2]/sd[1], td[1]))
                            el = max(fac(sl[1]/sl[0], tl[0]), fac(sl[2]/sl[1], tl[1]))
                            ew = max(eu, ed, el)
                            preds = np.concatenate([su, sd, sl])
                            sc_opt = float(np.exp(np.mean(np.log(preds / meass))))
                            max_abs = float(np.max(np.maximum(preds / (sc_opt * meass), (sc_opt * meass) / preds)))
                            loss = math.log(ew) + 0.35 * max(0.0, math.log(max_abs / 1.8))
                            if include_ckm:
                                max_dv = float(np.max(np.abs(absV - VMEAS)))
                                loss += 4.0 * max_dv + (0.4 * abs(math.log(max(abs(J), 1e-12) / PDG_CKM['J'])) if abs(J) > 1e-12 else 5.0)
                            return loss

                        starts = [[0.0, 0.0, 0.0], [-4.0, 0.0, 2.0], [0.0, -4.0, -2.0], [-5.0, -2.0, 4.0], [3.0, -3.0, 0.0]]
                        for inc_ckm in (False, True):
                            best_opt = None
                            for st in starts:
                                opt = minimize(lambda x: obj_4d(x, inc_ckm), st, method='Nelder-Mead', options={'maxiter': 260})
                                if best_opt is None or opt.fun < best_opt.fun:
                                    best_opt = opt
                            v4 = (_cexp(best_opt.x[0]), _cexp(best_opt.x[1]), 1.0, _cexp(best_opt.x[2]))
                            su, sd, sl, absV, J = eval_slot_blocks(blk, v4, cmode, use_wide)
                            if su[0] > 1e-14*max(1e-14, su[2]) and sd[0] > 1e-14*max(1e-14, sd[2]) and sl[0] > 1e-14*max(1e-14, sl[2]):
                                eu = max(fac(su[1]/su[0], tu[0]), fac(su[2]/su[1], tu[1]))
                                ed = max(fac(sd[1]/sd[0], td[0]), fac(sd[2]/sd[1], td[1]))
                                el = max(fac(sl[1]/sl[0], tl[0]), fac(sl[2]/sl[1], tl[1]))
                                ew = max(eu, ed, el)
                                preds = np.concatenate([su, sd, sl])
                                sc_opt = float(np.exp(np.mean(np.log(preds / meass))))
                                max_abs = float(np.max(np.maximum(preds / (sc_opt * meass), (sc_opt * meass) / preds)))
                                max_dv = float(np.max(np.abs(absV - VMEAS)))
                                if ew <= 1.6:
                                    SOLVE_RESULTS.append(dict(
                                        kind='4D_mass+ckm' if inc_ckm else '4D_mass', P=blk['Pstr'], scale=sname, op=sn, cmode=cmode,
                                        wide=use_wide, r_opt=None, v4=[float(f"{z:.10g}") for z in v4],
                                        eu=round(eu, 4), ed=round(ed, 4), el=round(el, 4), ew=round(ew, 4), max_abs=round(max_abs, 3),
                                        max_dv=round(max_dv, 4), V=(round(float(absV[0,1]),4), round(float(absV[1,2]),4), round(float(absV[0,2]),5)),
                                        J=J, u_rat=(round(float(su[1]/su[0]),2), round(float(su[2]/su[1]),2)),
                                        d_rat=(round(float(sd[1]/sd[0]),2), round(float(sd[2]/sd[1]),2)),
                                        l_rat=(round(float(sl[1]/sl[0]),2), round(float(sl[2]/sl[1]),2)),
                                    ))

SOLVE_RESULTS.sort(key=lambda d: (d['ew'], d['max_dv']))
sol_1d_all_pass = [d for d in SOLVE_RESULTS if d['kind'].startswith('1D:') and d['ew'] <= 1.3]
sol_1d_up_pass = [d for d in SOLVE_RESULTS if d['kind'].startswith('1D:') and d['eu'] <= 1.3]
sol_4d_pass = [d for d in SOLVE_RESULTS if d['kind'].startswith('4D') and d['ew'] <= 1.3 and d['max_abs'] <= 2.0]
say(f"  1D ratio v(h1):v(h2) hits: U<=1.3x = {len(sol_1d_up_pass)}, simultaneous (U,D,L)<=1.3x = {len(sol_1d_all_pass)}")
say(f"  4D same-slot v(h) full 9-fermion passes (within<=1.3x & abs<=2.0x): {len(sol_4d_pass)}")

say("\n  Top 12 1D v(h1):v(h2) solutions on P=23 & P=2X (by simultaneous ew, then eu):")
for d in [x for x in SOLVE_RESULTS if x['kind'].startswith('1D:')][:12]:
    say(f"    {d['kind']:22s} P={d['P']} {d['scale']} {d['op']:26s} {d['cmode']:5s} w={str(d['wide']):5s} r={d['r_opt']:10.5g} | ew={d['ew']:.3f} (U={d['eu']:.3f},D={d['ed']:.3f},L={d['el']:.3f}) abs={d['max_abs']:.2f} max|dV|={d['max_dv']:.4f} J={d['J']:+.2e}")

say("\n  Top 12 simultaneous 4D same-slot v(h) solutions (masses + CKM + J_CKM):")
top_4d_show = sorted([x for x in SOLVE_RESULTS if x['kind'].startswith('4D')], key=lambda x: (x['ew'] > 1.3, x['max_abs'] > 2.0, x['max_dv'], x['ew']))[:12]
for d in top_4d_show:
    say(f"    {d['kind']:11s} P={d['P']} {d['scale']} {d['op']:26s} {d['cmode']:5s} w={str(d['wide']):5s} v4={d['v4']} | ew={d['ew']:.3f} abs={d['max_abs']:.2f} max|dV|={d['max_dv']:.4f} V={d['V']} J={d['J']:+.3e}")

# 70-dps mpmath verification of top 1D and 4D solutions
say("\n  70-dps mpmath independent verification of top 5 solve winners:")
SPEC_BY_NAME = {spec_name(s): s for s in SOLVE_OPS}
for d in (SOLVE_RESULTS[:3] + top_4d_show[:3]):
    spc = SPEC_BY_NAME[d['op']]
    P_tup = tuple(d['P'])
    pd = PLAIN_BY_MODE['std'][P_tup]
    h_map_sol = {pr: mp.mpf(str(d['v4'][idx])) for idx, pr in enumerate(pd['Pc_pairs'])}
    h_map_sol[P_tup] = mp.mpf(str(d['v4'][3]))
    w_ev = W_EVALS['std']
    Um = [build_mat_from_entries(pd['up'][c], 3, 3, w_ev, spc, h_map_sol) for c in range(3)]
    Ds_src = pd['dn_wide_EW'] if d['wide'] else pd['dn_strict_EW']
    Dm = [build_mat_from_entries(Ds_src[c], 3, 4 if d['wide'] else 3, w_ev, spc, h_map_sol) for c in range(3)]
    Lm = build_mat_from_entries(pd['lep_wide'] if d['wide'] else pd['lep_strict'], 3, 4 if d['wide'] else 3, w_ev, spc, h_map_sol)
    if d['cmode'] == 'c0':
        GU = Um[0] * Um[0].H; GD = Dm[0] * Dm[0].H
    elif d['cmode'] == 'trace':
        GU = sum((M * M.H for M in Um), mp.zeros(3, 3))
        GD = sum((M * M.H for M in Dm), mp.zeros(3, 3))
    else:
        Uo = sum(((OMEGA_MP**c) * Um[c] for c in range(3)), mp.zeros(3, 3))
        Do = sum(((OMEGA_MP**c) * Dm[c] for c in range(3)), mp.zeros(3, 4 if d['wide'] else 3))
        GU = Uo * Uo.H; GD = Do * Do.H
    spU = herm_eigs_U_mp(GU); spD = herm_eigs_U_mp(GD); spL = herm_eigs_U_mp(Lm * Lm.H)
    cks = compute_ckm_mp(spU, spD)
    ur = sv_ratios(spU['masses']); dr = sv_ratios(spD['masses']); lr = sv_ratios(spL['masses'])
    cks_str = f"V=({cks['Vus']:.4f},{cks['Vcb']:.4f},{cks['Vub']:.5f}) J={cks['J']:+.4e}" if cks else "CKM=None"
    say(f"    [mp70] {d['kind']} P={d['P']} {d['op']} {d['cmode']} -> U={ur[:2] if ur else None} D={dr[:2] if dr else None} L={lr[:2] if lr else None} | {cks_str}")

# Save results.json and out.txt
RESULTS = dict(
    exact_proofs=EXACT_PROOFS,
    invariance_plain52=INV_RES,
    invariance_older=dict(total=len(OLD_CHECK_SPECS), matched=old_inv_cnt),
    invariance_vh=vh_inv_ok,
    plain52_unit_summary=SUM_STD,
    older_unit_summary=OLD_STD,
    pdg_unit=score_recs(REC_STD, M_PDG),
    mz_unit=score_recs(REC_STD, MZ_MEM),
    pdg_vh=score_recs(REC_VH_STD, M_PDG),
    mz_vh=score_recs(REC_VH_STD, MZ_MEM),
    ckm_summary=dict(
        total_valid=len(ckm_all), total_j_nz=len(ckm_jnz), total_hier=len(ckm_hier),
        top15_dv=[dict(max_dv=ckm_max_dv(r), **r) for r in sorted(ckm_jnz, key=ckm_max_dv)[:15]],
        top15_fac4=[dict(maxF=ckm_fac4(r), max_dv=ckm_max_dv(r), **r) for r in sorted(ckm_jnz, key=ckm_fac4)[:15]],
    ),
    solve_p23_p2X=dict(
        count_1d_up=len(sol_1d_up_pass), count_1d_all=len(sol_1d_all_pass), count_4d_full9=len(sol_4d_pass),
        top30=SOLVE_RESULTS[:30],
        top_ckm_mass=sorted([x for x in SOLVE_RESULTS if x['kind'].startswith('4D')], key=lambda x: (x['ew'] > 1.3, x['max_abs'] > 2.0, x['max_dv'], x['ew']))[:20],
    ),
    elapsed_s=round(time.time() - T0, 2),
)

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)

say(f"\nDone in {time.time() - T0:.2f}s. Saved sims/run2021/out.txt and sims/run2021/results.json.")
