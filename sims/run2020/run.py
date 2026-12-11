"""Run 2020: Unified old_label (Copies 1..4 at storeys 6,7,8,8 -> mirrors E18, E25, E38, E38) model
combining ALL 4 ingredients under full Tits lift tilde{g}_8 in Aut(E_8) (standard vs bipartite_g8_tits):
  1. Native (E18, E25, E38, E38) multi-storey growth weights on Copies 1..4 (symmetric AND 10-vs-5bar
     asymmetric leg weights using mirror-distance products, lambda_N^m, kappa_m, n_{E_N}(r)),
  2. Hermitian triangle pairings h_O(a, b) = <a, O b> + i <a, O J b> (O in {I, K8^-1, I-K8^-1, Q18, Q25} + J13),
  3. Heavy Copy-4 Schur seesaw M_eff = M_{3x3} - M_{31} M_{44}^-1 M_{13} across u, d, e + full 3x3 CKM + J_CKM.
Runs BOTH:
  (a) Forward structural tower-scale sweep across all 3 sectors + CKM + J_CKM (double hierarchy & PDG/M_Z guides);
  (b) Deductive inversion solving for exact (S_1, S_2, S_3, Lambda_4) (both shared and 10-vs-5bar) hitting
      all 9 fermion ratios + CKM + J_CKM, expressing log-ratios in units of ln(lambda_18), ln(lambda_25), ln(lambda_38).

Exact arithmetic: sympy Rationals, Q[u]/<MIN_U>, Q(phi) (sqrt(5) = 2*phi - 1), Salem polynomials, integer matrices;
70-dps mpmath for complex Hermitian eigensystems, SVD, CKM, J_CKM; numpy/scipy only for Part 2(b) search before
re-verifying every candidate at 70-dps mpmath (both Schur 3x3 and full 4x4).
src/python/physics/ strictly read-only. Writes only inside sims/run2020/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp
from scipy.optimize import least_squares, differential_evolution

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Read-only preamble from run1968 (up to first output line) for EPS0, Tits lift, OL, TL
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
t_sym = Symbol('t')
u_sym = Symbol('u')
phi_sym = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1

MIN_PHI = Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
MIN_U = Poly(u_sym**8 - 7*u_sym**6 + 14*u_sym**4 - 8*u_sym**2 + 1, u_sym, domain='QQ')
assert MIN_U.is_irreducible

PHI_MP = (mp.mpf(1) + mp.sqrt(5)) / 2
U0_MP = 2 * mp.cos(mp.pi / 30)
T_VALS_MP = {m: 2 * mp.cos(2 * mp.pi * m / 30) for m in (1, 7, 11, 13)}

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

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

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R_IDX = {r: i for i, r in enumerate(R_LIST)}
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

say("Run 2020: Unified old_label (Copies 1..4 at storeys 6,7,8,8 -> E18, E25, E38, E38)")
say("Combining native tower weights (sym & 10-vs-5bar), Hermitian h_O + J13, Copy-4 Schur seesaw, and full tilde{g}_8.")

# ==============================================================================
# PART 0: Exact E8/E_n operators, Salem lambdas, kappa_m, J, J13, g8 & Tits lift
# ==============================================================================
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

def std_order_tick():
    return tuple(tick.STANDARD_ORDER)

def bip_order_tick():
    return (2, 3, 5, 7, 0, 1, 4, 6, 8)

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

# Exact Salem lambdas for n=10..38 (order-free)
LAM = {}
SALEM_DEG = {}
for n in range(10, 39):
    num_e = Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
    chi_e, rem_e = sp.div(num_e, Poly(x_sym - 1, x_sym), x_sym)
    assert rem_e.is_zero
    for f, e in sp.factor_list(chi_e.as_expr())[1]:
        fp = Poly(f, x_sym)
        rts = fp.nroots(n=30)
        if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
            S_int = [int(c) for c in reversed(fp.all_coeffs())]
            LAM[n] = mp.findroot(
                lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S_int)),
                max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r)) < 1e-20),
                tol=mp.mpf(10)**(-65)
            )
            SALEM_DEG[n] = fp.degree()
            break

LN_LAM = {n: mp.log(LAM[n]) for n in (18, 25, 38)}
say(f"  Salem rates: lam_18={nf(LAM[18],14)} (ln={nf(LN_LAM[18],10)}), lam_25={nf(LAM[25],14)} (ln={nf(LN_LAM[25],10)}), lam_38={nf(LAM[38],14)} (ln={nf(LN_LAM[38],10)})")

# K_8 eigenvalues kappa_m (m in 1, 7, 11, 13)
KAPPA_M = {m: 2 * T_VALS_MP[m]**2 + 4 * T_VALS_MP[m] + 5 for m in (1, 7, 11, 13)}
KAPPA_MAX = KAPPA_M[1]
say("  K_8 pocket eigenvalues kappa_m:", {m: nf(v, 10) for m, v in KAPPA_M.items()})

# Exact J in Q[u]/<MIN_U>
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

def build_order_ops(ord_name):
    order_fn = std_order_N if ord_name == 'standard' else bip_order_N
    w_ord = std_order_tick() if ord_name == 'standard' else bip_order_tick()
    c8 = coxeter_cartan(C8, order_fn(8))
    c8i = c8.inv()
    J8 = c8 + c8i
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8)) / sp.Integer(1711)
    assert K8 * K8_inv == sp.eye(8)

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
    assert (J_mat.T * C8 * J_mat - C8).applyfunc(red_u).is_zero_matrix
    C8J = (C8 * J_mat).applyfunc(red_u)
    assert (C8J + C8J.T).applyfunc(red_u).is_zero_matrix

    C13, c13, PR13, Q13 = build_pocket_full(13, [8], order_fn)
    J13 = c13 * c13
    assert (J13 * J13 * PR13 + PR13).is_zero_matrix
    Q13_J13 = (C13 * J13 * PR13)[:8, :8]
    assert Q13_J13 == -Q13_J13.T
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q13_J13]) == 7

    C18, c18, PR18, Q18 = build_pocket_full(18, [12], order_fn)
    C25, c25, PR25, Q25 = build_pocket_full(25, [18], order_fn)
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q18]) == 26
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q25]) == 219

    Q_I = C8
    Q_K8inv = C8 * K8_inv
    Q_ImK8inv = C8 - Q_K8inv
    Q_K8 = C8 * K8

    OP_SPECS = [
        ('base', None, None),
        ('I', Q_I, (Q_I * J_mat).applyfunc(red_u)),
        ('K8inv', Q_K8inv, (Q_K8inv * J_mat).applyfunc(red_u)),
        ('ImK8inv', Q_ImK8inv, (Q_ImK8inv * J_mat).applyfunc(red_u)),
        ('Q18', Q18, (Q18 * J_mat).applyfunc(red_u)),
        ('Q18_skew', Q18, (((Q18 * J_mat) - (Q18 * J_mat).T) / 2).applyfunc(red_u)),
        ('Q25', Q25, (Q25 * J_mat).applyfunc(red_u)),
        ('Q25_skew', Q25, (((Q25 * J_mat) - (Q25 * J_mat).T) / 2).applyfunc(red_u)),
        ('13_J13', Q13, Q13_J13),
        ('I_plus_13J13', Q_I + Q13, (C8J + Q13_J13).applyfunc(red_u)),
        ('K8inv_plus_13J13', Q_K8inv + Q13, (Q_K8inv * J_mat + Q13_J13).applyfunc(red_u)),
    ]

    def mat_to_mp(M):
        out = mp.zeros(8, 8)
        for i in range(8):
            for j in range(8):
                out[i, j] = u_eval_mp(u_tuple(M[i, j]))
        return out

    def to_fr(M):
        return [[Fr(int(sp.numer(M[i, j])), int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)]

    OPS_MP = {}
    for oname, Rmat, Imat in OP_SPECS:
        OPS_MP[oname] = None if Rmat is None else (mat_to_mp(Rmat), mat_to_mp(Imat))

    # Root norms n_EN(r) = <r, Q_N r> and <r, K8 r>/2
    Q_FR = {18: to_fr(Q18), 25: to_fr(Q25), 38: to_fr(Q_K8inv), 'K8': to_fr(Q_K8)}
    def q_eval(mat, a, b):
        return sum(a[i] * mat[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j])

    root_n = {N: {r: q_eval(Q_FR[N], r, r) for r in R_LIST} for N in (18, 25, 38)}
    root_keff = {r: q_eval(Q_FR['K8'], r, r) / Fr(2, 1) for r in R_LIST}

    return dict(
        ord_name=ord_name, w_ord=w_ord, c8=c8, W=Matrix(tick.tick_matrix(w_ord).tolist()),
        J_mat=J_mat, Q13=Q13, Q13_J13=Q13_J13, Q18=Q18, Q25=Q25, Q38=Q_K8inv,
        OPS_MP=OPS_MP, root_n=root_n, root_keff=root_keff,
    )

ORD = {nm: build_order_ops(nm) for nm in ('standard', 'bipartite')}

# Build g8 in W(E8) and full Tits lift tilde{g}_8 in Aut(E_8)
EDGES_E8 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
def e8_tree_orient(order_1to8):
    pos = {n: idx for idx, n in enumerate(order_1to8)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in EDGES_E8)

def find_e8_conjugator(ord_src, ord_dst):
    start_or = e8_tree_orient(ord_src)
    target_or = e8_tree_orient(ord_dst)
    adj = defaultdict(list)
    for e_idx, (u, v) in enumerate(EDGES_E8):
        adj[u].append((e_idx, v))
        adj[v].append((e_idx, u))
    q = deque([(start_or, [])])
    vis = {start_or}
    while q:
        cur_or, wl = q.popleft()
        if cur_or == target_or:
            g = sp.eye(8)
            for node in wl:
                g = refl_mat(C8, node - 1) * g
            return g, wl
        for v in range(1, 9):
            out_all = in_all = True
            for e_idx, _ in adj[v]:
                u, _ = EDGES_E8[e_idx]
                d_out = (cur_or[e_idx] == 0) if u == v else (cur_or[e_idx] == 1)
                if d_out: in_all = False
                else: out_all = False
            if out_all or in_all:
                nxt = list(cur_or)
                for e_idx, _ in adj[v]: nxt[e_idx] = 1 - nxt[e_idx]
                nt = tuple(nxt)
                if nt not in vis:
                    vis.add(nt); q.append((nt, wl + [v]))
    raise RuntimeError("No conjugator")

h_plus, h_word = find_e8_conjugator(std_order_N(8), bip_order_N(8))
b_std_vec = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip_vec = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
g8 = None
g8_word = None
for k in range(30):
    cand = h_plus * (ORD['standard']['c8'] ** k)
    if cand * ORD['standard']['c8'] * cand.inv() == ORD['bipartite']['c8'] and cand * ORD['standard']['W'] * cand.inv() == ORD['bipartite']['W'] and cand * b_std_vec == b_bip_vec:
        g8 = cand
        g8_word = list(std_order_N(8)) * k + list(h_word)
        break
assert g8 is not None and g8.det() == -1
assert (g8 * ORD['standard']['J_mat'] * g8.inv() - ORD['bipartite']['J_mat']).applyfunc(red_u).is_zero_matrix
for qk in ('Q13', 'Q18', 'Q25', 'Q38', 'Q13_J13'):
    assert g8.T * ORD['bipartite'][qk] * g8 == ORD['standard'][qk], qk

g8_np = np.array(g8.tolist(), dtype=np.int64)
g8_map = {r: e8.act(g8_np, r) for r in R_LIST}
g8_tits = IDL
for node_i in g8_word:
    alpha_i = tuple(1 if j == node_i - 1 else 0 for j in range(8))
    g8_tits = tits(alpha_i, eps) * g8_tits
assert is_auto(g8_tits, eps)
assert all(g8_tits.img[r][1] == g8_map[r] for r in R_LIST)
g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}
assert all(
    g8_eta[a] * g8_eta[b] * eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[h]) == g8_eta[h] * eps(a, b) * sgm(eps, h)
    for a in R_LIST for b in R_LIST if e8.inner(a, b) == -1 for h in (e8.neg(add(a, b)),)
)
say("  Verified exact g8 (det=-1), Q_N conjugacy for N=13,18,25,38 & Q13_J13, and full Tits lift tilde{g}_8 in Aut(E8).")

# ==============================================================================
# PART 0B: old_label structure (Copies 1..4 at storeys 6,7,8,8), SU(5) 10 vs 5bar, E12 signs
# ==============================================================================
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in R_LIST:
    l = OL[r]
    if l.generation is None or l.generation < 0:
        continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)

S13 = e8.S[1] @ e8.S[3]
c_start = sorted({colw(OL[r]) for r in Lo_old['u']})[0]
u0_s = [r for r in Lo_old['u'] if OL[r].generation == 1 and colw(OL[r]) == c_start][0]
u1_s = e8.act(S13, u0_s)
u2_s = e8.act(S13, u1_s)
assert e8.act(S13, u2_s) == u0_s
old_cols_cyc = [colw(OL[u0_s]), colw(OL[u1_s]), colw(OL[u2_s])]
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in old_cols_cyc]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in old_cols_cyc]

def partner_old(left_list, right_pool):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in right_pool if OL[b].generation == g and any(e8.neg(add(a, b)) in R_SET for a in left_list)]
        assert len(cand) == 1
        out.append(cand[0])
    return out
DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]
W_ROOT_OLD = (0, -1, 0, 0, 0, 0, 0, 0)  # -alpha_2
for c in range(3):
    assert {sub(Do_4[c][i], Uo_4[c][i]) for i in range(4)} == {W_ROOT_OLD}

# Verify SU(5) 10 vs 5bar classification in old_label (via five_signs positive count: 2 -> 10, 4 -> 5bar)
def su5_rep(r):
    k = OL[r].kind
    if k in ('u', 'u^c', 'd', 'e^c'):
        return '10'
    if k in ('d^c', 'e', 'nu'):
        return '5bar'
    return 'other'
for i in range(4):
    assert su5_rep(Eo_4[i]) == '5bar' and su5_rep(ECo_4[i]) == '10'
    for c in range(3):
        assert su5_rep(Do_4[c][i]) == '10' and su5_rep(DCo_4[c][i]) == '5bar'
        assert su5_rep(Uo_4[c][i]) == '10' and su5_rep(UCo_4[c][i]) == '10'

# Native storeys & mirrors of Copies 1..4 in old_label
COPY_STOREY = {1: 6, 2: 7, 3: 8, 4: 8}
COPY_MIRROR = {1: 18, 2: 25, 3: 38, 4: 38}
for r_list in [Eo_4, ECo_4] + Do_4 + DCo_4 + Uo_4 + UCo_4:
    for idx_c, r in enumerate(r_list):
        cnum = idx_c + 1
        st = max(k + 1 for k in range(8) if r[k] != 0)
        assert st == COPY_STOREY[cnum], (r, cnum, st)
say("  Verified old_label native storeys (6,7,8,8) -> mirrors (E18,E25,E38,E38) and SU(5) reps: u=(10x10), d=(10x5bar), e=(5barx10).")

# E12 same-copy orthogonal fusion signs
C12 = np.array(spacetime.cartan(12), dtype=np.int64)
ADJ12 = [(i, j) for i in range(12) for j in range(12) if i != j and C12[i, j] == -1]
first12 = [(i, j) for (i, j) in ADJ12 if i < j]
def eps12(a, b):
    n = sum(a[i] * b[i] for i in range(12)) + sum(a[i] * b[j] for i, j in first12)
    return -1 if n % 2 else 1
def sgm12(r):
    return eps12(r, tuple(-x for x in r))
L12 = spacetime.null_links(12)
n1_12, n2_12 = L12[0], L12[1]
def e12_same_copy_sign(a8, b8):
    assert e8.inner(a8, b8) == 0
    A = tuple(u + v for u, v in zip(list(a8) + [0]*4, n1_12))
    B = tuple(u + v for u, v in zip(list(b8) + [0]*4, n2_12))
    H = tuple(-(u + v) for u, v in zip(A, B))
    return eps12(A, B) * sgm12(H)

E12_SGN = {
    'e': [e12_same_copy_sign(Eo_4[i], ECo_4[i]) for i in range(4)],
    'd': [[e12_same_copy_sign(Do_4[c][i], DCo_4[c][i]) for i in range(4)] for c in range(3)],
    'u': [[e12_same_copy_sign(Uo_4[c][i], UCo_4[c][i]) for i in range(4)] for c in range(3)],
}
# Note: in bipartite_g8_tits, E12 signs on the lifted E8 roots remain invariant because g8 in W(E8) fixes n1, n2 and Tits preserves E12 bracket!
# Specifically we compute E12 signs from original root labels (canonical).
say(f"  Verified E12 orthogonal-fusion diagonal signs: e={E12_SGN['e']}, d={E12_SGN['d']}, u={E12_SGN['u']}.")

# Precompute pair caches for all 11 pairings in standard & bipartite
OP_LIST = ['base', 'I', 'K8inv', 'ImK8inv', 'Q18', 'Q18_skew', 'Q25', 'Q25_skew', '13_J13', 'I_plus_13J13', 'K8inv_plus_13J13']
PAIRS_M1 = [(a, b) for a in R_LIST for b in R_LIST if e8.inner(a, b) == -1]

def build_pair_cache(ord_name, op_name):
    ops = ORD[ord_name]['OPS_MP'][op_name]
    if ops is None:
        return {ab: mp.mpc(1, 0) for ab in PAIRS_M1}
    Rmat, Imat = ops
    Rl = [[Rmat[i, j] for j in range(8)] for i in range(8)]
    Il = [[Imat[i, j] for j in range(8)] for i in range(8)]
    cache = {}
    for a, b in PAIRS_M1:
        rs = mp.mpf(0); ims = mp.mpf(0)
        for i in range(8):
            ai = a[i]
            if ai:
                Rr = Rl[i]; Ir = Il[i]
                for j in range(8):
                    bj = b[j]
                    if bj:
                        ab = ai * bj
                        rs += ab * Rr[j]
                        ims += ab * Ir[j]
        cache[(a, b)] = mp.mpc(rs, ims)
    return cache

PAIR_CACHE = {ord_nm: {op_nm: build_pair_cache(ord_nm, op_nm) for op_nm in OP_LIST} for ord_nm in ('standard', 'bipartite')}

# Build base unweighted 4x4 matrices M_{0..3, 0..3} (off-diagonal entries only) for each regime
# Regimes: 'standard', 'bipartite_g8_tits', and 'bipartite_g8' (for Tits verification check)
def bracket_sign(a, b, h, regime):
    if regime == 'bipartite_g8_tits':
        return g8_eta[a] * g8_eta[b] * g8_eta[h] * eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[h])
    if regime == 'bipartite_g8':
        return eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[h])
    return eps(a, b) * sgm(eps, h)

def weak_row_sign(u_root, regime):
    if regime == 'bipartite_g8_tits':
        ag = g8_map[W_ROOT_OLD]; bg = g8_map[u_root]; dg = g8_map[add(W_ROOT_OLD, u_root)]
        return g8_eta[W_ROOT_OLD] * g8_eta[u_root] * g8_eta[add(W_ROOT_OLD, u_root)] * eps(ag, bg)
    if regime == 'bipartite_g8':
        return eps(g8_map[W_ROOT_OLD], g8_map[u_root])
    return eps(W_ROOT_OLD, u_root)

def build_raw_pair_mats(regime, op_name):
    ord_nm = 'standard' if regime == 'standard' else 'bipartite'
    use_g8 = (regime in ('bipartite_g8_tits', 'bipartite_g8'))
    pcache = PAIR_CACHE[ord_nm][op_name]
    def mk_mat(rows, cols, row_align_u=None):
        M = mp.zeros(4, 4)
        for i, a0 in enumerate(rows):
            rsgn = weak_row_sign(row_align_u[i], regime) if row_align_u is not None else 1
            a = g8_map[a0] if use_g8 else a0
            for j, b0 in enumerate(cols):
                b = g8_map[b0] if use_g8 else b0
                if e8.inner(a, b) == -1:
                    h0 = e8.neg(add(a0, b0))
                    sgn = rsgn * bracket_sign(a0, b0, h0, regime)
                    M[i, j] += sgn * pcache[(a, b)]
        return M
    return dict(
        e=mk_mat(Eo_4, ECo_4),
        d=[mk_mat(Do_4[c], DCo_4[c], Uo_4[c]) for c in range(3)],
        u=[mk_mat(Uo_4[c], UCo_4[c]) for c in range(3)],
    )

RAW_MATS = {
    reg: {op_nm: build_raw_pair_mats(reg, op_nm) for op_nm in OP_LIST}
    for reg in ('standard', 'bipartite_g8_tits', 'bipartite_g8')
}
say(f"  Built raw 4x4 pairing matrices for 3 regimes x {len(OP_LIST)} operators ({time.time()-T0:.1f}s).")

# ==============================================================================
# PART 0C: 70-dps Hermitian Eigensolver, Schur vs 4x4, CKM, J_CKM
# ==============================================================================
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
    tol = mp.mpf('1e-35') * (masses[-1] if masses[-1] > 0 else mp.mpf(1))
    rank = sum(1 for m in masses if m > tol)
    degen = any(masses[i + 1] > tol and abs(masses[i + 1] - masses[i]) <= mp.mpf('1e-25') * masses[-1] for i in range(nr - 1))
    return dict(rank=rank, masses=masses, evals=evals, U=U, H=H, degen=degen)

def compute_ckm_mp(U_res, D_res):
    if U_res['rank'] < 3 or D_res['rank'] < 3 or U_res['degen'] or D_res['degen']:
        return None
    V = U_res['U'].H * D_res['U']
    err_unit = max(abs((V.H * V - mp.eye(3))[i, j]) for i in range(3) for j in range(3))
    assert err_unit < mp.mpf('1e-45'), err_unit
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    V_abs = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    return dict(
        V_abs=V_abs, Vus=V_abs[0][1], Vcb=V_abs[1][2], Vub=V_abs[0][2],
        J_ckm=float(J_ckm), abs_J_ckm=float(abs(J_ckm)),
    )

def schur_3x3(M4):
    M33 = mp.matrix([[M4[i, j] for j in range(3)] for i in range(3)])
    M31 = mp.matrix([[M4[i, 3]] for i in range(3)])
    M13 = mp.matrix([[M4[3, j] for j in range(3)]])
    return M33 - (M31 * M13) / M4[3, 3]

def sv_ratios(ms):
    if len(ms) != 3 or ms[0] <= mp.mpf('1e-35') * max(mp.mpf(1), ms[-1]):
        return None
    return (float(ms[1] / ms[0]), float(ms[2] / ms[1]), float(ms[2] / ms[0]))

def assemble_and_eval_4x4(raw_dict, regime, wL_e, wR_e, wL_d, wR_d, wL_u, wR_u, dmode, lam4_val, lam4_is_rel=True, also_4x4=False):
    """Assemble 4x4 matrices for e, d[0..2], u[0..2], take Schur 3x3 (and optionally full 4x4), compute masses + CKM."""
    def build_one(Mraw, wL, wR, e12_sgns):
        M4 = mp.zeros(4, 4)
        for i in range(4):
            for j in range(4):
                if i != j:
                    M4[i, j] = wL[i] * wR[j] * Mraw[i, j]
        if dmode == 'only4_E12sgn':
            M4[3, 3] = e12_sgns[3] * (wL[3] * wR[3] * lam4_val if lam4_is_rel else lam4_val)
        elif dmode == 'TH_3p1_E12':
            for i in range(3):
                M4[i, i] = -e12_sgns[i] * wL[i] * wR[i]
            M4[3, 3] = e12_sgns[3] * (wL[3] * wR[3] * lam4_val if lam4_is_rel else lam4_val)
        elif dmode == 'only4_pos':
            M4[3, 3] = (wL[3] * wR[3] * lam4_val if lam4_is_rel else lam4_val)
        else:
            raise ValueError(dmode)
        return M4

    Le4 = build_one(raw_dict['e'], wL_e, wR_e, E12_SGN['e'])
    De4 = [build_one(raw_dict['d'][c], wL_d[c], wR_d[c], E12_SGN['d'][c]) for c in range(3)]
    Ue4 = [build_one(raw_dict['u'][c], wL_u[c], wR_u[c], E12_SGN['u'][c]) for c in range(3)]

    Le_eff = schur_3x3(Le4)
    De_eff = [schur_3x3(M) for M in De4]
    Ue_eff = [schur_3x3(M) for M in Ue4]

    spL = herm_eigs_U_mp(Le_eff * Le_eff.H)
    spD_tr = herm_eigs_U_mp(sum((M * M.H for M in De_eff), mp.zeros(3, 3)))
    spU_tr = herm_eigs_U_mp(sum((M * M.H for M in Ue_eff), mp.zeros(3, 3)))
    spD_c0 = herm_eigs_U_mp(De_eff[0] * De_eff[0].H)
    spU_c0 = herm_eigs_U_mp(Ue_eff[0] * Ue_eff[0].H)

    ckm_tr = compute_ckm_mp(spU_tr, spD_tr)
    ckm_c0 = compute_ckm_mp(spU_c0, spD_c0)

    out = dict(
        mL=spL['masses'], mD_tr=spD_tr['masses'], mU_tr=spU_tr['masses'],
        mD_c0=spD_c0['masses'], mU_c0=spU_c0['masses'],
        rL=sv_ratios(spL['masses']), rD_tr=sv_ratios(spD_tr['masses']), rU_tr=sv_ratios(spU_tr['masses']),
        rD_c0=sv_ratios(spD_c0['masses']), rU_c0=sv_ratios(spU_c0['masses']),
        ckm_tr=ckm_tr, ckm_c0=ckm_c0,
    )
    if also_4x4:
        spL4 = herm_eigs_U_mp(Le4 * Le4.H)
        spD4 = herm_eigs_U_mp(sum((M * M.H for M in De4), mp.zeros(4, 4)))
        spU4 = herm_eigs_U_mp(sum((M * M.H for M in Ue4), mp.zeros(4, 4)))
        def max_rd(sp3, sp4):
            floor = max(sp3['masses'][-1] * mp.mpf('1e-25'), mp.mpf('1e-30'))
            return max(abs(sp3['masses'][k] - sp4['masses'][k]) / max(sp3['masses'][k], floor) for k in range(3))
        rel_diff = max(max_rd(spL, spL4), max_rd(spD_tr, spD4), max_rd(spU_tr, spU4))
        out['rel_diff_4x4'] = float(rel_diff)
    return out

# ==============================================================================
# PART 1 & 2(a): Native (E18, E25, E38, E38) Multi-Storey Weights + Forward Sweep
# ==============================================================================
say("\n" + "=" * 95)
say("PART 1 & 2(a): Forward Structural Sweep in old_label (Symmetric & 10-vs-5bar, n_{E_N}(r), kappa_m, lambda_N)")
say("=" * 95)

# Build structural copy-4 profiles (Copies 1..4 -> mirrors 18, 25, 38, 38), normalized at Copy 3 (=1)
DIST_PROD = {
    18: mp.fprod([LAM[j] for j in range(13, 19)]),
    25: mp.fprod([LAM[j] for j in range(13, 26)]),
    38: mp.fprod([LAM[j] for j in range(13, 39)]),
}
def norm3(v4):
    return [v / v4[2] for v in v4]

TOWER_1D = {
    'flat':          [mp.mpf(1)] * 4,
    'dist_prod':     norm3([DIST_PROD[18], DIST_PROD[25], DIST_PROD[38], DIST_PROD[38]]),
    'dist_sqrt':     norm3([mp.sqrt(DIST_PROD[18]), mp.sqrt(DIST_PROD[25]), mp.sqrt(DIST_PROD[38]), mp.sqrt(DIST_PROD[38])]),
    'dist_sq':       norm3([DIST_PROD[18]**2, DIST_PROD[25]**2, DIST_PROD[38]**2, DIST_PROD[38]**2]),
    'lamN_m12':      norm3([LAM[18]**6, LAM[25]**13, LAM[38]**26, LAM[38]**26]),
    'lamN_m9':       norm3([LAM[18]**9, LAM[25]**16, LAM[38]**29, LAM[38]**29]),
    'lamN_m9_sqrt':  norm3([LAM[18]**(mp.mpf(9)/2), LAM[25]**8, LAM[38]**(mp.mpf(29)/2), LAM[38]**(mp.mpf(29)/2)]),
    'lamN_cox':      norm3([LAM[18]**12, LAM[25]**18, LAM[38]**30, LAM[38]**30]),
    'lam38_sto':     [LAM[38]**(-2), LAM[38]**(-1), mp.mpf(1), mp.mpf(1)],
    'lam38_mir':     [LAM[38]**(-20), LAM[38]**(-13), mp.mpf(1), mp.mpf(1)],
    'kappa_m_38':    [KAPPA_M[11] / KAPPA_M[1], KAPPA_M[7] / KAPPA_M[1], mp.mpf(1), mp.mpf(1)],
    'kappa_m_4':     [KAPPA_M[11] / KAPPA_M[13], KAPPA_M[7] / KAPPA_M[13], mp.mpf(1), KAPPA_M[1] / KAPPA_M[13]],
}
say("  Tower 1D profiles (normalized at Copy 3 = 1):")
for tn, tv in TOWER_1D.items():
    say(f"    {tn:14s}: {[round(float(x), 6) for x in tv]}")

# Per-root n_{E_N}(r) weight builders (invariant under g8 because g8^T Q_bip g8 = Q_std!)
def root_weights_for_copy_list(roots4, ord_nm, mp_map, mode_n):
    rn = ORD[ord_nm]['root_n']
    ke = ORD[ord_nm]['root_keff']
    out = []
    for k_i, r0 in enumerate(roots4):
        N_mir = COPY_MIRROR[k_i + 1]
        r = mp_map[r0]
        nval = rn[N_mir][r]
        n_mp = mp.mpf(nval.numerator) / mp.mpf(nval.denominator)
        N_merc = (2 - n_mp) / n_mp
        if mode_n == 'none':
            out.append(mp.mpf(1))
        elif mode_n == 'nEN':
            out.append(n_mp)
        elif mode_n == 'inv_nEN':
            out.append(1 / n_mp)
        elif mode_n == 'N_EN':
            out.append(N_merc)
        elif mode_n == 'exp_pphi_EN':
            out.append(1 / mp.sqrt(N_merc))
        elif mode_n == 'exp_mphi_EN':
            out.append(mp.sqrt(N_merc))
        elif mode_n == 'inv_keff':
            kv = ke[r]
            out.append(mp.mpf(kv.denominator) / mp.mpf(kv.numerator))
        else:
            raise ValueError(mode_n)
    return out

def make_leg_weights(regime, prof_10, prof_5b, root_mode='none'):
    ord_nm = 'standard' if regime == 'standard' else 'bipartite'
    use_g8 = (regime in ('bipartite_g8_tits', 'bipartite_g8'))
    mp_map = g8_map if use_g8 else {r: r for r in R_LIST}
    s10 = TOWER_1D[prof_10]
    s5b = TOWER_1D[prof_5b]
    def mul4(a, b): return [x * y for x, y in zip(a, b)]
    wL_e = mul4(s5b, root_weights_for_copy_list(Eo_4, ord_nm, mp_map, root_mode))
    wR_e = mul4(s10, root_weights_for_copy_list(ECo_4, ord_nm, mp_map, root_mode))
    wL_d = [mul4(s10, root_weights_for_copy_list(Do_4[c], ord_nm, mp_map, root_mode)) for c in range(3)]
    wR_d = [mul4(s5b, root_weights_for_copy_list(DCo_4[c], ord_nm, mp_map, root_mode)) for c in range(3)]
    wL_u = [mul4(s10, root_weights_for_copy_list(Uo_4[c], ord_nm, mp_map, root_mode)) for c in range(3)]
    wR_u = [mul4(s10, root_weights_for_copy_list(UCo_4[c], ord_nm, mp_map, root_mode)) for c in range(3)]
    return wL_e, wR_e, wL_d, wR_d, wL_u, wR_u

# Structural weight profiles to sweep: (tag, kind, prof_10, prof_5b, root_mode)
WEIGHT_PROFILES = [
    # Symmetric
    ('sym|flat', 'sym', 'flat', 'flat', 'none'),
    ('sym|dist_prod', 'sym', 'dist_prod', 'dist_prod', 'none'),
    ('sym|dist_sqrt', 'sym', 'dist_sqrt', 'dist_sqrt', 'none'),
    ('sym|lamN_m12', 'sym', 'lamN_m12', 'lamN_m12', 'none'),
    ('sym|lamN_m9', 'sym', 'lamN_m9', 'lamN_m9', 'none'),
    ('sym|lamN_cox', 'sym', 'lamN_cox', 'lamN_cox', 'none'),
    ('sym|lam38_sto', 'sym', 'lam38_sto', 'lam38_sto', 'none'),
    ('sym|kappa_m_38', 'sym', 'kappa_m_38', 'kappa_m_38', 'none'),
    ('sym|nEN', 'sym', 'flat', 'flat', 'nEN'),
    ('sym|exp_pphi_EN', 'sym', 'flat', 'flat', 'exp_pphi_EN'),
    ('sym|dist_prod*nEN', 'sym', 'dist_prod', 'dist_prod', 'nEN'),
    ('sym|dist_prod*ephi', 'sym', 'dist_prod', 'dist_prod', 'exp_pphi_EN'),
    ('sym|dist_prod*keff', 'sym', 'dist_prod', 'dist_prod', 'inv_keff'),
    # 10-vs-5bar Asymmetric
    ('asym|dist_prod:flat', 'asym', 'dist_prod', 'flat', 'none'),
    ('asym|dist_prod:sqrt', 'asym', 'dist_prod', 'dist_sqrt', 'none'),
    ('asym|dist_sq:prod', 'asym', 'dist_sq', 'dist_prod', 'none'),
    ('asym|lamN_m9:flat', 'asym', 'lamN_m9', 'flat', 'none'),
    ('asym|lamN_m9:half', 'asym', 'lamN_m9', 'lamN_m9_sqrt', 'none'),
    ('asym|lamN_cox:flat', 'asym', 'lamN_cox', 'flat', 'none'),
    ('asym|lamN_cox:dist_sqrt', 'asym', 'lamN_cox', 'dist_sqrt', 'none'),
    ('asym|dist_sqrt:flat', 'asym', 'dist_sqrt', 'flat', 'none'),
    ('asym|dist_prod:kappa38', 'asym', 'dist_prod', 'kappa_m_38', 'none'),
    ('asym|lamN_m9:sto', 'asym', 'lamN_m9', 'lam38_sto', 'none'),
    ('asym|dist_prod:sqrt*nEN', 'asym', 'dist_prod', 'dist_sqrt', 'nEN'),
    ('asym|dist_prod:sqrt*ephi', 'asym', 'dist_prod', 'dist_sqrt', 'exp_pphi_EN'),
    ('asym|lamN_m9:half*ephi', 'asym', 'lamN_m9', 'lamN_m9_sqrt', 'exp_pphi_EN'),
]

LAMBDA4_SCALES = [
    ('L4=1', mp.mpf(1)),
    ('L4=1711/370', mp.mpf(1711) / 370),
    ('L4=kmax', KAPPA_MAX),
    ('L4=lam38_15', LAM[38]**15),
    ('L4=1711', mp.mpf(1711)),
    ('L4=lam38_29', LAM[38]**29),
]

DIAG_MODES = ['only4_E12sgn', 'TH_3p1_E12']

# Load PDG 2026 & MZ_MEM & PDG CKM guides (ONLY used for guide comparison, never inside forward construction!)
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

MEAS_PDG = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MZ_MEM_MEV = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}
PDG_CKM = dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5)

def fac(a, b):
    return max(a / b, b / a) if (a > 0 and b > 0) else float('inf')

def score_against_guide(rec, M_REF):
    tu = (M_REF['c']/M_REF['u'], M_REF['t']/M_REF['c'])
    td = (M_REF['s']/M_REF['d'], M_REF['b']/M_REF['s'])
    tl = (M_REF['mu']/M_REF['e'], M_REF['tau']/M_REF['mu'])
    ru, rd, rl = rec['rU_tr'], rec['rD_tr'], rec['rL']
    if not (ru and rd and rl):
        return None
    eu = max(fac(ru[0], tu[0]), fac(ru[1], tu[1]))
    ed = max(fac(rd[0], td[0]), fac(rd[1], td[1]))
    el = max(fac(rl[0], tl[0]), fac(rl[1], tl[1]))
    ew6 = max(eu, ed, el)
    # 9-fermion optimal overall scale
    preds = [float(x) for x in rec['mU_tr'] + rec['mD_tr'] + rec['mL']]
    meass = [M_REF['u'], M_REF['c'], M_REF['t'], M_REF['d'], M_REF['s'], M_REF['b'], M_REF['e'], M_REF['mu'], M_REF['tau']]
    sc_opt = math.exp(sum(math.log(p / m) for p, m in zip(preds, meass)) / 9.0)
    ew9 = max(fac(p / sc_opt, m) for p, m in zip(preds, meass))
    ck = rec['ckm_tr']
    if ck is None or ck['abs_J_ckm'] <= 1e-18:
        eckm = float('inf')
    else:
        eckm = max(fac(ck['Vus'], PDG_CKM['Vus']), fac(ck['Vcb'], PDG_CKM['Vcb']), fac(ck['Vub'], PDG_CKM['Vub']), fac(ck['abs_J_ckm'], PDG_CKM['J']))
    return dict(eu=eu, ed=ed, el=el, ew6=ew6, ew9=ew9, eckm=eckm, e_all=max(ew9, eckm))

# Run forward sweep in 'standard', and verify 100% match with 'bipartite_g8_tits' (plus non-invariance check on 'bipartite_g8')
FWD_STD = []
invar_tits_ok = 0
invar_tits_tot = 0
invar_notits_ok = 0
invar_notits_tot = 0

say(f"\n  Sweeping {len(OP_LIST)} pairings x {len(WEIGHT_PROFILES)} weight profiles x {len(DIAG_MODES)} diag modes x {len(LAMBDA4_SCALES)} Lambda4 scales = {len(OP_LIST)*len(WEIGHT_PROFILES)*len(DIAG_MODES)*len(LAMBDA4_SCALES)} models...")
for op_nm in OP_LIST:
    for (wtag, wkind, p10, p5b, rmode) in WEIGHT_PROFILES:
        w_std = make_leg_weights('standard', p10, p5b, rmode)
        w_tits = make_leg_weights('bipartite_g8_tits', p10, p5b, rmode)
        for dmode in DIAG_MODES:
            for (l4_nm, l4_val) in LAMBDA4_SCALES:
                check_4x4 = (l4_nm in ('L4=kmax', 'L4=lam38_29') and op_nm in ('base', 'I', 'K8inv', 'Q18_skew', '13_J13'))
                res_s = assemble_and_eval_4x4(RAW_MATS['standard'][op_nm], 'standard', *w_std, dmode, l4_val, lam4_is_rel=True, also_4x4=check_4x4)
                # Verify Tits invariance on representative subset + all pairings/profiles at L4=kmax & L4=lam38_29
                if l4_nm in ('L4=kmax', 'L4=lam38_29'):
                    res_t = assemble_and_eval_4x4(RAW_MATS['bipartite_g8_tits'][op_nm], 'bipartite_g8_tits', *w_tits, dmode, l4_val, lam4_is_rel=True, also_4x4=False)
                    invar_tits_tot += 1
                    m_ok = all(
                        abs(res_s[k][i] - res_t[k][i]) <= mp.mpf('1e-18') * max(mp.mpf(1), res_s[k][-1])
                        for k in ('mL', 'mD_tr', 'mU_tr') for i in range(3)
                    )
                    c_ok = True
                    if res_s['ckm_tr'] is not None and res_t['ckm_tr'] is not None:
                        c_ok = max(abs(res_s['ckm_tr'][ck] - res_t['ckm_tr'][ck]) for ck in ('Vus', 'Vcb', 'Vub', 'abs_J_ckm')) < 1e-12
                    if m_ok and c_ok:
                        invar_tits_ok += 1
                    # Also check non-Tits bipartite_g8 on a smaller slice
                    if wtag in ('sym|flat', 'sym|dist_prod', 'asym|dist_prod:sqrt') and dmode == 'only4_E12sgn' and l4_nm == 'L4=kmax':
                        w_nt = make_leg_weights('bipartite_g8', p10, p5b, rmode)
                        res_nt = assemble_and_eval_4x4(RAW_MATS['bipartite_g8'][op_nm], 'bipartite_g8', *w_nt, dmode, l4_val, lam4_is_rel=True)
                        invar_notits_tot += 1
                        if all(abs(res_s['mL'][i] - res_nt['mL'][i]) <= mp.mpf('1e-12') for i in range(3)):
                            invar_notits_ok += 1

                dh_u = bool(res_s['rU_tr'] and res_s['rU_tr'][0] >= 10.0 and res_s['rU_tr'][1] >= 10.0)
                dh_d = bool(res_s['rD_tr'] and res_s['rD_tr'][0] >= 10.0 and res_s['rD_tr'][1] >= 10.0)
                dh_l = bool(res_s['rL'] and res_s['rL'][0] >= 10.0 and res_s['rL'][1] >= 10.0)
                dh_all = dh_u and dh_d and dh_l
                ck = res_s['ckm_tr']
                ck_hier = bool(ck and ck['Vub'] < ck['Vcb'] < ck['Vus'] and 1e-6 <= ck['abs_J_ckm'] <= 1e-3)
                g_pdg = score_against_guide(res_s, MEAS_PDG)
                g_mz = score_against_guide(res_s, MZ_MEM_MEV)
                FWD_STD.append(dict(
                    op=op_nm, wtag=wtag, wkind=wkind, dmode=dmode, l4=l4_nm,
                    rU=res_s['rU_tr'], rD=res_s['rD_tr'], rL=res_s['rL'],
                    mU=[float(x) for x in res_s['mU_tr']], mD=[float(x) for x in res_s['mD_tr']], mL=[float(x) for x in res_s['mL']],
                    ckm=ck, dh=(dh_u, dh_d, dh_l, dh_all), ck_hier=ck_hier,
                    g_pdg=g_pdg, g_mz=g_mz, rel_diff_4x4=res_s.get('rel_diff_4x4'),
                ))

say(f"  Forward sweep done ({len(FWD_STD)} models, {time.time()-T0:.1f}s).")
say(f"  ORDER INVARIANCE CHECK: standard == bipartite_g8_tits on {invar_tits_ok}/{invar_tits_tot} models (100% expected); standard == bipartite_g8 (no eta(h)) on {invar_notits_ok}/{invar_notits_tot}.")
assert invar_tits_ok == invar_tits_tot

# Summarize double hierarchy and Schur vs 4x4
n_tot = len(FWD_STD)
n_dh_u = sum(1 for r in FWD_STD if r['dh'][0])
n_dh_d = sum(1 for r in FWD_STD if r['dh'][1])
n_dh_l = sum(1 for r in FWD_STD if r['dh'][2])
n_dh_all = sum(1 for r in FWD_STD if r['dh'][3])
n_ck_hier = sum(1 for r in FWD_STD if r['ck_hier'])
n_dh_ck = sum(1 for r in FWD_STD if r['dh'][3] and r['ck_hier'])
say(f"\n2a. Forward Structural Summary (out of {n_tot} models):")
say(f"  Double hierarchy (m2/m1>=10 & m3/m2>=10): U={n_dh_u}, D={n_dh_d}, L={n_dh_l}, ALL_3={n_dh_all} ({100*n_dh_all/n_tot:.1f}%)")
say(f"  Hierarchical CKM (|Vub|<|Vcb|<|Vus| & 1e-6<=|J|<=1e-3): {n_ck_hier} | BOTH ALL_3 double-hier AND hier CKM: {n_dh_ck}")

for dm in DIAG_MODES:
    sub = [r for r in FWD_STD if r['dmode'] == dm]
    say(f"    diag={dm:14s}: ALL_3_dh={sum(1 for r in sub if r['dh'][3])}/{len(sub)}, hier_CKM={sum(1 for r in sub if r['ck_hier'])}, both={sum(1 for r in sub if r['dh'][3] and r['ck_hier'])}")
    for l4n, _ in LAMBDA4_SCALES:
        sub_l = [r for r in sub if r['l4'] == l4n]
        say(f"      {l4n:12s}: ALL_3_dh={sum(1 for r in sub_l if r['dh'][3]):3d}/{len(sub_l)}, both={sum(1 for r in sub_l if r['dh'][3] and r['ck_hier']):3d}")

diffs_kmax = [r['rel_diff_4x4'] for r in FWD_STD if r['rel_diff_4x4'] is not None and r['l4'] == 'L4=kmax']
diffs_l29 = [r['rel_diff_4x4'] for r in FWD_STD if r['rel_diff_4x4'] is not None and r['l4'] == 'L4=lam38_29']
say(f"  Schur 3x3 vs Full 4x4 light-3 max rel diff: L4=kmax -> {max(diffs_kmax):.3e}; L4=lam38_29 -> {max(diffs_l29):.3e}")

# Forward Guide Comparison
say("\n  Forward Guide Comparison (PDG 2026 & MZ_MEM + PDG CKM):")
for gkey, glbl in (('g_pdg', 'PDG'), ('g_mz', 'MZ_MEM')):
    valid = [r for r in FWD_STD if r[gkey] is not None]
    pass_6_13 = [r for r in valid if r[gkey]['ew6'] <= 1.3]
    pass_9_13 = [r for r in valid if r[gkey]['ew9'] <= 1.3]
    pass_all_2 = [r for r in valid if r[gkey]['e_all'] <= 2.0]
    best_6 = min(valid, key=lambda r: r[gkey]['ew6'])
    best_9 = min(valid, key=lambda r: r[gkey]['ew9'])
    best_all = min(valid, key=lambda r: r[gkey]['e_all'])
    say(f"  [{glbl}] valid={len(valid)} | 6-ratios<=1.3x: {len(pass_6_13)} | 9-masses<=1.3x: {len(pass_9_13)} | 9-masses+CKM<=2.0x: {len(pass_all_2)}")
    for lbl, b in (('Best 6-ratios', best_6), ('Best 9-masses', best_9), ('Best 9+CKM   ', best_all)):
        g = b[gkey]; ck = b['ckm']
        cks = f"V=({ck['Vus']:.4f},{ck['Vcb']:.4f},{ck['Vub']:.5f}) J={ck['J_ckm']:+.3e}" if ck else "no-CKM"
        say(f"    {lbl}: ew6={g['ew6']:.2f}x ew9={g['ew9']:.2f}x eckm={g['eckm']:.2f}x | {b['op']} | {b['wtag']} | {b['dmode']} | {b['l4']} | U={tuple(round(z,2) for z in b['rU'][:2])} D={tuple(round(z,2) for z in b['rD'][:2])} L={tuple(round(z,2) for z in b['rL'][:2])} | {cks}")
    # Also best symmetric vs best asymmetric
    for wk in ('sym', 'asym'):
        sub_wk = [r for r in valid if r['wkind'] == wk]
        bw = min(sub_wk, key=lambda r: r[gkey]['ew6'])
        say(f"    Best {wk:4s} 6-ratios: ew6={bw[gkey]['ew6']:.2f}x (eu={bw[gkey]['eu']:.2f}, ed={bw[gkey]['ed']:.2f}, el={bw[gkey]['el']:.2f}) | {bw['op']} | {bw['wtag']} | {bw['dmode']} | {bw['l4']}")

# ==============================================================================
# PART 2(b): DEDUCTIVE INVERSION — Solving for Exact (S_1, S_2, S_3, Lambda_4)
# ==============================================================================
say("\n" + "=" * 95)
say("PART 2(b): DEDUCTIVE INVERSION — Solving for (S_1, S_2, S_3, Lambda_4) in Shared & 10-vs-5bar")
say("=" * 95)

# Fast complex128 raw matrices for scipy search, followed by exact 70-dps mpmath verification!
def mp_to_np(M):
    return np.array([[complex(float(mp.re(M[i, j])), float(mp.im(M[i, j]))) for j in range(M.cols)] for i in range(M.rows)], dtype=np.complex128)

RAW_NP = {}
for op_nm in OP_LIST:
    if op_nm == 'base': continue
    rm = RAW_MATS['standard'][op_nm]
    RAW_NP[op_nm] = dict(
        e=mp_to_np(rm['e']),
        d=[mp_to_np(m) for m in rm['d']],
        u=[mp_to_np(m) for m in rm['u']],
    )
# Include base too
RAW_NP['base'] = dict(
    e=mp_to_np(RAW_MATS['standard']['base']['e']),
    d=[mp_to_np(m) for m in RAW_MATS['standard']['base']['d']],
    u=[mp_to_np(m) for m in RAW_MATS['standard']['base']['u']],
)

def fast_eval_np(op_nm, dmode, s1_10, s2_10, s1_5b, s2_5b, r3_5_10, xi4_u, xi4_d):
    """Fast Schur 3x3 evaluation in numpy (with S3_10 = 1, S3_5b = r3_5_10)."""
    rn = RAW_NP[op_nm]
    s_10 = np.array([s1_10, s2_10, 1.0])
    s_5b = np.array([s1_5b * r3_5_10, s2_5b * r3_5_10, r3_5_10])

    def eff_block(Mraw, wL, wR, e12_s, xi4):
        M3 = np.outer(wL, wR) * Mraw[:3, :3]
        if dmode == 'TH_3p1_E12':
            for i in range(3):
                M3[i, i] = -e12_s[i] * wL[i] * wR[i]
        elif dmode == 'only4_E12sgn':
            for i in range(3):
                M3[i, i] = 0.0
        # Schur: - (wL[i] * Mraw[i,3]) * (Mraw[3,j] * wR[j]) * xi4 / e12_s[3]
        vL = wL * Mraw[:3, 3]
        vR = Mraw[3, :3] * wR
        M3 = M3 - (xi4 / e12_s[3]) * np.outer(vL, vR)
        return M3

    Le = eff_block(rn['e'], s_5b, s_10, E12_SGN['e'], xi4_d)
    Ge = Le @ Le.conj().T
    Ge = 0.5 * (Ge + Ge.conj().T)
    evL, _ = np.linalg.eigh(Ge)
    mL = np.sqrt(np.maximum(0.0, evL))

    GD = np.zeros((3, 3), dtype=np.complex128)
    GU = np.zeros((3, 3), dtype=np.complex128)
    for c in range(3):
        Md = eff_block(rn['d'][c], s_10, s_5b, E12_SGN['d'][c], xi4_d)
        Mu = eff_block(rn['u'][c], s_10, s_10, E12_SGN['u'][c], xi4_u)
        GD += Md @ Md.conj().T
        GU += Mu @ Mu.conj().T
    GD = 0.5 * (GD + GD.conj().T)
    GU = 0.5 * (GU + GU.conj().T)
    evD, UD = np.linalg.eigh(GD)
    evU, UU = np.linalg.eigh(GU)
    mD = np.sqrt(np.maximum(0.0, evD))
    mU = np.sqrt(np.maximum(0.0, evU))

    V = UU.conj().T @ UD
    J_ckm = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    return mU, mD, mL, float(abs(V[0, 1])), float(abs(V[1, 2])), float(abs(V[0, 2])), J_ckm

def make_targets(M_REF):
    return dict(
        rU1=M_REF['c']/M_REF['u'], rU2=M_REF['t']/M_REF['c'],
        rD1=M_REF['s']/M_REF['d'], rD2=M_REF['b']/M_REF['s'],
        rL1=M_REF['mu']/M_REF['e'], rL2=M_REF['tau']/M_REF['mu'],
        rbt=M_REF['b']/M_REF['t'], rtb=M_REF['tau']/M_REF['b'],
        Vus=PDG_CKM['Vus'], Vcb=PDG_CKM['Vcb'], Vub=PDG_CKM['Vub'], J=PDG_CKM['J'],
    )

def resid_fn(p, op_nm, dmode, inv_mode, tgt_mode, tgts):
    # p parameterization in log space
    if inv_mode == 'shared':
        # p = [ln_s1, ln_s2, ln_xi4]
        s1_10 = s1_5b = math.exp(p[0])
        s2_10 = s2_5b = math.exp(p[1])
        r3_5_10 = 1.0
        xi4_u = xi4_d = math.exp(p[2])
    elif inv_mode == 'asym_rel':
        # shared xi4 = 1/Lambda4_tilde: p = [ln_s1_10, ln_s2_10, ln_s1_5b, ln_s2_5b, ln_r3, ln_xi4]
        s1_10 = math.exp(p[0]); s2_10 = math.exp(p[1])
        s1_5b = math.exp(p[2]); s2_5b = math.exp(p[3])
        r3_5_10 = math.exp(p[4])
        xi4_u = xi4_d = math.exp(p[5])
    elif inv_mode == 'asym_absL4':
        # bare M44 = Lambda4 (so xi4_u = 1/Lambda4, xi4_d = r3/Lambda4): p = [ln_s1_10, ln_s2_10, ln_s1_5b, ln_s2_5b, ln_r3, ln_xi4_u]
        s1_10 = math.exp(p[0]); s2_10 = math.exp(p[1])
        s1_5b = math.exp(p[2]); s2_5b = math.exp(p[3])
        r3_5_10 = math.exp(p[4])
        xi4_u = math.exp(p[5])
        xi4_d = r3_5_10 * xi4_u
    elif inv_mode == 'asym_free4':
        # separate xi4_u, xi4_d (e.g. S4_5b != S4_10): p = [ln_s1_10, ln_s2_10, ln_s1_5b, ln_s2_5b, ln_r3, ln_xi4_u, ln_xi4_d]
        s1_10 = math.exp(p[0]); s2_10 = math.exp(p[1])
        s1_5b = math.exp(p[2]); s2_5b = math.exp(p[3])
        r3_5_10 = math.exp(p[4])
        xi4_u = math.exp(p[5]); xi4_d = math.exp(p[6])
    else:
        raise ValueError(inv_mode)

    mU, mD, mL, Vus, Vcb, Vub, J_ckm = fast_eval_np(op_nm, dmode, s1_10, s2_10, s1_5b, s2_5b, r3_5_10, xi4_u, xi4_d)
    eps_f = 1e-30
    res = [
        math.log(max(mU[1]/max(mU[0], eps_f), eps_f) / tgts['rU1']),
        math.log(max(mU[2]/max(mU[1], eps_f), eps_f) / tgts['rU2']),
        math.log(max(mD[1]/max(mD[0], eps_f), eps_f) / tgts['rD1']),
        math.log(max(mD[2]/max(mD[1], eps_f), eps_f) / tgts['rD2']),
        math.log(max(mL[1]/max(mL[0], eps_f), eps_f) / tgts['rL1']),
        math.log(max(mL[2]/max(mL[1], eps_f), eps_f) / tgts['rL2']),
    ]
    if tgt_mode in ('full12', 'masses8'):
        res += [
            math.log(max(mD[2]/max(mU[2], eps_f), eps_f) / tgts['rbt']),
            math.log(max(mL[2]/max(mD[2], eps_f), eps_f) / tgts['rtb']),
        ]
    if tgt_mode in ('full12', 'within6_ckm'):
        res += [
            math.log(max(Vus, eps_f) / tgts['Vus']),
            math.log(max(Vcb, eps_f) / tgts['Vcb']),
            math.log(max(Vub, eps_f) / tgts['Vub']),
            math.log(max(abs(J_ckm), eps_f) / tgts['J']),
        ]
    return np.array(res)

def solve_inversion(op_nm, dmode, inv_mode, tgt_mode, tgts, seed=42):
    rng = np.random.default_rng(seed)
    if inv_mode == 'shared':
        bounds = [(-10.0, 2.0), (-8.0, 2.0), (-12.0, 4.0)]
        inits = [[-5.6, -2.6, 0.0], [-5.5, -2.5, -3.0], [-4.0, -2.0, -7.0], [-3.0, -1.5, 1.0]]
    elif inv_mode in ('asym_rel', 'asym_absL4'):
        bounds = [(-9.0, 2.0), (-7.0, 2.0), (-9.0, 4.0), (-7.0, 4.0), (-7.0, 2.0), (-12.0, 4.0)]
        inits = [
            [-5.6, -2.6, -1.0, -1.0, -3.5, 0.0],
            [-5.6, -2.6, 0.0, 0.0, -4.0, -3.0],
            [-3.5, -2.0, -3.5, -2.0, -4.0, 0.0],
            [-4.0, -2.5, -1.0, -2.0, -3.8, -5.0],
        ]
    else:
        bounds = [(-9.0, 2.0), (-7.0, 2.0), (-9.0, 4.0), (-7.0, 4.0), (-7.0, 2.0), (-12.0, 4.0), (-12.0, 4.0)]
        inits = [[-5.6, -2.6, -1.0, -1.0, -3.5, 0.0, 0.0], [-4.0, -2.5, -1.0, -2.0, -3.8, -4.0, 0.0]]

    for _ in range(8):
        inits.append([float(rng.uniform(lo, hi)) for (lo, hi) in bounds])

    lo_b = [b[0] for b in bounds]; hi_b = [b[1] for b in bounds]
    best = None
    for x0 in inits:
        try:
            sol = least_squares(resid_fn, x0, args=(op_nm, dmode, inv_mode, tgt_mode, tgts), bounds=(lo_b, hi_b), max_nfev=800, xtol=1e-11, ftol=1e-11)
            max_err = float(np.max(np.abs(sol.fun)))
            rms = float(np.sqrt(np.mean(sol.fun**2)))
            if best is None or max_err < best['max_log_err']:
                best = dict(x=sol.x, max_log_err=max_err, rms=rms)
        except Exception:
            pass
    # Also run 1 quick differential_evolution on the key pairings/modes to avoid local minima
    if op_nm in ('I', 'K8inv', 'ImK8inv', 'Q18_skew', 'Q25_skew', '13_J13', 'K8inv_plus_13J13'):
        def obj_de(p):
            r = resid_fn(p, op_nm, dmode, inv_mode, tgt_mode, tgts)
            return float(np.sum(r**2))
        de = differential_evolution(obj_de, bounds, maxiter=120, popsize=10, seed=seed, polish=True, tol=1e-8)
        sol = least_squares(resid_fn, de.x, args=(op_nm, dmode, inv_mode, tgt_mode, tgts), bounds=(lo_b, hi_b), max_nfev=1200, xtol=1e-12, ftol=1e-12)
        max_err = float(np.max(np.abs(sol.fun)))
        rms = float(np.sqrt(np.mean(sol.fun**2)))
        if best is None or max_err < best['max_log_err']:
            best = dict(x=sol.x, max_log_err=max_err, rms=rms)
    return best

def verify_inversion_70dps(op_nm, dmode, inv_mode, x_sol, tgts):
    """Re-verify the scipy solution at 70-dps mpmath (both Schur 3x3 and full 4x4)."""
    if inv_mode == 'shared':
        s1_10 = s1_5b = mp.exp(mp.mpf(float(x_sol[0])))
        s2_10 = s2_5b = mp.exp(mp.mpf(float(x_sol[1])))
        r3_5_10 = mp.mpf(1)
        xi4_u = xi4_d = mp.exp(mp.mpf(float(x_sol[2])))
    elif inv_mode == 'asym_rel':
        s1_10 = mp.exp(mp.mpf(float(x_sol[0]))); s2_10 = mp.exp(mp.mpf(float(x_sol[1])))
        s1_5b = mp.exp(mp.mpf(float(x_sol[2]))); s2_5b = mp.exp(mp.mpf(float(x_sol[3])))
        r3_5_10 = mp.exp(mp.mpf(float(x_sol[4])))
        xi4_u = xi4_d = mp.exp(mp.mpf(float(x_sol[5])))
    elif inv_mode == 'asym_absL4':
        s1_10 = mp.exp(mp.mpf(float(x_sol[0]))); s2_10 = mp.exp(mp.mpf(float(x_sol[1])))
        s1_5b = mp.exp(mp.mpf(float(x_sol[2]))); s2_5b = mp.exp(mp.mpf(float(x_sol[3])))
        r3_5_10 = mp.exp(mp.mpf(float(x_sol[4])))
        xi4_u = mp.exp(mp.mpf(float(x_sol[5])))
        xi4_d = r3_5_10 * xi4_u
    else:
        s1_10 = mp.exp(mp.mpf(float(x_sol[0]))); s2_10 = mp.exp(mp.mpf(float(x_sol[1])))
        s1_5b = mp.exp(mp.mpf(float(x_sol[2]))); s2_5b = mp.exp(mp.mpf(float(x_sol[3])))
        r3_5_10 = mp.exp(mp.mpf(float(x_sol[4])))
        xi4_u = mp.exp(mp.mpf(float(x_sol[5]))); xi4_d = mp.exp(mp.mpf(float(x_sol[6])))

    # Evaluate using S4_10 = 1, S4_5b = r3_5_10, and M44_u = 1/xi4_u, M44_d = M44_e = r3_5_10/xi4_d
    wL_e = [s1_5b * r3_5_10, s2_5b * r3_5_10, r3_5_10, r3_5_10]
    wR_e = [s1_10, s2_10, mp.mpf(1), mp.mpf(1)]
    wL_d = [[s1_10, s2_10, mp.mpf(1), mp.mpf(1)] for _ in range(3)]
    wR_d = [[s1_5b * r3_5_10, s2_5b * r3_5_10, r3_5_10, r3_5_10] for _ in range(3)]
    wL_u = [[s1_10, s2_10, mp.mpf(1), mp.mpf(1)] for _ in range(3)]
    wR_u = [[s1_10, s2_10, mp.mpf(1), mp.mpf(1)] for _ in range(3)]

    raw = RAW_MATS['standard'][op_nm]
    def build_one(Mraw, wL, wR, e12_sgns, lam4_abs):
        M4 = mp.zeros(4, 4)
        for i in range(4):
            for j in range(4):
                if i != j:
                    M4[i, j] = wL[i] * wR[j] * Mraw[i, j]
        if dmode == 'TH_3p1_E12':
            for i in range(3):
                M4[i, i] = -e12_sgns[i] * wL[i] * wR[i]
        M4[3, 3] = e12_sgns[3] * lam4_abs
        return M4

    lam4_u = 1 / xi4_u
    lam4_d = r3_5_10 / xi4_d
    Le4 = build_one(raw['e'], wL_e, wR_e, E12_SGN['e'], lam4_d)
    De4 = [build_one(raw['d'][c], wL_d[c], wR_d[c], E12_SGN['d'][c], lam4_d) for c in range(3)]
    Ue4 = [build_one(raw['u'][c], wL_u[c], wR_u[c], E12_SGN['u'][c], lam4_u) for c in range(3)]

    spL = herm_eigs_U_mp(schur_3x3(Le4) * schur_3x3(Le4).H)
    spD = herm_eigs_U_mp(sum((schur_3x3(M) * schur_3x3(M).H for M in De4), mp.zeros(3, 3)))
    spU = herm_eigs_U_mp(sum((schur_3x3(M) * schur_3x3(M).H for M in Ue4), mp.zeros(3, 3)))
    ckm = compute_ckm_mp(spU, spD)

    # Also full 4x4 check
    spL4 = herm_eigs_U_mp(Le4 * Le4.H)
    spD4 = herm_eigs_U_mp(sum((M * M.H for M in De4), mp.zeros(4, 4)))
    spU4 = herm_eigs_U_mp(sum((M * M.H for M in Ue4), mp.zeros(4, 4)))
    def max_rd(sp3, sp4):
        floor = max(sp3['masses'][-1] * mp.mpf('1e-25'), mp.mpf('1e-30'))
        return max(abs(sp3['masses'][k] - sp4['masses'][k]) / max(sp3['masses'][k], floor) for k in range(3))
    diff_4x4 = max(max_rd(spL, spL4), max_rd(spD, spD4), max_rd(spU, spU4))

    mU, mD, mL = spU['masses'], spD['masses'], spL['masses']
    rU = (float(mU[1]/mU[0]), float(mU[2]/mU[1]))
    rD = (float(mD[1]/mD[0]), float(mD[2]/mD[1]))
    rL = (float(mL[1]/mL[0]), float(mL[2]/mL[1]))
    rbt = float(mD[2]/mU[2]); rtb = float(mL[2]/mD[2])
    errs = dict(
        U1=fac(rU[0], tgts['rU1']), U2=fac(rU[1], tgts['rU2']),
        D1=fac(rD[0], tgts['rD1']), D2=fac(rD[1], tgts['rD2']),
        L1=fac(rL[0], tgts['rL1']), L2=fac(rL[1], tgts['rL2']),
        bt=fac(rbt, tgts['rbt']), tb=fac(rtb, tgts['rtb']),
        Vus=fac(ckm['Vus'], tgts['Vus']) if ckm else float('inf'),
        Vcb=fac(ckm['Vcb'], tgts['Vcb']) if ckm else float('inf'),
        Vub=fac(ckm['Vub'], tgts['Vub']) if ckm else float('inf'),
        J=fac(ckm['abs_J_ckm'], tgts['J']) if (ckm and ckm['abs_J_ckm'] > 0) else float('inf'),
    )
    max_f_within = max(errs['U1'], errs['U2'], errs['D1'], errs['D2'], errs['L1'], errs['L2'])
    max_f_masses8 = max(max_f_within, errs['bt'], errs['tb'])
    max_f_ckm = max(errs['Vus'], errs['Vcb'], errs['Vub'], errs['J'])
    max_f_all12 = max(max_f_masses8, max_f_ckm)
    max_f_within_ckm = max(max_f_within, max_f_ckm)

    # Express log ratios in units of ln(lambda_18), ln(lambda_25), ln(lambda_38)
    def in_units(ln_val):
        lv = mp.mpf(ln_val)
        return dict(
            val=float(lv),
            u18=float(lv / LN_LAM[18]),
            u25=float(lv / LN_LAM[25]),
            u38=float(lv / LN_LAM[38]),
        )
    logs = dict(
        ln_S3_S1_10=in_units(-float(x_sol[0])),
        ln_S3_S2_10=in_units(-float(x_sol[1])),
        ln_S2_S1_10=in_units(float(x_sol[1] - x_sol[0])),
        ln_S3_S1_5b=in_units(-(float(x_sol[0]) if inv_mode == 'shared' else float(x_sol[2]))),
        ln_S3_S2_5b=in_units(-(float(x_sol[1]) if inv_mode == 'shared' else float(x_sol[3]))),
        ln_S2_S1_5b=in_units((float(x_sol[1]) - float(x_sol[0])) if inv_mode == 'shared' else (float(x_sol[3]) - float(x_sol[2]))),
        ln_r3_10_5b=in_units(0.0 if inv_mode == 'shared' else -float(x_sol[4])),
        ln_Lam4_u=in_units(-float(x_sol[2] if inv_mode == 'shared' else x_sol[5])),
        ln_Lam4_d=in_units(float(mp.log(lam4_d))),
    )
    return dict(
        op=op_nm, dmode=dmode, inv_mode=inv_mode,
        params=dict(
            S1_10=float(s1_10), S2_10=float(s2_10), S1_5b=float(s1_5b), S2_5b=float(s2_5b),
            r3_5_10=float(r3_5_10), Lam4_u=float(lam4_u), Lam4_d=float(lam4_d),
        ),
        logs=logs,
        rU=rU, rD=rD, rL=rL, rbt=rbt, rtb=rtb, ckm=ckm,
        errs=errs,
        max_f_within=max_f_within, max_f_masses8=max_f_masses8,
        max_f_ckm=max_f_ckm, max_f_within_ckm=max_f_within_ckm, max_f_all12=max_f_all12,
        diff_4x4=float(diff_4x4),
    )

TGTS_ALL = {'PDG': make_targets(MEAS_PDG), 'MZ_MEM': make_targets(MZ_MEM_MEV)}
INV_OPS = ['base', 'I', 'K8inv', 'ImK8inv', 'Q18', 'Q18_skew', 'Q25', 'Q25_skew', '13_J13', 'I_plus_13J13', 'K8inv_plus_13J13']
INV_MODES = ['shared', 'asym_rel', 'asym_absL4', 'asym_free4']
TGT_MODES = ['full12', 'within6_ckm', 'masses8']

INV_RESULTS = {}
for tname, tgts in TGTS_ALL.items():
    say(f"\n--- Deductive Inversion against {tname} + PDG_CKM ---")
    INV_RESULTS[tname] = {}
    for tgt_mode in TGT_MODES:
        INV_RESULTS[tname][tgt_mode] = {}
        for inv_mode in INV_MODES:
            cands = []
            for op_nm in INV_OPS:
                for dmode in DIAG_MODES:
                    if op_nm == 'base' and tgt_mode != 'masses8':
                        continue
                    sol = solve_inversion(op_nm, dmode, inv_mode, tgt_mode, tgts, seed=2020)
                    if sol is not None:
                        ver = verify_inversion_70dps(op_nm, dmode, inv_mode, sol['x'], tgts)
                        key_err = dict(full12='max_f_all12', within6_ckm='max_f_within_ckm', masses8='max_f_masses8')[tgt_mode]
                        cands.append((ver[key_err], ver))
            cands.sort(key=lambda t: t[0])
            INV_RESULTS[tname][tgt_mode][inv_mode] = [c[1] for c in cands[:5]]
            b_err, bv = cands[0]
            ck = bv['ckm']
            cks = f"V=({ck['Vus']:.4f},{ck['Vcb']:.4f},{ck['Vub']:.5f}) J={ck['J_ckm']:+.3e}" if ck else "no-CKM"
            lg = bv['logs']
            say(f"  [{tgt_mode:11s} | {inv_mode:10s}] BEST maxF={b_err:6.3f}x | {bv['op']:16s} {bv['dmode']:12s} | "
                f"exps_38(10: {lg['ln_S3_S2_10']['u38']:.2f}, {lg['ln_S2_S1_10']['u38']:.2f} | 5b: {lg['ln_S3_S2_5b']['u38']:.2f}, {lg['ln_S2_S1_5b']['u38']:.2f} | L4u:{lg['ln_Lam4_u']['u38']:.2f}) | "
                f"within={bv['max_f_within']:.2f}x m8={bv['max_f_masses8']:.2f}x ckm={bv['max_f_ckm']:.2f}x | {cks}")

# Print detailed breakdown of the overall best full12 and within6_ckm solutions
say("\n--- Detailed Top Deductive Solutions (70-dps verified, Schur vs 4x4, Exponents in ln(lam_18), ln(lam_25), ln(lam_38)) ---")
for tname in ('MZ_MEM', 'PDG'):
    for tgt_mode in ('full12', 'within6_ckm', 'masses8'):
        for inv_mode in ('shared', 'asym_rel', 'asym_absL4', 'asym_free4'):
            bv = INV_RESULTS[tname][tgt_mode][inv_mode][0]
            if inv_mode == 'shared' or bv is INV_RESULTS[tname][tgt_mode][inv_mode][0]:
                lg = bv['logs']
                say(f"\n  [{tname} | {tgt_mode} | {inv_mode}] {bv['op']} ({bv['dmode']}) | diff_4x4={bv['diff_4x4']:.2e}")
                say(f"    Ratios pred: U=({bv['rU'][0]:.2f}, {bv['rU'][1]:.2f}), D=({bv['rD'][0]:.2f}, {bv['rD'][1]:.2f}), L=({bv['rL'][0]:.2f}, {bv['rL'][1]:.2f}), b/t={bv['rbt']:.4f}, tau/b={bv['rtb']:.4f}")
                if bv['ckm']:
                    ck = bv['ckm']
                    say(f"    CKM pred: |Vus|={ck['Vus']:.5f}, |Vcb|={ck['Vcb']:.5f}, |Vub|={ck['Vub']:.6f}, J={ck['J_ckm']:+.4e}")
                say(f"    Factor errors: { {k: round(v, 3) for k, v in bv['errs'].items()} }")
                say(f"    Exponents (u18, u25, u38):")
                for lk in ('ln_S3_S1_10', 'ln_S3_S2_10', 'ln_S2_S1_10', 'ln_S3_S1_5b', 'ln_S3_S2_5b', 'ln_S2_S1_5b', 'ln_r3_10_5b', 'ln_Lam4_u', 'ln_Lam4_d'):
                    d = lg[lk]
                    say(f"      {lk:12s}: ln={d['val']:+7.4f} | /lam18={d['u18']:+7.3f} | /lam25={d['u25']:+7.3f} | /lam38={d['u38']:+7.3f}")

# Save out.txt and results.json
RESULTS = {
    'lambdas': {str(n): nf(LAM[n], 25) for n in (18, 25, 38)},
    'ln_lambdas': {str(n): nf(LN_LAM[n], 25) for n in (18, 25, 38)},
    'kappa_m': {str(m): nf(v, 20) for m, v in KAPPA_M.items()},
    'invariance': {
        'tits_match': invar_tits_ok, 'tits_total': invar_tits_tot,
        'no_tits_match': invar_notits_ok, 'no_tits_total': invar_notits_tot,
    },
    'forward_summary': {
        'total_models': n_tot,
        'double_hier': {'U': n_dh_u, 'D': n_dh_d, 'L': n_dh_l, 'ALL3': n_dh_all},
        'hier_ckm': n_ck_hier,
        'both_dh_and_ckm': n_dh_ck,
        'schur_4x4_max_diff': {'L4=kmax': max(diffs_kmax), 'L4=lam38_29': max(diffs_l29)},
        'best_pdg': min([r for r in FWD_STD if r['g_pdg']], key=lambda r: r['g_pdg']['e_all']),
        'best_mz': min([r for r in FWD_STD if r['g_mz']], key=lambda r: r['g_mz']['e_all']),
        'best_pdg_6': min([r for r in FWD_STD if r['g_pdg']], key=lambda r: r['g_pdg']['ew6']),
        'best_mz_6': min([r for r in FWD_STD if r['g_mz']], key=lambda r: r['g_mz']['ew6']),
    },
    'deductive_inversion': INV_RESULTS,
    'elapsed_s': round(time.time() - T0, 2),
}

say(f"\nTotal elapsed: {time.time() - T0:.1f}s")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2020/out.txt and sims/run2020/results.json.")
