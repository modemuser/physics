"""Run 2019: Higgs = neutrino same-slot constraint (CRY-1627, CRY-1694) inside the
g8_tilde-invariant 4-part Hermitian identity h_O(a,b) = <a, O b> + i <a, O J b>.

1. Exact neutral 40x40 Dirac/Majorana bracket block (10 L^0 + 10 Lbar^0 + 20 S_20)
   with O in {I, K8^-1, Q13, Q18, Q25} + J13 and multi-storey place/storey weights,
   across standard and bipartite orders (fixed and full Tits lift g8_tilde).
   Exact algebraic rank in Q[u]/<MIN_U> & Q[i], plus 70-dps Hermitian SVD.
2. Natural joining-root weights v(h) on the 10 L^0 slots selected by lightest
   eigenstates / nullspace / Schur complement over S_20 (both M_SS=0 and M_SS!=0).
3. Light neutrino mass-squared ratio Dm21^2 / Dm31^2 and U_PMNS = U_e^dagger U_nu.
4. Plug neutral-selected v(h) straight into charged-fermion plain 5-2 Part 4
   (u,c,t, d,s,b, e,mu,tau + CKM + J_CKM) with NO arbitrary fitting.

Exact arithmetic: Q[u]/<u^8 - 7u^6 + 14u^4 - 8u^2 + 1>, Q(phi), Q(lambda_n),
SymPy Rationals; 70-dps mpmath for eigensystems / Schur complements / mixing.
Guide comparison with PDG 2026 (sims/run1926/pdg/*.json, notes/literature/pdg-ckm-2026.md)
and MZ_MEM (sims/run1875/run.py) ONLY last.
src/python/physics/ strictly read-only. Writes only inside sims/run2019/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only, up to first output line)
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

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def red_u(expr):
    return sp.rem(Poly(sp.expand(expr), u_sym, domain='QQ'), MIN_U).as_expr()

def u_tuple(expr):
    p = Poly(red_u(expr), u_sym, domain='QQ')
    return tuple(Fr(int(p.nth(k).p), int(p.nth(k).q)) for k in range(8))

ZERO_U = (Fr(0),) * 8
ONE_U = (Fr(1),) + (Fr(0),) * 7

def u_add(a, b): return tuple(x + y for x, y in zip(a, b))
def u_sub(a, b): return tuple(x - y for x, y in zip(a, b))
def u_scale(a, c): return tuple(x * c for x in a)
def u_mul(a, b):
    p = [Fr(0)] * 15
    for i in range(8):
        if a[i]:
            for j in range(8):
                p[i + j] += a[i] * b[j]
    for deg in range(14, 7, -1):
        c = p[deg]
        if c:
            p[deg - 2] += 7 * c
            p[deg - 4] -= 14 * c
            p[deg - 6] += 8 * c
            p[deg - 8] -= c
    return tuple(p[:8])

def u_inv(a):
    assert a != ZERO_U
    p = Poly(sum(sp.Rational(c.numerator, c.denominator) * u_sym**k for k, c in enumerate(a)), u_sym, domain='QQ')
    inv_p = sp.invert(p, MIN_U, domain='QQ')
    return u_tuple(inv_p.as_expr())

def u_eval_mp(tup):
    s = mp.mpf(0)
    for c in reversed(tup):
        s = s * U0_MP + mp.mpf(c.numerator) / mp.mpf(c.denominator)
    return s

# Complex over Q[u]: pair (re_u, im_u)
ZERO_CU = (ZERO_U, ZERO_U)
def cu_add(a, b): return (u_add(a[0], b[0]), u_add(a[1], b[1]))
def cu_sub(a, b): return (u_sub(a[0], b[0]), u_sub(a[1], b[1]))
def cu_mul(a, b):
    return (u_sub(u_mul(a[0], b[0]), u_mul(a[1], b[1])),
            u_add(u_mul(a[0], b[1]), u_mul(a[1], b[0])))
def cu_conj(a): return (a[0], u_scale(a[1], Fr(-1)))
def cu_inv(a):
    nrm = u_add(u_mul(a[0], a[0]), u_mul(a[1], a[1]))
    inv_n = u_inv(nrm)
    return (u_mul(a[0], inv_n), u_mul(u_scale(a[1], Fr(-1)), inv_n))

def exact_rank_cu(M):
    """Exact rank over Q(i, u)/<MIN_U> of a list-of-lists of (re_u, im_u)."""
    nr = len(M); nc = len(M[0]) if nr else 0
    A = [row[:] for row in M]
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c] != ZERO_CU), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = cu_inv(A[r][c])
        A[r] = [cu_mul(x, inv_p) for x in A[r]]
        for i in range(nr):
            if i != r and A[i][c] != ZERO_CU:
                f = A[i][c]
                A[i] = [cu_sub(x, cu_mul(f, y)) for x, y in zip(A[i], A[r])]
        r += 1
        if r == nr:
            break
    return r

# ==============================================================================
# PART 0: Exact operators, Salem lambda_n, g_8 & Tits lift g8_tilde, root tables
# ==============================================================================
say("Run 2019: Neutral 40x40 Dirac/Majorana block + Higgs=neutrino same-slot constraint (CRY-1627, CRY-1694)")
say("Exact Q[u]/<MIN_U>, Q(lambda_n), Tits lift g8_tilde; 70-dps Hermitian eigensystems & Schur complements.")

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R_IDX = {r: i for i, r in enumerate(R_LIST)}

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

# Salem lambdas lambda_n (order-free, n=10..38)
LAM = {}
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
            break

DIST_SCALE = {
    9: mp.mpf(1),
    12: mp.mpf(1),
    13: LAM[13],
    18: mp.fprod([LAM[j] for j in range(13, 19)]),
    25: mp.fprod([LAM[j] for j in range(13, 26)]),
    38: mp.fprod([LAM[j] for j in range(13, 39)]),
}
SQRT_DIST_SCALE = {k: mp.sqrt(v) for k, v in DIST_SCALE.items()}
say(f"  Salem distance scales prod_{{13}}^N lambda_n: E13={nf(DIST_SCALE[13], 8)}, E18={nf(DIST_SCALE[18], 8)}, E25={nf(DIST_SCALE[25], 8)}, E38={nf(DIST_SCALE[38], 8)}")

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
    C8J = (C8 * J_mat).applyfunc(red_u)
    assert (C8J + C8J.T).applyfunc(red_u).is_zero_matrix

    C13, c13, PR13, Q13 = build_pocket_full(13, [8], order_fn)
    J13 = c13 * c13
    assert (J13 * J13 * PR13 + PR13).is_zero_matrix
    Q13_J13 = (C13 * J13 * PR13)[:8, :8]
    assert Q13_J13 == -Q13_J13.T
    C18, _, _, Q18 = build_pocket_full(18, [12], order_fn)
    C25, _, _, Q25 = build_pocket_full(25, [18], order_fn)

    Q_I = C8
    Q_K8inv = C8 * K8_inv

    OP_SPECS = [
        ('base', None, None),
        ('I', Q_I, (Q_I * J_mat).applyfunc(red_u)),
        ('K8inv', Q_K8inv, (Q_K8inv * J_mat).applyfunc(red_u)),
        ('Q13', Q13, (Q13 * J_mat).applyfunc(red_u)),
        ('Q18', Q18, (Q18 * J_mat).applyfunc(red_u)),
        ('Q25', Q25, (Q25 * J_mat).applyfunc(red_u)),
        ('Q13_skew', Q13, (((Q13 * J_mat) - (Q13 * J_mat).T) / 2).applyfunc(red_u)),
        ('Q18_skew', Q18, (((Q18 * J_mat) - (Q18 * J_mat).T) / 2).applyfunc(red_u)),
        ('Q25_skew', Q25, (((Q25 * J_mat) - (Q25 * J_mat).T) / 2).applyfunc(red_u)),
        ('13_J13', Q13, Q13_J13),
        ('I_plus_13J13', Q_I + Q13, (C8J + Q13_J13).applyfunc(red_u)),
        ('K8inv_plus_13J13', Q_K8inv + Q13, (Q_K8inv * J_mat + Q13_J13).applyfunc(red_u)),
    ]

    def mat_to_utuple(M):
        return [[u_tuple(M[i, j]) for j in range(8)] for i in range(8)]
    def mat_to_mp(M):
        out = mp.zeros(8, 8)
        for i in range(8):
            for j in range(8):
                out[i, j] = u_eval_mp(u_tuple(M[i, j]))
        return out

    OPS_MP = {}
    OPS_EXACT_U = {}
    herm_skew = {}
    for oname, Rmat, Imat in OP_SPECS:
        if Rmat is None:
            OPS_MP[oname] = None
            OPS_EXACT_U[oname] = None
            herm_skew[oname] = True
        else:
            herm_skew[oname] = (Imat + Imat.T).applyfunc(red_u).is_zero_matrix
            OPS_MP[oname] = (mat_to_mp(Rmat), mat_to_mp(Imat))
            OPS_EXACT_U[oname] = (mat_to_utuple(Rmat), mat_to_utuple(Imat))

    return dict(
        ord_name=ord_name, w_ord=w_ord, c8=c8, W=Matrix(tick.tick_matrix(w_ord).tolist()),
        J_mat=J_mat, Q13=Q13, Q13_J13=Q13_J13, Q18=Q18, Q25=Q25,
        OPS_MP=OPS_MP, OPS_EXACT_U=OPS_EXACT_U, herm_skew=herm_skew,
    )

ORD = {nm: build_order_ops(nm) for nm in ('standard', 'bipartite')}
say(f"  Built exact operators in Q[u] & 70-dps mpmath ({time.time()-T0:.2f}s)")

# Unique g_8 in W(E8) & exact Tits lift g8_tilde
EDGES_E8 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
def e8_tree_orient(order_1to8):
    pos = {n: idx for idx, n in enumerate(order_1to8)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in EDGES_E8)

def find_e8_conjugator(ord_src, ord_dst):
    start_or = e8_tree_orient(ord_src); target_or = e8_tree_orient(ord_dst)
    adj = defaultdict(list)
    for e_idx, (u, v) in enumerate(EDGES_E8):
        adj[u].append((e_idx, v)); adj[v].append((e_idx, u))
    q = deque([(start_or, [])]); vis = {start_or}
    while q:
        cur_or, wl = q.popleft()
        if cur_or == target_or:
            g = sp.eye(8)
            for node in wl: g = refl_mat(C8, node - 1) * g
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
                if nt not in vis: vis.add(nt); q.append((nt, wl + [v]))
    raise RuntimeError("No conjugator")

h_plus, h_word = find_e8_conjugator(std_order_N(8), bip_order_N(8))
b_std_vec = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip_vec = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
g8 = None; g8_word = None
for k in range(30):
    cand = h_plus * (ORD['standard']['c8'] ** k)
    if cand * ORD['standard']['W'] * cand.inv() == ORD['bipartite']['W'] and cand * b_std_vec == b_bip_vec:
        g8 = cand
        g8_word = list(std_order_N(8)) * k + list(h_word)
        break
assert g8 is not None and g8.det() == -1
assert (g8 * ORD['standard']['J_mat'] * g8.inv() - ORD['bipartite']['J_mat']).applyfunc(red_u).is_zero_matrix
for qk in ('Q13', 'Q18', 'Q25', 'Q13_J13'):
    assert g8.T * ORD['bipartite'][qk] * g8 == ORD['standard'][qk]

g8_np = np.array(g8.tolist(), dtype=np.int64)
g8_inv_np = np.array(g8.inv().tolist(), dtype=np.int64)
g8_map = {r: e8.act(g8_np, r) for r in R_LIST}

# Full Tits lift g8_tilde in Aut(E8)
g8_tits = IDL
for node_i in g8_word:
    alpha_i = tuple(1 if j == node_i - 1 else 0 for j in range(8))
    g8_tits = tits(alpha_i, eps) * g8_tits
assert is_auto(g8_tits, eps)
assert all(g8_tits.img[r][1] == g8_map[r] for r in R_LIST)
g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}
assert all(
    g8_eta[a] * g8_eta[b] * eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[neg(add(a, b))])
    == g8_eta[neg(add(a, b))] * eps(a, b) * sgm(eps, neg(add(a, b)))
    for (a, b) in PAIRS_M1
)
say(f"  Verified g8 (det=-1) and full Tits lift g8_tilde: exact Lie bracket cocycle + Q_N + J invariance on all 13,440 triangles.")

# Precompute pair caches h_O(a, b) in 70-dps mpmath and exact Q[u]
OP_LIST = ['base', 'I', 'K8inv', 'Q13', 'Q18', 'Q25', 'Q13_skew', 'Q18_skew', 'Q25_skew', '13_J13', 'I_plus_13J13', 'K8inv_plus_13J13']

def pair_cache_mp(ord_name, op_name):
    cache = {}
    ops = ORD[ord_name]['OPS_MP'][op_name]
    if ops is None:
        for a, b in PAIRS_M1: cache[(a, b)] = mp.mpc(1, 0)
        return cache
    Rmat, Imat = ops
    Rl = [[Rmat[i, j] for j in range(8)] for i in range(8)]
    Il = [[Imat[i, j] for j in range(8)] for i in range(8)]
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
                        rs += ab * Rr[j]; ims += ab * Ir[j]
        cache[(a, b)] = mp.mpc(rs, ims)
    return cache

PAIR_CACHE = {nm: {op: pair_cache_mp(nm, op) for op in OP_LIST} for nm in ('standard', 'bipartite')}

def eval_hO_cu(ord_name, op_name, a, b):
    ops = ORD[ord_name]['OPS_EXACT_U'][op_name]
    if ops is None:
        return (ONE_U, ZERO_U)
    Ru, Iu = ops
    rs = ZERO_U; ims = ZERO_U
    for i in range(8):
        ai = a[i]
        if ai:
            for j in range(8):
                bj = b[j]
                if bj:
                    ab = Fr(ai * bj)
                    rs = u_add(rs, u_scale(Ru[i][j], ab))
                    ims = u_add(ims, u_scale(Iu[i][j], ab))
    return (rs, ims)

say(f"  Precomputed 70-dps pair caches for {len(OP_LIST)} operators x 2 orders ({time.time()-T0:.2f}s)")

# ==============================================================================
# PART 0B: Root labellings, weak-doublet alignment L^0 - L^-, multi-storey weights
# ==============================================================================
L0_LIST = [L0[p] for p in PAIRS]          # 10 neutral doublets L^0 (Y=-1/2, T3=+1/2)
LB0_LIST = [LB0[p] for p in PAIRS]        # 10 conjugate doublets Lbar^0 = -L^0 (Y=+1/2, T3=-1/2)
S20_LIST = sorted([r for r in R_LIST if cls(r) == 'mover'], key=lambda r: [IDX[p] for p in places(r)])  # 20 movers p>q
NEU40 = L0_LIST + LB0_LIST + S20_LIST
assert len(L0_LIST) == 10 and len(LB0_LIST) == 10 and len(S20_LIST) == 20 and set(NEU40) == set(NEU)
PAIR_OF_L0 = {L0[p]: p for p in PAIRS}
PAIR_OF_LB0 = {LB0[p]: p for p in PAIRS}
PAIR_IDX = {p: i for i, p in enumerate(PAIRS)}

# Charged lepton doublets L^- (on the 10 pairs) and e^c (on the 5 places)
LM_BY_PAIR = {places(r): r for r in LM}
assert set(LM_BY_PAIR.keys()) == set(PAIRS)
w_lep_diffs = {sub(LM_BY_PAIR[p], L0[p]) for p in PAIRS}
assert len(w_lep_diffs) == 1
W_LEP_ROOT = next(iter(w_lep_diffs))  # W^- root: L^0 + W^- = L^-

# Quark sets & weak alignment
def qset(kind, charge, c, opp=False):
    if opp:
        rs = [neg(r) for r in R_LIST if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:
        rs = [r for r in R_LIST if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
w_q_diffs = {sub(QDc[c][i], QUc[c][i]) for c in range(3) for i in range(5)}
assert len(w_q_diffs) == 1
W_Q_ROOT = next(iter(w_q_diffs))  # W^- root: Q_u + W^- = Q_d
assert W_LEP_ROOT == W_Q_ROOT
say(f"  Verified weak-doublet alignment across all 10 pairs: L^- - L^0 == Q_d - Q_u == {W_Q_ROOT} (W^-).")
say(f"  Chevalley signs eps(W^-, L^0[p]): { {''.join(p): eps(W_LEP_ROOT, L0[p]) for p in PAIRS} }")

# Verify CRY-1627 / CRY-1694 disjoint lepton triangle: e^c(k) + L^-(P') + L^0(P) = 0 iff P cap P' = empty, {k} = PN \ (P U P')
for P in PAIRS:
    Pc = [p for p in PN if p not in P]
    Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
    for P2 in Pc_pairs:
        k_rem = [p for p in Pc if p not in P2][0]
        assert add(add(CHI[k_rem], LM_BY_PAIR[P2]), L0[P]) == ZERO

# Also note sgm(L0[p]) across the 10 pairs
SGM_L0 = {p: sgm(eps, L0[p]) for p in PAIRS}
say(f"  sgm(EPS0, L0[p]) across 10 pairs: { {''.join(p): SGM_L0[p] for p in PAIRS} }")

# Multi-storey weights on any root r (in original tick labels)
PLACE_MIR = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
STOREY_MIR = {1: 9, 2: 9, 3: 9, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}

def mir_of_root(r, rule):
    if rule == 'root_storey':
        return STOREY_MIR[ROOT_STOREY[r]]
    elif rule == 'min_place':
        return min(PLACE_MIR[p] for p in places(r))
    elif rule == 'max_place':
        return max(PLACE_MIR[p] for p in places(r))
    elif rule == 'ten_or_max':
        ps = places(r)
        return PLACE_MIR[ps[0]] if len(ps) == 1 else max(PLACE_MIR[p] for p in ps)
    elif rule == 'ten_or_min':
        ps = places(r)
        return PLACE_MIR[ps[0]] if len(ps) == 1 else min(PLACE_MIR[p] for p in ps)
    raise ValueError(rule)

# Precompute exact Rational/mpmath leg weight tables
MS_RULES = [
    ('none', None, None),
    ('dist_prod_root', DIST_SCALE, 'root_storey'),
    ('dist_prod_min', DIST_SCALE, 'min_place'),
    ('dist_prod_max', DIST_SCALE, 'max_place'),
    ('dist_sqrt_root', SQRT_DIST_SCALE, 'root_storey'),
    ('dist_sqrt_min', SQRT_DIST_SCALE, 'min_place'),
    ('dist_sqrt_max', SQRT_DIST_SCALE, 'max_place'),
]

# Helper for 70-dps Hermitian eigensystem & Moore-Penrose pseudoinverse
def herm_eigs(G, ascending=True):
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
    idx = sorted(range(nr), key=lambda k: mp.re(vals[k]), reverse=not ascending)
    evals = [max(mp.mpf(0), mp.re(vals[k])) for k in idx]
    U = mp.matrix([[vecs[row, k] for k in idx] for row in range(nr)])
    return evals, U, H

def herm_pinv(G, rel_tol=mp.mpf('1e-30')):
    evals, U, H = herm_eigs(G, ascending=True)
    tol = rel_tol * (evals[-1] if evals[-1] > 0 else mp.mpf(1))
    inv_diag = mp.zeros(G.rows, G.rows)
    rank = 0
    for k, ev in enumerate(evals):
        if ev > tol:
            inv_diag[k, k] = 1 / ev
            rank += 1
    return U * inv_diag * U.H, rank, evals

def svd_rank_and_vals(M, rel_tol=mp.mpf('1e-28')):
    G = M * M.H
    evals, U, _ = herm_eigs(G, ascending=True)
    svs = [mp.sqrt(v) for v in evals]
    tol = rel_tol * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    return rank, svs, evals, U

def mat_inv_mp(M, rel_tol=mp.mpf('1e-30')):
    """General square matrix inverse or Moore-Penrose pseudoinverse via Hermitian SVD of M^H M."""
    nr = M.rows
    evals, V, _ = herm_eigs(M.H * M, ascending=True)
    svs = [mp.sqrt(v) for v in evals]
    tol = rel_tol * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    if rank == nr:
        return M**(-1), rank
    # SVD: M = U S V^H -> M^+ = V S^+ U^H
    Mp = mp.zeros(nr, nr)
    for k in range(nr):
        if svs[k] > tol:
            vk = V[:, k]
            uk = (M * vk) / svs[k]
            Mp += (1 / svs[k]) * (vk * uk.H)
    return Mp, rank

# ==============================================================================
# PART 1: EXACT NEUTRAL 40x40 DIRAC/MAJORANA BRACKET BLOCK & NULLSPACE LIFTING
# ==============================================================================
say("\n" + "=" * 95)
say("PART 1: Exact Neutral 40x40 Bracket Block (10 L^0 + 10 Lbar^0 + 20 S_20) & Nullspace Lifting")
say("=" * 95)

def transform_root(r, use_g8):
    return g8_map[r] if use_g8 else r

def active_eps(use_g8, transport_eps):
    if use_g8 and transport_eps:
        return lambda a, b: eps(e8.act(g8_inv_np, a), e8.act(g8_inv_np, b))
    return eps

# Build neutral triangle lists once (in original labels)
# 1) L/Lbar <-> S_20 triangles (h in L0 U LB0)
NEU_DIRAC_TRIS = []
for i, a in enumerate(L0_LIST + LB0_LIST):
    for j, b in enumerate(S20_LIST):
        if inner(a, b) == -1:
            h = neg(add(a, b))
            if h in PAIR_OF_L0:
                p_idx = PAIR_IDX[PAIR_OF_L0[h]]
                is_lb = False
            elif h in PAIR_OF_LB0:
                p_idx = PAIR_IDX[PAIR_OF_LB0[h]]
                is_lb = True
            else:
                raise RuntimeError("Unexpected h in neutral block")
            NEU_DIRAC_TRIS.append((i, j, a, b, h, p_idx, is_lb))

# 2) S_20 <-> S_20 triangles (s in S_20)
NEU_MAJ_TRIS = []
S20_IDX = {r: j for j, r in enumerate(S20_LIST)}
for i, a in enumerate(S20_LIST):
    for j, b in enumerate(S20_LIST):
        if inner(a, b) == -1:
            s = neg(add(a, b))
            if s in S20_IDX:
                NEU_MAJ_TRIS.append((i, j, a, b, s))

say(f"  Neutral triangle counts: Dirac (L0+Lbar0) x S20 = {len(NEU_DIRAC_TRIS)}, Majorana S20 x S20 = {len(NEU_MAJ_TRIS)}")

# Background weights on the 10 L^0 slots
PRIMES_10 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
BG_MODES = {
    'one_4X': [mp.mpf(1 if p == ('4', 'X') else 0) for p in PAIRS],
    'primes_M5': [mp.mpf(x) for x in PRIMES_10],
    'uniform': [mp.mpf(1)] * 10,
    'h_mir_max': [DIST_SCALE[mir_of_root(L0[p], 'max_place')] for p in PAIRS],
    'h_mir_min': [DIST_SCALE[mir_of_root(L0[p], 'min_place')] for p in PAIRS],
    'h_mir_root': [DIST_SCALE[mir_of_root(L0[p], 'root_storey')] for p in PAIRS],
}

def build_B20_exact_cu(ord_name, op_name, bg_ints, use_g8=False, transport_eps=True):
    """Exact 20x20 B block over Q(i, u)/<MIN_U> (with leg weight=1)."""
    eps_fn = active_eps(use_g8, transport_eps)
    B = [[ZERO_CU for _ in range(20)] for _ in range(20)]
    for (i, j, a0, b0, h0, p_idx, _) in NEU_DIRAC_TRIS:
        w = bg_ints[p_idx]
        if w == 0:
            continue
        a = transform_root(a0, use_g8); b = transform_root(b0, use_g8); h = transform_root(h0, use_g8)
        sgn = eps_fn(a, b) * sgm(eps_fn, h) * w
        ho = eval_hO_cu(ord_name, op_name, a, b)
        term = (u_scale(ho[0], Fr(sgn)), u_scale(ho[1], Fr(sgn)))
        B[i][j] = cu_add(B[i][j], term)
    return B

def build_neutral_blocks_mp(ord_name, op_name, w10_mp, leg_scale=None, leg_rule=None,
                            use_g8=False, transport_eps=True, w10_conj_lb=True,
                            mss_mode='none', mss_scale=None, mss_rule=None):
    """Build B (20x20 between L^0+Lbar^0 and S_20), M_SS (20x20 on S_20), and full 40x40 M40."""
    pcache = PAIR_CACHE[ord_name][op_name]
    eps_fn = active_eps(use_g8, transport_eps)
    B = mp.zeros(20, 20)
    for (i, j, a0, b0, h0, p_idx, is_lb) in NEU_DIRAC_TRIS:
        vh = w10_mp[p_idx]
        if vh == 0:
            continue
        # h0 is in LB0 when a0 in L0, and in L0 when a0 in LB0.
        # If w10_conj_lb: L0 gets vh, LB0 gets conj(vh).
        wh = mp.conj(vh) if (w10_conj_lb and is_lb) else vh
        a = transform_root(a0, use_g8); b = transform_root(b0, use_g8); h = transform_root(h0, use_g8)
        sgn = eps_fn(a, b) * sgm(eps_fn, h)
        w = sgn * wh * pcache[(a, b)]
        if leg_scale is not None:
            w = w * leg_scale[mir_of_root(a0, leg_rule)] * leg_scale[mir_of_root(b0, leg_rule)]
        B[i, j] += w

    M_SS = mp.zeros(20, 20)
    if mss_mode == 's20_bracket':
        for (i, j, a0, b0, s0) in NEU_MAJ_TRIS:
            a = transform_root(a0, use_g8); b = transform_root(b0, use_g8); s = transform_root(s0, use_g8)
            sgn = eps_fn(a, b) * sgm(eps_fn, s)
            w = sgn * pcache[(a, b)]
            if mss_scale is not None:
                w = w * mss_scale[mir_of_root(a0, mss_rule)] * mss_scale[mir_of_root(b0, mss_rule)] * mss_scale[mir_of_root(s0, mss_rule)]
            elif leg_scale is not None:
                w = w * leg_scale[mir_of_root(a0, leg_rule)] * leg_scale[mir_of_root(b0, leg_rule)]
            M_SS[i, j] += w
    elif mss_mode == 's20_diag':
        for j, s0 in enumerate(S20_LIST):
            sc = leg_scale[mir_of_root(s0, leg_rule)] if leg_scale is not None else mp.mpf(1)
            M_SS[j, j] = sc**2

    # Full 40x40 matrix M40 (note: when h_O is skew-Hermitian-compatible, lower-left is -B^H)
    M40 = mp.zeros(40, 40)
    for i in range(20):
        for j in range(20):
            M40[i, 20 + j] = B[i, j]
            M40[20 + j, i] = -mp.conj(B[i, j])
            M40[20 + i, 20 + j] = M_SS[i, j]
    return B, M_SS, M40

# 1A. Exact algebraic rank check of B20 in Q(i, u) (leg weight = 1)
say("\n1A. Exact algebraic rank of 20x20 B (so 40x40 rank = 2*rk(B) when M_SS=0) over Q(i, u)/<MIN_U>:")
EXACT_RANKS = {}
for bg_name, bg_ints in (('one_4X', [1 if p == ('4', 'X') else 0 for p in PAIRS]),
                         ('primes_M5', PRIMES_10),
                         ('uniform', [1]*10)):
    row_str = []
    EXACT_RANKS[bg_name] = {}
    for op in ('base', 'I', 'K8inv', 'Q13', 'Q18', 'Q25', '13_J13'):
        B_cu = build_B20_exact_cu('standard', op, bg_ints, use_g8=False)
        rkB = exact_rank_cu(B_cu)
        EXACT_RANKS[bg_name][op] = 2 * rkB
        row_str.append(f"{op}:{2*rkB}")
    say(f"  bg={bg_name:10s} -> 40x40 exact rank: " + ", ".join(row_str))

# Verify 70-dps matches exact algebraic rank AND check all multi-storey leg weights + M_SS
say("\n1B. 40x40 rank & lightest singular values across operators x multi-storey leg weights x bg (M_SS=0 & M_SS=s20_bracket):")
RANK_SUMMARY = {}
for bg_name in ('uniform', 'h_mir_max', 'h_mir_root', 'primes_M5', 'one_4X'):
    w10 = BG_MODES[bg_name]
    say(f"\n  --- Background: {bg_name} ---")
    for op in ('base', 'I', 'K8inv', 'Q13_skew', 'Q18_skew', 'Q25_skew', '13_J13'):
        for (lw_name, sc_map, rule) in [('none', None, None), ('dist_prod_root', DIST_SCALE, 'root_storey'), ('dist_prod_max', DIST_SCALE, 'max_place'), ('dist_sqrt_max', SQRT_DIST_SCALE, 'max_place')]:
            B, _, _ = build_neutral_blocks_mp('standard', op, w10, sc_map, rule, use_g8=False)
            rkB, svsB, _, _ = svd_rank_and_vals(B)
            # Also check S_20 Majorana bracket rank
            _, M_SS, M40_maj = build_neutral_blocks_mp('standard', op, w10, sc_map, rule, use_g8=False, mss_mode='s20_bracket')
            rkSS, svsSS, _, _ = svd_rank_and_vals(M_SS)
            rk40_maj, _, _, _ = svd_rank_and_vals(M40_maj)
            RANK_SUMMARY[(bg_name, op, lw_name)] = (2*rkB, rkSS, rk40_maj, [float(svsB[0]), float(svsB[1]), float(svsB[2]), float(svsB[3]), float(svsB[-1])])
            if lw_name in ('none', 'dist_prod_max') and bg_name in ('uniform', 'h_mir_max', 'one_4X'):
                sv_s = f"[{float(svsB[0]):.3e}, {float(svsB[1]):.3e}, {float(svsB[2]):.3e}, {float(svsB[3]):.3e} .. {float(svsB[-1]):.3e}]"
                say(f"    {op:9s} {lw_name:14s}: rk(M40,M_SS=0)={2*rkB:2d}, rk(M_SS)={rkSS:2d}, rk(M40,maj)={rk40_maj:2d} | B svs={sv_s}")

# Check exact g_8 invariance of 40x40 neutral spectrum across standard, bip_g8_tits, bip_g8_nococy, bip_fixed!
say("\n1C. g_8 Tits-lift invariance check on 40x40 neutral block (bg=h_mir_max, leg=dist_prod_max):")
G8_NEUTRAL_CHECK = {}
for op in OP_LIST:
    B_std, MSS_std, _ = build_neutral_blocks_mp('standard', op, BG_MODES['h_mir_max'], DIST_SCALE, 'max_place', use_g8=False, mss_mode='s20_bracket')
    B_tits, MSS_tits, _ = build_neutral_blocks_mp('bipartite', op, BG_MODES['h_mir_max'], DIST_SCALE, 'max_place', use_g8=True, transport_eps=True, mss_mode='s20_bracket')
    B_noco, _, _ = build_neutral_blocks_mp('bipartite', op, BG_MODES['h_mir_max'], DIST_SCALE, 'max_place', use_g8=True, transport_eps=False)
    B_fix, _, _ = build_neutral_blocks_mp('bipartite', op, BG_MODES['h_mir_max'], DIST_SCALE, 'max_place', use_g8=False)
    _, sv_s, _, _ = svd_rank_and_vals(B_std)
    _, sv_t, _, _ = svd_rank_and_vals(B_tits)
    _, sv_n, _, _ = svd_rank_and_vals(B_noco)
    _, sv_f, _, _ = svd_rank_and_vals(B_fix)
    _, svms_s, _, _ = svd_rank_and_vals(MSS_std)
    _, svms_t, _, _ = svd_rank_and_vals(MSS_tits)
    m_tits = max(abs(a - b) for a, b in zip(sv_s, sv_t)) < mp.mpf('1e-50') * sv_s[-1]
    m_mss = max(abs(a - b) for a, b in zip(svms_s, svms_t)) < mp.mpf('1e-50') * svms_s[-1]
    m_noco = max(abs(a - b) for a, b in zip(sv_s, sv_n)) < mp.mpf('1e-15') * sv_s[-1]
    m_fix = max(abs(a - b) for a, b in zip(sv_s, sv_f)) < mp.mpf('1e-15') * sv_s[-1]
    G8_NEUTRAL_CHECK[op] = (m_tits and m_mss, m_noco, m_fix)
    say(f"    {op:16s}: std==bip_g8_tits: {str(m_tits and m_mss):5s} | std==bip_g8_nococy: {str(m_noco):5s} | std==bip_fixed: {str(m_fix):5s}")

# ==============================================================================
# PART 2: NEUTRAL-SELECTED v(h) ON 10 L^0 SLOTS + LIGHT NEUTRINOS & U_PMNS
# ==============================================================================
say("\n" + "=" * 95)
say("PART 2: Neutral-Selected v(h) on 10 L^0 Slots, Light Neutrino Ratio, and U_PMNS = U_e^+ U_nu")
say("=" * 95)

# Load PDG 2026 targets for guide-last comparison
PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def load_pdg_neutrino():
    dd = json.load(open(os.path.join(PD_DIR, 'S067.json')))
    props = {p['pdgid']: p for p in dd['summaries']['properties']}
    dm21 = props['S067DM3']['pdg_values'][0]['value']
    dm32_no = [v for v in props['S067DM1']['pdg_values'] if 'normal' in v.get('comment', '').lower()][0]['value']
    dm31_no = dm32_no + dm21
    s2_12 = props['S067P12']['pdg_values'][0]['value']
    s2_23_no = [v for v in props['S067P23']['pdg_values'] if 'normal' in v.get('comment', '').lower()][0]['value']
    s2_13 = props['S067P13']['pdg_values'][0]['value']
    del_pi = props['S067DEL']['pdg_values'][0]['value']
    return dict(
        dm21=dm21, dm31_no=dm31_no, r21_31=dm21/dm31_no,
        s2_12=s2_12, s2_23=s2_23_no, s2_13=s2_13, delta_rad=del_pi * math.pi,
    )

PDG_NU = load_pdg_neutrino()

def extract_pmns_params(Ue, Unu):
    U = Ue.H * Unu
    err_u = max(abs((U.H * U - mp.eye(3))[i, j]) for i in range(3) for j in range(3))
    assert err_u < mp.mpf('1e-45'), err_u
    s2_13 = float(abs(U[0, 2])**2)
    denom = 1.0 - s2_13
    s2_12 = float(abs(U[0, 1])**2) / denom if denom > 1e-15 else float('nan')
    s2_23 = float(abs(U[1, 2])**2) / denom if denom > 1e-15 else float('nan')
    J_pmns = float(mp.im(U[0, 1] * U[1, 2] * mp.conj(U[0, 2]) * mp.conj(U[1, 1])))
    U_abs = [[float(abs(U[i, j])) for j in range(3)] for i in range(3)]
    return dict(s2_12=s2_12, s2_23=s2_23, s2_13=s2_13, J_pmns=J_pmns, absJ=abs(J_pmns), U_abs=U_abs)

def build_plain52_entries(use_g8=False, transport_eps=True):
    eps_fn = active_eps(use_g8, transport_eps)
    W_rt = transform_root(W_Q_ROOT, use_g8)
    out = {}
    for P in PAIRS:
        Pc = [p for p in PN if p not in P]
        Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
        def get_by_places(pool, target_places_list):
            res = []
            for pl in target_places_list:
                cand = [r for r in pool if tuple(places(r)) == (pl if isinstance(pl, tuple) else (pl,))]
                assert len(cand) == 1
                res.append(cand[0])
            return res
        ec_3 = [transform_root(r, use_g8) for r in get_by_places(EC, Pc)]
        lm_3 = [transform_root(r, use_g8) for r in get_by_places(LM, Pc_pairs)]
        lm_4 = lm_3 + [transform_root(r, use_g8) for r in get_by_places(LM, [P])]
        qu_3 = [[transform_root(r, use_g8) for r in get_by_places(QUc[c], Pc)] for c in range(3)]
        uc_3 = [[transform_root(r, use_g8) for r in get_by_places(UCc[c], Pc)] for c in range(3)]
        qd_3 = [[transform_root(r, use_g8) for r in get_by_places(QDc[c], Pc)] for c in range(3)]
        dc_3 = [[transform_root(r, use_g8) for r in get_by_places(DCc[c], Pc_pairs)] for c in range(3)]
        dc_4 = [dc_3[c] + [transform_root(r, use_g8) for r in get_by_places(DCc[c], [P])] for c in range(3)]
        H_up = {transform_root(LB0[pr], use_g8) for pr in Pc_pairs}
        H_dn_strict = {transform_root(L0[P], use_g8)}
        H_dn_wide = {transform_root(L0[P], use_g8)} | {transform_root(L0[pr], use_g8) for pr in Pc_pairs}

        lm_3_l0 = [transform_root(L0[pr], use_g8) for pr in Pc_pairs]
        lm_4_l0 = lm_3_l0 + [transform_root(L0[P], use_g8)]

        def make_entries(rows, cols, is_lep, allowed_H, row_align_u=None, col_align_l0=None):
            ents = []
            for i, a in enumerate(rows):
                row_sgn = eps_fn(W_rt, row_align_u[i]) if row_align_u is not None else 1
                for j, b in enumerate(cols):
                    col_sgn = eps_fn(W_rt, col_align_l0[j]) if col_align_l0 is not None else 1
                    if inner(a, b) == -1:
                        h = neg(add(a, b))
                        if h in allowed_H:
                            sgn = row_sgn * col_sgn * eps_fn(a, b) * sgm(eps_fn, h)
                            a_o = e8.act(g8_inv_np, a) if use_g8 else a
                            b_o = e8.act(g8_inv_np, b) if use_g8 else b
                            h_o = e8.act(g8_inv_np, h) if use_g8 else h
                            h_pair = PAIR_OF_L0[h_o] if h_o in PAIR_OF_L0 else PAIR_OF_LB0[h_o]
                            is_lb = (h_o in PAIR_OF_LB0)
                            ents.append((i, j, sgn, a, b, a_o, b_o, PAIR_IDX[h_pair], is_lb))
            return ents

        out[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc, Pc_pairs=Pc_pairs,
            Pc_pair_indices=[PAIR_IDX[pr] for pr in Pc_pairs],
            up=[make_entries(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_entries(qd_3[c], dc_3[c], False, H_dn_strict, row_align_u=qu_3[c]) for c in range(3)],
            dn_wide=[make_entries(qd_3[c], dc_4[c], False, H_dn_wide, row_align_u=qu_3[c]) for c in range(3)],
            lep_strict=make_entries(ec_3, lm_3, True, H_dn_strict, col_align_l0=lm_3_l0),
            lep_wide=make_entries(ec_3, lm_4, True, H_dn_wide, col_align_l0=lm_4_l0),
        )
    return out

P52_STD = build_plain52_entries(use_g8=False, transport_eps=True)
P52_BIP_G8 = build_plain52_entries(use_g8=True, transport_eps=True)

def build_plain_mat_v10(entries, nr, nc, pcache, v10, leg_scale=None, leg_rule=None, conj_lb=True):
    M = mp.zeros(nr, nc)
    for (i, j, sgn, a, b, a_o, b_o, p_idx, is_lb) in entries:
        vh = v10[p_idx]
        if vh == 0:
            continue
        wh = mp.conj(vh) if (conj_lb and is_lb) else vh
        w = sgn * wh * pcache[(a, b)]
        if leg_scale is not None:
            w = w * leg_scale[mir_of_root(a_o, leg_rule)] * leg_scale[mir_of_root(b_o, leg_rule)]
        M[i, j] += w
    return M

def schur_onto_subset(G, keep_idx, G_inv=None):
    """Exact 70-dps Hermitian Schur complement G_AA - G_AC G_CC^+ G_CA.
    Uses exact block inverse (G^{-1}_{AA})^{-1} when G_inv is supplied (100x faster)."""
    if G_inv is not None:
        S_inv = mp.matrix([[G_inv[i, j] for j in keep_idx] for i in keep_idx])
        S = S_inv**(-1)
        # Re-Hermitize to suppress 1e-70 rounding
        nr = S.rows
        for i in range(nr):
            S[i, i] = mp.re(S[i, i])
            for j in range(i + 1, nr):
                v = (S[i, j] + mp.conj(S[j, i])) / 2
                S[i, j] = v; S[j, i] = mp.conj(v)
        return S, G.rows - nr
    n = G.rows
    comp_idx = [i for i in range(n) if i not in keep_idx]
    G_AA = mp.matrix([[G[i, j] for j in keep_idx] for i in keep_idx])
    G_AC = mp.matrix([[G[i, j] for j in comp_idx] for i in keep_idx])
    G_CC = mp.matrix([[G[i, j] for j in comp_idx] for i in comp_idx])
    G_CC_pinv, rk_cc, _ = herm_pinv(G_CC)
    return G_AA - G_AC * G_CC_pinv * G_AC.H, rk_cc

def normalize_v10(v):
    nrm = mp.sqrt(sum(abs(x)**2 for x in v))
    if nrm == 0:
        return None
    return [x / nrm for x in v]

def select_v10_candidates(B, M_SS, mss_mode):
    """Return dictionary of natural 10-component v(h) vectors on L^0 slots from the 40x40 neutral block."""
    cands = {}
    if mss_mode == 'none':
        G20 = B * B.H  # 20x20 on L^0 + Lbar^0
    else:
        MSS_inv, rk_ss = mat_inv_mp(M_SS)
        M_eff = -B * MSS_inv * B.H  # 20x20 seesaw matrix on L^0 + Lbar^0
        G20 = M_eff * M_eff.H

    ev20, U20, _ = herm_eigs(G20, ascending=True)
    # 1) Lightest eigenstate(s) of G20 projected onto L^0 (first 10 rows)
    v_light1 = normalize_v10([U20[i, 0] for i in range(10)])
    if v_light1 is not None:
        cands['G20_eig0'] = (v_light1, ev20)
    # Also find lightest eigenstate with > 1e-12 norm on L^0
    for k in range(20):
        vk = normalize_v10([U20[i, k] for i in range(10)])
        if vk is not None and sum(abs(U20[i, k])**2 for i in range(10)) > mp.mpf('1e-12'):
            cands['G20_firstL0'] = (vk, ev20)
            break

    G20_inv = (G20**(-1)) if ev20[0] > mp.mpf('1e-35') * (ev20[-1] if ev20[-1] > 0 else mp.mpf(1)) else None

    # 2) 10x10 Schur complement onto L^0 (eliminating Lbar^0)
    G10_schur, rk_lb = schur_onto_subset(G20, list(range(10)), G_inv=G20_inv)
    ev10, U10, _ = herm_eigs(G10_schur, ascending=True)
    v_s0 = normalize_v10([U10[i, 0] for i in range(10)])
    if v_s0 is not None:
        cands['Schur10_eig0'] = (v_s0, ev10)
    # Inverse diagonal weight of Schur10 (lightest L^0 slots get largest weight)
    tol10 = mp.mpf('1e-25') * (ev10[-1] if ev10[-1] > 0 else mp.mpf(1))
    diag_s = [mp.re(G10_schur[i, i]) for i in range(10)]
    if all(d > tol10 for d in diag_s):
        v_invd = normalize_v10([1 / mp.sqrt(d) for d in diag_s])
        if v_invd is not None:
            cands['Schur10_invdiag'] = (v_invd, ev10)

    # 3) Direct L^0 block G_LL (no Lbar^0 Schur elimination)
    G10_LL = mp.matrix([[G20[i, j] for j in range(10)] for i in range(10)])
    ev_ll, U_ll, _ = herm_eigs(G10_LL, ascending=True)
    v_ll0 = normalize_v10([U_ll[i, 0] for i in range(10)])
    if v_ll0 is not None:
        cands['GLL10_eig0'] = (v_ll0, ev_ll)

    return G20, G20_inv, G10_schur, cands

# Scan neutral configurations for PMNS & light neutrino ratios!
NEU_OPS = ['I', 'K8inv', 'Q13_skew', 'Q18_skew', 'Q25_skew', '13_J13', 'I_plus_13J13', 'K8inv_plus_13J13']
NEU_BGS = ['uniform', 'h_mir_max', 'h_mir_root']
NEU_LEGS = [
    ('none', None, None),
    ('dist_prod_root', DIST_SCALE, 'root_storey'),
    ('dist_prod_max', DIST_SCALE, 'max_place'),
    ('dist_sqrt_max', SQRT_DIST_SCALE, 'max_place'),
    ('dist_sqrt_root', SQRT_DIST_SCALE, 'root_storey'),
]
NEU_MSS = ['none', 's20_bracket']

PMNS_RECORDS = []
SELECTED_V10 = {}  # (bg, op, leg, mss, extr_name) -> v10
V10_PROFILES = {}
checked_schur_fast = False

say("  Computing neutral 40x40 -> 3x3 active neutrino Schur complement & U_PMNS = U_e^+ U_nu...")
for bg_name in NEU_BGS:
    w10 = BG_MODES[bg_name]
    for op in NEU_OPS:
        pcache = PAIR_CACHE['standard'][op]
        for (lw_name, sc_map, rule) in NEU_LEGS:
            for mss_mode in NEU_MSS:
                B, M_SS, _ = build_neutral_blocks_mp('standard', op, w10, sc_map, rule, use_g8=False, mss_mode=mss_mode)
                G20, G20_inv, G10_schur, cands = select_v10_candidates(B, M_SS, mss_mode)
                for extr_name, (v10_vec, _) in cands.items():
                    SELECTED_V10[(bg_name, op, lw_name, mss_mode, extr_name)] = v10_vec
                if lw_name in ('none', 'dist_sqrt_max', 'dist_prod_max') and op in ('I', 'K8inv', 'Q18_skew', '13_J13', 'K8inv_plus_13J13') and bg_name in ('uniform', 'h_mir_max'):
                    for extr_name in ('G20_eig0', 'Schur10_eig0', 'Schur10_invdiag'):
                        if extr_name in cands:
                            V10_PROFILES[f"{bg_name}|{op}|{lw_name}|{mss_mode}|{extr_name}"] = [round(float(abs(x)), 5) for x in cands[extr_name][0]]

                # For each Higgs pair P in PAIRS, compute 3x3 active neutrino G_nu on L^0(Pc_pairs)
                # and 3x3 charged-lepton U_e on L^-(Pc_pairs), using both bg w10 and extracted v10!
                for P in PAIRS:
                    pd = P52_STD[P]
                    pc_idx = pd['Pc_pair_indices']  # 3 indices in 0..9 for L^0(Pc_pairs)
                    G_nu3, _ = schur_onto_subset(G20, pc_idx, G_inv=G20_inv)
                    if not checked_schur_fast and G20_inv is not None:
                        G_nu3_ref, _ = schur_onto_subset(G20, pc_idx, G_inv=None)
                        assert max(abs(G_nu3[a, b] - G_nu3_ref[a, b]) for a in range(3) for b in range(3)) < mp.mpf('1e-45') * max(abs(G_nu3_ref[a, a]) for a in range(3))
                        checked_schur_fast = True
                    ev_nu, U_nu, _ = herm_eigs(G_nu3, ascending=True)
                    tol_nu = mp.mpf('1e-25') * (ev_nu[-1] if ev_nu[-1] > 0 else mp.mpf(1))
                    degen_nu = any(abs(ev_nu[k+1] - ev_nu[k]) <= mp.mpf('1e-18') * max(ev_nu[-1], mp.mpf(1)) for k in range(2))
                    if ev_nu[2] <= tol_nu or degen_nu:
                        continue
                    dm21 = float(ev_nu[1] - ev_nu[0])
                    dm31 = float(ev_nu[2] - ev_nu[0])
                    dm32 = float(ev_nu[2] - ev_nu[1])
                    r21_31 = dm21 / dm31 if dm31 > 0 else float('nan')

                    # Charged lepton U_e on L^-(Pc_pairs): diagonalize M_e^H M_e!
                    # Test both background w10 and Schur10_eig0 (when available)
                    lep_sources = [('bg', w10)]
                    if 'Schur10_eig0' in cands:
                        lep_sources.append(('Schur10_eig0', cands['Schur10_eig0'][0]))
                    if 'G20_eig0' in cands:
                        lep_sources.append(('G20_eig0', cands['G20_eig0'][0]))

                    for lsrc_name, v_lep in lep_sources:
                        Me_s = build_plain_mat_v10(pd['lep_strict'], 3, 3, pcache, v_lep, sc_map, rule)
                        Ge_L = Me_s.H * Me_s  # 3x3 on L^-(Pc_pairs)
                        ev_e, U_e, _ = herm_eigs(Ge_L, ascending=True)
                        tol_e = mp.mpf('1e-25') * (ev_e[-1] if ev_e[-1] > 0 else mp.mpf(1))
                        if ev_e[0] <= tol_e or any(abs(ev_e[k+1] - ev_e[k]) <= mp.mpf('1e-18') * ev_e[-1] for k in range(2)):
                            continue
                        pm = extract_pmns_params(U_e, U_nu)
                        PMNS_RECORDS.append(dict(
                            bg=bg_name, op=op, leg=lw_name, mss=mss_mode, lsrc=lsrc_name, P=pd['Pstr'],
                            nu_evals=[float(x) for x in ev_nu],
                            r21_31=r21_31, r21_32=(dm21/dm32 if dm32 > 0 else float('nan')),
                            lep_masses=[float(mp.sqrt(x)) for x in ev_e],
                            pmns=pm,
                        ))

say(f"  Evaluated {len(PMNS_RECORDS)} valid 3x3 neutrino+PMNS configurations ({time.time()-T0:.2f}s)")
say("\n  Selected |v(h)| profiles on the 10 L^0 slots " + str([''.join(p) for p in PAIRS]) + ":")
for k, prof in sorted(V10_PROFILES.items()):
    say(f"    {k:55s}: {prof}")

# Summarize top PMNS hits (guide-last check against PDG S067)
def fac(a, b):
    return max(a / b, b / a) if (a > 0 and b > 0) else float('inf')

def pmns_dist(rec):
    p = rec['pmns']
    return max(
        fac(rec['r21_31'], PDG_NU['r21_31']),
        fac(p['s2_12'], PDG_NU['s2_12']),
        fac(p['s2_23'], PDG_NU['s2_23']),
        fac(p['s2_13'], PDG_NU['s2_13']),
    )

pmns_by_ang = sorted(PMNS_RECORDS, key=lambda r: max(
    fac(r['pmns']['s2_12'], PDG_NU['s2_12']),
    fac(r['pmns']['s2_23'], PDG_NU['s2_23']),
    fac(r['pmns']['s2_13'], PDG_NU['s2_13']),
))
pmns_by_all = sorted(PMNS_RECORDS, key=pmns_dist)

say(f"\n  [PMNS & Light Neutrino Guide vs PDG 2026 S067: r21/31={PDG_NU['r21_31']:.4f}, s2_12={PDG_NU['s2_12']:.3f}, s2_23={PDG_NU['s2_23']:.3f}, s2_13={PDG_NU['s2_13']:.4f}]:")
say(f"    Large theta12 & theta23 (s2_12 in [0.15,0.55], s2_23 in [0.25,0.75]): {sum(1 for r in PMNS_RECORDS if 0.15 <= r['pmns']['s2_12'] <= 0.55 and 0.25 <= r['pmns']['s2_23'] <= 0.75)}/{len(PMNS_RECORDS)}")
say(f"    Also small theta13 (s2_13 in [0.005,0.06]): {sum(1 for r in PMNS_RECORDS if 0.15 <= r['pmns']['s2_12'] <= 0.55 and 0.25 <= r['pmns']['s2_23'] <= 0.75 and 0.005 <= r['pmns']['s2_13'] <= 0.06)}/{len(PMNS_RECORDS)}")
say("  Top 10 by PMNS angles (s2_12, s2_23, s2_13):")
for r in pmns_by_ang[:10]:
    p = r['pmns']
    ang_f = max(fac(p['s2_12'], PDG_NU['s2_12']), fac(p['s2_23'], PDG_NU['s2_23']), fac(p['s2_13'], PDG_NU['s2_13']))
    say(f"    angF={ang_f:5.2f}x | {r['bg']:9s} {r['op']:16s} {r['leg']:14s} mss={r['mss']:11s} lep={r['lsrc']:12s} P={r['P']} | s2=(.12={p['s2_12']:.3f}, .23={p['s2_23']:.3f}, .13={p['s2_13']:.4f}), J_P={p['J_pmns']:+.2e}, r21/31={r['r21_31']:.4g}")

say("  Top 10 by joint (angles + r21/31):")
for r in pmns_by_all[:10]:
    p = r['pmns']
    say(f"    allF={pmns_dist(r):5.2f}x | {r['bg']:9s} {r['op']:16s} {r['leg']:14s} mss={r['mss']:11s} lep={r['lsrc']:12s} P={r['P']} | s2=(.12={p['s2_12']:.3f}, .23={p['s2_23']:.3f}, .13={p['s2_13']:.4f}), J_P={p['J_pmns']:+.2e}, r21/31={r['r21_31']:.4g}")

# ==============================================================================
# PART 3: PLUG NEUTRAL-SELECTED v(h) INTO CHARGED-FERMION PLAIN 5-2 PART 4
# ==============================================================================
say("\n" + "=" * 95)
say("PART 3: Neutral-Selected v(h) Plugged Straight Into Charged-Fermion Plain 5-2 (NO Fitting)")
say("=" * 95)

OMEGA_MP = mp.exp(2 * mp.pi * mp.mpc(0, 1) / 3)

def herm_eigs_ckm_ready(G):
    ev, U, H = herm_eigs(G, ascending=True)
    ms = [mp.sqrt(v) for v in ev]
    tol = mp.mpf('1e-25') * (ms[-1] if ms[-1] > 0 else mp.mpf(1))
    rk = sum(1 for m in ms if m > tol)
    degen = any(ms[i+1] > tol and abs(ms[i+1] - ms[i]) <= mp.mpf('1e-18') * ms[-1] for i in range(len(ms)-1))
    return dict(rank=rk, masses=ms, evals=ev, U=U, H=H, degen=degen)

def compute_ckm(U_res, D_res):
    if U_res['rank'] < 3 or D_res['rank'] < 3 or U_res['degen'] or D_res['degen']:
        return None
    V = U_res['U'].H * D_res['U']
    err_u = max(abs((V.H * V - mp.eye(3))[i, j]) for i in range(3) for j in range(3))
    assert err_u < mp.mpf('1e-45'), err_u
    J = float(mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1])))
    return dict(Vus=float(abs(V[0, 1])), Vcb=float(abs(V[1, 2])), Vub=float(abs(V[0, 2])), J=J, absJ=abs(J))

def sv_rats(ms):
    if len(ms) != 3 or ms[0] <= mp.mpf('1e-25') * max(mp.mpf(1), ms[-1]):
        return None
    return (float(ms[1] / ms[0]), float(ms[2] / ms[1]), float(ms[2] / ms[0]))

# Charged-fermion PDG & MZ_MEM targets (guide last)
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD_DIR, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from walk(v)
        elif isinstance(o, list):
            for v in o: yield from walk(v)
    v = next(walk(dd))['pdg_values'][0]
    return v['value'] * {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]

MEAS_PDG = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MZ_MEM_MEV = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}
PDG_CKM = dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5)

CHARGED_RECS = []
leg_lookup = {lw_name: (sc_map, rule) for (lw_name, sc_map, rule) in NEU_LEGS}

# Evaluate all selected v10 vectors (with both complex v10 and |v10| control)
for (bg_name, op, lw_name, mss_mode, extr_name), v10_vec in SELECTED_V10.items():
    sc_map, rule = leg_lookup[lw_name]
    pcache = PAIR_CACHE['standard'][op]
    # Also evaluate using both the same leg weight and leg='none' (pure v10 test)
    for chg_leg_tag, c_sc, c_rule in [(lw_name, sc_map, rule), ('none_on_charged', None, None)]:
        for P in PAIRS:
            pd = P52_STD[P]
            U_mats = [build_plain_mat_v10(pd['up'][c], 3, 3, pcache, v10_vec, c_sc, c_rule) for c in range(3)]
            Dw_mats = [build_plain_mat_v10(pd['dn_wide'][c], 3, 4, pcache, v10_vec, c_sc, c_rule) for c in range(3)]
            Ds_mats = [build_plain_mat_v10(pd['dn_strict'][c], 3, 3, pcache, v10_vec, c_sc, c_rule) for c in range(3)]
            Lw_mat = build_plain_mat_v10(pd['lep_wide'], 3, 4, pcache, v10_vec, c_sc, c_rule)
            Ls_mat = build_plain_mat_v10(pd['lep_strict'], 3, 3, pcache, v10_vec, c_sc, c_rule)

            U_tr = herm_eigs_ckm_ready(sum((M * M.H for M in U_mats), mp.zeros(3, 3)))
            U_c0 = herm_eigs_ckm_ready(U_mats[0] * U_mats[0].H)
            U_om_m = sum(((OMEGA_MP**c) * U_mats[c] for c in range(3)), mp.zeros(3, 3))
            U_om = herm_eigs_ckm_ready(U_om_m * U_om_m.H)

            Dw_tr = herm_eigs_ckm_ready(sum((M * M.H for M in Dw_mats), mp.zeros(3, 3)))
            Ds_tr = herm_eigs_ckm_ready(sum((M * M.H for M in Ds_mats), mp.zeros(3, 3)))
            Dw_om_m = sum(((OMEGA_MP**c) * Dw_mats[c] for c in range(3)), mp.zeros(3, 4))
            Dw_om = herm_eigs_ckm_ready(Dw_om_m * Dw_om_m.H)

            Lw_sp = herm_eigs_ckm_ready(Lw_mat * Lw_mat.H)
            Ls_sp = herm_eigs_ckm_ready(Ls_mat * Ls_mat.H)

            for vtag, Us, Ds, Ls in [
                ('trace_wide', U_tr, Dw_tr, Lw_sp),
                ('trace_strict', U_tr, Ds_tr, Ls_sp),
                ('omega_wide', U_om, Dw_om, Lw_sp),
            ]:
                ckm = compute_ckm(Us, Ds)
                CHARGED_RECS.append(dict(
                    bg=bg_name, op=op, neu_leg=lw_name, mss=mss_mode, extr=extr_name,
                    chg_leg=chg_leg_tag, P=pd['Pstr'], variant=vtag,
                    up_r=Us['rank'], dn_r=Ds['rank'], lep_r=Ls['rank'],
                    u_masses=[float(x) for x in Us['masses']],
                    d_masses=[float(x) for x in Ds['masses']],
                    l_masses=[float(x) for x in Ls['masses']],
                    u_rat=sv_rats(Us['masses']), d_rat=sv_rats(Ds['masses']), l_rat=sv_rats(Ls['masses']),
                    ckm=ckm,
                ))

say(f"  Evaluated {len(CHARGED_RECS)} neutral-fed charged-fermion plain 5-2 models ({time.time()-T0:.2f}s)")

# Verify g_8 Tits-lift invariance on the ENTIRE end-to-end pipeline (40x40 -> v10 -> PMNS + Charged 5-2)!
say("\n  Checking end-to-end g_8 Tits-lift invariance (standard vs bip_g8_tits) for sample (op=Q18_skew, bg=h_mir_max, leg=dist_sqrt_max, mss=s20_bracket):")
for op_chk in ('I', 'K8inv', 'Q18_skew', '13_J13'):
    B_s, MSS_s, _ = build_neutral_blocks_mp('standard', op_chk, BG_MODES['h_mir_max'], SQRT_DIST_SCALE, 'max_place', use_g8=False, mss_mode='s20_bracket')
    B_b, MSS_b, _ = build_neutral_blocks_mp('bipartite', op_chk, BG_MODES['h_mir_max'], SQRT_DIST_SCALE, 'max_place', use_g8=True, transport_eps=True, mss_mode='s20_bracket')
    G20_s, _, c_s = select_v10_candidates(B_s, MSS_s, 's20_bracket')
    G20_b, _, c_b = select_v10_candidates(B_b, MSS_b, 's20_bracket')
    v_s = c_s['Schur10_eig0'][0]; v_b = c_b['Schur10_eig0'][0]
    # Note: v_s and v_b can differ by overall phase and by eta(L0_p) sign gauge! Check |v_s| vs |v_b|
    v_abs_diff = max(abs(abs(a) - abs(b)) for a, b in zip(v_s, v_b))
    # Check PMNS & Charged 5-2 at P=34
    P_test = ('3', '4')
    pd_s = P52_STD[P_test]; pd_b = P52_BIP_G8[P_test]
    Gnu_s, _ = schur_onto_subset(G20_s, pd_s['Pc_pair_indices'])
    Gnu_b, _ = schur_onto_subset(G20_b, pd_b['Pc_pair_indices'])
    evn_s, Unu_s, _ = herm_eigs(Gnu_s, ascending=True); evn_b, Unu_b, _ = herm_eigs(Gnu_b, ascending=True)
    # Note: for v_b into P52_BIP_G8, Tits lift eta(L0_p) is already carried by active_eps on the bracket AND must multiply v_s on each L^0 slot!
    # Wait: in B_b, row i (L0_p) has basis sign eta(L0_p), so eigenvector v_b[i] ALREADY carries eta(L0_p) * v_s[i]!
    # And in build_plain52_entries(use_g8=True, transport_eps=True), eps_fn(a, b) * sgm(h) = eta(a)*eta(b)*eta(h) * eps0,
    # whereas when building B_b with w10_mp, w10_mp[p_idx] had NO eta(h0), wait: in B_b, h0 IS transformed and eps_fn ALREADY included eta(a)*eta(b)*eta(h)!
    # Wait: let's check if v_b[p] == eta(L0_p) * v_s[p] (up to overall phase)!
    Me_s = build_plain_mat_v10(pd_s['lep_strict'], 3, 3, PAIR_CACHE['standard'][op_chk], v_s, SQRT_DIST_SCALE, 'max_place')
    Me_b = build_plain_mat_v10(pd_b['lep_strict'], 3, 3, PAIR_CACHE['bipartite'][op_chk], v_b, SQRT_DIST_SCALE, 'max_place')
    eve_s, Ue_s, _ = herm_eigs(Me_s.H * Me_s, ascending=True); eve_b, Ue_b, _ = herm_eigs(Me_b.H * Me_b, ascending=True)
    pm_s = extract_pmns_params(Ue_s, Unu_s); pm_b = extract_pmns_params(Ue_b, Unu_b)
    U_s = [build_plain_mat_v10(pd_s['up'][c], 3, 3, PAIR_CACHE['standard'][op_chk], v_s, SQRT_DIST_SCALE, 'max_place') for c in range(3)]
    U_b = [build_plain_mat_v10(pd_b['up'][c], 3, 3, PAIR_CACHE['bipartite'][op_chk], v_b, SQRT_DIST_SCALE, 'max_place') for c in range(3)]
    D_s = [build_plain_mat_v10(pd_s['dn_wide'][c], 3, 4, PAIR_CACHE['standard'][op_chk], v_s, SQRT_DIST_SCALE, 'max_place') for c in range(3)]
    D_b = [build_plain_mat_v10(pd_b['dn_wide'][c], 3, 4, PAIR_CACHE['bipartite'][op_chk], v_b, SQRT_DIST_SCALE, 'max_place') for c in range(3)]
    us_ev = herm_eigs_ckm_ready(sum((M*M.H for M in U_s), mp.zeros(3,3)))
    ub_ev = herm_eigs_ckm_ready(sum((M*M.H for M in U_b), mp.zeros(3,3)))
    ds_ev = herm_eigs_ckm_ready(sum((M*M.H for M in D_s), mp.zeros(3,3)))
    db_ev = herm_eigs_ckm_ready(sum((M*M.H for M in D_b), mp.zeros(3,3)))
    ck_s = compute_ckm(us_ev, ds_ev); ck_b = compute_ckm(ub_ev, db_ev)
    nu_diff = max(abs(a-b) for a,b in zip(evn_s, evn_b))
    pm_diff = max(abs(pm_s[k] - pm_b[k]) for k in ('s2_12', 's2_23', 's2_13', 'absJ'))
    ck_diff = max(abs(ck_s[k] - ck_b[k]) for k in ('Vus', 'Vcb', 'Vub', 'absJ')) if (ck_s and ck_b) else -1
    say(f"    {op_chk:10s}: |v10| diff={float(v_abs_diff):.2e}, nu_ev diff={float(nu_diff):.2e}, PMNS diff={pm_diff:.2e}, CKM diff={ck_diff:.2e}")
    if pm_diff > 1e-10:
        say(f"      diag {op_chk}: ev_e std={[float(x) for x in eve_s]}, bip={[float(x) for x in eve_b]} (degen U_e eigenspace!)")
say("  Tits eta(r) on 10 L^0:", {''.join(p): g8_eta[L0[p]] for p in PAIRS}, "| on 10 Lbar^0:", {''.join(p): g8_eta[LB0[p]] for p in PAIRS})

# Guide comparison for Charged Fermions + CKM
n_upr3 = sum(1 for r in CHARGED_RECS if r['up_r'] == 3)
n_lep_ne_dn = sum(1 for r in CHARGED_RECS if any(abs(a-b) > 1e-12*max(1.0, b) for a, b in zip(r['l_masses'], r['d_masses'])))
ckm_valid = [r for r in CHARGED_RECS if r['ckm'] is not None]
ckm_jnz = [r for r in ckm_valid if r['ckm']['absJ'] > 1e-15]
ckm_hier = [r for r in ckm_jnz if r['ckm']['Vub'] < r['ckm']['Vcb'] < r['ckm']['Vus'] and 1e-6 <= r['ckm']['absJ'] <= 1e-3]

say(f"\n  [Charged-Fermion Summary over {len(CHARGED_RECS)} neutral-fed models]:")
say(f"    up rank 3: {n_upr3}/{len(CHARGED_RECS)} | lep != dn: {n_lep_ne_dn}/{len(CHARGED_RECS)} | valid CKM: {len(ckm_valid)}, J_CKM!=0: {len(ckm_jnz)}, hierarchical CKM: {len(ckm_hier)}")

for scale_name, M_REF in (('PDG', MEAS_PDG), ('MZ_MEM', MZ_MEM_MEV)):
    tgt_u = (M_REF['c']/M_REF['u'], M_REF['t']/M_REF['c'])
    tgt_d = (M_REF['s']/M_REF['d'], M_REF['b']/M_REF['s'])
    tgt_l = (M_REF['mu']/M_REF['e'], M_REF['tau']/M_REF['mu'])
    u_hits = []; d_hits = []; l_hits = []; sim_hits = []
    best_u = best_d = best_l = best_sim = None
    for r in CHARGED_RECS:
        ur, dr, lr = r['u_rat'], r['d_rat'], r['l_rat']
        if ur:
            eu = max(fac(ur[0], tgt_u[0]), fac(ur[1], tgt_u[1]))
            if eu <= 1.3: u_hits.append((eu, r))
            if best_u is None or eu < best_u[0]: best_u = (eu, r)
        if dr:
            ed = max(fac(dr[0], tgt_d[0]), fac(dr[1], tgt_d[1]))
            if ed <= 1.3: d_hits.append((ed, r))
            if best_d is None or ed < best_d[0]: best_d = (ed, r)
        if lr:
            el = max(fac(lr[0], tgt_l[0]), fac(lr[1], tgt_l[1]))
            if el <= 1.3: l_hits.append((el, r))
            if best_l is None or el < best_l[0]: best_l = (el, r)
        if ur and dr and lr:
            ew = max(max(fac(ur[0], tgt_u[0]), fac(ur[1], tgt_u[1])),
                     max(fac(dr[0], tgt_d[0]), fac(dr[1], tgt_d[1])),
                     max(fac(lr[0], tgt_l[0]), fac(lr[1], tgt_l[1])))
            if ew <= 1.3: sim_hits.append((ew, r))
            if best_sim is None or ew < best_sim[0]: best_sim = (ew, r)
    say(f"\n  [{scale_name} Mass Ratio Guide] hits <=1.3x: up={len(u_hits)}, dn={len(d_hits)}, lep={len(l_hits)}, simultaneous_all9={len(sim_hits)}")
    for lbl, bst in (('up', best_u), ('dn', best_d), ('lep', best_l)):
        if bst:
            err, r = bst
            say(f"    Best {lbl:3s} ({err:.3f}x): bg={r['bg']} {r['op']} neu_leg={r['neu_leg']} mss={r['mss']} {r['extr']} chg_leg={r['chg_leg']} P={r['P']} {r['variant']} r={r[lbl[0]+'_rat'][:2]}")
    if best_sim:
        ew, r = best_sim
        say(f"    Best simultaneous ({ew:.3f}x): bg={r['bg']} {r['op']} neu_leg={r['neu_leg']} mss={r['mss']} {r['extr']} chg_leg={r['chg_leg']} P={r['P']} {r['variant']}")

def ckm_dist(c):
    return max(fac(c['Vus'], PDG_CKM['Vus']), fac(c['Vcb'], PDG_CKM['Vcb']), fac(c['Vub'], PDG_CKM['Vub']), fac(c['absJ'], PDG_CKM['J']))

ckm_sorted = sorted(ckm_jnz, key=lambda r: ckm_dist(r['ckm']))
say("\n  Top 10 closest neutral-fed CKM vs PDG 2026:")
for r in ckm_sorted[:10]:
    c = r['ckm']
    say(f"    maxF={ckm_dist(c):6.2f}x | {r['bg']:9s} {r['op']:14s} neu={r['neu_leg']:14s} mss={r['mss']:11s} {r['extr']:12s} chg={r['chg_leg']:15s} P={r['P']} {r['variant']:12s} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e}")

# Also print top simultaneous CKM + PMNS configs (same bg, op, neu_leg, mss, P)!
pmns_map = {}
for pr in PMNS_RECORDS:
    key = (pr['bg'], pr['op'], pr['leg'], pr['mss'], pr['P'])
    if key not in pmns_map or pmns_dist(pr) < pmns_dist(pmns_map[key]):
        pmns_map[key] = pr

joint_mix = []
for r in ckm_jnz:
    key = (r['bg'], r['op'], r['neu_leg'], r['mss'], r['P'])
    if key in pmns_map:
        pr = pmns_map[key]
        joint_mix.append((max(ckm_dist(r['ckm']), pmns_dist(pr)), r, pr))
joint_mix.sort(key=lambda t: t[0])
say("\n  Top 8 simultaneous CKM + PMNS (same neutral operator, leg, mss, P):")
for mf, r, pr in joint_mix[:8]:
    c = r['ckm']; p = pr['pmns']
    say(f"    jointF={mf:5.2f}x | {r['bg']} {r['op']} {r['neu_leg']} mss={r['mss']} P={r['P']} | CKM=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}, J={c['J']:+.2e}) | PMNS s2=({p['s2_12']:.3f},{p['s2_23']:.3f},{p['s2_13']:.4f}, J={p['J_pmns']:+.2e}, r21/31={pr['r21_31']:.4f})")

# Save results.json & out.txt
RESULTS = dict(
    exact_ranks=EXACT_RANKS,
    rank_summary={f"{k[0]}|{k[1]}|{k[2]}": v for k, v in RANK_SUMMARY.items()},
    g8_neutral_check=G8_NEUTRAL_CHECK,
    v10_profiles=V10_PROFILES,
    pmns_count=len(PMNS_RECORDS),
    pmns_top10_ang=pmns_by_ang[:10],
    pmns_top10_all=pmns_by_all[:10],
    charged_count=len(CHARGED_RECS),
    charged_summary=dict(up_r3=n_upr3, lep_ne_dn=n_lep_ne_dn, ckm_valid=len(ckm_valid), ckm_jnz=len(ckm_jnz), ckm_hier=len(ckm_hier)),
    ckm_top10=ckm_sorted[:10],
    joint_ckm_pmns_top8=[dict(jointF=mf, ckm_rec=r, pmns_rec=pr) for mf, r, pr in joint_mix[:8]],
    elapsed_s=round(time.time() - T0, 2),
)
say(f"\nDone in {time.time()-T0:.2f}s.")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2019/out.txt and sims/run2019/results.json.")
