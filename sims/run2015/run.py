"""Run 2015: Canonical complex structures (E8's J from c_8, E13's J_13 = c_13^2, E9's Phi_3 & e^{2pi i/3})
on plain 5-2 and older 3x3 / 4x4 mass matrices: up-type rank-3 lifting, lepton-vs-down splitting,
fermion mass ratios, full 3x3 CKM, and Jarlskog CP-violation invariant J_CKM.

Exact arithmetic in Q[u]/<u^8 - 7u^6 + 14u^4 - 8u^2 + 1>, Q(phi), Q[t]/<Phi_30^+>, Q(lambda_n),
and SymPy Rationals; 70-dps mpmath for complex Hermitian eigensystems, SVD, and CKM / J_CKM.
Guide comparison with PDG (sims/run1926/pdg/*.json, notes/literature/pdg-ckm-2026.md) and MZ_MEM
(sims/run1875/run.py) ONLY after exact calculation.
src/python/physics/ strictly read-only. Writes only into sims/run2015/.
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

# Load run1968 preamble (read-only, up to first output line) for TL, OL, eps, PAIRS_M1, etc.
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
SQRT3_MP = mp.sqrt(3)
OMEGA_MP = mp.exp(2 * mp.pi * mp.mpc(0, 1) / 3)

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

def u_add(a, b): return tuple(x + y for x, y in zip(a, b))
def u_sub(a, b): return tuple(x - y for x, y in zip(a, b))
def u_scale(a, c): return tuple(x * c for x in a)
def u_mul(a, b):
    # u^8 = 7u^6 - 14u^4 + 8u^2 - 1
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

def fr_mp(q):
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)

# ==============================================================================
# PART 0A: Exact reflection orders, E8/tower operators, J, J_13, E9 Phi_3, g_8
# ==============================================================================
say("Run 2015: Canonical complex structures (J, J_13, E9 Phi_3 / e^{2pi i/3}) on plain 5-2 and older 3x3/4x4")
say("Exact arithmetic in Q[u]/<u^8 - 7u^6 + 14u^4 - 8u^2 + 1>, Q(phi), Q(lambda_n), SymPy Rationals; 70-dps mpmath for Hermitian SVD & CKM.")

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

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
    return tuple(tick.STANDARD_ORDER)  # (4, 2, 3, 5, 1, 6, 7, 8, 0)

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

# Compute exact Salem growth rates lambda_n (order-free, n=10..38)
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
    '1': mp.mpf(1),
    9: mp.mpf(1),
    12: mp.mpf(1),
    13: LAM[13],
    18: mp.fprod([LAM[j] for j in range(13, 19)]),
    25: mp.fprod([LAM[j] for j in range(13, 26)]),
    38: mp.fprod([LAM[j] for j in range(13, 39)]),
}
LAMPOW_SCALE = {
    '1': mp.mpf(1),
    9: mp.mpf(1),
    12: mp.mpf(1),
    13: LAM[13]**1,
    18: LAM[18]**6,
    25: LAM[25]**13,
    38: LAM[38]**26,
}
say(f"  Salem distance scales prod_{{13}}^N lambda_n: E13={nf(DIST_SCALE[13], 8)}, E18={nf(DIST_SCALE[18], 8)}, E25={nf(DIST_SCALE[25], 8)}, E38={nf(DIST_SCALE[38], 8)}")

# Build exact J in Q[u]/<MIN_U> for a given c8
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
for m in (1, 7, 11, 13):
    assert red_u(SM_U[m]**2 - (4 - TM_U[m]**2)) == 0
    assert abs(u_eval_mp(u_tuple(SM_U[m])) - 2 * mp.sin(2 * mp.pi * m / 30)) < mp.mpf(10)**(-55)

# Also express phi in Q[u]: 2*cos(2pi/5) = phi - 1 = t_6 = t_{3*2}? No: t_1 = 2cos(pi/15), and T_3(t_1/2) = cos(3pi/15) = cos(pi/5) = phi/2!
# So phi = 2*cos(pi/5) = 2*T_3(t1/2) = t1^3 - 3*t1!
PHI_IN_U = red_u(t1_u**3 - 3*t1_u)
assert red_u(PHI_IN_U**2 - PHI_IN_U - 1) == 0
assert abs(u_eval_mp(u_tuple(PHI_IN_U)) - PHI_MP) < mp.mpf(10)**(-55)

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
    s8 = J8*J8*J8 - 3*J8

    # Build Pi_A and Pi_B in Q[u]
    inv_s5_u = red_u((2 * PHI_IN_U - 1) / 5)
    Pi_A_u = (inv_s5_u * (s8 + (PHI_IN_U - 1) * sp.eye(8))).applyfunc(red_u)
    Pi_B_u = (inv_s5_u * (PHI_IN_U * sp.eye(8) - s8)).applyfunc(red_u)
    assert (Pi_A_u + Pi_B_u).applyfunc(red_u) == sp.eye(8)

    # Build canonical complex structure J in Q[u]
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

    # Exact verification of J
    assert (J_mat * J_mat).applyfunc(red_u) == -I8
    assert (c8 * J_mat - J_mat * c8).applyfunc(red_u).is_zero_matrix
    assert (J_mat.T * C8 * J_mat - C8).applyfunc(red_u).is_zero_matrix
    C8J = (C8 * J_mat).applyfunc(red_u)
    assert (C8J + C8J.T).applyfunc(red_u).is_zero_matrix

    # Mirror-tower pockets Q13, Q18, Q25 and J13 = c13^2
    C13, c13, PR13, Q13 = build_pocket_full(13, [8], order_fn)
    J13 = c13 * c13
    assert (J13 * J13 * PR13 + PR13).is_zero_matrix
    Q13_J13 = (C13 * J13 * PR13)[:8, :8]
    assert Q13_J13 == -Q13_J13.T
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q13_J13]) == 7

    C18, c18, PR18, Q18 = build_pocket_full(18, [12], order_fn)
    C25, c25, PR25, Q25 = build_pocket_full(25, [18], order_fn)

    # E9 Phi_3 pocket
    C9, c9, PR9_3, Q9_3 = build_pocket_full(9, [3], order_fn)
    Q9_3J = (C9 * (c9 - c9.inv()) * PR9_3)[:8, :8]
    assert Q9_3J == -Q9_3J.T
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q9_3J]) == 1

    # Build bilinear form pairs (Re_mat, Im_mat) in Q[u] (8x8 matrices of u_tuple)
    # Note: for C8-self-adjoint O, Re_mat = C8 * O (symmetric), Im_mat = C8 * O * J = Re_mat * J
    Q_I = C8
    Q_K8inv = C8 * K8_inv
    Q_ImK8inv = C8 - Q_K8inv
    Q_PiA = (C8 * Pi_A_u).applyfunc(red_u)
    Q_PiB = (C8 * Pi_B_u).applyfunc(red_u)

    # Check skew-symmetry of Im_mat = Q_O * J for all O
    herm_check = {}
    OP_SPECS = [
        ('I', Q_I, (Q_I * J_mat).applyfunc(red_u)),
        ('K8inv', Q_K8inv, (Q_K8inv * J_mat).applyfunc(red_u)),
        ('ImK8inv', Q_ImK8inv, (Q_ImK8inv * J_mat).applyfunc(red_u)),
        ('PiA', Q_PiA, (Q_PiA * J_mat).applyfunc(red_u)),
        ('PiB', Q_PiB, (Q_PiB * J_mat).applyfunc(red_u)),
        ('Q13', Q13, (Q13 * J_mat).applyfunc(red_u)),
        ('Q18', Q18, (Q18 * J_mat).applyfunc(red_u)),
        ('Q25', Q25, (Q25 * J_mat).applyfunc(red_u)),
    ]
    for oname, Rmat, Imat in OP_SPECS:
        is_skew = (Imat + Imat.T).applyfunc(red_u).is_zero_matrix
        herm_check[oname] = is_skew
        if oname in ('I', 'K8inv', 'ImK8inv', 'PiA', 'PiB'):
            assert is_skew, f"{oname} should have skew Im_mat!"

    # Add skew-symmetrized versions for Q13, Q18, Q25 plus E13 J13 and E9 Phi_3
    for oname, QN in (('Q13', Q13), ('Q18', Q18), ('Q25', Q25)):
        Im_raw = (QN * J_mat).applyfunc(red_u)
        Im_skew = ((Im_raw - Im_raw.T) / 2).applyfunc(red_u)
        OP_SPECS.append((oname + '_skew', QN, Im_skew))
        herm_check[oname + '_skew'] = True

    OP_SPECS.append(('13_J13', Q13, Q13_J13))
    herm_check['13_J13'] = True
    # E9 Phi_3: divide Im by sqrt(3) in mpmath (exact in Q[i sqrt(3)])
    # Also test hybrid: h_I + h_{13, J13} and h_{K8inv} + h_{13, J13}
    OP_SPECS.append(('I_plus_13J13', Q_I + Q13, (C8J + Q13_J13).applyfunc(red_u)))
    OP_SPECS.append(('K8inv_plus_13J13', Q_K8inv + Q13, (Q_K8inv * J_mat + Q13_J13).applyfunc(red_u)))

    # Convert to fast 70-dps mpmath 8x8 matrices + exact u_tuple matrices for I, K8inv, 13_J13
    def mat_to_mp(M):
        out = mp.zeros(8, 8)
        for i in range(8):
            for j in range(8):
                out[i, j] = u_eval_mp(u_tuple(M[i, j]))
        return out

    def mat_to_utuple(M):
        return [[u_tuple(M[i, j]) for j in range(8)] for i in range(8)]

    OPS_MP = {}
    OPS_EXACT_U = {}
    for oname, Rmat, Imat in OP_SPECS:
        OPS_MP[oname] = (mat_to_mp(Rmat), mat_to_mp(Imat))
        if oname in ('I', 'K8inv', '13_J13'):
            OPS_EXACT_U[oname] = (mat_to_utuple(Rmat), mat_to_utuple(Imat))

    # E9 Phi_3 in mpmath (with 1/sqrt(3) on Im)
    OPS_MP['9_Phi3'] = (mat_to_mp(Q9_3), mat_to_mp(Q9_3J) / SQRT3_MP)
    herm_check['9_Phi3'] = True

    # Real baselines (Im = 0)
    for oname, Rmat in (('base', None), ('K8inv_real', Q_K8inv), ('ImK8inv_real', Q_ImK8inv),
                        ('PiA_real', Q_PiA), ('PiB_real', Q_PiB), ('Q13_real', Q13), ('Q18_real', Q18), ('Q25_real', Q25)):
        if Rmat is None:
            # base uses constant +1 on every triangle a+b+h=0
            OPS_MP[oname] = None
        else:
            OPS_MP[oname] = (mat_to_mp(Rmat), mp.zeros(8, 8))

    return dict(
        ord_name=ord_name, w_ord=w_ord, c8=c8, W=Matrix(tick.tick_matrix(w_ord).tolist()),
        J_mat=J_mat, Q13=Q13, Q13_J13=Q13_J13, Q18=Q18, Q25=Q25, Q9_3=Q9_3, Q9_3J=Q9_3J,
        herm_check=herm_check, OPS_MP=OPS_MP, OPS_EXACT_U=OPS_EXACT_U,
    )

say("\n--- Part 0A: Building exact operators & verifying J, J_13, E9 Phi_3 ---")
ORD = {nm: build_order_ops(nm) for nm in ('standard', 'bipartite')}
say(f"  Verified J^2 = -I, c8*J = J*c8, C8*J skew-symmetric, J_13^2 = -I on Phi_8, E9 Phi_3 skew-symmetric ({time.time()-T0:.2f}s)")
say("  Skew-symmetry of Im_mat = Q_O * J:")
for k, v in ORD['standard']['herm_check'].items():
    say(f"    {k:16s}: std skew={v}, bip skew={ORD['bipartite']['herm_check'].get(k)}")

# Find unique g_8 in W(E8) sending (c_{8,std}, W_std, b_std) -> (c_{8,bip}, W_bip, +b_bip)
EDGES_E8 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
def e8_tree_orient(order_1to8):
    pos = {n: idx for idx, n in enumerate(order_1to8)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in EDGES_E8)

def find_e8_conjugator(ord_src, ord_dst):
    target_c = coxeter_cartan(C8, ord_dst)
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
            assert g * coxeter_cartan(C8, ord_src) * g.inv() == target_c
            return g, wl
        for v in range(1, 9):
            out_all, in_all = True, True
            for e_idx, nb in adj[v]:
                u, w = EDGES_E8[e_idx]
                dir_v = (cur_or[e_idx] == 0) if u == v else (cur_or[e_idx] == 1)
                if dir_v: in_all = False
                else: out_all = False
            if out_all or in_all:
                nxt = list(cur_or)
                for e_idx, _ in adj[v]: nxt[e_idx] = 1 - nxt[e_idx]
                nt = tuple(nxt)
                if nt not in vis:
                    vis.add(nt)
                    q.append((nt, wl + [v]))
    raise RuntimeError("No conjugator")

h_plus, word_plus = find_e8_conjugator(std_order_N(8), bip_order_N(8))
b_std_vec = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip_vec = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
g8 = None
for k in range(30):
    cand = h_plus * (ORD['standard']['c8'] ** k)
    if cand * ORD['standard']['W'] * cand.inv() == ORD['bipartite']['W'] and cand * b_std_vec == b_bip_vec:
        g8 = cand
        break
assert g8 is not None and g8.det() == -1
assert (g8 * ORD['standard']['J_mat'] * g8.inv() - ORD['bipartite']['J_mat']).applyfunc(red_u).is_zero_matrix
say(f"  Verified unique g_8 in W(E8) (det={int(g8.det())}, word={word_plus}+c8^k): g_8 J_std g_8^-1 == J_bip identically!")
# Check whether g_8 transports Q13, Q18, Q25, Q13_J13, Q9_3, Q9_3J via bilinear congruence g_8^T Q_bip g_8 == Q_std!
for qk in ('Q13', 'Q18', 'Q25', 'Q13_J13', 'Q9_3', 'Q9_3J'):
    eq_q = (g8.T * ORD['bipartite'][qk] * g8 == ORD['standard'][qk])
    say(f"  Does g_8^T {qk}_bip g_8 == {qk}_std? {eq_q}")

# ==============================================================================
# PART 0B: Root labellings (tick 5 places & older 4 copies), E_W alignment, g_8 transport
# ==============================================================================
g8_np = np.array(g8.tolist(), dtype=np.int64)
g8_inv = g8.inv()
g8_inv_np = np.array(g8_inv.tolist(), dtype=np.int64)

def qset(kind, charge, c, opp=False):
    if opp:
        rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:
        rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

# Verify W^10 colour cycle in tick_frame_label
W_std_np = tick.tick_matrix(std_order_tick())
W10_std = np.linalg.matrix_power(W_std_np, 10)
assert ckey(e8.act(W10_std, qset('Q', Fr(2, 3), COLS3[0])[0])) == COLS3[1]
assert ckey(e8.act(W10_std, qset('Q', Fr(2, 3), COLS3[1])[0])) == COLS3[2]
assert ckey(e8.act(W10_std, qset('Q', Fr(2, 3), COLS3[2])[0])) == COLS3[0]

QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]

# Unique W^- root connecting QUc[c][i] -> QDc[c][i]
wroots = {sub(QDc[c][i], QUc[c][i]) for c in range(3) for i in range(5)}
assert len(wroots) == 1
W_ROOT_TICK = next(iter(wroots))

# Older labels sets (copies 1..4) with s1 s3 colour cycle
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in ROOTS:
    l = OL[r]
    if l.generation is None or l.generation < 0:
        continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)

# Order ucols_old along s1*s3 cycle
S13 = e8.S[1] @ e8.S[3]
c_start = sorted({colw(OL[r]) for r in Lo_old['u']})[0]
u0_s = [r for r in Lo_old['u'] if OL[r].generation == 1 and colw(OL[r]) == c_start][0]
u1_s = e8.act(S13, u0_s)
u2_s = e8.act(S13, u1_s)
assert e8.act(S13, u2_s) == u0_s
old_cols_cyc = [colw(OL[u0_s]), colw(OL[u1_s]), colw(OL[u2_s])]
assert set(old_cols_cyc) == {colw(OL[r]) for r in Lo_old['d']}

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
# Verify unique W^- root in old_label: -alpha_2 = (0, -1, 0, 0, 0, 0, 0, 0)
wroots_old = {sub(Do_4[c][i], Uo_4[c][i]) for c in range(3) for i in range(4)}
assert wroots_old == {(0, -1, 0, 0, 0, 0, 0, 0)}
W_ROOT_OLD = (0, -1, 0, 0, 0, 0, 0, 0)

# Build plain 5-2 and older entries for a given root-transport mode:
#   'std_fixed'  : standard operators, fixed TL/OL, EPS0
#   'bip_fixed'  : bipartite operators, fixed TL/OL, EPS0
#   'bip_g8'     : bipartite operators, g8-conjugated roots r' = g8(r), transported cocycle eps(r1', r2') := eps0(r1, r2)
#   'bip_g8_eps0': bipartite operators, g8-conjugated roots r' = g8(r), FIXED EPS0 (testing cocycle gauge!)
def map_root(r, use_g8):
    return e8.act(g8_np, r) if use_g8 else r

def map_eps_fn(use_g8, transport_eps):
    if use_g8 and transport_eps:
        return lambda a, b: EPS0(e8.act(g8_inv_np, a), e8.act(g8_inv_np, b))
    return EPS0

def build_plain52_entries(use_g8, transport_eps):
    eps_fn = map_eps_fn(use_g8, transport_eps)
    W_rt = map_root(W_ROOT_TICK, use_g8)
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

        ec_3 = [map_root(r, use_g8) for r in get_by_places(EC, Pc)]
        lm_3 = [map_root(r, use_g8) for r in get_by_places(LM, Pc_pairs)]
        lm_4 = lm_3 + [map_root(r, use_g8) for r in get_by_places(LM, [P])]
        qu_3 = [[map_root(r, use_g8) for r in get_by_places(QUc[c], Pc)] for c in range(3)]
        uc_3 = [[map_root(r, use_g8) for r in get_by_places(UCc[c], Pc)] for c in range(3)]
        qd_3 = [[map_root(r, use_g8) for r in get_by_places(QDc[c], Pc)] for c in range(3)]
        dc_3 = [[map_root(r, use_g8) for r in get_by_places(DCc[c], Pc_pairs)] for c in range(3)]
        dc_4 = [dc_3[c] + [map_root(r, use_g8) for r in get_by_places(DCc[c], [P])] for c in range(3)]

        H_up = {map_root(LB0[pr], use_g8) for pr in Pc_pairs}
        H_dn_strict = {map_root(L0[P], use_g8)}
        H_dn_wide = {map_root(L0[P], use_g8)} | {map_root(L0[pr], use_g8) for pr in Pc_pairs}

        def make_entries(rows, cols, is_lep, allowed_H, row_align_u=None):
            ents = []
            for i, a in enumerate(rows):
                row_sgn = eps_fn(W_rt, row_align_u[i]) if row_align_u is not None else 1
                for j, b in enumerate(cols):
                    if inner(a, b) == -1:
                        h = neg(add(a, b))
                        if h in allowed_H:
                            sgn = row_sgn * eps_fn(a, b) * sgm(eps_fn, h)
                            L_r, R_r = (b, a) if is_lep else (a, b)
                            # Keep original (unconjugated) root for place/storey lookup!
                            a_orig = e8.act(g8_inv_np, a) if use_g8 else a
                            b_orig = e8.act(g8_inv_np, b) if use_g8 else b
                            L_orig = e8.act(g8_inv_np, L_r) if use_g8 else L_r
                            R_orig = e8.act(g8_inv_np, R_r) if use_g8 else R_r
                            h_orig = e8.act(g8_inv_np, h) if use_g8 else h
                            ents.append((i, j, sgn, a, b, L_orig, R_orig, a_orig, b_orig, h_orig))
            return ents

        out[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc,
            up=[make_entries(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_entries(qd_3[c], dc_3[c], False, H_dn_strict, qu_3[c]) for c in range(3)],
            dn_wide=[make_entries(qd_3[c], dc_4[c], False, H_dn_wide, qu_3[c]) for c in range(3)],
            lep_strict=make_entries(ec_3, lm_3, True, H_dn_strict),
            lep_wide=make_entries(ec_3, lm_4, True, H_dn_wide),
        )
    return out

def build_older_entries_mode(use_g8, transport_eps):
    eps_fn = map_eps_fn(use_g8, transport_eps)
    W_rt = map_root(W_ROOT_OLD, use_g8)
    def make_old(rows, cols, row_align_u=None):
        ents = []
        for i, a0 in enumerate(rows):
            a = map_root(a0, use_g8)
            row_sgn = eps_fn(W_rt, map_root(row_align_u[i], use_g8)) if row_align_u is not None else 1
            for j, b0 in enumerate(cols):
                b = map_root(b0, use_g8)
                if inner(a, b) == -1:
                    h = neg(add(a, b))
                    if h in R_SET:
                        sgn = row_sgn * eps_fn(a, b) * sgm(eps_fn, h)
                        ents.append((i, j, sgn, a, b, a0, b0, neg(add(a0, b0))))
        return ents
    return dict(
        e=make_old(Eo_4, ECo_4),
        d=[make_old(Do_4[c], DCo_4[c], Uo_4[c]) for c in range(3)],
        u=[make_old(Uo_4[c], UCo_4[c]) for c in range(3)],
    )

# Precompute storey & multi-storey weights for roots (in original tick / old labels)
PLACE_MIR = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
STOREY_MIR = {1: 9, 2: 9, 3: 9, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}

def root_mir_tick(r, ten_orig, rule):
    if rule == 'ten_mirror':
        return PLACE_MIR[places(ten_orig)[0]]
    elif rule == 'root_storey':
        return STOREY_MIR[ROOT_STOREY[r]]
    elif rule == 'min_place':
        return min(PLACE_MIR[p] for p in places(r))
    elif rule == 'max_place':
        return max(PLACE_MIR[p] for p in places(r))
    raise ValueError(rule)

MIR_OLD_A = {1: 18, 2: 25, 3: 38, 4: 38}
MIR_OLD_B = {1: 13, 2: 18, 3: 25, 4: 38}

# ==============================================================================
# PART 0C: Exact 70-dps Hermitian Eigensolver, CKM V = U_L^+ D_L, Jarlskog J_CKM
# ==============================================================================
R_MP_VECS = {r: mp.matrix([mp.mpf(x) for x in r]) for r in R_LIST}

def eval_pairing_mp(ord_name, op_name, a, b):
    """Evaluate h_O(a, b) = <a, O b> + i <a, O J b> in 70-dps mpmath."""
    ops = ORD[ord_name]['OPS_MP'][op_name]
    if ops is None:
        return mp.mpc(1, 0)
    Rmat, Imat = ops
    va = R_MP_VECS[a]
    vb = R_MP_VECS[b]
    re_v = (va.T * Rmat * vb)[0, 0]
    im_v = (va.T * Imat * vb)[0, 0]
    return mp.mpc(re_v, im_v)

def pair_cache_for_order(ord_name, op_name):
    cache = {}
    ops = ORD[ord_name]['OPS_MP'][op_name]
    if ops is None:
        for a, b in PAIRS_M1:
            cache[(a, b)] = mp.mpc(1, 0)
        return cache
    Rmat, Imat = ops
    # Fast dot using Python lists of mpmath numbers
    R_list = [[Rmat[i, j] for j in range(8)] for i in range(8)]
    I_list = [[Imat[i, j] for j in range(8)] for i in range(8)]
    for a, b in PAIRS_M1:
        re_s = mp.mpf(0)
        im_s = mp.mpf(0)
        for i in range(8):
            ai = a[i]
            if ai:
                Rr = R_list[i]
                Ir = I_list[i]
                for j in range(8):
                    bj = b[j]
                    if bj:
                        ab = ai * bj
                        re_s += ab * Rr[j]
                        im_s += ab * Ir[j]
        cache[(a, b)] = mp.mpc(re_s, im_s)
    return cache

def herm_eigs_U_mp(G):
    """Exact 70-dps Hermitian eigensystem of 3x3 (or 4x4) G = M M^H -> (masses_asc, U)."""
    nr = G.rows
    H = mp.zeros(nr, nr)
    for i in range(nr):
        H[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            H[i, j] = v
            H[j, i] = mp.conj(v)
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
    # Rank check
    tol = mp.mpf('1e-25') * (masses[-1] if masses[-1] > 0 else mp.mpf(1))
    rank = sum(1 for m in masses if m > tol)
    # Check degeneracy (relative gap < 1e-20)
    degen = False
    for i in range(nr - 1):
        if masses[i + 1] > tol and abs(masses[i + 1] - masses[i]) <= mp.mpf('1e-20') * masses[-1]:
            degen = True
    return dict(rank=rank, masses=masses, evals=evals, U=U, H=H, degen=degen)

def compute_ckm_mp(U_res, D_res):
    """Given 3x3 U_res and D_res, compute V = U_L^H D_L, |V|, and Jarlskog J_CKM."""
    if U_res['rank'] < 3 or D_res['rank'] < 3 or U_res['degen'] or D_res['degen']:
        return None
    V = U_res['U'].H * D_res['U']
    # Verify unitarity
    err_unit = max(abs((V.H * V - mp.eye(3))[i, j]) for i in range(3) for j in range(3))
    assert err_unit < mp.mpf('1e-50'), err_unit
    # Jarlskog invariant J = Im(V_01 V_12 V_02* V_11*)
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    # Cross-check exact determinant identity on normalized H matrices (avoids O(lam^72) cancellation noise):
    # det(-i [HU, HD]) = 2 J_CKM prod(eu_norm) prod(ed_norm)
    eu_max = U_res['evals'][2]
    ed_max = D_res['evals'][2]
    HU = U_res['H'] / eu_max
    HD = D_res['H'] / ed_max
    comm = HU * HD - HD * HU
    M_c = -mp.mpc(0, 1) * comm
    det_c = (M_c[0,0]*(M_c[1,1]*M_c[2,2] - M_c[1,2]*M_c[2,1])
           - M_c[0,1]*(M_c[1,0]*M_c[2,2] - M_c[1,2]*M_c[2,0])
           + M_c[0,2]*(M_c[1,0]*M_c[2,1] - M_c[1,1]*M_c[2,0]))
    eu = [v / eu_max for v in U_res['evals']]
    ed = [v / ed_max for v in D_res['evals']]
    prod_u = (eu[1] - eu[0]) * (eu[2] - eu[0]) * (eu[2] - eu[1])
    prod_d = (ed[1] - ed[0]) * (ed[2] - ed[0]) * (ed[2] - ed[1])
    rhs = 2 * J_ckm * prod_u * prod_d
    assert abs(mp.im(det_c)) < mp.mpf('1e-45')
    assert abs(abs(mp.re(det_c)) - abs(rhs)) < mp.mpf('1e-45'), (det_c, rhs)
    V_abs = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    n_zeros = sum(1 for i in range(3) for j in range(3) if abs(V[i, j]) < mp.mpf('1e-12'))
    return dict(
        V=V, V_abs=V_abs,
        Vus=V_abs[0][1], Vcb=V_abs[1][2], Vub=V_abs[0][2],
        J_ckm=float(J_ckm), abs_J_ckm=float(abs(J_ckm)),
        det_comm=float(mp.re(det_c)), n_zeros=n_zeros,
    )

def sv_ratios(ms):
    if len(ms) != 3 or ms[0] <= mp.mpf('1e-25') * max(mp.mpf(1), ms[-1]):
        return None
    return (float(ms[1] / ms[0]), float(ms[2] / ms[1]), float(ms[2] / ms[0]))

def sv_equal(m1, m2):
    ref = max(m1[-1], m2[-1], mp.mpf(1))
    return all(abs(a - b) < mp.mpf('1e-25') * ref for a, b in zip(m1, m2))

def sv_prop(m1, m2):
    if m1[0] <= mp.mpf('1e-25') * max(m1[-1], mp.mpf(1)) or m2[0] <= mp.mpf('1e-25') * max(m2[-1], mp.mpf(1)):
        return False
    rats = [m1[i] / m2[i] for i in range(len(m1))]
    return all(abs(r - rats[0]) < mp.mpf('1e-25') * abs(rats[0]) for r in rats)

# ==============================================================================
# PART 1: EXACT ALGEBRAIC PROOF OF J_CKM != 0 IN Q[u]/<P8(u)> & Q
# ==============================================================================
say("\n" + "=" * 95)
say("PART 1: Exact Algebraic Proof that <a, O J b> and J_13 = c_13^2 turn on J_CKM != 0")
say("=" * 95)

P52_STD = build_plain52_entries(use_g8=False, transport_eps=True)
P52_BIP_FIXED = build_plain52_entries(use_g8=False, transport_eps=True)
P52_BIP_G8 = build_plain52_entries(use_g8=True, transport_eps=True)
P52_BIP_G8_EPS0 = build_plain52_entries(use_g8=True, transport_eps=False)

def exact_gram_3x3_u(entries, Re_u, Im_u):
    """Exact 3x3 Hermitian Gram matrix G = M M^H in Q[u]/<P8>[i], as (G_re, G_im)."""
    zero_u = (Fr(0),) * 8
    M_re = [[zero_u]*3 for _ in range(3)]
    M_im = [[zero_u]*3 for _ in range(3)]
    for (i, j, sgn, a, b, L_o, R_o, a_o, b_o, h_o) in entries:
        re_s = zero_u
        im_s = zero_u
        for r_idx in range(8):
            ar = a[r_idx]
            if ar:
                for c_idx in range(8):
                    bc = b[c_idx]
                    if bc:
                        ab = Fr(sgn * ar * bc)
                        re_s = u_add(re_s, u_scale(Re_u[r_idx][c_idx], ab))
                        im_s = u_add(im_s, u_scale(Im_u[r_idx][c_idx], ab))
        M_re[i][j] = u_add(M_re[i][j], re_s)
        M_im[i][j] = u_add(M_im[i][j], im_s)
    G_re = [[zero_u]*3 for _ in range(3)]
    G_im = [[zero_u]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            sr = zero_u; si = zero_u
            for k in range(3):
                # (a + i b)(c - i d) = (ac + bd) + i(bc - ad)
                ac = u_mul(M_re[i][k], M_re[j][k])
                bd = u_mul(M_im[i][k], M_im[j][k])
                bc = u_mul(M_im[i][k], M_re[j][k])
                ad = u_mul(M_re[i][k], M_im[j][k])
                sr = u_add(sr, u_add(ac, bd))
                si = u_add(si, u_sub(bc, ad))
            G_re[i][j] = sr
            G_im[i][j] = si
    return G_re, G_im

def exact_det_comm_u(HU_r, HU_i, HD_r, HD_i):
    """Exact det(-i [H_U, H_D]) in Q[u]/<P8(u)>."""
    # [HU, HD] = HU*HD - HD*HU; -i * (X + i Y) = Y - i X
    zero_u = (Fr(0),) * 8
    def mm(Ar, Ai, Br, Bi):
        Cr = [[zero_u]*3 for _ in range(3)]
        Ci = [[zero_u]*3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                sr = zero_u; si = zero_u
                for k in range(3):
                    sr = u_add(sr, u_sub(u_mul(Ar[i][k], Br[k][j]), u_mul(Ai[i][k], Bi[k][j])))
                    si = u_add(si, u_add(u_mul(Ar[i][k], Bi[k][j]), u_mul(Ai[i][k], Br[k][j])))
                Cr[i][j] = sr; Ci[i][j] = si
        return Cr, Ci
    UD_r, UD_i = mm(HU_r, HU_i, HD_r, HD_i)
    DU_r, DU_i = mm(HD_r, HD_i, HU_r, HU_i)
    # -i * (UD - DU) = (UD_i - DU_i) + i * (DU_r - UD_r)
    Mr = [[u_sub(UD_i[i][j], DU_i[i][j]) for j in range(3)] for i in range(3)]
    Mi = [[u_sub(DU_r[i][j], UD_r[i][j]) for j in range(3)] for i in range(3)]
    # 3x3 complex determinant
    def cmul(ar, ai, br, bi):
        return (u_sub(u_mul(ar, br), u_mul(ai, bi)), u_add(u_mul(ar, bi), u_mul(ai, br)))
    def csub(a, b): return (u_sub(a[0], b[0]), u_sub(a[1], b[1]))
    def cadd(a, b): return (u_add(a[0], b[0]), u_add(a[1], b[1]))
    t0 = cmul(Mr[0][0], Mi[0][0], *csub(cmul(Mr[1][1], Mi[1][1], Mr[2][2], Mi[2][2]), cmul(Mr[1][2], Mi[1][2], Mr[2][1], Mi[2][1])))
    t1 = cmul(Mr[0][1], Mi[0][1], *csub(cmul(Mr[1][0], Mi[1][0], Mr[2][2], Mi[2][2]), cmul(Mr[1][2], Mi[1][2], Mr[2][0], Mi[2][0])))
    t2 = cmul(Mr[0][2], Mi[0][2], *csub(cmul(Mr[1][0], Mi[1][0], Mr[2][1], Mi[2][1]), cmul(Mr[1][1], Mi[1][1], Mr[2][0], Mi[2][0])))
    return cadd(csub(t0, t1), t2)

pd4X = P52_STD[('4', 'X')]
zero_u = (Fr(0),) * 8
for oname in ('I', 'K8inv', '13_J13'):
    Re_u, Im_u = ORD['standard']['OPS_EXACT_U'][oname]
    GU_r = [[zero_u]*3 for _ in range(3)]
    GU_i = [[zero_u]*3 for _ in range(3)]
    GD_r = [[zero_u]*3 for _ in range(3)]
    GD_i = [[zero_u]*3 for _ in range(3)]
    for c in range(3):
        ur, ui = exact_gram_3x3_u(pd4X['up'][c], Re_u, Im_u)
        dr, di = exact_gram_3x3_u(pd4X['dn_strict'][c], Re_u, Im_u)
        for i in range(3):
            for j in range(3):
                GU_r[i][j] = u_add(GU_r[i][j], ur[i][j])
                GU_i[i][j] = u_add(GU_i[i][j], ui[i][j])
                GD_r[i][j] = u_add(GD_r[i][j], dr[i][j])
                GD_i[i][j] = u_add(GD_i[i][j], di[i][j])
    det_re, det_im = exact_det_comm_u(GU_r, GU_i, GD_r, GD_i)
    assert det_im == zero_u
    det_poly = sum(sp.Rational(det_re[k].numerator, det_re[k].denominator) * u_sym**k for k in range(8))
    det_val = float(u_eval_mp(det_re))
    say(f"  P=4X exact colour-trace det(-i[G_U, G_D]) for h_{oname}:")
    say(f"    nonzero={det_re != zero_u}, num={det_val:.8g}, exact Q[u] = {det_poly}")

# ==============================================================================
# PART 2: PLAIN 5-2 SCAN (ALL 10 PAIRS) ACROSS OPERATORS, ORDERS, AND WEIGHTS
# ==============================================================================
say("\n" + "=" * 95)
say("PART 2: PLAIN 5-2 (ALL 10 PAIRS) — Operators, g_8 Conjugation, e^{2pi i/3}, and Multi-Storey lambda_N")
say("=" * 95)

OP_LIST = [
    'base', 'K8inv_real', 'ImK8inv_real', 'PiA_real', 'PiB_real', 'Q13_real', 'Q18_real', 'Q25_real',
    'I', 'K8inv', 'ImK8inv', 'PiA', 'PiB', 'Q13', 'Q18', 'Q25',
    'Q13_skew', 'Q18_skew', 'Q25_skew', '13_J13', '9_Phi3', 'I_plus_13J13', 'K8inv_plus_13J13',
]

# Precompute pair caches for standard and bipartite
PAIR_CACHE = {}
for ord_name in ('standard', 'bipartite'):
    PAIR_CACHE[ord_name] = {oname: pair_cache_for_order(ord_name, oname) for oname in OP_LIST}
say(f"  Precomputed exact 70-dps pair caches for {len(OP_LIST)} operators x 2 orders ({time.time()-T0:.2f}s)")

# Leg weight builders for multi-storey lambda_N on plain 5-2
# w_tag in: ('none', None), ('dist_prod', rule), ('dist_sqrt', rule), ('dist_sum', rule), ('lampow_prod', rule)
LEG_WEIGHTS = [
    ('none', None, None),
    ('dist_prod_ten', DIST_SCALE, 'ten_mirror'),
    ('dist_prod_root', DIST_SCALE, 'root_storey'),
    ('dist_prod_min', DIST_SCALE, 'min_place'),
    ('dist_sqrt_ten', {k: mp.sqrt(v) for k, v in DIST_SCALE.items()}, 'ten_mirror'),
    ('lampow_prod_ten', LAMPOW_SCALE, 'ten_mirror'),
]

def build_plain_mat_mp(entries, nr, nc, pcache, scale_map=None, rule=None):
    M = mp.zeros(nr, nc)
    for (i, j, sgn, a, b, L_o, R_o, a_o, b_o, h_o) in entries:
        w = pcache[(a, b)]
        if scale_map is not None:
            wL = scale_map[root_mir_tick(L_o, a_o, rule)]
            wR = scale_map[root_mir_tick(R_o, a_o, rule)]
            w = w * wL * wR
        M[i, j] += sgn * w
    return M

def eval_plain52_suite(mode_name, ord_name, p52_data, op_list, leg_weights, collect_records=True):
    summary = {}
    records = []
    for oname in op_list:
        pcache = PAIR_CACHE[ord_name][oname]
        for (lw_name, sc_map, rule) in leg_weights:
            key = f"{oname}__{lw_name}"
            up_r3_c0 = 0; up_r3_all3 = 0; up_r3_tr = 0; up_r3_om = 0
            lep_eq_dn_s = 0; lep_eq_dn_w = 0; lep_c_dn_s = 0
            j_nz_tr = 0; j_nz_c0 = 0; j_nz_om = 0
            max_j_tr = 0.0; max_j_om = 0.0
            max_u_r = 0.0; max_d_r = 0.0; max_l_r = 0.0
            p4X_snap = None

            for P in PAIRS:
                pd = p52_data[P]
                U_mats = [build_plain_mat_mp(pd['up'][c], 3, 3, pcache, sc_map, rule) for c in range(3)]
                Ds_mats = [build_plain_mat_mp(pd['dn_strict'][c], 3, 3, pcache, sc_map, rule) for c in range(3)]
                Dw_mats = [build_plain_mat_mp(pd['dn_wide'][c], 3, 4, pcache, sc_map, rule) for c in range(3)]
                Ls_mat = build_plain_mat_mp(pd['lep_strict'], 3, 3, pcache, sc_map, rule)
                Lw_mat = build_plain_mat_mp(pd['lep_wide'], 3, 4, pcache, sc_map, rule)

                # Eigensystems: colour 0, all 3 colours, colour trace, and coherent e^{2pi i/3} sum!
                U_c0 = herm_eigs_U_mp(U_mats[0] * U_mats[0].H)
                U_all_r = [U_c0['rank']] + [herm_eigs_U_mp(U_mats[c] * U_mats[c].H)['rank'] for c in (1, 2)]
                GU_tr = sum((M * M.H for M in U_mats), mp.zeros(3, 3))
                U_tr = herm_eigs_U_mp(GU_tr)
                U_om_mat = sum(((OMEGA_MP**c) * U_mats[c] for c in range(3)), mp.zeros(3, 3))
                U_om = herm_eigs_U_mp(U_om_mat * U_om_mat.H)

                Ds_c0 = herm_eigs_U_mp(Ds_mats[0] * Ds_mats[0].H)
                GDs_tr = sum((M * M.H for M in Ds_mats), mp.zeros(3, 3))
                Ds_tr = herm_eigs_U_mp(GDs_tr)
                Ds_om_mat = sum(((OMEGA_MP**c) * Ds_mats[c] for c in range(3)), mp.zeros(3, 3))
                Ds_om = herm_eigs_U_mp(Ds_om_mat * Ds_om_mat.H)

                GDw_tr = sum((M * M.H for M in Dw_mats), mp.zeros(3, 3))
                Dw_tr = herm_eigs_U_mp(GDw_tr)
                Dw_om_mat = sum(((OMEGA_MP**c) * Dw_mats[c] for c in range(3)), mp.zeros(3, 4))
                Dw_om = herm_eigs_U_mp(Dw_om_mat * Dw_om_mat.H)

                Ls_sp = herm_eigs_U_mp(Ls_mat * Ls_mat.H)
                Lw_sp = herm_eigs_U_mp(Lw_mat * Lw_mat.H)

                if U_c0['rank'] == 3: up_r3_c0 += 1
                if all(r == 3 for r in U_all_r): up_r3_all3 += 1
                if U_tr['rank'] == 3: up_r3_tr += 1
                if U_om['rank'] == 3: up_r3_om += 1

                if sv_equal(Ls_sp['masses'], Ds_tr['masses']) or sv_equal(Ls_sp['masses'], Ds_c0['masses']):
                    lep_eq_dn_s += 1
                if sv_equal(Lw_sp['masses'], Dw_tr['masses']):
                    lep_eq_dn_w += 1
                if sv_prop(Ls_sp['masses'], Ds_tr['masses']):
                    lep_c_dn_s += 1

                ckm_tr = compute_ckm_mp(U_tr, Ds_tr)
                ckm_c0 = compute_ckm_mp(U_c0, Ds_c0)
                ckm_om = compute_ckm_mp(U_om, Ds_om)
                # Also check trace U vs wide D, and omega U vs omega2 D!
                ckm_tr_w = compute_ckm_mp(U_tr, Dw_tr)
                ckm_om_w = compute_ckm_mp(U_om, Dw_om)

                if ckm_tr and ckm_tr['abs_J_ckm'] > 1e-15:
                    j_nz_tr += 1
                    max_j_tr = max(max_j_tr, ckm_tr['abs_J_ckm'])
                if ckm_c0 and ckm_c0['abs_J_ckm'] > 1e-15:
                    j_nz_c0 += 1
                if ckm_om and ckm_om['abs_J_ckm'] > 1e-15:
                    j_nz_om += 1
                    max_j_om = max(max_j_om, ckm_om['abs_J_ckm'])

                ru = sv_ratios(U_tr['masses']); rd = sv_ratios(Ds_tr['masses']); rl = sv_ratios(Ls_sp['masses'])
                if ru: max_u_r = max(max_u_r, ru[2])
                if rd: max_d_r = max(max_d_r, rd[2])
                if rl: max_l_r = max(max_l_r, rl[2])

                if collect_records:
                    for tag_c, U_s, D_s, L_s, ckm_s in [
                        ('trace_strict', U_tr, Ds_tr, Ls_sp, ckm_tr),
                        ('trace_wide', U_tr, Dw_tr, Lw_sp, ckm_tr_w),
                        ('c0_strict', U_c0, Ds_c0, Ls_sp, ckm_c0),
                        ('omega_strict', U_om, Ds_om, Ls_sp, ckm_om),
                        ('omega_wide', U_om, Dw_om, Lw_sp, ckm_om_w),
                    ]:
                        records.append(dict(
                            table='plain52', mode=mode_name, op=oname, leg=lw_name, place=pd['Pstr'], variant=tag_c,
                            u_masses=[float(v) for v in U_s['masses']],
                            d_masses=[float(v) for v in D_s['masses']],
                            l_masses=[float(v) for v in L_s['masses']],
                            u_rat=sv_ratios(U_s['masses']), d_rat=sv_ratios(D_s['masses']), l_rat=sv_ratios(L_s['masses']),
                            ckm=None if ckm_s is None else dict(Vus=ckm_s['Vus'], Vcb=ckm_s['Vcb'], Vub=ckm_s['Vub'], J=ckm_s['J_ckm'], absJ=ckm_s['abs_J_ckm'], n_zeros=ckm_s['n_zeros']),
                        ))
                if P == ('4', 'X'):
                    p4X_snap = dict(
                        u_tr=[round(float(v), 5) for v in U_tr['masses']],
                        d_tr=[round(float(v), 5) for v in Ds_tr['masses']],
                        l_s=[round(float(v), 5) for v in Ls_sp['masses']],
                        ckm_tr=None if ckm_tr is None else (round(ckm_tr['Vus'], 4), round(ckm_tr['Vcb'], 4), round(ckm_tr['Vub'], 4), ckm_tr['J_ckm']),
                        ckm_c0=None if ckm_c0 is None else (round(ckm_c0['Vus'], 4), round(ckm_c0['Vcb'], 4), round(ckm_c0['Vub'], 4), ckm_c0['J_ckm']),
                    )
            summary[key] = dict(
                op=oname, leg=lw_name,
                up_r3=(up_r3_c0, up_r3_all3, up_r3_tr, up_r3_om),
                lep_eq_dn=(lep_eq_dn_s, lep_eq_dn_w, lep_c_dn_s),
                j_nz=(j_nz_tr, j_nz_c0, j_nz_om),
                max_j=(max_j_tr, max_j_om),
                max_ratios=(max_u_r, max_d_r, max_l_r),
                p4X=p4X_snap,
            )
    return summary, records

say("\n  Running Plain 5-2 baseline (no multi-storey leg weights) across all 23 operators...")
SUM_P52_STD, REC_P52_STD = eval_plain52_suite('std', 'standard', P52_STD, OP_LIST, [LEG_WEIGHTS[0]])
SUM_P52_BIP_FIX, REC_P52_BIP_FIX = eval_plain52_suite('bip_fixed', 'bipartite', P52_BIP_FIXED, OP_LIST, [LEG_WEIGHTS[0]])
SUM_P52_BIP_G8, REC_P52_BIP_G8 = eval_plain52_suite('bip_g8', 'bipartite', P52_BIP_G8, OP_LIST, [LEG_WEIGHTS[0]])
SUM_P52_BIP_G8_EPS0, REC_P52_BIP_G8_EPS0 = eval_plain52_suite('bip_g8_eps0', 'bipartite', P52_BIP_G8_EPS0, OP_LIST[:14], [LEG_WEIGHTS[0]], collect_records=True)

say("  [Plain 5-2, Standard Order, no leg weights]:")
for oname in OP_LIST:
    s = SUM_P52_STD[f"{oname}__none"]
    p4 = s['p4X']
    say(f"    {oname:16s}: up_r3(c0,all3,tr,om)={s['up_r3']} | lep=dn(s,w,c)={s['lep_eq_dn']} | J!=0(tr,c0,om)={s['j_nz']} max|J|(tr,om)=({s['max_j'][0]:.3e},{s['max_j'][1]:.3e}) | P=4X CKM_tr={p4['ckm_tr']}")

# Check full spectrum + CKM g_8 invariance vs fixed-label divergence
def recs_match(rec_list_a, rec_list_b, op_name):
    ra = [r for r in rec_list_a if r['op'] == op_name and r['leg'] == 'none' and r['variant'] == 'trace_strict']
    rb = [r for r in rec_list_b if r['op'] == op_name and r['leg'] == 'none' and r['variant'] == 'trace_strict']
    if len(ra) != len(rb): return False
    for a, b in zip(ra, rb):
        for k in ('u_masses', 'd_masses', 'l_masses'):
            if any(abs(x - y) > 1e-12 * max(1.0, abs(x)) for x, y in zip(a[k], b[k])):
                return False
        if (a['ckm'] is None) != (b['ckm'] is None): return False
        if a['ckm'] is not None:
            for k in ('Vus', 'Vcb', 'Vub', 'absJ'):
                if abs(a['ckm'][k] - b['ckm'][k]) > 1e-12:
                    return False
    return True

say("\n  [g_8 Conjugation vs Fixed Labels Check on Plain 5-2 (full spectra & CKM across all 10 pairs)]:")
for oname in OP_LIST:
    s_std = SUM_P52_STD[f"{oname}__none"]
    s_fix = SUM_P52_BIP_FIX[f"{oname}__none"]
    s_g8 = SUM_P52_BIP_G8[f"{oname}__none"]
    invar_g8 = recs_match(REC_P52_STD, REC_P52_BIP_G8, oname)
    invar_fix = recs_match(REC_P52_STD, REC_P52_BIP_FIX, oname)
    invar_eps0 = recs_match(REC_P52_STD, REC_P52_BIP_G8_EPS0, oname) if oname in OP_LIST[:14] else None
    say(f"    {oname:16s}: std==bip_g8: {str(invar_g8):5s} | std==bip_g8_eps0: {str(invar_eps0):5s} | std==bip_fixed: {str(invar_fix):5s} (std_tr={s_std['up_r3'][2]}, fix_tr={s_fix['up_r3'][2]}, std_J={s_std['j_nz'][0]}, fix_J={s_fix['j_nz'][0]})")

# Now run multi-storey leg weights on key operators
MS_OPS = ['base', 'I', 'K8inv', 'ImK8inv', 'PiA', 'PiB', 'Q13', 'Q18', 'Q25', '13_J13', '9_Phi3']
say("\n  Running Plain 5-2 WITH multi-storey growth weights lambda_N (standard & bip_g8)...")
SUM_P52_STD_MS, REC_P52_STD_MS = eval_plain52_suite('std', 'standard', P52_STD, MS_OPS, LEG_WEIGHTS[1:])
SUM_P52_BIP_MS, REC_P52_BIP_MS = eval_plain52_suite('bip_g8', 'bipartite', P52_BIP_G8, MS_OPS, LEG_WEIGHTS[1:])
SUM_P52_BIP_FIX_MS, REC_P52_BIP_FIX_MS = eval_plain52_suite('bip_fixed', 'bipartite', P52_BIP_FIXED, ['base', 'I', 'K8inv', '13_J13'], LEG_WEIGHTS[1:3])

for k, s in list(SUM_P52_STD_MS.items())[:15]:
    say(f"    [std MS] {k:32s}: up_r3={s['up_r3']} | lep=dn={s['lep_eq_dn']} | J!=0={s['j_nz']} max|J|={s['max_j'][0]:.3e} | max_r(U,D,L)=({s['max_ratios'][0]:.2g},{s['max_ratios'][1]:.2g},{s['max_ratios'][2]:.2g})")

# ==============================================================================
# PART 3: OLDER 4x4 AND 3x3 COPY SUBTABLES
# ==============================================================================
say("\n" + "=" * 95)
say("PART 3: OLDER 4x4 AND 3x3 COPY SUBTABLES — Operators, e^{2pi i/3} (s1 s3), and lambda_N")
say("=" * 95)

OLD_STD = build_older_entries_mode(use_g8=False, transport_eps=True)
OLD_BIP_FIX = build_older_entries_mode(use_g8=False, transport_eps=True)
OLD_BIP_G8 = build_older_entries_mode(use_g8=True, transport_eps=True)

SUB_3X3 = list(itertools.combinations(range(4), 3))
OLD_LEG_WEIGHTS = [
    ('none', None, None),
    ('dist_18_25_38', DIST_SCALE, MIR_OLD_A),
    ('dist_13_18_25_38', DIST_SCALE, MIR_OLD_B),
    ('lampow_18_25_38', LAMPOW_SCALE, MIR_OLD_A),
]

def build_old_mat_mp(entries, idx_set, pcache, sc_map=None, mir_map=None):
    pos = {g: k for k, g in enumerate(idx_set)}
    n = len(idx_set)
    M = mp.zeros(n, n)
    for (i, j, sgn, a, b, a0, b0, h0) in entries:
        if i in pos and j in pos:
            w = pcache[(a, b)]
            if sc_map is not None:
                w = w * sc_map[mir_map[i + 1]] * sc_map[mir_map[j + 1]]
            M[pos[i], pos[j]] += sgn * w
    return M

def eval_older_suite(mode_name, ord_name, old_data, op_list, leg_weights):
    summary = {}
    records = []
    for oname in op_list:
        pcache = PAIR_CACHE[ord_name][oname]
        for (lw_name, sc_map, mir_map) in leg_weights:
            key = f"{oname}__{lw_name}"
            # 4x4 check
            L4 = build_old_mat_mp(old_data['e'], (0,1,2,3), pcache, sc_map, mir_map)
            D4 = [build_old_mat_mp(old_data['d'][c], (0,1,2,3), pcache, sc_map, mir_map) for c in range(3)]
            U4 = [build_old_mat_mp(old_data['u'][c], (0,1,2,3), pcache, sc_map, mir_map) for c in range(3)]
            spL4 = herm_eigs_U_mp(L4 * L4.H)
            spD4 = herm_eigs_U_mp(sum((M * M.H for M in D4), mp.zeros(4, 4)))
            spU4 = herm_eigs_U_mp(sum((M * M.H for M in U4), mp.zeros(4, 4)))
            eq4_L = abs(spL4['masses'][0]-spL4['masses'][1]) < mp.mpf('1e-25')*max(spL4['masses'][-1],1) and abs(spL4['masses'][2]-spL4['masses'][3]) < mp.mpf('1e-25')*max(spL4['masses'][-1],1)
            eq4_U = abs(spU4['masses'][0]-spU4['masses'][1]) < mp.mpf('1e-25')*max(spU4['masses'][-1],1) and abs(spU4['masses'][2]-spU4['masses'][3]) < mp.mpf('1e-25')*max(spU4['masses'][-1],1)

            r3_L = 0; r3_D = 0; r3_U = 0; r3_Uc0 = 0
            lep_eq_dn = 0; j_nz_tr = 0; j_nz_om = 0; max_j = 0.0
            for tr in SUB_3X3:
                L3 = build_old_mat_mp(old_data['e'], tr, pcache, sc_map, mir_map)
                D3 = [build_old_mat_mp(old_data['d'][c], tr, pcache, sc_map, mir_map) for c in range(3)]
                U3 = [build_old_mat_mp(old_data['u'][c], tr, pcache, sc_map, mir_map) for c in range(3)]

                spL = herm_eigs_U_mp(L3 * L3.H)
                spD_tr = herm_eigs_U_mp(sum((M * M.H for M in D3), mp.zeros(3, 3)))
                spU_tr = herm_eigs_U_mp(sum((M * M.H for M in U3), mp.zeros(3, 3)))
                spU_c0 = herm_eigs_U_mp(U3[0] * U3[0].H)
                spD_c0 = herm_eigs_U_mp(D3[0] * D3[0].H)
                D3_om_m = sum(((OMEGA_MP**c) * D3[c] for c in range(3)), mp.zeros(3, 3))
                U3_om_m = sum(((OMEGA_MP**c) * U3[c] for c in range(3)), mp.zeros(3, 3))
                spD_om = herm_eigs_U_mp(D3_om_m * D3_om_m.H)
                spU_om = herm_eigs_U_mp(U3_om_m * U3_om_m.H)

                if spL['rank'] == 3: r3_L += 1
                if spD_tr['rank'] == 3: r3_D += 1
                if spU_tr['rank'] == 3: r3_U += 1
                if spU_c0['rank'] == 3: r3_Uc0 += 1
                if sv_equal(spL['masses'], spD_tr['masses']): lep_eq_dn += 1

                ckm_tr = compute_ckm_mp(spU_tr, spD_tr)
                ckm_c0 = compute_ckm_mp(spU_c0, spD_c0)
                ckm_om = compute_ckm_mp(spU_om, spD_om)
                if ckm_tr and ckm_tr['abs_J_ckm'] > 1e-15:
                    j_nz_tr += 1
                    max_j = max(max_j, ckm_tr['abs_J_ckm'])
                if ckm_om and ckm_om['abs_J_ckm'] > 1e-15:
                    j_nz_om += 1

                ctag = str(tuple(i + 1 for i in tr))
                for tag_c, Us, Ds, Ls, cs in [
                    ('trace', spU_tr, spD_tr, spL, ckm_tr),
                    ('c0', spU_c0, spD_c0, spL, ckm_c0),
                    ('omega', spU_om, spD_om, spL, ckm_om),
                ]:
                    records.append(dict(
                        table='old_3x3', mode=mode_name, op=oname, leg=lw_name, place=ctag, variant=tag_c,
                        u_masses=[float(v) for v in Us['masses']],
                        d_masses=[float(v) for v in Ds['masses']],
                        l_masses=[float(v) for v in Ls['masses']],
                        u_rat=sv_ratios(Us['masses']), d_rat=sv_ratios(Ds['masses']), l_rat=sv_ratios(Ls['masses']),
                        ckm=None if cs is None else dict(Vus=cs['Vus'], Vcb=cs['Vcb'], Vub=cs['Vub'], J=cs['J_ckm'], absJ=cs['abs_J_ckm'], n_zeros=cs['n_zeros']),
                    ))
            summary[key] = dict(
                op=oname, leg=lw_name,
                eq4_L_U=(eq4_L, eq4_U),
                ranks4=(spL4['rank'], spD4['rank'], spU4['rank']),
                r3_3x3=(r3_L, r3_D, r3_U, r3_Uc0),
                lep_eq_dn=lep_eq_dn, j_nz=(j_nz_tr, j_nz_om), max_j=max_j,
            )
    return summary, records

SUM_OLD_STD, REC_OLD_STD = eval_older_suite('std', 'standard', OLD_STD, OP_LIST, [OLD_LEG_WEIGHTS[0]])
SUM_OLD_BIP_G8, REC_OLD_BIP_G8 = eval_older_suite('bip_g8', 'bipartite', OLD_BIP_G8, OP_LIST, [OLD_LEG_WEIGHTS[0]])
SUM_OLD_BIP_FIX, REC_OLD_BIP_FIX = eval_older_suite('bip_fixed', 'bipartite', OLD_BIP_FIX, OP_LIST[:14], [OLD_LEG_WEIGHTS[0]])
SUM_OLD_STD_MS, REC_OLD_STD_MS = eval_older_suite('std', 'standard', OLD_STD, MS_OPS, OLD_LEG_WEIGHTS[1:])
SUM_OLD_BIP_MS, REC_OLD_BIP_MS = eval_older_suite('bip_g8', 'bipartite', OLD_BIP_G8, MS_OPS, OLD_LEG_WEIGHTS[1:])

say("  [Older 4x4 & 3x3, Standard Order, no leg weights]:")
for oname in OP_LIST:
    s = SUM_OLD_STD[f"{oname}__none"]
    say(f"    {oname:16s}: 4x4 eq(L,U)={s['eq4_L_U']} | 3x3 r3(L,D,U,Uc0)={s['r3_3x3']}/4 | lep=dn={s['lep_eq_dn']}/4 | J!=0(tr,om)={s['j_nz']} max|J|={s['max_j']:.3e}")

# ==============================================================================
# PART 4: GUIDE LAST — PDG 2026 & M_Z COMPARISON (Masses & CKM / Jarlskog)
# ==============================================================================
say("\n" + "=" * 95)
say("PART 4: GUIDE LAST — PDG 2026 & M_Z Comparison (Mass ratios, 9-fermion fits, CKM, J_CKM)")
say("=" * 95)

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD_DIR, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from walk(v)
        elif isinstance(o, list):
            for v in o: yield from walk(v)
    p = next(walk(dd))
    v = p['pdg_values'][0]
    sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    return v['value'] * sc

MEAS_PDG = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
# From sims/run1875/run.py MZ_MEM (converted from GeV to MeV)
MZ_MEM_MEV = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}

# From notes/literature/pdg-ckm-2026.md
PDG_CKM = dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5)

def fac(a, b):
    return max(a / b, b / a) if (a > 0 and b > 0) else float('inf')

def mass_rats(m):
    return (m[1]/m[0], m[2]/m[1]) if (m[0] > 0 and m[1] > 0) else None

ALL_RECS = REC_P52_STD + REC_P52_BIP_FIX + REC_P52_BIP_G8 + REC_P52_STD_MS + REC_P52_BIP_MS + REC_P52_BIP_FIX_MS + REC_OLD_STD + REC_OLD_BIP_G8 + REC_OLD_BIP_FIX + REC_OLD_STD_MS + REC_OLD_BIP_MS
say(f"  Total evaluated records across plain 5-2 and older 3x3: {len(ALL_RECS)}")

for scale_name, M_REF in (('PDG', MEAS_PDG), ('MZ_MEM', MZ_MEM_MEV)):
    tgt_u = (M_REF['c']/M_REF['u'], M_REF['t']/M_REF['c'])
    tgt_d = (M_REF['s']/M_REF['d'], M_REF['b']/M_REF['s'])
    tgt_l = (M_REF['mu']/M_REF['e'], M_REF['tau']/M_REF['mu'])

    u_hits = []; d_hits = []; l_hits = []
    best_u = None; best_d = None; best_l = None
    best_joint_udl = None; joint_udl_hits = []
    # Also check overall scale-free 9-fermion ratios (all 9 masses divided by overall scale, tol <= 2.0 abs and <= 1.3 within)
    full9_hits = []

    for rec in ALL_RECS:
        ur = rec['u_rat']; dr = rec['d_rat']; lr = rec['l_rat']
        if ur:
            err_u = max(fac(ur[0], tgt_u[0]), fac(ur[1], tgt_u[1]))
            if err_u <= 1.3: u_hits.append((err_u, rec))
            if best_u is None or err_u < best_u[0]: best_u = (err_u, rec)
        if dr:
            err_d = max(fac(dr[0], tgt_d[0]), fac(dr[1], tgt_d[1]))
            if err_d <= 1.3: d_hits.append((err_d, rec))
            if best_d is None or err_d < best_d[0]: best_d = (err_d, rec)
        if lr:
            err_l = max(fac(lr[0], tgt_l[0]), fac(lr[1], tgt_l[1]))
            if err_l <= 1.3: l_hits.append((err_l, rec))
            if best_l is None or err_l < best_l[0]: best_l = (err_l, rec)
        if ur and dr and lr:
            eu = max(fac(ur[0], tgt_u[0]), fac(ur[1], tgt_u[1]))
            ed = max(fac(dr[0], tgt_d[0]), fac(dr[1], tgt_d[1]))
            el = max(fac(lr[0], tgt_l[0]), fac(lr[1], tgt_l[1]))
            ew = max(eu, ed, el)
            if ew <= 1.3: joint_udl_hits.append((ew, rec))
            if best_joint_udl is None or ew < best_joint_udl[0]: best_joint_udl = (ew, rec)
            # Optimal single overall scale s (geometric mean of pred/meas over 9 masses)
            preds = rec['u_masses'] + rec['d_masses'] + rec['l_masses']
            meass = [M_REF['u'], M_REF['c'], M_REF['t'], M_REF['d'], M_REF['s'], M_REF['b'], M_REF['e'], M_REF['mu'], M_REF['tau']]
            sc_opt = math.exp(sum(math.log(p/m) for p, m in zip(preds, meass)) / 9.0)
            max_abs = max(fac(p / sc_opt, m) for p, m in zip(preds, meass))
            if ew <= 1.3 and max_abs <= 2.0:
                full9_hits.append((max_abs, ew, rec))

    say(f"\n  [{scale_name}] Mass ratio hits (within <= 1.3x): up={len(u_hits)}, down={len(d_hits)}, lep={len(l_hits)}, simultaneous_ratios={len(joint_udl_hits)}, full9_pass={len(full9_hits)}")
    for lbl, bst in (('up', best_u), ('dn', best_d), ('lep', best_l)):
        if bst:
            err, r = bst
            say(f"    Best {lbl:3s} ({err:.3f}x): {r['table']} {r['mode']} {r['op']} {r['leg']} {r['place']} {r['variant']} ratios={r[lbl[0]+'_rat'][:2]}")
    if best_joint_udl:
        ew, r = best_joint_udl
        say(f"    Best simultaneous (U,D,L) within ({ew:.3f}x): {r['table']} {r['mode']} {r['op']} {r['leg']} {r['place']} {r['variant']}")
    for h in sorted(u_hits, key=lambda t: t[0])[:3]:
        r = h[1]
        say(f"      UP HIT ({h[0]:.3f}x): {r['table']} {r['mode']} {r['op']} {r['leg']} {r['place']} {r['variant']} r={r['u_rat'][:2]}")
    for h in sorted(d_hits, key=lambda t: t[0])[:3]:
        r = h[1]
        say(f"      DN HIT ({h[0]:.3f}x): {r['table']} {r['mode']} {r['op']} {r['leg']} {r['place']} {r['variant']} r={r['d_rat'][:2]}")
    for h in sorted(l_hits, key=lambda t: t[0])[:3]:
        r = h[1]
        say(f"      LP HIT ({h[0]:.3f}x): {r['table']} {r['mode']} {r['op']} {r['leg']} {r['place']} {r['variant']} r={r['l_rat'][:2]}")

# CKM & Jarlskog comparison
ckm_recs = [r for r in ALL_RECS if r['ckm'] is not None]
ckm_j_nz = [r for r in ckm_recs if r['ckm']['absJ'] > 1e-15]
ckm_hier = [r for r in ckm_j_nz if r['ckm']['Vub'] < r['ckm']['Vcb'] < r['ckm']['Vus'] and 1e-6 <= r['ckm']['absJ'] <= 1e-3]

def ckm_dist(c):
    # Max factor across Vus, Vcb, Vub, |J|
    return max(fac(c['Vus'], PDG_CKM['Vus']), fac(c['Vcb'], PDG_CKM['Vcb']), fac(c['Vub'], PDG_CKM['Vub']), fac(c['absJ'], PDG_CKM['J']))

ckm_sorted = sorted(ckm_j_nz, key=lambda r: ckm_dist(r['ckm']))
say(f"\n  [CKM & Jarlskog Guide vs PDG 2026] Total valid CKM={len(ckm_recs)}, J_CKM!=0={len(ckm_j_nz)}, hierarchical(|Vub|<|Vcb|<|Vus|, |J| in [1e-6,1e-3])={len(ckm_hier)}")
say("  Top 15 closest CKM (by max factor on |Vus|, |Vcb|, |Vub|, |J|):")
for r in ckm_sorted[:15]:
    c = r['ckm']
    say(f"    maxF={ckm_dist(c):7.2f}x | {r['table']:7s} {r['mode']:9s} {r['op']:14s} {r['leg']:15s} {r['place']:8s} {r['variant']:12s} | V=({c['Vus']:.4f}, {c['Vcb']:.4f}, {c['Vub']:.5f}), J={c['J']:+.4e}")

say("  Top 10 hierarchical CKM (|Vub|<|Vcb|<|Vus|, |J| in [1e-6, 1e-3]):")
for r in sorted(ckm_hier, key=lambda r: ckm_dist(r['ckm']))[:10]:
    c = r['ckm']
    say(f"    maxF={ckm_dist(c):7.2f}x | {r['table']:7s} {r['mode']:9s} {r['op']:14s} {r['leg']:15s} {r['place']:8s} {r['variant']:12s} | V=({c['Vus']:.4f}, {c['Vcb']:.4f}, {c['Vub']:.5f}), J={c['J']:+.4e}")

# Also inspect exact J_CKM distribution on pure unit-amount h_I, h_K8inv, h_13_J13, h_9_Phi3
say("\n  Summary of unit-amount Plain 5-2 CKM (trace_strict, standard order):")
for oname in ('I', 'K8inv', 'ImK8inv', 'PiA', 'Q13', 'Q18', 'Q25', '13_J13', '9_Phi3'):
    sub_r = [r for r in REC_P52_STD if r['op'] == oname and r['variant'] == 'trace_strict' and r['ckm'] is not None]
    js = [r['ckm']['absJ'] for r in sub_r]
    vus = [r['ckm']['Vus'] for r in sub_r]
    say(f"    {oname:10s}: valid={len(sub_r):2d}/10, J!=0={sum(1 for j in js if j>1e-15):2d}, |J| range=[{min(js) if js else 0:.3e}, {max(js) if js else 0:.3e}], |Vus| range=[{min(vus) if vus else 0:.4f}, {max(vus) if vus else 0:.4f}]")

# Save results.json & out.txt
RESULTS = dict(
    herm_check_std=ORD['standard']['herm_check'],
    herm_check_bip=ORD['bipartite']['herm_check'],
    plain52_std=SUM_P52_STD,
    plain52_bip_fixed=SUM_P52_BIP_FIX,
    plain52_bip_g8=SUM_P52_BIP_G8,
    plain52_std_ms=SUM_P52_STD_MS,
    plain52_bip_ms=SUM_P52_BIP_MS,
    older_std=SUM_OLD_STD,
    older_bip_g8=SUM_OLD_BIP_G8,
    older_std_ms=SUM_OLD_STD_MS,
    older_bip_ms=SUM_OLD_BIP_MS,
    ckm_summary=dict(
        total_valid=len(ckm_recs), total_j_nz=len(ckm_j_nz), total_hier=len(ckm_hier),
        top15=[{k: v for k, v in r.items()} for r in ckm_sorted[:15]],
        top10_hier=[{k: v for k, v in r.items()} for r in sorted(ckm_hier, key=lambda x: ckm_dist(x['ckm']))[:10]],
    ),
    elapsed_s=round(time.time() - T0, 2),
)

say(f"\nDone in {time.time()-T0:.2f}s.")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2015/out.txt and sims/run2015/results.json.")
