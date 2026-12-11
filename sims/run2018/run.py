"""Run 2018: Pinning down Part 3 (G_storey) on g8_tilde-invariant Plain 5-2 (all 10 pairs, no Class C).

Tests the full 4-part combined identity:
    M_{ab} = eps(a, b) * sigma(h) * (<a, O b> + i <a, O J b>) * G_storey(a, b, h) * v(h)
for O in {I, K8inv, Q13, Q18, Q25, 13_J13} (+ base control), both colour trace and coherent e^{2pi i/3} (omega),
both strict (3x3) and wide (3x4) down/lepton, checking exact std == bip_g8_tits invariance vs bip_g8_nococy.

Part (A): Deductive inversion across place-scale models A0..A3 (tying 5bar and L^0/Lbar^0 to one S^{(5bar)}_p vector):
  - A0: strict SU(5) symmetric S^{(10)}_p (shared by Q, u^c, e^c) vs S^{(5bar)}_p (+ general symmetric pair B_qr)
  - A1: two-vector S^{(10)}_p vs S^{(5bar)}_p with Left/Right powers (p_L, p_R) on 10 and (q_L, q_R) on 5bar
  - A2: three-vector S^{(Q)}_p, S^{(R={u^c,e^c})}_p, S^{(5bar)}_p
  - A3: four-vector S^{(Q)}_p, S^{(u^c)}_p, S^{(e^c)}_p, S^{(5bar)}_p
  Solving simultaneously for all 9 charged fermion masses (PDG 2026 & MZ_MEM) + CKM (|V_us|, |V_cb|, |V_ub|, J_CKM),
  and expressing required log-ratios in units of ln(lambda_N) (N in {10,12,13,18,25,38}) and ln(kappa_m).

Part (B): Forward canonical 10-vs-5bar structural rules (no free fitting), including symmetric pair/place rules,
asymmetric L/R tower powers, e^c one-turn ladder powers, mirror-distance products, (E9/E12,E13,E18,E25,E38) storey
powers, and intrinsic (c8, W, b) root invariants, verifying std == bip_g8_tits across all 10 pairs.

src/python/physics/ strictly read-only. Writes only inside sims/run2018/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import numpy as np
import scipy.optimize as opt
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only) for TL, OL, EPS0, Lift, tits, sgm, etc.
__run1968_path = os.path.join(ROOT, 'sims/run1968/run.py')
_src = open(__run1968_path).read()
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
SQRT3_MP = mp.sqrt(3)
OMEGA_MP = mp.exp(2 * mp.pi * mp.mpc(0, 1) / 3)
OMEGA_NP = np.exp(2j * np.pi / 3)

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

# ==============================================================================
# PART 0: Exact Salem scales, kappa_m, operators, J, J_13, g_8 & Tits lift g8_tilde
# ==============================================================================
say("Run 2018: Pinning Down Part 3 (G_storey) on g8_tilde-Invariant Plain 5-2")
say("Exact arithmetic in Q[u]/<P_8>, Q(phi), Q(lambda_n), SymPy Rationals; 70-dps mpmath for eigensystems & CKM.")

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R_IDX = {r: i for i, r in enumerate(R_LIST)}
R_MP_VECS = {r: mp.matrix([mp.mpf(x) for x in r]) for r in R_LIST}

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

# Exact Salem factors & roots lambda_n (n = 10..38) + plastic rho
LAM = {}
SALEM_POLYS = {}
for n in range(10, 39):
    num_e = Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
    chi_e, rem_e = sp.div(num_e, Poly(x_sym - 1, x_sym), x_sym)
    assert rem_e.is_zero
    for f, e in sp.factor_list(chi_e.as_expr())[1]:
        fp = Poly(f, x_sym)
        rts = fp.nroots(n=30)
        if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
            SALEM_POLYS[n] = fp
            S_int = [int(c) for c in reversed(fp.all_coeffs())]
            LAM[n] = mp.findroot(
                lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S_int)),
                max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r)) < 1e-20),
                tol=mp.mpf(10)**(-65)
            )
            break
RHO_PLASTIC = mp.findroot(lambda z: z**3 - z - 1, mp.mpf('1.3247'), tol=mp.mpf(10)**(-65))

# Exact mirror kappa_m factors (CRY-1766)
KAPPA = {
    'E9_E4_p': PHI_MP + 2,
    'E9_E4_m': 3 - PHI_MP,
    'E9_E3': mp.mpf(3),
    'E13_p': 3 + mp.sqrt(2),
    'E13_m': 3 - mp.sqrt(2),
    'E18_p': 4 + mp.sqrt(3),
    'E18_m': 4 - mp.sqrt(3),
    'E25_m1': 5 + 4 * mp.cos(mp.pi / 9),
    'E25_m5': 5 + 4 * mp.cos(5 * mp.pi / 9),
    'E25_m7': 5 + 4 * mp.cos(7 * mp.pi / 9),
    'E38_m1': 3 * PHI_MP + 7 + (PHI_MP**2) * mp.sqrt(3 * (PHI_MP + 2)),
    'E38_m11': 3 * PHI_MP + 7 - (PHI_MP**2) * mp.sqrt(3 * (PHI_MP + 2)),
    'E38_m7': 10 - 3 * PHI_MP + (PHI_MP**(-2)) * mp.sqrt(3 * (3 - PHI_MP)),
    'E38_m13': 10 - 3 * PHI_MP - (PHI_MP**(-2)) * mp.sqrt(3 * (3 - PHI_MP)),
}
assert abs(KAPPA['E38_m1']**4 - 34*KAPPA['E38_m1']**3 + 336*KAPPA['E38_m1']**2 - 1294*KAPPA['E38_m1'] + 1711) < mp.mpf('1e-60')
assert abs(KAPPA['E25_m1']**3 - 15*KAPPA['E25_m1']**2 + 63*KAPPA['E25_m1'] - 73) < mp.mpf('1e-60')

say(f"  Salem rates: lam10={nf(LAM[10],10)}, lam12={nf(LAM[12],10)}, lam13={nf(LAM[13],10)}, lam18={nf(LAM[18],10)}, lam25={nf(LAM[25],10)}, lam38={nf(LAM[38],10)}")
say(f"  Kappa_max:   E9(E4)={nf(KAPPA['E9_E4_p'],10)}, E13={nf(KAPPA['E13_p'],10)}, E18={nf(KAPPA['E18_p'],10)}, E25={nf(KAPPA['E25_m1'],10)}, E38={nf(KAPPA['E38_m1'],10)}")

# Build exact J in Q[u]/<MIN_U>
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
    C18, c18, PR18, Q18 = build_pocket_full(18, [12], order_fn)
    C25, c25, PR25, Q25 = build_pocket_full(25, [18], order_fn)

    Q_I = C8
    Q_K8inv = C8 * K8_inv
    OP_SPECS = [
        ('I', Q_I, (Q_I * J_mat).applyfunc(red_u)),
        ('K8inv', Q_K8inv, (Q_K8inv * J_mat).applyfunc(red_u)),
        ('Q13', Q13, (Q13 * J_mat).applyfunc(red_u)),
        ('Q18', Q18, (Q18 * J_mat).applyfunc(red_u)),
        ('Q25', Q25, (Q25 * J_mat).applyfunc(red_u)),
        ('13_J13', Q13, Q13_J13),
    ]
    def mat_to_mp(M):
        out = mp.zeros(8, 8)
        for i in range(8):
            for j in range(8):
                out[i, j] = u_eval_mp(u_tuple(M[i, j]))
        return out
    OPS_MP = {'base': None}
    for oname, Rmat, Imat in OP_SPECS:
        OPS_MP[oname] = (mat_to_mp(Rmat), mat_to_mp(Imat))
    return dict(
        ord_name=ord_name, w_ord=w_ord, c8=c8, W=Matrix(tick.tick_matrix(w_ord).tolist()),
        b_day=tick.day_vector(w_ord), J_mat=J_mat, K8_inv=K8_inv,
        Q13=Q13, Q13_J13=Q13_J13, Q18=Q18, Q25=Q25, OPS_MP=OPS_MP,
    )

ORD = {nm: build_order_ops(nm) for nm in ('standard', 'bipartite')}

# Find unique g_8 in W(E8) sending (c8_std, W_std, b_std) -> (c8_bip, W_bip, +b_bip) and build Tits lift g8_tilde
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
b_std_vec = Matrix(8, 1, list(ORD['standard']['b_day']))
b_bip_vec = Matrix(8, 1, list(ORD['bipartite']['b_day']))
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
    assert g8.T * ORD['bipartite'][qk] * g8 == ORD['standard'][qk], f"Mismatch on {qk}"

g8_np = np.array(g8.tolist(), dtype=np.int64)
g8_map = {r: e8.act(g8_np, r) for r in R_LIST}
g8_inv_map = {v: k for k, v in g8_map.items()}

g8_tits = IDL
for node_i in g8_word:
    alpha_i = tuple(1 if j == node_i - 1 else 0 for j in range(8))
    g8_tits = tits(alpha_i, eps) * g8_tits
assert is_auto(g8_tits, eps)
assert all(g8_tits.img[r][1] == g8_map[r] for r in R_LIST)
g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}
assert all(
    g8_eta[a] * g8_eta[b] * eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[h]) == g8_eta[h] * eps(a, b) * sgm(eps, h)
    for (a, b) in PAIRS_M1 for h in (neg(add(a, b)),)
)
say(f"  Verified g_8 (det=-1) and Tits lift g8_tilde in Aut(E_8): g8 J_std g8^-1 = J_bip, g8^T Q_bip g8 = Q_std (13,18,25,J13), bracket cocycle identity on 13,440/13,440 triangles ({time.time()-T0:.2f}s).")

# ==============================================================================
# PART 0B: Plain 5-2 Root Sets, E_W Alignment, and Exact Pair Caches
# ==============================================================================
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
EC = sorted([r for r in ROOTS if TL[r].kind == 'e^c'], key=lambda r: IDX[places(r)[0]])
LM = sorted([r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == -1], key=lambda r: [IDX[p] for p in places(r)])
W_ROOT_TICK = next(iter({sub(QDc[c][i], QUc[c][i]) for c in range(3) for i in range(5)}))
# Verify W^- + Q_u = Q_d and Tits lift identity on weak doublet alignment
for c in range(3):
    for i in range(5):
        qu, qd = QUc[c][i], QDc[c][i]
        assert add(W_ROOT_TICK, qu) == qd
        assert g8_eta[W_ROOT_TICK] * g8_eta[qu] * g8_eta[qd] * eps(g8_map[W_ROOT_TICK], g8_map[qu]) == eps(W_ROOT_TICK, qu)

def build_plain52_entries(regime):
    """regime in ('std', 'bip_g8_tits', 'bip_g8_nococy')."""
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
        ec_3 = get_by_places(EC, Pc)
        lm_3 = get_by_places(LM, Pc_pairs)
        lm_4 = lm_3 + get_by_places(LM, [P])
        qu_3 = [get_by_places(QUc[c], Pc) for c in range(3)]
        uc_3 = [get_by_places(UCc[c], Pc) for c in range(3)]
        qd_3 = [get_by_places(QDc[c], Pc) for c in range(3)]
        dc_3 = [get_by_places(DCc[c], Pc_pairs) for c in range(3)]
        dc_4 = [dc_3[c] + get_by_places(DCc[c], [P]) for c in range(3)]

        H_up = {LB0[pr] for pr in Pc_pairs}
        H_ds = {L0[P]}
        H_dw = {L0[P]} | {L0[pr] for pr in Pc_pairs}

        def make_entries(rows, cols, is_lep, allowed_H, row_align_u=None):
            ents = []
            for i, a0 in enumerate(rows):
                if row_align_u is not None:
                    qu0 = row_align_u[i]
                    if regime == 'std':
                        row_sgn = eps(W_ROOT_TICK, qu0)
                    elif regime == 'bip_g8_tits':
                        row_sgn = g8_eta[W_ROOT_TICK] * g8_eta[qu0] * g8_eta[a0] * eps(g8_map[W_ROOT_TICK], g8_map[qu0])
                    else:
                        row_sgn = eps(g8_map[W_ROOT_TICK], g8_map[qu0])
                else:
                    row_sgn = 1
                for j, b0 in enumerate(cols):
                    if inner(a0, b0) == -1:
                        h0 = neg(add(a0, b0))
                        if h0 in allowed_H:
                            if regime == 'std':
                                sgn = row_sgn * eps(a0, b0) * sgm(eps, h0)
                                a_act, b_act = a0, b0
                            elif regime == 'bip_g8_tits':
                                a_act, b_act, h_act = g8_map[a0], g8_map[b0], g8_map[h0]
                                sgn = row_sgn * g8_eta[a0] * g8_eta[b0] * g8_eta[h0] * eps(a_act, b_act) * sgm(eps, h_act)
                            else:
                                a_act, b_act, h_act = g8_map[a0], g8_map[b0], g8_map[h0]
                                sgn = row_sgn * eps(a_act, b_act) * sgm(eps, h_act)
                            L0_r, R0_r = (b0, a0) if is_lep else (a0, b0)
                            ents.append((i, j, sgn, a_act, b_act, a0, b0, h0, L0_r, R0_r))
            return ents

        out[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc, Pc_pairs=Pc_pairs,
            up=[make_entries(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_entries(qd_3[c], dc_3[c], False, H_ds, qu_3[c]) for c in range(3)],
            dn_wide=[make_entries(qd_3[c], dc_4[c], False, H_dw, qu_3[c]) for c in range(3)],
            lep_strict=make_entries(ec_3, lm_3, True, H_ds),
            lep_wide=make_entries(ec_3, lm_4, True, H_dw),
        )
    return out

P52 = {reg: build_plain52_entries(reg) for reg in ('std', 'bip_g8_tits', 'bip_g8_nococy')}

OP_NAMES = ['base', 'I', 'K8inv', 'Q13', 'Q18', 'Q25', '13_J13']
def pair_cache_for_order(ord_name, op_name):
    cache = {}
    ops = ORD[ord_name]['OPS_MP'][op_name]
    if ops is None:
        for a, b in PAIRS_M1:
            cache[(a, b)] = mp.mpc(1, 0)
        return cache
    Rmat, Imat = ops
    Rl = [[Rmat[i, j] for j in range(8)] for i in range(8)]
    Il = [[Imat[i, j] for j in range(8)] for i in range(8)]
    for a, b in PAIRS_M1:
        re_s = mp.mpf(0); im_s = mp.mpf(0)
        for i in range(8):
            ai = a[i]
            if ai:
                Rr = Rl[i]; Ir = Il[i]
                for j in range(8):
                    bj = b[j]
                    if bj:
                        ab = ai * bj
                        re_s += ab * Rr[j]; im_s += ab * Ir[j]
        cache[(a, b)] = mp.mpc(re_s, im_s)
    return cache

PAIR_CACHE = {ord_nm: {onm: pair_cache_for_order(ord_nm, onm) for onm in OP_NAMES} for ord_nm in ('standard', 'bipartite')}

# ==============================================================================
# PART 0C: Exact 70-dps Hermitian Eigensolver + Fast NumPy Pre-Evaluator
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
    tol = mp.mpf('1e-25') * (masses[-1] if masses[-1] > 0 else mp.mpf(1))
    rank = sum(1 for m in masses if m > tol)
    degen = any(masses[i + 1] > tol and abs(masses[i + 1] - masses[i]) <= mp.mpf('1e-20') * masses[-1] for i in range(nr - 1))
    return dict(rank=rank, masses=masses, evals=evals, U=U, H=H, degen=degen)

def compute_ckm_mp(U_res, D_res):
    if U_res['rank'] < 3 or D_res['rank'] < 3 or U_res['degen'] or D_res['degen']:
        return None
    V = U_res['U'].H * D_res['U']
    err_unit = max(abs((V.H * V - mp.eye(3))[i, j]) for i in range(3) for j in range(3))
    assert err_unit < mp.mpf('1e-50'), err_unit
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    V_abs = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    return dict(
        Vus=V_abs[0][1], Vcb=V_abs[1][2], Vub=V_abs[0][2],
        J=float(J_ckm), absJ=float(abs(J_ckm)),
        Vus_mp=abs(V[0, 1]), Vcb_mp=abs(V[1, 2]), Vub_mp=abs(V[0, 2]), J_mp=J_ckm,
    )

# Verify baseline exact std == bip_g8_tits vs bip_g8_nococy across all 7 operators and 10 pairs
say("\n--- Verifying baseline std == bip_g8_tits vs bip_g8_nococy across all 7 operators x 10 pairs ---")
def eval_weighted_mp(regime, ord_name, op_name, P, weight_fn, contraction='trace', wide=True, norm_q=1.0):
    pcache = PAIR_CACHE[ord_name][op_name]
    pd = P52[regime][P]
    def build_m(ents, sec, nr, nc):
        M = mp.zeros(nr, nc)
        for (i, j, sgn, a_act, b_act, a0, b0, h0, L0_r, R0_r) in ents:
            w = weight_fn(sec, a0, b0, h0, L0_r, R0_r)
            M[i, j] += sgn * pcache[(a_act, b_act)] * w
        return M
    Um = [build_m(pd['up'][c], 'up', 3, 3) for c in range(3)]
    nc_d = 4 if wide else 3
    dkey = 'dn_wide' if wide else 'dn_strict'
    lkey = 'lep_wide' if wide else 'lep_strict'
    Dm = [build_m(pd[dkey][c], 'dn', 3, nc_d) for c in range(3)]
    Lm = build_m(pd[lkey], 'lep', 3, nc_d)
    nq_mp = mp.mpf(str(norm_q))
    if contraction == 'trace':
        GU = sum((M * M.H for M in Um), mp.zeros(3, 3)) * (nq_mp**2)
        GD = sum((M * M.H for M in Dm), mp.zeros(3, 3)) * (nq_mp**2)
    else:
        Uom = sum(((OMEGA_MP**c) * Um[c] for c in range(3)), mp.zeros(3, 3)) * nq_mp
        Dom = sum(((OMEGA_MP**c) * Dm[c] for c in range(3)), mp.zeros(3, nc_d)) * nq_mp
        GU = Uom * Uom.H; GD = Dom * Dom.H
    GL = Lm * Lm.H
    Ur = herm_eigs_U_mp(GU); Dr = herm_eigs_U_mp(GD); Lr = herm_eigs_U_mp(GL)
    ckm = compute_ckm_mp(Ur, Dr)
    return dict(U=Ur, D=Dr, L=Lr, ckm=ckm)

unit_w = lambda sec, a0, b0, h0, L0_r, R0_r: mp.mpf(1)
base_inv_report = {}
for oname in OP_NAMES:
    tits_ok = 0; nococy_ok_s = 0; nococy_ok_w = 0
    for P in PAIRS:
        for wide in (False, True):
            for contr in ('trace', 'omega'):
                r_std = eval_weighted_mp('std', 'standard', oname, P, unit_w, contr, wide)
                r_tit = eval_weighted_mp('bip_g8_tits', 'bipartite', oname, P, unit_w, contr, wide)
                r_noc = eval_weighted_mp('bip_g8_nococy', 'bipartite', oname, P, unit_w, contr, wide)
                m_ok = all(
                    abs(a - b) < mp.mpf('1e-55')
                    for k in ('U', 'D', 'L') for a, b in zip(r_std[k]['masses'], r_tit[k]['masses'])
                )
                c_ok = (r_std['ckm'] is None) == (r_tit['ckm'] is None)
                if c_ok and r_std['ckm'] is not None:
                    c_ok = all(abs(r_std['ckm'][k] - r_tit['ckm'][k]) < mp.mpf('1e-50') for k in ('Vus_mp', 'Vcb_mp', 'Vub_mp', 'J_mp'))
                if m_ok and c_ok:
                    tits_ok += 1
                mn_ok = all(
                    abs(a - b) < mp.mpf('1e-50')
                    for k in ('U', 'D', 'L') for a, b in zip(r_std[k]['masses'], r_noc[k]['masses'])
                )
                if mn_ok and not wide:
                    nococy_ok_s += 1
                if mn_ok and wide:
                    nococy_ok_w += 1
    base_inv_report[oname] = dict(tits=tits_ok, nococy_strict=nococy_ok_s, nococy_wide=nococy_ok_w)
    say(f"  {oname:8s}: std==bip_g8_tits: {tits_ok}/40 | std==bip_g8_nococy: strict={nococy_ok_s}/20, wide={nococy_ok_w}/20")

# ==============================================================================
# GUIDE DATA: PDG 2026 (sims/run1926/pdg/*.json, pdg-ckm-2026.md) & MZ_MEM
# ==============================================================================
PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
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

MASS_KEYS = ['u', 'c', 't', 'd', 's', 'b', 'e', 'mu', 'tau']

def fac(a, b):
    return max(a / b, b / a) if (a > 0 and b > 0) else float('inf')

def score_9_ckm(u_m, d_m, l_m, ckm, M_REF):
    """Return max factor errors: within_err, abs9_err, ckm_err, full13_err."""
    if min(u_m + d_m + l_m) <= 0:
        return dict(within_err=float('inf'), abs9_err=float('inf'), ckm_err=float('inf'), full13_err=float('inf'))
    tu = (M_REF['c']/M_REF['u'], M_REF['t']/M_REF['c'])
    td = (M_REF['s']/M_REF['d'], M_REF['b']/M_REF['s'])
    tl = (M_REF['mu']/M_REF['e'], M_REF['tau']/M_REF['mu'])
    eu = max(fac(u_m[1]/u_m[0], tu[0]), fac(u_m[2]/u_m[1], tu[1]))
    ed = max(fac(d_m[1]/d_m[0], td[0]), fac(d_m[2]/d_m[1], td[1]))
    el = max(fac(l_m[1]/l_m[0], tl[0]), fac(l_m[2]/l_m[1], tl[1]))
    within_err = max(eu, ed, el)
    preds = list(u_m) + list(d_m) + list(l_m)
    meass = [M_REF[k] for k in MASS_KEYS]
    s0 = math.exp(sum(math.log(p / m) for p, m in zip(preds, meass)) / 9.0)
    abs9_err = max(fac(p / s0, m) for p, m in zip(preds, meass))
    if ckm is None:
        ckm_err = float('inf')
    else:
        ckm_err = max(
            fac(ckm['Vus'], PDG_CKM['Vus']),
            fac(ckm['Vcb'], PDG_CKM['Vcb']),
            fac(ckm['Vub'], PDG_CKM['Vub']),
            fac(ckm['absJ'], PDG_CKM['J']),
        )
    return dict(
        within_err=within_err, err_u=eu, err_d=ed, err_l=el,
        abs9_err=abs9_err, ckm_err=ckm_err, full13_err=max(abs9_err, ckm_err),
        s0=s0,
    )

# Precompute unweighted base complex NumPy matrices per (P, op_name) for fast optimization in Part A & pre-screen in Part B
UNW_NP = {}
for oname in OP_NAMES:
    pc = PAIR_CACHE['standard'][oname]
    UNW_NP[oname] = {}
    for P in PAIRS:
        pd = P52['std'][P]
        def mk_np(ents, nr, nc):
            M = np.zeros((nr, nc), dtype=np.complex128)
            for (i, j, sgn, a_act, b_act, *_) in ents:
                M[i, j] += sgn * complex(pc[(a_act, b_act)])
            return M
        Um = [mk_np(pd['up'][c], 3, 3) for c in range(3)]
        Dsm = [mk_np(pd['dn_strict'][c], 3, 3) for c in range(3)]
        Dwm = [mk_np(pd['dn_wide'][c], 3, 4) for c in range(3)]
        Lsm = mk_np(pd['lep_strict'], 3, 3)
        Lwm = mk_np(pd['lep_wide'], 3, 4)
        UNW_NP[oname][P] = dict(
            U=Um, Ds=Dsm, Dw=Dwm, Ls=Lsm, Lw=Lwm,
            U_tr_cat=np.hstack(Um),
            Ds_tr_cat=np.hstack(Dsm),
            Dw_tr_cat=np.hstack(Dwm),
            U_om=Um[0] + OMEGA_NP * Um[1] + (OMEGA_NP**2) * Um[2],
            Ds_om=Dsm[0] + OMEGA_NP * Dsm[1] + (OMEGA_NP**2) * Dsm[2],
            Dw_om=Dwm[0] + OMEGA_NP * Dwm[1] + (OMEGA_NP**2) * Dwm[2],
        )

# ==============================================================================
# PART (A): DEDUCTIVE INVERSION ON PLAIN 5-2
# ==============================================================================
say("\n" + "=" * 95)
say("PART (A): DEDUCTIVE INVERSION — What Part 3 (G_storey * v(h)) MUST Be on Plain 5-2")
say("=" * 95)

# Step A0-proof: Exact ceiling on up m_t/m_c under ANY symmetric pair weight W_{ij} = W_{ji} > 0
say("\n--- A0 Ceiling Check: Max attainable up m_t / m_c under ANY symmetric W_ij = W_ji > 0 ---")
a0_ceil = {}
for oname in OP_NAMES[1:]:
    best_tr = (0.0, None); best_om = (0.0, None)
    for P in PAIRS:
        Uc = UNW_NP[oname][P]['U']
        Uom = Uc[0] + OMEGA_NP * Uc[1] + (OMEGA_NP**2) * Uc[2]
        for is_tr in (True, False):
            def neg_r32(lw):
                w01, w02, w12 = np.exp(np.clip(lw, -35.0, 35.0))
                W = np.array([[0.0, w01, w02], [w01, 0.0, w12], [w02, w12, 0.0]])
                if is_tr:
                    G = sum((W * U) @ (W * U).conj().T for U in Uc)
                    ev = np.sort(np.maximum(0.0, np.linalg.eigvalsh(G)))
                    ms = np.sqrt(ev)
                else:
                    ms = np.sort(np.linalg.svd(W * Uom, compute_uv=False))
                return -(ms[2] / ms[1]) if ms[1] > 1e-14 * ms[2] else 0.0
            bv = 0.0
            for x0 in ([0,0,0], [-10,-15,0], [-15,-10,0], [0,-10,-15], [-10,0,0], [0,-10,0], [0,0,-10]):
                res = opt.minimize(neg_r32, x0, method='Nelder-Mead', options={'maxiter': 800})
                if -res.fun > bv: bv = -res.fun
            if is_tr and bv > best_tr[0]: best_tr = (bv, P)
            if (not is_tr) and bv > best_om[0]: best_om = (bv, P)
    a0_ceil[oname] = dict(trace_max=best_tr[0], trace_P=''.join(best_tr[1]), omega_max=best_om[0], omega_P=''.join(best_om[1]))
    say(f"  {oname:8s}: max m_t/m_c under ANY symmetric W_ij=W_ji: trace={best_tr[0]:7.3f} (P={''.join(best_tr[1])}) | omega={best_om[0]:7.3f} (P={''.join(best_om[1])})")

# Fast NumPy evaluator for place-scale vectors on a fixed P
# On P^c = (p0, p1, p2) and P = (p3, p4):
# For a general (S^{(Q)}, S^{(uc)}, S^{(ec)}, S^{(5bar)}) with multiplicative 5bar/L0 pair rule:
#   up_{ij}  gets X_i * Y_j,   where X_i = exp(aQ[i] + b5[i]), Y_j = exp(au[j] + b5[j])
#   dn_{i,:} gets Z_i,         where Z_i = exp(aQ[i] - b5[i] + cP)   [cP = sum_{k in Pc+P} b5[k] = const + bP]
#   lep_{i,:} gets W_i,        where W_i = exp(ae[i] - b5[i] + cP)
# Wait: what if 5bar/L0 is NOT purely multiplicative on pairs in wide (col 3 swaps pair P with Pc\i)?
# In multiplicative product rule, col 3 and col 2-i have the EXACT same b5 sum = b5_0+b5_1+b5_2+bP - b5_i!
# We can also handle L/R power scaling:
#   Model A0: aQ = au = ae = alpha[0..2], b5 = beta[0..2], shift = cP (5 shape + 1 overall)
#   Model A1: aQ = alpha[0..2], au = ae = pR * alpha[0..2] (or qL, qR on 5bar: dn gets aQ - qR*b5 + qh*bP, lep gets ae - qL*b5 + qh*bP)
#   Model A2: aQ = alphaQ[0..2], au = ae = alphaR[0..2], b5 = beta[0..2], shift = cP
#   Model A3: aQ = alphaQ[0..2], au = alphaU[0..2], ae = alphaE[0..2], b5 = beta[0..2], shift = cP

def eval_np_place_vec(unw, x_u, y_u, z_d, w_l, contr='trace', wide=True, norm_q=1.0):
    """Evaluate 3x3/3x4 SVD + CKM in NumPy given 3-vectors x_u, y_u (for up rows/cols), z_d (dn rows), w_l (lep rows)."""
    if contr == 'trace':
        y_rep = np.concatenate((y_u, y_u, y_u))
        U_mat = (unw['U_tr_cat'] * (x_u[:, None] * y_rep[None, :])) * norm_q
        D_base = unw['Dw_tr_cat'] if wide else unw['Ds_tr_cat']
        D_mat = (D_base * z_d[:, None]) * norm_q
    else:
        U_mat = (unw['U_om'] * (x_u[:, None] * y_u[None, :])) * norm_q
        D_base = unw['Dw_om'] if wide else unw['Ds_om']
        D_mat = (D_base * z_d[:, None]) * norm_q
    L_mat = (unw['Lw'] if wide else unw['Ls']) * w_l[:, None]

    def svd_3(M):
        U, s, _ = np.linalg.svd(M, full_matrices=False)
        return s[::-1], U[:, ::-1]
    mu, U_L = svd_3(U_mat)
    md, D_L = svd_3(D_mat)
    ml = np.linalg.svd(L_mat, compute_uv=False)[::-1]
    if mu[0] <= 1e-14 * mu[2] or md[0] <= 1e-14 * md[2] or ml[0] <= 1e-14 * ml[2]:
        return None
    if min(mu[1]-mu[0], mu[2]-mu[1]) < 1e-12*mu[2] or min(md[1]-md[0], md[2]-md[1]) < 1e-12*md[2]:
        return None
    V = U_L.conj().T @ D_L
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    return mu, md, ml, float(abs(V[0, 1])), float(abs(V[1, 2])), float(abs(V[0, 2])), J

def unpack_params(model, params):
    """Map parameter vector -> (x_u, y_u, z_d, w_l, decoded dict of log vectors on Pc + cP)."""
    p = np.clip(params, -30.0, 30.0)
    if model == 'A0':
        # params: a1, a2, b0, b1, b2, cP  (fix a0=0; wait: b0 is redundant with cP! So fix b0=0, a0=0 -> 5 params!)
        a = np.array([0.0, p[0], p[1]])
        b = np.array([0.0, p[2], p[3]])
        cP = p[4]
        x = np.exp(a + b); y = x; z = np.exp(a - b + cP); w = z
        dec = dict(aQ=a, au=a, ae=a, b5=b, cP=cP, extra={})
    elif model == 'A1_tied5':
        # Strictly two vectors S^{(10)}_p (a = [0, a1, a2]) and S^{(5bar)}_p (b = [0, b1, b2]),
        # with L/R power pR on Right 10 (u^c, e^c) and identical exponent 1 on all 5bar/L^0.
        a = np.array([0.0, p[0], p[1]])
        b = np.array([0.0, p[2], p[3]])
        cP = p[4]; pR = np.clip(p[5], -6.0, 6.0)
        x = np.exp(a + b); y = np.exp(pR * a + b)
        z = np.exp(a - b + cP); w = np.exp(pR * a - b + cP)
        dec = dict(aQ=a, au=pR*a, ae=pR*a, b5=b, cP=cP, extra=dict(pR=float(pR)))
    elif model == 'A1':
        # Two vectors S^{(10)}_p and S^{(5bar)}_p with L/R powers (1, pR) on 10 and (qL, 1) on 5bar (L^- vs d^c).
        a = np.array([0.0, p[0], p[1]])
        b = np.array([0.0, p[2], p[3]])
        cP = p[4]; pR = np.clip(p[5], -6.0, 6.0); qL = np.clip(p[6], -6.0, 6.0)
        x = np.exp(a + b); y = np.exp(pR * a + b)
        z = np.exp(a - b + cP); w = np.exp(pR * a - qL * b + cP)
        dec = dict(aQ=a, au=pR*a, ae=pR*a, b5=b, cP=cP, extra=dict(pR=float(pR), qL=float(qL)))
    elif model == 'A2':
        # Three-vector: aQ=[0,a1,a2], aR=[0,r1,r2] (u^c=e^c), b=[0,b1,b2], cP (7 params)
        aQ = np.array([0.0, p[0], p[1]])
        aR = np.array([0.0, p[2], p[3]])
        b = np.array([0.0, p[4], p[5]])
        cP = p[6]
        x = np.exp(aQ + b); y = np.exp(aR + b); z = np.exp(aQ - b + cP); w = np.exp(aR - b + cP)
        dec = dict(aQ=aQ, au=aR, ae=aR, b5=b, cP=cP, extra={})
    elif model == 'A3':
        # Four-vector: aQ=[0,a1,a2], au=[0,u1,u2], ae=[0,e1,e2], b=[0,b1,b2], cP (9 params)
        aQ = np.array([0.0, p[0], p[1]])
        au = np.array([0.0, p[2], p[3]])
        ae = np.array([0.0, p[4], p[5]])
        b = np.array([0.0, p[6], p[7]])
        cP = p[8]
        x = np.exp(aQ + b); y = np.exp(au + b); z = np.exp(aQ - b + cP); w = np.exp(ae - b + cP)
        dec = dict(aQ=aQ, au=au, ae=ae, b5=b, cP=cP, extra={})
    else:
        raise ValueError(model)
    return x, y, z, w, dec

def solve_inversion_case(model, unw, contr, wide, M_REF, norm_q=1.0, dn_lep_only=False):
    meass = np.array([M_REF[k] for k in MASS_KEYS], dtype=float)
    ckm_meas = np.array([PDG_CKM['Vus'], PDG_CKM['Vcb'], PDG_CKM['Vub'], PDG_CKM['J']], dtype=float)
    log_m = np.log(meass)
    log_c = np.log(ckm_meas)
    n_res_len = (10 if dn_lep_only else 13)

    def res_vec(params):
        x, y, z, w, _ = unpack_params(model, params)
        res = eval_np_place_vec(unw, x, y, z, w, contr, wide, norm_q)
        if res is None:
            return np.full(n_res_len + len(params), 1e3, dtype=float)
        mu, md, ml, vus, vcb, vub, J = res
        preds = np.concatenate([mu, md, ml])
        lp = np.log(np.maximum(preds, 1e-300))
        if dn_lep_only:
            m_err = lp[3:] - log_m[3:]
        else:
            m_err = lp - log_m
        m_err = m_err - np.mean(m_err)
        c_pred = np.array([max(vus, 1e-12), max(vcb, 1e-12), max(vub, 1e-12), max(abs(J), 1e-14)])
        c_err = np.log(c_pred) - log_c
        return np.concatenate([m_err, c_err, 1e-4 * params])

    def loss_max(params):
        r = res_vec(params)[:n_res_len]
        return float(np.max(np.abs(r)))

    # Multi-start over all 6 ordering permutations on Pc
    perms = list(itertools.permutations([0.0, -4.0, -9.0]))
    seeds = []
    for prm in perms:
        a_s = [prm[1] - prm[0], prm[2] - prm[0]]
        if model == 'A0':
            seeds.append(np.array(a_s + [-1.0, -2.0, 0.0]))
        elif model == 'A1_tied5':
            for pR0 in (2.0, -1.0):
                seeds.append(np.array(a_s + [0.5, 1.0, 0.0, pR0]))
        elif model == 'A1':
            for pR0 in (2.0, -1.0):
                seeds.append(np.array(a_s + [0.5, 1.0, 0.0, pR0, 1.0]))
        elif model == 'A2':
            for prm2 in ([0.0, -5.0, -10.0], [0.0, 4.0, -4.0]):
                r_s = [prm2[1] - prm2[0], prm2[2] - prm2[0]]
                seeds.append(np.array(a_s + r_s + [0.5, 1.0, 0.0]))
        elif model == 'A3':
            for u_s in ([0.0, 6.0], [-4.0, -10.0]):
                seeds.append(np.array(a_s + u_s + [a_s[0], a_s[1]] + [0.5, 1.0, 0.0]))

    best_p = seeds[0]; best_val = 1e9
    for s0 in seeds:
        r1 = opt.least_squares(res_vec, s0, method='trf', max_nfev=35, ftol=1e-4, xtol=1e-4, gtol=1e-4)
        val = float(np.sum(r1.fun[:n_res_len]**2))
        if val < best_val:
            best_val = val; best_p = r1.x
    # Deep refine winning seed
    r2 = opt.least_squares(res_vec, best_p, method='trf', max_nfev=120, ftol=1e-8, xtol=1e-8)
    if float(np.sum(r2.fun[:n_res_len]**2)) < best_val:
        best_p = r2.x
    return best_p

def polish_minimax(model, unw, contr, wide, M_REF, norm_q, p_init):
    meass = np.array([M_REF[k] for k in MASS_KEYS], dtype=float)
    ckm_meas = np.array([PDG_CKM['Vus'], PDG_CKM['Vcb'], PDG_CKM['Vub'], PDG_CKM['J']], dtype=float)
    log_m = np.log(meass); log_c = np.log(ckm_meas)
    def loss_m(params):
        x, y, z, w, _ = unpack_params(model, params)
        res = eval_np_place_vec(unw, x, y, z, w, contr, wide, norm_q)
        if res is None: return 1e6
        mu, md, ml, vus, vcb, vub, J = res
        lp = np.log(np.maximum(np.concatenate([mu, md, ml]), 1e-300))
        m_err = lp - log_m; m_err -= np.mean(m_err)
        c_err = np.log(np.array([max(vus, 1e-12), max(vcb, 1e-12), max(vub, 1e-12), max(abs(J), 1e-14)])) - log_c
        return float(max(np.max(np.abs(m_err)), np.max(np.abs(c_err))))
    r_p = opt.minimize(loss_m, p_init, method='Nelder-Mead', options={'maxiter': 800, 'xatol': 1e-8, 'fatol': 1e-8})
    return r_p.x if r_p.fun < loss_m(p_init) else p_init

def verify_mp_place_vec(regime, ord_name, op_name, P, model, params, contr, wide, M_REF, norm_q=1.0):
    x, y, z, w, dec = unpack_params(model, params)
    # Build exact mp weights on Pc = pd['Pc']
    Pc = P52[regime][P]['Pc']
    pmap = {p: i for i, p in enumerate(Pc)}
    x_mp = [mp.mpf(float(v)) for v in x]
    y_mp = [mp.mpf(float(v)) for v in y]
    z_mp = [mp.mpf(float(v)) for v in z]
    w_mp = [mp.mpf(float(v)) for v in w]
    def wf(sec, a0, b0, h0, L0_r, R0_r):
        if sec == 'up':
            return x_mp[pmap[places(a0)[0]]] * y_mp[pmap[places(b0)[0]]]
        elif sec == 'dn':
            return z_mp[pmap[places(a0)[0]]]
        else:
            # In lep: a0 is e^c (single place in Pc), b0 is L^- (pair)
            return w_mp[pmap[places(a0)[0]]]
    res = eval_weighted_mp(regime, ord_name, op_name, P, wf, contr, wide, norm_q)
    um = [float(v) for v in res['U']['masses']]
    dm = [float(v) for v in res['D']['masses']]
    lm = [float(v) for v in res['L']['masses']]
    sc = score_9_ckm(um, dm, lm, res['ckm'], M_REF)
    return dict(res=res, um=um, dm=dm, lm=lm, ckm=res['ckm'], score=sc, dec=dec)

# Run Part (A) across PDG and MZ_MEM!
say("\n--- Running Part (A) Deductive Inversion across Models A0..A3 (PDG & MZ_MEM) ---")
INV_RESULTS = {}
BEST_CASE_LOGS = []

for target_name, M_REF in (('PDG', MEAS_PDG), ('MZ_MEM', MZ_MEM_MEV)):
    INV_RESULTS[target_name] = {}
    for model in ('A0', 'A1_tied5', 'A1', 'A2', 'A3'):
        # Search over 6 non-trivial ops x 2 contractions x 2 variants x 10 pairs = 240 cases
        # For A0..A2 test both norm_q=1.0 and 1/sqrt(3) (for A3, ae absorbs sqrt(3))
        norm_list = (1.0, 1.0/math.sqrt(3.0)) if model in ('A0', 'A1_tied5', 'A1', 'A2') else (1.0,)
        cases = []
        for oname in OP_NAMES[1:]:
            for contr in ('trace', 'omega'):
                for wide in (False, True):
                    for norm_q in norm_list:
                        for P in PAIRS:
                            p_opt = solve_inversion_case(model, UNW_NP[oname][P], contr, wide, M_REF, norm_q)
                            x, y, z, w, dec = unpack_params(model, p_opt)
                            res_np = eval_np_place_vec(UNW_NP[oname][P], x, y, z, w, contr, wide, norm_q)
                            if res_np is None:
                                continue
                            mu, md, ml, vus, vcb, vub, J = res_np
                            ckm_d = dict(Vus=vus, Vcb=vcb, Vub=vub, J=J, absJ=abs(J))
                            sc = score_9_ckm(list(mu), list(md), list(ml), ckm_d, M_REF)
                            cases.append((sc['full13_err'], sc, P, oname, contr, wide, norm_q, p_opt))
        cases.sort(key=lambda t: t[0])
        # Minimax polish on top 25 cases
        polished = []
        for err13, sc, P, oname, contr, wide, norm_q, p_opt in cases[:25]:
            p_pol = polish_minimax(model, UNW_NP[oname][P], contr, wide, M_REF, norm_q, p_opt)
            x, y, z, w, dec = unpack_params(model, p_pol)
            res_np = eval_np_place_vec(UNW_NP[oname][P], x, y, z, w, contr, wide, norm_q)
            if res_np is not None:
                mu, md, ml, vus, vcb, vub, J = res_np
                sc_p = score_9_ckm(list(mu), list(md), list(ml), dict(Vus=vus, Vcb=vcb, Vub=vub, J=J, absJ=abs(J)), M_REF)
                if sc_p['full13_err'] < err13:
                    polished.append((sc_p['full13_err'], sc_p, P, oname, contr, wide, norm_q, p_pol))
                    continue
            polished.append((err13, sc, P, oname, contr, wide, norm_q, p_opt))
        cases = polished + cases[25:]
        cases.sort(key=lambda t: t[0])
        # Verify top 5 in 70-dps mpmath AND check std == bip_g8_tits on the top 1!
        n_pass_13 = sum(1 for c in cases if c[0] <= 1.3)
        n_pass_within = sum(1 for c in cases if c[1]['within_err'] <= 1.3 and c[1]['ckm_err'] <= 1.3)
        top_verified = []
        for idx_c, (err13, sc, P, oname, contr, wide, norm_q, p_opt) in enumerate(cases[:5]):
            v_std = verify_mp_place_vec('std', 'standard', oname, P, model, p_opt, contr, wide, M_REF, norm_q)
            if idx_c == 0:
                v_bip = verify_mp_place_vec('bip_g8_tits', 'bipartite', oname, P, model, p_opt, contr, wide, M_REF, norm_q)
                diff_m = max(abs(a-b) for k in ('um','dm','lm') for a,b in zip(v_std[k], v_bip[k]))
                assert diff_m < 1e-40, diff_m
            top_verified.append(dict(
                P=''.join(P), Pc=''.join(P52['std'][P]['Pc']), op=oname, contr=contr,
                variant='wide' if wide else 'strict', norm_q=round(norm_q, 6),
                full13_err=v_std['score']['full13_err'], abs9_err=v_std['score']['abs9_err'],
                within_err=v_std['score']['within_err'], ckm_err=v_std['score']['ckm_err'],
                err_udl=(v_std['score']['err_u'], v_std['score']['err_d'], v_std['score']['err_l']),
                u_m=v_std['um'], d_m=v_std['dm'], l_m=v_std['lm'],
                ckm=None if v_std['ckm'] is None else {k: v_std['ckm'][k] for k in ('Vus','Vcb','Vub','J')},
                dec={k: (v.tolist() if hasattr(v, 'tolist') else v) for k, v in v_std['dec'].items()},
            ))
        INV_RESULTS[target_name][model] = dict(
            n_total=len(cases), n_pass_13=n_pass_13, n_pass_within_ckm=n_pass_within,
            best=top_verified[0] if top_verified else None, top5=top_verified,
        )
        b = top_verified[0]
        say(f"  [{target_name:6s} | {model}] passes(full13<=1.3)={n_pass_13}/{len(cases)} (within+ckm<=1.3: {n_pass_within}) | best={b['full13_err']:.4f}x (abs9={b['abs9_err']:.4f}x, within={b['within_err']:.4f}x, ckm={b['ckm_err']:.4f}x)")
        say(f"     {b['op']} {b['contr']} {b['variant']} P={b['P']} Pc={b['Pc']} nq={b['norm_q']} | err_udl=({b['err_udl'][0]:.3f},{b['err_udl'][1]:.3f},{b['err_udl'][2]:.3f}) | V=({b['ckm']['Vus']:.4f},{b['ckm']['Vcb']:.4f},{b['ckm']['Vub']:.5f}), J={b['ckm']['J']:+.3e}")
        if b['full13_err'] <= 1.3 or model in ('A1_tied5', 'A1', 'A2', 'A3'):
            BEST_CASE_LOGS.append((target_name, model, top_verified[0]))

# Also test A0 strictly on (6 masses d,s,b, e,mu,tau + 4 CKM), leaving u,c,t free!
say("\n--- A0 Sub-Check: Can strict symmetric S^{(10)}_p vs S^{(5bar)}_p fit (d,s,b, e,mu,tau) + CKM alone? ---")
for target_name, M_REF in (('PDG', MEAS_PDG), ('MZ_MEM', MZ_MEM_MEV)):
    dl_cases = []
    for oname in OP_NAMES[1:]:
        for contr in ('trace', 'omega'):
            for wide in (False, True):
                for norm_q in (1.0, 1.0/math.sqrt(3.0)):
                    for P in PAIRS:
                        p_opt = solve_inversion_case('A0', UNW_NP[oname][P], contr, wide, M_REF, norm_q, dn_lep_only=True)
                        x, y, z, w, _ = unpack_params('A0', p_opt)
                        res_np = eval_np_place_vec(UNW_NP[oname][P], x, y, z, w, contr, wide, norm_q)
                        if res_np is None: continue
                        mu, md, ml, vus, vcb, vub, J = res_np
                        preds6 = np.concatenate([md, ml])
                        meass6 = np.array([M_REF[k] for k in ['d','s','b','e','mu','tau']])
                        s6 = math.exp(float(np.mean(np.log(preds6/meass6))))
                        abs6 = max(fac(p/s6, m) for p, m in zip(preds6, meass6))
                        ckm_e = max(fac(vus, PDG_CKM['Vus']), fac(vcb, PDG_CKM['Vcb']), fac(vub, PDG_CKM['Vub']), fac(abs(J), PDG_CKM['J']))
                        dl_cases.append((max(abs6, ckm_e), abs6, ckm_e, P, oname, contr, wide, norm_q, mu, md, ml, (vus,vcb,vub,J)))
    dl_cases.sort(key=lambda t: t[0])
    b = dl_cases[0]
    n_dl_ok = sum(1 for t in dl_cases if t[0] <= 1.3)
    say(f"  [{target_name:6s} | A0_dl+ckm] passes(<=1.3)={n_dl_ok}/{len(dl_cases)} | best max(abs6,ckm)={b[0]:.4f}x (abs6={b[1]:.4f}x, ckm={b[2]:.4f}x) on {b[4]} {b[5]} {'wide' if b[6] else 'strict'} P={''.join(b[3])} nq={b[7]:.3f}, t/c={b[8][2]/b[8][1]:.2f}")

# Decode natural log-units for all passing/best Part (A) solutions!
TOWER_UNITS = {
    'ln_lam10': float(mp.log(LAM[10])),
    'ln_lam12': float(mp.log(LAM[12])),
    'ln_lam13': float(mp.log(LAM[13])),
    'ln_lam18': float(mp.log(LAM[18])),
    'ln_lam25': float(mp.log(LAM[25])),
    'ln_lam38': float(mp.log(LAM[38])),
    'ln_rho_pl': float(mp.log(RHO_PLASTIC)),
    'ln_kE4p': float(mp.log(KAPPA['E9_E4_p'])),
    'ln_kE4m': float(mp.log(KAPPA['E9_E4_m'])),
    'ln_k13p': float(mp.log(KAPPA['E13_p'])),
    'ln_k18p': float(mp.log(KAPPA['E18_p'])),
    'ln_k25p': float(mp.log(KAPPA['E25_m1'])),
    'ln_k38p': float(mp.log(KAPPA['E38_m1'])),
}

def decode_log_ratios(vec3, pc_str):
    """Given 3 log-values [v0, v1, v2] on Pc, compute sorted pairwise deltas & express in tower log-units."""
    order = np.argsort(vec3)
    p_ord = [pc_str[i] for i in order]
    v_ord = [float(vec3[i]) for i in order]
    d12 = v_ord[1] - v_ord[0]
    d23 = v_ord[2] - v_ord[1]
    d13 = v_ord[2] - v_ord[0]
    out = dict(places_asc=''.join(p_ord), steps=[d12, d23, d13], hits={})
    for s_lbl, dv in (('s12', d12), ('s23', d23), ('s13', d13)):
        matches = []
        for unm, uval in TOWER_UNITS.items():
            q = dv / uval
            nh = round(2 * q) / 2.0
            if abs(q - nh) < 0.06 and abs(nh) >= 0.5:
                matches.append((abs(q - nh), unm, nh, q))
        matches.sort()
        out['hits'][s_lbl] = [(unm, nh, round(q, 4)) for _, unm, nh, q in matches[:4]]
        # Also always record exact values in ln(lam38) and ln(lam13) and ln(lam12)
        out['hits'][s_lbl + '_lam'] = {
            'lam12': round(dv / TOWER_UNITS['ln_lam12'], 3),
            'lam13': round(dv / TOWER_UNITS['ln_lam13'], 3),
            'lam38': round(dv / TOWER_UNITS['ln_lam38'], 3),
            'k38p': round(dv / TOWER_UNITS['ln_k38p'], 3),
        }
    return out

say("\n--- Exact Tower Log-Unit Decomposition of Best Part (A) Solutions ---")
DECODED_BEST = {}
for target_name, model, b in BEST_CASE_LOGS:
    dec = b['dec']
    pc = b['Pc']
    info = {}
    for k in ('aQ', 'au', 'ae', 'b5'):
        info[k] = decode_log_ratios(dec[k], pc)
    # Also compute physical combinations X = aQ+b5, Y = au+b5, Z = aQ-b5, W = ae-b5
    info['X_upL'] = decode_log_ratios(np.array(dec['aQ']) + np.array(dec['b5']), pc)
    info['Y_upR'] = decode_log_ratios(np.array(dec['au']) + np.array(dec['b5']), pc)
    info['Z_dn'] = decode_log_ratios(np.array(dec['aQ']) - np.array(dec['b5']), pc)
    info['W_lep'] = decode_log_ratios(np.array(dec['ae']) - np.array(dec['b5']), pc)
    DECODED_BEST[f"{target_name}_{model}"] = info
    say(f"  [{target_name} {model}] {b['op']} {b['contr']} {b['variant']} P={b['P']} Pc={pc} (err13={b['full13_err']:.4f}x, extra={dec['extra']}):")
    for vnm in ('aQ', 'au', 'ae', 'b5', 'X_upL', 'Y_upR', 'Z_dn', 'W_lep'):
        inf = info[vnm]
        say(f"    {vnm:6s} ({inf['places_asc']}): d=({inf['steps'][0]:.3f}, {inf['steps'][1]:.3f}) | lam38=({inf['hits']['s12_lam']['lam38']}, {inf['hits']['s23_lam']['lam38']}) | near_int={inf['hits']['s12'][:2]} / {inf['hits']['s23'][:2]}")

# ==============================================================================
# PART (B): FORWARD CANONICAL 10-VS-5BAR STRUCTURAL RULES (NO FREE FITTING)
# ==============================================================================
say("\n" + "=" * 95)
say("PART (B): FORWARD CANONICAL 10-VS-5BAR STRUCTURAL RULES (NO FREE FITTING)")
say("=" * 95)

# 1. Precompute canonical 5-place vectors S_p (indexed by PN = ['1', '2', '3', '4', 'X'])
# Mirror storeys from e^c (CRY-1759): 3->4 (E9), 2->5 (E13), 1->6 (E18), X->7 (E25), 4->8 (E38)
PLACE_MIR_N = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
PLACE_EC_STEP = {'3': 0, '2': 1, '1': 2, 'X': 3, '4': 4}  # e^c one-turn ladder k = 0..4 (s - 4)

def prod_lam(a, b):
    return mp.fprod([LAM[j] for j in range(a, b + 1)])

D13_VEC = {
    '3': mp.mpf(1),
    '2': LAM[13],
    '1': prod_lam(13, 18),
    'X': prod_lam(13, 25),
    '4': prod_lam(13, 38),
}
D10_VEC = {
    '3': mp.mpf(1),
    '2': prod_lam(10, 13),
    '1': prod_lam(10, 18),
    'X': prod_lam(10, 25),
    '4': prod_lam(10, 38),
}
D10_E12_VEC = {
    '3': prod_lam(10, 12),
    '2': prod_lam(10, 13),
    '1': prod_lam(10, 18),
    'X': prod_lam(10, 25),
    '4': prod_lam(10, 38),
}
LAMN_NM12 = {
    '3': mp.mpf(1),
    '2': LAM[13]**1,
    '1': LAM[18]**6,
    'X': LAM[25]**13,
    '4': LAM[38]**26,
}
LAMN_NM9 = {
    '3': LAM[12]**3,
    '2': LAM[13]**4,
    '1': LAM[18]**9,
    'X': LAM[25]**16,
    '4': LAM[38]**29,
}
LAMN_NM9_P1 = {
    '3': mp.mpf(1),
    '2': LAM[13]**4,
    '1': LAM[18]**9,
    'X': LAM[25]**16,
    '4': LAM[38]**29,
}
KMAX_VEC = {
    '3': KAPPA['E9_E4_p'],
    '2': KAPPA['E13_p'],
    '1': KAPPA['E18_p'],
    'X': KAPPA['E25_m1'],
    '4': KAPPA['E38_m1'],
}
KMAX_P1_VEC = dict(KMAX_VEC, **{'3': mp.mpf(1)})
KMAX_D13_VEC = {p: KMAX_VEC[p] * D13_VEC[p] for p in PN}

CANON_5VECS = {
    'D13': D13_VEC,
    'D10': D10_VEC,
    'D10_E12': D10_E12_VEC,
    'lamNm12': LAMN_NM12,
    'lamNm9': LAMN_NM9,
    'lamNm9_p1': LAMN_NM9_P1,
    'Kmax': KMAX_VEC,
    'Kmax_p1': KMAX_P1_VEC,
    'Kmax_D13': KMAX_D13_VEC,
    'ec_lam38': {p: LAM[38]**PLACE_EC_STEP[p] for p in PN},
    'ec_lam13': {p: LAM[13]**PLACE_EC_STEP[p] for p in PN},
    'ec_lam12': {p: LAM[12]**PLACE_EC_STEP[p] for p in PN},
    'lam38_Nm9': {p: LAM[38]**(PLACE_MIR_N[p] - 9) for p in PN},
}

# 2. Intrinsic root invariants (k_+, k_-, y_sym, n_N, phi_38, transported ROOT_STOREY)
def compute_salem_root_data(n, ord_name):
    CN = Matrix(spacetime.cartan(n))
    k = n - 8
    L = spacetime.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8): Bm[i, i] = 1
    for j in range(k):
        for i in range(n): Bm[i, 8 + j] = L[j][i]
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1); e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * CN)) * Bm).tolist(), dtype=object)
    ord_seq = list(std_order_tick() if ord_name == 'standard' else bip_order_tick()) + list(range(10, n + 1))
    T = np.array(sp.eye(n).tolist(), dtype=object)
    for i in ord_seq: T = Sx[9 if i == 0 else i].dot(T)
    P_char = Poly(Matrix(T.tolist()).charpoly(x_sym).as_expr(), x_sym)
    facs = sp.factor_list(P_char.as_expr())[1]
    cyc, sal = [], []
    for f, e in facs:
        fp = Poly(f, x_sym); rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    Sp = sal[0][0]; S = [int(c) for c in reversed(Sp.all_coeffs())]; d = len(S) - 1
    Cy = Poly(1, x_sym)
    for f, e in cyc: Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    I_m = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I_m]
    for _ in range(max(d, len(cy))): pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I_m * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I_m * 0) for m in range(d)]
    lam = LAM[n]; mu_ = 1 / lam
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dc = [int(c) for c in reversed(Poly(Dp, x_sym).all_coeffs())]; Dc = Dc + [0] * (d - len(Dc))
    def evp(cl, z): return mp.polyval([mp.mpf(int(c)) for c in reversed(cl)], z)
    Dp_v, Dm_v = evp(Dc, lam), evp(Dc, mu_)
    ll = mp.log(lam)
    kp, km, yv = {}, {}, {}
    for r in R_LIST:
        nr = [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)]
        kpr = evp(nr, lam) / Dp_v; kmr = evp(nr, mu_) / Dm_v
        kp[r] = kpr; km[r] = kmr
        yv[r] = mp.log(abs(kpr / kmr)) / (2 * ll)
    return dict(kp=kp, km=km, y_turns=yv, exp_y={r: mp.exp(yv[r] * ll) for r in R_LIST})

SALEM_ROOT = {n: compute_salem_root_data(n, 'standard') for n in (12, 13, 18, 25, 38)}
# Verify that bipartite order with g_8-conjugated roots has identical abs(kp), abs(km) or y_turns?
# Note: in bipartite, s_10..s_n act on node 9+1..n identically while g_8 commutes with node 9?
# Wait: does g_8 preserve node 9's inner product with theta? Check!
# Let's check whether SALEM_ROOT[12]['y_turns'][r] == SALEM_ROOT_bip[12]['y_turns'][g8(r)]!
# Actually, g_8 preserves W and b, NOT necessarily theta (unless g_8(theta) == theta)!
# Wait: let's check if g_8(theta) == theta!
g8_theta = e8.act(g8_np, e8.THETA)
say(f"  Check g_8(theta) == theta? {g8_theta == e8.THETA} (g8(theta)={g8_theta})")
# Because W_bip = g8 W_std g8^-1 and W = s_theta c8, let's see if y_turns in standard vs bipartite match under g8!
# If they differ because g8(theta) != theta, any canonical rule using place-vectors (defined by CS5/CSB5) IS 100% g8-invariant,
# whereas root-level k_+ in fixed standard basis transported by g8 is also checked explicitly.

ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
STOREY_MIR = {1: 9, 2: 9, 3: 9, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}
STOREY_MIR_D13 = {s: (D13_VEC[{'4': '3', '5': '2', '6': '1', '7': 'X', '8': '4'}.get(str(s), '3')] if s >= 4 else mp.mpf(1)) for s in range(1, 9)}
# Store exact n_38 and phi_38 in standard order
R_K8i_MP = ORD['standard']['OPS_MP']['K8inv'][0]
K8i_SQ_MP = ORD['standard']['K8_inv'] * ORD['standard']['K8_inv']
K8i2_MAT_MP = mp.matrix([[u_eval_mp(u_tuple(K8i_SQ_MP[i, j])) for j in range(8)] for i in range(8)])
C8_K8i2_MP = mp.matrix([[mp.mpf(int(C8[i, k])) for k in range(8)] for i in range(8)]) * K8i2_MAT_MP
N38_ROOT = {}; PHI38_ROOT = {}
for r in R_LIST:
    vr = R_MP_VECS[r]
    nr = (vr.T * R_K8i_MP * vr)[0, 0]
    uu = (vr.T * C8_K8i2_MP * vr)[0, 0]
    N38_ROOT[r] = nr
    PHI38_ROOT[r] = mp.mpf('0.5') * mp.log((nr - uu) / uu)

# Precompute batched (60, ...) arrays for Part (B): 6 ops (OP_NAMES[1:]) x 10 pairs
B_OPS = OP_NAMES[1:]
N_BOPS = len(B_OPS)
N_PAIRS = len(PAIRS)
N_BATCH = N_BOPS * N_PAIRS

U_BATCH = np.zeros((N_BATCH, 3, 3, 3), dtype=np.complex128)
Ds_BATCH = np.zeros((N_BATCH, 3, 3, 3), dtype=np.complex128)
Dw_BATCH = np.zeros((N_BATCH, 3, 3, 4), dtype=np.complex128)
Ls_BATCH = np.zeros((N_BATCH, 3, 3), dtype=np.complex128)
Lw_BATCH = np.zeros((N_BATCH, 3, 4), dtype=np.complex128)
BATCH_META = []
for oi, oname in enumerate(B_OPS):
    for pi, P in enumerate(PAIRS):
        idx = oi * N_PAIRS + pi
        u = UNW_NP[oname][P]
        for c in range(3):
            U_BATCH[idx, c] = u['U'][c]
            Ds_BATCH[idx, c] = u['Ds'][c]
            Dw_BATCH[idx, c] = u['Dw'][c]
        Ls_BATCH[idx] = u['Ls']
        Lw_BATCH[idx] = u['Lw']
        BATCH_META.append((oname, P, ''.join(P)))

# Precompute place indices per pair P for fast weight tensor assembly
P_PLACE_INFO = []
for P in PAIRS:
    pd = P52['std'][P]
    Pc = pd['Pc']
    Pc_pairs = pd['Pc_pairs']
    up_h = [[tuple(sorted((Pc[i], Pc[j]), key=IDX.get)) if i != j else None for j in range(3)] for i in range(3)]
    # In dn_strict/lep_strict: row i pairs with col 2-i (Pc \ {Pc[i]}), h = P
    # In dn_wide/lep_wide: col 3 has b = P, h = Pc \ {Pc[i]}
    dl_b = [Pc_pairs[2 - i] for i in range(3)]
    P_PLACE_INFO.append(dict(P=P, Pc=Pc, up_h=up_h, dl_b=dl_b))

def pair_fl(S5f, pr, mode):
    v1, v2 = S5f[pr[0]], S5f[pr[1]]
    if mode == 'prod': return v1 * v2
    if mode == 'gmean': return math.sqrt(v1 * v2)
    if mode == 'min': return min(v1, v2)
    if mode == 'max': return max(v1, v2)
    return 1.0

def build_place_rule_weights_np(S10_vec, aL, aR, S5_vec, pair_mode_5, b5, S_ec_vec=None, a_ec=None, up_pair_mode=None):
    S10_fl = {k: float(v) for k, v in S10_vec.items()}
    S5_fl = {k: float(v) for k, v in S5_vec.items()}
    Sec_fl = {k: float(v) for k, v in (S_ec_vec if S_ec_vec is not None else S10_vec).items()}
    ae_val = aR if a_ec is None else a_ec

    Wu = np.zeros((N_PAIRS, 3, 3), dtype=np.float64)
    Wdw = np.zeros((N_PAIRS, 3, 4), dtype=np.float64)
    Wlw = np.zeros((N_PAIRS, 3, 4), dtype=np.float64)
    for pi, info in enumerate(P_PLACE_INFO):
        P = info['P']; Pc = info['Pc']; dl_b = info['dl_b']
        w_P = (pair_fl(S5_fl, P, pair_mode_5) ** b5) if pair_mode_5 != 'one' else 1.0
        for i in range(3):
            pi_lbl = Pc[i]
            for j in range(3):
                if i != j:
                    pj_lbl = Pc[j]
                    ph_u = (pair_fl(S5_fl, info['up_h'][i][j], pair_mode_5) ** b5) if pair_mode_5 != 'one' else 1.0
                    if up_pair_mode is not None:
                        Wu[pi, i, j] = (pair_fl(S10_fl, (pi_lbl, pj_lbl), up_pair_mode) ** aL) * ph_u
                    else:
                        Wu[pi, i, j] = (S10_fl[pi_lbl] ** aL) * (S10_fl[pj_lbl] ** aR) * ph_u
            w_b = (pair_fl(S5_fl, dl_b[i], pair_mode_5) ** b5) if pair_mode_5 != 'one' else 1.0
            j_s = 2 - i
            Wdw[pi, i, j_s] = (S10_fl[pi_lbl] ** aL) * w_b * w_P
            Wlw[pi, i, j_s] = (Sec_fl[pi_lbl] ** ae_val) * w_b * w_P
            # col 3 (wide): b = P, h = dl_b[i]
            Wdw[pi, i, 3] = (S10_fl[pi_lbl] ** aL) * w_P * w_b
            Wlw[pi, i, 3] = (Sec_fl[pi_lbl] ** ae_val) * w_P * w_b
    return Wu, Wdw[:, :, :3].copy(), Wdw, Wlw[:, :, :3].copy(), Wlw

def make_forward_rule_mp(S10_vec, aL, aR, S5_vec, pair_mode_5, b5, S_ec_vec=None, a_ec=None, up_pair_mode=None):
    S10_mp = {k: mp.mpf(v) for k, v in S10_vec.items()}
    S5_mp = {k: mp.mpf(v) for k, v in S5_vec.items()}
    Sec_mp = {k: mp.mpf(v) for k, v in (S_ec_vec if S_ec_vec is not None else S10_vec).items()}
    ae_val = aR if a_ec is None else a_ec
    def wf_mp(sec, a0, b0, h0, L0_r, R0_r):
        ph = pair_val_mp(S5_mp, places(h0), pair_mode_5) ** b5 if pair_mode_5 != 'one' else mp.mpf(1)
        if sec == 'up':
            p1, p2 = places(a0)[0], places(b0)[0]
            if up_pair_mode is not None:
                return (pair_val_mp(S10_mp, (p1, p2), up_pair_mode) ** aL) * ph
            return (S10_mp[p1] ** aL) * (S10_mp[p2] ** aR) * ph
        elif sec == 'dn':
            p1 = places(a0)[0]
            p5 = pair_val_mp(S5_mp, places(b0), pair_mode_5) ** b5 if pair_mode_5 != 'one' else mp.mpf(1)
            return (S10_mp[p1] ** aL) * p5 * ph
        else:
            p1 = places(a0)[0]
            p5 = pair_val_mp(S5_mp, places(b0), pair_mode_5) ** b5 if pair_mode_5 != 'one' else mp.mpf(1)
            return (Sec_mp[p1] ** ae_val) * p5 * ph
    return wf_mp

def pair_val_mp(S5, pr, mode):
    v1, v2 = S5[pr[0]], S5[pr[1]]
    if mode == 'prod': return v1 * v2
    if mode == 'gmean': return mp.sqrt(v1 * v2)
    if mode == 'min': return min(v1, v2)
    if mode == 'max': return max(v1, v2)
    return mp.mpf(1)

# Streaming tracker for Part (B)
class ForwardTracker:
    def __init__(self):
        self.counts = {t: dict(total=0, u_13=0, d_13=0, l_13=0, ckm_13=0, within_13=0, within_ckm_13=0, abs9_13=0, full13_13=0, full13_20=0, abs9_mean_13=0, full13_mean_13=0) for t in ('pdg', 'mz')}
        self.fam = {t: defaultdict(lambda: dict(count=0, best_full13=float('inf'), best_full13_rec=None, best_within=float('inf'), best_ckm=float('inf'), best_full13_mean=float('inf'))) for t in ('pdg', 'mz')}
        self.top_full = {'pdg': [], 'mz': []}
        self.top_wckm = {'pdg': [], 'mz': []}
        self.top_mean = {'pdg': [], 'mz': []}

    def push_top(self, lst, item, key_val, cap=25):
        if len(lst) < cap or key_val < lst[-1][0]:
            lst.append((key_val, item))
            lst.sort(key=lambda t: t[0])
            if len(lst) > cap:
                del lst[cap:]

    def record(self, rule_name, rfam, oname, Pstr, contr, wide, mu, md, ml, vus, vcb, vub, J):
        ckm = dict(Vus=vus, Vcb=vcb, Vub=vub, J=J, absJ=abs(J))
        ckm_e = max(fac(vus, PDG_CKM['Vus']), fac(vcb, PDG_CKM['Vcb']), fac(vub, PDG_CKM['Vub']), fac(abs(J), PDG_CKM['J']))
        inv_s3 = 1.0 / math.sqrt(3.0)
        for t_nm, M_REF in (('pdg', MEAS_PDG), ('mz', MZ_MEM_MEV)):
            sc = score_9_ckm(mu, md, ml, ckm, M_REF)
            sc_m = score_9_ckm([v * inv_s3 for v in mu], [v * inv_s3 for v in md], ml, ckm, M_REF)
            c = self.counts[t_nm]
            c['total'] += 1
            if sc['err_u'] <= 1.3: c['u_13'] += 1
            if sc['err_d'] <= 1.3: c['d_13'] += 1
            if sc['err_l'] <= 1.3: c['l_13'] += 1
            if ckm_e <= 1.3: c['ckm_13'] += 1
            if sc['within_err'] <= 1.3: c['within_13'] += 1
            if sc['within_err'] <= 1.3 and ckm_e <= 1.3: c['within_ckm_13'] += 1
            if sc['abs9_err'] <= 1.3: c['abs9_13'] += 1
            if sc['full13_err'] <= 1.3: c['full13_13'] += 1
            if sc['full13_err'] <= 2.0: c['full13_20'] += 1
            if sc_m['abs9_err'] <= 1.3: c['abs9_mean_13'] += 1
            if sc_m['full13_err'] <= 1.3: c['full13_mean_13'] += 1

            f = self.fam[t_nm][rfam]
            f['count'] += 1
            if sc['within_err'] < f['best_within']: f['best_within'] = sc['within_err']
            if ckm_e < f['best_ckm']: f['best_ckm'] = ckm_e
            if sc_m['full13_err'] < f['best_full13_mean']: f['best_full13_mean'] = sc_m['full13_err']
            rec_obj = None
            if sc['full13_err'] < f['best_full13'] or (len(self.top_full[t_nm]) < 25 or sc['full13_err'] < self.top_full[t_nm][-1][0]):
                rec_obj = dict(rule=rule_name, family=rfam, op=oname, P=Pstr, contr=contr, variant='wide' if wide else 'strict',
                               u_m=mu, d_m=md, l_m=ml, ckm=ckm, score=sc, score_mean=sc_m)
            if sc['full13_err'] < f['best_full13']:
                f['best_full13'] = sc['full13_err']
                f['best_full13_rec'] = rec_obj
            if rec_obj is not None:
                self.push_top(self.top_full[t_nm], rec_obj, sc['full13_err'])
            wckm = max(sc['within_err'], ckm_e)
            if len(self.top_wckm[t_nm]) < 25 or wckm < self.top_wckm[t_nm][-1][0]:
                if rec_obj is None:
                    rec_obj = dict(rule=rule_name, family=rfam, op=oname, P=Pstr, contr=contr, variant='wide' if wide else 'strict',
                                   u_m=mu, d_m=md, l_m=ml, ckm=ckm, score=sc, score_mean=sc_m)
                self.push_top(self.top_wckm[t_nm], rec_obj, wckm)
            if len(self.top_mean[t_nm]) < 25 or sc_m['full13_err'] < self.top_mean[t_nm][-1][0]:
                if rec_obj is None:
                    rec_obj = dict(rule=rule_name, family=rfam, op=oname, P=Pstr, contr=contr, variant='wide' if wide else 'strict',
                                   u_m=mu, d_m=md, l_m=ml, ckm=ckm, score=sc, score_mean=sc_m)
                self.push_top(self.top_mean[t_nm], rec_obj, sc_m['full13_err'])

TRACKER = ForwardTracker()

def eval_batch_place_rule(rule_name, rfam, args):
    Wu, Wds, Wdw, Wls, Wlw = build_place_rule_weights_np(*args)
    # Tile across N_BOPS ops -> shape (N_BATCH, ...)
    Wu_b = np.tile(Wu, (N_BOPS, 1, 1))[:, None, :, :]
    Wds_b = np.tile(Wds, (N_BOPS, 1, 1))[:, None, :, :]
    Wdw_b = np.tile(Wdw, (N_BOPS, 1, 1))[:, None, :, :]
    Wls_b = np.tile(Wls, (N_BOPS, 1, 1))
    Wlw_b = np.tile(Wlw, (N_BOPS, 1, 1))

    Um = U_BATCH * Wu_b
    Dsm = Ds_BATCH * Wds_b
    Dwm = Dw_BATCH * Wdw_b
    Lsm = Ls_BATCH * Wls_b
    Lwm = Lw_BATCH * Wlw_b

    _, sl_s, _ = np.linalg.svd(Lsm, full_matrices=False)
    _, sl_w, _ = np.linalg.svd(Lwm, full_matrices=False)
    ml_s = sl_s[:, ::-1]
    ml_w = sl_w[:, ::-1]

    for contr in ('trace', 'omega'):
        if contr == 'trace':
            U_mat = Um.swapaxes(1, 2).reshape(N_BATCH, 3, 9)
            Ds_mat = Dsm.swapaxes(1, 2).reshape(N_BATCH, 3, 9)
            Dw_mat = Dwm.swapaxes(1, 2).reshape(N_BATCH, 3, 12)
        else:
            U_mat = Um[:, 0] + OMEGA_NP * Um[:, 1] + (OMEGA_NP**2) * Um[:, 2]
            Ds_mat = Dsm[:, 0] + OMEGA_NP * Dsm[:, 1] + (OMEGA_NP**2) * Dsm[:, 2]
            Dw_mat = Dwm[:, 0] + OMEGA_NP * Dwm[:, 1] + (OMEGA_NP**2) * Dwm[:, 2]

        UL_d, su, _ = np.linalg.svd(U_mat, full_matrices=False)
        mu = su[:, ::-1]; UL = UL_d[:, :, ::-1]
        DLs_d, sds, _ = np.linalg.svd(Ds_mat, full_matrices=False)
        md_s = sds[:, ::-1]; DLs = DLs_d[:, :, ::-1]
        DLw_d, sdw, _ = np.linalg.svd(Dw_mat, full_matrices=False)
        md_w = sdw[:, ::-1]; DLw = DLw_d[:, :, ::-1]

        Vs = np.einsum('oki,okj->oij', UL.conj(), DLs)
        Vw = np.einsum('oki,okj->oij', UL.conj(), DLw)
        Js = np.imag(Vs[:,0,1]*Vs[:,1,2]*np.conj(Vs[:,0,2])*np.conj(Vs[:,1,1]))
        Jw = np.imag(Vw[:,0,1]*Vw[:,1,2]*np.conj(Vw[:,0,2])*np.conj(Vw[:,1,1]))

        ok_u = (mu[:,0] > 1e-14 * mu[:,2]) & (np.minimum(mu[:,1]-mu[:,0], mu[:,2]-mu[:,1]) >= 1e-12 * mu[:,2])
        for wide, md, ml, V, Jarr in ((False, md_s, ml_s, Vs, Js), (True, md_w, ml_w, Vw, Jw)):
            ok_all = ok_u & (md[:,0] > 1e-14 * md[:,2]) & (ml[:,0] > 1e-14 * ml[:,2]) & (np.minimum(md[:,1]-md[:,0], md[:,2]-md[:,1]) >= 1e-12 * md[:,2])
            for idx in np.nonzero(ok_all)[0]:
                oname, _, Pstr = BATCH_META[idx]
                TRACKER.record(
                    rule_name, rfam, oname, Pstr, contr, wide,
                    mu[idx].tolist(), md[idx].tolist(), ml[idx].tolist(),
                    float(abs(V[idx,0,1])), float(abs(V[idx,1,2])), float(abs(V[idx,0,2])), float(Jarr[idx]),
                )

# Build structured forward rule bank
FORWARD_SPECS = []

# B1: Symmetric 10 on 1:p (aL = aR) vs weaker/different 5bar/L^0
for vname in ('D13', 'D10', 'lamNm12', 'lamNm9', 'Kmax_D13', 'Kmax', 'ec_lam38'):
    S10 = CANON_5VECS[vname]
    for a_p in (1.0, 2.0, -1.0, -2.0, 0.5):
        for b_nm, S5 in ((vname, S10), ('D13', D13_VEC), ('Kmax', KMAX_VEC), ('ec_lam38', CANON_5VECS['ec_lam38']), ('one', {p: 1.0 for p in PN})):
            pm_list = ('one',) if b_nm == 'one' else ('prod', 'min', 'max', 'gmean')
            b_list = (0.0,) if b_nm == 'one' else (0.5, 1.0, -0.5, -1.0)
            for pm in pm_list:
                for b_p in b_list:
                    rname = f"B1_{vname}^({a_p:g})__5_{b_nm}_{pm}^({b_p:g})"
                    FORWARD_SPECS.append((rname, 'B1_sym10', (S10, a_p, a_p, S5, pm, b_p, None, None, None)))

# B3: Symmetric 10 on pair places (i,j) in up (min, max, gmean) vs 5bar/L^0
for vname in ('D13', 'lamNm12', 'lamNm9', 'Kmax_D13'):
    S10 = CANON_5VECS[vname]
    for up_pm in ('min', 'max', 'gmean'):
        for pm5 in ('prod', 'min', 'gmean', 'one'):
            b5_p = 0.0 if pm5 == 'one' else 0.5
            rname = f"B3_{vname}_up{up_pm}__5_{pm5}^({b5_p:g})"
            FORWARD_SPECS.append((rname, 'B3_sym10_pair', (S10, 1.0, 1.0, D13_VEC, pm5, b5_p, None, None, up_pm)))

# B2a: Asymmetric L/R tower powers on 10 (aL != aR) vs weaker 5bar/L^0
for vname in ('D13', 'D10', 'lamNm12', 'lamNm9', 'Kmax_D13', 'lam38_Nm9'):
    S10 = CANON_5VECS[vname]
    for aL, aR in ((1.0, 2.0), (2.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (1.0, 0.0), (0.0, 1.0),
                   (0.5, 1.5), (1.5, 0.5), (1.0, 3.0), (3.0, 1.0), (2.0, -1.0), (-1.0, 2.0),
                   (0.5, 2.0), (2.0, 0.5), (1.0, -2.0), (-2.0, 1.0)):
        for b_nm, S5 in ((vname, S10), ('D13', D13_VEC), ('Kmax', KMAX_VEC), ('ec_lam38', CANON_5VECS['ec_lam38']), ('one', {p: 1.0 for p in PN})):
            pm_list = ('one',) if b_nm == 'one' else ('prod', 'gmean', 'min', 'max')
            b_list = (0.0,) if b_nm == 'one' else (0.5, 1.0, -0.5, -1.0)
            for pm in pm_list:
                for b_p in b_list:
                    rname = f"B2a_{vname}^({aL:g},{aR:g})__5_{b_nm}_{pm}^({b_p:g})"
                    FORWARD_SPECS.append((rname, 'B2_asymLR', (S10, aL, aR, S5, pm, b_p, None, None, None)))

# B2b: Dedicated e^c one-turn ladder powers + distinct u^c / e^c tower scales
for vname in ('D13', 'lamNm12', 'lamNm9', 'Kmax_D13'):
    S10 = CANON_5VECS[vname]
    for ec_nm in ('ec_lam38', 'ec_lam13', 'ec_lam12', 'D13', 'lamNm9'):
        Sec = CANON_5VECS[ec_nm]
        for aL, aR in ((1.0, 2.0), (2.0, 1.0), (1.0, -1.0), (1.0, 1.0), (0.5, 2.0)):
            for a_ec in (1.0, 2.0, 3.0, 4.0, 6.0, -1.0, -2.0, -4.0, -6.0):
                for pm in ('prod', 'one'):
                    for b_p in ((0.0,) if pm == 'one' else (0.5, 1.0, -0.5)):
                        rname = f"B2b_{vname}^({aL:g},{aR:g})_ec_{ec_nm}^({a_ec:g})__5_{pm}^({b_p:g})"
                        FORWARD_SPECS.append((rname, 'B2_ec_ladder', (S10, aL, aR, D13_VEC, pm, b_p, Sec, a_ec, None)))

seen_r = set(); UNIQUE_FORWARD = []
for spc in FORWARD_SPECS:
    if spc[0] not in seen_r:
        seen_r.add(spc[0]); UNIQUE_FORWARD.append(spc)

say(f"\n  Evaluating {len(UNIQUE_FORWARD)} forward canonical 10-vs-5bar rules (batched 6 ops x 10 pairs x 2 contr x 2 variants)...")
t_fwd0 = time.time()
for rname, rfam, args in UNIQUE_FORWARD:
    eval_batch_place_rule(rname, rfam, args)

# Intrinsic (c8, W, b) & transported ROOT_STOREY forward rules (Family B4)
def make_intrinsic_rules():
    intr = []
    def rsto_D13_mp(r): return STOREY_MIR_D13[ROOT_STOREY[r]]
    for tag, fn_r in [
        ('B4_sto_D13_prod_ab', lambda s, a, b, h, L, R: rsto_D13_mp(a) * rsto_D13_mp(b)),
        ('B4_sto_D13_prod_abh', lambda s, a, b, h, L, R: rsto_D13_mp(a) * rsto_D13_mp(b) * rsto_D13_mp(h)),
        ('B4_sto_D13_L2_R1', lambda s, a, b, h, L, R: (rsto_D13_mp(L)**2) * rsto_D13_mp(R)),
        ('B4_sto_D13_L1_R2', lambda s, a, b, h, L, R: rsto_D13_mp(L) * (rsto_D13_mp(R)**2)),
        ('B4_sto_D13_ten2_five1', lambda s, a, b, h, L, R: (rsto_D13_mp(a)**2) * (rsto_D13_mp(b)**2) * rsto_D13_mp(h) if s=='up' else (rsto_D13_mp(a if s=='dn' else b)**2)*rsto_D13_mp(b if s=='dn' else a)*rsto_D13_mp(h)),
    ]:
        intr.append((tag, 'B4_intrinsic', fn_r))
    for n_st in (12, 13, 18, 25, 38):
        ey = SALEM_ROOT[n_st]['exp_y']; kp = SALEM_ROOT[n_st]['kp']
        intr.append((f'B4_E{n_st}_expy_ab', 'B4_intrinsic', lambda s, a, b, h, L, R, ey=ey: ey[a] * ey[b]))
        intr.append((f'B4_E{n_st}_expy_LmR', 'B4_intrinsic', lambda s, a, b, h, L, R, ey=ey: ey[L] / ey[R]))
        intr.append((f'B4_E{n_st}_kp_ab', 'B4_intrinsic', lambda s, a, b, h, L, R, kp=kp: abs(kp[a] * kp[b])))
        intr.append((f'B4_E{n_st}_kp_LRh', 'B4_intrinsic', lambda s, a, b, h, L, R, kp=kp: abs(kp[a] * kp[b] * kp[h])))
    intr.append(('B4_E38_expphi38_ab', 'B4_intrinsic', lambda s, a, b, h, L, R: mp.exp(PHI38_ROOT[a] + PHI38_ROOT[b])))
    intr.append(('B4_E38_expphi38_ten2_51', 'B4_intrinsic', lambda s, a, b, h, L, R: mp.exp(2*PHI38_ROOT[a] + 2*PHI38_ROOT[b] + PHI38_ROOT[h]) if s=='up' else mp.exp(2*PHI38_ROOT[a if s=='dn' else b] + PHI38_ROOT[b if s=='dn' else a] + PHI38_ROOT[h])))
    intr.append(('B4_E38_n38_ab', 'B4_intrinsic', lambda s, a, b, h, L, R: N38_ROOT[a] * N38_ROOT[b]))
    return intr

INTR_RULES = make_intrinsic_rules()
for rname, rfam, fn_mp in INTR_RULES:
    fn_fl = lambda s, a, b, h, L, R, fm=fn_mp: float(fm(s, a, b, h, L, R))
    for oname in B_OPS:
        pc = PAIR_CACHE['standard'][oname]
        for P in PAIRS:
            pd = P52['std'][P]
            def mk_np(ents, sec, nr, nc):
                M = np.zeros((nr, nc), dtype=np.complex128)
                for (i, j, sgn, a_act, b_act, a0, b0, h0, L0_r, R0_r) in ents:
                    M[i, j] += sgn * complex(pc[(a_act, b_act)]) * fn_fl(sec, a0, b0, h0, L0_r, R0_r)
                return M
            Um = [mk_np(pd['up'][c], 'up', 3, 3) for c in range(3)]
            Dsm = [mk_np(pd['dn_strict'][c], 'dn', 3, 3) for c in range(3)]
            Dwm = [mk_np(pd['dn_wide'][c], 'dn', 3, 4) for c in range(3)]
            Lsm = mk_np(pd['lep_strict'], 'lep', 3, 3)
            Lwm = mk_np(pd['lep_wide'], 'lep', 3, 4)
            for contr in ('trace', 'omega'):
                if contr == 'trace':
                    Um_c = np.hstack(Um)
                    Dsm_c = np.hstack(Dsm); Dwm_c = np.hstack(Dwm)
                else:
                    Um_c = Um[0] + OMEGA_NP * Um[1] + (OMEGA_NP**2) * Um[2]
                    Dsm_c = Dsm[0] + OMEGA_NP * Dsm[1] + (OMEGA_NP**2) * Dsm[2]
                    Dwm_c = Dwm[0] + OMEGA_NP * Dwm[1] + (OMEGA_NP**2) * Dwm[2]
                def e3(M):
                    U, s, _ = np.linalg.svd(M, full_matrices=False)
                    return s[::-1], U[:, ::-1]
                mu, UL = e3(Um_c)
                if mu[0] <= 1e-14 * mu[2] or min(mu[1]-mu[0], mu[2]-mu[1]) < 1e-12 * mu[2]: continue
                for wide, Dm_c, Lm_c in ((False, Dsm_c, Lsm), (True, Dwm_c, Lwm)):
                    md, DL = e3(Dm_c); ml, _ = e3(Lm_c)
                    if md[0] <= 1e-14 * md[2] or ml[0] <= 1e-14 * ml[2] or min(md[1]-md[0], md[2]-md[1]) < 1e-12 * md[2]: continue
                    V = UL.conj().T @ DL
                    J = float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))
                    TRACKER.record(rname, rfam, oname, ''.join(P), contr, wide, mu.tolist(), md.tolist(), ml.tolist(),
                                   float(abs(V[0,1])), float(abs(V[1,2])), float(abs(V[0,2])), J)

say(f"  Evaluated {TRACKER.counts['pdg']['total']} valid rank-3/non-degen forward CKM evaluations across {len(UNIQUE_FORWARD)+len(INTR_RULES)} rules in {time.time()-t_fwd0:.2f}s.")

FWD_SUMMARY = {}
for target_name in ('pdg', 'mz'):
    cnt = TRACKER.counts[target_name]
    say(f"\n  [{target_name.upper()} Forward Summary] total={cnt['total']}: up<=1.3:{cnt['u_13']}, dn<=1.3:{cnt['d_13']}, lep<=1.3:{cnt['l_13']}, ckm<=1.3:{cnt['ckm_13']} | within<=1.3:{cnt['within_13']}, within+ckm<=1.3:{cnt['within_ckm_13']}, abs9<=1.3:{cnt['abs9_13']}, full13<=1.3:{cnt['full13_13']} (mean:{cnt['full13_mean_13']}), full13<=2.0:{cnt['full13_20']}")
    say("  Family breakdown (best full13_err, best mean_full13, best within_err, best ckm_err):")
    fam_sum = {}
    for fam, f in sorted(TRACKER.fam[target_name].items()):
        fam_sum[fam] = dict(count=f['count'], best_full13=f['best_full13'], best_full13_mean=f['best_full13_mean'], best_within=f['best_within'], best_ckm=f['best_ckm'])
        br_name = f['best_full13_rec']['rule'] if f['best_full13_rec'] else '-'
        say(f"    {fam:14s} (n={f['count']:6d}): full13={f['best_full13']:7.3f}x (mean={f['best_full13_mean']:7.3f}x) [{br_name}] | within={f['best_within']:7.3f}x | ckm={f['best_ckm']:6.3f}x")

    say(f"  Top 10 closest overall full13 ({target_name.upper()}, literal trace/omega):")
    for _, r in TRACKER.top_full[target_name][:10]:
        sc = r['score']; c = r['ckm']
        say(f"    full13={sc['full13_err']:6.3f}x (abs9={sc['abs9_err']:6.3f}x, w=({sc['err_u']:.2f},{sc['err_d']:.2f},{sc['err_l']:.2f}), ckm={sc['ckm_err']:5.2f}x) | {r['rule']} | {r['op']} P={r['P']} {r['contr']} {r['variant']} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e}")

    say(f"  Top 5 closest overall full13 ({target_name.upper()}, colour-mean norm 1/sqrt(3)):")
    for _, r in TRACKER.top_mean[target_name][:5]:
        sc = r['score_mean']; c = r['ckm']
        say(f"    full13_m={sc['full13_err']:6.3f}x (abs9_m={sc['abs9_err']:6.3f}x, w=({sc['err_u']:.2f},{sc['err_d']:.2f},{sc['err_l']:.2f}), ckm={sc['ckm_err']:5.2f}x) | {r['rule']} | {r['op']} P={r['P']} {r['contr']} {r['variant']} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e}")

    say(f"  Top 5 closest within+CKM ({target_name.upper()}):")
    for _, r in TRACKER.top_wckm[target_name][:5]:
        sc = r['score']; c = r['ckm']
        say(f"    w+ckm={max(sc['within_err'],sc['ckm_err']):6.3f}x (w=({sc['err_u']:.2f},{sc['err_d']:.2f},{sc['err_l']:.2f}), abs9={sc['abs9_err']:6.2f}x, ckm={sc['ckm_err']:5.2f}x) | {r['rule']} | {r['op']} P={r['P']} {r['contr']} {r['variant']} | V=({c['Vus']:.4f},{c['Vcb']:.4f},{c['Vub']:.5f}) J={c['J']:+.3e}")

    FWD_SUMMARY[target_name] = dict(
        counts=cnt,
        family_breakdown=fam_sum,
        top10_full13=[r for _, r in TRACKER.top_full[target_name][:10]],
        top5_mean=[r for _, r in TRACKER.top_mean[target_name][:5]],
        top5_within_ckm=[r for _, r in TRACKER.top_wckm[target_name][:5]],
    )

# Verify top 5 PDG and top 5 MZ forward hits in exact 70-dps mpmath AND verify std == bip_g8_tits!
say("\n--- Exact 70-dps mpmath + std == bip_g8_tits verification on Top Forward Hits ---")
spec_lookup = {spc[0]: spc[2] for spc in UNIQUE_FORWARD}
intr_lookup = {rname: fn for rname, _, fn in INTR_RULES}
checked_top = set()
inv_fwd_pass = 0; inv_fwd_total = 0
for target_name in ('pdg', 'mz'):
    for r in FWD_SUMMARY[target_name]['top10_full13'][:5] + FWD_SUMMARY[target_name]['top5_mean'][:3]:
        key_t = (r['rule'], r['op'], r['P'], r['contr'], r['variant'])
        if key_t in checked_top: continue
        checked_top.add(key_t)
        P_tup = (r['P'][0], r['P'][1])
        wide = (r['variant'] == 'wide')
        if r['rule'] in spec_lookup:
            wf_mp = make_forward_rule_mp(*spec_lookup[r['rule']])
        else:
            wf_mp = intr_lookup[r['rule']]
        r_std = eval_weighted_mp('std', 'standard', r['op'], P_tup, wf_mp, r['contr'], wide)
        r_bip = eval_weighted_mp('bip_g8_tits', 'bipartite', r['op'], P_tup, wf_mp, r['contr'], wide)
        m_diff = max(abs(a - b) for k in ('U', 'D', 'L') for a, b in zip(r_std[k]['masses'], r_bip[k]['masses']))
        c_diff = max(abs(r_std['ckm'][k] - r_bip['ckm'][k]) for k in ('Vus_mp', 'Vcb_mp', 'Vub_mp', 'J_mp'))
        assert m_diff < mp.mpf('1e-50') and c_diff < mp.mpf('1e-50'), (m_diff, c_diff)
        np_diff = max(abs(float(a) - b) / max(1e-15, b) for k, rk in (('U','u_m'),('D','d_m'),('L','l_m')) for a, b in zip(r_std[k]['masses'], r[rk]))
        assert np_diff < 1e-10, np_diff
        inv_fwd_total += 1
        inv_fwd_pass += 1
        say(f"  [VERIFIED 70-dps std==bip_g8_tits] {r['rule']} | {r['op']} P={r['P']} {r['contr']} {r['variant']} (diff={nf(max(m_diff,c_diff),3)})")

# Also verify fixed-basis ROOT_STOREY[a_act] vs transported ROOT_STOREY[a0] on P=('4','X'), K8inv
def eval_fixed_basis_sto(regime, ord_name, P=('4','X'), op_name='K8inv'):
    pcache = PAIR_CACHE[ord_name][op_name]
    pd = P52[regime][P]
    def rsto(r): return STOREY_MIR_D13[ROOT_STOREY[r]]
    def build_m(ents, nr, nc):
        M = mp.zeros(nr, nc)
        for (i, j, sgn, a_act, b_act, a0, b0, h0, L0_r, R0_r) in ents:
            M[i, j] += sgn * pcache[(a_act, b_act)] * rsto(a_act) * rsto(b_act)
        return M
    Um = [build_m(pd['up'][c], 3, 3) for c in range(3)]
    GU = sum((M * M.H for M in Um), mp.zeros(3, 3))
    return [float(v) for v in herm_eigs_U_mp(GU)['masses']]

sto_std = eval_fixed_basis_sto('std', 'standard')
sto_bip_fixed_basis = eval_fixed_basis_sto('bip_g8_tits', 'bipartite')
sto_transp_bip = [float(v) for v in eval_weighted_mp('bip_g8_tits', 'bipartite', 'K8inv', ('4','X'), intr_lookup['B4_sto_D13_prod_ab'], 'trace', True)['U']['masses']]
sto_transp_std = [float(v) for v in eval_weighted_mp('std', 'standard', 'K8inv', ('4','X'), intr_lookup['B4_sto_D13_prod_ab'], 'trace', True)['U']['masses']]
sto_fixed_match = all(abs(a-b)<1e-12*max(1.0,a) for a,b in zip(sto_std, sto_bip_fixed_basis))
sto_transp_match = all(abs(a-b)<1e-12*max(1.0,a) for a,b in zip(sto_transp_std, sto_transp_bip))
say(f"  [ROOT_STOREY invariance check, P=4X K8inv up] fixed-basis std==bip_g8_tits: {sto_fixed_match} (std={sto_std} vs bip={sto_bip_fixed_basis}) | transported std==bip_g8_tits: {sto_transp_match}")

RESULTS = dict(
    elapsed_s=round(time.time() - T0, 2),
    base_invariance=base_inv_report,
    root_storey_invariance=dict(fixed_basis_match=sto_fixed_match, transported_match=sto_transp_match, sto_std=sto_std, sto_bip_fixed_basis=sto_bip_fixed_basis),
    a0_up_ceiling=a0_ceil,
    part_a_inversion=INV_RESULTS,
    part_a_decoded_logs=DECODED_BEST,
    part_b_forward=FWD_SUMMARY,
    verified_top_forward_invariance=dict(passed=inv_fwd_pass, total=inv_fwd_total),
)

say(f"\nDone in {time.time()-T0:.2f}s.")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2018/out.txt and sims/run2018/results.json.")
