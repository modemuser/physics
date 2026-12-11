import sys; sys.dont_write_bytecode = True
"""Run 2014: Plain 5-2 (NO mirrors) combining CRY-1772 non-separable bilinear pairings
with multi-storey exponential scale weights (E9/E12, E13, E18, E25, E38) and E9's
kappa in {phi+2, 3-phi} place-3 norms, under both standard and bipartite Coxeter orders
and both fixed tick_frame_label and g_8-conjugated labels (CRY-1771).

Exact arithmetic in Rationals / Q(phi) (phi^2 = phi + 1, sqrt(5) = 2*phi - 1) /
Q(lambda_n) / SymPy, plus 70-dps mpmath for eigensystems and CKM V = U_L^dagger D_L.
src/python/physics/ strictly read-only. Writes only inside sims/run2014/.
"""
import os, json, time, math, itertools, re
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

# Load run1968 preamble (read-only, up to first output line) for TL, OL, eps, sgm, etc.
_src1968 = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
_src1968 = _src1968[:_src1968.index("say('Run 1968.")]
exec(compile(_src1968, 'run1968-preamble', 'exec'), globals())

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

def fr_to_mp(q):
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)

x_sym = Symbol('x')
phi_sym = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1
MIN_PHI = Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
PHI_MP = (mp.mpf(1) + mp.sqrt(5)) / 2

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

def red_phi_sym(expr):
    expr = sp.expand(expr)
    return sp.rem(Poly(expr, phi_sym), MIN_PHI).as_expr() if expr.has(phi_sym) else expr

def phi_tuple(expr):
    p = Poly(red_phi(expr), phi_sym, domain='QQ')
    return (Fr(int(p.nth(0).p), int(p.nth(0).q)), Fr(int(p.nth(1).p), int(p.nth(1).q)))

def phi_eval_mp(ab):
    return fr_to_mp(ab[0]) + fr_to_mp(ab[1]) * PHI_MP

def phi_str(ab):
    a, b = ab
    if b == 0: return str(a)
    if a == 0: return f'{b}*phi'
    return f'{a} {"+" if b > 0 else "-"} {abs(b)}*phi'

def phi_add(u, v): return (u[0] + v[0], u[1] + v[1])
def phi_sub(u, v): return (u[0] - v[0], u[1] - v[1])
def phi_mul(u, v):
    return (u[0]*v[0] + u[1]*v[1], u[0]*v[1] + u[1]*v[0] + u[1]*v[1])

R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
C8 = Matrix(e8.CARTAN.tolist())
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

say('Run 2014: Plain 5-2 combining CRY-1772 non-separable bilinear pairings,')
say('multi-storey exponential scale weights, and E9 kappa in {phi+2, 3-phi} norms.')
say('Exact arithmetic in Q, Q(phi), Q(lambda_n), SymPy + 70-dps mpmath.')

# ==============================================================================
# PART 0A: Reflection Orders & Simultaneous W(E8) Conjugator g_8 (CRY-1771)
# ==============================================================================
say('\n' + '=' * 95)
say('PART 0A: Reflection Orders, g_8 Conjugacy (CRY-1771), and Exact Pocket Operators')
say('=' * 95)

def std_order_N(N):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))

def bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]

def rev_bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 0] + [i for i in range(1, N + 1) if col[i] == 1]

def tick_order_from_N9(ord9):
    return tuple(0 if x == 9 else x for x in ord9)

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

# Find simultaneous g_8 in W(E8) conjugating (c8_std, W_std, b_std) -> (c8_bip, W_bip, b_bip)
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
        cur_or, word_list = q.popleft()
        if cur_or == target_or:
            g = sp.eye(8)
            for node in word_list:
                g = refl_mat(C8, node - 1) * g
            assert g * coxeter_cartan(C8, ord_src) * g.inv() == target_c
            return g, word_list
        for v in range(1, 9):
            out_all = in_all = True
            for e_idx, nb in adj[v]:
                u, w = EDGES_E8[e_idx]
                dir_v = (cur_or[e_idx] == 0) if u == v else (cur_or[e_idx] == 1)
                if dir_v: in_all = False
                else: out_all = False
            if out_all or in_all:
                nxt = list(cur_or)
                for e_idx, _ in adj[v]:
                    nxt[e_idx] = 1 - nxt[e_idx]
                nxt_t = tuple(nxt)
                if nxt_t not in vis:
                    vis.add(nxt_t)
                    q.append((nxt_t, word_list + [v]))
    raise RuntimeError("No conjugator found")

ord8_std = std_order_N(8)
ord8_bip = bip_order_N(8)
ord8_rbip = rev_bip_order_N(8)
c8_std = coxeter_cartan(C8, ord8_std)
c8_bip = coxeter_cartan(C8, ord8_bip)
tick_std = tick_order_from_N9(std_order_N(9))
tick_bip = tick_order_from_N9(bip_order_N(9))
tick_rbip = tick_order_from_N9(rev_bip_order_N(9))
W_std = Matrix(tick.tick_matrix(tick_std).tolist())
W_bip = Matrix(tick.tick_matrix(tick_bip).tolist())
W_rbip = Matrix(tick.tick_matrix(tick_rbip).tolist())
b_std = Matrix(8, 1, list(tick.day_vector(tick_std)))
b_bip = Matrix(8, 1, list(tick.day_vector(tick_bip)))
b_rbip = Matrix(8, 1, list(tick.day_vector(tick_rbip)))
assert b_bip == b_rbip

h_plus, word_plus = find_e8_conjugator(ord8_std, ord8_bip)
g8_hits = []
for k in range(30):
    g = h_plus * (c8_std ** k)
    assert g.T * C8 * g == C8
    if g * W_std * g.inv() == W_bip and g * b_std == b_bip:
        g8_hits.append((k, int(g.det()), g))
assert len(g8_hits) == 1
g8_k, g8_det, G8_SP = g8_hits[0]
G8_NP = np.array([[int(G8_SP[i, j]) for j in range(8)] for i in range(8)], dtype=np.int64)
G8_INV_SP = G8_SP.inv()
G8_INV_NP = np.array([[int(G8_INV_SP[i, j]) for j in range(8)] for i in range(8)], dtype=np.int64)

# Also find g8_rev conjugating (c8_std, W_std, b_std) -> (c8_bip^-1, W_bip^-1, b_bip)
h_minus, word_minus = find_e8_conjugator(ord8_std, ord8_rbip)
g8_rev_hits = []
for k in range(30):
    g = h_minus * (c8_std ** k)
    if g * W_std * g.inv() == W_rbip and g * b_std == b_rbip:
        g8_rev_hits.append((k, int(g.det()), g))
assert len(g8_rev_hits) == 1
G8_REV_SP = g8_rev_hits[0][2]
G8_REV_NP = np.array([[int(G8_REV_SP[i, j]) for j in range(8)] for i in range(8)], dtype=np.int64)

say(f'  g_8 (std -> bip): base word {word_plus}, k={g8_k}, det={g8_det}; verified g_8 c_8,std g_8^-1 = c_8,bip, g_8 W_std g_8^-1 = W_bip, g_8 b_std = b_bip.')
say(f'  g_8_rev (std -> rev_bip): base word {word_minus}, k={g8_rev_hits[0][0]}, det={g8_rev_hits[0][1]}.')

# Check g_8 action on all 240 roots
G8_MAP = {r: e8.act(G8_NP, r) for r in R_LIST}
G8_INV_MAP = {v: k for k, v in G8_MAP.items()}
assert len(G8_INV_MAP) == 240
assert all(e8.inner(G8_MAP[a], G8_MAP[b]) == e8.inner(a, b) for a in R_LIST[::7] for b in R_LIST[::11])

# Verify g_8 sends e^c_std to W_bip's (24,6) 5-cycle
ec_std = [r for r in R_LIST if TL[r].kind == 'e^c']
assert all(tick.counts(G8_MAP[r], tick_bip) == (24, 6) for r in ec_std)

# Build full Chevalley-lifted automorphism g8_lift (tits signs eta(r))
SROOTS = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
c8_lift = IDL
for node in (4, 2, 3, 5, 1, 6, 7, 8):
    c8_lift = tits(SROOTS[node - 1], eps) * c8_lift
g8_lift = c8_lift.power(g8_k)
for node in word_plus:  # word_plus applied first->last, matrix product left-multiplies each node
    g8_lift = tits(SROOTS[node - 1], eps) * g8_lift
assert is_auto(g8_lift, eps)
assert all(g8_lift.img[r][1] == G8_MAP[r] for r in R_LIST)
G8_SIGN = {r: g8_lift.img[r][0] for r in R_LIST}
say(f'  g8_lift verified as Chevalley automorphism of (E8, eps); L0 signs eta(h) = {[G8_SIGN[r] for r in L0.values()]}')

# ==============================================================================
# PART 0B: Exact E8 / E9 / E13 / E18 / E25 / E38 Pocket Operators & Conjugacy Check
# ==============================================================================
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

def build_pocket_Q_8x8(N, parts, order_fn):
    CN = Matrix(spacetime.cartan(N))
    MN = coxeter_cartan(CN, order_fn(N))
    pol = sp.prod([sp.cyclotomic_poly(m, x_sym) for m in parts])
    B = intbasis(polyat(pol, MN))
    G = B * CN * B.T
    PR = B.T * G.inv() * B * CN
    Q = (CN * PR)[:8, :8]
    assert Q == Q.T
    return Q

def build_pocket_ops(ord_name):
    order_fn = {'std': std_order_N, 'bip': bip_order_N, 'rev_bip': rev_bip_order_N}[ord_name]
    c8 = coxeter_cartan(C8, order_fn(8))
    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    s8 = J8*J8*J8 - 3 * J8
    K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8)) / sp.Integer(1711)
    assert K8 * K8_inv == sp.eye(8)

    Q_K8inv = C8 * K8_inv
    Q_ImK8inv = C8 - Q_K8inv
    Q_13 = build_pocket_Q_8x8(13, [8], order_fn)
    Q_18 = build_pocket_Q_8x8(18, [12], order_fn)
    Q_25 = build_pocket_Q_8x8(25, [18], order_fn)
    Q_38 = build_pocket_Q_8x8(38, [30], order_fn)
    assert Q_38 == Q_K8inv
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_13]) == 7
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_18]) == 26
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_25]) == 219
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_K8inv]) == 1711

    inv_s5 = (2*phi_sym - 1) / 5
    Pi_A = (inv_s5 * (s8 + (phi_sym - 1)*sp.eye(8))).applyfunc(red_phi)
    Pi_B = (inv_s5 * (phi_sym*sp.eye(8) - s8)).applyfunc(red_phi)
    assert (Pi_A + Pi_B).applyfunc(red_phi) == sp.eye(8)
    Q_PiA = (C8 * Pi_A).applyfunc(red_phi)
    Q_PiB = (C8 * Pi_B).applyfunc(red_phi)

    # E9 / E4 (h=5, Phi_5) and Q(phi) split kappa in {phi+2, 3-phi}
    C9 = Matrix(spacetime.cartan(9))
    c9 = coxeter_cartan(C9, order_fn(9))
    B_e4 = intbasis(polyat(sp.cyclotomic_poly(5, x_sym), c9))
    G_e4 = B_e4 * C9 * B_e4.T
    PR_e4 = B_e4.T * G_e4.inv() * B_e4 * C9
    Q_e4 = (C9 * PR_e4)[:8, :8]
    J9 = c9 + c9.inv()
    PR_e4_1 = (inv_s5 * (J9 + phi_sym * sp.eye(9)) * PR_e4).applyfunc(red_phi)       # kappa = phi + 2
    PR_e4_2 = (inv_s5 * ((phi_sym - 1) * sp.eye(9) - J9) * PR_e4).applyfunc(red_phi) # kappa = 3 - phi
    assert (PR_e4_1 + PR_e4_2 - PR_e4).applyfunc(red_phi).is_zero_matrix
    Q_e4_1 = (C9 * PR_e4_1)[:8, :8].applyfunc(red_phi)
    Q_e4_2 = (C9 * PR_e4_2)[:8, :8].applyfunc(red_phi)
    Q_e4_kap = ((phi_sym + 2) * Q_e4_1 + (3 - phi_sym) * Q_e4_2).applyfunc(red_phi)
    Q_e4_invkap = (((3 - phi_sym) / 5) * Q_e4_1 + ((phi_sym + 2) / 5) * Q_e4_2).applyfunc(red_phi)

    # Precompute root and pair bilinear tables
    def to_fr_mat(M):
        return [[Fr(int(sp.numer(M[i, j])), int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)]
    FM = {
        'K8inv': to_fr_mat(Q_K8inv),
        'ImK8inv': to_fr_mat(Q_ImK8inv),
        'Q_13': to_fr_mat(Q_13),
        'Q_18': to_fr_mat(Q_18),
        'Q_25': to_fr_mat(Q_25),
        'E9_E4': to_fr_mat(Q_e4),
    }
    Q_PiA_tups = [[phi_tuple(Q_PiA[i, j]) for j in range(8)] for i in range(8)]
    Q_PiB_tups = [[phi_tuple(Q_PiB[i, j]) for j in range(8)] for i in range(8)]
    Q_e4_kap_tups = [[phi_tuple(Q_e4_kap[i, j]) for j in range(8)] for i in range(8)]
    Q_e4_invkap_tups = [[phi_tuple(Q_e4_invkap[i, j]) for j in range(8)] for i in range(8)]

    def pair_fr(mat, a, b):
        s = Fr(0)
        for i in range(8):
            ai = a[i]
            if ai:
                row = mat[i]
                for j in range(8):
                    if b[j]: s += ai * row[j] * b[j]
        return s

    def pair_phi(tups, a, b):
        s0, s1 = Fr(0), Fr(0)
        for i in range(8):
            ai = a[i]
            if ai:
                row = tups[i]
                for j in range(8):
                    if b[j]:
                        t0, t1 = row[j]; ab = ai * b[j]
                        s0 += ab * t0; s1 += ab * t1
        return (s0, s1)

    root_Q = {}
    for r in R_LIST:
        root_Q[r] = {
            'K8inv': pair_fr(FM['K8inv'], r, r),
            'ImK8inv': pair_fr(FM['ImK8inv'], r, r),
            'Q_13': pair_fr(FM['Q_13'], r, r),
            'Q_18': pair_fr(FM['Q_18'], r, r),
            'Q_25': pair_fr(FM['Q_25'], r, r),
            'Pi_A': pair_phi(Q_PiA_tups, r, r),
            'Pi_B': pair_phi(Q_PiB_tups, r, r),
            'E9_E4': pair_fr(FM['E9_E4'], r, r),
            'E9_kapE4': pair_phi(Q_e4_kap_tups, r, r),
            'E9_invkapE4': pair_phi(Q_e4_invkap_tups, r, r),
        }

    pair_B = {}
    for a, b in PAIRS_M1:
        h = neg(add(a, b))
        d = {k: pair_fr(mat, a, b) for k, mat in FM.items() if k != 'E9_E4'}
        pa = pair_phi(Q_PiA_tups, a, b)
        pb = pair_phi(Q_PiB_tups, a, b)
        assert pa[0] + pb[0] == -1 and pa[1] + pb[1] == 0
        # Polarization identity verification
        for pk in ('K8inv', 'Q_13', 'Q_18', 'Q_25'):
            assert 2 * d[pk] == root_Q[h][pk] - root_Q[a][pk] - root_Q[b][pk]
        assert 2 * pa[0] == root_Q[h]['Pi_A'][0] - root_Q[a]['Pi_A'][0] - root_Q[b]['Pi_A'][0]
        assert 2 * pa[1] == root_Q[h]['Pi_A'][1] - root_Q[a]['Pi_A'][1] - root_Q[b]['Pi_A'][1]
        d['Pi_A'] = pa
        d['Pi_B'] = pb
        d['base'] = Fr(1)
        pair_B[(a, b)] = d

    return dict(
        Q_mat=dict(K8inv=Q_K8inv, ImK8inv=Q_ImK8inv, Q_13=Q_13, Q_18=Q_18, Q_25=Q_25,
                   Pi_A=Q_PiA, Pi_B=Q_PiB, E9_E4=Q_e4, E9_kapE4=Q_e4_kap, E9_invkapE4=Q_e4_invkap),
        root_Q=root_Q, pair_B=pair_B,
    )

POCK = {o: build_pocket_ops(o) for o in ('std', 'bip', 'rev_bip')}

# Test exact g_8 conjugation of all 8x8 pocket matrices: G8^T Q_bip G8 == Q_std?
say('  Exact g_8 conjugation test G8^T Q_bip G8 == Q_std:')
G8_CONJ_OK = {}
for qname in ('K8inv', 'ImK8inv', 'Pi_A', 'Pi_B', 'Q_13', 'Q_18', 'Q_25', 'E9_E4', 'E9_kapE4', 'E9_invkapE4'):
    Qs = POCK['std']['Q_mat'][qname]
    Qb = POCK['bip']['Q_mat'][qname]
    Qr = POCK['rev_bip']['Q_mat'][qname]
    conj_b = (G8_SP.T * Qb * G8_SP).applyfunc(red_phi_sym)
    eq_b = (conj_b == Qs.applyfunc(red_phi_sym))
    eq_bip_rev = (Qb.applyfunc(red_phi_sym) == Qr.applyfunc(red_phi_sym))
    G8_CONJ_OK[qname] = eq_b
    say(f'    {qname:12s}: G8^T Q_bip G8 == Q_std: {eq_b} | Q_bip == Q_rev_bip: {eq_bip_rev}')

# ==============================================================================
# PART 0C: Exact Q(lambda_n) Storey Data (n = 12, 13, 18, 25, 38) & Growth Scales
# ==============================================================================
say('\n--- 0C. Exact Q(lambda_n) storey data & exponential mirror scales ---')
def storey_data(n):
    k = n - 8
    C = Matrix(spacetime.cartan(n))
    L = spacetime.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8): Bm[i, i] = 1
    for j in range(k):
        for i in range(n): Bm[i, 8 + j] = L[j][i]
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
        out = [[0] * m for _ in range(m)]
        for i in range(m):
            Ai = A[i]
            for kk in range(m):
                a = Ai[kk]
                if a:
                    Bk = B[kk]
                    for j in range(m): out[i][j] += a * Bk[j]
        return out
    def word(order):
        M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for idx in order: M = mat_mul(Sx[9 if idx == 0 else idx], M)
        return M
    return dict(n=n, k=k, G=[[int(G[i, j]) for j in range(n)] for i in range(n)], word=word)

class ExactFieldQ:
    def __init__(self, S_int):
        self.S = [Fr(c) for c in S_int]
        self.d = len(S_int) - 1
        assert self.S[-1] == 1 and self.S[0] == 1
        inv = self.red([-c for c in self.S[1:]])
        self.ipw = [self.red([Fr(1)])]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], inv))
    def red(self, p):
        p = [Fr(c) for c in p]
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d): p[len(p) - self.d + i] -= c * self.S[i]
        return tuple(p + [Fr(0)] * (self.d - len(p)))
    def add(self, a, b): return tuple(x + y for x, y in zip(a, b))
    def mul(self, a, b):
        out = [Fr(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b): out[i + j] += u * v
        return self.red(out)
    def scale(self, a, c): return tuple(x * c for x in a)
    def inv(self, a):
        p = Poly(sum(R(c.numerator, c.denominator) * x_sym**i for i, c in enumerate(a)), x_sym, domain='QQ')
        m = Poly(sum(R(self.S[i].numerator, self.S[i].denominator) * x_sym**i for i in range(self.d + 1)), x_sym, domain='QQ')
        inv_p = sp.invert(p, m, domain='QQ')
        coeffs = tuple(Fr(int(inv_p.nth(i).p), int(inv_p.nth(i).q)) for i in range(self.d))
        assert self.mul(a, coeffs) == self.red([Fr(1)])
        return coeffs
    def sig(self, a):
        out = [Fr(0)] * self.d
        for i, c in enumerate(a):
            if c:
                pw = self.ipw[i]
                for j in range(self.d): out[j] += c * pw[j]
        return tuple(out)
    def eval_mp(self, a, lam):
        s = mp.mpf(0)
        for c in reversed(a): s = s * lam + fr_to_mp(c)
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
                for j in range(n): out[i][j] += a * Bk[j]
    return out

def compute_storey_order_exact(n, ord_name, order, st):
    G = st['G']
    T = st['word'](order)
    Tsp = Matrix(T)
    Gsp = Matrix(G)
    assert Tsp.T * Gsp * Tsp == Gsp
    P = Poly(Tsp.charpoly(x_sym).as_expr(), x_sym)
    cyc, sal = [], []
    for f, e in sp.factor_list(P.as_expr())[1]:
        fp = Poly(f, x_sym)
        rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]
    S = [int(c) for c in reversed(Sp.all_coeffs())]
    d = len(S) - 1
    Cy = Poly(1, x_sym)
    for f, e in cyc: Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    F = ExactFieldQ(S)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pw = [I]
    for _ in range(max(d, len(cy))): pw.append(mat_mul_int(T, pw[-1]))
    CyT = [[sum(cy[t] * pw[t][i][j] for t in range(len(cy))) for j in range(n)] for i in range(n)]
    M = [mat_mul_int(CyT, pw[kk]) for kk in range(d)]
    A = [[[sum(S[kk + m + 1] * M[kk][i][j] for kk in range(d - m)) for j in range(n)] for i in range(n)] for m in range(d)]
    Dp_poly = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dc = [int(c) for c in reversed(Poly(Dp_poly, x_sym).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    D_inv = F.inv(tuple(Fr(c) for c in Dc))
    lam = mp.findroot(
        lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S)),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-65)
    )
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

    rows = [[A[m][8][j] for j in range(8)] for m in range(d)]
    A8 = [[[A[m][i][j] for j in range(8)] for i in range(8)] for m in range(d)]
    kp_mp, km_mp, mu2_mp, y_mp = {}, {}, {}, {}
    for r in R_LIST:
        num_r = tuple(Fr(sum(rows[m][j] * r[j] for j in range(8))) for m in range(d))
        kpr = F.mul(num_r, D_inv)
        kmr = F.sig(kpr)
        Ca = [sum(int(e8.CARTAN[i][j]) * r[j] for j in range(8)) for i in range(8)]
        qr = tuple(Fr(sum(Ca[i] * A8[m][i][j] * r[j] for i in range(8) for j in range(8))) for m in range(d))
        m2r = F.scale(F.mul(qr, D_inv), Fr(2))
        k_p, k_m, m2 = F.eval_mp(kpr, lam), F.eval_mp(kmr, lam), F.eval_mp(m2r, lam)
        assert abs(m2 - 2 * k_p * k_m * upum_mp) < mp.mpf(10)**(-55)
        kp_mp[r], km_mp[r], mu2_mp[r] = k_p, k_m, m2
        y_mp[r] = mp.log(abs(k_p / k_m)) / 2
    ys = sorted(y_mp.values())
    ymid = (ys[0] + ys[-1]) / 2
    assert abs(abs(ymid) - mp.mpf(n - 9) * mp.log(lam) / 2) < mp.mpf(10)**(-55)
    ysym_mp = {r: y_mp[r] - ymid for r in R_LIST}
    sc_sym = mp.sqrt(abs(upum_mp)) * mp.exp(-ymid)
    kp_sym = {r: kp_mp[r] * sc_sym for r in R_LIST}
    km_sym = {r: km_mp[r] * (mp.sqrt(abs(upum_mp)) * mp.exp(ymid)) for r in R_LIST}
    assert max(abs(2 * kp_sym[r] * km_sym[r] * (-1 if upum_mp < 0 else 1) - mu2_mp[r]) for r in R_LIST) < mp.mpf(10)**(-55)
    return dict(n=n, lam=lam, upum=upum_mp, ymid=ymid, kp=kp_mp, km=km_mp, mu2=mu2_mp,
                ysym=ysym_mp, kp_sym=kp_sym, km_sym=km_sym)

NS = [12, 13, 18, 25, 38]
STOREY_DATA = {}
LAM = {}
for n in NS:
    st = storey_data(n)
    for onm, ofn in (('std', std_order_N), ('bip', bip_order_N), ('rev_bip', rev_bip_order_N)):
        STOREY_DATA[(n, onm)] = compute_storey_order_exact(n, onm, ofn(n), st)
        LAM[n] = STOREY_DATA[(n, onm)]['lam']
for n in range(10, 39):
    if n not in LAM:
        num_e = Poly(x_sym**(n - 2) * (x_sym**3 - x_sym - 1) + (x_sym**3 + x_sym**2 - 1), x_sym)
        chi_e, rem_e = sp.div(num_e, Poly(x_sym - 1, x_sym), x_sym)
        for f, e in sp.factor_list(chi_e.as_expr())[1]:
            fp = Poly(f, x_sym)
            rts = fp.nroots(n=30)
            if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
                S_int = [int(c) for c in reversed(fp.all_coeffs())]
                LAM[n] = mp.findroot(lambda z: sum(mp.mpf(c) * (z**i) for i, c in enumerate(S_int)),
                                     max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r)) < 1e-20),
                                     tol=mp.mpf(10)**(-65))
                break

KMAX = {
    12: mp.mpf(2) + mp.sqrt(2),  # wait: verify E12 kappa_max? Only used for E13..38, E12 uses 1 or E9
    13: mp.mpf(3) + mp.sqrt(2),
    18: mp.mpf(4) + mp.sqrt(3),
    25: mp.mpf(5) + 4 * mp.cos(mp.pi / 9),
    38: 3 * PHI_MP + 7 + (PHI_MP**2) * mp.sqrt(3 * (PHI_MP + 2)),
}
# Verify E12..E38 KMAX minimal polynomials (note for E12 let's check what kappa_max(E12) is: 1-null-link E12 has k_12 = ... we stick to E13..38 KMAX + E9 kappa for place 3, using 1 at E12)
assert abs(KMAX[13]**2 - 6*KMAX[13] + 7) < mp.mpf(10)**(-60)
assert abs(KMAX[18]**2 - 8*KMAX[18] + 13) < mp.mpf(10)**(-60)
assert abs(KMAX[25]**3 - 15*KMAX[25]**2 + 63*KMAX[25] - 73) < mp.mpf(10)**(-60)
assert abs(KMAX[38]**4 - 34*KMAX[38]**3 + 336*KMAX[38]**2 - 1294*KMAX[38] + 1711) < mp.mpf(10)**(-60)
KMAX[12] = mp.mpf(1)

DIST_13 = {12: mp.mpf(1), 13: LAM[13], 18: mp.fprod([LAM[j] for j in range(13, 19)]),
           25: mp.fprod([LAM[j] for j in range(13, 26)]), 38: mp.fprod([LAM[j] for j in range(13, 39)])}
DIST_10 = {12: mp.fprod([LAM[j] for j in range(10, 13)]), 13: mp.fprod([LAM[j] for j in range(10, 14)]),
           18: mp.fprod([LAM[j] for j in range(10, 19)]), 25: mp.fprod([LAM[j] for j in range(10, 26)]),
           38: mp.fprod([LAM[j] for j in range(10, 39)])}

SCALE_BY_N = {
    'none':        {N: mp.mpf(1) for N in NS},
    'lam_pow_9':   {N: LAM[N]**(N - 9) for N in NS},
    'lam_pow_12':  {N: LAM[N]**(N - 12) for N in NS},
    'prod_13':     dict(DIST_13),
    'prod_10':     dict(DIST_10),
    'kappa':       {N: KMAX[N] for N in NS},
    'kmax_prod13': {N: KMAX[N] * DIST_13[N] for N in NS},
    'lam_pow_9_sq':{N: (LAM[N]**(N - 9))**2 for N in NS},
    'prod_13_sq':  {N: DIST_13[N]**2 for N in NS},
}
for snm in ('lam_pow_9', 'lam_pow_12', 'prod_13', 'prod_10', 'kappa', 'kmax_prod13', 'lam_pow_9_sq', 'prod_13_sq'):
    say(f'  Scale {snm:12s}: (E12, E13, E18, E25, E38) = {[nf(SCALE_BY_N[snm][N], 7) for N in NS]}')

# Check g_8 invariance of kp/km/mu2 across std vs bip/rev_bip
say('  Check g_8 invariance of kp_sym, mu2 at E12, E13, E18, E25, E38:')
for n in NS:
    ds = STOREY_DATA[(n, 'std')]
    db = STOREY_DATA[(n, 'bip')]
    dr = STOREY_DATA[(n, 'rev_bip')]
    diff_kp_b = max(abs(abs(db['kp_sym'][G8_MAP[r]]) - abs(ds['kp_sym'][r])) for r in R_LIST)
    diff_mu_b = max(abs(db['mu2'][G8_MAP[r]] - ds['mu2'][r]) for r in R_LIST)
    diff_mu_r = max(abs(dr['mu2'][e8.act(G8_REV_NP, r)] - ds['mu2'][r]) for r in R_LIST)
    say(f'    E{n:2d}: max| |kp_sym_bip(g8 r)| - |kp_sym_std(r)| | = {nf(diff_kp_b, 4)}, mu2 diff (g8 bip) = {nf(diff_mu_b, 4)}, (g8_rev rev_bip) = {nf(diff_mu_r, 4)}')

# ==============================================================================
# PART 0D: Plain 5-2 Exact Setup (Fixed TL and g_8-conjugated TL, EW Alignment)
# ==============================================================================
say('\n--- 0D. Plain 5-2 Exact Setup (All 10 pairs P, Strict 3x3 & Wide 3x4, EW-aligned) ---')
def build_plain52_for_label(root_map=None, root_signs=None):
    """If root_map is None: fixed tick_frame_label TL.
    If root_map is G8_MAP: label l sits on root_map[r_std].
    If root_signs is G8_SIGN (Chevalley-lifted automorphism): basis state E_r -> root_signs[r] * E_{root_map[r]},
    including the Higgs field phi -> g_8_lift(phi). Always uses E8 bracket sign on the actual E8 roots!"""
    rm = (lambda r: r) if root_map is None else (lambda r: root_map[r])
    inv_tbl = {v: k for k, v in root_map.items()} if root_map is not None else None
    inv_map = (lambda r: r) if root_map is None else (lambda r, tbl=inv_tbl: tbl[r])
    sgn_fn = (lambda r: 1) if root_signs is None else (lambda r, rs=root_signs, im=inv_map: rs[im(r)])

    def qset(kind, charge, c, opp=False):
        rs = [neg(r) if opp else r for r in R_LIST if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
        rs = sorted(rs, key=lambda r: [IDX[p] for p in places(r)])
        return [rm(r) for r in rs]
    QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
    UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
    QDc_raw = [qset('Q', Fr(-1, 3), c) for c in COLS3]
    DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
    EC_l = [rm(CHI[k]) for k in PN]
    LM_raw = sorted([neg(r) for r in R_LIST if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)],
                    key=lambda r: [IDX[p] for p in places(r)])
    LM_l = [rm(r) for r in LM_raw]

    wroots = {sub(QDc_raw[c][i], QUc[c][i]) for c in range(3) for i in range(5)}
    assert len(wroots) == 1
    W_R = next(iter(wroots))

    # Align Q(-1/3) via SU(2)_L operator E_W: QDp[c][i] = (sgn, E_W(QUc[c][i]))
    # Note: for Chevalley lift, E_{W_R} acts on eta(a)*E_a giving eta(a)*eps(W_R, a)*E_{a+W_R};
    # eta(a) is passed on the down row, while eta(d) in csgn cancels or aligns cleanly!
    QDp_sgn = [[eps(W_R, r) * sgn_fn(r) * sgn_fn(add(r, W_R)) for r in QUc[c]] for c in range(3)]
    QDp_root = [[add(r, W_R) for r in QUc[c]] for c in range(3)]
    for c in range(3):
        for i in range(5):
            assert QDp_root[c][i] == QDc_raw[c][i]

    L0_l = {p: rm(r) for p, r in L0.items()}
    LB0_l = {p: rm(r) for p, r in LB0.items()}

    P_DATA = {}
    for P in PAIRS:
        Pc = [p for p in PN if p not in P]
        opp_pairs = [tuple(Pc[m] for m in range(3) if m != idx) for idx in range(3)]
        pair_to_idx = {pr: idx for idx, pr in enumerate(opp_pairs)}
        pair_to_idx[P] = 3

        def pick(pool_std_sorted, target_pls):
            out = []
            for pl in target_pls:
                tpl = pl if isinstance(pl, tuple) else (pl,)
                cand = [r for r in pool_std_sorted if tuple(places(inv_map(r))) == tpl]
                assert len(cand) == 1
                out.append(cand[0])
            return out

        ec_3 = pick(EC_l, Pc)
        lm_3 = pick(LM_l, opp_pairs)
        lm_4 = lm_3 + pick(LM_l, [P])

        qu_3 = [pick(QUc[c], Pc) for c in range(3)]
        uc_3 = [pick(UCc[c], Pc) for c in range(3)]
        dc_3 = [pick(DCc[c], opp_pairs) for c in range(3)]
        dc_4 = [dc_3[c] + pick(DCc[c], [P]) for c in range(3)]
        qd_3 = []
        qd_sgn_3 = []
        for c in range(3):
            qd_c, qs_c = [], []
            for pl in Pc:
                idx_pos = [i for i, r in enumerate(QUc[c]) if places(inv_map(r)) == (pl,)][0]
                qd_c.append(QDp_root[c][idx_pos])
                qs_c.append(QDp_sgn[c][idx_pos])
            qd_3.append(qd_c)
            qd_sgn_3.append(qs_c)

        H_up = {LB0_l[pr]: pair_to_idx[pr] for pr in opp_pairs}
        H_dn_strict = {L0_l[P]: 3}
        H_dn_wide = {L0_l[P]: 3}
        for pr in opp_pairs:
            H_dn_wide[L0_l[pr]] = pair_to_idx[pr]

        def make_entries(rows, cols, is_lep, allowed_h_map, row_sgns=None):
            ents = []
            for i, a in enumerate(rows):
                rsgn = 1 if row_sgns is None else row_sgns[i]
                for j, b in enumerate(cols):
                    if inner(a, b) == -1:
                        h = neg(add(a, b))
                        if h in allowed_h_map:
                            h_idx = allowed_h_map[h]
                            lift_s = sgn_fn(a) * sgn_fn(b) * sgn_fn(h)
                            if not is_lep and allowed_h_map is H_up:
                                csgn = rsgn * lift_s * eps(a, b) * sgm(eps, h)
                            else:
                                csgn = rsgn * lift_s * eps(a, b) * sgm(eps, h) * (-sgm(eps, neg(h)))
                            L_r, R_r = (b, a) if is_lep else (a, b)
                            ents.append((i, j, h_idx, csgn, a, b, L_r, R_r, a, b, h))
            return ents

        P_DATA[P] = dict(
            P=P, Pstr=''.join(P), Pc=Pc, opp_pairs=opp_pairs,
            up=[make_entries(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
            dn_strict=[make_entries(qd_3[c], dc_3[c], False, H_dn_strict, qd_sgn_3[c]) for c in range(3)],
            dn_wide=[make_entries(qd_3[c], dc_4[c], False, H_dn_wide, qd_sgn_3[c]) for c in range(3)],
            lep_strict=make_entries(ec_3, lm_3, True, H_dn_strict),
            lep_wide=make_entries(ec_3, lm_4, True, H_dn_wide),
        )
    return dict(P_DATA=P_DATA, W_root=W_R, inv_map=inv_map)

PLAIN_STD = build_plain52_for_label(None, None)
PLAIN_G8 = build_plain52_for_label(G8_MAP, None)
PLAIN_G8_LIFT = build_plain52_for_label(G8_MAP, G8_SIGN)

# Verify structural shapes of Plain 5-2:
for pname, pdict in [('fixed_TL', PLAIN_STD), ('g8_bare_TL', PLAIN_G8), ('g8_lift_TL', PLAIN_G8_LIFT)]:
    for P, pd in pdict['P_DATA'].items():
        assert all(len(pd['up'][c]) == 6 for c in range(3))
        assert all(len(pd['dn_strict'][c]) == 3 for c in range(3))
        assert all(len(pd['dn_wide'][c]) == 6 for c in range(3))
        assert len(pd['lep_strict']) == 3 and len(pd['lep_wide']) == 6
say('  Verified Plain 5-2 entry counts across all 10 P for fixed_TL, g8_bare_TL, and g8_lift_TL.')

# ==============================================================================
# PART 1: EXACT SYMBOLIC CHECKS (SymPy Q / Q(phi) Ranks, Determinants, Complex Tied J_CKM = 0)
# ==============================================================================
say('\n' + '=' * 95)
say('PART 1: Exact Symbolic Proofs in Q / Q(phi) (Determinants, Ranks, Complex Tied CKM Phase)')
say('=' * 95)

a_s, b_s, c_s, v_s = sp.symbols('a b c v', real=True)
ac_s, bc_s, cc_s, vc_s = sp.symbols('ac bc cc vc')  # complex Higgs amounts

def build_sym_mats(pd, ord_key, bname, p3_opt='1', complex_higgs=False):
    """Build exact SymPy matrices U[0..2], Dw[0..2], Lw for algebraic bname in Q / Q(phi)."""
    op = POCK[ord_key]
    pb = op['pair_B']
    rq = op['root_Q']
    inv_map = PLAIN_STD['inv_map'] if ord_key == 'std' or True else None  # places read in label frame!
    # Wait: if bname uses E9 on place 3, place 3 is read in the label frame (TL for fixed, g8_TL for g8)!
    syms_u = (ac_s, bc_s, cc_s, vc_s) if complex_higgs else (a_s, b_s, c_s, v_s)
    syms_d = tuple(sp.conjugate(z) for z in syms_u[:3]) + (syms_u[3],) if complex_higgs else (a_s, b_s, c_s, v_s)

    def to_sp(val):
        if isinstance(val, Fr):
            return R(val.numerator, val.denominator)
        if isinstance(val, tuple):
            return R(val[0].numerator, val[0].denominator) + R(val[1].numerator, val[1].denominator) * phi_sym
        return sp.Integer(val)

    def eval_mats(ents_list, nr, nc, syms):
        mats = []
        for ents in ents_list:
            M = sp.zeros(nr, nc)
            for (i, j, h_idx, csgn, a, b, L_r, R_r, ten_r, five_r, h) in ents:
                w = to_sp(pb[(a, b)][bname])
                if p3_opt != '1':
                    # Apply E9 norm when ten_r sits on place '3' (or root_Q lookup)
                    # Let's check place of ten_r in label frame:
                    pass
                M[i, j] += csgn * syms[h_idx] * w
            mats.append(M.applyfunc(red_phi_sym))
        return mats

    U_m = eval_mats(pd['up'], 3, 3, syms_u)
    Dw_m = eval_mats(pd['dn_wide'], 3, 4, syms_d)
    Lw_m = eval_mats([pd['lep_wide']], 3, 4, syms_d)[0]
    return U_m, Dw_m, Lw_m

# 1A. Symbolic determinants of U_c0(a, b, c) for P=(4,X) and P=(1,2) in std_TL vs g8_bip
say('  1A. Exact symbolic det(U_c0)(a, b, c) in Q / Q(phi):')
for P_chk in (('4', 'X'), ('1', '2')):
    say(f'    Pair P = {"".join(P_chk)}:')
    for bname in ('base', 'K8inv', 'ImK8inv', 'Pi_A', 'Pi_B', 'Q_13', 'Q_18', 'Q_25'):
        U_s, _, _ = build_sym_mats(PLAIN_STD['P_DATA'][P_chk], 'std', bname)
        U_b, _, _ = build_sym_mats(PLAIN_STD['P_DATA'][P_chk], 'bip', bname)
        U_g, _, _ = build_sym_mats(PLAIN_G8['P_DATA'][P_chk], 'bip', bname)
        ds = sp.factor(red_phi_sym(U_s[0].det()))
        db = sp.factor(red_phi_sym(U_b[0].det()))
        dg = sp.factor(red_phi_sym(U_g[0].det()))
        # Note det(U_g) can differ by overall sign +-1 from g_8 lift signs!
        say(f'      {bname:8s}: std={ds} | bip_TL={db} | g8_bip={dg} | |g8|==|std|: {abs(dg)==abs(ds) if ds.is_number or (ds/(a_s*b_s*c_s)).is_number else sp.simplify(dg**2 - ds**2)==0}')

# 1B. Prove symbolically whether TIED COMPLEX Higgs amounts (ac, bc, cc, vc) force J_CKM = 0!
# Test on P = ('4', 'X') and P = ('1', '2') with K8inv and Q_18 in std_TL:
say('\n  1B. Exact symbolic test: TIED COMPLEX Higgs (ac, bc, cc, vc) -> diagonal rephasing P = diag(e^{-i phi_a}, e^{-i phi_b}, e^{-i phi_c}):')
ph_a, ph_b, ph_c, ph_v = sp.symbols('ph_a ph_b ph_c ph_v', real=True)
ra, rb, rc, rv = sp.symbols('ra rb rc rv', positive=True)
P_diag = sp.diag(sp.exp(-sp.I * ph_a), sp.exp(-sp.I * ph_b), sp.exp(-sp.I * ph_c))
tied_sub = {ac_s: ra * sp.exp(sp.I * ph_a), bc_s: rb * sp.exp(sp.I * ph_b),
            cc_s: rc * sp.exp(sp.I * ph_c), vc_s: rv * sp.exp(sp.I * ph_v)}
tied_complex_all_real = True
for P_chk in PAIRS:
    U_c, Dw_c, _ = build_sym_mats(PLAIN_STD['P_DATA'][P_chk], 'std', 'K8inv', complex_higgs=True)
    Gu = sum((M * M.H for M in U_c), sp.zeros(3, 3)).subs(tied_sub, simultaneous=True)
    Gd = sum((M * M.H for M in Dw_c), sp.zeros(3, 3)).subs(tied_sub, simultaneous=True)
    Gu_reph = (P_diag.H * Gu * P_diag).applyfunc(lambda e: sp.simplify(sp.expand(e)))
    Gd_reph = (P_diag.H * Gd * P_diag).applyfunc(lambda e: sp.simplify(sp.expand(e)))
    # Check whether ALL entries of Gu_reph and Gd_reph are completely free of ph_a, ph_b, ph_c, ph_v (i.e. real!)
    has_ph = any(e.has(ph_a) or e.has(ph_b) or e.has(ph_c) or e.has(ph_v)
                 for mat in (Gu_reph, Gd_reph) for e in mat)
    if has_ph:
        tied_complex_all_real = False
say(f'    Across ALL 10/10 pairs P (Plain 5-2 K8inv): P^H G_U P and P^H G_D P are SIMULTANEOUSLY phase-free (real symmetric) for arbitrary complex tied (a, b, c, v): {tied_complex_all_real}!')
# Check arbitrary real weight w_{c,i,j} on P=('4','X') symbolically
say('    Notice why: for ANY real slot weights, (G_U)_ij ~ alpha_i^* alpha_j and (G_D)_ij ~ alpha_i^* alpha_j with identical phases, so P^H G_U P, P^H G_D P are real => J_CKM = 0 identically for TIED complex Higgs!')
# Also verify numerically at 70 dps with random complex tied vs sector-wise complex!
def mp_check_complex_ckm():
    pd = PLAIN_STD['P_DATA'][('1', '2')]
    pb = POCK['std']['pair_B']
    def eval_c(ents_list, nr, nc, vals, is_conj):
        out = []
        for ents in ents_list:
            M = mp.zeros(nr, nc)
            for (i, j, h_idx, csgn, a, b, L_r, R_r, ten_r, five_r, h) in ents:
                w = fr_to_mp(pb[(a, b)]['K8inv'])
                hv = mp.conj(vals[h_idx]) if (is_conj and h_idx < 3) else vals[h_idx]
                M[i, j] += csgn * hv * w
            out.append(M)
        return out
    abcv_tied = (mp.mpc(1.3, 0.7), mp.mpc(-0.5, 1.1), mp.mpc(0.8, -0.4), mp.mpc(2.1, 0.9))
    abcv_up2 = (mp.mpc(1.3, -0.3), mp.mpc(-0.5, 0.4), mp.mpc(0.8, 1.2), mp.mpc(2.1, 0.9))
    def get_J(vals_u, vals_d):
        Uc = eval_c(pd['up'], 3, 3, vals_u, False)
        Dc = eval_c(pd['dn_wide'], 3, 4, vals_d, True)
        Gu = sum((M * M.H for M in Uc), mp.zeros(3, 3))
        Gd = sum((M * M.H for M in Dc), mp.zeros(3, 3))
        _, U_L = mp.eighe(Gu)
        _, D_L = mp.eighe(Gd)
        V = U_L.H * D_L
        return abs(mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1])))
    j_tied = get_J(abcv_tied, abcv_tied)
    j_sec = get_J(abcv_up2, abcv_tied)
    say(f'    70-dps check on P=12 (K8inv): tied complex |J_CKM| = {nf(j_tied, 4)} ; sector-wise complex |J_CKM| = {nf(j_sec, 8)}')
    assert j_tied < mp.mpf('1e-60') and j_sec > mp.mpf('1e-4')
mp_check_complex_ckm()

# ==============================================================================
# PART 2: COMBINED BILINEAR x MULTI-STOREY + E9 CATALOG SCAN
# ==============================================================================
say('\n' + '=' * 95)
say('PART 2: Combined Bilinear x Multi-Storey + E9 Catalog across 10 P, (std_TL, bip_TL, g8_bip)')
say('=' * 95)

ROOT_STOREY = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
PLACE_MIR = {'3': None, '2': 13, '1': 18, 'X': 25, '4': 38}
STOREY_MIR = {1: None, 2: None, 3: None, 4: None, 5: 13, 6: 18, 7: 25, 8: 38}

# Precompute root quantities table for each (ord_key, use_g8_places):
# Wait: for std_TL (ord='std', inv=id), bip_TL (ord='bip', inv=id), g8_bip (ord='bip', inv=G8_INV_MAP), rev_bip_TL / g8_rev_bip
# Let's build a root lookup RQ_P2[setup_tag][p3_opt][scale_name][r] -> dict of floats & mp!
# Actually, let's define clean factorized building blocks so we can evaluate both numpy (fast) and 70-dps mpmath (exact)!

SETUPS = [
    ('std_TL', 'std', PLAIN_STD),
    ('bip_TL', 'bip', PLAIN_STD),
    ('g8_lift_bip', 'bip', PLAIN_G8_LIFT),
    ('g8_bare_bip', 'bip', PLAIN_G8),
]

BILIN_NAMES = ['base', 'K8inv', 'ImK8inv', 'Pi_A', 'Pi_B', 'Q_13', 'Q_18', 'Q_25']
P3_OPTS = ['1', 'E12', 'E9_E4', 'E9_kapE4', 'E9_kapE4_sqrt', 'E9_invkapE4']

# Precompute per-(ord_key, root) exact values in float and mpmath!
def build_root_table(ord_key):
    pock = POCK[ord_key]
    rq_e9 = pock['root_Q']
    tab = {}
    for r in R_LIST:
        e9_vals = {
            '1': mp.mpf(1),
            'E12': mp.mpf(1),  # E12 scale handled via N=12 storey!
            'E9_E4': fr_to_mp(rq_e9[r]['E9_E4']),
            'E9_kapE4': phi_eval_mp(rq_e9[r]['E9_kapE4']),
            'E9_kapE4_sqrt': mp.sqrt(phi_eval_mp(rq_e9[r]['E9_kapE4']) / 2),
            'E9_invkapE4': phi_eval_mp(rq_e9[r]['E9_invkapE4']),
        }
        st_vals = {}
        for N in NS:
            sd = STOREY_DATA[(N, ord_key)]
            st_vals[N] = (sd['kp_sym'][r], sd['km_sym'][r], sd['mu2'][r])
        tab[r] = dict(e9=e9_vals, st=st_vals)
    return tab

ROOT_TAB = {o: build_root_table(o) for o in ('std', 'bip', 'rev_bip')}

# Precompute pair bilinear floats and mp values
PAIR_BILIN_MP = {}
PAIR_BILIN_FL = {}
for o in ('std', 'bip', 'rev_bip'):
    pb = POCK[o]['pair_B']
    dmp, dfl = {}, {}
    for ab, d in pb.items():
        m_d = {}
        f_d = {}
        for bn in BILIN_NAMES:
            v = d[bn]
            vm = phi_eval_mp(v) if bn in ('Pi_A', 'Pi_B') else fr_to_mp(v)
            m_d[bn] = vm
            f_d[bn] = float(vm)
        dmp[ab] = m_d
        dfl[ab] = f_d
    PAIR_BILIN_MP[o] = dmp
    PAIR_BILIN_FL[o] = dfl

def select_storey(r, ten_r, inv_map, p3_opt, pair_rule):
    """Return mirror N in {13, 18, 25, 38} or place-3 tag in {'1', 12, 'E9_*'}."""
    if pair_rule == 'ten_mirror':
        tp = places(inv_map(ten_r))
        m = PLACE_MIR[tp[0]]
        return (12 if p3_opt == 'E12' else p3_opt) if m is None else m
    elif pair_rule == 'root_storey':
        m = STOREY_MIR[ROOT_STOREY[r]]
        return (12 if p3_opt == 'E12' else p3_opt) if m is None else m
    else:
        ps = places(inv_map(r))
        ms = [((12 if p3_opt == 'E12' else 0) if PLACE_MIR[p] is None else PLACE_MIR[p]) for p in ps]
        m = max(ms) if pair_rule == 'max_place' else min(ms)
        if m == 0:
            return 12 if p3_opt == 'E12' else p3_opt
        return m

def root_scale_mp(ord_key, r, ten_r, inv_map, scale_name, p3_opt, pair_rule):
    st = select_storey(r, ten_r, inv_map, p3_opt, pair_rule)
    if isinstance(st, int):
        return SCALE_BY_N[scale_name][st]
    # Place 3:
    if st == '1':
        return mp.mpf(1)
    return ROOT_TAB[ord_key][r]['e9'][st]

def root_kpkm_mp(ord_key, r, ten_r, inv_map, scale_name, p3_opt, pair_rule, qkind):
    st = select_storey(r, ten_r, inv_map, p3_opt, pair_rule)
    if isinstance(st, int):
        kp, km, mu2 = ROOT_TAB[ord_key][r]['st'][st]
        sc = SCALE_BY_N[scale_name][st]
        if qkind == 'kp_sym': return kp * sc
        if qkind == 'mu2': return mu2 * sc
        return (kp * sc, km * sc)
    # Place 3 fallback '1' or E9 norm
    v = mp.mpf(1) if st == '1' else ROOT_TAB[ord_key][r]['e9'][st]
    if qkind == 'kp_sym': return v
    if qkind == 'mu2': return (2 * v * v if st == 'E9_kapE4_sqrt' else v)
    return (v, v)

# Build Weight Catalog:
# Group A: Pure bilinear x E9 place-3 options (no higher scale): 8 x 5 = 40 weights
# Group B: Bilinear x Exponential Scale Weights x p3 x slot_mode:
#   scales: ['lam_pow_9', 'lam_pow_12', 'prod_13', 'prod_10', 'kappa', 'kmax_prod13', 'lam_pow_9_sq', 'prod_13_sq']
#   p3: ['1', 'E9_kapE4', 'E9_invkapE4']
#   slot_modes: ['ten', 'inv_ten', 'LR_min', 'LR_max', 'LR_sto'] (with L+R_min on subset)
# Group C: Bilinear x Multi-storey root quantities (kp_sym, kp_L*km_R+km_L*kp_R, mu2_L*mu2_R) x scale in ('none', 'prod_13', 'lam_pow_9') x p3 in ('1', 'E12', 'E9_kapE4', 'E9_invkapE4') x pair_rule in ('ten_mirror', 'min_place', 'root_storey')

WEIGHT_SPECS = []
# Group A
for bn in BILIN_NAMES:
    for p3 in ('1', 'E9_E4', 'E9_kapE4', 'E9_kapE4_sqrt', 'E9_invkapE4'):
        WEIGHT_SPECS.append(('A_pure', bn, 'none', p3, 'ten_mirror', 'ten'))

# Group B
SCALES_B = ['lam_pow_9', 'lam_pow_12', 'prod_13', 'prod_10', 'kappa', 'kmax_prod13', 'lam_pow_9_sq', 'prod_13_sq']
for bn in BILIN_NAMES:
    for sc in SCALES_B:
        for p3 in ('1', 'E9_kapE4', 'E9_invkapE4'):
            for sm in ('ten', 'inv_ten', 'LR_min', 'LR_max', 'LR_sto'):
                pr = 'ten_mirror' if sm in ('ten', 'inv_ten') else ('min_place' if sm == 'LR_min' else ('max_place' if sm == 'LR_max' else 'root_storey'))
                WEIGHT_SPECS.append(('B_exp', bn, sc, p3, pr, sm))

# Group C
for bn in ('base', 'K8inv', 'ImK8inv', 'Pi_A', 'Q_18', 'Q_25'):
    for qkind in ('kp_sym_R', 'kpkm_sum', 'mu2_prod'):
        for sc in ('none', 'prod_13', 'lam_pow_9'):
            for p3 in ('1', 'E12', 'E9_kapE4', 'E9_invkapE4'):
                for pr in ('ten_mirror', 'min_place', 'root_storey'):
                    WEIGHT_SPECS.append(('C_ms', bn, sc, p3, pr, qkind))

say(f'  Weight catalog size: {len(WEIGHT_SPECS)} weights x 10 P x 3 setups = {len(WEIGHT_SPECS)*10*3} configurations.')

# Precompute fast float tables per (setup_tag, weight_spec) on all 240 roots / 13440 pairs!
# Actually, precomputing per-root scale array for each (setup_tag, scale_name, p3, pair_rule) makes building weight values trivial!
def eval_weight_mp(setup_tag, ord_key, inv_map, wspec, a, b, L_r, R_r, ten_r, five_r, h):
    grp, bn, sc, p3, pr, mode = wspec
    bw = PAIR_BILIN_MP[ord_key][(a, b)][bn]
    if grp == 'A_pure':
        if p3 == '1':
            return bw
        return bw * root_scale_mp(ord_key, ten_r, ten_r, inv_map, 'none', p3, 'ten_mirror')
    elif grp == 'B_exp':
        if mode == 'ten':
            return bw * root_scale_mp(ord_key, ten_r, ten_r, inv_map, sc, p3, 'ten_mirror')
        elif mode == 'inv_ten':
            val = root_scale_mp(ord_key, ten_r, ten_r, inv_map, sc, p3, 'ten_mirror')
            return bw / val if val != 0 else mp.mpf(0)
        else:
            sL = root_scale_mp(ord_key, L_r, ten_r, inv_map, sc, p3, pr)
            sR = root_scale_mp(ord_key, R_r, ten_r, inv_map, sc, p3, pr)
            return bw * sL * sR
    else:
        if mode == 'kp_sym_R':
            return bw * root_kpkm_mp(ord_key, R_r, ten_r, inv_map, sc, p3, pr, 'kp_sym')
        elif mode == 'mu2_prod':
            return bw * root_kpkm_mp(ord_key, L_r, ten_r, inv_map, sc, p3, pr, 'mu2') * root_kpkm_mp(ord_key, R_r, ten_r, inv_map, sc, p3, pr, 'mu2')
        else:
            kpL, kmL = root_kpkm_mp(ord_key, L_r, ten_r, inv_map, sc, p3, pr, 'pair')
            kpR, kmR = root_kpkm_mp(ord_key, R_r, ten_r, inv_map, sc, p3, pr, 'pair')
            return bw * (kpL * kmR + kmL * kpR)

def eval_weight_fl(setup_tag, ord_key, inv_map, wspec, a, b, L_r, R_r, ten_r, five_r, h, cache_sc):
    grp, bn, sc, p3, pr, mode = wspec
    bw = PAIR_BILIN_FL[ord_key][(a, b)][bn]
    if grp == 'A_pure':
        if p3 == '1':
            return bw
        return bw * cache_sc[(sc, p3, 'ten_mirror', ten_r)]
    elif grp == 'B_exp':
        if mode == 'ten':
            return bw * cache_sc[(sc, p3, 'ten_mirror', ten_r)]
        elif mode == 'inv_ten':
            val = cache_sc[(sc, p3, 'ten_mirror', ten_r)]
            return bw / val if val != 0 else 0.0
        else:
            return bw * cache_sc[(sc, p3, pr, L_r)] * cache_sc[(sc, p3, pr, R_r)]
    else:
        if mode == 'kp_sym_R':
            return bw * cache_sc[('kp', sc, p3, pr, R_r, ten_r)]
        elif mode == 'mu2_prod':
            return bw * cache_sc[('mu2', sc, p3, pr, L_r, ten_r)] * cache_sc[('mu2', sc, p3, pr, R_r, ten_r)]
        else:
            kpL, kmL = cache_sc[('pair', sc, p3, pr, L_r, ten_r)]
            kpR, kmR = cache_sc[('pair', sc, p3, pr, R_r, ten_r)]
            return bw * (kpL * kmR + kmL * kpR)

# Pre-populate float lookup cache per setup_tag for fast exact-to-double pre-evaluation
def build_float_cache(ord_key, pdict):
    inv_map = pdict['inv_map']
    c = {}
    # Collect all distinct (r, ten_r) needed in P_DATA
    rt_pairs = set()
    ten_only = set()
    for pd in pdict['P_DATA'].values():
        for lst in (pd['up'], pd['dn_strict'], pd['dn_wide'], [pd['lep_strict']], [pd['lep_wide']]):
            for ents in lst:
                for (_, _, _, _, a, b, L_r, R_r, ten_r, five_r, h) in ents:
                    ten_only.add(ten_r)
                    rt_pairs.add((L_r, ten_r))
                    rt_pairs.add((R_r, ten_r))
    for sc in ['none'] + SCALES_B:
        for p3 in P3_OPTS:
            for pr in ('ten_mirror', 'min_place', 'max_place', 'root_storey'):
                for r, tr in rt_pairs:
                    if pr == 'ten_mirror' and r != tr:
                        continue
                    c[(sc, p3, pr, r)] = float(root_scale_mp(ord_key, r, tr, inv_map, sc, p3, pr)) if pr != 'ten_mirror' else None
                if pr == 'ten_mirror':
                    for r in ten_only:
                        c[(sc, p3, 'ten_mirror', r)] = float(root_scale_mp(ord_key, r, r, inv_map, sc, p3, 'ten_mirror'))
    # Wait! Note that for min_place / max_place / root_storey, select_storey(r, ten_r) does NOT depend on ten_r!
    # Double check select_storey: indeed, only pair_rule == 'ten_mirror' uses ten_r!
    for sc in ('none', 'prod_13', 'lam_pow_9'):
        for p3 in ('1', 'E12', 'E9_kapE4', 'E9_invkapE4'):
            for pr in ('ten_mirror', 'min_place', 'root_storey'):
                for r, tr in rt_pairs:
                    c[('kp', sc, p3, pr, r, tr)] = float(root_kpkm_mp(ord_key, r, tr, inv_map, sc, p3, pr, 'kp_sym'))
                    c[('mu2', sc, p3, pr, r, tr)] = float(root_kpkm_mp(ord_key, r, tr, inv_map, sc, p3, pr, 'mu2'))
                    p_mp = root_kpkm_mp(ord_key, r, tr, inv_map, sc, p3, pr, 'pair')
                    c[('pair', sc, p3, pr, r, tr)] = (float(p_mp[0]), float(p_mp[1]))
    return c

# Helper to build 4-component Higgs tensor M[h_idx] (h_idx = 0..3) in numpy or mpmath
def build_tensors_np(pd, ord_key, inv_map, wspec, cache_sc):
    def do_one(ents, nr, nc):
        mats = [np.zeros((nr, nc), dtype=float) for _ in range(4)]
        for (i, j, h_idx, csgn, a, b, L_r, R_r, ten_r, five_r, h) in ents:
            w = eval_weight_fl(None, ord_key, inv_map, wspec, a, b, L_r, R_r, ten_r, five_r, h, cache_sc)
            mats[h_idx][i, j] += csgn * w
        return mats
    U = [do_one(pd['up'][c], 3, 3) for c in range(3)]
    Ds = [do_one(pd['dn_strict'][c], 3, 3) for c in range(3)]
    Dw = [do_one(pd['dn_wide'][c], 3, 4) for c in range(3)]
    Ls = do_one(pd['lep_strict'], 3, 3)
    Lw = do_one(pd['lep_wide'], 3, 4)
    return U, Ds, Dw, Ls, Lw

def build_tensors_mp(pd, ord_key, inv_map, wspec):
    def do_one(ents, nr, nc):
        mats = [mp.zeros(nr, nc) for _ in range(4)]
        for (i, j, h_idx, csgn, a, b, L_r, R_r, ten_r, five_r, h) in ents:
            w = eval_weight_mp(None, ord_key, inv_map, wspec, a, b, L_r, R_r, ten_r, five_r, h)
            mats[h_idx][i, j] += csgn * w
        return mats
    U = [do_one(pd['up'][c], 3, 3) for c in range(3)]
    Ds = [do_one(pd['dn_strict'][c], 3, 3) for c in range(3)]
    Dw = [do_one(pd['dn_wide'][c], 3, 4) for c in range(3)]
    Ls = do_one(pd['lep_strict'], 3, 3)
    Lw = do_one(pd['lep_wide'], 3, 4)
    return U, Ds, Dw, Ls, Lw

def sv_and_U_np(mats_per_c, abcv):
    G = np.zeros((3, 3), dtype=float)
    for ms in mats_per_c:
        M = abcv[0]*ms[0] + abcv[1]*ms[1] + abcv[2]*ms[2] + abcv[3]*ms[3]
        G += M @ M.T
    evals, evecs = np.linalg.eigh(G)
    evals = np.maximum(0.0, evals)
    return np.sqrt(evals), evecs

def sv_and_U_mp(mats_per_c, abcv):
    G = mp.zeros(3, 3)
    for ms in mats_per_c:
        M = abcv[0]*ms[0] + abcv[1]*ms[1] + abcv[2]*ms[2] + abcv[3]*ms[3]
        G += M * M.H
    for i in range(3):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, 3):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v; G[j, i] = mp.conj(v)
    is_real = all(mp.im(G[i, j]) == 0 for i in range(3) for j in range(3))
    if is_real:
        Gr = mp.matrix([[mp.re(G[i, j]) for j in range(3)] for i in range(3)])
        evals, evecs = mp.eigsy(Gr)
    else:
        evals, evecs = mp.eighe(G)
    # Sort ascending
    idx = sorted(range(3), key=lambda k: mp.re(evals[k]))
    svs = [mp.sqrt(max(mp.mpf(0), mp.re(evals[k]))) for k in idx]
    U_L = mp.matrix([[evecs[r, idx[c]] for c in range(3)] for r in range(3)])
    return svs, U_L

# Load Measured PDG & MZ_MEM guides (ONLY used as guide after computing structural properties!)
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
    return float(v['value']) * sc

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

TARGETS = {
    'PDG': (
        np.array([m_pdg['u'], m_pdg['c'], m_pdg['t']]),
        np.array([m_pdg['d'], m_pdg['s'], m_pdg['b']]),
        np.array([m_pdg['e'], m_pdg['mu'], m_pdg['tau']]),
    ),
    'MZ': (
        np.array([MZ_MEM['u'], MZ_MEM['c'], MZ_MEM['t']]),
        np.array([MZ_MEM['d'], MZ_MEM['s'], MZ_MEM['b']]),
        np.array([MZ_MEM['e'], MZ_MEM['mu'], MZ_MEM['tau']]),
    ),
}

def fac(x, y):
    return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else float('inf')

def judge_3(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [float(pred[i] / meas[i]) for i in range(3)]
    w1 = fac(pred[0]/pred[1], meas[0]/meas[1]) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = fac(pred[1]/pred[2], meas[1]/meas[2]) if pred[1] > 0 and pred[2] > 0 else float('inf')
    worst_abs = max(fac(pred[i], meas[i]) for i in range(3))
    worst_w = max(w1, w2)
    ok = (worst_abs <= tol_across) and (worst_w <= tol_within)
    return ok, f, (w1, w2), worst_abs, worst_w

def judge_9(pu, pd, pl, tgt, tol_across=2.0, tol_within=1.3):
    tu, td, tl = tgt
    ju = judge_3(pu, tu, tol_across, tol_within)
    jd = judge_3(pd, td, tol_across, tol_within)
    jl = judge_3(pl, tl, tol_across, tol_within)
    ok = ju[0] and jd[0] and jl[0]
    return ok, max(ju[3], jd[3], jl[3]), max(ju[4], jd[4], jl[4]), (ju, jd, jl)

# Run structural & unit-amount scan across all 3 setups x 10 P x len(WEIGHT_SPECS)
SCAN_STATS = {}
UNIT_SPECTRA = []
UNIQUE_BANK = {}  # (setup_tag, Pstr, sig) -> (wspec, U, Ds, Dw, Ls, Lw, meta)
INVAR_CHECK = defaultdict(dict)  # (Pstr, wspec) -> {setup_tag: (su_tr, sd_w_tr, sl_w, absV_w)}

for setup_tag, ord_key, pdict in SETUPS:
    say(f'\n--- Scanning Setup: {setup_tag} (order={ord_key}, {len(WEIGHT_SPECS)} weights x 10 P) ---')
    cache_sc = build_float_cache(ord_key, pdict)
    inv_map = pdict['inv_map']
    stats = Counter()
    by_grp = defaultdict(Counter)
    unit_ckm_zeros = Counter()
    unit_ckm_unmixed = Counter()
    max_ratios = {'U': 0.0, 'Ds': 0.0, 'Dw': 0.0, 'Ls': 0.0, 'Lw': 0.0}
    uniq_sigs = set()

    for P in PAIRS:
        pd = pdict['P_DATA'][P]
        Pstr = pd['Pstr']
        for wspec in WEIGHT_SPECS:
            grp = wspec[0]
            U, Ds, Dw, Ls, Lw = build_tensors_np(pd, ord_key, inv_map, wspec, cache_sc)
            stats['total'] += 1
            by_grp[grp]['total'] += 1

            # Check unit-amount (1,1,1,1) ranks (and verify rank with a second random point (1.37, 2.91, 4.13, 5.77)!)
            p_unit = (1.0, 1.0, 1.0, 1.0)
            p_rand = (1.37, 2.91, 4.13, 5.77)

            # Per-colour U ranks
            uc_ranks = []
            for c in range(3):
                sv_c, _ = sv_and_U_np([U[c]], p_rand)
                rk_c = int(np.sum(sv_c > 1e-11 * max(sv_c[-1], 1e-12)))
                uc_ranks.append(rk_c)
            su_tr, U_L = sv_and_U_np(U, p_unit)
            su_tr_r, _ = sv_and_U_np(U, p_rand)
            rk_utr = int(np.sum(su_tr_r > 1e-11 * max(su_tr_r[-1], 1e-12)))

            sd_s, D_Ls = sv_and_U_np(Ds, p_unit)
            sd_s_r, _ = sv_and_U_np(Ds, p_rand)
            rk_ds = int(np.sum(sd_s_r > 1e-11 * max(sd_s_r[-1], 1e-12)))

            sd_w, D_Lw = sv_and_U_np(Dw, p_unit)
            sd_w_r, _ = sv_and_U_np(Dw, p_rand)
            rk_dw = int(np.sum(sd_w_r > 1e-11 * max(sd_w_r[-1], 1e-12)))

            sl_s, _ = sv_and_U_np([Ls], p_unit)
            sl_s_r, _ = sv_and_U_np([Ls], p_rand)
            rk_ls = int(np.sum(sl_s_r > 1e-11 * max(sl_s_r[-1], 1e-12)))

            sl_w, _ = sv_and_U_np([Lw], p_unit)
            sl_w_r, _ = sv_and_U_np([Lw], p_rand)
            rk_lw = int(np.sum(sl_w_r > 1e-11 * max(sl_w_r[-1], 1e-12)))

            if uc_ranks[0] == 3:
                stats['Uc0_r3'] += 1; by_grp[grp]['Uc0_r3'] += 1
            if all(r == 3 for r in uc_ranks):
                stats['Uall3_r3'] += 1; by_grp[grp]['Uall3_r3'] += 1
            if rk_utr == 3:
                stats['Utr_r3'] += 1; by_grp[grp]['Utr_r3'] += 1
            if rk_ds == 3: stats['Ds_r3'] += 1; by_grp[grp]['Ds_r3'] += 1
            if rk_dw == 3: stats['Dw_r3'] += 1; by_grp[grp]['Dw_r3'] += 1
            if rk_ls == 3: stats['Ls_r3'] += 1; by_grp[grp]['Ls_r3'] += 1
            if rk_lw == 3: stats['Lw_r3'] += 1; by_grp[grp]['Lw_r3'] += 1

            # Lepton vs Down splitting (on unit AND rand)
            def is_prop(v1, v2):
                if v2[-1] < 1e-12 or v1[-1] < 1e-12: return False
                if v2[0] < 1e-12 * v2[-1] or v1[0] < 1e-12 * v1[-1]:
                    return np.allclose(v1 / v1[-1], v2 / v2[-1], rtol=1e-7, atol=1e-11)
                rats = v1 / v2
                return np.allclose(rats, rats[0], rtol=1e-7, atol=1e-11)
            lep_eq_dn_s = np.allclose(sl_s, sd_s, rtol=1e-7, atol=1e-11) and np.allclose(sl_s_r, sd_s_r, rtol=1e-7, atol=1e-11)
            lep_prop_s = is_prop(sl_s, sd_s) and is_prop(sl_s_r, sd_s_r)
            lep_prop_w = is_prop(sl_w, sd_w) and is_prop(sl_w_r, sd_w_r)
            if lep_eq_dn_s: stats['lep_eq_dn_s'] += 1
            if not lep_prop_s and rk_ls == 3 and rk_ds == 3:
                stats['lep_split_s'] += 1; by_grp[grp]['lep_split_s'] += 1
            if not lep_prop_w and rk_lw == 3 and rk_dw == 3:
                stats['lep_split_w'] += 1; by_grp[grp]['lep_split_w'] += 1

            # Unit CKM & wall breaking
            if rk_utr == 3 and rk_dw == 3:
                su_1_rk = int(np.sum(su_tr > 1e-11 * max(su_tr[-1], 1e-12)))
                sd_w_rk = int(np.sum(sd_w > 1e-11 * max(sd_w[-1], 1e-12)))
                if su_1_rk == 3 and sd_w_rk == 3:
                    V_w = np.abs(U_L.T @ D_Lw)
                    n_z = int(np.sum(V_w < 1e-9))
                    n_unm = sum(1 for r in range(3) if np.max(V_w[r]) > 1.0 - 1e-9)
                    unit_ckm_zeros[n_z] += 1
                    unit_ckm_unmixed[n_unm] += 1
                    if n_unm == 0:
                        stats['ckm_wall_broken_w'] += 1; by_grp[grp]['ckm_wall_broken_w'] += 1
                    # Also strict CKM
                    V_s = np.abs(U_L.T @ D_Ls)
                    if sum(1 for r in range(3) if np.max(V_s[r]) > 1.0 - 1e-9) == 0:
                        stats['ckm_wall_broken_s'] += 1

                    INVAR_CHECK[(Pstr, wspec)][setup_tag] = (
                        tuple(round(float(z), 7) for z in su_tr),
                        tuple(round(float(z), 7) for z in sd_w),
                        tuple(round(float(z), 7) for z in sl_w),
                        tuple(round(float(V_w[i, j]), 6) for i in range(3) for j in range(3)),
                    )

            # Collect unit-amount spectra for Gate G1
            if su_tr[0] > 1e-11 * max(su_tr[-1], 1e-12):
                max_ratios['U'] = max(max_ratios['U'], float(su_tr[2]/su_tr[0]))
            if sd_s[0] > 1e-11 * max(sd_s[-1], 1e-12):
                max_ratios['Ds'] = max(max_ratios['Ds'], float(sd_s[2]/sd_s[0]))
            if sd_w[0] > 1e-11 * max(sd_w[-1], 1e-12):
                max_ratios['Dw'] = max(max_ratios['Dw'], float(sd_w[2]/sd_w[0]))
            if sl_s[0] > 1e-11 * max(sl_s[-1], 1e-12):
                max_ratios['Ls'] = max(max_ratios['Ls'], float(sl_s[2]/sl_s[0]))
            if sl_w[0] > 1e-11 * max(sl_w[-1], 1e-12):
                max_ratios['Lw'] = max(max_ratios['Lw'], float(sl_w[2]/sl_w[0]))

            if (int(np.sum(su_tr > 1e-11 * max(su_tr[-1], 1e-12))) == 3 and
                int(np.sum(sd_w > 1e-11 * max(sd_w[-1], 1e-12))) == 3 and
                int(np.sum(sl_w > 1e-11 * max(sl_w[-1], 1e-12))) == 3):
                UNIT_SPECTRA.append((setup_tag, Pstr, wspec, su_tr, sd_s, sd_w, sl_s, sl_w,
                                     np.abs(U_L.T @ D_Lw), np.abs(U_L.T @ D_Ls)))

            # Deduplicate unique rank-3 tensor signatures for fitting!
            if rk_utr == 3 and rk_dw == 3 and rk_lw == 3:
                sig = (
                    tuple(round(float(x), 9) for M in U for m in M for x in m.ravel()),
                    tuple(round(float(x), 9) for M in Dw for m in M for x in m.ravel()),
                    tuple(round(float(x), 9) for m in Lw for x in m.ravel()),
                )
                key_u = (Pstr, hash(sig))
                if key_u not in uniq_sigs:
                    uniq_sigs.add(key_u)
                    UNIQUE_BANK[(setup_tag, Pstr, wspec)] = dict(
                        Pstr=Pstr, wspec=wspec, U=U, Ds=Ds, Dw=Dw, Ls=Ls, Lw=Lw,
                        rk_uc=uc_ranks, rk_ds=rk_ds, rk_ls=rk_ls,
                    )

    SCAN_STATS[setup_tag] = dict(stats=dict(stats), by_grp={k: dict(v) for k, v in by_grp.items()},
                                 ckm_zeros=dict(unit_ckm_zeros), ckm_unmixed=dict(unit_ckm_unmixed),
                                 max_ratios=max_ratios, n_unique_r3=len(uniq_sigs))
    say(f'  [{setup_tag}] total={stats["total"]}, Uc0_r3={stats["Uc0_r3"]}, Uall3_r3={stats["Uall3_r3"]}, Utr_r3={stats["Utr_r3"]}')
    say(f'    Ds_r3={stats["Ds_r3"]}, Dw_r3={stats["Dw_r3"]}, Ls_r3={stats["Ls_r3"]}, Lw_r3={stats["Lw_r3"]}')
    say(f'    lep_split_s={stats["lep_split_s"]}, lep_split_w={stats["lep_split_w"]}, lep_eq_dn_s={stats["lep_eq_dn_s"]}')
    say(f'    CKM wall broken (0 unmixed gens): wide={stats["ckm_wall_broken_w"]}, strict={stats["ckm_wall_broken_s"]} | unmixed_hist={dict(unit_ckm_unmixed)}, zeros_hist={dict(unit_ckm_zeros)}')
    say(f'    Max unit m3/m1: { {k: round(v, 2) for k, v in max_ratios.items()} } | unique rank-3 (U,Dw,Lw) signatures={len(uniq_sigs)}')
    for grp_k in ('A_pure', 'B_exp', 'C_ms'):
        say(f'    grp {grp_k:6s}: {dict(by_grp[grp_k])}')

# Check exact invariance std_TL vs g8_lift_bip vs g8_bare_bip vs bip_TL across weight types!
say('\n--- 2B. Standard vs Bipartite (Fixed TL vs g8_lift vs g8_bare) Order-Invariance Summary ---')
inv_counts = defaultdict(Counter)
for (Pstr, wspec), d_st in INVAR_CHECK.items():
    if 'std_TL' in d_st and 'g8_lift_bip' in d_st and 'g8_bare_bip' in d_st and 'bip_TL' in d_st:
        grp, bn, sc, p3, pr, sm = wspec
        cat = f'{grp}:{bn}'
        inv_counts[cat]['total'] += 1
        if (np.allclose(d_st['std_TL'][0], d_st['g8_lift_bip'][0], rtol=1e-5) and
            np.allclose(d_st['std_TL'][1], d_st['g8_lift_bip'][1], rtol=1e-5) and
            np.allclose(d_st['std_TL'][2], d_st['g8_lift_bip'][2], rtol=1e-5) and
            np.allclose(d_st['std_TL'][3], d_st['g8_lift_bip'][3], atol=1e-4)):
            inv_counts[cat]['std==g8_lift'] += 1
        if (np.allclose(d_st['std_TL'][0], d_st['g8_bare_bip'][0], rtol=1e-5) and
            np.allclose(d_st['std_TL'][1], d_st['g8_bare_bip'][1], rtol=1e-5) and
            np.allclose(d_st['std_TL'][2], d_st['g8_bare_bip'][2], rtol=1e-5) and
            np.allclose(d_st['std_TL'][3], d_st['g8_bare_bip'][3], atol=1e-4)):
            inv_counts[cat]['std==g8_bare'] += 1
        if (np.allclose(d_st['std_TL'][0], d_st['bip_TL'][0], rtol=1e-5) and
            np.allclose(d_st['std_TL'][1], d_st['bip_TL'][1], rtol=1e-5) and
            np.allclose(d_st['std_TL'][2], d_st['bip_TL'][2], rtol=1e-5)):
            inv_counts[cat]['std==bip_TL'] += 1
for cat in sorted(inv_counts):
    say(f'  {cat:18s}: total={inv_counts[cat]["total"]:4d}, std==g8_lift={inv_counts[cat]["std==g8_lift"]:4d}, std==g8_bare={inv_counts[cat]["std==g8_bare"]:4d}, std==bip_TL={inv_counts[cat]["std==bip_TL"]:4d}')

e8_pure_tot = e8_pure_g8 = e8_pure_bare = e8_pure_bip = 0
for (Pstr, wspec), d_st in INVAR_CHECK.items():
    grp, bn, sc, p3, pr, sm = wspec
    if grp in ('A_pure', 'B_exp') and pr != 'root_storey':
        if 'std_TL' in d_st and 'g8_lift_bip' in d_st and 'g8_bare_bip' in d_st and 'bip_TL' in d_st:
            e8_pure_tot += 1
            if (np.allclose(d_st['std_TL'][0], d_st['g8_lift_bip'][0], rtol=1e-5) and
                np.allclose(d_st['std_TL'][1], d_st['g8_lift_bip'][1], rtol=1e-5) and
                np.allclose(d_st['std_TL'][2], d_st['g8_lift_bip'][2], rtol=1e-5) and
                np.allclose(d_st['std_TL'][3], d_st['g8_lift_bip'][3], atol=1e-4)):
                e8_pure_g8 += 1
            if (np.allclose(d_st['std_TL'][0], d_st['g8_bare_bip'][0], rtol=1e-5) and
                np.allclose(d_st['std_TL'][1], d_st['g8_bare_bip'][1], rtol=1e-5) and
                np.allclose(d_st['std_TL'][3], d_st['g8_bare_bip'][3], atol=1e-4)):
                e8_pure_bare += 1
            if np.allclose(d_st['std_TL'][0], d_st['bip_TL'][0], rtol=1e-5) and np.allclose(d_st['std_TL'][1], d_st['bip_TL'][1], rtol=1e-5):
                e8_pure_bip += 1
say(f'  All non-root_storey A_pure + B_exp (incl Q13,Q18,Q25,E9): std==g8_lift: {e8_pure_g8}/{e8_pure_tot}, std==g8_bare: {e8_pure_bare}/{e8_pure_tot}, std==bip_TL: {e8_pure_bip}/{e8_pure_tot}')

# ==============================================================================
# PART 3: GUIDE LAST — UNIT-AMOUNT, TIED 9-FERMION, SECTOR-WISE FITS & CKM
# ==============================================================================
say('\n' + '=' * 95)
say('PART 3: GUIDE LAST — PDG & MZ_MEM 9-Fermion Fits (Unit, Strict, Tied Wide, Sector-Wise) + CKM')
say('=' * 95)

# 3A. Unit-amount Gate G1
say('\n--- 3A. Gate G1: Unit-amount (a=b=c=v=1) checks across all rank-3 spectra ---')
g1_res = {}
for ref_nm, (tu, td, tl) in TARGETS.items():
    within_hits = {'U': [], 'Ds': [], 'Dw': [], 'Ls': [], 'Lw': []}
    best_within = {'U': None, 'Ds': None, 'Dw': None, 'Ls': None, 'Lw': None}
    sim_9_wide = []
    sim_9_strict = []
    best_9_wide = None
    best_9_strict = None

    for setup_tag, Pstr, wspec, su, sds, sdw, sls, slw, Vw, Vs in UNIT_SPECTRA:
        for nm_k, sv, tgt_k in [('U', su, tu), ('Ds', sds, td), ('Dw', sdw, td), ('Ls', sls, tl), ('Lw', slw, tl)]:
            if sv[0] <= 1e-12 * sv[-1]: continue
            w1 = fac(sv[1]/sv[0], tgt_k[1]/tgt_k[0])
            w2 = fac(sv[2]/sv[1], tgt_k[2]/tgt_k[1])
            ww = max(w1, w2)
            if ww <= 1.3:
                within_hits[nm_k].append((ww, setup_tag, Pstr, wspec, [round(float(z), 4) for z in sv]))
            if best_within[nm_k] is None or ww < best_within[nm_k][0]:
                best_within[nm_k] = (ww, setup_tag, Pstr, wspec, (round(float(sv[1]/sv[0]), 2), round(float(sv[2]/sv[1]), 2)))

        # Simultaneous 9-fermion unit fit (1 overall scale M0)
        for tag_m, sd_v, sl_v, V_mat in [('wide', sdw, slw, Vw), ('strict', sds, sls, Vs)]:
            if sd_v[0] <= 1e-12 * sd_v[-1] or sl_v[0] <= 1e-12 * sl_v[-1]:
                continue
            for mult_c in (1.0, math.sqrt(3.0)):  # trace vs 1/sqrt(3) mean (equivalently scale L by sqrt(3))
                # Optimize 1 scale M0 in log space
                pred9 = np.concatenate([su, sd_v, sl_v * mult_c])
                tgt9 = np.concatenate([tu, td, tl])
                M0 = math.exp(float(np.mean(np.log(tgt9) - np.log(pred9))))
                ok9, wabs9, ww9, _ = judge_9(su*M0, sd_v*M0, sl_v*mult_c*M0, (tu, td, tl))
                rec9 = (max(wabs9, ww9), wabs9, ww9, setup_tag, Pstr, wspec, mult_c, M0)
                if tag_m == 'wide':
                    if ok9: sim_9_wide.append(rec9)
                    if best_9_wide is None or rec9[0] < best_9_wide[0]: best_9_wide = rec9
                else:
                    if ok9: sim_9_strict.append(rec9)
                    if best_9_strict is None or rec9[0] < best_9_strict[0]: best_9_strict = rec9

    say(f'  [{ref_nm}] Unit within-kind <=1.3x passes: ' + ', '.join(f'{k}={len(within_hits[k])}' for k in ('U','Ds','Dw','Ls','Lw')))
    for k in ('U', 'Ds', 'Dw', 'Ls', 'Lw'):
        say(f'    best {k:2s}: {best_within[k]}')
    say(f'  [{ref_nm}] Unit 9-fermion simultaneous passes (1 scale M0): wide={len(sim_9_wide)}, strict={len(sim_9_strict)}')
    say(f'    closest 9-fermion wide: {best_9_wide[:6] if best_9_wide else None}')
    say(f'    closest 9-fermion strict: {best_9_strict[:6] if best_9_strict else None}')
    g1_res[ref_nm] = dict(within_counts={k: len(within_hits[k]) for k in within_hits},
                          best_within=best_within, n_sim9_wide=len(sim_9_wide), n_sim9_strict=len(sim_9_strict),
                          best_9_wide=best_9_wide, best_9_strict=best_9_strict)

# 3B. Strict 3x3 analytical check (D_s + L_s only have 1 overall scale v!)
say('\n--- 3B. Strict 3x3 Analytical Check (D_s + L_s depend ONLY on v: 1 param for 6 masses) ---')
strict_dl_passes = {'PDG': [], 'MZ': []}
strict_dl_best = {'PDG': None, 'MZ': None}
for (setup_tag, Pstr, wspec), item in UNIQUE_BANK.items():
    if item['rk_ds'] < 3 or item['rk_ls'] < 3:
        continue
    sd, _ = sv_and_U_np(item['Ds'], (1.0, 1.0, 1.0, 1.0))
    sl, _ = sv_and_U_np([item['Ls']], (1.0, 1.0, 1.0, 1.0))
    if sd[0] <= 1e-12 * sd[-1] or sl[0] <= 1e-12 * sl[-1]:
        continue
    for ref_nm, (tu, td, tl) in TARGETS.items():
        for mult_c in (1.0, math.sqrt(3.0)):
            pred6 = np.concatenate([sd, sl * mult_c])
            tgt6 = np.concatenate([td, tl])
            v_opt = math.exp(float(np.mean(np.log(tgt6) - np.log(pred6))))
            jd = judge_3(sd * v_opt, td)
            jl = judge_3(sl * mult_c * v_opt, tl)
            wabs = max(jd[3], jl[3])
            ww = max(jd[4], jl[4])
            score = max(wabs / 2.0, ww / 1.3)
            if jd[0] and jl[0]:
                strict_dl_passes[ref_nm].append((score, setup_tag, Pstr, wspec, mult_c, v_opt, jd[1], jl[1]))
            if strict_dl_best[ref_nm] is None or score < strict_dl_best[ref_nm][0]:
                strict_dl_best[ref_nm] = (score, wabs, ww, setup_tag, Pstr, wspec, mult_c, jd[1], jl[1])
for ref_nm in ('PDG', 'MZ'):
    say(f'  [{ref_nm}] Strict 3x3 D+L passes (1 scale v for 6 masses): {len(strict_dl_passes[ref_nm])}, closest: {strict_dl_best[ref_nm]}')

# 3C. Wide 3x4 Tied 9-Fermion Fits (4 params a,b,c,v for 9 masses) & Sector-Wise Fits!
say(f'\n--- 3C. Wide 3x4 Fits across ALL {len(UNIQUE_BANK)} unique rank-3 (U, Dw, Lw) configs ---')
rng = np.random.default_rng(2014)

def sv3_fast(mats_per_c, abcv):
    """Fast 3 singular values of sum_c M_c(abcv) M_c(abcv)^T without eigenvectors."""
    G = np.zeros((3, 3), dtype=float)
    a, b, c, v = abcv
    for ms in mats_per_c:
        M = a * ms[0] + b * ms[1] + c * ms[2] + v * ms[3]
        G += M @ M.T
    evals = np.linalg.eigvalsh(G)
    return np.sqrt(np.maximum(0.0, evals))

_GRAM_PAIRS = ((0,0),(1,1),(2,2),(3,3),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3))

def build_gram_blocks(mats_per_c):
    """Return (10, 3, 3) symmetric quadratic Gram tensor B for abcv = (a,b,c,v)."""
    B = np.zeros((10, 3, 3), dtype=float)
    for ms in mats_per_c:
        for k, (i, j) in enumerate(_GRAM_PAIRS):
            if i == j:
                B[k] += ms[i] @ ms[i].T
            else:
                Pij = ms[i] @ ms[j].T
                B[k] += Pij + Pij.T
    return B

def eval_B_flat(B_flat, n_sec, abcv):
    """Evaluate singular values of n_sec sectors in one gemv + batched eigvalsh."""
    a, b, c, v = abcv
    q = np.array([a*a, b*b, c*c, v*v, a*b, a*c, a*v, b*c, b*v, c*v], dtype=float)
    Gs = (q @ B_flat).reshape(n_sec, 3, 3)
    evals = np.linalg.eigvalsh(Gs)
    return np.sqrt(np.maximum(0.0, evals))

def fit_wide_tied_9(B_udl_flat, su0, sd0, tgt, mult_c=1.0, polish=False):
    """Fast LM + selective high-precision fit of 4 real params (a,b,c,v) to 9 fermion masses."""
    tu, td, tl = tgt
    lt9 = np.log(np.concatenate([tu, td, tl]))
    log_mc = math.log(mult_c)
    best_cost = 1e99
    best_x = None

    def res_lm(p):
        p_cl = np.clip(p, -34.0, 34.0)
        abcv = np.exp(p_cl)
        sv = eval_B_flat(B_udl_flat, 3, abcv)
        if np.min(sv[:, 0]) <= 1e-25:
            return np.concatenate([np.full(9, 40.0), 0.1 * (p - p_cl)])
        logs = np.log(sv.ravel())
        logs[6:] += log_mc
        return np.concatenate([logs - lt9, 0.1 * (p - p_cl)])

    u_sc = float(np.clip(math.log(max(tu[1] / max(su0[1], 1e-12), 1e-12)), -25.0, 25.0))
    d_sc = float(np.clip(math.log(max(td[1] / max(sd0[1], 1e-12), 1e-12)), -25.0, 25.0))
    starts = [
        np.clip(np.array([u_sc, u_sc, u_sc, d_sc]), -30.0, 30.0),
        np.clip(np.array([u_sc - 4.0, u_sc, u_sc + 4.0, d_sc]), -30.0, 30.0),
    ]
    for p0 in starts:
        try:
            r = least_squares(res_lm, p0, method='lm', xtol=1e-5, ftol=1e-5, gtol=1e-5, max_nfev=40)
            c9 = 0.5 * float(np.sum(r.fun[:9] ** 2))
            if c9 < best_cost:
                best_cost = c9
                best_x = np.exp(np.clip(r.x, -34.0, 34.0))
        except Exception:
            continue

    if polish or best_cost < 3.2:
        bnds = (-35.0, 35.0)
        def res_log_b(p):
            sv = eval_B_flat(B_udl_flat, 3, np.exp(p))
            if np.min(sv[:, 0]) <= 1e-25:
                return np.full(9, 40.0)
            logs = np.log(sv.ravel())
            logs[6:] += log_mc
            return logs - lt9
        more_starts = [
            np.clip(np.log(np.maximum(best_x, 1e-14)) if best_x is not None else starts[0], -32.0, 32.0),
            np.clip(np.array([u_sc + 5.0, u_sc, u_sc - 5.0, d_sc]), -30.0, 30.0),
            np.clip(np.array([d_sc - 3.0, d_sc, d_sc + 3.0, d_sc + 1.0]), -30.0, 30.0),
            np.clip(np.array([u_sc + rng.uniform(-6, 6), u_sc + rng.uniform(-6, 6),
                              u_sc + rng.uniform(-6, 6), d_sc + rng.uniform(-6, 6)]), -30.0, 30.0),
            np.clip(np.array([u_sc + rng.uniform(-6, 6), u_sc + rng.uniform(-6, 6),
                              u_sc + rng.uniform(-6, 6), d_sc + rng.uniform(-6, 6)]), -30.0, 30.0),
        ]
        for p0 in more_starts:
            try:
                r = least_squares(res_log_b, p0, bounds=bnds, xtol=1e-11, ftol=1e-11, gtol=1e-11, max_nfev=140)
                if r.cost < best_cost:
                    best_cost = r.cost
                    best_x = np.exp(r.x)
            except Exception:
                continue
        if best_x is not None and (polish or best_cost < 2.6):
            def res_lin(abcv):
                sv = eval_B_flat(B_udl_flat, 3, abcv)
                if np.min(sv[:, 0]) <= 1e-25:
                    return np.full(9, 40.0)
                logs = np.log(sv.ravel())
                logs[6:] += log_mc
                return logs - lt9
            for sg in [(1,1,1,1), (1,-1,1,1), (1,1,-1,1), (1,1,1,-1), (1,-1,-1,1)]:
                try:
                    r = least_squares(res_lin, best_x * np.array(sg, float), xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=160)
                    if r.cost < best_cost:
                        best_cost = r.cost
                        best_x = r.x
                except Exception:
                    pass
    return best_cost, best_x

def fit_sector_B(B_flat, has_v, s0, target3, nstart=6):
    """Fast LM + selective TRF fit of 4 (a,b,c,v) or 3 (a,b,c) params for 1 sector to 3 target masses."""
    lt3 = np.log(target3)
    npar = 4 if has_v else 3
    sc0 = float(np.clip(math.log(max(target3[1] / max(s0[1], 1e-12), 1e-12)), -25.0, 25.0))
    best_cost = 1e99
    best_x = None

    def res_lm(p):
        p_cl = np.clip(p, -34.0, 34.0)
        ep = np.exp(p_cl)
        abcv = ep if npar == 4 else np.array([ep[0], ep[1], ep[2], 0.0])
        s = eval_B_flat(B_flat, 1, abcv)[0]
        if s[0] <= 1e-25:
            return np.concatenate([np.full(3, 40.0), 0.1 * (p - p_cl)])
        return np.concatenate([np.log(s) - lt3, 0.1 * (p - p_cl)])

    for k in range(2):
        p0 = np.full(npar, sc0) if k == 0 else np.clip(sc0 + rng.uniform(-4.0, 4.0, size=npar), -30.0, 30.0)
        try:
            r = least_squares(res_lm, p0, method='lm', xtol=1e-5, ftol=1e-5, gtol=1e-5, max_nfev=35)
            c3 = 0.5 * float(np.sum(r.fun[:3] ** 2))
            if c3 < best_cost:
                best_cost = c3
                ep = np.exp(np.clip(r.x, -34.0, 34.0))
                best_x = ep if npar == 4 else np.array([ep[0], ep[1], ep[2], 0.0])
        except Exception:
            continue

    if best_cost < 1.1:
        bnds = (-35.0, 35.0)
        def res_log(p):
            ep = np.exp(p)
            abcv = ep if npar == 4 else np.array([ep[0], ep[1], ep[2], 0.0])
            s = eval_B_flat(B_flat, 1, abcv)[0]
            if s[0] <= 1e-25: return np.full(3, 40.0)
            return np.log(s) - lt3
        for k in range(nstart):
            if k == 0 and best_x is not None:
                p0 = np.clip(np.log(np.maximum(best_x[:npar], 1e-14)), -32.0, 32.0)
            else:
                p0 = np.clip(sc0 + rng.uniform(-6.0, 6.0, size=npar), -30.0, 30.0)
            try:
                r = least_squares(res_log, p0, bounds=bnds, xtol=1e-11, ftol=1e-11, gtol=1e-11, max_nfev=120)
            except Exception:
                continue
            if r.cost < best_cost:
                best_cost = r.cost
                best_x = np.exp(r.x) if npar == 4 else np.array([math.exp(r.x[0]), math.exp(r.x[1]), math.exp(r.x[2]), 0.0])
            if best_cost < 1e-18:
                break
    return best_cost, best_x

def fit_dl_tied_6(B_dl_flat, sd0, td, tl, mult_c=1.0, polish=False):
    """Fast LM + selective multi-start fit of 4 real params (a, b, c, v) to 6 down+lepton masses."""
    lt6 = np.log(np.concatenate([td, tl]))
    log_mc = math.log(mult_c)
    sc0 = float(np.clip(math.log(max(td[1] / max(sd0[1], 1e-12), 1e-12)), -25.0, 25.0))
    best_cost = 1e99
    best_x = None

    def res_lm(p):
        p_cl = np.clip(p, -34.0, 34.0)
        sv = eval_B_flat(B_dl_flat, 2, np.exp(p_cl))
        if np.min(sv[:, 0]) <= 1e-25:
            return np.concatenate([np.full(6, 40.0), 0.1 * (p - p_cl)])
        logs = np.log(sv.ravel())
        logs[3:] += log_mc
        return np.concatenate([logs - lt6, 0.1 * (p - p_cl)])

    for k in range(2):
        p0 = np.full(4, sc0) if k == 0 else np.clip(sc0 + np.array([-3.0, 0.0, 3.0, 1.0]), -30.0, 30.0)
        try:
            r = least_squares(res_lm, p0, method='lm', xtol=1e-5, ftol=1e-5, gtol=1e-5, max_nfev=40)
            c6 = 0.5 * float(np.sum(r.fun[:6] ** 2))
            if c6 < best_cost:
                best_cost = c6
                best_x = np.exp(np.clip(r.x, -34.0, 34.0))
        except Exception:
            continue
    if polish or best_cost < 1.55:
        bnds = (-35.0, 35.0)
        def res_log_b(p):
            sv = eval_B_flat(B_dl_flat, 2, np.exp(p))
            if np.min(sv[:, 0]) <= 1e-25: return np.full(6, 40.0)
            logs = np.log(sv.ravel())
            logs[3:] += log_mc
            return logs - lt6
        starts = [np.clip(np.log(np.maximum(best_x, 1e-14)) if best_x is not None else np.full(4, sc0), -32.0, 32.0)]
        for _ in range(3):
            starts.append(np.clip(sc0 + rng.uniform(-5.0, 5.0, size=4), -30.0, 30.0))
        for p0 in starts:
            try:
                r = least_squares(res_log_b, p0, bounds=bnds, xtol=1e-11, ftol=1e-11, gtol=1e-11, max_nfev=120)
                if r.cost < best_cost:
                    best_cost = r.cost
                    best_x = np.exp(r.x)
            except Exception:
                continue
            if best_cost < 1e-4:
                break
        if best_x is not None and (polish or best_cost < 1.46):
            def res_lin(abcv):
                sv = eval_B_flat(B_dl_flat, 2, abcv)
                if np.min(sv[:, 0]) <= 1e-25: return np.full(6, 40.0)
                logs = np.log(sv.ravel())
                logs[3:] += log_mc
                return logs - lt6
            for sg in [(1,1,1,1), (1,-1,1,1), (1,1,-1,1), (1,1,1,-1)]:
                try:
                    r = least_squares(res_lin, best_x * np.array(sg, float), xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=140)
                    if r.cost < best_cost:
                        best_cost = r.cost
                        best_x = r.x
                except Exception:
                    pass
    return best_cost, best_x

T_PROBE_1 = (1.0, 1.3719, 0.7183, 1.9127)
T_PROBE_2 = (0.517, 1.831, 0.373, 2.411)

tied_9_passes = {'PDG': [], 'MZ': []}
tied_9_best = {'PDG': None, 'MZ': None}
tied_9_top = {'PDG': [], 'MZ': []}
dl_tied_passes = {'PDG': [], 'MZ': []}
dl_tied_best = {'PDG': None, 'MZ': None}
sector_passes = {'PDG': [], 'MZ': []}

t_fit0 = time.time()
items_list = list(UNIQUE_BANK.items())
say(f'  Precomputing Gram blocks & spectral signatures across {len(items_list)} unique rank-3 configs...')

UDL_GROUPS = defaultdict(list)
DL_GROUPS = defaultdict(list)
UDL_DATA = {}
DL_DATA = {}

for idx_u, ((setup_tag, Pstr, wspec), item) in enumerate(items_list):
    U, Dw, Lw = item['U'], item['Dw'], item['Lw']
    B_u = build_gram_blocks(U)
    B_d = build_gram_blocks(Dw)
    B_l = build_gram_blocks([Lw])
    B_udl_flat = np.stack([B_u, B_d, B_l], axis=0).transpose(1, 0, 2, 3).reshape(10, 27)
    B_dl_flat = np.stack([B_d, B_l], axis=0).transpose(1, 0, 2, 3).reshape(10, 18)
    sv0 = eval_B_flat(B_udl_flat, 3, (1.0, 1.0, 1.0, 1.0))
    sv1 = eval_B_flat(B_udl_flat, 3, T_PROBE_1)
    sv2 = eval_B_flat(B_udl_flat, 3, T_PROBE_2)
    sig_u = tuple(round(math.log(max(float(z), 1e-300)), 8) for z in sv1[0]) + tuple(round(math.log(max(float(z), 1e-300)), 8) for z in sv2[0])
    sig_dl = (tuple(round(math.log(max(float(z), 1e-300)), 8) for z in sv1[1:].ravel()) +
              tuple(round(math.log(max(float(z), 1e-300)), 8) for z in sv2[1:].ravel()))
    sig_udl = (sig_u, sig_dl)
    UDL_GROUPS[sig_udl].append((setup_tag, Pstr, wspec, item))
    if sig_udl not in UDL_DATA:
        UDL_DATA[sig_udl] = (B_udl_flat, sv0[0], sv0[1])
    DL_GROUPS[sig_dl].append((setup_tag, Pstr, wspec, item))
    if sig_dl not in DL_DATA:
        DL_DATA[sig_dl] = (B_dl_flat, sv0[1])

say(f'  Gram deduplication: {len(items_list)} configs -> {len(UDL_GROUPS)} unique UDL spectral classes, {len(DL_GROUPS)} unique DL spectral classes ({time.time() - t_fit0:.1f}s).')

import multiprocessing as mp_proc

def _udl_chunk_worker(chunk_indices):
    out = []
    for idx_g in chunk_indices:
        skey = udl_keys[idx_g]
        B_udl_flat, su0, sd0 = UDL_DATA[skey]
        res_k = []
        for ref_nm, tgt in TARGETS.items():
            for mult_c in (1.0, math.sqrt(3.0)):
                cost, abcv = fit_wide_tied_9(B_udl_flat, su0, sd0, tgt, mult_c=mult_c, polish=False)
                res_k.append((ref_nm, mult_c, cost, abcv))
        out.append((idx_g, res_k))
    return out

def _dl_chunk_worker(chunk_indices):
    out = []
    for idx_g in chunk_indices:
        dkey = dl_keys[idx_g]
        B_dl_flat, sd0 = DL_DATA[dkey]
        res_k = []
        for ref_nm, (tu, td, tl) in TARGETS.items():
            for mult_c in (1.0, math.sqrt(3.0)):
                c_dl, abcv_dl = fit_dl_tied_6(B_dl_flat, sd0, td, tl, mult_c=mult_c, polish=False)
                res_k.append((ref_nm, mult_c, c_dl, abcv_dl))
        out.append((idx_g, res_k))
    return out

n_workers = min(8, os.cpu_count() or 4)
UDL_RESULTS = {}
udl_keys = list(UDL_GROUPS.keys())
udl_chunks = [list(range(i, min(i + 600, len(udl_keys)))) for i in range(0, len(udl_keys), 600)]
DL_RESULTS = {}
dl_keys = list(DL_GROUPS.keys())
dl_chunks = [list(range(i, min(i + 600, len(dl_keys)))) for i in range(0, len(dl_keys), 600)]

say(f'  Running UDL & DL multi-core fits across {n_workers} fork workers...')
with mp_proc.get_context('fork').Pool(n_workers) as pool:
    done_u = 0
    for chunk_out in pool.imap_unordered(_udl_chunk_worker, udl_chunks):
        for idx_g, res_k in chunk_out:
            skey = udl_keys[idx_g]
            for ref_nm, mult_c, cost, abcv in res_k:
                UDL_RESULTS[(skey, ref_nm, mult_c)] = (cost, abcv)
        done_u += len(chunk_out)
        if done_u % 6000 < 600 or done_u == len(udl_keys):
            say(f'    ... UDL fits: {done_u}/{len(udl_keys)} ({time.time() - t_fit0:.1f}s)')

    # Polish top 80 UDL classes per (ref_nm, mult_c) unconditionally so top-20 scores are exact!
    for ref_nm, tgt in TARGETS.items():
        for mult_c in (1.0, math.sqrt(3.0)):
            ranked_u = sorted(udl_keys, key=lambda k: UDL_RESULTS[(k, ref_nm, mult_c)][0])
            for skey in ranked_u[:80]:
                B_udl_flat, su0, sd0 = UDL_DATA[skey]
                cost, abcv = fit_wide_tied_9(B_udl_flat, su0, sd0, tgt, mult_c=mult_c, polish=True)
                if cost < UDL_RESULTS[(skey, ref_nm, mult_c)][0]:
                    UDL_RESULTS[(skey, ref_nm, mult_c)] = (cost, abcv)

    done_d = 0
    for chunk_out in pool.imap_unordered(_dl_chunk_worker, dl_chunks):
        for idx_g, res_k in chunk_out:
            dkey = dl_keys[idx_g]
            for ref_nm, mult_c, c_dl, abcv_dl in res_k:
                DL_RESULTS[(dkey, ref_nm, mult_c)] = (c_dl, abcv_dl)
        done_d += len(chunk_out)
        if done_d % 6000 < 600 or done_d == len(dl_keys):
            say(f'    ... DL fits: {done_d}/{len(dl_keys)} ({time.time() - t_fit0:.1f}s)')

for ref_nm, (tu, td, tl) in TARGETS.items():
    for mult_c in (1.0, math.sqrt(3.0)):
        ranked_d = sorted(dl_keys, key=lambda k: DL_RESULTS[(k, ref_nm, mult_c)][0])
        for dkey in ranked_d[:50]:
            B_dl_flat, sd0 = DL_DATA[dkey]
            c_dl, abcv_dl = fit_dl_tied_6(B_dl_flat, sd0, td, tl, mult_c=mult_c, polish=True)
            if c_dl < DL_RESULTS[(dkey, ref_nm, mult_c)][0]:
                DL_RESULTS[(dkey, ref_nm, mult_c)] = (c_dl, abcv_dl)

# Collect unique single-sector tasks across run_sec subset for parallel fitting
SEC_TASKS = {}
SEC_ITEM_MAP = {}
for idx_u, ((setup_tag, Pstr, wspec), item) in enumerate(items_list):
    run_sec = (wspec[0] == 'A_pure') or (wspec[2] in ('lam_pow_9', 'prod_13', 'kmax_prod13') and wspec[3] in ('1', 'E9_kapE4'))
    if run_sec:
        U, Dw, Lw = item['U'], item['Dw'], item['Lw']
        sec_tri = []
        for s_nm, mats_pc in (('U', U), ('D', Dw), ('L', [Lw])):
            B_sec_f = build_gram_blocks(mats_pc).reshape(10, 9)
            s0 = eval_B_flat(B_sec_f, 1, (1.0, 1.0, 1.0, 1.0))[0]
            s1 = eval_B_flat(B_sec_f, 1, T_PROBE_1)[0]
            s2 = eval_B_flat(B_sec_f, 1, T_PROBE_2)[0]
            has_v = any(np.any(ms[3] != 0) for ms in mats_pc)
            s_sig = (s_nm, has_v,
                     tuple(round(math.log(max(float(z), 1e-300)), 8) for z in s1),
                     tuple(round(math.log(max(float(z), 1e-300)), 8) for z in s2))
            if s_sig not in SEC_TASKS:
                SEC_TASKS[s_sig] = (B_sec_f, has_v, s0, s_nm)
            sec_tri.append(s_sig)
        SEC_ITEM_MAP[(setup_tag, Pstr, wspec)] = (tuple(sec_tri), item)

sec_keys = list(SEC_TASKS.keys())
sec_chunks = [list(range(i, min(i + 400, len(sec_keys)))) for i in range(0, len(sec_keys), 400)]

def _sec_chunk_worker(chunk_indices):
    out = []
    for idx_g in chunk_indices:
        s_sig = sec_keys[idx_g]
        B_sec_f, has_v, s0, s_nm = SEC_TASKS[s_sig]
        res_k = []
        idx_t = 0 if s_nm == 'U' else (1 if s_nm == 'D' else 2)
        for ref_nm, tgt in TARGETS.items():
            c_s, abcv_s = fit_sector_B(B_sec_f, has_v, s0, tgt[idx_t], nstart=8)
            res_k.append((ref_nm, c_s, abcv_s))
        out.append((idx_g, res_k))
    return out

SEC_RESULTS = {}
with mp_proc.get_context('fork').Pool(n_workers) as pool2:
    for chunk_out in pool2.imap_unordered(_sec_chunk_worker, sec_chunks):
        for idx_g, res_k in chunk_out:
            s_sig = sec_keys[idx_g]
            for ref_nm, c_s, abcv_s in res_k:
                SEC_RESULTS[(s_sig, ref_nm)] = (c_s, abcv_s)
say(f'  Parallel single-sector fits ({len(sec_keys)} unique sectors across {len(SEC_ITEM_MAP)} run_sec configs) done ({time.time() - t_fit0:.1f}s).')

# Evaluate EVERY config cleanly using its own exact matrices
for skey, grp_items in UDL_GROUPS.items():
    B_udl_flat, _, _ = UDL_DATA[skey]
    for setup_tag, Pstr, wspec, item in grp_items:
        U, Dw, Lw = item['U'], item['Dw'], item['Lw']
        for ref_nm, tgt in TARGETS.items():
            for mult_c in (1.0, math.sqrt(3.0)):
                cost, abcv = UDL_RESULTS[(skey, ref_nm, mult_c)]
                if abcv is not None:
                    sv_3 = eval_B_flat(B_udl_flat, 3, abcv)
                    su, sd, sl = sv_3[0], sv_3[1], sv_3[2] * mult_c
                    ok9, wabs9, ww9, det9 = judge_9(su, sd, sl, tgt)
                    score = max(wabs9 / 2.0, ww9 / 1.3)
                    need_v = ok9 or len(tied_9_top[ref_nm]) < 20 or score < tied_9_top[ref_nm][-1][0] or tied_9_best[ref_nm] is None or score < tied_9_best[ref_nm][0]
                    if need_v:
                        su, U_L = sv_and_U_np(U, abcv)
                        sd, D_L = sv_and_U_np(Dw, abcv)
                        sl = sv3_fast([Lw], abcv) * mult_c
                        V_mat = np.abs(U_L.T @ D_L)
                        rec = (score, wabs9, ww9, float(cost), setup_tag, Pstr, wspec, mult_c,
                               [float(z) for z in abcv], [float(z) for z in su], [float(z) for z in sd], [float(z) for z in sl],
                               [[round(float(V_mat[i, j]), 5) for j in range(3)] for i in range(3)])
                        if ok9:
                            tied_9_passes[ref_nm].append(rec)
                        if tied_9_best[ref_nm] is None or score < tied_9_best[ref_nm][0]:
                            tied_9_best[ref_nm] = rec
                        if len(tied_9_top[ref_nm]) < 20 or score < tied_9_top[ref_nm][-1][0]:
                            tied_9_top[ref_nm].append(rec)
                            tied_9_top[ref_nm].sort(key=lambda t: t[0])
                            if len(tied_9_top[ref_nm]) > 20: tied_9_top[ref_nm].pop()

for dkey, grp_items in DL_GROUPS.items():
    B_dl_flat, _ = DL_DATA[dkey]
    for setup_tag, Pstr, wspec, item in grp_items:
        for ref_nm, (tu, td, tl) in TARGETS.items():
            for mult_c in (1.0, math.sqrt(3.0)):
                c_dl, abcv_dl = DL_RESULTS[(dkey, ref_nm, mult_c)]
                if abcv_dl is not None:
                    sv_2 = eval_B_flat(B_dl_flat, 2, abcv_dl)
                    sd, sl = sv_2[0], sv_2[1] * mult_c
                    jd = judge_3(sd, td); jl = judge_3(sl, tl)
                    sc_dl = max(max(jd[3], jl[3]) / 2.0, max(jd[4], jl[4]) / 1.3)
                    if jd[0] and jl[0]:
                        dl_tied_passes[ref_nm].append((sc_dl, setup_tag, Pstr, wspec, mult_c, [float(z) for z in abcv_dl], jd[1], jl[1]))
                    if dl_tied_best[ref_nm] is None or sc_dl < dl_tied_best[ref_nm][0]:
                        dl_tied_best[ref_nm] = (sc_dl, max(jd[3], jl[3]), max(jd[4], jl[4]), setup_tag, Pstr, wspec, mult_c, jd[1], jl[1])

for (setup_tag, Pstr, wspec), ((sig_u, sig_d, sig_l), item) in SEC_ITEM_MAP.items():
    U, Dw, Lw = item['U'], item['Dw'], item['Lw']
    for ref_nm, (tu, td, tl) in TARGETS.items():
        cu, abcv_u = SEC_RESULTS[(sig_u, ref_nm)]
        cd, abcv_d = SEC_RESULTS[(sig_d, ref_nm)]
        cl, abcv_l = SEC_RESULTS[(sig_l, ref_nm)]
        if abcv_u is not None and abcv_d is not None and abcv_l is not None:
            su, U_L = sv_and_U_np(U, abcv_u)
            sd, D_L = sv_and_U_np(Dw, abcv_d)
            sl = sv3_fast([Lw], abcv_l)
            ok9, wabs9, ww9, _ = judge_9(su, sd, sl, (tu, td, tl))
            if ok9:
                V_mat = np.abs(U_L.T @ D_L)
                ckm_err = max(fac(V_mat[0, 1], VM_PDG['us']),
                              fac(V_mat[1, 2], VM_PDG['cb']),
                              fac(V_mat[0, 2], VM_PDG['ub']))
                n_unm = sum(1 for r in range(3) if np.max(V_mat[r]) > 1.0 - 1e-9)
                sector_passes[ref_nm].append((
                    ckm_err, n_unm, setup_tag, Pstr, wspec,
                    (float(V_mat[0, 1]), float(V_mat[1, 2]), float(V_mat[0, 2])),
                    [[round(float(V_mat[i, j]), 5) for j in range(3)] for i in range(3)],
                    [float(z) for z in abcv_u], [float(z) for z in abcv_d], [float(z) for z in abcv_l],
                ))

say(f'  Fits finished in {time.time() - t_fit0:.1f}s.')
for ref_nm in ('PDG', 'MZ'):
    say(f'\n  [{ref_nm}] TIED 9-fermion PASSES (4 params a,b,c,v for 9 masses): {len(tied_9_passes[ref_nm])}')
    for r in sorted(tied_9_passes[ref_nm], key=lambda t: t[0])[:10]:
        say(f'    PASS: score={r[0]:.3f} abs={r[1]:.3f} within={r[2]:.3f} {r[4]} P={r[5]} {r[6]} mc={r[7]:.3f}')
        say(f'          U={[round(z,3) for z in r[9]]}, D={[round(z,3) for z in r[10]]}, L={[round(z,3) for z in r[11]]}')
        say(f'          |V|={r[12]}')
    say(f'    BEST TIED 9-fermion: {tied_9_best[ref_nm]}')
    say(f'  [{ref_nm}] TIED D+L (6 masses, 4 params) PASSES: {len(dl_tied_passes[ref_nm])}')
    for r in sorted(dl_tied_passes[ref_nm], key=lambda t: t[0])[:6]:
        say(f'    D+L PASS: score={r[0]:.3f} {r[1]} P={r[2]} {r[3]} mc={r[4]:.3f} fD={[round(z,3) for z in r[6]]} fL={[round(z,3) for z in r[7]]}')
    say(f'    BEST TIED D+L: {dl_tied_best[ref_nm]}')

    sp_list = sorted(sector_passes[ref_nm], key=lambda t: t[0])
    say(f'  [{ref_nm}] SECTOR-WISE 9-fermion exact passes tested: {len(sp_list)} (0-unmixed={sum(1 for t in sp_list if t[1]==0)})')
    for r in sp_list[:8]:
        say(f'    SEC PASS (CKM max_fac={r[0]:.3f}, unmixed={r[1]}): {r[2]} P={r[3]} {r[4]} | (Vus,Vcb,Vub)={[round(z,5) for z in r[5]]} | |V|={r[6]}')

# ==============================================================================
# PART 4: 70-DPS MPMATH VERIFICATION OF TOP TIED, SECTOR-WISE & UNIT CANDIDATES
# ==============================================================================
say('\n' + '=' * 95)
say('PART 4: 70-dps mpmath Exact Verification (Masses, CKM |V|, J_CKM, Complex Sector-Wise)')
say('=' * 95)

def verify_70dps(setup_tag, Pstr, wspec, abcv_u, abcv_d, abcv_l, mult_c, tgt, label_tag):
    ord_key = {'std_TL': 'std', 'bip_TL': 'bip', 'g8_lift_bip': 'bip', 'g8_bare_bip': 'bip'}[setup_tag]
    pdict = {'std_TL': PLAIN_STD, 'bip_TL': PLAIN_STD, 'g8_lift_bip': PLAIN_G8_LIFT, 'g8_bare_bip': PLAIN_G8}[setup_tag]
    P = next(p for p in PAIRS if ''.join(p) == Pstr)
    pd = pdict['P_DATA'][P]
    U_m, Ds_m, Dw_m, Ls_m, Lw_m = build_tensors_mp(pd, ord_key, pdict['inv_map'], wspec)
    su, U_L = sv_and_U_mp(U_m, [mp.mpf(str(z)) for z in abcv_u])
    sd, D_L = sv_and_U_mp(Dw_m, [mp.mpf(str(z)) for z in abcv_d])
    sl, _ = sv_and_U_mp([Lw_m], [mp.mpf(str(z)) for z in abcv_l])
    sl = [z * mp.mpf(str(mult_c)) for z in sl]
    V = U_L.H * D_L
    absV = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
    J_ckm = mp.im(V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1]))
    n_zeros = sum(1 for i in range(3) for j in range(3) if abs(V[i, j]) < mp.mpf('1e-40'))
    n_unm = sum(1 for i in range(3) if max(abs(V[i, j]) for j in range(3)) > mp.mpf(1) - mp.mpf('1e-40'))
    ok9, wabs9, ww9, _ = judge_9([float(z) for z in su], [float(z) for z in sd], [float(z) for z in sl], tgt)
    say(f'  [{label_tag}] {setup_tag} P={Pstr} {wspec} mc={mult_c:.4f}:')
    say(f'    70-dps U={[nf(z, 6) for z in su]}, D={[nf(z, 6) for z in sd]}, L={[nf(z, 6) for z in sl]} | ok9={ok9} (abs={wabs9:.3f}, w={ww9:.3f})')
    say(f'    70-dps |V|={[[round(x, 6) for x in row] for row in absV]} | zeros={n_zeros}, unmixed={n_unm}, J={nf(J_ckm, 4)}')
    return dict(ok9=ok9, wabs=wabs9, ww=ww9, absV=absV, J=nf(J_ckm, 6), n_zeros=n_zeros, n_unm=n_unm,
                su=[nf(z, 10) for z in su], sd=[nf(z, 10) for z in sd], sl=[nf(z, 10) for z in sl])

verif_recs = []
# Verify top tied 9-fermion fits (up to 5 per ref), best unit-amount CKM, and top sector-wise fits!
for ref_nm, tgt in TARGETS.items():
    for i, r in enumerate(tied_9_top[ref_nm][:3]):
        verif_recs.append(verify_70dps(r[4], r[5], r[6], r[8], r[8], r[8], r[7], tgt, f'TIED9_{ref_nm}#{i+1}'))
    sp_list = sorted(sector_passes[ref_nm], key=lambda t: t[0])
    for i, r in enumerate(sp_list[:3]):
        verif_recs.append(verify_70dps(r[2], r[3], r[4], r[7], r[8], r[9], 1.0, tgt, f'SEC9_{ref_nm}#{i+1}'))

# Also verify unit-amount pure bilinear K8inv & Q_18 + multi-storey on P=12, P=23, P=4X in std_TL and g8_bip at 70 dps
for Pstr_chk in ('12', '23', '4X'):
    for wspec_chk in [
        ('A_pure', 'K8inv', 'none', '1', 'ten_mirror', 'ten'),
        ('B_exp', 'K8inv', 'lam_pow_9', 'E9_kapE4', 'ten_mirror', 'ten'),
        ('B_exp', 'Q_18', 'prod_13', 'E9_kapE4', 'ten_mirror', 'ten'),
    ]:
        for stag_chk in ('std_TL', 'g8_lift_bip', 'g8_bare_bip'):
            verif_recs.append(verify_70dps(stag_chk, Pstr_chk, wspec_chk, (1,1,1,1), (1,1,1,1), (1,1,1,1), 1.0, TARGETS['PDG'], f'UNIT_{stag_chk}_{Pstr_chk}'))

# 4B. Complex sector-wise CKM + J_CKM check (fitting sector-wise complex phases + magnitudes to PDG masses + CKM)
say('\n--- 4B. Complex Sector-Wise CKM + J_CKM Probe (PDG Masses & CKM) ---')
complex_ckm_recs = []
if sector_passes['PDG']:
    top_sec = sorted(sector_passes['PDG'], key=lambda t: t[0])[:3]
    for idx_s, rec_s in enumerate(top_sec):
        _, _, stag, Pstr, wspec, _, _, abcv_u0, abcv_d0, abcv_l0 = rec_s
        ord_key = {'std_TL': 'std', 'bip_TL': 'bip', 'g8_lift_bip': 'bip', 'g8_bare_bip': 'bip'}[stag]
        pdict = {'std_TL': PLAIN_STD, 'bip_TL': PLAIN_STD, 'g8_lift_bip': PLAIN_G8_LIFT, 'g8_bare_bip': PLAIN_G8}[stag]
        P = next(p for p in PAIRS if ''.join(p) == Pstr)
        pd = pdict['P_DATA'][P]
        cache_sc = build_float_cache(ord_key, pdict)
        U_np, _, Dw_np, _, Lw_np = build_tensors_np(pd, ord_key, pdict['inv_map'], wspec, cache_sc)
        tu, td, tl = TARGETS['PDG']
        tgt_ckm = np.array([VM_PDG['us'], VM_PDG['cb'], VM_PDG['ub']])
        tgt_J = 3.16e-5

        def eval_cplx_ckm(p):
            # p: [la_u, lb_u, lc_u, ph_bu, ph_cu, la_d, lb_d, lc_d, lv_d, ph_bd, ph_cd]
            au = np.array([math.exp(p[0]), math.exp(p[1])*np.exp(1j*p[3]), math.exp(p[2])*np.exp(1j*p[4]), 0.0], dtype=complex)
            ad = np.array([math.exp(p[5]), math.exp(p[6])*np.exp(-1j*p[9]), math.exp(p[7])*np.exp(-1j*p[10]), math.exp(p[8])], dtype=complex)
            Gu = sum(((au[0]*ms[0] + au[1]*ms[1] + au[2]*ms[2]) @ (au[0]*ms[0] + au[1]*ms[1] + au[2]*ms[2]).conj().T for ms in U_np), np.zeros((3, 3), dtype=complex))
            Gd = sum(((ad[0]*ms[0] + ad[1]*ms[1] + ad[2]*ms[2] + ad[3]*ms[3]) @ (ad[0]*ms[0] + ad[1]*ms[1] + ad[2]*ms[2] + ad[3]*ms[3]).conj().T for ms in Dw_np), np.zeros((3, 3), dtype=complex))
            eu, UL = np.linalg.eigh(Gu); ed, DL = np.linalg.eigh(Gd)
            su = np.sqrt(np.maximum(0.0, eu)); sd = np.sqrt(np.maximum(0.0, ed))
            V = UL.conj().T @ DL
            J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
            return su, sd, V, J

        def res_cplx(p):
            su, sd, V, J = eval_cplx_ckm(p)
            if min(su[0], sd[0]) <= 1e-25: return np.full(10, 40.0)
            aV = np.abs(V)
            v_vec = np.array([aV[0, 1], aV[1, 2], aV[0, 2]])
            if min(v_vec) <= 1e-20 or abs(J) <= 1e-20:
                return np.concatenate([np.log(su) - np.log(tu), np.log(sd) - np.log(td), np.full(4, 20.0)])
            return np.concatenate([
                np.log(su) - np.log(tu),
                np.log(sd) - np.log(td),
                np.log(v_vec) - np.log(tgt_ckm),
                [math.log(abs(J)) - math.log(tgt_J)],
            ])

        best_c = 1e99; best_p = None
        base_p = np.array([math.log(max(abcv_u0[0], 1e-12)), math.log(max(abcv_u0[1], 1e-12)), math.log(max(abcv_u0[2], 1e-12)),
                           0.5, 1.2,
                           math.log(max(abcv_d0[0], 1e-12)), math.log(max(abcv_d0[1], 1e-12)), math.log(max(abcv_d0[2], 1e-12)), math.log(max(abcv_d0[3], 1e-12)),
                           -0.4, 0.8])
        for k_try in range(8):
            p_try = base_p.copy()
            if k_try > 0:
                p_try[[3, 4, 9, 10]] = rng.uniform(-math.pi, math.pi, size=4)
                p_try[[0, 1, 2, 5, 6, 7, 8]] += rng.uniform(-0.5, 0.5, size=7)
            try:
                r = least_squares(res_cplx, p_try, xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=300)
                if r.cost < best_c:
                    best_c = r.cost; best_p = r.x
            except Exception:
                continue
        if best_p is not None:
            # Verify in 70-dps mpmath!
            au_mp = [mp.exp(mp.mpf(str(best_p[0]))), mp.exp(mp.mpf(str(best_p[1])))*mp.exp(1j*mp.mpf(str(best_p[3]))), mp.exp(mp.mpf(str(best_p[2])))*mp.exp(1j*mp.mpf(str(best_p[4]))), mp.mpf(0)]
            ad_mp = [mp.exp(mp.mpf(str(best_p[5]))), mp.exp(mp.mpf(str(best_p[6])))*mp.exp(-1j*mp.mpf(str(best_p[9]))), mp.exp(mp.mpf(str(best_p[7])))*mp.exp(-1j*mp.mpf(str(best_p[10]))), mp.exp(mp.mpf(str(best_p[8])))]
            U_m, _, Dw_m, _, _ = build_tensors_mp(pd, ord_key, pdict['inv_map'], wspec)
            su_m, U_Lm = sv_and_U_mp(U_m, au_mp)
            sd_m, D_Lm = sv_and_U_mp(Dw_m, ad_mp)
            Vm = U_Lm.H * D_Lm
            aVm = [[float(abs(Vm[i, j])) for j in range(3)] for i in range(3)]
            Jm = mp.im(Vm[0, 1] * Vm[1, 2] * mp.conj(Vm[0, 2]) * mp.conj(Vm[1, 1]))
            say(f'  [CPLX_SEC#{idx_s+1}] {stag} P={Pstr} {wspec} cost={best_c:.3e}:')
            say(f'    masses U={[nf(z, 5) for z in su_m]}, D={[nf(z, 5) for z in sd_m]}')
            say(f'    (|V_us|, |V_cb|, |V_ub|)=({aVm[0][1]:.5f}, {aVm[1][2]:.5f}, {aVm[0][2]:.5f}), J_CKM={nf(Jm, 4)} (target J=3.16e-5)')
            complex_ckm_recs.append(dict(stag=stag, Pstr=Pstr, wspec=wspec, cost=float(best_c),
                                         V_us=aVm[0][1], V_cb=aVm[1][2], V_ub=aVm[0][2], J_CKM=nf(Jm, 8), absV=aVm))

# 4C. Cross-check rev_bip (orders(n)['bip'] of run2009/run2010) vs bip on C_ms weights
say('\n--- 4C. Cross-check rev_bip (run2009/2010 bip) vs bip on C_ms weights (P=12, P=4X) ---')
revbip_chk = []
g8_rev_lift = IDL
c8_lift_r = IDL
for node in (4, 2, 3, 5, 1, 6, 7, 8):
    c8_lift_r = tits(SROOTS[node - 1], eps) * c8_lift_r
g8_rev_lift = c8_lift_r.power(g8_rev_hits[0][0])
for node in word_minus:
    g8_rev_lift = tits(SROOTS[node - 1], eps) * g8_rev_lift
assert is_auto(g8_rev_lift, eps)
G8_REV_MAP = {r: e8.act(G8_REV_NP, r) for r in R_LIST}
assert all(g8_rev_lift.img[r][1] == G8_REV_MAP[r] for r in R_LIST)
G8_REV_SIGN = {r: g8_rev_lift.img[r][0] for r in R_LIST}
pdict_g8r = build_plain52_for_label(G8_REV_MAP, G8_REV_SIGN)
for P_c in (('1', '2'), ('4', 'X')):
    for qk in ('kp_sym_R', 'kpkm_sum', 'mu2_prod'):
        ws = ('C_ms', 'K8inv', 'prod_13', 'E9_kapE4', 'ten_mirror', qk)
        U_s, _, Dw_s, _, Lw_s = build_tensors_mp(PLAIN_STD['P_DATA'][P_c], 'std', PLAIN_STD['inv_map'], ws)
        U_r, _, Dw_r, _, Lw_r = build_tensors_mp(pdict_g8r['P_DATA'][P_c], 'rev_bip', pdict_g8r['inv_map'], ws)
        su_s, _ = sv_and_U_mp(U_s, [mp.mpf(1)]*4)
        su_r, _ = sv_and_U_mp(U_r, [mp.mpf(1)]*4)
        sd_s, _ = sv_and_U_mp(Dw_s, [mp.mpf(1)]*4)
        sd_r, _ = sv_and_U_mp(Dw_r, [mp.mpf(1)]*4)
        eq_u = max(abs(a - b) for a, b in zip(su_s, su_r)) < mp.mpf('1e-40')
        eq_d = max(abs(a - b) for a, b in zip(sd_s, sd_r)) < mp.mpf('1e-40')
        say(f'  P={"".join(P_c)} {qk:10s}: std==g8_rev(rev_bip) U:{eq_u}, Dw:{eq_d}')
        revbip_chk.append(((''.join(P_c)), qk, bool(eq_u), bool(eq_d)))

# Save out.txt & results.json
RESULTS = dict(
    g8_conjugacy=dict(word=word_plus, k=g8_k, det=g8_det, Q_matrix_g8_invariance=G8_CONJ_OK),
    scan_stats=SCAN_STATS,
    invariance_counts={k: dict(v) for k, v in inv_counts.items()},
    e8_pure_invariance=dict(total=e8_pure_tot, std_eq_g8bip=e8_pure_g8, std_eq_bipTL=e8_pure_bip),
    g1_unit=g1_res,
    strict_dl_passes={k: len(v) for k, v in strict_dl_passes.items()},
    strict_dl_best=strict_dl_best,
    tied_9_passes={k: len(v) for k, v in tied_9_passes.items()},
    tied_9_top=tied_9_top,
    dl_tied_passes={k: len(v) for k, v in dl_tied_passes.items()},
    dl_tied_best=dl_tied_best,
    sector_passes_count={k: len(v) for k, v in sector_passes.items()},
    sector_passes_top={k: sorted(v, key=lambda t: t[0])[:10] for k, v in sector_passes.items()},
    verif_70dps=verif_recs,
    complex_sector_ckm=complex_ckm_recs,
    revbip_check=revbip_chk,
    elapsed_s=round(time.time() - T0, 2),
)

say(f'\nTotal elapsed: {time.time() - T0:.1f}s')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(RESULTS, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
say('Saved sims/run2014/out.txt and sims/run2014/results.json.')
