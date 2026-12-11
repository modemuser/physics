"""Run 2016: Two clean probes on where the 10^2-10^5 generation jump comes from.

Probe 1: Intrinsic turn-count and canonical integer distances d(a, b) on mass triangles a + b + h = 0:
  - min c_8-tick separation inside/across orbits, min W-tick separation inside/across rings,
  - Weyl distance (Coxeter reflection word length in W(E8) and affine W(E9)),
  - inner-product hop length (ip=+1), root-height jump |ht(a)-ht(b)|, day-sum jump |f(a)-f(b)|,
  - storey jump |s(a)-s(b)| and mirror-storey jump |N(a)-N(b)| (N in {3,4,6,9,13,18,25,38}),
  - E38 rapidity turn gap (for comparison with CRY-1760's tau/e = 29.000 turns).
  Check whether any structural distance hits ~29 turns, and test lambda_n^(+-d(a,b)) on plain 5-2
  and older 4x4 / 3x3 tables across standard, bipartite, and g_8-conjugated bipartite.

Probe 2: Older-label 4x4 Copy-4 seesaw / heavy-state decoupling:
  Keep all 4 older copies (1, 2, 3, 4 at storeys 6, 7, 8, 8; mirrors E18, E25, E38, E38)
  with Copy 4 weighted heavier by structural scales (E38 norm, 1711/370, det K8=1711, kappa_max,
  lambda_38^15, lambda_38^29, etc., NOT arbitrary fits).
  Compute exact 3x3 Schur complement M_eff = M_{3x3} - M_{31} M_{44}^-1 M_{13} and light 3 singular
  values of the full 4x4 matrices across u, d (3 colours + trace), e + CKM.
  Check whether integrating out Copy 4 generates exponential 3-gen ratios and splits leptons from down.

Exact arithmetic: sympy Rationals, integer matrices, Z[lambda_n] / Salem factor; 70-dps mpmath for
SVD/eigsy and display. Measured values from sims/run1926/pdg/*.json ONLY in Section 3 (guide last).
src/python/physics/ strictly read-only. Writes only inside sims/run2016/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools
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

# Load run1968 preamble (read-only, up to first output line) for bracket eps, Tits, sectors, tick labels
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
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R_IDX = {r: i for i, r in enumerate(R_LIST)}
C8 = Matrix(e8.CARTAN.tolist())
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]
PAIRS_M1 = [(a, b) for a in R_LIST for b in R_LIST if e8.inner(a, b) == -1]
assert len(PAIRS_M1) == 240 * 56

# ==============================================================================
# PART 0: Exact E8 / E9 / E_n operators, Salem lambdas, kappa_max, g_8 conjugator
# ==============================================================================
say("Run 2016: Probe 1 (Intrinsic distances & lambda_n^+-d) + Probe 2 (Older 4x4 Copy-4 seesaw)")
say("Exact arithmetic: sympy Rationals & integer matrices; 70-dps mpmath for eigsy/SVD/display.")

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

def salem_lambda(n):
    """Exact Salem factor & 70-dps lambda_n of c_n = tick(std) then s_10..s_n."""
    CN = Matrix(spacetime.cartan(n))
    k = n - 8
    L = spacetime.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8):
        Bm[i, i] = 1
    for j in range(k):
        for i in range(n):
            Bm[i, 8 + j] = L[j][i]
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = Bi * (sp.eye(n) - e * (e.T * CN)) * Bm
    M = sp.eye(n)
    for i in list(std_order_tick()) + list(range(10, n + 1)):
        M = Sx[9 if i == 0 else i] * M
    P = Poly(M.charpoly(x_sym).as_expr(), x_sym)
    fac = sp.factor_list(P.as_expr())[1]
    sal = []
    for f, e in fac:
        fp = Poly(f, x_sym)
        rts = fp.nroots(n=30)
        if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts):
            sal.append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]
    S_coeffs = [int(c) for c in reversed(Sp.all_coeffs())]
    def ev(z):
        return mp.polyval([mp.mpf(c) for c in reversed(S_coeffs)], z)
    r0 = max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20)
    lam = mp.findroot(ev, mp.mpf(r0), tol=mp.mpf(10)**(-62))
    return lam, Sp

LAM = {}
for n_st in (12, 13, 18, 25, 38):
    lam_val, sp_poly = salem_lambda(n_st)
    LAM[n_st] = lam_val
    say(f"  lambda_{n_st} = {nf(lam_val, 22)}  (Salem deg {sp_poly.degree()})")

# Build E8/E9 operators for standard & bipartite + g_8 simultaneous conjugator (from run2007)
c8_std = coxeter_cartan(C8, std_order_N(8))
W_std = Matrix(tick.tick_matrix(std_order_tick()).tolist())
c8_bip = coxeter_cartan(C8, bip_order_N(8))
W_bip = Matrix(tick.tick_matrix(bip_order_tick()).tolist())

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

h_plus, _ = find_e8_conjugator(std_order_N(8), bip_order_N(8))
b_std = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
b_bip = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
g8 = None
g8_word = None
for k in range(30):
    gc = h_plus * (c8_std ** k)
    if gc * c8_std * gc.inv() == c8_bip and gc * W_std * gc.inv() == W_bip and gc * b_std == b_bip:
        g8 = gc
        # gc = h_plus * c8_std^k applies c8_std^k first (right), then h_plus (left)
        _, h_word = find_e8_conjugator(std_order_N(8), bip_order_N(8))
        g8_word = list(std_order_N(8)) * k + list(h_word)
        break
assert g8 is not None and (g8.T * C8 * g8 == C8)
g8_np = np.array(g8.tolist(), dtype=np.int64)
g8_map = {r: e8.act(g8_np, r) for r in R_LIST}
assert len(set(g8_map.values())) == 240

# Build exact Tits lift g8_tilde in Aut(E8) from simple-root reflections in g8_word
# Note: g8 = s_{i_m} ... s_{i_1} (applied right-to-left: g8_word[0] first)
g8_tits = IDL
for node_i in g8_word:
    alpha_i = tuple(1 if j == node_i - 1 else 0 for j in range(8))
    g8_tits = tits(alpha_i, eps) * g8_tits
assert is_auto(g8_tits, eps)
assert all(g8_tits.img[r][1] == g8_map[r] for r in R_LIST)
g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}
# Verify Lie bracket identity: eta(a)*eta(b)*eps(g8(a), g8(b))*sgm(g8(h)) == eta(h)*eps(a,b)*sgm(h)
assert all(
    g8_eta[a] * g8_eta[b] * eps(g8_map[a], g8_map[b]) * sgm(eps, g8_map[h]) == g8_eta[h] * eps(a, b) * sgm(eps, h)
    for (a, b) in PAIRS_M1 for h in (e8.neg(add(a, b)),)
)
say(f"  Verified exact g8 in W(E8) (det={int(g8.det())}) and Tits lift g8_tilde in Aut(E8): bracket cocycle identity holds on all 13,440 triangles.")

def build_Q_pocket(N, parts, order_fn):
    CN = Matrix(spacetime.cartan(N))
    MN = coxeter_cartan(CN, order_fn(N))
    pol = sp.prod([sp.cyclotomic_poly(m, x_sym) for m in parts])
    B = intbasis(polyat(pol, MN))
    G = B * CN * B.T
    PR = B.T * G.inv() * B * CN
    Q = (CN * PR)[:8, :8]
    assert Q == Q.T
    return Q

def build_order_ops(ord_name):
    order_fn = std_order_N if ord_name == 'standard' else bip_order_N
    w_ord = std_order_tick() if ord_name == 'standard' else bip_order_tick()
    c8 = coxeter_cartan(C8, order_fn(8))
    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8)) / sp.Integer(1711)
    assert K8 * K8_inv == sp.eye(8)
    Q38 = C8 * K8_inv
    Q_chain = C8 - Q38
    Q_K8 = C8 * K8
    Q18 = build_Q_pocket(18, [12], order_fn)
    Q25 = build_Q_pocket(25, [18], order_fn)
    W = Matrix(tick.tick_matrix(w_ord).tolist())
    b_day = tick.day_vector(w_ord)
    def to_fr(M):
        return [[Fr(int(sp.numer(M[i, j])), int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)]
    FM = {'K8inv': to_fr(Q38), 'chain': to_fr(Q_chain), 'K8': to_fr(Q_K8), 'E18': to_fr(Q18), 'E25': to_fr(Q25)}
    def pair_fr(mat, a, b):
        return sum(a[i] * mat[i][j] * b[j] for i in range(8) if a[i] for j in range(8) if b[j])
    root_n38 = {r: pair_fr(FM['K8inv'], r, r) for r in R_LIST}
    root_n18 = {r: pair_fr(FM['E18'], r, r) for r in R_LIST}
    root_n25 = {r: pair_fr(FM['E25'], r, r) for r in R_LIST}
    root_k8 = {r: pair_fr(FM['K8'], r, r) for r in R_LIST}
    return dict(ord_name=ord_name, c8=c8, W=W, b_day=b_day, FM=FM, pair_fr=pair_fr,
                root_n38=root_n38, root_n18=root_n18, root_n25=root_n25, root_k8=root_k8)

OPS = {nm: build_order_ops(nm) for nm in ('standard', 'bipartite')}

# Exact E38 rapidities y_38(r) for comparison with CRY-1760's 29 turns
def compute_y38_turns(ord_name):
    n = 38
    k = 30
    CN = Matrix(spacetime.cartan(n))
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
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x_sym).as_expr(), x_sym)
    fac = sp.factor_list(P.as_expr())[1]
    cyc, sal = [], []
    for f, e in fac:
        fp = sp.Poly(f, x_sym); rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    Sp = sal[0][0]; S = [int(c) for c in reversed(Sp.all_coeffs())]; d = len(S) - 1
    Cy = sp.Poly(1, x_sym)
    for f, e in cyc: Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))): pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    lam = LAM[38]; mu_ = 1 / lam
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x_sym), Sp.as_expr(), x_sym)
    Dc = [int(c) for c in reversed(sp.Poly(Dp, x_sym).all_coeffs())]; Dc = Dc + [0] * (d - len(Dc))
    def evp(c_list, z): return mp.polyval([mp.mpf(int(c)) for c in reversed(c_list)], z)
    Dp_v, Dm_v = evp(Dc, lam), evp(Dc, mu_)
    ll = mp.log(lam)
    y_turns = {}
    for r in R_LIST:
        num_r = [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)]
        kp_r = evp(num_r, lam) / Dp_v
        km_r = evp(num_r, mu_) / Dm_v
        y_turns[r] = mp.log(abs(kp_r / km_r)) / (2 * ll)
    return y_turns

Y38_TURNS = {nm: compute_y38_turns(nm) for nm in ('standard', 'bipartite')}

# Root structural scales at E38
t1_mp = 2 * mp.cos(2 * mp.pi / 30)
KAPPA_MAX = 2 * t1_mp**2 + 4 * t1_mp + 5
say(f"  E38 scales: kappa_max = {nf(KAPPA_MAX, 14)}, lambda_38^15 = {nf(LAM[38]**15, 12)}, lambda_38^29 = {nf(LAM[38]**29, 12)}, det(K8)=1711, 1711/370={1711/370:.6f}")

# ==============================================================================
# Build Plain 5-2 and Older 4-Copy mass table structures (from run2008)
# ==============================================================================
PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])
COLS3 = sorted(set(ckey(r) for r in R_LIST if TL[r].kind == 'Q'))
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
EC = sorted([r for r in R_LIST if TL[r].kind == 'e^c'], key=lambda r: IDX[places(r)[0]])
LM = sorted([r for r in R_LIST if TL[r].kind == 'L' and TL[r].charge == -1], key=lambda r: [IDX[p] for p in places(r)])
L0 = {places(r): r for r in R_LIST if TL[r].kind == 'L' and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}

def build_plain52(P):
    Pc = [p for p in PN if p not in P]
    Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
    def get_by_places(pool, tlist):
        out = []
        for pl in tlist:
            cand = [r for r in pool if places(r) == (pl if isinstance(pl, tuple) else (pl,))]
            assert len(cand) == 1
            out.append(cand[0])
        return out
    ec_3 = get_by_places(EC, Pc); lm_3 = get_by_places(LM, Pc_pairs); lm_4 = lm_3 + get_by_places(LM, [P])
    qu_3 = [get_by_places(QUc[c], Pc) for c in range(3)]
    uc_3 = [get_by_places(UCc[c], Pc) for c in range(3)]
    qd_3 = [get_by_places(QDc[c], Pc) for c in range(3)]
    dc_3 = [get_by_places(DCc[c], Pc_pairs) for c in range(3)]
    dc_4 = [dc_3[c] + get_by_places(DCc[c], [P]) for c in range(3)]
    def mk(rows, cols, is_lep, allowed_H):
        ent = []
        for i, a in enumerate(rows):
            for j, b in enumerate(cols):
                if e8.inner(a, b) == -1:
                    h = e8.neg(add(a, b))
                    if h in allowed_H:
                        L_r, R_r = (b, a) if is_lep else (a, b)
                        ent.append((i, j, a, b, L_r, R_r, h))
        return ent
    H_up = {LB0[pr] for pr in Pc_pairs}
    H_ds = {L0[P]}
    H_dw = {L0[P]} | {L0[pr] for pr in Pc_pairs}
    return dict(P=P, Pstr=''.join(P),
                up=[mk(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
                dn_strict=[mk(qd_3[c], dc_3[c], False, H_ds) for c in range(3)],
                dn_wide=[mk(qd_3[c], dc_4[c], False, H_dw) for c in range(3)],
                lep_strict=mk(ec_3, lm_3, True, H_ds),
                lep_wide=mk(ec_3, lm_4, True, H_dw))

PLAIN52 = {P: build_plain52(P) for P in PAIRS}

# Older 4 copies
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in R_LIST:
    l = OL[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo_old: Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old: Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)
dcols_old = sorted({colw(OL[r]) for r in Lo_old['d']})
ucols_old = sorted({colw(OL[r]) for r in Lo_old['u']})
assert dcols_old == ucols_old
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in ucols_old]
def partner_old(left_list, right_pool):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in right_pool if OL[b].generation == g and any(e8.neg(add(a, b)) in R_SET for a in left_list)]
        assert len(cand) == 1
        out.append(cand[0])
    return out
DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]
# Verify u/d weak doublet alignment across copies 1..4 in every colour
for c in range(3):
    diffs_ud = {sub(Uo_4[c][i], Do_4[c][i]) for i in range(4)}
    assert len(diffs_ud) == 1 and next(iter(diffs_ud)) == (0, 1, 0, 0, 0, 0, 0, 0), diffs_ud
say("  Verified: Uo_4[c][i] - Do_4[c][i] == alpha_2 identically across all 4 copies and 3 colours (CKM basis aligned).")

def build_older_entries(rows, cols):
    ent = []
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if e8.inner(a, b) == -1:
                h = e8.neg(add(a, b))
                if h in R_SET:
                    ent.append((i, j, a, b, a, b, h))
    return ent

OLD_ENTRIES = dict(
    e=build_older_entries(Eo_4, ECo_4),
    d=[build_older_entries(Do_4[c], DCo_4[c]) for c in range(3)],
    u=[build_older_entries(Uo_4[c], UCo_4[c]) for c in range(3)],
)

# Bracket sign helper:
#  mode='std': eps(a,b)*sgm(h)
#  mode='g8_nococy': eps(g8 a, g8 b)*sgm(g8 h) (root map g8 without Tits signs eta(h) on Higgs)
#  mode='g8_tits': eta(a)*eta(b)*eta(h)*eps(g8 a, g8 b)*sgm(g8 h) (full Aut(E8) Tits lift g8_tilde)
def bracket_sign(a, b, h, sign_mode='std'):
    if sign_mode == 'g8_nococy':
        ag, bg, hg = g8_map[a], g8_map[b], g8_map[h]
        return eps(ag, bg) * sgm(eps, hg)
    if sign_mode == 'g8_tits':
        ag, bg, hg = g8_map[a], g8_map[b], g8_map[h]
        return g8_eta[a] * g8_eta[b] * g8_eta[h] * eps(ag, bg) * sgm(eps, hg)
    return eps(a, b) * sgm(eps, h)

# ==============================================================================
# PROBE 1: Intrinsic Turn-Count and Canonical Integer Distances on Mass Triangles
# ==============================================================================
say("\n" + "=" * 95)
say("PROBE 1: Intrinsic Turn-Count & Canonical Integer Distances d(a, b) on Mass Triangles")
say("=" * 95)

# Precompute W(E8) Coxeter reflection distance d_Weyl and affine W(E9) reflection distance d_Weyl_aff
def compute_reflection_distances(gens):
    adj = [[R_IDX[e8.act(g, r)] for g in gens] for r in R_LIST]
    dist = np.full((240, 240), -1, dtype=np.int32)
    for src in range(240):
        d = dist[src]
        d[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du
                    q.append(v)
    assert (dist >= 0).all()
    return dist

D_WEYL8 = compute_reflection_distances(e8.S[1:9])
D_WEYL9 = compute_reflection_distances(e8.S[0:9])
say(f"  Weyl reflection distances over all 240x240 roots: max d_Weyl(E8)={int(D_WEYL8.max())}, max d_Weyl_aff(E9)={int(D_WEYL9.max())}")

# Precompute inner-product hop distance (ip = +1)
ip1_adj = [[] for _ in range(240)]
for i in range(240):
    ri = R_LIST[i]
    for j in range(i + 1, 240):
        if e8.inner(ri, R_LIST[j]) == 1:
            ip1_adj[i].append(j); ip1_adj[j].append(i)
D_IP1 = np.full((240, 240), -1, dtype=np.int32)
for src in range(240):
    d = D_IP1[src]; d[src] = 0; q = deque([src])
    while q:
        u = q.popleft(); du = d[u] + 1
        for v in ip1_adj[u]:
            if d[v] == -1: d[v] = du; q.append(v)
assert (D_IP1 >= 0).all()
assert all(D_IP1[R_IDX[a], R_IDX[b]] == 2 for a, b in PAIRS_M1)
say("  Verified exact lemma: d_{ip=+1}(a, b) == 2 on all 13,440 triangles (via -h = a + b).")

STO = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
MIR_MAP = {1: 3, 2: 4, 3: 6, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}
HT = {r: sum(r) for r in R_LIST}

def compute_order_distances(ord_name, root_map=None):
    """Compute all canonical distances between (a, b) on PAIRS_M1 (and transformed pairs if root_map is given)."""
    op = OPS[ord_name]
    c8_np = np.array(op['c8'].tolist(), dtype=np.int64)
    W_np = np.array(op['W'].tolist(), dtype=np.int64)
    b_day = op['b_day']
    # Build orbits under c8 and W
    c8_orbs = e8.orbits(c8_np)
    c8_pos = {r: (oi, k) for oi, o in enumerate(c8_orbs) for k, r in enumerate(o)}
    W_orbs = e8.orbits(W_np)
    W_pos = {r: (oi, k, len(o)) for oi, o in enumerate(W_orbs) for k, r in enumerate(o)}
    # Precompute powers c8^k(a) and W^k(a) for k = 0..29
    c8_pow = {}
    W_pow = {}
    for r in R_LIST:
        seq_c = [r]
        for _ in range(29): seq_c.append(e8.act(c8_np, seq_c[-1]))
        c8_pow[r] = seq_c
        seq_W = [r]
        for _ in range(29): seq_W.append(e8.act(W_np, seq_W[-1]))
        W_pow[r] = seq_W

    # Also shortest path in c8-augmented graph: edges r -> c8^{+-1} r (cost 1) and <u,v>=+1 (cost 1)
    c8_aug_adj = [[] for _ in range(240)]
    for i, r in enumerate(R_LIST):
        c8_aug_adj[i].append(R_IDX[c8_pow[r][1]])
        c8_aug_adj[i].append(R_IDX[c8_pow[r][29]])
        for j in ip1_adj[i]:
            c8_aug_adj[i].append(j)
    D_C8_AUG = np.full((240, 240), -1, dtype=np.int32)
    for src in range(240):
        d = D_C8_AUG[src]; d[src] = 0; q = deque([src])
        while q:
            u = q.popleft(); du = d[u] + 1
            for v in c8_aug_adj[u]:
                if d[v] == -1: d[v] = du; q.append(v)

    y38 = Y38_TURNS[ord_name]
    f_day = {r: e8.inner(r, b_day) for r in R_LIST}

    dists = {}
    for a0, b0 in PAIRS_M1:
        a = root_map[a0] if root_map else a0
        b = root_map[b0] if root_map else b0
        ia, ib = R_IDX[a], R_IDX[b]

        # 1. c8 distances
        oa, ka = c8_pos[a]
        ob, kb = c8_pos[b]
        if oa == ob:
            dk = (kb - ka) % 30
            d_c8_in = min(dk, 30 - dk)
            d_c8_in_dir = dk
        else:
            d_c8_in = None
            d_c8_in_dir = None

        ips_c8 = [e8.inner(c8_pow[a][k], b) for k in range(30)]
        pos1_k = [min(k, 30 - k) for k in range(30) if ips_c8[k] >= 1]
        d_c8_pos1 = min(pos1_k) if pos1_k else None
        max_ip_c8 = max(ips_c8)
        d_c8_peak = min(min(k, 30 - k) for k in range(30) if ips_c8[k] == max_ip_c8)
        d_c8_dir_peak = next(k for k in range(30) if ips_c8[k] == max_ip_c8)
        d_c8_aug = int(D_C8_AUG[ia, ib])

        # 2. W distances
        wa, wka, wla = W_pos[a]
        wb, wkb, wlb = W_pos[b]
        if wa == wb:
            dw = (wkb - wka) % wla
            d_W_in = min(dw, wla - dw)
            d_W_in_dir = dw
        else:
            d_W_in = None
            d_W_in_dir = None

        ips_W = [e8.inner(W_pow[a][k], b) for k in range(30)]
        pos1_W = [min(k, 30 - k) for k in range(30) if ips_W[k] >= 1]
        d_W_pos1 = min(pos1_W) if pos1_W else None
        max_ip_W = max(ips_W)
        d_W_peak = min(min(k, 30 - k) for k in range(30) if ips_W[k] == max_ip_W)
        d_W_dir_peak = next(k for k in range(30) if ips_W[k] == max_ip_W)

        # 3. Weyl, height, storey, mirror, day sum, y38 turns
        d_weyl8 = int(D_WEYL8[ia, ib])
        d_weyl9 = int(D_WEYL9[ia, ib])
        d_ht = abs(HT[a] - HT[b])
        d_sto = abs(STO[a] - STO[b])
        d_mir = abs(MIR_MAP[STO[a]] - MIR_MAP[STO[b]])
        d_f = abs(f_day[a] - f_day[b])
        d_y38 = int(mp.nint(abs(y38[a] - y38[b])))

        dists[(a0, b0)] = dict(
            d_c8_in=d_c8_in, d_c8_in_dir=d_c8_in_dir,
            d_c8_pos1=d_c8_pos1, d_c8_peak=d_c8_peak, d_c8_dir_peak=d_c8_dir_peak, d_c8_aug=d_c8_aug,
            d_W_in=d_W_in, d_W_in_dir=d_W_in_dir,
            d_W_pos1=d_W_pos1, d_W_peak=d_W_peak, d_W_dir_peak=d_W_dir_peak,
            d_weyl8=d_weyl8, d_weyl9=d_weyl9,
            d_ht=d_ht, d_sto=d_sto, d_mir=d_mir, d_f=d_f, d_y38=d_y38,
        )
    return dists

DISTS = {
    'standard': compute_order_distances('standard', None),
    'bipartite_fixed': compute_order_distances('bipartite', None),
    'bipartite_g8': compute_order_distances('bipartite', g8_map),
}
DISTS['bipartite_g8_tits'] = DISTS['bipartite_g8']

# Verify exact g8-invariance of (c8, W, b_day)-intrinsic distances!
# Note: fixed-simple d_weyl8 uses {s_1..s_8} which is NOT fixed as a set by g8 (unless generators are also g8-conjugated).
INTRINSIC_KEYS = ('d_c8_in', 'd_c8_in_dir', 'd_c8_pos1', 'd_c8_peak', 'd_c8_dir_peak', 'd_c8_aug',
                  'd_W_in', 'd_W_in_dir', 'd_W_pos1', 'd_W_peak', 'd_W_dir_peak',
                  'd_f')
for k_d in INTRINSIC_KEYS:
    assert all(DISTS['standard'][ab][k_d] == DISTS['bipartite_g8'][ab][k_d] for ab in PAIRS_M1), f"Mismatch on {k_d}"
weyl_g8_match = sum(1 for ab in PAIRS_M1 if DISTS['standard'][ab]['d_weyl8'] == DISTS['bipartite_g8'][ab]['d_weyl8'])
say(f"  VERIFIED EXACTLY: All 12 (c8, W, b)-intrinsic distances match 13,440/13,440 identically between standard and g8-conjugated bipartite!")
say(f"  Note: fixed-simple d_weyl8 (w.r.t. fixed {{s_1..s_8}}) matches on {weyl_g8_match}/13,440 under g8 (since g8 changes the simple system).")

# Check range & hits near 29 on ALL 13,440 triangles, on Plain 5-2 triangles, and on Older 4x4 triangles
PLAIN52_PAIRS = set()
for P, pd in PLAIN52.items():
    for sec in ('up', 'dn_strict', 'dn_wide'):
        for c_list in pd[sec]:
            for (_, _, a, b, _, _, _) in c_list:
                PLAIN52_PAIRS.add((a, b))
    for sec in ('lep_strict', 'lep_wide'):
        for (_, _, a, b, _, _, _) in pd[sec]:
            PLAIN52_PAIRS.add((a, b))

OLDER_PAIRS = set()
for (_, _, a, b, _, _, _) in OLD_ENTRIES['e']:
    OLDER_PAIRS.add((a, b))
for c in range(3):
    for (_, _, a, b, _, _, _) in OLD_ENTRIES['d'][c] + OLD_ENTRIES['u'][c]:
        OLDER_PAIRS.add((a, b))

DIST_NAMES = ['d_c8_in', 'd_c8_in_dir', 'd_c8_pos1', 'd_c8_peak', 'd_c8_dir_peak', 'd_c8_aug',
              'd_W_in', 'd_W_in_dir', 'd_W_pos1', 'd_W_peak', 'd_W_dir_peak',
              'd_weyl8', 'd_weyl9', 'd_ht', 'd_sto', 'd_mir', 'd_f', 'd_y38']

say("\n1a. Distance Census (min..max, and hits in [27..31], especially 29) across ALL 13,440 triangles, Plain 5-2, and Older 4x4:")
census_summary = {}
for regime in ('standard', 'bipartite_fixed', 'bipartite_g8'):
    say(f"\n--- Regime: {regime} ---")
    reg_sum = {}
    for dk in DIST_NAMES:
        vals_all = [DISTS[regime][ab][dk] for ab in PAIRS_M1 if DISTS[regime][ab][dk] is not None]
        vals_p52 = [DISTS[regime][ab][dk] for ab in PLAIN52_PAIRS if DISTS[regime][ab][dk] is not None]
        vals_old = [DISTS[regime][ab][dk] for ab in OLDER_PAIRS if DISTS[regime][ab][dk] is not None]
        h29_all = sum(1 for v in vals_all if v == 29)
        h29_p52 = sum(1 for v in vals_p52 if v == 29)
        h29_old = sum(1 for v in vals_old if v == 29)
        near29_all = {v: vals_all.count(v) for v in sorted(set(vals_all)) if 27 <= v <= 31}
        rng_all = (min(vals_all), max(vals_all)) if vals_all else None
        rng_p52 = (min(vals_p52), max(vals_p52)) if vals_p52 else None
        rng_old = (min(vals_old), max(vals_old)) if vals_old else None
        say(f"  {dk:14s}: all({len(vals_all):5d})={str(rng_all):10s} | p52({len(vals_p52):3d})={str(rng_p52):10s} | old({len(vals_old):3d})={str(rng_old):10s} | ==29 (all/p52/old)=({h29_all},{h29_p52},{h29_old}) | 27..31={near29_all}")
        reg_sum[dk] = dict(all_n=len(vals_all), all_rng=rng_all, p52_n=len(vals_p52), p52_rng=rng_p52,
                           old_n=len(vals_old), old_rng=rng_old, h29=(h29_all, h29_p52, h29_old))
    census_summary[regime] = reg_sum

# Helper for SVD spectrum of mpmath matrix / colour trace
def hermitian_evals_mp(G):
    nr = G.rows
    Gr = mp.matrix([[mp.re(G[i, j]) for j in range(nr)] for i in range(nr)])
    vals = mp.eigsy(Gr, eigvals_only=True)
    return sorted([max(mp.mpf(0), mp.re(v)) for v in vals])

def spec_mp(M_mp):
    nr, nc = M_mp.rows, M_mp.cols
    G = M_mp * M_mp.H
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v; G[j, i] = mp.conj(v)
    evals = hermitian_evals_mp(G)
    svs = [mp.sqrt(v) for v in evals]
    tol = mp.mpf(10)**(-25) * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    return dict(rank=rank, svs=svs, G=G)

def trace_spec_mp(M_list_mp):
    nr = M_list_mp[0].rows
    G = mp.zeros(nr, nr)
    for M in M_list_mp:
        G += M * M.H
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v; G[j, i] = mp.conj(v)
    evals = hermitian_evals_mp(G)
    svs = [mp.sqrt(v) for v in evals]
    tol = mp.mpf(10)**(-25) * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    return dict(rank=rank, svs=svs, G=G)

def sv_ratios(svs, rank=None):
    if rank is not None and rank < 3: return None
    if len(svs) != 3 or svs[-1] <= 0 or svs[0] <= mp.mpf(10)**(-25) * svs[-1]: return None
    return (float(svs[1] / svs[0]), float(svs[2] / svs[1]), float(svs[2] / svs[0]))

# Test lambda_n^{\pm d(a,b)} on Plain 5-2 and Older 4x4 / 3x3
# Select total-defined distances (no None on mass triangles; plus d_c8_in with 0 for across-orbit vs absent)
LIVE_DISTS = ['d_c8_pos1', 'd_c8_peak', 'd_c8_dir_peak', 'd_c8_aug',
              'd_W_pos1', 'd_W_peak', 'd_W_dir_peak',
              'd_weyl8', 'd_weyl9', 'd_ht', 'd_sto', 'd_mir', 'd_f', 'd_y38']

# Also test signed storey/height differences (separable controls) and d_c8_in (indicator: 0 if diff orbit else lambda^+-d)
say("\n1b. Testing lambda_n^(+-d(a,b)) on Plain 5-2 and Older (4x4 & 3x3) for n in (12, 38) across standard, bipartite_fixed, bipartite_g8:")
PROBE1_SPECTRA = []
PROBE1_SUMMARY = {}
SUB_3X3 = list(itertools.combinations(range(4), 3))

for regime in ('standard', 'bipartite_fixed', 'bipartite_g8', 'bipartite_g8_tits'):
    sign_mode = 'g8_nococy' if regime == 'bipartite_g8' else ('g8_tits' if regime == 'bipartite_g8_tits' else 'std')
    dmap = DISTS[regime]
    reg_out = {}
    say(f"\n--- Probe 1 Mass Tables: {regime} ---")

    for n_st in (12, 38):
        lam_n = LAM[n_st]
        for sgn_exp in (+1, -1):
            for dk in LIVE_DISTS:
                wtag = f"lam{n_st}^{'+' if sgn_exp>0 else '-'}{dk}"
                # Weight function: returns 0 if d is None (though LIVE_DISTS are mostly total)
                def w_fn(a, b, dk=dk, sgn_exp=sgn_exp, lam_n=lam_n, dmap=dmap):
                    dv = dmap[(a, b)][dk]
                    if dv is None:
                        return mp.mpf(0)
                    return lam_n ** (sgn_exp * dv)

                # --- Plain 5-2
                up_r3_c0 = 0; up_r3_all3 = 0; up_r3_tr = 0
                lep_eq_dn = 0; lep_c_dn = 0
                max_u = 0.0; max_d = 0.0; max_l = 0.0
                p52_ms_u = []; p52_ms_d = []; p52_ms_l = []

                def eval_p52(entries, nr, nc):
                    M = mp.zeros(nr, nc)
                    for (i, j, a, b, L_r, R_r, h) in entries:
                        M[i, j] += bracket_sign(a, b, h, sign_mode) * w_fn(a, b)
                    return M

                for P in PAIRS:
                    pd = PLAIN52[P]
                    U_mats = [eval_p52(pd['up'][c], 3, 3) for c in range(3)]
                    U_sp = [spec_mp(M) for M in U_mats]
                    U_tr = trace_spec_mp(U_mats)
                    D_mats = [eval_p52(pd['dn_strict'][c], 3, 3) for c in range(3)]
                    D_tr = trace_spec_mp(D_mats)
                    L_mat = eval_p52(pd['lep_strict'], 3, 3)
                    L_sp = spec_mp(L_mat)

                    if U_sp[0]['rank'] == 3: up_r3_c0 += 1
                    if all(s['rank'] == 3 for s in U_sp): up_r3_all3 += 1
                    if U_tr['rank'] == 3: up_r3_tr += 1

                    ls = L_sp['svs']; ds = D_tr['svs']
                    if all(abs(ls[i] - ds[i]) < mp.mpf(10)**(-25) * max(ls[-1], ds[-1], mp.mpf(1)) for i in range(3)):
                        lep_eq_dn += 1
                    elif ds[0] > mp.mpf(10)**(-25) * max(ds[-1], mp.mpf(1)) and ls[0] > mp.mpf(10)**(-25) * max(ls[-1], mp.mpf(1)):
                        rats = [ls[i] / ds[i] for i in range(3)]
                        if all(abs(rats[i] - rats[0]) < mp.mpf(10)**(-25) * rats[0] for i in range(3)):
                            lep_c_dn += 1

                    for ci, sp_u in enumerate(U_sp):
                        rt = sv_ratios(sp_u['svs'], sp_u['rank'])
                        if rt:
                            max_u = max(max_u, rt[2])
                            PROBE1_SPECTRA.append((regime, 'plain52_up_c', wtag, f"{pd['Pstr']}_c{ci}", [float(z) for z in sp_u['svs']], rt))
                    rt_ut = sv_ratios(U_tr['svs'], U_tr['rank'])
                    if rt_ut:
                        max_u = max(max_u, rt_ut[2])
                        PROBE1_SPECTRA.append((regime, 'plain52_up_tr', wtag, pd['Pstr'], [float(z) for z in U_tr['svs']], rt_ut))
                    rt_dt = sv_ratios(D_tr['svs'], D_tr['rank'])
                    if rt_dt:
                        max_d = max(max_d, rt_dt[2])
                        PROBE1_SPECTRA.append((regime, 'plain52_dn_tr', wtag, pd['Pstr'], [float(z) for z in D_tr['svs']], rt_dt))
                    rt_ls = sv_ratios(ls, L_sp['rank'])
                    if rt_ls:
                        max_l = max(max_l, rt_ls[2])
                        PROBE1_SPECTRA.append((regime, 'plain52_lep', wtag, pd['Pstr'], [float(z) for z in ls], rt_ls))
                    p52_ms_u.append(tuple(round(float(z), 7) for z in U_sp[0]['svs']))
                    p52_ms_d.append(tuple(round(float(z), 7) for z in D_tr['svs']))
                    p52_ms_l.append(tuple(round(float(z), 7) for z in ls))

                # --- Older 4x4 and 3x3
                def eval_old4(entries):
                    M = mp.zeros(4, 4)
                    for (i, j, a, b, _, _, h) in entries:
                        M[i, j] += bracket_sign(a, b, h, sign_mode) * w_fn(a, b)
                    return M
                ML4 = eval_old4(OLD_ENTRIES['e'])
                MD4 = [eval_old4(OLD_ENTRIES['d'][c]) for c in range(3)]
                MU4 = [eval_old4(OLD_ENTRIES['u'][c]) for c in range(3)]
                spL4 = spec_mp(ML4); spD4 = trace_spec_mp(MD4); spU4 = trace_spec_mp(MU4)
                eq_p_L4 = abs(spL4['svs'][0]-spL4['svs'][1]) < mp.mpf(10)**(-25)*max(spL4['svs'][-1],mp.mpf(1)) and abs(spL4['svs'][2]-spL4['svs'][3]) < mp.mpf(10)**(-25)*max(spL4['svs'][-1],mp.mpf(1))

                old_r3 = [0, 0, 0] # L, D_tr, U_tr
                old_max = [0.0, 0.0, 0.0]
                for tr in SUB_3X3:
                    idx = list(tr)
                    ML3 = mp.matrix([[ML4[i, j] for j in idx] for i in idx])
                    MD3 = [mp.matrix([[M[i, j] for j in idx] for i in idx]) for M in MD4]
                    MU3 = [mp.matrix([[M[i, j] for j in idx] for i in idx]) for M in MU4]
                    sL = spec_mp(ML3); sD = trace_spec_mp(MD3); sU = trace_spec_mp(MU3)
                    for k_i, sp_i, tag_i in ((0, sL, 'old3_lep'), (1, sD, 'old3_dn_tr'), (2, sU, 'old3_up_tr')):
                        if sp_i['rank'] == 3:
                            old_r3[k_i] += 1
                            rt = sv_ratios(sp_i['svs'], 3)
                            if rt:
                                old_max[k_i] = max(old_max[k_i], rt[2])
                                PROBE1_SPECTRA.append((regime, tag_i, wtag, str(tuple(i+1 for i in tr)), [float(z) for z in sp_i['svs']], rt))

                reg_out[wtag] = dict(
                    up_r3=(up_r3_c0, up_r3_all3, up_r3_tr),
                    lep_eq_dn=lep_eq_dn, lep_c_dn=lep_c_dn,
                    p52_max=(max_u, max_d, max_l),
                    old4_eqL=eq_p_L4,
                    old4_svL=[float(z) for z in spL4['svs']],
                    old3_r3=tuple(old_r3), old3_max=tuple(old_max),
                    p52_ms_u=sorted(p52_ms_u), p52_ms_d=sorted(p52_ms_d), p52_ms_l=sorted(p52_ms_l),
                )
                if n_st == 38 and regime != 'bipartite_g8_tits':
                    say(f"  {wtag:22s}: p52 up_r3={up_r3_c0}/{up_r3_all3}/{up_r3_tr}, lep=dn={lep_eq_dn}, lep=cdn={lep_c_dn}, max(U,D,L)=({max_u:.2f},{max_d:.2f},{max_l:.2f}) | old3 r3={tuple(old_r3)} max(L,D,U)=({old_max[0]:.2f},{old_max[1]:.2f},{old_max[2]:.2f})")

    PROBE1_SUMMARY[regime] = reg_out

# Check order invariance of Probe 1 multisets: standard vs bipartite_fixed vs bipartite_g8 vs bipartite_g8_tits
say("\n1c. Probe 1 Order Invariance (Plain 5-2 unordered multisets across 10 pairs P, and Older 4x4 svL):")
std_r = PROBE1_SUMMARY['standard']
bfix_r = PROBE1_SUMMARY['bipartite_fixed']
bg8_r = PROBE1_SUMMARY['bipartite_g8']
btits_r = PROBE1_SUMMARY['bipartite_g8_tits']
invar_fix = [w for w in std_r if std_r[w]['p52_ms_u'] == bfix_r[w]['p52_ms_u'] and std_r[w]['p52_ms_l'] == bfix_r[w]['p52_ms_l']]
invar_g8 = [w for w in std_r if std_r[w]['p52_ms_u'] == bg8_r[w]['p52_ms_u'] and std_r[w]['p52_ms_l'] == bg8_r[w]['p52_ms_l']]
invar_tits = [w for w in std_r if std_r[w]['p52_ms_u'] == btits_r[w]['p52_ms_u'] and std_r[w]['p52_ms_l'] == btits_r[w]['p52_ms_l']]
invar_old4_g8 = [w for w in std_r if all(abs(a-b)<1e-8 for a,b in zip(std_r[w]['old4_svL'], bg8_r[w]['old4_svL']))]
invar_old4_tits = [w for w in std_r if all(abs(a-b)<1e-8 for a,b in zip(std_r[w]['old4_svL'], btits_r[w]['old4_svL']))]
say(f"  standard vs bipartite_fixed   match (p52 multisets): {len(invar_fix)}/{len(std_r)} -> {invar_fix[:12]}")
say(f"  standard vs bipartite_g8      match (p52 multisets): {len(invar_g8)}/{len(std_r)}")
say(f"  standard vs bipartite_g8_tits match (p52 multisets): {len(invar_tits)}/{len(std_r)}")
say(f"  standard vs bipartite_g8      match (older 4x4 svL): {len(invar_old4_g8)}/{len(std_r)}")
say(f"  standard vs bipartite_g8_tits match (older 4x4 svL): {len(invar_old4_tits)}/{len(std_r)}")
diff_g8 = [w for w in std_r if w not in invar_tits]
say(f"  Weights differing between standard and bipartite_g8_tits ({len(diff_g8)}): {diff_g8[:16]} ...")

# ==============================================================================
# PROBE 2: Older-Label 4x4 Copy-4 Seesaw / Heavy-State Decoupling
# ==============================================================================
say("\n" + "=" * 95)
say("PROBE 2: Older-Label 4x4 Copy-4 Seesaw (M_eff = M_{3x3} - M_{31} M_{44}^-1 M_{13}, full 4x4, CKM)")
say("=" * 95)

# Step 2a: Exact E12 orthogonal-fusion same-copy diagonal verification (CRY-647)
# Check <a_i, b_i> == 0 for all 4 copies across e, d, u, and compute exact E12 bracket sign on (a_i + n_1, b_i + n_2)
for nm_s, L4, R4 in [('e', Eo_4, ECo_4)] + [(f'd_c{c}', Do_4[c], DCo_4[c]) for c in range(3)] + [(f'u_c{c}', Uo_4[c], UCo_4[c]) for c in range(3)]:
    ips = [e8.inner(L4[i], R4[i]) for i in range(4)]
    assert ips == [0, 0, 0, 0], (nm_s, ips)
say("  Verified: <a_i, b_i> == 0 identically for all 4 copies across e, d[0..2], u[0..2] (E12 same-copy orthogonal fusion!).")

# Compute exact E12 Chevalley cocycle sign for (a_i + n_1) and (b_i + n_2) fusing into a_i + b_i + n_1 + n_2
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
    a12 = tuple(list(a8) + [0]*4)
    b12 = tuple(list(b8) + [0]*4)
    A = tuple(u + v for u, v in zip(a12, n1_12))
    B = tuple(u + v for u, v in zip(b12, n2_12))
    H = tuple(-(u + v) for u, v in zip(A, B))
    assert sum(A[i]*C12[i,j]*A[j] for i in range(12) for j in range(12)) == 2
    assert sum(B[i]*C12[i,j]*B[j] for i in range(12) for j in range(12)) == 2
    assert sum(H[i]*C12[i,j]*H[j] for i in range(12) for j in range(12)) == 2
    return eps12(A, B) * sgm12(H)

e12_d_e = [e12_same_copy_sign(Eo_4[i], ECo_4[i]) for i in range(4)]
e12_d_d = [[e12_same_copy_sign(Do_4[c][i], DCo_4[c][i]) for i in range(4)] for c in range(3)]
e12_d_u = [[e12_same_copy_sign(Uo_4[c][i], UCo_4[c][i]) for i in range(4)] for c in range(3)]
say(f"  Exact E12 same-copy diagonal signs on (n1, n2): e={e12_d_e}, d={e12_d_d}, u={e12_d_u}")

# Also compute E8 root-pair norms on Copy 4 (and Copies 1..3) at E18, E25, E38 for structural scales
def get_copy_scales(regime):
    op_nm = 'standard' if regime == 'standard' else 'bipartite'
    op = OPS[op_nm]
    mp_map = g8_map if regime == 'bipartite_g8' else {r: r for r in R_LIST}
    # Copy 4 E38 norms n38(a), n38(b) for e, d_c0, u_c0
    def norms(L4, R4):
        return [op['root_n38'][mp_map[L4[i]]] for i in range(4)], [op['root_n38'][mp_map[R4[i]]] for i in range(4)]
    return dict(e=norms(Eo_4, ECo_4), d=norms(Do_4[0], DCo_4[0]), u=norms(Uo_4[0], UCo_4[0]))

for reg in ('standard', 'bipartite_fixed', 'bipartite_g8'):
    cs = get_copy_scales(reg)
    say(f"  [{reg}] Copy 1..4 E38 norms n38(L): e={[str(x) for x in cs['e'][0]]}, d0={[str(x) for x in cs['d'][0]]}, u0={[str(x) for x in cs['u'][0]]}")
    say(f"  [{reg}] Copy 1..4 E38 norms n38(R): e={[str(x) for x in cs['e'][1]]}, d0={[str(x) for x in cs['d'][1]]}, u0={[str(x) for x in cs['u'][1]]}")

# Build 4x4 matrices M_off for off-diagonal pairings + diagonal patterns
def build_offdiag_4x4(entries, regime, off_weight):
    op_nm = 'standard' if regime == 'standard' else 'bipartite'
    op = OPS[op_nm]
    sign_mode = 'g8_nococy' if regime == 'bipartite_g8' else ('g8_tits' if regime == 'bipartite_g8_tits' else 'std')
    mp_map = g8_map if regime in ('bipartite_g8', 'bipartite_g8_tits') else {r: r for r in R_LIST}
    M = [[mp.mpf(0)] * 4 for _ in range(4)]
    M_rat = [[Fr(0)] * 4 for _ in range(4)]
    for (i, j, a, b, _, _, h) in entries:
        sgn = bracket_sign(a, b, h, sign_mode)
        ar, br = mp_map[a], mp_map[b]
        if off_weight == 'base':
            w_r = Fr(1)
        elif off_weight == 'K8inv':
            w_r = op['pair_fr'](op['FM']['K8inv'], ar, br)
        elif off_weight == 'chain_ImK8inv':
            w_r = op['pair_fr'](op['FM']['chain'], ar, br)
        elif off_weight == 'K8':
            w_r = op['pair_fr'](op['FM']['K8'], ar, br)
        elif off_weight == 'tower_mean_mir':
            mir_i = {0: 'E18', 1: 'E25', 2: 'K8inv', 3: 'K8inv'}[i]
            mir_j = {0: 'E18', 1: 'E25', 2: 'K8inv', 3: 'K8inv'}[j]
            w_r = (op['pair_fr'](op['FM'][mir_i], ar, br) + op['pair_fr'](op['FM'][mir_j], ar, br)) / 2
        else:
            raise ValueError(off_weight)
        M_rat[i][j] += sgn * w_r
        M[i][j] += sgn * (mp.mpf(w_r.numerator) / mp.mpf(w_r.denominator))
    return M, M_rat

# Structural Copy-4 heavy scales (exact values or 70-dps mpmath)
# Also test leg-boosted seesaw (w4 on row 4 & col 4, Lambda4 on M_44)
SCALES_44 = [
    ('n38_C4_e', Fr(370, 1711), mp.mpf(370) / 1711),           # Copy 4 e E38 norm (O0)
    ('inv_n38_O0', Fr(1711, 370), mp.mpf(1711) / 370),         # 1 / n(O0)
    ('kappa_max', None, KAPPA_MAX),                             # ~20.4836
    ('tr_K8', Fr(34, 1), mp.mpf(34)),                           # 34
    ('lam38_15', None, LAM[38]**15),                            # ~68.09
    ('kappa_max_sq', None, KAPPA_MAX**2),                       # ~419.58
    ('det_K8', Fr(1711, 1), mp.mpf(1711)),                      # 1711 = 29 * 59
    ('lam38_29', None, LAM[38]**29),                            # ~3510.74
]

# Diagonal patterns for (d1, d2, d3, d4_mult):
#  - 'only4_pos': (0, 0, 0, +Lambda4)
#  - 'only4_E12sgn': (0, 0, 0, sgn_E12[3] * Lambda4)
#  - 'TH_3p1_E12': (sgn_E12[0..2]*(-1), ..., sgn_E12[3]*Lambda4)  [inspired by CRY-1007 (-1,-1,-1,3)]
#  - 'T_day_E12': (sgn_E12[0]*(-4/3), sgn_E12[1]*(-2/3), 0, sgn_E12[3]*Lambda4)
DIAG_MODES = ['only4_pos', 'only4_E12sgn', 'TH_3p1_E12', 'T_day_E12']

# Also test leg-boosted Copy 4: (w4 = 1, vs w4 = sqrt(Lambda4), vs w4 = kappa_max)
LEG_BOOSTS = [
    ('w4=1', mp.mpf(1), Fr(1)),
    ('w4=kmax', KAPPA_MAX, None),
    ('w4=lam38_15', LAM[38]**15, None),
]

def svd_left_and_svs_mp(M_mp):
    """Exact 70-dps eigendecomposition of M M^H returning (svs ascending, U_L columns ordered ascending)."""
    nr = M_mp.rows
    G = M_mp * M_mp.H
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v; G[j, i] = mp.conj(v)
    vals, vecs = mp.eigsy(G)
    # Sort ascending by eigenvalue
    order = sorted(range(nr), key=lambda k: mp.re(vals[k]))
    svs = [mp.sqrt(max(mp.mpf(0), mp.re(vals[k]))) for k in order]
    U = mp.zeros(nr, nr)
    for col_new, col_old in enumerate(order):
        for r_i in range(nr):
            U[r_i, col_new] = vecs[r_i, col_old]
    return svs, U

def trace_svd_left_and_svs_mp(M_list_mp):
    nr = M_list_mp[0].rows
    G = mp.zeros(nr, nr)
    for M in M_list_mp:
        G += M * M.H
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v; G[j, i] = mp.conj(v)
    vals, vecs = mp.eigsy(G)
    order = sorted(range(nr), key=lambda k: mp.re(vals[k]))
    svs = [mp.sqrt(max(mp.mpf(0), mp.re(vals[k]))) for k in order]
    U = mp.zeros(nr, nr)
    for col_new, col_old in enumerate(order):
        for r_i in range(nr):
            U[r_i, col_new] = vecs[r_i, col_old]
    return svs, U

def compute_ckm_3x3(Uu, Ud):
    V = Uu.H * Ud
    return [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]

def compute_ckm_4x4_light3(Uu4, Ud4):
    # Light 3 columns are indices 0, 1, 2 (since sorted ascending)
    V = Uu4[:, :3].H * Ud4[:, :3]
    return [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]

def schur_complement_mp(M4):
    M33 = mp.matrix([[M4[i, j] for j in range(3)] for i in range(3)])
    M31 = mp.matrix([[M4[i, 3]] for i in range(3)])
    M13 = mp.matrix([[M4[3, j] for j in range(3)]])
    inv44 = mp.mpf(1) / M4[3, 3]
    return M33 - (M31 * M13) * inv44

def schur_complement_rat(M4_rat):
    M33 = [[M4_rat[i][j] for j in range(3)] for i in range(3)]
    inv44 = Fr(1) / M4_rat[3][3]
    for i in range(3):
        for j in range(3):
            M33[i][j] -= M4_rat[i][3] * M4_rat[3][j] * inv44
    return M33

def det3_rat(M):
    return (M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1])
          - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
          + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]))

PROBE2_RESULTS = []
PROBE2_SPECTRA = []

# Exact check of Schur complement on 'base' + 'only4_pos' (exact rational M_eff!)
say("\n2a. Exact Rational Schur Complement Check (standard, base & K8inv & tower_mean_mir):")
for off_w in ('base', 'K8inv', 'chain_ImK8inv', 'K8', 'tower_mean_mir'):
    Me_off, Me_rat = build_offdiag_4x4(OLD_ENTRIES['e'], 'standard', off_w)
    Md_off, Md_rat = build_offdiag_4x4(OLD_ENTRIES['d'][0], 'standard', off_w)
    Mu_off, Mu_rat = build_offdiag_4x4(OLD_ENTRIES['u'][0], 'standard', off_w)
    # Test with symbolic Lambda_4 = L4_s
    L4_s = sp.Symbol('Lambda_4', nonzero=True)
    def sym_schur(M_r, d_sgn):
        M33 = sp.Matrix([[sp.Rational(M_r[i][j].numerator, M_r[i][j].denominator) for j in range(3)] for i in range(3)])
        M31 = sp.Matrix([[sp.Rational(M_r[i][3].numerator, M_r[i][3].denominator)] for i in range(3)])
        M13 = sp.Matrix([[sp.Rational(M_r[3][j].numerator, M_r[3][j].denominator) for j in range(3)]])
        return M33 - (M31 * M13) / (d_sgn * L4_s)
    Se_sym = sym_schur(Me_rat, 1); Sd_sym = sym_schur(Md_rat, 1); Su_sym = sym_schur(Mu_rat, 1)
    say(f"  {off_w:15s}: det(M_eff)(e) = {sp.factor(Se_sym.det())} | det(M_eff)(d0) = {sp.factor(Sd_sym.det())} | det(M_eff)(u0) = {sp.factor(Su_sym.det())}")

say("\n2b. Copy-4 Seesaw Sweep across regimes, off-diagonal pairings, diagonal modes, and structural scales:")
for regime in ('standard', 'bipartite_fixed', 'bipartite_g8', 'bipartite_g8_tits'):
    say(f"\n--- Probe 2 Regime: {regime} ---")
    for off_w in ('base', 'K8inv', 'chain_ImK8inv', 'K8', 'tower_mean_mir'):
        Me_base, _ = build_offdiag_4x4(OLD_ENTRIES['e'], regime, off_w)
        Md_base = [build_offdiag_4x4(OLD_ENTRIES['d'][c], regime, off_w)[0] for c in range(3)]
        MU_base = [build_offdiag_4x4(OLD_ENTRIES['u'][c], regime, off_w)[0] for c in range(3)]

        for dmode in DIAG_MODES:
            for (sc_name, sc_fr, sc_mp) in SCALES_44:
                for (wb_name, wb_mp, wb_fr) in LEG_BOOSTS:
                    # Skip redundant w4 != 1 on scales <= 34 except kappa_max & lam38_29 to keep log clean while testing all
                    if wb_name != 'w4=1' and sc_name not in ('det_K8', 'lam38_29', 'kappa_max'):
                        continue

                    def assemble_4x4(M_off, e12_sgns):
                        M4 = mp.matrix(M_off)
                        for i in range(3):
                            M4[i, 3] *= wb_mp
                            M4[3, i] *= wb_mp
                        if dmode == 'only4_pos':
                            M4[3, 3] = sc_mp
                        elif dmode == 'only4_E12sgn':
                            M4[3, 3] = e12_sgns[3] * sc_mp
                        elif dmode == 'TH_3p1_E12':
                            for i in range(3):
                                M4[i, i] = -e12_sgns[i]
                            M4[3, 3] = e12_sgns[3] * sc_mp
                        elif dmode == 'T_day_E12':
                            M4[0, 0] = e12_sgns[0] * (mp.mpf(-4) / 3)
                            M4[1, 1] = e12_sgns[1] * (mp.mpf(-2) / 3)
                            M4[2, 2] = mp.mpf(0)
                            M4[3, 3] = e12_sgns[3] * sc_mp
                        return M4

                    ML4 = assemble_4x4(Me_base, e12_d_e)
                    MD4 = [assemble_4x4(Md_base[c], e12_d_d[c]) for c in range(3)]
                    MU4 = [assemble_4x4(MU_base[c], e12_d_u[c]) for c in range(3)]

                    # Schur complements
                    ML_eff = schur_complement_mp(ML4)
                    MD_eff = [schur_complement_mp(M) for M in MD4]
                    MU_eff = [schur_complement_mp(M) for M in MU4]

                    sv_Leff, U_Leff = svd_left_and_svs_mp(ML_eff)
                    sv_Deff_c0, U_Deff_c0 = svd_left_and_svs_mp(MD_eff[0])
                    sv_Ueff_c0, U_Ueff_c0 = svd_left_and_svs_mp(MU_eff[0])
                    sv_Deff_tr, U_Deff_tr = trace_svd_left_and_svs_mp(MD_eff)
                    sv_Ueff_tr, U_Ueff_tr = trace_svd_left_and_svs_mp(MU_eff)

                    # Full 4x4 light 3 singular values
                    sv_L4, U_L4 = svd_left_and_svs_mp(ML4)
                    sv_D4_c0, U_D4_c0 = svd_left_and_svs_mp(MD4[0])
                    sv_U4_c0, U_U4_c0 = svd_left_and_svs_mp(MU4[0])
                    sv_D4_tr, U_D4_tr = trace_svd_left_and_svs_mp(MD4)
                    sv_U4_tr, U_U4_tr = trace_svd_left_and_svs_mp(MU4)

                    # Max rel diff between Schur and full 4x4 light 3
                    rel_diff_L = max(abs(sv_Leff[k] - sv_L4[k]) / max(sv_Leff[k], mp.mpf('1e-30')) for k in range(3))

                    # Check lepton = down splitting
                    lep_eq_dn_c0 = all(abs(sv_Leff[k] - sv_Deff_c0[k]) < mp.mpf(10)**(-20) * max(sv_Leff[-1], mp.mpf(1)) for k in range(3))
                    lep_eq_dn_tr = all(abs(sv_Leff[k] - sv_Deff_tr[k]) < mp.mpf(10)**(-20) * max(sv_Leff[-1], mp.mpf(1)) for k in range(3))

                    # Ratios
                    rt_L = sv_ratios(sv_Leff)
                    rt_Dc0 = sv_ratios(sv_Deff_c0)
                    rt_Dtr = sv_ratios(sv_Deff_tr)
                    rt_Uc0 = sv_ratios(sv_Ueff_c0)
                    rt_Utr = sv_ratios(sv_Ueff_tr)

                    # CKM (colour 0 and colour trace)
                    ckm_c0 = compute_ckm_3x3(U_Ueff_c0, U_Deff_c0)
                    ckm_tr = compute_ckm_3x3(U_Ueff_tr, U_Deff_tr)
                    ckm_4x4 = compute_ckm_4x4_light3(U_U4_c0, U_D4_c0)

                    tag = f"{off_w}|{dmode}|{sc_name}|{wb_name}"
                    if rt_L:  PROBE2_SPECTRA.append((regime, 'schur_lep', tag, [float(z) for z in sv_Leff], rt_L))
                    if rt_Dtr: PROBE2_SPECTRA.append((regime, 'schur_dn_tr', tag, [float(z) for z in sv_Deff_tr], rt_Dtr))
                    if rt_Utr: PROBE2_SPECTRA.append((regime, 'schur_up_tr', tag, [float(z) for z in sv_Ueff_tr], rt_Utr))
                    if rt_Dc0: PROBE2_SPECTRA.append((regime, 'schur_dn_c0', tag, [float(z) for z in sv_Deff_c0], rt_Dc0))
                    if rt_Uc0: PROBE2_SPECTRA.append((regime, 'schur_up_c0', tag, [float(z) for z in sv_Ueff_c0], rt_Uc0))

                    rec = dict(
                        regime=regime, off_w=off_w, dmode=dmode, scale=sc_name, w4=wb_name,
                        sv_Leff=[float(z) for z in sv_Leff], sv_L4=[float(z) for z in sv_L4],
                        sv_Deff_tr=[float(z) for z in sv_Deff_tr], sv_Ueff_tr=[float(z) for z in sv_Ueff_tr],
                        sv_Deff_c0=[float(z) for z in sv_Deff_c0], sv_Ueff_c0=[float(z) for z in sv_Ueff_c0],
                        rt_L=rt_L, rt_Dtr=rt_Dtr, rt_Utr=rt_Utr, rt_Dc0=rt_Dc0, rt_Uc0=rt_Uc0,
                        lep_eq_dn_c0=lep_eq_dn_c0, lep_eq_dn_tr=lep_eq_dn_tr,
                        rel_diff_schur_4x4=float(rel_diff_L),
                        ckm_c0_diag=[round(ckm_c0[i][i], 4) for i in range(3)],
                        ckm_c0=[[round(v, 4) for v in row] for row in ckm_c0],
                        ckm_tr=[[round(v, 4) for v in row] for row in ckm_tr],
                    )
                    PROBE2_RESULTS.append(rec)

                    if regime == 'standard' and sc_name in ('inv_n38_O0', 'kappa_max', 'det_K8', 'lam38_29') and dmode in ('only4_E12sgn', 'TH_3p1_E12'):
                        rL_s = f"({rt_L[0]:.2f},{rt_L[1]:.2f})" if rt_L else "rank<3"
                        rD_s = f"({rt_Dtr[0]:.2f},{rt_Dtr[1]:.2f})" if rt_Dtr else "rank<3"
                        rU_s = f"({rt_Utr[0]:.2f},{rt_Utr[1]:.2f})" if rt_Utr else "rank<3"
                        say(f"  {tag:48s}: L={rL_s:16s} Dtr={rD_s:16s} Utr={rU_s:16s} | lep=dn(c0/tr)=({lep_eq_dn_c0},{lep_eq_dn_tr}) | CKM_c0 diag={rec['ckm_c0_diag']} | d_4x4={float(rel_diff_L):.2e}")

# Check Probe 2 standard vs bipartite_g8 & bipartite_g8_tits invariance!
p2_std = {(r['off_w'], r['dmode'], r['scale'], r['w4']): r for r in PROBE2_RESULTS if r['regime'] == 'standard'}
p2_bg8 = {(r['off_w'], r['dmode'], r['scale'], r['w4']): r for r in PROBE2_RESULTS if r['regime'] == 'bipartite_g8'}
p2_btits = {(r['off_w'], r['dmode'], r['scale'], r['w4']): r for r in PROBE2_RESULTS if r['regime'] == 'bipartite_g8_tits'}
p2_bfix = {(r['off_w'], r['dmode'], r['scale'], r['w4']): r for r in PROBE2_RESULTS if r['regime'] == 'bipartite_fixed'}
p2_invar_g8 = sum(1 for k in p2_std if all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Leff'], p2_bg8[k]['sv_Leff'])) and all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Ueff_tr'], p2_bg8[k]['sv_Ueff_tr'])))
p2_invar_tits = sum(1 for k in p2_std if all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Leff'], p2_btits[k]['sv_Leff'])) and all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Ueff_tr'], p2_btits[k]['sv_Ueff_tr'])))
p2_invar_fix = sum(1 for k in p2_std if all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Leff'], p2_bfix[k]['sv_Leff'])) and all(abs(a-b)<1e-8 for a,b in zip(p2_std[k]['sv_Ueff_tr'], p2_bfix[k]['sv_Ueff_tr'])))
say(f"\n  Probe 2 invariance (sv_Leff & sv_Ueff_tr match): standard vs bipartite_fixed = {p2_invar_fix}/{len(p2_std)}; standard vs bipartite_g8 = {p2_invar_g8}/{len(p2_std)}; standard vs bipartite_g8_tits = {p2_invar_tits}/{len(p2_std)}")
# Check standard-only Probe 2 simultaneous (r1>=10 and r2>=10)
std_both = [r for r in PROBE2_RESULTS if r['regime'] == 'standard' for rt in (r['rt_L'], r['rt_Dtr'], r['rt_Utr'], r['rt_Dc0'], r['rt_Uc0']) if rt and rt[0] >= 10.0 and rt[1] >= 10.0]
say(f"  Probe 2 standard-only entries with BOTH r1>=10 & r2>=10: {len(std_both)}")
# Print full CKM sample for K8inv, K8, tower_mean_mir at det_K8 and lam38_29
for r in PROBE2_RESULTS:
    if r['regime'] == 'standard' and r['scale'] == 'lam38_29' and r['w4'] == 'w4=1' and r['dmode'] == 'only4_E12sgn' and r['off_w'] in ('base', 'K8inv', 'K8', 'tower_mean_mir'):
        say(f"  Sample CKM_c0 ({r['off_w']}): {r['ckm_c0']} | sv_L={[round(z,5) for z in r['sv_Leff']]} | sv_Dtr={[round(z,5) for z in r['sv_Deff_tr']]}")

# ==============================================================================
# SECTION 3: GUIDE LAST — PDG Comparison (sims/run1926/pdg/*.json, never fitted)
# ==============================================================================
say("\n" + "=" * 95)
say("SECTION 3: GUIDE LAST — PDG Comparison (sims/run1926/pdg/*.json; NO fitting)")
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
    p = next(walk(dd)); v = p['pdg_values'][0]
    sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    return v['value'] * sc

MEAS = {
    'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS'),
}
MEAS_RATS = {
    'up': (MEAS['c']/MEAS['u'], MEAS['t']/MEAS['c']),
    'dn': (MEAS['s']/MEAS['d'], MEAS['b']/MEAS['s']),
    'lep': (MEAS['mu']/MEAS['e'], MEAS['tau']/MEAS['mu']),
}
say(f"  PDG target ratios (m2/m1, m3/m2): up=({MEAS_RATS['up'][0]:.3f}, {MEAS_RATS['up'][1]:.3f}), dn=({MEAS_RATS['dn'][0]:.3f}, {MEAS_RATS['dn'][1]:.3f}), lep=({MEAS_RATS['lep'][0]:.3f}, {MEAS_RATS['lep'][1]:.3f})")

def fac(a, b): return max(a / b, b / a) if a > 0 and b > 0 else float('inf')

# Check Probe 1 spectra against PDG within factor 1.3 (Gate G1) and top closest
p1_hits = []; p1_best = {k: None for k in ('up', 'dn', 'lep')}
for (reg, src_k, wtag, loc, svs, rt) in PROBE1_SPECTRA:
    tkey = 'up' if 'up' in src_k else ('dn' if 'dn' in src_k else 'lep')
    t1, t2 = MEAS_RATS[tkey]
    worst = max(fac(rt[0], t1), fac(rt[1], t2))
    if worst <= 1.3:
        p1_hits.append((tkey, reg, src_k, wtag, loc, (round(rt[0], 3), round(rt[1], 3)), round(worst, 3)))
    if p1_best[tkey] is None or worst < p1_best[tkey][0]:
        p1_best[tkey] = (round(worst, 3), reg, src_k, wtag, loc, (round(rt[0], 3), round(rt[1], 3)))

say(f"\n  Probe 1 Gate G1 (within 1.3x across {len(PROBE1_SPECTRA)} rank-3 spectra): {len(p1_hits)} PASSES")
for h in p1_hits[:10]: say("    P1 PASS:", h)
for k in ('up', 'dn', 'lep'): say(f"    P1 closest ({k}): {p1_best[k]}")

# Check Probe 2 spectra against PDG within factor 1.3 (Gate G1) and top closest
p2_hits = []; p2_best = {k: None for k in ('up', 'dn', 'lep')}
for (reg, src_k, tag, svs, rt) in PROBE2_SPECTRA:
    tkey = 'up' if 'up' in src_k else ('dn' if 'dn' in src_k else 'lep')
    t1, t2 = MEAS_RATS[tkey]
    worst = max(fac(rt[0], t1), fac(rt[1], t2))
    if worst <= 1.3:
        p2_hits.append((tkey, reg, src_k, tag, (round(rt[0], 3), round(rt[1], 3)), round(worst, 3)))
    if p2_best[tkey] is None or worst < p2_best[tkey][0]:
        p2_best[tkey] = (round(worst, 3), reg, src_k, tag, (round(rt[0], 3), round(rt[1], 3)))

say(f"\n  Probe 2 Gate G1 (within 1.3x across {len(PROBE2_SPECTRA)} rank-3 spectra): {len(p2_hits)} PASSES")
for h in p2_hits[:10]: say("    P2 PASS:", h)
for k in ('up', 'dn', 'lep'): say(f"    P2 closest ({k}): {p2_best[k]}")

# Also summarize max m3/m1 reached by Probe 1 and Probe 2 per sector
for lbl, sp_list in (('Probe 1', PROBE1_SPECTRA), ('Probe 2', PROBE2_SPECTRA)):
    by_sec = defaultdict(list)
    for item in sp_list:
        src_k = item[1]
        tkey = 'up' if 'up' in src_k else ('dn' if 'dn' in src_k else 'lep')
        by_sec[tkey].append((item[-1][2], item[-1][0], item[-1][1], item))
    say(f"\n  {lbl} largest m3/m1 hierarchies (and whether m2/m1 & m3/m2 are BOTH large):")
    for tkey in ('up', 'dn', 'lep'):
        arr = sorted(by_sec[tkey], reverse=True)
        top = arr[0]
        both_big = [x for x in arr if x[1] >= 10.0 and x[2] >= 10.0]
        say(f"    {tkey:3s}: max m3/m1={top[0]:.3g} (r1={top[1]:.2f}, r2={top[2]:.2f}) at {top[3][:-2]} | count with BOTH r1>=10 & r2>=10: {len(both_big)}/{len(arr)}")
        if both_big:
            b0 = both_big[0]
            say(f"         largest simultaneous (r1>=10, r2>=10): m3/m1={b0[0]:.3g} (r1={b0[1]:.2f}, r2={b0[2]:.2f}) at {b0[3][:-2]}")

# Save results
RESULTS = {
    'lambdas': {str(k): nf(v, 30) for k, v in LAM.items()},
    'kappa_max': nf(KAPPA_MAX, 30),
    'probe1': {
        'weyl_max': {'E8': int(D_WEYL8.max()), 'E9_aff': int(D_WEYL9.max())},
        'census': census_summary,
        'invariance': {
            'p52_fixed_count': len(invar_fix),
            'p52_g8_count': len(invar_g8),
            'p52_g8_tits_count': len(invar_tits),
            'p52_total': len(std_r),
            'old4_g8_count': len(invar_old4_g8),
            'old4_g8_tits_count': len(invar_old4_tits),
        },
        'summary': PROBE1_SUMMARY,
        'G1_total': len(PROBE1_SPECTRA),
        'G1_passes': p1_hits,
        'G1_best': p1_best,
    },
    'probe2': {
        'e12_same_copy_signs': {'e': e12_d_e, 'd': e12_d_d, 'u': e12_d_u},
        'invariance': {'fixed': p2_invar_fix, 'g8': p2_invar_g8, 'g8_tits': p2_invar_tits, 'total': len(p2_std)},
        'results': PROBE2_RESULTS,
        'G1_total': len(PROBE2_SPECTRA),
        'G1_passes': p2_hits,
        'G1_best': p2_best,
    },
    'elapsed_s': round(time.time() - T0, 2),
}

say(f"\nTotal elapsed: {time.time() - T0:.1f}s")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2016/out.txt and sims/run2016/results.json.")
