"""B2 CombinedStepTickByTick: CRY-1026 combined step (16 wires + mass swap) read tick by tick."""
import collections
import json
import os
import sys
import time
from fractions import Fraction as F
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
sys.path.insert(0, ROOT_DIR + "/sims/run1660")
sys.path.insert(0, ROOT_DIR + "/sims/run1803")

import lib_batch9 as ln9
import lib1659 as LB
import lib03

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Setup rings, gains, labels (same as run 1845)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64)
th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12
B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
Fv = np.array([int(np.array(r) @ ln9.C8 @ ln9.B_A) for r in ln9.ROOTS])

# Check Reading A and Reading B labels from lib_batch9 (load_reading_a/b if needed, check ln9 attributes)
RA = ln9.RA
RB = ln9.RB
kindA = lambda i: RA['labels'][i]['kind']
clsB = lambda i: RB['labels'][i]['cls']

seen = set()
rings = []
for i in range(240):
    if i in seen:
        continue
    o = [i]
    while Widx[o[-1]] != i:
        o.append(Widx[o[-1]])
    seen |= set(o)
    rings.append(o)

def ring_gains(o):
    L = len(o)
    return [int(GAIN[o[t % L]]) for t in range(30)]

def AB_sums(g30):
    return sum(g30[1::2]), sum(g30[0::2])

# 2. Exact rational matrices for X16, S8, Rev, L_a, R_a
def to_rat_mat(M):
    """Convert float matrix whose entries are multiples of 1/4 to exact sympy Matrix."""
    r, c = M.shape
    return sp.Matrix(r, c, lambda i, j: sp.Rational(round(float(M[i, j]) * 4), 4))

S8_sp = to_rat_mat(LB.S8)
Rev_sp = to_rat_mat(LB.Rev)
T1_sp = to_rat_mat(LB.T1)
# Check T1_sp orthogonality
assert T1_sp * T1_sp.T == sp.eye(8)
X16_sp = sp.zeros(16, 16)
X16_sp[:8, 8:] = T1_sp.T
X16_sp[8:, :8] = T1_sp
assert np.max(np.abs(np.array(X16_sp.tolist(), dtype=float) - lib03.X16)) < 1e-12

L_sp = [to_rat_mat(M) for M in LB.L]
R_sp = [to_rat_mat(M) for M in LB.R]
U0_8_sp = Rev_sp * S8_sp
U0_16_sp = sp.diag(U0_8_sp, U0_8_sp)
assert U0_16_sp * U0_16_sp == sp.eye(16)
assert X16_sp * X16_sp == sp.eye(16)
assert U0_16_sp * X16_sp == X16_sp * U0_16_sp

# Numeric versions (matching run 1845)
X16_np = lib03.X16
S8_np = LB.S8
Rev_np = LB.Rev
Lq_np = np.array(LB.L, dtype=float)
Rq_np = np.array(LB.R, dtype=float)

def U_hand_np(g, q, G):
    k = g * np.asarray(q, float)
    return Rev_np @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8_np

def U_comb16_np(g, q, m):
    U = np.zeros((16, 16), dtype=complex)
    U[:8, :8] = U_hand_np(g, q, Lq_np)
    U[8:, 8:] = U_hand_np(g, q, Rq_np)
    if m != 0:
        M = np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16_np
        return M @ U
    return U

def U_full_np(g_ring, q, m):
    L = len(g_ring)
    U = np.zeros((16 * L, 16 * L), dtype=complex)
    for a in range(L):
        b = (a + 1) % L
        U[16 * b : 16 * b + 16, 16 * a : 16 * a + 16] = U_comb16_np(g_ring[a], q, m)
    return U

def P0_np(g_ring, q, m):
    P = np.eye(16, dtype=complex)
    for ga in g_ring:
        P = U_comb16_np(ga, q, m) @ P
    return P

def mset_dist(a, b):
    a = list(a)
    worst = 0.0
    for x in b:
        dists = np.abs(np.array(a) - x)
        k = int(np.argmin(dists))
        worst = max(worst, float(dists[k]))
        a.pop(k)
    return worst

# ================= 1. Verify eig(U)^L = eig(P) and rest frequencies =================
say("== 1. Verify eig(U)^L = eig(P) (each L times) and q=0 rest frequencies across all 23 rings ==")
rng = np.random.RandomState(42)
rel_errs = []
u0_errs = []
for ri, o in enumerate(rings):
    L = len(o)
    g_ring = [int(GAIN[idx_r]) for idx_r in o]
    # Check q=0 at m = 0.07
    m_test = 0.07
    U0 = U_full_np(g_ring, np.zeros(3), m_test)
    ph0 = np.sort(np.angle(np.linalg.eigvals(U0)))
    exp0 = np.sort(np.angle(np.exp(1j * np.array([
        2 * np.pi * midx / L + s_u * np.pi + s_x * m_test
        for midx in range(L)
        for (s_u, mult) in ((0, 5), (1, 3))
        for s_x in (-1, 1)
        for _ in range(mult)
    ]))))
    u0_err = float(np.max(np.abs(np.exp(1j * ph0) - np.exp(1j * exp0))))
    u0_errs.append(u0_err)

    worst = 0.0
    worst_D = 0.0
    for _ in range(3):
        q = rng.uniform(-1.5, 1.5, 3)
        U = U_full_np(g_ring, q, m_test)
        P = P0_np(g_ring, q, m_test)
        eu = np.linalg.eigvals(U)
        ep = np.linalg.eigvals(P)
        worst = max(worst, mset_dist(eu ** L, np.repeat(ep, L)))
        D = np.linalg.matrix_power(P, 30 // L)
        ed = np.linalg.eigvals(D)
        worst_D = max(worst_D, mset_dist(eu ** 30, np.repeat(ed, L)))
    rel_errs.append((ri, L, u0_err, worst, worst_D))

say(f"Max error U(0,m) rest frequencies: {max(u0_errs):.3e}")
say(f"Max error eig(U)^L vs eig(P)xL across all 23 rings: {max(x[3] for x in rel_errs):.3e}")
say(f"Max error eig(U)^30 vs eig(D)xL across all 23 rings: {max(x[4] for x in rel_errs):.3e}")

# ================= 2. Symbolic / Exact 2nd-order perturbation of P_0(q, m) =================
say("\n== 2. Exact symbolic 2nd-order expansion in q = (qx, qy, qz) and c=cos m, s=sin m ==")
# Build joint eigenbasis of (U0_16_sp, X16_sp)
# Projectors: P_{u,x} = (1/4)(I + u U0)(I + x X16)
basis_cols = []
sector_labels = []
sector_dims = {}
for u in (1, -1):
    for x in (1, -1):
        Proj = (sp.eye(16) + u * U0_16_sp) * (sp.eye(16) + x * X16_sp) / 4
        cs = Proj.columnspace()
        sector_dims[(u, x)] = len(cs)
        orth = []
        for v in cs:
            w = v
            for qv in orth:
                w = w - (qv.dot(w) / qv.dot(qv)) * qv
            orth.append(w)
        basis_cols.extend(orth)
        sector_labels.extend([(u, x)] * len(cs))

assert len(basis_cols) == 16
B_orth = sp.Matrix.hstack(*basis_cols)
Gram_B = B_orth.T * B_orth
assert Gram_B.is_diagonal()
B_orth_inv = Gram_B.inv() * B_orth.T
assert B_orth_inv * B_orth == sp.eye(16)

# Check U0 and X16 in this basis:
U0_diag = B_orth_inv * U0_16_sp * B_orth
X16_diag = B_orth_inv * X16_sp * B_orth
assert U0_diag == sp.diag(*[u for (u, x) in sector_labels])
assert X16_diag == sp.diag(*[x for (u, x) in sector_labels])
say(f"Verified exact rational basis diagonalizing (U0, X16) with sector dims {sector_dims}.")

# Expansion of U_hand(g, lam * d, G) to O(lam^2):
# A_(k, G) = (I - (k2^2/8) I - (k2/2) G2)(I - (k1^2/8) I - (k1/2) G1)(I - (k0^2/8) I - (k0/2) G0)
# Linear in k: -(1/2) sum_a k_a G_a
# Quadratic in k: -(1/8)(k0^2 + k1^2 + k2^2) I + (1/4)(k2 k1 G2 G1 + k2 k0 G2 G0 + k1 k0 G1 G0)
# Wait: B_(k, G) has reverse order: F0 F1 F2, so quadratic cross terms have G0 G1, G0 G2, G1 G2!
qx, qy, qz = sp.symbols('qx qy qz', real=True)
c, s = sp.symbols('c s', real=True)  # c = cos m, s = sin m
qv = [qx, qy, qz]

def AB_12(G_mats):
    A1 = -sp.Rational(1, 2) * sum((qv[a] * G_mats[a] for a in range(3)), sp.zeros(4, 4))
    B1 = A1
    diag2 = -sp.Rational(1, 8) * (qx**2 + qy**2 + qz**2) * sp.eye(4)
    A2_cross = sp.Rational(1, 4) * (qy * qz * G_mats[2] * G_mats[1] + qx * qz * G_mats[2] * G_mats[0] + qx * qy * G_mats[1] * G_mats[0])
    B2_cross = sp.Rational(1, 4) * (qx * qy * G_mats[0] * G_mats[1] + qx * qz * G_mats[0] * G_mats[2] + qy * qz * G_mats[1] * G_mats[2])
    #Note: Taylor series of f(lam) = f0 + lam f1 + (lam^2 / 2) f2 -> f2 = 2 * coeff_of_lam2!
    # Above diag2 + cross IS the coeff of lam^2, so 2nd derivative is 2 * (diag2 + cross).
    return A1, B1, 2 * (diag2 + A2_cross), 2 * (diag2 + B2_cross)

A1L, B1L, A2L, B2L = AB_12(L_sp)
A1R, B1R, A2R, B2R = AB_12(R_sp)

def block16(AL, BL, AR, BR):
    M = sp.zeros(16, 16)
    M[:4, :4] = Rev_sp[:4, :4] * 0  # placeholder
    U8L = Rev_sp * sp.diag(AL, BL) * S8_sp
    U8R = Rev_sp * sp.diag(AR, BR) * S8_sp
    return sp.diag(U8L, U8R)

# In the B_orth basis, U_no_swap(g) = U0 + g * lam * D1 + (g^2 * lam^2 / 2) * D2
D1_orig = block16(A1L, B1L, A1R, B1R)
D2_orig = block16(A2L, B2L, A2R, B2R)
# Wait: U0 * (U0^{-1} D1) = D1; let's work directly with U_step(g) = M(m) * (U0 + g lam D1 + (g^2 lam^2 / 2) D2)
# In B_orth basis:
D0_b = U0_diag
D1_b = B_orth_inv * D1_orig * B_orth
D2_b = B_orth_inv * D2_orig * B_orth
# Mass matrix M(m) in B_orth basis: diagonal in the sectors: (c - I*x*s) on sector (u, x)
M_b = sp.diag(*[c - sp.I * x * s for (u, x) in sector_labels])
# Multiply by U_step(g) = M_b * (D0_b + g lam D1_b + g^2 lam^2/2 D2_b)
S0_b = M_b * D0_b
S1_b = M_b * D1_b
S2_b = M_b * D2_b

def mul_poly2(X, Y):
    """Multiply two truncated degree-2 polynomials (X0, X1, X2) where X = X0 + lam X1 + (lam^2/2) X2."""
    Z0 = X[0] * Y[0]
    Z1 = X[0] * Y[1] + X[1] * Y[0]
    Z2 = X[0] * Y[2] + 2 * X[1] * Y[1] + X[2] * Y[0]
    return (Z0, Z1, Z2)

m_sym = sp.Symbol('m', real=True)
z_series = 1 + sp.I * m_sym - m_sym**2 / 2 - sp.I * m_sym**3 / 6
z_inv_series = 1 - sp.I * m_sym - m_sym**2 / 2 + sp.I * m_sym**3 / 6

def trunc_m(expr, deg=3):
    p = sp.Poly(sp.expand(expr), m_sym)
    terms = [(k[0], v) for k, v in p.terms() if k[0] <= deg]
    return sum((v * m_sym**k for k, v in terms), sp.Integer(0))

def trunc_mat_m(M, deg=3):
    return M.applyfunc(lambda e: trunc_m(e, deg))

M_m = sp.diag(*[z_inv_series if x == 1 else z_series for (u, x) in sector_labels])
S0_m = M_m * D0_b
S1_m = M_m * D1_b
S2_m = M_m * D2_b

def mul_poly2_m(X, Y, deg=3):
    Z0 = trunc_mat_m(X[0] * Y[0], deg)
    Z1 = trunc_mat_m(X[0] * Y[1] + X[1] * Y[0], deg)
    Z2 = trunc_mat_m(X[0] * Y[2] + 2 * X[1] * Y[1] + X[2] * Y[0], deg)
    return (Z0, Z1, Z2)

say("Computing exact 2nd-order perturbation (Laurent in m: c_{-1}/m + c_0) along x=(1,0,0) and xyz=(1,1,1) for all 23 rings...")

ring_pert = []
for ri, o in enumerate(rings):
    L = len(o)
    g_ring = [int(GAIN[idx_r]) for idx_r in o]
    g30 = [g_ring[t % L] for t in range(30)]
    A_val, B_val = AB_sums(g30)
    f_val = int(Fv[o[0]])
    res_dirs = {}
    for dname, dvec in [("x", (1, 0, 0)), ("xyz", (1, 1, 1))]:
        dnorm2 = sum(dd*dd for dd in dvec)
        subs_d = {qx: dvec[0], qy: dvec[1], qz: dvec[2]}
        S1_d = S1_m.subs(subs_d)
        S2_d = S2_m.subs(subs_d)
        cur = (sp.eye(16), sp.zeros(16, 16), sp.zeros(16, 16))
        for ga in g_ring:
            step_g = (S0_m, ga * S1_d, (ga * ga) * S2_d)
            cur = mul_poly2_m(step_g, cur, deg=3)
        P0_d, P1_d, P2_d = cur
        groups = collections.defaultdict(list)
        for idx_i, (u, x) in enumerate(sector_labels):
            groups[(u**L, x)].append(idx_i)
        sector_out = []
        for (uL, x_sign), idxs in groups.items():
            ang0 = -x_sign * L * m_sym
            mu0_inv_ser = uL * (1 - sp.I * ang0 - ang0**2 / 2 + sp.I * ang0**3 / 6)
            other = [k for k in range(16) if k not in idxs]
            M1_aa = sp.Matrix([[P1_d[i, j] for j in idxs] for i in idxs])
            M2_aa = sp.Matrix([[P2_d[i, j] for j in idxs] for i in idxs])
            inv_entries = []
            for k in other:
                uk, xk = sector_labels[k]
                uLk = uk**L
                if uLk != uL:
                    if xk == x_sign:
                        inv_k = sp.Rational(1, 2) * uL * (1 + sp.I * x_sign * L * m_sym - (L * m_sym)**2 / 2)
                    else:
                        inv_k = sp.Rational(1, 2) * uL * (1 + (L * m_sym)**2 / 2)
                else:
                    inv_k = (sp.I * x_sign * uL / (2 * L * m_sym)) * (1 + (L * m_sym)**2 / 6)
                inv_entries.append(inv_k)
            M1_ao = sp.Matrix([[P1_d[i, j] for j in other] for i in idxs])
            M1_oa = sp.Matrix([[P1_d[i, j] for j in idxs] for i in other])
            inv_diff = sp.diag(*inv_entries)
            K2_raw = sp.expand(M2_aa + 2 * M1_ao * inv_diff * M1_oa)
            H1_0 = sp.expand(M1_aa * mu0_inv_ser / sp.I).subs(m_sym, 0)
            h1_zero = (H1_0 == sp.zeros(len(idxs), len(idxs)))
            mH2 = trunc_mat_m(sp.expand(m_sym * K2_raw * mu0_inv_ser / sp.I), deg=1)
            H2_neg1 = mH2.applyfunc(lambda e: sp.expand(e).coeff(m_sym, 0))
            H2_const = mH2.applyfunc(lambda e: sp.expand(e).coeff(m_sym, 1))
            if h1_zero:
                eigs_neg1 = sorted([float(sp.re(ev)) / (L * dnorm2) for ev, mult in H2_neg1.eigenvals().items() for _ in range(mult)])
                cp_neg1 = sp.factor((H2_neg1 / (L * dnorm2)).charpoly(sp.Symbol('w')).as_expr())
                const_zero = (H2_const == sp.zeros(len(idxs), len(idxs)))
                eigs_const = sorted([float(sp.re(ev)) / (L * dnorm2) for ev, mult in H2_const.eigenvals().items() for _ in range(mult)]) if not const_zero else [0.0]*len(idxs)
                sector_out.append(dict(
                    sector=f"uL={uL},x={x_sign}", dim=len(idxs), h1_zero=True,
                    cp_neg1=str(cp_neg1),
                    curv_neg1_coeff=eigs_neg1,
                    curv_m0_const=eigs_const,
                ))
            else:
                cp1 = sp.factor((H1_0 / L).charpoly(sp.Symbol('w')).as_expr())
                ns = H1_0.nullspace()
                ker_curvs = []
                if ns:
                    Vns = sp.Matrix.hstack(*ns)
                    Gns = Vns.T * Vns
                    H2_ns = Gns.inv() * Vns.T * H2_neg1 * Vns
                    ker_curvs = sorted([float(sp.re(ev)) / (L * dnorm2) for ev, mult in H2_ns.eigenvals().items() for _ in range(mult)])
                sector_out.append(dict(
                    sector=f"uL={uL},x={x_sign}", dim=len(idxs), h1_zero=False,
                    cp1=str(cp1), ker_dim=len(ns), ker_curv_neg1=ker_curvs,
                ))
        res_dirs[dname] = dict(dnorm2=dnorm2, sectors=sector_out)
    ring_pert.append(dict(
        ring=ri, L=L, f=f_val, A=A_val, B=B_val,
        kindsA=sorted(collections.Counter(kindA(i) for i in o).items()),
        kindsB=sorted(collections.Counter(clsB(i) for i in o).items()),
        dirs=res_dirs,
    ))
    s0 = res_dirs['x']['sectors'][0]
    if s0['h1_zero']:
        say(f"  ring {ri:2d} (L={L:2d}, f={f_val:3d}, A=B={A_val:3d}): c_tick^2={(abs(f_val)/60)**2:.6f} | x curv_neg1={np.round(s0['curv_neg1_coeff'], 6).tolist()} | m^0_const={np.round(s0['curv_m0_const'], 6).tolist()}")
    else:
        say(f"  ring {ri:2d} (L={L:2d}, f={f_val:3d}, A={A_val:3d}, B={B_val:3d}): H1!=0 ker_dim={s0['ker_dim']} ker_curv_neg1={np.round(s0['ker_curv_neg1'], 6).tolist()}")

# ================= 3. Numerical band-by-band table & exact shell comparison =================
say("\n== 3. Numerical band-by-band slopes, curvatures, and mass-shell ratio across all 23 rings ==")
# For m in [0.002, 0.01, 0.02, 0.05] (so M = 30m in [0.06, 0.3, 0.6, 1.5]), track every band of P0(lam * d, m)
# and compare:
#   Shell 1 (Klein-Gordon / Dirac): omega_day^2 = M^2 + c^2 |q|^2  =>  omega_day(q) - M = (c^2 / (2 M)) |q|^2 + ...
#     Per period P0: phi(q) - L m = (L / 30) * (c^2 / (2 M)) |q|^2 = (L c^2 / (60 M)) |q|^2
#     Per tick U: omega_tick(q) - (2 pi m_idx / L + m) = (1 / 30) * (c^2 / (2 M)) |q|^2  (curvature = c^2 / (30 M)!)
#   Shell 2 (Lattice cos law): cos(omega_tick) = cos(m) cos(Phi_tick)  =>  for small m, q:
#     omega_tick - m = Phi_tick^2 / (2 tan m) => curvature_cos = c^2 / (30 tan(30 m)) or Phi_tick^2 / tan m?
#     WAIT! Let's check BOTH cos(omega_day) = cos(30 m) cos(phi_day) AND cos(omega_tick) = cos(m) cos(Phi_tick)!

shell_table = []
for m_val in (0.002, 0.01, 0.02):
    M_day = 30.0 * m_val
    lam1, lam2 = 1e-4, 2e-4
    for ri, o in enumerate(rings):
        L = len(o)
        g_ring = [int(GAIN[idx_r]) for idx_r in o]
        g30 = [g_ring[t % L] for t in range(30)]
        A_val, B_val = AB_sums(g30)
        f_val = int(Fv[o[0]])
        c_light = abs(f_val) / 30.0  # in units of 15 |q| a day = 1/2 cube side a tick?
        # CAREFUL WITH UNITS!
        # In run 1845: LIGHT = 15.0 rad/day per |q| (1/2 cube side per tick).
        # At massless m=0, omega_day = |f|/2 * |q| = (|f|/30) * (15 |q|), so c_phys = |f| / 30 in units where light = 15 |q| per day (i.e. 1/2 |q| per tick)!
        # Let's express c_eff in units of 1/2 |q| per tick (= 15 |q| per day), so light has c = 1!
        c_day_unit = abs(f_val) / 2.0  # coefficient of |q| in omega_day! (at c=1 light, c_day_unit = 15)
        c_tick_unit = c_day_unit / 30.0  # = |f|/60, coefficient of |q| in omega_tick! (at c=1 light, = 0.5)
        # Check: omega_tick^2 = m^2 + c_tick_unit^2 |q|^2 => d^2 omega_tick / d|q|^2 = c_tick_unit^2 / m!
        # Wait: if M = 30 m (day) and omega_day^2 = M^2 + c_day_unit^2 |q|^2, then
        # d^2 omega_day / d|q|^2 = c_day_unit^2 / (30 m), so d^2 omega_tick / d|q|^2 = (1/30) * c_day_unit^2 / (30 m) = (c_day_unit / 30)^2 / m = c_tick_unit^2 / m!
        # They are IDENTICAL! (Because M / 30 = m and c_day / 30 = c_tick!)
        pred_curv_tick = (c_tick_unit ** 2) / m_val if f_val != 0 else 0.0

        # Compute bands of P0 at q=0, lam1*d, lam2*d along x and xyz
        # Track near the 4 clusters of P0(0, m): u^L * exp(-i x L m)
        band_info = {}
        for dn, dvec in [("x", np.array([1.0, 0.0, 0.0])), ("xyz", np.array([1.0, 1.0, 1.0]) / np.sqrt(3.0))]:
            P_0 = P0_np(g_ring, np.zeros(3), m_val)
            P_1p = P0_np(g_ring, lam1 * dvec, m_val)
            P_1m = P0_np(g_ring, -lam1 * dvec, m_val)
            # Extract shifts relative to P_0 eigenvalues:
            # Better: project onto each cluster of P_0 eigenvalues!
            ev0 = np.linalg.eigvals(P_0)
            # Group unique centers
            centers = []
            for z0 in ev0:
                if not any(abs(z0 - c0) < 1e-8 for c0 in centers):
                    centers.append(z0)
            slopes_all = []
            curvs_all = []
            for c0 in centers:
                # Filter eigenvalues of P_1p, P_1m closest to c0
                def near_phases(Pm):
                    ev = np.linalg.eigvals(Pm)
                    # select the len(matching) closest to c0
                    n_c = sum(1 for z0 in ev0 if abs(z0 - c0) < 1e-8)
                    idxs = np.argsort(np.abs(ev - c0))[:n_c]
                    # shift phase relative to c0: angle(ev / c0)
                    return np.sort(np.angle(ev[idxs] / c0))
                ph_p = near_phases(P_1p)
                ph_m = near_phases(P_1m)
                # Note: eigenvalues stay ordered across +-lam1 only if slopes have matching sign;
                # use ph_p and ph_m sorted: for symmetric spectra (paired +-), ph_m = -ph_p[::-1]!
                # Check if spectrum at +q equals spectrum at -q:
                sl = (ph_p - (-ph_m[::-1])) / (2 * lam1 * L)  # wait: if symmetric, ph_p + ph_m[::-1] = 2 * curv * lam1^2 / 2!
                # Careful! If ph(lam) = s * lam + (1/2) * k2 * lam^2:
                # At +lam: s*lam + k2*lam^2/2; at -lam: -s*lam + k2*lam^2/2.
                # Negating and reversing -lam gives: +s*lam - k2*lam^2/2 (if s>=0, or matching branch!).
                # Wait: what if s = 0? Then ph_p has sorted values k2_j * lam1^2 / 2, and ph_m ALSO has sorted values k2_j * lam1^2 / 2!
                # Let's match branches cleanly by using lam1 and 2*lam1 (all on positive side lam > 0)!
                ph_1 = ph_p
                ph_2 = near_phases(P0_np(g_ring, 2 * lam1 * dvec, m_val))
                # If branches don't cross between lam1 and 2*lam1:
                # ph(lam) = sl * lam + 0.5 * curv * lam^2 => sl = (4*ph_1 - ph_2)/(2*lam1), curv = (ph_2 - 2*ph_1)/(lam1^2)
                # Divide by L for per-tick omega_tick!
                sl_tick = (4 * ph_1 - ph_2) / (2 * lam1 * L)
                curv_tick = (ph_2 - 2 * ph_1) / (lam1 ** 2 * L)
                slopes_all.extend(sl_tick.tolist())
                curvs_all.extend(curv_tick.tolist())
            band_info[dn] = dict(slopes=slopes_all, curvs=curvs_all)

        # Summarize per ring at m = 0.01
        if abs(m_val - 0.01) < 1e-9:
            # Check match with pred_curv_tick (expected +- curv_tick for massive shell!)
            ratios_x = [abs(cv) / pred_curv_tick if pred_curv_tick > 0 else abs(cv) for cv in band_info['x']['curvs']]
            ratios_xyz = [abs(cv) / pred_curv_tick if pred_curv_tick > 0 else abs(cv) for cv in band_info['xyz']['curvs']]
            max_sl_x = max(abs(s_) for s_ in band_info['x']['slopes'])
            row = dict(
                ring=ri, L=L, f=f_val, A=A_val, B=B_val, m=m_val,
                c_tick=c_tick_unit, pred_curv_tick=pred_curv_tick,
                max_slope_tick_x=max_sl_x,
                unique_slopes_x=sorted(set(round(abs(s_), 6) for s_ in band_info['x']['slopes'])),
                unique_curvs_x=sorted(set(round(cv, 6) for cv in band_info['x']['curvs'])),
                unique_curvs_xyz=sorted(set(round(cv, 6) for cv in band_info['xyz']['curvs'])),
                ratios_to_shell_x=sorted(set(round(r_, 6) for r_ in ratios_x)),
                ratios_to_shell_xyz=sorted(set(round(r_, 6) for r_ in ratios_xyz)),
                kindsA=sorted(collections.Counter(kindA(i) for i in o).items()),
                kindsB=sorted(collections.Counter(clsB(i) for i in o).items()),
            )
            shell_table.append(row)
            if A_val == B_val:
                say(f"  [m={m_val}] ring {ri:2d} (L={L:2d}, f={f_val:3d}, A=B={A_val:3d}): pred_curv={pred_curv_tick:.4f}, curvs_x={row['unique_curvs_x']}, ratio_x={row['ratios_to_shell_x']}, ratio_xyz={row['ratios_to_shell_xyz']}")
            else:
                say(f"  [m={m_val}] ring {ri:2d} (L={L:2d}, f={f_val:3d}, A={A_val:3d}, B={B_val:3d}): slopes_x={row['unique_slopes_x']}, pred_curv={pred_curv_tick:.4f}, curvs_x={row['unique_curvs_x']}, ratio_x={row['ratios_to_shell_x']}")

# Check m-dependence of ratio_to_shell for ring 0, 4, 8 (A=B) and ring 2, 22 (A!=B)
say("\n== 4. m-dependence of curvature ratio (testing O(m) correction from CRY-1026) ==")
m_scan = {}
for ri_t in [0, 4, 8, 12, 2, 22]:
    o = rings[ri_t]
    L = len(o)
    g_ring = [int(GAIN[idx_r]) for idx_r in o]
    f_val = int(Fv[o[0]])
    c_tick_unit = abs(f_val) / 60.0
    recs = []
    for m_val in (0.0005, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05):
        lam1 = 1e-4
        dvec = np.array([1.0, 0.0, 0.0])
        P_0 = P0_np(g_ring, np.zeros(3), m_val)
        P_1 = P0_np(g_ring, lam1 * dvec, m_val)
        P_2 = P0_np(g_ring, 2 * lam1 * dvec, m_val)
        ev0 = np.linalg.eigvals(P_0)
        centers = []
        for z0 in ev0:
            if not any(abs(z0 - c0) < 1e-8 for c0 in centers):
                centers.append(z0)
        curvs = []
        for c0 in centers:
            n_c = sum(1 for z0 in ev0 if abs(z0 - c0) < 1e-8)
            def nph(Pm):
                ev = np.linalg.eigvals(Pm)
                idxs = np.argsort(np.abs(ev - c0))[:n_c]
                return np.sort(np.angle(ev[idxs] / c0))
            ph_1, ph_2 = nph(P_1), nph(P_2)
            curvs.extend(((ph_2 - 2 * ph_1) / (lam1 ** 2 * L)).tolist())
        pred_c = (c_tick_unit ** 2) / m_val if f_val != 0 else 1.0
        rats = sorted(set(round(abs(cv) / pred_c, 6) for cv in curvs))
        recs.append((m_val, rats))
    m_scan[ri_t] = recs
    say(f"  ring {ri_t:2d} (L={L:2d}, f={f_val:3d}): (m, curv/pred_shell) = {recs}")

RES = dict(
    u0_max_err=max(u0_errs),
    eigU_L_vs_P_max_err=max(x[3] for x in rel_errs),
    eigU_30_vs_D_max_err=max(x[4] for x in rel_errs),
    symbolic_perturbation=ring_pert,
    shell_table_m001=shell_table,
    m_scan=m_scan,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B2.")
