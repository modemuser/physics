"""B1 MassShellOnAnotBRings: coupling the opposite-chirality A and B branches on the 9 A!=B rings."""
import collections, json, math, os, sys
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/run1660")
sys.path.insert(0, ROOT + "/sims/run1803")

import lib_batch9 as ln9
import lib1659 as LB
import lib03

lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Build 23 rings and both label frames (A and B)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [ln9.ROOT_INDEX[tuple(int(x) for x in (ln9.W_MAT @ np.array(r)))] for r in ln9.ROOTS]
Fv = np.array([int(np.array(r) @ ln9.C8 @ ln9.B_A) for r in ln9.ROOTS])

RA = ln9.RA; RB = ln9.RB
kindA = lambda i: RA['labels'][i]['kind']
clsB = lambda i: RB['labels'][i]['cls']

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

# Exact sympy matrices
def to_rat_mat(M):
    r, c = M.shape
    return sp.Matrix(r, c, lambda i, j: sp.Rational(round(float(M[i, j]) * 4), 4))

S8_sp = to_rat_mat(LB.S8)
Rev_sp = to_rat_mat(LB.Rev)
T1_sp = to_rat_mat(LB.T1)
X16_sp = sp.zeros(16, 16)
X16_sp[:8, 8:] = T1_sp.T; X16_sp[8:, :8] = T1_sp
L_sp = [to_rat_mat(M) for M in LB.L]
R_sp = [to_rat_mat(M) for M in LB.R]
U0_8_sp = Rev_sp * S8_sp
U0_16_sp = sp.diag(U0_8_sp, U0_8_sp)

# Inspect exact relation between T1 (8x8), S8, Rev, L, R
say("LB.T1.shape =", LB.T1.shape, "X16_sp.shape =", X16_sp.shape)
# Check T1_sp * diag(L_a, L_a) * T1_sp.T vs diag(R_a, R_a):
for a in range(3):
    La8 = sp.diag(L_sp[a], L_sp[a]); Ra8 = sp.diag(R_sp[a], R_sp[a])
    say(f"  8x8 a={a}: T1*La8*T1^T == Ra8? {T1_sp*La8*T1_sp.T == Ra8}; == -Ra8? {T1_sp*La8*T1_sp.T == -Ra8}")
say("  T1*U0_8*T1^T == U0_8?", T1_sp * U0_8_sp * T1_sp.T == U0_8_sp,
    "; T1*S8*T1^T == S8?", T1_sp * S8_sp * T1_sp.T == S8_sp,
    "; T1*Rev*T1^T == Rev?", T1_sp * Rev_sp * T1_sp.T == Rev_sp)

# Setup numpy helpers
S8_np = LB.S8; Rev_np = LB.Rev; T1_np = LB.T1; X16_np = lib03.X16
Lq_np = np.array(LB.L, dtype=float); Rq_np = np.array(LB.R, dtype=float)

def U_hand_np(g, q, G):
    k = g * np.asarray(q, float)
    return Rev_np @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8_np

# Couplings to test on the 16 wires (and 8+8):
# Variant 0: CRY-1026 baseline: diag(U_L(g_t), U_R(g_t)) with M(m) = cos m I - i sin m X16
# Variant 1 (R shifted by 1 tick: swaps A <-> B on R hand): diag(U_L(g_t), U_R(g_{t+1})) with X16
# Variant 2 (R opposite hop sign: -g_t -> H1_R -> -H1_R): diag(U_L(g_t), U_R(-g_t)) with X16
# Variant 3 (R opposite sign AND shifted: -g_{t+1} -> (A,B) -> (-B,-A)): diag(U_L(g_t), U_R(-g_{t+1})) with X16
# Variant 4 (S8-twisted mass swap on identical rings): X_S = diag(S8, I) @ X16 @ diag(I, S8) = [[0, T1^T S8],[S8 T1, 0]]?
#   Check involution & commutant with U0_16: since U0_8 = Rev S8 and S8*U0_8*S8 = Rev*S8? Wait S8*Rev != Rev*S8 (Rev*S8=U0)!
#   Wait: S8*U0_8*S8 = S8*Rev = U0_8! Because U0_8 = U0_8^{-1} = S8 Rev! And S8^2 = I!
#   So diag(S8, I) * U0_16 * diag(S8, I) == U0_16! Wait: check if X_S = [[0, S8 T1^T], [T1 S8, 0]] or [[0, T1^T], [T1, 0]] @ diag(S8, S8)?
#   Test both X_S1 = diag(S8, I) @ X16 @ diag(S8, I) and X_S2 = diag(I, S8) @ X16 @ diag(S8, I) and X_S3 = diag(S8, -S8) @ X16!
# Variant 5 (E8-invariant involution Z_AB = [[0, I_8], [I_8, 0]] * ... i.e. U_L(g_t) paired with U_R with S8?Wait H1(A,B) has eigenstates of H1_0)

X_S1 = np.block([[S8_np, np.zeros((8,8))], [np.zeros((8,8)), np.eye(8)]]) @ X16_np @ np.block([[S8_np, np.zeros((8,8))], [np.zeros((8,8)), np.eye(8)]])
# Wait S8_np * T1^T has X^2? X_S2 = diag(S8, I) @ X16: wait X_S2^2 = [[S8 T1^T T1, 0],[0, T1 S8 T1^T]] != I unless S8 T1^T = T1^T S8!
# Since S8 commutes with T1 (checked above), diag(S8, S8) commutes with X16, and diag(S8, I) X16 diag(I, S8) = diag(S8, S8) X16 is Hermitian and squares to I!
X_Sdiag = np.block([[S8_np, np.zeros((8,8))], [np.zeros((8,8)), S8_np]]) @ X16_np  #Wait: (S8 (+) S8) commutes with X16 -> square is I, Hermitian!
# Wait: what involution swaps (A, B) WITHOUT flipping U0_8? Wait U0_8 = Rev S8, so S8 U0_8 S8 = S8 Rev = U0_8!
# If X_swap_L_S8 = [[0, T1^T S8], [S8 T1, 0]]? Check square: [[T1^T S8 S8 T1, 0], [0, S8 T1 T1^T S8]] = I! Wait that equals X_Sdiag!
# What about X_Rev = [[0, T1^T Rev], [Rev T1, 0]]? Check Rev * U0_8 = S8 -> Rev U0_8 Rev = U0_8! Wait: T1 Rev T1^T = Rev? Check!
# What about flipping only R by S8: D_new(g) = diag(U_L(g), S8 U_R(g) S8)? Wait: S8 H1_C(A, B) S8 = H1_C(B, A)!!
# Look at how natural that is: in S8 U_R(g) S8, S8 is applied to the R-wire basis (mirroring S8-coin order on R vs L)!

variants = {
    "baseline_X16": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), U_hand_np(g_ring[t], q, Rq_np)]]),
    "R_neg_gain": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), U_hand_np(-g_ring[t], q, Rq_np)]]),
    "R_shift1_ABswap": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), U_hand_np(g_ring[(t+1)%len(g_ring)], q, Rq_np)]]),
    "R_S8_conj": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), S8_np @ U_hand_np(g_ring[t], q, Rq_np) @ S8_np]]),
    "R_neg_shift1": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), U_hand_np(-g_ring[(t+1)%len(g_ring)], q, Rq_np)]]),
    "R_S8_neg": lambda g_ring, t, q: np.block([[U_hand_np(g_ring[t], q, Lq_np), np.zeros((8,8))], [np.zeros((8,8)), S8_np @ U_hand_np(-g_ring[t], q, Rq_np) @ S8_np]]),
}

def extract_branches(g_ring, step_fn, m_val=0.01, Xmat=X16_np):
    L = len(g_ring)
    M = np.cos(m_val) * np.eye(16) - 1j * np.sin(m_val) * Xmat
    def day_P(q):
        P = np.eye(16, dtype=complex)
        for t in range(L):
            P = M @ step_fn(g_ring, t, q) @ P
        return P
    lam1 = 1e-4
    P0 = day_P(np.zeros(3))
    ev0 = np.linalg.eigvals(P0)
    centers = []
    for z in ev0:
        if not any(abs(z - c) < 1e-8 for c in centers): centers.append(z)
    out = {}
    for dn, dvec in [("x", np.array([1.0,0.0,0.0])), ("xyz", np.array([1.0,1.0,1.0])/np.sqrt(3.0))]:
        P1 = day_P(lam1 * dvec); P2 = day_P(2 * lam1 * dvec)
        slopes = []; curvs = []
        for c0 in centers:
            n_c = sum(1 for z in ev0 if abs(z - c0) < 1e-8)
            def nph(Pm):
                ev = np.linalg.eigvals(Pm)
                idxs = np.argsort(np.abs(ev - c0))[:n_c]
                return np.sort(np.angle(ev[idxs] / c0))
            ph1, ph2 = nph(P1), nph(P2)
            slopes.extend(((4*ph1 - ph2)/(2*lam1*L)).tolist())
            curvs.extend(((ph2 - 2*ph1)/(lam1**2 * L)).tolist())
        # Note: in units of light (1/2 per tick -> slope/0.5 = 2*slope; curvature * 1 -> d^2 omega_tick/d|q|^2 = c_tick^2 / m)
        out[dn] = dict(
            max_abs_slope=max(abs(s) for s in slopes),
            slopes_light_units=sorted(set(round(abs(s)/0.5, 6) for s in slopes)),
            curvs_tick=sorted(set(round(cv, 6) for cv in curvs)),
            c_eff_from_curv=sorted(set(round(math.sqrt(abs(cv)*m_val)/0.5, 6) for cv in curvs)),
        )
    return out

AnotB_rings = []
all_rows = []
for ri, o in enumerate(rings):
    L = len(o)
    g_ring = [int(GAIN[idx]) for idx in o]
    g30 = [g_ring[t % L] for t in range(30)]
    A = sum(g30[1::2]); B = sum(g30[0::2]); f = int(Fv[o[0]])
    info = dict(ring=ri, L=L, f=f, A=A, B=B, A_ne_B=(A != B),
                kindsA=dict(collections.Counter(kindA(i) for i in o)),
                kindsB=dict(collections.Counter(clsB(i) for i in o)))
    all_rows.append(info)
    if A != B: AnotB_rings.append(info)

say(f"\nFound {len(AnotB_rings)} A!=B rings:", [r['ring'] for r in AnotB_rings])

results_variants = {}
for vname, sfn in variants.items():
    say(f"\n== Variant: {vname} (m = 0.01) ==")
    vrows = []
    for r in AnotB_rings:
        o = rings[r['ring']]
        g_ring = [int(GAIN[idx]) for idx in o]
        br = extract_branches(g_ring, sfn, m_val=0.01)
        x_sl = br['x']['slopes_light_units']
        xyz_sl = br['xyz']['slopes_light_units']
        c_curv = br['x']['c_eff_from_curv']
        c_xyz = br['xyz']['c_eff_from_curv']
        say(f"  ring {r['ring']:2d} (L={r['L']:2d}, f={r['f']:3d}, A={r['A']:3d}, B={r['B']:3d}): x slopes(c_light)={x_sl}, xyz slopes={xyz_sl} | x c_eff(curv)={c_curv}, xyz c_eff={c_xyz}")
        vrows.append(dict(ring=r['ring'], L=r['L'], f=r['f'], A=r['A'], B=r['B'],
                          kindsA=r['kindsA'], kindsB=r['kindsB'], branches=br))
    results_variants[vname] = vrows

# Now inspect exact symbolic characteristic polynomial of H_eff on the winners!
# Notice that if R_S8_conj turns EVERY linear branch into a shell (c_eff!), OR if R_neg_gain does, let's check BOTH!
say("\n== Symbolic O(|q|^2) charpoly / perturbation check on representative ring 2 (L=10, A=6, B=-9, f=3) and ring 22 (L=2, A=-15, B=15, f=0) ==")
# Build 16x16 symbolic expansion P_0(lam * d, m) = P_0 + lam P_1 + lam^2/2 P_2
# Check which variants have H_1 = 0 on ALL sectors!
U0_diag_sp = sp.zeros(16, 16)
# Build joint eigenbasis of U0_16_sp and X16_sp (same as batch11)
basis_cols = []; sector_labels = []
for u in (1, -1):
    for x in (1, -1):
        Proj = (sp.eye(16) + u * U0_16_sp) * (sp.eye(16) + x * X16_sp) / 4
        cs = Proj.columnspace(); orth = []
        for v in cs:
            w = v
            for qv in orth: w = w - (qv.dot(w) / qv.dot(qv)) * qv
            orth.append(w)
        basis_cols.extend(orth); sector_labels.extend([(u, x)] * len(cs))
B_orth = sp.Matrix.hstack(*basis_cols)
B_orth_inv = (B_orth.T * B_orth).inv() * B_orth.T
U0_b = B_orth_inv * U0_16_sp * B_orth
X16_b = B_orth_inv * X16_sp * B_orth

def AB_12_sym(G_mats, qv):
    A1 = -sp.Rational(1, 2) * sum((qv[a] * G_mats[a] for a in range(3)), sp.zeros(4, 4))
    diag2 = -sp.Rational(1, 8) * sum(q*q for q in qv) * sp.eye(4)
    A2c = sp.Rational(1, 4) * (qv[1]*qv[2]*G_mats[2]*G_mats[1] + qv[0]*qv[2]*G_mats[2]*G_mats[0] + qv[0]*qv[1]*G_mats[1]*G_mats[0])
    B2c = sp.Rational(1, 4) * (qv[0]*qv[1]*G_mats[0]*G_mats[1] + qv[0]*qv[2]*G_mats[0]*G_mats[2] + qv[1]*qv[2]*G_mats[1]*G_mats[2])
    return A1, A1, 2*(diag2 + A2c), 2*(diag2 + B2c)

qx, qy, qz, m_sym = sp.symbols('qx qy qz m', real=True)
A1L, B1L, A2L, B2L = AB_12_sym(L_sp, [qx, qy, qz])
A1R, B1R, A2R, B2R = AB_12_sym(R_sp, [qx, qy, qz])

D1L = Rev_sp * sp.diag(A1L, B1L) * S8_sp
D2L = Rev_sp * sp.diag(A2L, B2L) * S8_sp
D1R = Rev_sp * sp.diag(A1R, B1R) * S8_sp
D2R = Rev_sp * sp.diag(A2R, B2R) * S8_sp

def sym_analysis(vname, right_S8=False, right_sign=1, right_shift=0):
    from fractions import Fraction as F
    D1R_mod = (S8_sp * D1R * S8_sp if right_S8 else D1R) * right_sign
    D2R_mod = (S8_sp * D2R * S8_sp if right_S8 else D2R)
    # Use exact complex-Rational numpy arrays (2x16x16 per m-power, float64=False, Fraction)
    def to_cfrac(M):
        arr = np.empty((16, 16), dtype=object)
        for i in range(16):
            for j in range(16):
                re, im = M[i, j].as_real_imag()
                arr[i, j] = (F(int(re.p), int(re.q)), F(int(im.p), int(im.q)))
        return arr
    cadd = lambda a, b: (a[0]+b[0], a[1]+b[1])
    csub = lambda a, b: (a[0]-b[0], a[1]-b[1])
    cmul = lambda a, b: (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    C0 = (F(0,1), F(0,1))
    def zmat(n, m):
        a = np.empty((n, m), dtype=object)
        for i in range(n):
            for j in range(m): a[i, j] = C0
        return a
    def mmul(A, B):
        n, k, m = A.shape[0], A.shape[1], B.shape[1]
        O = zmat(n, m)
        for i in range(n):
            for j in range(m):
                s = C0
                for p in range(k):
                    a, b = A[i, p], B[p, j]
                    if (a[0] or a[1]) and (b[0] or b[1]):
                        s = cadd(s, cmul(a, b))
                O[i, j] = s
        return O
    def madd(A, B):
        O = np.empty(A.shape, dtype=object)
        for idx_i, a in np.ndenumerate(A): O[idx_i] = cadd(a, B[idx_i])
        return O
    def mscale(A, sc):
        if not isinstance(sc, tuple): sc = (sc, F(0,1))
        O = np.empty(A.shape, dtype=object)
        for idx_i, a in np.ndenumerate(A): O[idx_i] = cmul(a, sc)
        return O
    def pmul(X, Y):
        out = [zmat(16, 16) for _ in range(4)]
        for i in range(4):
            for j in range(4 - i):
                out[i+j] = madd(out[i+j], mmul(X[i], Y[j]))
        return out
    def padd(X, Y):
        return [madd(X[i], Y[i]) for i in range(4)]
    def mul2_fast(X, Y):
        return (pmul(X[0], Y[0]),
                padd(pmul(X[0], Y[1]), pmul(X[1], Y[0])),
                padd(padd(pmul(X[0], Y[2]), mscale_ser(pmul(X[1], Y[1]), F(2,1))), pmul(X[2], Y[0])))
    def mscale_ser(S, sc):
        return [mscale(S[i], sc) for i in range(4)]

    M_ser = [zmat(16, 16) for _ in range(4)]
    for i, (u, x) in enumerate(sector_labels):
        M_ser[0][i, i] = (F(1,1), F(0,1))
        M_ser[1][i, i] = (F(0,1), F(-x,1))
        M_ser[2][i, i] = (F(-1,2), F(0,1))
        M_ser[3][i, i] = (F(0,1), F(x,6))
    U0_cf = to_cfrac(U0_b)
    S0_ser = [mmul(M_ser[k], U0_cf) for k in range(4)]

    out_sym = {}
    for ri in [r['ring'] for r in AnotB_rings]:
        o = rings[ri]; L = len(o); g_ring = [int(GAIN[idx]) for idx in o]
        sec_res = {}
        for dn, dv in [("x", (1,0,0)), ("xyz", (1,1,1))]:
            dnorm2 = sum(dd*dd for dd in dv)
            subd = {qx: dv[0], qy: dv[1], qz: dv[2]}
            DL1_d = to_cfrac(B_orth_inv * sp.diag(D1L.subs(subd), sp.zeros(8,8)) * B_orth)
            DR1_d = to_cfrac(B_orth_inv * sp.diag(sp.zeros(8,8), D1R_mod.subs(subd)) * B_orth)
            DL2_d = to_cfrac(B_orth_inv * sp.diag(D2L.subs(subd), sp.zeros(8,8)) * B_orth)
            DR2_d = to_cfrac(B_orth_inv * sp.diag(sp.zeros(8,8), D2R_mod.subs(subd)) * B_orth)
            I_ser = [zmat(16, 16) for _ in range(4)]
            for i in range(16): I_ser[0][i,i] = (F(1,1), F(0,1))
            Z_ser = [zmat(16, 16) for _ in range(4)]
            cur = (I_ser, Z_ser, Z_ser)
            for t in range(L):
                gL = F(g_ring[t], 1); gR = F(g_ring[(t + right_shift) % L], 1)
                D1t = madd(mscale(DL1_d, gL), mscale(DR1_d, gR))
                D2t = madd(mscale(DL2_d, gL*gL), mscale(DR2_d, gR*gR))
                st1 = [mmul(M_ser[k], D1t) for k in range(4)]
                st2 = [mmul(M_ser[k], D2t) for k in range(4)]
                cur = mul2_fast((S0_ser, st1, st2), cur)
            _, P1_ser, P2_ser = cur
            s_out = []
            for x_sign in (1, -1):
                idxs = [i for i, (u, x) in enumerate(sector_labels) if x == x_sign]
                other = [i for i, (u, x) in enumerate(sector_labels) if x != x_sign]
                def sub_ser(S, rs, cs):
                    return [S[k][np.ix_(rs, cs)] for k in range(4)]
                def spow_add(X, Y): return [madd(X[k], Y[k]) for k in range(4)]
                def smul_mat(X, Y):
                    n, k0, m = X[0].shape[0], X[0].shape[1], Y[0].shape[1]
                    out = [zmat(n, m) for _ in range(4)]
                    for i in range(4):
                        for j in range(4 - i):
                            out[i+j] = madd(out[i+j], mmul(X[i], Y[j]))
                    return out
                mu0_div_i = [
                    (F(0,1), F(-1,1)),
                    (F(x_sign * L, 1), F(0,1)),
                    (F(0,1), F(L*L, 2)),
                    (F(-x_sign * (L**3), 6), F(0,1))
                ]
                def ser_scalar_mat(c_ser, A_ser):
                    out = [zmat(A_ser[0].shape[0], A_ser[0].shape[1]) for _ in range(4)]
                    for i in range(4):
                        for j in range(4 - i):
                            out[i+j] = madd(out[i+j], mscale(A_ser[j], c_ser[i]))
                    return out
                M1_aa = sub_ser(P1_ser, idxs, idxs)
                M2_aa = sub_ser(P2_ser, idxs, idxs)
                M1_ao = sub_ser(P1_ser, idxs, other)
                M1_oa = sub_ser(P1_ser, other, idxs)
                prod_aoa = smul_mat(M1_ao, M1_oa)
                pref_m = [(F(0,1), F(x_sign, L)), C0, (F(0,1), F(x_sign * L, 6)), C0]
                term_2nd = ser_scalar_mat(pref_m, prod_aoa)
                m_M2 = [zmat(8, 8)] + M2_aa[:3]
                mK2 = spow_add(m_M2, term_2nd)
                mH2 = ser_scalar_mat(mu0_div_i, mK2)
                H1_0_ser = ser_scalar_mat(mu0_div_i, M1_aa)
                H1_0_mat = H1_0_ser[0]
                h1_zero = all(H1_0_mat[i,j] == C0 for i in range(8) for j in range(8))
                H2_neg1 = mH2[0]
                H2_const = mH2[1]
                # Convert H2_neg1 to sympy Matrix:
                H2_sp = sp.Matrix(8, 8, lambda i, j: sp.Rational(H2_neg1[i,j][0].numerator, H2_neg1[i,j][0].denominator) + sp.I*sp.Rational(H2_neg1[i,j][1].numerator, H2_neg1[i,j][1].denominator))
                w = sp.Symbol('w')
                cp_neg1 = sp.factor((H2_sp / (L * dnorm2)).charpoly(w).as_expr())
                s_out.append(dict(x_sign=x_sign, h1_zero=h1_zero, cp_neg1=str(cp_neg1)))
            sec_res[dn] = s_out
        out_sym[ri] = sec_res
    return out_sym

say("\nSymbolic check R_S8_conj (even/odd A<->B swapped on R):")
sym_S8 = sym_analysis("R_S8_conj", right_S8=True, right_sign=1, right_shift=0)
for ri, sr in sym_S8.items():
    say(f"  ring {ri}: x -> {sr['x']}")
    say(f"           xyz -> {sr['xyz']}")

say("\nSymbolic check R_shift1_ABswap:")
sym_sh1 = sym_analysis("R_shift1_ABswap", right_S8=False, right_sign=1, right_shift=1)
for ri, sr in sym_sh1.items():
    say(f"  ring {ri}: x -> {sr['x']}")
    say(f"           xyz -> {sr['xyz']}")

say("\nSymbolic check R_S8_neg:")
sym_S8n = sym_analysis("R_S8_neg", right_S8=True, right_sign=-1, right_shift=0)
for ri, sr in sym_S8n.items():
    say(f"  ring {ri}: x -> {sr['x']}")
    say(f"           xyz -> {sr['xyz']}")

RES = dict(AnotB_rings=AnotB_rings, variants=results_variants, sym_S8=sym_S8, sym_shift1=sym_sh1, sym_S8_neg=sym_S8n)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B1.")
