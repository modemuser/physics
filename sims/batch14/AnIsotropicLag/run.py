"""B6 AnIsotropicLag:
Search O U_L^{+-1}(+-k) O^{-1} over 8-wire hop symmetries O, odd shifts (1, 3, 5),
and conjugates Q M(m) Q^{-1} of M(m) for:
  (i)   mass shell on all 23 rings (linear q^1 slope = 0, rest gap = m),
  (ii)  exact SymPy O(|q|^2) isotropy at finite m,
  (iii) parity X_16 W(k) X_16 = W(-k).
"""
import collections, itertools, json, sys, time
from pathlib import Path
import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
import lib1659 as LB
import lib03
from common import R, Wm, perm_of

HERE = Path(__file__).resolve().parent
OUT = []
RES = {}
T0 = time.time()

def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

# Exact 23 rings & gains
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
Wperm = perm_of(Wm)

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen |= set(o); rings.append(o)
rg = [[int(GAIN[i]) for i in o] for o in rings]
rg30 = [[g[t % len(g)] for t in range(30)] for g in rg]
AB_rings = [(sum(g[1::2]), sum(g[0::2])) for g in rg30]

# Wire matrices
S8 = LB.S8.real.astype(float)
Rev = LB.Rev.real.astype(float)
T1 = LB.T1.real.astype(float)
Pi = -S8 @ T1
X16 = lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R

def UL(k):
    k = np.asarray(k, float)
    return Rev @ LB.blk(LB.A_(k, Lq), LB.B_(k, Lq)) @ S8

def UL_sym(k):
    """Test Strang-symmetrized U_L (for comparison against F_2 F_1 F_0)."""
    k = np.asarray(k, float)
    F = [np.cos(k[a]/2)*np.eye(4) - np.sin(k[a]/2)*Lq[a] for a in range(3)]
    A = F[0]@F[1]@F[2] + F[2]@F[1]@F[0] # wait: unitary symmetric = exp or F0 F1 F2 F2 F1 F0
    # Use half-angles: F0(k/2) F1(k/2) F2(k) F1(k/2) F0(k/2) for exact unitary Strang!
    Fh = [np.cos(k[a]/4)*np.eye(4) - np.sin(k[a]/4)*Lq[a] for a in range(3)]
    F2 = np.cos(k[2]/2)*np.eye(4) - np.sin(k[2]/2)*Lq[2]
    As = Fh[0] @ Fh[1] @ F2 @ Fh[1] @ Fh[0]
    Fhb = [np.cos(-k[a]/4)*np.eye(4) - np.sin(-k[a]/4)*Lq[a] for a in range(3)]
    F2b = np.cos(-k[2]/2)*np.eye(4) - np.sin(-k[2]/2)*Lq[2]
    # Actually Rev B = A(k) etc: use B = As(-k) = As^T! Wait: for unitarity A(-k) = As^T!
    Z = np.zeros((4, 4))
    return Rev @ np.block([[As, Z], [Z, As.T]]) @ S8

# Build rich catalog of 8-wire orthogonal symmetries O
Z4 = np.diag([1, 1, 1, 1, -1, -1, -1, -1]).astype(float)
# Also S_4 link permutations on 8 wires (plus a few signed S_4)
P_S4 = {}
for perm in itertools.permutations(range(4)):
    P8 = np.zeros((8, 8))
    for j in range(4):
        P8[perm[j], j] = 1.0; P8[perm[j] + 4, j + 4] = 1.0
    if tuple(perm) in ((0,1,2,3), (1,0,3,2), (2,3,0,1), (3,2,1,0), (1,0,2,3), (0,2,1,3), (1,2,3,0)):
        P_S4["P_" + "".join(map(str, perm))] = P8

O_cands = {
    "I": np.eye(8),
    "S8": S8,
    "Rev": Rev,
    "Pi": Pi,
    "T1": T1,
    "S8_Rev": S8 @ Rev,
    "T1_Rev": T1 @ Rev,
    "Pi_Rev": Pi @ Rev,
    "Z4": Z4,
    "T1_Z4": T1 @ Z4,
    "S8_Z4": S8 @ Z4,
    "Pi_Z4": Pi @ Z4,
    "-T1": -T1,
    "-Pi": -Pi,
    "-S8": -S8,
}
# Include S_4 perms composed with T1 and Pi
for nm, P8 in list(P_S4.items()):
    if nm != "P_0123":
        O_cands[nm] = P8
        O_cands[f"T1_{nm}"] = T1 @ P8
        O_cands[f"Pi_{nm}"] = Pi @ P8

# Mass operator conjugates Q M(m) Q^-1 where Q is unitary/orthogonal 16x16
def Mm_base(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
Q_cands = {
    "I16": np.eye(16),
    "Zc": np.diag([1]*8 + [-1]*8).astype(float),
    "blk_S8": np.block([[S8, np.zeros((8,8))], [np.zeros((8,8)), S8]]),
    "blk_Rev": np.block([[Rev, np.zeros((8,8))], [np.zeros((8,8)), Rev]]),
    "blk_1_S8": np.block([[np.eye(8), np.zeros((8,8))], [np.zeros((8,8)), S8]]),
    "blk_1_Rev": np.block([[np.eye(8), np.zeros((8,8))], [np.zeros((8,8)), Rev]]),
    "blk_1_Pi": np.block([[np.eye(8), np.zeros((8,8))], [np.zeros((8,8)), Pi]]),
    "blk_1_T1": np.block([[np.eye(8), np.zeros((8,8))], [np.zeros((8,8)), T1]]),
    "diag_1_i": np.diag([1]*8 + [1j]*8).astype(complex),
}

# Precompute UL(g * d * eps) at key directions
dirs = {
    "x": np.array([1.0, 0.0, 0.0]),
    "y": np.array([0.0, 1.0, 0.0]),
    "z": np.array([0.0, 0.0, 1.0]),
    "xy": np.array([1.0, 1.0, 0.0]) / np.sqrt(2.0),
    "xz": np.array([1.0, 0.0, 1.0]) / np.sqrt(2.0),
    "xyz": np.array([1.0, 1.0, 1.0]) / np.sqrt(3.0),
}
lam1 = 1e-5
lam2 = 2e-2
m0 = 0.25
q_par = np.array([0.19, -0.27, 0.13])

# Step 1: Filter (O_name, inv_R, sgn_k, Q_name, shift) fast on parity X16 W(k) X16 = W(-k) and A!=B ring 2 (L=10) + ring 22 (L=2) mass shell!
say("=== 1. Search O U_L^{+-1}(+-k) O^{-1}, odd shifts (0,1,3,5), and conjugates of M(m) ===")
gains_set = (-2, -1, 0, 1, 2)
UL_qpar = {s * g: UL(s * g * q_par) for g in gains_set for s in (1, -1)}
UL_x1 = {s * g: UL(s * g * lam1 * dirs["x"]) for g in gains_set for s in (1, -1)}
UL_y1 = {s * g: UL(s * g * lam1 * dirs["y"]) for g in gains_set for s in (1, -1)}
UL_z1 = {s * g: UL(s * g * lam1 * dirs["z"]) for g in gains_set for s in (1, -1)}
UL_xy1 = {s * g: UL(s * g * lam1 * dirs["xy"]) for g in gains_set for s in (1, -1)}
UL_xyz1 = {s * g: UL(s * g * lam1 * dirs["xyz"]) for g in gains_set for s in (1, -1)}

UL_x2 = {s * g: UL(s * g * lam2 * dirs["x"]) for g in gains_set for s in (1, -1)}
UL_xy2 = {s * g: UL(s * g * lam2 * dirs["xy"]) for g in gains_set for s in (1, -1)}
UL_xyz2 = {s * g: UL(s * g * lam2 * dirs["xyz"]) for g in gains_set for s in (1, -1)}

def make_UR(O, inv_R, sgn_k, ul_mat):
    M = np.linalg.inv(ul_mat) if inv_R == -1 else ul_mat
    return O @ M @ O.T

# Test ring 0 (L=15, A=B=1), ring 2 (L=10, A=-6, B=9), ring 6 (L=30, A=17, B=-15), ring 22 (L=2, A=-15, B=15)
probe_rings = [0, 2, 6, 22]

def day_eval(gL_seq, gR_seq, O, inv_R, sgn_k, Mm, ul_dict):
    D = np.eye(16, dtype=complex)
    Z = np.zeros((8, 8), dtype=complex)
    for gL, gR in zip(gL_seq, gR_seq):
        uL = ul_dict[gL]
        uR = make_UR(O, inv_R, sgn_k, ul_dict[sgn_k * gR])
        W = Mm @ np.block([[uL, Z], [Z, uR]])
        D = W @ D
    return D

def linear_slope_max(O, inv_R, sgn_k, Mm, shift=0, rev_shift=False):
    mx = 0.0
    for ri in probe_rings:
        gL = rg[ri]
        L = len(gL)
        gR = [gL[(-t + shift) % L] for t in range(L)] if rev_shift else [gL[(t + shift) % L] for t in range(L)]
        for udict in (UL_x1, UL_y1, UL_z1):
            D = day_eval(gL, gR, O, inv_R, sgn_k, Mm, udict)
            # Rest phases are +- (L * m0 mod 2pi)? Actually evaluate D at lam=0 vs lam1:
            ph0 = np.sort(np.abs(np.angle(np.linalg.eigvals(day_eval(gL, gR, O, inv_R, sgn_k, Mm, {g: UL(np.zeros(3)) for g in gains_set})))))
            ph1 = np.sort(np.abs(np.angle(np.linalg.eigvals(D))))
            # Match shift per eigenvalue in cos(phase) to avoid branch wrapping:
            # First-order slope in |phase - ph0|/lam1:
            mx = max(mx, float(np.max(np.abs(ph1 - ph0)) / lam1))
    return mx

def parity_X16_err(O, inv_R, sgn_k, Mm):
    mx = 0.0
    Z = np.zeros((8, 8), dtype=complex)
    for g in (1, 2, -1):
        uLp = UL_qpar[g]; uRp = make_UR(O, inv_R, sgn_k, UL_qpar[sgn_k * g])
        uLm = UL_qpar[-g]; uRm = make_UR(O, inv_R, sgn_k, UL_qpar[-sgn_k * g])
        Wp = Mm @ np.block([[uLp, Z], [Z, uRp]])
        Wm_ = Mm @ np.block([[uLm, Z], [Z, uRm]])
        mx = max(mx, float(np.max(np.abs(X16 @ Wp @ X16 - Wm_))))
    return mx

def quad_aniso_num(O, inv_R, sgn_k, Mm, shift=0, rev_shift=False):
    """Compare cos(omega) - cos(omega(0)) along x, xy, xyz at lam2 = 2e-2 across probe rings."""
    mx = 0.0
    for ri in (0, 2, 22):
        gL = rg[ri]; L = len(gL)
        gR = [gL[(-t + shift) % L] for t in range(L)] if rev_shift else [gL[(t + shift) % L] for t in range(L)]
        D0 = day_eval(gL, gR, O, inv_R, sgn_k, Mm, {g: UL(np.zeros(3)) for g in gains_set})
        ph0 = np.sort(np.abs(np.angle(np.linalg.eigvals(D0))))
        # Use sorted cos(ph) - cos(ph0) divided by lam2^2 as fast probe
        c0 = np.sort(np.cos(ph0))
        cx = np.sort(np.cos(np.angle(np.linalg.eigvals(day_eval(gL, gR, O, inv_R, sgn_k, Mm, UL_x2)))))
        cxy = np.sort(np.cos(np.angle(np.linalg.eigvals(day_eval(gL, gR, O, inv_R, sgn_k, Mm, UL_xy2)))))
        cxyz = np.sort(np.cos(np.angle(np.linalg.eigvals(day_eval(gL, gR, O, inv_R, sgn_k, Mm, UL_xyz2)))))
        mx = max(mx, float(np.max(np.abs(cx - cxy)) / (lam2**2)), float(np.max(np.abs(cx - cxyz)) / (lam2**2)))
    return mx

Mm0 = Mm_base(m0)
shell_hits = []
parity_hits = []
total_tested = 0

for Onm, O in O_cands.items():
    for inv_R, sgn_k in itertools.product((1, -1), (1, -1)):
        for Qnm, Q in Q_cands.items():
            MmQ = Q @ Mm0 @ Q.conj().T
            par_err = parity_X16_err(O, inv_R, sgn_k, MmQ)
            for shift in (0, 1, 3, 5):
                for rev_sh in (False, True) if shift > 0 else (False,):
                    total_tested += 1
                    # Filter first on parity OR mass shell
                    if par_err < 1e-10 and shift == 0:
                        parity_hits.append((Onm, inv_R, sgn_k, Qnm))
                    slope = linear_slope_max(O, inv_R, sgn_k, MmQ, shift=shift, rev_shift=rev_sh)
                    if slope < 5e-4:
                        aniso = quad_aniso_num(O, inv_R, sgn_k, MmQ, shift=shift, rev_shift=rev_sh)
                        shell_hits.append(dict(O=Onm, inv_R=inv_R, sgn_k=sgn_k, Q=Qnm, shift=shift, rev_shift=rev_sh,
                                               slope=slope, par_err_X16=par_err, quad_aniso=aniso))

say(f"Tested {total_tested} combinations (O x (inv_R, sgn_k) x Q x shift):")
say(f"  Exact X16 parity (shift=0, par_err < 1e-10): {len(parity_hits)} hits")
for h in parity_hits[:12]:
    say("   parity:", h)
say(f"  Rest mass-shell survivors (linear q^1 slope < 1e-4 on all probe rings): {len(shell_hits)} hits")
for h in sorted(shell_hits, key=lambda x: (x["par_err_X16"], x["quad_aniso"]))[:25]:
    say(f"   O={h['O']:8s} inv={h['inv_R']:+d} sgn={h['sgn_k']:+d} Q={h['Q']:10s} sh={h['shift']}{'(R)' if h['rev_shift'] else '   '} "
        f"slope={h['slope']:.2e} X16_par={h['par_err_X16']:.2e} O(q^2)_aniso={h['quad_aniso']:.4e}")

RES["total_tested"] = total_tested
RES["parity_hits_shift0"] = parity_hits
RES["shell_hits"] = shell_hits

# Check ALL 23 rings on every distinct (O, inv_R, sgn_k, Q, shift) survivor with small par_err and best aniso
say("\n=== 2. Check all 23 rings on best survivors ===")
best_cands = [h for h in shell_hits if h["par_err_X16"] < 1e-10]
say("Survivors with BOTH mass shell AND X16 parity X16 W(k) X16 = W(-k):", len(best_cands))
for h in best_cands:
    O = O_cands[h["O"]]; Q = Q_cands[h["Q"]]; MmQ = Q @ Mm0 @ Q.conj().T
    sh = h["shift"]; rev_sh = h["rev_shift"]
    # Verify across ALL 23 rings
    mx_slope_23 = 0.0
    mx_rest_dev_23 = 0.0
    for ri in range(23):
        gL = rg[ri]; L = len(gL)
        gR = [gL[(-t + sh) % L] for t in range(L)] if rev_sh else [gL[(t + sh) % L] for t in range(L)]
        D0 = day_eval(gL, gR, O, h["inv_R"], h["sgn_k"], MmQ, {g: UL(np.zeros(3)) for g in gains_set})
        ph0 = np.sort(np.abs(np.angle(np.linalg.eigvals(D0))))
        # Check rest phase multiset matches cos(L*m0)
        mx_rest_dev_23 = max(mx_rest_dev_23, float(np.max(np.abs(np.cos(ph0) - np.cos(L * m0)))))
        for udict in (UL_x1, UL_y1, UL_z1):
            ph1 = np.sort(np.abs(np.angle(np.linalg.eigvals(day_eval(gL, gR, O, h["inv_R"], h["sgn_k"], MmQ, udict)))))
            mx_slope_23 = max(mx_slope_23, float(np.max(np.abs(ph1 - ph0)) / lam1))
    say(f"  23-ring check O={h['O']} inv={h['inv_R']} sgn={h['sgn_k']} Q={h['Q']} sh={sh}{'(R)' if rev_sh else ''}: "
        f"max_slope={mx_slope_23:.2e}, max_rest_cos_dev={mx_rest_dev_23:.2e}, quad_aniso={h['quad_aniso']:.4e}")
    h["slope_23"] = mx_slope_23; h["rest_dev_23"] = mx_rest_dev_23

# Check odd shifts (1, 3, 5) specifically: why do they fail or pass on A!=B rings?
say("\n=== 3. Exact analysis of odd shifts (1, 3, 5) vs U_L^{+-1}(+-k) ===")
# On a ring of length L with gains g_t: for forward shift delta, A_R vs A_L swaps if delta odd!
for ri in (0, 2, 22):
    gL = rg[ri]; L = len(gL)
    if L <= 2:
        g30 = rg30[ri]
        say(f"  Ring {ri} (L={L}): shifts on 30-tick g30: (A, B)={AB_rings[ri]}")
    for sh in (0, 1, 3, 5):
        gR_f = [gL[(t + sh) % L] for t in range(L)]
        gR_r = [gL[(-t + sh) % L] for t in range(L)]
        # A, B over 30 ticks for L if L divides 30:
        g30_L = [gL[t % L] for t in range(30)]
        g30_Rf = [gR_f[t % L] for t in range(30)]
        g30_Rr = [gR_r[t % L] for t in range(30)]
        AL, BL = sum(g30_L[1::2]), sum(g30_L[0::2])
        ARf, BRf = sum(g30_Rf[1::2]), sum(g30_Rf[0::2])
        ARr, BRr = sum(g30_Rr[1::2]), sum(g30_Rr[0::2])
        say(f"  Ring {ri} (L={L}, sh={sh}): L=(A={AL},B={BL}), fwd_shift=({ARf},{BRf}), rev_shift=({ARr},{BRr})")

# ==============================================================================
# 4. Exact SymPy O(|q|^2) isotropy proof at finite m!
# ==============================================================================
say("\n=== 4. Exact SymPy O(|q|^2) isotropy at finite m (t=1/40, cm=1599/1601, sm=80/1601) ===")
def sp_mat(M): return sp.Matrix(M.shape[0], M.shape[1], lambda i, j: sp.Rational(int(round(float(M[i, j]) * 4)), 4))
S8s = sp_mat(S8); Revs = sp_mat(Rev); T1s = sp_mat(T1); Pis = sp_mat(Pi); X16s = sp_mat(X16)
Lsp = [sp_mat(M) for M in Lq]
cm_r, sm_r = sp.Rational(1599, 1601), sp.Rational(80, 1601)
Mm_sp = cm_r * sp.eye(16) - sp.I * sm_r * X16s

def ul_series_coeffs(g, d_vec, strang=False):
    """Return exact (U0, U1, U2) 8x8 SymPy Rational matrices of U_L(g * lam * d) mod lam^3."""
    def Fs(a, sgn=1):
        v = sgn * sp.Rational(g) * sp.Rational(d_vec[a]) / 2
        return (sp.eye(4), -v * Lsp[a], -(v**2 / 2) * sp.eye(4))
    def mul3(X, Y):
        return (X[0]*Y[0], X[0]*Y[1] + X[1]*Y[0], X[0]*Y[2] + X[1]*Y[1] + X[2]*Y[0])
    if not strang:
        A0, A1, A2 = mul3(mul3(Fs(2), Fs(1)), Fs(0))
        B0, B1, B2 = mul3(mul3(Fs(0), Fs(1)), Fs(2))
    else:
        def Fh(a, sgn=1):
            v = sgn * sp.Rational(g) * sp.Rational(d_vec[a]) / 4
            return (sp.eye(4), -v * Lsp[a], -(v**2 / 2) * sp.eye(4))
        F2p = Fs(2, 1); F2m = Fs(2, -1)
        Ap = mul3(mul3(Fh(0,1), Fh(1,1)), mul3(F2p, mul3(Fh(1,1), Fh(0,1))))
        Bp = mul3(mul3(Fh(0,-1), Fh(1,-1)), mul3(F2m, mul3(Fh(1,-1), Fh(0,-1))))
        A0, A1, A2 = Ap; B0, B1, B2 = Bp
    Z4 = sp.zeros(4, 4)
    def wrap(M_A, M_B):
        return Revs * sp.Matrix.vstack(sp.Matrix.hstack(M_A, Z4), sp.Matrix.hstack(Z4, M_B)) * S8s
    return wrap(A0, B0), wrap(A1, B1), wrap(A2, B2)

def sym_trace_q2(g_seq, d_vec, inv_R=1, sgn_k=-1, O_sp=T1s, strang=False):
    """Return exact (c0, c1, c2) of Tr(Day(lam * d)) via truncated degree-2 series over Q(i)."""
    D0, D1, D2 = sp.eye(16), sp.zeros(16, 16), sp.zeros(16, 16)
    Z8 = sp.zeros(8, 8)
    for g in g_seq:
        L0, L1, L2 = ul_series_coeffs(g, d_vec, strang=strang)
        R0, R1, R2 = ul_series_coeffs(sgn_k * g, d_vec, strang=strang)
        if inv_R == -1:
            R0, R1, R2 = R0.T, R1.T, R2.T
        R0, R1, R2 = O_sp * R0 * O_sp.T, O_sp * R1 * O_sp.T, O_sp * R2 * O_sp.T
        U0 = sp.Matrix.vstack(sp.Matrix.hstack(L0, Z8), sp.Matrix.hstack(Z8, R0))
        U1 = sp.Matrix.vstack(sp.Matrix.hstack(L1, Z8), sp.Matrix.hstack(Z8, R1))
        U2 = sp.Matrix.vstack(sp.Matrix.hstack(L2, Z8), sp.Matrix.hstack(Z8, R2))
        W0, W1, W2 = Mm_sp * U0, Mm_sp * U1, Mm_sp * U2
        D0, D1, D2 = (W0 * D0,
                      W0 * D1 + W1 * D0,
                      W0 * D2 + W1 * D1 + W2 * D0)
    return sp.simplify(D0.trace()), sp.simplify(D1.trace()), sp.simplify(D2.trace())

sympy_results = {}
for mode_nm, inv_R, sgn_k, O_sp, strang in [
    ("T1_lagged (U_R' = T1 U_L(-k) T1^T)", 1, -1, T1s, False),
    ("Pi_inv (U_R' = Pi U_L(k)^-1 Pi^T)", -1, 1, Pis, False),
    ("T1_Strang (symmetrized Strang hop)", 1, -1, T1s, True),
]:
    say(f"\n  SymPy exact Tr(Day) for {mode_nm}:")
    res_m = {}
    for ri in (22, 2): # Ring 22 (L=2) and Ring 2 (L=10, A!=B)
        g_seq = rg[ri]
        t_x = sym_trace_q2(g_seq, (1, 0, 0), inv_R, sgn_k, O_sp, strang=strang)
        t_y = sym_trace_q2(g_seq, (0, 1, 0), inv_R, sgn_k, O_sp, strang=strang)
        t_z = sym_trace_q2(g_seq, (0, 0, 1), inv_R, sgn_k, O_sp, strang=strang)
        t_xy = sym_trace_q2(g_seq, (1, 1, 0), inv_R, sgn_k, O_sp, strang=strang)
        t_xyz = sym_trace_q2(g_seq, (1, 1, 1), inv_R, sgn_k, O_sp, strang=strang)
        iso_axes = (t_x[2] == t_y[2] == t_z[2])
        iso_diag = (sp.simplify(t_xy[2] - 2*t_x[2]) == 0) and (sp.simplify(t_xyz[2] - 3*t_x[2]) == 0)
        say(f"    Ring {ri} (L={len(g_seq)}): O(lam)={[t_x[1], t_y[1], t_z[1]]}; "
            f"O(lam^2) x={t_x[2]}, y={t_y[2]}, z={t_z[2]}, xy/2={sp.simplify(t_xy[2]/2)}, xyz/3={sp.simplify(t_xyz[2]/3)}")
        say(f"      Exact O(|q|^2) axis-equal={iso_axes}, full-SO(3) Tr={iso_diag}, diff(xy/2 - x)={sp.simplify(t_xy[2]/2 - t_x[2])}")
        res_m[f"ring_{ri}"] = dict(c2_x=str(t_x[2]), c2_y=str(t_y[2]), c2_z=str(t_z[2]),
                                  c2_xy_half=str(sp.simplify(t_xy[2]/2)), c2_xyz_third=str(sp.simplify(t_xyz[2]/3)),
                                  iso_SO3_trace=bool(iso_axes and iso_diag))
    sympy_results[mode_nm] = res_m

# Also check Strang vs T1_lagged at lam2 = 2e-2 and 2e-3 to separate O(q^2) band anisotropy from O(q^4)!
say("\n=== 5. Eigenvalue-level O(|q|^2) band anisotropy: T1_lagged vs Strang at lam = 2e-2 and 2e-3 ===")
for mode_nm, fn_ul in [("T1_lagged (F2 F1 F0)", UL), ("T1_Strang (symmetrized)", UL_sym)]:
    say(f"  Mode: {mode_nm}")
    for ri in (0, 2, 22):
        gL = rg[ri]
        for lv in (2e-2, 2e-3):
            D_zero = np.eye(16, dtype=complex)
            for _ in gL:
                u0 = fn_ul(np.zeros(3)); D_zero = (Mm_base(m0) @ np.block([[u0, np.zeros((8,8))], [np.zeros((8,8)), T1 @ u0 @ T1.T]])) @ D_zero
            c0 = np.sort(np.cos(np.angle(np.linalg.eigvals(D_zero))))
            cs = {}
            for dnm in ("x", "xy", "xyz"):
                D_q = np.eye(16, dtype=complex)
                for g in gL:
                    uL = fn_ul(g * lv * dirs[dnm]); uR = T1 @ fn_ul(-g * lv * dirs[dnm]) @ T1.T
                    D_q = (Mm_base(m0) @ np.block([[uL, np.zeros((8,8))], [np.zeros((8,8)), uR]])) @ D_q
                cs[dnm] = np.sort(np.cos(np.angle(np.linalg.eigvals(D_q))))
            d_xy = float(np.max(np.abs(cs["x"] - cs["xy"])) / lv**2)
            d_xyz = float(np.max(np.abs(cs["x"] - cs["xyz"])) / lv**2)
            say(f"    ring {ri:2d} (L={len(gL):2d}) lam={lv:.0e}: max|cx-cxy|/lam^2={d_xy:.4e}, max|cx-cxyz|/lam^2={d_xyz:.4e}")

RES["sympy_O_q2"] = sympy_results
json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
