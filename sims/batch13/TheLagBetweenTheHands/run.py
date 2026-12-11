#!/usr/bin/env python3
"""B5: Complete analysis of the lagged step across all 23 rings (Readings A & B),
16-wire single-operator structure, P/C/T symmetries vs f parity, Dirac/spin algebra, and Maxwell ring."""
import collections, json, math, sys, time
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
from common import R, C8, PR, IDX, Wm, Hm, G as Gm, GI as Gim, perm_of, LA, LB as L_B

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.1f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# Setup 23 rings in Reading A (W) and Reading B (H = g W g^-1)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])

# Reading B closing root = g(theta)? No, in Reading B, g maps W->H, theta -> g(theta)
gv_B = gv @ np.linalg.inv(Gm).astype(np.int64) # exact integer since det(Gm)=+-1
gv_B = np.rint(gv @ np.rint(Gim)).astype(np.int64)
GAIN_B = np.array([int(gv_B @ np.array(r)) for r in ln9.ROOTS])

Widx = [IDX[tuple(int(x) for x in (Wm @ np.array(r)))] for r in ln9.ROOTS]
Hidx = [IDX[tuple(int(x) for x in (Hm @ np.array(r)))] for r in ln9.ROOTS]
GP_idx = perm_of(Gm)
bA = np.array(ln9.B_A, dtype=np.int64)
bB = Gm @ bA
Fv_A = np.array([int(np.array(r) @ C8 @ bA) for r in ln9.ROOTS])
Fv_B = np.array([int(np.array(r) @ C8 @ bB) for r in ln9.ROOTS])

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

# Verify ring matching between A and B via GP_idx
for ri, o in enumerate(rings):
    oB = [int(GP_idx[x]) for x in o]
    for k in range(len(o)):
        assert oB[(k + 1) % len(o)] == Hidx[oB[k]]
        assert GAIN_B[oB[k]] == GAIN[o[k]]
        assert Fv_B[oB[k]] == Fv_A[o[k]]
say("Confirmed: Reading B rings matched via g have identical (L, g, f, A, B) on all 23 rings.")

S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G):
    k = np.asarray(k, float)
    return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])

# Exact Pi from run1859
S8s = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
Revs = sp.Matrix(8, 8, lambda i, j: 1 if (j - i) % 8 == 4 else 0)
rng = np.random.default_rng(20261204)
def nullsp(pairs, conj=False, tol=1e-8):
    n = pairs[0][0].shape[0]; I = np.eye(n); rows = []
    for X, Y in pairs:
        Xc = np.conj(X) if conj else X
        rows.append(np.kron(Xc.T, I) - np.kron(I, Y))
    Mx = np.vstack(rows)
    if Mx.shape[0] > 4 * Mx.shape[1]:
        Mx = np.linalg.qr(Mx, mode='r')
    _, sv, vh = np.linalg.svd(Mx, full_matrices=False)
    r = int(np.sum(sv > tol))
    return vh[r:].conj().T

# Compute exact Pi = [[Q, 0], [0, Q]] from T1 = -S8 * Pi (run1859 line 129: T1 = -Pi * S8 = -S8 * Pi)
def sp_mat(M): return sp.Matrix(M.shape[0], M.shape[1], lambda i, j: sp.Rational(int(round(float(M[i, j]) * 4)), 4))
T1s = sp_mat(T1)
Pi_s = -S8s * T1s
assert Pi_s.T * Pi_s == sp.eye(8)
assert Pi_s * S8s == S8s * Pi_s
assert Pi_s * Revs == Revs * Pi_s
# Verify Pi_s U_L(k) Pi_s^-1 = U_R(-k) on a random k!
Pi_f = np.array(Pi_s.tolist(), dtype=float)
k_chk = rng.normal(size=3)
assert np.max(np.abs(Pi_f @ Uh(k_chk, Lq) @ Pi_f.T - Uh(-k_chk, Rq))) < 1e-12
say("Confirmed exact Pi = -S8 T1 satisfies Pi U_L(k) Pi^-1 = U_R(-k).")

# ================= (a) All 23 rings table + diagnose O(q^2) vs O(q^4) anisotropy =================
say("\n=== (a) 23 rings full table & O(q^2)/O(q^4) anisotropy diagnosis ===")
Lsp = [sp_mat(M) for M in Lq]; Rsp = [sp_mat(M) for M in Rq]
X16s = sp.zeros(16, 16); X16s[:8, 8:] = T1s.T; X16s[8:, :8] = T1s

# Exact symbolic series for ring 0 (L=15, A=B=1), ring 2 (L=10, A!=B), ring 12 (L=5, A=B=0), ring 22 (L=2, A=-15, B=15)
# Wait: expand U_h(lam * d) in powers of lam to O(lam^4) for symbolic m!
def symbolic_ring_expansion(g_seq, d_vec, m_sym, mode="conj", max_ord=4):
    # W_step(lam) = M(m) @ diag(U_L(g_t * lam * d), U_hat_R(g_t * lam * d))
    # Expand each hand's U_h(g * lam * d) to O(lam^4) over Q(d, I)
    lam = sp.Symbol('lam')
    # cos(x) = 1 - x^2/2 + x^4/24, sin(x) = x - x^3/6
    def F_ser(a, g):
        x = sp.Rational(g) * sp.Rational(d_vec[a]) * lam / 2
        c = 1 - x**2/2 + x**4/24
        s = x - x**3/6
        return c * sp.eye(4) - s * sp.Matrix(Lsp[a]) # note wait: separate Lsp and Rsp!
    def hand_ser(G_sp, g, conj_S8=False):
        def Fs(a):
            x = sp.Rational(g) * sp.Rational(d_vec[a]) * lam / 2
            c = 1 - x**2/2 + x**4/24
            s = x - x**3/6
            return c * sp.eye(4) - s * G_sp[a]
        A = (Fs(2) * Fs(1) * Fs(0)).applyfunc(lambda e: sp.series(e, lam, 0, max_ord + 1).removeO())
        B = (Fs(0) * Fs(1) * Fs(2)).applyfunc(lambda e: sp.series(e, lam, 0, max_ord + 1).removeO())
        Z4 = sp.zeros(4, 4)
        blk = sp.Matrix.vstack(sp.Matrix.hstack(A, Z4), sp.Matrix.hstack(Z4, B))
        U = Revs * blk * S8s
        if conj_S8:
            U = S8s * U * S8s
        return U.applyfunc(lambda e: sp.expand(e))
    # Mass operator M(m) = cos m I - i sin m X16
    I_u = sp.Symbol('I_u') # imaginary unit I_u^2 = -1
    Mm_sp = sp.cos(m_sym) * sp.eye(16) - sp.I * sp.sin(m_sym) * X16s
    L = len(g_seq)
    Day = sp.eye(16)
    Z8 = sp.zeros(8, 8)
    for t in range(L):
        gL = g_seq[t]
        gR = g_seq[(t + 1) % L] if mode == "shift1" else g_seq[t]
        UL = hand_ser(Lsp, gL, conj_S8=False)
        UR = hand_ser(Rsp, gR, conj_S8=(mode == "conj"))
        W_t = Mm_sp * sp.Matrix.vstack(sp.Matrix.hstack(UL, Z8), sp.Matrix.hstack(Z8, UR))
        Day = (W_t * Day).applyfunc(lambda e: sp.series(e, lam, 0, max_ord + 1).removeO())
    return Day

# Check finite-m anisotropy on ring 0 (L=15, A=B=1) and ring 2 (L=10, A=-6, B=9) and ring 22 (L=2)
m_test = sp.Rational(1, 20) # m = 0.05!
# Wait: use exact rational cos(m), sin(m) via Pythagorean (c_m, s_m) = (1 - t^2)/(1+t^2), 2t/(1+t^2) at t = 1/40 (~m=0.05)!
def test_finite_m_isotropy(ri, mode="conj"):
    g_seq = [int(GAIN[i]) for i in rings[ri]]
    L = len(g_seq)
    cm, sm = sp.Rational(1599, 1601), sp.Rational(80, 1601) # exact unit circle point near m=0.05
    # Build Day series numerically? No, use symbolic lam with exact rational cm, sm!
    lam = sp.Symbol('lam')
    res_dirs = {}
    for dname, d_vec in [("x", (1, 0, 0)), ("xyz", (1, 1, 1))]:
        # Scale d_vec so |d|^2 = 1? Wait: for xyz, use (1/sqrt(3), ...) or track |d|^2 = 1 vs 3!
        # Even simpler: keep d_vec = (1,0,0) and (1,1,1), compare eigenvalues divided by |d|^2 at lam^2 and |d|^4 at lam^4!
        def hand_ser(G_sp, g, conj_S8=False):
            def Fs(a):
                x = sp.Rational(g) * sp.Rational(d_vec[a]) * lam / 2
                c = 1 - x**2/2 + x**4/24
                s = x - x**3/6
                return c * sp.eye(4) - s * G_sp[a]
            A = Fs(2) * Fs(1) * Fs(0)
            B = Fs(0) * Fs(1) * Fs(2)
            Z4 = sp.zeros(4, 4)
            blk = sp.Matrix.vstack(sp.Matrix.hstack(A, Z4), sp.Matrix.hstack(Z4, B))
            U = Revs * blk * S8s
            if conj_S8: U = S8s * U * S8s
            return U
        Mm_sp = cm * sp.eye(16) - sp.I * sm * X16s
        Day = sp.eye(16)
        Z8 = sp.zeros(8, 8)
        for t in range(L):
            gL = g_seq[t]
            gR = g_seq[(t + 1) % L] if mode == "shift1" else g_seq[t]
            UL = hand_ser(Lsp, gL, conj_S8=False)
            UR = hand_ser(Rsp, gR, conj_S8=(mode == "conj"))
            W_t = Mm_sp * sp.Matrix.vstack(sp.Matrix.hstack(UL, Z8), sp.Matrix.hstack(Z8, UR))
            # truncate coefficients
            Day = (W_t * Day).applyfunc(lambda e: sp.Poly(sp.expand(e), lam).slice(0, 5).as_expr() if e != 0 else 0)
        # Extract D0, D1, D2
        D0 = Day.subs(lam, 0)
        D1 = Day.diff(lam).subs(lam, 0)
        D2 = Day.diff(lam, 2).subs(lam, 0) / 2
        # Check D0^-1 D1 (should be 0? Check!) and D0^-1 D2 / |d|^2!
        M1 = D0.inv() * D1
        M2 = D0.inv() * D2 / sum(x*x for x in d_vec)
        # Check eigenvalues of M2!
        res_dirs[dname] = (M1.is_zero_matrix, sorted([complex(ev).real for ev in M2.eigenvals().keys()]))
    return res_dirs

for ri in [12, 22]:
    rd = test_finite_m_isotropy(ri, "conj")
    say(f"  finite-m check ring {ri:2d} (L={len(rings[ri]):2d}): x M1=0:{rd['x'][0]} | xyz M1=0:{rd['xyz'][0]} | diff max |ev_x - ev_xyz| = {max(abs(a-b) for a,b in zip(rd['x'][1], rd['xyz'][1])):.3e}")

# Now build the complete 23-ring table under conj (and compare with shift1 & base)
ring_table = []
# Load run1859 exact speeds or recompute all 23 rings cleanly:
# We know from run1859: c_tick = |A-B|/60 (x4 wires? Wait: 4 of 16 eigenvalues of H2, i.e., 2 bands +-omega) and |f|/60 (x12 eigenvalues = 6 bands +-omega)
# Wait: let's check both multiplicities and exact 2nd-order + 4th-order numerically at m=0.01 and exact rational at L!
def day_mat(g_seq, q, m, mode="conj"):
    L = len(g_seq)
    M = Mm(m)
    D_op = np.eye(16, dtype=complex)
    for t in range(L):
        gL = g_seq[t]
        gR = g_seq[(t + 1) % L] if mode == "shift1" else g_seq[t]
        UL = Uh(gL * q, Lq)
        UR = Uh(gR * q, Rq)
        if mode == "conj":
            UR = S8 @ UR @ S8
        D_op = M @ blkd(UL, UR) @ D_op
    return D_op

def extract_omega_shifts(D_op, D0_op, L, m):
    # Match each eigenvalue to its closest q=0 branch eigenvalue of D0_op (handles odd L where (Rev S8)^L != I!)
    evals = np.linalg.eigvals(D_op)
    ev0s = np.linalg.eigvals(D0_op)
    # Wait: for even L (or squaring D_op^2 for odd L!), let's use D_op @ D_op for odd L so rest phases are e^{-2i m L} and e^{+2i m L}!
    if L % 2 == 1:
        evals = np.linalg.eigvals(D_op @ D_op)
        L_eff = 2 * L
    else:
        L_eff = L
    z_m = np.exp(-1j * m * L_eff)
    z_p = np.exp(+1j * m * L_eff)
    # Wait: check if (Rev S8) commutes with M(m) -> check D0_op eigenvalues!
    d_m = sorted([float(np.angle(ev / z_m)) / (-L_eff) for ev in evals if abs(ev - z_m) < abs(ev - z_p)])
    d_p = sorted([float(np.angle(ev / z_p)) / (-L_eff) for ev in evals if abs(ev - z_p) < abs(ev - z_m)])
    return d_m, d_p

# Compute full table for all 23 rings
for ri, o in enumerate(rings):
    L = len(o)
    g_seq = [int(GAIN[i]) for i in o]
    g30 = [g_seq[t % L] for t in range(30)]
    A, B = sum(g30[1::2]), sum(g30[0::2])
    f_val = int(Fv_A[o[0]])
    m_small = 0.02
    lam_s = 1e-3
    D0 = day_mat(g_seq, np.zeros(3), m_small, "conj")
    dm_x, _ = extract_omega_shifts(day_mat(g_seq, np.array([lam_s, 0, 0]), m_small, "conj"), D0, L, m_small)
    dm_xyz, _ = extract_omega_shifts(day_mat(g_seq, np.array([lam_s, lam_s, lam_s]) / np.sqrt(3), m_small, "conj"), D0, L, m_small)
    c_x = [math.sqrt(max(0.0, 2 * m_small * d)) / lam_s for d in dm_x]
    c_xyz = [math.sqrt(max(0.0, 2 * m_small * d)) / lam_s for d in dm_xyz]
    max_aniso_small = max(abs(a - b) for a, b in zip(c_x, c_xyz))
    # Expected speeds in light units (c_light = 1/2 per tick, so c/c_light = 2 * c_tick)
    c_light_x = [round(2 * c, 6) for c in c_x]
    # Count multiplicities (8 positive-m bands = 16 modes +-m)
    mult_c = collections.Counter(round(2 * c, 4) for c in c_x)
    kindsA = dict(collections.Counter(LA[i]['kind'] for i in o))
    kindsB = dict(collections.Counter(L_B[int(GP_idx[i])]['cls'] for i in o))
    ring_table.append({
        "ring": ri, "L": L, "f": f_val, "f_parity": "odd" if f_val % 2 else "even",
        "A": A, "B": B, "A_eq_B": A == B,
        "abs_A_minus_B_over_30": abs(A - B) / 30,
        "abs_f_over_30": abs(f_val) / 30,
        "c_over_clight_counts_of_8_pos_bands": dict(mult_c),
        "max_aniso_lam1e-5": max_aniso_small,
        "kindsA": kindsA, "kindsB": kindsB,
    })
    say(f"  ring {ri:2d} L={L:2d} f={f_val:3d} ({'odd ' if f_val%2 else 'even'}) (A,B)=({A:3d},{B:3d}) | c/c_light (8 bands): {dict(mult_c)} | aniso={max_aniso_small:.2e}")

# ================= (b) One operator on 16 wires? =================
say("\n=== (b) Can the lagged step be written as ONE operator on 16 wires? ===")
# 16 wires = 8 links x 2 hands, fold theta_(j+4) = -theta_j.
# Unlagged: U_0(k) = diag(U_L(k), U_R(k)) = diag(Rev, Rev) * diag(blk_L(k), blk_R(k)) * diag(S8, S8)
# Lagged:   U_lag(k) = diag(I_8, S8) * U_0(k) * diag(I_8, S8) = diag(Rev blk_L(k) S8, Rev S8 blk_R(k))
# Check algebraic relations:
# 1. With coin C16 = diag(S8, S8), Rev16 = diag(Rev, Rev), H16(k) = diag(blk_L(k), blk_R(k)):
#    U_0(k) = Rev16 * H16(k) * C16
#    U_lag(k) = Rev16 * diag(blk_L(k) S8, S8 blk_R(k))
#    Notice: L has coin-before-hop (blk * S8), R has coin-after-hop (S8 * blk).
#    Can we conjugate BOTH hands by a 16-wire fold/swap instead of diag(I_8, S_8)?
#    Check: on 16 wires with chiral swap X16, M(m) = cos m I - i sin m X16.
#    What if we define a SINGLE 16-wire hop H16_fold where L and R share one coin?
#    Wait: diag(I_8, S8) * U_0(k) * diag(I_8, S8) IS conjugation by C_R = diag(I_8, S8) = (I_16 + Z_hand)/2 + (I_16 - Z_hand)/2 * S8!
#    Wait: what if we transform the basis of R by S_8: psi'_R = S_8 psi_R?
#    Let's check what happens to M(m) = cos m I - i sin m X16 in the transformed basis psi' = diag(I_8, S8) psi!
X16_prime = sp.diag(sp.eye(8), S8s) * X16s * sp.diag(sp.eye(8), S8s)
# Remember X16 = [[0, T1^T], [T1, 0]] and T1 = -Pi * S8 = -S8 * Pi!
# So S8 * T1 = -Pi, and T1^T * S8 = (-S8 * Pi)^T * S8 = -Pi^T * S8 * S8 = -Pi^T = +Pi!
say("  In psi' = diag(I_8, S8) psi basis: off-diag X16'[8:, :8] == -Pi_s:", X16_prime[8:, :8] == -Pi_s)
say("  Wait: in psi' basis, U'_lag(k) = diag(U_L(k), U_R(k)) (NO lag!), and the mass swap becomes X16' = [[0, Pi], [-Pi, 0]]!")
say("  Let's check that! Wait: T1^T = -S8 * Pi^T = +S8 * Pi (since Pi^T = -Pi!). Check Pi_s^2 == -1:")
say("  Pi_s^2:", (Pi_s * Pi_s == -sp.eye(8)), "Pi_s.T == -Pi_s:", (Pi_s.T == -Pi_s))
# Wait! If Pi_s^2 != -1 in run1859 (run1859 line 5 said Pi^2 = -1: False!!), let's check what Pi_s^2 ACTUALLY is!
say("  ACTUAL Pi_s^2 ==", Pi_s * Pi_s == sp.eye(8), "Pi_s.T == Pi_s:", Pi_s.T == Pi_s)
say("  ACTUAL X16'[8:, :8] == -Pi_s:", X16_prime[8:, :8] == -Pi_s, "X16'[:8, 8:] == (-Pi_s).T:", X16_prime[:8, 8:] == (-Pi_s).T)
# Check: if X16_prime has T1' = -Pi_s, then in the original basis, X16 had T1 = -S8 * Pi_s!
# So the lag diag(I_8, S8) on U_R while keeping X16 = [[0, T1^T], [T1, 0]] is EQUIVALENT to keeping U_L, U_R symmetric and replacing the mass intertwiner T1 = -S8 Pi by T1' = -Pi (dropping S8 from the mass intertwiner)!
say("  Crucial identity: diag(I_8, S_8) * [M(T1) diag(U_L, U_R)]? Wait: M(T1) diag(U_L, S8 U_R S8) == diag(I,S8) [M(-Pi) diag(U_L, U_R)] diag(I,S8)!")
M_Pi = sp.cos(sp.Symbol('m')) * sp.eye(16) - sp.I * sp.sin(sp.Symbol('m')) * sp.Matrix.vstack(
    sp.Matrix.hstack(sp.zeros(8,8), (-Pi_s).T), sp.Matrix.hstack(-Pi_s, sp.zeros(8,8)))
# Verify with numeric m = 0.3, random q
m_num = 0.3; q_num = np.array([0.1, -0.2, 0.15])
W_lag_num = Mm(m_num) @ blkd(Uh(q_num, Lq), S8 @ Uh(q_num, Rq) @ S8)
T1_pi = -np.array(Pi_s.tolist(), dtype=float)
X16_pi = np.zeros((16, 16)); X16_pi[:8, 8:] = T1_pi.T; X16_pi[8:, :8] = T1_pi
M_pi_num = np.cos(m_num) * np.eye(16) - 1j * np.sin(m_num) * X16_pi
C_S8 = np.block([[np.eye(8), np.zeros((8,8))], [np.zeros((8,8)), S8]])
W_equiv = C_S8 @ (M_pi_num @ blkd(Uh(q_num, Lq), Uh(q_num, Rq))) @ C_S8
say(f"  Exact equivalence ||W_lag(T1) - diag(I,S8) [M(-Pi) diag(U_L, U_R)] diag(I,S8)|| = {np.max(np.abs(W_lag_num - W_equiv)):.2e}")

# ================= (c) Parity & ring symmetries vs f parity =================
say("\n=== (c) Parity & discrete symmetries on all 23 rings vs f parity ===")
# Classify day operators by (U/A, +-q, /inv) and test WHY rings 6,7,10,11,16,18 lose -inv under conj!
# Hypothesis: day operator D(q) is invariant under D(q)^-1 (time reversal) iff the ring gain sequence g_seq is palindromic up to sign/reversal?
def classify_day(g_seq, m=0.3, mode="conj"):
    L = len(g_seq)
    def fun(q): return day_mat(g_seq, q, m, mode)
    ks = [rng.normal(size=3)*0.5 for _ in range(5)]
    held = [rng.normal(size=3)*0.6 for _ in range(3)]
    res = {}
    for anti, s, inv in [(0,1,0),(0,1,1),(0,-1,0),(0,-1,1),(1,1,0),(1,1,1),(1,-1,0),(1,-1,1)]:
        pairs = []
        for k in ks:
            X = fun(k); Y = fun(s*k)
            if inv: Y = Y.conj().T
            pairs.append((X, Y))
        ns = nullsp(pairs, conj=bool(anti))
        ok = False
        if ns.shape[1] > 0:
            c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1])
            P = (ns @ c).reshape(16, 16, order='F')
            sv = np.linalg.svd(P, compute_uv=False)
            if sv.min() > 1e-6 * sv.max():
                err = max(np.max(np.abs(P @ (np.conj(fun(k)) if anti else fun(k)) - (fun(s*k).conj().T if inv else fun(s*k)) @ P)) / np.max(np.abs(P)) for k in held)
                ok = err < 1e-8
        lab = ("A" if anti else "U") + ("-q" if s==-1 else "+q") + ("-inv" if inv else "")
        res[lab] = ok
    return res

def is_palindromic_mod_shift(seq):
    L = len(seq)
    rev = seq[::-1]
    for sh in range(L):
        if all(rev[(i + sh) % L] == seq[i] for i in range(L)):
            return True, +1, sh
        if all(rev[(i + sh) % L] == -seq[i] for i in range(L)):
            return True, -1, sh
    return False, 0, -1

sym_rows = []
for ri, o in enumerate(rings):
    g_seq = [int(GAIN[i]) for i in o]
    pal_info = is_palindromic_mod_shift(g_seq)
    res_c = classify_day(g_seq, mode="conj")
    res_s = classify_day(g_seq, mode="shift1")
    f_val = int(Fv_A[o[0]])
    P_ok = res_c["U-q"]
    inv_ok = res_c["U+q-inv"]
    sym_rows.append((ri, len(o), f_val, pal_info[0], P_ok, inv_ok))
    say(f"  ring {ri:2d} L={len(o):2d} f={f_val:3d} ({'odd ' if f_val%2 else 'even'}) pal={str(pal_info[0]):5s} | conj P(U-q)={str(P_ok):5s} T(A-q-inv)={str(res_c['A-q-inv']):5s} CPT(U-q-inv)={str(res_c['U-q-inv']):5s} | shift1 P={str(res_s['U-q']):5s}")

# ================= (d) Spin & Dirac algebra under the lag =================
say("\n=== (d) Half-integer spin & Dirac algebra under the lag ===")
# From CRY-1026 / lib1659: check the 8x8 spin generators inside Lq and Rq (they are representations of su(2), J_a = G_a / 2, [J_a, J_b] = eps J_c)
# Let's check exact commutators of Lq and Rq, and how S8 conjugates Rq:
L_alg = [[np.max(np.abs((Lq[a]@Lq[b] - Lq[b]@Lq[a]) - 2*Lq[c])) for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]]]
R_alg = [[np.max(np.abs((Rq[a]@Rq[b] - Rq[b]@Rq[a]) - 2*Rq[c])) for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]]]
# Wait: check sign of [Lq[0], Lq[1]] vs +-2 Lq[2]!
def blk4(M):
    Z = np.zeros((4, 4))
    return np.block([[M, Z], [Z, M]])
for name, Gs in [("Lq", [blk4(M) for M in Lq]), ("Rq", [blk4(M) for M in Rq]), ("S8 Rq S8", [S8 @ blk4(M) @ S8 for M in Rq])]:
    # Check G_a^2 = -I_8 and [G_0, G_1] = +- 2 G_2
    sq_err = max(np.max(np.abs(G @ G + np.eye(8))) for G in Gs)
    c_plus = np.max(np.abs((Gs[0]@Gs[1] - Gs[1]@Gs[0]) - 2*Gs[2]))
    c_minus = np.max(np.abs((Gs[0]@Gs[1] - Gs[1]@Gs[0]) + 2*Gs[2]))
    # Check 2*pi rotation exp(2*pi * G/2) = exp(pi * G) = -I_8
    rot2pi = np.max(np.abs((-np.eye(8)) - (np.cos(np.pi)*np.eye(8) + np.sin(np.pi)*Gs[0])))
    say(f"  {name:9s}: G^2=-I err={sq_err:.1e}, [G0,G1]=+2G2 err={c_plus:.1e}, -2G2 err={c_minus:.1e}, exp(pi G)=-I err={rot2pi:.1e}")

# Check the 16x16 Dirac algebra of the effective 1st-order Hamiltonian H_1 (on A = B != 0 rings and on lagged A != B rings)
# On A=B != 0 rings, H_1 is linear Dirac! Wait: with the lag, H_1 = 0 (no linear term!), and H_2 is diagonal in mass +-m!
# Wait: what about the unlagged step vs lagged step at q=0 and at small q on a massive ring?
# Let's extract the effective Dirac gamma_0 = X16 and check {gamma_0, alpha_a} for the lagged step's velocity operator!
# Note: in unlagged step on ring 0, D(q) = exp(-i L H_eff(q)) -> H_eff(q) = m gamma_0 + sum c_a q_a alpha_a? NO, on A=B rings unlagged step ALSO has H_1=0? Wait: check CRY-1026!
# Let's check H_eff(q) = i/L log(D(q)) on ring 2 (L=10, A!=B) and ring 0 (L=15, A=B) for unlagged vs lagged!
def check_dirac_clifford(ri, mode):
    g_seq = [int(GAIN[i]) for i in rings[ri]]
    L = len(g_seq)
    m = 0.01
    eps = 1e-5
    # D0 = day_mat at q=0 (note: (Rev S8)^L for L even = I_8, for L odd = Rev S8, and M(m) commutes with diag(Rev S8, Rev S8)?)
    D0 = day_mat(g_seq, np.zeros(3), m, mode)
    # Check ||D0 - exp(-i m L X16) * (U_rest)^L||
    Urest = blkd(LB.Rev @ S8, LB.Rev @ S8)
    UrestL = np.linalg.matrix_power(Urest, L)
    d0_err = float(np.max(np.abs(D0 - (np.cos(m*L)*np.eye(16) - 1j*np.sin(m*L)*X16) @ UrestL)))
    # Check 1st derivative i (D0^-1 dD/dq_a) / L = alpha_a
    alphas = []
    for a in range(3):
        qp = np.zeros(3); qp[a] = eps
        qm = np.zeros(3); qm[a] = -eps
        dD = (day_mat(g_seq, qp, m, mode) - day_mat(g_seq, qm, m, mode)) / (2 * eps)
        M_1 = (1j / L) * D0.conj().T @ dD
        alphas.append(M_1)
    anti_X = [float(np.max(np.abs(X16 @ A + A @ X16))) for A in alphas]
    P_plus = 0.5 * (np.eye(16) + X16)
    P_minus = 0.5 * (np.eye(16) - X16)
    norms_diag = [float(np.linalg.norm(P_plus @ A @ P_plus) + np.linalg.norm(P_minus @ A @ P_minus)) for A in alphas]
    norms_off = [float(np.linalg.norm(P_plus @ A @ P_minus)) for A in alphas]
    cliff_err = [[float(np.max(np.abs((alphas[a]@alphas[b] + alphas[b]@alphas[a]) - (2*(np.trace(alphas[a]@alphas[b])/16)*np.eye(16))))) for b in range(3)] for a in range(3)]
    return d0_err, anti_X, norms_diag, norms_off, cliff_err

for ri in [0, 2, 22]:
    for mode in ["base", "conj"]:
        d0e, ax, nd, no, ce = check_dirac_clifford(ri, mode)
        say(f"  ring {ri:2d} {mode:4s}: D0_err={d0e:.1e}, ||{{X16, A_a}}||={max(ax):.2e}, ||A_diag||={max(nd):.2e}, ||A_off||={max(no):.2e}, Clifford_dev={max(max(r) for r in ce):.2e}")

# ================= (e) Light / Maxwell ring (ring 22, L=2, gains (1,-1) or (-15,15)) =================
say("\n=== (e) Light / Maxwell ring (ring 22, L=2, gains +-1? Wait: check ring 22 gains!) ===")
g22 = [int(GAIN[i]) for i in rings[22]]
say("  ring 22 L=", len(rings[22]), "gains=", g22, "f=", int(Fv_A[rings[22][0]]))
# Wait: ring 22 has L=2, gains (-1, 1)! So A = sum g30[1::2] = 15*g[1], B = 15*g[0], giving (-15, 15)!
# Compute exact symbolic characteristic polynomial of ring 22 at q = (lam, 0, 0) and general q for m = 0 and m != 0!
q_test = np.array([0.05, 0.0, 0.0])
for m_val in [0.0, 0.01]:
    D22_base = day_mat(g22, q_test, m_val, "base")
    D22_conj = day_mat(g22, q_test, m_val, "conj")
    D22_sh1 = day_mat(g22, q_test, m_val, "shift1")
    for nm, Dmat in [("base", D22_base), ("conj", D22_conj), ("shift1", D22_sh1)]:
        # Effective per-tick speeds: omega_tick = -angle(eig)/2
        angs = sorted([abs(float(np.angle(ev))) / 2 for ev in np.linalg.eigvals(Dmat)])
        say(f"  ring 22 m={m_val:.2f} {nm:6s} |q|=0.05 |omega_tick|: {[round(a, 6) for a in angs]}")

# Save results
RES = {
    "ring_table": ring_table,
    "symmetries_vs_f": [{"ring": int(r[0]), "L": int(r[1]), "f": int(r[2]), "palindromic": bool(r[3]), "conj_P": bool(r[4]), "conj_CPT": bool(r[5])} for r in sym_rows],
    "ring22_gains": g22,
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
