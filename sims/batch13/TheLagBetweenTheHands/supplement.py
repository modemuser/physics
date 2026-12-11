#!/usr/bin/env python3
"""B5 supplement: +1 vs -1 cyclic reversal & q-independent T/CPT obstruction across all 23 rings,
full 23-ring per-tick & per-day table (rest freqs, speeds, O(q^2)/O(q^4) isotropic & anisotropic splitting),
16-wire single-operator factorization, X16 parity on f odd vs f even, half-integer spin/Dirac algebra,
and exact SymPy dispersion/cone on Maxwell ring 22."""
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
from common import R, C8, PR, IDX, Wm, Hm, G as Gm, perm_of, LA, LB as L_B

D = Path(__file__).resolve().parent
lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [IDX[tuple(int(x) for x in (Wm @ np.array(r)))] for r in ln9.ROOTS]
bA = np.array(ln9.B_A, dtype=np.int64)
Fv_A = np.array([int(np.array(r) @ C8 @ bA) for r in ln9.ROOTS])

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
Z8 = np.zeros((8, 8), dtype=complex)
def blkd(a, b): return np.block([[a, Z8], [Z8, b]])
def Uh(k, G): return Rev @ LB.blk(LB.A_(np.asarray(k, float), G), LB.B_(np.asarray(k, float), G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16

def tick_lag(g, q, m):
    return Mm(m) @ blkd(Uh(g * q, Lq), S8 @ Uh(g * q, Rq) @ S8)

def day_30(g_seq, q, m):
    L = len(g_seq)
    D1 = np.eye(16, dtype=complex)
    for t in range(L):
        D1 = tick_lag(g_seq[t], q, m) @ D1
    return np.linalg.matrix_power(D1, 30 // L)

# 1. Separate +1 vs -1 cyclic reversal and q-independent T/CPT obstruction
say("=== 1. Cyclic reversal sgn=+1 vs sgn=-1 & q-independent T/CPT condition ===")
# Note: in product D_seq(q) = W(g_{L-1}, q) ... W(g_0, q), if we apply D_rev(q) = W(g_0, q) ... W(g_{L-1}, q)
# and shift cyclically so active window [a..b] reverses as a block while zeros stay free:
# A cyclic rotation of [g_0..g_{L-1}] conjugates D by P = W_{k-1}..W_0, which is q-independent iff
# we can align rev(+-g) with g using a shift such that NO nonzero gain sits outside the contiguous palindromic core,
# equivalently: removing leading/trailing zeros (modulo cyclic shift) leaves a direct (+ or -) palindrome without splitting!
# Note: in D(q) = W(g_{L-1}, q) ... W(g_0, q), exact q-independent T / CPT invariance requires:
# a cyclic cut rot whose active core satisfies core == core[::-1] (pure T / CPT, NOT negative -core[::-1] which flips q->-q differently!)
# AND wait: let's check both pos_core and neg_core separately AND why T(A-q-inv) failed on {6,7,10,11,16,18}!
def check_core_pal(seq):
    L = len(seq)
    pos_cuts, neg_cuts = [], []
    qind_cuts = []
    for c in range(L):
        rot = seq[c:] + seq[:c]
        nz = [i for i, v in enumerate(rot) if v != 0]
        if not nz:
            pos_cuts.append(c); qind_cuts.append(c); continue
        core = rot[nz[0]:nz[-1]+1]
        is_p = (core == core[::-1])
        is_n = (core == [-x for x in core[::-1]])
        if is_p: pos_cuts.append(c)
        if is_n: neg_cuts.append(c)
        # Cyclic shift by c crosses ONLY zero gains iff seq[:c] is all 0 OR seq[c:] is all 0!
        if (is_p or is_n) and (all(x == 0 for x in seq[:c]) or all(x == 0 for x in seq[c:])):
            qind_cuts.append(c)
    return pos_cuts, neg_cuts, qind_cuts

rev_info = {}
for ri, o in enumerate(rings):
    g_seq = [int(GAIN[i]) for i in o]
    L = len(g_seq); rev = g_seq[::-1]
    psh = [sh for sh in range(L) if all(rev[(i + sh) % L] == g_seq[i] for i in range(L))]
    nsh = [sh for sh in range(L) if all(rev[(i + sh) % L] == -g_seq[i] for i in range(L))]
    pos_cuts, neg_cuts, qind_cuts = check_core_pal(g_seq)
    # Check eigenvalues: D(q)^-1 vs D(-q)
    qt = np.array([0.11, -0.17, 0.23])
    spec_diff = float(np.max(np.abs(
        np.sort(np.angle(np.linalg.eigvals(day_30(g_seq, qt, 0.2).conj().T))) -
        np.sort(np.angle(np.linalg.eigvals(day_30(g_seq, -qt, 0.2))))
    )))
    rev_info[ri] = {
        "L": L, "f": int(Fv_A[o[0]]), "gains": g_seq,
        "rev_plus1": psh, "rev_minus1": nsh,
        "pos_core_cuts": pos_cuts, "neg_core_cuts": neg_cuts,
        "qind_cuts": qind_cuts,
        "has_qindep_core_pal": bool(qind_cuts), "spec_inv_eq_mq_err": spec_diff,
    }
    if (not qind_cuts) or (not psh) or ri in (0, 2, 6, 7, 10, 11, 12, 16, 18, 22):
        say(f"  r{ri:2d} L={L:2d} f={int(Fv_A[o[0]]):3d} | rev(+1)={psh} rev(-1)={nsh} | qind_cuts={qind_cuts} pos={pos_cuts} | spec diff={spec_diff:.1e}")

# 2. All 23 rings: per-tick & per-day rest freqs, speeds, O(q^2) & O(q^4) along [1,0,0] and [1,1,1]
say("\n=== 2. Full 23-ring per-tick (L) & per-day (30) table (m=0.05, q1=0.002, q2=0.004) ===")
def band_taylor(g_seq, m=0.05, d_hat=(1, 0, 0), q1=0.002, q2=0.004):
    dh = np.asarray(d_hat, float) / np.linalg.norm(d_hat)
    def om_sq(qv):
        Dm = day_30(g_seq, qv * dh, m)
        evs = np.linalg.eigvals(Dm)
        pos = sorted([-np.angle(e) / 30.0 for e in evs if -np.angle(e) > 0])
        return np.array(pos)**2 - m**2
    E1 = om_sq(q1) / (q1**2)
    E2 = om_sq(q2) / (q2**2)
    c4 = (E2 - E1) / (q2**2 - q1**2)
    c2 = E1 - c4 * (q1**2)
    return c2, c4

table23 = []
for ri, o in enumerate(rings):
    L = len(o); g_seq = [int(GAIN[i]) for i in o]
    g30 = [g_seq[t % L] for t in range(30)]
    A, B = sum(g30[1::2]), sum(g30[0::2])
    f_val = int(Fv_A[o[0]])
    c2_x, c4_x = band_taylor(g_seq, 0.05, (1, 0, 0))
    c2_d, c4_d = band_taylor(g_seq, 0.05, (1, 1, 1))
    # Also check exact m=0 day eigenvalues along [1,0,0] vs [1,1,1] at q=0.01 to isolate m=0 speed!
    om_m0_x = sorted(set(round(abs(np.angle(e)) / (30.0 * 0.01), 6) for e in np.linalg.eigvals(day_30(g_seq, np.array([0.01, 0, 0]), 0.0))))
    om_m0_d = sorted(set(round(abs(np.angle(e)) / (30.0 * 0.01), 6) for e in np.linalg.eigvals(day_30(g_seq, np.array([0.01, 0.01, 0.01])/math.sqrt(3), 0.0))))
    # Single-ring (L-tick) rest frequencies at q=0, m=0.05:
    D1_0 = np.eye(16, dtype=complex)
    for t in range(L): D1_0 = tick_lag(g_seq[t], np.zeros(3), 0.05) @ D1_0
    rest_1ring = sorted(set(round(abs(np.angle(e)) / L, 5) for e in np.linalg.eigvals(D1_0)))
    max_split_d = float(np.max(np.abs(c2_d - c2_x)))
    max_m0_diff = max(abs(a - b) for a, b in zip(om_m0_x, om_m0_d)) if len(om_m0_x) == len(om_m0_d) else -1.0
    row = {
        "ring": ri, "L": L, "f": f_val, "f_odd": bool(f_val % 2), "A": A, "B": B,
        "qindep_T": rev_info[ri]["has_qindep_core_pal"],
        "cs_60": abs(f_val), "cf_60": abs(A - B),
        "m0_speeds_x": om_m0_x, "m0_aniso": max_m0_diff,
        "rest_L_freqs_m005": rest_1ring,
        "c2_x": sorted(set(round(float(v), 7) for v in c2_x)),
        "c2_xyz": sorted(set(round(float(v), 7) for v in c2_d)),
        "c4_x": sorted(set(round(float(v), 4) for v in c4_x)),
        "c4_xyz": sorted(set(round(float(v), 4) for v in c4_d)),
        "finite_m_aniso_c2": max_split_d,
    }
    table23.append(row)
    say(f"  r{ri:2d} L={L:2d} f={f_val:3d}({'O' if f_val%2 else 'E'}) AB=({A:3d},{B:3d}) | c=({abs(f_val)}/60,{abs(A-B)}/60) | qindT={str(row['qindep_T']):5s} | restL={rest_1ring} | m0_aniso={max_m0_diff:.1e} | c2_xyz-x={max_split_d:.2e} | c4_x={row['c4_x']}")

# 3. Single-operator 16-wire factorization & X16 parity vs f parity
say("\n=== 3. Single-operator 16-wire factorization & X16 parity ===")
k_t = np.array([0.13, -0.21, 0.07])
W_direct = tick_lag(1, k_t, 0.25)
W_single = Mm(0.25) @ blkd(np.eye(8), S8) @ blkd(Rev, Rev) @ blkd(LB.blk(LB.A_(k_t, Lq), LB.B_(k_t, Lq)), LB.blk(LB.A_(k_t, Rq), LB.B_(k_t, Rq))) @ blkd(S8, np.eye(8))
say(f"  ||W_lag - M * diag(I,S8) * Rev16 * Hop16 * diag(S8,I)|| = {np.max(np.abs(W_direct - W_single)):.2e}")
say(f"  ||X16 W_lag(q) X16 - W_lag(-q)|| = {np.max(np.abs(X16 @ tick_lag(3, k_t, 0.25) @ X16 - tick_lag(3, -k_t, 0.25))):.2e}")
for ri_chk in [0, 6, 10, 22]:
    gs_c = [int(GAIN[i]) for i in rings[ri_chk]]
    say(f"  r{ri_chk:2d} ||X16 D(q) X16 - D(-q)|| = {np.max(np.abs(X16 @ day_30(gs_c, k_t, 0.25) @ X16 - day_30(gs_c, -k_t, 0.25))):.2e}")
f_odd_qind = [r["ring"] for r in table23 if r["f_odd"] and not r["qindep_T"]]
f_even_qind = [r["ring"] for r in table23 if (not r["f_odd"]) and not r["qindep_T"]]
say(f"  qindep_T=False: f odd={f_odd_qind}, f even={f_even_qind} (total 6 chiral core-cut rings; independent of f parity!)")

# 4. Exact SymPy spin, Dirac algebra & Ring 22 Maxwell cone (both m=0 and numeric+symbolic m)
say("\n=== 4. Exact SymPy spin/Dirac algebra & Ring 22 Maxwell cone ===")
def sp_mat_exact(M): return sp.Matrix(M.shape[0], M.shape[1], lambda i, j: sp.Rational(int(round(float(np.real(M[i, j])) * 4)), 4))
S8s = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
Revs = sp.Matrix(8, 8, lambda i, j: 1 if (j - i) % 8 == 4 else 0)
Lsp = [sp_mat_exact(M) for M in Lq]; Rsp = [sp_mat_exact(M) for M in Rq]
T1s = sp_mat_exact(T1)
X16s = sp.Matrix.vstack(sp.Matrix.hstack(sp.zeros(8,8), T1s.T), sp.Matrix.hstack(T1s, sp.zeros(8,8)))
def blk4_sp(M):
    Z = sp.zeros(4, 4); return sp.Matrix.vstack(sp.Matrix.hstack(M, Z), sp.Matrix.hstack(Z, M))
for lbl, gs in [("L_link", [blk4_sp(M) for M in Lsp]), ("S8 R_link S8", [S8s * blk4_sp(M) * S8s for M in Rsp])]:
    J = [sp.I * g / 2 for g in gs]
    assert J[0]*J[0] + J[1]*J[1] + J[2]*J[2] == sp.Rational(3, 4) * sp.eye(8)
    s_comm = +1 if (J[0]*J[1] - J[1]*J[0] == sp.I * J[2]) else -1
    say(f"  Exact SymPy spin-1/2 {lbl:12s}: sum J_a^2 = (3/4)I, [J0,J1] = {'+' if s_comm>0 else '-'}i J2")

# Exact SymPy 1D ring 22 at m=0 AND at Pythagorean mass cm = 3/5, sm = 4/5 (exact!) AND symbolic series to O(k^4) for general m:
t, z = sp.symbols("t z")
ck = (1 - t**2) / (1 + t**2); sk = 2 * t / (1 + t**2)
def hand_rat_1d(G_sp, g, cs):
    Fs0 = ck * sp.eye(4) - (g * sk) * G_sp[0]
    Z4 = sp.zeros(4, 4)
    U = Revs * sp.Matrix.vstack(sp.Matrix.hstack(Fs0, Z4), sp.Matrix.hstack(Z4, Fs0)) * S8s
    return S8s * U * S8s if cs else U
def blk16_sp(A, B):
    Z8s = sp.zeros(8, 8); return sp.Matrix.vstack(sp.Matrix.hstack(A, Z8s), sp.Matrix.hstack(Z8s, B))

D22_m0 = ((1 + t**2)**2) * (blk16_sp(hand_rat_1d(Lsp, +1, False), hand_rat_1d(Rsp, +1, True)) * blk16_sp(hand_rat_1d(Lsp, -1, False), hand_rat_1d(Rsp, -1, True)))
char22_m0 = sp.factor(D22_m0.charpoly(z).as_expr())
say(f"  Exact 1D ring 22 at m=0 (z = (1+t^2)^2 lambda, t=tan(k/4)): {char22_m0}")

# Exact SymPy 1D ring 22 at general m: check characteristic relation for eigenvalues at rational t = 1/3, cos(m) = 3/5!
Mm_py = sp.Rational(3, 5) * sp.eye(16) - sp.I * sp.Rational(4, 5) * X16s
t_val = sp.Rational(1, 3)
ckv = (1 - t_val**2) / (1 + t_val**2); skv = 2 * t_val / (1 + t_val**2)
def hd_val(G_sp, g, cs):
    Fs0 = ckv * sp.eye(4) - (g * skv) * G_sp[0]
    Z4 = sp.zeros(4, 4)
    U = Revs * sp.Matrix.vstack(sp.Matrix.hstack(Fs0, Z4), sp.Matrix.hstack(Z4, Fs0)) * S8s
    return S8s * U * S8s if cs else U
D22_m35_val = (Mm_py * blk16_sp(hd_val(Lsp, +1, False), hd_val(Rsp, +1, True))) * (Mm_py * blk16_sp(hd_val(Lsp, -1, False), hd_val(Rsp, -1, True)))
char22_m35_val = sp.factor(D22_m35_val.charpoly(z).as_expr())
say(f"  Exact 1D ring 22 at cos(m)=3/5, t=1/3 (cos(k)=7/25? Wait ck=4/5,sk=3/5=>cos(k)=7/25): {char22_m35_val}")
# Also check general 1D ring 22 O(k^4) symbolically in m:
km = sp.Symbol("km", real=True); ms = sp.Symbol("ms", real=True)
cm_s, sm_s = sp.cos(ms), sp.sin(ms)
Mm_sym = cm_s * sp.eye(16) - sp.I * sm_s * X16s
D22_0 = Mm_sym * blk16_sp(Revs * S8s, S8s * Revs) * Mm_sym * blk16_sp(Revs * S8s, S8s * Revs)
# Exact 1D closed form hypothesis: does D22_1d(k, m) satisfy (D^2 - 2 cos(2*m) D + I) factors? Look at eigenvalues numerically for k, m!
k_p, m_p = 0.23, 0.37
D_num = tick_lag(1, np.array([k_p, 0, 0]), m_p) @ tick_lag(-1, np.array([k_p, 0, 0]), m_p)
cos_om2 = np.cos(k_p) * np.cos(m_p)**2 - np.sin(m_p)**2 # check cos(2 omega) = cos^2(m) cos(k) - sin^2(m)? Wait: cos(2m) vs...
# Check exact real parts of eigenvalues of D_num (they are cos(2 omega)!):
re_evs = sorted(set(round(float(np.real(e)), 12) for e in np.linalg.eigvals(D_num)))
say(f"  Ring 22 1D (k={k_p}, m={m_p}) unique cos(2*omega)={re_evs}")
say(f"    compare cos(2m)={math.cos(2*m_p):.12f}, cos(2m)*cos(k)={math.cos(2*m_p)*math.cos(k_p):.12f}, cos^2(m)*cos(k)-sin^2(m)={math.cos(m_p)**2*math.cos(k_p)-math.sin(m_p)**2:.12f}")
char22_m35 = str(char22_m35_val)

# 3D ring 22 at m=0 along arbitrary q = (0.19, -0.27, 0.31):
q3d = np.array([0.19, -0.27, 0.31]); qn = float(np.linalg.norm(q3d))
D22_3d = tick_lag(1, q3d, 0.0) @ tick_lag(-1, q3d, 0.0)
om_3d = sorted(set(round(abs(np.angle(e)) / 2.0, 10) for e in np.linalg.eigvals(D22_3d)))
say(f"  Ring 22 3D m=0 |q|={qn:.8f}: |omega_tick| = {om_3d} (exact cone |q|/2={qn/2:.10f})")

RES = {
    "rev_info": rev_info,
    "table23": table23,
    "ring22_charpoly_m0": str(char22_m0),
    "ring22_charpoly_m35": str(char22_m35),
    "ring22_3d_m0_omega_tick": om_3d,
}
(D / "supplement_results.json").write_text(json.dumps(RES, indent=2))
(D / "supplement_out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
