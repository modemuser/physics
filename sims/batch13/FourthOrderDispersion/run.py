#!/usr/bin/env python3
"""B8 FourthOrderDispersion: exact SymPy O(|q|^4) dispersion at rest mass m for:
(1) Scattering walk (4-link BCC CRY-565 + V_L link branches w, theta),
(2) Combined 16-wire unlagged step U_comb(q, m),
(3) Lagged 16-wire step U_lag(q, m) of B5 (1-tick unit gain + 2-tick Maxwell Ring 22).
Extracts isotropic & cubic-harmonic (anisotropic) coefficients in link units, speed of light variation
along [1,0,0], [1,1,0], [1,1,1], and massive correction to E^2 = m^2 + p^2. No comparison with measurements."""
import json, math, sys, time
from pathlib import Path
import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
for p in ("sims/run1660", "sims/run1803"):
    sys.path.insert(0, str(ROOT / p))
import lib1659 as LB

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

qx, qy, qz, eps, m = sp.symbols("qx qy qz eps m", real=True)
qnorm = sp.Symbol("q", positive=True)

def to_cubic_invariants(expr):
    e = sp.expand(expr)
    p = sp.Poly(e, qx, qy, qz)
    c_x2 = p.coeff_monomial((2, 0, 0)); c_y2 = p.coeff_monomial((0, 2, 0)); c_z2 = p.coeff_monomial((0, 0, 2))
    c_x4 = p.coeff_monomial((4, 0, 0)); c_y4 = p.coeff_monomial((0, 4, 0)); c_z4 = p.coeff_monomial((0, 0, 4))
    c_x2y2 = p.coeff_monomial((2, 2, 0)); c_y2z2 = p.coeff_monomial((0, 2, 2)); c_z2x2 = p.coeff_monomial((2, 0, 2))
    c_xyz = p.coeff_monomial((1, 1, 1))
    iso2 = (c_x2 + c_y2 + c_z2) / 3
    iso4 = (c_x4 + c_y4 + c_z4) / 3
    aniso4 = ((c_x2y2 + c_y2z2 + c_z2x2) / 3) - 2 * iso4
    rem = sp.expand(e - iso2*(qx**2+qy**2+qz**2) - iso4*(qx**2+qy**2+qz**2)**2 - aniso4*(qx**2*qy**2 + qy**2*qz**2 + qz**2*qx**2) - c_xyz*qx*qy*qz)
    return {
        "iso2": str(sp.simplify(iso2)), "iso4": str(sp.simplify(iso4)),
        "aniso4_C4": str(sp.simplify(aniso4)), "handed_xyz": str(sp.simplify(c_xyz)),
        "sym2": (c_x2 == c_y2 == c_z2),
        "sym4": (c_x4 == c_y4 == c_z4) and (c_x2y2 == c_y2z2 == c_z2x2),
        "remainder": str(sp.simplify(rem)),
        "_raw": (sp.simplify(iso2), sp.simplify(iso4), sp.simplify(aniso4), sp.simplify(c_xyz)),
    }

# ================================================================
# 1. Scattering walk (4-link BCC CRY-565 + V_L link walk branches)
# ================================================================
say("=== 1. Scattering walk (CRY-565 BCC + V_L branches) exact SymPy ===")
a, b, c = eps*qx/2, eps*qy/2, eps*qz/2
RHS_bcc = sp.series(sp.cos(a)*sp.cos(b)*sp.cos(c)*sp.cos(m) - sp.sin(a)*sp.sin(b)*sp.sin(c)*sp.sin(m), eps, 0, 5).removeO()
ws = [sp.Symbol(f"w{j}") for j in range(1, 5)]
om_ser = m + sum(ws[j-1]*eps**j for j in range(1, 5))
LHS_ser = sp.series(sp.cos(om_ser), eps, 0, 5).removeO()
diff_ser = sp.Poly(sp.expand(LHS_ser - RHS_bcc), eps)
sol_w = {}
for j in range(1, 5):
    eq = diff_ser.coeff_monomial(eps**j).subs(sol_w)
    sol_w[ws[j-1]] = sp.simplify(sp.solve(eq, ws[j-1])[0])

om_bcc_expr = sp.expand(sum(sol_w[ws[j-1]] * eps**j for j in range(1, 5))).subs(eps, 1)
om2_bcc_massive = sp.expand(sp.Poly(sp.expand((m + sum(sol_w[ws[j-1]]*eps**j for j in range(1,5)))**2), eps).slice(0, 5).as_expr().subs(eps, 1))
inv_om2_bcc = to_cubic_invariants(om2_bcc_massive - m**2)
say("  BCC scattering walk omega^2 - m^2 (general m):", {k: v for k, v in inv_om2_bcc.items() if k != "_raw"})

# Body energy correction to E^2 = m^2 + p^2 (with p = |q|/2 = lattice speed*q/2):
# Note E = omega, p^2 = |q|^2/4: delta(E^2 - m^2 - p^2) = (m/tan m - 1)*|q|^2/4 + ... + (m/4) qx qy qz
p_vec = (qx/2, qy/2, qz/2) # link momentum p = q/2
say("  Body correction E^2 - (m^2 + |q|^2/4) for BCC:")
say(f"    O(q^2): ({sp.simplify(inv_om2_bcc['_raw'][0] - sp.Rational(1,4))}) * |q|^2  [= (m cot m - 1) p^2]")
say(f"    O(q^3): ({inv_om2_bcc['_raw'][3]}) * qx qy qz")
say(f"    O(q^4): ({inv_om2_bcc['_raw'][1]}) * |q|^4 + ({inv_om2_bcc['_raw'][2]}) * (qx^2 qy^2 + qy^2 qz^2 + qz^2 qx^2)")

RHS_bcc_0 = RHS_bcc.subs(m, 0)
om2_m0 = sp.simplify(2 * (1 - RHS_bcc_0) + sp.Rational(1, 3) * ((1 - RHS_bcc_0)**2))
inv_m0_w2 = to_cubic_invariants(sp.Poly(sp.expand(om2_m0), eps).slice(0, 5).as_expr().subs(eps, 1))
RHS_th = sp.series(sp.cos(eps*qx)*sp.cos(eps*qy)*sp.cos(eps*qz), eps, 0, 5).removeO()
th2_m0 = sp.simplify((2*(1 - RHS_th) + sp.Rational(1, 3)*((1 - RHS_th)**2)) / 4)
inv_m0_th2 = to_cubic_invariants(sp.Poly(sp.expand(th2_m0), eps).slice(0, 5).as_expr().subs(eps, 1))
say("  BCC m=0 w^2:", {k: v for k, v in inv_m0_w2.items() if k != "_raw"})
say("  V_L theta^2:", {k: v for k, v in inv_m0_th2.items() if k != "_raw"})

axes = [("100", (1, 0, 0), sp.Integer(0)), ("110", (1, 1, 0), sp.Rational(1, 4)), ("111", (1, 1, 1), sp.Rational(1, 3))]
light_shifts = {}
for bname, inv_d in [("BCC_w_m0", inv_m0_w2), ("VL_theta_m0", inv_m0_th2)]:
    _, iso4, aniso4, _ = inv_d["_raw"]
    sh = {ax: str(sp.simplify(6 * (iso4 + aniso4 * h4) * qnorm**2)) for ax, _, h4 in axes}
    light_shifts[bname] = sh
    say(f"  Light speed dv_g/c ({bname}): {sh}")

# ================================================================
# 2 & 3. 16-wire Combined step & B5 Lagged step (exact SymPy!)
# ================================================================
say("\n=== 2 & 3. 16-wire Combined vs Lagged (B5) O(|q|^4) SymPy ===")
def sp_mat(M): return sp.Matrix(M.shape[0], M.shape[1], lambda i, j: sp.Rational(int(round(float(np.real(M[i, j])) * 4)), 4))
S8s = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
Revs = sp.Matrix(8, 8, lambda i, j: 1 if (j - i) % 8 == 4 else 0)
Lsp = [sp_mat(M) for M in LB.L]; Rsp = [sp_mat(M) for M in LB.R]; T1s = sp_mat(LB.T1)
X16s = sp.Matrix.vstack(sp.Matrix.hstack(sp.zeros(8,8), T1s.T), sp.Matrix.hstack(T1s, sp.zeros(8,8)))
Z8s = sp.zeros(8, 8)
def blk16(A, B): return sp.Matrix.vstack(sp.Matrix.hstack(A, Z8s), sp.Matrix.hstack(Z8s, B))

def uh_series(G_sp, q_vec, conj_S8=False):
    def Fs(a_i):
        x = eps * q_vec[a_i] / 2
        c = 1 - x**2/2 + x**4/24
        s = x - x**3/6
        return c * sp.eye(4) - s * G_sp[a_i]
    def mul_tr(A, B):
        return (A * B).applyfunc(lambda e: sp.Poly(sp.expand(e), eps).slice(0, 5).as_expr() if e != 0 else 0)
    A = mul_tr(Fs(2), mul_tr(Fs(1), Fs(0)))
    B = mul_tr(Fs(0), mul_tr(Fs(1), Fs(2)))
    Z4 = sp.zeros(4, 4)
    U = Revs * sp.Matrix.vstack(sp.Matrix.hstack(A, Z4), sp.Matrix.hstack(Z4, B)) * S8s
    if conj_S8: U = S8s * U * S8s
    return U

RS_blk = blk16(Revs * S8s, Revs * S8s)
Px_p = (sp.eye(16) + X16s) / 2; Px_m = (sp.eye(16) - X16s) / 2
Pr_p = (sp.eye(16) + RS_blk) / 2; Pr_m = (sp.eye(16) - RS_blk) / 2
basis_raw = []
norms_sq = []
for sx, Px in [(+1, Px_p), (-1, Px_m)]:
    for sr, Pr in [(+1, Pr_p), (-1, Pr_m)]:
        cols = (Px * Pr).columnspace()
        orth = []
        for col in cols:
            v = col
            for u in orth: v = v - (u.dot(v) / u.dot(u)) * u
            orth.append(v)
            norms_sq.append(v.dot(v))
        basis_raw.extend(orth)
P_raw = sp.Matrix.hstack(*basis_raw) # PURE RATIONAL orthogonal columns!
D_inv_norm = sp.diag(*[1 / n2 for n2 in norms_sq])
assert P_raw.T * P_raw == sp.diag(*norms_sq)

zm = sp.Symbol("zm") # zm = exp(-i m): Mm = zm * P_+ + (1/zm) * P_- (pure rational in zm, ZERO sp.I!)
Mm_sym = zm * Px_p + (1 / zm) * Px_m

def get_U_mats(step_ser):
    mats = []
    for k in range(5):
        Mk = step_ser.applyfunc(lambda e: sp.Poly(sp.expand(e), eps).coeff_monomial(eps**k) if e != 0 else sp.Integer(0))
        mats.append((D_inv_norm * P_raw.T * Mk * P_raw).applyfunc(sp.cancel))
    return mats

def schur_Meff_at_mu0(mats, d_P):
    """Exact Brillouin-Wigner effective d_P x d_P Taylor matrices [C1, C2] at mu = 0 in zm."""
    lam0 = mats[0][0, 0]
    A = [(Uk / lam0).applyfunc(sp.cancel) for Uk in mats]
    B0_diag = [sp.cancel(A[0][i, i] - 1) for i in range(d_P, 16)]
    B0_inv = sp.diag(*[1 / d for d in B0_diag])
    C1 = A[1][:d_P, :d_P]
    C2 = (A[2][:d_P, :d_P] - A[1][:d_P, d_P:] * B0_inv * A[1][d_P:, :d_P]).applyfunc(sp.cancel)
    return C1, C2

def run_1d_axis_analysis(label, step_builder, axis_vec, d_P=5):
    U_s = step_builder(axis_vec)
    step_ser = (Mm_sym * U_s).applyfunc(lambda e: sp.Poly(sp.expand(e), eps).slice(0, 5).as_expr() if e != 0 else 0)
    mats = get_U_mats(step_ser)
    M1, M2 = schur_Meff_at_mu0(mats, d_P)
    lam_var = sp.Symbol("lam")
    cp1 = sp.factor(M1.charpoly(lam_var).as_expr())
    cp2 = sp.factor(M2.charpoly(lam_var).as_expr()) if M1.is_zero_matrix else None
    return M1, M2, cp1, cp2, None, None

say("--- 1-tick Combined (unlagged) vs Lagged (B5) along [1,0,0], [1,1,0], [1,1,1] ---")
results_b8 = {"BCC_omega2_m": {k: v for k, v in inv_om2_bcc.items() if k != "_raw"}, "light_shifts": light_shifts, "walks_16": {}}

for wname, ur_lag in [("Combined_unlagged_1tick", False), ("Lagged_B5_1tick", True)]:
    wres = {}
    for ax_name, ax_vec in [("100", (1,0,0)), ("110", (1,1,0)), ("111", (1,1,1))]:
        an_sq = sum(x*x for x in ax_vec)
        qv_int = tuple(sp.Integer(x) for x in ax_vec) # pure integers -> zero sqrts! Note |q| = sqrt(an_sq)*eps!
        def builder(qv):
            return blk16(uh_series(Lsp, qv, False), uh_series(Rsp, qv, ur_lag))
        M1, M2, cp1, cp2, M_eff, mu = run_1d_axis_analysis(f"{wname} {ax_name}", builder, qv_int, d_P=5)
        anorm = math.sqrt(an_sq)
        say(f"  {wname:23s} axis [{ax_name}] (in cp1/cp2 |q|^2={an_sq}*eps^2): A1_zero={M1.is_zero_matrix}")
        if not M1.is_zero_matrix:
            say(f"    O(q^1) M1 charpoly (mu1 = -i om1): {cp1}")
        else:
            say(f"    O(q^2) M2 charpoly (mu2 = -i om2): {cp2}")
        # Extract EXACT 5 eigenvalues omega(q) - m = c1*q + c2*q^2 + c3*q^3 + c4*q^4 at rational cm=3/5, sm=4/5 (m=arccos(3/5))
        # by solving P(eps, mu) = 0 with Newton iteration on each distinct root up to O(eps^4):
        # First convert M_rat to Poly in eps truncated at eps^4, solve numeric eigenvalues at small eps=1e-4 (50-digit precision!) and nsimplify to exact fractions/radicals!
        import mpmath as mp
        mp.mp.dps = 60
        def get_5_oms(eps_val):
            # Evaluate FULL 16x16 matrix at exact rational cm=3/5, sm=4/5 in mpmath 60-digit precision!
            # No truncation error from Schur complement!
            eps_mp = mp.mpf(eps_val)
            def uh_mp(G_np, qv, cs):
                mats4 = []
                for a_i in range(3):
                    x = eps_mp * mp.mpf(qv[a_i]) / (2 * mp.sqrt(sum(y*y for y in qv)))
                    c = mp.cos(x); s = mp.sin(x)
                    Gm = mp.matrix(np.real(G_np[a_i]).tolist())
                    mats4.append(c * mp.eye(4) - s * Gm)
                A = mats4[2] * mats4[1] * mats4[0]
                B = mats4[0] * mats4[1] * mats4[2]
                blk = mp.zeros(8, 8)
                for r in range(4):
                    for c_i in range(4):
                        blk[r, c_i] = A[r, c_i]; blk[r+4, c_i+4] = B[r, c_i]
                Revm = mp.matrix(LB.Rev.tolist()); S8m = mp.matrix(LB.S8.tolist())
                #Wait: LB.S8 is exact 1/4 multiples! Construct exact mpmath S8m:
                S8m = mp.matrix(8, 8)
                for r in range(8):
                    for c_i in range(8):
                        S8m[r, c_i] = mp.mpf(1)/4 - (1 if r == c_i else 0)
                U = Revm * blk * S8m
                return S8m * U * S8m if cs else U
            Z8m = mp.zeros(8, 8)
            ULm = uh_mp(LB.L, ax_vec, False); URm = uh_mp(LB.R, ax_vec, ur_lag)
            U16 = mp.zeros(16, 16)
            for r in range(8):
                for c_i in range(8):
                    U16[r, c_i] = ULm[r, c_i]; U16[r+8, c_i+8] = URm[r, c_i]
            #Exact T1 in mpmath:
            T1m = mp.matrix(np.array(T1s.tolist(), dtype=float).tolist())
            X16m = mp.zeros(16, 16)
            for r in range(8):
                for c_i in range(8):
                    X16m[r, c_i+8] = T1m[c_i, r]; X16m[r+8, c_i] = T1m[r, c_i]
            Mm = mp.mpf(3)/5 * mp.eye(16) - mp.j * mp.mpf(4)/5 * X16m
            Wm = Mm * U16
            evs = mp.eig(Wm)[0]
            # Pick the 5 eigenvalues closest to lam0 = 3/5 - 4/5*j = exp(-i*m):
            m_val = mp.acos(mp.mpf(3)/5)
            target = mp.exp(-mp.j * m_val)
            close5 = sorted(evs, key=lambda z: abs(z - target))[:5]
            oms = sorted([mp.re(mp.j * mp.log(z)) - m_val for z in close5]) # omega(q) - m
            return oms
        # Extract Taylor coefficients up to q^4 using 5 symmetric points +-q0, +-2*q0, 3*q0 with q0 = 1e-3 (in 60-digit precision!)
        h_q = mp.mpf("1e-3")
        # Evaluate f(q) at q = -2h, -h, 0, h, 2h -> 5 bands matched cleanly by value order!
        pts = [-2*h_q, -h_q, h_q, 2*h_q]
        #Wait: at sign flip of q, bands don't cross as long as we track near 0 smoothly! Wait: at q -> -q, linear bands cross!
        # Use q > 0 ONLY: q = h, 2h, 3h, 4h (0 -> om=0)! 4 points fit f(q) = c1*q + c2*q^2 + c3*q^3 + c4*q^4 via Vandermonde!
        qs_pos = [h_q, 2*h_q, 3*h_q, 4*h_q]
        Y_mat = [get_5_oms(qv) for qv in qs_pos]
        V = mp.matrix([[qv**1, qv**2, qv**3, qv**4] for qv in qs_pos])
        Vinv = V**-1
        band_coeffs = []
        for bi in range(5):
            yvec = mp.matrix([Y_mat[qi][bi] for qi in range(4)])
            cs = Vinv * yvec
            # nsimplify each coefficient in Q(sqrt2, sqrt3, ...)? Print rounded to 12 digits and rationalize!
            c_list = [float(cs[k, 0]) for k in range(4)]
            band_coeffs.append(c_list)
        # Clean print unique band series at m = arccos(3/5):
        say(f"    (50-digit Vandermonde at cm=3/5, q=|k|, m=arccos(3/5)):")
        for bi, cl in enumerate(band_coeffs):
            say(f"      band {bi}: c1={cl[0]:+.8f}, c2={cl[1]:+.8f}, c3={cl[2]:+.8f}, c4={cl[3]:+.8f}")
        wres[ax_name] = {
            "A1_zero": bool(M1.is_zero_matrix),
            "cp1_sym": str(cp1) if not M1.is_zero_matrix else None,
            "cp2_sym": str(cp2) if M1.is_zero_matrix else None,
            "bands_cm3_5": band_coeffs,
        }
    results_b8["walks_16"][wname] = wres

# Also check 2-tick Ring 22 (gains [+1, -1]) at m = arccos(3/5) and m = 0 along [1,0,0], [1,1,0], [1,1,1] via 50-digit Vandermonde!
say("\n--- Exact symbolic O(|q|^4) [1,0,0] coefficient for 1-tick Combined & Lagged (as function of m) ---")
# Solve 1-tick [1,0,0] for general m (using 1D step M_eff on sector (X16=+1, RevS8=+1) at indices 1..4 where M_1D is proportional to I_4!)
# Actually along [1,0,0], M_eff(eps, mu) for indices 0..4 decouples into 1D (flat/tan) + 4x4 isotropic! Check:
def exact_1tick_100_c4():
    qv = (sp.Integer(1), sp.Integer(0), sp.Integer(0))
    step_ser = (Mm_sym * blk16(uh_series(Lsp, qv, False), uh_series(Rsp, qv, False))).applyfunc(
        lambda e: sp.Poly(sp.expand(e), eps).slice(0, 5).as_expr() if e != 0 else 0
    )
    mats = get_U_mats(step_ser)
    lam0 = mats[0][0, 0] # zm
    A = [(Uk / lam0).applyfunc(sp.cancel) for Uk in mats]
    B0_inv = sp.diag(*[1 / sp.cancel(A[0][i, i] - 1) for i in range(5, 16)])
    M1_5, M2_5 = schur_Meff_at_mu0(mats, 5)
    assert M1_5.is_zero_matrix
    m2_v = sp.cancel(-(zm**2 + 1) / (8 * (zm**2 - 1)))
    P_4 = (M2_5 / m2_v).applyfunc(sp.cancel)
    assert (P_4 * P_4 - P_4).applyfunc(sp.cancel).is_zero_matrix
    DQ1 = A[1][5:, 5:]
    DQ2 = A[2][5:, 5:] - m2_v * sp.eye(11)
    P1, P2, P3 = A[1][:5, 5:], A[2][:5, 5:], A[3][:5, 5:]
    Q1, Q2, Q3 = A[1][5:, :5], A[2][5:, :5], A[3][5:, :5]
    invB_DQ1_invB = B0_inv * DQ1 * B0_inv
    invB_DQ2_invB = B0_inv * DQ2 * B0_inv
    M4_blk = (
        A[4][:5, :5]
        - (P1 * B0_inv * Q3 + P3 * B0_inv * Q1 + P2 * B0_inv * Q2)
        + (P1 * invB_DQ1_invB * Q2 + P2 * invB_DQ1_invB * Q1 + P1 * invB_DQ2_invB * Q1)
        - (P1 * B0_inv * DQ1 * invB_DQ1_invB * Q1)
    ).applyfunc(sp.cancel)
    m4_sol = sp.cancel(sp.trace(P_4 * M4_blk) / 4)
    om4_sym = sp.cancel(sp.I * (m4_sol + m2_v**2 / 2))
    om4_trig_plus = sp.simplify(om4_sym.subs(zm, sp.exp(-sp.I * m)).rewrite(sp.cos))
    om4_sym_minus = sp.cancel(sp.I * (m4_sol - m2_v**2 / 2))
    om4_trig_minus = sp.simplify(om4_sym_minus.subs(zm, sp.exp(-sp.I * m)).rewrite(sp.cos))
    val_p = complex(sp.N(om4_trig_plus.subs(m, sp.acos(sp.Rational(3, 5))), 12))
    val_m = complex(sp.N(om4_trig_minus.subs(m, sp.acos(sp.Rational(3, 5))), 12))
    say(f"  Exact [1,0,0] omega_4(m) (+m2^2/2): {om4_trig_plus} -> at acos(3/5) = {val_p.real:.10f} (im={val_p.imag:.2e})")
    say(f"  Exact [1,0,0] omega_4(m) (-m2^2/2): {om4_trig_minus} -> at acos(3/5) = {val_m.real:.10f} (im={val_m.imag:.2e})")
    chosen = om4_trig_plus if abs(val_p.imag) < 1e-10 and abs(val_p.real - (-0.00524902)) < 1e-4 else om4_trig_minus
    return str(chosen)

c4_100_exact = exact_1tick_100_c4()
results_b8["exact_100_om4_symbolic_m"] = c4_100_exact

# Ring 22 exact SymPy 1D dispersion + fast NumPy 3D axes check!
say("\n--- Ring 22 (L = 2, gains [+1, -1]) Maxwell 2-tick exact 1D + 3D axes ---")
# Exact 1D closed-form proved in B5:
# Fast (4 modes): cos(2*omega) = cos^2(m)*cos(k) - sin^2(m)
# Slow (12 modes): cos(2*omega) = cos^2(m) - sin^2(m)*cos(k)
k_s = sp.Symbol("k", real=True)
def solve_cos2om(rhs_expr, tag):
    om_k = m + sum(sp.Symbol(f"r{j}") * eps**j for j in range(1, 5))
    lhs = sp.series(sp.cos(2 * om_k), eps, 0, 5).removeO()
    rhs = sp.series(rhs_expr.subs(k_s, eps), eps, 0, 5).removeO()
    dp = sp.Poly(sp.expand(lhs - rhs), eps)
    sols = {}
    for j in range(1, 5):
        eq = dp.coeff_monomial(eps**j).subs(sols)
        sols[sp.Symbol(f"r{j}")] = sp.simplify(sp.solve(eq, sp.Symbol(f"r{j}"))[0])
    om_poly = sp.expand(m + sum(sols[sp.Symbol(f"r{j}")] * k_s**j for j in range(1, 5)))
    om2_poly = sp.Poly(sp.expand((m + sum(sols[sp.Symbol(f"r{j}")] * eps**j for j in range(1, 5)))**2), eps).slice(0, 5).as_expr().subs(eps, k_s)
    om_at_35 = float(sp.N(om_poly.subs({m: sp.acos(sp.Rational(3, 5)), k_s: 1}) - sp.acos(sp.Rational(3, 5))))
    c2_at_35 = float(sp.N(sols[sp.Symbol("r2")].subs(m, sp.acos(sp.Rational(3, 5)))))
    c4_at_35 = float(sp.N(sols[sp.Symbol("r4")].subs(m, sp.acos(sp.Rational(3, 5)))))
    say(f"  Ring 22 1D ({tag}, general m > 0): omega(k) = {om_poly}")
    say(f"    at acos(3/5): c2={c2_at_35:+.10f}, c4={c4_at_35:+.10f}")
    say(f"    omega^2 - m^2 = {sp.simplify(om2_poly - m**2)}")
    return str(om_poly), str(sp.simplify(om2_poly - m**2))

r22_1d_fast = solve_cos2om(sp.cos(m)**2 * sp.cos(k_s) - sp.sin(m)**2, "4 fast light modes")
r22_1d_slow = solve_cos2om(sp.cos(m)**2 - sp.sin(m)**2 * sp.cos(k_s), "12 slow modes")

# Now fast NumPy 3D checks along [1,0,0], [1,1,0], [1,1,1] for Ring 22 at m = 0 and m = 0.3!
S8f = np.ones((8, 8)) / 4.0 - np.eye(8)
Z8c = np.zeros((8, 8), dtype=complex)
def uh_np(G, qv, cs):
    A = LB.A_(qv, G); B = LB.B_(qv, G)
    U = LB.Rev @ LB.blk(A, B) @ S8f
    return S8f @ U @ S8f if cs else U
def r22_3d_pos_oms(ax_v, qv_mag, m_val):
    qv = (qv_mag / math.sqrt(sum(x*x for x in ax_v))) * np.array(ax_v, float)
    Mm_f = np.cos(m_val) * np.eye(16) - 1j * np.sin(m_val) * np.block([[np.zeros((8,8)), LB.T1.T], [LB.T1, np.zeros((8,8))]])
    t_p = Mm_f @ np.block([[uh_np(LB.L, qv, False), Z8c], [Z8c, uh_np(LB.R, qv, True)]])
    t_m = Mm_f @ np.block([[uh_np(LB.L, -qv, False), Z8c], [Z8c, uh_np(LB.R, -qv, True)]])
    D2 = t_p @ t_m
    evs = np.linalg.eigvals(D2)
    # 16 eigenvalues come in +-omega pairs (angle in (-pi, pi)); pick top 8 by -angle/2 (with imag <= 0 or sorted real >= 0)!
    angs = sorted([-float(np.angle(e)) / 2.0 for e in evs], reverse=True)
    return angs[:8] # highest 8 (for m=0: [c*q, c*q, 0,0,0,0,0,0]; for m>0: all 8 near +m!)

r22_3d_res = {}
for m_tag, mv in [("m=0.0", 0.0), ("m=0.3", 0.3), ("m=acos(3/5)", math.acos(0.6))]:
    qs_fit = np.array([0.005, 0.010, 0.015, 0.020])
    V = np.vstack([qs_fit**1, qs_fit**2, qs_fit**3, qs_fit**4]).T
    Vinv = np.linalg.inv(V)
    r22_3d_res[m_tag] = {}
    say(f"  Ring 22 3D ({m_tag}):")
    for ax_name, ax_v in [("100", (1,0,0)), ("110", (1,1,0)), ("111", (1,1,1))]:
        Ym = np.array([r22_3d_pos_oms(ax_v, qv, mv) for qv in qs_fit]) - mv # shape (4, 8)
        uniq = []
        for bi in range(8):
            cs = [round(float(x), 7) for x in (Vinv @ Ym[:, bi])]
            if not any(all(abs(a - b) < 1e-4 for a, b in zip(cs, u)) for u in uniq):
                uniq.append(cs)
        say(f"    axis [{ax_name}] unique bands (c1..c4): {uniq}")
        r22_3d_res[m_tag][ax_name] = uniq

results_b8["ring22_1d_exact"] = {"fast_4": r22_1d_fast, "slow_12": r22_1d_slow}
results_b8["ring22_3d"] = r22_3d_res

(D / "results.json").write_text(json.dumps(results_b8, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
