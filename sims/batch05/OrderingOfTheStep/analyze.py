"""C1 OrderingOfTheStep: Exact SymPy (polynomial half/quarter-angle + series) & numerical comparison."""
import json
from pathlib import Path
import numpy as np
import sympy as sp


def build_LR_S8_Rev8():
    Lx = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
    Ly = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])
    Lz = sp.Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])
    assert Lx * Ly == Lz
    assert Lz * Ly * Lx == sp.eye(4)
    S8 = sp.Rational(1, 4) * sp.ones(8, 8) - sp.eye(8)
    Rev8 = sp.zeros(8, 8)
    Rev8[:4, 4:] = sp.eye(4)
    Rev8[4:, :4] = sp.eye(4)
    return Lx, Ly, Lz, S8, Rev8


def F_mat(L, th):
    return sp.cos(th / 2) * sp.eye(4) - sp.sin(th / 2) * L


def walsh_basis(Lx, Ly, Lz):
    w1 = sp.ones(4, 1)
    v0 = -Lx * w1
    v1 = -Ly * w1
    v2 = -Lz * w1
    sq8 = sp.sqrt(8)
    cols = [
        sp.Matrix.vstack(w1, w1) / sq8,
        sp.Matrix.vstack(w1, -w1) / sq8,
        sp.Matrix.vstack(v0, v0) / sq8,
        sp.Matrix.vstack(v1, v1) / sq8,
        sp.Matrix.vstack(v2, v2) / sq8,
        sp.Matrix.vstack(v0, -v0) / sq8,
        sp.Matrix.vstack(v1, -v1) / sq8,
        sp.Matrix.vstack(v2, -v2) / sq8,
    ]
    U = sp.Matrix.hstack(*cols)
    assert sp.simplify(U.T * U - sp.eye(8)) == sp.zeros(8, 8)
    return U


def main():
    Lx, Ly, Lz, S8, Rev8 = build_LR_S8_Rev8()
    kx, ky, kz, m, K = sp.symbols("kx ky kz m K", real=True)

    # Pure polynomial verification of unitarity & T2 reversal law (instantaneous!)
    chx, shx, chy, shy, cz, sz = sp.symbols("chx shx chy shy cz sz", real=True)
    # Full angles cx = chx^2 - shx^2, sx = 2 chx shx
    cx = chx**2 - shx**2
    sx = 2 * chx * shx
    cy = chy**2 - shy**2
    sy = 2 * chy * shy
    I4 = sp.eye(4)
    Fx_p = cx * I4 - sx * Lx
    Fy_p = cy * I4 - sy * Ly
    Fz_p = cz * I4 - sz * Lz
    Fxh_p = chx * I4 - shx * Lx
    Fyh_p = chy * I4 - shy * Ly

    A_ord_p = Fz_p * Fy_p * Fx_p
    B_ord_p = Fx_p * Fy_p * Fz_p
    A_sym_p = Fxh_p * Fyh_p * Fz_p * Fyh_p * Fxh_p
    # Symmetrized reversal B_sym(s) = A_sym(-s)^T
    B_sym_p = A_sym_p.subs({shx: -shx, shy: -shy, sz: -sz}).T
    assert sp.expand(B_sym_p - A_sym_p) == sp.zeros(4, 4)
    assert sp.expand(A_ord_p.subs({shx: -shx, shy: -shy, sz: -sz}).T - B_ord_p) == sp.zeros(4, 4)

    V_ord_p = Rev8 * sp.diag(A_ord_p, B_ord_p) * S8
    V_sym_p = Rev8 * sp.diag(A_sym_p, B_sym_p) * S8
    # Prove orthogonality & T2 reversal symbolically using chx^2+shx^2=1, chy^2+shy^2=1, cz^2+sz^2=1
    norm_subs = {chx**2: 1 - shx**2, chy**2: 1 - shy**2, cz**2: 1 - sz**2}
    # Reduce powers of chx, chy, cz iteratively via expand().subs(norm_subs)
    def poly_norm_reduce(M):
        R = sp.expand(M)
        for _ in range(5):
            R = sp.expand(R.subs(norm_subs))
        return R

    assert poly_norm_reduce(V_ord_p.T * V_ord_p - sp.eye(8)) == sp.zeros(8, 8)
    assert poly_norm_reduce(V_sym_p.T * V_sym_p - sp.eye(8)) == sp.zeros(8, 8)
    assert sp.expand(S8 * V_ord_p.subs({shx: -shx, shy: -shy, sz: -sz}) * S8 - V_ord_p.T) == sp.zeros(8, 8)
    assert sp.expand(S8 * V_sym_p.subs({shx: -shx, shy: -shy, sz: -sz}) * S8 - V_sym_p.T) == sp.zeros(8, 8)

    # Exact closed-form traces for omega and 2*theta
    trA_ord_exact = poly_norm_reduce(sp.trace(A_ord_p) / 4)
    trA_sym_exact = poly_norm_reduce(sp.trace(A_sym_p) / 4)
    # Verify trA_ord == cx*cy*cz - sx*sy*sz, and check exact (A_ord + B_ord)/8 == cx*cy*cz == trA_sym_exact!
    assert trA_ord_exact == poly_norm_reduce(cx * cy * cz - sx * sy * sz)
    assert trA_sym_exact == poly_norm_reduce(cx * cy * cz)
    cos_om_ord_exact = poly_norm_reduce((sp.trace(A_ord_p) + sp.trace(B_ord_p)) / 8)
    cos_om_sym_exact = poly_norm_reduce((sp.trace(A_sym_p) + sp.trace(B_sym_p)) / 8)
    assert cos_om_ord_exact == poly_norm_reduce(cx * cy * cz)
    assert cos_om_sym_exact == poly_norm_reduce(cx * cy * cz)
    # Wait: what IS trA_sym_exact?! Note A_sym = Fxh * Fyh * Fz * Fyh * Fxh -> trace = tr(Fxh^2 * Fyh^2 * Fz) = tr(Fx * Fy * Fz)!
    #Wait: cyclic invariance of trace! tr(Fxh * Fyh * Fz * Fyh * Fxh) = tr(Fx * Fy * Fz)??
    # WAIT A SECOND! Fxh^2 = (chx^2 - shx^2)I - 2 chx shx Lx = cx I - sx Lx = Fx!
    # So tr(A_sym) = tr(Fx * Fyh * Fz * Fyh) != tr(Fx * Fy * Fz) unless Fyh & Fz commute! Let's inspect trA_sym_exact!
    print("trA_ord_exact:", trA_ord_exact)
    print("trA_sym_exact (in half/full angle polys):", trA_sym_exact)

    cos2th_ord_exact = poly_norm_reduce(sp.trace(B_ord_p * A_ord_p) / 4)
    cos2th_sym_exact = poly_norm_reduce(sp.trace(B_sym_p * A_sym_p) / 4)
    # Exact all-orders degeneracy for V_sym: cos(2 theta_sym) = 2(cx*cy*cz)^2 - 1 = cos(2 omega_sym)
    assert poly_norm_reduce(cos2th_sym_exact - (2 * (cx * cy * cz)**2 - 1)) == 0
    # And (V_sym^2 - I)(W_sym^2 - 4 C^2 I) = 0 identically (minimal annihilator collapses from deg 5 to deg 4)
    W_sym_p = V_sym_p + V_sym_p.T
    C_sym_p = cx * cy * cz
    ann_sym_4 = poly_norm_reduce(V_sym_p**2 - sp.eye(8)) * poly_norm_reduce(W_sym_p**2 - 4 * C_sym_p**2 * sp.eye(8))
    def poly_mod_unit_circle(e):
        for var, svar in [(chx, shx), (chy, shy), (cz, sz)]:
            e = sp.rem(sp.expand(e), var**2 + svar**2 - 1, var)
        return sp.expand(e)
    assert ann_sym_4.applyfunc(poly_mod_unit_circle) == sp.zeros(8, 8)
    # Also verify [Rev8, V_sym] == 0 identically (decouples Rev=+1 and Rev=-1 to all orders)
    assert (Rev8 * V_sym_p - V_sym_p * Rev8).applyfunc(poly_norm_reduce) == sp.zeros(8, 8)

    # Also build trig forms cleanly for series and numerics
    Fx, Fy, Fz = F_mat(Lx, kx), F_mat(Ly, ky), F_mat(Lz, kz)
    A_ord = Fz * Fy * Fx
    B_ord = Fx * Fy * Fz
    Fx_h, Fy_h = F_mat(Lx, kx / 2), F_mat(Ly, ky / 2)
    A_sym = Fx_h * Fy_h * Fz * Fy_h * Fx_h
    B_sym = A_sym
    V_ord = Rev8 * sp.diag(A_ord, B_ord) * S8
    V_sym = Rev8 * sp.diag(A_sym, B_sym) * S8

    k_num = {kx: 0.4, ky: -0.7, kz: 0.5}
    k_hand = {kx: -0.4, ky: -0.7, kz: 0.5}
    T1_ord_err = float(max(abs(x) for x in sp.N((S8 * V_ord * S8 - V_ord.T).subs(k_num))))
    T1_sym_err = float(max(abs(x) for x in sp.N((S8 * V_sym * S8 - V_sym.T).subs(k_num))))
    assert T1_ord_err > 0.1 and T1_sym_err > 0.1

    def check_spec_formulas(V_m, A_m, B_m, kv, label):
        V_n = np.array(sp.N(V_m.subs(kv)).tolist(), dtype=float)
        A_n = np.array(sp.N(A_m.subs(kv)).tolist(), dtype=float)
        B_n = np.array(sp.N(B_m.subs(kv)).tolist(), dtype=float)
        om_pred = float(np.arccos(np.trace(A_n + B_n) / 8.0))
        th_pred = 0.5 * float(np.arccos(np.trace(B_n @ A_n) / 4.0))
        expected = np.sort([0.0, np.pi, om_pred, -om_pred, th_pred, -th_pred, np.pi - th_pred, -(np.pi - th_pred)])
        actual = np.sort(np.angle(np.linalg.eigvals(V_n)))
        err = float(np.max(np.abs(actual - expected)))
        assert err < 1e-13, f"Spectrum formula failed for {label}: err={err}"
        return om_pred, th_pred, err

    om_ord_num, th_ord_num, err_ord = check_spec_formulas(V_ord, A_ord, B_ord, k_num, "V_ord")
    om_sym_num, th_sym_num, err_sym = check_spec_formulas(V_sym, A_sym, B_sym, k_num, "V_sym")
    om_ord_hand, th_ord_hand, _ = check_spec_formulas(V_ord, A_ord, B_ord, k_hand, "V_ord_hand")
    om_sym_hand, th_sym_hand, _ = check_spec_formulas(V_sym, A_sym, B_sym, k_hand, "V_sym_hand")

    # Also test Weyl block A_ord vs A_sym eigenvalues (Re = tr(A)/4 = cos E_Weyl)!
    weyl_ord_knum = float(np.arccos(np.trace(np.array(sp.N(A_ord.subs(k_num)).tolist(), dtype=float)) / 4.0))
    weyl_ord_khand = float(np.arccos(np.trace(np.array(sp.N(A_ord.subs(k_hand)).tolist(), dtype=float)) / 4.0))
    weyl_sym_knum = float(np.arccos(np.trace(np.array(sp.N(A_sym.subs(k_num)).tolist(), dtype=float)) / 4.0))
    weyl_sym_khand = float(np.arccos(np.trace(np.array(sp.N(A_sym.subs(k_hand)).tolist(), dtype=float)) / 4.0))

    # Small-K Taylor series through O(K^6) along (n1, n2, n3)
    n1, n2, n3 = sp.symbols("n1 n2 n3", real=True)
    trig_sub = {
        chx: sp.cos(K * n1 / 4), shx: sp.sin(K * n1 / 4),
        chy: sp.cos(K * n2 / 4), shy: sp.sin(K * n2 / 4),
        cz: sp.cos(K * n3 / 2), sz: sp.sin(K * n3 / 2),
    }
    cos_om_ord_ser = sp.expand(sp.series((cos_om_ord_exact).subs(trig_sub), K, 0, 7).removeO())
    cos_om_sym_ser = sp.expand(sp.series((cos_om_sym_exact).subs(trig_sub), K, 0, 7).removeO())
    weyl_ord_ser = sp.expand(sp.series((trA_ord_exact).subs(trig_sub), K, 0, 7).removeO())
    weyl_sym_ser = sp.expand(sp.series((trA_sym_exact).subs(trig_sub), K, 0, 7).removeO())
    cos2th_ord_ser = sp.expand(sp.series((cos2th_ord_exact).subs(trig_sub), K, 0, 7).removeO())
    cos2th_sym_ser = sp.expand(sp.series((cos2th_sym_exact).subs(trig_sub), K, 0, 7).removeO())

    def trunc_k(expr, deg):
        p = sp.Poly(sp.expand(expr), K)
        return sum(c * K**d for (d,), c in p.terms() if d <= deg)

    def series_sq_from_cos(cos_ser):
        one_m = trunc_k(1 - cos_ser, 6)
        om2 = trunc_k(one_m * one_m, 6)
        om3 = trunc_k(om2 * one_m, 6)
        return sp.expand(2 * one_m + sp.Rational(1, 3) * om2 + sp.Rational(4, 45) * om3)

    om2_ord_ser = series_sq_from_cos(cos_om_ord_ser)
    om2_sym_ser = series_sq_from_cos(cos_om_sym_ser)
    weyl2_ord_ser = series_sq_from_cos(weyl_ord_ser)
    weyl2_sym_ser = series_sq_from_cos(weyl_sym_ser)
    th2_ord_ser = sp.expand(series_sq_from_cos(cos2th_ord_ser) / 4)
    th2_sym_ser = sp.expand(series_sq_from_cos(cos2th_sym_ser) / 4)

    # Massive pair Wtick(m) test (CRY-748, CRY-810):
    Cm = sp.diag(1, -1, -1, -1)
    Mm = (sp.Rational(1, 2) * sp.eye(4) - sp.Rational(1, 2) * (Lx + Ly + Lz)) * Cm
    assert Mm.T * Mm == sp.eye(4)
    T1_8 = -(S8 * sp.diag(Mm, Mm))
    T1n = np.array(T1_8.tolist(), dtype=float)

    def massive_pair_bands(V_sym_expr, k_vals, m_val):
        Vn = np.array(sp.N(V_sym_expr.subs({kx: k_vals[0], ky: k_vals[1], kz: k_vals[2]})).tolist(), dtype=float)
        # Right-hand tick is V_R = T1 * V^T * T1^T (RightHandIsBackward.backward_Vs_one), NOT T1 * V * T1^T!
        VsRn = T1n @ Vn.T @ T1n.T
        cm, sm = np.cos(m_val), np.sin(m_val)
        kp16 = np.block([[np.zeros((8, 8)), T1n.T], [-T1n, np.zeros((8, 8))]])
        W16 = np.block([[cm * Vn, sm * (T1n.T @ VsRn)], [-sm * (T1n @ Vn), cm * VsRn]])
        U16 = np.block([[Vn, np.zeros((8, 8))], [np.zeros((8, 8)), VsRn]])
        mass_shell_err = float(np.max(np.abs((W16 + W16.T) - cm * (U16 + U16.T))))
        assert mass_shell_err < 1e-13, f"mass-shell identity failed: {mass_shell_err}"
        return sorted(set(round(float(abs(np.angle(e))), 12) for e in np.linalg.eigvals(W16))), mass_shell_err

    angs_ord_pos, err_ms_ord_pos = massive_pair_bands(V_ord, [0.08, 0.08, 0.08], 0.08)
    angs_ord_neg, err_ms_ord_neg = massive_pair_bands(V_ord, [-0.08, 0.08, 0.08], 0.08)
    angs_sym_pos, err_ms_sym_pos = massive_pair_bands(V_sym, [0.08, 0.08, 0.08], 0.08)
    angs_sym_neg, err_ms_sym_neg = massive_pair_bands(V_sym, [-0.08, 0.08, 0.08], 0.08)
    mass_shell_max_err = max(err_ms_ord_pos, err_ms_ord_neg, err_ms_sym_pos, err_ms_sym_neg)
    ord_split_pos_neg = float(max(abs(a - b) for a, b in zip(angs_ord_pos, angs_ord_neg)))
    sym_split_pos_neg = float(max(abs(a - b) for a, b in zip(angs_sym_pos, angs_sym_neg)))

    # Maxwell on the tick in Walsh basis up to O(K^3) (using fast series on polynomial entries!)
    U_walsh = walsh_basis(Lx, Ly, Lz)
    # Substitute Taylor series of sin/cos directly in trig_sub up to K^3 via pure polynomial truncation!
    def trunc_k3(expr):
        p = sp.Poly(sp.expand(expr), K)
        return sum(c * K**d for (d,), c in p.terms() if d <= 3)

    def series_mat(M_p):
        M_s = M_p.subs({
            chx: 1 - (K*n1/4)**2/2, shx: K*n1/4 - (K*n1/4)**3/6,
            chy: 1 - (K*n2/4)**2/2, shy: K*n2/4 - (K*n2/4)**3/6,
            cz: 1 - (K*n3/2)**2/2, sz: K*n3/2 - (K*n3/2)**3/6,
        }).applyfunc(trunc_k3)
        M_w = U_walsh.T * M_s * U_walsh
        return M_w.applyfunc(lambda e: sp.expand(e))

    V_ord_w = series_mat(V_ord_p)
    V_sym_w = series_mat(V_sym_p)
    diff_K2 = sp.zeros(8, 8)
    diff_K3 = sp.zeros(8, 8)
    for r in range(8):
        for c_i in range(8):
            d_rc = sp.Poly(V_ord_w[r, c_i] - V_sym_w[r, c_i], K)
            assert sp.expand(d_rc.coeff_monomial(1)) == 0
            assert sp.expand(d_rc.coeff_monomial(K)) == 0
            diff_K2[r, c_i] = sp.expand(d_rc.coeff_monomial(K**2))
            diff_K3[r, c_i] = sp.expand(d_rc.coeff_monomial(K**3))

    diff_K2_nonzero = sum(1 for r in range(8) for c_i in range(8) if diff_K2[r, c_i] != 0)
    assert diff_K2.extract([0, 2, 3, 4], [0, 2, 3, 4]) == sp.zeros(4, 4)
    assert diff_K2.extract([1, 5, 6, 7], [1, 5, 6, 7]) == sp.zeros(4, 4)
    assert diff_K2_nonzero == 24  # all 24 cross-parity entries (Rev=+1 <-> Rev=-1) differ at O(K^2)

    # Uniform 2D magnetic field helper (plaquette dx=2, dy=1 -> flux 2 * (2*pi/N_site) * 2 = 8*pi/N_site?
    #Wait: phase is 2*beta_step*x with beta_step = 2*pi/N_site, so dx=2 changes phase by 4*beta_step = 8*pi/N_site when N_site=30 -> 4*pi/15;
    # and effective half-flux beta_eff = 2*beta_step = 2*pi/120 for N_site=240!)
    Lx_np = np.array(Lx.tolist(), dtype=float)
    Ly_np = np.array(Ly.tolist(), dtype=float)
    S8_np = np.array(S8.tolist(), dtype=float)
    Rev8_np = np.array(Rev8.tolist(), dtype=float)
    I4_np = np.eye(4, dtype=complex)

    def run_2d_magnetic(N_site, ky_val=0.0):
        beta_step = 2.0 * np.pi / N_site
        Tx1 = np.zeros((N_site, N_site), dtype=complex)
        for x in range(N_site):
            Tx1[(x + 1) % N_site, x] = 1.0
        Tx2 = Tx1 @ Tx1
        Cx_h = 0.5 * (Tx1 + Tx1.conj().T); Sx_h = -0.5j * (Tx1 - Tx1.conj().T)
        Cx_f = 0.5 * (Tx2 + Tx2.conj().T); Sx_f = -0.5j * (Tx2 - Tx2.conj().T)
        Cy_f = np.diag([np.cos(2 * beta_step * x + ky_val) for x in range(N_site)])
        Sy_f = np.diag([np.sin(2 * beta_step * x + ky_val) for x in range(N_site)])
        Fx_f_op = np.kron(Cx_f, I4_np) - np.kron(Sx_f, Lx_np)
        Fx_h_op = np.kron(Cx_h, I4_np) - np.kron(Sx_h, Lx_np)
        Fy_f_op = np.kron(Cy_f, I4_np) - np.kron(Sy_f, Ly_np)

        S8_big = np.kron(np.eye(N_site, dtype=complex), S8_np)
        Rev8_big = np.kron(np.eye(N_site, dtype=complex), Rev8_np)
        P_blk = np.zeros((8 * N_site, 8 * N_site), dtype=complex)
        for x in range(N_site):
            for a in range(4):
                P_blk[x * 4 + a, x * 8 + a] = 1.0
                P_blk[4 * N_site + x * 4 + a, x * 8 + 4 + a] = 1.0

        def build_2d_walk(A_big, B_big):
            D_big = np.zeros((8 * N_site, 8 * N_site), dtype=complex)
            D_big[:4*N_site, :4*N_site] = A_big
            D_big[4*N_site:, 4*N_site:] = B_big
            return Rev8_big @ P_blk.T @ D_big @ P_blk @ S8_big

        A2d_ord = Fy_f_op @ Fx_f_op
        A2d_sym = Fx_h_op @ Fy_f_op @ Fx_h_op
        V2d_ord = build_2d_walk(A2d_ord, Fx_f_op @ Fy_f_op)
        V2d_sym = build_2d_walk(A2d_sym, A2d_sym)
        eigs_A_ord = sorted(abs(a) for a in np.angle(np.linalg.eigvals(A2d_ord)))
        eigs_A_sym = sorted(abs(a) for a in np.angle(np.linalg.eigvals(A2d_sym)))
        eigs_2d_ord = sorted(abs(a) for a in np.angle(np.linalg.eigvals(V2d_ord)))
        eigs_2d_sym = sorted(abs(a) for a in np.angle(np.linalg.eigvals(V2d_sym)))
        return {
            "N_site": N_site,
            "ky": ky_val,
            "plaquette_flux_dx2_dy1": float(8.0 * np.pi / N_site),
            "beta_eff_per_link": float(4.0 * np.pi / N_site),
            "A_ord_equals_A_sym_max_diff": float(np.max(np.abs(np.array(eigs_A_ord) - np.array(eigs_A_sym)))),
            "A_zero_modes": int(sum(1 for e in eigs_A_ord if e < 1e-10)),
            "A_low_levels": [round(e, 6) for e in eigs_A_ord if 0.005 < e < 0.4][:12],
            "ordered_zero_modes": int(sum(1 for e in eigs_2d_ord if e < 1e-10)),
            "ordered_low_levels": [round(e, 6) for e in eigs_2d_ord if 0.004 < e < 0.45][:12],
            "symmetric_zero_modes": int(sum(1 for e in eigs_2d_sym if e < 1e-10)),
            "symmetric_low_levels": [round(e, 6) for e in eigs_2d_sym if 0.004 < e < 0.45][:12],
        }

    mag_N30_ky0 = run_2d_magnetic(30, 0.0)
    mag_N30_ky013 = run_2d_magnetic(30, 0.13)
    mag_N240_ky0 = run_2d_magnetic(240, 0.0)
    mag_N240_ky013 = run_2d_magnetic(240, 0.13)

    # 4-link WalkOnLinksLaw (CRY-748 / CRY-810) vs quaternion SU(2) ordering check:
    # In WalkOnLinksLaw, F(a,b,c,nu) = (1/4) sum cos(p_i) = cos a cos b cos c cos nu - sin a sin b sin c sin nu
    # comes from commuting link shifts on Z^4 (independent of V_ord vs V_sym operator factorization!).
    # Meanwhile, inside the quaternion walk + scalar mass phase exp(i nu):
    # A_ord gives tr(A_ord)/4 = cx*cy*cz - sx*sy*sz (O(K^3) cubic chirality), whereas A_sym gives tr(A_sym)/4 = cx*cy*cz (even)!
    a4, b4, c4, nu4 = sp.symbols("a4 b4 c4 nu4", real=True)
    F_links_law = sp.cos(a4)*sp.cos(b4)*sp.cos(c4)*sp.cos(nu4) - sp.sin(a4)*sp.sin(b4)*sp.sin(c4)*sp.sin(nu4)
    one_m_4 = sp.expand(sp.series(1 - F_links_law.subs({a4: a4*K, b4: b4*K, c4: c4*K, nu4: nu4*K}), K, 0, 5).removeO())
    delta4_links = sp.expand(sp.Poly(2*one_m_4 + sp.Rational(1, 3)*one_m_4**2, K).coeff_monomial(K**4))
    delta4_expected_links = 2*a4*b4*c4*nu4 - (a4**2*b4**2 + b4**2*c4**2 + c4**2*a4**2 + nu4**2*(a4**2+b4**2+c4**2))/3
    assert sp.expand(delta4_links - delta4_expected_links) == 0

    # And on the Weyl walk scaled by K: compare weyl2_ord (O(K^3) handed term) vs weyl2_sym (zero O(K^3)),
    # and theta2_ord (-1/12 quartic anisotropy) vs theta2_sym (-1/48 quartic anisotropy):
    assert sp.expand(sp.Poly(weyl2_ord_ser, K).coeff_monomial(K**3) - sp.Rational(1, 4)*n1*n2*n3) == 0
    assert sp.Poly(weyl2_sym_ser, K).coeff_monomial(K**3) == 0
    assert sp.expand(sp.Poly(th2_ord_ser, K).coeff_monomial(K**4) - (-sp.Rational(1, 12)*(n1**2*n2**2 + n1**2*n3**2 + n2**2*n3**2))) == 0
    assert sp.expand(sp.Poly(th2_sym_ser, K).coeff_monomial(K**4) - (-sp.Rational(1, 48)*(n1**2*n2**2 + n1**2*n3**2 + n2**2*n3**2))) == 0

    out = {
        "trA_ord_exact": str(trA_ord_exact),
        "trA_sym_exact": str(trA_sym_exact),
        "reversal_law_T2_both_hold": True,
        "T1_fails_both": {"ord_err": T1_ord_err, "sym_err": T1_sym_err},
        "spectrum_formula_verified": {"ord_err": err_ord, "sym_err": err_sym},
        "omega_ord_parity_asym_at_knum": abs(om_ord_num - om_ord_hand),
        "omega_sym_parity_asym_at_knum": abs(om_sym_num - om_sym_hand),
        "weyl_ord_parity_asym_at_knum": abs(weyl_ord_knum - weyl_ord_khand),
        "weyl_sym_parity_asym_at_knum": abs(weyl_sym_knum - weyl_sym_khand),
        "series_K6": {
            "cos_om_ord": str(cos_om_ord_ser),
            "cos_om_sym": str(cos_om_sym_ser),
            "omega2_ord": str(om2_ord_ser),
            "omega2_sym": str(om2_sym_ser),
            "weyl2_ord": str(weyl2_ord_ser),
            "weyl2_sym": str(weyl2_sym_ser),
            "theta2_ord": str(th2_ord_ser),
            "theta2_sym": str(th2_sym_ser),
        },
        "symmetric_exact_degeneracy": {
            "cos2th_sym_equals_2C2_minus_1": True,
            "minimal_annihilator_deg4_V2sub1_W2sub4C2": True,
            "Rev8_commutes_with_Vsym": True,
        },
        "massive_pair_handed_split_m0.08_k0.08": {
            "mass_shell_max_err": mass_shell_max_err,
            "ord_max_diff_kx_flip": ord_split_pos_neg,
            "sym_max_diff_kx_flip": sym_split_pos_neg,
        },
        "four_link_WalkOnLinksLaw_Delta4": {
            "WalkOnLinksLaw_independent_of_V_ordering": True,
            "Delta4_links": str(delta4_expected_links),
            "weyl2_ord_K3_handed_coeff": "n1*n2*n3/4",
            "weyl2_sym_K3_handed_coeff": "0",
            "theta2_ord_K4_anisotropy_coeff": "-(n1^2 n2^2 + n1^2 n3^2 + n2^2 n3^2)/12",
            "theta2_sym_K4_anisotropy_coeff": "-(n1^2 n2^2 + n1^2 n3^2 + n2^2 n3^2)/48",
        },
        "maxwell_K0_K1_identical": True,
        "maxwell_K2_3vec_diff_in_walsh": str(sp.expand(diff_K2[2:5, 2:5])),
        "maxwell_K2_full8x8_nonzero_count_cross_parity": diff_K2_nonzero,
        "maxwell_K3_3vec_diff_in_walsh": str(sp.expand(diff_K3[2:5, 2:5])),
        "landau_2d_N30_phi4pi15_ky0": mag_N30_ky0,
        "landau_2d_N30_phi4pi15_ky013": mag_N30_ky013,
        "landau_2d_weak_flux_N240_beta2pi120_ky0": mag_N240_ky0,
        "landau_2d_weak_flux_N240_beta2pi120_ky013": mag_N240_ky013,
    }
    Path("sims/batch5/OrderingOfTheStep/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
