"""Run 1590 (Wave 25E / Phase 2E, Pre-Registered Trial #18):
Weak & Active Equivalence Principle (shape, not a result) and Vacuum Tidal
Geodesic Deviation Tensor (2 : -1 : -1 in 3D A_3 vs 7 : -1^7 in 8D Q(E_8))
Across All Clean-Crystal Matter Sectors.

100% PURE CLEAN CRYSTAL ONLY: tower/ and clean-crystal sims/run1512 + sims/run1584.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, json, collections, time).
ZERO comparisons with measured physical constants. ZERO long dashes anywhere.
"""
import cmath
import json
import math
import os
import sys
import time
from collections import deque

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1584.run import (  # noqa: E402
    bessel_j_list,
    build_crystal_graph,
    cmat_dag,
    cmat_mul,
    cmat_unitarity_err,
    fit_quadratic_accel,
    kron_int,
    make_perm_op,
    mat_add_int,
    mat_sub_int,
    max_abs_int,
)

OPEN_DEBT_1 = (
    "Open Debt #1: The step from the One (1, 0, whole ticks) to E_8 / E_{10} is NOT solid; "
    "it is the biggest open debt of the entire project."
)

INV_SQRT2 = 1.0 / math.sqrt(2.0)


def cmat(d, c_val, coeff, Mat):
    return [[(c_val if i == j else 0j) + coeff * Mat[i][j] for j in range(d)] for i in range(d)]


def gramschmidt_cols(cols, d):
    out = []
    for v in cols:
        w = v[:]
        for q in out:
            dot = sum(q[i].conjugate() * w[i] for i in range(d))
            w = [w[i] - dot * q[i] for i in range(d)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in w))
        if nrm > 1e-8:
            out.append([z / nrm for z in w])
    return out


def build_clean_crystal_sectors():
    """Construct exact integer operators for all clean-crystal matter sectors."""
    t0 = time.time()
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def eval_w(w):
        M = I16
        for k in w:
            M = mat_mul(M, hatT_16[k])
        return M

    gamma_words = [
        (0, 5),
        (2, 5),
        (0, 2, 5),
        (1, 5, 6),
        (4, 5, 7),
        (0, 3, 4, 5),
        (1, 5, 6, 7),
        (0, 0, 0, 1, 3, 5, 4),
    ]
    gammas = [eval_w(w) for w in gamma_words]
    G0, G1, G2, M_mass = gammas[0], gammas[1], gammas[2], gammas[3]
    G_dwell = mat_mul(gammas[4], mat_mul(gammas[5], gammas[6]))
    P_par = mat_mul(G0, mat_mul(G1, mat_mul(G2, mat_mul(M_mass, gammas[7]))))
    C3_16 = mat_mul(G0, mat_mul(M_mass, G_dwell))
    assert mat_mul(C3_16, C3_16) == I16

    # Internal commuting Hermitian involutions for (G0, G1, G2, M_mass, G_dwell, C3_16)
    # Q1_16 = i * G4 * G5; Q2_16 = i * G0*G1*G2*G3*G4*G5*G6 (= i * PF16 * G7)
    G4G5 = mat_mul(gammas[4], gammas[5])
    Q1_16_c = [[1j * G4G5[i][j] for j in range(16)] for i in range(16)]
    G0to6 = I16
    for k in range(7):
        G0to6 = mat_mul(G0to6, gammas[k])
    Q2_16_c = [[1j * G0to6[i][j] for j in range(16)] for i in range(16)]
    for Q in (Q1_16_c, Q2_16_c):
        assert max(abs(sum(Q[i][k] * Q[k][j] for k in range(16)) - (1.0 if i == j else 0.0)) for i in range(16) for j in range(16)) < 1e-12
        for X in (G0, G1, G2, M_mass, G_dwell, C3_16):
            Xc = [[complex(X[i][j]) for j in range(16)] for i in range(16)]
            assert max(abs(sum(Q[i][k] * Xc[k][j] - Xc[i][k] * Q[k][j] for k in range(16))) for i in range(16) for j in range(16)) < 1e-12
    assert max(abs(sum(Q1_16_c[i][k] * Q2_16_c[k][j] - Q2_16_c[i][k] * Q1_16_c[k][j] for k in range(16))) for i in range(16) for j in range(16)) < 1e-12

    # 100% REAL 16D triplet
    M_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[5]))
    G_dwell_real = mat_mul(gammas[3], mat_mul(gammas[4], gammas[6]))
    P_real = mat_mul(G0, mat_mul(G1, mat_mul(G2, mat_mul(gammas[5], gammas[7]))))
    C3_real = mat_mul(G0, mat_mul(M_real, G_dwell_real))
    assert mat_mul(C3_real, C3_real) == negI16

    # 16D 3+5 PF16-graded basis (Trial #11 / #12)
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    cl3 = [eval_w(w) for w in cl3_words]
    cl5 = [eval_w(w) for w in cl5_words]
    M_3p5 = cl5[0]
    G_dwell_3p5 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_3p5 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))
    C3_3p5 = mat_mul(cl3[0], mat_mul(M_3p5, G_dwell_3p5))
    assert mat_mul(C3_3p5, C3_3p5) == I16
    assert mat_mul(hatT_16[0], M_3p5) == mat_mul(M_3p5, hatT_16[0])
    assert mat_mul(hatT_16[0], G_dwell_3p5) == mat_mul(G_dwell_3p5, hatT_16[0])
    assert mat_mul(hatT_16[0], cl3[0]) == mat_mul(cl3[0], hatT_16[0])

    # 32D (16D x R^2) for E_{10}
    I2 = [[1, 0], [0, 1]]
    sx = [[0, 1], [1, 0]]
    sz = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    gammas32 = [kron_int(G, I2) for G in gammas]
    M32 = kron_int(PF16, sx)
    G_dwell32 = kron_int(PF16, J2)
    P32 = kron_int(I16, sx)
    PF32 = kron_int(PF16, I2)
    Z32 = kron_int(I16, sz)
    C3_32 = mat_mul(gammas32[0], mat_mul(M32, G_dwell32))
    assert mat_mul(C3_32, C3_32) == mat_eye(32)

    # Internal Cl_even(gammas[3..7]) commuting involutions in 32D
    g34_32 = kron_int(mat_mul(gammas[3], gammas[4]), I2)
    g56_32 = kron_int(mat_mul(gammas[5], gammas[6]), I2)
    Q1_32_c = [[1j * g34_32[i][j] for j in range(32)] for i in range(32)]
    Q2_32_c = [[1j * g56_32[i][j] for j in range(32)] for i in range(32)]
    for Q in (Q1_32_c, Q2_32_c):
        for X in (gammas32[0], gammas32[1], gammas32[2], M32, G_dwell32, C3_32, PF32, Z32):
            Xc = [[complex(X[i][j]) for j in range(32)] for i in range(32)]
            assert max(abs(sum(Q[i][k] * Xc[k][j] - Xc[i][k] * Q[k][j] for k in range(32))) for i in range(32) for j in range(32)) < 1e-12

    # Also verify 32D E_6 x A_3 commutation algebra (T_1..T_6 commute with T_8, T_9, T_10)
    T32_e10 = [kron_int(hatT_16[k], I2) for k in range(8)] + [kron_int(hatT_THETA, sz), kron_int(I16, J2)]
    e6_a3_comm_err = max(
        max_abs_int(mat_sub_int(mat_mul(T32_e10[a], T32_e10[b]), mat_mul(T32_e10[b], T32_e10[a])))
        for a in range(6)
        for b in (7, 8, 9)
    )
    assert e6_a3_comm_err == 0

    return {
        "timing_s": round(time.time() - t0, 3),
        "hatT_16": hatT_16,
        "hatT_THETA": hatT_THETA,
        "I16": I16,
        "PF16": PF16,
        "gammas": gammas,
        "G0": G0,
        "G1": G1,
        "G2": G2,
        "M_mass": M_mass,
        "G_dwell": G_dwell,
        "P_par": P_par,
        "C3_16": C3_16,
        "Q1_16_c": Q1_16_c,
        "Q2_16_c": Q2_16_c,
        "M_real": M_real,
        "G_dwell_real": G_dwell_real,
        "P_real": P_real,
        "C3_real": C3_real,
        "cl3_3p5": cl3,
        "M_3p5": M_3p5,
        "G_dwell_3p5": G_dwell_3p5,
        "P_3p5": P_3p5,
        "C3_3p5": C3_3p5,
        "gammas32": gammas32,
        "M32": M32,
        "G_dwell32": G_dwell32,
        "P32": P32,
        "PF32": PF32,
        "Z32": Z32,
        "C3_32": C3_32,
        "Q1_32_c": Q1_32_c,
        "Q2_32_c": Q2_32_c,
        "e6_a3_comm_err": e6_a3_comm_err,
    }


def make_Wsplit_eigenspaces(d, G0m, Mm, Gdwm, k0, mu, th0, sign_E=+1, proj_ops=None):
    """Build orthonormal basis of W_split = D(-th0) U_0 D(+th0) U_0 eigenspace (with optional commuting projectors)."""
    Fh = cmat(d, math.cos(0.5 * mu), -1j * math.sin(0.5 * mu), Mm)
    Sm = cmat(d, math.cos(k0), -1j * math.sin(k0), G0m)
    U0 = cmat_mul(Fh, cmat_mul(Sm, Fh))
    Dp = cmat(d, math.cos(th0), math.sin(th0), Gdwm)
    Dm = cmat(d, math.cos(th0), -math.sin(th0), Gdwm)
    Ws = cmat_mul(Dm, cmat_mul(U0, cmat_mul(Dp, U0)))
    cE0 = math.cos(mu) * math.cos(k0)
    sE0 = math.sqrt(max(0.0, 1.0 - cE0 * cE0))
    Et = 2.0 * math.asin(min(1.0, math.cos(th0) * sE0))
    lp = cmath.exp(-1j * sign_E * Et)
    lm = cmath.exp(+1j * sign_E * Et)
    P = [[(Ws[i][j] - (lm if i == j else 0j)) / (lp - lm) for j in range(d)] for i in range(d)]
    if proj_ops:
        for Op_c, val in proj_ops:
            Pop = [[0.5 * ((1.0 if i == j else 0.0) + val * Op_c[i][j]) for j in range(d)] for i in range(d)]
            P = cmat_mul(P, Pop)
    return gramschmidt_cols([[P[i][j] for i in range(d)] for j in range(d)], d)


def run_1d_wsplit(
    d, G0m, Mm, Gdwm, spinor, k0, mu, th0, N, x0, U_grid, T, sig_p=4.0,
    is_real=False, compute_mom=True, local_spinor_fn=None
):
    """Evolve 1D wavepacket under W_split = D(-theta) U_0 D(+theta) U_0 in well vs free."""
    pG, sG = make_perm_op(G0m)
    pM, sM = make_perm_op(Mm)
    pD, sD = make_perm_op(Gdwm)
    cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
    m_c = sm2 if is_real else (-1j * sm2)
    c0 = math.cos(th0)

    def evolve(use_well):
        th = [
            math.acos(max(0.05, min(0.9999999999, c0 * (1.0 - (U_grid[ix] if use_well else 0.0)))))
            for ix in range(N)
        ]
        psi = []
        n2 = 0.0
        for ix in range(N):
            dx = ix - x0
            env = math.exp(-(dx * dx) / (4.0 * sig_p * sig_p))
            ph = (math.cos(k0 * dx) if is_real else cmath.exp(1j * k0 * dx)) * env
            sp_ix = local_spinor_fn(th[ix]) if (local_spinor_fn is not None) else spinor
            v = [ph * z for z in sp_ix]
            n2 += sum(abs(z) ** 2 for z in v)
            psi.append(v)
        invn = 1.0 / math.sqrt(n2)
        psi = [[z * invn for z in v] for v in psi]

        ct_arr = [math.cos(t) for t in th]
        st_arr = [math.sin(t) for t in th]
        nst_arr = [-v for v in st_arr]
        msM = [m_c * sM[r] for r in range(d)]
        r_rng = tuple(range(d))

        def apply_U0(p):
            tmp = [[cm2 * v[r] + msM[r] * v[pM[r]] for r in r_rng] for v in p]
            sh = [
                [0.5 * ((tl[r] + tr[r]) + sG[r] * (tl[pG[r]] - tr[pG[r]])) for r in r_rng]
                for tl, tr in zip(tmp[-1:] + tmp[:-1], tmp[1:] + tmp[:1])
            ]
            return [[cm2 * v[r] + msM[r] * v[pM[r]] for r in r_rng] for v in sh]

        def apply_D(p, sgn):
            s_arr = st_arr if sgn > 0 else nst_arr
            return [[ct * v[r] + st * sD[r] * v[pD[r]] for r in r_rng] for ct, st, v in zip(ct_arr, s_arr, p)]

        xs = []
        max_nerr = 0.0
        for t in range(T + 1):
            rho = [sum(abs(z) ** 2 for z in v) for v in psi]
            tot = sum(rho)
            max_nerr = max(max_nerr, abs(tot - 1.0))
            xs.append(sum(ix * rv for ix, rv in enumerate(rho)) / tot)
            if t < T:
                psi = apply_U0(psi)
                psi = apply_D(psi, +1.0)
                psi = apply_U0(psi)
                psi = apply_D(psi, -1.0)

        pk = 0.0
        if compute_mom and not is_real:
            m_lim = min(N // 2 - 1, max(40, int(round(6.0 * N / (2.0 * math.pi * max(1.0, sig_p)))) + int(round(abs(k0) * N / math.pi)) + 10))
            inv_N = 1.0 / N
            for m in range(-m_lim, m_lim + 1):
                km = 2.0 * math.pi * m / N
                acc = [0j] * d
                for ix in range(N):
                    ph = cmath.exp(-1j * km * ix)
                    vx = psi[ix]
                    for r in range(d):
                        acc[r] += ph * vx[r]
                pk += km * sum(abs(z) ** 2 for z in acc) * inv_N
        return xs, pk, max_nerr

    xw_t, pkw, nerr_w = evolve(True)
    xf_t, pkf, nerr_f = evolve(False)
    dxs = [a - b for a, b in zip(xw_t, xf_t)]
    a_fit, r2 = fit_quadratic_accel(list(range(1, T + 1)), dxs[1:])
    return {
        "dx_T": dxs[-1],
        "a_fit": a_fit,
        "r2": r2,
        "dP_k": pkw - pkf,
        "max_norm_err": max(nerr_w, nerr_f),
        "dxs": dxs,
    }


def rel_spread(vals):
    if not vals:
        return 0.0
    mn, mx = min(vals), max(vals)
    ref = sum(abs(v) for v in vals) / len(vals)
    return (mx - mn) / ref if ref > 1e-18 else (mx - mn)


# ---------------------------------------------------------------------------
# PART 18a: Weak Equivalence Principle (shape, not a result)
# ---------------------------------------------------------------------------
def run_part_18a(sec):
    print("\n=== PART (18a.1): Spinor, Chirality, & Internal-Charge Blindness in Exact Same Well ===")
    t0 = time.time()
    N, x0, xw, sig_w, sig_p, mu, T = 112, 36, 64, 12.0, 4.0, 0.4, 18
    U_grid = [0.01 * math.exp(-((ix - xw) ** 2) / (2.0 * sig_w * sig_w)) for ix in range(N)]
    max_norm_err = 0.0
    groups = []

    def summarize_group(name, k0, th0, dxs, accs):
        spr_dx = rel_spread(dxs)
        spr_a = rel_spread(accs)
        row = {
            "sector": name,
            "count": len(dxs),
            "k0": k0,
            "th0": th0,
            "dx_min": min(dxs),
            "dx_max": max(dxs),
            "a_min": min(accs),
            "a_max": max(accs),
            "rel_spread_dx": spr_dx,
            "rel_spread_a": spr_a,
            "universal_lt_1e13": (spr_a < 1e-13 and spr_dx < 1e-13),
        }
        groups.append(row)
        print(
            f"  [{name:42s} k0={k0:4.2f} th0={th0:.2f}] n={len(dxs):2d} "
            f"a=[{min(accs):+.5e},{max(accs):+.5e}] spr_a={spr_a:.2e} spr_dx={spr_dx:.2e}"
        )
        return row, dxs, accs

    def eval_group(name, d, G0m, Mm, Gdwm, spinors, k0, th0, is_real=False):
        nonlocal max_norm_err
        dxs = []
        accs = []
        for sp in spinors:
            res = run_1d_wsplit(d, G0m, Mm, Gdwm, sp, k0, mu, th0, N, x0, U_grid, T, sig_p=sig_p, is_real=is_real, compute_mom=False)
            dxs.append(res["dx_T"])
            accs.append(res["a_fit"])
            max_norm_err = max(max_norm_err, res["max_norm_err"])
        return summarize_group(name, k0, th0, dxs, accs)

    G0, M16, Gdw16, PF16 = sec["G0"], sec["M_mass"], sec["G_dwell"], sec["PF16"]
    C3_16_c = [[complex(sec["C3_16"][i][j]) for j in range(16)] for i in range(16)]
    PF16_c = [[complex(PF16[i][j]) for j in range(16)] for i in range(16)]

    # 1. 16D complex Cl(8) coordinate basis e_0..e_{15} (PF16=+1 for 0..7, PF16=-1 for 8..15)
    e16 = [[1.0 + 0j if i == j else 0j for i in range(16)] for j in range(16)]
    for k0 in (0.0, 0.25):
        eval_group("16D_complex_coord_e0_to_e15 (PF16=+-1)", 16, G0, M16, Gdw16, e16, k0, 0.25)

    # 2. 16D complex Cl(8) +E eigenstates (C3=+1, C3=-1, and combined) & -E eigenstates
    for k0 in (0.0, 0.25):
        vp_p = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, k0, mu, 0.25, +1, [(C3_16_c, +1)])
        vp_m = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, k0, mu, 0.25, +1, [(C3_16_c, -1)])
        vm_all = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, -k0, mu, 0.25, -1, None)
        _, dxp, ap = eval_group("16D_complex_+E_C3_pos", 16, G0, M16, Gdw16, vp_p, k0, 0.25)
        _, dxm, am = eval_group("16D_complex_+E_C3_neg", 16, G0, M16, Gdw16, vp_m, k0, 0.25)
        summarize_group("16D_complex_+E_all8 (C3=+-1)", k0, 0.25, dxp + dxm, ap + am)
        if k0 == 0.0:
            eval_group("16D_complex_-E_all8", 16, G0, M16, Gdw16, vm_all, 0.0, 0.25)
            vp_p0 = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.0, mu, 0.0, +1, [(C3_16_c, +1)])
            vp_m0 = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.0, mu, 0.0, +1, [(C3_16_c, -1)])
            eval_group("16D_complex_+E_all8 (C3=+-1, th0=0)", 16, G0, M16, Gdw16, vp_p0 + vp_m0, 0.0, 0.0)

    # Same-velocity -E at k0=-0.25 vs +E at k0=+0.25
    vp_025_c3p = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.25, mu, 0.25, +1, [(C3_16_c, +1)])
    vm_m025_c3m = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, -0.25, mu, 0.25, -1, [(C3_16_c, -1)])
    res_p_v = run_1d_wsplit(16, G0, M16, Gdw16, vp_025_c3p[0], +0.25, mu, 0.25, N, x0, U_grid, T, sig_p=sig_p, compute_mom=True)
    res_m_v = run_1d_wsplit(16, G0, M16, Gdw16, vm_m025_c3m[0], -0.25, mu, 0.25, N, x0, U_grid, T, sig_p=sig_p, compute_mom=True)
    # Also check internal charge eigenstates (Q1_16_c, Q2_16_c) inside (+E, C3=+1)
    q_states_16 = []
    for s1 in (+1, -1):
        for s2 in (+1, -1):
            vecs = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.25, mu, 0.25, +1, [(C3_16_c, +1), (sec["Q1_16_c"], s1), (sec["Q2_16_c"], s2)])
            assert len(vecs) == 1
            q_states_16.append(vecs[0])
    eval_group("16D_complex_4_internal_charges (C3=+1)", 16, G0, M16, Gdw16, q_states_16, 0.25, 0.25)

    # 3. 16D 3+5 PF16-graded: PF16=+1 vs PF16=-1 and hatT_0 (D5) eigenstates at k0=0
    cl3_0, M35, Gdw35 = sec["cl3_3p5"][0], sec["M_3p5"], sec["G_dwell_3p5"]
    hatT0_c = [[1j * sec["hatT_16"][0][i][j] for j in range(16)] for i in range(16)]
    vp_35_pfp = make_Wsplit_eigenspaces(16, cl3_0, M35, Gdw35, 0.0, mu, 0.25, +1, [(PF16_c, +1)])
    vp_35_pfm = make_Wsplit_eigenspaces(16, cl3_0, M35, Gdw35, 0.0, mu, 0.25, +1, [(PF16_c, -1)])
    vp_35_d5 = (
        make_Wsplit_eigenspaces(16, cl3_0, M35, Gdw35, 0.0, mu, 0.25, +1, [(PF16_c, +1), (hatT0_c, +1)])
        + make_Wsplit_eigenspaces(16, cl3_0, M35, Gdw35, 0.0, mu, 0.25, +1, [(PF16_c, +1), (hatT0_c, -1)])
    )
    eval_group("16D_3plus5_PF16_eq_pos_and_neg (4+4)", 16, cl3_0, M35, Gdw35, vp_35_pfp + vp_35_pfm, 0.0, 0.25)
    eval_group("16D_3plus5_D5_hatT0_eigenstates", 16, cl3_0, M35, Gdw35, vp_35_d5, 0.0, 0.25)
    # Also coordinate basis e_0..e_15 at k0=0 and k0=0.25 in 3+5
    eval_group("16D_3plus5_coord_e0_to_e15", 16, cl3_0, M35, Gdw35, e16, 0.0, 0.25)
    eval_group("16D_3plus5_coord_e0_to_e15", 16, cl3_0, M35, Gdw35, e16, 0.25, 0.25)

    # 4. 16D 100% REAL orthogonal walk:
    # Balanced orthogonal real spinors (<s | G0*M_real | s> == 0) in PF16=+1 and PF16=-1
    M_real, Gdw_real = sec["M_real"], sec["G_dwell_real"]
    real_balanced = []
    for base_pair in [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)]:
        i, j = base_pair
        v_p = [INV_SQRT2 if r in (i, j) else 0.0 for r in range(16)]
        v_m = [INV_SQRT2 if r == i else (-INV_SQRT2 if r == j else 0.0) for r in range(16)]
        real_balanced.extend([v_p, v_m])
    # Verify orthogonality & <s | G0*M_real | s> == 0
    G0M_r = mat_mul(G0, M_real)
    for sp in real_balanced:
        assert abs(sum(sp[i] * G0M_r[i][j] * sp[j] for i in range(16) for j in range(16))) < 1e-12
    e16_real = [[1.0 if i == j else 0.0 for i in range(16)] for j in range(16)]
    eval_group("16D_REAL_16_balanced_ortho (PF16=+-1)", 16, G0, M_real, Gdw_real, real_balanced, 0.0, 0.25, is_real=True)
    eval_group("16D_REAL_raw_e0_to_e15 (G0M=+-1 ZB)", 16, G0, M_real, Gdw_real, e16_real, 0.0, 0.25, is_real=True)
    eval_group("16D_REAL_raw_e0_to_e15_cos025", 16, G0, M_real, Gdw_real, e16_real, 0.25, 0.25, is_real=True)

    # 5. 32D E_{10} (Z32=+-1, PF32=+-1, C3=+-1, internal Cl_even(5))
    G0_32, M32, Gdw32 = sec["gammas32"][0], sec["M32"], sec["G_dwell32"]
    C3_32_c = [[complex(sec["C3_32"][i][j]) for j in range(32)] for i in range(32)]
    PF32_c = [[complex(sec["PF32"][i][j]) for j in range(32)] for i in range(32)]
    Z32_c = [[complex(sec["Z32"][i][j]) for j in range(32)] for i in range(32)]
    e32 = [[1.0 + 0j if i == j else 0j for i in range(32)] for j in range(32)]
    eval_group("32D_E10_coord_e0_to_e31 (Z32,PF32=+-1)", 32, G0_32, M32, Gdw32, e32, 0.0, 0.25)
    _, dxe32_25, ae32_25 = eval_group("32D_E10_coord_e0_to_e31 (Z32=+-1 split)", 32, G0_32, M32, Gdw32, e32, 0.25, 0.25)
    # Check PF32=+1 vs PF32=-1 at k0=0.25 for fixed Z32=+1 (e_0, e_2, ..., e_{30})
    summarize_group("32D_E10_coord_Z32=+1_only (PF32=+-1)", 0.25, 0.25, dxe32_25[0::2], ae32_25[0::2])
    summarize_group("32D_E10_coord_Z32=-1_only (PF32=+-1)", 0.25, 0.25, dxe32_25[1::2], ae32_25[1::2])

    vp32_0 = make_Wsplit_eigenspaces(32, G0_32, M32, Gdw32, 0.0, mu, 0.25, +1, None)
    eval_group("32D_E10_+E_all16", 32, G0_32, M32, Gdw32, vp32_0, 0.0, 0.25)
    vp32_c3p = make_Wsplit_eigenspaces(32, G0_32, M32, Gdw32, 0.25, mu, 0.25, +1, [(C3_32_c, +1)])
    vp32_c3m = make_Wsplit_eigenspaces(32, G0_32, M32, Gdw32, 0.25, mu, 0.25, +1, [(C3_32_c, -1)])
    eval_group("32D_E10_+E_C3_pos (8 states)", 32, G0_32, M32, Gdw32, vp32_c3p, 0.25, 0.25)
    eval_group("32D_E10_+E_C3_neg (8 states)", 32, G0_32, M32, Gdw32, vp32_c3m, 0.25, 0.25)
    q_states_32 = []
    for s1 in (+1, -1):
        for s2 in (+1, -1):
            vecs = make_Wsplit_eigenspaces(32, G0_32, M32, Gdw32, 0.25, mu, 0.25, +1, [(C3_32_c, +1), (sec["Q1_32_c"], s1), (sec["Q2_32_c"], s2)])
            q_states_32.append(vecs[0])
    eval_group("32D_E10_4_internal_Cleven5 (C3=+1)", 32, G0_32, M32, Gdw32, q_states_32, 0.25, 0.25)

    # Cross-sector equality between 16D complex, 16D 3+5, 16D REAL, and 32D E_{10} at k0=0!
    a_16c_k0 = groups[0]["a_min"]
    a_3p5_k0 = [g for g in groups if g["sector"] == "16D_3plus5_PF16_eq_pos_and_neg (4+4)"][0]["a_min"]
    a_real_k0 = [g for g in groups if g["sector"] == "16D_REAL_16_balanced_ortho (PF16=+-1)"][0]["a_min"]
    a_32_k0 = [g for g in groups if g["sector"] == "32D_E10_coord_e0_to_e31 (Z32,PF32=+-1)"][0]["a_min"]
    cross_sector_k0 = {
        "a_16d_complex": a_16c_k0,
        "a_16d_3plus5": a_3p5_k0,
        "a_16d_real_balanced": a_real_k0,
        "a_32d_e10": a_32_k0,
        "rel_spread_all_4_sectors": rel_spread([a_16c_k0, a_3p5_k0, a_real_k0, a_32_k0]),
    }
    print(f"  [Cross-sector k0=0 universality across 4 sectors] spr_a={cross_sector_k0['rel_spread_all_4_sectors']:.2e}")
    print(f"  [Same-vel -E(k=-0.25, C3=-1) vs +E(k=+0.25, C3=+1)] a_+E={res_p_v['a_fit']:.6e}, a_-E={res_m_v['a_fit']:.6e}, dP_+={res_p_v['dP_k']:+.6e}, dP_-={res_m_v['dP_k']:+.6e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "max_norm_err": max_norm_err,
        "groups": groups,
        "cross_sector_k0": cross_sector_k0,
        "antiparticle_same_vel_check": {
            "plusE_k_pos025_C3_pos_a": res_p_v["a_fit"],
            "minusE_k_neg025_C3_neg_a": res_m_v["a_fit"],
            "plusE_dPk": res_p_v["dP_k"],
            "minusE_dPk": res_m_v["dP_k"],
        },
    }


def run_part_18a_mass(sec):
    print("\n=== PART (18a.2): Mass Universality (m_passive / m_inertial vs mu, shape not a result) ===")
    t0 = time.time()
    G0, M16, Gdw16 = sec["G0"], sec["M_mass"], sec["G_dwell"]
    mus = [0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.2]

    # Wide smooth well on N=400 (zero wrap for T=40)
    N, x0, xw, sig_w, sig_p, T = 400, 150, 230, 80.0, 40.0, 40
    wts = [math.exp(-((ix - x0) ** 2) / (2.0 * sig_p * sig_p)) for ix in range(N)]
    wtot = sum(wts)

    def sweep_static_well(U_max, th0, label):
        U_grid = [U_max * math.exp(-((ix - xw) ** 2) / (2.0 * sig_w * sig_w)) for ix in range(N)]
        U_avg = sum(wts[ix] * U_grid[ix] for ix in range(N)) / wtot
        dU_avg = sum(wts[ix] * (U_grid[(ix + 1) % N] - U_grid[(ix - 1) % N]) / 2.0 for ix in range(N)) / wtot
        c0 = math.cos(th0)
        th_x0 = math.acos(max(0.05, min(0.9999999999, c0 * (1.0 - U_avg))))
        cth = c0 * (1.0 - U_avg)
        rows = []
        for mu in mus:
            sp_w = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.0, mu, th_x0, +1, None)[0]
            # Note: use matching fixed spinor at th_x0 for well and th0 for free? Wait: use spinor at th0 for free and th_x0 for well
            sp_f = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.0, mu, th0, +1, None)[0]
            # Actually run well with sp_w and free with sp_f using local_spinor_fn=None (run_1d_wsplit uses spinor for both, so pass sp_w; check!)
            # To be 100% consistent with run_1d_wsplit, pass sp_w (at th_x0, tiny O(sqrt(U)) diff from th0) or pass local_spinor_fn:
            # Let's measure with fixed sp_w and compare dP_k / T too!
            res = run_1d_wsplit(16, G0, M16, Gdw16, sp_w, 0.0, mu, th0, N, x0, U_grid, T, sig_p=sig_p, compute_mom=True)
            cE2 = math.sqrt(1.0 - cth * cth * (math.sin(mu) ** 2))
            d2E = 2.0 * cth * (math.cos(mu) ** 2) / (math.sin(mu) * cE2)
            dEdU = -2.0 * c0 * math.sin(mu) / cE2
            a_analytic = -d2E * dEdU * dU_avg
            dp_analytic = -dEdU * dU_avg
            a_ref0 = 4.0 * c0 * c0 * dU_avg
            mp_over_mi_analytic = a_analytic / a_ref0
            mp_over_mi_sim = res["a_fit"] / a_ref0
            dp_ratio = (res["dP_k"] / T) / dp_analytic
            rows.append({
                "mu": mu,
                "a_fit": res["a_fit"],
                "a_analytic": a_analytic,
                "a_fit_over_analytic": res["a_fit"] / a_analytic,
                "r2": res["r2"],
                "dPk_over_T": res["dP_k"] / T,
                "dp_analytic": dp_analytic,
                "dp_over_analytic": dp_ratio,
                "mp_over_mi_analytic": mp_over_mi_analytic,
                "mp_over_mi_sim": mp_over_mi_sim,
                "discrete_departure_analytic": mp_over_mi_analytic - 1.0,
                "norm_err": res["max_norm_err"],
            })
            print(
                f"  [{label:20s} mu={mu:4.2f}] mp/mi_ana={mp_over_mi_analytic:.5f}, "
                f"mp/mi_sim={mp_over_mi_sim:.5f}, a/ana={res['a_fit']/a_analytic:.4f}, "
                f"dPk/ana={dp_ratio:.4f}, r2={res['r2']:.4f}"
            )
        return {"label": label, "U_max": U_max, "th0": th0, "U_avg": U_avg, "dU_avg": dU_avg, "rows": rows}

    sw_weak = sweep_static_well(0.01, 0.0, "weak U=0.01 th0=0")
    sw_strong = sweep_static_well(0.05, 0.0, "strong U=0.05 th0=0")
    sw_bg = sweep_static_well(0.01, 0.25, "weak U=0.01 th0=0.25")

    # Also moving packet k0 = 0.25 sweep (U_max = 0.01, th0 = 0.25)
    N_m, x0_m, xw_m, sig_wm, sig_pm, T_m = 240, 72, 132, 48.0, 12.0, 20
    U_grid_m = [0.01 * math.exp(-((ix - xw_m) ** 2) / (2.0 * sig_wm * sig_wm)) for ix in range(N_m)]
    wts_m = [math.exp(-((ix - x0_m) ** 2) / (2.0 * sig_pm * sig_pm)) for ix in range(N_m)]
    wtot_m = sum(wts_m)
    U_avg_m = sum(wts_m[ix] * U_grid_m[ix] for ix in range(N_m)) / wtot_m
    dU_avg_m = sum(wts_m[ix] * (U_grid_m[(ix + 1) % N_m] - U_grid_m[ix - 1]) / 2.0 for ix in range(N_m)) / wtot_m
    C3_16_c = [[complex(sec["C3_16"][i][j]) for j in range(16)] for i in range(16)]
    moving_rows = []
    for mu in mus:
        c0 = math.cos(0.25)
        cth = c0 * (1.0 - U_avg_m)
        sp_m = make_Wsplit_eigenspaces(16, G0, M16, Gdw16, 0.25, mu, 0.25, +1, [(C3_16_c, +1)])[0]
        res_m = run_1d_wsplit(16, G0, M16, Gdw16, sp_m, 0.25, mu, 0.25, N_m, x0_m, U_grid_m, T_m, sig_p=sig_pm, compute_mom=True)
        cE0 = math.cos(mu) * math.cos(0.25)
        sE0 = math.sqrt(1.0 - cE0 * cE0)
        E_k = 2.0 * math.asin(cth * sE0)
        dEdU_k = -2.0 * c0 * sE0 / math.cos(0.5 * E_k)
        # Note moving packet enters higher U region as x(t) = x0 + vg*t -> time-avg <dU/dx> along trajectory!
        vg = 2.0 * cth * (math.cos(mu) ** 2) * math.cos(0.25) * math.sin(0.25) / (sE0 * math.cos(0.5 * E_k))
        x_mid = x0_m + 0.5 * vg * T_m
        dU_traj = 0.01 * (-(x_mid - xw_m) / (sig_wm * sig_wm)) * math.exp(-((x_mid - xw_m) ** 2) / (2.0 * sig_wm * sig_wm))
        dp_ana = -dEdU_k * dU_traj
        moving_rows.append({
            "mu": mu,
            "vg": vg,
            "dx_T": res_m["dx_T"],
            "a_fit": res_m["a_fit"],
            "dPk_over_T": res_m["dP_k"] / T_m,
            "dp_analytic_traj": dp_ana,
            "dp_ratio": (res_m["dP_k"] / T_m) / dp_ana,
        })
        print(
            f"  [moving k0=0.25 th0=0.25 mu={mu:4.2f}] vg={vg:.4f}, dx(T)={res_m['dx_T']:+.5f}, "
            f"dPk/T={res_m['dP_k']/T_m:+.5e}, ana={dp_ana:+.5e}, ratio={moving_rows[-1]['dp_ratio']:.4f}"
        )

    return {
        "timing_s": round(time.time() - t0, 3),
        "weak_th0_0": sw_weak,
        "strong_th0_0": sw_strong,
        "weak_th0_025": sw_bg,
        "moving_k0_025": {"U_max": 0.01, "th0": 0.25, "rows": moving_rows},
    }


# ---------------------------------------------------------------------------
# PART 18b: Active-to-Inertial Equivalence m_active / m_inertial (shape, not a result)
# ---------------------------------------------------------------------------
def run_part_18b(sec):
    print("\n=== PART (18b): Active-to-Inertial Ratio (ReadMustWrite src / E_rest) ===")
    t0 = time.time()

    def measure_src_Wsingle(d, G0m, Mm, Gdwm, Pm, spinor, k0, mu, th0):
        """Evaluate ReadMustWrite src = (d theta / d U) <phi | -i G_dwell | phi> with phi = U_0 spinor."""
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        Fh = cmat(d, cm2, -1j * sm2, Mm)
        Sm = cmat(d, math.cos(k0), -1j * math.sin(k0), G0m)
        U0 = cmat_mul(Fh, cmat_mul(Sm, Fh))
        phi = [sum(U0[i][j] * spinor[j] for j in range(d)) for i in range(d)]
        pD, sD = make_perm_op(Gdwm)
        ov_im = sum((phi[r].conjugate() * (sD[r] * phi[pD[r]])).imag for r in range(d))
        c0, s0 = math.cos(th0), math.sin(th0)
        return (c0 / s0) * ov_im

    def wsingle_eigenspaces(d, G0m, Mm, Gdwm, Pm, k0, mu, th0, sign_E=+1, proj_ops=None, sign_P=+1):
        Fh = cmat(d, math.cos(0.5 * mu), -1j * math.sin(0.5 * mu), Mm)
        Sm = cmat(d, math.cos(k0), -1j * math.sin(k0), G0m)
        U0 = cmat_mul(Fh, cmat_mul(Sm, Fh))
        Dp = cmat(d, math.cos(th0), math.sin(th0), Gdwm)
        Pm_c = [[complex(Pm[i][j]) for j in range(d)] for i in range(d)]
        W1 = cmat_mul(Pm_c, cmat_mul(Dp, U0))
        cE0 = math.cos(mu) * math.cos(k0)
        sE0 = math.sqrt(max(0.0, 1.0 - cE0 * cE0))
        Et = math.asin(min(1.0, math.cos(th0) * sE0))
        lp = cmath.exp(-1j * sign_E * Et)
        # Spectrum of W1 is +-lp and +-conj(lp) -> projector onto sign_P * lp:
        A1 = [[W1[i][j] + (sign_P * lp if i == j else 0j) for j in range(d)] for i in range(d)]
        A2 = [[W1[i][j] - (lp.conjugate() if i == j else 0j) for j in range(d)] for i in range(d)]
        A3 = [[W1[i][j] + (lp.conjugate() if i == j else 0j) for j in range(d)] for i in range(d)]
        Proj = cmat_mul(A1, cmat_mul(A2, A3))
        if proj_ops:
            for Op_c, val in proj_ops:
                Pop = [[0.5 * ((1.0 if i == j else 0.0) + val * Op_c[i][j]) for j in range(d)] for i in range(d)]
                Proj = cmat_mul(Proj, Pop)
        return gramschmidt_cols([[Proj[i][j] for i in range(d)] for j in range(d)], d), Et

    # 1. Spinor & internal-charge universality at mu=0.4, th0=0.25, k0=0.0 (and k0=0.25)
    mu_ref, th0_ref = 0.4, 0.25
    sector_rows = []
    G0, M16, Gdw16, P16 = sec["G0"], sec["M_mass"], sec["G_dwell"], sec["P_par"]
    PF16_c = [[complex(sec["PF16"][i][j]) for j in range(16)] for i in range(16)]
    C3_16_c = [[complex(sec["C3_16"][i][j]) for j in range(16)] for i in range(16)]

    # Test ALL 16 orthogonal eigenstates (+lp, -lp, +lm, -lm) and 4 internal charges (Q1_16_c, Q2_16_c)
    for k0 in (0.0, 0.25):
        vp_p, Et16 = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, k0, mu_ref, th0_ref, +1, None, +1)
        vp_m, _ = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, k0, mu_ref, th0_ref, +1, None, -1)
        vm_p, _ = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, k0, mu_ref, th0_ref, -1, None, +1)
        vm_m, _ = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, k0, mu_ref, th0_ref, -1, None, -1)
        assert len(vp_p) == 4 and len(vp_m) == 4 and len(vm_p) == 4 and len(vm_m) == 4
        srcs_p = [measure_src_Wsingle(16, G0, M16, Gdw16, P16, v, k0, mu_ref, th0_ref) / Et16 for v in vp_p + vp_m]
        srcs_m = [measure_src_Wsingle(16, G0, M16, Gdw16, P16, v, k0, mu_ref, th0_ref) / (-Et16) for v in vm_p + vm_m]
        q_16 = []
        for s1 in (+1, -1):
            vs, _ = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, k0, mu_ref, th0_ref, +1, [(sec["Q1_16_c"], s1)], +1)
            assert len(vs) == 2
            for v in vs:
                q_16.append(measure_src_Wsingle(16, G0, M16, Gdw16, P16, v, k0, mu_ref, th0_ref) / Et16)
        spr = rel_spread(srcs_p + srcs_m + q_16)
        sector_rows.append({"sector": "16D_complex (all 16 eigenstates + 4 internal Q)", "k0": k0, "count": len(srcs_p) + len(srcs_m), "mean_ratio": sum(srcs_p) / len(srcs_p), "rel_spread": spr})
        print(f"  [16D complex k0={k0:.2f}] all 16 eigenstates ratio={srcs_p[0]:.8f} (tan(E)/E={math.tan(Et16)/Et16:.8f}), spread={spr:.2e}")

    # 16D 3+5 PF16=+1 vs PF16=-1 at k0=0.0
    cl3_0, M35, Gdw35, P35 = sec["cl3_3p5"][0], sec["M_3p5"], sec["G_dwell_3p5"], sec["P_3p5"]
    vp_35p, Et35 = wsingle_eigenspaces(16, cl3_0, M35, Gdw35, P35, 0.0, mu_ref, th0_ref, +1, [(PF16_c, +1)])
    vp_35m, _ = wsingle_eigenspaces(16, cl3_0, M35, Gdw35, P35, 0.0, mu_ref, th0_ref, +1, [(PF16_c, -1)])
    s_35 = [measure_src_Wsingle(16, cl3_0, M35, Gdw35, P35, v, 0.0, mu_ref, th0_ref) / Et35 for v in vp_35p + vp_35m]
    sector_rows.append({"sector": "16D_3plus5 (PF16=+1 and PF16=-1)", "k0": 0.0, "count": len(s_35), "mean_ratio": sum(s_35) / len(s_35), "rel_spread": rel_spread(s_35)})
    print(f"  [16D 3+5 PF16=+-1 k0=0.0] count={len(s_35)}, ratio={s_35[0]:.8f}, spread={rel_spread(s_35):.2e}")

    # 16D 100% REAL: real spinors give Im <phi | G_dwell_real | phi> == 0 identically; check exact 0!
    M_r, Gdw_r = sec["M_real"], sec["G_dwell_real"]
    pDr, sDr = make_perm_op(Gdw_r)
    max_real_src = 0.0
    for j in range(16):
        v = [1.0 if r == j else 0.0 for r in range(16)]
        cm, sm = math.cos(mu_ref), math.sin(mu_ref)
        pMr, sMr = make_perm_op(M_r)
        phi = [cm * v[r] + sm * sMr[r] * v[pMr[r]] for r in range(16)]
        ov_im = sum((complex(phi[r]).conjugate() * (sDr[r] * phi[pDr[r]])).imag for r in range(16))
        max_real_src = max(max_real_src, abs(ov_im))
    # Also check complexified +E eigenstates of real U_0, P_real, D(th0)
    U0_r_c = [[complex(math.cos(mu_ref) if i == j else 0.0) + math.sin(mu_ref) * M_r[i][j] for j in range(16)] for i in range(16)]
    Dp_r_c = [[complex(math.cos(th0_ref) if i == j else 0.0) + math.sin(th0_ref) * Gdw_r[i][j] for j in range(16)] for i in range(16)]
    P_r_c = [[complex(sec["P_real"][i][j]) for j in range(16)] for i in range(16)]
    W1_r = cmat_mul(P_r_c, cmat_mul(Dp_r_c, U0_r_c))
    Et_r = math.asin(math.cos(th0_ref) * math.sin(mu_ref))
    lp_r = cmath.exp(-1j * Et_r)
    A1r = [[W1_r[i][j] + (lp_r if i == j else 0j) for j in range(16)] for i in range(16)]
    A2r = [[W1_r[i][j] - (lp_r.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    A3r = [[W1_r[i][j] + (lp_r.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    Proj_r = cmat_mul(A1r, cmat_mul(A2r, A3r))
    vp_r = gramschmidt_cols([[Proj_r[i][j] for i in range(16)] for j in range(16)], 16)
    s_rc = []
    for v in vp_r:
        phi = [sum(U0_r_c[i][j] * v[j] for j in range(16)) for i in range(16)]
        ov_im = sum((phi[r].conjugate() * (sDr[r] * phi[pDr[r]])).imag for r in range(16))
        s_rc.append((math.cos(th0_ref) / math.sin(th0_ref)) * ov_im / Et_r)
    sector_rows.append({"sector": "16D_REAL_complexified_+E", "k0": 0.0, "count": len(s_rc), "mean_ratio": sum(s_rc) / len(s_rc), "rel_spread": rel_spread(s_rc), "strictly_real_vec_max_src": max_real_src})
    print(f"  [16D REAL] strictly real vectors max |src|={max_real_src:.2e}; complexified +E ratio={s_rc[0]:.8f}, spread={rel_spread(s_rc):.2e}")

    # 32D E_{10}: +E, -E, PF32=+1/-1, Z32, internal Cl_even(5)
    G0_32, M32, Gdw32, P32 = sec["gammas32"][0], sec["M32"], sec["G_dwell32"], sec["P32"]
    PF32_c = [[complex(sec["PF32"][i][j]) for j in range(32)] for i in range(32)]
    for k0 in (0.0, 0.25):
        vp32p, Et32 = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, +1, None, +1)
        vp32m, _ = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, +1, None, -1)
        vm32p, _ = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, -1, None, +1)
        vm32m, _ = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, -1, None, -1)
        assert len(vp32p) == 8 and len(vp32m) == 8 and len(vm32p) == 8 and len(vm32m) == 8
        s32_p = [measure_src_Wsingle(32, G0_32, M32, Gdw32, P32, v, k0, mu_ref, th0_ref) / Et32 for v in vp32p + vp32m]
        s32_m = [measure_src_Wsingle(32, G0_32, M32, Gdw32, P32, v, k0, mu_ref, th0_ref) / (-Et32) for v in vm32p + vm32m]
        q32 = []
        for s1 in (+1, -1):
            for s2 in (+1, -1):
                extra_ops = [(sec["Q1_32_c"], s1), (sec["Q2_32_c"], s2)]
                if k0 == 0.0:
                    for spf in (+1, -1):
                        vs, _ = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, +1, extra_ops + [(PF32_c, spf)], spf)
                        assert len(vs) >= 1
                        for v in vs:
                            q32.append(measure_src_Wsingle(32, G0_32, M32, Gdw32, P32, v, k0, mu_ref, th0_ref) / Et32)
                else:
                    vs, _ = wsingle_eigenspaces(32, G0_32, M32, Gdw32, P32, k0, mu_ref, th0_ref, +1, extra_ops, +1)
                    assert len(vs) == 2
                    for v in vs:
                        q32.append(measure_src_Wsingle(32, G0_32, M32, Gdw32, P32, v, k0, mu_ref, th0_ref) / Et32)
        spr32 = rel_spread(s32_p + s32_m + q32)
        sector_rows.append({"sector": "32D_E10 (all 32 eigenstates, PF32, Cleven5)", "k0": k0, "count": len(s32_p) + len(s32_m), "mean_ratio": sum(s32_p) / len(s32_p), "rel_spread": spr32})
        print(f"  [32D E_10 k0={k0:.2f}] all 32 eigenstates ratio={s32_p[0]:.8f}, spread={spr32:.2e}")

    # 2. Mass sweep mu in {0.05..1.2} at th0=0.25 and th0=1e-4 (th0->0 limit)
    mus = [0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.2]
    mass_sweeps = {}
    for th0_lbl, th0_val in [("th0_1e4", 1e-4), ("th0_025", 0.25)]:
        rows_m = []
        for mu in mus:
            vp, Et = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, 0.0, mu, th0_val, +1)
            src = measure_src_Wsingle(16, G0, M16, Gdw16, P16, vp[0], 0.0, mu, th0_val)
            ratio = src / Et
            tan_e_over_e = math.tan(Et) / Et
            tan_mu_over_mu = math.tan(mu) / mu
            rows_m.append({
                "mu": mu,
                "E_rest": Et,
                "src": src,
                "src_over_E_rest": ratio,
                "tan_E_over_E": tan_e_over_e,
                "algebraic_err": abs(ratio - tan_e_over_e),
                "tan_mu_over_mu": tan_mu_over_mu,
                "departure_from_1": ratio - 1.0,
            })
            print(f"  [18b {th0_lbl} mu={mu:4.2f}] src/E_rest={ratio:.6f}, tan(E)/E={tan_e_over_e:.6f}, err={abs(ratio-tan_e_over_e):.2e}, tan(mu)/mu={tan_mu_over_mu:.6f}")
        mass_sweeps[th0_lbl] = rows_m

    # Also check moving k0=0.25 across mu at th0=0.25
    moving_active = []
    for mu in mus:
        vp, Ek = wsingle_eigenspaces(16, G0, M16, Gdw16, P16, 0.25, mu, 0.25, +1)
        src = measure_src_Wsingle(16, G0, M16, Gdw16, P16, vp[0], 0.25, mu, 0.25)
        moving_active.append({"mu": mu, "E_k": Ek, "src": src, "src_over_Ek": src / Ek, "tan_Ek_over_Ek": math.tan(Ek) / Ek})

    return {
        "timing_s": round(time.time() - t0, 3),
        "sector_universality": sector_rows,
        "mass_sweeps": mass_sweeps,
        "moving_k0_025": moving_active,
    }


# ---------------------------------------------------------------------------
# PART 18c: Vacuum Tidal Geodesic Deviation Tensor (shape, not a result)
# ---------------------------------------------------------------------------
def run_part_18c(sec):
    print("\n=== PART (18c): Vacuum Tidal Geodesic Deviation Tensor (3D A_3 vs 8D Q(E_8) vs Ball vs Trial #7) ===")
    t0 = time.time()

    # 1. Build 3D A_3 local Householder stub Green fields (L=48, T_stat=36, avg last 12, k=0.25)
    L3 = 48
    N3, z3, nbrs3, opp3, roots3, sites3 = build_crystal_graph("A3", L3)
    idx_map3 = {s: i for i, s in enumerate(sites3)}
    src_vac3 = [0.0] * N3
    src_ball3 = [0.0] * N3
    for idx, (cx, cy, cz) in enumerate(sites3):
        sx = cx - (L3 if cx > L3 // 2 else 0)
        sy = cy - (L3 if cy > L3 // 2 else 0)
        sz = cz - (L3 if cz > L3 // 2 else 0)
        r2 = sx * sx + sy * sy + sz * sz
        if r2 <= 8:
            src_vac3[idx] = math.exp(-r2 / (2.0 * 0.8 * 0.8))
        if r2 <= 64:
            src_ball3[idx] = 1.0
    sv = sum(src_vac3)
    src_vac3 = [v / sv for v in src_vac3]
    sb = sum(src_ball3)
    src_ball3 = [v / sb for v in src_ball3]

    def run_a3_stub(src, T_stat=36, n_avg=12, k_g=0.25):
        omk = 1.0 - k_g
        inv12 = 1.0 / 12.0
        b = [[0.0] * 12 for _ in range(N3)]
        h = [0.0] * N3
        U = [0.0] * N3
        U_avg = [0.0] * N3
        for t in range(T_stat):
            nb = [[0.0] * 12 for _ in range(N3)]
            nh = [0.0] * N3
            for x in range(N3):
                rx = omk * (sum(b[x]) * inv12) + k_g * h[x]
                U[x] += rx
                two_r = 2.0 * rx
                nx_row = nbrs3[x]
                bx = b[x]
                for e in range(12):
                    nb[nx_row[e]][opp3[e]] = two_r - bx[e]
                nh[x] = two_r - h[x] + src[x]
            b, h = nb, nh
            if t >= T_stat - n_avg:
                for x in range(N3):
                    U_avg[x] += U[x] / n_avg
        return U_avg

    U3_vac_raw = run_a3_stub(src_vac3)
    U3_ball_raw = run_a3_stub(src_ball3)

    # Check raw local stub Hessians at R=10 (vac) and (0,0,0) (ball)
    def hess_a3(U_arr, rx, ry, rz):
        uxx = (U_arr[idx_map3[((rx + 2) % L3, ry % L3, rz % L3)]] - 2.0 * U_arr[idx_map3[(rx % L3, ry % L3, rz % L3)]] + U_arr[idx_map3[((rx - 2) % L3, ry % L3, rz % L3)]]) / 4.0
        uyy = (U_arr[idx_map3[(rx % L3, (ry + 2) % L3, rz % L3)]] - 2.0 * U_arr[idx_map3[(rx % L3, ry % L3, rz % L3)]] + U_arr[idx_map3[(rx % L3, (ry - 2) % L3, rz % L3)]]) / 4.0
        uzz = (U_arr[idx_map3[(rx % L3, ry % L3, (rz + 2) % L3)]] - 2.0 * U_arr[idx_map3[(rx % L3, ry % L3, rz % L3)]] + U_arr[idx_map3[(rx % L3, ry % L3, (rz - 2) % L3)]]) / 4.0
        return uxx, uyy, uzz

    h3_vac10 = hess_a3(U3_vac_raw, 10, 0, 0)
    h3_ball0 = hess_a3(U3_ball_raw, 0, 0, 0)
    print(f"  [A3 L={L3} stub Hess R=10 vac] uxx={h3_vac10[0]:+.4e}, uyy={h3_vac10[1]:+.4e}, uzz={h3_vac10[2]:+.4e}, ratio={h3_vac10[0]/h3_vac10[1]:.4f}")
    print(f"  [A3 L={L3} stub Hess (0,0,0) ball] uxx={h3_ball0[0]:+.4e}, uyy={h3_ball0[1]:+.4e}, uzz={h3_ball0[2]:+.4e}, Tr={sum(h3_ball0):+.4e}")

    # 2. Build 8D Q(E_8) 240-root causal Householder stub field eval_g8(r)
    nq = 800
    dq = 8.0 / nq
    qs = [(i + 0.5) * dq for i in range(nq)]
    U_q_8 = []
    for q in qs:
        rq = math.sqrt(2.0) * q
        gam_rad = 48.0 * bessel_j_list(3, rq)[3] / (rq ** 3)
        u_prev = u_cur = acc = 0.0
        for t in range(1, 101):
            u_nxt = 2.0 * (0.90 * gam_rad + 0.10) * u_cur - u_prev + 0.10
            u_prev, u_cur = u_cur, u_nxt
            if t > 70:
                acc += u_cur
        U_q_8.append((acc / 30.0) * math.exp(-0.5 * (q / 1.1) ** 2))

    def eval_g8(r):
        r = max(r, 0.5)
        s = 0.0
        for q, u in zip(qs, U_q_8):
            qr = q * r
            s += (q ** 7) * (bessel_j_list(3, qr)[3] / (qr ** 3)) * u * dq
        return s

    # 3. Full 3D A_3 FCC 16D 3+5 DwellFlip wavepacket tidal test (dP in W_single) on local stub U3_vac, U3_ball, and g/r
    cl3, M35, G35, P35 = sec["cl3_3p5"], sec["M_3p5"], sec["G_dwell_3p5"], sec["P_3p5"]
    pcl3 = [make_perm_op(c)[0] for c in cl3]
    scl3 = [make_perm_op(c)[1] for c in cl3]
    pM35, sM35 = make_perm_op(M35)
    pD35, sD35 = make_perm_op(G35)
    pP35, sP35 = make_perm_op(P35)
    a3_pos = [r for r in roots3 if r[0] > 0 or (r[0] == 0 and (r[1] > 0 or (r[1] == 0 and r[2] > 0)))]
    root_pairs = [[(k, r[k]) for k in range(3) if r[k] != 0] for r in a3_pos]

    mu3 = 1.105775
    th0_3 = 0.25
    c0_3, s0_3 = math.cos(th0_3), math.sin(th0_3)
    U0m3 = [[complex((math.cos(mu3) if i == j else 0.0), -math.sin(mu3) * M35[i][j]) for j in range(16)] for i in range(16)]
    Dp3 = [[complex((c0_3 if i == j else 0.0) + s0_3 * G35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Pm3 = [[complex(P35[i][j], 0.0) for j in range(16)] for i in range(16)]
    Wf3 = cmat_mul(U0m3, cmat_mul(Pm3, Dp3))
    Et3 = math.asin(c0_3 * math.sin(mu3))
    lp3 = cmath.exp(-1j * Et3)
    A1_3 = [[Wf3[i][j] + (lp3 if i == j else 0j) for j in range(16)] for i in range(16)]
    A2_3 = [[Wf3[i][j] - (lp3.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    A3_3 = [[Wf3[i][j] + (lp3.conjugate() if i == j else 0j) for j in range(16)] for i in range(16)]
    Proj3 = cmat_mul(A1_3, cmat_mul(A2_3, A3_3))
    sp3 = [Proj3[i][0] for i in range(16)]
    sp3 = [z / math.sqrt(sum(abs(w) ** 2 for w in sp3)) for z in sp3]
    cm2_3, sm2_3 = math.cos(0.5 * mu3), math.sin(0.5 * mu3)

    def run_3d_a3_dP(U_fn, x_init, y_init, z_init, sig_p=1.2, box_r=8):
        xc0, yc0, zc0 = int(round(x_init)), int(round(y_init)), int(round(z_init))
        sites = []
        s_idx = {}
        for ix in range(-box_r, box_r + 1):
            for iy in range(-box_r, box_r + 1):
                for iz in range(-box_r, box_r + 1):
                    if (ix + iy + iz) % 2 == 0:
                        s_idx[(ix, iy, iz)] = len(sites)
                        sites.append((xc0 + ix, yc0 + iy, zc0 + iz))
        N = len(sites)
        pos_n = [[s_idx.get((gx - xc0 + r[0], gy - yc0 + r[1], gz - zc0 + r[2]), idx) for idx, (gx, gy, gz) in enumerate(sites)] for r in a3_pos]
        neg_n = [[s_idx.get((gx - xc0 - r[0], gy - yc0 - r[1], gz - zc0 - r[2]), idx) for idx, (gx, gy, gz) in enumerate(sites)] for r in a3_pos]
        px_p = [s_idx.get((gx - xc0 + 2, gy - yc0, gz - zc0), idx) for idx, (gx, gy, gz) in enumerate(sites)]
        px_m = [s_idx.get((gx - xc0 - 2, gy - yc0, gz - zc0), idx) for idx, (gx, gy, gz) in enumerate(sites)]
        py_p = [s_idx.get((gx - xc0, gy - yc0 + 2, gz - zc0), idx) for idx, (gx, gy, gz) in enumerate(sites)]
        py_m = [s_idx.get((gx - xc0, gy - yc0 - 2, gz - zc0), idx) for idx, (gx, gy, gz) in enumerate(sites)]
        pz_p = [s_idx.get((gx - xc0, gy - yc0, gz - zc0 + 2), idx) for idx, (gx, gy, gz) in enumerate(sites)]
        pz_m = [s_idx.get((gx - xc0, gy - yc0, gz - zc0 - 2), idx) for idx, (gx, gy, gz) in enumerate(sites)]

        def run(uw):
            th_arr = [math.acos(max(0.05, min(0.99999, c0_3 * (1.0 - (U_fn(gx, gy, gz) if uw else 0.0))))) for (gx, gy, gz) in sites]
            rb = [[0.0] * 16 for _ in range(N)]
            ib = [[0.0] * 16 for _ in range(N)]
            n2 = 0.0
            for idx, (gx, gy, gz) in enumerate(sites):
                dx, dy, dz = gx - x_init, gy - y_init, gz - z_init
                r2 = dx * dx + dy * dy + dz * dz
                if r2 > (4.5 * sig_p) ** 2:
                    continue
                env = math.exp(-r2 / (4.0 * sig_p * sig_p))
                rb[idx] = [env * z.real for z in sp3]
                ib[idx] = [env * z.imag for z in sp3]
                n2 += env * env
            invn = 1.0 / math.sqrt(n2)
            for idx in range(N):
                if any(rb[idx]) or any(ib[idx]):
                    rb[idx] = [v * invn for v in rb[idx]]
                    ib[idx] = [v * invn for v in ib[idx]]

            def Fh(ra, ia):
                for x in range(N):
                    rx, ix = ra[x], ia[x]
                    if not any(rx) and not any(ix):
                        continue
                    ra[x] = [cm2_3 * rx[q] + sm2_3 * sM35[q] * ix[pM35[q]] for q in range(16)]
                    ia[x] = [cm2_3 * ix[q] - sm2_3 * sM35[q] * rx[pM35[q]] for q in range(16)]

            def Sr(ra, ia, a):
                (k1, sg1), (k2, sg2) = root_pairs[a]
                p1, sc1 = pcl3[k1], scl3[k1]
                p2, sc2 = pcl3[k2], scl3[k2]
                pn, nn = pos_n[a], neg_n[a]
                f1, f2 = sg1 * INV_SQRT2, sg2 * INV_SQRT2
                nrb = [[0.0] * 16 for _ in range(N)]
                nib = [[0.0] * 16 for _ in range(N)]
                for x in range(N):
                    rx, ix = ra[x], ia[x]
                    if not any(rx) and not any(ix):
                        continue
                    nrp, nip = nrb[pn[x]], nib[pn[x]]
                    nrm, nim = nrb[nn[x]], nib[nn[x]]
                    for q in range(16):
                        hr = f1 * sc1[q] * rx[p1[q]] + f2 * sc2[q] * rx[p2[q]]
                        hi = f1 * sc1[q] * ix[p1[q]] + f2 * sc2[q] * ix[p2[q]]
                        nrp[q] += 0.5 * (rx[q] + hr)
                        nip[q] += 0.5 * (ix[q] + hi)
                        nrm[q] += 0.5 * (rx[q] - hr)
                        nim[q] += 0.5 * (ix[q] - hi)
                return nrb, nib

            for x in range(N):
                rx, ix = rb[x], ib[x]
                if not any(rx) and not any(ix):
                    continue
                ct, st = math.cos(th_arr[x]), math.sin(th_arr[x])
                nr = [ct * rx[q] + st * sD35[q] * rx[pD35[q]] for q in range(16)]
                ni = [ct * ix[q] + st * sD35[q] * ix[pD35[q]] for q in range(16)]
                rb[x] = [sP35[q] * nr[pP35[q]] for q in range(16)]
                ib[x] = [sP35[q] * ni[pP35[q]] for q in range(16)]
            Fh(rb, ib)
            for a in range(6):
                rb, ib = Sr(rb, ib, a)
            Fh(rb, ib)

            px = py = pz = 0.0
            for x in range(N):
                rx, ix = rb[x], ib[x]
                if not any(rx) and not any(ix):
                    continue
                xp, xm = px_p[x], px_m[x]
                yp, ym = py_p[x], py_m[x]
                zp, zm = pz_p[x], pz_m[x]
                px += 0.25 * sum(rx[q] * (ib[xp][q] - ib[xm][q]) - ix[q] * (rb[xp][q] - rb[xm][q]) for q in range(16))
                py += 0.25 * sum(rx[q] * (ib[yp][q] - ib[ym][q]) - ix[q] * (rb[yp][q] - rb[ym][q]) for q in range(16))
                pz += 0.25 * sum(rx[q] * (ib[zp][q] - ib[zm][q]) - ix[q] * (rb[zp][q] - rb[zm][q]) for q in range(16))
            return px, py, pz

        pxw, pyw, pzw = run(True)
        pxf, pyf, pzf = run(False)
        return pxw - pxf, pyw - pyf, pzw - pzf

    # Scale A_3 local stub vacuum and ball fields to U ~ 0.02
    sc3_vac = 0.02 / U3_vac_raw[idx_map3[(10, 0, 0)]]
    U3_vac_fn = lambda gx, gy, gz: sc3_vac * U3_vac_raw[idx_map3[(gx % L3, gy % L3, gz % L3)]]
    px_i_s, _, _ = run_3d_a3_dP(U3_vac_fn, 8, 0, 0)
    px_o_s, _, _ = run_3d_a3_dP(U3_vac_fn, 12, 0, 0)
    _, py_t_s, _ = run_3d_a3_dP(U3_vac_fn, 10, 2, 0)
    _, _, pz_t_s = run_3d_a3_dP(U3_vac_fn, 10, 0, 2)
    pl_3s = (-px_i_s) - (-px_o_s)
    pt_3sy = 2.0 * py_t_s
    pt_3sz = 2.0 * pz_t_s
    tr_3s = pl_3s + pt_3sy + pt_3sz
    res_3d_stub = {
        "R": 10,
        "dr": 4,
        "dy": 4,
        "dP_long": pl_3s,
        "dP_trans_y": pt_3sy,
        "dP_trans_z": pt_3sz,
        "ratio_long_over_trans": pl_3s / pt_3sy,
        "trace": tr_3s,
        "trace_over_long": tr_3s / pl_3s,
    }
    print(f"  [3D A3 FCC local stub R=10] dP_long={pl_3s:+.5e}, dP_trans_y={pt_3sy:+.5e}, dP_trans_z={pt_3sz:+.5e}, ratio={pl_3s/pt_3sy:.4f}, Tr/long={tr_3s/pl_3s:+.4f}")

    # 3D A_3 FCC on g/r at R=14 (dr=dy=4)
    U3_gr_fn = lambda gx, gy, gz: 0.30 / math.sqrt(gx * gx + gy * gy + gz * gz + 0.1)
    px_i_g, _, _ = run_3d_a3_dP(U3_gr_fn, 12, 0, 0)
    px_o_g, _, _ = run_3d_a3_dP(U3_gr_fn, 16, 0, 0)
    _, py_t_g, _ = run_3d_a3_dP(U3_gr_fn, 14, 2, 0)
    _, _, pz_t_g = run_3d_a3_dP(U3_gr_fn, 14, 0, 2)
    pl_3g = (-px_i_g) - (-px_o_g)
    pt_3gy = 2.0 * py_t_g
    pt_3gz = 2.0 * pz_t_g
    res_3d_gr = {
        "R": 14,
        "dr": 4,
        "dy": 4,
        "dP_long": pl_3g,
        "dP_trans_y": pt_3gy,
        "dP_trans_z": pt_3gz,
        "ratio_long_over_trans": pl_3g / pt_3gy,
        "trace": pl_3g + pt_3gy + pt_3gz,
        "trace_over_long": (pl_3g + pt_3gy + pt_3gz) / pl_3g,
    }
    print(f"  [3D A3 FCC g/r R=14] dP_long={pl_3g:+.5e}, dP_trans_y={pt_3gy:+.5e}, ratio={pl_3g/pt_3gy:.4f}, Tr/long={(pl_3g+pt_3gy+pt_3gz)/pl_3g:+.4f}")

    # 3D A_3 FCC uniform ball interior (local stub U3_ball_raw centered at (0,0,0), pair at (+-2,0,0), (0,+-2,0), (0,0,+-2))
    sc3_ball = 0.05 / U3_ball_raw[idx_map3[(0, 0, 0)]]
    U3_ball_fn = lambda gx, gy, gz: sc3_ball * U3_ball_raw[idx_map3[(gx % L3, gy % L3, gz % L3)]]
    px_bp, _, _ = run_3d_a3_dP(U3_ball_fn, 2, 0, 0)
    _, py_bp, _ = run_3d_a3_dP(U3_ball_fn, 0, 2, 0)
    _, _, pz_bp = run_3d_a3_dP(U3_ball_fn, 0, 0, 2)
    pl_3b, pty_3b, ptz_3b = 2.0 * px_bp, 2.0 * py_bp, 2.0 * pz_bp
    res_3d_ball = {
        "center": [0, 0, 0],
        "dr": 4,
        "dP_long": pl_3b,
        "dP_trans_y": pty_3b,
        "dP_trans_z": ptz_3b,
        "ratio_long_over_trans": pl_3b / pty_3b,
        "trace": pl_3b + pty_3b + ptz_3b,
    }
    print(f"  [3D A3 FCC stub BALL (0,0,0)] dP_long={pl_3b:+.5e}, dP_trans={pty_3b:+.5e}, ratio={pl_3b/pty_3b:+.4f}, Tr={pl_3b+pty_3b+ptz_3b:+.5e}")

    # 4. 2D W_split position-acceleration tidal tests in 16D (3D g/r & stub slice & ball) and 32D (8D g/r^6 & ball)
    def run_2d_wsplit_tidal(d, G0m, G1m, Mm, Gdwm, U_fn, x_init, y_init, mu=0.7, sig_p=1.5, T=8, box_r=22):
        xc0, yc0 = int(round(x_init)), int(round(y_init))
        L = 2 * box_r + 1
        pG0, sG0 = make_perm_op(G0m)
        pG1, sG1 = make_perm_op(G1m)
        pM, sM = make_perm_op(Mm)
        pD, sD = make_perm_op(Gdwm)
        cm2, sm2 = math.cos(0.5 * mu), math.sin(0.5 * mu)
        th_box = [[math.acos(max(0.05, min(1.0, 1.0 - U_fn(xc0 - box_r + ix, yc0 - box_r + iy)))) for iy in range(L)] for ix in range(L)]
        ct_box = [[math.cos(t) for t in row] for row in th_box]
        st_box = [[math.sin(t) for t in row] for row in th_box]
        msM2 = [-1j * sm2 * sM[r] for r in range(d)]
        r_rng2 = tuple(range(d))
        sp = make_Wsplit_eigenspaces(d, G0m, Mm, Gdwm, 0.0, mu, th_box[box_r][box_r], +1, None)[0]
        psi = [[[0j] * d for _ in range(L)] for _ in range(L)]
        n2 = 0.0
        for ix in range(L):
            dx = (xc0 - box_r + ix) - x_init
            for iy in range(L):
                dy_v = (yc0 - box_r + iy) - y_init
                if dx * dx + dy_v * dy_v > (5.0 * sig_p) ** 2:
                    continue
                env = math.exp(-(dx * dx + dy_v * dy_v) / (4.0 * sig_p * sig_p))
                psi[ix][iy] = [env * z for z in sp]
                n2 += env * env
        invn = 1.0 / math.sqrt(n2)
        for ix in range(L):
            for iy in range(L):
                if any(psi[ix][iy]):
                    psi[ix][iy] = [z * invn for z in psi[ix][iy]]

        def apply_U0(p):
            out = [[[0j] * d for _ in range(L)] for _ in range(L)]
            for ix in range(L):
                for iy in range(L):
                    v = p[ix][iy]
                    if any(v):
                        out[ix][iy] = [cm2 * v[r] + msM2[r] * v[pM[r]] for r in r_rng2]
            o2 = [[[0j] * d for _ in range(L)] for _ in range(L)]
            for ix in range(1, L - 1):
                for iy in range(L):
                    v = out[ix][iy]
                    if not any(v):
                        continue
                    op, om = o2[ix + 1][iy], o2[ix - 1][iy]
                    for r in r_rng2:
                        gv = sG0[r] * v[pG0[r]]
                        op[r] += 0.5 * (v[r] + gv)
                        om[r] += 0.5 * (v[r] - gv)
            o3 = [[[0j] * d for _ in range(L)] for _ in range(L)]
            for ix in range(L):
                for iy in range(1, L - 1):
                    v = o2[ix][iy]
                    if not any(v):
                        continue
                    op, om = o3[ix][iy + 1], o3[ix][iy - 1]
                    for r in r_rng2:
                        gv = sG1[r] * v[pG1[r]]
                        op[r] += 0.5 * (v[r] + gv)
                        om[r] += 0.5 * (v[r] - gv)
            for ix in range(L):
                for iy in range(L):
                    v = o3[ix][iy]
                    if any(v):
                        o3[ix][iy] = [cm2 * v[r] + msM2[r] * v[pM[r]] for r in r_rng2]
            return o3

        def apply_D(p, sgn):
            out = [[[0j] * d for _ in range(L)] for _ in range(L)]
            for ix in range(L):
                ct_r, st_r, p_r, out_r = ct_box[ix], st_box[ix], p[ix], out[ix]
                for iy in range(L):
                    v = p_r[iy]
                    if any(v):
                        ct = ct_r[iy]
                        st = sgn * st_r[iy]
                        out_r[iy] = [ct * v[r] + st * sD[r] * v[pD[r]] for r in r_rng2]
            return out

        mxs, mys = [], []
        for t in range(T + 1):
            tot = sx_s = sy_s = 0.0
            for ix in range(L):
                gx = xc0 - box_r + ix
                for iy in range(L):
                    gy = yc0 - box_r + iy
                    p_val = sum(abs(z) ** 2 for z in psi[ix][iy])
                    if p_val > 0.0:
                        tot += p_val
                        sx_s += gx * p_val
                        sy_s += gy * p_val
            mxs.append(sx_s / tot)
            mys.append(sy_s / tot)
            if t < T:
                psi = apply_U0(psi)
                psi = apply_D(psi, +1.0)
                psi = apply_U0(psi)
                psi = apply_D(psi, -1.0)
        ax, r2x = fit_quadratic_accel(list(range(1, T + 1)), [x - x_init for x in mxs[1:]])
        ay, r2y = fit_quadratic_accel(list(range(1, T + 1)), [y - y_init for y in mys[1:]])
        return ax, ay, r2x, r2y

    G0_16, G1_16, M16, Gdw16 = sec["G0"], sec["G1"], sec["M_mass"], sec["G_dwell"]
    G0_32, G1_32, M32, Gdw32, P32 = sec["gammas32"][0], sec["gammas32"][1], sec["M32"], sec["G_dwell32"], sec["P32"]

    # 16D 2D slice W_split on 3D 1/r at R=14 and R=18, plus uniform ball
    rows_2d_3d = []
    for R, g3, dr in [(14.0, 0.25, 2.0), (18.0, 0.40, 2.0)]:
        U_3 = lambda x, y, g=g3: g / math.sqrt(x * x + y * y + 0.1)
        axi, _, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_3, R - dr / 2, 0.0, mu=0.6, sig_p=1.5, T=6, box_r=15)
        axo, _, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_3, R + dr / 2, 0.0, mu=0.6, sig_p=1.5, T=6, box_r=15)
        _, ayt, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_3, R, dr / 2, mu=0.6, sig_p=1.5, T=6, box_r=15)
        al = (-axi) - (-axo)
        at = 2.0 * ayt
        rows_2d_3d.append({"R": R, "a_long": al, "a_trans": at, "ratio": al / at, "trace_over_long": (al + 2.0 * at) / al})
        print(f"  [2D 16D 3D-1/r W_split R={R:.0f}] a_long={al:+.5e}, a_trans={at:+.5e}, ratio={al/at:.4f}, Tr/long={(al+2*at)/al:+.4f}")

    # Uniform ball in 2D 16D
    U_ball16 = lambda x, y: max(0.0, 0.05 - 5e-5 * (x * x + y * y))
    axbi, _, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_ball16, 5.0, 0.0, mu=0.6, sig_p=1.5, T=6, box_r=15)
    axbo, _, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_ball16, 7.0, 0.0, mu=0.6, sig_p=1.5, T=6, box_r=15)
    _, aybt, _, _ = run_2d_wsplit_tidal(16, G0_16, G1_16, M16, Gdw16, U_ball16, 6.0, 1.0, mu=0.6, sig_p=1.5, T=6, box_r=15)
    alb, atb = (-axbi) - (-axbo), 2.0 * aybt
    res_2d_ball16 = {"a_long": alb, "a_trans": atb, "ratio": alb / atb, "trace": alb + 2.0 * atb}
    print(f"  [2D 16D uniform BALL] a_long={alb:+.5e}, a_trans={atb:+.5e}, ratio={alb/atb:+.4f}, Tr={alb+2*atb:+.5e}")

    # 5. 8D Q(E_8) 240-root causal stub + 32D E_{10} dP tidal test at R=6, 7, 8
    pG0_32, sG0_32 = make_perm_op(G0_32)
    pG1_32, sG1_32 = make_perm_op(G1_32)
    pM_32, sM_32 = make_perm_op(M32)
    pD_32, sD_32 = make_perm_op(Gdw32)
    pP_32, sP_32 = make_perm_op(P32)
    mu8, th0_8 = 0.8, 0.25
    c0_8, s0_8 = math.cos(th0_8), math.sin(th0_8)
    U0m8 = cmat(32, math.cos(mu8), -1j * math.sin(mu8), M32)
    Dp8 = cmat(32, c0_8, s0_8, Gdw32)
    Pm8 = [[complex(P32[i][j]) for j in range(32)] for i in range(32)]
    Wf8 = cmat_mul(U0m8, cmat_mul(Pm8, Dp8))
    Et8 = math.asin(c0_8 * math.sin(mu8))
    lp8 = cmath.exp(-1j * Et8)
    A1_8 = [[Wf8[i][j] + (lp8 if i == j else 0j) for j in range(32)] for i in range(32)]
    A2_8 = [[Wf8[i][j] - (lp8.conjugate() if i == j else 0j) for j in range(32)] for i in range(32)]
    A3_8 = [[Wf8[i][j] + (lp8.conjugate() if i == j else 0j) for j in range(32)] for i in range(32)]
    Proj8 = cmat_mul(A1_8, cmat_mul(A2_8, A3_8))
    sp8 = [Proj8[i][0] for i in range(32)]
    sp8 = [z / math.sqrt(sum(abs(w) ** 2 for w in sp8)) for z in sp8]
    cm2_8, sm2_8 = math.cos(0.5 * mu8), math.sin(0.5 * mu8)

    def run_8d_dP(U_r_fn, x_init, y_init, sig_p=0.9):
        xc0, yc0 = int(round(x_init)), int(round(y_init))
        box_r = 6
        L = 2 * box_r + 1

        def run(uw):
            th_box = [
                [math.acos(max(0.05, min(0.99999, c0_8 * (1.0 - (U_r_fn(xc0 - box_r + ix, yc0 - box_r + iy) if uw else 0.0))))) for iy in range(L)]
                for ix in range(L)
            ]
            psi = [[[0j] * 32 for _ in range(L)] for _ in range(L)]
            n2 = 0.0
            for ix in range(L):
                dx = (xc0 - box_r + ix) - x_init
                for iy in range(L):
                    dy_v = (yc0 - box_r + iy) - y_init
                    env = math.exp(-(dx * dx + dy_v * dy_v) / (4.0 * sig_p * sig_p))
                    psi[ix][iy] = [env * z for z in sp8]
                    n2 += env * env
            invn = 1.0 / math.sqrt(n2)
            psi = [[[z * invn for z in psi[ix][iy]] for iy in range(L)] for ix in range(L)]
            for ix in range(L):
                for iy in range(L):
                    v = psi[ix][iy]
                    ct, st = math.cos(th_box[ix][iy]), math.sin(th_box[ix][iy])
                    nv = [ct * v[r] + st * sD_32[r] * v[pD_32[r]] for r in range(32)]
                    psi[ix][iy] = [sP_32[r] * nv[pP_32[r]] for r in range(32)]
            for ix in range(L):
                for iy in range(L):
                    v = psi[ix][iy]
                    psi[ix][iy] = [cm2_8 * v[r] - 1j * sm2_8 * sM_32[r] * v[pM_32[r]] for r in range(32)]
            o2 = [[[0j] * 32 for _ in range(L)] for _ in range(L)]
            for ix in range(1, L - 1):
                for iy in range(L):
                    v = psi[ix][iy]
                    for r in range(32):
                        gv = sG0_32[r] * v[pG0_32[r]]
                        o2[ix + 1][iy][r] += 0.5 * (v[r] + gv)
                        o2[ix - 1][iy][r] += 0.5 * (v[r] - gv)
            o3 = [[[0j] * 32 for _ in range(L)] for _ in range(L)]
            for ix in range(L):
                for iy in range(1, L - 1):
                    v = o2[ix][iy]
                    for r in range(32):
                        gv = sG1_32[r] * v[pG1_32[r]]
                        o3[ix][iy + 1][r] += 0.5 * (v[r] + gv)
                        o3[ix][iy - 1][r] += 0.5 * (v[r] - gv)
            for ix in range(L):
                for iy in range(L):
                    v = o3[ix][iy]
                    o3[ix][iy] = [cm2_8 * v[r] - 1j * sm2_8 * sM_32[r] * v[pM_32[r]] for r in range(32)]
            px = py = 0.0
            for ix in range(1, L - 1):
                for iy in range(1, L - 1):
                    v = o3[ix][iy]
                    px += 0.5 * sum((v[r].conjugate() * (o3[ix + 1][iy][r] - o3[ix - 1][iy][r])).imag for r in range(32))
                    py += 0.5 * sum((v[r].conjugate() * (o3[ix][iy + 1][r] - o3[ix][iy - 1][r])).imag for r in range(32))
            return px, py

        pxw, pyw = run(True)
        pxf, pyf = run(False)
        return pxw - pxf, pyw - pyf

    rows_8d_stub_dp = []
    for R in (6.0, 7.0, 8.0):
        sc8 = 0.01 / eval_g8(R)
        U_stub8_fn = lambda gx, gy, s=sc8: s * eval_g8(math.hypot(gx, gy))
        pxi, _ = run_8d_dP(U_stub8_fn, R - 0.5, 0.0)
        pxo, _ = run_8d_dP(U_stub8_fn, R + 0.5, 0.0)
        _, pyt = run_8d_dP(U_stub8_fn, R, 0.5)
        pl = (-pxi) - (-pxo)
        pt = 2.0 * pyt
        tr = pl + 7.0 * pt
        rows_8d_stub_dp.append({"R": R, "dP_long": pl, "dP_trans": pt, "ratio": pl / pt, "trace_8d": tr, "trace_over_long": tr / pl})
        print(f"  [8D 240-root causal stub 32D dP R={R:.1f}] pl={pl:+.5e}, pt={pt:+.5e}, ratio={pl/pt:.4f}, Tr8/long={tr/pl:+.4f}")

    # 8D 32D W_split position-acceleration convergence R=24..60, plus 8D uniform ball
    rows_8d_wsplit = []
    for R, g8 in [(24.0, 6e4), (32.0, 3e5), (40.0, 1e6), (50.0, 4e6), (60.0, 1.2e7)]:
        U8 = lambda x, y, g=g8: g / ((x * x + y * y + 0.1) ** 3)
        axi, _, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U8, R - 1.0, 0.0, mu=0.9, sig_p=1.5, T=8, box_r=22)
        axo, _, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U8, R + 1.0, 0.0, mu=0.9, sig_p=1.5, T=8, box_r=22)
        _, ayt, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U8, R, 1.0, mu=0.9, sig_p=1.5, T=8, box_r=22)
        al, at = (-axi) - (-axo), 2.0 * ayt
        tr = al + 7.0 * at
        rows_8d_wsplit.append({"R": R, "a_long": al, "a_trans": at, "ratio": al / at, "trace_8d": tr, "trace_over_long": tr / al})
        print(f"  [8D 1/r^6 32D W_split R={R:.0f}] a_long={al:+.5e}, a_trans={at:+.5e}, ratio={al/at:.4f}, Tr8/long={tr/al:+.4f}")

    U_ball32 = lambda x, y: max(0.0, 0.05 - 5e-5 * (x * x + y * y))
    axb32i, _, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U_ball32, 5.0, 0.0, mu=0.9, sig_p=1.5, T=6, box_r=15)
    axb32o, _, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U_ball32, 7.0, 0.0, mu=0.9, sig_p=1.5, T=6, box_r=15)
    _, ayb32t, _, _ = run_2d_wsplit_tidal(32, G0_32, G1_32, M32, Gdw32, U_ball32, 6.0, 1.0, mu=0.9, sig_p=1.5, T=6, box_r=15)
    alb32, atb32 = (-axb32i) - (-axb32o), 2.0 * ayb32t
    res_8d_ball = {"a_long": alb32, "a_trans": atb32, "ratio": alb32 / atb32, "trace_8d": alb32 + 7.0 * atb32}
    print(f"  [8D 32D uniform BALL] a_long={alb32:+.5e}, a_trans={atb32:+.5e}, ratio={alb32/atb32:+.4f}, Tr8={alb32+7*atb32:+.5e}")

    return {
        "timing_s": round(time.time() - t0, 3),
        "trial7_bare_d10_reference": {"record": "CRY-387", "run": "sims/run1579", "max_cosh2_err": 0, "tidal_focusing": 0},
        "a3_local_stub_hessian": {
            "L": L3,
            "vac_R10_uxx_uyy_uzz": list(h3_vac10),
            "vac_R10_ratio": h3_vac10[0] / h3_vac10[1],
            "ball_center_uxx_uyy_uzz": list(h3_ball0),
            "ball_center_trace": sum(h3_ball0),
        },
        "a3_fcc_3d_packets_dP": {
            "local_stub_vac_R10": res_3d_stub,
            "analytic_gr_vac_R14": res_3d_gr,
            "local_stub_ball_center": res_3d_ball,
        },
        "a3_2d_slice_wsplit_accel": {
            "vac_1_over_r": rows_2d_3d,
            "uniform_ball": res_2d_ball16,
        },
        "e8_240root_stub_32d_dP": rows_8d_stub_dp,
        "e8_32d_wsplit_accel": {
            "vac_1_over_r6": rows_8d_wsplit,
            "uniform_ball": res_8d_ball,
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1590: Wave 25E / Phase 2E / Pre-Registered Trial #18 ===")
    print(OPEN_DEBT_1)
    print("Note: ALL physics labels (equivalence principle, inertial/passive/active mass, tidal tensor, geodesic deviation, Ricci trace) are shape, not a result.")

    sec = build_clean_crystal_sectors()
    res_18a_spin = run_part_18a(sec)
    res_18a_mass = run_part_18a_mass(sec)
    res_18b = run_part_18b(sec)
    res_18c = run_part_18c(sec)

    total_s = round(time.time() - t_start, 3)
    out = {
        "trial": 18,
        "wave": "25E",
        "phase": "2E",
        "open_debt_1": OPEN_DEBT_1,
        "standing_note": "All physics labels (equivalence principle, inertial mass, passive mass, active mass, tidal tensor, geodesic deviation, Ricci trace) denote mathematical shape, not a result. Zero comparisons with measured physical constants.",
        "total_runtime_s": total_s,
        "algebra_setup_timing_s": sec["timing_s"],
        "e6_a3_32d_comm_err": sec["e6_a3_comm_err"],
        "part_18a_spin_charge_blindness": res_18a_spin,
        "part_18a_mass_universality": res_18a_mass,
        "part_18b_active_to_inertial": res_18b,
        "part_18c_tidal_tensor": res_18c,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
