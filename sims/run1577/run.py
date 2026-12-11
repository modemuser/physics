"""Run 1577 (Wave 22B, Pre-Registered Trial #5, Phase 1):
E_{10} Reading-Bit / Chiral Geodesic Walk on the 1D M^2 = 2 and M^2 = 4
timelike body geodesics {D_{10}^n(v_0) : n in Z} coupled to the 32D SO(32)
Weil spinor coin U_{D10} = U_{G10} U_{F10} (order 31, trace 1).

Tests THREE built-in Z_2 gradings:
  (5a) Z_{32} = I_{16} x sigma_z (sole mixer U_9 = Bourbaki U_{10} in G_{10})
  (5b) P_{F32} = P_{F16} x I_2   (sole mixer U_5 = Bourbaki U_6 in G_{10})
  (5c) Z_{32} * P_{F32}          (mixers U_5 and U_9, both in G_{10})
plus sole-mixer baselines (I x U_9) o S_{Z32} and (I x U_5) o S_{PF32}.

Clean crystal only: tower/e8.py, tower/stack.py, sims/run1512/run.py, sims/run1574/run.py.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, json).
Zero empirical comparisons. Zero long dashes.
"""
import cmath
import json
import math
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1574.run import (  # noqa: E402
    C10,
    F10,
    G10,
    apply_D10,
    apply_D10_rev,
    apply_half,
    build_32d_generators,
    lfx_coords,
    mass_sq,
    pair10,
    solve_lehmer_root,
    unit10,
    vec_add,
)

INV_SQRT2 = 1.0 / math.sqrt(2.0)


def fr_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Task 1: Exact 32D SO(32) generators, U_{D10}, Z32, PF32, and sole mixers
# ---------------------------------------------------------------------------

def build_and_verify_32d():
    t0 = time.time()
    ctx = build_basis_B_and_U1_to_8()
    PF16 = sp_to_mat(ctx["rho_B_q_coset"][ctx["c_PF"]])
    for i in range(16):
        for j in range(16):
            expected = (1 if i < 8 else -1) if i == j else 0
            assert PF16[i][j] == expected

    T_list, T_sp_fast = build_32d_generators()
    I32 = mat_eye(32)
    negI32 = mat_neg(I32)

    # Z32 = I_16 x sigma_z, PF32 = PF16 x I_2
    Z32_diag = [1 if (a % 2 == 0) else -1 for a in range(32)]
    PF32_diag = [1 if a < 16 else -1 for a in range(32)]
    ZPF32_diag = [Z32_diag[a] * PF32_diag[a] for a in range(32)]

    Z32 = [[Z32_diag[i] if i == j else 0 for j in range(32)] for i in range(32)]
    PF32 = [[PF32_diag[i] if i == j else 0 for j in range(32)] for i in range(32)]
    ZPF32 = [[ZPF32_diag[i] if i == j else 0 for j in range(32)] for i in range(32)]

    # Verify E10 relations on T_0..T_9
    for k in range(10):
        assert mat_T(T_list[k]) == mat_neg(T_list[k])
        assert mat_mul(T_list[k], T_list[k]) == negI32
    for i in range(10):
        for j in range(i + 1, 10):
            ab = mat_mul(T_list[i], T_list[j])
            ba = mat_mul(T_list[j], T_list[i])
            if C10[i][j] == -1:
                assert ab == mat_neg(ba)
            else:
                assert ab == ba

    # Exact scaled integer matrices S_k = I + T_k = sqrt(2) * U_k
    S_list = [mat_add(I32, Tk) for Tk in T_list]
    S_F10 = I32
    for k in F10:
        S_F10 = mat_mul(S_list[k], S_F10)
    S_G10 = I32
    for k in G10:
        S_G10 = mat_mul(S_list[k], S_G10)
    S_D10 = mat_mul(S_G10, S_F10)
    S_D10_rev = mat_mul(S_F10, S_G10)

    # Verify orthogonality S_D10 * S_D10^T == 1024 * I32 and trace(S_D10) == 32 (tr(U_D10) == 1)
    assert mat_mul(S_D10, mat_T(S_D10)) == [[1024 if i == j else 0 for j in range(32)] for i in range(32)]
    tr_SD10 = sum(S_D10[i][i] for i in range(32))
    assert tr_SD10 == 32, f"Expected tr(S_D10)=32, got {tr_SD10}"

    # Verify exact order 31: S_D10^31 == 32^31 * I32, and S_D10^k != +-32^k * I32 for 1 <= k < 31
    cur = I32
    for k in range(1, 32):
        cur = mat_mul(S_D10, cur)
        scale = 32 ** k
        is_id = (cur == [[scale if i == j else 0 for j in range(32)] for i in range(32)])
        is_neg_id = (cur == [[-scale if i == j else 0 for j in range(32)] for i in range(32)])
        if k < 31:
            assert not is_id and not is_neg_id
        else:
            assert is_id, "U_D10^31 != +I"

    # Verify sole mixers among U_0..U_9 (equivalent to T_0..T_9)
    def mixers_of(P_mat):
        mix, comm = [], []
        for k in range(10):
            PT = mat_mul(P_mat, T_list[k])
            TP = mat_mul(T_list[k], P_mat)
            if PT == TP:
                comm.append(k)
            elif PT == mat_neg(TP):
                mix.append(k)
            else:
                raise AssertionError(f"Neither comm nor anticomm at k={k}")
        return mix, comm

    z32_mix, z32_comm = mixers_of(Z32)
    pf32_mix, pf32_comm = mixers_of(PF32)
    zpf32_mix, zpf32_comm = mixers_of(ZPF32)
    assert z32_mix == [9] and 9 in G10
    assert pf32_mix == [5] and 5 in G10
    assert zpf32_mix == [5, 9] and 5 in G10 and 9 in G10

    # Float matrices U_k, U_F10, U_G10, U_D10 and sparse row form of U_D10
    U_flt = [[[((1.0 if i == j else 0.0) + T_list[k][i][j]) * INV_SQRT2 for j in range(32)] for i in range(32)] for k in range(10)]
    UD_flt = [[S_D10[i][j] / 32.0 for j in range(32)] for i in range(32)]
    UD_sparse_rows = [
        [(j, UD_flt[i][j]) for j in range(32) if abs(UD_flt[i][j]) > 1e-15]
        for i in range(32)
    ]

    info = {
        "runtime_s": round(time.time() - t0, 3),
        "tr_UD10": 1,
        "ord_UD10": 31,
        "UD10_sparse_row_nnz": sorted(set(len(r) for r in UD_sparse_rows)),
        "Z32_mixers_0based": z32_mix,
        "Z32_mixers_bourbaki": [k + 1 for k in z32_mix],
        "PF32_mixers_0based": pf32_mix,
        "PF32_mixers_bourbaki": [k + 1 for k in pf32_mix],
        "Z32_PF32_mixers_0based": zpf32_mix,
        "Z32_PF32_mixers_bourbaki": [k + 1 for k in zpf32_mix],
    }
    print(
        f"[Task 1] Verified 32D SO(32): ord(U_D10)={info['ord_UD10']}, tr(U_D10)={info['tr_UD10']}, "
        f"Z32 mixer={info['Z32_mixers_bourbaki']} (in G10), PF32 mixer={info['PF32_mixers_bourbaki']} (in G10), "
        f"Z32*PF32 mixers={info['Z32_PF32_mixers_bourbaki']}."
    )
    return {
        "info": info,
        "T_list": T_list,
        "T_sp_fast": T_sp_fast,
        "U_flt": U_flt,
        "UD_flt": UD_flt,
        "UD_sparse_rows": UD_sparse_rows,
        "S_D10": S_D10,
        "gradings": {
            "Z32": Z32_diag,
            "PF32": PF32_diag,
            "Z32_PF32": ZPF32_diag,
        },
    }


# ---------------------------------------------------------------------------
# Task 2: Exact M^2 = 2 and M^2 = 4 timelike geodesics n in [-300, 300]
# ---------------------------------------------------------------------------

def build_geodesic_chain(v0, expected_M2, n_max=300):
    """Build exact integer geodesic {v_n = D10^n(v0) : n in [-n_max, n_max]}."""
    sites = {}
    sites[0] = v0
    cur = v0
    for n in range(1, n_max + 1):
        cur = apply_D10(cur)
        sites[n] = cur
    cur = v0
    for n in range(-1, -n_max - 1, -1):
        cur = apply_D10_rev(cur)
        sites[n] = cur

    # Verify inverse relation D10^-(D10^+(v_n)) == v_n and D10^+(D10^-(v_n)) == v_n
    for n in range(-n_max, n_max):
        assert apply_D10(sites[n]) == sites[n + 1]
        assert apply_D10_rev(sites[n + 1]) == sites[n]

    records = {}
    max_v = 0.0
    min_one_minus_v2_ratio = None
    for n in range(-n_max, n_max + 1):
        vn = sites[n]
        assert mass_sq(vn) == expected_M2
        L, f, _, x2 = lfx_coords(vn)
        assert 2 * L * f - x2 == expected_M2
        Lf_sum = L + f
        assert Lf_sum > 0
        # Exact Fraction 1 - v^2 = 2*M^2 / (L+f)^2
        one_m_v2 = F(2 * expected_M2, Lf_sum * Lf_sum)
        v2_fr = 1 - one_m_v2
        assert 0 <= v2_fr < 1
        one_m_v2_flt = float(2 * expected_M2) / (float(Lf_sum) ** 2)
        # Safe asymptotic 1 - v when 2*M^2/(L+f)^2 < 1e-12
        if one_m_v2_flt < 1e-10:
            one_m_v = 0.5 * one_m_v2_flt + 0.125 * (one_m_v2_flt ** 2)
            v_flt = 1.0 - one_m_v
        else:
            v_flt = math.sqrt(float(v2_fr))
            one_m_v = 1.0 - v_flt
        max_v = max(max_v, v_flt)
        eta_val = math.acosh(float(Lf_sum) / math.sqrt(2.0 * expected_M2))
        cosh_dH9 = F(-pair10(v0, vn), expected_M2)
        assert cosh_dH9 >= 1
        dH9_val = math.acosh(float(cosh_dH9))
        records[n] = {
            "n": n,
            "L": L,
            "f": f,
            "L_plus_f": Lf_sum,
            "x2": x2,
            "one_minus_v2_flt": one_m_v2_flt,
            "one_minus_v": one_m_v,
            "v": v_flt,
            "eta": eta_val,
            "dH9_from_v0": dH9_val,
            "v_vec_str": str(vn) if abs(n) <= 5 else None,
        }

    # Check step-to-step eta(n) - eta(n-1) at large |n|
    delta_eta_pos300 = records[300]["eta"] - records[299]["eta"]
    delta_eta_neg300 = records[-300]["eta"] - records[-299]["eta"]
    return {
        "M2": expected_M2,
        "n_max": n_max,
        "max_v": max_v,
        "all_strictly_subluminal_exact": True,
        "delta_eta_at_pos300": delta_eta_pos300,
        "delta_eta_at_neg300": delta_eta_neg300,
        "sample_sites": [records[k] for k in (-300, -200, -100, -50, -10, -2, -1, 0, 1, 2, 10, 50, 100, 200, 300)],
        "_by_n": records,
    }


def run_task2():
    lambda_lehmer = solve_lehmer_root()
    ln_lehmer = math.log(lambda_lehmer)
    v0_m2 = stack.NEGVEC
    v0_m4 = vec_add(stack.NEGVEC, stack.DELTA10)
    g2 = build_geodesic_chain(v0_m2, 2, n_max=300)
    g4 = build_geodesic_chain(v0_m4, 4, n_max=300)
    for g in (g2, g4):
        r100 = g["_by_n"][100]
        rm100 = g["_by_n"][-100]
        r300 = g["_by_n"][300]
        print(
            f"[Task 2] Geodesic M^2={g['M2']} on n in [-300,300]: all v(n) < 1 exact; "
            f"1-v(100)={r100['one_minus_v']:.3e}, 1-v(-100)={rm100['one_minus_v']:.3e}, "
            f"eta(300)={r300['eta']:.6f}, Deta(+300)={g['delta_eta_at_pos300']:.9f}, "
            f"Deta(-300)={g['delta_eta_at_neg300']:.9f} (ln_lehmer={ln_lehmer:.9f})."
        )
    return {
        "lambda_lehmer": lambda_lehmer,
        "ln_lambda_lehmer": ln_lehmer,
        "M2_2": g2,
        "M2_4": g4,
    }


# ---------------------------------------------------------------------------
# Pure-Python 32x32 Unitary Eigensolver (Hessenberg + Shifted QR) & Bloch
# ---------------------------------------------------------------------------

def eig_unitary_32(A_in, tol=1e-13, max_iter=3000, check_res=False):
    n = len(A_in)
    H = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    Q = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]

    # 1. Householder reduction to upper Hessenberg
    for k in range(n - 2):
        x = [H[i][k] for i in range(k + 1, n)]
        norm_x = math.sqrt(sum(v.real * v.real + v.imag * v.imag for v in x))
        if norm_x < 1e-15:
            continue
        alpha = x[0]
        abs_a = abs(alpha)
        phase = alpha / abs_a if abs_a > 1e-15 else 1.0 + 0j
        v = list(x)
        v[0] = alpha + phase * norm_x
        nv2 = sum(z.real * z.real + z.imag * z.imag for z in v)
        if nv2 < 1e-30:
            continue
        inv_nv2 = 2.0 / nv2
        for j in range(k, n):
            dot = sum(v[i].conjugate() * H[k + 1 + i][j] for i in range(n - k - 1)) * inv_nv2
            for i in range(n - k - 1):
                H[k + 1 + i][j] -= v[i] * dot
        for i in range(n):
            row = H[i]
            dot = sum(row[k + 1 + j] * v[j] for j in range(n - k - 1)) * inv_nv2
            for j in range(n - k - 1):
                row[k + 1 + j] -= dot * v[j].conjugate()
        for i in range(n):
            row = Q[i]
            dot = sum(row[k + 1 + j] * v[j] for j in range(n - k - 1)) * inv_nv2
            for j in range(n - k - 1):
                row[k + 1 + j] -= dot * v[j].conjugate()

    # 2. Wilkinson-shifted QR on upper Hessenberg
    m = n - 1
    iters = 0
    while m > 0 and iters < max_iter:
        if abs(H[m][m - 1]) <= tol * max(1.0, abs(H[m - 1][m - 1]) + abs(H[m][m])):
            H[m][m - 1] = 0j
            m -= 1
            continue
        l = m
        while l > 0:
            if abs(H[l][l - 1]) <= tol * max(1.0, abs(H[l - 1][l - 1]) + abs(H[l][l])):
                H[l][l - 1] = 0j
                break
            l -= 1

        a, b, c, d = H[m - 1][m - 1], H[m - 1][m], H[m][m - 1], H[m][m]
        tr = a + d
        det = a * d - b * c
        disc = cmath.sqrt(tr * tr - 4.0 * det)
        l1, l2 = 0.5 * (tr + disc), 0.5 * (tr - disc)
        mu = l1 if abs(l1 - d) < abs(l2 - d) else l2
        if iters % 20 == 19:
            mu = cmath.exp(1j * (0.41 * iters))

        for i in range(l, m + 1):
            H[i][i] -= mu
        cs_list = []
        for i in range(l, m):
            x, y = H[i][i], H[i + 1][i]
            r = math.sqrt(x.real * x.real + x.imag * x.imag + y.real * y.real + y.imag * y.imag)
            if r < 1e-30:
                c_g, s_g = 1.0, 0j
            else:
                abs_x = abs(x)
                if abs_x < 1e-30:
                    c_g = 0.0
                    s_g = y.conjugate() / r
                else:
                    c_g = abs_x / r
                    s_g = (x / abs_x) * (y.conjugate() / r)
                r1, r2 = H[i], H[i + 1]
                sc = s_g.conjugate()
                for j in range(i, n):
                    t1 = c_g * r1[j] + s_g * r2[j]
                    t2 = -sc * r1[j] + c_g * r2[j]
                    r1[j] = t1
                    r2[j] = t2
                r2[i] = 0j
            cs_list.append((c_g, s_g))
        for idx, (c_g, s_g) in enumerate(cs_list):
            i = l + idx
            if c_g == 1.0 and s_g == 0j:
                continue
            sc = s_g.conjugate()
            for r_idx in range(m + 1):
                row = H[r_idx]
                t1 = row[i] * c_g + row[i + 1] * sc
                t2 = -row[i] * s_g + row[i + 1] * c_g
                row[i] = t1
                row[i + 1] = t2
            for r_idx in range(n):
                row = Q[r_idx]
                t1 = row[i] * c_g + row[i + 1] * sc
                t2 = -row[i] * s_g + row[i + 1] * c_g
                row[i] = t1
                row[i + 1] = t2
        for i in range(l, m + 1):
            H[i][i] += mu
        iters += 1

    assert m == 0, f"QR did not converge: m={m}"
    eigs = [H[i][i] for i in range(n)]
    vecs = [[Q[r][c] for r in range(n)] for c in range(n)]
    if check_res:
        max_res = 0.0
        for j in range(n):
            lam = eigs[j]
            v = vecs[j]
            for i in range(n):
                lhs = sum(A_in[i][k] * v[k] for k in range(n))
                max_res = max(max_res, abs(lhs - lam * v[i]))
        assert max_res < 1e-10, f"Unitary eig residual too large: {max_res}"
    return eigs, vecs


def herm_jacobi_eigs(M_in, tol=1e-12, max_rot=500):
    """Exact real eigenvalues of a small d x d Hermitian matrix via complex Jacobi."""
    d = len(M_in)
    if d == 1:
        return [M_in[0][0].real], [[1.0 + 0j]]
    A = [[complex(M_in[i][j]) for j in range(d)] for i in range(d)]
    V = [[1.0 + 0j if i == j else 0j for j in range(d)] for i in range(d)]
    for _ in range(max_rot):
        max_v = 0.0
        p, q = 0, 1
        for i in range(d):
            for j in range(i + 1, d):
                val = abs(A[i][j])
                if val > max_v:
                    max_v = val
                    p, q = i, j
        if max_v < tol:
            break
        apq = A[p][q]
        if abs(apq) < 1e-16:
            continue
        ph = apq / abs(apq)  # A[p][q] = ph * |apq|
        app = A[p][p].real
        aqq = A[q][q].real
        r = abs(apq)
        tau = (aqq - app) / (2.0 * r)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        # Rotate with U_pq such that A' = U^H A U eliminates A[p][q]
        # Let s_c = s * ph (so s_c^* apq = s * r real)
        sc = s * ph
        A[p][p] = complex(app - t * r, 0.0)
        A[q][q] = complex(aqq + t * r, 0.0)
        A[p][q] = 0j
        A[q][p] = 0j
        for k in range(d):
            if k != p and k != q:
                akp = A[k][p]
                akq = A[k][q]
                np_ = c * akp - sc.conjugate() * akq
                nq_ = sc * akp + c * akq
                A[k][p] = np_
                A[p][k] = np_.conjugate()
                A[k][q] = nq_
                A[q][k] = nq_.conjugate()
        for k in range(d):
            vkp = V[k][p]
            vkq = V[k][q]
            V[k][p] = c * vkp - sc.conjugate() * vkq
            V[k][q] = sc * vkp + c * vkq
    eigs = [A[i][i].real for i in range(d)]
    vecs = [[V[r][c] for r in range(d)] for c in range(d)]
    return eigs, vecs


def bloch_analyze(coin_mat, P_diag, name, n_k=401):
    """Exact 32-band Bloch dispersion omega_a(k) on n_k points in [-pi, pi]."""
    t0 = time.time()
    ks = [-math.pi + (2.0 * math.pi * m) / (n_k - 1) for m in range(n_k)]
    dk = (2.0 * math.pi) / (n_k - 1)
    mid_idx = (n_k - 1) // 2  # k = 0.0

    # At each k, compute sorted eigenphases + exact Hellmann-Feynman slopes v_g = <psi|P|psi>
    raw_records = []
    for m_idx, k_val in enumerate(ks):
        ep = cmath.exp(1j * k_val)
        em = ep.conjugate()
        Uk = [[coin_mat[i][j] * (ep if P_diag[j] == 1 else em) for j in range(32)] for i in range(32)]
        eigs, vecs = eig_unitary_32(Uk, check_res=(m_idx in (0, mid_idx, mid_idx + 17, n_k - 1)))
        # Pair (omega, vec) and compute degenerate-aware Hellmann-Feynman v_g = <psi|P|psi>
        angs = [math.atan2(lam.imag, lam.real) for lam in eigs]
        order = sorted(range(32), key=lambda idx: angs[idx])
        eigs_s = [eigs[idx] for idx in order]
        angs_s = [angs[idx] for idx in order]
        vecs_s = [vecs[idx] for idx in order]

        # Group nearly-degenerate eigenvalues (unit circle distance < 1e-6)
        clusters = []
        for idx in range(32):
            if not clusters or abs(eigs_s[idx] - eigs_s[clusters[-1][0]]) > 1e-6:
                clusters.append([idx])
            else:
                clusters[-1].append(idx)
        # Also check wrap-around cluster around +-pi
        if len(clusters) > 1 and abs(eigs_s[clusters[0][0]] - eigs_s[clusters[-1][0]]) <= 1e-6:
            clusters[0] = clusters[-1] + clusters[0]
            clusters.pop()

        vgs = [0.0] * 32
        resolved_vecs = [None] * 32
        for cl in clusters:
            d = len(cl)
            if d == 1:
                idx = cl[0]
                v = vecs_s[idx]
                vg = sum(P_diag[r] * (v[r].real * v[r].real + v[r].imag * v[r].imag) for r in range(32))
                vgs[idx] = vg
                resolved_vecs[idx] = v
            else:
                # Diagonalize projected P on the d-dimensional degenerate subspace
                M_P = [[0j] * d for _ in range(d)]
                for a in range(d):
                    va = vecs_s[cl[a]]
                    for b in range(a, d):
                        vb = vecs_s[cl[b]]
                        val = sum(P_diag[r] * va[r].conjugate() * vb[r] for r in range(32))
                        M_P[a][b] = val
                        M_P[b][a] = val.conjugate()
                ev_p, ev_vecs = herm_jacobi_eigs(M_P)
                sub_order = sorted(range(d), key=lambda u: ev_p[u])
                for pos, sub_i in enumerate(sub_order):
                    idx = cl[pos]
                    vgs[idx] = ev_p[sub_i]
                    c_vec = ev_vecs[sub_i]
                    new_v = [sum(c_vec[a] * vecs_s[cl[a]][r] for a in range(d)) for r in range(32)]
                    resolved_vecs[idx] = new_v

        raw_records.append({
            "k": k_val,
            "eigs": eigs_s,
            "angs": angs_s,
            "vgs": vgs,
            "vecs": resolved_vecs,
            "clusters_sizes": [len(cl) for cl in clusters],
        })

    # 1. Exact checks at k = 0 and k = pi
    k0_angs = sorted(raw_records[mid_idx]["angs"])
    kpi_angs = sorted(raw_records[-1]["angs"])
    k0_expected_31 = sorted([((2.0 * math.pi * m) / 31.0 if m <= 15 else (2.0 * math.pi * (m - 31)) / 31.0) for m in range(31)] + [0.0])
    k0_max_err = max(abs(a - b) for a, b in zip(k0_angs, k0_expected_31))

    # 2. Check global symmetries:
    # (i) omega(-k) == -omega(k) mod 2pi
    max_time_rev_err = 0.0
    # (ii) U(k + pi) = -U(k) -> eigs(k + pi) == -eigs(k)
    max_pi_shift_err = 0.0
    # (iii) Same-k +-omega pairing? (check max min_b |eig_a(k) - conj(eig_b(k))|)
    max_same_k_conj_err = 0.0
    half_steps = (n_k - 1) // 2
    for m_idx in range(n_k):
        rec_p = raw_records[m_idx]
        rec_m = raw_records[n_k - 1 - m_idx]
        for ep in rec_p["eigs"]:
            d_tr = min(abs(ep.conjugate() - em) for em in rec_m["eigs"])
            max_time_rev_err = max(max_time_rev_err, d_tr)
            d_sk = min(abs(ep.conjugate() - ep2) for ep2 in rec_p["eigs"])
            max_same_k_conj_err = max(max_same_k_conj_err, d_sk)
        if m_idx < half_steps:
            rec_shift = raw_records[m_idx + half_steps]
            for ep in rec_p["eigs"]:
                d_ps = min(abs(-ep - es) for es in rec_shift["eigs"])
                max_pi_shift_err = max(max_pi_shift_err, d_ps)

    # 3. Minimum sorted-band gaps & Dirac crossings (across all 401 points)
    min_gap_per_slot = [10.0] * 32
    min_gap_k = [0.0] * 32
    for rec in raw_records:
        angs = rec["angs"]
        for b in range(32):
            if b < 31:
                g = angs[b + 1] - angs[b]
            else:
                g = (angs[0] + 2.0 * math.pi) - angs[31]
            if g < min_gap_per_slot[b]:
                min_gap_per_slot[b] = g
                min_gap_k[b] = rec["k"]

    # Also check Dirac-like crossing at (k=0, omega=0)
    k0_zero_vgs = [
        raw_records[mid_idx]["vgs"][idx]
        for idx, ang in enumerate(raw_records[mid_idx]["angs"])
        if abs(ang) < 1e-9
    ]

    # 4. Track 32 smooth bands outward from k = 0 -> +pi and k = 0 -> -pi
    def track_dir(step):
        # Returns list[32] of lists over k indices from mid_idx
        n_steps = mid_idx + 1
        band_om = [[0.0] * n_steps for _ in range(32)]
        band_vg = [[0.0] * n_steps for _ in range(32)]
        cur_vecs = list(raw_records[mid_idx]["vecs"])
        for b in range(32):
            band_om[b][0] = raw_records[mid_idx]["angs"][b]
            band_vg[b][0] = raw_records[mid_idx]["vgs"][b]

        for s in range(1, n_steps):
            rec = raw_records[mid_idx + step * s]
            nxt_vecs = rec["vecs"]
            nxt_angs = rec["angs"]
            nxt_vgs = rec["vgs"]
            # Score matrix: |<cur|nxt>|^2 - 0.1 * phase_mismatch^2
            pairs = []
            for b in range(32):
                pred = band_om[b][s - 1] + step * dk * band_vg[b][s - 1]
                cv = cur_vecs[b]
                for j in range(32):
                    ov = abs(sum(cv[r].conjugate() * nxt_vecs[j][r] for r in range(32)))
                    # circular phase distance
                    da = abs((nxt_angs[j] - pred + math.pi) % (2.0 * math.pi) - math.pi)
                    score = ov - 0.2 * da
                    pairs.append((score, b, j))
            pairs.sort(reverse=True)
            used_b, used_j = set(), set()
            assign = [0] * 32
            for _, b, j in pairs:
                if b not in used_b and j not in used_j:
                    used_b.add(b)
                    used_j.add(j)
                    assign[b] = j
                    if len(used_b) == 32:
                        break
            new_cur_vecs = [None] * 32
            for b in range(32):
                j = assign[b]
                # Unwrap phase continuously from band_om[b][s - 1]
                prev = band_om[b][s - 1]
                raw_a = nxt_angs[j]
                diff = (raw_a - prev + math.pi) % (2.0 * math.pi) - math.pi
                band_om[b][s] = prev + diff
                band_vg[b][s] = nxt_vgs[j]
                new_cur_vecs[b] = nxt_vecs[j]
            cur_vecs = new_cur_vecs
        return band_om, band_vg

    om_pos, vg_pos = track_dir(+1)
    om_neg, vg_neg = track_dir(-1)
    bands = []
    fd_max_err = 0.0
    for b in range(32):
        full_om = list(reversed(om_neg[b][1:])) + om_pos[b]
        full_vg = list(reversed(vg_neg[b][1:])) + vg_pos[b]
        # Finite-difference check against Hellmann-Feynman vg at interior points away from crossings
        for idx in range(1, n_k - 1):
            fd = (full_om[idx + 1] - full_om[idx - 1]) / (2.0 * dk)
            fd_max_err = max(fd_max_err, abs(fd - full_vg[idx]))
        bw = max(full_om) - min(full_om)
        max_abs_vg = max(abs(v) for v in full_vg)
        bands.append({
            "band_idx": b,
            "omega_at_0": round(om_pos[b][0], 10),
            "omega_at_pi": round(om_pos[b][-1], 10),
            "omega_at_neg_pi": round(om_neg[b][-1], 10),
            "omega_min": round(min(full_om), 10),
            "omega_max": round(max(full_om), 10),
            "bandwidth": round(bw, 10),
            "max_abs_vg": round(max_abs_vg, 10),
            "vg_at_0": round(vg_pos[b][0], 10),
            "is_flat": max_abs_vg < 1e-8,
        })

    # Global v_{g,max} over the 401 grid + fine refinement around peak k
    best_vg = -1.0
    best_k = 0.0
    for m_idx, rec in enumerate(raw_records):
        for vg in rec["vgs"]:
            if abs(vg) > best_vg:
                best_vg = abs(vg)
                best_k = rec["k"]

    # Local 41-point refinement in [best_k - dk, best_k + dk]
    refined_vg = best_vg
    refined_k = best_k
    for s in range(41):
        kv = best_k - dk + (2.0 * dk * s) / 40.0
        ep = cmath.exp(1j * kv)
        em = ep.conjugate()
        Uk = [[coin_mat[i][j] * (ep if P_diag[j] == 1 else em) for j in range(32)] for i in range(32)]
        eigs, vecs = eig_unitary_32(Uk)
        for v in vecs:
            vg = abs(sum(P_diag[r] * (v[r].real * v[r].real + v[r].imag * v[r].imag) for r in range(32)))
            if vg > refined_vg:
                refined_vg = vg
                refined_k = kv

    # Average |v_g| over BZ and all 32 bands (uniform spectral estimate of <|v_g|>)
    mean_abs_vg = sum(abs(vg) for rec in raw_records[:-1] for vg in rec["vgs"]) / (32.0 * (n_k - 1))
    rms_vg = math.sqrt(sum(vg * vg for rec in raw_records[:-1] for vg in rec["vgs"]) / (32.0 * (n_k - 1)))

    n_flat = sum(1 for bd in bands if bd["is_flat"])
    n_disp = 32 - n_flat
    nonzero_gaps = [g for g in min_gap_per_slot if g > 1e-3]
    near_zero_crossings = [
        {"slot": b, "min_gap": round(min_gap_per_slot[b], 9), "k": round(min_gap_k[b], 6)}
        for b in range(32) if min_gap_per_slot[b] < 1e-3
    ]

    summary = {
        "name": name,
        "runtime_s": round(time.time() - t0, 3),
        "n_k": n_k,
        "vg_max_grid": round(best_vg, 10),
        "vg_max_refined": round(refined_vg, 10),
        "vg_max_k": round(refined_k, 8),
        "mean_abs_vg_BZ": round(mean_abs_vg, 10),
        "rms_vg_BZ": round(rms_vg, 10),
        "n_flat_bands": n_flat,
        "n_dispersive_bands": n_disp,
        "k0_omega0_slopes": [round(x, 10) for x in k0_zero_vgs],
        "k0_vs_2pim_31_max_err": k0_max_err,
        "omega_negk_eq_neg_omegak_err": max_time_rev_err,
        "U_k_plus_pi_eq_neg_Uk_err": max_pi_shift_err,
        "same_k_plus_minus_pairing_err": max_same_k_conj_err,
        "fd_vs_hellmann_feynman_max_err": round(fd_max_err, 6),
        "near_zero_crossings": near_zero_crossings,
        "min_nonzero_gap": round(min(nonzero_gaps), 8) if nonzero_gaps else 0.0,
        "max_band_min_gap": round(max(min_gap_per_slot), 8),
        "bands": bands,
    }
    print(
        f"[Bloch {name}] vg_max={refined_vg:.9f} (at k={refined_k:.4f}), "
        f"mean|vg|={mean_abs_vg:.6f}, flat={n_flat}, disp={n_disp}, "
        f"k0_zero_slopes={summary['k0_omega0_slopes']}, crossings={len(near_zero_crossings)}, "
        f"same_k_pair_err={max_same_k_conj_err:.2e}, T_rev_err={max_time_rev_err:.2e} ({summary['runtime_s']}s)"
    )
    return summary


# ---------------------------------------------------------------------------
# Task 4(c) & 4(d): Direct Real-Space Time Evolution on n in [-300, 300]
# ---------------------------------------------------------------------------

def make_sparse_coin_rows(coin_mat):
    return [
        [(j, coin_mat[i][j]) for j in range(32) if abs(coin_mat[i][j]) > 1e-15]
        for i in range(32)
    ]


def step_chiral_real(state_dict, sparse_rows, P_diag):
    """Apply W_chiral = (I x U) o (S_+ x Pi_+ + S_- x Pi_-) to sparse dict {n: [32 floats]}."""
    shifted = {}
    for n, vec in state_dict.items():
        # Split vec into Pi_+ -> n+1 and Pi_- -> n-1
        vp = shifted.get(n + 1)
        vm = shifted.get(n - 1)
        has_p = False
        has_m = False
        for a in range(32):
            va = vec[a]
            if va != 0.0:
                if P_diag[a] == 1:
                    if not has_p:
                        if vp is None:
                            vp = [0.0] * 32
                            shifted[n + 1] = vp
                        has_p = True
                    vp[a] += va
                else:
                    if not has_m:
                        if vm is None:
                            vm = [0.0] * 32
                            shifted[n - 1] = vm
                        has_m = True
                    vm[a] += va
    out = {}
    for n, vec in shifted.items():
        nv = [sum(val * vec[j] for j, val in row) for row in sparse_rows]
        if any(abs(x) > 1e-18 for x in nv):
            out[n] = nv
    return out


def step_chiral_complex(state_dict, sparse_rows, P_diag):
    """Complex version for interference phase sweeps / linearity checks."""
    shifted = {}
    for n, vec in state_dict.items():
        vp = shifted.get(n + 1)
        vm = shifted.get(n - 1)
        has_p = False
        has_m = False
        for a in range(32):
            va = vec[a]
            if va != 0j:
                if P_diag[a] == 1:
                    if not has_p:
                        if vp is None:
                            vp = [0j] * 32
                            shifted[n + 1] = vp
                        has_p = True
                    vp[a] += va
                else:
                    if not has_m:
                        if vm is None:
                            vm = [0j] * 32
                            shifted[n - 1] = vm
                        has_m = True
                    vm[a] += va
    out = {}
    for n, vec in shifted.items():
        nv = [sum(val * vec[j] for j, val in row) for row in sparse_rows]
        if any(abs(x) > 1e-18 for x in nv):
            out[n] = nv
    return out


def log_log_slope(ts, ys):
    n = len(ts)
    xs = [math.log(t) for t in ts]
    ls = [math.log(y) for y in ys]
    mx = sum(xs) / n
    my = sum(ls) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ls))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den if den > 0 else 0.0


def evolve_and_measure(name, sparse_rows, P_diag, init_spinor, init_label, geo_m2, geo_m4, T_max=250):
    t0 = time.time()
    state = {0: list(init_spinor)}
    max_norm_err = 0.0
    max_causal_leak = 0.0
    ts_fit = []
    sigmas_fit = []
    sample_ticks = {}
    record_ticks = {1, 2, 5, 10, 20, 40, 80, 100, 150, 200, 250}

    g2_by_n = geo_m2["_by_n"]
    g4_by_n = geo_m4["_by_n"]

    for t in range(1, T_max + 1):
        state = step_chiral_real(state, sparse_rows, P_diag)
        # Check norm, causal cone |n| <= t, and moments
        probs = []
        tot_p = 0.0
        for n, vec in state.items():
            p = sum(x * x for x in vec)
            if abs(n) > t and p > max_causal_leak:
                max_causal_leak = p
            if p > 0.0:
                probs.append((n, p))
                tot_p += p
        max_norm_err = max(max_norm_err, abs(tot_p - 1.0))

        mean_n = sum(n * p for n, p in probs) / tot_p
        var_n = sum(((n - mean_n) ** 2) * p for n, p in probs) / tot_p
        sigma_n = math.sqrt(max(0.0, var_n))
        mean_abs_n = sum(abs(n) * p for n, p in probs) / tot_p

        if 40 <= t <= T_max:
            ts_fit.append(t)
            sigmas_fit.append(sigma_n)

        if t in record_ticks:
            # Quantiles q90, q99 of |n|
            probs_abs = sorted((abs(n), p) for n, p in probs)
            cum = 0.0
            q90, q99 = 0, 0
            for an, p in probs_abs:
                cum += p
                if q90 == 0 and cum >= 0.90 * tot_p:
                    q90 = an
                if q99 == 0 and cum >= 0.99 * tot_p:
                    q99 = an
                    break

            # Geodesic M^2 = 2 and M^2 = 4 mapping
            mean_v_m2 = sum(g2_by_n[n]["v"] * p for n, p in probs) / tot_p
            mean_1mv_m2 = sum(g2_by_n[n]["one_minus_v"] * p for n, p in probs) / tot_p
            mean_eta_m2 = sum(g2_by_n[n]["eta"] * p for n, p in probs) / tot_p
            q99_v_m2 = g2_by_n[q99]["v"]
            q99_1mv_m2 = g2_by_n[q99]["one_minus_v"]
            q99_eta_m2 = g2_by_n[q99]["eta"]

            mean_v_m4 = sum(g4_by_n[n]["v"] * p for n, p in probs) / tot_p
            mean_1mv_m4 = sum(g4_by_n[n]["one_minus_v"] * p for n, p in probs) / tot_p
            mean_eta_m4 = sum(g4_by_n[n]["eta"] * p for n, p in probs) / tot_p
            q99_v_m4 = g4_by_n[q99]["v"]
            q99_1mv_m4 = g4_by_n[q99]["one_minus_v"]
            q99_eta_m4 = g4_by_n[q99]["eta"]

            sample_ticks[str(t)] = {
                "t": t,
                "mean_n": round(mean_n, 8),
                "sigma_n": round(sigma_n, 8),
                "sigma_over_t": round(sigma_n / t, 8),
                "mean_abs_n_over_t": round(mean_abs_n / t, 8),
                "q90": q90,
                "q90_over_t": round(q90 / t, 8),
                "q99": q99,
                "q99_over_t": round(q99 / t, 8),
                "M2_2_mean_v": round(mean_v_m2, 12),
                "M2_2_mean_1_minus_v": mean_1mv_m2,
                "M2_2_q99_v": round(q99_v_m2, 12),
                "M2_2_q99_1_minus_v": q99_1mv_m2,
                "M2_2_mean_eta_over_t": round(mean_eta_m2 / t, 10),
                "M2_2_q99_eta_over_t": round(q99_eta_m2 / t, 10),
                "M2_4_mean_v": round(mean_v_m4, 12),
                "M2_4_mean_1_minus_v": mean_1mv_m4,
                "M2_4_q99_v": round(q99_v_m4, 12),
                "M2_4_q99_1_minus_v": q99_1mv_m4,
                "M2_4_mean_eta_over_t": round(mean_eta_m4 / t, 10),
                "M2_4_q99_eta_over_t": round(q99_eta_m4 / t, 10),
            }

    alpha = log_log_slope(ts_fit, sigmas_fit)
    t250 = sample_ticks["250"]
    print(
        f"  [Evolve {name} | {init_label}] alpha(40..250)={alpha:.6f}, "
        f"q90/t={t250['q90_over_t']:.5f}, q99/t={t250['q99_over_t']:.5f}, "
        f"<eta>/t(M2=2)={t250['M2_2_mean_eta_over_t']:.6f}, q99_eta/t={t250['M2_2_q99_eta_over_t']:.6f}, "
        f"norm_err={max_norm_err:.2e}, leak={max_causal_leak:.1e} ({round(time.time()-t0, 2)}s)"
    )
    return {
        "init_label": init_label,
        "alpha_40_250": round(alpha, 8),
        "max_norm_err": max_norm_err,
        "max_causal_leak": max_causal_leak,
        "sample_ticks": sample_ticks,
    }


def test_linearity_and_interference(name, sparse_rows, P_diag, init_spinor, init_label, d_list=(5, 10, 20), T_max=80):
    """Verify exact linear superposition and measure two-packet interference for d in d_list."""
    # Evolve single packet starting at n = 0 in complex arithmetic
    s0 = {0: [complex(x, 0.0) for x in init_spinor]}
    # Check linearity directly for d = 5, phi = 1.23 up to t = 25
    d_chk = 5
    phi_chk = 1.23
    ep_chk = cmath.exp(1j * phi_chk)
    inv_s2 = 1.0 / math.sqrt(2.0)
    comb = {
        -d_chk: [complex(x * inv_s2, 0.0) for x in init_spinor],
        +d_chk: [ep_chk * (x * inv_s2) for x in init_spinor],
    }

    cur0 = dict(s0)
    cur_comb = dict(comb)
    max_lin_err = 0.0

    # For interference, using translation invariance: psi_1(n, t) = psi_0(n + d, t), psi_2(n, t) = psi_0(n - d, t)
    d_stats = {
        d: {
            "d": d,
            "best_V_site": 0.0,
            "best_V_site_t": None,
            "best_V_site_n": None,
            "best_p_min": None,
            "best_p_max": None,
            "best_min_over_max": None,
            "best_V_comp": 0.0,
            "best_V_comp_t": None,
            "best_V_comp_n": None,
            "best_V_comp_a": None,
            "by_t": {},
        }
        for d in d_list
    }
    phis = [(2.0 * math.pi * m) / 72.0 for m in range(72)]
    phi_exps = [cmath.exp(1j * ph) for ph in phis]

    for t in range(1, T_max + 1):
        cur0 = step_chiral_complex(cur0, sparse_rows, P_diag)
        if t <= 25:
            cur_comb = step_chiral_complex(cur_comb, sparse_rows, P_diag)
            # Compare cur_comb with (shift(-d_chk, cur0) + ep_chk * shift(+d_chk, cur0)) / sqrt(2)
            all_n = set(cur_comb.keys()) | {n - d_chk for n in cur0} | {n + d_chk for n in cur0}
            for n in all_n:
                vc = cur_comb.get(n, [0j] * 32)
                v1 = cur0.get(n + d_chk, [0j] * 32)
                v2 = cur0.get(n - d_chk, [0j] * 32)
                for a in range(32):
                    lin_a = (v1[a] + ep_chk * v2[a]) * inv_s2
                    max_lin_err = max(max_lin_err, abs(vc[a] - lin_a))

        # Measure interference for d = 5, 10, 20 when t >= d
        for d in d_list:
            if t < d:
                continue
            # Overlap sites n where both cur0.get(n + d) and cur0.get(n - d) exist
            st = d_stats[d]
            t_best_V = 0.0
            t_best_n = None
            t_best_pmin = None
            t_best_pmax = None
            t_best_Vcomp = 0.0
            t_sweep_V = 0.0
            overlap_sites = 0

            # Only check n in [-(t-d), t-d] where both exist
            for n in range(-(t - d), t - d + 1):
                v1 = cur0.get(n + d)
                v2 = cur0.get(n - d)
                if v1 is None or v2 is None:
                    continue
                i1 = sum(z.real * z.real + z.imag * z.imag for z in v1)
                i2 = sum(z.real * z.real + z.imag * z.imag for z in v2)
                if i1 < 1e-10 or i2 < 1e-10:
                    continue
                overlap_sites += 1
                cross = sum(v1[a].conjugate() * v2[a] for a in range(32))
                c_abs = abs(cross)
                v_site = (2.0 * c_abs) / (i1 + i2)
                p_max = 0.5 * (i1 + i2 + 2.0 * c_abs)
                p_min = 0.5 * (i1 + i2 - 2.0 * c_abs)
                if v_site > t_best_V:
                    t_best_V = v_site
                    t_best_n = n
                    t_best_pmin = p_min
                    t_best_pmax = p_max
                    # Verify directly by 72-point phi sweep
                    vals = [0.5 * (i1 + i2 + 2.0 * (ep * cross).real) for ep in phi_exps]
                    t_sweep_V = (max(vals) - min(vals)) / (max(vals) + min(vals))

                for a in range(32):
                    a1 = v1[a].real * v1[a].real + v1[a].imag * v1[a].imag
                    a2 = v2[a].real * v2[a].real + v2[a].imag * v2[a].imag
                    if a1 > 1e-12 and a2 > 1e-12:
                        vc = (2.0 * math.sqrt(a1 * a2)) / (a1 + a2)
                        if vc > t_best_Vcomp:
                            t_best_Vcomp = vc
                            if vc > st["best_V_comp"]:
                                st["best_V_comp"] = vc
                                st["best_V_comp_t"] = t
                                st["best_V_comp_n"] = n
                                st["best_V_comp_a"] = a

            if t_best_V > st["best_V_site"]:
                st["best_V_site"] = t_best_V
                st["best_V_site_t"] = t
                st["best_V_site_n"] = t_best_n
                st["best_p_min"] = t_best_pmin
                st["best_p_max"] = t_best_pmax
                st["best_min_over_max"] = (t_best_pmin / t_best_pmax) if t_best_pmax > 0 else None

            if t in (d, 2 * d, 40, 60, 80) and overlap_sites > 0:
                st["by_t"][str(t)] = {
                    "t": t,
                    "overlap_sites": overlap_sites,
                    "V_site_max": round(t_best_V, 8),
                    "V_site_72phi_sweep": round(t_sweep_V, 8),
                    "n_at_max": t_best_n,
                    "p_min": t_best_pmin,
                    "p_max": t_best_pmax,
                    "V_comp_max": round(t_best_Vcomp, 8),
                }

    return {
        "init_label": init_label,
        "max_linearity_err_t1_25": max_lin_err,
        "by_d": {str(d): d_stats[d] for d in d_list},
    }


def main():
    t_all = time.time()
    d32 = build_and_verify_32d()
    geo = run_task2()

    UD_flt = d32["UD_flt"]
    U_flt = d32["U_flt"]
    gradings = d32["gradings"]

    # Initial states (all normalized to 1)
    init_e0 = [1.0 if a == 0 else 0.0 for a in range(32)]
    init_sym = [0.5 if a in (0, 1, 16, 17) else 0.0 for a in range(32)]
    # Uniform Pi_+ eigenstate for each grading
    def make_pi_plus_uniform(P_diag):
        inv_4 = 0.25  # 1 / sqrt(16)
        return [inv_4 if P_diag[a] == 1 else 0.0 for a in range(32)]

    # Verify sym is 50/50 Pi_+ / Pi_- for all three gradings
    for gname, P_diag in gradings.items():
        wp = sum(init_sym[a] ** 2 for a in range(32) if P_diag[a] == 1)
        wm = sum(init_sym[a] ** 2 for a in range(32) if P_diag[a] == -1)
        assert abs(wp - 0.5) < 1e-12 and abs(wm - 0.5) < 1e-12

    models = [
        ("5a_Z32", UD_flt, gradings["Z32"]),
        ("5b_PF32", UD_flt, gradings["PF32"]),
        ("5c_Z32_PF32", UD_flt, gradings["Z32_PF32"]),
        ("base_U9_Z32", U_flt[9], gradings["Z32"]),
        ("base_U5_PF32", U_flt[5], gradings["PF32"]),
    ]

    bloch_results = {}
    evolve_results = {}
    interf_results = {}

    for mname, coin_mat, P_diag in models:
        print(f"\n=== Model {mname} ===")
        bloch_results[mname] = bloch_analyze(coin_mat, P_diag, mname, n_k=401)
        sparse_rows = make_sparse_coin_rows(coin_mat)

        evolve_results[mname] = {}
        init_list = [
            ("basis_e0", init_e0),
            ("pi_plus_uniform", make_pi_plus_uniform(P_diag)),
            ("sym_50_50", init_sym),
        ]
        for ilab, ivec in init_list:
            evolve_results[mname][ilab] = evolve_and_measure(
                mname, sparse_rows, P_diag, ivec, ilab, geo["M2_2"], geo["M2_4"], T_max=250
            )

        interf_results[mname] = {}
        for ilab, ivec in [("basis_e0", init_e0), ("sym_50_50", init_sym)]:
            res_int = test_linearity_and_interference(
                mname, sparse_rows, P_diag, ivec, ilab, d_list=(5, 10, 20), T_max=80
            )
            interf_results[mname][ilab] = res_int
            for d_str in ("5", "10", "20"):
                ds = res_int["by_d"][d_str]
                print(
                    f"  [Interf {mname} | {ilab} | d={d_str}] lin_err={res_int['max_linearity_err_t1_25']:.2e}, "
                    f"V_site_max={ds['best_V_site']:.6f} (t={ds['best_V_site_t']}, n={ds['best_V_site_n']}, "
                    f"p_min/p_max={ds['best_min_over_max']:.2e}), V_comp_max={ds['best_V_comp']:.6f}"
                )

    # Strip heavy _by_n dict before JSON dump
    geo_out = {
        "lambda_lehmer": geo["lambda_lehmer"],
        "ln_lambda_lehmer": geo["ln_lambda_lehmer"],
        "M2_2": {k: v for k, v in geo["M2_2"].items() if k != "_by_n"},
        "M2_4": {k: v for k, v in geo["M2_4"].items() if k != "_by_n"},
    }

    total_time = round(time.time() - t_all, 3)
    out = {
        "meta": {
            "run": "run1577",
            "wave": "22B",
            "trial": 5,
            "phase": 1,
            "total_runtime_s": total_time,
        },
        "task1_32d": d32["info"],
        "task2_geodesics": geo_out,
        "task4b_bloch": bloch_results,
        "task4c_evolution": evolve_results,
        "task4d_interference": interf_results,
    }
    os.makedirs("<local-path>", exist_ok=True)
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDone! Total runtime: {total_time}s. Saved sims/run1577/results.json.")


if __name__ == "__main__":
    main()
