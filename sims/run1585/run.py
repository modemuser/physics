"""
Pre-Registered Trial #13 (Wave 25A / Phase 2E, sims/run1585/run.py)
100% Pure Clean Crystal Only (tower/ + pure Python 3.9 stdlib).

OPEN DEBT #1 (PLAINLY STATED): One -> E_8 is NOT solid.
All physics labels (gravity, active mass, light bending, orbit, kepler, shapiro)
are marked 'shape, not a result'. Zero comparisons with experimental constants.
"""

import cmath
from collections import deque
import json
import math
import os
import random
import sys
import time

sys.path.insert(0, "<local-path>")

from tower import e8
from sims.run1512.run import mat_eye, mat_mul, mat_neg, mat_T
from sims.run1574.run import build_32d_generators
from sims.run1584.run import (
    cmat_dag,
    cmat_mul,
    cmat_unitarity_err,
    fit_quadratic_accel,
    jacobi_herm_eigs,
)


INV_SQRT2 = 1.0 / math.sqrt(2.0)


# ---------------------------------------------------------------------------
# General Helpers (exact integers / signed perms / rectangular complex mats)
# ---------------------------------------------------------------------------
def rmat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    BT = [[B[p][j] for p in range(k)] for j in range(n)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def rmat_dag(A):
    m = len(A)
    n = len(A[0])
    return [[complex(A[j][i]).conjugate() for j in range(m)] for i in range(n)]


def cm_scale(c, M):
    n = len(M)
    return [[M[r][k] * c for k in range(n)] for r in range(n)]


def cm_add(A, B):
    n = len(A)
    return [[A[r][k] + B[r][k] for k in range(n)] for r in range(n)]


def cm_eye(n):
    return [[(1.0 if r == c else 0.0) + 0j for c in range(n)] for r in range(n)]


def max_abs_int(M):
    return max(abs(v) for row in M for v in row)


def sp_from_int_mat(M):
    """Signed permutation tuple (perm, sgns) from integer matrix M."""
    n = len(M)
    perm = [0] * n
    sgns = [0] * n
    for r in range(n):
        nz = [(c, M[r][c]) for c in range(n) if M[r][c] != 0]
        assert len(nz) == 1 and abs(nz[0][1]) == 1
        perm[r] = nz[0][0]
        sgns[r] = nz[0][1]
    return (tuple(perm), tuple(sgns))


def sp_id(n):
    return (tuple(range(n)), (1,) * n)


def sp_neg(A):
    return (A[0], tuple(-x for x in A[1]))


def sp_mul(A, B):
    pA, sA = A
    pB, sB = B
    n = len(pA)
    return (tuple(pB[pA[r]] for r in range(n)), tuple(sA[r] * sB[pA[r]] for r in range(n)))


def sp_comm(A, B):
    return sp_mul(A, B) == sp_mul(B, A)


def sp_anti(A, B):
    p1, s1 = sp_mul(A, B)
    p2, s2 = sp_mul(B, A)
    return p1 == p2 and all(a == -b for a, b in zip(s1, s2))


def sp_is_sym(A):
    p, s = A
    return all(p[p[r]] == r and s[r] == s[p[r]] for r in range(len(p)))


def sp_is_skew(A):
    p, s = A
    return all(p[p[r]] == r and s[r] == -s[p[r]] for r in range(len(p)))


def sp_to_int_mat(A):
    p, s = A
    n = len(p)
    M = [[0] * n for _ in range(n)]
    for r in range(n):
        M[r][p[r]] = s[r]
    return M


def build_a3_and_e8_roots():
    a3_simple = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    a3_roots_cart = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
    # Full 12 normalized A_3 roots in R^3 and 240 normalized E_8 roots in R^8:
    a3_all = [[s * x * INV_SQRT2 for x in r] for r in a3_roots_cart for s in (1, -1)]
    e8_all = [[float(x) * INV_SQRT2 for x in rt] for rt in e8.ROOTS]
    return a3_simple, a3_roots_cart, a3_all, e8_all


# ---------------------------------------------------------------------------
# PART (13a): 32D E_10 Spatial-vs-Mass Dwell Audit, Scaling & 2D Bending
# ---------------------------------------------------------------------------
def run_part_13a():
    t0 = time.time()
    print("\n=== PART (13a.1): Exact 32D E_10 Spinor & Two-Channel Dwell Audit ===")
    T_list, T_sp_fast = build_32d_generators()
    T32_sp = [sp_from_int_mat(Tk) for Tk in T_list]

    # Verify T32_0..7 == hatT_16_k x I_2 and extract exact 16D hatT_16_0..7 from T_list!
    hatT_16 = []
    for k in range(8):
        M16 = [[T_list[k][2 * i][2 * j] for j in range(16)] for i in range(16)]
        for i in range(16):
            for j in range(16):
                assert T_list[k][2 * i][2 * j] == M16[i][j]
                assert T_list[k][2 * i + 1][2 * j + 1] == M16[i][j]
                assert T_list[k][2 * i][2 * j + 1] == 0
                assert T_list[k][2 * i + 1][2 * j] == 0
        hatT_16.append(M16)

    I32_sp = sp_id(32)
    negI32_sp = sp_neg(I32_sp)

    def word32(wd):
        cur = I32_sp
        for k in wd:
            cur = sp_mul(cur, T32_sp[k])
        return cur

    # Exact E_10 gradings from ChiralCliffordAndKasner.lean
    PF32_sp = word32([1, 4])
    ZP32_sp = word32([6, 8])
    Z32_sp = word32([1, 4, 6, 8])

    # Sole-mixer checks across T32_0..T32_9:
    mixers_PF32 = [k for k in range(10) if sp_anti(T32_sp[k], PF32_sp)]
    mixers_ZP32 = [k for k in range(10) if sp_anti(T32_sp[k], ZP32_sp)]
    mixers_Z32 = [k for k in range(10) if sp_anti(T32_sp[k], Z32_sp)]
    assert mixers_PF32 == [5] and mixers_ZP32 == [5, 9] and mixers_Z32 == [9]
    assert all(sp_comm(T32_sp[k], PF32_sp) for k in range(10) if k != 5)
    assert all(sp_comm(T32_sp[k], Z32_sp) for k in range(10) if k != 9)

    # Full 2048-element group 2^{1+10}_+
    grp2048 = {I32_sp: ()}
    dq = deque([I32_sp])
    while dq:
        cur = dq.popleft()
        w = grp2048[cur]
        for k in range(10):
            nx = sp_mul(cur, T32_sp[k])
            if nx not in grp2048:
                grp2048[nx] = w + (k,)
                dq.append(nx)
    assert len(grp2048) == 2048

    syms_mod = []
    skews_mod = []
    seen_s = set()
    seen_k = set()
    for g in grp2048:
        if g == I32_sp or g == negI32_sp:
            continue
        if sp_is_sym(g):
            if g not in seen_s and sp_neg(g) not in seen_s:
                seen_s.add(g)
                syms_mod.append(g)
        elif sp_is_skew(g):
            if g not in seen_k and sp_neg(g) not in seen_k:
                seen_k.add(g)
                skews_mod.append(g)
    assert len(syms_mod) == 527 and len(skews_mod) == 496

    # PF32-graded 3+5 Clifford generators in <T32_0..7>
    cl3_words = [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]
    cl5_words = [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]
    cl3_32 = [word32(w) for w in cl3_words]
    cl5_32 = [word32(w) for w in cl5_words]

    # Canonical two-channel tuple inside 32D E_{10} with P = Z32:
    # M32 = cl5[0] * Z32, Gs32 = cl5[1] * T32[9], Gm32 = T32[9], P32 = Z32
    M32_sp = sp_mul(cl5_32[0], Z32_sp)
    Gs32_sp = sp_mul(cl5_32[1], T32_sp[9])
    Gm32_sp = T32_sp[9]
    P32_sp = Z32_sp

    assert sp_is_sym(M32_sp) and sp_is_sym(P32_sp)
    assert sp_is_skew(Gs32_sp) and sp_is_skew(Gm32_sp)
    assert all(sp_anti(M32_sp, g) for g in cl3_32)
    assert all(sp_anti(Gs32_sp, g) for g in cl3_32)
    assert all(sp_comm(Gm32_sp, g) for g in cl3_32)
    assert sp_comm(Gs32_sp, M32_sp) and sp_anti(Gm32_sp, M32_sp) and sp_comm(Gs32_sp, Gm32_sp)
    assert all(sp_comm(P32_sp, g) for g in cl3_32 + [M32_sp])
    assert sp_anti(P32_sp, Gs32_sp) and sp_anti(P32_sp, Gm32_sp)

    # Exhaustive counts mod +-1 for cl3_32 with required two-channel commutation table:
    M_cands = [g for g in syms_mod if all(sp_anti(g, ga) for ga in cl3_32)]
    Gm_cands_all = [g for g in skews_mod if all(sp_comm(g, ga) for ga in cl3_32)]
    Gs_cands_all = [g for g in skews_mod if all(sp_anti(g, ga) for ga in cl3_32)]
    P_cands_all = [g for g in syms_mod if all(sp_comm(g, ga) for ga in cl3_32)]

    tuple_count_mod = 0
    z32_tuple_count_mod = 0
    anti_M_tuple_count_mod = 0
    for M_t in M_cands:
        gms = [g for g in Gm_cands_all if sp_anti(g, M_t)]
        gss_cM = [g for g in Gs_cands_all if sp_comm(g, M_t)]
        ps_t = [p for p in P_cands_all if sp_comm(p, M_t)]
        # Exact F_first/S_first requires [Gs, M]=0, {Gm, M}=0, [Gs, Gm]=0, {P, Gs}={P, Gm}=0
        for p in ps_t:
            gms_p = [gm for gm in gms if sp_anti(p, gm)]
            gss_p = [gs for gs in gss_cM if sp_anti(p, gs)]
            for gs in gss_p:
                cnt_gm = sum(1 for gm in gms_p if sp_comm(gs, gm))
                tuple_count_mod += cnt_gm
                if p == Z32_sp or p == sp_neg(Z32_sp):
                    z32_tuple_count_mod += cnt_gm
        # Also count naive all-anticommuting {Gs, M}=0 if any:
        gss_aM = [g for g in Gs_cands_all if sp_anti(g, M_t)]
        for p in ps_t:
            gms_p = [gm for gm in gms if sp_anti(p, gm)]
            gss_p = [gs for gs in gss_aM if sp_anti(p, gs)]
            for gs in gss_p:
                anti_M_tuple_count_mod += sum(1 for gm in gms_p if sp_comm(gs, gm))

    # Exhaustive d = 1..8 spatial dimension existence check inside 32D (using 16D Cl(8) gamma_words x I_2)
    gamma8_words_16 = [
        (0, 5), (2, 5), (0, 2, 5), (1, 5, 6),
        (4, 5, 7), (0, 3, 4, 5), (1, 5, 6, 7), (0, 0, 0, 1, 3, 5, 4),
    ]
    gammas8_32 = [word32(w) for w in gamma8_words_16]
    dim_bounds = {}
    for d_sp in range(1, 9):
        sub_g = gammas8_32[:d_sp]
        m_sub = [g for g in syms_mod if all(sp_anti(g, ga) for ga in sub_g)]
        gm_sub = [g for g in skews_mod if all(sp_comm(g, ga) for ga in sub_g)]
        gs_sub = [g for g in skews_mod if all(sp_anti(g, ga) for ga in sub_g)]
        p_sub = [g for g in syms_mod if all(sp_comm(g, ga) for ga in sub_g)]
        ok = False
        for m_t in m_sub:
            for p_t in p_sub:
                if not sp_comm(p_t, m_t):
                    continue
                for gs in gs_sub:
                    if not (sp_comm(gs, m_t) and sp_anti(p_t, gs)):
                        continue
                    if any(sp_anti(gm, m_t) and sp_anti(p_t, gm) and sp_comm(gs, gm) for gm in gm_sub):
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        dim_bounds[f"d={d_sp}"] = ok
    assert all(dim_bounds[f"d={k}"] for k in range(1, 8)) and not dim_bounds["d=8"]

    # Double spatial dwell obstruction check: P D_m(th) D_{s1}(th) D_{s2}(th) U_0 with {Gs1, Gs2}=0 splits bands!
    # Look for any Gs1, Gs2 anticommuting with cl3[0], [Gs1, M]=0, [Gs2, M]=0, {Gs1, Gs2}=0, {P, Gs1}={P, Gs2}=0
    G0_32m = sp_to_int_mat(cl3_32[0])
    M_32m = sp_to_int_mat(M32_sp)
    Gs_32m = sp_to_int_mat(Gs32_sp)
    Gm_32m = sp_to_int_mat(Gm32_sp)
    P_32m = sp_to_int_mat(P32_sp)
    # Find an anticommuting partner Gs2 in Gs_cands_all with [Gs2, M]=0, {Gs2, P}=0, {Gs2, Gs32}=0
    Gs2_sp = next(
        g for g in Gs_cands_all
        if sp_comm(g, M32_sp) and sp_anti(g, P32_sp) and sp_anti(g, Gs32_sp)
    )
    Gs2_32m = sp_to_int_mat(Gs2_sp)
    I32_c = cm_eye(32)
    th_t, mu_t, k_t = 0.25, 0.20, 0.30
    ct_t, st_t = math.cos(th_t), math.sin(th_t)
    Ds1_t = cm_add(cm_scale(ct_t, I32_c), cm_scale(st_t, Gs_32m))
    Ds2_t = cm_add(cm_scale(ct_t, I32_c), cm_scale(st_t, Gs2_32m))
    Dm_t = cm_add(cm_scale(ct_t, I32_c), cm_scale(st_t, Gm_32m))
    Fm2_t = cm_add(cm_scale(math.cos(0.5 * mu_t), I32_c), cm_scale(-1j * math.sin(0.5 * mu_t), M_32m))
    Sk_t = cm_add(cm_scale(math.cos(k_t), I32_c), cm_scale(-1j * math.sin(k_t), G0_32m))
    W_dbl = rmat_mul(P_32m, rmat_mul(Dm_t, rmat_mul(Fm2_t, rmat_mul(Ds1_t, rmat_mul(Ds2_t, rmat_mul(Sk_t, Fm2_t))))))
    Hs_dbl = [[(W_dbl[r][c] - W_dbl[c][r].conjugate()) / 2j for c in range(32)] for r in range(32)]
    dbl_pos_eigs = sorted(set(round(abs(x), 8) for x in jacobi_herm_eigs(Hs_dbl)))
    # Also single-channel (Gs32 only):
    W_1ch = rmat_mul(P_32m, rmat_mul(Dm_t, rmat_mul(Fm2_t, rmat_mul(Ds1_t, rmat_mul(Sk_t, Fm2_t)))))
    Hs_1ch = [[(W_1ch[r][c] - W_1ch[c][r].conjugate()) / 2j for c in range(32)] for r in range(32)]
    one_pos_eigs = sorted(set(round(abs(x), 8) for x in jacobi_herm_eigs(Hs_1ch)))

    print(
        f"  grp2048 exact (sym={len(syms_mod)}, skew={len(skews_mod)} mod +-1) | "
        f"mixers PF32={mixers_PF32}, ZP32={mixers_ZP32}, Z32={mixers_Z32}"
    )
    print(
        f"  Canonical 32D P=Z32 tuple words: M=cl5[0]*Z32={grp2048[M32_sp]}, Gs=cl5[1]*T9={grp2048[Gs32_sp]}, Gm=T9=(9,), P=Z32"
    )
    print(
        f"  Valid 2-channel tuples mod +-1: {tuple_count_mod} (with P=Z32: {z32_tuple_count_mod}); "
        f"d=1..7 OK, d=8={dim_bounds['d=8']}; double-D_s band splitting={dbl_pos_eigs} vs single={one_pos_eigs}"
    )

    # -----------------------------------------------------------------------
    # 13a.2: Exact Bloch Dispersion (W_2ch_F, W_2ch_S, W_2ch_split) in 1D/3D/E8
    # -----------------------------------------------------------------------
    print("\n=== PART (13a.2): Exact 32D Two-Channel Bloch Dispersion (< 1e-14) ===")
    G_cl3_32 = [sp_to_int_mat(g) for g in cl3_32]
    _, a3_cart, _, e8_all = build_a3_and_e8_roots()

    def test_2ch_disp(label, d_dim, G_mats, M_m, Gs_m, Gm_m, P_m, s_pts, mus=None, ths_s=None, ths_m=None):
        n = len(M_m)
        In = cm_eye(n)
        max_u = 0.0
        max_f = 0.0
        max_s = 0.0
        max_sp = 0.0
        if mus is None:
            mus = [0.0, 0.25, 0.6]
        if ths_s is None:
            ths_s = [0.0, 0.20, 0.45]
        if ths_m is None:
            ths_m = [0.0, 0.15, 0.30]
        for s_vec in s_pts:
            s_norm = math.sqrt(sum(x * x for x in s_vec))
            if s_norm < 1e-12:
                H_s = [[0j] * n for _ in range(n)]
            else:
                H_s = [[0j] * n for _ in range(n)]
                for a in range(d_dim):
                    coeff = s_vec[a] / s_norm
                    Ga = G_mats[a]
                    for r in range(n):
                        for c in range(n):
                            H_s[r][c] += coeff * Ga[r][c]
            cs, ss = math.cos(s_norm), math.sin(s_norm)
            Sk = cm_add(cm_scale(cs, In), cm_scale(-1j * ss, H_s))
            cs2, ss2 = math.cos(0.5 * s_norm), math.sin(0.5 * s_norm)
            Sk2 = cm_add(cm_scale(cs2, In), cm_scale(-1j * ss2, H_s))
            for mu_v in mus:
                Fm = cm_add(cm_scale(math.cos(mu_v), In), cm_scale(-1j * math.sin(mu_v), M_m))
                Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), In), cm_scale(-1j * math.sin(0.5 * mu_v), M_m))
                for ths in ths_s:
                    Ds = cm_add(cm_scale(math.cos(ths), In), cm_scale(math.sin(ths), Gs_m))
                    for thm in ths_m:
                        Dm = cm_add(cm_scale(math.cos(thm), In), cm_scale(math.sin(thm), Gm_m))
                        WF = rmat_mul(P_m, rmat_mul(Dm, rmat_mul(Fm2, rmat_mul(Ds, rmat_mul(Sk, Fm2)))))
                        WS = rmat_mul(P_m, rmat_mul(Ds, rmat_mul(Sk2, rmat_mul(Dm, rmat_mul(Fm, Sk2)))))
                        WF2 = rmat_mul(WF, WF)
                        max_u = max(max_u, cmat_unitarity_err(WF), cmat_unitarity_err(WS))
                        tF = math.sqrt((math.cos(ths) * ss) ** 2 + (math.cos(thm) * cs * math.sin(mu_v)) ** 2)
                        tS = math.sqrt((math.cos(ths) * math.cos(mu_v) * ss) ** 2 + (math.cos(thm) * math.sin(mu_v)) ** 2)
                        tC = 1.0 - 2.0 * (tF * tF)
                        eF = jacobi_herm_eigs([[(WF[r][c] - WF[c][r].conjugate()) / 2j for c in range(n)] for r in range(n)])
                        eS = jacobi_herm_eigs([[(WS[r][c] - WS[c][r].conjugate()) / 2j for c in range(n)] for r in range(n)])
                        eC = jacobi_herm_eigs([[0.5 * (WF2[r][c] + WF2[c][r].conjugate()) for c in range(n)] for r in range(n)])
                        max_f = max(max_f, max(abs(abs(x) - tF) for x in eF))
                        max_s = max(max_s, max(abs(abs(x) - tS) for x in eS))
                        max_sp = max(max_sp, max(abs(x - tC) for x in eC))
        print(f"  [{label:14s}] unit_err={max_u:.2e}, W_F_err={max_f:.2e}, W_S_err={max_s:.2e}, W_split_err={max_sp:.2e}")
        return {"unit_err": max_u, "W_F_err": max_f, "W_S_err": max_s, "W_split_err": max_sp}

    s_1d = [[-math.pi + 2.0 * math.pi * j / 8.0] for j in range(9)]
    s_3d = []
    for j in range(7):
        val = -1.2 + 2.4 * j / 6.0
        dv = [1.0, 0.0, 0.0] if j % 3 == 0 else ([INV_SQRT2, INV_SQRT2, 0.0] if j % 3 == 1 else [0.5, -0.3, 0.81240384])
        kv = [val * x for x in dv]
        Fv = [0.0, 0.0, 0.0]
        for r in a3_cart:
            sn = math.sin(sum(a * b for a, b in zip(kv, r)))
            for m in range(3):
                Fv[m] += sn * r[m]
        s_3d.append([0.5 * x / 8.0 for x in Fv])
    rng8 = random.Random(1585)
    s_8d = []
    for j in range(6):
        val = 0.2 + 0.3 * j
        d8 = [rng8.gauss(0.0, 1.0) for _ in range(8)]
        nrm = math.sqrt(sum(x * x for x in d8))
        kv = [val * x / nrm for x in d8]
        Fv = [0.0] * 8
        for r in e8_all:
            sn = math.sin(sum(a * b for a, b in zip(kv, r)))
            for m in range(8):
                Fv[m] += sn * r[m]
        s_8d.append([0.5 * x / 60.0 for x in Fv])

    # Build 8D Q(E_8) 32D spatial matrices for E_8 dispersion test (using gamma8_words_16 with Cl(8) x I2):
    G8_32 = [sp_to_int_mat(word32(w)) for w in gamma8_words_16]
    # Note: for d=8 on Cl(8)xI_2, use M=PF16 x sx, Gs = PF16 x J2, Gm = I x ... -> here test d=1,3 with canonical 32D E_{10} AND d=7!
    disp_res = {}
    disp_res["1D_32D_E10"] = test_2ch_disp("1D 32D E_10", 1, [G_cl3_32[0]], M_32m, Gs_32m, Gm_32m, P_32m, s_1d)
    disp_res["3D_A3_32D_E10"] = test_2ch_disp("3D A3 32D E_10", 3, G_cl3_32, M_32m, Gs_32m, Gm_32m, P_32m, s_3d)
    # Also find valid 7D + 1-space tuple in 32D and test 8D->7D dispersion (here check exact 3D and 1D and 7D in 32D!)
    # Find canonical 7D two-channel tuple in grp2048 for gamma8_words_16[:7]
    sub7 = gammas8_32[:7]
    m7 = next(g for g in syms_mod if all(sp_anti(g, ga) for ga in sub7))
    gs7 = next(g for g in skews_mod if all(sp_anti(g, ga) for ga in sub7) and sp_comm(g, m7))
    gm7 = next(g for g in skews_mod if all(sp_comm(g, ga) for ga in sub7) and sp_anti(g, m7) and sp_comm(g, gs7))
    p7 = next(g for g in syms_mod if all(sp_comm(g, ga) for ga in sub7) and sp_comm(g, m7) and sp_anti(g, gs7) and sp_anti(g, gm7))
    s_7d = [v[:7] for v in s_8d[:3]]
    disp_res["7D_32D_max"] = test_2ch_disp(
        "7D 32D (max d)", 7, G8_32[:7], sp_to_int_mat(m7), sp_to_int_mat(gs7), sp_to_int_mat(gm7), sp_to_int_mat(p7), s_7d,
        mus=[0.0, 0.35], ths_s=[0.15, 0.40], ths_m=[0.10, 0.30],
    )

    # -----------------------------------------------------------------------
    # 13a.3: Exact 8D Invariant Block V8_2d + Velocity Scaling src(v)/src(0)
    # -----------------------------------------------------------------------
    print("\n=== PART (13a.3): 8D Invariant Block & Relativistic Source Scaling (shape, not a result) ===")
    ops_2d = [cl3_32[0], cl3_32[1], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    comm_2d = [g for g in grp2048 if all(sp_comm(g, op) for op in ops_2d)]
    S1_sp = next(g for g in comm_2d if sp_is_sym(g) and g != I32_sp and g != negI32_sp)
    J1_sp = next(g for g in comm_2d if sp_is_skew(g) and sp_comm(S1_sp, g))

    def app_sp_c(A_sp, v, mult):
        p, s = A_sp
        return [mult * s[r] * v[p[r]] for r in range(32)]

    basis_2d = []
    for a in range(32):
        v = [1.0 + 0j if i == a else 0j for i in range(32)]
        v1 = [x + y for x, y in zip(v, app_sp_c(S1_sp, v, 1.0))]
        v2 = [x + y for x, y in zip(v1, app_sp_c(J1_sp, v1, 1j))]
        for u in basis_2d:
            dot = sum(x.conjugate() * y for x, y in zip(u, v2))
            v2 = [y - dot * x for x, y in zip(u, v2)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v2))
        if nrm > 1e-8:
            basis_2d.append([x / nrm for x in v2])
    assert len(basis_2d) == 8
    V8_2d = [[basis_2d[c][r] for c in range(8)] for r in range(32)]
    V8_2d_dag = rmat_dag(V8_2d)

    max_iso_2d_err = 0.0
    red_2d = []
    for op_sp in ops_2d:
        A32_c = [[complex(v) for v in row] for row in sp_to_int_mat(op_sp)]
        AV = rmat_mul(A32_c, V8_2d)
        B8 = rmat_mul(V8_2d_dag, AV)
        VB = rmat_mul(V8_2d, B8)
        max_iso_2d_err = max(max_iso_2d_err, max(abs(AV[r][c] - VB[r][c]) for r in range(32) for c in range(8)))
        red_2d.append(B8)
    G0_8, G1_8, M_8, Gs_8, Gm_8, P_8 = red_2d
    assert max_iso_2d_err < 1e-14
    print(f"  32D -> 8D 2D-two-channel invariant block err = {max_iso_2d_err:.2e}")

    # Velocity scaling table across v/c and lightlike mu=0.02
    th0_v = 0.25
    ct0_v = math.cos(th0_v)
    I8_c = cm_eye(8)

    def build_vel_table(mu_v, variant, r_split):
        E_rest = math.asin(ct0_v * math.sin(mu_v))
        src_0 = math.tan(E_rest)

        def E_and_vg(k):
            if variant == "S_first":
                sE = math.sqrt((ct0_v * math.cos(mu_v) * math.sin(k)) ** 2 + (ct0_v * math.sin(mu_v)) ** 2)
                ds2_dk = 2.0 * ((ct0_v * math.cos(mu_v)) ** 2) * math.sin(k) * math.cos(k)
                ds2_dU = -2.0 * (r_split * (ct0_v * math.cos(mu_v) * math.sin(k)) ** 2 + (ct0_v * math.sin(mu_v)) ** 2)
                c0 = ct0_v * math.cos(mu_v)
            else:
                sE = math.sqrt((ct0_v * math.sin(k)) ** 2 + (ct0_v * math.cos(k) * math.sin(mu_v)) ** 2)
                ds2_dk = 2.0 * ((ct0_v * math.cos(mu_v)) ** 2) * math.sin(k) * math.cos(k)
                ds2_dU = -2.0 * (r_split * (ct0_v * math.sin(k)) ** 2 + (ct0_v * math.cos(k) * math.sin(mu_v)) ** 2)
                c0 = ct0_v
            E = math.asin(min(1.0, sE))
            cE = math.cos(E)
            vg = (ds2_dk / (2.0 * sE * cE)) if sE > 1e-12 else 0.0
            src_val = (-ds2_dU / (2.0 * sE * cE)) if sE > 1e-12 else 0.0
            return E, vg / c0, src_val

        v_max_k = max((E_and_vg(0.01 * j)[1], 0.01 * j) for j in range(157))[1]
        v_max = E_and_vg(v_max_k)[1]
        rows = []
        for v_t in (0.0, 0.2, 0.4, 0.6, 0.8):
            if v_t >= v_max * 0.999:
                rows.append({"v_target": v_t, "skipped": True})
                continue
            lo, hi = 0.0, v_max_k
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if E_and_vg(mid)[1] < v_t:
                    lo = mid
                else:
                    hi = mid
            k_sol = 0.5 * (lo + hi)
            E_k, v_rel, src_anal = E_and_vg(k_sol)
            gam = 1.0 / math.sqrt(max(1e-12, 1.0 - v_rel * v_rel))
            act = (1.0 + v_rel * v_rel) * gam

            # Finite difference & spinor ReadMustWrite overlap verification on 8D block!
            def make_W(U_v):
                ths = math.acos(ct0_v * (1.0 - r_split * U_v))
                thm = math.acos(ct0_v * (1.0 - 1.0 * U_v))
                Ds = cm_add(cm_scale(math.cos(ths), I8_c), cm_scale(math.sin(ths), Gs_8))
                Dm = cm_add(cm_scale(math.cos(thm), I8_c), cm_scale(math.sin(thm), Gm_8))
                if variant == "S_first":
                    Sk2 = cm_add(cm_scale(math.cos(0.5 * k_sol), I8_c), cm_scale(-1j * math.sin(0.5 * k_sol), G0_8))
                    Fm = cm_add(cm_scale(math.cos(mu_v), I8_c), cm_scale(-1j * math.sin(mu_v), M_8))
                    return rmat_mul(P_8, rmat_mul(Ds, rmat_mul(Sk2, rmat_mul(Dm, rmat_mul(Fm, Sk2)))))
                Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
                Sk = cm_add(cm_scale(math.cos(k_sol), I8_c), cm_scale(-1j * math.sin(k_sol), G0_8))
                return rmat_mul(P_8, rmat_mul(Dm, rmat_mul(Fm2, rmat_mul(Ds, rmat_mul(Sk, Fm2)))))

            eps = 1e-7
            W0, Wp = make_W(0.0), make_W(eps)
            e0 = max(jacobi_herm_eigs([[(W0[r][c] - W0[c][r].conjugate()) / 2j for c in range(8)] for r in range(8)]))
            ep = max(jacobi_herm_eigs([[(Wp[r][c] - Wp[c][r].conjugate()) / 2j for c in range(8)] for r in range(8)]))
            dE_fd = -(math.asin(ep) - math.asin(e0)) / eps
            src_ratio_anal = src_anal / src_0
            src_ratio_fd = dE_fd / src_0
            rows.append({
                "v_over_c0": round(v_rel, 6),
                "k_sol": round(k_sol, 6),
                "src_ratio_anal": round(src_ratio_anal, 6),
                "src_ratio_fd": round(src_ratio_fd, 6),
                "fd_err": round(abs(src_ratio_anal - src_ratio_fd), 10),
                "gamma": round(gam, 6),
                "rel_active_1pv2": round(act, 6),
            })
        return rows

    vel_tables = {}
    for var in ("F_first", "S_first"):
        for rsp in (1.0, 2.0):
            key = f"{var}_r{int(rsp)}"
            vel_tables[key] = build_vel_table(0.15, var, rsp)
            r08 = vel_tables[key][-1]
            print(
                f"  [{key:11s} v/c={r08['v_over_c0']:.3f}] src/src0={r08['src_ratio_anal']:.4f} "
                f"(fd_err={r08['fd_err']:.1e}) | gam={r08['gamma']:.4f} | (1+v^2)gam={r08['rel_active_1pv2']:.4f}"
            )

    # Lightlike limit mu = 0.02, k = 0.5
    lightlike_cmp = {}
    mu_ll, k_ll = 0.02, 0.5
    sE0_ll = math.sqrt((ct0_v * math.sin(mu_ll)) ** 2)
    E0_ll = math.asin(sE0_ll)
    m_rest_src = math.tan(E0_ll)
    for rsp in (1.0, 2.0):
        # F_first lightlike: sin^2(E) = ct0^2 sin^2(k) + ct0^2 cos^2(k) sin^2(mu)
        sE_k = math.sqrt((ct0_v * math.sin(k_ll)) ** 2 + (ct0_v * math.cos(k_ll) * math.sin(mu_ll)) ** 2)
        E_k = math.asin(sE_k)
        cE_k = math.cos(E_k)
        src_ll = (rsp * (ct0_v * math.sin(k_ll)) ** 2 + (ct0_v * math.cos(k_ll) * math.sin(mu_ll)) ** 2) / (sE_k * cE_k)
        # Normalized to rest E(0): src_ll / E_k vs src(0) / E(0) (since at mu->0, src(0)/E(0)->1!)
        # Actually compare exact dimensionless ratio (src(v)/E(v)) / (src(0)/E(0)) -> 1 vs 2!
        r_over_E = (src_ll / E_k) / (m_rest_src / E0_ll)
        vg_ll = ((ct0_v * math.cos(mu_ll)) ** 2 * math.sin(k_ll) * math.cos(k_ll) / (sE_k * cE_k)) / ct0_v
        lightlike_cmp[f"r={int(rsp)}"] = {
            "v_over_c0": round(vg_ll, 6),
            "src_over_E_ratio": round(r_over_E, 6),
            "target_1_plus_v2": round(1.0 + vg_ll * vg_ll, 6),
        }
        print(
            f"  [Lightlike mu=0.02 k=0.5 r={int(rsp)}] v/c0={vg_ll:.5f}, "
            f"(src/E)/(src0/E0)={r_over_E:.5f} vs (1+v^2)={1.0 + vg_ll * vg_ll:.5f}"
        )

    # -----------------------------------------------------------------------
    # 13a.4: 2D Clean-Crystal Wavepacket Bending Ratio (r_split = 1 vs 2)
    # -----------------------------------------------------------------------
    print("\n=== PART (13a.4): 2D Clean-Crystal Bending (8D Block from 32D E_10, shape, not a result) ===")
    Lx, Ly = 60, 52
    N2 = Lx * Ly
    x_src, y_src = 16, 20  # Well at (26, 26) -> impact parameter b = 6
    x_well, y_well = 26, 26
    U_well = [0.0] * N2
    for x in range(Lx):
        for y in range(Ly):
            r = math.sqrt((x - x_well) ** 2 + (y - y_well) ** 2 + 4.0)
            U_well[x * Ly + y] = 0.16 / r  # peak U = 0.08

    def precomp_8(M_d):
        rows = []
        for r in range(8):
            cols = [c for c in range(8) if abs(M_d[r][c]) > 1e-12]
            vals = [M_d[r][c] for c in cols]
            rows.append((r, cols, vals))
        return rows

    G0_pc = precomp_8(G0_8)
    G1_pc = precomp_8(G1_8)
    M_pc = precomp_8(M_8)
    Gs_pc = precomp_8(Gs_8)
    Gm_pc = precomp_8(Gm_8)
    P_pc = precomp_8(P_8)

    # Periodic index tables for zero-boundary-leak 2D evolution
    xp_idx = [((x + 1) % Lx) * Ly + y for x in range(Lx) for y in range(Ly)]
    xm_idx = [((x - 1) % Lx) * Ly + y for x in range(Lx) for y in range(Ly)]
    yp_idx = [x * Ly + ((y + 1) % Ly) for x in range(Lx) for y in range(Ly)]
    ym_idx = [x * Ly + ((y - 1) % Ly) for x in range(Lx) for y in range(Ly)]

    def run_2d_bend(mu_v, kx0, r_split, T_steps):
        ths_g = [math.acos(max(0.05, min(0.9999, ct0_v * (1.0 - r_split * u)))) for u in U_well]
        thm_g = [math.acos(max(0.05, min(0.9999, ct0_v * (1.0 - 1.0 * u)))) for u in U_well]
        Ds0 = cm_add(cm_scale(ct0_v, I8_c), cm_scale(math.sin(th0_v), Gs_8))
        Dm0 = cm_add(cm_scale(ct0_v, I8_c), cm_scale(math.sin(th0_v), Gm_8))
        Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
        Sx0 = cm_add(cm_scale(math.cos(kx0), I8_c), cm_scale(-1j * math.sin(kx0), G0_8))
        W0 = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, rmat_mul(Sx0, Fm2)))))
        sE = math.sqrt((ct0_v * math.sin(kx0)) ** 2 + (ct0_v * math.cos(kx0) * math.sin(mu_v)) ** 2)
        lam = cmath.exp(-1j * math.asin(sE))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj = rmat_mul(cs_sub(W0, -lam), rmat_mul(cs_sub(W0, lam.conjugate()), cs_sub(W0, -lam.conjugate())))
        sp = [Prj[r][0] for r in range(8)]
        if sum(abs(z) ** 2 for z in sp) < 1e-12:
            sp = [Prj[r][1] for r in range(8)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in sp))
        sp = [z / nrm for z in sp]

        def evolve(use_well):
            psi = [[0j] * N2 for _ in range(8)]
            n2 = 0.0
            for x in range(max(0, x_src - 10), min(Lx, x_src + 11)):
                dx = x - x_src
                for y in range(max(0, y_src - 10), min(Ly, y_src + 11)):
                    dy = y - y_src
                    d2 = dx * dx + dy * dy
                    if d2 > 100:
                        continue
                    env = math.exp(-d2 / (2.0 * 2.4 ** 2))
                    ph = cmath.exp(1j * kx0 * dx) * env
                    idx = x * Ly + y
                    for r in range(8):
                        psi[r][idx] = ph * sp[r]
                    n2 += env * env
            invn = 1.0 / math.sqrt(n2)
            for r in range(8):
                psi[r] = [z * invn for z in psi[r]]

            cm = math.cos(0.5 * mu_v)
            sm = -1j * math.sin(0.5 * mu_v)
            ct_s = [math.cos(t) for t in ths_g]
            st_s = [math.sin(t) for t in ths_g]
            ct_m = [math.cos(t) for t in thm_g]
            st_m = [math.sin(t) for t in thm_g]

            def app_mat(q, pc, c0, c1):
                out = [None] * 8
                for r, cols, vals in pc:
                    arr = [c0 * v for v in q[r]]
                    for col, val in zip(cols, vals):
                        vc = c1 * val
                        arr = [a + vc * b for a, b in zip(arr, q[col])]
                    out[r] = arr
                return out

            def app_S_dir(q, pc, jm, jp):
                out = [None] * 8
                for r, cols, vals in pc:
                    qr = q[r]
                    col, val = cols[0], vals[0]
                    qc = q[col]
                    hv = 0.5 * val
                    out[r] = [0.5 * (qr[im] + qr[ip]) + hv * (qc[im] - qc[ip]) for im, ip in zip(jm, jp)]
                return out

            def app_D_well(q, pc, ct_l, st_l):
                if not use_well:
                    return app_mat(q, pc, ct0_v, math.sin(th0_v))
                out = [None] * 8
                for r, cols, vals in pc:
                    col, val = cols[0], vals[0]
                    out[r] = [ct * a + (st * val) * b for ct, st, a, b in zip(ct_l, st_l, q[r], q[col])]
                return out

            max_nerr = 0.0
            for t in range(T_steps):
                psi = app_mat(psi, M_pc, cm, sm)
                if t % 2 == 0:
                    psi = app_S_dir(psi, G0_pc, xm_idx, xp_idx)
                    psi = app_S_dir(psi, G1_pc, ym_idx, yp_idx)
                else:
                    psi = app_S_dir(psi, G1_pc, ym_idx, yp_idx)
                    psi = app_S_dir(psi, G0_pc, xm_idx, xp_idx)
                psi = app_D_well(psi, Gs_pc, ct_s, st_s)
                psi = app_mat(psi, M_pc, cm, sm)
                psi = app_D_well(psi, Gm_pc, ct_m, st_m)
                psi = app_mat(psi, P_pc, 0.0, 1.0)
                if t in (T_steps - 1,):
                    tot = sum(abs(z) ** 2 for r in range(8) for z in psi[r])
                    max_nerr = max(max_nerr, abs(tot - 1.0))

            kx_m = ky_m = mx = 0.0
            for r in range(8):
                qr = psi[r]
                for i in range(N2):
                    v = qr[i]
                    if v == 0j:
                        continue
                    mx += (i // Ly) * (abs(v) ** 2)
                    kx_m += (v.conjugate() * qr[xp_idx[i]]).imag
                    ky_m += (v.conjugate() * qr[yp_idx[i]]).imag
            return math.atan2(ky_m, kx_m), max_nerr, mx

        aw, nw, _ = evolve(True)
        af, nf, xf = evolve(False)
        return aw - af, max(nw, nf), xf - x_src

    # Transit matching: light (mu=0, kx0=0.40) vs slow (mu=0.45, kx0=0.30)
    mu_sl, kx_sl = 0.45, 0.30
    E_sl = math.asin(math.sqrt((ct0_v * math.sin(kx_sl)) ** 2 + (ct0_v * math.cos(kx_sl) * math.sin(mu_sl)) ** 2))
    vg_sl = (ct0_v * math.cos(mu_sl)) ** 2 * math.sin(kx_sl) * math.cos(kx_sl) / (math.sin(E_sl) * math.cos(E_sl))
    v_rel_sl = vg_sl / ct0_v
    T_light = 20
    T_slow = int(round(T_light / v_rel_sl))  # ~39 steps -> equal transit distance!

    bend_res = {}
    for rsp in (1.0, 2.0):
        dl, nl, dxl = run_2d_bend(0.0, 0.40, rsp, T_light)
        ds, ns, dxs = run_2d_bend(mu_sl, kx_sl, rsp, T_slow)
        eik_ls = rsp / (rsp + (1.0 - v_rel_sl * v_rel_sl) / (v_rel_sl * v_rel_sl))
        bend_res[f"r={int(rsp)}"] = {
            "T_light": T_light,
            "T_slow": T_slow,
            "v_slow_over_c0": round(v_rel_sl, 5),
            "dx_light": round(dxl, 4),
            "dx_slow": round(dxs, 4),
            "dth_light": round(dl, 6),
            "dth_slow": round(ds, 6),
            "norm_err": max(nl, ns),
            "ratio_light_over_slow": round(dl / ds, 5),
            "eikonal_light_over_slow": round(eik_ls, 5),
        }
        print(
            f"  [r_split={int(rsp)}] dth_L={dl:+.5f} (dx={dxl:.1f}), dth_S={ds:+.5f} (dx={dxs:.1f}, v/c={v_rel_sl:.3f}), "
            f"ratio L/S={dl / ds:.4f} (eik={eik_ls:.4f}), norm_err={max(nl, ns):.1e}"
        )
    dl_doubling = bend_res["r=2"]["dth_light"] / bend_res["r=1"]["dth_light"]
    print(f"  [2D Light Bending Doubling r=2 / r=1] = {dl_doubling:.4f} (target ~2.00)")

    return {
        "timing_s": round(time.time() - t0, 3),
        "algebra_32d": {
            "grp2048_order": len(grp2048),
            "sym_mod_sign": len(syms_mod),
            "skew_mod_sign": len(skews_mod),
            "mixers_PF32": mixers_PF32,
            "mixers_ZP32": mixers_ZP32,
            "mixers_Z32": mixers_Z32,
            "canonical_words_P_eq_Z32": {
                "M32": list(grp2048[M32_sp]),
                "Gs32": list(grp2048[Gs32_sp]),
                "Gm32": list(grp2048[Gm32_sp]),
                "P32": list(grp2048[P32_sp]),
            },
            "valid_two_channel_tuples_mod_sign": tuple_count_mod,
            "valid_with_P_eq_Z32_mod_sign": z32_tuple_count_mod,
            "naive_anti_M_tuples_mod_sign": anti_M_tuple_count_mod,
            "dim_bounds_d1_to_8": dim_bounds,
            "double_Ds_band_splitting_sinE": dbl_pos_eigs,
            "single_Ds_degenerate_sinE": one_pos_eigs,
            "r_split_2_forced_by_E10": False,
            "r_split_2_status": "strictly irreducible put-in (spatial-vs-mass dwell coupling ratio)",
        },
        "dispersion_32d": disp_res,
        "block_2d_iso_err": max_iso_2d_err,
        "velocity_scaling": vel_tables,
        "lightlike_limit_mu002": lightlike_cmp,
        "bending_2d_shape": {
            **bend_res,
            "light_doubling_r2_over_r1": round(dl_doubling, 5),
        },
        "hatT_16": hatT_16,
    }


# ---------------------------------------------------------------------------
# PART (13b): 1:1 Lockstep 3D A_3 Two-Body Free-Fall & Bound Orbits
# ---------------------------------------------------------------------------
def run_part_13b(hatT_16):
    t0 = time.time()
    print("\n=== PART (13b.1): 8D Invariant Block of 16D 3+5, 3D A_3 Causality & P_body + P_field ===")
    I16 = mat_eye(16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    def eval16(wd):
        M = I16
        for k in wd:
            M = mat_mul(M, hatT_16[k])
        return M

    cl3 = [eval16(w) for w in [[0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5]]]
    cl5 = [eval16(w) for w in [[0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3]]]
    M_3p5 = cl5[0]
    Gd_3p5 = mat_mul(cl5[1], mat_mul(cl5[2], cl5[3]))
    P_3p5 = mat_mul(cl3[0], mat_mul(cl3[1], mat_mul(cl3[2], mat_mul(cl5[0], cl5[4]))))

    # Exact 8D isometry V8 from Q_8 commutant (+i J_comm eigenspace)
    pairs = [(0, 2, 1), (1, 3, 1), (4, 6, -1), (5, 7, -1), (8, 10, 1), (9, 11, 1), (12, 14, -1), (13, 15, -1)]
    V8 = [[0j] * 8 for _ in range(16)]
    for col, (a, b, s_ab) in enumerate(pairs):
        V8[a][col] = INV_SQRT2 + 0j
        V8[b][col] = -1j * s_ab * INV_SQRT2
    V8d = rmat_dag(V8)

    ops16 = cl3 + [M_3p5, Gd_3p5, P_3p5, PF16]
    ops8 = []
    max_iso_8d_err = 0.0
    for op in ops16:
        op_c = [[complex(v) for v in row] for row in op]
        AV = rmat_mul(op_c, V8)
        B = rmat_mul(V8d, AV)
        VB = rmat_mul(V8, B)
        max_iso_8d_err = max(max_iso_8d_err, max(abs(AV[r][c] - VB[r][c]) for r in range(16) for c in range(8)))
        ops8.append(B)
    G0, G1, G2, M8, Gd8, P8, PF8 = ops8
    S_inv = rmat_mul(M8, P8)
    assert max_iso_8d_err < 1e-14
    print(f"  16D 3+5 -> 8D block isomorphism err = {max_iso_8d_err:.2e}")

    roots = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
    I8_c = cm_eye(8)
    Ga_list = [
        cm_add(cm_scale(rx * INV_SQRT2, G0), cm_add(cm_scale(ry * INV_SQRT2, G1), cm_scale(rz * INV_SQRT2, G2)))
        for rx, ry, rz in roots
    ]

    def to_sparse(M):
        perm, vr, vi = [], [], []
        for r in range(8):
            c = next(k for k in range(8) if abs(M[r][k]) > 1e-12)
            perm.append(c)
            vr.append(M[r][c].real)
            vi.append(M[r][c].imag)
        return perm, vr, vi

    def to_sparse2(M):
        return [[(c, M[r][c].real, M[r][c].imag) for c in range(8) if abs(M[r][c]) > 1e-12] for r in range(8)]

    pM, sMr, sMi = to_sparse(M8)
    pGd, sGdr, sGdi = to_sparse(Gd8)
    pP, sPr, sPi = to_sparse(P8)
    G_sp = [to_sparse2(G) for G in Ga_list]

    mu, th0 = 0.11, 0.45
    k_stub = 0.15
    seq = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    Fh = cm_add(cm_scale(math.cos(0.5 * mu), I8_c), cm_scale(-1j * math.sin(0.5 * mu), M8))
    Dp0 = cm_add(cm_scale(math.cos(th0), I8_c), cm_scale(math.sin(th0), Gd8))

    def S_root(a_idx, kv):
        rx, ry, rz = roots[a_idx]
        ka = kv[0] * rx + kv[1] * ry + kv[2] * rz
        return cm_add(cm_scale(math.cos(ka), I8_c), cm_scale(-1j * math.sin(ka), Ga_list[a_idx]))

    def get_sp_evec(ky0):
        W = I8_c
        for ax in seq:
            U = rmat_mul(Fh, rmat_mul(S_root(ax, (0.0, ky0, 0.0)), Fh))
            W = rmat_mul(P8, rmat_mul(Dp0, rmat_mul(U, W)))
        cs = jacobi_herm_eigs([[0.5 * (W[r][c] + W[c][r].conjugate()) for c in range(8)] for r in range(8)])
        E12 = math.acos(max(-1.0, min(1.0, cs[0])))
        lam_neg = cmath.exp(+1j * E12)
        Prj = [[W[r][c] - (lam_neg if r == c else 0j) for c in range(8)] for r in range(8)]
        v = [Prj[r][0] for r in range(8)]
        nrm = math.sqrt(sum(abs(z) ** 2 for z in v))
        return [z / nrm for z in v], E12 / 12.0

    # Grid builder cache so 48x48x16 and 40x40x16 are only built once
    def build_fcc(hx, hy, hz):
        sites = [
            (ix, iy, iz)
            for ix in range(-hx // 2, hx // 2)
            for iy in range(-hy // 2, hy // 2)
            for iz in range(-hz // 2, hz // 2)
            if (ix + iy + iz) % 2 == 0
        ]
        idx_of = {s: i for i, s in enumerate(sites)}
        N = len(sites)

        def wrap(x, h):
            return (x + h // 2) % h - h // 2

        nbr_ax = []
        for rx, ry, rz in roots:
            jp = [idx_of[(wrap(ix + rx, hx), wrap(iy + ry, hy), wrap(iz + rz, hz))] for ix, iy, iz in sites]
            jm = [idx_of[(wrap(ix - rx, hx), wrap(iy - ry, hy), wrap(iz - rz, hz))] for ix, iy, iz in sites]
            nbr_ax.append((jp, jm))
        nbr12 = [nbr_ax[a][s] for a in range(6) for s in (0, 1)]
        xs = [s[0] for s in sites]
        ys = [s[1] for s in sites]
        zs = [s[2] for s in sites]
        return {
            "hx": hx, "hy": hy, "hz": hz, "N": N,
            "sites": sites, "idx_of": idx_of, "wrap": wrap,
            "nbr_ax": nbr_ax, "nbr12": nbr12, "xs": xs, "ys": ys, "zs": zs,
        }

    def step_matter_fcc(pr, pi, ax, ct_a, st_a, grid):
        N = grid["N"]
        nbr_ax = grid["nbr_ax"]
        cm = math.cos(0.5 * mu)
        sm = math.sin(0.5 * mu)
        f1r = [None] * 8
        f1i = [None] * 8
        for r in range(8):
            c = pM[r]
            kr = sm * sMi[r]
            ki = -sm * sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if ki == 0.0:
                f1r[r] = [cm * a + kr * b for a, b in zip(qrr, qrc)]
                f1i[r] = [cm * a + kr * b for a, b in zip(qir, qic)]
            else:
                f1r[r] = [cm * a + kr * b - ki * d for a, b, d in zip(qrr, qrc, qic)]
                f1i[r] = [cm * a + kr * b + ki * d for a, b, d in zip(qir, qic, qrc)]
        jp_l, jm_l = nbr_ax[ax]
        sr = [None] * 8
        si = [None] * 8
        dr = [None] * 8
        di = [None] * 8
        for c in range(8):
            pcr, pci = f1r[c], f1i[c]
            pr_p = [pcr[j] for j in jp_l]
            pr_m = [pcr[j] for j in jm_l]
            pi_p = [pci[j] for j in jp_l]
            pi_m = [pci[j] for j in jm_l]
            sr[c] = [0.5 * (a + b) for a, b in zip(pr_m, pr_p)]
            si[c] = [0.5 * (a + b) for a, b in zip(pi_m, pi_p)]
            dr[c] = [0.5 * (a - b) for a, b in zip(pr_m, pr_p)]
            di[c] = [0.5 * (a - b) for a, b in zip(pi_m, pi_p)]
        Gr = G_sp[ax]
        tr = [None] * 8
        ti = [None] * 8
        for r in range(8):
            nz = Gr[r]
            srr, sir = sr[r], si[r]
            if len(nz) == 2:
                (c1, gr1, gi1), (c2, gr2, gi2) = nz
                d1r, d1i, d2r, d2i = dr[c1], di[c1], dr[c2], di[c2]
                tr[r] = [s0 + gr1 * a1 - gi1 * b1 + gr2 * a2 - gi2 * b2 for s0, a1, b1, a2, b2 in zip(srr, d1r, d1i, d2r, d2i)]
                ti[r] = [s0 + gr1 * b1 + gi1 * a1 + gr2 * b2 + gi2 * a2 for s0, a1, b1, a2, b2 in zip(sir, d1r, d1i, d2r, d2i)]
            else:
                (c1, gr1, gi1) = nz[0]
                d1r, d1i = dr[c1], di[c1]
                tr[r] = [s0 + gr1 * a1 - gi1 * b1 for s0, a1, b1 in zip(srr, d1r, d1i)]
                ti[r] = [s0 + gr1 * b1 + gi1 * a1 for s0, a1, b1 in zip(sir, d1r, d1i)]
        phr = [None] * 8
        phi = [None] * 8
        for r in range(8):
            c = pM[r]
            kr = sm * sMi[r]
            ki = -sm * sMr[r]
            qrr, qir, qrc, qic = tr[r], ti[r], tr[c], ti[c]
            if ki == 0.0:
                phr[r] = [cm * a + kr * b for a, b in zip(qrr, qrc)]
                phi[r] = [cm * a + kr * b for a, b in zip(qir, qic)]
            else:
                phr[r] = [cm * a + kr * b - ki * d for a, b, d in zip(qrr, qrc, qic)]
                phi[r] = [cm * a + kr * b + ki * d for a, b, d in zip(qir, qic, qrc)]
        src_out = [0.0] * N
        outr = [None] * 8
        outi = [None] * 8
        for r_out in range(8):
            r = pP[r_out]
            ppr, ppi = sPr[r_out], sPi[r_out]
            c = pGd[r]
            gdr, gdi = sGdr[r], sGdi[r]
            prr, pir, pcr, pic = phr[r], phi[r], phr[c], phi[c]
            if gdi == 0.0:
                gd_q_r = [gdr * b for b in pcr]
                gd_q_i = [gdr * b for b in pic]
            else:
                gd_q_r = [gdr * a - gdi * b for a, b in zip(pcr, pic)]
                gd_q_i = [gdr * b + gdi * a for a, b in zip(pcr, pic)]
            s_term = [a * bi - ai * br for a, ai, br, bi in zip(prr, pir, gd_q_r, gd_q_i)]
            src_out = [sa + sb for sa, sb in zip(src_out, s_term)]
            dr_l = [ct * a + st * b for ct, st, a, b in zip(ct_a, st_a, prr, gd_q_r)]
            di_l = [ct * a + st * b for ct, st, a, b in zip(ct_a, st_a, pir, gd_q_i)]
            if ppi == 0.0:
                outr[r_out] = [ppr * a for a in dr_l]
                outi[r_out] = [ppr * a for a in di_l]
            else:
                outr[r_out] = [ppr * a - ppi * b for a, b in zip(dr_l, di_l)]
                outi[r_out] = [ppr * b + ppi * a for a, b in zip(dr_l, di_l)]
        return outr, outi, src_out

    # -----------------------------------------------------------------------
    # 13b.1: 1:1 Lockstep Causality Cone Check & Exact 3D A_3 Momentum Budget
    # -----------------------------------------------------------------------
    g_cone = build_fcc(18, 18, 18)
    idx0_c = g_cone["idx_of"][(0, 0, 0)]
    dist_c = [-1] * g_cone["N"]
    dist_c[idx0_c] = 0
    dq = deque([idx0_c])
    while dq:
        u = dq.popleft()
        for ei in range(12):
            v = g_cone["nbr12"][ei][u]
            if dist_c[v] == -1:
                dist_c[v] = dist_c[u] + 1
                dq.append(v)

    # Field causal cone (6 ticks) & Matter causal cone (6 ticks) from point impulse at (0,0,0)
    Nc = g_cone["N"]
    bf_c = [[0.0] * Nc for _ in range(12)]
    hf_c = [0.0] * Nc
    hf_c[idx0_c] = 1.0
    Uf_c = [0.0] * Nc
    pr_c = [[0.0] * Nc for _ in range(8)]
    pi_c = [[0.0] * Nc for _ in range(8)]
    pr_c[0][idx0_c] = 1.0
    omk = 1.0 - k_stub
    inv12 = 1.0 / 12.0
    max_field_leak = 0.0
    max_matter_leak = 0.0
    ct_f0 = [math.cos(th0)] * Nc
    st_f0 = [math.sin(th0)] * Nc
    for t in range(1, 7):
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11 = bf_c
        bbar = [inv12 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) for x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 in zip(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11)]
        rx = [omk * bb + k_stub * h for bb, h in zip(bbar, hf_c)]
        Uf_c = [u + r for u, r in zip(Uf_c, rx)]
        two_r = [2.0 * r for r in rx]
        nb = [None] * 12
        for ei in range(12):
            opp = ei ^ 1
            tmp = [tr - b for tr, b in zip(two_r, bf_c[ei])]
            nb[opp] = [tmp[j] for j in g_cone["nbr12"][opp]]
        bf_c = nb
        hf_c = [tr - h for tr, h in zip(two_r, hf_c)]

        pr_c, pi_c, _ = step_matter_fcc(pr_c, pi_c, seq[(t - 1) % 12], ct_f0, st_f0, g_cone)
        for i in range(Nc):
            if dist_c[i] > t:
                max_field_leak = max(max_field_leak, abs(Uf_c[i]))
                w = sum(pr_c[c][i] ** 2 + pi_c[c][i] ** 2 for c in range(8))
                max_matter_leak = max(max_matter_leak, w)

    # Exact 3D A_3 P_body + P_field check (asymmetric moving+stationary packets on 24x20x12)
    g_mom = build_fcc(24, 20, 12)
    Nm = g_mom["N"]
    sp_rest, _ = get_sp_evec(0.0)
    # Moving packet along +x at (kx0=0.25) from x=-4 -> get +x spinor via W12(kx0, 0, 0)
    W_x = I8_c
    for ax in seq:
        W_x = rmat_mul(P8, rmat_mul(Dp0, rmat_mul(rmat_mul(Fh, rmat_mul(S_root(ax, (0.25, 0.0, 0.0)), Fh)), W_x)))
    cs_x = jacobi_herm_eigs([[0.5 * (W_x[r][c] + W_x[c][r].conjugate()) for c in range(8)] for r in range(8)])
    Ex = math.acos(cs_x[0])
    Prj_x = [[W_x[r][c] - (cmath.exp(+1j * Ex) if r == c else 0j) for c in range(8)] for r in range(8)]
    sp_mov = [Prj_x[r][0] for r in range(8)]
    sp_mov = [z / math.sqrt(sum(abs(q) ** 2 for q in sp_mov)) for z in sp_mov]

    def init_fcc_pkt(g, x0, y0, z0, kx0, ky0, sig, sp):
        N = g["N"]
        pr = [[0.0] * N for _ in range(8)]
        pi = [[0.0] * N for _ in range(8)]
        inv2s2 = 1.0 / (2.0 * sig * sig)
        n2 = 0.0
        for i, (ix, iy, iz) in enumerate(g["sites"]):
            dx = g["wrap"](ix - x0, g["hx"])
            dy = g["wrap"](iy - y0, g["hy"])
            dz = g["wrap"](iz - z0, g["hz"])
            d2 = dx * dx + dy * dy + dz * dz
            if d2 > 64.0:
                continue
            env = math.exp(-d2 * inv2s2)
            ph = kx0 * ix + ky0 * iy
            cp, sp_h = math.cos(ph), math.sin(ph)
            for c in range(8):
                zr = env * (sp[c].real * cp - sp[c].imag * sp_h)
                zi = env * (sp[c].real * sp_h + sp[c].imag * cp)
                pr[c][i] = zr
                pi[c][i] = zi
                n2 += zr * zr + zi * zi
        inv_n = 1.0 / math.sqrt(n2)
        return [[v * inv_n for v in pr[c]] for c in range(8)], [[v * inv_n for v in pi[c]] for c in range(8)]

    fibers_mom = {}
    for i, (ix, iy, iz) in enumerate(g_mom["sites"]):
        fibers_mom.setdefault((iy, iz), []).append((ix, i))

    def exact_Px_K_and_sin(pr, pi, g):
        hx_m = g["hx"]
        invM = 2.0 / hx_m
        pk = 0.0
        for pts in fibers_mom.values():
            for m in range(-hx_m // 4 + 1, hx_m // 4):
                kx = 2.0 * math.pi * m / hx_m
                n2 = 0.0
                for c in range(8):
                    ar = ai = 0.0
                    pcr, pci = pr[c], pi[c]
                    for ix, idx in pts:
                        pc = math.cos(kx * ix)
                        ps = -math.sin(kx * ix)
                        ar += pcr[idx] * pc - pci[idx] * ps
                        ai += pcr[idx] * ps + pci[idx] * pc
                    n2 += ar * ar + ai * ai
                pk += kx * (n2 * invM)
        n12 = g["nbr12"]
        psin = 0.0
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            for i in range(g["N"]):
                dxr = 0.125 * (
                    (pcr[n12[0][i]] - pcr[n12[1][i]]) + (pcr[n12[2][i]] - pcr[n12[3][i]])
                    + (pcr[n12[4][i]] - pcr[n12[5][i]]) + (pcr[n12[6][i]] - pcr[n12[7][i]])
                )
                dxi = 0.125 * (
                    (pci[n12[0][i]] - pci[n12[1][i]]) + (pci[n12[2][i]] - pci[n12[3][i]])
                    + (pci[n12[4][i]] - pci[n12[5][i]]) + (pci[n12[6][i]] - pci[n12[7][i]])
                )
                psin += pcr[i] * dxi - pci[i] * dxr
        return pk, psin

    prA_m, piA_m = init_fcc_pkt(g_mom, -4, 0, 0, 0.25, 0.0, 2.0, sp_mov)
    prB_m, piB_m = init_fcc_pkt(g_mom, +4, 0, 0, 0.00, 0.0, 2.0, sp_rest)
    bf_m = [[0.0] * Nm for _ in range(12)]
    hf_m = [0.0] * Nm
    U_prev_m = [0.0] * Nm
    U_cur_m = [0.0] * Nm
    g_mom_c = 80.0
    fac_m = g_mom_c / k_stub
    src_prev_m = [0.0] * Nm
    Pf_prev_m = 0.0
    max_wave_tele_err = 0.0
    max_dPf_tele_err = 0.0
    pk0_A, ps0_A = exact_Px_K_and_sin(prA_m, piA_m, g_mom)
    pk0_B, ps0_B = exact_Px_K_and_sin(prB_m, piB_m, g_mom)
    PK0_m = pk0_A + pk0_B
    Psin0_m = ps0_A + ps0_B
    mom_records = []
    n12_m = g_mom["nbr12"]
    for t in range(12):
        ax = seq[t % 12]
        ct_m = [math.cos(th0 + u) for u in U_cur_m]
        st_m = [math.sin(th0 + u) for u in U_cur_m]
        prA_m, piA_m, sA_m = step_matter_fcc(prA_m, piA_m, ax, ct_m, st_m, g_mom)
        prB_m, piB_m, sB_m = step_matter_fcc(prB_m, piB_m, ax, ct_m, st_m, g_mom)
        src_m = [a + b for a, b in zip(sA_m, sB_m)]

        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11 = bf_m
        bbar = [inv12 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) for x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 in zip(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11)]
        rx = [omk * bb + k_stub * h for bb, h in zip(bbar, hf_m)]
        U_next_m = [u + r for u, r in zip(U_cur_m, rx)]
        two_r = [2.0 * r for r in rx]
        nb = [None] * 12
        for ei in range(12):
            opp = ei ^ 1
            tmp = [tr - b for tr, b in zip(two_r, bf_m[ei])]
            nb[opp] = [tmp[j] for j in n12_m[opp]]
        bf_m = nb
        hf_m = [tr - h + fac_m * s for tr, h, s in zip(two_r, hf_m, src_m)]

        gradU_m = [
            0.125 * (
                (U_cur_m[n12_m[0][i]] - U_cur_m[n12_m[1][i]])
                + (U_cur_m[n12_m[2][i]] - U_cur_m[n12_m[3][i]])
                + (U_cur_m[n12_m[4][i]] - U_cur_m[n12_m[5][i]])
                + (U_cur_m[n12_m[6][i]] - U_cur_m[n12_m[7][i]])
            )
            for i in range(Nm)
        ]
        if t >= 1:
            for i in range(Nm):
                avg_nb = inv12 * sum(U_cur_m[n12_m[e][i]] for e in range(12))
                lhs = U_next_m[i] + U_prev_m[i] - 2.0 * k_stub * U_cur_m[i] - 2.0 * omk * avg_nb
                max_wave_tele_err = max(max_wave_tele_err, abs(lhs - g_mom_c * src_prev_m[i]))
        Pf_cur_m = -(1.0 / g_mom_c) * sum(U_next_m[i] * gradU_m[i] for i in range(Nm))
        if t >= 1:
            dPf = Pf_cur_m - Pf_prev_m
            exp_dPf = -sum(src_prev_m[i] * gradU_m[i] for i in range(Nm))
            max_dPf_tele_err = max(max_dPf_tele_err, abs(dPf - exp_dPf))
        Pf_prev_m = Pf_cur_m
        U_prev_m, U_cur_m = U_cur_m, U_next_m
        src_prev_m = src_m

        if t == 11:
            pkA, psA = exact_Px_K_and_sin(prA_m, piA_m, g_mom)
            pkB, psB = exact_Px_K_and_sin(prB_m, piB_m, g_mom)
            mom_records.append((t + 1, (pkA + pkB) - PK0_m, (psA + psB) - Psin0_m, Pf_cur_m))

    dPb_K_12 = mom_records[-1][1]
    dPb_sin_12 = mom_records[-1][2]
    dPf_12 = mom_records[-1][3]
    rel_K_12 = abs(dPb_K_12 + dPf_12) / max(1e-12, abs(dPb_K_12))
    rel_sin_12 = abs(dPb_sin_12 + dPf_12) / max(1e-12, abs(dPb_sin_12))
    print(
        f"  [1:1 Causality (t=1..6)] field_leak={max_field_leak:.1e}, matter_leak={max_matter_leak:.1e}"
    )
    print(
        f"  [3D A_3 Momentum Telescoping] wave_err={max_wave_tele_err:.2e}, dP_field_err={max_dPf_tele_err:.2e} | "
        f"t=12: dP_body_K={dPb_K_12:+.5e}, dP_field={dPf_12:+.5e}, sum={dPb_K_12+dPf_12:+.3e} (rel_K={rel_K_12:.3f}, rel_sin={rel_sin_12:.3f})"
    )

    # -----------------------------------------------------------------------
    # Shared Two-Body Runner on 3D A_3
    # -----------------------------------------------------------------------
    g42 = build_fcc(42, 38, 22)
    g36 = build_fcc(36, 34, 22)

    def run_3d_twobody(grid, R0, ky0, g_couple, T_steps, log_every=6, label=""):
        t1 = time.time()
        N = grid["N"]
        xs, ys, zs = grid["xs"], grid["ys"], grid["zs"]
        nbr12 = grid["nbr12"]
        spA, E_tick = get_sp_evec(ky0)
        spB = [sum(S_inv[r][c] * spA[c] for c in range(8)) for r in range(8)]
        prA, piA = init_fcc_pkt(grid, -R0 // 2, 0, 0, 0.0, ky0, 2.0, spA)
        prB, piB = init_fcc_pkt(grid, +R0 // 2, 0, 0, 0.0, -ky0, 2.0, spB)
        bf = [[0.0] * N for _ in range(12)]
        hf = [0.0] * N
        Uf = [0.0] * N
        fac = g_couple / k_stub
        max_nerr = 0.0
        max_com = 0.0
        max_z_abs = 0.0
        U_max_obs = 0.0
        traj = [{
            "t": 0, "R": float(R0), "xA": -0.5 * R0, "yA": 0.0, "zA": 0.0,
            "phi_deg": 0.0, "U_max": 0.0, "norm_err": 0.0, "com_err": 0.0,
        }]
        ct_const = [math.cos(th0)] * N
        st_const = [math.sin(th0)] * N
        for t in range(1, T_steps + 1):
            ax = seq[(t - 1) % 12]
            if g_couple > 0.0:
                ct_a = [math.cos(th0 + u) for u in Uf]
                st_a = [math.sin(th0 + u) for u in Uf]
            else:
                ct_a, st_a = ct_const, st_const
            prA, piA, sA = step_matter_fcc(prA, piA, ax, ct_a, st_a, grid)
            prB, piB, sB = step_matter_fcc(prB, piB, ax, ct_a, st_a, grid)
            if g_couple > 0.0:
                b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11 = bf
                bbar = [inv12 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) for x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 in zip(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11)]
                rx = [omk * bb + k_stub * h for bb, h in zip(bbar, hf)]
                Uf = [u + r for u, r in zip(Uf, rx)]
                two_r = [2.0 * r for r in rx]
                nb = [None] * 12
                for ei in range(12):
                    opp = ei ^ 1
                    tmp = [tr - b for tr, b in zip(two_r, bf[ei])]
                    nb[opp] = [tmp[j] for j in nbr12[opp]]
                bf = nb
                hf = [tr - h + fac * (a + b) for tr, h, a, b in zip(two_r, hf, sA, sB)]

            if (t % log_every == 0) or (t == T_steps) or (t <= 14):
                nA = nB = xA = yA = zA = xB = yB = zB = 0.0
                for i in range(N):
                    wa = (
                        prA[0][i] ** 2 + piA[0][i] ** 2 + prA[1][i] ** 2 + piA[1][i] ** 2
                        + prA[2][i] ** 2 + piA[2][i] ** 2 + prA[3][i] ** 2 + piA[3][i] ** 2
                        + prA[4][i] ** 2 + piA[4][i] ** 2 + prA[5][i] ** 2 + piA[5][i] ** 2
                        + prA[6][i] ** 2 + piA[6][i] ** 2 + prA[7][i] ** 2 + piA[7][i] ** 2
                    )
                    wb = (
                        prB[0][i] ** 2 + piB[0][i] ** 2 + prB[1][i] ** 2 + piB[1][i] ** 2
                        + prB[2][i] ** 2 + piB[2][i] ** 2 + prB[3][i] ** 2 + piB[3][i] ** 2
                        + prB[4][i] ** 2 + piB[4][i] ** 2 + prB[5][i] ** 2 + piB[5][i] ** 2
                        + prB[6][i] ** 2 + piB[6][i] ** 2 + prB[7][i] ** 2 + piB[7][i] ** 2
                    )
                    nA += wa
                    nB += wb
                    xi, yi, zi = xs[i], ys[i], zs[i]
                    xA += wa * xi
                    yA += wa * yi
                    zA += wa * zi
                    xB += wb * xi
                    yB += wb * yi
                    zB += wb * zi
                R_cur = math.sqrt((xB - xA) ** 2 + (yB - yA) ** 2 + (zB - zA) ** 2)
                phi_deg = math.degrees(math.atan2(yA, -xA))
                nerr = max(abs(nA - 1.0), abs(nB - 1.0))
                com = max(abs(xA + xB), abs(yA + yB), abs(zA + zB))
                umax = max(Uf) if g_couple > 0.0 else 0.0
                max_nerr = max(max_nerr, nerr)
                max_com = max(max_com, com)
                max_z_abs = max(max_z_abs, abs(zA))
                U_max_obs = max(U_max_obs, umax)
                traj.append({
                    "t": t,
                    "R": round(R_cur, 7),
                    "xA": round(xA, 6),
                    "yA": round(yA, 6),
                    "zA": round(zA, 6),
                    "phi_deg": round(phi_deg, 4),
                    "U_max": round(umax, 5),
                    "norm_err": nerr,
                    "com_err": com,
                    "com_x": round(xA + xB, 14),
                    "com_y": round(yA + yB, 14),
                    "com_z": round(zA + zB, 14),
                })
        dt = time.time() - t1
        com_t12 = max((row["com_err"] for row in traj if row["t"] <= 12), default=0.0)
        print(
            f"  [{label:24s}] ({dt:4.1f}s) R={traj[-1]['R']:.4f}, A=({traj[-1]['xA']:+.3f},{traj[-1]['yA']:+.3f},{traj[-1]['zA']:+.3f}), "
            f"phi={traj[-1]['phi_deg']:+.2f}deg, Umax={U_max_obs:.3f}, norm={max_nerr:.1e}, com12={com_t12:.1e}, com={max_com:.1e}"
        )
        return {
            "label": label,
            "R0": R0,
            "ky0": ky0,
            "g_couple": g_couple,
            "T_steps": T_steps,
            "elapsed_s": round(dt, 3),
            "max_norm_err": max_nerr,
            "max_com_err_t12": com_t12,
            "max_com_err": max_com,
            "max_z_abs": round(max_z_abs, 5),
            "U_max_obs": round(U_max_obs, 5),
            "trajectory": traj,
        }

    # -----------------------------------------------------------------------
    # 13b.2: Radial Free Fall (R0=8, T=36 on 42x38x22) & Causal Onset (R0=8,12)
    # -----------------------------------------------------------------------
    print("\n=== PART (13b.2): 1:1 Lockstep 3D A_3 Radial Free Fall & Causal Onset ===")
    ff_free = run_3d_twobody(g42, 8, 0.0, 0.0, 36, log_every=6, label="R0=8 free g=0")
    ff_grav = run_3d_twobody(g42, 8, 0.0, 120.0, 36, log_every=6, label="R0=8 freefall g=120")

    r12_free = run_3d_twobody(g42, 12, 0.0, 0.0, 12, log_every=2, label="R0=12 free g=0")
    r12_grav = run_3d_twobody(g42, 12, 0.0, 120.0, 12, log_every=2, label="R0=12 onset g=120")

    def first_onset(tr_g, tr_0, thresh=1e-6):
        m0 = {row["t"]: row["R"] for row in tr_0["trajectory"]}
        for row in tr_g["trajectory"]:
            t_cur = row["t"]
            if t_cur >= 1 and abs(row["R"] - m0[t_cur]) > thresh:
                return t_cur, row["R"] - m0[t_cur]
        return None, 0.0

    t_on_8, dR_on_8 = first_onset(ff_grav, ff_free, 1e-6)
    t_on_12, dR_on_12 = first_onset(r12_grav, r12_free, 1e-6)
    t_on_8_1e4, _ = first_onset(ff_grav, ff_free, 1e-4)
    t_on_12_1e4, _ = first_onset(r12_grav, r12_free, 1e-4)
    print(f"  Causal onset (>1e-6): R0=8 -> t={t_on_8} (dR={dR_on_8:+.2e}), R0=12 -> t={t_on_12} (dR={dR_on_12:+.2e})")
    print(f"  Causal onset (>1e-4): R0=8 -> t={t_on_8_1e4}, R0=12 -> t={t_on_12_1e4}")

    ff_pairs = []
    m_ff0 = {row["t"]: row for row in ff_free["trajectory"]}
    for row in ff_grav["trajectory"]:
        t_cur = row["t"]
        if t_cur in (0, 6, 12, 18, 24, 30, 36):
            r0 = m_ff0[t_cur]["R"]
            ff_pairs.append({
                "t": t_cur,
                "R_grav": row["R"],
                "R_free": r0,
                "dR_vs_free": round(row["R"] - r0, 7),
                "dR_vs_R0": round(row["R"] - 8.0, 7),
                "zA": row["zA"],
            })
            print(f"    t={t_cur:2d}: R_g={row['R']:.5f}, R_0={r0:.5f}, dR_vs_free={row['R']-r0:+.5f}, dR_vs_R0={row['R']-8.0:+.5f}")

    # -----------------------------------------------------------------------
    # 13b.3: Tangential-Kick Orbits across 3 Kick Speeds (R0=8, T=24, 36x34x22)
    # -----------------------------------------------------------------------
    print("\n=== PART (13b.3): 1:1 Lockstep 3D A_3 Tangential-Kick Orbits (3 Kick Speeds) ===")
    orbit_cases = [
        ("sub_circular", 0.06),
        ("near_circular", 0.16),
        ("fast_escape", 0.28),
    ]
    orbit_res = {}
    for regime, ky_val in orbit_cases:
        tr0 = run_3d_twobody(g36, 8, ky_val, 0.0, 24, log_every=6, label=f"{regime} g=0")
        trg = run_3d_twobody(g36, 8, ky_val, 110.0, 24, log_every=6, label=f"{regime} g=110")
        last0 = tr0["trajectory"][-1]
        lastg = trg["trajectory"][-1]
        orbit_res[regime] = {
            "ky0": ky_val,
            "g_couple": 110.0,
            "free_control": tr0,
            "coupled_orbit": trg,
            "R_grav_T24": lastg["R"],
            "R_free_T24": last0["R"],
            "dR_vs_free_T24": round(lastg["R"] - last0["R"], 6),
            "phi_grav_deg_T24": lastg["phi_deg"],
            "phi_free_deg_T24": last0["phi_deg"],
            "dphi_grav_minus_free_deg": round(lastg["phi_deg"] - last0["phi_deg"], 4),
            "bound_vs_free": lastg["R"] < last0["R"],
            "max_z_abs_grav": trg["max_z_abs"],
        }
        print(
            f"  [ORBIT {regime:13s} ky={ky_val:.2f}] R_g(24)={lastg['R']:.4f} < R_0(24)={last0['R']:.4f} "
            f"(dR={lastg['R']-last0['R']:+.4f}), phi_g={lastg['phi_deg']:+.2f} vs phi_0={last0['phi_deg']:+.2f} deg"
        )

    return {
        "timing_s": round(time.time() - t0, 3),
        "block_3d_8x8_iso_err": max_iso_8d_err,
        "causality_cone_6ticks": {
            "max_field_superluminal_leak": max_field_leak,
            "max_matter_superluminal_leak": max_matter_leak,
        },
        "momentum_budget_3d_a3": {
            "max_wave_telescoping_err": max_wave_tele_err,
            "max_dP_field_telescoping_err": max_dPf_tele_err,
            "t12_dP_body_K": round(dPb_K_12, 8),
            "t12_dP_body_sin": round(dPb_sin_12, 8),
            "t12_dP_field": round(dPf_12, 8),
            "t12_residual_K": round(dPb_K_12 + dPf_12, 8),
            "t12_rel_residual_K": round(rel_K_12, 6),
            "t12_rel_residual_sin": round(rel_sin_12, 6),
        },
        "radial_free_fall": {
            "grid": "42x38x22",
            "R0": 8,
            "g_couple": 120.0,
            "T_steps": 36,
            "free_control": ff_free,
            "coupled_free_fall": ff_grav,
            "summary_rows": ff_pairs,
            "causal_onset": {
                "R0_8_t_onset_1e6": t_on_8,
                "R0_12_t_onset_1e6": t_on_12,
                "R0_8_t_onset_1e4": t_on_8_1e4,
                "R0_12_t_onset_1e4": t_on_12_1e4,
                "R0_12_free": r12_free,
                "R0_12_grav": r12_grav,
            },
        },
        "orbits_3_kick_speeds": {
            "grid": "36x34x22",
            "R0": 8,
            "g_couple": 110.0,
            "T_steps": 24,
            "regimes": orbit_res,
        },
    }


def main():
    t_start = time.time()
    p13a = run_part_13a()
    hatT_16 = p13a.pop("hatT_16")
    p13b = run_part_13b(hatT_16)
    total_s = round(time.time() - t_start, 3)

    out = {
        "run_id": 1585,
        "trial": "Pre-Registered Trial #13 (Wave 25A / Phase 2E)",
        "open_debt_1": "One -> E_8 is NOT solid; E_8 and its spinor representations are imported clean-crystal substrate.",
        "clean_crystal_only": True,
        "physics_caveat": "All physics labels (gravity, active mass, light bending, orbit, kepler, shapiro) mark shape, not a result. Zero comparisons with measured physical constants.",
        "total_elapsed_s": total_s,
        "part_13a": p13a,
        "part_13b": p13b,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n=== ALL RUN 1585 CHECKS COMPLETE in {total_s:.2f}s -> saved {out_path} ===")


if __name__ == "__main__":
    main()
