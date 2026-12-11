"""Run 2064: True Heavy-Sector Schur, Normalized xi_u ~ 14, & N_nu = 3 (4 -> X)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json
import math
import time
import warnings
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, CROSS, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL,
    B_RAW, canon_vecs, neu_solve_from_basis, eval_from_mats, score17,
    build_tensors_c0,
)
from sims.run2057.run import (
    NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

# Verified 5p_A baseline from run2060
REF_5P = {
    'M2': 21.192537,
    'xi_u': 13.976348,
    'c25': 0.535474,
    'au_pi': -0.520726,
    'ad_pi': 0.303030,
}
REF_5P['M1'] = (PHI_GOLD ** 2) * (REF_5P['M2'] ** 2)
REF_5P['B'] = LAM38_P6 / REF_5P['c25']
REF_5P['al_pi'] = -REF_5P['au_pi'] - REF_5P['ad_pi']


def _eval_3x3_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tanb=math.pi):
    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tanb)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm


def _eval_from_sv_modes(mU, UU, mD, UD, mL, Ue, Unu, r21, tgt_16, tanb=math.pi):
    if mU[0] <= 1e-18 * mU[2] or mD[0] <= 1e-18 * mD[2] or mL[0] <= 1e-18 * mL[2]:
        return 1e9, 1e9, np.ones(17) * 50.0
    mU_t = mU * tanb
    V = UU.conj().T @ UD
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2]) ** 2)
    c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    V01, V12, V02, V10 = abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(V[1, 0])
    c13q = math.sqrt(max(1e-30, 1.0 - V02 ** 2))
    s12q = min(1.0, V01 / c13q)
    c12q = math.sqrt(max(1e-30, 1.0 - s12q ** 2))
    s23q = min(1.0, V12 / c13q)
    c23q = math.sqrt(max(1e-30, 1.0 - s23q ** 2))
    sin_dq = max(-1.0, min(1.0, J / max(1e-30, s12q * c12q * s23q * c23q * c13q * c13q * V02)))
    cos_dq = (V10 ** 2 - (s12q ** 2 * c23q ** 2 + c12q ** 2 * s23q ** 2 * V02 ** 2)) / max(
        1e-30, 2 * s12q * c12q * s23q * c23q * V02
    )
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    preds = np.array([
        mU_t[1] / mU_t[0], mU_t[2] / mU_t[1],
        mD[1] / mD[0], mD[2] / mD[1],
        mL[1] / mL[0], mL[2] / mL[1],
        mD[2] / mU_t[2], mL[2] / mD[2],
        V01, V12, V02, abs(J),
        float(abs(Up[0, 1]) ** 2) / c13,
        float(abs(Up[1, 2]) ** 2) / c13,
        s13, r21,
    ])
    facs = np.maximum(preds / tgt_16, tgt_16 / np.maximum(preds, 1e-30))
    m17, _ = score17(facs, d_ckm, NUFIT24['d_ckm'])
    dt = math.log(d_ckm / NUFIT24['d_ckm']) if d_ckm > 5.0 else -5.0 - (5.0 - d_ckm) / 50.0
    pulls = np.append(np.log(np.maximum(preds / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls


def _extract_light_svd(Mf, mode='overlap'):
    """Extract 3 light singular modes cleanly via full SVD U, S, Vh."""
    U, S, Vh = la.svd(Mf, full_matrices=True)
    n_sv = len(S)
    ovL = np.sum(np.abs(U[:3, :n_sv]) ** 2, axis=0)
    ovR = np.sum(np.abs(Vh[:n_sv, :3]) ** 2, axis=1)
    scores = ovL + ovR
    if mode == 'overlap':
        idx3 = np.argsort(-scores)[:3]
    elif mode == 'smallest_sv':
        idx3 = np.argsort(S)[:3]
    else:
        raise ValueError(mode)
    idx3 = idx3[np.argsort(S[idx3])]  # ascending singular value: lightest first
    m = S[idx3]
    UL3 = U[:3, idx3]
    VR3 = Vh[idx3, :3].conj().T
    Ua, _, Vha = la.svd(UL3)
    UU = Ua @ Vha
    Ub, _, Vhb = la.svd(VR3)
    VRu = Ub @ Vhb
    return m, UU, VRu, S, ovL, ovR


def _build_Mf(M5, s10, sR3, lamH, th, M_big, scale_offdiag=True, project_2x2=False, lift_ker=False):
    """Build non-perturbative block matrix Mf for 5x5 or 5x10."""
    M_work = M5
    if project_2x2 and M5.shape[1] > 5:
        _, _, Vhh = la.svd(M5[3:, 3:], full_matrices=True)
        P_row = Vhh[:2, :].conj().T  # (7, 2) orthonormal basis of row space of M_HH
        M_work = np.hstack([M5[:, :3], M5[:, 3:] @ P_row])
    nR = M_work.shape[1]
    sc = math.sqrt(M_big) if scale_offdiag else 1.0
    Mf = np.zeros((5, nR), np.complex128)
    Mf[:3, :3] = (s10[:, None] * sR3[None, :]) * M_work[:3, :3]
    Mf[:3, 3:] = (s10[:, None] * sc) * M_work[:3, 3:]
    Mf[3:, :3] = (sR3[None, :] * sc) * M_work[3:, :3]
    # Note: Schur( [[A, B], [C, D]] ) = A - B D^{-1} C; to match M_33 - lamH e^{+i th} M_3H M_HH^{-1} M_H3,
    # D must be +(M_big / lamH) * exp(-i th) * M_HH (positive sign, fixing run2061 w4's minus-sign slip).
    Mf[3:, 3:] = +(M_big / lamH) * np.exp(-1j * th) * M_work[3:, 3:]
    if lift_ker and M5.shape[1] > 5 and not project_2x2:
        _, _, Vhh = la.svd(M5[3:, 3:], full_matrices=True)
        ker_rows = Vhh[2:, :]  # (5, 7) orthonormal basis of ker(M_HH)
        extra = np.zeros((5, nR), np.complex128)
        extra[:, 3:] = M_big * ker_rows
        Mf = np.vstack([Mf, extra])
    return Mf


# ==============================================================================
# PART (a): Clean Non-Perturbative 5x5 & 5x10 SVD Extraction + Lambda_4X Scan
# ==============================================================================
def run_part_a(U5, D5, L5, Unu, r21, tgt_16, s10, sdc, a3):
    t0 = time.time()
    # Reference 5p_A exact Schur
    U_sch_ref = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch_ref = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch_ref = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Uc_ref = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - REF_5P['xi_u'] * np.exp(1j * a3[0]) * U_sch_ref)
    Dc_ref = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * D_sch_ref)
    Lc_ref = s10[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * L_sch_ref)
    chi2_ref, max17_ref, pulls_ref, _, _, _ = _eval_3x3_mats(Uc_ref, Dc_ref, Lc_ref, Unu, r21, tgt_16, math.pi)

    # Check ker(D_HH) leakage in D5[:3, 3:] and L5[:3, 3:]
    _, _, VhhD = la.svd(D5[3:, 3:], full_matrices=True)
    _, _, VhhL = la.svd(L5[3:, 3:], full_matrices=True)
    D_LH_ker_svs = [round(float(x), 6) for x in la.svdvals(D5[:3, 3:] @ VhhD[2:, :].conj().T)]
    L_LH_ker_svs = [round(float(x), 6) for x in la.svdvals(L5[:3, 3:] @ VhhL[2:, :].conj().T)]

    # Test 3 extraction formulations at M_big = 1e4, 1e6, 1e8:
    # 1) literal_5x10: U5 (5x5), D5 (5x10), L5 (5x10) directly
    # 2) proj_2x2: U5 (5x5), D5_red (5x5), L5_red (5x5) projected onto row space of M_HH
    # 3) lifted_10x10: U5 (5x5), D5 (10x10 with M_big on ker(D_HH)), L5 (10x10 with M_big on ker(L_HH))
    conv_rows = []
    for variant in ('literal_5x10', 'proj_2x2', 'lifted_10x10'):
        proj = (variant == 'proj_2x2')
        lift = (variant == 'lifted_10x10')
        for M_big in (1e4, 1e6, 1e8):
            MfU = _build_Mf(U5, s10, s10, REF_5P['xi_u'], a3[0], M_big, True, False, False)
            MfD = _build_Mf(D5, s10, sdc, 1.0, a3[1], M_big, True, proj, lift)
            MfL = _build_Mf(L5, s10, np.ones(3), 1.0, a3[2], M_big, True, proj, lift)
            mU, UU, _, sU, ovLU, ovRU = _extract_light_svd(MfU, 'overlap')
            mD, UD, _, sD, ovLD, ovRD = _extract_light_svd(MfD, 'overlap')
            mL, _, Ue, sL, ovLL, ovRL = _extract_light_svd(MfL, 'overlap')
            c2, m17, _ = _eval_from_sv_modes(mU, UU, mD, UD, mL, Ue, Unu, r21, tgt_16, math.pi)
            conv_rows.append({
                'variant': variant,
                'M_big': M_big,
                'chi2': round(c2, 6),
                'max17': round(m17, 6),
                'sv_D_all': [round(float(x), 5) for x in sD],
                'sv_L_all': [round(float(x), 5) for x in sL],
                'D_light_ovR_min': round(float(np.min(np.sort(ovRD)[-3:])), 5),
                'L_light_ovR_min': round(float(np.min(np.sort(ovRL)[-3:])), 5),
            })

    # Finite physical heavy scale scan Lambda_{4X} on proj_2x2 (and lifted_10x10)
    # (A) Fixed off-diagonal scaling (sqrt(Lam)*M_3H, Lam*M_HH) -> tests how large Lam must be to reach Schur limit
    # (B) Physical finite heavy block WITHOUT sqrt(Lam) on M_3H (i.e. M_3H fixed, Lam*M_HH on heavy block)
    scan_sqrt = []
    for Lam in (0.1, 1.0, 3.0, 10.0, 30.0, 100.0, 1e3, 1e4, 1e6):
        MfU = _build_Mf(U5, s10, s10, REF_5P['xi_u'], a3[0], Lam, True, False, False)
        MfD = _build_Mf(D5, s10, sdc, 1.0, a3[1], Lam, True, True, False)
        MfL = _build_Mf(L5, s10, np.ones(3), 1.0, a3[2], Lam, True, True, False)
        mU, UU, _, _, _, _ = _extract_light_svd(MfU, 'overlap')
        mD, UD, _, _, _, _ = _extract_light_svd(MfD, 'overlap')
        mL, _, Ue, _, _, _ = _extract_light_svd(MfL, 'overlap')
        c2, m17, _ = _eval_from_sv_modes(mU, UU, mD, UD, mL, Ue, Unu, r21, tgt_16, math.pi)
        scan_sqrt.append({'Lam': Lam, 'chi2': round(c2, 4), 'max17': round(m17, 4)})

    scan_raw_heavy = []
    for Lam in (1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0, 100.0):
        # Here M_3H, M_H3 are O(1) (no sqrt(Lam)), heavy block is -(Lam / xi) e^{-i a} M_HH
        #Wait: at Lam = 1/xi_u ~ 0.0715 for U and Lam = 1.0 for D, L -> let's test both xi_u=14 & xi_u=1!
        for xiu_tag, xiu_v in [('xiu_14', REF_5P['xi_u']), ('xiu_1', 1.0)]:
            MfU = _build_Mf(U5, s10, s10, xiu_v, a3[0], Lam, False, False, False)
            MfD = _build_Mf(D5, s10, sdc, 1.0, a3[1], Lam, False, True, False)
            MfL = _build_Mf(L5, s10, np.ones(3), 1.0, a3[2], Lam, False, True, False)
            mU, UU, _, _, _, _ = _extract_light_svd(MfU, 'overlap')
            mD, UD, _, _, _, _ = _extract_light_svd(MfD, 'overlap')
            mL, _, Ue, _, _, _ = _extract_light_svd(MfL, 'overlap')
            c2, m17, _ = _eval_from_sv_modes(mU, UU, mD, UD, mL, Ue, Unu, r21, tgt_16, math.pi)
            scan_raw_heavy.append({'mode': xiu_tag, 'Lam': Lam, 'chi2': round(c2, 3), 'max17': round(m17, 4)})

    return {
        'part': 'a',
        'time': round(time.time() - t0, 3),
        'ref_5pA': {'chi2': round(chi2_ref, 6), 'max17': round(max17_ref, 6)},
        'ker_MHH_leakage_svs': {'D_LH_on_kerDHH': D_LH_ker_svs, 'L_LH_on_kerLHH': L_LH_ker_svs},
        'convergence_M_big': conv_rows,
        'scan_sqrt_Lam_proj2x2': scan_sqrt,
        'scan_unscaled_heavy_best': sorted(scan_raw_heavy, key=lambda d: d['chi2'])[:10],
    }


# ==============================================================================
# PART (b): Why xi_u ~ 14 while xi_d = xi_l = 1
# ==============================================================================
def _mover_mat(d8, rows, cols, Hm, mover_set):
    idxm = d8['INDEX']
    M = np.zeros((len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        ia = idxm[a]
        for j, b in enumerate(cols):
            ib = idxm[b]
            if d8['INNER'][ia, ib] != -1:
                continue
            s = e8.neg(tuple(a[k] + b[k] for k in range(8)))
            if s in mover_set:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                M[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[ia, ib] * w
    return M


def run_part_b(U5, D5, L5, v0, vd, Unu, r21, tgt_16, s10, sdc, a3):
    t0 = time.time()
    d8 = nl.d8
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125 * B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()
    Hnu = (B_RAW['38'] + REF_5P['c25'] * B_RAW['25']).conj()

    def stats(M):
        sv = la.svdvals(M)
        smax, smin = float(sv[0]), float(sv[-1])
        return {
            'shape': list(M.shape),
            'fro': round(float(la.norm(M, 'fro')), 6),
            'svs': [round(float(x), 6) for x in sv],
            'cond': round(smax / max(smin, 1e-30), 4),
        }

    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    # Scaled blocks (as seen in 3x3 Yukawa)
    Us_33 = (s10[:, None] * s10[None, :]) * U5[:3, :3]
    Us_sch = (s10[:, None] * s10[None, :]) * U_sch
    Ds_33 = (s10[:, None] * sdc[None, :]) * D5[:3, :3]
    Ds_sch = (s10[:, None] * sdc[None, :]) * D_sch
    Ls_33 = s10[:, None] * L5[:3, :3]
    Ls_sch = s10[:, None] * L_sch

    op_norms = {
        'Hu_fro': round(float(la.norm(Hu, 'fro')), 6),
        'Hd_fro': round(float(la.norm(Hd, 'fro')), 6),
        'Hl_fro': round(float(la.norm(Hl, 'fro')), 6),
        'Hnu_fro': round(float(la.norm(Hnu, 'fro')), 6),
        'Hd_over_Hu_fro': round(float(la.norm(Hd, 'fro') / la.norm(Hu, 'fro')), 6),
        'Hl_over_Hu_fro': round(float(la.norm(Hl, 'fro') / la.norm(Hu, 'fro')), 6),
    }

    block_anatomy = {
        'U33': stats(U5[:3, :3]), 'U32': stats(U5[:3, 3:5]), 'U23': stats(U5[3:5, :3]), 'U22': stats(U5[3:5, 3:5]),
        'U_sch': stats(U_sch), 'U_sch_over_U33_fro': round(float(la.norm(U_sch) / la.norm(U5[:3, :3])), 6),
        'Us_sch_over_Us33_fro': round(float(la.norm(Us_sch) / la.norm(Us_33)), 6),
        'U33_abs': [[round(float(abs(x)), 6) for x in row] for row in U5[:3, :3]],
        'Usch_abs': [[round(float(abs(x)), 6) for x in row] for row in U_sch],
        'Us33_abs': [[round(float(abs(x)), 6) for x in row] for row in Us_33],
        'Ussch_abs': [[round(float(abs(x)), 6) for x in row] for row in Us_sch],
        'D33': stats(D5[:3, :3]), 'D37': stats(D5[:3, 3:]), 'D23': stats(D5[3:, :3]), 'D27': stats(D5[3:, 3:]),
        'D_sch': stats(D_sch), 'D_sch_over_D33_fro': round(float(la.norm(D_sch) / la.norm(D5[:3, :3])), 6),
        'Ds_sch_over_Ds33_fro': round(float(la.norm(Ds_sch) / la.norm(Ds_33)), 6),
        'L33': stats(L5[:3, :3]), 'L37': stats(L5[:3, 3:]), 'L23': stats(L5[3:, :3]), 'L27': stats(L5[3:, 3:]),
        'L_sch': stats(L_sch), 'L_sch_over_L33_fro': round(float(la.norm(L_sch) / la.norm(L5[:3, :3])), 6),
        'Ls_sch_over_Ls33_fro': round(float(la.norm(Ls_sch) / la.norm(Ls_33)), 6),
    }

    # (b1) Unit-Frobenius normalization of Hu, Hd, Hl (check pure Schur AND M_HH + Lam * M_pert)
    nHu, nHd, nHl = la.norm(Hu, 'fro'), la.norm(Hd, 'fro'), la.norm(Hl, 'fro')
    ts_unit = build_tensors_c0(Hu / nHu, Hd / nHd, Hl / nHl)
    U5u = np.tensordot(np.conj(v0), ts_unit['TU'], (0, 0))
    D5u = np.tensordot(vd, ts_unit['TD'], (0, 0))
    L5u = np.tensordot(v0, ts_unit['TL'], (0, 0))
    U_sch_u = U5u[:3, 3:5] @ la.inv(U5u[3:5, 3:5]) @ U5u[3:5, :3]
    D_sch_u = D5u[:3, 3:] @ la.pinv(D5u[3:, 3:]) @ D5u[3:, :3]
    L_sch_u = L5u[:3, 3:] @ la.pinv(L5u[3:, 3:]) @ L5u[3:, :3]

    # Check exact cancellation in pure Schur vs shift in tanb / b/t
    Uc_u = (s10[:, None] * s10[None, :]) * (U5u[:3, :3] - REF_5P['xi_u'] * np.exp(1j * a3[0]) * U_sch_u)
    Dc_u = (s10[:, None] * sdc[None, :]) * (D5u[:3, :3] - np.exp(1j * a3[1]) * D_sch_u)
    Lc_u = s10[:, None] * (L5u[:3, :3] - np.exp(1j * a3[2]) * L_sch_u)
    c2_u_raw_tb, m17_u_raw, _, _, _, _ = _eval_3x3_mats(Uc_u, Dc_u, Lc_u, Unu, r21, tgt_16, math.pi)
    # With rescaled tb = pi * (nHu / nHd)? Wait: mU is multiplied by tanb, so Uc_u = Uc / nHu, Dc_u = Dc / nHd -> tanb_eff = pi * (nHu / nHd)
    tb_compensate = math.pi * (nHu / nHd)
    c2_u_comp, m17_u_comp, _, _, _, _ = _eval_3x3_mats(Uc_u, Dc_u, Lc_u, Unu, r21, tgt_16, tb_compensate)
    # Note Lc_u has nHl instead of nHd, so fit [tb, xiu] with unit-Frob H_f:
    def rv_unit(p):
        Uc_ = (s10[:, None] * s10[None, :]) * (U5u[:3, :3] - p[1] * np.exp(1j * a3[0]) * U_sch_u)
        _, f16, pr16, dck, _ = eval_from_mats(Uc_, Dc_u, Lc_u, Unu, r21, tgt_16, p[0])
        dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5 else -5 - (5 - dck) / 50
        return np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    opt_u = least_squares(rv_unit, [tb_compensate, REF_5P['xi_u']], bounds=([0.1, 0.1], [50.0, 100.0]), max_nfev=200)
    c2_u_fit = float(np.sum(rv_unit(opt_u.x) ** 2))

    unit_frob_results = {
        'chi2_unitH_tb_pi_xiu_14': round(c2_u_raw_tb, 2),
        'chi2_unitH_tb_compensated': round(c2_u_comp, 2),
        'tb_compensated': round(tb_compensate, 5),
        'fit_tb_xiu_on_unitH': {'chi2': round(c2_u_fit, 2), 'tb': round(float(opt_u.x[0]), 5), 'xi_u': round(float(opt_u.x[1]), 5)},
        'note_tau_b_ratio_change': round(float(nHd / nHl), 6),
    }

    # (b2) Restricting D5, L5 heavy blocks from 2x7 down to 2x2 / 2x1 / 2x6 / 4->X projected
    # P10_ORD[3:] = [('1','4'),('2','4'),('3','4'),('1','X'),('2','X'),('3','X'),('4','X')]
    # indices inside heavy block [3:] (0..6): k4 = 0,1,2; kX = 3,4,5; P0 = 6
    m_4X = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'nu^c/singlet' and d8['places'][r] == ('4', 'X')]
    m_X4 = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'nu^c/singlet' and d8['places'][r] == ('X', '4')]
    S_4X = {m_4X[0], m_X4[0]}
    dc_h = nl.get_pl(d8['DCc'][0], P10_ORD[3:])
    dcbar_h = [e8.neg(r) for r in dc_h]
    lm_h = nl.get_pl(d8['LM'], P10_ORD[3:])
    lmbar_h = [e8.neg(r) for r in lm_h]
    M_dc_4X = _mover_mat(d8, dcbar_h, dc_h, Hd, S_4X)  # 7x7, rank 6, ker = P0
    M_lm_4X = _mover_mat(d8, lmbar_h, lm_h, Hl, S_4X)  # 7x7, rank 6, ker = P0

    # Orthonormal 7x2 projection bases for D5, L5 heavy cols:
    _, _, Vd_hh = la.svd(D5[3:, 3:], full_matrices=True)
    _, _, Vl_hh = la.svd(L5[3:, 3:], full_matrices=True)
    # 1. Exact SVD 2D row-space (sanity: equals 2x7 pinv)
    P_svd2_D = Vd_hh[:2, :].conj().T
    P_svd2_L = Vl_hh[:2, :].conj().T
    # 2. P0 + uniform cross-even (1,1,1,1,1,1)/sqrt(6)
    e_P0 = np.zeros((7, 1)); e_P0[6, 0] = 1.0
    e_cross_even = np.array([[1, 1, 1, 1, 1, 1, 0]], float).T / math.sqrt(6.0)
    e_cross_odd = np.array([[1, 1, 1, -1, -1, -1, 0]], float).T / math.sqrt(6.0)
    P_P0_even = np.hstack([e_P0, e_cross_even])
    P_P0_odd = np.hstack([e_P0, e_cross_odd])
    # 3. P0 + 1st SVD mode of CROSS-only (D5[3:, 3:9], L5[3:, 3:9])
    _, _, Vdc_cr = la.svd(D5[3:, 3:9], full_matrices=True)
    _, _, Vlc_cr = la.svd(L5[3:, 3:9], full_matrices=True)
    P_P0_cr1_D = np.hstack([e_P0, np.vstack([Vdc_cr[:1, :].conj().T, [[0.0]]])])
    P_P0_cr1_L = np.hstack([e_P0, np.vstack([Vlc_cr[:1, :].conj().T, [[0.0]]])])
    # 4. P0-only (2x1) — what happens if ALL 6 cross k4<->kX states are completely decoupled first by M_4X!
    P_P0_only = e_P0
    # 5. Cross-only (2x6) — excluding P0
    P_cross6 = np.vstack([np.eye(6), np.zeros((1, 6))])
    # 6. 2D subspace of M_dc_4X / M_lm_4X (e.g. P0 + lightest 4X mode of M_4X)
    _, _, Vd_4x = la.svd(M_dc_4X, full_matrices=True)
    _, _, Vl_4x = la.svd(M_lm_4X, full_matrices=True)
    # Note last row Vd_4x[6] is P0, rows 4, 5 are lightest 4X pair
    P_4X_light2_D = Vd_4x[[6, 5], :].conj().T
    P_4X_light2_L = Vl_4x[[6, 5], :].conj().T

    restrict_tests = [
        ('2x2_rowspace_exact', P_svd2_D, P_svd2_L),
        ('2x2_P0_plus_cross_even', P_P0_even, P_P0_even),
        ('2x2_P0_plus_cross_odd', P_P0_odd, P_P0_odd),
        ('2x2_P0_plus_cross_sv0', P_P0_cr1_D, P_P0_cr1_L),
        ('2x2_M4X_P0_plus_lightest4X', P_4X_light2_D, P_4X_light2_L),
        ('2x1_P0_only_6cross_decoupled', P_P0_only, P_P0_only),
        ('2x6_cross_only_no_P0', P_cross6, P_cross6),
    ]
    restrict_rows = []
    for tag, PD, PL in restrict_tests:
        D2 = D5[3:, 3:] @ PD
        L2 = L5[3:, 3:] @ PL
        Ds_r = (D5[:3, 3:] @ PD) @ la.pinv(D2) @ D5[3:, :3]
        Ls_r = (L5[:3, 3:] @ PL) @ la.pinv(L2) @ L5[3:, :3]
        Uc_ = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - REF_5P['xi_u'] * np.exp(1j * a3[0]) * U_sch)
        Dc_ = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * Ds_r)
        Lc_ = s10[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * Ls_r)
        c2, m17, _, _, _, _ = _eval_3x3_mats(Uc_, Dc_, Lc_, Unu, r21, tgt_16, math.pi)
        # Also fit free [xi_u, xi_d, xi_l] (actually fit xi_u with xi_d=xi_l=1 and also all 3 xis)
        def rv_3xi(p):
            U_f = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - p[0] * np.exp(1j * a3[0]) * U_sch)
            D_f = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - p[1] * np.exp(1j * a3[1]) * Ds_r)
            L_f = s10[:, None] * (L5[:3, :3] - p[2] * np.exp(1j * a3[2]) * Ls_r)
            _, _, pr16, dck, _ = eval_from_mats(U_f, D_f, L_f, Unu, r21, tgt_16, math.pi)
            dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5 else -5 - (5 - dck) / 50
            return np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
        opt3 = least_squares(rv_3xi, [REF_5P['xi_u'], 1.0, 1.0], bounds=([0.01, 0.01, 0.01], [200, 50, 50]), max_nfev=160)
        c2_3xi = float(np.sum(rv_3xi(opt3.x) ** 2))
        restrict_rows.append({
            'tag': tag,
            'norm_Dsch_over_ref': round(float(la.norm(Ds_r) / la.norm(D_sch)), 5),
            'norm_Lsch_over_ref': round(float(la.norm(Ls_r) / la.norm(L_sch)), 5),
            'chi2_at_5pA': round(c2, 2),
            'max17_at_5pA': round(m17, 4),
            'chi2_fit_3xi': round(c2_3xi, 2),
            'fit_xis': [round(float(x), 4) for x in opt3.x],
        })

    # (b3) Direct M_3H (M_HH + Lam * M_pert)^{-1} M_H3 testing whether any Lam, M_pert gives xi_u ~ 14 vs xi_d=xi_l=1!
    # Build Hnu heavy blocks and unit-Frob versions
    ts_nu = build_tensors_c0(Hnu, Hnu, Hnu)
    U5nu = np.tensordot(np.conj(v0), ts_nu['TU'], (0, 0))
    D5nu = np.tensordot(vd, ts_nu['TD'], (0, 0))
    L5nu = np.tensordot(v0, ts_nu['TL'], (0, 0))

    # Also build 4X mover matrices on Q_4X, u^c_4X, e^c_4X (2x2)
    qu_h = nl.get_pl(d8['QUc'][0], list(P0))
    uc_h = nl.get_pl(d8['UCc'][0], list(P0))
    ec_h = nl.get_pl(d8['EC'], list(P0))
    M_Qu_4X = _mover_mat(d8, qu_h, [e8.neg(r) for r in qu_h], Hu, S_4X)
    M_uc_4X = _mover_mat(d8, [e8.neg(r) for r in uc_h], uc_h, Hu, S_4X)
    M_ec_4X = _mover_mat(d8, ec_h, [e8.neg(r) for r in ec_h], Hl, S_4X)

    pert_rows = []
    # 1) M_3H (M_HH + Lam * M_pert)^{-1} M_H3 with M_pert = I_2 on U (2x2) / Hnu-blocks (both raw and unit-Frob H_f)
    for norm_tag, U5m, D5m, L5m in [('raw_Hf', U5, D5, L5), ('unitFrob_Hf', U5u, D5u, L5u)]:
        for pert_tag in ('Hnu_block', 'I_2_and_cross4X_suppress'):
            for Lam in (0.01, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0):
                if pert_tag == 'Hnu_block':
                    Up_hh = U5m[3:5, 3:5] + Lam * U5nu[3:5, 3:5]
                    Dp_hh = D5m[3:, 3:] + Lam * D5nu[3:, 3:]
                    Lp_hh = L5m[3:, 3:] + Lam * L5nu[3:, 3:]
                    Us_p = U5m[:3, 3:5] @ la.inv(Up_hh) @ U5m[3:5, :3]
                    Ds_p = D5m[:3, 3:] @ la.pinv(Dp_hh) @ D5m[3:, :3]
                    Ls_p = L5m[:3, 3:] @ la.pinv(Lp_hh) @ L5m[3:, :3]
                else:
                    # U: 2x2 + Lam * I_2; D, L: suppress 6 cross cols in 7D by (I_7 + Lam * M_4X^H M_4X)^{-1}
                    Us_p = U5m[:3, 3:5] @ la.inv(U5m[3:5, 3:5] + Lam * np.eye(2)) @ U5m[3:5, :3]
                    Wd = la.inv(np.eye(7) + Lam * (M_dc_4X.conj().T @ M_dc_4X) / (la.norm(M_dc_4X) ** 2 / 7.0))
                    Wl = la.inv(np.eye(7) + Lam * (M_lm_4X.conj().T @ M_lm_4X) / (la.norm(M_lm_4X) ** 2 / 7.0))
                    Ds_p = (D5m[:3, 3:] @ Wd) @ la.pinv(D5m[3:, 3:] @ Wd) @ D5m[3:, :3]
                    Ls_p = (L5m[:3, 3:] @ Wl) @ la.pinv(L5m[3:, 3:] @ Wl) @ L5m[3:, :3]
                ru = float(la.norm(Us_p) / la.norm(U_sch_u if norm_tag == 'unitFrob_Hf' else U_sch))
                rd = float(la.norm(Ds_p) / la.norm(D_sch_u if norm_tag == 'unitFrob_Hf' else D_sch))
                rl = float(la.norm(Ls_p) / la.norm(L_sch_u if norm_tag == 'unitFrob_Hf' else L_sch))
                pert_rows.append({
                    'norm': norm_tag,
                    'pert': pert_tag,
                    'Lam': Lam,
                    'rel_U_D_L': [round(ru, 5), round(rd, 5), round(rl, 5)],
                    'xi_u_over_d': round(ru / max(rd, 1e-30), 4),
                    'xi_l_over_d': round(rl / max(rd, 1e-30), 4),
                })

    # Also test: what if M_pert = -Lam * U_22? (i.e. near-cancellation in U_22) -> check eigenvalues of U5[3:5, 3:5] vs U5nu[3:5, 3:5]!
    # And check the direct ratio ||M_3H||*||M_H3|| / (||M_33|| * s_min(M_HH)) across U, D, L!
    pert_rows_best = sorted(pert_rows, key=lambda d: abs(math.log(max(1e-12, d['xi_u_over_d']) / 13.976)))[:10]

    return {
        'part': 'b',
        'time': round(time.time() - t0, 3),
        'operator_norms': op_norms,
        'block_anatomy': block_anatomy,
        'unit_frob_test': unit_frob_results,
        'restrict_2x7_to_2x2': restrict_rows,
        'M_pert_closest_to_14': pert_rows_best,
        'M_pert_sample_raw_I': [r for r in pert_rows if r['norm'] == 'raw_Hf' and r['pert'] == 'I_2_and_cross4X_suppress'][:5],
        'M_pert_sample_unit_I': [r for r in pert_rows if r['norm'] == 'unitFrob_Hf' and r['pert'] == 'I_2_and_cross4X_suppress'][:5],
    }


# ==============================================================================
# PART (c): Explicit N_nu = 3 (B 46, CRY-1695) via 4 -> X Heavy Mass
# ==============================================================================
def run_part_c(U5, D5, L5, tgt_16, s10, sdc, a3):
    t0 = time.time()
    d8 = nl.d8
    B0s, Msss = nl.precompute_neu_basis(('38', '25')) if hasattr(nl, 'precompute_neu_basis') else (None, None)
    if B0s is None:
        from sims.run2054.run import precompute_neu_basis
        B0s, Msss = precompute_neu_basis(('38', '25'))

    c25 = REF_5P['c25']
    B0 = B0s['38'] + c25 * B0s['25']
    Mss = Msss['38'] + c25 * Msss['25']
    Hnu = (B_RAW['38'] + c25 * B_RAW['25']).conj()
    Me_base = -B0 @ la.inv(Mss) @ B0.conj().T  # 20x20

    # Identify m_4X, m_X4 in S20
    m_4X = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'nu^c/singlet' and d8['places'][r] == ('4', 'X')][0]
    m_X4 = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'nu^c/singlet' and d8['places'][r] == ('X', '4')][0]
    S_4X = {m_4X, m_X4}

    # Build explicit 20x20 M_4X on L0_L + LB0_L
    L20 = nl.L0_L + nl.LB0_L
    M4X_20 = np.zeros((20, 20), np.complex128)
    M4X_20_bare = np.zeros((20, 20), np.complex128)
    pairs_4x = []
    for i, a in enumerate(L20):
        ia = d8['INDEX'][a]
        for j, b in enumerate(L20):
            ib = d8['INDEX'][b]
            if d8['INNER'][ia, ib] != -1:
                continue
            s = e8.neg(nl.add(a, b))
            if s in S_4X:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                M4X_20[i, j] += nl.eps(a, b) * nl.sgm(s) * Hnu[ia, ib] * w
                M4X_20_bare[i, j] += nl.eps(a, b) * nl.sgm(s) * Hnu[ia, ib]
                pairs_4x.append((i, j, nl.PAIRS[i % 10], nl.PAIRS[j % 10], 'L0' if i < 10 else 'LB0', 'L0' if j < 10 else 'LB0'))

    sv_M4X = la.svdvals(M4X_20)
    rk_M4X = int(np.sum(sv_M4X > 1e-10))
    idx_cross_20 = [nl.PIDX[pr] for pr in CROSS] + [10 + nl.PIDX[pr] for pr in CROSS]
    idx_pcp_20 = [nl.PIDX[pr] for pr in Pcp] + [10 + nl.PIDX[pr] for pr in Pcp]
    idx_p0_20 = [nl.PIDX[P0], 10 + nl.PIDX[P0]]

    # Precompute charged Ue at 5p_A (fixed L5, v0 at c25) for PMNS check
    rn0 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    _, _, _, _ = rn0
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * L_sch)
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))

    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - REF_5P['xi_u'] * np.exp(1j * a3[0]) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * D_sch)

    def eval_neu_state(Me_20, M40=None, lam_val=0.0):
        # 1) 20x20 singular values & Pcp/CROSS/P0 weight per mode
        U20, sv20, _ = la.svd(Me_20)
        # Ascending order
        order = np.argsort(sv20)
        sv_asc = sv20[order]
        U_asc = U20[:, order]
        w_pcp = [float(np.sum(np.abs(U_asc[idx_pcp_20, k]) ** 2)) for k in range(20)]
        w_cr = [float(np.sum(np.abs(U_asc[idx_cross_20, k]) ** 2)) for k in range(20)]
        w_p0 = [float(np.sum(np.abs(U_asc[idx_p0_20, k]) ** 2)) for k in range(20)]

        pcp_modes = [k for k in range(20) if w_pcp[k] > 0.4]
        cr_modes = [k for k in range(20) if w_cr[k] > 0.5]
        #Wait: sv_asc[0..5] (6 states of Pcp) + sv_asc[6..7] (2 states of P0) vs 12 states of CROSS!
        #Wait: Me_20 has 10 L0 + 10 LB0 = 20 states (so each Dirac/Majorana pair has 2 states in sv20!)
        #Also compute G20i, G10 (10x10!), and Gnu (3x3!) exactly as in neu_lib.py
        G20i = (U20 * (1.0 / np.maximum(sv20, 1e-120) ** 2)) @ U20.conj().T
        G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
        ev10, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
        # Identify 3 Pcp-dominated modes vs 6 CROSS-dominated modes in G10!
        pcp10_w = [float(np.sum(np.abs(U10[Pcp_IDX, k]) ** 2)) for k in range(10)]
        cr10_idx = [nl.PIDX[pr] for pr in CROSS]
        cr10_w = [float(np.sum(np.abs(U10[cr10_idx, k]) ** 2)) for k in range(10)]
        p010_w = [float(abs(U10[nl.PIDX[P0], k]) ** 2) for k in range(10)]

        Gnu = la.inv(0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T))
        evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
        r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
        Up = Ue.conj().T @ Unu
        s13 = float(abs(Up[0, 2]) ** 2)
        c13 = max(1e-30, 1.0 - s13)
        s12 = float(abs(Up[0, 1]) ** 2) / c13
        s23 = float(abs(Up[1, 2]) ** 2) / c13
        c2_full, m17_full, _, _, _, _ = _eval_3x3_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)

        # G10 mass ratios (sqrt of eigenvalues relative to mode 2 = heaviest Pcp light neutrino)
        m10_rel_nu3 = [round(math.sqrt(max(0.0, float(ev10[k]) / max(1e-60, float(ev10[2])))), 4) for k in range(10)]
        # Also 40x40 singular values if M40 passed
        sv40_min8 = []
        if M40 is not None:
            sv40 = np.sort(la.svdvals(M40))
            sv40_min8 = [float(x) for x in sv40[:8]]

        return {
            'Lam_4X': lam_val,
            'sv20_light8': [float(x) for x in sv_asc[:8]],
            'sv20_heavy_min_max': [float(sv_asc[8]), float(sv_asc[-1])] if len(sv_asc) >= 20 else [],
            'sv20_w_pcp_first8': [round(w_pcp[k], 4) for k in range(8)],
            'sv20_w_p0_first8': [round(w_p0[k], 4) for k in range(8)],
            'sv20_w_cr_mode8': round(w_cr[8], 4),
            'G10_sqrt_rel_mode2': m10_rel_nu3,
            'G10_pcp_w': [round(x, 3) for x in pcp10_w],
            'G10_cr_w': [round(x, 3) for x in cr10_w],
            'G10_p0_w': [round(x, 3) for x in p010_w],
            'PMNS': {'s2_12': round(s12, 5), 's2_23': round(s23, 5), 's2_13': round(s13, 6), 'r21': round(r21, 6)},
            'chi2_5pA': round(c2_full, 2),
            'max17_5pA': round(m17_full, 4),
            'sv40_min8': sv40_min8,
        }

    # Scan Lambda_{4X} directly in Me_20 + Lam * M4X_20 AND M40 = [[Lam * M4X_20, B0], [B0^H, Mss]]
    scan_lam4x = []
    for Lam in (0.0, 1e-2, 0.1, 1.0, 10.0, 1e2, 1e4, 1e6, 1e9, 1e12, 1e15):
        Me_tot = Me_base + Lam * M4X_20
        M40 = np.block([[Lam * M4X_20, B0], [B0.conj().T, Mss]])
        # Note: for huge Lam=1e12..1e15, M_tot @ M_tot^H has condition number ~ 1e30 -> G20i loses precision in float64!
        # Let's check exact block Schur analytically at Lam -> inf AND report numerical G20i up to Lam=1e6!
        # Wait: for Lam >= 1e7, SVD of Me_tot has sv[0..7] accurate ONLY if we use SVD, wait: SVD of Me_tot IS accurate to ~1e-16 * Lam for sv >= 1e-16*Lam, so at Lam=1e12 in float64, sv[0..7] ~ O(1) gets swamped by roundoff 1e-16*1e12 = 1e-4!
        # So let's keep numeric float64 scan up to Lam = 1e6 AND also compute the exact asymptotic (Lam -> inf) Pcp+P0 8x8 decoupling limit cleanly without ill-conditioned cancellation!
        if Lam <= 1e6:
            scan_lam4x.append(eval_neu_state(Me_tot, M40, Lam))

    # Exact asymptotic Lam -> infinity limit on the 8-dim Pcp+P0 subspace (zero condition-number loss!):
    # Recall: in Me_20 = [[M_00 (8x8), M_0C (8x12)], [M_C0 (12x8), Lam*M_4X_C (12x12) + M_CC]],
    # (1) Effective 8x8 mass matrix integrating out CROSS: M_eff_8 = M_00 - M_0C @ inv(Lam*M_4X_C + M_CC) @ M_C0 -> M_00 (as Lam -> inf)
    # (2) Exact limit of G_20i[Pcp, Pcp]^{-1}: as proven, Schur complement of Me_tot @ Me_tot^H integrating out CROSS
    #     converges to M_00 @ M_00^H + O(1/Lam)!! Let's verify both!
    idx8 = idx_pcp_20 + idx_p0_20  # 8 states (3 Pcp L0 + 3 Pcp LB0 + 1 P0 L0 + 1 P0 LB0)
    M_00 = Me_base[np.ix_(idx8, idx8)]
    U8, sv8, _ = la.svd(M_00)
    G8i = (U8 * (1.0 / np.maximum(sv8, 1e-120) ** 2)) @ U8.conj().T
    Gnu_asym = la.inv(0.5 * (G8i[:3, :3] + G8i[:3, :3].conj().T))
    evn_as, Unu_as = np.linalg.eigh(0.5 * (Gnu_asym + Gnu_asym.conj().T))
    r21_as = float((evn_as[1] - evn_as[0]) / max(1e-30, evn_as[2] - evn_as[0]))
    Up_as = Ue.conj().T @ Unu_as
    s13_as = float(abs(Up_as[0, 2]) ** 2)
    c13_as = max(1e-30, 1.0 - s13_as)
    c2_as, m17_as, _, _, _, _ = _eval_3x3_mats(Uc, Dc, Lc, Unu_as, r21_as, tgt_16, math.pi)
    asym_8x8 = {
        'sv8_asc': [round(float(x), 6) for x in np.sort(sv8)],
        'PMNS': {
            's2_12': round(float(abs(Up_as[0, 1]) ** 2) / c13_as, 5),
            's2_23': round(float(abs(Up_as[1, 2]) ** 2) / c13_as, 5),
            's2_13': round(s13_as, 6),
            'r21': round(r21_as, 6),
        },
        'chi2_5pA': round(c2_as, 2),
        'max17_5pA': round(m17_as, 4),
    }

    # Also test: what if P_0 = {4, X} ALSO receives a Higgs/EW-scale mass (Lam_P0) in M_00, OR what if Mss has heavy 4->X weight?
    # Test S20 heavy 4/X lifting in Mss: scale S20 states touching '4' or 'X' (7 + 7 - 2 = 12 movers, or just m_4X/m_X4) by sqrt(Lam_S)
    s20_has_4X = [i for i, r in enumerate(nl.S20_L) if ('4' in d8['places'][r] or 'X' in d8['places'][r])]
    s20_is_4X = [i for i, r in enumerate(nl.S20_L) if d8['places'][r] in (('4', 'X'), ('X', '4'))]
    s20_tests = []
    for tag_s, idxs_s in [('only_4X_X4', s20_is_4X), ('all_12_touching_4_or_X', s20_has_4X)]:
        for lamS in (1.0, 10.0, 1e3, 1e6):
            W_s = np.ones(20, float)
            W_s[idxs_s] = math.sqrt(lamS)
            Mss_w = (W_s[:, None] * W_s[None, :]) * Mss
            if np.linalg.cond(Mss_w) > 1e14:
                continue
            Me_w = -B0 @ la.inv(Mss_w) @ B0.conj().T
            res_w = eval_neu_state(Me_w, None, lamS)
            res_w['s20_mode'] = tag_s
            s20_tests.append(res_w)

    # Also test: what if M_4X^(20) pairs CROSS L0<->LB0 AND we add a diagonal/P0 Higgs mass Lam_P0 on P0={4,X}
    # at Lam_4X = 1e4 (say M_Z/2 scale relative to Me_base ~ 1e-4)? Wait: let's test Lam_P0 = 0 vs 1e4 at Lam_4X = 1e4!
    M_P0_proj = np.zeros((20, 20), np.complex128)
    M_P0_proj[nl.PIDX[P0], 10 + nl.PIDX[P0]] = 1.0
    M_P0_proj[10 + nl.PIDX[P0], nl.PIDX[P0]] = 1.0
    p0_lifted = eval_neu_state(Me_base + 1e4 * M4X_20 + 1e2 * M_P0_proj, None, 1e4)

    #Wait: check whether M_40 WITH Lam_4X in M_ss (additive M_4X inside S20?) works:
    # S20 has 20 movers; m_{4X} + S_{20} -> S_{20} is already Mss!
    return {
        'part': 'c',
        'time': round(time.time() - t0, 3),
        'M4X_20_exact': {
            'rank': rk_M4X,
            'n_nonzero_pairs': len(pairs_4x),
            'svs': [round(float(x), 5) for x in sv_M4X],
            'Pcp_block_norm': round(float(la.norm(M4X_20[np.ix_(idx_pcp_20, idx_pcp_20)])), 12),
            'Pcp_to_all_norm': round(float(la.norm(M4X_20[idx_pcp_20, :])), 12),
            'P0_to_all_norm': round(float(la.norm(M4X_20[idx_p0_20, :])), 12),
            'sample_pairs': [(a, b, la, lb) for _, _, a, b, la, lb in pairs_4x[:6]],
        },
        'scan_Lam4X_on_Me20_and_M40': scan_lam4x,
        'exact_asymptotic_Lam_inf_8x8': asym_8x8,
        'Lam4X_1e4_with_P0_1e2': p0_lifted,
        's20_Mss_lifting_tests': [
            {k: d[k] for k in ('s20_mode', 'Lam_4X', 'G10_sqrt_rel_mode2', 'PMNS', 'chi2_5pA', 'max17_5pA')}
            for d in s20_tests
        ],
    }


def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / REF_5P['M1']) * v8
    vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    s10 = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], float)
    sdc = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], float)
    a3 = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]

    res_a = run_part_a(U5, D5, L5, Unu, r21, tgt_16, s10, sdc, a3)
    res_b = run_part_b(U5, D5, L5, v0, vd, Unu, r21, tgt_16, s10, sdc, a3)
    res_c = run_part_c(U5, D5, L5, tgt_16, s10, sdc, a3)

    out = {
        'run': 2064,
        'total_time_s': round(time.time() - t0, 3),
        'part_a': res_a,
        'part_b': res_b,
        'part_c': res_c,
    }
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)

    print(f"RUN 2064 COMPLETED IN {out['total_time_s']}s")
    print("=" * 80)
    for k in ('part_a', 'part_b', 'part_c'):
        print(f"=== {k.upper()} ===")
        print(json.dumps(out[k], indent=2))
        print("=" * 80)


if __name__ == '__main__':
    main()
