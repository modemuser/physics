"""Run 2066: Fix N_nu = 3 (CRY-1695 / B 46) in the True 40x40 Neutral Block."""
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
from scipy.optimize import least_squares, minimize

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from physics import e8, tick
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, CROSS, P10_ORD, Pcp_IDX, B_RAW, canon_vecs,
    precompute_neu_basis, eval_from_mats, score17,
)
from sims.run2057.run import (
    NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

REF_5P = {
    'M2': 21.192537,
    'xi_u': 13.976348,
    'c25': 0.535474,
    'au_pi': -0.520726,
    'ad_pi': 0.303030,
}


def eval_chi2_17(Uc, Dc, Lc, Unu, r21, tgt_16, tanb=math.pi):
    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tanb)
    if np.any(f16 >= 1e8):
        return 1e9, 1e9, np.ones(17) * 50.0, pr16, dck, dpm
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm


def build_4x_adjoint_blocks(Hnu, d8):
    """Build m_4X, m_X4 adjoint blocks on L0+LB0 (20x20) and S20 (20x20)."""
    m_4X = [r for r in nl.S20_L if d8['places'][r] == ('4', 'X')][0]
    m_X4 = [r for r in nl.S20_L if d8['places'][r] == ('X', '4')][0]
    S_4X = {m_4X, m_X4}

    L20 = nl.L0_L + nl.LB0_L
    M4X_20_wt = np.zeros((20, 20), np.complex128)
    M4X_20_bare = np.zeros((20, 20), np.float64)
    for i, a in enumerate(L20):
        ia = d8['INDEX'][a]
        for j, b in enumerate(L20):
            ib = d8['INDEX'][b]
            if d8['INNER'][ia, ib] != -1:
                continue
            s = e8.neg(nl.add(a, b))
            if s in S_4X:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                c_bare = nl.eps(a, b) * nl.sgm(s)
                M4X_20_bare[i, j] += c_bare
                M4X_20_wt[i, j] += c_bare * Hnu[ia, ib] * w

    M4X_ss_wt = np.zeros((20, 20), np.complex128)
    M4X_ss_bare = np.zeros((20, 20), np.float64)
    for i, j, a, b, s in nl.NEU_M:
        if s in S_4X:
            ia, ib = d8['INDEX'][a], d8['INDEX'][b]
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            c_bare = nl.eps(a, b) * nl.sgm(s)
            M4X_ss_bare[i, j] += c_bare
            M4X_ss_wt[i, j] += c_bare * Hnu[ia, ib] * w

    return M4X_20_wt, M4X_ss_wt, M4X_20_bare, M4X_ss_bare


def precompute_m4x_ss_basis(d8, keys=('38', '25', '18', '13')):
    m_4X = [r for r in nl.S20_L if d8['places'][r] == ('4', 'X')][0]
    m_X4 = [r for r in nl.S20_L if d8['places'][r] == ('X', '4')][0]
    S_4X = {m_4X, m_X4}
    out = {}
    for k in keys:
        Hm = B_RAW[k].conj()
        M = np.zeros((20, 20), np.complex128)
        for i, j, a, b, s in nl.NEU_M:
            if s in S_4X:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                M[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[d8['INDEX'][a], d8['INDEX'][b]] * w
        out[k] = M
    return out


def solve_neutral_20_and_8(B0, Mss, M4X_20=None, M4X_ss=None, Lam=0.0,
                           idx_L8=None, idx_S8=None, mode='20_seesaw'):
    """Solve neutral sector either via 20x20 seesaw, 40x40 direct, or exact 8x8 decoupled."""
    if mode == '8x8_exact':
        B0_8 = B0[np.ix_(idx_L8, idx_S8)]
        Mss_8 = Mss[np.ix_(idx_S8, idx_S8)]
        Me_8 = -B0_8 @ la.pinv(Mss_8) @ B0_8.conj().T
        U8, sv8, _ = la.svd(Me_8)
        G8i = (U8 * (1.0 / np.maximum(sv8, 1e-120) ** 2)) @ U8.conj().T
        # Map back to 10-dim L0 space (3 Pcp + 1 P0 + 6 zero cross entries)
        G4 = la.pinvh(0.5 * (G8i[:4, :4] + G8i[:4, :4].conj().T))
        ev4, U4 = np.linalg.eigh(0.5 * (G4 + G4.conj().T))
        # Reconstruct 10-vector v0 (with Pcp at Pcp_IDX, P0 at PIDX[P0], CROSS=0)
        v0_4 = U4[:, 0]
        v0_10 = np.zeros(10, np.complex128)
        for k_loc, k10 in enumerate(Pcp_IDX + [nl.PIDX[P0]]):
            v0_10[k10] = v0_4[k_loc]
        idx_max = int(np.argmax(np.abs(v0_10)))
        if abs(v0_10[idx_max]) > 1e-30:
            v0_10 *= np.conj(v0_10[idx_max]) / abs(v0_10[idx_max])
        # Build v8 (second heaviest / mode 8 substitute in 4D: U4[:, 3] or mode 2/3)
        Gnu = la.inv(0.5 * (G8i[:3, :3] + G8i[:3, :3].conj().T))
        evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
        r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
        return dict(sv=sv8, ev_L=ev4, U_L=U4, v0=v0_10, Unu=Unu, r21=r21, evn=evn, Gnu=Gnu,
                    B0_8_sv=la.svdvals(B0_8), Mss_8_sv=la.svdvals(Mss_8), Me_8=Me_8)

    Mss_tot = Mss + (Lam * M4X_ss if (M4X_ss is not None and Lam != 0.0) else 0.0)
    M20_top = (Lam * M4X_20) if (M4X_20 is not None and Lam != 0.0) else np.zeros((20, 20), np.complex128)
    if mode == '20_seesaw':
        Me = M20_top - B0 @ la.inv(Mss_tot) @ B0.conj().T
        U, sv, _ = la.svd(Me)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    elif mode == '40_direct':
        M40 = np.block([[M20_top, B0], [B0.conj().T, Mss_tot]])
        U40, sv, _ = la.svd(M40)
        G40i = (U40 * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U40.conj().T
        G20i = G40i[:20, :20]
    else:
        raise ValueError(mode)

    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10 = canon_vecs(U10)
    Gnu = la.inv(0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T))
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return dict(sv=np.sort(sv), ev_L=ev10, U_L=U10, v0=U10[:, 0], Unu=Unu, r21=r21, evn=evn, Gnu=Gnu)


def compute_pmns_obs(Ue, Unu, r21):
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2]) ** 2)
    c13 = max(1e-30, 1.0 - s13)
    s12 = float(abs(Up[0, 1]) ** 2) / c13
    s23 = float(abs(Up[1, 2]) ** 2) / c13
    return s12, s23, s13, r21


def build_charged_mats(ts, v0, vd, M2, xi_u, c25, au, ad):
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    B = LAM38_P6 / c25
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
    sdc = np.array([c25, 1.0 / B, B], float)
    al = -au - ad

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-12:
        return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(1j * au) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al) * L_sch)
    return Uc, Dc, Lc


def main():
    t0 = time.time()
    d8 = nl.d8
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18', '13'))
    M4X_ss_basis = precompute_m4x_ss_basis(d8, ('38', '25', '18', '13'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    c25_0 = REF_5P['c25']
    B0_0 = B0s['38'] + c25_0 * B0s['25']
    Mss_0 = Msss['38'] + c25_0 * Msss['25']
    Hnu_0 = (B_RAW['38'] + c25_0 * B_RAW['25']).conj()
    M4X_20_wt, M4X_ss_wt, M4X_20_bare, M4X_ss_bare = build_4x_adjoint_blocks(Hnu_0, d8)

    # Index partitions
    idx_L8 = [nl.PIDX[pr] for pr in Pcp] + [nl.PIDX[P0]] + [10 + nl.PIDX[pr] for pr in Pcp] + [10 + nl.PIDX[P0]]
    pcp_set = set(Pcp) | {(b, a) for (a, b) in Pcp}
    p0_set = {P0, (P0[1], P0[0])}
    idx_S8_pcp = [i for i, r in enumerate(nl.S20_L) if d8['places'][r] in pcp_set]
    idx_S8_p0 = [i for i, r in enumerate(nl.S20_L) if d8['places'][r] in p0_set]
    idx_S8 = idx_S8_pcp + idx_S8_p0
    idx_S12_cr = [i for i in range(20) if i not in idx_S8]

    # =========================================================================
    # PART 1: Full 40x40 neutral table & true E8 adjoint m_4X rank/spectrum
    # =========================================================================
    rk_20_bare = int(np.linalg.matrix_rank(M4X_20_bare, tol=1e-9))
    rk_ss_bare = int(np.linalg.matrix_rank(M4X_ss_bare, tol=1e-9))
    M4X_40_bare = la.block_diag(M4X_20_bare, M4X_ss_bare)
    rk_40_bare = int(np.linalg.matrix_rank(M4X_40_bare, tol=1e-9))

    rk_20_wt = int(np.sum(la.svdvals(M4X_20_wt) > 1e-9))
    rk_ss_wt = int(np.sum(la.svdvals(M4X_ss_wt) > 1e-9))
    M4X_40_wt = la.block_diag(M4X_20_wt, M4X_ss_wt)
    rk_40_wt = int(np.sum(la.svdvals(M4X_40_wt) > 1e-9))

    # Verify across a second reflection order (reversed standard order & bipartite order)
    rev_ord = tuple(reversed(tick.STANDARD_ORDER))
    W_rev = tick.tick_matrix(rev_ord)
    assert tick.matrix_order(W_rev) == 30
    b_rev = tick.day_vector(rev_ord)
    bip_ord = (0, 2, 4, 6, 8, 1, 3, 5, 7)
    W_bip = tick.tick_matrix(bip_ord)
    assert tick.matrix_order(W_bip) == 30
    assert all(b_rev[k] == int(d8['b'][k]) for k in range(8))

    # Check exact block couplings of B0 and Mss on 8x8 vs 12x12
    B0_88 = B0_0[np.ix_(idx_L8, idx_S8)]
    Mss_88 = Mss_0[np.ix_(idx_S8, idx_S8)]
    B0_pcp_pcp = B0_0[np.ix_([nl.PIDX[pr] for pr in Pcp] + [10 + nl.PIDX[pr] for pr in Pcp], idx_S8_pcp)]
    B0_p0_s8 = B0_0[np.ix_([nl.PIDX[P0], 10 + nl.PIDX[P0]], idx_S8)]
    B0_pcp_s0 = B0_0[np.ix_([nl.PIDX[pr] for pr in Pcp] + [10 + nl.PIDX[pr] for pr in Pcp], idx_S8_p0)]
    Mss_p0_s8 = Mss_0[np.ix_(idx_S8_p0, idx_S8)]

    scan_40 = []
    for Lam in (0.0, 1e2, 1e4, 1e6, 1e12):
        M40 = np.block([[Lam * M4X_20_wt, B0_0], [B0_0.conj().T, Mss_0 + Lam * M4X_ss_wt]])
        sv40 = np.sort(la.svdvals(M40))
        rk40 = int(np.sum(sv40 > 1e-10 * max(1.0, sv40[-1])))
        rk40_abs = int(np.sum(sv40 > 1e-9))
        # Also 20x20 seesaw singular values
        Me20 = Lam * M4X_20_wt - B0_0 @ la.inv(Mss_0 + Lam * M4X_ss_wt) @ B0_0.conj().T
        sv20 = np.sort(la.svdvals(Me20))
        scan_40.append({
            'Lam': Lam,
            'rank_M40_abs1e-9': rk40_abs,
            'rank_M40_rel1e-10': rk40,
            'sv40_min4': [float(x) for x in sv40[:4]],
            'sv40_12_to_19': [float(x) for x in sv40[12:20]],
            'sv40_max4': [float(x) for x in sv40[-4:]],
            'sv20_min8': [float(x) for x in sv20[:8]],
            'sv20_heavy_min_max': [float(sv20[8]), float(sv20[-1])],
        })

    part1 = {
        'M4X_ranks': {
            'bare_20': rk_20_bare, 'bare_ss': rk_ss_bare, 'bare_40': rk_40_bare,
            'wt_20': rk_20_wt, 'wt_ss': rk_ss_wt, 'wt_40': rk_40_wt,
        },
        'second_order_rev_std_W_order': 30,
        'B0_8x8_svs': [round(float(x), 6) for x in la.svdvals(B0_88)],
        'Mss_8x8_svs': [round(float(x), 6) for x in la.svdvals(Mss_88)],
        'B0_P0_to_S8_fro': float(la.norm(B0_p0_s8)),
        'B0_Pcp_to_S0_fro': float(la.norm(B0_pcp_s0)),
        'Mss_P0_to_S8_fro': float(la.norm(Mss_p0_s8)),
        'B0_Pcp_to_Spcp_svs': [round(float(x), 6) for x in la.svdvals(B0_pcp_pcp)],
        'scan_Lam4X_40x40': scan_40,
    }

    # =========================================================================
    # PART 2: Inspect decoupled 8x8 sector at Lam=0, Lam=1e6, Lam=inf (8x8)
    # =========================================================================
    # Baseline 5p_A (Lam=0)
    res_lam0 = solve_neutral_20_and_8(B0_0, Mss_0, M4X_20_wt, M4X_ss_wt, 0.0, idx_L8, idx_S8, '20_seesaw')
    v0_ref = res_lam0['v0']
    vd_ref = v0_ref + (-1.0 / ((PHI_GOLD ** 2) * (REF_5P['M2'] ** 2))) * res_lam0['U_L'][:, 8]
    vd_ref /= la.norm(vd_ref)
    Uc0, Dc0, Lc0 = build_charged_mats(ts, v0_ref, vd_ref, REF_5P['M2'], REF_5P['xi_u'],
                                       c25_0, REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi)
    _, Ue0 = np.linalg.eigh(0.5 * (Lc0.conj().T @ Lc0 + (Lc0.conj().T @ Lc0).conj().T))
    c2_0, m17_0, _, _, _, _ = eval_chi2_17(Uc0, Dc0, Lc0, res_lam0['Unu'], res_lam0['r21'], tgt_16)
    pmns_0 = compute_pmns_obs(Ue0, res_lam0['Unu'], res_lam0['r21'])

    # Lam = 1e6 in 20_seesaw AND 40_direct, plus exact 8x8 limit
    part2_cases = {}
    for tag, mode, lam_v in [
        ('lam0_20_baseline', '20_seesaw', 0.0),
        ('lam0_40_direct', '40_direct', 0.0),
        ('lam1e6_20_seesaw', '20_seesaw', 1e6),
        ('lam1e6_40_direct', '40_direct', 1e6),
        ('exact_8x8_decoupled', '8x8_exact', 0.0),
    ]:
        rn = solve_neutral_20_and_8(B0_0, Mss_0, M4X_20_wt, M4X_ss_wt, lam_v, idx_L8, idx_S8, mode)
        v0_c = rn['v0']
        # Note: in 8x8 decoupled, CROSS modes are decoupled (or lifted to O(Lam^2));
        # test both vd=v0_c (since mode 8 is a CROSS mode at Lam>=1e6!) and vd=vd_ref
        if mode == '8x8_exact':
            vd_c = v0_c.copy()
        else:
            # Find if mode 8 is light or heavy; in G10, the 6 CROSS modes sit at indices 4..9!
            vd_c = v0_c.copy()
        mats = build_charged_mats(ts, v0_c, vd_c, REF_5P['M2'], REF_5P['xi_u'],
                                  c25_0, REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi)
        if mats is None:
            # U5[3:5, 3:5] singular (e.g. v0[P0] == 0): still evaluate PMNS using Ue0!
            s12, s23, s13, r21 = compute_pmns_obs(Ue0, rn['Unu'], rn['r21'])
            c2, m17 = 1e9, 1e9
        else:
            Uc, Dc, Lc = mats
            _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
            s12, s23, s13, r21 = compute_pmns_obs(Ue, rn['Unu'], rn['r21'])
            c2, m17, pulls, _, dck, _ = eval_chi2_17(Uc, Dc, Lc, rn['Unu'], r21, tgt_16)

        # Also check chi2 using vd_ref (if v0_c is kept only in L/U or vd=v0+cd*U[:,8] from lam0)
        mats_refv = build_charged_mats(ts, v0_ref, vd_ref, REF_5P['M2'], REF_5P['xi_u'],
                                       c25_0, REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi)
        c2_refv, m17_refv, _, _, _, _ = eval_chi2_17(*mats_refv, rn['Unu'], r21, tgt_16)
        s12_rv, s23_rv, s13_rv, _ = compute_pmns_obs(Ue0, rn['Unu'], r21)

        pcp_w = float(np.sum(np.abs(v0_c[Pcp_IDX]) ** 2))
        p0_w = float(abs(v0_c[nl.PIDX[P0]]) ** 2)
        cr_w = float(1.0 - pcp_w - p0_w)
        part2_cases[tag] = {
            'PMNS_self_v0': {'s2_12': round(s12, 6), 's2_23': round(s23, 6), 's2_13': round(s13, 6), 'r21': round(r21, 6)},
            'chi2_5pA_self_v0': round(c2, 2),
            'max17_self_v0': round(m17, 4),
            'PMNS_with_5pA_Ue': {'s2_12': round(s12_rv, 6), 's2_23': round(s23_rv, 6), 's2_13': round(s13_rv, 6), 'r21': round(r21, 6)},
            'chi2_5pA_with_ref_charged': round(c2_refv, 2),
            'v0_weights_Pcp_P0_CR': [round(pcp_w, 5), round(p0_w, 5), round(cr_w, 5)],
            'v0_abs': [round(float(abs(x)), 5) for x in v0_c],
            'ev_L_rel_mode2': [round(float(x / max(1e-30, rn['ev_L'][min(2, len(rn['ev_L'])-1)])), 6) for x in rn['ev_L']],
            'sv_light': [round(float(x), 6) for x in rn['sv'][:8]],
        }

    # Exact check: when v0[CROSS] = 0 (only Pcp + P0 active), U32, U23, D23, L23 vanish identically!
    v_no_cross = np.zeros(10, np.complex128)
    for k_idx in Pcp_IDX + [nl.PIDX[P0]]:
        v_no_cross[k_idx] = 1.0
    U5_nc = np.tensordot(np.conj(v_no_cross), ts['TU'], (0, 0))
    D5_nc = np.tensordot(v_no_cross, ts['TD'], (0, 0))
    L5_nc = np.tensordot(v_no_cross, ts['TL'], (0, 0))
    part2_cases['v0_no_cross_block_norms'] = {
        'U32_fro': float(la.norm(U5_nc[:3, 3:5])),
        'U23_fro': float(la.norm(U5_nc[3:5, :3])),
        'D23_fro': float(la.norm(D5_nc[3:5, :3])),
        'L23_fro': float(la.norm(L5_nc[3:5, :3])),
        'U22_fro': float(la.norm(U5_nc[3:5, 3:5])),
        'D27_fro': float(la.norm(D5_nc[3:5, 3:])),
        'L27_fro': float(la.norm(L5_nc[3:5, 3:])),
    }

    # =========================================================================
    # PART 3: Can c25, c18*H18, and (M2, xi_u, c25, au, ad) recover chi2 < 20
    #         on the decoupled 8x8 neutral block with N_nu = 3 satisfied?
    # =========================================================================
    # Helper to solve decoupled 8x8 for arbitrary H_nu = H_38 + c25*H_25 + c18*H_18 + c13*H_13
    B0_8_basis = {k: B0s[k][np.ix_(idx_L8, idx_S8)] for k in ('38', '25', '18', '13')}
    Mss_8_basis = {k: Msss[k][np.ix_(idx_S8, idx_S8)] for k in ('38', '25', '18', '13')}
    # Also prepare 20x20 with Lam4X = 1e6 for cross-verification of winner!

    def solve_8x8_weights(c25, c18=0.0, c13=0.0):
        B8 = B0_8_basis['38'] + c25 * B0_8_basis['25'] + c18 * B0_8_basis['18'] + c13 * B0_8_basis['13']
        M8 = Mss_8_basis['38'] + c25 * Mss_8_basis['25'] + c18 * Mss_8_basis['18'] + c13 * Mss_8_basis['13']
        if np.linalg.matrix_rank(M8, tol=1e-9) == 0:
            return None
        Me8 = -B8 @ la.pinv(M8) @ B8.conj().T
        U8, sv8, _ = la.svd(Me8)
        G8i = (U8 * (1.0 / np.maximum(sv8, 1e-120) ** 2)) @ U8.conj().T
        G4 = la.pinvh(0.5 * (G8i[:4, :4] + G8i[:4, :4].conj().T))
        ev4, U4 = np.linalg.eigh(0.5 * (G4 + G4.conj().T))
        v0_4 = U4[:, 0]
        v0_10 = np.zeros(10, np.complex128)
        for k_loc, k10 in enumerate(Pcp_IDX + [nl.PIDX[P0]]):
            v0_10[k10] = v0_4[k_loc]
        idx_max = int(np.argmax(np.abs(v0_10)))
        if abs(v0_10[idx_max]) > 1e-30:
            v0_10 *= np.conj(v0_10[idx_max]) / abs(v0_10[idx_max])
        Gnu = la.inv(0.5 * (G8i[:3, :3] + G8i[:3, :3].conj().T))
        evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
        r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
        return v0_10, U4, ev4, Unu, r21

    # 3A: Scan c25 in [-4, 4] on 8x8 with Ue0 (and self v0) for PMNS chi2 alone
    pmns_tgt = np.array([NUFIT24['s2_12'], NUFIT24['s2_23'], NUFIT24['s2_13'], NUFIT24['dm2_21'] / NUFIT24['dm2_31']])
    pmns_sig = SIGMA17_PDG[12:16]

    def pmns_chi2(s12, s23, s13, r21):
        arr = np.array([max(s12, 1e-12), max(s23, 1e-12), max(s13, 1e-12), max(r21, 1e-12)])
        return float(np.sum((np.log(arr / pmns_tgt) / pmns_sig) ** 2))

    scan_c25_hits = []
    for c25_v in np.linspace(-3.0, 3.0, 121):
        res8 = solve_8x8_weights(float(c25_v))
        if res8 is None:
            continue
        v0_c, U4, ev4, Unu, r21 = res8
        s12, s23, s13, _ = compute_pmns_obs(Ue0, Unu, r21)
        pc2 = pmns_chi2(s12, s23, s13, r21)
        p0_w = float(abs(v0_c[nl.PIDX[P0]]) ** 2)
        scan_c25_hits.append((pc2, float(c25_v), s12, s23, s13, r21, p0_w))
    scan_c25_hits.sort(key=lambda t: t[0])

    # 3B: 2D grid scan (c25, c18) for PMNS chi2 on 8x8
    scan_2d_hits = []
    c25_grid = np.linspace(-2.5, 2.5, 41)
    c18_grid = np.linspace(-2.5, 2.5, 41)
    for c25_v in c25_grid:
        for c18_v in c18_grid:
            res8 = solve_8x8_weights(float(c25_v), float(c18_v))
            if res8 is None:
                continue
            v0_c, U4, ev4, Unu, r21 = res8
            s12, s23, s13, _ = compute_pmns_obs(Ue0, Unu, r21)
            pc2 = pmns_chi2(s12, s23, s13, r21)
            p0_w = float(abs(v0_c[nl.PIDX[P0]]) ** 2)
            scan_2d_hits.append((pc2, float(c25_v), float(c18_v), s12, s23, s13, r21, p0_w))
    scan_2d_hits.sort(key=lambda t: t[0])

    # 3B-extra: Nelder-Mead + Powell optimization of (c25, c18, c13) on decoupled 6x6 Pcp block for PMNS chi2
    def opt_pmns_6x6(use_c13=False, seed_2op=None):
        best_p = {'pmns_chi2': 1e12}
        starts_p = (
            [[0.535, 0.0], [0.371, -0.381], [1.375, -2.5], [-1.6, 1.5], [-0.5, 0.5],
             [3.0, -3.0], [-3.0, 3.0], [0.2, 0.5], [-0.2, -0.5], [1.0, 1.0], [-1.0, -1.0]]
            if not use_c13 else
            [[0.37148, -0.38145, 0.0], [0.37148, -0.38145, 0.2], [0.37148, -0.38145, -0.2],
             [0.535, 0.0, 0.0], [1.375, -2.5, 0.0], [-1.0, 1.0, 1.0], [0.5, -1.0, 0.5]]
        )
        if seed_2op is not None and use_c13:
            starts_p.insert(0, list(seed_2op) + [0.0])
        for x0 in starts_p:
            def obj_pmns(p):
                c25_v, c18_v = float(p[0]), float(p[1])
                c13_v = float(p[2]) if use_c13 else 0.0
                res8 = solve_8x8_weights(c25_v, c18_v, c13_v)
                if res8 is None:
                    return 1e9
                _, _, _, Unu, r21 = res8
                s12, s23, s13, _ = compute_pmns_obs(Ue0, Unu, r21)
                return pmns_chi2(s12, s23, s13, r21)
            opt = minimize(obj_pmns, x0, method='Nelder-Mead', options={'maxiter': 500, 'xatol': 1e-6, 'fatol': 1e-4})
            c2 = float(opt.fun)
            if c2 < best_p['pmns_chi2']:
                res8 = solve_8x8_weights(float(opt.x[0]), float(opt.x[1]), float(opt.x[2]) if use_c13 else 0.0)
                _, _, _, Unu, r21 = res8
                s12, s23, s13, _ = compute_pmns_obs(Ue0, Unu, r21)
                best_p = {
                    'pmns_chi2': round(c2, 3),
                    'params': [float(z) for z in opt.x],
                    's2_12': round(s12, 5), 's2_23': round(s23, 5), 's2_13': round(s13, 5), 'r21': round(r21, 5),
                }
        return best_p

    best_pmns_2op = opt_pmns_6x6(False)
    best_pmns_3op = opt_pmns_6x6(True, best_pmns_2op['params'])

    rn_b3 = solve_8x8_weights(*best_pmns_3op['params'])
    c2_best3op_refCh, m17_b3, pulls_b3, _, _, _ = eval_chi2_17(Uc0, Dc0, Lc0, rn_b3[3], rn_b3[4], tgt_16)
    rn_b2 = solve_8x8_weights(*best_pmns_2op['params'], 0.0)
    c2_best2op_refCh, m17_b2, pulls_b2, _, _, _ = eval_chi2_17(Uc0, Dc0, Lc0, rn_b2[3], rn_b2[4], tgt_16)

    # 3C: Full 17-observable optimization on decoupled 8x8 WITH explicit Higgs P0 component c_P0 * e_P0
    # (since B0_P0_to_S8 == 0 decouples P0 from Pcp, P0 VEV c_P0 must be supplied for U5[3:5,3:5] != 0!)
    au0, ad0 = REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi
    def fit_8x8_with_P0(tag, use_c18=True, use_c13=False):
        best = {'chi2': 1e12}
        b2p = best_pmns_2op['params']
        starts_f = [
            [REF_5P['M2'], REF_5P['xi_u'], b2p[0], b2p[1], 0.0, 0.02, au0, ad0],
            [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], -0.38, 0.0, 0.02, au0, ad0],
            [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], 0.0, 0.0, 0.02, au0, ad0],
        ]
        for x0 in starts_f:
            def obj_full(p):
                M2, xiu, c25_v, c18_v, c13_v, cP0, au, ad = p
                if M2 < 5 or xiu < 1 or c25_v < 0.05 or abs(cP0) < 1e-4:
                    return 1e9
                if not use_c18:
                    c18_v = 0.0
                if not use_c13:
                    c13_v = 0.0
                rn8 = solve_8x8_weights(c25_v, c18_v, c13_v)
                if rn8 is None:
                    return 1e9
                v0_c, _, _, Unu, r21 = rn8
                vH = v0_c.copy()
                vH[nl.PIDX[P0]] = cP0
                vH /= la.norm(vH)
                mats_f = build_charged_mats(ts, vH, vH, M2, xiu, c25_v, au, ad)
                if mats_f is None:
                    return 1e9
                c2, _, _, _, _, _ = eval_chi2_17(*mats_f, Unu, r21, tgt_16)
                return c2
            opt = minimize(obj_full, x0, method='Nelder-Mead', options={'maxiter': 400, 'fatol': 1e-2})
            if opt.fun < best['chi2']:
                M2, xiu, c25_v, c18_v, c13_v, cP0, au, ad = opt.x
                if not use_c18: c18_v = 0.0
                if not use_c13: c13_v = 0.0
                rn8 = solve_8x8_weights(c25_v, c18_v, c13_v)
                v0_c, _, _, Unu, r21 = rn8
                vH = v0_c.copy(); vH[nl.PIDX[P0]] = cP0; vH /= la.norm(vH)
                mats_f = build_charged_mats(ts, vH, vH, M2, xiu, c25_v, au, ad)
                c2, m17, pulls, _, dck, _ = eval_chi2_17(*mats_f, Unu, r21, tgt_16)
                _, Ue = np.linalg.eigh(0.5 * (mats_f[2].conj().T @ mats_f[2] + (mats_f[2].conj().T @ mats_f[2]).conj().T))
                s12, s23, s13, _ = compute_pmns_obs(Ue, Unu, r21)
                best = {
                    'tag': tag,
                    'chi2': round(c2, 3),
                    'max17': round(m17, 4),
                    'params': {'M2': round(M2, 4), 'xi_u': round(xiu, 4), 'c25': round(c25_v, 5),
                               'c18': round(c18_v, 5), 'c13': round(c13_v, 5), 'cP0': round(cP0, 5),
                               'au_pi': round(au/math.pi, 5), 'ad_pi': round(ad/math.pi, 5)},
                    'PMNS': {'s2_12': round(s12, 5), 's2_23': round(s23, 5), 's2_13': round(s13, 5), 'r21': round(r21, 5)},
                    'worst_pulls': sorted([(NAMES17[i], round(float(pulls[i]), 2)) for i in range(17)],
                                          key=lambda t: -abs(t[1]))[:6],
                }
        return best

    fit_p0_1op = fit_8x8_with_P0('5pA_plus_cP0_1op', use_c18=False, use_c13=False)
    fit_p0_2op = fit_8x8_with_P0('6p_plus_cP0_with_c18', use_c18=True, use_c13=False)
    fit_p0_3op = fit_8x8_with_P0('7p_plus_cP0_with_c18_c13', use_c18=True, use_c13=True)

    # 3C: Full 17-observable optimization on decoupled 8x8:
    # Case (i): 5p_A (M2, xi_u, c25, au, ad) with vd = v0 (since mode 8 is heavy CROSS)
    # Case (ii): 5p_A + free P0 mode mixing cd * v_P0 (or mode 3 of U4)
    # Case (iii): 6p (M2, xi_u, c25, c18, au, ad) with vd = v0
    # Case (iv): 6p + P0 mode mixing cd * U4[:,3]
    # Note: in case (i)-(iv), B = LAM38_P6 / c25 requires c25 > 0; let's also test decoupled c25_nu vs d1!
    def fit_8x8(mode_tag, use_c18=False, use_cd=False, decouple_d1=False, starts=None):
        best = {'chi2': 1e12}
        for x0 in starts:
            def res_fn(p):
                if not use_c18 and not use_cd and not decouple_d1:
                    M2, xiu, c25, au, ad = p
                    c18, cd, d1 = 0.0, 0.0, c25
                elif use_c18 and not use_cd and not decouple_d1:
                    M2, xiu, c25, c18, au, ad = p
                    cd, d1 = 0.0, c25
                elif use_c18 and use_cd and not decouple_d1:
                    M2, xiu, c25, c18, cd, au, ad = p
                    d1 = c25
                else:
                    M2, xiu, c25, c18, d1, au, ad = p
                    cd = 0.0
                rn8 = solve_8x8_weights(c25, c18)
                if rn8 is None:
                    return np.ones(17) * 50.0
                v0_c, U4, _, Unu, r21 = rn8
                v_p0_mode = np.zeros(10, np.complex128)
                for k_loc, k10 in enumerate(Pcp_IDX + [nl.PIDX[P0]]):
                    v_p0_mode[k10] = U4[k_loc, 3]
                vd_c = v0_c + cd * v_p0_mode
                vd_c /= la.norm(vd_c)

                M1 = (PHI_GOLD ** 2) * (M2 ** 2)
                B = LAM38_P6 / max(d1, 1e-6)
                s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
                sdc = np.array([d1, 1.0 / B, B], float)
                al = -au - ad
                U5 = np.tensordot(np.conj(v0_c), ts['TU'], (0, 0))
                D5 = np.tensordot(vd_c, ts['TD'], (0, 0))
                L5 = np.tensordot(v0_c, ts['TL'], (0, 0))
                if abs(la.det(U5[3:5, 3:5])) < 1e-12:
                    return np.ones(17) * 50.0
                Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
                Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
                Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
                _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
                if np.any(f16 >= 1e8):
                    return np.ones(17) * 50.0
                dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
                return np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])

            if not use_c18 and not use_cd and not decouple_d1:
                lb, ub = [5.0, 1.0, 0.05, -math.pi, -math.pi], [60.0, 60.0, 3.0, math.pi, math.pi]
            elif use_c18 and not use_cd and not decouple_d1:
                lb, ub = [5.0, 1.0, 0.05, -3.0, -math.pi, -math.pi], [60.0, 60.0, 3.0, 3.0, math.pi, math.pi]
            elif use_c18 and use_cd and not decouple_d1:
                lb, ub = [5.0, 1.0, 0.05, -3.0, -0.5, -math.pi, -math.pi], [60.0, 60.0, 3.0, 3.0, 0.5, math.pi, math.pi]
            else:
                lb, ub = [5.0, 1.0, -3.0, -3.0, 0.05, -math.pi, -math.pi], [60.0, 60.0, 3.0, 3.0, 3.0, math.pi, math.pi]

            opt = least_squares(res_fn, x0, bounds=(lb, ub), max_nfev=120, ftol=1e-6, xtol=1e-6)
            rvec = res_fn(opt.x)
            c2 = float(np.sum(rvec ** 2))
            if c2 < best['chi2']:
                # Reconstruct observables
                p = opt.x
                c25_f = p[2]
                c18_f = p[3] if (use_c18 or decouple_d1) else 0.0
                rn8 = solve_8x8_weights(c25_f, c18_f)
                v0_c, U4, _, Unu, r21 = rn8
                mats_f = build_charged_mats(ts, v0_c, v0_c, p[0], p[1],
                                            p[4] if decouple_d1 else c25_f, p[-2], p[-1])
                if mats_f is None:
                    s12, s23, s13 = compute_pmns_obs(Ue0, Unu, r21)[:3]
                else:
                    _, Ue = np.linalg.eigh(0.5 * (mats_f[2].conj().T @ mats_f[2] + (mats_f[2].conj().T @ mats_f[2]).conj().T))
                    s12, s23, s13, _ = compute_pmns_obs(Ue, Unu, r21)
                best = {
                    'tag': mode_tag,
                    'chi2': round(c2, 3),
                    'params': [round(float(x), 6) for x in opt.x],
                    'PMNS': {'s2_12': round(s12, 5), 's2_23': round(s23, 5), 's2_13': round(s13, 5), 'r21': round(r21, 5)},
                    'worst_pulls': sorted([(NAMES17[i], round(float(rvec[i]), 2)) for i in range(17)],
                                          key=lambda t: -abs(t[1]))[:5],
                    'v0_P0_weight': round(float(abs(v0_c[nl.PIDX[P0]]) ** 2), 5),
                }
        return best

    au0, ad0 = REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi
    best_pmns_c25 = scan_c25_hits[0][1] if scan_c25_hits[0][1] > 0.05 else 0.535
    best_2d_c25 = max(0.05, scan_2d_hits[0][1])
    best_2d_c18 = scan_2d_hits[0][2]

    fits_8x8 = []
    fits_8x8.append(fit_8x8(
        '5pA_8x8_decoupled', False, False, False,
        [[REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], au0, ad0],
         [REF_5P['M2'], REF_5P['xi_u'], best_pmns_c25, au0, ad0],
         [21.0, 14.0, 1.2, -1.6, 0.9]]
    ))
    fits_8x8.append(fit_8x8(
        '6p_8x8_with_c18', True, False, False,
        [[REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], 0.0, au0, ad0],
         [REF_5P['M2'], REF_5P['xi_u'], best_2d_c25, best_2d_c18, au0, ad0],
         [21.0, 14.0, 0.535, 0.5, au0, ad0],
         [21.0, 14.0, 0.535, -0.5, au0, ad0]]
    ))
    fits_8x8.append(fit_8x8(
        '7p_8x8_c18_and_cdP0', True, True, False,
        [[REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], 0.0, 0.0, au0, ad0],
         [REF_5P['M2'], REF_5P['xi_u'], best_2d_c25, best_2d_c18, 0.01, au0, ad0]]
    ))
    fits_8x8.append(fit_8x8(
        '7p_8x8_c18_decoupled_d1', True, False, True,
        [[REF_5P['M2'], REF_5P['xi_u'], scan_2d_hits[0][1], scan_2d_hits[0][2], REF_5P['c25'], au0, ad0],
         [REF_5P['M2'], REF_5P['xi_u'], -0.5, 0.5, REF_5P['c25'], au0, ad0]]
    ))

    # Also test: what if m_{4X} on S20 vs m_{4X} on L0+LB0 have DIFFERENT scales (Lam_L vs Lam_S)
    # OR what if Lam_4X = 0 on S20 (already run2064) vs intermediate Lam_4X = 1..1000?
    # Check intermediate Lam_4X on full 40x40 (20_seesaw) at 5p_A!
    inter_lam = []
    for Lam in (0.0, 0.01, 0.1, 0.5, 1.0, 10.0, 100.0, 1e4, 1e6):
        rn_i = solve_neutral_20_and_8(B0_0, Mss_0, M4X_20_wt, M4X_ss_wt, Lam, idx_L8, idx_S8, '20_seesaw')
        s12_i, s23_i, s13_i, r21_i = compute_pmns_obs(Ue0, rn_i['Unu'], rn_i['r21'])
        c2_i, _, _, _, _, _ = eval_chi2_17(Uc0, Dc0, Lc0, rn_i['Unu'], r21_i, tgt_16)
        inter_lam.append({
            'Lam': Lam, 'chi2_5pA_refCh': round(c2_i, 2),
            's2_12': round(s12_i, 4), 's2_23': round(s23_i, 4), 's2_13': round(s13_i, 5), 'r21': round(r21_i, 5),
            'G10_sqrt_rel_mode2': [round(math.sqrt(max(0.0, float(rn_i['ev_L'][k] / max(1e-60, rn_i['ev_L'][2])))), 3) for k in range(10)],
        })

    out = {
        'run': 2066,
        'total_time_s': round(time.time() - t0, 3),
        'part1': part1,
        'part2': part2_cases,
        'part3': {
            'top5_PMNS_c25_scan_8x8': [
                {'pmns_chi2': round(t[0], 2), 'c25': round(t[1], 4), 's2_12': round(t[2], 5),
                 's2_23': round(t[3], 5), 's2_13': round(t[4], 5), 'r21': round(t[5], 5), 'v0_P0_w': round(t[6], 5)}
                for t in scan_c25_hits[:5]
            ],
            'top5_PMNS_2D_c25_c18_8x8': [
                {'pmns_chi2': round(t[0], 2), 'c25': round(t[1], 4), 'c18': round(t[2], 4),
                 's2_12': round(t[3], 5), 's2_23': round(t[4], 5), 's2_13': round(t[5], 5),
                 'r21': round(t[6], 5), 'v0_P0_w': round(t[7], 5)}
                for t in scan_2d_hits[:5]
            ],
            'opt_PMNS_6x6_2op_c25_c18': best_pmns_2op,
            'opt_PMNS_6x6_3op_c25_c18_c13': best_pmns_3op,
            'full17_chi2_best2op_with_refCh': round(c2_best2op_refCh, 3),
            'full17_chi2_best2op_pulls_PMNS': [round(float(x), 2) for x in pulls_b2[12:16]],
            'full17_chi2_best3op_with_refCh': round(c2_best3op_refCh, 3),
            'fits_8x8_with_cP0': [fit_p0_1op, fit_p0_2op, fit_p0_3op],
            'fits_8x8_full17': fits_8x8,
            'scan_intermediate_Lam4X_40x40': inter_lam,
        },
    }
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)

    print(f"RUN 2066 COMPLETED IN {out['total_time_s']}s")
    print("=" * 80)
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
