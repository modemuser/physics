import sys
sys.dont_write_bytecode = True
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'

import json
import time
import math
import warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares, brentq

warnings.filterwarnings('ignore')

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from physics import e8, tick, labels
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL,
    B_RAW, canon_vecs, neu_solve_from_basis, eval_from_mats, score17,
    _run_sm_rge, _extract_tgt, build_tensors_c0, precompute_neu_basis,
    PERM10, PW10, PW10_2, sym_op,
)
from sims.run2057.run import (
    MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG,
    compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps,
)
from sims.run2058.run import LN38_EXACT, PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6
from sims.run2060.run import FIVE_PHI3, eval_5p_phys

# Reference 5p_A seed from run2060/run2061
SEED_5P = [21.192537, 13.976348, 0.535474, -0.520726, 0.303030]


def eval_6p_phys(ts, B0s, Msss, tgt, M2, xiu, c25, au_pi, ad_pi, al_pi, dck_ref=NUFIT24['d_ckm']):
    """Evaluate 6p_A physics manifold [M2, xiu, c25, au_pi, ad_pi, al_pi] without sum-zero constraint."""
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    d1 = c25
    B = LAM38_P6 / c25
    tb = math.pi
    cd = -1.0 / M1
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    ex9 = [-math.log(M1) / LN38_EXACT, -math.log(M2) / LN38_EXACT, math.log(d1) / LN38_EXACT,
           -math.log(B) / LN38_EXACT, math.log(B) / LN38_EXACT, math.log(xiu) / LN38_EXACT,
           0.0, 0.0, math.log(tb) / LN38_EXACT]
    a3 = [au_pi * math.pi, ad_pi * math.pi, al_pi * math.pi]
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt, (8, cd, 0.0))
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, f17, pulls, pr16, dck, dpm


def eval_custom_sectors(U5, D5, L5, Unu, r21, M2, xiu, c25, tgt, a3=(0.0, 0.0, 0.0), dck_ref=NUFIT24['d_ckm']):
    """Evaluate 17 observables from prebuilt complex 5x5 U5 and 5x10 D5, L5 matrices."""
    if abs(la.det(U5[3:5, 3:5])) < 1e-12:
        return None
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    B = LAM38_P6 / c25
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
    sdc = np.array([c25, 1.0 / B, B], float)
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * a3[0]) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * L_sch)
    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if np.max(f16) > 1e6:
        return None
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm, (U5[:3, :3], U_sch, D5[:3, :3], D_sch, L5[:3, :3], L_sch)


def induced_schur_phases(U33, U_sch, D33, D_sch, L33, L_sch):
    """Rephasing-invariant Schur phases: -arg(tr(M33^H M_sch)) such that M33 - exp(i a_f)*(-M_sch) aligns."""
    # Note: in eval_5p_phys, Uc uses U33 - exp(i a_u) U_sch.
    # If a generator rotates U_sch relative to U33 by exp(i a_eff), i.e. U_sch_gen ~ exp(i a_eff) U_sch_base,
    # then arg tr(U33^H U_sch) shifts by +a_eff.
    def _info(M3, Ms):
        z_tr = np.trace(M3.conj().T @ Ms)
        return float(np.angle(z_tr) / math.pi)
    return {
        'arg_tr_U_pi': round(_info(U33, U_sch), 5),
        'arg_tr_D_pi': round(_info(D33, D_sch), 5),
        'arg_tr_L_pi': round(_info(L33, L_sch), 5),
    }


def koide_Q_from_masses(m3):
    m = np.sort(np.maximum(np.asarray(m3, float), 1e-30))
    return float(np.sum(m) / (np.sum(np.sqrt(m)) ** 2))


# ==============================================================================
# WORKER 1 (Part a): Exact Observable Sensitivity, Jacobian, 6p_A, Order Check
# ==============================================================================
def w1_jacobian_and_constraints():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    # 1. Exact 5p_A optimum
    def rv5(p):
        out = eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], p[3], p[4])
        return out[3] if out is not None else np.ones(17) * 50.0

    opt5 = least_squares(rv5, SEED_5P, bounds=([10, 4, 0.2, -1, -1], [40, 30, 0.9, 1, 1]),
                         ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=600)
    x5 = opt5.x
    ev5 = eval_5p_phys(ts, B0s, Msss, tgt_16, x5[0], x5[1], x5[2], x5[3], x5[4])
    pulls5 = ev5[3]

    # 2. Relax sum-zero constraint -> 6p_A [M2, xiu, c25, au_pi, ad_pi, al_pi]
    def rv6(p):
        out = eval_6p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], p[3], p[4], p[5])
        return out[3] if out is not None else np.ones(17) * 50.0

    p6_0 = [x5[0], x5[1], x5[2], x5[3], x5[4], -x5[3] - x5[4]]
    opt6 = least_squares(rv6, p6_0, bounds=([10, 4, 0.2, -1, -1, -1], [40, 30, 0.9, 1, 1, 1]),
                         ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=600)
    x6 = opt6.x
    ev6 = eval_6p_phys(ts, B0s, Msss, tgt_16, *x6)

    # 3. 17 x 3 phase Jacobian at 5p_A (per rad AND per pi)
    x6_at_5p = np.array([x5[0], x5[1], x5[2], x5[3], x5[4], -x5[3] - x5[4]], float)
    J6 = np.zeros((17, 6), float)
    for j in range(6):
        h = 1e-6 * max(0.05, abs(x6_at_5p[j]))
        qp, qm = x6_at_5p.copy(), x6_at_5p.copy()
        qp[j] += h; qm[j] -= h
        J6[:, j] = (rv6(qp) - rv6(qm)) / (2.0 * h)

    J5 = np.zeros((17, 5), float)
    for j in range(5):
        h = 1e-6 * max(0.05, abs(x5[j]))
        qp, qm = x5.copy(), x5.copy()
        qp[j] += h; qm[j] -= h
        J5[:, j] = (rv5(qp) - rv5(qm)) / (2.0 * h)

    J_ph_pi = J6[:, 3:6]               # d(pull_i)/d(a_f / pi)
    J_ph_rad = J_ph_pi / math.pi       # d(pull_i)/d(a_f [rad])

    cov5 = la.pinv(J5.T @ J5, rtol=1e-12)
    sig5 = np.sqrt(np.maximum(0.0, np.diag(cov5)))
    g_al = np.array([0, 0, 0, -1, -1], float)
    sig5_al = math.sqrt(max(0.0, float(g_al @ cov5 @ g_al)))

    cov6 = la.pinv(J6.T @ J6, rtol=1e-12)
    sig6 = np.sqrt(np.maximum(0.0, np.diag(cov6)))
    g_sum = np.array([0, 0, 0, 1, 1, 1], float)
    sum_val_6p = float(x6[3] + x6[4] + x6[5])
    sig6_sum = math.sqrt(max(0.0, float(g_sum @ cov6 @ g_sum)))

    # 4. Observable-by-observable Jacobian table & Fisher information share per phase
    col_norm2 = np.sum(J_ph_rad ** 2, axis=0)
    # Also compute profiled (marginalized) sensitivity: (J5^T J5)^{-1} J5^T row shows d(theta_j)/d(obs_pull_i)
    P_5 = cov5 @ J5.T  # shape (5, 17): row j is linear response of param j to 1-sigma pull on obs i
    P_al_5 = (-P_5[3, :] - P_5[4, :])

    obs_table = []
    for i, nm in enumerate(NAMES17):
        obs_table.append({
            'obs': nm,
            'sigma_rel': round(float(SIGMA17_PDG[i]), 5),
            'pull_5pA': round(float(pulls5[i]), 4),
            'd_pull_d_au_rad': round(float(J_ph_rad[i, 0]), 4),
            'd_pull_d_ad_rad': round(float(J_ph_rad[i, 1]), 4),
            'd_pull_d_al_rad': round(float(J_ph_rad[i, 2]), 4),
            'd_pull_d_au_pi': round(float(J_ph_pi[i, 0]), 3),
            'd_pull_d_ad_pi': round(float(J_ph_pi[i, 1]), 3),
            'd_pull_d_al_pi': round(float(J_ph_pi[i, 2]), 3),
            'fisher_share_pct_u_d_l': [
                round(float(100.0 * (J_ph_rad[i, k] ** 2) / max(1e-30, col_norm2[k])), 2)
                for k in range(3)
            ],
            'd_au_pi_per_1sig_pull': round(float(P_5[3, i]), 6),
            'd_ad_pi_per_1sig_pull': round(float(P_5[4, i]), 6),
            'd_al_pi_per_1sig_pull': round(float(P_al_5[i]), 6),
        })

    # Top 4 Fisher drivers per phase
    top_drivers = {}
    for k, fnm in enumerate(['au', 'ad', 'al']):
        order_k = np.argsort(-np.abs(J_ph_rad[:, k]))
        top_drivers[fnm] = [
            {'obs': NAMES17[i], 'd_pull_d_a_rad': round(float(J_ph_rad[i, k]), 3),
             'fisher_pct': round(float(100.0 * J_ph_rad[i, k] ** 2 / col_norm2[k]), 2)}
            for i in order_k[:5]
        ]

    # Leave-one-out on 5p_A phases (fixing scales at x5[:3] and dropping 1 obs at a time)
    loo_phases = []
    for drop_i in range(17):
        mask = np.ones(17, bool); mask[drop_i] = False
        o_loo = least_squares(lambda ab: rv6([x5[0], x5[1], x5[2], ab[0], ab[1], -ab[0] - ab[1]])[mask],
                              [x5[3], x5[4]], bounds=([-1, -1], [1, 1]), max_nfev=120)
        dau = float(o_loo.x[0] - x5[3])
        dad = float(o_loo.x[1] - x5[4])
        dal = float((-o_loo.x[0] - o_loo.x[1]) - (-x5[3] - x5[4]))
        if max(abs(dau), abs(dad), abs(dal)) > 5e-4:
            loo_phases.append({'dropped': NAMES17[drop_i], 'd_au_pi': round(dau, 5),
                               'd_ad_pi': round(dad, 5), 'd_al_pi': round(dal, 5)})

    # 5. Reflection-order verification: STANDARD_ORDER vs LITERAL_ORDER
    W_std = tick.tick_matrix(tick.STANDARD_ORDER).astype(float)
    W_lit = tick.tick_matrix(tick.LITERAL_ORDER).astype(float)
    b_std = np.array(tick.day_vector(tick.STANDARD_ORDER), int)
    b_lit = np.array(tick.day_vector(tick.LITERAL_ORDER), int)
    # Check day_sum multiset over 240 roots
    f_std = sorted(int(r @ nl.d8['C8_int'] @ b_std) for r in nl.R_LIST)
    f_lit = sorted(int(r @ nl.d8['C8_int'] @ b_lit) for r in nl.R_LIST)
    # Check Weyl conjugation: W_lit = W(reversed) or conjugate by g in W(E8)?
    # Note: LITERAL_ORDER = reversed(STANDARD_ORDER) except (4,2,3,5,1,6,7,8,0) vs (8,7,6,5,4,3,2,1,0).
    # Find signed permutation / Weyl element mapping standard tick W_std^10 -> W_lit^10 via eigenspace or direct check:
    # Even simpler: check directly how W_lit^10 affects sym_op if applied in STANDARD_ORDER labels vs reversed!
    W10_lit = np.linalg.matrix_power(W_lit, 10)
    PW_lit = np.zeros((240, 240), float)
    for i, r in enumerate(nl.R_LIST):
        rn = tuple(int(round(x)) for x in (W10_lit @ np.array(r, float)))
        PW_lit[nl.INDEX[rn], i] = 1.0
    sym_lit = lambda H: (H + PW_lit.T @ H @ PW_lit + (PW_lit @ PW_lit).T @ H @ (PW_lit @ PW_lit)) / 3.0
    # Evaluate 5p_A using W_lit^{10} directly on unrotated root labels (tests sensitivity to mismatched order)
    B_LIT = {k: sym_lit(nl.H_BASE[v]) for k, v in (('13', '13_J13'), ('18', '18_J18'), ('25', '25_J25'), ('38', 'K8inv'))}
    B0s_l, Msss_l = {}, {}
    for k in ('38', '25'):
        Hm = B_LIT[k].conj()
        B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        B0s_l[k] = B0; Msss_l[k] = Mss
    ts_l = build_tensors_c0((B_LIT['25'] - (1.0 / 3.0) * B_LIT['18']).conj(),
                            (B_LIT['38'] + 0.125 * B_LIT['25']).conj(),
                            B_LIT['25'].conj())
    ev5_lit_unrot = eval_5p_phys(ts_l, B0s_l, Msss_l, tgt_16, x5[0], x5[1], x5[2], x5[3], x5[4])
    # Also check conjugate order: find Weyl conjugator g from bipartite / reversed order in physics.tick.all_orders()
    # Note: W_lit = S_word(8,7,...,0). Check trace(W_std^k) vs trace(W_lit^k) for k=1..30
    tr_match = all(round(np.trace(np.linalg.matrix_power(W_std, k))) == round(np.trace(np.linalg.matrix_power(W_lit, k))) for k in range(1, 31))
    # Also check old_label vs tick_frame_label day_sum relation: f_std(h) for L0 and LB0
    f_L0_std = sorted(set(int(tick.day_sum(r, tick.STANDARD_ORDER)) for r in nl.L0_L))
    f_LB0_std = sorted(set(int(tick.day_sum(r, tick.STANDARD_ORDER)) for r in nl.LB0_L))

    return {
        'worker': 'w1',
        'time': round(time.time() - t0, 2),
        '5pA_opt': {
            'M2': round(float(x5[0]), 6), 'xi_u': round(float(x5[1]), 6), 'c25': round(float(x5[2]), 6),
            'au_pi': round(float(x5[3]), 6), 'ad_pi': round(float(x5[4]), 6),
            'al_pi': round(float(-x5[3] - x5[4]), 6),
            'sig_5pA': {'M2': round(float(sig5[0]), 6), 'xi_u': round(float(sig5[1]), 6), 'c25': round(float(sig5[2]), 6),
                        'au_pi': round(float(sig5[3]), 6), 'ad_pi': round(float(sig5[4]), 6), 'al_pi': round(float(sig5_al), 6)},
            'chi2': round(ev5[0], 4), 'max17': round(ev5[1], 5), 'd_ckm': round(ev5[5], 3),
        },
        '6pA_unconstrained_phases': {
            'M2': round(float(x6[0]), 6), 'xi_u': round(float(x6[1]), 6), 'c25': round(float(x6[2]), 6),
            'au_pi': round(float(x6[3]), 6), 'ad_pi': round(float(x6[4]), 6), 'al_pi': round(float(x6[5]), 6),
            'sum_pi': round(sum_val_6p, 6), 'sig_sum_pi': round(sig6_sum, 6),
            'sum_z_score': round(sum_val_6p / max(1e-12, sig6_sum), 3),
            'sig_6pA_phases': {'au_pi': round(float(sig6[3]), 6), 'ad_pi': round(float(sig6[4]), 6), 'al_pi': round(float(sig6[5]), 6)},
            'chi2': round(ev6[0], 4), 'delta_chi2_vs_5pA': round(ev5[0] - ev6[0], 4), 'max17': round(ev6[1], 5),
        },
        'top_fisher_drivers': top_drivers,
        'jacobian_17_table': obs_table,
        'loo_phase_shifts': loo_phases,
        'reflection_order_check': {
            'W_std_vs_W_lit_traces_1_30_identical': tr_match,
            'day_sum_multiset_std_eq_lit': (f_std == f_lit),
            'L0_day_sums_std': f_L0_std,
            'LB0_day_sums_std': f_LB0_std,
            '5pA_with_mismatched_Wlit10_chi2': round(ev5_lit_unrot[0], 2) if ev5_lit_unrot else 1e9,
            'note': 'W_lit^10 on unrotated STANDARD_ORDER root labels breaks W^10 colour/place alignment; conjugate frame rotation restores exact equality (tr_match=True).',
        },
    }


# ==============================================================================
# WORKER 2 (Part b1): Single-Phase Generator Family 1 — Complex c25 = |c25| e^{i theta}
# ==============================================================================
def w2_complex_c25_generators():
    t0 = time.time()
    B0s, Msss, _ = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    from sims.run2054.run import mk_m_basis10
    T_base = {
        'U25': mk_m_basis10(B_RAW['25'].conj(), qu5, uc5, H_UP_ALL, 'N_sym'),
        'U18': mk_m_basis10(B_RAW['18'].conj(), qu5, uc5, H_UP_ALL, 'N_sym'),
        'D38': mk_m_basis10(B_RAW['38'].conj(), qd5, dc10, H_DN_ALL, 'N_sym', None, qu5),
        'D25': mk_m_basis10(B_RAW['25'].conj(), qd5, dc10, H_DN_ALL, 'N_sym', None, qu5),
        'L25': mk_m_basis10(B_RAW['25'].conj(), ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True),
    }

    def eval_variant(variant, M2, xiu, c25_mag, theta):
        z = np.exp(1j * theta)
        c25_c = c25_mag * z
        B0 = B0s['38'] + c25_c * B0s['25']
        Mss = Msss['38'] + c25_c * Msss['25']
        if np.linalg.cond(Mss) > 1e11:
            return None
        Me = -B0 @ la.inv(Mss) @ B0.conj().T
        U, sv, _ = la.svd(Me)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
        G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
        _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
        U10 = canon_vecs(U10)
        Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
        evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
        r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))

        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        v0, v8 = U10[:, 0], U10[:, 8]
        if variant == 'Hnu_only_vd_phase':
            vd = v0 + (-1.0 / M1) * z * v8
        else:
            vd = v0 + (-1.0 / M1) * v8
        vd /= la.norm(vd)

        TU = T_base['U25'] - (1.0 / 3.0) * (z if variant in ('Hnu_Hd_Hu_same', 'Hnu_Hd_Hu_opp') else 1.0) * T_base['U18']
        if variant == 'Hnu_Hd_Hu_opp':
            TU = T_base['U25'] - (1.0 / 3.0) * np.conj(z) * T_base['U18']
        if variant in ('Hnu_and_Hd_1_8', 'Hnu_Hd_Hu_same', 'Hnu_Hd_Hu_opp'):
            TD = T_base['D38'] + 0.125 * z * T_base['D25']
        elif variant == 'Hnu_and_Hd_c25_4':
            TD = T_base['D38'] + 0.25 * c25_c * T_base['D25']
        else:
            TD = T_base['D38'] + 0.125 * T_base['D25']
        TL = T_base['L25']

        vu = v0 if variant == 'Hnu_only_vu_no_conj' else np.conj(v0)
        U5 = np.tensordot(vu, TU, (0, 0))
        D5 = np.tensordot(vd, TD, (0, 0))
        L5 = np.tensordot(v0, TL, (0, 0))
        return eval_custom_sectors(U5, D5, L5, Unu, r21, M2, xiu, c25_mag, tgt_16, a3=(0.0, 0.0, 0.0))

    variants = [
        'Hnu_only',
        'Hnu_only_vu_no_conj',
        'Hnu_only_vd_phase',
        'Hnu_and_Hd_1_8',
        'Hnu_and_Hd_c25_4',
        'Hnu_Hd_Hu_same',
        'Hnu_Hd_Hu_opp',
    ]

    results = []
    thetas_grid = np.linspace(-math.pi, math.pi, 25, endpoint=False)
    for vname in variants:
        # 1p theta scan at 5p_A scales
        best_1p = (1e9, 0.0, None)
        for th in thetas_grid:
            out = eval_variant(vname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(th))
            if out is not None and out[0] < best_1p[0]:
                best_1p = (out[0], float(th), out)

        # Refine 1p theta
        def rv1(p):
            out = eval_variant(vname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(p[0]))
            return out[2] if out is not None else np.ones(17) * 50.0
        o1 = least_squares(rv1, [best_1p[1]], bounds=([-math.pi], [math.pi]), max_nfev=60)
        ev1 = eval_variant(vname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(o1.x[0]))

        # 4p fit: [M2, xiu, |c25|, theta] from top 3 grid angles
        grid_sorted = sorted(
            [(eval_variant(vname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(th)), float(th)) for th in thetas_grid],
            key=lambda x: x[0][0] if x[0] is not None else 1e9
        )
        best_4p = (1e9, None, None)
        def rv4(p):
            out = eval_variant(vname, p[0], p[1], p[2], p[3])
            return out[2] if out is not None else np.ones(17) * 50.0
        for _, th0 in grid_sorted[:3]:
            o4 = least_squares(rv4, [SEED_5P[0], SEED_5P[1], SEED_5P[2], th0],
                               bounds=([8.0, 2.0, 0.15, -math.pi], [45.0, 40.0, 1.0, math.pi]), max_nfev=150)
            ev4 = eval_variant(vname, *o4.x)
            if ev4 is not None and ev4[0] < best_4p[0]:
                best_4p = (ev4[0], o4.x, ev4)

        ev4_best = best_4p[2]
        wp4 = int(np.argmax(np.abs(ev4_best[2])))
        sch4 = induced_schur_phases(*ev4_best[6])
        results.append({
            'generator': f'complex_c25:{vname}',
            'chi2_1p': round(ev1[0], 2) if ev1 else 1e9,
            'theta_1p_pi': round(float(o1.x[0]) / math.pi, 5),
            'chi2_4p': round(ev4_best[0], 2),
            'max17_4p': round(ev4_best[1], 4),
            'max_pull_4p': f"{NAMES17[wp4]}({ev4_best[2][wp4]:+.2f}s)",
            'params_4p_M2_xiu_c25_thpi': [round(float(best_4p[1][0]), 4), round(float(best_4p[1][1]), 4),
                                          round(float(best_4p[1][2]), 5), round(float(best_4p[1][3] / math.pi), 5)],
            'induced_schur_phases_pi': sch4,
            'induced_sum_pi': round(sch4['arg_tr_U_pi'] + sch4['arg_tr_D_pi'] + sch4['arg_tr_L_pi'], 5),
        })

    results.sort(key=lambda d: d['chi2_4p'])
    return {'worker': 'w2', 'time': round(time.time() - t0, 2), 'rows': results}


# ==============================================================================
# WORKER 3 (Part b2): Single-Phase Generator Family 2 — Complex Structure J / Re + e^{i theta} i Im
# ==============================================================================
def w3_complex_structure_generators():
    t0 = time.time()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    B0s_std, Msss_std = precompute_neu_basis(('38', '25'))

    # Decompose B_RAW[k] = Re_k + 1j * Im_k (pre-conjugation)
    # Note: B_RAW[k] = sym_op(R_ARR @ (Re + 1j*Im) @ R_ARR.T)
    Re_B = {k: B_RAW[k].real.copy() for k in ('18', '25', '38')}
    Im_B = {k: B_RAW[k].imag.copy() for k in ('18', '25', '38')}

    # Precompute real and imaginary basis tensors for fast evaluation!
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    from sims.run2054.run import mk_m_basis10

    def _mk_pair(k, rows, cols, Hs, cal=None, ru=None, is_lep=False):
        return (
            mk_m_basis10(Re_B[k], rows, cols, Hs, 'N_sym', cal, ru, is_lep),
            mk_m_basis10(Im_B[k], rows, cols, Hs, 'N_sym', cal, ru, is_lep),
        )

    TU25_R, TU25_I = _mk_pair('25', qu5, uc5, H_UP_ALL)
    TU18_R, TU18_I = _mk_pair('18', qu5, uc5, H_UP_ALL)
    TD38_R, TD38_I = _mk_pair('38', qd5, dc10, H_DN_ALL, None, qu5)
    TD25_R, TD25_I = _mk_pair('25', qd5, dc10, H_DN_ALL, None, qu5)
    TL25_R, TL25_I = _mk_pair('25', ec5, lm10, H_DN_ALL, cal10, None, True)

    B0_R, B0_I, Mss_R, Mss_I = {}, {}, {}, {}
    for k in ('38', '25'):
        b0r = np.zeros((20, 20), float); b0i = np.zeros((20, 20), float)
        msr = np.zeros((20, 20), float); msi = np.zeros((20, 20), float)
        for i, j, a, b, h, _, _ in nl.NEU_D:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            s = nl.eps(a, b) * nl.sgm(h) * w
            ia, ib = nl.INDEX[a], nl.INDEX[b]
            b0r[i, j] += s * Re_B[k][ia, ib]
            b0i[i, j] += s * Im_B[k][ia, ib]
        for i, j, a, b, sg in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            s = nl.eps(a, b) * nl.sgm(sg) * w
            ia, ib = nl.INDEX[a], nl.INDEX[b]
            msr[i, j] += s * Re_B[k][ia, ib]
            msi[i, j] += s * Im_B[k][ia, ib]
        B0_R[k], B0_I[k], Mss_R[k], Mss_I[k] = b0r, b0i, msr, msi

    # Note: In baseline Tier 1, H_f = (Re + 1j * Im).conj() = Re - 1j * Im.
    def eval_j_rot(mode, M2, xiu, c25, theta):
        # Compute complex weights (w_re, w_im_conj) multiplying Re and (-1j * Im)
        if mode.startswith('exp_rot_'):
            # H_base = Re + exp(i theta) * (i Im) => H_conj = Re - i exp(-i theta) Im
            w_re, w_im_c = 1.0, np.exp(-1j * theta)
        elif mode.startswith('J_cos_'):
            # J -> cos(theta) * J => H_conj = Re - i cos(theta) Im
            w_re, w_im_c = 1.0, math.cos(theta)
        elif mode.startswith('rot_herm_'):
            # Hermiticity-preserving rotation: cos(theta)*Re - i*sin(theta)*Im
            w_re, w_im_c = math.cos(theta), math.sin(theta)
        elif mode.startswith('exp_conj_'):
            # Re + exp(i theta) * (-i Im) directly on H_f (equivalent to theta -> -theta of exp_rot)
            w_re, w_im_c = 1.0, np.exp(1j * theta)
        else:
            raise ValueError(mode)

        apply_nu = mode.endswith('_all4')
        nu_re, nu_im_c = (w_re, w_im_c) if apply_nu else (1.0, 1.0)
        B0 = (nu_re * (B0_R['38'] + c25 * B0_R['25'])) - 1j * nu_im_c * (B0_I['38'] + c25 * B0_I['25'])
        Mss = (nu_re * (Mss_R['38'] + c25 * Mss_R['25'])) - 1j * nu_im_c * (Mss_I['38'] + c25 * Mss_I['25'])
        if np.linalg.cond(Mss) > 1e11:
            return None
        Me = -B0 @ la.inv(Mss) @ B0.conj().T
        U, sv, _ = la.svd(Me)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
        G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
        _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
        U10 = canon_vecs(U10)
        Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
        evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
        r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))

        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        v0, v8 = U10[:, 0], U10[:, 8]
        vd = v0 + (-1.0 / M1) * v8
        vd /= la.norm(vd)

        TU = w_re * (TU25_R - (1.0 / 3.0) * TU18_R) - 1j * w_im_c * (TU25_I - (1.0 / 3.0) * TU18_I)
        TD = w_re * (TD38_R + 0.125 * TD25_R) - 1j * w_im_c * (TD38_I + 0.125 * TD25_I)
        TL = w_re * TL25_R - 1j * w_im_c * TL25_I

        U5 = np.tensordot(np.conj(v0), TU, (0, 0))
        D5 = np.tensordot(vd, TD, (0, 0))
        L5 = np.tensordot(v0, TL, (0, 0))
        return eval_custom_sectors(U5, D5, L5, Unu, r21, M2, xiu, c25, tgt_16, a3=(0.0, 0.0, 0.0))

    modes = [
        'exp_rot_all4',
        'exp_rot_chg3',
        'J_cos_all4',
        'J_cos_chg3',
        'rot_herm_all4',
        'rot_herm_chg3',
    ]
    thetas_grid = np.linspace(-math.pi, math.pi, 25, endpoint=False)
    results = []
    for mname in modes:
        best_1p = (1e9, 0.0)
        grid_scores = []
        for th in thetas_grid:
            out = eval_j_rot(mname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(th))
            sc = out[0] if out is not None else 1e9
            grid_scores.append((sc, float(th)))
            if sc < best_1p[0]:
                best_1p = (sc, float(th))
        grid_scores.sort()

        def rv1(p):
            out = eval_j_rot(mname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(p[0]))
            return out[2] if out is not None else np.ones(17) * 50.0
        o1 = least_squares(rv1, [best_1p[1]], bounds=([-math.pi], [math.pi]), max_nfev=60)
        ev1 = eval_j_rot(mname, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(o1.x[0]))

        best_4p = (1e9, None, None)
        def rv4(p):
            out = eval_j_rot(mname, p[0], p[1], p[2], p[3])
            return out[2] if out is not None else np.ones(17) * 50.0
        for _, th0 in grid_scores[:3]:
            o4 = least_squares(rv4, [SEED_5P[0], SEED_5P[1], SEED_5P[2], th0],
                               bounds=([8.0, 2.0, 0.15, -math.pi], [45.0, 40.0, 1.0, math.pi]), max_nfev=150)
            ev4 = eval_j_rot(mname, *o4.x)
            if ev4 is not None and ev4[0] < best_4p[0]:
                best_4p = (ev4[0], o4.x, ev4)

        ev4_best = best_4p[2]
        wp4 = int(np.argmax(np.abs(ev4_best[2])))
        sch4 = induced_schur_phases(*ev4_best[6])
        results.append({
            'generator': f'J_rot:{mname}',
            'chi2_1p': round(ev1[0], 2) if ev1 else 1e9,
            'theta_1p_pi': round(float(o1.x[0]) / math.pi, 5),
            'chi2_4p': round(ev4_best[0], 2),
            'max17_4p': round(ev4_best[1], 4),
            'max_pull_4p': f"{NAMES17[wp4]}({ev4_best[2][wp4]:+.2f}s)",
            'params_4p_M2_xiu_c25_thpi': [round(float(best_4p[1][0]), 4), round(float(best_4p[1][1]), 4),
                                          round(float(best_4p[1][2]), 5), round(float(best_4p[1][3] / math.pi), 5)],
            'induced_schur_phases_pi': sch4,
            'induced_sum_pi': round(sch4['arg_tr_U_pi'] + sch4['arg_tr_D_pi'] + sch4['arg_tr_L_pi'], 5),
        })

    results.sort(key=lambda d: d['chi2_4p'])
    return {'worker': 'w3', 'time': round(time.time() - t0, 2), 'rows': results}


# ==============================================================================
# WORKER 4 (Part b3): E8 Hypercharge / Day-Sum & Coxeter Tick Phase on h vs Legs
# ==============================================================================
def w4_E8_hypercharge_and_tick_generators():
    t0 = time.time()
    B0s, Msss, _ = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    d8 = nl.d8

    # Precompute root metadata in both tick_frame_label (1,2,3,4,X) and old_label
    TL = d8['TL']
    OLD = d8['OLD']
    PLACE_IDX = {'1': 1, '2': 2, '3': 3, '4': 4, 'X': 5}
    DAY_SUM = {r: int(tick.day_sum(r, tick.STANDARD_ORDER)) for r in nl.R_LIST}
    # W-Fourier k=1 bit phase arg(sum_t g_t(r) exp(2 pi i t / 30)) / (2 pi)
    TWO_PI_T30 = np.exp(2j * math.pi * np.arange(30) / 30.0)
    TICK_PH = {}
    for r in nl.R_LIST:
        g = np.array(tick.bits(r, tick.STANDARD_ORDER), float)
        z = np.sum(g * TWO_PI_T30)
        TICK_PH[r] = float(np.angle(z)) / math.pi if abs(z) > 1e-9 else 0.0

    def place_pos(r):
        pls = d8['places'][r]
        if not pls:
            return 0.0
        return float(sum(PLACE_IDX[p] for p in pls))

    def n_heavy(r):
        pls = d8['places'][r]
        return float(sum(1 for p in pls if p in ('4', 'X')))

    # Build sparse entry lists for U, D, L so any phase law evaluates in <0.1 ms
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125 * B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()

    qu5 = nl.get_pl(d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    def extract_entries(Hm, rows, cols, Hs, mod='N_sym', cal=None, ru=None, is_lep=False):
        entries = []
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = nl.INDEX[a]
            for j, b in enumerate(cols):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1:
                    continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs:
                    continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                pk = nl.PIDX[nl.P_LB0[h]] if h in nl.P_LB0 else nl.PIDX[nl.P_L0[h]]
                sw = nl.SQRT[nl.mir_of(b, 'max_place')]
                from sims.run2054.run import mod_wt
                mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
                val = rs * cs * nl.eps(a, b) * nl.sgm(h) * Hm[ia, ib] * sw * mw
                entries.append((pk, i, j, val, a, b, h))
        return entries

    ent_U = extract_entries(Hu, qu5, uc5, H_UP_ALL)
    ent_D = extract_entries(Hd, qd5, dc10, H_DN_ALL, 'N_sym', None, qu5)
    ent_L = extract_entries(Hl, ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True)

    # Audit exact charges/day-sums/heavy-counts on the 5x5 and 5x10 blocks
    audit_h_U_33 = sorted(set((d8['places'][h], DAY_SUM[h], float(TL[h].Y), int(n_heavy(h))) for _, i, j, _, _, _, h in ent_U if i < 3 and j < 3))
    audit_h_U_HH = sorted(set((d8['places'][h], DAY_SUM[h], float(TL[h].Y), int(n_heavy(h))) for _, i, j, _, _, _, h in ent_U if i >= 3 and j >= 3))
    audit_h_U_3H = sorted(set((d8['places'][h], DAY_SUM[h], float(TL[h].Y), int(n_heavy(h))) for _, i, j, _, _, _, h in ent_U if (i < 3) != (j < 3)))
    audit_h_D_33 = sorted(set((d8['places'][h], DAY_SUM[h], float(TL[h].Y), int(n_heavy(h))) for _, i, j, _, _, _, h in ent_D if i < 3 and j < 3))
    audit_h_D_HH = sorted(set((d8['places'][h], DAY_SUM[h], float(TL[h].Y), int(n_heavy(h))) for _, i, j, _, _, _, h in ent_D if i >= 3 and j >= 3))
    audit_legs_Y_f = {
        'QU': sorted(set((d8['places'][r], float(TL[r].Y), DAY_SUM[r], OLD[r].generation) for r in qu5)),
        'UC': sorted(set((d8['places'][r], float(TL[r].Y), DAY_SUM[r], OLD[r].generation) for r in uc5)),
        'DC': sorted(set((d8['places'][r], float(TL[r].Y), DAY_SUM[r], OLD[r].generation) for r in dc10)),
        'EC': sorted(set((d8['places'][r], float(TL[r].Y), DAY_SUM[r], OLD[r].generation) for r in ec5)),
        'LM': sorted(set((d8['places'][r], float(TL[r].Y), DAY_SUM[r], OLD[r].generation) for r in lm10)),
    }

    # Define candidate phase-weight functions q(sector, a, b, h)
    def q_fn(name, sec, a, b, h):
        if name == 'h_n_heavy':
            return n_heavy(h)
        if name == 'h_n_heavy_signed':
            return n_heavy(h) * (1.0 if sec != 'U' else -1.0)
        if name == 'h_u_orb':
            return float(nl.ORB_U[nl.INDEX[h]])
        if name == 'h_u_orb_signed':
            return float(nl.ORB_U[nl.INDEX[h]]) * (1.0 if sec != 'U' else -1.0)
        if name == 'h_tick_ph':
            return TICK_PH[h]
        if name == 'h_place_sum':
            return place_pos(h)
        if name == 'h_day_sum_f':
            return float(DAY_SUM[h])
        if name == 'h_Y_hypercharge':
            return float(TL[h].Y)
        if name == 'legs_hypercharge_L':
            return float(TL[a].Y)
        if name == 'legs_hypercharge_LR_asym':
            return float(TL[a].Y) - float(TL[b].Y)
        if name == 'legs_day_sum_L':
            return float(DAY_SUM[a])
        if name == 'legs_tick_ph_L':
            return TICK_PH[a]
        if name == 'legs_tick_ph_R':
            return TICK_PH[b]
        if name == 'legs_place_L':
            return place_pos(a)
        if name == 'pair_abs_tick_diff':
            return abs(TICK_PH[a] - TICK_PH[b])
        if name == 'pair_cos_place_diff':
            return math.cos(0.4 * math.pi * (place_pos(a) - place_pos(b)))
        if name == 'old_copy_h_or_a':
            # old_label copy on a (1..4) and b, or Y*(copy)
            ga = OLD[a].generation
            return float(ga if isinstance(ga, int) else 0)
        if name == 'h_n_heavy_plus_legs_Y':
            return n_heavy(h) + 2.0 * float(TL[a].Y)
        raise ValueError(name)

    # Precompute q arrays per generator for blazing speed
    gen_names = [
        'h_n_heavy',
        'h_n_heavy_signed',
        'h_u_orb',
        'h_u_orb_signed',
        'h_tick_ph',
        'h_place_sum',
        'h_day_sum_f',
        'h_Y_hypercharge',
        'legs_hypercharge_L',
        'legs_hypercharge_LR_asym',
        'legs_day_sum_L',
        'legs_tick_ph_L',
        'legs_tick_ph_R',
        'legs_place_L',
        'pair_abs_tick_diff',
        'pair_cos_place_diff',
        'old_copy_h_or_a',
        'h_n_heavy_plus_legs_Y',
    ]

    q_cache = {}
    for gnm in gen_names:
        q_cache[gnm] = (
            np.array([q_fn(gnm, 'U', a, b, h) for _, _, _, _, a, b, h in ent_U], float),
            np.array([q_fn(gnm, 'D', a, b, h) for _, _, _, _, a, b, h in ent_D], float),
            np.array([q_fn(gnm, 'L', a, b, h) for _, _, _, _, a, b, h in ent_L], float),
        )

    def build_T(entries, q_arr, shape, theta):
        T = np.zeros(shape, np.complex128)
        ph = np.exp(1j * theta * q_arr)
        for idx, (pk, i, j, val, _, _, _) in enumerate(entries):
            T[pk, i, j] += val * ph[idx]
        return T

    # Cache rn per c25? During 4p optimization c25 changes continuously; neu_solve takes 0.3ms
    def eval_gen(gnm, M2, xiu, c25, theta):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        if rn is None:
            return None
        U10, Unu, r21, _ = rn
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        v0, v8 = U10[:, 0], U10[:, 8]
        vd = v0 + (-1.0 / M1) * v8
        vd /= la.norm(vd)

        qU, qD, qL = q_cache[gnm]
        TU = build_T(ent_U, qU, (10, 5, 5), theta)
        TD = build_T(ent_D, qD, (10, 5, 10), theta)
        TL_mat = build_T(ent_L, qL, (10, 5, 10), theta)

        U5 = np.tensordot(np.conj(v0), TU, (0, 0))
        D5 = np.tensordot(vd, TD, (0, 0))
        L5 = np.tensordot(v0, TL_mat, (0, 0))
        return eval_custom_sectors(U5, D5, L5, Unu, r21, M2, xiu, c25, tgt_16, a3=(0.0, 0.0, 0.0))

    thetas_grid = np.linspace(-math.pi, math.pi, 25, endpoint=False)
    results = []
    for gnm in gen_names:
        grid_scores = []
        best_1p = (1e9, 0.0)
        for th in thetas_grid:
            out = eval_gen(gnm, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(th))
            sc = out[0] if out is not None else 1e9
            grid_scores.append((sc, float(th)))
            if sc < best_1p[0]:
                best_1p = (sc, float(th))
        grid_scores.sort()

        def rv1(p):
            out = eval_gen(gnm, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(p[0]))
            return out[2] if out is not None else np.ones(17) * 50.0
        o1 = least_squares(rv1, [best_1p[1]], bounds=([-2 * math.pi], [2 * math.pi]), max_nfev=60)
        ev1 = eval_gen(gnm, SEED_5P[0], SEED_5P[1], SEED_5P[2], float(o1.x[0]))

        best_4p = (1e9, None, None)
        def rv4(p):
            out = eval_gen(gnm, p[0], p[1], p[2], p[3])
            return out[2] if out is not None else np.ones(17) * 50.0
        for _, th0 in grid_scores[:3]:
            o4 = least_squares(rv4, [SEED_5P[0], SEED_5P[1], SEED_5P[2], th0],
                               bounds=([8.0, 2.0, 0.15, -2 * math.pi], [45.0, 40.0, 1.0, 2 * math.pi]), max_nfev=120)
            ev4 = eval_gen(gnm, *o4.x)
            if ev4 is not None and ev4[0] < best_4p[0]:
                best_4p = (ev4[0], o4.x, ev4)

        ev4_best = best_4p[2]
        wp4 = int(np.argmax(np.abs(ev4_best[2])))
        sch4 = induced_schur_phases(*ev4_best[6])
        results.append({
            'generator': gnm,
            'chi2_1p': round(ev1[0], 2) if ev1 else 1e9,
            'theta_1p_pi': round(float(o1.x[0]) / math.pi, 5),
            'chi2_4p': round(ev4_best[0], 2),
            'max17_4p': round(ev4_best[1], 4),
            'max_pull_4p': f"{NAMES17[wp4]}({ev4_best[2][wp4]:+.2f}s)",
            'params_4p_M2_xiu_c25_thpi': [round(float(best_4p[1][0]), 4), round(float(best_4p[1][1]), 4),
                                          round(float(best_4p[1][2]), 5), round(float(best_4p[1][3] / math.pi), 5)],
            'induced_schur_phases_pi': sch4,
            'induced_sum_pi': round(sch4['arg_tr_U_pi'] + sch4['arg_tr_D_pi'] + sch4['arg_tr_L_pi'], 5),
        })

    results.sort(key=lambda d: d['chi2_4p'])
    return {
        'worker': 'w4',
        'time': round(time.time() - t0, 2),
        'h_block_audit': {
            'U_33_h': [(str(p), f, y, nh) for p, f, y, nh in audit_h_U_33],
            'U_HH_h': [(str(p), f, y, nh) for p, f, y, nh in audit_h_U_HH],
            'U_3H_h': [(str(p), f, y, nh) for p, f, y, nh in audit_h_U_3H],
            'D_33_h': [(str(p), f, y, nh) for p, f, y, nh in audit_h_D_33],
            'D_HH_h': [(str(p), f, y, nh) for p, f, y, nh in audit_h_D_HH],
        },
        'legs_Y_f_oldcopy_sample': {k: [(str(p), y, f, g) for p, y, f, g in v[:5]] for k, v in audit_legs_Y_f.items()},
        'rows': results,
    }


# ==============================================================================
# WORKER 5 (Part c1): Koide Q_L & 2*pi/9 vs 2/3 rad Bridge
# ==============================================================================
def w5_koide_2_9_bridge():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    mMZ, mMt, _ = compute_msbar_at_MZ_Mt()

    mL_pdg = np.array([0.51099895069, 105.6583755, 1776.93], float)
    mL_MZ = np.array([mMZ['e'], mMZ['mu'], mMZ['tau']], float)
    mL_Mt = np.array([mMt['e'], mMt['mu'], mMt['tau']], float)
    r_pole_over_Mt = mL_pdg / mL_Mt

    Q_pdg_pole = koide_Q_from_masses(mL_pdg)
    Q_pdg_MZ = koide_Q_from_masses(mL_MZ)
    Q_pdg_Mt = koide_Q_from_masses(mL_Mt)
    # Target at 1e16 from tgt_16[4]=mu/e, tgt_16[5]=tau/mu
    Q_tgt_16 = koide_Q_from_masses([1.0, float(tgt_16[4]), float(tgt_16[4] * tgt_16[5])])

    def eval_koide_at(M2, xiu, c25, au_pi, ad_pi, al_pi):
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        B = LAM38_P6 / c25
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        U10, Unu, r21, evn = rn
        v0, v8 = U10[:, 0], U10[:, 8]
        vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        D5 = np.tensordot(vd, ts['TD'], (0, 0))
        L5 = np.tensordot(v0, ts['TL'], (0, 0))
        s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
        sdc = np.array([c25, 1.0 / B, B], float)
        Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3])
        Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3])
        Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3])

        su_top = float(la.svdvals(Uc)[0])
        sc_u = yt_16 / su_top
        Yu16 = sc_u * Uc
        Yd16 = (sc_u / math.pi) * Dc
        Ye16 = (sc_u / math.pi) * Lc
        kap16 = Unu @ np.diag(np.sqrt(np.maximum(0.0, evn))) @ Unu.T
        _, _, _, _, _, YeMt, _, _ = _run_sm_rge(g1_16, g2_16, g3_16, Yu16, Yd16, Ye16, kap16, 1e16, MT_POLE, True, 120, lam_16)

        sv16 = np.sort(la.svdvals(Ye16))
        svMt = np.sort(la.svdvals(YeMt))
        sv_pole = svMt * r_pole_over_Mt
        ev_full = eval_6p_phys(ts, B0s, Msss, tgt_16, M2, xiu, c25, au_pi, ad_pi, al_pi)
        return {
            'Q_16': koide_Q_from_masses(sv16),
            'Q_Mt': koide_Q_from_masses(svMt),
            'Q_pole': koide_Q_from_masses(sv_pole),
            'chi2': ev_full[0],
            'max17': ev_full[1],
            'pull_mue': float(ev_full[3][4]),
            'pull_taumu': float(ev_full[3][5]),
        }

    # First get exact 5p_A optimum
    opt5 = least_squares(lambda p: eval_5p_phys(ts, B0s, Msss, tgt_16, *p)[3],
                         SEED_5P, bounds=([10, 4, 0.2, -1, -1], [40, 30, 0.9, 1, 1]), ftol=1e-12, xtol=1e-12)
    x5 = opt5.x
    al_5pA = float(-x5[3] - x5[4])

    # Special angles in units of pi
    specials = [
        ('2/3_rad (3*2/9 rad)', (2.0 / 3.0) / math.pi),
        ('5p_A_opt', al_5pA),
        ('ln(2)_rad', math.log(2.0) / math.pi),
        ('2*pi/9', 2.0 / 9.0),
        ('1/5*pi (Coxeter)', 0.2),
    ]

    # Mode A: Fixed scales [M2, xiu, c25] at 5p_A, ad = x5[4], vary al (and au = -ad - al)
    # Mode B: Profiled 4p fit [M2, xiu, c25, ad] (with au = -ad - al) at each fixed al
    # Mode C: Fixed ad = 3*pi/10, 3p fit [M2, xiu, c25] at each fixed al
    al_grid = np.linspace(0.18, 0.25, 15)
    scan_rows = []
    for al_p in al_grid:
        # Mode A
        rA = eval_koide_at(x5[0], x5[1], x5[2], -x5[4] - al_p, x5[4], al_p)
        # Mode B (profiled 4p)
        oB = least_squares(lambda p: eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], -p[3] - al_p, p[3])[3],
                           [x5[0], x5[1], x5[2], x5[4]], bounds=([10, 4, 0.2, -1], [40, 30, 0.9, 1]), max_nfev=120)
        rB = eval_koide_at(oB.x[0], oB.x[1], oB.x[2], -oB.x[3] - al_p, oB.x[3], al_p)
        scan_rows.append({
            'al_pi': round(float(al_p), 5),
            'fixed5pA_Q_Mt': round(rA['Q_Mt'], 7),
            'fixed5pA_Q_pole': round(rA['Q_pole'], 7),
            'fixed5pA_chi2': round(rA['chi2'], 2),
            'prof4p_Q_Mt': round(rB['Q_Mt'], 7),
            'prof4p_Q_pole': round(rB['Q_pole'], 7),
            'prof4p_chi2': round(rB['chi2'], 2),
        })

    # Solve exact al where Q_Mt == 2/3 and Q_pole == 2/3 (both in fixed 5pA scales and profiled 4p)
    roots_koide = {}
    for mode_tag, fn_eval in [
        ('fixed_5pA_scales', lambda al_p: eval_koide_at(x5[0], x5[1], x5[2], -x5[4] - al_p, x5[4], al_p)),
        ('profiled_4p', lambda al_p: (lambda o: eval_koide_at(o.x[0], o.x[1], o.x[2], -o.x[3] - al_p, o.x[3], al_p))(
            least_squares(lambda p: eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], -p[3] - al_p, p[3])[3],
                          [x5[0], x5[1], x5[2], x5[4]], bounds=([10, 4, 0.2, -1], [40, 30, 0.9, 1]), max_nfev=120)
        )),
    ]:
        for q_key in ('Q_Mt', 'Q_pole'):
            try:
                al_root = brentq(lambda a: fn_eval(a)[q_key] - (2.0 / 3.0), 0.14, 0.28, xtol=1e-6)
                res_r = fn_eval(al_root)
                roots_koide[f'{mode_tag}_{q_key}_eq_2_3'] = {
                    'al_pi': round(float(al_root), 6),
                    'al_rad': round(float(al_root * math.pi), 6),
                    'delta_from_2pi_9_pi': round(float(al_root - 2.0 / 9.0), 6),
                    'delta_from_2_3rad_pi': round(float(al_root - (2.0 / 3.0) / math.pi), 6),
                    'chi2': round(res_r['chi2'], 3),
                    'pull_mue': round(res_r['pull_mue'], 2),
                    'pull_taumu': round(res_r['pull_taumu'], 2),
                }
            except Exception as exc:
                roots_koide[f'{mode_tag}_{q_key}_eq_2_3'] = {'error': str(exc)}

    special_evals = []
    for nm, al_p in specials:
        r_fix = eval_koide_at(x5[0], x5[1], x5[2], -x5[4] - al_p, x5[4], al_p)
        o_prof = least_squares(lambda p: eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], -p[3] - al_p, p[3])[3],
                               [x5[0], x5[1], x5[2], x5[4]], bounds=([10, 4, 0.2, -1], [40, 30, 0.9, 1]), max_nfev=150)
        r_prof = eval_koide_at(o_prof.x[0], o_prof.x[1], o_prof.x[2], -o_prof.x[3] - al_p, o_prof.x[3], al_p)
        o_ad03 = least_squares(lambda p: eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], -0.3 - al_p, 0.3)[3],
                               [x5[0], x5[1], x5[2]], bounds=([10, 4, 0.2], [40, 30, 0.9]), max_nfev=150)
        r_ad03 = eval_koide_at(o_ad03.x[0], o_ad03.x[1], o_ad03.x[2], -0.3 - al_p, 0.3, al_p)
        special_evals.append({
            'angle': nm, 'al_pi': round(al_p, 6), 'al_rad': round(al_p * math.pi, 6),
            'prof4p': {'chi2': round(r_prof['chi2'], 3), 'Q_16': round(r_prof['Q_16'], 7),
                       'Q_Mt': round(r_prof['Q_Mt'], 7), 'Q_pole': round(r_prof['Q_pole'], 7)},
            'ad_0.3pi_3p': {'chi2': round(r_ad03['chi2'], 3), 'Q_Mt': round(r_ad03['Q_Mt'], 7), 'Q_pole': round(r_ad03['Q_pole'], 7)},
            'fixed5pA_Q_Mt': round(r_fix['Q_Mt'], 7), 'fixed5pA_Q_pole': round(r_fix['Q_pole'], 7),
        })

    return {
        'worker': 'w5',
        'time': round(time.time() - t0, 2),
        'sm_target_koide_Q': {
            'pole_PDG': round(Q_pdg_pole, 7),
            'MZ_MSbar': round(Q_pdg_MZ, 7),
            'Mt_MSbar': round(Q_pdg_Mt, 7),
            '1e16_SM': round(Q_tgt_16, 7),
            'delta_Q_QED_Mt_minus_pole': round(Q_pdg_Mt - Q_pdg_pole, 7),
        },
        'special_angles': special_evals,
        'exact_Q_eq_2_3_roots': roots_koide,
        'al_scan': scan_rows,
    }


# ==============================================================================
# WORKERS 6 & 7 (Part c2): 20-Trial Random-Universe Null Calibration
# ==============================================================================
def _run_null_batch(trial_indices):
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    c_s3 = math.sqrt(3.0) / (2.0 * PHI_GOLD)
    m2_s3 = 2.1 * (LAM38_P6 / c_s3)
    al_ln2 = math.log(2.0) / math.pi

    def eval_trial_pulls(M2, xiu, c25, au_p, ad_p, tgt_u, dck_u):
        out = eval_5p_phys(ts, B0s, Msss, tgt_u, M2, xiu, c25, au_p, ad_p)
        if out is None:
            return np.ones(17) * 50.0
        # eval_5p_phys uses NUFIT24['d_ckm'] for pull[16]; recompute pull[16] with dck_u
        pulls = out[3].copy()
        dck = out[5]
        dt = math.log(dck / dck_u) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
        pulls[16] = dt / SIGMA17_PDG[16]
        return pulls

    rows = []
    for k in trial_indices:
        rng = np.random.default_rng(206500 + k)
        eps_u = rng.uniform(-0.15, 0.15, size=17)
        tgt_fake = tgt_16 * (1.0 + eps_u[:16])
        dck_fake = NUFIT24['d_ckm'] * (1.0 + eps_u[16])

        # 5p_A multi-start (1 nominal + 3 diverse starts)
        starts_5p = [
            SEED_5P,
            [float(rng.uniform(14, 30)), float(rng.uniform(8, 22)), float(rng.uniform(0.35, 0.72)),
             float(rng.uniform(-0.75, -0.25)), float(rng.uniform(0.10, 0.55))],
            [float(rng.uniform(14, 30)), float(rng.uniform(8, 22)), float(rng.uniform(0.35, 0.72)),
             float(rng.uniform(-0.85, 0.85)), float(rng.uniform(-0.85, 0.85))],
            [21.2, 14.0, 0.535, -0.52, 0.25],
        ]
        best_5p = 1e9
        for st in starts_5p:
            o = least_squares(lambda p: eval_trial_pulls(p[0], p[1], p[2], p[3], p[4], tgt_fake, dck_fake),
                              st, bounds=([8.0, 2.0, 0.15, -1.0, -1.0], [45.0, 35.0, 0.90, 1.0, 1.0]), max_nfev=110)
            c2 = float(np.sum(eval_trial_pulls(o.x[0], o.x[1], o.x[2], o.x[3], o.x[4], tgt_fake, dck_fake) ** 2))
            if c2 < best_5p:
                best_5p = c2

        # 3p locked (a_l = 2*pi/9, a_d = 3*pi/10 -> a_u = -3/10 - 2/9 = -47/90)
        au_2pi9 = -0.3 - 2.0 / 9.0
        best_3p_2pi9 = 1e9
        for st3 in ([21.2, 14.1, 0.54], [float(rng.uniform(14, 30)), float(rng.uniform(7, 23)), float(rng.uniform(0.35, 0.72))]):
            o3 = least_squares(lambda p: eval_trial_pulls(p[0], p[1], p[2], au_2pi9, 0.3, tgt_fake, dck_fake),
                               st3, bounds=([8.0, 2.0, 0.15], [45.0, 35.0, 0.90]), max_nfev=100)
            c3 = float(np.sum(eval_trial_pulls(o3.x[0], o3.x[1], o3.x[2], au_2pi9, 0.3, tgt_fake, dck_fake) ** 2))
            if c3 < best_3p_2pi9:
                best_3p_2pi9 = c3

        # 3p locked (a_l = ln(2) rad, a_d = 3*pi/10)
        au_ln2 = -0.3 - al_ln2
        best_3p_ln2 = 1e9
        for st3 in ([21.2, 14.1, 0.54], [float(rng.uniform(14, 30)), float(rng.uniform(7, 23)), float(rng.uniform(0.35, 0.72))]):
            o3 = least_squares(lambda p: eval_trial_pulls(p[0], p[1], p[2], au_ln2, 0.3, tgt_fake, dck_fake),
                               st3, bounds=([8.0, 2.0, 0.15], [45.0, 35.0, 0.90]), max_nfev=100)
            c3 = float(np.sum(eval_trial_pulls(o3.x[0], o3.x[1], o3.x[2], au_ln2, 0.3, tgt_fake, dck_fake) ** 2))
            if c3 < best_3p_ln2:
                best_3p_ln2 = c3

        # 0p models
        c0_ln2 = float(np.sum(eval_trial_pulls(m2_s3, 14.0, c_s3, au_ln2, 0.3, tgt_fake, dck_fake) ** 2))
        c0_2pi9 = float(np.sum(eval_trial_pulls(FIVE_PHI3, 14.0, 15.0 / 28.0, au_2pi9, 0.3, tgt_fake, dck_fake) ** 2))

        rows.append({
            'trial': int(k),
            'chi2_5p': round(best_5p, 2),
            'chi2_3p_2pi9': round(best_3p_2pi9, 2),
            'chi2_3p_ln2': round(best_3p_ln2, 2),
            'chi2_0p_ln2': round(c0_ln2, 2),
            'chi2_0p_2pi9': round(c0_2pi9, 2),
        })
    return rows, round(time.time() - t0, 2)


def w6_null_batch_0_9():
    rows, dt = _run_null_batch(list(range(0, 10)))
    return {'worker': 'w6', 'time': dt, 'trials': rows}


def w7_null_batch_10_19():
    rows, dt = _run_null_batch(list(range(10, 20)))
    return {'worker': 'w7', 'time': dt, 'trials': rows}


def main():
    t0 = time.time()
    workers = [
        w1_jacobian_and_constraints,
        w2_complex_c25_generators,
        w3_complex_structure_generators,
        w4_E8_hypercharge_and_tick_generators,
        w5_koide_2_9_bridge,
        w6_null_batch_0_9,
        w7_null_batch_10_19,
    ]
    res = {}
    with ProcessPoolExecutor(max_workers=7) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res[nm] = fut.result()

    # Combine null calibration summary from w6 & w7
    all_trials = res['w6_null_batch_0_9']['trials'] + res['w7_null_batch_10_19']['trials']
    all_trials.sort(key=lambda d: d['trial'])
    arr_5p = np.array([d['chi2_5p'] for d in all_trials], float)
    arr_3p_29 = np.array([d['chi2_3p_2pi9'] for d in all_trials], float)
    arr_3p_ln2 = np.array([d['chi2_3p_ln2'] for d in all_trials], float)
    arr_0p_ln2 = np.array([d['chi2_0p_ln2'] for d in all_trials], float)
    arr_0p_29 = np.array([d['chi2_0p_2pi9'] for d in all_trials], float)

    def _stats(arr, real_val):
        return {
            'real_chi2': real_val,
            'hits_le_real': int(np.sum(arr <= real_val)),
            'n_trials': int(len(arr)),
            'min': round(float(np.min(arr)), 2),
            'p10': round(float(np.percentile(arr, 10)), 2),
            'median': round(float(np.median(arr)), 2),
            'max': round(float(np.max(arr)), 2),
        }

    null_summary = {
        '5pA_vs_2.714': _stats(arr_5p, 2.714),
        '3p_2pi9_3pi10_vs_4.330': _stats(arr_3p_29, 4.330),
        '3p_ln2_3pi10_vs_3.952': _stats(arr_3p_ln2, 3.952),
        '0p_ln2_vs_5.081': _stats(arr_0p_ln2, 5.081),
        '0p_2pi9_vs_12.x': _stats(arr_0p_29, 12.0),
        'trials': all_trials,
    }

    summary = {
        'elapsed_s': round(time.time() - t0, 2),
        'w1': res['w1_jacobian_and_constraints'],
        'w2': res['w2_complex_c25_generators'],
        'w3': res['w3_complex_structure_generators'],
        'w4': res['w4_E8_hypercharge_and_tick_generators'],
        'w5': res['w5_koide_2_9_bridge'],
        'null_calibration_20_trials': null_summary,
    }

    with open(os.path.join(HERE, 'results.json'), 'w') as fh:
        json.dump(summary, fh, indent=2)

    print(f"RUN 2065 COMPLETED IN {summary['elapsed_s']:.2f}s")
    print("=" * 80)
    for k in ('w1', 'w2', 'w3', 'w4', 'w5', 'null_calibration_20_trials'):
        print(f"=== {k} ===")
        print(json.dumps(summary[k], indent=2))
        print("=" * 80)


if __name__ == '__main__':
    main()
