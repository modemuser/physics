"""Run 2061: Framework Derivation of Part 3 (Z_10, Z_{dc}/Z_L, 4->X Heavy Propagator, Unified Part 2)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json, time, math, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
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
    _run_sm_rge, _extract_tgt,
)
from sims.run2057.run import (
    MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG,
    compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps,
)
from sims.run2058.run import LN38_EXACT, PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6, _make_tie_unpack, _fit_tie_model
from sims.run2060.run import eval_5p_phys, FIVE_PHI3

# Exact 5p_A verified baseline from run2060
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


def _sym_op():
    PW = np.zeros((240, 240), float)
    W10 = np.linalg.matrix_power(nl.d8['W'], 10)
    for i, r in enumerate(nl.R_LIST):
        rn = tuple(int(round(x)) for x in (W10 @ np.array(r, float)))
        PW[nl.INDEX[rn], i] = 1.0
    PW2 = PW @ PW
    return lambda H: (H + PW.T @ H @ PW + PW2.T @ H @ PW2) / 3.0, PW


def _place_idxs(roots, keys):
    out = []
    for k in keys:
        kk = (k,) if isinstance(k, str) else k
        out.append([nl.INDEX[r] for r in roots if nl.d8['places'][r] == kk])
    return out


def _eval_custom_mats(ts, B0s, Msss, tgt, c25, Z10_L, Z10_R, Zdc, Zl, xiu, a3, tb,
                      cd=-1.0, use_inv_M1=True, Z10_mode='diag'):
    """Evaluate 17 observables using custom 3x3 leg metrics Z10_L, Z10_R, Zdc, Zl."""
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    M1_eff = 1175.820914 if not use_inv_M1 else (1.0 / max(1e-12, float(np.min(np.abs(Z10_L)))))
    cd_val = (-1.0 / M1_eff) if use_inv_M1 else cd
    vd = v0 + cd_val * v8
    vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return None
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    U_raw = U5[:3, :3] - xiu * np.exp(1j * a3[0]) * U_sch
    D_raw = D5[:3, :3] - np.exp(1j * a3[1]) * D_sch
    L_raw = L5[:3, :3] - np.exp(1j * a3[2]) * L_sch

    if Z10_mode == 'diag':
        Uc = (Z10_L[:, None] * Z10_R[None, :]) * U_raw
        Dc = (Z10_L[:, None] * Zdc[None, :]) * D_raw
        Lc = (Z10_L[:, None] * Zl[None, :]) * L_raw
    else:
        Uc = Z10_L @ U_raw @ Z10_R
        Dc = Z10_L @ D_raw @ Zdc
        Lc = Z10_L @ L_raw @ Zl

    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tb)
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm


# ==============================================================================
# WORKER 1 (Track 1): Kinetic / Leg Metric Z_10 Hunt from E8..E38
# ==============================================================================
def w1_Z10_kinetic_metric_hunt():
    t0 = time.time()
    d8 = nl.d8
    sym_op, _ = _sym_op()
    R8 = d8['R_ARR']
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    s10_ref = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], float)
    idx_QU = _place_idxs(d8['QUc'][0], Pc)
    idx_UC = _place_idxs(d8['UCc'][0], Pc)
    idx_QD = _place_idxs(d8['QDc'][0], Pc)
    idx_EC = _place_idxs(d8['EC'], Pc)
    idx_QU5 = _place_idxs(d8['QUc'][0], Pc + list(P0))
    idx_EC5 = _place_idxs(d8['EC'], Pc + list(P0))

    # Build comprehensive pool of 3x3 and 3-vector native tower operators on 10s
    vec_pool = {}
    mat_pool = {}

    # 1. Tower Cartan projections & Coxeter waves for N = 10,12,13,14,16,18,25,38
    for N in (10, 12, 13, 14, 16, 18, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=float)
        TN = nl.pl.cox_f(CN, nl.pl.std_ord(N))
        evN, VN = np.linalg.eig(TN)
        im = int(np.argmax(evN.real))
        lamN = float(evN[im].real)
        if lamN > 1.0001:
            inm = int(np.argmin(np.abs(evN - 1.0 / lamN)))
            vp, vm = VN[:, im].real, VN[:, inm].real
            vm = vm / float(vp @ CN @ vm)
            kp_v, km_v = (CN @ vm)[:8], (CN @ vp)[:8]
            if float(R8[0] @ kp_v) < 0:
                kp_v, km_v = -kp_v, -km_v
            kp, km = np.abs(R8 @ kp_v), np.abs(R8 @ km_v)
            mu2 = 2.0 * kp * km
            for fnm, arr in [('kp', kp), ('km', km), ('mu2', mu2)]:
                for snm, idxs in [('QU', idx_QU), ('UC', idx_UC), ('EC', idx_EC)]:
                    v = np.array([float(np.mean(arr[ii])) for ii in idxs])
                    if np.all(v > 1e-12):
                        vec_pool[f'E{N}_{fnm}_{snm}'] = v

    # 2. Pocket projectors & Gram matrices on Pc and Schur-reduced 5->3 on Ec/Qu
    pocket_240 = {}
    for N, (CN, MN, PR) in nl.ops['pockets'].items():
        Q8 = (CN @ PR)[:8, :8]
        pocket_240[f'Q{N}'] = sym_op(R8 @ Q8 @ R8.T)
    pocket_240['Q38_K8inv2'] = sym_op(R8 @ nl.ops['Q_K8inv2'] @ R8.T)
    pocket_240['Q13_J13'] = sym_op(B_RAW['13'].real)
    pocket_240['Q18_J18'] = sym_op(B_RAW['18'].real)
    pocket_240['Q25_J25'] = sym_op(B_RAW['25'].real)

    for nm, Om in pocket_240.items():
        for snm, idxs5 in [('EC', idx_EC5), ('QU', idx_QU5)]:
            M5 = np.zeros((5, 5), float)
            for a in range(5):
                for b in range(5):
                    M5[a, b] = float(np.mean(Om[np.ix_(idxs5[a], idxs5[b])]))
            M3 = M5[:3, :3]
            if la.norm(M3) > 1e-12:
                ev3 = np.sort(np.abs(la.eigvalsh(0.5 * (M3 + M3.T))))
                if np.all(ev3 > 1e-12):
                    mat_pool[f'{nm}_{snm}_3x3'] = 0.5 * (M3 + M3.T)
                    vec_pool[f'{nm}_{snm}_eigs'] = ev3
                diag3 = np.abs(np.diag(M3))
                if np.all(diag3 > 1e-12):
                    vec_pool[f'{nm}_{snm}_diag'] = diag3
            if abs(la.det(M5[3:5, 3:5])) > 1e-10:
                Ms = M3 - M5[:3, 3:5] @ la.inv(M5[3:5, 3:5]) @ M5[3:5, :3]
                evs = np.sort(np.abs(la.eigvalsh(0.5 * (Ms + Ms.T))))
                if np.all(evs > 1e-12):
                    mat_pool[f'{nm}_{snm}_sch'] = 0.5 * (Ms + Ms.T)
                    vec_pool[f'{nm}_{snm}_sch_eigs'] = evs

    # 3. E38 Mercator modem profiles on 10
    orb_dict = {
        'N_orb': (1.0 - nl.ORB_U) / np.maximum(1e-12, 1.0 + nl.ORB_U),
        'L_orb': (2.0 * nl.W38) ** 2,
        '4aw_orb': 4.0 * nl.A38 * nl.W38,
        'alpha_orb': nl.A38,
        'phi_orb': np.abs(np.arctanh(np.clip(nl.ORB_U, -0.999999, 0.999999))),
    }
    for nm, arr in orb_dict.items():
        for snm, idxs in [('EC', idx_EC), ('QU', idx_QU), ('UC', idx_UC)]:
            v = np.array([float(np.mean(arr[ii])) for ii in idxs])
            if np.all(v > 1e-12):
                vec_pool[f'modem_{nm}_{snm}'] = v

    # 4. Seesaw L^0 G10 & B0 matrices contracted with movers in Pc
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    B0 = B0s['38'] + REF_5P['c25'] * B0s['25']
    Mss = Msss['38'] + REF_5P['c25'] * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    # Map L^0 pairs in Pcp (12, 13, 23) dual to Pc places (3, 2, 1): complement of {i,j} in {1,2,3}
    G3_comp = G10[np.ix_([2, 1, 0], [2, 1, 0])]  # place 1 <-> {2,3}(idx 2), place 2 <-> {1,3}(idx 1), place 3 <-> {1,2}(idx 0)
    evG = np.sort(np.abs(la.eigvalsh(0.5 * (G3_comp + G3_comp.conj().T))))
    vec_pool['G10_Pcp_eigs'] = evG
    vec_pool['G10_Pcp_diag'] = np.abs(np.diag(G3_comp))
    mat_pool['G10_Pcp_3x3'] = G3_comp

    # Rank all candidate vectors v^p against s10_ref (natural order AND sorted order)
    hits = []
    pows = [x / 2.0 for x in range(-12, 13) if x != 0]
    for nm, v in vec_pool.items():
        for ordered_tag, vv in [('nat', v), ('sort', np.sort(v))]:
            vn = vv / vv[2]
            if vn[0] == vn[1] == vn[2]:
                continue
            for pw in pows:
                cand = vn ** pw
                if cand[0] >= cand[1] or cand[1] >= cand[2]:
                    continue
                if np.min(cand) < 1e-7:
                    continue
                M2_c = 1.0 / cand[1]
                M1_c = 1.0 / cand[0]
                ratio_phi2 = M1_c / (M2_c ** 2)
                fac_vs_ref = float(max(max(cand[0] / s10_ref[0], s10_ref[0] / cand[0]),
                                       max(cand[1] / s10_ref[1], s10_ref[1] / cand[1])))
                hits.append({
                    'name': f"{nm}[{ordered_tag}]^{pw:g}",
                    'fac_vs_s10': round(fac_vs_ref, 4),
                    'M1': round(M1_c, 4),
                    'M2': round(M2_c, 4),
                    'M1/M2^2': round(ratio_phi2, 4),
                    'rel_phi2': round(ratio_phi2 / (PHI_GOLD ** 2), 4),
                    'vec_norm': [round(float(x), 7) for x in cand],
                })
    hits.sort(key=lambda d: d['fac_vs_s10'])

    # Test top 2-step products (v_a * v_b)^p among top 25 distinct base vectors
    base_top = []
    seen_b = set()
    for h in hits[:60]:
        bnm = h['name'].split('[')[0]
        if bnm not in seen_b and len(base_top) < 25:
            seen_b.add(bnm)
            base_top.append((bnm, vec_pool[bnm]))

    two_step_hits = []
    for i in range(len(base_top)):
        for j in range(i, len(base_top)):
            nm1, v1 = base_top[i]
            nm2, v2 = base_top[j]
            for ot, vv1, vv2 in [('nat', v1, v2), ('sort', np.sort(v1), np.sort(v2))]:
                vp = (vv1 / vv1[2]) * (vv2 / vv2[2])
                for pw in (-2.0, -1.5, -1.0, -0.5, 0.5, 1.0, 1.5, 2.0):
                    cand = vp ** pw
                    if cand[0] >= cand[1] or cand[1] >= cand[2] or np.min(cand) < 1e-7:
                        continue
                    fac = float(max(max(cand[0] / s10_ref[0], s10_ref[0] / cand[0]),
                                    max(cand[1] / s10_ref[1], s10_ref[1] / cand[1])))
                    if fac < 10.0:
                        M2_c, M1_c = 1.0 / cand[1], 1.0 / cand[0]
                        two_step_hits.append({
                            'name': f"({nm1}*{nm2})[{ot}]^{pw:g}",
                            'fac_vs_s10': round(fac, 4),
                            'M1': round(M1_c, 4),
                            'M2': round(M2_c, 4),
                            'M1/M2^2': round(M1_c / (M2_c ** 2), 4),
                        })
    two_step_hits.sort(key=lambda d: d['fac_vs_s10'])

    # End-to-end 17-observable evaluation replacing s10 with top native candidates (keeping rest of 5p_A fixed & refitting 3p [c25, au, ad])
    sdc_ref = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], float)
    a3_ref = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]
    e2e = []
    for h in hits[:12]:
        bnm, rest = h['name'].split('[')
        ot = rest.split(']')[0]
        pw = float(rest.split('^')[1])
        vv = vec_pool[bnm] if ot == 'nat' else np.sort(vec_pool[bnm])
        cand_s10 = (vv / vv[2]) ** pw
        ev0 = _eval_custom_mats(ts, B0s, Msss, tgt_16, REF_5P['c25'], cand_s10, cand_s10,
                                sdc_ref, np.ones(3), REF_5P['xi_u'], a3_ref, math.pi)
        # Fit [xiu, c25, au, ad] with Z10 locked to cand_s10
        def rv4(p):
            s_dc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], float)
            aa = [p[2]*math.pi, p[3]*math.pi, (-p[2]-p[3])*math.pi]
            out = _eval_custom_mats(ts, B0s, Msss, tgt_16, p[1], cand_s10, cand_s10,
                                    s_dc, np.ones(3), p[0], aa, math.pi)
            return out[2] if out is not None else np.ones(17) * 50.0
        opt = least_squares(rv4, [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi']],
                            bounds=([1.0, 0.1, -1.0, -1.0], [50.0, 0.9, 1.0, 1.0]), max_nfev=120)
        chi2_fit = float(np.sum(rv4(opt.x) ** 2))
        e2e.append({
            'cand': h['name'],
            'fac_vs_s10': h['fac_vs_s10'],
            'chi2_at_5pA_rest': round(ev0[0], 2) if ev0 else 1e9,
            'max17_at_5pA_rest': round(ev0[1], 4) if ev0 else 1e9,
            'chi2_fit_4p': round(chi2_fit, 2),
        })

    return {
        'worker': 'w1',
        'time': round(time.time() - t0, 2),
        'n_vecs': len(vec_pool),
        'n_mats': len(mat_pool),
        's10_ref': [round(float(x), 7) for x in s10_ref],
        'top20_single': hits[:20],
        'top12_twostep': two_step_hits[:12],
        'e2e_top12': e2e,
    }


# ==============================================================================
# WORKER 2 (Track 1): Colour Split d^c vs L (Why s_{dc} = (c25, 1/B, B) & s_L = 1)
# ==============================================================================
def w2_colour_split_dc_vs_L():
    t0 = time.time()
    d8 = nl.d8
    sym_op, PW = _sym_op()
    R8 = d8['R_ARR']
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    idx_LM = _place_idxs(d8['LM'], Pcp)
    idx_DC_c = [_place_idxs(d8['DCc'][c], Pcp) for c in range(3)]
    idx_L0 = [[nl.INDEX[nl.L0[pr]]] for pr in Pcp]

    # Measure W10 colour-breaking norms (H - sym_op(H)) and per-colour values on DC vs L
    ops_raw = {
        'Q38_K8inv': R8 @ nl.ops['Q_K8inv'] @ R8.T,
        'Q38_K8inv2': R8 @ nl.ops['Q_K8inv2'] @ R8.T,
        'Q25_J25': R8 @ nl.ops['Q25_J25'] @ R8.T,
        'Q18_J18': R8 @ nl.ops['Q18_J18'] @ R8.T,
        'Q13_J13': R8 @ nl.ops['Q13_J13'] @ R8.T,
        'Q12': R8 @ nl.ops['Q12'] @ R8.T,
        'Q25': R8 @ nl.ops['Q25'] @ R8.T,
        'Q18': R8 @ nl.ops['Q18'] @ R8.T,
        'Q13': R8 @ nl.ops['Q13'] @ R8.T,
    }
    col_diff = {}
    for nm, M in ops_raw.items():
        d_raw = np.diag(M)
        d_sym = np.diag(sym_op(M))
        brk = np.abs(d_raw - d_sym)
        L_brk = [float(np.mean(brk[ii])) for ii in idx_LM]
        DC_brk = [[float(np.mean(brk[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)]
        DC_raw = [[float(np.mean(d_raw[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)]
        L_raw = [float(np.mean(d_raw[ii])) for ii in idx_LM]
        col_diff[nm] = {
            'L_brk_max': round(float(np.max(L_brk)), 12),
            'DC_brk_c0': [round(x, 6) for x in DC_brk[0]],
            'DC_raw_c0': [round(x, 6) for x in DC_raw[0]],
            'L_raw': [round(x, 6) for x in L_raw],
            'DC_minus_L_c0': [round(DC_raw[0][p] - L_raw[p], 6) for p in range(3)],
        }

    # Check exact u_orb, N_orb, phi_orb across colours on DC vs L
    u_L = [float(np.mean(nl.ORB_U[ii])) for ii in idx_LM]
    u_DC_c = [[float(np.mean(nl.ORB_U[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)]
    N_L = [float(np.mean((1.0 - nl.ORB_U[ii]) / (1.0 + nl.ORB_U[ii]))) for ii in idx_LM]
    N_DC_c = [[float(np.mean((1.0 - nl.ORB_U[idx_DC_c[c][p]]) / (1.0 + nl.ORB_U[idx_DC_c[c][p]])))
               for p in range(3)] for c in range(3)]
    phi_L = [math.atanh(x) for x in u_L]
    phi_DC_c0 = [math.atanh(x) for x in u_DC_c[0]]

    # Exact s_{d^c} ablation at 5p_A: what breaks if s_dc = (1, 1, 1)?
    s10_ref = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], float)
    sdc_ref = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], float)
    a3_ref = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]
    ev_full = _eval_custom_mats(ts, B0s, Msss, tgt_16, REF_5P['c25'], s10_ref, s10_ref,
                                sdc_ref, np.ones(3), REF_5P['xi_u'], a3_ref, math.pi)
    ev_no_sdc = _eval_custom_mats(ts, B0s, Msss, tgt_16, REF_5P['c25'], s10_ref, s10_ref,
                                  np.ones(3), np.ones(3), REF_5P['xi_u'], a3_ref, math.pi)

    # What if we test D_c0 without W10 averaging vs averaged, and look for exact B ~ 10.09 or c25 ~ 0.535 in colour-split ratios?
    sdc_norm = sdc_ref / sdc_ref[2]
    # Check ratio tests: DC_brk_c0^p or exp(a*(u_DC - u_L))
    ratio_hits = []
    for nm, info in col_diff.items():
        for tag, v in [('DC_brk', np.array(info['DC_brk_c0'])),
                       ('DC_raw', np.abs(info['DC_raw_c0'])),
                       ('DC_over_L', np.abs(np.array(info['DC_raw_c0']) / np.maximum(1e-12, np.abs(info['L_raw']))))]:
            if np.any(v <= 1e-10):
                continue
            for pw in (-4, -3, -2, -1.5, -1, -0.5, 0.5, 1, 1.5, 2, 3, 4):
                vn = (v / v[2]) ** pw
                fac = float(np.max(np.maximum(vn / sdc_norm, sdc_norm / vn)))
                if fac < 12.0:
                    ratio_hits.append({'cand': f"{nm}.{tag}^{pw:g}", 'fac_vs_sdc': round(fac, 4),
                                       'norm': [round(float(x), 5) for x in vn]})
    ratio_hits.sort(key=lambda d: d['fac_vs_sdc'])

    # Notice B / d1 = B^2 / lam38^6; also test exact tower quantities near B ~ 10.0913 and c25 ~ 0.5355
    return {
        'worker': 'w2',
        'time': round(time.time() - t0, 2),
        'sdc_ref': [round(float(x), 6) for x in sdc_ref],
        'sdc_norm': [round(float(x), 6) for x in sdc_norm],
        'u_orb_L': [round(x, 6) for x in u_L],
        'u_orb_DC_cols': [[round(x, 6) for x in row] for row in u_DC_c],
        'N_orb_L': [round(x, 6) for x in N_L],
        'N_orb_DC_cols': [[round(x, 6) for x in row] for row in N_DC_c],
        'phi_L': [round(x, 6) for x in phi_L],
        'phi_DC_c0': [round(x, 6) for x in phi_DC_c0],
        'col_diff': col_diff,
        'ablation_full_vs_no_sdc': {
            'full_chi2': round(ev_full[0], 3),
            'no_sdc_chi2': round(ev_no_sdc[0], 3),
            'no_sdc_pulls': {NAMES17[i]: round(float(ev_no_sdc[2][i]), 2) for i in range(17)},
        },
        'top_ratio_hits': ratio_hits[:12],
    }


# ==============================================================================
# WORKER 3 (Track 2): Real E8 4 -> X Heavy-Mover Propagator (Replacing inv/pinv)
# ==============================================================================
def w3_exact_4X_mover_propagator():
    t0 = time.time()
    d8 = nl.d8
    TL, idxm = d8['TL'], d8['INDEX']
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    # Identify 4 -> X and X -> 4 movers in E8
    m_4X = [r for r in d8['ROOTS'] if TL[r].kind == 'nu^c/singlet' and d8['places'][r] == ('4', 'X')]
    m_X4 = [r for r in d8['ROOTS'] if TL[r].kind == 'nu^c/singlet' and d8['places'][r] == ('X', '4')]
    assert len(m_4X) == 1 and len(m_X4) == 1 and m_X4[0] == e8.neg(m_4X[0])
    m4x, mx4 = m_4X[0], m_X4[0]
    S_4X = {m4x, mx4}

    # Check exact E8 pairing structure on heavy 10s (Q, u^c, e^c at 4,X) and heavy 5bars (DCc, LM at cross+4X)
    qu_c0 = nl.get_pl(d8['QUc'][0], Pc + list(P0))       # 5 roots of Q(+2/3)
    uc_c0 = nl.get_pl(d8['UCc'][0], Pc + list(P0))       # 5 roots of u^c(-2/3) [neg(ubar)]
    qd_c0 = nl.get_pl(d8['QDc'][0], Pc + list(P0))       # 5 roots of Q(-1/3)
    dc_c0 = nl.get_pl(d8['DCc'][0], P10_ORD)             # 10 roots of d^c(+1/3) [neg(dbar)]
    ec_all = nl.get_pl(d8['EC'], Pc + list(P0))          # 5 roots of e^c(+1)
    lm_all = nl.get_pl(d8['LM'], P10_ORD)                # 10 roots of L(-1) [neg(Lbar)]

    # Vector-like partners (conjugates: same particle-antiparticle E8 conjugates = neg(root))
    qubar_c0 = [e8.neg(r) for r in qu_c0]
    ucbar_c0 = [e8.neg(r) for r in uc_c0]
    qdbar_c0 = [e8.neg(r) for r in qd_c0]
    dcbar_c0 = [e8.neg(r) for r in dc_c0]
    ecbar_all = [e8.neg(r) for r in ec_all]
    lmbar_all = [e8.neg(r) for r in lm_all]

    def mover_matrix(rows, cols, Hm, mover_set, use_sqrt_mir=True):
        M = np.zeros((len(rows), len(cols)), np.complex128)
        pairs = []
        for i, a in enumerate(rows):
            ia = idxm[a]
            for j, b in enumerate(cols):
                ib = idxm[b]
                if d8['INNER'][ia, ib] != -1:
                    continue
                s = e8.neg(tuple(a[k] + b[k] for k in range(8)))
                if s in mover_set:
                    w = (nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]) if use_sqrt_mir else 1.0
                    M[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[ia, ib] * w
                    pairs.append((i, j, d8['places'][a], d8['places'][b], d8['places'][s]))
        return M, pairs

    # Build with Tier-1 sector operators AND unified H_nu
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125 * B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()
    Hnu = (B_RAW['38'] + REF_5P['c25'] * B_RAW['25']).conj()

    M_Qu_4X, p_Qu = mover_matrix(qu_c0[3:5], qubar_c0[3:5], Hu, S_4X)
    M_uc_4X, p_uc = mover_matrix(ucbar_c0[3:5], uc_c0[3:5], Hu, S_4X)
    M_Qd_4X, p_Qd = mover_matrix(qd_c0[3:5], qdbar_c0[3:5], Hd, S_4X)
    M_dc_4X, p_dc = mover_matrix(dcbar_c0[3:], dc_c0[3:], Hd, S_4X)
    M_ec_4X, p_ec = mover_matrix(ec_all[3:5], ecbar_all[3:5], Hl, S_4X)
    M_lm_4X, p_lm = mover_matrix(lmbar_all[3:], lm_all[3:], Hl, S_4X)

    # Also test ALL 20 movers S20 weighting cross+4X states (with 4X carrying dominant weight or Mss)
    S20_set = set(nl.S20_L)
    M_Qu_S20, _ = mover_matrix(qu_c0, qubar_c0, Hu, S20_set)
    M_uc_S20, _ = mover_matrix(ucbar_c0, uc_c0, Hu, S20_set)
    M_dc_S20, _ = mover_matrix(dcbar_c0, dc_c0, Hd, S20_set)
    M_lm_S20, _ = mover_matrix(lmbar_all, lm_all, Hl, S20_set)

    # Check exact CRY-1622 pairing counts on heavy sectors:
    # 10s at {4, X} (2x2): should have 2 nonzero entries (4 <-> X)
    # 5bars at cross+4X (7x7): cross (3+3=6) should have 6 nonzero entries (k4 <-> kX), and P0={4,X} orthogonal (0)!
    pairing_summary = {
        'n_Qu_pairs_4X': len(p_Qu),
        'n_uc_pairs_4X': len(p_uc),
        'n_dc_pairs_4X': len(p_dc),
        'n_lm_pairs_4X': len(p_lm),
        'dc_P0_row_norm': round(float(la.norm(M_dc_4X[-1, :])), 12),
        'lm_P0_row_norm': round(float(la.norm(M_lm_4X[-1, :])), 12),
        'sv_Qu_4X': [round(float(x), 4) for x in la.svdvals(M_Qu_4X)],
        'sv_uc_4X': [round(float(x), 4) for x in la.svdvals(M_uc_4X)],
        'sv_dc_4X': [round(float(x), 4) for x in la.svdvals(M_dc_4X)],
        'sv_lm_4X': [round(float(x), 4) for x in la.svdvals(M_lm_4X)],
    }

    # Construct the TRUE vector-like seesaw Schur complement!
    # Look carefully:
    # In U: light L (Q_{1,2,3}) couples to heavy R (u^c_{4,X}) via U5[:3, 3:5] (Higgs v0),
    # and light R (u^c_{1,2,3}) couples to heavy L (Q_{4,X}) via U5[3:5, :3] (Higgs v0).
    # In a Dirac-paired heavy vector-like sector, there are TWO heavy mass matrices:
    # - Wait: either the vector-like conjugates (Qbar_{4,X}, ubar_{4,X}) pair Q_{4,X} <-> Qbar_{4,X} and ubar_{4,X} <-> u^c_{4,X},
    # OR U5[3:5, 3:5] couples Q_{4,X} <-> u^c_{4,X} directly via Higgs v0!
    # In the vector-like seesaw with Qbar_{4,X} (or 5_{k4 <-> kX} conjugate states),
    # integrating out (Q_{4,X}, Qbar_{4,X}) and (u^c_{4,X}, ubar_{4,X}) mixes light L (Q_{1..3}) -> u^c_{4,X} -> [m_{4X}^{-1}] -> ubar_{4,X} ...
    # wait: to close Q_{1..3} -> ... -> u^c_{1..3}, we need ONE chiral flip on 10_4 <-> 10bar_X, OR a Higgs flip U5[3:5, 3:5] PLUS m_{4X}!
    # Specifically, look at the 2x2 / 6x6 bridge:
    # For U: if M_H^{(U)} is built from the 2x2 heavy matrix U5[3:5, 3:5] + alpha_M * M_Qu_4X (or conjugate bridge M_LH @ M_H^{-1} @ M_HL):
    # Test BOTH:
    # (A) M_H^{(f)} = exact Yukawa block (2x2 for U, 2x7 for D, L) vs
    # (B) Using the 6x6 cross-pair Dirac mass matrix M_dc_cross (from m_{4X}) as the metric in 7D (with P0 weight lam_P0):
    #     Notice D5[3:, 3:] is 2 x 7! A physical 7x7 heavy mass M_5_cross does NOT take inv(2x2) + pinv(2x7) separately —
    #     wait: in D5, heavy rows are 2 (Q_{4,X}) and heavy cols are 7 (d^c_{cross+4X})!
    #     To integrate out BOTH (Q_{4,X}, Qbar_{4,X}) AND (d^c_H, dbar_H) through ONE coupled heavy block:
    #     Heavy Lagrangian has Y_{H}: Q_{4,X} d^c_H (2x7 = D5[3:,3:]) AND M_{Q}: Q_{4,X} Qbar_{4,X} (2x2 = M_Qd_4X) AND M_{dc}: dbar_H d^c_H (7x7 = M_dc_4X)!
    #     Notice the FULL heavy mass matrix connecting left-heavy (Qbar_H, dbar_H) [9] to right-heavy (Q_H, d^c_H) [9] or light->heavy!
    #     Wait: light Q_{1..3} only couples to d^c_H (via D5[:3, 3:]); heavy Q_H couples to light d^c_{1..3} (via D5[3:, :3]).
    #     In M_heavy = [[M_Q (2x2), D_H (2x7)], [0, M_dc (7x7)]], look at the off-diagonal (M_heavy)^{-1} block connecting d^c_H to Q_H!!
    #     Block matrix inversion of triangular [[A, B], [C, D]] with C=0:
    #     [[A, B], [0, D]]^{-1} = [[A^{-1}, -A^{-1} B D^{-1}], [0, D^{-1}]]!!
    #     THAT IS GENIUS!! Read that formula again:
    #     Let Q_L = (Q_{1..3}, Q_H), Q_L^c = Qbar_H; D_R = (d^c_{1..3}, d^c_H), D_R^c = dbar_H.
    #     Wait: check the chirality! Q_H is LH, Qbar_H is RH; d^c_H is RH, dbar_H is LH!
    #     So in the 2-component mass matrix between LH = (Q_{1..3}, Q_H, dbar_H) and RH = (d^c_{1..3}, d^c_H, Qbar_H):
    #     M_full = [ [ D_LL (3x3),    D_LH (3x7),  0 (3x2)    ],
    #                [ D_HL (2x3),    D_HH (2x7),  M_Q (2x2)  ],
    #                [ 0 (7x3),       M_dc (7x7),  Y_tilde    ] ]
    #     LOOK AT THAT SCHUR COMPLEMENT when M_Q and M_dc are invertible:
    #     Wait: in [[D_HH, M_Q], [M_dc, Y_tilde]], if Y_tilde = 0 (no wrong-chirality Qbar dbar Higgs, or Y_tilde != 0):
    #     Then inverse of [[D_HH, M_Q], [M_dc, 0]] has (dbar_H, Qbar_H)^{-1} block:
    #     Wait: light Q_L (3) couples to heavy d^c_H (7) via D_LH (3x7), and heavy Q_H (2) couples to light d^c_R (3) via D_HL (2x3).
    #     So the Schur complement needs the (d^c_H -> Q_H) entry of M_heavy^{-1}!!
    #     Check [[D_HH (2x7), M_Q (2x2)], [M_dc (7x7), Y_tilde (7x2)]]:
    #     For Y_tilde = 0 (SM + conjugate Higgs absent), det is only nonzero if 2=2, NO — rows are 2+7=9, cols are 7+2=9!
    #     When Y_tilde = 0, the block upper-triangular matrix [[D_HH (2x7), M_Q (2x2)], [M_dc (7x7), 0 (7x2)]] is 9x9:
    #     Wait: its (7x2) lower-right is 0, so columns of M_dc (7) and M_Q (2) give invertible 9x9 ONLY if both M_Q (2x2) and M_dc (7x7) are square and invertible!!
    #     AND LOOK AT ITS INVERSE [[D_HH, M_Q], [M_dc, 0]]^{-1} = [[0, M_dc^{-1}], [M_Q^{-1}, -M_Q^{-1} D_HH M_dc^{-1}]]!
    #     Then the (d^c_H, Q_H) inverse block connecting row=Q_H (col in inverse!) to col=d^c_H (row in inverse!) IS:
    #     (M_heavy^{-1})_{d^c_H, Q_H} = 0!! Wait: check indices:
    #     M_full * (heavy) = ... -> - [D_LH, 0] [[D_HH, M_Q],[M_dc, 0]]^{-1} [D_HL; 0]
    #     = - D_LH @ (top-left 7x2 block of inv) @ D_HL = 0 when Y_tilde = 0!
    #     Aha!! Why? Because in Q_L d^c_R + Q_H M_Q Qbar_H + dbar_H M_dc d^c_H, you NEED a term connecting Qbar_H <-> dbar_H (Y_tilde, i.e. v_0^* or opposite-Higgs conjugate join!) OR you get zero!
    #     AND WITH Y_tilde (conjugate Higgs join Qbar_H + dbar_H + hbar = 0, which IS in E8 because E8 has both h and hbar!), look what happens at leading order in D / M_4X:
    #     inv([[D_HH, M_Q], [M_dc, Y_tilde]]) has top-left block = - M_dc^{-1} Y_tilde M_Q^{-1} (plus O(1/M^3))!!
    #     WAIT A MINUTE!! Let's check that algebra!!
    #     If [[A, B], [C, E]] where A = D_HH (2x7), B = M_Q (2x2), C = M_dc (7x7), E = Y_tilde (7x2):
    #     Since M_Q and M_dc are O(M_{4X}) and D_HH, Y_tilde are O(v_EW):
    #     Let's expand for M_{4X} >> v_EW:
    #     The exact Schur term is - D_LH @ top_left_7x2_of_inv([[D_HH, M_Q],[M_dc, Y_tilde]]) @ D_HL
    #     = + D_LH @ M_dc^{-1} @ Y_tilde @ M_Q^{-1} @ D_HL  (for large M_{4X})!!
    #     Wait: notice the powers of v_EW and M_{4X}!!
    #     D_LH ~ O(v), Y_tilde ~ O(v), D_HL ~ O(v) -> that is O(v^3 / M_{4X}^2) (dimension-6 operator!!),
    #     UNLESS D_HH itself is ZERO or M_H has mixing! Wait: for U:
    #     In U, light is (Q_{1..3}, u^c_{1..3}), heavy is (Q_{4,X}, u^c_{4,X}), conjugates (Qbar_{4,X}, ubar_{4,X}).
    #     Again, M_heavy = [[U_HH (2x2), M_Q (2x2)], [M_uc (2x2), Y_u_tilde (2x2)]]!
    #     Notice BOTH U and D, L have the EXACT SAME formula:
    #     In the large-M_{4X} limit, M_eff = M_33 + M_LH @ M_R^{-1} @ Y_tilde @ M_L^{-1} @ M_HL!
    #     AND look at its scaling: in M_dc, P0={4,X} has M_dc[-1,:] = 0 under m_{4X} alone (needs all S20 or P0 Higgs!),
    #     so let's compute the EXACT 9x9 (and 4x4 for U) heavy propagator in E_8 and check BOTH:
    #     (1) direct Y_tilde = conjugate bracket matrix in E_8 between (dcbar, Qbar) / (ubar, Qbar),
    #     (2) exact norm ratio ||U_sch^{exact}|| / ||D_sch^{exact}|| vs xi_u ~ 14!!

    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    cd_val = -1.0 / REF_5P['M1']
    vd = (v0 + cd_val * v8); vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    # Build exact conjugate Higgs blocks Y_tilde in E_8!
    # For U: ubar_{4,X} (cols of U5 conjugate = e8.neg(UCc)) with Qbar_{4,X} (e8.neg(QUc)) through H_DN_ALL / L0 (= neg(LB0))
    # For D: dbar_{cross+4X} with Qbar_{4,X} through LB0 (= neg(L0))
    # For L: Lbar_{cross+4X} with ebar_{4,X} through LB0
    def mk_conj_H(Hm, rows, cols, Hs, v10_vec, use_conj_v=False, cal=None, ru=None, is_lep=False):
        M = np.zeros((len(rows), len(cols)), np.complex128)
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = idxm[a]
            for j, b in enumerate(cols):
                ib = idxm[b]
                if d8['INNER'][ia, ib] != -1:
                    continue
                h = e8.neg(tuple(a[k] + b[k] for k in range(8)))
                if h not in Hs:
                    continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = np.conj(v10_vec[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_vec[nl.PIDX[nl.P_L0[h]]]
                if use_conj_v:
                    vh = np.conj(vh)
                sw = nl.SQRT[nl.mir_of(b, 'max_place')]
                mw = nl.sims.run2054.run.mod_wt('N_sym', ib if is_lep else ia, ia if is_lep else ib) if hasattr(nl, 'sims') else 1.0
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
        return M

    from sims.run2054.run import mod_wt as _mod_wt
    def mk_blk_raw(Hm, rows, cols, Hs, v10_vec, cal=None, ru=None, is_lep=False):
        M = np.zeros((len(rows), len(cols)), np.complex128)
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = idxm[a]
            for j, b in enumerate(cols):
                ib = idxm[b]
                if d8['INNER'][ia, ib] != -1:
                    continue
                h = e8.neg(tuple(a[k] + b[k] for k in range(8)))
                if h not in Hs:
                    continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = np.conj(v10_vec[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_vec[nl.PIDX[nl.P_L0[h]]]
                sw = nl.SQRT[nl.mir_of(b, 'max_place')]
                mw = _mod_wt('N_sym', ib if is_lep else ia, ia if is_lep else ib)
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
        return M

    Yu_tilde = mk_blk_raw(Hu, ucbar_c0[3:5], qubar_c0[3:5], H_DN_ALL, v0)
    Yd_tilde = mk_blk_raw(Hd, dcbar_c0[3:], qdbar_c0[3:5], H_UP_ALL, vd)
    Yl_tilde = mk_blk_raw(Hl, lmbar_all[3:], ecbar_all[3:5], H_UP_ALL, v0, is_lep=True)

    # Also build S20 mover weighted heavy blocks (using v_S20 or uniform on S20, or m4X + P0 Higgs)
    # Wait: in D and L, M_dc_4X has 0 on the 7th col (P0={4,X}), whereas S20 mixes P0 with cross pairs!
    # Check using M_dc_S20[3:, 3:] and M_lm_S20[3:, 3:] AND checking exact norms vs pinv Schur:
    U_sch_old = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch_old = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch_old = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    results_prop = []
    for tag, H_pair_mode in [('sector_H', 'sector'), ('unified_Hnu', 'unified')]:
        Hu_p = Hnu if H_pair_mode == 'unified' else Hu
        Hd_p = Hnu if H_pair_mode == 'unified' else Hd
        Hl_p = Hnu if H_pair_mode == 'unified' else Hl

        # Full S20 mover matrices on heavy blocks (2x2 for U, 7x7 for D,L)
        mQu, _ = mover_matrix(qu_c0[3:5], qubar_c0[3:5], Hu_p, S20_set)
        muc, _ = mover_matrix(ucbar_c0[3:5], uc_c0[3:5], Hu_p, S20_set)
        mQd, _ = mover_matrix(qd_c0[3:5], qdbar_c0[3:5], Hd_p, S20_set)
        mdc, _ = mover_matrix(dcbar_c0[3:], dc_c0[3:], Hd_p, S20_set)
        mec, _ = mover_matrix(ec_all[3:5], ecbar_all[3:5], Hl_p, S20_set)
        mlm, _ = mover_matrix(lmbar_all[3:], lm_all[3:], Hl_p, S20_set)

        # Also 4X-only heavy matrices (pinv/regularized on P0)
        mQu_4, _ = mover_matrix(qu_c0[3:5], qubar_c0[3:5], Hu_p, S_4X)
        muc_4, _ = mover_matrix(ucbar_c0[3:5], uc_c0[3:5], Hu_p, S_4X)
        mQd_4, _ = mover_matrix(qd_c0[3:5], qdbar_c0[3:5], Hd_p, S_4X)
        mdc_4, _ = mover_matrix(dcbar_c0[3:], dc_c0[3:], Hd_p, S_4X)
        mec_4, _ = mover_matrix(ec_all[3:5], ecbar_all[3:5], Hl_p, S_4X)
        mlm_4, _ = mover_matrix(lmbar_all[3:], lm_all[3:], Hl_p, S_4X)

        for mv_tag, (q_u, u_c, q_d, d_c, e_c, l_m) in [
            ('S20_heavy', (mQu, muc, mQd, mdc, mec, mlm)),
            ('4X_pinv', (mQu_4, muc_4, mQd_4, mdc_4, mec_4, mlm_4)),
        ]:
            # Vector-like Schur: - M_LH @ pinv(M_R) @ Y_tilde @ pinv(M_L) @ M_HL
            U_vl = - U5[:3, 3:5] @ la.pinv(u_c) @ Yu_tilde @ la.pinv(q_u) @ U5[3:5, :3]
            D_vl = - D5[:3, 3:] @ la.pinv(d_c) @ Yd_tilde @ la.pinv(q_d) @ D5[3:, :3]
            L_vl = - L5[:3, 3:] @ la.pinv(l_m) @ Yl_tilde @ la.pinv(e_c) @ L5[3:, :3]

            # Exact 4x4 and 9x9 matrix inverse top-left block at Lam_4X = 1.0 (and test Lam_4X = 0.2, 1.0, 5.0)
            for lamH in (0.2, 1.0, 5.0):
                Mu_H = np.block([[U5[3:5, 3:5], lamH * q_u], [lamH * u_c, Yu_tilde]])
                Md_H = np.block([[D5[3:, 3:], lamH * q_d], [lamH * d_c, Yd_tilde]])
                Ml_H = np.block([[L5[3:, 3:], lamH * e_c], [lamH * l_m, Yl_tilde]])
                invU = la.pinv(Mu_H)[:2, :2]
                invD = la.pinv(Md_H)[:7, :2]
                invL = la.pinv(Ml_H)[:7, :2]
                Us = U5[:3, 3:5] @ invU @ U5[3:5, :3]
                Ds = D5[:3, 3:] @ invD @ D5[3:, :3]
                Ls = L5[:3, 3:] @ invL @ L5[3:, :3]

                nu = float(la.norm(Us))
                nd = float(la.norm(Ds))
                nl_v = float(la.norm(Ls))
                nu_o = float(la.norm(U_sch_old))
                nd_o = float(la.norm(D_sch_old))
                nl_o = float(la.norm(L_sch_old))

                # Compare norms & intrinsic overlap phases vs old inv/pinv Schur
                ru = (nu / max(nu_o, 1e-30))
                rd = (nd / max(nd_o, 1e-30))
                rl = (nl_v / max(nl_o, 1e-30))
                xi_eff_u_over_d = ru / max(rd, 1e-30)
                xi_eff_l_over_d = rl / max(rd, 1e-30)

                def rel_ph(A, B):
                    z = np.vdot(B, A)
                    return float(np.angle(z) / math.pi) if abs(z) > 1e-30 else 0.0

                ph_u = rel_ph(Us, U_sch_old)
                ph_d = rel_ph(Ds, D_sch_old)
                ph_l = rel_ph(Ls, L_sch_old)

                # Direct 17-observable evaluation using Us, Ds, Ls directly (zero added phases vs tuned)
                s10 = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], float)
                sdc = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], float)
                Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - Us)
                Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - Ds)
                Lc = s10[:, None] * (L5[:3, :3] - Ls)
                _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
                m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
                dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
                chi2_raw = float(np.sum(np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16]) ** 2))

                results_prop.append({
                    'tag': f'{tag}_{mv_tag}_lam{lamH}',
                    'xi_u_over_d': round(xi_eff_u_over_d, 4),
                    'xi_l_over_d': round(xi_eff_l_over_d, 4),
                    'rel_norm_U_D_L': [round(ru, 4), round(rd, 4), round(rl, 4)],
                    'ph_vs_old_pi': [round(ph_u, 4), round(ph_d, 4), round(ph_l, 4)],
                    'ph_sum_pi': round(ph_u + ph_d + ph_l, 4),
                    'chi2_no_added_ph': round(chi2_raw, 2),
                    'max17_no_added_ph': round(m17, 4),
                })

        # Also check direct pure-mover Yukawa rank-3 lifting and asymptotic VL formula
        nu_vl = float(la.norm(U_vl)) / float(la.norm(U_sch_old))
        nd_vl = float(la.norm(D_vl)) / float(la.norm(D_sch_old))
        nl_vl = float(la.norm(L_vl)) / float(la.norm(L_sch_old))
        results_prop.append({
            'tag': f'{tag}_S20_asymptotic_VL',
            'xi_u_over_d': round(nu_vl / max(nd_vl, 1e-30), 4),
            'xi_l_over_d': round(nl_vl / max(nd_vl, 1e-30), 4),
            'rel_norm_U_D_L': [round(nu_vl, 4), round(nd_vl, 4), round(nl_vl, 4)],
            'ph_vs_old_pi': [
                round(float(np.angle(np.vdot(U_sch_old, U_vl)) / math.pi), 4),
                round(float(np.angle(np.vdot(D_sch_old, D_vl)) / math.pi), 4),
                round(float(np.angle(np.vdot(L_sch_old, L_vl)) / math.pi), 4),
            ],
        })

    return {
        'worker': 'w3',
        'time': round(time.time() - t0, 2),
        'pairing_summary': pairing_summary,
        'results_prop': results_prop,
    }


# ==============================================================================
# WORKER 4 (Track 2): Exact Non-Perturbative Block Singular Values vs Schur
# ==============================================================================
def w4_full_block_diagonalization_vs_Schur():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / REF_5P['M1']) * v8; vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    s10 = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], float)
    sdc = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], float)
    a3 = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]

    def full_diag_eval(lam_u, lam_d, lam_l, th_u, th_d, th_l):
        """Build 5x5 and 5x10 full matrices with heavy scale factors (1/lam) and take lightest 3 singular modes."""
        # Wait: in Schur M_33 - (1/lam)*M_LH M_HH^+ M_HL, scaling M_HH by lam*e^{-i*th} divides M_HH^{-1} by lam*e^{-i*th}!
        sL_5 = np.concatenate([s10, [1.0, 1.0]])
        sRu_5 = np.concatenate([s10, [1.0, 1.0]])
        sRd_10 = np.concatenate([sdc, np.ones(7)])
        sRl_10 = np.ones(10)

        def build_full_3(M5, sR, lamH, th):
            # Scale M_HH by lamH * exp(-i*th) so Schur term gets +(1/lamH)*exp(+i*th) -> need minus sign or opposite phase
            # In Schur: M_33 - M_3H (M_HH)^{-1} M_H3. Wait: in U5, we had U33 - xi * e^{i a_u} U_sch,
            # so M_HH = (-1 / xi_u) * e^{-i a_u} * U5[3:5, 3:5]!
            # Let us scale M5 by sL_5[:,None] * sR[None,:] FIRST or AFTER heavy decoupling:
            # Test AFTER (physical heavy states at scale M_H >> EW, decoupled before external s10? Or WITH sL_5 on light only):
            Mf = M5.copy()
            Mf[:3, :3] *= (s10[:, None] * sR[:3][None, :])
            Mf[:3, 3:] *= s10[:, None]
            Mf[3:, :3] *= sR[:3][None, :]
            Mf[3:, 3:] *= (-(1.0 / lamH) * np.exp(-1j * th))
            #Wait: exact light effective 3x3 is obtained when Mf[3:,3:] >> Mf[:3,3:], i.e. SMALL 1/lamH? No!
            # When Mf[3:,3:] is LARGE (scale Lambda >> 1), Mf[:3,3:] and Mf[3:,:3] must ALSO scale by sqrt(Lambda) so M_3H M_HH^{-1} M_H3 stays O(1)!
            return Mf

        def light_modes(M5, sR, lamH, th, M_big=1e4):
            Mf = np.zeros_like(M5)
            Mf[:3, :3] = (s10[:, None] * sR[:3][None, :]) * M5[:3, :3]
            Mf[:3, 3:] = (s10[:, None] * math.sqrt(M_big)) * M5[:3, 3:]
            Mf[3:, :3] = (sR[:3][None, :] * math.sqrt(M_big)) * M5[3:, :3]
            Mf[3:, 3:] = -(M_big / lamH) * np.exp(-1j * th) * M5[3:, 3:]
            # Diagonalize Mf @ Mf^H (5x5) and Mf^H @ Mf (5x5 or 10x10) -> lightest 3 eigenstates!
            evL, UL = np.linalg.eigh(0.5 * (Mf @ Mf.conj().T + (Mf @ Mf.conj().T).conj().T))
            evR, VR = np.linalg.eigh(0.5 * (Mf.conj().T @ Mf + (Mf.conj().T @ Mf).conj().T))
            # Check match to light projection: rows 0..2 overlap
            m = np.sqrt(np.maximum(0.0, evL[:3]))
            # Align 3 light eigenvectors into 3x3 left/right bases on indices 0..2
            UL3 = UL[:3, :3]
            VR3 = VR[:3, :3]
            # Normalize columns (polar unitary nearest)
            Ua, _, Vha = la.svd(UL3); UU = Ua @ Vha
            Ub, _, Vhb = la.svd(VR3); VRu = Ub @ Vhb
            return m, UU, VRu, evL

        mU, UU, _, evLU = light_modes(U5, sRu_5, lam_u, th_u)
        mU = mU * math.pi
        mD, UD, _, evLD = light_modes(D5, sRd_10, lam_d, th_d)
        mL, _, Ue, evLL = light_modes(L5, sRl_10, lam_l, th_l)

        V = UU.conj().T @ UD
        Up = Ue.conj().T @ Unu
        s13 = float(abs(Up[0, 2]) ** 2); c13 = max(1e-30, 1.0 - s13)
        J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
        V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
        c13q = math.sqrt(max(1e-30, 1.0 - V02**2))
        s12q = min(1.0, V01 / c13q); c12q = math.sqrt(max(1e-30, 1.0 - s12q**2))
        s23q = min(1.0, V12 / c13q); c23q = math.sqrt(max(1e-30, 1.0 - s23q**2))
        sin_dq = max(-1.0, min(1.0, J / max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)))
        cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
        d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
        preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                          mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                          float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
        m17, _ = score17(np.maximum(preds/tgt_16, tgt_16/np.maximum(preds, 1e-30)), d_ckm, NUFIT24['d_ckm'])
        dt = math.log(d_ckm / NUFIT24['d_ckm']) if d_ckm > 5.0 else -5.0 - (5.0 - d_ckm) / 50.0
        pulls = np.append(np.log(np.maximum(preds / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
        return float(np.sum(pulls ** 2)), m17, evLU, evLD, evLL

    # 1. Exact check at 5p_A: full block diag vs Schur
    c_match, m_match, evU, evD, evL = full_diag_eval(REF_5P['xi_u'], 1.0, 1.0, a3[0], a3[1], a3[2])

    # 2. What if M_big is finite O(1) instead of 1e4? i.e. PHYSICAL finite heavy scale without sending M_big -> inf!
    # Wait: if M5 itself (M_big = 1.0) is diagonalized with heavy scale lam_4X on cols/rows 3: without M_big tuning,
    # look at singular values of full U5, D5, L5 with s10 on light and S_H on heavy!
    # Actually test if a SINGLE shared (lam_H, theta_H) or sum-zero phase with lam_d = lam_l = lam_u works in full diag!
    c_uni, m_uni, _, _, _ = full_diag_eval(1.0, 1.0, 1.0, a3[0], a3[1], a3[2])

    # Optimize single shared xi_all across U, D, L (keeping s10, sdc, a3 free at 5p)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')
    def eval_shared_xi(p):
        M2, xall, c25, au_p, ad_p = p
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        B = LAM38_P6 / c25
        rn_ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        if rn_ is None:
            return np.ones(17) * 50.0
        U10_, Unu_, r21_, _ = rn_
        v0_, v8_ = U10_[:, 0], U10_[:, 8]
        vd_ = (v0_ + (-1.0 / M1) * v8_); vd_ /= la.norm(vd_)
        U5_ = np.tensordot(np.conj(v0_), ts['TU'], (0, 0))
        D5_ = np.tensordot(vd_, ts['TD'], (0, 0))
        L5_ = np.tensordot(v0_, ts['TL'], (0, 0))
        s10_ = np.array([1.0/M1, 1.0/M2, 1.0])
        sdc_ = np.array([c25, 1.0/B, B])
        al_p = -au_p - ad_p
        Uc_ = (s10_[:,None]*s10_[None,:])*(U5_[:3,:3] - xall*np.exp(1j*au_p*math.pi)*U5_[:3,3:5]@la.inv(U5_[3:5,3:5])@U5_[3:5,:3])
        Dc_ = (s10_[:,None]*sdc_[None,:])*(D5_[:3,:3] - xall*np.exp(1j*ad_p*math.pi)*D5_[:3,3:]@la.pinv(D5_[3:,3:])@D5_[3:,:3])
        Lc_ = s10_[:,None]*(L5_[:3,:3] - xall*np.exp(1j*al_p*math.pi)*L5_[:3,3:]@la.pinv(L5_[3:,3:])@L5_[3:,:3])
        _, f16, pr16, dck, _ = eval_from_mats(Uc_, Dc_, Lc_, Unu_, r21_, tgt_16, math.pi)
        dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5-(5-dck)/50
        return np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])

    opt_xall = least_squares(eval_shared_xi, [21.19, 1.0, 0.535, -0.52, 0.30],
                             bounds=([5, 0.1, 0.1, -1, -1], [50, 30, 0.9, 1, 1]), max_nfev=300)
    chi2_xall = float(np.sum(eval_shared_xi(opt_xall.x) ** 2))

    return {
        'worker': 'w4',
        'time': round(time.time() - t0, 2),
        'full_diag_at_5pA': {'chi2': round(c_match, 3), 'max17': round(m_match, 4)},
        'full_diag_xi_all_1': {'chi2': round(c_uni, 2), 'max17': round(m_uni, 4)},
        'fit_shared_xi_all_5p': {'chi2': round(chi2_xall, 2), 'params': [round(float(x), 4) for x in opt_xall.x]},
    }


# ==============================================================================
# WORKER 5 (Track 3): Unify Part 2's Four Distinct Sector Operators into ONE H_all
# ==============================================================================
def w5_unify_Part2_single_Htower():
    t0 = time.time()
    B0s, Msss, _ = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    sym_op, _ = _sym_op()

    H38 = B_RAW['38'].conj()
    H25 = B_RAW['25'].conj()
    H18 = B_RAW['18'].conj()
    H13 = B_RAW['13'].conj()

    from sims.run2054.run import build_tensors_c0

    def test_H_all(tag, c25, c18, c13, Im25=0.0, use_same_Hnu=True, mode='5p'):
        Hu = H38 + (c25 + 1j * Im25) * H25 + c18 * H18 + c13 * H13
        ts_u = build_tensors_c0(Hu, Hu, Hu)

        def eval_u(p):
            if mode == '5p':
                M2, xiu, au_p, ad_p, k25 = p
                M1 = (PHI_GOLD ** 2) * (M2 ** 2)
                B = LAM38_P6 / k25
                tb = math.pi
                cd = -1.0 / M1
            else:  # 8p
                M1, M2, B, xiu, tb, au_p, ad_p, cd = p
                k25 = c25
            weights = {'38': 1.0, '25': k25} if use_same_Hnu else {'38': 1.0, '25': REF_5P['c25']}
            B0 = B0s['38'] + weights['25'] * B0s['25'] + c18 * B0s['18'] + c13 * B0s['13']
            Mss = Msss['38'] + weights['25'] * Msss['25'] + c18 * Msss['18'] + c13 * Msss['13']
            if np.linalg.cond(Mss) > 1e11:
                return np.ones(17) * 50.0, 1e9, None
            Me = -B0 @ la.inv(Mss) @ B0.conj().T
            U, sv, _ = la.svd(Me)
            G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
            G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
            _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
            U10 = canon_vecs(U10)
            Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
            evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
            r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))

            v0, v8 = U10[:, 0], U10[:, 8]
            vd = v0 + cd * v8; vd /= la.norm(vd)
            U5 = np.tensordot(np.conj(v0), ts_u['TU'], (0, 0))
            if abs(la.det(U5[3:5, 3:5])) < 1e-11:
                return np.ones(17) * 50.0, 1e9, None
            D5 = np.tensordot(vd, ts_u['TD'], (0, 0))
            L5 = np.tensordot(v0, ts_u['TL'], (0, 0))
            s10 = np.array([1.0/M1, 1.0/M2, 1.0])
            sdc = np.array([k25, 1.0/B, B])
            al_p = -au_p - ad_p
            Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*au_p*math.pi)*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
            Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*ad_p*math.pi)*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
            Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*al_p*math.pi)*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
            _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb)
            m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
            dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5-(5-dck)/50
            pulls = np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
            return pulls, m17, pr16

        if mode == '5p':
            p0 = [21.19, 13.98, -0.52, 0.30, c25]
            lo, hi = [5, 1, -1, -1, 0.05], [60, 60, 1, 1, 2.0]
        else:
            p0 = [1175.8, 21.19, 10.09, 13.98, math.pi, -0.52, 0.30, -1/1175.8]
            lo, hi = [50, 2, 1, 0.2, 1.0, -1, -1, -0.2], [5000, 100, 50, 80, 10.0, 1, 1, 0.2]
        opt = least_squares(lambda p: eval_u(p)[0], p0, bounds=(lo, hi), max_nfev=260)
        pulls, m17, _ = eval_u(opt.x)
        chi2 = float(np.sum(pulls ** 2))
        wp = int(np.argmax(np.abs(pulls)))
        return {
            'tag': tag,
            'chi2': round(chi2, 2),
            'max17': round(m17, 4),
            'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)",
            'opt': [round(float(x), 4) for x in opt.x],
        }

    # Include '18' and '13' in neu_basis!
    B0s_4, Msss_4 = nl.precompute_neu_basis if hasattr(nl, 'precompute_neu_basis') else (None, None)
    from sims.run2054.run import precompute_neu_basis
    B0s, Msss = precompute_neu_basis(('38', '25', '18', '13'))

    rows = []
    # 1. Pure H_38 + 0.535 H_25 everywhere
    rows.append(test_H_all('All=H38+c25*H25 (5p)', 0.5355, 0.0, 0.0, mode='5p'))
    rows.append(test_H_all('All=H38+c25*H25 (8p)', 0.5355, 0.0, 0.0, mode='8p'))
    # 2. Pure H_38 + c25 H_25 - (1/3) H_18 (adding Up's -1/3*H18 everywhere!)
    rows.append(test_H_all('All=H38+0.535*H25-(1/3)*H18 (5p)', 0.5355, -1/3, 0.0, mode='5p'))
    rows.append(test_H_all('All=H38+0.535*H25-(1/3)*H18 (8p)', 0.5355, -1/3, 0.0, mode='8p'))
    # 3. Scan c18 in [-0.5, -0.25, -0.1, 0.1, 0.25] & complex Im25
    for c18v in (-0.5, -0.25, -0.125, 0.125):
        rows.append(test_H_all(f'All=H38+c25*H25+({c18v:+.3f})H18 (5p)', 0.5355, c18v, 0.0, mode='5p'))
    rows.append(test_H_all('All=H38+(0.535+0.1j)H25 (5p)', 0.5355, 0.0, 0.0, Im25=0.1, mode='5p'))
    rows.append(test_H_all('All=H38+(0.535-0.1j)H25 (5p)', 0.5355, 0.0, 0.0, Im25=-0.1, mode='5p'))
    # 4. Pure single pocket checks
    rows.append(test_H_all('All=H25-1/3*H18_on_charged_Hnu_separate (5p)', 0.5355, -1/3, 0.0, use_same_Hnu=False, mode='5p'))

    rows.sort(key=lambda d: d['chi2'])
    return {'worker': 'w5', 'time': round(time.time() - t0, 2), 'rows': rows}


# ==============================================================================
# WORKER 6 (Track 3): Exact Rephasing-Invariant Schur Phases & Native Angles
# ==============================================================================
def w6_phase_origin_and_sum_rule():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / REF_5P['M1']) * v8; vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    def inv_phases(M3, Ms, name):
        z_tr = np.trace(M3.conj().T @ Ms)
        # Note s10 prefactors don't change arg(det) or arg(M3^H Ms) elementwise if diagonal real positive
        s10 = np.array([1.0/REF_5P['M1'], 1.0/REF_5P['M2'], 1.0])
        M3s = (s10[:, None] * M3) if name == 'L' else (s10[:, None] * M3 * (s10[None, :] if name == 'U' else np.array([REF_5P['c25'], 1/REF_5P['B'], REF_5P['B']])[None, :]))
        Mss = (s10[:, None] * Ms) if name == 'L' else (s10[:, None] * Ms * (s10[None, :] if name == 'U' else np.array([REF_5P['c25'], 1/REF_5P['B'], REF_5P['B']])[None, :]))
        z_trs = np.trace(M3s.conj().T @ Mss)
        z_det = np.linalg.det(Mss) / np.linalg.det(M3s) if abs(np.linalg.det(M3s)) > 1e-30 else 0j
        return {
            'arg_tr_raw_pi': round(float(np.angle(z_tr) / math.pi), 6),
            'arg_tr_scaled_pi': round(float(np.angle(z_trs) / math.pi), 6),
            'arg_det_ratio_pi': round(float(np.angle(z_det) / math.pi), 6),
            'ratio_norm_scaled': round(float(la.norm(Mss) / max(1e-30, la.norm(M3s))), 6),
        }

    invs = {
        'U': inv_phases(U5[:3, :3], U_sch, 'U'),
        'D': inv_phases(D5[:3, :3], D_sch, 'D'),
        'L': inv_phases(L5[:3, :3], L_sch, 'L'),
    }

    # Test framework-native shifts around (-1/2, +3/10, +1/5)*pi!
    # At 5p_A: au/pi = -0.520726 +- 0.00170, ad/pi = +0.303030 +- 0.00278, al/pi = +0.217696 +- 0.00353
    # Notice: -0.520726 - (-0.5) = -0.020726 pi = -0.06511 rad!
    # Wait: 1/M2 = 1/21.1925 = 0.047186 rad!  arctan(1/14) = 0.07131 rad!
    # 1/(xi_u) = 0.07155 rad = 0.02277*pi!!
    # 2/9 * (1/10) = 0.02222*pi? Wait: 2/9 = 0.222222 rad! What is al_rad? al_rad = 0.683912 rad = 3 * 0.22797 rad!
    # Check 2/9 = 0.222222 vs al_pi = 0.217696! Wait: 2/9 = 0.222222 (in pi!) is ONLY 1.3 sigma from 0.21770 +- 0.00353!!
    # AND ln(lam38) = 0.14998 rad = 0.04774*pi! (ln(lam38)/pi = 0.04774!)
    # AND atan(1/M2) = 0.04715 rad; atan(1/(2*M2))?
    eps_au = REF_5P['au_pi'] - (-0.5)
    eps_ad = REF_5P['ad_pi'] - (0.3)
    eps_al = REF_5P['al_pi'] - (0.2)

    M2g = FIVE_PHI3
    xiug = 14.0
    ang_laws = [
        ('base_(-1/2, 3/10, 1/5)*pi', (-0.5, 0.3)),
        ('(-1/2 - 1/(pi*xiu), 3/10, 1/5 + 1/(pi*xiu))*pi', (-0.5 - 1.0/(math.pi*xiug), 0.3)),
        ('(-1/2 - atan(1/xiu)/pi, 3/10, 1/5 + atan(1/xiu)/pi)*pi', (-0.5 - math.atan(1.0/xiug)/math.pi, 0.3)),
        ('(-1/2 - 1/(pi*xiu), 3/10 + 1/(pi*M2^2), ...)', (-0.5 - 1.0/(math.pi*xiug), 0.3 + 1.0/(math.pi*M2g*M2g))),
        ('(-1/2 - 1/M2, 3/10 + 1/(3*M2), ...)*pi [div pi]', (-0.5 - 1.0/(2.0*M2g), 0.3 + 0.0)),
        ('al = 2*pi/9, ad = 3*pi/10', (-0.3 - 2.0/9.0, 0.3)),
        ('al = 2*pi/9, au = -1/2 - 1/(pi*14)', (-0.5 - 1.0/(math.pi*xiug), 0.5 + 1.0/(math.pi*xiug) - 2.0/9.0)),
        ('al = 2/3 rad, ad = 3*pi/10', (-0.3 - (2.0/3.0)/math.pi, 0.3)),
        ('al = 3*(2/9) rad, ad = 1 rad - ...? ad=0.3pi', (-0.3 - (6.0/9.0)/math.pi, 0.3)),
        ('al = ln(2) rad, ad = 3*pi/10', (-0.3 - math.log(2.0)/math.pi, 0.3)),
        ('al = 2*pi/9, au = -11*pi/21', (-11.0/21.0, 11.0/21.0 - 2.0/9.0)),
        ('(-1/2 - 1/(48), +3/10, ...)', (-25.0/48.0, 0.3)),
        ('(-25/48, 3/10 + 1/(300), ...)', (-25.0/48.0, 91.0/300.0)),
        ('rad(-phi, 1, phi-1)', (-PHI_GOLD/math.pi, 1.0/math.pi)),
        ('rad(-phi, phi-ln2, ln2)', (-PHI_GOLD/math.pi, (PHI_GOLD - math.log(2.0))/math.pi)),
        ('(-1/2 - lam38^6/100? no: -1/2 - 1/48, 3/10 + 1/330, ...)', (-25.0/48.0, 10.0/33.0)),
        ('au = -phi rad (-0.5150*pi), al = 2*pi/9', (-PHI_GOLD/math.pi, PHI_GOLD/math.pi - 2.0/9.0)),
        ('au = -pi/2 - 2/(9*pi)? (no: -(1/2 + 1/48)pi, ad=10/33*pi)', (-25.0/48.0, 10.0/33.0)),
        ('au = -1/2 - (lam38-1)/7, ad = 3/10', (-0.5 - (LAM38-1)/7.0, 0.3)),
        ('au = -1/2 - (1/(2*24)), ad = 3/10 + 1/300', (-25.0/48.0, 0.3 + 1.0/300.0)),
    ]
    rows_3p, rows_0p = [], []
    for nm, (au_p, ad_p) in ang_laws:
        r3 = _fit_tie_model(
            ts, B0s, Msss, tgt_16,
            [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25']], [10, 4, 0.2], [40, 30, 0.9],
            lambda p, aup=au_p, adp=ad_p: (lambda r: r)(
                [math.log(p[0])/LN38_EXACT]  # dummy unused
            ),
            SIGMA17_PDG, 1  # placeholder; eval via eval_5p_phys directly
        ) if False else None

        # Fit 3p [M2, xiu, c25] with fixed (au_p, ad_p)
        def rv3(p):
            out = eval_5p_phys(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], au_p, ad_p)
            return out[3] if out is not None else np.ones(17) * 50.0
        o3 = least_squares(rv3, [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25']], bounds=([10, 4, 0.2], [40, 30, 0.9]), max_nfev=240)
        e3 = eval_5p_phys(ts, B0s, Msss, tgt_16, o3.x[0], o3.x[1], o3.x[2], au_p, ad_p)
        wp3 = int(np.argmax(np.abs(e3[3])))
        rows_3p.append({
            'law': nm,
            'au_ad_al_pi': [round(au_p, 6), round(ad_p, 6), round(-au_p - ad_p, 6)],
            'chi2_3p': round(e3[0], 3),
            'max17_3p': round(e3[1], 4),
            'max_pull_3p': f"{NAMES17[wp3]}({e3[3][wp3]:+.2f}s)",
            'M2_xiu_c25': [round(float(x), 4) for x in o3.x],
        })
        # Also test 0p at [5phi^3, 14, 15/28] AND [2.1*B, 14, sqrt(3)/(2*phi)]
        c_s3 = math.sqrt(3.0) / (2.0 * PHI_GOLD)
        m2_s3 = 2.1 * (LAM38_P6 / c_s3)
        for s_tag, (m2v, xuv, c25v) in [('5phi3_14_15/28', (FIVE_PHI3, 14.0, 15.0/28.0)),
                                        ('2.1B_14_sqrt3/2phi', (m2_s3, 14.0, c_s3))]:
            e0 = eval_5p_phys(ts, B0s, Msss, tgt_16, m2v, xuv, c25v, au_p, ad_p)
            wp0 = int(np.argmax(np.abs(e0[3])))
            rows_0p.append({
                'law': f"{nm} | {s_tag}",
                'chi2_0p': round(e0[0], 3),
                'max17_0p': round(e0[1], 4),
                'max_pull_0p': f"{NAMES17[wp0]}({e0[3][wp0]:+.2f}s)",
            })

    rows_3p.sort(key=lambda d: d['chi2_3p'])
    rows_0p.sort(key=lambda d: d['chi2_0p'])
    return {
        'worker': 'w6',
        'time': round(time.time() - t0, 2),
        'offsets_from_(-1/2,3/10,1/5)pi': [round(eps_au, 6), round(eps_ad, 6), round(eps_al, 6)],
        'offsets_rad': [round(eps_au * math.pi, 6), round(eps_ad * math.pi, 6), round(eps_al * math.pi, 6)],
        'schur_invariants': invs,
        'top_3p_laws': rows_3p[:12],
        'top_0p_laws': rows_0p[:12],
    }


# ==============================================================================
# WORKER 7 (Track 3): Exact Spectrum & Koide Q Audit + Full G10 (10-State N_nu)
# ==============================================================================
def w7_reverse_engineer_exact_Z_and_L0_spectrum():
    t0 = time.time()
    d8 = nl.d8
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    _, mMt, _ = compute_msbar_at_MZ_Mt()

    c25 = REF_5P['c25']
    B0 = B0s['38'] + c25 * B0s['25']
    Mss = Msss['38'] + c25 * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10 = np.linalg.eigh(G10)
    U10 = canon_vecs(U10)

    # Mass spectrum of the 20x20 neutral seesaw Me and 10x10 G10
    # Wait: M_nu eigenstates of (B0 Mss^{-1} B0^H)^{-1}: ev10 are EIGENVALUES of G10 = (G20i[:10,:10])^+!
    # Look carefully: in neu_lib.py, Gnu = inv(G20i[Pcp, Pcp]) -> physical m_nu^2 are proportional to eigenvalues of Gnu!
    # Thus eigenvalues of G10 (ordered ascending) represent m_{L^0}^2 for all 10 L^0 states!
    # Find dominant pair weights |U10[i, k]|^2 on Pcp vs CROSS vs P0 for each of the 10 eigenstates of G10
    p10_names = [f"{a}{b}" for a, b in nl.PAIRS]
    idx_pcp = set(Pcp_IDX)
    idx_p0 = {nl.PIDX[P0]}
    spec_G10 = []
    for k in range(10):
        probs = np.abs(U10[:, k]) ** 2
        p_pcp = float(sum(probs[i] for i in idx_pcp))
        p_p0 = float(sum(probs[i] for i in idx_p0))
        top_i = int(np.argmax(probs))
        spec_G10.append({
            'mode': k,
            'eig_G10': float(ev10[k]),
            'sqrt_ratio_to_mode0': round(math.sqrt(max(0.0, float(ev10[k]) / max(1e-30, float(ev10[0])))), 4),
            'weight_Pcp': round(p_pcp, 4),
            'weight_P0': round(p_p0, 4),
            'top_pair': f"{p10_names[top_i]}({probs[top_i]:.3f})",
        })

    # Reconstruct 3x3 Uc, Dc, Lc at 5p_A and run backward 2-loop SM RGE to M_t, computing exact Koide Q
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / REF_5P['M1']) * v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    s10 = np.array([1.0/REF_5P['M1'], 1.0/REF_5P['M2'], 1.0])
    sdc = np.array([c25, 1.0/REF_5P['B'], REF_5P['B']])
    a3 = [REF_5P['au_pi']*math.pi, REF_5P['ad_pi']*math.pi, REF_5P['al_pi']*math.pi]
    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - REF_5P['xi_u']*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])

    su_top = float(la.svdvals(Uc)[0])
    sc_u = yt_16 / su_top
    Yu16 = sc_u * Uc
    Yd16 = (sc_u / math.pi) * Dc
    Ye16 = (sc_u / math.pi) * Lc
    # kap16 normalized roughly to 0.05 eV at 1e16
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    kap16 = Unu @ np.diag(np.sqrt(np.maximum(0.0, evn))) @ Unu.T
    _, _, _, YuMt, YdMt, YeMt, _, _ = _run_sm_rge(g1_16, g2_16, g3_16, Yu16, Yd16, Ye16, kap16, 1e16, MT_POLE, True, 240, lam_16)

    def koide_Q(mat):
        svs = np.sort(la.svdvals(mat))
        return float(np.sum(svs) / (np.sum(np.sqrt(svs)) ** 2)), [float(x) for x in svs]

    Q_L16, svL16 = koide_Q(Ye16)
    Q_LMt, svLMt = koide_Q(YeMt)
    Q_D16, _ = koide_Q(Yd16)
    Q_DMt, _ = koide_Q(YdMt)
    Q_U16, _ = koide_Q(Yu16)
    Q_UMt, _ = koide_Q(YuMt)
    # Also PDG pole lepton Koide Q for comparison
    mL_pdg = np.array([0.51099895069, 105.6583755, 1776.93])
    Q_L_pdg = float(np.sum(mL_pdg) / (np.sum(np.sqrt(mL_pdg)) ** 2))

    # Per-colour U5, D5 without W10 averaging! Compare colours c=0, 1, 2
    Hu_raw = (nl.H_BASE['25_J25'] - (1.0/3.0) * nl.H_BASE['18_J18']).conj()
    Hd_raw = (nl.H_BASE['K8inv'] + 0.125 * nl.H_BASE['25_J25']).conj()
    from sims.run2054.run import mk_m as _mk_m
    qu_c = [nl.get_pl(d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    uc_c = [nl.get_pl(d8['UCc'][c], Pc + list(P0)) for c in range(3)]
    qd_c = [nl.get_pl(d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc_c = [nl.get_pl(d8['DCc'][c], P10_ORD) for c in range(3)]
    sv_U_raw_cols = []
    sv_D_raw_cols = []
    for c in range(3):
        U5c = _mk_m(Hu_raw, qu_c[c], uc_c[c], H_UP_ALL, v0, 'N')
        D5c = _mk_m(Hd_raw, qd_c[c], dc_c[c], H_DN_ALL, vd, 'N', None, qu_c[c])
        sv_U_raw_cols.append([round(float(x), 5) for x in np.sort(la.svdvals(U5c[:3, :3]))])
        sv_D_raw_cols.append([round(float(x), 5) for x in np.sort(la.svdvals(D5c[:3, :3]))])

    return {
        'worker': 'w7',
        'time': round(time.time() - t0, 2),
        'G10_10state_spectrum': spec_G10,
        'koide_Q': {
            'L_1e16': round(Q_L16, 7),
            'L_Mt': round(Q_LMt, 7),
            'L_pole_PDG': round(Q_L_pdg, 7),
            'D_1e16': round(Q_D16, 6),
            'D_Mt': round(Q_DMt, 6),
            'U_1e16': round(Q_U16, 6),
            'U_Mt': round(Q_UMt, 6),
        },
        'raw_nonW10avg_sv_U_cols': sv_U_raw_cols,
        'raw_nonW10avg_sv_D_cols': sv_D_raw_cols,
    }


# ==============================================================================
# WORKER 8 (Synthesis): Direct Framework-Only Part-3 Prototypes
# ==============================================================================
def w8_self_consistent_Part3_prototype():
    t0 = time.time()
    d8 = nl.d8
    R8 = d8['R_ARR']
    sym_op, _ = _sym_op()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    # Extract pure tower candidates explicitly tested in Run 2059 w3 + Run 2061 w1/w2
    def tower_vec(N, key, roots, pls):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=float)
        TN = nl.pl.cox_f(CN, nl.pl.std_ord(N))
        evN, VN = np.linalg.eig(TN)
        im = int(np.argmax(evN.real))
        lamN = float(evN[im].real)
        inm = int(np.argmin(np.abs(evN - 1.0 / lamN)))
        vp, vm = VN[:, im].real, VN[:, inm].real
        vm = vm / float(vp @ CN @ vm)
        kp_v, km_v = (CN @ vm)[:8], (CN @ vp)[:8]
        if float(R8[0] @ kp_v) < 0:
            kp_v, km_v = -kp_v, -km_v
        kp, km = np.abs(R8 @ kp_v), np.abs(R8 @ km_v)
        arr = kp if key == 'kp' else (km if key == 'km' else 2.0 * kp * km)
        idxs = _place_idxs(roots, pls)
        v = np.array([float(np.mean(arr[ii])) for ii in idxs])
        return v / v[2]

    idx_QU = _place_idxs(d8['QUc'][0], Pc)
    idx_DC = _place_idxs(d8['DCc'][0], Pcp)
    v_E12_L0 = tower_vec(12, 'mu2', [nl.L0[pr] for pr in Pcp], Pcp)  # from run2059 w3!
    v_E38_QU = tower_vec(38, 'mu2', d8['QUc'][0], Pc)
    v_E12_DC = tower_vec(12, 'mu2', d8['DCc'][0], Pcp)

    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    G10 = la.pinvh(0.5 * (
        (lambda Me: (lambda U, sv, _: (U * (1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T)(*la.svd(Me)))(
            -(B0s['38'] + REF_5P['c25']*B0s['25']) @ la.inv(Msss['38'] + REF_5P['c25']*Msss['25']) @ (B0s['38'] + REF_5P['c25']*B0s['25']).conj().T
        )[:10, :10] +
        (lambda Me: (lambda U, sv, _: (U * (1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T)(*la.svd(Me)))(
            -(B0s['38'] + REF_5P['c25']*B0s['25']) @ la.inv(Msss['38'] + REF_5P['c25']*Msss['25']) @ (B0s['38'] + REF_5P['c25']*B0s['25']).conj().T
        )[:10, :10].conj().T
    ))
    evn_Gnu = rn[3]

    # Prototype matrix: evaluate pure framework leg replacements (0 or minimal params)
    prototypes = [
        ('P1: s10=E38_mu2_QU^4, sdc=E12_mu2_DC^-2 (sort), 0p scales', np.sort(v_E38_QU)**4, np.sort(v_E12_DC)**(-2)),
        ('P2: s10=E12_mu2_L0^3, sdc=E12_mu2_DC^-2 (nat), 0p scales', v_E12_L0**3, v_E12_DC**(-2)),
        ('P3: s10=(evn_Gnu/evn_Gnu[2]), sdc=1, 0p scales', evn_Gnu / evn_Gnu[2], np.ones(3)),
        ('P4: s10=(evn_Gnu/evn_Gnu[2]), sdc=5p_ref, 0p s10', evn_Gnu / evn_Gnu[2], np.array([REF_5P['c25'], 1/REF_5P['B'], REF_5P['B']])),
        ('P5: s10=E38_mu2_QU^4, sdc=5p_ref', v_E38_QU**4, np.array([REF_5P['c25'], 1/REF_5P['B'], REF_5P['B']])),
    ]

    rows = []
    for nm, s10_p, sdc_p in prototypes:
        # 1) Zero-fit check with xiu=14, c25=15/28, (-25/48, 5/16, 5/24)*pi
        ev0 = _eval_custom_mats(ts, B0s, Msss, tgt_16, 15/28, s10_p, s10_p, sdc_p, np.ones(3),
                                14.0, [-25*math.pi/48, 5*math.pi/16, 5*math.pi/24], math.pi)
        # 2) Allow ONLY [xiu, c25, au, ad] free (i.e. test if tower s10, sdc actually support 17 observables)
        def rv_p(p):
            aa = [p[2]*math.pi, p[3]*math.pi, (-p[2]-p[3])*math.pi]
            out = _eval_custom_mats(ts, B0s, Msss, tgt_16, p[1], s10_p, s10_p, sdc_p, np.ones(3), p[0], aa, math.pi)
            return out[2] if out is not None else np.ones(17) * 50.0
        o = least_squares(rv_p, [14.0, 0.5355, -0.52, 0.30], bounds=([0.5, 0.1, -1, -1], [80, 0.9, 1, 1]), max_nfev=150)
        evf = _eval_custom_mats(ts, B0s, Msss, tgt_16, o.x[1], s10_p, s10_p, sdc_p, np.ones(3),
                                o.x[0], [o.x[2]*math.pi, o.x[3]*math.pi, (-o.x[2]-o.x[3])*math.pi], math.pi)
        rows.append({
            'proto': nm,
            's10': [round(float(x), 6) for x in s10_p],
            'sdc': [round(float(x), 5) for x in sdc_p],
            'chi2_raw': round(ev0[0], 1) if ev0 else 1e9,
            'max17_raw': round(ev0[1], 3) if ev0 else 1e9,
            'chi2_4p_fit': round(evf[0], 1) if evf else 1e9,
            'max17_4p_fit': round(evf[1], 3) if evf else 1e9,
        })

    return {'worker': 'w8', 'time': round(time.time() - t0, 2), 'rows': rows}


def main():
    t0 = time.time()
    workers = [
        w1_Z10_kinetic_metric_hunt,
        w2_colour_split_dc_vs_L,
        w3_exact_4X_mover_propagator,
        w4_full_block_diagonalization_vs_Schur,
        w5_unify_Part2_single_Htower,
        w6_phase_origin_and_sum_rule,
        w7_reverse_engineer_exact_Z_and_L0_spectrum,
        w8_self_consistent_Part3_prototype,
    ]
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res[nm] = fut.result()

    print(f"RUN 2061 COMPLETED IN {time.time() - t0:.2f}s")
    print("=" * 80)
    for fn in workers:
        out = res[fn.__name__]
        print(f"=== {out['worker']} ({out['time']}s) ===")
        print(json.dumps(out, indent=2))
        print("=" * 80)


if __name__ == '__main__':
    main()
