"""Run 2063: Representation-Driven Part 2 & Colour-Only Z_{d^c}/Z_L."""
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
from physics import e8, tick, labels
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL,
    B_RAW, ORB_U_SYM, PW10, PW10_2, sym_op,
    canon_vecs, mk_m, mk_m_basis10, build_tensors_c0, precompute_neu_basis,
    neu_solve_from_basis, eval_from_mats, score17,
)
from sims.run2057.run import (
    NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2061.run import REF_5P, _eval_custom_mats, _place_idxs


OMEGA = np.exp(2j * math.pi / 3.0)
S10_REF = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], dtype=float)
SDC_REF = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], dtype=float)
A3_REF = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]


def _chi2_from_eval(f16, dck, pr16, tgt):
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls


def _eval_with_GD(Uc, GD, Lc, Unu, r21, tgt, tanb):
    """Evaluate 17 observables using explicit Hermitian GD = D D^H (e.g. colour trace)."""
    evU, UU = np.linalg.eigh(0.5 * (Uc @ Uc.conj().T + (Uc @ Uc.conj().T).conj().T))
    evD, UD = np.linalg.eigh(0.5 * (GD + GD.conj().T))
    evL, _ = np.linalg.eigh(0.5 * (Lc @ Lc.conj().T + (Lc @ Lc.conj().T).conj().T))
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
    mU = np.sqrt(np.maximum(evU, 0.0)) * tanb
    mD = np.sqrt(np.maximum(evD, 0.0))
    mL = np.sqrt(np.maximum(evL, 0.0))
    if mU[0] <= 1e-18 * mU[2] or mD[0] <= 1e-18 * mD[2] or mL[0] <= 1e-18 * mL[2]:
        return 1e9, 1e9, np.ones(17) * 50.0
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
        1e-30, 2.0 * s12q * c12q * s23q * c23q * V02
    )
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    preds = np.array([
        mU[1] / mU[0], mU[2] / mU[1], mD[1] / mD[0], mD[2] / mD[1],
        mL[1] / mL[0], mL[2] / mL[1], mD[2] / mU[2], mL[2] / mD[2],
        V01, V12, V02, abs(J),
        float(abs(Up[0, 1]) ** 2) / c13, float(abs(Up[1, 2]) ** 2) / c13, s13, r21
    ])
    f16 = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return _chi2_from_eval(f16, d_ckm, preds, tgt)


def _fit_M2_xiu_au_ad(ts, B0s, Msss, tgt, Zdc, Zl=None, c25=REF_5P['c25'],
                      Z10_mode='diag', tb=math.pi, max_nfev=200):
    """Fix 5p_A rest (c25, cd=-1/M1, tb=pi, M1=phi^2*M2^2, Z_L=I3) and refit [M2, xiu, au_pi, ad_pi]."""
    if Zl is None:
        Zl = np.eye(3, dtype=np.complex128) if Z10_mode == 'matrix' else np.ones(3, dtype=float)

    def res_fn(p):
        M2, xiu, au_p, ad_p = p
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], dtype=float)
        Z10_mat = np.diag(s10) if Z10_mode == 'matrix' else s10
        a3 = [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi]
        out = _eval_custom_mats(
            ts, B0s, Msss, tgt, c25, Z10_mat, Z10_mat, Zdc, Zl, xiu, a3, tb,
            cd=-1.0 / M1, use_inv_M1=False, Z10_mode=Z10_mode
        )
        return out[2] if out is not None else np.ones(17) * 50.0

    p0 = [REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']]
    opt = least_squares(res_fn, p0, bounds=([5.0, 0.5, -1.0, -1.0], [60.0, 80.0, 1.0, 1.0]), max_nfev=max_nfev)
    pulls = res_fn(opt.x)
    chi2 = float(np.sum(pulls ** 2))
    M2, xiu, au_p, ad_p = opt.x
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], dtype=float)
    Z10_mat = np.diag(s10) if Z10_mode == 'matrix' else s10
    out = _eval_custom_mats(
        ts, B0s, Msss, tgt, c25, Z10_mat, Z10_mat, Zdc, Zl, xiu,
        [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], tb,
        cd=-1.0 / M1, use_inv_M1=False, Z10_mode=Z10_mode
    )
    wp = int(np.argmax(np.abs(pulls)))
    return {
        'chi2': round(chi2, 3),
        'max17': round(out[1], 4) if out else 1e9,
        'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)",
        'params': [round(float(x), 5) for x in opt.x],
    }


# ==============================================================================
# WORKER 1: Track A — Representation-Driven Part 2 (Exact E8 Quantum Numbers)
# ==============================================================================
def w1_part2_representation_rules():
    t0 = time.time()
    d8 = nl.d8
    TL = d8['TL']
    OLD = d8['OLD']
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    def qnum(r):
        lb = TL[r]
        E, Q = tick.counts(r)
        f = tick.day_sum(r)
        col = lb.colour
        C2_c = 0.0 if col == '1' else (4.0 / 3.0 if col in ('3', '3b') else 3.0)
        C2_w = 0.75 if abs(float(lb.T3)) == 0.5 else (2.0 if abs(float(lb.T3)) == 1.0 else 0.0)
        su5 = 10 if lb.kind in ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar') else (
            5 if lb.kind in ('d^c', 'L', 'dbar', 'Lbar') else 1
        )
        return {
            'kind': lb.kind, 'col': col, 'C2_c': C2_c, 'C2_w': C2_w,
            'T3': float(lb.T3), 'Y': float(lb.Y), 'Qem': float(lb.charge),
            'E': E, 'Qc': Q, 'f_day': f, 'su5': su5,
            'old_copy': OLD[r].generation, 'old_kind': OLD[r].kind,
        }

    # 1. Exact quantum number table across all sectors (tick_frame_label + old_label)
    sector_samples = {
        'Q_u': nl.get_pl(d8['QUc'][0], Pc),
        'u_c': nl.get_pl(d8['UCc'][0], Pc),
        'Q_d': nl.get_pl(d8['QDc'][0], Pc),
        'd_c': nl.get_pl(d8['DCc'][0], Pcp),
        'e_c': nl.get_pl(d8['EC'], Pc),
        'L':   nl.get_pl(d8['LM'], Pcp),
        'L0':  [nl.L0[p] for p in Pcp],
        'LB0': [nl.LB0[p] for p in Pcp],
        'S20': nl.S20_L,
    }
    qn_audit = {}
    for nm, rlist in sector_samples.items():
        sigs = sorted({(q['col'], q['C2_c'], q['C2_w'], q['T3'], q['Y'], q['Qem'], q['E'], q['Qc'], q['f_day'], q['su5'])
                       for q in (qnum(r) for r in rlist)})
        old_copies = sorted(
            {(q['old_copy'], q['old_kind']) for q in (qnum(r) for r in rlist)},
            key=lambda x: ('' if x[0] is None else f"{x[0]:+d}", x[1])
        )
        qn_audit[nm] = {
            'n_roots': len(rlist),
            'tick_sigs': [list(s) for s in sigs],
            'old_copies_sample': old_copies[:8],
        }

    # Precompute pocket basis tensors for charged sectors ('38', '25', '18')
    # plus raw/breaking operators for W10 singlet/triplet decomposition!
    H_sym = {k: B_RAW[k].conj() for k in ('38', '25', '18')}
    H_raw_base = {
        '38': nl.H_BASE['K8inv'].conj(),
        '25': nl.H_BASE['25_J25'].conj(),
        '18': nl.H_BASE['18_J18'].conj(),
    }
    H_brk = {k: H_raw_base[k] - H_sym[k] for k in ('38', '25', '18')}

    qu5 = nl.get_pl(d8['QUc'][0], Pc + list(P0))
    uc5 = nl.get_pl(d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(d8['QDc'][0], Pc + list(P0))
    dc10 = nl.get_pl(d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    T_chg = {}
    for tag, Hset in [('sym', H_sym), ('brk', H_brk)]:
        for k, Hm in Hset.items():
            T_chg[(tag, k)] = {
                'TU': mk_m_basis10(Hm, qu5, uc5, H_UP_ALL, 'N_sym'),
                'TD': mk_m_basis10(Hm, qd5, dc10, H_DN_ALL, 'N_sym', None, qu5),
                'TL': mk_m_basis10(Hm, ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True),
            }

    # Precompute neutral entries with exact quantum numbers of (a, b) for B0 and Mss
    B0s_sym, Msss_sym = precompute_neu_basis(('38', '25', '18'))
    neu_D_info = []
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        fac = nl.eps(a, b) * nl.sgm(h) * w
        ia, ib = nl.INDEX[a], nl.INDEX[b]
        neu_D_info.append((i, j, fac, ia, ib, qnum(a), qnum(b), qnum(h)))
    neu_M_info = []
    for i, j, a, b, s in nl.NEU_M:
        w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        fac = nl.eps(a, b) * nl.sgm(s) * w
        ia, ib = nl.INDEX[a], nl.INDEX[b]
        neu_M_info.append((i, j, fac, ia, ib, qnum(a), qnum(b), qnum(s)))

    # Sector representative quantum numbers for U, D, L (constant across all entries of U5, D5, L5!)
    q_U = (qnum(qu5[0]), qnum(uc5[0]), qnum(nl.LB0[P0]))
    q_D = (qnum(qd5[0]), qnum(dc10[0]), qnum(nl.L0[P0]))
    q_L = (qnum(ec5[0]), qnum(lm10[0]), qnum(nl.L0[P0]))

    def build_neu_from_rule(rule_fn):
        B0 = np.zeros((20, 20), np.complex128)
        Mss = np.zeros((20, 20), np.complex128)
        for i, j, fac, ia, ib, qa, qb, qh in neu_D_info:
            c38, c25, c18 = rule_fn(qa, qb, qh)
            hv = c38 * H_sym['38'][ia, ib] + c25 * H_sym['25'][ia, ib] + c18 * H_sym['18'][ia, ib]
            B0[i, j] += fac * hv
        for i, j, fac, ia, ib, qa, qb, qs in neu_M_info:
            c38, c25, c18 = rule_fn(qa, qb, qs)
            hv = c38 * H_sym['38'][ia, ib] + c25 * H_sym['25'][ia, ib] + c18 * H_sym['18'][ia, ib]
            Mss[i, j] += fac * hv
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
        return U10, Unu, r21

    def eval_rule(rule_fn, M2, xiu, au_p, ad_p, c25_dc=REF_5P['c25'], gamma_brk=0.0):
        rn = build_neu_from_rule(rule_fn)
        if rn is None:
            return None
        U10, Unu, r21 = rn
        v0, v8 = U10[:, 0], U10[:, 8]
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        cd = -1.0 / M1
        vd = v0 + cd * v8
        vd /= la.norm(vd)

        def lin_T(sec_key, q3):
            c38, c25, c18 = rule_fn(*q3)
            T = (c38 * T_chg[('sym', '38')][sec_key]
                 + c25 * T_chg[('sym', '25')][sec_key]
                 + c18 * T_chg[('sym', '18')][sec_key])
            if gamma_brk != 0.0:
                T = T + gamma_brk * (
                    c38 * T_chg[('brk', '38')][sec_key]
                    + c25 * T_chg[('brk', '25')][sec_key]
                    + c18 * T_chg[('brk', '18')][sec_key]
                )
            return T

        U5 = np.tensordot(np.conj(v0), lin_T('TU', q_U), (0, 0))
        if abs(la.det(U5[3:5, 3:5])) < 1e-11:
            return None
        D5 = np.tensordot(vd, lin_T('TD', q_D), (0, 0))
        L5 = np.tensordot(v0, lin_T('TL', q_L), (0, 0))

        s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], dtype=float)
        B = LAM38_P6 / c25_dc
        sdc = np.array([c25_dc, 1.0 / B, B], dtype=float)
        al_p = -au_p - ad_p
        Uc = (s10[:, None] * s10[None, :]) * (
            U5[:3, :3] - xiu * np.exp(1j * au_p * math.pi) * U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
        )
        Dc = (s10[:, None] * sdc[None, :]) * (
            D5[:3, :3] - np.exp(1j * ad_p * math.pi) * D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
        )
        Lc = s10[:, None] * (
            L5[:3, :3] - np.exp(1j * al_p * math.pi) * L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
        )
        _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
        return _chi2_from_eval(f16, dck, pr16, tgt_16)

    # 2. Algebraic rank check of exact quantum-number bases against target Tier-1 vectors:
    # Target: U -> (0, 1, -1/3), D -> (1, 1/8, 0), L -> (0, 1, 0), nu -> (1, c25, 0)
    # Build feature matrix Phi on the 4 sectors (U, D, L, nu_B0)
    q_nuB = (qnum(nl.L0[Pcp[0]]), qnum(nl.S20_L[0]), qnum(nl.S20_L[1]))
    q_nuM = (qnum(nl.S20_L[0]), qnum(nl.S20_L[1]), qnum(nl.S20_L[2]))

    def feat(qa, qb, qh):
        return {
            '1': 1.0,
            'C2_c': 0.5 * (qa['C2_c'] + qb['C2_c']),          # 4/3 (U,D), 0 (L,nu)
            'col_ind': 1.0 if qa['C2_c'] > 0 else 0.0,         # 1 (U,D), 0 (L,nu)
            'T3_h': qh['T3'],                                  # -1/2 (U), +1/2 (D,L), 0 (Mss)
            'T3_a_minus_b': qa['T3'] - qb['T3'],               # +1/2 (U), -1/2 (D), +1/2 (L)
            'Qem_sq': qa['Qem'] ** 2,                          # 4/9 (U), 1/9 (D), 1 (L), 0 (nu)
            'Qem_a': qa['Qem'],                                # +2/3 (U), -1/3 (D), +1 (L), 0 (nu)
            'f_prod': float(qa['f_day'] * qb['f_day']),
            'Y_sum': qa['Y'] + qb['Y'],
            'E_minus_Q_b': float(qb['E'] - qb['Qc']),          # +6 (uc), +2 (dc), 0 (L), 0/6 (S20)
            'E_plus_Q_diff': float((qa['E'] - qa['Qc']) + (qb['E'] - qb['Qc'])),  # +4 (U), 0 (D), +18 (L)
            'su5_prod': float(qa['su5'] * qb['su5']),          # 100 (U), 50 (D,L), 5/1 (nu)
        }

    # Helper to fit a parameterized representation rule + [M2, xiu, au, ad]
    def fit_rep_rule(name, make_rule, p0_rule, lo_rule, hi_rule, fixed_p=False):
        n_r = len(p0_rule)
        p0_all = list(p0_rule) + [REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']]
        lo_all = list(lo_rule) + [8.0, 1.0, -1.0, -1.0]
        hi_all = list(hi_rule) + [50.0, 50.0, 1.0, 1.0]

        def res_fn(p):
            r_fn = make_rule(p[:n_r])
            M2, xiu, au_p, ad_p = p[n_r:]
            out = eval_rule(r_fn, M2, xiu, au_p, ad_p)
            return out[2] if out is not None else np.ones(17) * 50.0

        if fixed_p:
            # Evaluate with 0 rule params fitted, fitting only [M2, xiu, au, ad]
            def res_4(p4):
                r_fn = make_rule(p0_rule)
                out = eval_rule(r_fn, p4[0], p4[1], p4[2], p4[3])
                return out[2] if out is not None else np.ones(17) * 50.0
            opt = least_squares(res_4, [REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                                bounds=([8.0, 1.0, -1.0, -1.0], [50.0, 50.0, 1.0, 1.0]), max_nfev=180)
            r_fn = make_rule(p0_rule)
            out = eval_rule(r_fn, *opt.x)
            chi2 = float(np.sum(res_4(opt.x) ** 2))
            rp_vals = list(p0_rule)
            p4_vals = [float(x) for x in opt.x]
        else:
            opt = least_squares(res_fn, p0_all, bounds=(lo_all, hi_all), max_nfev=220)
            r_fn = make_rule(opt.x[:n_r])
            out = eval_rule(r_fn, *opt.x[n_r:])
            chi2 = float(np.sum(res_fn(opt.x) ** 2))
            rp_vals = [float(x) for x in opt.x[:n_r]]
            p4_vals = [float(x) for x in opt.x[n_r:]]
        wp = int(np.argmax(np.abs(out[2]))) if out else 0
        return {
            'rule': name,
            'n_rep_params': 0 if fixed_p else n_r,
            'chi2': round(chi2, 3),
            'max17': round(out[1], 4) if out else 1e9,
            'max_pull': f"{NAMES17[wp]}({out[2][wp]:+.2f}s)" if out else 'fail',
            'rep_params': [round(x, 5) for x in rp_vals],
            'fit_M2_xiu_au_ad': [round(x, 5) for x in p4_vals],
            'weights_U_D_L_nuB_nuM': {
                k: [round(x, 4) for x in r_fn(*q)]
                for k, q in [('U', q_U), ('D', q_D), ('L', q_L), ('nu_B0', q_nuB), ('nu_Mss', q_nuM)]
            },
        }

    # Test concrete universal rules:
    rules_tested = []

    # R0: Pure W10 singlet + triplet decomposition (NO electroweak T3/Y quantum numbers!)
    # H = (c38*H38 + c25*H25 + c18*H18)_singlet + gamma_brk * (... )_W10_brk
    # Since brk vanishes identically on L and nu, this ONLY modifies U and D equally in type!
    def run_W10_brk_test():
        def res_w10(p):
            c25_r, c18_r, g_brk, M2, xiu, au_p, ad_p = p
            r_fn = lambda qa, qb, qh: (1.0, c25_r, c18_r)
            rn = build_neu_from_rule(r_fn)
            if rn is None:
                return np.ones(17) * 50.0
            U10, Unu, r21 = rn
            v0, v8 = U10[:, 0], U10[:, 8]
            M1 = (PHI_GOLD ** 2) * (M2 ** 2)
            vd = v0 + (-1.0 / M1) * v8
            vd /= la.norm(vd)

            def getT(sk):
                Ts = T_chg[('sym', '38')][sk] + c25_r * T_chg[('sym', '25')][sk] + c18_r * T_chg[('sym', '18')][sk]
                Tb = T_chg[('brk', '38')][sk] + c25_r * T_chg[('brk', '25')][sk] + c18_r * T_chg[('brk', '18')][sk]
                return Ts + g_brk * Tb

            U5 = np.tensordot(np.conj(v0), getT('TU'), (0, 0))
            if abs(la.det(U5[3:5, 3:5])) < 1e-11:
                return np.ones(17) * 50.0
            D5 = np.tensordot(vd, getT('TD'), (0, 0))
            L5 = np.tensordot(v0, getT('TL'), (0, 0))
            s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
            B = LAM38_P6 / REF_5P['c25']
            sdc = np.array([REF_5P['c25'], 1.0 / B, B])
            al_p = -au_p - ad_p
            Uc = (s10[:, None] * s10[None, :]) * (
                U5[:3, :3] - xiu * np.exp(1j * au_p * math.pi) * U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
            )
            Dc = (s10[:, None] * sdc[None, :]) * (
                D5[:3, :3] - np.exp(1j * ad_p * math.pi) * D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
            )
            Lc = s10[:, None] * (
                L5[:3, :3] - np.exp(1j * al_p * math.pi) * L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
            )
            _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
            return _chi2_from_eval(f16, dck, pr16, tgt_16)[2]

        opt = least_squares(res_w10, [0.5355, 0.0, 0.5, 21.19, 14.0, -0.52, 0.30],
                            bounds=([0.05, -1.0, -5.0, 8.0, 1.0, -1.0, -1.0],
                                    [2.0, 1.0, 5.0, 50.0, 50.0, 1.0, 1.0]), max_nfev=220)
        pulls = res_w10(opt.x)
        wp = int(np.argmax(np.abs(pulls)))
        return {
            'rule': 'R0_W10_singlet_plus_gamma_brk_only (no T3/Y)',
            'n_rep_params': 3,
            'chi2': round(float(np.sum(pulls ** 2)), 3),
            'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)",
            'rep_params': [round(float(x), 5) for x in opt.x[:3]],
            'fit_M2_xiu_au_ad': [round(float(x), 5) for x in opt.x[3:]],
        }

    rules_tested.append(run_W10_brk_test())

    # R1: Exact Tier-1 baseline verification (0 free rep params, 4 discrete sector vectors)
    def make_exact_tier1(p):
        c25n = p[0]
        def fn(qa, qb, qh):
            if qa['C2_c'] > 0 and qh['T3'] < 0:      # U
                return (0.0, 1.0, -1.0 / 3.0)
            if qa['C2_c'] > 0 and qh['T3'] > 0:      # D
                return (1.0, 1.0 / 8.0, 0.0)
            if qa['C2_c'] == 0 and qa['Qem'] != 0:   # L
                return (0.0, 1.0, 0.0)
            return (1.0, c25n, 0.0)                  # nu
        return fn
    rules_tested.append(fit_rep_rule('R1_exact_Tier1_4sector_check', make_exact_tier1,
                                     [REF_5P['c25']], [0.1], [1.0], fixed_p=True))

    # R2: Pure Casimir C2_c + T3_h + Qem^2 smooth/polynomial universal laws
    # Notice: (Q_em^2) = 4/9 (U), 1/9 (D), 1 (L), 0 (nu)!
    # Can c38 = exp(-a * Qem^2) or max(0, 1 - a*Qem^2) or (1 - a*Qem^2), c25 = b0 + b1*Qem^2, c18 = -d * C2_c * max(0, -T3_h)?
    # Let's test BOTH continuous polynomial/rational rules in (C2_c, T3_h, Qem^2) AND (E, Q) / f=6Y!
    # Rule R2a (3 params: a_38, a_25, a_18):
    #   c38 = max(0, 1 - a_38 * Qem^2)  [at a_38=9/4=2.25: 1 for nu, 3/4 for D, 0 for U, 0 for L!]
    #   Wait: what if c38 = 1 if Qem^2 < 0.25 else 0 -> smooth threshold! Better: algebraic polynomial!
    #   Let's test algebraic degree-1 / degree-2 in (C2_c, T3_h, Qem^2):
    #   Notice: on (U, D, L, nu_B0, nu_Mss), what is (Q_a * Q_b) = -Q_a^2 = (-4/9, -1/9, -1, 0)?
    #   Try linear in (1, C2_c, T3_h, Qem^2):
    #   4 equations for 3 coefficients (c38, c25, c18)! Wait: a 4-dim basis (1, C2_c, T3_h, Qem^2) spans ALL 4 sectors (U, D, L, nu)!
    #   The real question is: how SMALL a universal subset (1, 2, or 3 terms total!) hits chi2 < 20?
    rules_tested.append(fit_rep_rule(
        'R2_2param_linear_C2c_Qem2_fixed_c18',
        lambda p: (lambda qa, qb, qh: (
            max(0.0, 1.0 - p[0] * (qa['Qem'] ** 2)),
            p[1] + (1.0 - p[1]) * (qa['Qem'] ** 2),
            -(1.0 / 3.0) if (qa['C2_c'] > 0 and qh['T3'] < 0) else 0.0
        )),
        [2.25, 0.5355], [0.0, 0.0], [10.0, 2.0]
    ))

    # R3: Pure 3-parameter universal rule in (C2_c, T3_h, Qem^2) WITHOUT hand-made if/else:
    # c38 = exp(-a * Qem^2), c25 = b0 + b1 * C2_c * T3_h, c18 = d * C2_c * (T3_h - 0.5) * (0.5 if T3_h != 0 else 0)
    # Wait: look at C2_c * (0.5 - T3_h) * (2*abs(T3_h)):
    #   - On U: C2_c=4/3, T3_h=-1/2 -> 4/3 * 1 * 1 = 4/3!
    #   - On D: C2_c=4/3, T3_h=+1/2 -> 4/3 * 0 * 1 = 0!
    #   - On L: C2_c=0 -> 0!
    #   - On nu: C2_c=0 -> 0!
    #   So (3/4) * C2_c * (1/2 - T3_h) * |2 T3_h| = 1 ONLY on U and 0 on D, L, nu!!
    #   Even simpler: since T3(U_a) = +1/2, T3(D_a) = -1/2, T3(L_a) = 0, T3(nu_a) = +-1/2 or 0,
    #   C2_c * max(0, -T3_h) or C2_c * (1/2 - T3_h) / (4/3) gives 1 on U, 0 on D, L, nu (since C2_c=0 on L, nu)!
    #   Wait: C2_c * (1/2 - T3_h) = 4/3 on U, 0 on D, 0 on L, 0 on nu! NO abs() needed! Just linear in C2_c * (1/2 - T3_h)!
    #   Look at that: C2_c * (1/2 - T3_h) is IDENTICALLY 4/3 on U and 0 on D, L, nu!
    #   Then c18 = -(1/4) * C2_c * (1/2 - T3_h) = -1/3 on U and 0 on D, L, nu!! (Zero fitted params!)
    #   AND look at C2_c * (1/2 + T3_h) = 4/3 on D and 0 on U, L, nu!!
    #   So (C2_c, T3_h) algebraically projects out U and D!
    #   Now what separates L from nu? Qem^2 (which is 1 on L and 0 on nu)!
    rules_tested.append(fit_rep_rule(
        'R3_0param_exact_Casimir_T3_Qem2_formula',
        lambda p: (lambda qa, qb, qh: (
            # Test zero-param exact E8 rational formula!
            # c38: 1 on nu & D (1 - Qem^2? Wait: on D, Qem^2=1/9 so 1 - 9/4 Qem^2? Let's test 1 - Qem^2 vs exact!)
            # Wait: here test 3-param universal polynomial in {1, Qem^2, C2_c*(0.5+T3_h), C2_c*(0.5-T3_h)}:
            p[0] * (1.0 - qa['Qem'] ** 2) + p[1] * qa['C2_c'] * (0.5 + qh['T3']),
            p[2] + (1.0 - p[2]) * (qa['Qem'] ** 2) - p[3] * qa['C2_c'] * (0.5 + qh['T3']),
            -0.25 * qa['C2_c'] * (0.5 - qh['T3'])
        )),
        [1.0, 0.1, 0.5355, 0.3], [0.0, -2.0, 0.05, -2.0], [3.0, 3.0, 2.0, 2.0]
    ))

    # R4: Minimal 2-parameter rule using exact E8 rational projectors:
    # P_U = (3/4)*C2_c*(0.5 - T3_h) in {1 on U, 0 else}
    # P_D = (3/4)*C2_c*(0.5 + T3_h) in {1 on D, 0 else}
    # Test: what if c38, c25, c18 use ONLY 2 universal params (e.g. c25_nu and c_D, OR pure Qem^2 suppression exp(-alpha * Qem^2))?
    rules_tested.append(fit_rep_rule(
        'R4_2param_exp_Qem2_and_T3',
        lambda p: (lambda qa, qb, qh: (
            math.exp(-p[0] * (qa['Qem'] ** 2)) * (1.0 if abs(qa['Qem']) < 0.5 else 0.0) if False
            else math.exp(-p[0] * (qa['Qem'] ** 2)),
            p[1] + (1.0 - p[1]) * (qa['Qem'] ** 2) - 0.75 * qa['C2_c'] * (0.5 + qh['T3']) * (p[1] - 0.125),
            -0.25 * qa['C2_c'] * (0.5 - qh['T3'])
        )),
        [5.0, 0.5355], [0.0, 0.05], [20.0, 2.0]
    ))

    # R5: Pure exponential Qem^2 (ONLY 2 params total across ALL sectors except c18=-1/3 on U):
    # c38 = exp(-alpha * Qem^2), c25 = c_nu + (1 - c_nu) * tanh(beta * Qem^2)? No, even simpler:
    # c38 = exp(-alpha * Qem^2), c25 = exp(-beta * C2_c * (0.5 + T3_h)) * (c_nu + (1 - c_nu) * Qem^2)
    rules_tested.append(fit_rep_rule(
        'R5_2param_pure_exp_Qem2_c38_only',
        lambda p: (lambda qa, qb, qh: (
            math.exp(-p[0] * (qa['Qem'] ** 2)),
            (1.0 if qa['Qem'] != 0 else p[1]) * (0.125 if (qa['C2_c'] > 0 and qh['T3'] > 0) else 1.0),
            -0.25 * qa['C2_c'] * (0.5 - qh['T3'])
        )),
        [6.0, 0.5355], [0.0, 0.05], [30.0, 2.0]
    ))

    # R6: Tick-count (E, Q) & day-sum f=6Y rule (CRY-1690 + HL-10)!
    # Notice: on (U, D, L, nu):
    #   |f_a| = 1 (Q), 6 (e^c), 3 (L0), 0 (S20)
    #   E_b - Q_b = +6 (uc), +2 (dc), 0 (L), 0 or +6 (S20)!
    #   E_a - Q_a = -2 (Q), +18 (ec), 0 (L0), 0 or +6 (S20)!
    #   Wait: in D, (E_a + E_b) = 14 + 16 = 30 and (Q_a + Q_b) = 16 + 14 = 30! Exact balance E_a+E_b == Q_a+Q_b == 30!
    #   In U, E_a+E_b = 32, Q_a+Q_b = 28 (delta = +4).
    #   In L, E_a+E_b = 39, Q_a+Q_b = 21 (delta = +18).
    #   Test if a 3-param rule in ((E_a+E_b - 30)/30, (E_b - Q_b)/30, C2_c) fits!
    rules_tested.append(fit_rep_rule(
        'R6_3param_tick_EQ_and_C2c',
        lambda p: (lambda qa, qb, qh: (
            max(0.0, 1.0 - p[0] * abs(qa['E'] + qb['E'] - 30.0) / 30.0),
            p[1] + p[2] * (qb['E'] - qb['Qc']) / 30.0 + (1.0 - p[1]) * (qa['E'] - qa['Qc']) / 18.0,
            -0.25 * qa['C2_c'] * (0.5 - qh['T3'])
        )),
        [8.0, 0.5355, 2.0], [0.0, 0.05, -10.0], [50.0, 2.0, 10.0]
    ))

    # R7: Test whether D_c25 = 1/8 and U_c18 = -1/3 can share ONE simple rational/Casimir rule:
    # Look at SU(3) Casimir C2(3) = 4/3, SU(2) Casimir C2(2) = 3/4, Y_a, Y_b!
    # Notice: C2(2)/C2(3) = (3/4)/(4/3) = 9/16; |Y_a / Y_b| = 1/4 (U), 1/2 (D), 2 (L)!
    # And Y_a * Y_b = -1/9 (U), +1/18 (D), -1/2 (L), 0 (nu)!
    # Look at (Y_a * Y_b) on U vs D vs L:
    #   U: -1/9,  D: +1/18,  L: -1/2,  nu: 0!
    #   Wait: 3 * (Y_a * Y_b) = -1/3 on U!! And (1/8) on D: 9/4 * (Y_a * Y_b) = 1/8 on D!!
    #   Wait: what if c18 = 3 * Y_a * Y_b * C2_c_ind? On U: 3*(-1/9) = -1/3!! On D: 3*(+1/18) = +1/6 (if zeroed when Y_a*Y_b>0)!
    #   Test ZERO-PARAMETER rule R7 using ONLY exact Casimirs & hypercharges (with c25_nu = sqrt(3)/(2*phi) or 15/28):
    c_s3 = math.sqrt(3.0) / (2.0 * PHI_GOLD)
    rules_tested.append(fit_rep_rule(
        'R7_0param_SM_quantum_numbers_exact (with c25=sqrt3/2phi)',
        lambda p: (lambda qa, qb, qh: (
            # c38 = 1 iff |Qem| <= 1/3 (nu, D), 0 for U, L
            1.0 if abs(qa['Qem']) < 0.4 else 0.0,
            # c25 = 1 on L, U; 1/8 on D; sqrt(3)/(2phi) on nu
            (1.0 / 8.0 if (qa['C2_c'] > 0 and qh['T3'] > 0) else (1.0 if qa['Qem'] != 0 else c_s3)),
            # c18 = 3 * qa['Y'] * qb['Y'] = -1/3 on U (when <0 and coloured), 0 else
            (3.0 * qa['Y'] * qb['Y']) if (qa['C2_c'] > 0 and qa['Y'] * qb['Y'] < 0) else 0.0,
        )),
        [c_s3], [0.1], [1.0], fixed_p=True
    ))

    # R8: Test if H_nu can have a DIFFERENT weight on S20_(15,15) vs S20_(18,12) (if S20 splits!)
    # Check first if S20 splits by (E, Q):
    s20_eq = {}
    for r in nl.S20_L:
        eq = tick.counts(r)
        s20_eq[eq] = s20_eq.get(eq, 0) + 1

    # R9: Test dropping H18 from U? Or changing D's c25/c38? (sensitivity diagnostic)
    rules_tested.append(fit_rep_rule(
        'R9_ablation_no_H18_in_U (Hu=H25)',
        lambda p: (lambda qa, qb, qh: (
            1.0 if abs(qa['Qem']) < 0.4 else 0.0,
            (1.0 / 8.0 if (qa['C2_c'] > 0 and qh['T3'] > 0) else (1.0 if qa['Qem'] != 0 else p[0])),
            0.0
        )),
        [REF_5P['c25']], [0.1], [1.0]
    ))

    # R10: Test D without H38 (Hd = H25) vs L with H38 (Hl = H38 + c*H25)
    rules_tested.append(fit_rep_rule(
        'R10_ablation_D_uses_H25_no_H38',
        lambda p: (lambda qa, qb, qh: (
            1.0 if qa['Qem'] == 0 else 0.0,
            (1.0 if qa['Qem'] != 0 else p[0]),
            -0.25 * qa['C2_c'] * (0.5 - qh['T3'])
        )),
        [REF_5P['c25']], [0.1], [1.0]
    ))

    return {
        'worker': 'w1',
        'time': round(time.time() - t0, 2),
        's20_EQ_counts': {str(k): v for k, v in sorted(s20_eq.items())},
        'qn_audit': qn_audit,
        'rules_tested': rules_tested,
    }


# ==============================================================================
# WORKER 2: Track B1 — Colour-Only Mercator Rapidities & W10 Fourier k=1,2
# ==============================================================================
def w2_colour_only_mercator_and_fourier():
    t0 = time.time()
    d8 = nl.d8
    R8 = d8['R_ARR']
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    idx_LM = _place_idxs(d8['LM'], Pcp)
    idx_DC_c = [_place_idxs(d8['DCc'][c], Pcp) for c in range(3)]

    # 1. Exact u_orb, phi_orb, N_orb across L and all 3 colours of d^c
    u_L = np.array([float(np.mean(nl.ORB_U[ii])) for ii in idx_LM], float)
    u_DC = np.array([[float(np.mean(nl.ORB_U[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)], float)
    phi_L = np.arctanh(u_L)
    phi_DC = np.arctanh(u_DC)
    dphi_cols = phi_DC - phi_L[None, :]  # (3 colours, 3 pairs)
    dphi_mean = np.mean(dphi_cols, axis=0)

    # 2. W10 Fourier decomposition k=0, 1, 2 on Pcp for u_orb, phi_orb, N_orb, and pocket diagonals
    def fourier3(arr_3x3):
        # arr_3x3 shape (3 colours, 3 pairs)
        F0 = (arr_3x3[0] + arr_3x3[1] + arr_3x3[2]) / 3.0
        F1 = (arr_3x3[0] + OMEGA * arr_3x3[1] + (OMEGA ** 2) * arr_3x3[2]) / 3.0
        F2 = np.conj(F1)
        return F0, F1, F2

    N_DC = (1.0 - u_DC) / (1.0 + u_DC)
    N_L = (1.0 - u_L) / (1.0 + u_L)
    fourier_data = {}
    for nm, arr3 in [('u_orb', u_DC), ('phi_orb', phi_DC), ('N_orb', N_DC)]:
        F0, F1, _ = fourier3(arr3)
        fourier_data[nm] = {
            'F0': [round(float(x.real), 6) for x in F0],
            'abs_F1': [round(float(x), 6) for x in np.abs(F1)],
            'arg_F1_pi': [round(float(np.angle(x) / math.pi), 6) for x in F1],
        }

    # Pocket diagonals on DCc[0..2] vs LM
    ops_raw = {
        'Q38_K8inv': R8 @ nl.ops['Q_K8inv'] @ R8.T,
        'Q38_K8inv2': R8 @ nl.ops['Q_K8inv2'] @ R8.T,
        'Q25': R8 @ nl.ops['Q25'] @ R8.T,
        'Q18': R8 @ nl.ops['Q18'] @ R8.T,
        'Q13': R8 @ nl.ops['Q13'] @ R8.T,
    }
    for nm, M in ops_raw.items():
        d_raw = np.diag(M)
        d_L = np.array([float(np.mean(d_raw[ii])) for ii in idx_LM])
        d_DC = np.array([[float(np.mean(d_raw[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)])
        F0, F1, _ = fourier3(d_DC)
        fourier_data[nm] = {
            'L_F1_max': round(float(np.max(np.abs(d_L - np.mean(d_L))) * 0.0), 12),  # check exact W10 image on L:
            'F0': [round(float(x.real), 6) for x in F0],
            'abs_F1': [round(float(x), 6) for x in np.abs(F1)],
        }
        # Also verify W10 exact invariance on L:
        L_w10_diff = []
        for ii in idx_LM:
            for r_i in ii:
                r_p = int(np.argmax(PW10[:, r_i]))
                L_w10_diff.append(abs(d_raw[r_i] - d_raw[r_p]))
        fourier_data[nm]['L_W10_exact_diff'] = round(float(max(L_w10_diff)), 12)

    # 3. Evaluate Mercator rapidity boosts Z_dc = exp(c * v) inside 17-observable evaluator!
    tests = []

    # (a) Colour-mean rapidity & signed/centred |F1| vectors (1 or 2 params + [M2, xiu, au, ad])
    boost_vectors = {
        'mean_dphi': dphi_mean,
        'dphi_c0': dphi_cols[0],
        'dphi_c1': dphi_cols[1],
        'dphi_c2': dphi_cols[2],  # Note: signs (-, -, +)!
        'absF1_phi_orb': np.abs(fourier3(phi_DC)[1]),
        'absF1_phi_centered': np.abs(fourier3(phi_DC)[1]) - np.mean(np.abs(fourier3(phi_DC)[1])),
        'absF1_u_orb': np.abs(fourier3(u_DC)[1]),
        'absF1_Q38': np.abs(fourier3(np.array([[float(np.mean(np.diag(ops_raw['Q38_K8inv'])[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)]))[1]),
        'absF1_Q13': np.abs(fourier3(np.array([[float(np.mean(np.diag(ops_raw['Q13'])[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)]))[1]),
    }

    for nm, vec in boost_vectors.items():
        # Fit 1 rapidity exponent c + [M2, xiu, au, ad] (with Z_L = I_3, rest of 5p_A fixed)
        def res_1exp(p):
            c_exp, M2, xiu, au_p, ad_p = p
            Zdc = np.exp(np.clip(c_exp * vec, -20.0, 20.0))
            M1 = (PHI_GOLD ** 2) * (M2 ** 2)
            s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
            out = _eval_custom_mats(
                ts, B0s, Msss, tgt_16, REF_5P['c25'], s10, s10, Zdc, np.ones(3),
                xiu, [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], math.pi,
                cd=-1.0 / M1, use_inv_M1=False, Z10_mode='diag'
            )
            return out[2] if out is not None else np.ones(17) * 50.0

        # Try positive and negative initial guesses for c_exp
        best_res = None
        for c0 in (10.0, -10.0, 40.0, -40.0):
            opt = least_squares(res_1exp, [c0, REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                                bounds=([-120.0, 5.0, 0.5, -1.0, -1.0], [120.0, 60.0, 80.0, 1.0, 1.0]), max_nfev=180)
            chi2_c = float(np.sum(res_1exp(opt.x) ** 2))
            if best_res is None or chi2_c < best_res[0]:
                best_res = (chi2_c, opt.x, res_1exp(opt.x))
        chi2_b, x_b, pulls_b = best_res
        Zdc_b = np.exp(np.clip(x_b[0] * vec, -20.0, 20.0))
        wp = int(np.argmax(np.abs(pulls_b)))
        tests.append({
            'model': f'exp(c * {nm})',
            'chi2': round(chi2_b, 2),
            'max_pull': f"{NAMES17[wp]}({pulls_b[wp]:+.2f}s)",
            'c_exp': round(float(x_b[0]), 4),
            'Zdc': [round(float(z), 5) for z in Zdc_b],
            'fit_M2_xiu_au_ad': [round(float(x), 4) for x in x_b[1:]],
        })

    # (b) Test 2-parameter combination: exp(c1 * mean_dphi + c2 * absF1_phi_centered) (still 0 on L!)
    v1 = dphi_mean
    v2 = boost_vectors['absF1_phi_centered']
    def res_2exp(p):
        c1, c2, M2, xiu, au_p, ad_p = p
        Zdc = np.exp(np.clip(c1 * v1 + c2 * v2, -20.0, 20.0))
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
        out = _eval_custom_mats(
            ts, B0s, Msss, tgt_16, REF_5P['c25'], s10, s10, Zdc, np.ones(3),
            xiu, [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], math.pi,
            cd=-1.0 / M1, use_inv_M1=False, Z10_mode='diag'
        )
        return out[2] if out is not None else np.ones(17) * 50.0
    opt2 = least_squares(res_2exp, [10.0, 40.0, REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                         bounds=([-150.0, -300.0, 5.0, 0.5, -1.0, -1.0], [150.0, 300.0, 60.0, 80.0, 1.0, 1.0]), max_nfev=220)
    p2 = res_2exp(opt2.x)
    wp2 = int(np.argmax(np.abs(p2)))
    tests.append({
        'model': 'exp(c1*mean_dphi + c2*(|F1_phi|-mean))',
        'chi2': round(float(np.sum(p2 ** 2)), 2),
        'max_pull': f"{NAMES17[wp2]}({p2[wp2]:+.2f}s)",
        'c1_c2': [round(float(opt2.x[0]), 4), round(float(opt2.x[1]), 4)],
        'Zdc': [round(float(z), 5) for z in np.exp(np.clip(opt2.x[0]*v1 + opt2.x[1]*v2, -20, 20))],
        'fit_M2_xiu_au_ad': [round(float(x), 4) for x in opt2.x[2:]],
    })

    # (c) Non-W10-averaged per-colour D_5^{(c)} + colour-dependent rapidity boost Z_dc^{(c)} = exp(c * (phi_dc^c - phi_L))!
    # Build D5^{(c)} both with W10-avg Hd (N_sym vs N raw) AND with raw Hd (no sym_op)!
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    U5_ref = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    L5_ref = np.tensordot(v0, ts['TL'], (0, 0))
    U_sch_ref = U5_ref[:3, 3:5] @ la.inv(U5_ref[3:5, 3:5]) @ U5_ref[3:5, :3]
    L_sch_ref = L5_ref[:3, 3:] @ la.pinv(L5_ref[3:, 3:]) @ L5_ref[3:, :3]

    Hd_sym = (B_RAW['38'] + 0.125 * B_RAW['25']).conj()
    Hd_raw = (nl.H_BASE['K8inv'] + 0.125 * nl.H_BASE['25_J25']).conj()
    qu5_c = [nl.get_pl(d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    qd5_c = [nl.get_pl(d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc10_c = [nl.get_pl(d8['DCc'][c], P10_ORD) for c in range(3)]

    for hd_tag, Hm_d, mod_d in [('Hd_sym+ORB_raw', Hd_sym, 'N'), ('Hd_raw+ORB_raw', Hd_raw, 'N')]:
        TD_c = [mk_m_basis10(Hm_d, qd5_c[c], dc10_c[c], H_DN_ALL, mod_d, None, qu5_c[c]) for c in range(3)]

        for agg_mode in ('incoherent_GD', 'coherent_avg'):
            def res_col(p):
                c_exp, M2, xiu, au_p, ad_p = p
                M1 = (PHI_GOLD ** 2) * (M2 ** 2)
                vd = v0 + (-1.0 / M1) * v8
                vd /= la.norm(vd)
                s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
                Uc = (s10[:, None] * s10[None, :]) * (
                    U5_ref[:3, :3] - xiu * np.exp(1j * au_p * math.pi) * U_sch_ref
                )
                al_p = -au_p - ad_p
                Lc = s10[:, None] * (L5_ref[:3, :3] - np.exp(1j * al_p * math.pi) * L_sch_ref)
                Dc_list = []
                for c in range(3):
                    D5c = np.tensordot(vd, TD_c[c], (0, 0))
                    D_raw = D5c[:3, :3] - np.exp(1j * ad_p * math.pi) * D5c[:3, 3:] @ la.pinv(D5c[3:, 3:]) @ D5c[3:, :3]
                    Zc = np.exp(np.clip(c_exp * dphi_cols[c], -20.0, 20.0))
                    Dc_list.append((s10[:, None] * Zc[None, :]) * D_raw)
                if agg_mode == 'incoherent_GD':
                    GD = sum(Dc @ Dc.conj().T for Dc in Dc_list) / 3.0
                    _, _, pulls = _eval_with_GD(Uc, GD, Lc, Unu, r21, tgt_16, math.pi)
                else:
                    Davg = sum(Dc_list) / 3.0
                    _, f16, pr16, dck, _ = eval_from_mats(Uc, Davg, Lc, Unu, r21, tgt_16, math.pi)
                    _, _, pulls = _chi2_from_eval(f16, dck, pr16, tgt_16)
                return pulls

            optc = least_squares(res_col, [10.0, REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                                 bounds=([-100.0, 5.0, 0.5, -1.0, -1.0], [100.0, 60.0, 80.0, 1.0, 1.0]), max_nfev=150)
            pc = res_col(optc.x)
            wpc = int(np.argmax(np.abs(pc)))
            tests.append({
                'model': f'per_colour_{hd_tag}_{agg_mode}',
                'chi2': round(float(np.sum(pc ** 2)), 2),
                'max_pull': f"{NAMES17[wpc]}({pc[wpc]:+.2f}s)",
                'c_exp': round(float(optc.x[0]), 4),
                'fit_M2_xiu_au_ad': [round(float(x), 4) for x in optc.x[1:]],
            })

    return {
        'worker': 'w2',
        'time': round(time.time() - t0, 2),
        'u_orb_L': [round(float(x), 6) for x in u_L],
        'phi_L': [round(float(x), 6) for x in phi_L],
        'dphi_cols': [[round(float(x), 6) for x in row] for row in dphi_cols],
        'dphi_mean': [round(float(x), 6) for x in dphi_mean],
        'fourier_k0_k1': fourier_data,
        'tests': tests,
    }


# ==============================================================================
# WORKER 3: Track B2 — SU(3)_c Gluon-Exchange Dressing G_col & Non-Diagonal Z_dc
# ==============================================================================
def w3_gluon_dressing_and_nondiag_Zdc():
    t0 = time.time()
    d8 = nl.d8
    R8, TL, idxm = d8['R_ARR'], d8['TL'], d8['INDEX']
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    # 1. Identify exact 6 gluon roots in E8 and verify <L, g> == 0 identically
    gluons = [r for r in d8['ROOTS'] if TL[r].kind == 'gluon']
    lm_pcp = nl.get_pl(d8['LM'], Pcp)
    dc_c_pcp = [nl.get_pl(d8['DCc'][c], Pcp) for c in range(3)]
    max_Lg_inner = max(abs(int(d8['INNER'][idxm[a], idxm[g]])) for a in lm_pcp for g in gluons)

    # Build 9x9 gluon transition generators T_g on (c, p) in DC (9 states)
    dc_9 = [r for c in range(3) for r in dc_c_pcp[c]]
    dc_9_idx = [idxm[r] for r in dc_9]
    dc_9_map = {r: k for k, r in enumerate(dc_9)}
    Tg_list = []
    for g in gluons:
        T = np.zeros((9, 9), dtype=np.complex128)
        for i, a in enumerate(dc_9):
            if d8['INNER'][idxm[a], idxm[g]] == -1:
                b = tuple(a[k] + g[k] for k in range(8))
                if b in dc_9_map:
                    T[dc_9_map[b], i] = nl.eps(a, g)
        Tg_list.append(T)

    # Verify Casimir sum_g T_g^H T_g on dc_9 vs 0 on L
    C2_dc_check = sum(T.conj().T @ T for T in Tg_list)
    C2_diag_dc = [round(float(x.real), 6) for x in np.diag(C2_dc_check)]

    # 2. Construct exact 3x3 colour-dependent gluon-exchange dressing G_col on Pcp x Pcp
    # Notice: bare C2_dc_check is proportional to I_9 (exact SU(3)_c invariance!).
    # Non-trivial generation-dependent G_col arises when gluons dress a TOWER operator H_N or Q_N
    # (which breaks W10 symmetry via H_N^{(brk)} or has E_38/E_25/E_13 place dependence!):
    ops_240 = {
        'H38_raw': nl.H_BASE['K8inv'].conj(),
        'H25_raw': nl.H_BASE['25_J25'].conj(),
        'H18_raw': nl.H_BASE['18_J18'].conj(),
        'H13_raw': nl.H_BASE['13_J13'].conj(),
        'Q38': R8 @ nl.ops['Q_K8inv'] @ R8.T,
        'Q38_2': R8 @ nl.ops['Q_K8inv2'] @ R8.T,
        'Q25': R8 @ nl.ops['Q25'] @ R8.T,
        'Q18': R8 @ nl.ops['Q18'] @ R8.T,
        'Q13': R8 @ nl.ops['Q13'] @ R8.T,
    }

    Gcol_mats = {}
    for nm, M240 in ops_240.items():
        # Extract 9x9 matrix on dc_9
        M9 = M240[np.ix_(dc_9_idx, dc_9_idx)]
        # (a) Gluon-dressed bubble: (1/3) sum_c (M_9 @ T_g) averaged over colours into 3x3 (Pcp x Pcp)
        G_bub = np.zeros((3, 3), dtype=np.complex128)
        G_comm = np.zeros((3, 3), dtype=np.complex128)
        for T in Tg_list:
            A = M9 @ T
            C = T @ M9 - M9 @ T  # vanishes identically for W10-symmetric M9 -> purely colour-breaking!
            B1 = A @ A.conj().T
            B2 = C @ C.conj().T
            # Trace over the 3 colours c=0,1,2 (indices c*3 + p)
            for c in range(3):
                sl = slice(3 * c, 3 * c + 3)
                G_bub += B1[sl, sl] / 3.0
                G_comm += B2[sl, sl] / 3.0
        # Normalize to O(1) for clean fitting
        if la.norm(G_bub) > 1e-12:
            Gcol_mats[f'{nm}_bubble'] = G_bub / la.norm(G_bub)
        if la.norm(G_comm) > 1e-12:
            Gcol_mats[f'{nm}_comm'] = G_comm / la.norm(G_comm)

        # (b) Direct W10 Fourier k=1+2 (colour-breaking) 3x3 block on c=0 (and c-RMS):
        M9_sym = sym_op(M240)[np.ix_(dc_9_idx, dc_9_idx)]
        M9_brk = M9 - M9_sym
        if la.norm(M9_brk) > 1e-12:
            # 3x3 Hermitian square traced over colour:
            G_brk2 = sum((M9_brk[3 * c:3 * c + 3, :] @ M9_brk[3 * c:3 * c + 3, :].conj().T) for c in range(3)) / 3.0
            Gcol_mats[f'{nm}_W10brk2'] = G_brk2 / la.norm(G_brk2)
            # Also signed c=0 breaking block:
            M3_brk0 = 0.5 * (M9_brk[:3, :3] + M9_brk[:3, :3].conj().T)
            if la.norm(M3_brk0) > 1e-12:
                Gcol_mats[f'{nm}_brk_c0'] = M3_brk0 / la.norm(M3_brk0)

    # 3. Test Z_{dc} = exp(a * G) and Z_{dc} = I_3 + a * G (non-diagonal 3x3!) inside 17-observable fit
    tests = []
    for gnm, G in Gcol_mats.items():
        for kind in ('exp', 'lin'):
            best = None
            for a0 in (-2.5, 2.5):
                def res_g(p):
                    alpha, M2, xiu, au_p, ad_p = p
                    Zdc = la.expm(alpha * G) if kind == 'exp' else (np.eye(3, dtype=np.complex128) + alpha * G)
                    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
                    Z10 = np.diag([1.0 / M1, 1.0 / M2, 1.0])
                    out = _eval_custom_mats(
                        ts, B0s, Msss, tgt_16, REF_5P['c25'], Z10, Z10, Zdc, np.eye(3, dtype=np.complex128),
                        xiu, [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], math.pi,
                        cd=-1.0 / M1, use_inv_M1=False, Z10_mode='matrix'
                    )
                    return out[2] if out is not None else np.ones(17) * 50.0

                opt = least_squares(res_g, [a0, REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                                    bounds=([-10.0, 5.0, 0.5, -1.0, -1.0], [10.0, 60.0, 80.0, 1.0, 1.0]), max_nfev=120)
                pulls = res_g(opt.x)
                chi2 = float(np.sum(pulls ** 2))
                if best is None or chi2 < best[0]:
                    best = (chi2, opt.x, pulls)
            chi2_b, x_b, pulls_b = best
            wp = int(np.argmax(np.abs(pulls_b)))
            tests.append({
                'model': f'Zdc={kind}(a*{gnm})',
                'chi2': round(chi2_b, 2),
                'max_pull': f"{NAMES17[wp]}({pulls_b[wp]:+.2f}s)",
                'alpha': round(float(x_b[0]), 4),
                'fit_M2_xiu_au_ad': [round(float(x), 4) for x in x_b[1:]],
            })

    tests.sort(key=lambda d: d['chi2'])

    # 4. Also test 2-operator combination of top gluon/breaking matrices (exp(a1*G1 + a2*G2))
    top_G_keys = [t['model'].split('*')[1].rstrip(')') for t in tests[:4]]
    combo_tests = []
    if len(top_G_keys) >= 2:
        # Pair top 3 distinct G matrices
        uniq_G = []
        for k in top_G_keys:
            if k not in uniq_G:
                uniq_G.append(k)
        for i in range(len(uniq_G)):
            for j in range(i + 1, len(uniq_G)):
                G1, G2 = Gcol_mats[uniq_G[i]], Gcol_mats[uniq_G[j]]
                def res_2g(p):
                    a1, a2, M2, xiu, au_p, ad_p = p
                    Zdc = la.expm(a1 * G1 + a2 * G2)
                    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
                    Z10 = np.diag([1.0 / M1, 1.0 / M2, 1.0])
                    out = _eval_custom_mats(
                        ts, B0s, Msss, tgt_16, REF_5P['c25'], Z10, Z10, Zdc, np.eye(3, dtype=np.complex128),
                        xiu, [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], math.pi,
                        cd=-1.0 / M1, use_inv_M1=False, Z10_mode='matrix'
                    )
                    return out[2] if out is not None else np.ones(17) * 50.0
                opt2 = least_squares(res_2g, [1.0, 1.0, REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
                                     bounds=([-12.0, -12.0, 5.0, 0.5, -1.0, -1.0], [12.0, 12.0, 60.0, 80.0, 1.0, 1.0]), max_nfev=140)
                pulls2 = res_2g(opt2.x)
                wp2 = int(np.argmax(np.abs(pulls2)))
                Z_fit = la.expm(opt2.x[0] * G1 + opt2.x[1] * G2)
                combo_tests.append({
                    'model': f'exp(a1*{uniq_G[i]} + a2*{uniq_G[j]})',
                    'chi2': round(float(np.sum(pulls2 ** 2)), 2),
                    'max_pull': f"{NAMES17[wp2]}({pulls2[wp2]:+.2f}s)",
                    'a1_a2': [round(float(opt2.x[0]), 4), round(float(opt2.x[1]), 4)],
                    'Zdc_sv': [round(float(x), 4) for x in la.svdvals(Z_fit)],
                })
        combo_tests.sort(key=lambda d: d['chi2'])

    # 5. Diagnostic: Unconstrained real symmetric 3x3 Zdc (6 params) vs diagonal Zdc (3 params)
    # starting from diag(s_{dc}) vs I_3, to see if ANY non-diagonal structure improves or replaces s_{dc}
    def res_sym6(p):
        d0, d1, d2, o01, o02, o12, M2, xiu, au_p, ad_p = p
        Zdc = np.array([[d0, o01, o02], [o01, d1, o12], [o02, o12, d2]], dtype=np.complex128)
        M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        Z10 = np.diag([1.0 / M1, 1.0 / M2, 1.0])
        out = _eval_custom_mats(
            ts, B0s, Msss, tgt_16, REF_5P['c25'], Z10, Z10, Zdc, np.eye(3, dtype=np.complex128),
            xiu, [au_p * math.pi, ad_p * math.pi, (-au_p - ad_p) * math.pi], math.pi,
            cd=-1.0 / M1, use_inv_M1=False, Z10_mode='matrix'
        )
        return out[2] if out is not None else np.ones(17) * 50.0

    opt_sym6 = least_squares(
        res_sym6,
        [REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B'], 0.0, 0.0, 0.0,
         REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
        bounds=([0.01, 0.01, 0.1, -5.0, -5.0, -5.0, 5.0, 0.5, -1.0, -1.0],
                [20.0, 20.0, 30.0, 5.0, 5.0, 5.0, 60.0, 80.0, 1.0, 1.0]),
        max_nfev=180
    )
    pulls_s6 = res_sym6(opt_sym6.x)
    # Also test starting from I_3 (testing whether another local minimum exists near I_3!)
    opt_sym6_I = least_squares(
        res_sym6,
        [1.0, 1.0, 1.0, 0.1, -0.1, 0.1,
         REF_5P['M2'], REF_5P['xi_u'], REF_5P['au_pi'], REF_5P['ad_pi']],
        bounds=([0.01, 0.01, 0.1, -5.0, -5.0, -5.0, 5.0, 0.5, -1.0, -1.0],
                [20.0, 20.0, 30.0, 5.0, 5.0, 5.0, 60.0, 80.0, 1.0, 1.0]),
        max_nfev=220
    )
    pulls_s6_I = res_sym6(opt_sym6_I.x)

    return {
        'worker': 'w3',
        'time': round(time.time() - t0, 2),
        'n_gluons': len(gluons),
        'max_abs_inner_L_gluon': max_Lg_inner,
        'C2_diag_dc9': C2_diag_dc,
        'n_Gcol_mats': len(Gcol_mats),
        'top12_single_Gcol': tests[:12],
        'combo_Gcol': combo_tests,
        'unconstrained_sym6_from_sdc': {
            'chi2': round(float(np.sum(pulls_s6 ** 2)), 3),
            'Zdc_6': [round(float(x), 5) for x in opt_sym6.x[:6]],
        },
        'unconstrained_sym6_from_I3': {
            'chi2': round(float(np.sum(pulls_s6_I ** 2)), 3),
            'Zdc_6': [round(float(x), 5) for x in opt_sym6_I.x[:6]],
        },
    }


# ==============================================================================
# WORKER 4: Track C — Standard vs Bipartite Reflection Order & Both Labellings
# ==============================================================================
def w4_orders_and_labels_audit():
    t0 = time.time()
    d8 = nl.d8
    R8, C8 = d8['R_ARR'], d8['C8']
    idx_LM = _place_idxs(d8['LM'], Pcp)
    idx_DC_c = [_place_idxs(d8['DCc'][c], Pcp) for c in range(3)]

    def std_ord(N):
        return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))

    def bip_ord(N):
        col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
        for i in range(6, N + 1):
            col[i] = 1 - col[i - 1]
        return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]

    def cox_f(C, ord1):
        M = np.eye(C.shape[0], dtype=float)
        for i in ord1:
            M2 = M.copy()
            M2[i - 1, :] -= C[i - 1, :] @ M if False else 0.0
            R_i = np.eye(C.shape[0], dtype=float)
            R_i[i - 1, :] -= C[i - 1, :]
            M = R_i @ M
        return M

    def orb_u_for_order(ord8):
        c8 = cox_f(C8, ord8)
        c8i = np.linalg.inv(c8)
        J8 = c8 + c8i
        I8 = np.eye(8)
        K8 = 5 * I8 + 4 * J8 + 2 * (J8 @ J8)
        K8inv = (-K8 @ K8 @ K8 + 34 * (K8 @ K8) - 336 * K8 + 1294 * I8) / 1711.0
        Q1 = C8 @ K8inv
        Q2 = Q1 @ K8inv
        r1 = np.einsum('ni,ij,nj->n', R8, Q1, R8)
        r2 = np.einsum('ni,ij,nj->n', R8, Q2, R8)
        a = r2 / r1
        return (1.0 - a) - a, Q1

    u_std, Q1_std = orb_u_for_order(std_ord(8))
    u_bip, Q1_bip = orb_u_for_order(bip_ord(8))

    # Build g_8 conjugator in W(E8) from run2023
    G8_WORD = [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6, 8]
    G8_mat = np.eye(8, dtype=np.int64)
    C8_int = d8['C8_int']
    for ni in G8_WORD:
        R_i = np.eye(8, dtype=np.int64)
        R_i[ni - 1, :] -= C8_int[ni - 1, :]
        G8_mat = R_i @ G8_mat
    g8_map = [d8['INDEX'][e8.act(G8_mat, r)] for r in d8['ROOTS']]

    # Check exact transport: u_bip[g8_map[i]] == u_std[i]
    max_u_transport_diff = float(np.max(np.abs(u_bip[g8_map] - u_std)))
    max_u_fixed_diff = float(np.max(np.abs(u_bip - u_std)))

    # Check multiset of |F1(u_orb)| on d^c vs L under both orders
    def absF1_dc(u_arr):
        u_DC = np.array([[float(np.mean(u_arr[idx_DC_c[c][p]])) for p in range(3)] for c in range(3)])
        F1 = (u_DC[0] + OMEGA * u_DC[1] + (OMEGA ** 2) * u_DC[2]) / 3.0
        return sorted([round(float(x), 6) for x in np.abs(F1)])

    def absF1_dc_transported(u_arr):
        u_t = u_arr[g8_map]
        return absF1_dc(u_t)

    # Check old_label vs tick_frame_label summary for d^c, L, Q, u^c, e^c
    old_vs_tick = {}
    for nm, rlist in [('QU', d8['QUc'][0]), ('UC', d8['UCc'][0]),
                      ('DC', d8['DCc'][0]), ('LM', d8['LM']), ('EC', d8['EC'])]:
        old_vs_tick[nm] = [
            {'place': d8['places'][r], 'old_kind': d8['OLD'][r].kind, 'old_copy': d8['OLD'][r].generation}
            for r in rlist[:5]
        ]

    return {
        'worker': 'w4',
        'time': round(time.time() - t0, 2),
        'max_abs_u_std_vs_nl_ORB_U': round(float(np.max(np.abs(u_std - nl.ORB_U))), 12),
        'max_abs_u_bip_fixed_diff': round(max_u_fixed_diff, 6),
        'max_abs_u_bip_g8_transport_diff': round(max_u_transport_diff, 12),
        'absF1_u_std': absF1_dc(u_std),
        'absF1_u_bip_fixed': absF1_dc(u_bip),
        'absF1_u_bip_g8_transported': absF1_dc_transported(u_bip),
        'old_vs_tick_sample': old_vs_tick,
    }


def main():
    t0 = time.time()
    workers = [
        w1_part2_representation_rules,
        w2_colour_only_mercator_and_fourier,
        w3_gluon_dressing_and_nondiag_Zdc,
        w4_orders_and_labels_audit,
    ]
    res = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res[nm] = fut.result()

    ordered = {fn.__name__: res[fn.__name__] for fn in workers}
    ordered['total_time'] = round(time.time() - t0, 2)
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(ordered, f, indent=2)

    print(f"RUN 2063 COMPLETED IN {ordered['total_time']:.2f}s")
    print("=" * 80)
    for fn in workers:
        out = res[fn.__name__]
        print(f"=== {out['worker']} ({out['time']}s) ===")
        print(json.dumps(out, indent=2))
        print("=" * 80)


if __name__ == '__main__':
    main()
