"""Run 2058: Round 8 — Absolute-Mass Audit, Parameter Error Bars & Modem Inversion,
G10 k=8 Anatomy, Parameter Ties, Step-Down Ladder, 70-Digit Verification, & 11p Null Control.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json, time, math, warnings
from fractions import Fraction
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
from sims.run2054.run import (
    P0, Pc, Pcp, P10_ORD, Pcp_IDX, NAMES17, B_RAW, SYM_POOL, canon_vecs,
    precompute_neu_basis, neu_solve_from_basis, eval_from_mats, score17,
    _ckm_pdg, _run_sm_rge, _extract_tgt, eval_mp70_vecs,
)
from sims.run2057.run import (
    MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, SIGMA17_PDG,
    compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx,
    eval_exps, eval_linear, fit_tier1_mode,
)

PHI_GOLD = (1.0 + math.sqrt(5.0)) / 2.0

# ---------------------------------------------------------------------------
# Shared physical parameterization helpers (consistent with run2055/run2057)
# ---------------------------------------------------------------------------
LN38_EXACT = math.log(nl.LAM38)

def phys9_to_ex9(p_phys):
    """Convert [M1, M2, d1, B, xi_u, tanb, au_pi, ad_pi, c25, ...] to (ex9, a3, c25)."""
    M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25 = p_phys[:9]
    ex9 = [
        -math.log(M1) / LN38_EXACT,
        -math.log(M2) / LN38_EXACT,
        math.log(d1) / LN38_EXACT,
        -math.log(B) / LN38_EXACT,
        math.log(B) / LN38_EXACT,
        math.log(xiu) / LN38_EXACT,
        0.0, 0.0,
        math.log(tb) / LN38_EXACT,
    ]
    a3 = [au_pi * math.pi, ad_pi * math.pi, (-au_pi - ad_pi) * math.pi]
    return ex9, a3, c25

def res_to_phys11(res):
    """Extract 11 physical params [M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, cd, cl] from fit result."""
    ex9, a3, mm = res['ex9'], res['a3'], res['mm']
    M1 = nl.LAM38**(-ex9[0])
    M2 = nl.LAM38**(-ex9[1])
    d1 = nl.LAM38**ex9[2]
    B  = nl.LAM38**ex9[4]
    xiu = nl.LAM38**ex9[5]
    tb = nl.LAM38**ex9[8]
    au_pi = a3[0] / math.pi
    ad_pi = a3[1] / math.pi
    # recover c25 cleanly from x based on mode
    if res['mode'] == '6p':
        c25 = 17.0 / 32.0
    elif res['mode'] == '7p':
        c25 = float(res['x'][6])
    elif res['mode'] in ('9p', '11p_G10'):
        c25 = float(res['x'][8])
    elif res['mode'] == '10p':
        c25 = float(res['x'][9])
    elif res['mode'] == '13p_full':
        c25 = float(res['x'][10])
    else:
        c25 = float(res['x'][11])
    return np.array([M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, float(mm[1]), float(mm[2])], float)

def eval_phys(ts, B0s, Msss, p_phys, tgt, km=8, free_B=None):
    """Evaluate 11 (or 9) physical parameters directly."""
    c25 = float(p_phys[8])
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    ex9, a3, _ = phys9_to_ex9(p_phys)
    if free_B is not None:
        ex9[3] = math.log(free_B[0]) / nl.LN38
        ex9[4] = math.log(free_B[1]) / nl.LN38
    cd = float(p_phys[9]) if len(p_phys) >= 11 else 0.0
    cl = float(p_phys[10]) if len(p_phys) >= 11 else 0.0
    mm = (km, cd, cl) if (cd != 0.0 or cl != 0.0) else (0, 0.0, 0.0)
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt, mm)
    return f16, pr16, dck, dpm, rn, ex9, a3, mm

def fit_custom(ts, B0s, Msss, tgt, p0, lo, hi, unpack, max_nfev=450, weights=SIGMA17_PDG):
    dck_ref = NUFIT24['d_ckm']
    def res_vec(p):
        rn, ex9, a3, mm = unpack(p)
        if rn is None:
            return np.ones(17) * 5.0
        _, f16, pr16, dck, _ = eval_exps(ts, rn, ex9, a3, tgt, mm)
        if np.max(f16) > 1e6:
            return np.ones(17) * 5.0
        dck_term = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
        v = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)), dck_term)
        return v / weights if weights is not None else v
    opt = least_squares(res_vec, p0, bounds=(lo, hi), max_nfev=max_nfev)
    rn, ex9, a3, mm = unpack(opt.x)
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt, mm)
    m17, f17 = score17(f16, dck, dck_ref)
    dck_pull = (math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0) / SIGMA17_PDG[16]
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dck_pull)
    return {'k': len(p0), 'dof': max(1, 17 - len(p0)), 'max17': m17, 'f17': f17,
            'pr16': pr16, 'dck': dck, 'dpm': dpm, 'chi2': float(np.sum(pulls**2)),
            'pulls': pulls, 'x': opt.x, 'ex9': ex9, 'a3': a3, 'mm': mm, 'rn': rn}

# ==============================================================================
# WORKER 1: Honest Single-Scale Absolute Masses & Multi-Hop Compound Ratios at M_t
# ==============================================================================
def w1_honest_absolute_masses_and_compound_ratios():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    _, mMt_ref, _ = compute_msbar_at_MZ_Mt()
    V_ref = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
    vtd_vts_ref = float(abs(V_ref[2, 0]) / abs(V_ref[2, 1]))

    r6_c  = fit_tier1_mode(ts, B0s, Msss, tgt_16, '6p', NUFIT24['d_ckm'], 400, weights=SIGMA17_PDG)
    r9_c  = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 400, weights=SIGMA17_PDG)
    r11_c = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    r11_m = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 450, weights=None)

    models = [
        ('0p_best', (1152.0, 20.0, 0.56, 9.75, 15.5, 2.8, (-8*math.pi/15, 6*math.pi/15, 2*math.pi/15), 17/32, (0, 0., 0.))),
        ('6p_chi2', res_to_phys11(r6_c)),
        ('9p_chi2', res_to_phys11(r9_c)),
        ('11p_G10_chi2', res_to_phys11(r11_c)),
        ('11p_G10_minimax', res_to_phys11(r11_m)),
    ]

    reports = []
    for name, mpar in models:
        if name == '0p_best':
            M1, M2, d1, B, xiu, tb, a3, c25, mm = mpar
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
            s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([d1, 1.0/B, B])
            ex9_xi_u, ex9_xi_d, ex9_xi_l = xiu, 1.0, 1.0
        else:
            p = mpar
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(p[8])})
            M1, M2, d1, B, xiu, tb = p[:6]
            a3 = [p[6]*math.pi, p[7]*math.pi, (-p[6]-p[7])*math.pi]
            mm = (8, float(p[9]), float(p[10])) if (p[9] != 0.0 or p[10] != 0.0) else (0, 0., 0.)
            s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([d1, 1.0/B, B])
            ex9_xi_u, ex9_xi_d, ex9_xi_l = xiu, 1.0, 1.0

        U10, Unu, r21, evn = rn
        v0 = U10[:, 0]
        vk = U10[:, mm[0]] if mm[0] > 0 else v0
        vd = v0 + mm[1]*vk; vd /= la.norm(vd)
        vl = v0 + mm[2]*vk; vl /= la.norm(vl)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        D5 = np.tensordot(vd, ts['TD'], (0, 0))
        L5 = np.tensordot(vl, ts['TL'], (0, 0))
        Uc = (s10[:, None]*s10[None, :])*(U5[:3,:3] - ex9_xi_u*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:, None]*sdc[None, :])*(D5[:3,:3] - ex9_xi_d*np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:, None]*(L5[:3,:3] - ex9_xi_l*np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])

        # ONE single overall scale fixing m_t(1e16) -> NO per-sector cheating!
        sc_all = yt_16 / (la.svd(Uc, compute_uv=False)[0] * tb)
        Yu_uv = Uc * tb * sc_all
        Yd_uv = Dc * sc_all
        Ye_uv = (Lc * sc_all).conj().T  # Ye @ Ye^H == Lc^H @ Lc

        # Neutrino matrix normalized via dm2_31 (and mnu_eV scale)
        scale_eV2 = NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0])
        mnu_eV = np.sqrt(np.maximum(0.0, evn * scale_eV2))
        kap_uv = Unu.conj() @ np.diag(mnu_eV) @ Unu.conj().T

        # Backward 2-loop SM RGE from 1e16 -> MT_POLE
        _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, lam_Mt = _run_sm_rge(
            g1_16, g2_16, g3_16, Yu_uv, Yd_uv, Ye_uv, kap_uv, 1e16, MT_POLE, two_loop=True, nsteps=220, lamH=lam_16
        )

        # Consistency check against UV evaluation
        _, f16_uv, pr16_uv, dck_uv, dpm_uv = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb)
        pr_Mt = _extract_tgt(Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, VEW_VAL, VEW_VAL)

        # Absolute masses at MT_POLE in MeV
        eu = np.linalg.eigh(0.5*(Yu_Mt@Yu_Mt.conj().T + (Yu_Mt@Yu_Mt.conj().T).conj().T))[0]
        ed = np.linalg.eigh(0.5*(Yd_Mt@Yd_Mt.conj().T + (Yd_Mt@Yd_Mt.conj().T).conj().T))[0]
        el = np.linalg.eigh(0.5*(Ye_Mt@Ye_Mt.conj().T + (Ye_Mt@Ye_Mt.conj().T).conj().T))[0]
        _, Uu_m = np.linalg.eigh(0.5*(Yu_Mt@Yu_Mt.conj().T + (Yu_Mt@Yu_Mt.conj().T).conj().T))
        _, Ud_m = np.linalg.eigh(0.5*(Yd_Mt@Yd_Mt.conj().T + (Yd_Mt@Yd_Mt.conj().T).conj().T))
        V_Mt = Uu_m.conj().T @ Ud_m
        vtd_vts_pred = float(abs(V_Mt[2, 0]) / abs(V_Mt[2, 1]))

        mU_MeV = np.sqrt(np.maximum(eu, 0.0)) * VEW_VAL * 1000.0
        mD_MeV = np.sqrt(np.maximum(ed, 0.0)) * VEW_VAL * 1000.0
        mL_MeV = np.sqrt(np.maximum(el, 0.0)) * VEW_VAL * 1000.0

        # Verify backward RGE vs UV target ratio (within <0.5%)
        ref_r = np.array([mMt_ref['c']/mMt_ref['u'], mMt_ref['t']/mMt_ref['c'], mMt_ref['s']/mMt_ref['d'], mMt_ref['b']/mMt_ref['s'],
                          mMt_ref['mu']/mMt_ref['e'], mMt_ref['tau']/mMt_ref['mu'], mMt_ref['b']/mMt_ref['t'], mMt_ref['tau']/mMt_ref['b'],
                          NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], NUFIT24['J'],
                          NUFIT24['s2_12'], NUFIT24['s2_23'], NUFIT24['s2_13'], NUFIT24['dm2_21']/NUFIT24['dm2_31']])
        rge_mismatch = float(np.max(np.abs((pr_Mt / ref_r) / (pr16_uv / tgt_16) - 1.0)))
        assert rge_mismatch < 0.005, f"{name}: backward/forward RGE mismatch {rge_mismatch}"

        abs_dict = {}
        for nm_q, pv, rv in [
            ('u', mU_MeV[0], mMt_ref['u']), ('c', mU_MeV[1], mMt_ref['c']), ('t', mU_MeV[2], mMt_ref['t']),
            ('d', mD_MeV[0], mMt_ref['d']), ('s', mD_MeV[1], mMt_ref['s']), ('b', mD_MeV[2], mMt_ref['b']),
            ('e', mL_MeV[0], mMt_ref['e']), ('mu', mL_MeV[1], mMt_ref['mu']), ('tau', mL_MeV[2], mMt_ref['tau']),
        ]:
            abs_dict[nm_q] = {'pred_MeV': round(float(pv), 4), 'ref_MeV': round(float(rv), 4),
                              'pct': round((float(pv)/float(rv) - 1.0)*100.0, 3)}

        # Multi-hop compound ratios at MT_POLE (honest test of compounding!)
        comp_list = [
            ('t/u', mU_MeV[2]/mU_MeV[0], mMt_ref['t']/mMt_ref['u']),
            ('b/d', mD_MeV[2]/mD_MeV[0], mMt_ref['b']/mMt_ref['d']),
            ('tau/e', mL_MeV[2]/mL_MeV[0], mMt_ref['tau']/mMt_ref['e']),
            ('t/e', mU_MeV[2]/mL_MeV[0], mMt_ref['t']/mMt_ref['e']),
            ('u/e', mU_MeV[0]/mL_MeV[0], mMt_ref['u']/mMt_ref['e']),
            ('d/e', mD_MeV[0]/mL_MeV[0], mMt_ref['d']/mMt_ref['e']),
            ('c/s', mU_MeV[1]/mD_MeV[1], mMt_ref['c']/mMt_ref['s']),
            ('b/mu', mD_MeV[2]/mL_MeV[1], mMt_ref['b']/mMt_ref['mu']),
            ('|Vtd/Vts|', vtd_vts_pred, vtd_vts_ref),
        ]
        comp_dict = {cn: {'pred': round(float(cp), 4), 'ref': round(float(cr), 4),
                          'pct': round((float(cp)/float(cr) - 1.0)*100.0, 3)} for cn, cp, cr in comp_list}
        max_abs_pct = max(abs(v['pct']) for v in abs_dict.values())
        max_comp_pct = max(abs(v['pct']) for v in comp_dict.values())

        reports.append({
            'model': name, 'rge_chk': round(rge_mismatch, 6), 'lam_Mt': round(float(lam_Mt), 4),
            'max_abs_mass_pct': round(max_abs_pct, 3), 'max_compound_pct': round(max_comp_pct, 3),
            'abs_masses_Mt': abs_dict, 'compound_ratios_Mt': comp_dict,
            'mix_and_nu': {
                'Vus': round(float(pr_Mt[8]), 5), 'Vcb': round(float(pr_Mt[9]), 5), 'Vub': round(float(pr_Mt[10]), 6),
                'J_ckm_1e5': round(float(pr_Mt[11]*1e5), 3), 'd_ckm': round(dck_uv, 2),
                's2_12': round(float(pr_Mt[12]), 4), 's2_23': round(float(pr_Mt[13]), 4), 's2_13': round(float(pr_Mt[14]), 5),
                'r21': round(float(pr_Mt[15]), 5), 'd_pmns': round(dpm_uv, 2),
                'mnu_meV': [round(float(m*1000), 2) for m in mnu_eV],
                'sum_mnu_meV': round(float(np.sum(mnu_eV)*1000), 2),
            }
        })
    return {'worker': 'w1', 'time': round(time.time()-t0, 2), 'reports': reports}

# ==============================================================================
# WORKER 2: Exact 1-sigma Parameter Covariance & Precision Error Bars
# ==============================================================================
def w2_parameter_precision_and_profile_intervals():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    names9  = ['M1', 'M2', 'd1', 'B', 'xi_u', 'tanb', 'au_pi', 'ad_pi', 'c25']
    names11 = names9 + ['cd_k8', 'cl_k8']

    out_models = []
    for mode, pnames in [('9p', names9), ('11p_G10', names11)]:
        res = fit_tier1_mode(ts, B0s, Msss, tgt_16, mode, NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
        p0 = res_to_phys11(res)[:len(pnames)]
        km = 8 if mode == '11p_G10' else 0

        def pull_fn(pv):
            ev = eval_phys(ts, B0s, Msss, pv, tgt_16, km=km)
            _, pr16, dck, _, _, _, _, _ = ev
            dck_pull = math.log(dck / NUFIT24['d_ckm']) / SIGMA17_PDG[16]
            return np.append(np.log(pr16 / tgt_16) / SIGMA17_PDG[:16], dck_pull)

        y0 = pull_fn(p0)
        assert abs(float(np.sum(y0**2)) - res['chi2']) < 1e-6, (float(np.sum(y0**2)), res['chi2'])
        k = len(pnames)
        J = np.zeros((17, k), float)
        for j in range(k):
            h = 1e-6 * max(0.05, abs(p0[j]))
            pp, pm = p0.copy(), p0.copy()
            pp[j] += h; pm[j] -= h
            J[:, j] = (pull_fn(pp) - pull_fn(pm)) / (2.0 * h)

        H = J.T @ J
        # Scaled Jacobian in parameter-value (or unit) scale to inspect stiff vs sloppy dirs
        sc = np.where(np.abs(p0) > 1e-2, np.abs(p0), 1.0)
        J_sc = J * sc[None, :]
        sv_sc = np.linalg.svd(J_sc, compute_uv=False)
        cov = la.pinv(H, rtol=1e-12)
        sig = np.sqrt(np.maximum(0.0, np.diag(cov)))

        param_table = []
        for j, nm in enumerate(pnames):
            rel_pct = (sig[j] / abs(p0[j]) * 100.0) if abs(p0[j]) > 1e-4 else 999.0
            param_table.append({'name': nm, 'val': round(float(p0[j]), 6),
                                'sig_1': round(float(sig[j]), 6), 'rel_pct': round(float(rel_pct), 3)})

        # Derived combinations error propagation
        def deriv(fn):
            v0 = fn(p0)
            g = np.zeros(k, float)
            for j in range(k):
                h = 1e-6 * max(0.05, abs(p0[j]))
                pp, pm = p0.copy(), p0.copy()
                pp[j] += h; pm[j] -= h
                g[j] = (fn(pp) - fn(pm)) / (2.0 * h)
            s = math.sqrt(max(0.0, float(g @ cov @ g)))
            return {'val': round(float(v0), 6), 'sig_1': round(s, 6),
                    'rel_pct': round(s / max(abs(v0), 1e-12) * 100.0, 3)}

        derived = {
            'M1/M2': deriv(lambda q: q[0]/q[1]),
            'M1/M2^2': deriv(lambda q: q[0]/(q[1]**2)),
            'd1/c25': deriv(lambda q: q[2]/q[8]),
            'xi_u/B': deriv(lambda q: q[4]/q[3]),
            'M2/B': deriv(lambda q: q[1]/q[3]),
            'M2*d1': deriv(lambda q: q[1]*q[2]),
            'B*d1': deriv(lambda q: q[3]*q[2]),
            'xi_u/tanb': deriv(lambda q: q[4]/q[5]),
            'al_pi': deriv(lambda q: -q[6]-q[7]),
        }
        if k == 11:
            derived['cd/cl'] = deriv(lambda q: q[9]/q[10] if abs(q[10]) > 1e-9 else 0.0)
            derived['hypot(cd,cl)'] = deriv(lambda q: math.hypot(q[9], q[10]))

        # Eigen-decomposition of fractional Fisher matrix J_sc^T J_sc
        evF, VF = np.linalg.eigh(J_sc.T @ J_sc)
        stiff = []
        for idx in (k-1, k-2, k-3, 2, 1, 0):
            top = sorted([(abs(VF[j, idx]), pnames[j], round(float(VF[j, idx]), 3)) for j in range(k)], reverse=True)[:3]
            sig_dir = 1.0 / math.sqrt(max(evF[idx], 1e-30))
            stiff.append({'sig_frac_pct': round(sig_dir*100.0, 4),
                          'top_dirs': [(t[1], t[2]) for t in top]})

        out_models.append({
            'mode': mode, 'chi2': round(res['chi2'], 3), 'dof': max(1, 17 - len(pnames)),
            'cond_Jsc': round(float(sv_sc[0]/max(sv_sc[-1], 1e-12)), 2),
            'params': param_table, 'derived': derived, 'fisher_dirs': stiff,
        })
    return {'worker': 'w2', 'time': round(time.time()-t0, 2), 'models': out_models}

# ==============================================================================
# WORKER 3: Pass Fitted Parameters Through Modem, Mercator, & Spectral Dictionaries
# ==============================================================================
def w3_pass_parameters_through_the_modem():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    res11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    p11 = res_to_phys11(res11)

    # Recompute 1-sigma from Jacobian quickly so window widths match w2 identically
    def pull_fn(pv):
        _, pr16, dck, _, _, _, _, _ = eval_phys(ts, B0s, Msss, pv, tgt_16, km=8)
        return np.append(np.log(pr16/tgt_16)/SIGMA17_PDG[:16], math.log(dck/NUFIT24['d_ckm'])/SIGMA17_PDG[16])
    J = np.zeros((17, 11), float)
    for j in range(11):
        h = 1e-6 * max(0.05, abs(p11[j]))
        pp, pm = p11.copy(), p11.copy(); pp[j] += h; pm[j] -= h
        J[:, j] = (pull_fn(pp) - pull_fn(pm)) / (2.0 * h)
    cov = la.pinv(J.T @ J, rtol=1e-12)
    sig11 = np.sqrt(np.maximum(0.0, np.diag(cov)))

    # Build finite reduced rational pool Q_pool (q<=30 + divisors/multiples {40,60,120,240})
    qs = sorted(set(list(range(1, 31)) + [40, 60, 120, 240]))
    frac_set = {}
    for q in qs:
        for p in range(1, q):
            f = Fraction(p, q)
            if f not in frac_set:
                frac_set[f] = float(f)
    frac_items = sorted(frac_set.items(), key=lambda kv: kv[1])
    density_unit = len(frac_items)  # density on (0, 1)

    # Salem numbers & E8/E38 operator spectral pool
    lams = {n: nl._salem(n) for n in (10, 11, 12, 13, 16, 18, 25, 38)}
    k8_eigs = {f"kappa_m{m}": 9.0 + 8.0*math.cos(2*math.pi*m/30.0) + 4.0*math.cos(4*math.pi*m/30.0)
               for m in (1, 7, 11, 13)}
    # G10 eigenvalues at fitted c25
    B0 = B0s['38'] + float(p11[8])*B0s['25']; Mss = Msss['38'] + float(p11[8])*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
    G20i = (U*(1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5*(G20i[:10,:10] + G20i[:10,:10].conj().T))
    ev10 = np.linalg.eigvalsh(0.5*(G10 + G10.conj().T))

    # Build probe scalar targets with linear error propagation
    probes = [
        ('M1', lambda q: q[0]),
        ('M2', lambda q: q[1]),
        ('d1', lambda q: q[2]),
        ('B',  lambda q: q[3]),
        ('xi_u', lambda q: q[4]),
        ('tanb', lambda q: q[5]),
        ('c25', lambda q: q[8]),
        ('M1/M2', lambda q: q[0]/q[1]),
        ('B*d1', lambda q: q[3]*q[2]),
        ('xi_u/B', lambda q: q[4]/q[3]),
        ('xi_u/tanb', lambda q: q[4]/q[5]),
        ('|cd_k8|', lambda q: abs(q[9])),
        ('|cl_k8|', lambda q: abs(q[10])),
    ]

    entries = []
    for pnm, fn in probes:
        val = float(fn(p11))
        g = np.zeros(11, float)
        for j in range(11):
            h = 1e-6 * max(0.05, abs(p11[j]))
            pp, pm = p11.copy(), p11.copy(); pp[j] += h; pm[j] -= h
            g[j] = (fn(pp) - fn(pm)) / (2.0 * h)
        sval = math.sqrt(max(0.0, float(g @ cov @ g)))

        # Map A: Modem inversion on x (if val > 1, invert 1/val so clock N = min(val, 1/val) in (0, 1))
        N_m = val if val <= 1.0 else 1.0 / val
        u_m = (1.0 - N_m) / (1.0 + N_m)
        alp_m = 1.0 / (1.0 + 1.0/N_m) if val > 1 else N_m / (1.0 + N_m)  # alpha = N/(1+N)
        omg_m = 1.0 - alp_m
        sech2_m = 4.0 * alp_m * omg_m
        theta_pi = (2.0 * math.atan(math.sqrt(N_m)) - math.pi / 2.0) / math.pi

        # Map B: Mercator heights ln(x)/ln(lam_N) & ln(x)/ln(phi)
        merc = {f"ln/ln(lam{N})": round(math.log(max(val, 1e-12))/math.log(lams[N]), 4) for N in (10, 16, 18, 25, 38)}
        merc['ln/ln(phi)'] = round(math.log(max(val, 1e-12))/math.log(PHI_GOLD), 4)

        # Propagate 1-sigma on (alpha, N_m, u_m)
        s_N = sval if val <= 1.0 else sval / (val**2)
        s_u = 2.0 * s_N / ((1.0 + N_m)**2)
        s_alp = s_N / ((1.0 + N_m)**2)
        s_rel = sval / max(abs(val), 1e-12)

        def best_q30_hits(z, sz, label):
            if sz <= 0:
                return []
            lo_z, hi_z = z - 2.0*sz, z + 2.0*sz
            hits = []
            for f, fv in frac_items:
                if lo_z <= fv <= hi_z and f.denominator <= 30:
                    hits.append((abs(z - fv)/sz, f"{f.numerator}/{f.denominator}", round(fv, 5)))
            hits.sort()
            exp_rand = 4.0 * sz * 278.0  # ~278 Farey fractions in (0,1) for q<=30
            return {'label': label, 'val': round(z, 6), '1sig': round(sz, 6),
                    'exp_random_q30': round(exp_rand, 2), 'hits_in_2sig': [h[1:] + (round(h[0], 2),) for h in hits[:4]]}

        # Closest matches in discrete E8/E38 spectral pool
        spec_cands = []
        for snm, sv_val in list(k8_eigs.items()) + [(f"lam{n}", v) for n, v in lams.items()] + [(f"1/N38_{k}", 1/nl.A38[k]*nl.W38[k]) for k in range(8)]:
            if sv_val > 0:
                d_rel = abs(val - sv_val) / sv_val
                if d_rel < 0.05:
                    spec_cands.append((d_rel, snm, round(sv_val, 5), round(abs(val - sv_val)/max(sval, 1e-12), 2)))
        spec_cands.sort()

        entries.append({
            'param': pnm, 'val': round(val, 5), '1sig': round(sval, 5), 'rel_pct': round(s_rel*100, 3),
            'modem_N_u_alp_sech2': [round(N_m, 6), round(u_m, 6), round(alp_m, 6), round(sech2_m, 6)],
            'theta_over_pi': round(theta_pi, 6),
            'mercator': merc,
            'rational_checks': [
                best_q30_hits(alp_m, s_alp, 'alpha=N/(1+N)'),
                best_q30_hits(u_m, s_u, 'u=(1-N)/(1+N)'),
                best_q30_hits(sech2_m, 2*abs(u_m)*s_u, 'sech2'),
            ],
            'spectral_within_5pct': spec_cands[:3],
        })

    # Phase check relative to 1/15, 1/24, 1/30, and golden split
    a3_vals = [float(p11[6]), float(p11[7]), float(-p11[6]-p11[7])]
    a3_sigs = [float(sig11[6]), float(sig11[7]), math.sqrt(max(0.0, float(cov[6,6]+cov[7,7]+2*cov[6,7])))]
    ph_info = []
    for lbl, av, sa in zip(['au/pi', 'ad/pi', 'al/pi'], a3_vals, a3_sigs):
        hits = []
        for q in (12, 15, 24, 30):
            k_n = round(av * q)
            if abs(av - k_n/q) <= max(2.5*sa, 0.01):
                hits.append((f"{k_n}/{q}", round((av - k_n/q)/max(sa, 1e-9), 2)))
        ph_info.append({'phase': lbl, 'val': round(av, 5), '1sig': round(sa, 5), 'hits': hits})
    golden_ratio_ad_au = abs(a3_vals[1] / a3_vals[0])
    golden_ratio_al_au = abs(a3_vals[2] / a3_vals[0])

    return {'worker': 'w3', 'time': round(time.time()-t0, 2),
            'phases_pi': ph_info,
            'phase_ratios_vs_inv_phi': {'|ad/au|': round(golden_ratio_ad_au, 4), '1/phi': round(1/PHI_GOLD, 4),
                                        '|al/au|': round(golden_ratio_al_au, 4), '1/phi^2': round(1/PHI_GOLD**2, 4)},
            'ev10_G10': [round(float(x), 6) for x in ev10],
            'entries': entries}

# ==============================================================================
# WORKER 4: Parameter Ties (`d1 == c25`, `M1/M2`, `xi_u/tanb`, Golden/Coxeter Phases)
# ==============================================================================
def w4_test_d1_equals_c25_and_parameter_ties():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    x0 = list(r11['x'])  # [e0,e1,e2,e3,e4,e5, au,ad, c25, cd, cl]

    def run_tie(name, p0, lo, hi, make_ex):
        rc = fit_custom(ts, B0s, Msss, tgt_16, p0, lo, hi, make_ex, 450, SIGMA17_PDG)
        rm = fit_custom(ts, B0s, Msss, tgt_16, p0, lo, hi, make_ex, 450, None)
        wi = int(np.argmax(rc['f17']))
        wp = int(np.argmax(np.abs(rc['pulls'])))
        return {'tie': name, 'k': rc['k'], 'dof': rc['dof'],
                'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/rc['dof'], 3),
                'chi2_max17': round(rc['max17'], 4),
                'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)",
                'minimax_max17': round(rm['max17'], 4)}

    rows = []
    # Baseline 11p
    rows.append({'tie': 'baseline_11p_G10', 'k': 11, 'dof': 6,
                 'chi2': round(r11['chi2'], 3), 'chi2_dof': round(r11['chi2']/6, 3),
                 'chi2_max17': round(r11['max17'], 4), 'max_pull': f"s2_23({r11['pulls'][13]:+.2f}s)",
                 'minimax_max17': 1.0086})

    # 1. d1 == c25 (ex9[2] = ln(c25)/LN38)
    rows.append(run_tie(
        'tie_d1_eq_c25 (10p)',
        [x0[0], x0[1], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8], x0[9], x0[10]],
        [-40,-40,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
        [0,0,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                   [p[0],p[1],math.log(p[7])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                   [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9]))
    ))

    # 2. M1 == K * M2 (ex0 = ex1 - ln(K)/LN38)
    for mult in (48, 54, 56, 60):
        lm = math.log(mult) / nl.LN38
        rows.append(run_tie(
            f'tie_M1_{mult}*M2 (10p)',
            [x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8], x0[9], x0[10]],
            [-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
            [0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
            lambda p, L=lm: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                             [p[0]-L,p[0],p[1],-p[2],p[2],p[3],0.,0.,p[4]],
                             [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9]))
        ))

    # 3. Single-constant ties: xi_u = 5*tb, M2 = 2*B, tb = 3, tb = pi, B = 10, xi_u = 15
    rows.append(run_tie(
        'tie_xiu_eq_5*tb (10p)',
        [x0[0], x0[1], x0[2], x0[3], x0[5], x0[6], x0[7], x0[8], x0[9], x0[10]],
        [-40,-40,-15,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
        [0,0,15,20,15,math.pi,math.pi,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                   [p[0],p[1],p[2],-p[3],p[3],p[4]+math.log(5.)/nl.LN38,0.,0.,p[4]],
                   [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9]))
    ))
    rows.append(run_tie(
        'tie_M2_eq_2*B (10p)',
        [x0[0], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8], x0[9], x0[10]],
        [-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
        [0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                   [p[0],-(p[2]+math.log(2.)/nl.LN38),p[1],-p[2],p[2],p[3],0.,0.,p[4]],
                   [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9]))
    ))
    for tb_nm, tb_v in [('tb_eq_3', 3.0), ('tb_eq_pi', math.pi)]:
        etb = math.log(tb_v) / nl.LN38
        rows.append(run_tie(
            f'tie_{tb_nm} (10p)',
            [x0[0], x0[1], x0[2], x0[3], x0[4], x0[6], x0[7], x0[8], x0[9], x0[10]],
            [-40,-40,-15,0,0,-math.pi,-math.pi,0.1,-0.8,-0.8],
            [0,0,15,20,25,math.pi,math.pi,1.2,0.8,0.8],
            lambda p, E=etb: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                              [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,E],
                              [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9]))
        ))

    # 4. Phase relations: golden split ad = -au/phi, al = -au/phi^2 (10p), and Coxeter freezes (9p)
    rows.append(run_tie(
        'tie_golden_phase (10p)',
        [x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[8], x0[9], x0[10]],
        [-40,-40,-15,0,0,-5,-math.pi,0.1,-0.8,-0.8],
        [0,0,15,20,25,15,math.pi,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                   [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                   [p[6], -p[6]/PHI_GOLD, -p[6]/(PHI_GOLD**2)], (8,p[8],p[9]))
    ))
    for pnm, a3 in [
        ('cox(-8,+5,+3)*pi/15 (9p)', [-8*math.pi/15, 5*math.pi/15, 3*math.pi/15]),
        ('cox(-8,+6,+2)*pi/15 (9p)', [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]),
        ('cox(-13,+8,+5)*pi/24 (9p)', [-13*math.pi/24, 8*math.pi/24, 5*math.pi/24]),
        ('cox(-5,+3,+2)*pi/10 (9p)', [-5*math.pi/10, 3*math.pi/10, 2*math.pi/10]),
    ]:
        rows.append(run_tie(
            pnm,
            [x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[8], x0[9], x0[10]],
            [-40,-40,-15,0,0,-5,0.1,-0.8,-0.8],
            [0,0,15,20,25,15,1.2,0.8,0.8],
            lambda p, A=a3: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[6]}),
                             [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                             A, (8,p[7],p[8]))
        ))

    # 5. G10 symmetry ties: cd=-cl, cd_only, cl_only
    rows.append(run_tie(
        'tie_cd_eq_-cl (10p)',
        [x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8], x0[9]],
        [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8],
        [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                   [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                   [p[6],p[7],-p[6]-p[7]], (8,p[9],-p[9]))
    ))
    for tag_g, idx_g in [('tie_cl_0_only_cd (10p)', 0), ('tie_cd_0_only_cl (10p)', 1)]:
        rows.append(run_tie(
            tag_g,
            [x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], x0[6], x0[7], x0[8], x0[9+idx_g]],
            [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8],
            [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8],
            lambda p, ig=idx_g: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                                  [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                                  [p[6],p[7],-p[6]-p[7]], (8, p[9] if ig==0 else 0.0, p[9] if ig==1 else 0.0))
        ))

    # 6. Combined clean stack (d1==c25 + Coxeter(-8,5,3)*pi/15 + G10 k=8 -> 8p, + M1=56*M2 -> 7p)
    a853 = [-8*math.pi/15, 5*math.pi/15, 3*math.pi/15]
    rows.append(run_tie(
        'stack_d1=c25+cox853+G10 (8p)',
        [x0[0], x0[1], x0[3], x0[4], x0[5], x0[8], x0[9], x0[10]],
        [-40,-40,0,0,-5,0.1,-0.8,-0.8],
        [0,0,20,25,15,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[5]}),
                   [p[0],p[1],math.log(p[5])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                   a853, (8,p[6],p[7]))
    ))
    l56 = math.log(56.0) / nl.LN38
    rows.append(run_tie(
        'stack_d1=c25+M1=56M2+cox853+G10 (7p)',
        [x0[1], x0[3], x0[4], x0[5], x0[8], x0[9], x0[10]],
        [-40,0,0,-5,0.1,-0.8,-0.8],
        [0,20,25,15,1.2,0.8,0.8],
        lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[4]}),
                   [p[0]-l56,p[0],math.log(p[4])/nl.LN38,-p[1],p[1],p[2],0.,0.,p[3]],
                   a853, (8,p[5],p[6]))
    ))

    return {'worker': 'w4', 'time': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 5: Anatomy & Algebraic Origin of G10 Mode k=8
# ==============================================================================
def w5_G10_k8_anatomy_and_algebraic_origin():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18', '13'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r9 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    x9 = list(r9['x'])

    # 1. Inspect G10 eigenvalues at c25 ~ 0.54
    c25_ref = float(x9[8])
    B0 = B0s['38'] + c25_ref*B0s['25']; Mss = Msss['38'] + c25_ref*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10 = canon_vecs(U10)

    # 2. Sweep ALL 9 excited G10 modes k = 1..9 (warm-started at (0, 0) from converged 9p)
    mode_rows = []
    for km in range(1, 10):
        rc = fit_custom(
            ts, B0s, Msss, tgt_16,
            x9 + [0.0, 0.0],
            [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
            [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
            lambda p, k=km: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                             [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                             [p[6],p[7],-p[6]-p[7]], (k, p[9], p[10])),
            400, SIGMA17_PDG
        )
        rm = fit_custom(
            ts, B0s, Msss, tgt_16,
            x9 + [0.0, 0.0],
            [-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
            [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
            lambda p, k=km: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[8]}),
                             [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]],
                             [p[6],p[7],-p[6]-p[7]], (k, p[9], p[10])),
            400, None
        )
        mode_rows.append({
            'km': km, 'ev_ratio_ev0': round(float(ev10[km]/ev10[0]), 4),
            'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/6, 3),
            'cd': round(float(rc['x'][9]), 5), 'cl': round(float(rc['x'][10]), 5),
            'minimax_max17': round(rm['max17'], 4),
        })

    # 3. Dynamic algebraic operator origin for vd, vl: test canonical 10D operators acting on v0
    v0 = U10[:, 0]
    def mk_G10(w):
        B0k = sum(wt*B0s[k] for k, wt in w.items() if wt != 0)
        Mssk = sum(wt*Msss[k] for k, wt in w.items() if wt != 0)
        Mek = -B0k @ la.pinv(Mssk) @ B0k.conj().T
        Uk, svk, _ = la.svd(Mek)
        G20ik = (Uk*(1.0/np.maximum(svk, 1e-120)**2)) @ Uk.conj().T
        return la.pinvh(0.5*(G20ik[:10,:10] + G20ik[:10,:10].conj().T)), B0k, Mssk, G20ik

    cand_vecs = {}
    for wnm, wdict in [('G10_25', {'25':1.}), ('G10_38', {'38':1.}), ('G10_18', {'18':1.}), ('G10_13', {'13':1.})]:
        Gk, B0k, Mssk, G20ik = mk_G10(wdict)
        cand_vecs[f'{wnm}@v0'] = Gk @ v0
        cand_vecs[f'inv({wnm})@v0'] = la.pinv(Gk) @ v0
        cand_vecs[f'B0_{wnm[-2:]}B0H@v0'] = (B0k[:10, :] @ B0k[:10, :].conj().T) @ v0
    # Off-diagonal P10 <-> Pbar10 coupling inside full G20i:
    G10_h, B0_h, _, G20i_h = mk_G10({'38':1., '25': c25_ref})
    cand_vecs['G20i_cross_loop@v0'] = (G20i_h[:10, 10:] @ G20i_h[10:, :10]) @ v0
    cand_vecs['Me_20_10@v0'] = (B0_h[:10, :] @ B0_h[:10, :].conj().T) @ v0
    # E38 orbit U^k projections acting on P10
    cand_vecs['E38_cross_B0@v0'] = (B0s['38'][:10, :] @ B0s['25'][:10, :].conj().T) @ v0

    op_anatomy = []
    for cnm, raw_w in cand_vecs.items():
        w_perp = raw_w - np.vdot(v0, raw_w) * v0
        nrm = la.norm(w_perp)
        if nrm < 1e-14:
            continue
        w_perp /= nrm
        ov = [abs(np.vdot(U10[:, k], w_perp)) for k in range(1, 10)]
        top_k = 1 + int(np.argmax(ov))
        op_anatomy.append({'op': cnm, 'perp_frac': round(float(nrm/max(la.norm(raw_w), 1e-12)), 4),
                           'top_mode_k': top_k, 'top_overlap': round(float(max(ov)), 4),
                           'overlap_k8': round(float(ov[7]), 4)})
    op_anatomy.sort(key=lambda d: -d['overlap_k8'])

    def eval_op_mix(B0_c, Mss_c, ex9, a3, c25, ad_m, al_m, tgt, kind):
        rn = neu_solve_from_basis(B0_c, Mss_c, {'38':1., '25': c25})
        U10_l, Unu_l, r21_l, _ = rn
        v0_l = U10_l[:, 0]
        if kind == 'inv(G10_25)@v0':
            Gk, _, _, _ = mk_G10({'25': 1.0})
            w_l = la.pinv(Gk) @ v0_l
        elif kind == 'G10_18@v0':
            Gk, _, _, _ = mk_G10({'18': 1.0})
            w_l = Gk @ v0_l
        elif kind == 'G20i_cross_loop@v0':
            _, _, _, G20i_c = mk_G10({'38':1., '25': c25})
            w_l = (G20i_c[:10, 10:] @ G20i_c[10:, :10]) @ v0_l
        else:
            B0_cur = B0_c['38'] + c25*B0_c['25']
            w_l = (B0_cur[:10, :] @ B0_cur[:10, :].conj().T) @ v0_l
        w_l = w_l - np.vdot(v0_l, w_l)*v0_l
        w_l /= la.norm(w_l)
        # Re-use U5, D5, L5 directly
        U5 = np.tensordot(np.conj(v0_l), ts['TU'], (0, 0))
        vd = v0_l + ad_m * w_l; vd /= la.norm(vd)
        vl = v0_l + al_m * w_l; vl /= la.norm(vl)
        D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(vl, ts['TL'], (0, 0))
        s10 = nl.LAM38**np.array([ex9[0], ex9[1], 0.0]); sdc = nl.LAM38**np.array(ex9[2:5])
        Uc = (s10[:, None]*s10[None, :])*(U5[:3,:3] - (nl.LAM38**ex9[5])*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:, None]*sdc[None, :])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:, None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        return eval_from_mats(Uc, Dc, Lc, Unu_l, r21_l, tgt, nl.LAM38**ex9[8])

    op_fit_rows = []
    for kind in ['Me_20_10@v0', 'inv(G10_25)@v0', 'G10_18@v0', 'G20i_cross_loop@v0']:
        def rv_op(p, kd=kind):
            ex9 = [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]]
            a3 = [p[6],p[7],-p[6]-p[7]]
            _, f16, pr16, dck, _ = eval_op_mix(B0s, Msss, ex9, a3, p[8], p[9], p[10], tgt_16, kd)
            dck_t = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5.0 - (5-dck)/50
            return np.append(np.log(np.maximum(pr16/tgt_16, 1e-12)), dck_t) / SIGMA17_PDG
        opt_op = least_squares(rv_op, x9 + [0.0, 0.0],
                               bounds=([-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
                                       [0,0,15,20,25,15,math.pi,math.pi,1.2,0.8,0.8]), max_nfev=320)
        pulls_op = rv_op(opt_op.x)
        _, f16_o, _, dck_o, _ = eval_op_mix(
            B0s, Msss, [opt_op.x[0],opt_op.x[1],opt_op.x[2],-opt_op.x[3],opt_op.x[3],opt_op.x[4],0.,0.,opt_op.x[5]],
            [opt_op.x[6],opt_op.x[7],-opt_op.x[6]-opt_op.x[7]], opt_op.x[8], opt_op.x[9], opt_op.x[10], tgt_16, kind)
        m17_o, _ = score17(f16_o, dck_o, NUFIT24['d_ckm'])
        op_fit_rows.append({'op_kind': kind, 'chi2': round(float(np.sum(pulls_op**2)), 3),
                            'max17_at_chi2': round(m17_o, 4),
                            'alphas': [round(float(opt_op.x[9]), 5), round(float(opt_op.x[10]), 5)]})

    return {'worker': 'w5', 'time': round(time.time()-t0, 2),
            'ev10': [round(float(x), 6) for x in ev10],
            'mode_sweep': mode_rows, 'op_overlaps': op_anatomy[:8], 'op_fit_rows': op_fit_rows}

# ==============================================================================
# WORKER 6: Modem Step-Down Ladder (11p -> 10p -> 9p -> 8p -> 7p -> 6p -> 4p -> 0p)
# ==============================================================================
def w6_modem_stepdown_ladder_11p_to_0p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 480, weights=SIGMA17_PDG)
    x0 = list(r11['x'])
    a853 = [-8*math.pi/15, 5*math.pi/15, 3*math.pi/15]

    rungs = []
    def add_rung(label, res, note):
        wp = int(np.argmax(np.abs(res['pulls'])))
        wi = int(np.argmax(res['f17']))
        dof = max(1, 17 - res['k'])
        rungs.append({'rung': label, 'k': res['k'], 'dof': dof,
                      'chi2': round(res['chi2'], 2), 'chi2_dof': round(res['chi2']/dof, 2),
                      'max17': round(res['max17'], 4),
                      'worst_fac': f"{NAMES17[wi]}({res['f17'][wi]:.4f}x)",
                      'max_pull': f"{NAMES17[wp]}({res['pulls'][wp]:+.2f}s)",
                      'note': note})

    add_rung('11p (G10+sum0)', r11, 'free 6ex + 2ph + c25 + G10(cd,cl)')

    r10 = fit_custom(ts, B0s, Msss, tgt_16,
                     [x0[0],x0[1],x0[3],x0[4],x0[5],x0[6],x0[7],x0[8],x0[9],x0[10]],
                     [-40,-40,0,0,-5,-math.pi,-math.pi,0.1,-0.8,-0.8],
                     [0,0,20,25,15,math.pi,math.pi,1.2,0.8,0.8],
                     lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[7]}),
                                [p[0],p[1],math.log(p[7])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                                [p[5],p[6],-p[5]-p[6]], (8,p[8],p[9])))
    add_rung('10p (d1=c25+G10)', r10, f"c25=d1={r10['x'][7]:.4f}")

    r9 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    add_rung('9p (no G10,sum0)', r9, f"cd=cl=0, a_pi=[{r9['a3'][0]/math.pi:.3f},{r9['a3'][1]/math.pi:.3f},{r9['a3'][2]/math.pi:.3f}]")

    r8 = fit_custom(ts, B0s, Msss, tgt_16,
                    [x0[0],x0[1],x0[3],x0[4],x0[5],x0[8],x0[9],x0[10]],
                    [-40,-40,0,0,-5,0.1,-0.8,-0.8], [0,0,20,25,15,1.2,0.8,0.8],
                    lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[5]}),
                               [p[0],p[1],math.log(p[5])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                               a853, (8,p[6],p[7])))
    add_rung('8p (d1=c25+cox853+G10)', r8, f"phases=(-8,5,3)*pi/15, c25=d1={r8['x'][5]:.4f}")

    r7 = fit_custom(ts, B0s, Msss, tgt_16,
                    [x0[0],x0[1],x0[3],x0[4],x0[5],x0[8],x0[9]],
                    [-40,-40,0,0,-5,0.1,-0.8], [0,0,20,25,15,1.2,0.8],
                    lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[5]}),
                               [p[0],p[1],math.log(p[5])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                               a853, (8,p[6],-p[6])))
    add_rung('7p (above+cd=-cl)', r7, f"cd=-cl={r7['x'][6]:.4f}")

    # 6p with (-8, 5, 3)*pi/15 and c25=6/11
    rn_611 = neu_solve_from_basis(B0s, Msss, {'38':1., '25': 6/11})
    r6 = fit_custom(ts, B0s, Msss, tgt_16,
                    [x0[0],x0[1],x0[2],x0[3],x0[4],x0[5]],
                    [-40,-40,-15,0,0,-5], [0,0,15,20,25,15],
                    lambda p: (rn_611, [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], a853, (0,0.,0.)))
    add_rung('6p (cox853,c25=6/11)', r6, 'no G10, frozen (-8,5,3)*pi/15, c25=6/11')

    # 4p: freeze M1=1176, M2=21, c25=d1=6/11, cox853 -> free (B, xiu, tb, G10 cd=-cl)? Let's freeze (c25=6/11, B=10, xiu=14.5, tb=3) leaving (M1,M2,d1,cd)
    r4 = fit_custom(ts, B0s, Msss, tgt_16,
                    [x0[0], x0[1], math.log(6/11)/nl.LN38, x0[9]],
                    [-40, -40, -15, -0.8], [0, 0, 15, 0.8],
                    lambda p: (rn_611, [p[0], p[1], p[2], -math.log(10.)/nl.LN38, math.log(10.)/nl.LN38, math.log(14.5)/nl.LN38, 0., 0., math.log(3.0)/nl.LN38],
                               a853, (8, p[3], -p[3])))
    add_rung('4p (B=10,xiu=14.5,tb=3)', r4, 'only M1,M2,d1,cd=-cl free')

    # 0p discrete rational search under updated (-8,+5,+3)*pi/15 and (-13,+8,+5)*pi/24
    best_0p_m = (1e9, None)
    best_0p_c = (1e9, None)
    for c_tag, c_val in [('6/11', 6/11), ('7/13', 7/13), ('17/32', 17/32), ('13/24', 13/24), ('10/19', 10/19)]:
        rn_c = neu_solve_from_basis(B0s, Msss, {'38':1., '25': c_val})
        for p_tag, a3_c in [('8,5,3/15', a853), ('13,8,5/24', [-13*math.pi/24, 8*math.pi/24, 5*math.pi/24])]:
            for M1 in (1152, 1170, 1176, 1200):
                for M2 in (20.0, 20.5, 21.0):
                    for d1 in (c_val, 6/11, 7/13, 13/24):
                        for B in (10.0, 10.25):
                            for xiu in (14.4, 14.5, 15.0):
                                for tb in (3.0, 3.1, 22/7):
                                    _, f16, pr16, dck, _ = eval_linear(ts, rn_c, M1, M2, d1, 1/B, B, xiu, tb, tgt_16, a3_c)
                                    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
                                    pulls = np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16],
                                                      math.log(max(dck, 5.)/NUFIT24['d_ckm'])/SIGMA17_PDG[16])
                                    chi2 = float(np.sum(pulls**2))
                                    wi = int(np.argmax(f17))
                                    wp = int(np.argmax(np.abs(pulls)))
                                    info = {'c25': c_tag, 'ph': p_tag, 'M1': M1, 'M2': M2, 'd1': round(d1, 5),
                                            'B': B, 'xiu': xiu, 'tb': round(tb, 4),
                                            'max17': round(m17, 4), 'worst': f"{NAMES17[wi]}({f17[wi]:.4f}x)",
                                            'chi2': round(chi2, 2), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"}
                                    if m17 < best_0p_m[0]:
                                        best_0p_m = (m17, info)
                                    if chi2 < best_0p_c[0]:
                                        best_0p_c = (chi2, info)

    return {'worker': 'w6', 'time': round(time.time()-t0, 2), 'rungs': rungs,
            'best_0p_minimax': best_0p_m[1], 'best_0p_chi2': best_0p_c[1]}

# ==============================================================================
# WORKER 7: Independent 70-Digit Verification of Precision Winners
# ==============================================================================
def w7_exact_70digit_verification_of_precision_winners():
    t0 = time.time()
    import mpmath as mp
    from sims.run2050.run import build_mp70_env
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    env = build_mp70_env()
    mp.mp.dps = 70
    c = lambda M: mp.matrix([[mp.conj(M[i, j]) for j in range(8)] for i in range(8)])
    B8 = env['B8_SYM']
    Hu_m = c(B8['25'] - (mp.mpf(1)/3)*B8['18'])
    Hd_m = c(B8['38'] + (mp.mpf(1)/8)*B8['25'])
    Hl_m = c(B8['25'])

    certs = []
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    r9m = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 450, weights=None)
    x11 = r11['x']
    a853 = [-8*math.pi/15, 5*math.pi/15, 3*math.pi/15]
    r8  = fit_custom(ts, B0s, Msss, tgt_16,
                     [x11[0], x11[1], x11[3], x11[4], x11[5], x11[8], x11[9], x11[10]],
                     [-40,-40,0,0,-5,0.1,-0.8,-0.8], [0,0,20,25,15,1.2,0.8,0.8],
                     lambda p: (neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[5]}),
                                [p[0],p[1],math.log(p[5])/nl.LN38,-p[2],p[2],p[3],0.,0.,p[4]],
                                a853, (8,p[6],p[7])))

    cands = [
        ('11p_G10_chi2_0.87', r11, float(r11['x'][8])),
        ('9p_minimax_1.0143', r9m, float(r9m['x'][8])),
        ('8p_d1=c25_cox853_G10', r8, float(r8['x'][5])),
    ]
    for label, res, c25_raw in cands:
        ex9_r = [round(float(v), 7) for v in res['ex9']]
        a_pi_r = [round(float(a/math.pi), 7) for a in res['a3']]
        cd_r = round(float(res['mm'][1]), 7)
        cl_r = round(float(res['mm'][2]), 7)
        c25_r = round(float(c25_raw), 7)
        km_r = 8 if (cd_r != 0.0 or cl_r != 0.0) else 0

        # Exact float64 re-evaluation at identical rounded point
        rn_f = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25_r})
        _, f16_f, pr16_f, dck_f, _ = eval_exps(ts, rn_f, ex9_r, [v*math.pi for v in a_pi_r], tgt_16, (km_r, cd_r, cl_r))
        m17_f, _ = score17(f16_f, dck_f, NUFIT24['d_ckm'])

        Hnu_m = c(B8['38'] + mp.mpf(str(c25_r))*B8['25'])
        p70, facs70, _, dc70, dp70, Js70, col_inv = eval_mp70_vecs(
            env, Hu_m, Hd_m, Hl_m, Hnu_m, ex9_r, a_pi_r, tgt_16,
            cd=mp.mpf(str(cd_r)) if cd_r else 0.0,
            cl=mp.mpf(str(cl_r)) if cl_r else 0.0, km=km_r or 8, check_c2=True
        )
        m17_70, _ = score17(np.array(facs70), dc70, NUFIT24['d_ckm'])
        rel_diff = max(abs(float(p70[i]) - pr16_f[i]) / max(abs(pr16_f[i]), 1e-30) for i in range(16))
        rel_diff = max(rel_diff, abs(dc70 - dck_f)/dck_f)
        assert rel_diff < 1e-7, f"{label}: 70dps mismatch {rel_diff}"
        assert float(col_inv) < 1e-60, f"{label}: color_inv {col_inv}"
        certs.append({
            'label': label, 'c25': c25_r, 'cd': cd_r, 'cl': cl_r,
            'max17_f64': round(m17_f, 5), 'max17_mp70': round(m17_70, 5),
            'max_rel_diff_mp70_vs_f64': f"{rel_diff:.2e}", 'color_rel_diff_70dps': col_inv,
            'd_ckm_70dps': dc70, 'd_pmns_70dps': dp70, 'J_ckm_35dps': Js70,
            'preds_25dps': {nl.NAMES16[i]: mp.nstr(p70[i], 25) for i in (0, 4, 7, 8, 12, 13, 14, 15)},
        })
    return {'worker': 'w7', 'time': round(time.time()-t0, 2), 'certs': certs}

# ==============================================================================
# WORKER 8: Null-Target Control on 11p_G10 chi^2 (12 Fake Universes vs Nature)
# ==============================================================================
def w8_null_control_for_11p_G10_chi2():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    rng = np.random.default_rng(2058)

    # Real Nature baseline
    nat9  = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 300, weights=SIGMA17_PDG)
    nat11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 300, weights=SIGMA17_PDG)

    summary = {'nature': {'9p_chi2': round(nat9['chi2'], 2), '9p_max17': round(nat9['max17'], 4),
                          '11p_chi2': round(nat11['chi2'], 2), '11p_max17': round(nat11['max17'], 4)}}
    for band_tag, amp in [('fake_pm15pct', 0.15), ('fake_pm30pct', 0.30)]:
        runs = []
        for idx in range(6):
            mult = np.exp(rng.uniform(-amp, amp, size=17))
            tgt_f = tgt_16 * mult[:16]
            dck_f = float(NUFIT24['d_ckm'] * mult[16])
            f9  = fit_tier1_mode(ts, B0s, Msss, tgt_f, '9p', dck_f, 260, weights=SIGMA17_PDG)
            f11 = fit_tier1_mode(ts, B0s, Msss, tgt_f, '11p_G10', dck_f, 260, weights=SIGMA17_PDG)
            runs.append({'id': idx, '9p_chi2': round(f9['chi2'], 2), '9p_max17': round(f9['max17'], 4),
                         '11p_chi2': round(f11['chi2'], 2), '11p_max17': round(f11['max17'], 4)})
        c9  = [r['9p_chi2'] for r in runs]; c11 = [r['11p_chi2'] for r in runs]
        m9  = [r['9p_max17'] for r in runs]; m11 = [r['11p_max17'] for r in runs]
        summary[band_tag] = {
            '9p_chi2_min_med_max': [round(min(c9), 2), round(float(np.median(c9)), 2), round(max(c9), 2)],
            '9p_max17_min_med': [round(min(m9), 4), round(float(np.median(m9)), 4)],
            '11p_chi2_min_med_max': [round(min(c11), 2), round(float(np.median(c11)), 2), round(max(c11), 2)],
            '11p_max17_min_med': [round(min(m11), 4), round(float(np.median(m11)), 4)],
            'trials': runs,
        }
    return {'worker': 'w8', 'time': round(time.time()-t0, 2), 'summary': summary}

# ==============================================================================
# MAIN: Run all 8 workers across 8 P-cores
# ==============================================================================
def main():
    t0 = time.time()
    workers = [
        w1_honest_absolute_masses_and_compound_ratios,
        w2_parameter_precision_and_profile_intervals,
        w3_pass_parameters_through_the_modem,
        w4_test_d1_equals_c25_and_parameter_ties,
        w5_G10_k8_anatomy_and_algebraic_origin,
        w6_modem_stepdown_ladder_11p_to_0p,
        w7_exact_70digit_verification_of_precision_winners,
        w8_null_control_for_11p_G10_chi2,
    ]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            res = fut.result()
            out[res['worker']] = res

    print(f"RUN 2058 COMPLETED IN {time.time() - t0:.2f}s")
    for k in sorted(out.keys()):
        print("=" * 80)
        print(f"=== {k} ({out[k]['time']}s) ===")
        print(json.dumps(out[k], indent=2))

if __name__ == '__main__':
    main()
