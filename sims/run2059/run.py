"""Run 2059: Round 9 — Structural Tie Stack (11p -> 5p) & E8..E38 Tower Origin of (s10, sdc)."""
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
from sims.run2054.run import (
    P0, Pc, Pcp, P10_ORD, Pcp_IDX, NAMES17, B_RAW, canon_vecs,
    neu_solve_from_basis, eval_from_mats, score17, _ckm_pdg, _run_sm_rge,
    _extract_tgt, eval_mp70_vecs,
)
from sims.run2057.run import (
    MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG,
    compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps, fit_tier1_mode,
)
from sims.run2058.run import LN38_EXACT, PHI_GOLD, fit_custom, res_to_phys11
from sims.run2050.run import build_mp70_env

LAM38 = nl.LAM38
LAM38_P6 = LAM38**6
LAM38_P4 = LAM38**4

def _make_tie_unpack(B0s, Msss, cd_mode='minus_inv_M1', b_mode='lam6', tb_mode='pi', m1_mode='free', phase_mode='free'):
    """Build deterministic parameter unpacker for structural tie stack."""
    l6 = 6.0
    l4 = 4.0
    def _build(M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        if rn is None:
            return None
        evn = rn[3]
        # Compute G10 lowest eigenvalue if needed for cd_mode == 'minus_ev0'
        cd = -1.0 / M1
        if cd_mode == 'minus_ev0':
            B0 = B0s['38'] + c25*B0s['25']; Mss = Msss['38'] + c25*Msss['25']
            Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
            G20i = (U*(1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T
            G10 = la.pinvh(0.5*(G20i[:10,:10] + G20i[:10,:10].conj().T))
            cd = -float(np.linalg.eigvalsh(G10)[0])
        elif isinstance(cd_mode, float):
            cd = cd_mode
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
        return rn, ex9, a3, (8, cd, 0.0), (M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, cd)
    return _build

def _fit_tie_model(ts, B0s, Msss, tgt, p0, lo, hi, make_tuple, weights=SIGMA17_PDG, max_nfev=450):
    res = fit_custom(ts, B0s, Msss, tgt, p0, lo, hi, lambda p: make_tuple(p)[:4], max_nfev, weights)
    phys = make_tuple(res['x'])[4]
    res['phys'] = [round(float(v), 6) for v in phys]
    return res

# ==============================================================================
# WORKER 1: Structural Tie Combinations (11p -> 9p -> 8p -> 7p -> 6p -> 5p -> 4p)
# ==============================================================================
def w1_structural_tie_combinations_11p_to_5p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)  # [M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, cd, cl]
    bld_invM1 = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')
    bld_ev0   = _make_tie_unpack(B0s, Msss, 'minus_ev0')

    specs = [
        # 9p_A: cl=0, d1=c25 -> [M1, M2, B, xiu, tb, au_pi, ad_pi, c25, cd] (9)
        ('9p_A (cl=0,d1=c25)',
         [p11[0], p11[1], p11[3], p11[4], p11[5], p11[6], p11[7], p11[8], p11[9]],
         [500, 10, 4, 4, 1.5, -1.0, -1.0, 0.2, -0.2],
         [2500, 40, 20, 30, 8.0, 1.0, 1.0, 0.9, 0.2],
         lambda p: _make_tie_unpack(B0s, Msss, float(p[8]))(p[0], p[1], p[7], p[2], p[3], p[4], p[5], p[6], p[7])),
        # 8p_A: + cd = -1/M1 -> [M1, M2, B, xiu, tb, au_pi, ad_pi, c25] (8)
        ('8p_A (+cd=-1/M1)',
         [p11[0], p11[1], p11[3], p11[4], p11[5], p11[6], p11[7], p11[8]],
         [500, 10, 4, 4, 1.5, -1.0, -1.0, 0.2],
         [2500, 40, 20, 30, 8.0, 1.0, 1.0, 0.9],
         lambda p: bld_invM1(p[0], p[1], p[7], p[2], p[3], p[4], p[5], p[6], p[7])),
        # 8p_B: + cd = -ev10[0]
        ('8p_B (+cd=-ev10[0])',
         [p11[0], p11[1], p11[3], p11[4], p11[5], p11[6], p11[7], p11[8]],
         [500, 10, 4, 4, 1.5, -1.0, -1.0, 0.2],
         [2500, 40, 20, 30, 8.0, 1.0, 1.0, 0.9],
         lambda p: bld_ev0(p[0], p[1], p[7], p[2], p[3], p[4], p[5], p[6], p[7])),
        # 7p_A: + B = lam38^6 / c25 -> [M1, M2, xiu, tb, au_pi, ad_pi, c25] (7)
        ('7p_A (+B=lam6/c25)',
         [p11[0], p11[1], p11[4], p11[5], p11[6], p11[7], p11[8]],
         [500, 10, 4, 1.5, -1.0, -1.0, 0.2],
         [2500, 40, 30, 8.0, 1.0, 1.0, 0.9],
         lambda p: bld_invM1(p[0], p[1], p[6], LAM38_P6/p[6], p[2], p[3], p[4], p[5], p[6])),
        # 7p_B: + tb = pi -> [M1, M2, B, xiu, au_pi, ad_pi, c25] (7)
        ('7p_B (8p_A+tb=pi)',
         [p11[0], p11[1], p11[3], p11[4], p11[6], p11[7], p11[8]],
         [500, 10, 4, 4, -1.0, -1.0, 0.2],
         [2500, 40, 20, 30, 1.0, 1.0, 0.9],
         lambda p: bld_invM1(p[0], p[1], p[6], p[2], p[3], math.pi, p[4], p[5], p[6])),
        # 6p_A: T1..T5 (cl=0, d1=c25, cd=-1/M1, B=lam38^6/c25, tb=pi) -> [M1, M2, xiu, au_pi, ad_pi, c25] (6)
        ('6p_A (T1..T5,tb=pi)',
         [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
         [500, 10, 4, -1.0, -1.0, 0.2],
         [2500, 40, 30, 1.0, 1.0, 0.9],
         lambda p: bld_invM1(p[0], p[1], p[5], LAM38_P6/p[5], p[2], math.pi, p[3], p[4], p[5])),
        # 6p_B: same with cd = -ev10[0]
        ('6p_B (T1..T5,cd=-ev0)',
         [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
         [500, 10, 4, -1.0, -1.0, 0.2],
         [2500, 40, 30, 1.0, 1.0, 0.9],
         lambda p: bld_ev0(p[0], p[1], p[5], LAM38_P6/p[5], p[2], math.pi, p[3], p[4], p[5])),
        # 6p_C: same with tb = lam38^4
        ('6p_C (T1..T5,tb=lam4)',
         [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
         [500, 10, 4, -1.0, -1.0, 0.2],
         [2500, 40, 30, 1.0, 1.0, 0.9],
         lambda p: bld_invM1(p[0], p[1], p[5], LAM38_P6/p[5], p[2], LAM38_P4, p[3], p[4], p[5])),
        # 5p_A: T1..T6 (+ M1 = phi^2 * M2^2) -> [M2, xiu, au_pi, ad_pi, c25] (5)
        ('5p_A (+M1=phi^2*M2^2)',
         [p11[1], p11[4], p11[6], p11[7], p11[8]],
         [10, 4, -1.0, -1.0, 0.2],
         [40, 30, 1.0, 1.0, 0.9],
         lambda p: bld_invM1((PHI_GOLD**2)*(p[0]**2), p[0], p[4], LAM38_P6/p[4], p[1], math.pi, p[2], p[3], p[4])),
        # 4p_A: + golden phases (ad = -au/phi) -> [M2, xiu, au_pi, c25] (4)
        ('4p_A (+golden_phase)',
         [p11[1], p11[4], p11[6], p11[8]],
         [10, 4, -1.0, 0.2],
         [40, 30, 1.0, 0.9],
         lambda p: bld_invM1((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, p[2], -p[2]/PHI_GOLD, p[3])),
    ]

    rows = []
    for tag, p0, lo, hi, fn in specs:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, SIGMA17_PDG, 480)
        rm = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, None, 480)
        wp = int(np.argmax(np.abs(rc['pulls'])))
        wi = int(np.argmax(rc['f17']))
        rows.append({
            'tag': tag, 'k': rc['k'], 'dof': rc['dof'],
            'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/rc['dof'], 3),
            'chi2_max17': round(rc['max17'], 4),
            'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)",
            'minimax_max17': round(rm['max17'], 4),
            'phys': rc['phys'],
        })
    return {'worker': 'w1', 'time': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 2: Canonical 10D Operator Replacing Arbitrary Mode k=8
# ==============================================================================
def w2_canonical_operator_G10_zero_param_cd_test():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r9 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '9p', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    p9 = res_to_phys11(r9)

    def eval_op(p_vals, op_kind, alpha_spec='free'):
        M1, M2, xiu, tb, au_pi, ad_pi, c25 = p_vals[:7]
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        U10, Unu, r21, _ = rn
        v0 = U10[:, 0]
        if op_kind == 'B0_38_B0H':
            O = B0s['38'][:10, :] @ B0s['38'][:10, :].conj().T
            w_raw = O @ v0
            op_nrm = la.norm(O, 2)
        elif op_kind == 'Me_20_10':
            B0c = B0s['38'] + c25*B0s['25']
            O = B0c[:10, :] @ B0c[:10, :].conj().T
            w_raw = O @ v0
            op_nrm = la.norm(O, 2)
        elif op_kind == 'G10_18':
            Mek = -B0s['18'] @ la.pinv(Msss['18']) @ B0s['18'].conj().T
            Uk, svk, _ = la.svd(Mek)
            G20 = (Uk*(1.0/np.maximum(svk, 1e-120)**2)) @ Uk.conj().T
            O = la.pinvh(0.5*(G20[:10,:10] + G20[:10,:10].conj().T))
            w_raw = O @ v0
            op_nrm = la.norm(O, 2)
        else:  # pinv(G10_25)
            Mek = -B0s['25'] @ la.pinv(Msss['25']) @ B0s['25'].conj().T
            Uk, svk, _ = la.svd(Mek)
            G20 = (Uk*(1.0/np.maximum(svk, 1e-120)**2)) @ Uk.conj().T
            Gk = la.pinvh(0.5*(G20[:10,:10] + G20[:10,:10].conj().T))
            O = la.pinv(Gk)
            w_raw = O @ v0
            op_nrm = la.norm(O, 2)

        w_perp = w_raw - np.vdot(v0, w_raw) * v0
        n_perp = la.norm(w_perp)
        w_u = w_perp / max(n_perp, 1e-30)
        # Canonical phase alignment (largest component real positive)
        idx_m = int(np.argmax(np.abs(w_u)))
        ph = np.conj(w_u[idx_m]) / max(abs(w_u[idx_m]), 1e-30)
        w_u = w_u * ph

        if alpha_spec == 'free':
            al_d = float(p_vals[7])
        elif alpha_spec == 'minus_inv_M1':
            al_d = -1.0 / M1
        elif alpha_spec == 'plus_inv_M1':
            al_d = 1.0 / M1
        elif alpha_spec == 'resolvent_norm':
            # Canonical un-phased ratio w_raw_perp / op_norm scaled by +/-1/M1
            al_d = -n_perp / (op_nrm * M1)
            w_u = w_perp / max(n_perp, 1e-30)  # preserve intrinsic phase from v0 & O!
        else:
            al_d = float(alpha_spec)

        vd = v0 + al_d * w_u; vd /= la.norm(vd)
        vl = v0
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        D5 = np.tensordot(vd, ts['TD'], (0, 0))
        L5 = np.tensordot(vl, ts['TL'], (0, 0))
        s10 = np.array([1.0/M1, 1.0/M2, 1.0], float)
        B = LAM38_P6 / c25 if len(p_vals) == 7 or alpha_spec != 'free9' else p_vals[8]
        sdc = np.array([c25, 1.0/B, B], float)
        a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi-ad_pi)*math.pi]
        Uc = (s10[:, None]*s10[None, :])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:, None]*sdc[None, :])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:, None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb)
        return f16, pr16, dck, al_d, float(abs(np.vdot(U10[:, 8], w_u)))

    rows = []
    # Base guess from r11/T1..T5 region
    p_base7 = [1180.0, 21.3, 13.8, math.pi, -0.522, 0.290, 0.539]
    for opk in ['B0_38_B0H', 'Me_20_10', 'G10_18', 'pinv_G10_25']:
        # 1) 7p: T1+T2+T4+T5 + free alpha_d
        p0_7 = p_base7 + [0.0]
        lo_7 = [500, 10, 4, 2.0, -1, -1, 0.2, -0.2]; hi_7 = [2500, 40, 30, 5.0, 1, 1, 0.9, 0.2]
        # Free B (8p)
        p0_8 = [1180.0, 21.3, 13.8, 3.2, -0.522, 0.290, 0.539, 0.0, 10.14]
        lo_8 = [500, 10, 4, 2.0, -1, -1, 0.2, -0.2, 4.0]; hi_8 = [2500, 40, 30, 5.0, 1, 1, 0.9, 0.2, 20.0]

        def run_sp(sp_tag, p_init, lo, hi, aspec):
            def rv(pv):
                f16, pr16, dck, _, _ = eval_op(pv, opk, aspec)
                if np.max(f16) > 1e6: return np.ones(17)*5.0
                dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5.0-(5-dck)/50
                return np.append(np.log(np.maximum(pr16/tgt_16, 1e-12)), dt) / SIGMA17_PDG
            opt = least_squares(rv, p_init, bounds=(lo, hi), max_nfev=380)
            f16, _, dck, al_d, ov8 = eval_op(opt.x, opk, aspec)
            m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
            chi2 = float(np.sum(rv(opt.x)**2))
            dof = max(1, 17 - len(p_init))
            rows.append({'op': opk, 'spec': sp_tag, 'k': len(p_init), 'dof': dof,
                         'chi2': round(chi2, 3), 'chi2_dof': round(chi2/dof, 3),
                         'max17': round(m17, 4), 'alpha_d': round(al_d, 6), 'ov_k8': round(ov8, 4)})

        run_sp('9p_freeB_freeAl', p0_8, lo_8, hi_8, 'free')
        run_sp('7p_B=lam6/c_tb=pi_freeAl', p0_7, lo_7, hi_7, 'free')
        for sp in ['minus_inv_M1', 'plus_inv_M1', 'resolvent_norm']:
            run_sp(f'6p_tb=pi_{sp}', p_base7, lo_7[:7], hi_7[:7], sp)

    return {'worker': 'w2', 'time': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 3: E8..E38 Tower Wavefunction Metrics & Bilinears on Pc / Pcp
# ==============================================================================
def w3_tower_wavefunction_metrics_on_Pc_and_Pcp():
    t0 = time.time()
    d8 = nl.d8
    B0s, Msss, _ = _make_tier1_ctx()
    c25_ref = 0.539193
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25_ref})
    _, _, _, evn = rn
    B0 = B0s['38'] + c25_ref*B0s['25']; Mss = Msss['38'] + c25_ref*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
    G20i = (U*(1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5*(G20i[:10,:10] + G20i[:10,:10].conj().T))
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])

    # Exact tower Cartan & Coxeter turn profiles for N in (10, 12, 13, 16, 18, 25, 38)
    tower_kp_km = {}
    R8 = d8['R_ARR']  # (240, 8)
    for N in (10, 12, 13, 16, 18, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        det_val = int(round(la.det(CN)))
        assert det_val == -(N - 9), f"C_{N} det = {det_val} != {-(N-9)}"
        TN = nl.pl.cox_f(CN, nl.pl.std_ord(N))
        evN, VN = np.linalg.eig(TN)
        im = int(np.argmax(evN.real))
        lamN = float(evN[im].real)
        if N >= 13:
            assert abs(lamN - nl._salem(N)) < 1e-6, (N, lamN, nl._salem(N))
        inm = int(np.argmin(np.abs(evN - 1.0/lamN)))
        vp = VN[:, im].real; vm = VN[:, inm].real
        vm = vm / float(vp @ CN @ vm)
        kp_v = (CN @ vm)[:8]; km_v = (CN @ vp)[:8]
        if float(R8[0] @ kp_v) < 0:
            kp_v, km_v = -kp_v, -km_v
        kp = R8 @ kp_v; km = R8 @ km_v
        mu2 = 2.0 * kp * km
        tower_kp_km[N] = {'kp': np.abs(kp), 'km': np.abs(km), 'mu2': np.abs(mu2)}

    # Root index lists per place on Pc=['1','2','3'] and Pcp=[('1','2'),('1','3'),('2','3')]
    def place_idxs(roots, keys):
        out = []
        for k in keys:
            kk = (k,) if isinstance(k, str) else k
            out.append([nl.INDEX[r] for r in roots if d8['places'][r] == kk])
        return out

    idx_QU  = place_idxs(d8['QUc'][0], Pc)
    idx_UC  = place_idxs(d8['UCc'][0], Pc)
    idx_QD  = place_idxs(d8['QDc'][0], Pc)
    idx_EC  = place_idxs(d8['EC'], Pc)
    idx_DC  = place_idxs(d8['DCc'][0], Pcp)
    idx_LM  = place_idxs(d8['LM'], Pcp)
    idx_L0  = [[nl.INDEX[nl.L0[pr]]] for pr in Pcp]

    # Collect candidate 3-vectors for s10 and sdc
    cands_3 = {}
    for N, dct in tower_kp_km.items():
        for fnm, vec in dct.items():
            for snm, idxs in [('QU', idx_QU), ('UC', idx_UC), ('QD', idx_QD), ('EC', idx_EC),
                              ('DC', idx_DC), ('LM', idx_LM), ('L0', idx_L0)]:
                v = np.array([float(np.mean(vec[ii])) for ii in idxs], float)
                if np.all(v > 1e-12):
                    cands_3[f'E{N}_{fnm}_{snm}'] = v

    # W10-averaged & raw diagonals of (240x240) operators
    op_pool = {
        'K8inv_raw': R8 @ nl.ops['Q_K8inv'] @ R8.T,
        'B13': B_RAW['13'].real, 'B18': B_RAW['18'].real,
        'B25': B_RAW['25'].real, 'B38': B_RAW['38'].real,
        'Hu': (B_RAW['25'] - (1.0/3.0)*B_RAW['18']).real,
        'Hd': (B_RAW['38'] + 0.125*B_RAW['25']).real,
    }
    for onm, Om in op_pool.items():
        diag_O = np.abs(np.diag(Om))
        for snm, idxs in [('EC', idx_EC), ('QU', idx_QU), ('LM', idx_LM), ('DC', idx_DC)]:
            v = np.array([float(np.mean(diag_O[ii])) for ii in idxs], float)
            if np.all(v > 1e-12):
                cands_3[f'{onm}_diag_{snm}'] = v

    # Intrinsic tower / neutrino / seesaw vectors
    cands_3['DIST_Pc'] = np.array([nl.DIST[nl.PMIR[p]] for p in Pc], float)
    cands_3['DIST_Pcp_max'] = np.array([nl.DIST[max(nl.PMIR[a], nl.PMIR[b])] for a, b in Pcp], float)
    cands_3['evn_Gnu'] = evn.copy()
    cands_3['diag_Gnu'] = np.abs(np.diag(Gnu))
    cands_3['diag_G10_Pcp'] = np.abs(np.diag(G10)[Pcp_IDX])
    cands_3['diag_G20i_Pcp'] = np.abs(np.diag(G20i)[Pcp_IDX])
    # Contract G10 onto Pc=['1','2','3']
    g10_pc_all = []
    g10_pc_p0 = []
    for p in Pc:
        pairs_all = [nl.PIDX[tuple(sorted((p, q), key=nl.IDX.get))] for q in nl.PN if q != p]
        pairs_p0  = [nl.PIDX[tuple(sorted((p, q), key=nl.IDX.get))] for q in P0]
        g10_pc_all.append(float(np.sum(np.diag(G10)[pairs_all]).real))
        g10_pc_p0.append(float(np.sum(np.diag(G10)[pairs_p0]).real))
    cands_3['G10_Pc_all'] = np.array(g10_pc_all)
    cands_3['G10_Pc_P0']  = np.array(g10_pc_p0)

    s10_tgt = np.array([1.0/1183.54, 1.0/21.313, 1.0], float)
    sdc_tgt = np.array([0.5329, 1.0/10.142, 10.142], float)
    pows = (-4.0, -3.0, -2.0, -1.5, -1.0, -0.5, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0)

    def match_target(tgt_v):
        hits = []
        tsort = np.sort(tgt_v)
        for cnm, vec in cands_3.items():
            for q in pows:
                vq = vec ** q
                # Exact order fit
                log_r = np.log(vq / tgt_v); log_r -= np.mean(log_r)
                mf_exact = float(np.exp(np.max(np.abs(log_r))))
                # Sorted (any permutation) fit
                vqs = np.sort(vq)
                log_rs = np.log(vqs / tsort); log_rs -= np.mean(log_rs)
                mf_perm = float(np.exp(np.max(np.abs(log_rs))))
                hits.append((mf_perm, round(mf_exact, 4), cnm, q, [round(float(x/vq.max()), 5) for x in vq]))
        hits.sort(key=lambda t: t[0])
        # Deduplicate by cnm keeping best q
        seen_c, top = set(), []
        for h in hits:
            if h[2] not in seen_c:
                seen_c.add(h[2])
                top.append({'cand': h[2], 'pow': h[3], 'max_fac_perm': round(h[0], 4),
                            'max_fac_exact': h[1], 'norm_ratios': h[4]})
            if len(top) >= 12:
                break
        return top

    return {'worker': 'w3', 'time': round(time.time()-t0, 2),
            's10_tgt_ratios': [round(float(x), 6) for x in s10_tgt],
            'sdc_tgt_ratios': [round(float(x/sdc_tgt.max()), 5) for x in sdc_tgt],
            'top_s10_matches': match_target(s10_tgt),
            'top_sdc_matches': match_target(sdc_tgt),
            'G10_Pc_all': [round(x, 5) for x in g10_pc_all],
            'G10_Pc_P0': [round(x, 5) for x in g10_pc_p0],
            'DIST_Pc': [round(x, 4) for x in cands_3['DIST_Pc']]}

# ==============================================================================
# WORKER 4: Canonical 3x3 Kinetic / Seesaw Renormalization Matrix Test
# ==============================================================================
def w4_seesaw_and_kinetic_renormalization_matrix_test():
    t0 = time.time()
    d8 = nl.d8
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18', '13'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)
    c25 = float(p11[8])

    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, evn = rn
    v0 = U10[:, 0]
    B0 = B0s['38'] + c25*B0s['25']; Mss = Msss['38'] + c25*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
    G20i = (U*(1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5*(G20i[:10,:10] + G20i[:10,:10].conj().T))
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    B0B0H = (B0 @ B0.conj().T)[:10, :10]

    # Build 3x3 HPD candidate matrices K_10 on Pc=['1','2','3']
    def contract_pc(M10, partner_set):
        K = np.zeros((3, 3), np.complex128)
        for i, pi in enumerate(Pc):
            for j, pj in enumerate(Pc):
                for pk in partner_set:
                    if pk != pi and pk != pj:
                        a = nl.PIDX[tuple(sorted((pi, pk), key=nl.IDX.get))]
                        b = nl.PIDX[tuple(sorted((pj, pk), key=nl.IDX.get))]
                        K[i, j] += M10[a, b]
        return 0.5 * (K + K.conj().T)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    ec3_idx = [next(nl.INDEX[r] for r in d8['EC'] if d8['places'][r] == (p,)) for p in Pc]
    lm3_idx = [next(nl.INDEX[r] for r in d8['LM'] if d8['places'][r] == pr) for pr in Pcp]

    K10_cands = {
        'G10_Pc_all': contract_pc(G10, nl.PN),
        'G10_Pc_P0':  contract_pc(G10, P0),
        'B0B0H_Pc_all': contract_pc(B0B0H, nl.PN),
        'B0B0H_Pc_P0':  contract_pc(B0B0H, P0),
        'U5_tree': U5[:3,:3] @ U5[:3,:3].conj().T,
        'U5_schur': U_sch @ U_sch.conj().T,
        'B38_EC': 0.5*(B_RAW['38'][np.ix_(ec3_idx, ec3_idx)] + B_RAW['38'][np.ix_(ec3_idx, ec3_idx)].conj().T),
    }
    K5_cands = {
        'Gnu': 0.5*(Gnu + Gnu.conj().T),
        'G10_Pcp': 0.5*(G10[np.ix_(Pcp_IDX, Pcp_IDX)] + G10[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T),
        'G20i_Pcp': 0.5*(G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T),
        'B0B0H_Pcp': 0.5*(B0B0H[np.ix_(Pcp_IDX, Pcp_IDX)] + B0B0H[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T),
        'B38_LM': 0.5*(B_RAW['38'][np.ix_(lm3_idx, lm3_idx)] + B_RAW['38'][np.ix_(lm3_idx, lm3_idx)].conj().T),
    }

    spec_table = []
    for grp, dct in [('K10', K10_cands), ('K5', K5_cands)]:
        for nm, M in dct.items():
            ev = np.sort(np.abs(np.linalg.eigvalsh(M)))
            spec_table.append({'grp': grp, 'name': nm,
                               'eigs_norm_max1': [round(float(x/max(ev[2], 1e-30)), 6) for x in ev],
                               'inv_ratios': [round(float(ev[2]/max(ev[0], 1e-30)), 2),
                                              round(float(ev[2]/max(ev[1], 1e-30)), 3), 1.0]})

    # Test 1-parameter K_10^p matrix replacement for (M1, M2) inside 10p setup (keep sdc free)
    # Build U5, D5, L5 at 11p optimum just for fast matrix-power K_10^p scan
    vd = v0 + float(p11[9])*U10[:, 8]; vd /= la.norm(vd)
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    U_eff0 = U5[:3,:3] - float(p11[4])*np.exp(1j*p11[6]*math.pi)*U_sch
    D_eff0 = D5[:3,:3] - np.exp(1j*p11[7]*math.pi)*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3]
    L_eff0 = L5[:3,:3] - np.exp(1j*(-p11[6]-p11[7])*math.pi)*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3]
    sdc0 = np.array([float(p11[2]), 1.0/float(p11[3]), float(p11[3])])
    tb0 = float(p11[5])

    k10_fit_rows = []
    for nm, M in K10_cands.items():
        ev, Vm = np.linalg.eigh(M)
        if np.min(ev) <= 1e-14 * np.max(ev):
            # Take abs for indefinite/degenerate test via singular structure
            ev_p = np.maximum(np.abs(ev), 1e-12*np.max(np.abs(ev)))
        else:
            ev_p = ev
        ev_n = ev_p / np.max(ev_p)
        def eval_p(pwr):
            K = (Vm * (ev_n ** pwr[0])) @ Vm.conj().T
            Uc = K @ U_eff0 @ K; Dc = (K @ D_eff0) * sdc0[None, :]; Lc = K @ L_eff0
            m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb0)
            return np.append(np.log(np.maximum(pr16/tgt_16, 1e-12)), math.log(max(dck,5.)/NUFIT24['d_ckm'])) / SIGMA17_PDG
        best_chi2, best_p = 1e9, 0.0
        for p_init in (-2.0, -1.0, -0.5, 0.5, 1.0, 2.0):
            opt = least_squares(eval_p, [p_init], bounds=([-8.0], [8.0]), max_nfev=40)
            c2 = float(np.sum(eval_p(opt.x)**2))
            if c2 < best_chi2:
                best_chi2, best_p = c2, float(opt.x[0])
        k10_fit_rows.append({'K10': nm, 'best_pow': round(best_p, 4), 'chi2_with_fixed_others': round(best_chi2, 2)})

    return {'worker': 'w4', 'time': round(time.time()-t0, 2),
            'spec_table': spec_table, 'k10_1param_scan': k10_fit_rows}

# ==============================================================================
# WORKER 5: Bare Matrix Hierarchy Anatomy & s10 Scaling Laws
# ==============================================================================
def w5_bare_matrix_hierarchy_anatomy_and_s10_scaling():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 480, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)
    M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, cd, cl = p11
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, _ = rn
    v0 = U10[:, 0]
    vd = v0 + cd*U10[:, 8]; vd /= la.norm(vd)
    vl = v0 + cl*U10[:, 8]; vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(vl, ts['TL'], (0, 0))
    U_sch = U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3]
    D_sch = D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3]
    L_sch = L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3]
    U_eff = U5[:3,:3] - xiu*np.exp(1j*au_pi*math.pi)*U_sch
    D_eff = D5[:3,:3] - np.exp(1j*ad_pi*math.pi)*D_sch
    L_eff = L5[:3,:3] - np.exp(1j*(-au_pi-ad_pi)*math.pi)*L_sch

    def anat(mat):
        sv = np.sort(la.svd(mat, compute_uv=False))
        return {'sv': [round(float(x), 6) for x in sv],
                'r21': round(float(sv[1]/max(sv[0], 1e-18)), 3),
                'r32': round(float(sv[2]/max(sv[1], 1e-18)), 3)}

    s10 = np.array([1.0/M1, 1.0/M2, 1.0])
    sdc = np.array([d1, 1.0/B, B])
    bare_eval = eval_from_mats(U_eff, D_eff, L_eff, Unu, r21, tgt_16, 1.0)[2]
    s10_only  = eval_from_mats((s10[:,None]*s10[None,:])*U_eff, s10[:,None]*D_eff, s10[:,None]*L_eff, Unu, r21, tgt_16, tb)[2]

    # Geometric / algebraic s10 & xi_u law checks on 10p (cl=0, d1=c25, free B, tb, M2, au, ad, c25)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')
    law_rows = []
    # Reference 9p_A (cl=0, d1=c25, cd=-1/M1 -> 8p_A): [M1, M2, B, xiu, tb, au, ad, c25]
    base_p0 = [M2, B, xiu, tb, au_pi, ad_pi, c25]
    lo = [10, 4, 4, 1.5, -1, -1, 0.2]; hi = [40, 20, 30, 8.0, 1, 1, 0.9]
    laws = [
        ('M1 = phi^2 * M2^2', lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
        ('M1 = lam38^3.5 * M2^2', lambda p: bld((LAM38**3.5)*(p[0]**2), p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
        ('M1 = 2.6 * M2^2', lambda p: bld(2.6*(p[0]**2), p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
        ('M1 = 56 * M2', lambda p: bld(56.0*p[0], p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
        ('M1 = 55.5 * M2', lambda p: bld(55.5*p[0], p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
        ('M1 = M2^2.31', lambda p: bld(p[0]**2.31, p[0], p[6], p[1], p[2], p[3], p[4], p[5], p[6])),
    ]
    for lnm, lfn in laws:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, base_p0, lo, hi, lfn, SIGMA17_PDG, 400)
        law_rows.append({'law': lnm, 'k': rc['k'], 'chi2': round(rc['chi2'], 3),
                         'chi2_dof': round(rc['chi2']/rc['dof'], 3), 'max17': round(rc['max17'], 4),
                         'M1': rc['phys'][0], 'M2': rc['phys'][1]})

    # Also test M2 = kappa_m1 = 20.47936 (free M1) & xi_u = 2*M2/3
    km1 = 9.0 + 8.0*math.cos(2*math.pi/30.0) + 4.0*math.cos(4*math.pi/30.0)
    rc_km1 = _fit_tie_model(ts, B0s, Msss, tgt_16, [M1, B, xiu, tb, au_pi, ad_pi, c25],
                            [500, 4, 4, 1.5, -1, -1, 0.2], [2500, 20, 30, 8, 1, 1, 0.9],
                            lambda p: bld(p[0], km1, p[6], p[1], p[2], p[3], p[4], p[5], p[6]), SIGMA17_PDG, 400)
    law_rows.append({'law': f'M2=kappa_m1({km1:.4f})', 'k': rc_km1['k'], 'chi2': round(rc_km1['chi2'], 3),
                     'chi2_dof': round(rc_km1['chi2']/rc_km1['dof'], 3), 'max17': round(rc_km1['max17'], 4),
                     'M1': rc_km1['phys'][0], 'M2': km1})
    rc_xiu = _fit_tie_model(ts, B0s, Msss, tgt_16, [M1, M2, B, tb, au_pi, ad_pi, c25],
                            [500, 10, 4, 1.5, -1, -1, 0.2], [2500, 40, 20, 8, 1, 1, 0.9],
                            lambda p: bld(p[0], p[1], p[6], p[2], (2/3)*p[1], p[3], p[4], p[5], p[6]), SIGMA17_PDG, 400)
    law_rows.append({'law': 'xi_u = 2*M2/3', 'k': rc_xiu['k'], 'chi2': round(rc_xiu['chi2'], 3),
                     'chi2_dof': round(rc_xiu['chi2']/rc_xiu['dof'], 3), 'max17': round(rc_xiu['max17'], 4),
                     'M1': rc_xiu['phys'][0], 'M2': rc_xiu['phys'][1]})

    return {'worker': 'w5', 'time': round(time.time()-t0, 2),
            'bare_spectra': {'U_tree': anat(U5[:3,:3]), 'U_sch': anat(U_sch), 'U_eff': anat(U_eff),
                             'D_eff': anat(D_eff), 'L_eff': anat(L_eff)},
            'bare_no_s10_sdc_16obs': [round(float(x), 4) for x in bare_eval],
            's10_only_no_sdc_16obs': [round(float(x), 4) for x in s10_only],
            's10_law_rows': law_rows}

# ==============================================================================
# WORKER 6: Single-Scale Backward RGE M_t Audit of Tied 8p, 7p, 6p, 5p Champions
# ==============================================================================
def w6_full_M_t_absolute_audit_of_tied_6p_5p_champions():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    _, mMt_ref, _ = compute_msbar_at_MZ_Mt()
    V_ref = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
    vtd_vts_ref = float(abs(V_ref[2, 0]) / abs(V_ref[2, 1]))
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')

    champs = [
        ('7p_A', [p11[0], p11[1], p11[4], p11[5], p11[6], p11[7], p11[8]],
         [500,10,4,1.5,-1,-1,0.2], [2500,40,30,8,1,1,0.9],
         lambda p: bld(p[0], p[1], p[6], LAM38_P6/p[6], p[2], p[3], p[4], p[5], p[6])),
        ('6p_A', [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
         [500,10,4,-1,-1,0.2], [2500,40,30,1,1,0.9],
         lambda p: bld(p[0], p[1], p[5], LAM38_P6/p[5], p[2], math.pi, p[3], p[4], p[5])),
        ('5p_A', [p11[1], p11[4], p11[6], p11[7], p11[8]],
         [10,4,-1,-1,0.2], [40,30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[4], LAM38_P6/p[4], p[1], math.pi, p[2], p[3], p[4])),
    ]

    reports = []
    for nm, p0, lo, hi, fn in champs:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, SIGMA17_PDG, 480)
        M1, M2, d1, B, xiu, tb, au_pi, ad_pi, c25, cd = rc['phys']
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        U10, Unu, r21, evn = rn
        v0 = U10[:, 0]; vd = v0 + cd*U10[:, 8]; vd /= la.norm(vd)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
        s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([d1, 1.0/B, B])
        a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi-ad_pi)*math.pi]
        Uc = (s10[:, None]*s10[None, :])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:, None]*sdc[None, :])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:, None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])

        sc_all = yt_16 / (la.svd(Uc, compute_uv=False)[0] * tb)
        Yu_uv, Yd_uv, Ye_uv = Uc * tb * sc_all, Dc * sc_all, (Lc * sc_all).conj().T
        scale_eV2 = NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0])
        mnu_eV = np.sqrt(np.maximum(0.0, evn * scale_eV2))
        kap_uv = Unu.conj() @ np.diag(mnu_eV) @ Unu.conj().T

        _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = _run_sm_rge(
            g1_16, g2_16, g3_16, Yu_uv, Yd_uv, Ye_uv, kap_uv, 1e16, MT_POLE, True, 220, lam_16
        )
        pr16_uv = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb)[2]
        pr_Mt = _extract_tgt(Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, VEW_VAL, VEW_VAL)
        ref_r = np.array([mMt_ref['c']/mMt_ref['u'], mMt_ref['t']/mMt_ref['c'], mMt_ref['s']/mMt_ref['d'], mMt_ref['b']/mMt_ref['s'],
                          mMt_ref['mu']/mMt_ref['e'], mMt_ref['tau']/mMt_ref['mu'], mMt_ref['b']/mMt_ref['t'], mMt_ref['tau']/mMt_ref['b'],
                          NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], NUFIT24['J'],
                          NUFIT24['s2_12'], NUFIT24['s2_23'], NUFIT24['s2_13'], NUFIT24['dm2_21']/NUFIT24['dm2_31']])
        rge_chk = float(np.max(np.abs((pr_Mt / ref_r) / (pr16_uv / tgt_16) - 1.0)))
        assert rge_chk < 0.005, (nm, rge_chk)

        eu, Uu_m = np.linalg.eigh(0.5*(Yu_Mt@Yu_Mt.conj().T+(Yu_Mt@Yu_Mt.conj().T).conj().T))
        ed, Ud_m = np.linalg.eigh(0.5*(Yd_Mt@Yd_Mt.conj().T+(Yd_Mt@Yd_Mt.conj().T).conj().T))
        el = np.linalg.eigvalsh(0.5*(Ye_Mt@Ye_Mt.conj().T+(Ye_Mt@Ye_Mt.conj().T).conj().T))
        mU = np.sqrt(np.maximum(eu, 0.))*VEW_VAL*1000.; mD = np.sqrt(np.maximum(ed, 0.))*VEW_VAL*1000.; mL = np.sqrt(np.maximum(el, 0.))*VEW_VAL*1000.
        V_Mt = Uu_m.conj().T @ Ud_m
        vtd_vts = float(abs(V_Mt[2,0])/abs(V_Mt[2,1]))

        abs_pcts = {q: round((float(mv)/float(mMt_ref[q]) - 1)*100, 3) for q, mv in
                    [('u',mU[0]),('c',mU[1]),('t',mU[2]),('d',mD[0]),('s',mD[1]),('b',mD[2]),('e',mL[0]),('mu',mL[1]),('tau',mL[2])]}
        comp_pcts = {
            't/u': round((mU[2]/mU[0]/(mMt_ref['t']/mMt_ref['u'])-1)*100, 3),
            'b/d': round((mD[2]/mD[0]/(mMt_ref['b']/mMt_ref['d'])-1)*100, 3),
            'tau/e': round((mL[2]/mL[0]/(mMt_ref['tau']/mMt_ref['e'])-1)*100, 3),
            't/e': round((mU[2]/mL[0]/(mMt_ref['t']/mMt_ref['e'])-1)*100, 3),
            'c/s': round((mU[1]/mD[1]/(mMt_ref['c']/mMt_ref['s'])-1)*100, 3),
            '|Vtd/Vts|': round((vtd_vts/vtd_vts_ref - 1)*100, 3),
        }
        reports.append({
            'model': nm, 'k': rc['k'], 'dof': rc['dof'],
            'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/rc['dof'], 3),
            'max_abs_mass_pct': round(max(abs(v) for v in abs_pcts.values()), 3),
            'max_compound_pct': round(max(abs(v) for v in comp_pcts.values()), 3),
            'abs_pcts': abs_pcts, 'comp_pcts': comp_pcts,
            'pulls': {NAMES17[i]: f"{rc['pulls'][i]:+.2f}s" for i in range(17)},
        })
    return {'worker': 'w6', 'time': round(time.time()-t0, 2), 'reports': reports}

# ==============================================================================
# WORKER 7: 12-Universe Null Control for Tied 7p_A, 6p_A, 5p_A
# ==============================================================================
def w7_null_control_for_tied_7p_6p_5p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 450, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')
    rng = np.random.default_rng(2059)

    def eval_tied(tgt_u, dck_u):
        out_u = {}
        for nm, p0, lo, hi, fn in [
            ('7p_A', [p11[0], p11[1], p11[4], p11[5], p11[6], p11[7], p11[8]],
             [500,10,4,1.5,-1,-1,0.2], [2500,40,30,8,1,1,0.9],
             lambda p: bld(p[0], p[1], p[6], LAM38_P6/p[6], p[2], p[3], p[4], p[5], p[6])),
            ('6p_A', [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
             [500,10,4,-1,-1,0.2], [2500,40,30,1,1,0.9],
             lambda p: bld(p[0], p[1], p[5], LAM38_P6/p[5], p[2], math.pi, p[3], p[4], p[5])),
            ('5p_A', [p11[1], p11[4], p11[6], p11[7], p11[8]],
             [10,4,-1,-1,0.2], [40,30,1,1,0.9],
             lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[4], LAM38_P6/p[4], p[1], math.pi, p[2], p[3], p[4])),
        ]:
            def rv(pv):
                rn, ex9, a3, mm, _ = fn(pv)
                _, f16, pr16, dck, _ = eval_exps(ts, rn, ex9, a3, tgt_u, mm)
                if np.max(f16) > 1e6: return np.ones(17)*5.0
                dt = math.log(dck/dck_u) if dck > 5 else -5.0-(5-dck)/50
                return np.append(np.log(np.maximum(pr16/tgt_u, 1e-12)), dt) / SIGMA17_PDG
            opt = least_squares(rv, p0, bounds=(lo, hi), max_nfev=240)
            out_u[nm] = round(float(np.sum(rv(opt.x)**2)), 2)
        return out_u

    summary = {'nature': eval_tied(tgt_16, NUFIT24['d_ckm'])}
    for btag, amp in [('fake_pm15pct', 0.15), ('fake_pm30pct', 0.30)]:
        trials = []
        for _ in range(6):
            m = np.exp(rng.uniform(-amp, amp, size=17))
            trials.append(eval_tied(tgt_16 * m[:16], float(NUFIT24['d_ckm'] * m[16])))
        summary[btag] = {
            k: [round(min(t[k] for t in trials), 2), round(float(np.median([t[k] for t in trials])), 2), round(max(t[k] for t in trials), 2)]
            for k in ('7p_A', '6p_A', '5p_A')
        }
    return {'worker': 'w7', 'time': round(time.time()-t0, 2), 'summary': summary}

# ==============================================================================
# WORKER 8: 70-Digit Verification of Tied 7p_A, 6p_A, 5p_A Champions
# ==============================================================================
def w8_70digit_certification_of_tied_champions():
    t0 = time.time()
    import mpmath as mp
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    env = build_mp70_env()
    mp.mp.dps = 70
    c = lambda M: mp.matrix([[mp.conj(M[i, j]) for j in range(8)] for i in range(8)])
    B8 = env['B8_SYM']
    Hu_m = c(B8['25'] - (mp.mpf(1)/3)*B8['18'])
    Hd_m = c(B8['38'] + (mp.mpf(1)/8)*B8['25'])
    Hl_m = c(B8['25'])

    r11 = fit_tier1_mode(ts, B0s, Msss, tgt_16, '11p_G10', NUFIT24['d_ckm'], 500, weights=SIGMA17_PDG)
    p11 = res_to_phys11(r11)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')

    champs = [
        ('7p_A', [p11[0], p11[1], p11[4], p11[5], p11[6], p11[7], p11[8]],
         [500,10,4,1.5,-1,-1,0.2], [2500,40,30,8,1,1,0.9],
         lambda p: bld(p[0], p[1], p[6], LAM38_P6/p[6], p[2], p[3], p[4], p[5], p[6])),
        ('6p_A', [p11[0], p11[1], p11[4], p11[6], p11[7], p11[8]],
         [500,10,4,-1,-1,0.2], [2500,40,30,1,1,0.9],
         lambda p: bld(p[0], p[1], p[5], LAM38_P6/p[5], p[2], math.pi, p[3], p[4], p[5])),
        ('5p_A', [p11[1], p11[4], p11[6], p11[7], p11[8]],
         [10,4,-1,-1,0.2], [40,30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[4], LAM38_P6/p[4], p[1], math.pi, p[2], p[3], p[4])),
    ]

    certs = []
    for label, p0, lo, hi, fn in champs:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, SIGMA17_PDG, 480)
        # Round independent continuous params cleanly so f64 & mp70 apply IDENTICAL exact tie formulas
        M1_f, M2_f, d1_f, B_f, xiu_f, tb_f, au_f, ad_f, c25_f, cd_f = rc['phys']
        ex9_r = [round(float(v), 7) for v in rc['ex9']]
        a_pi_r = [round(float(a/math.pi), 7) for a in rc['a3']]
        c25_r = round(float(c25_f), 7)
        cd_r = round(float(cd_f), 7)

        rn_f = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25_r})
        _, f16_f, pr16_f, dck_f, _ = eval_exps(ts, rn_f, ex9_r, [v*math.pi for v in a_pi_r], tgt_16, (8, cd_r, 0.0))
        m17_f, _ = score17(f16_f, dck_f, NUFIT24['d_ckm'])

        Hnu_m = c(B8['38'] + mp.mpf(str(c25_r))*B8['25'])
        p70, facs70, _, dc70, dp70, Js70, col_inv = eval_mp70_vecs(
            env, Hu_m, Hd_m, Hl_m, Hnu_m, ex9_r, a_pi_r, tgt_16,
            cd=mp.mpf(str(cd_r)), cl=0.0, km=8, check_c2=True
        )
        m17_70, _ = score17(np.array(facs70), dc70, NUFIT24['d_ckm'])
        rel_diff = max(abs(float(p70[i]) - pr16_f[i]) / max(abs(pr16_f[i]), 1e-30) for i in range(16))
        rel_diff = max(rel_diff, abs(dc70 - dck_f)/dck_f)
        assert rel_diff < 1e-7, f"{label}: 70dps mismatch {rel_diff}"
        assert float(col_inv) < 1e-60, f"{label}: color_inv {col_inv}"
        certs.append({
            'label': label, 'k': rc['k'], 'chi2': round(rc['chi2'], 3),
            'c25': c25_r, 'cd': cd_r, 'max17_f64': round(m17_f, 5), 'max17_mp70': round(m17_70, 5),
            'max_rel_diff_mp70_vs_f64': f"{rel_diff:.2e}", 'color_rel_diff_70dps': col_inv,
            'd_ckm_70dps': dc70, 'J_ckm_35dps': Js70,
        })
    return {'worker': 'w8', 'time': round(time.time()-t0, 2), 'certs': certs}

# ==============================================================================
# MAIN: Run all 8 workers in parallel across 8 P-cores
# ==============================================================================
def main():
    t0 = time.time()
    workers = [
        w1_structural_tie_combinations_11p_to_5p,
        w2_canonical_operator_G10_zero_param_cd_test,
        w3_tower_wavefunction_metrics_on_Pc_and_Pcp,
        w4_seesaw_and_kinetic_renormalization_matrix_test,
        w5_bare_matrix_hierarchy_anatomy_and_s10_scaling,
        w6_full_M_t_absolute_audit_of_tied_6p_5p_champions,
        w7_null_control_for_tied_7p_6p_5p,
        w8_70digit_certification_of_tied_champions,
    ]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            res = fut.result()
            out[res['worker']] = res

    print(f"RUN 2059 COMPLETED IN {time.time() - t0:.2f}s")
    for k in sorted(out.keys()):
        print("=" * 80)
        print(f"=== {k} ({out[k]['time']}s) ===")
        print(json.dumps(out[k], indent=2))

if __name__ == '__main__':
    main()
