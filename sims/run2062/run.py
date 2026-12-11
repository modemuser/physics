"""Run 2062: Exponential, Rapidities, & Non-Diagonal Z_10 Leg Metric Hunt."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json
import time
import math
import warnings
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
from physics import e8, tick
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, CROSS, P10_ORD, Pcp_IDX, B_RAW,
    neu_solve_from_basis, eval_from_mats, score17,
)
from sims.run2057.run import (
    NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2061.run import REF_5P, _sym_op, _place_idxs

LN_PHI = math.log(PHI_GOLD)
FIVE_PHI3 = 5.0 * (PHI_GOLD ** 3)
TWENTYFIVE_PHI8 = 25.0 * (PHI_GOLD ** 8)
S10_REF = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], dtype=np.float64)
LN_M1_REF = math.log(REF_5P['M1'])
LN_M2_REF = math.log(REF_5P['M2'])
RLOG_EXACT = LN_M1_REF / LN_M2_REF  # 2 + 2*ln(phi)/ln(M2) = 2.3151724...


def fg_ord(N):
    """Bipartite reflection order FG(N) matching run1700."""
    fn = [i for i in range(1, N + 1) if i in (2, 3) or (i >= 5 and i % 2 == 1)]
    gn = [i for i in range(1, N + 1) if i not in fn]
    return fn + gn


def build_raw_5pA_blocks(ts, B0s, Msss, c25, M1_eff=None):
    """Return raw 3x3 Schur-subtracted blocks and neutrino data at given c25."""
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    cd_val = -1.0 / (REF_5P['M1'] if M1_eff is None else M1_eff)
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
    return U5[:3, :3], U_sch, D5[:3, :3], D_sch, L5[:3, :3], L_sch, Unu, r21


def eval_z10(ts, B0s, Msss, tgt, c25, Z10, sdc, xiu, a3, tb=math.pi,
             use_inv_M1=True, uc_mode='ZUZ'):
    """Evaluate 17 observables for an arbitrary 3x3 (or 3-vector) Z10 leg metric."""
    Z10 = np.asarray(Z10, dtype=np.complex128)
    if Z10.ndim == 1:
        Z10 = np.diag(Z10)
    sv_z = la.svdvals(Z10)
    min_sv = float(np.min(sv_z))
    if min_sv < 1e-12:
        return None
    M1_eff = (1.0 / min_sv) if use_inv_M1 else REF_5P['M1']

    blks = build_raw_5pA_blocks(ts, B0s, Msss, c25, M1_eff)
    if blks is None:
        return None
    U33, U_sch, D33, D_sch, L33, L_sch, Unu, r21 = blks

    U_raw = U33 - xiu * np.exp(1j * a3[0]) * U_sch
    D_raw = D33 - np.exp(1j * a3[1]) * D_sch
    L_raw = L33 - np.exp(1j * a3[2]) * L_sch

    Uc = (Z10 @ U_raw @ Z10) if uc_mode == 'ZUZ' else (Z10 @ U_raw @ Z10.T)
    Dc = Z10 @ D_raw @ np.diag(np.asarray(sdc, dtype=np.complex128))
    Lc = Z10 @ L_raw

    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tb)
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm


def fit_4p_with_z10(ts, B0s, Msss, tgt, Z10, uc_mode='ZUZ', max_nfev=120):
    """Optimize [xi_u, c25, au_pi, ad_pi] with Z10 fixed and rest at 5p_A ties."""
    def rv(p):
        sdc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], dtype=np.float64)
        a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
        out = eval_z10(ts, B0s, Msss, tgt, p[1], Z10, sdc, p[0], a3, math.pi, True, uc_mode)
        return out[2] if out is not None else np.ones(17) * 50.0

    opt = least_squares(
        rv,
        [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi']],
        bounds=([0.5, 0.1, -1.0, -1.0], [80.0, 0.9, 1.0, 1.0]),
        max_nfev=max_nfev,
    )
    sdc = np.array([opt.x[1], opt.x[1] / LAM38_P6, LAM38_P6 / opt.x[1]], dtype=np.float64)
    a3 = [opt.x[2] * math.pi, opt.x[3] * math.pi, (-opt.x[2] - opt.x[3]) * math.pi]
    ev = eval_z10(ts, B0s, Msss, tgt, opt.x[1], Z10, sdc, opt.x[0], a3, math.pi, True, uc_mode)
    return ev, opt.x


def old_copy_idxs(roots, copies=(1, 2, 3)):
    """Indices in d8['ROOTS'] matching old-label copies 1, 2, 3."""
    d8 = nl.d8
    return [[nl.INDEX[r] for r in roots if d8['OLD'][r].generation == c] for c in copies]


def build_place_quantities(ord_mode='std'):
    """Build native place quantities (3-vectors) on Pc={1,2,3} and old-label copies (1,2,3)."""
    d8 = nl.d8
    R8 = d8['R_ARR']
    sym_op, _ = _sym_op()
    vecs = {}

    idx_tick = {
        'QU': _place_idxs(d8['QUc'][0], Pc),
        'UC': _place_idxs(d8['UCc'][0], Pc),
        'EC': _place_idxs(d8['EC'], Pc),
        'QD': _place_idxs(d8['QDc'][0], Pc),
        'LM': _place_idxs(d8['LM'], [('2', '3'), ('1', '3'), ('1', '2')]),
        'DC': _place_idxs(d8['DCc'][0], [('2', '3'), ('1', '3'), ('1', '2')]),
    }
    idx5_tick = {
        'QU5': _place_idxs(d8['QUc'][0], Pc + list(P0)),
        'UC5': _place_idxs(d8['UCc'][0], Pc + list(P0)),
        'EC5': _place_idxs(d8['EC'], Pc + list(P0)),
        'QD5': _place_idxs(d8['QDc'][0], Pc + list(P0)),
    }

    # Old-label 10-plet matter pools (copies 1, 2, 3)
    old_u = [r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'u' and d8['OLD'][r].generation in (1, 2, 3)]
    old_uc = [r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'u^c' and d8['OLD'][r].generation in (1, 2, 3)]
    old_ec = [r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'e^c' and d8['OLD'][r].generation in (1, 2, 3)]
    idx_old = {
        'old_u': old_copy_idxs(old_u),
        'old_uc': old_copy_idxs(old_uc),
        'old_ec': old_copy_idxs(old_ec),
    }

    def add_scalar_arr(name, arr, include_log=True):
        for snm, idxs in idx_tick.items():
            v = np.array([float(np.mean(arr[ii])) for ii in idxs], dtype=np.float64)
            vecs[f'{name}_{snm}'] = v
            if include_log and np.all(v > 1e-12):
                vecs[f'ln({name})_{snm}'] = np.log(v)
        for snm, idxs in idx_old.items():
            v = np.array([float(np.mean(arr[ii])) for ii in idxs], dtype=np.float64)
            vecs[f'{name}_{snm}'] = v
            if include_log and np.all(v > 1e-12):
                vecs[f'ln({name})_{snm}'] = np.log(v)

    # 1. E38 Mercator modem quantities (raw + W10-symmetrized)
    _, PW = _sym_op()
    PW2 = PW @ PW
    sym_vec = lambda x: (x + PW.T @ x + PW2.T @ x) / 3.0
    a_raw, w_raw, u_raw = nl.A38, nl.W38, nl.ORB_U
    a_sym, w_sym = sym_vec(a_raw), sym_vec(w_raw)
    u_sym = w_sym - a_sym

    for tag, a, w, u in [('raw', a_raw, w_raw, u_raw), ('sym', a_sym, w_sym, u_sym)]:
        phi_v = np.arctanh(np.clip(u, -0.999999, 0.999999))
        N_v = (1.0 - u) / np.maximum(1e-12, 1.0 + u)
        add_scalar_arr(f'phi_orb_{tag}', phi_v)
        add_scalar_arr(f'u_orb_{tag}', u)
        add_scalar_arr(f'alpha_orb_{tag}', a)
        add_scalar_arr(f'omega_orb_{tag}', w)
        add_scalar_arr(f'a_over_w_{tag}', a / np.maximum(1e-12, w))
        add_scalar_arr(f'N_orb_{tag}', N_v)
        add_scalar_arr(f'psi2_orb_{tag}', (2.0 * w) ** 2)
        add_scalar_arr(f'sech2_orb_{tag}', 4.0 * a * w)

    # 2. Pocket projections Q_N, pocket-Mercator, & Cartan Green's forms (C_N^{-1})[:8,:8]
    ord_fn = nl.pl.std_ord if ord_mode == 'std' else fg_ord
    pocket_240 = {}
    for N, m in [(12, 3), (13, 8), (14, 5), (18, 12), (25, 18), (38, 30)]:
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        MN = nl.pl.cox_f(CN, ord_fn(N))
        Mp = np.zeros((N, N), dtype=np.float64)
        for c in nl.pl._CYCLO[m]:
            Mp = Mp @ MN + c * np.eye(N)
        _, S, Vt = np.linalg.svd(Mp)
        B = Vt[S < 1e-7]
        PR = B.T @ np.linalg.inv(B @ CN @ B.T) @ B @ CN
        Q8 = (CN @ PR)[:8, :8]
        Q240 = sym_op(R8 @ Q8 @ R8.T)
        pocket_240[f'Q{N}'] = Q240
        Q8_2 = Q8 @ (np.linalg.inv(d8['C8']) @ Q8) if N == 38 else (Q8 @ Q8)
        # Pocket Mercator
        q1 = np.diag(Q240)
        q2 = np.diag(sym_op(R8 @ Q8_2 @ R8.T))
        add_scalar_arr(f'Q{N}_diag', q1)
        if np.all(np.abs(q1) > 1e-10):
            aN = q2 / q1
            wN = 1.0 - aN
            uN = wN - aN
            add_scalar_arr(f'aN_E{N}', aN)
            add_scalar_arr(f'uN_E{N}', uN)
            if np.all(np.abs(uN) < 0.99999):
                add_scalar_arr(f'phiN_E{N}', np.arctanh(uN))

    pocket_240['Q38_K8inv2'] = sym_op(R8 @ nl.ops['Q_K8inv2'] @ R8.T)
    pocket_240['Q13_J13'] = sym_op(B_RAW['13'].real)
    pocket_240['Q18_J18'] = sym_op(B_RAW['18'].real)
    pocket_240['Q25_J25'] = sym_op(B_RAW['25'].real)

    # Cartan Green's forms (C_N^{-1})[:8,:8] and C8 (C_N^{-1})[:8,:8] C8
    for N in (10, 12, 13, 14, 18, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        GN8 = np.linalg.inv(CN)[:8, :8]
        GN_240 = sym_op(R8 @ GN8 @ R8.T)
        GD_240 = sym_op(R8 @ (d8['C8'] @ GN8 @ d8['C8']) @ R8.T)
        pocket_240[f'G_CNinv_E{N}'] = GN_240
        pocket_240[f'G_dual_E{N}'] = GD_240
        add_scalar_arr(f'G_CNinv_E{N}_diag', np.diag(GN_240))
        add_scalar_arr(f'G_dual_E{N}_diag', np.diag(GD_240))

    for nm, Om in pocket_240.items():
        for snm, idxs5 in idx5_tick.items():
            M5 = np.zeros((5, 5), dtype=np.float64)
            for a in range(5):
                for b in range(5):
                    M5[a, b] = float(np.mean(Om[np.ix_(idxs5[a], idxs5[b])]))
            M3 = 0.5 * (M5[:3, :3] + M5[:3, :3].T)
            if la.norm(M3) > 1e-12:
                ev3 = np.sort(np.abs(la.eigvalsh(M3)))
                vecs[f'{nm}_{snm}_eig'] = ev3
                if np.all(ev3 > 1e-12):
                    vecs[f'ln({nm}_{snm}_eig)'] = np.log(ev3)
            if abs(la.det(M5[3:5, 3:5])) > 1e-10:
                Ms = M3 - M5[:3, 3:5] @ la.inv(M5[3:5, 3:5]) @ M5[3:5, :3]
                Ms = 0.5 * (Ms + Ms.T)
                evs = np.sort(np.abs(la.eigvalsh(Ms)))
                vecs[f'{nm}_{snm}_sch'] = evs
                if np.all(evs > 1e-12):
                    vecs[f'ln({nm}_{snm}_sch)'] = np.log(evs)

    # 3. Coxeter billiard waves (kp, km, mu2, kp/km) for hyperbolic E_N (N=10..38)
    for N in (10, 11, 13, 14, 15, 16, 18, 20, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        TN = nl.pl.cox_f(CN, ord_fn(N))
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
            add_scalar_arr(f'E{N}_kp', kp)
            add_scalar_arr(f'E{N}_km', km)
            add_scalar_arr(f'E{N}_mu2', 2.0 * kp * km)
            add_scalar_arr(f'E{N}_kp/km', kp / np.maximum(1e-12, km))

    # 4. Seesaw G10 & B0 B0^H mapped from Pcp (12,13,23) to Pc (3,2,1)
    B0s, Msss, _ = _make_tier1_ctx()
    B0 = B0s['38'] + REF_5P['c25'] * B0s['25']
    Mss = Msss['38'] + REF_5P['c25'] * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    BB = (B0 @ B0.conj().T)[:10, :10]
    for nm, M10 in [('G10', G10), ('B0B0H', BB)]:
        M3c = M10[np.ix_([2, 1, 0], [2, 1, 0])]
        vecs[f'{nm}_Pcp_diag'] = np.abs(np.diag(M3c))
        vecs[f'ln({nm}_Pcp_diag)'] = np.log(np.maximum(1e-30, vecs[f'{nm}_Pcp_diag']))
        evc = np.sort(np.abs(la.eigvalsh(0.5 * (M3c + M3c.conj().T))))
        vecs[f'{nm}_Pcp_eig'] = evc
        vecs[f'ln({nm}_Pcp_eig)'] = np.log(np.maximum(1e-30, evc))

    return vecs


# ==============================================================================
# WORKER 1: Task (a) Part 1 — Log-ratio & Single-Quantity Exponential Hunt
# ==============================================================================
def w1_log_ratio_and_exp_origin():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    sdc_ref = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], dtype=np.float64)
    a3_ref = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]

    vecs_std = build_place_quantities('std')
    vecs_fg = build_place_quantities('fg')

    # Compare std vs fg invariance
    max_ord_diff = 0.0
    for k, v in vecs_std.items():
        if k in vecs_fg:
            d = float(np.max(np.abs(v - vecs_fg[k])))
            if d > max_ord_diff:
                max_ord_diff = d

    hits_exact = []  # R_log near 2.3151724
    hits_r2 = []     # R_log near 2.000000
    for nm, v in vecs_std.items():
        if np.any(~np.isfinite(v)):
            continue
        for otag, vv in [('nat', v), ('sort', np.sort(v)), ('rev', np.sort(v)[::-1])]:
            d13 = float(vv[0] - vv[2])
            d23 = float(vv[1] - vv[2])
            if abs(d23) < 1e-10 or abs(d13) < 1e-10:
                continue
            rlog = d13 / d23
            if rlog <= 0.5:
                continue
            # Best c matching M2 (and M1) for Z10 = exp(-c*(vv - vv[2]))
            c_m2 = LN_M2_REF / d23
            z_raw = np.exp(-c_m2 * (vv - vv[2]))
            M1_p = 1.0 / z_raw[0] if z_raw[0] > 1e-12 else 1e12
            fac_e = max(M1_p / REF_5P['M1'], REF_5P['M1'] / M1_p) if M1_p < 1e10 else 1e9
            if abs(rlog - RLOG_EXACT) < 0.35:
                hits_exact.append({
                    'name': f'{nm}[{otag}]',
                    'R_log': round(rlog, 6),
                    'err_vs_2.315': round(abs(rlog - RLOG_EXACT) / RLOG_EXACT * 100.0, 3),
                    'c_for_M2': round(c_m2, 6),
                    'M1_pred': round(M1_p, 3),
                    'fac_M1': round(fac_e, 4),
                    'L': [round(float(x), 6) for x in vv],
                    'base_v': vv,
                })
            # Check R_log near 2.0 (where exp(-c*L) gives M1 = M2^2, and phi^{-2} lifts to phi^2*M2^2)
            if abs(rlog - 2.0) < 0.25:
                z_phi = np.array([z_raw[0] / (PHI_GOLD ** 2), z_raw[1], 1.0], dtype=np.float64)
                M1_phi = 1.0 / z_phi[0] if z_phi[0] > 1e-12 else 1e12
                fac_phi = max(M1_phi / REF_5P['M1'], REF_5P['M1'] / M1_phi) if M1_phi < 1e10 else 1e9
                hits_r2.append({
                    'name': f'{nm}[{otag}]',
                    'R_log': round(rlog, 6),
                    'err_vs_2.0': round(abs(rlog - 2.0) / 2.0 * 100.0, 3),
                    'c_for_M2': round(c_m2, 6),
                    'M1_with_phi2': round(M1_phi, 3),
                    'fac_M1_phi2': round(fac_phi, 4),
                    'L': [round(float(x), 6) for x in vv],
                    'base_v': vv,
                })

    hits_exact.sort(key=lambda d: abs(d['R_log'] - RLOG_EXACT))
    hits_r2.sort(key=lambda d: abs(d['R_log'] - 2.0))

    # Evaluate top candidates directly in SIGMA17_PDG (4p locked c_for_M2, and 5p optimizing c too)
    e2e = []
    seen = set()
    for tag, pool, use_phi in [('exact_R2.315', hits_exact, False), ('R2.0_plus_phi2', hits_r2, True)]:
        cnt = 0
        for h in pool:
            bnm = h['name'].split('[')[0]
            if bnm in seen and cnt >= 6:
                continue
            if cnt >= 10:
                break
            seen.add(bnm)
            cnt += 1
            vv = h['base_v']
            c0 = h['c_for_M2']
            phi_vec = np.array([PHI_GOLD ** (-2), 1.0, 1.0], dtype=np.float64) if use_phi else np.ones(3)
            z0 = np.exp(-c0 * (vv - vv[2])) * phi_vec
            ev_raw = eval_z10(ts, B0s, Msss, tgt_16, REF_5P['c25'], z0, sdc_ref, REF_5P['xi_u'], a3_ref)
            ev_4p, x4 = fit_4p_with_z10(ts, B0s, Msss, tgt_16, z0, max_nfev=90)

            # 5-param fit optimizing c too
            def rv5(p):
                z = np.exp(-p[4] * (vv - vv[2])) * phi_vec
                sdc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], dtype=np.float64)
                a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
                out = eval_z10(ts, B0s, Msss, tgt_16, p[1], z, sdc, p[0], a3)
                return out[2] if out is not None else np.ones(17) * 50.0

            o5 = least_squares(
                rv5,
                [x4[0], x4[1], x4[2], x4[3], c0],
                bounds=([0.5, 0.1, -1.0, -1.0, -50.0 * abs(c0) - 1.0],
                        [80.0, 0.9, 1.0, 1.0, 50.0 * abs(c0) + 1.0]),
                max_nfev=120,
            )
            chi2_5p = float(np.sum(rv5(o5.x) ** 2))
            e2e.append({
                'class': tag,
                'name': h['name'],
                'R_log': h['R_log'],
                'c_M2': round(c0, 5),
                'chi2_raw': round(ev_raw[0], 2) if ev_raw else 1e9,
                'chi2_4p': round(ev_4p[0], 2) if ev_4p else 1e9,
                'max17_4p': round(ev_4p[1], 4) if ev_4p else 1e9,
                'chi2_5p_free_c': round(chi2_5p, 2),
                'c_opt': round(float(o5.x[4]), 5),
            })

    # Order comparison (std_ord vs fg_ord vs rev_ord) on top R_log hits & exact 17-pull audit
    def rev_ord(N):
        return list(range(N, 0, -1))

    def _raw_kp_km_vec(N, ord_fn):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        TN = nl.pl.cox_f(CN, ord_fn(N))
        evN, VN = np.linalg.eig(TN)
        im = int(np.argmax(evN.real))
        lamN = float(evN[im].real)
        inm = int(np.argmin(np.abs(evN - 1.0 / lamN)))
        vp, vm = VN[:, im].real, VN[:, inm].real
        vm = vm / float(vp @ CN @ vm)
        kp_v, km_v = (CN @ vm)[:8], (CN @ vp)[:8]
        if float(nl.d8['R_ARR'][0] @ kp_v) < 0:
            kp_v, km_v = -kp_v, -km_v
        return np.abs(nl.d8['R_ARR'] @ kp_v), np.abs(nl.d8['R_ARR'] @ km_v), lamN

    order_audit = {}
    d8 = nl.d8
    idx_check = {
        'QU': _place_idxs(d8['QUc'][0], Pc),
        'UC': _place_idxs(d8['UCc'][0], Pc),
        'EC': _place_idxs(d8['EC'], Pc),
        'old_u': old_copy_idxs([r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'u' and d8['OLD'][r].generation in (1, 2, 3)]),
    }
    for onm, ofn in [('std', nl.pl.std_ord), ('fg', fg_ord), ('rev', rev_ord)]:
        kp18, km18, lam18 = _raw_kp_km_vec(18, ofn)
        kp10, km10, lam10 = _raw_kp_km_vec(10, ofn)
        rec = {'lam18': round(lam18, 8), '1+lam18': round(1.0 + lam18, 8)}
        for snm, idxs in idx_check.items():
            v_kp = [float(np.mean(kp18[ii])) for ii in idxs]
            v_km = [float(np.mean(km18[ii])) for ii in idxs]
            v_l10 = [math.log(float(np.mean(kp10[ii]))) for ii in idxs]
            r_kp = (v_kp[0] - v_kp[2]) / (v_kp[1] - v_kp[2]) if abs(v_kp[1] - v_kp[2]) > 1e-12 else None
            r_km = (v_km[0] - v_km[2]) / (v_km[1] - v_km[2]) if abs(v_km[1] - v_km[2]) > 1e-12 else None
            r_l10 = (v_l10[0] - v_l10[2]) / (v_l10[1] - v_l10[2]) if abs(v_l10[1] - v_l10[2]) > 1e-12 else None
            rec[snm] = {
                'kp18_nat': [round(x, 6) for x in v_kp],
                'R_kp18_nat': round(r_kp, 6) if r_kp is not None else None,
                'km18_nat': [round(x, 6) for x in v_km],
                'R_km18_nat': round(r_km, 6) if r_km is not None else None,
                'R_ln_kp10_nat': round(r_l10, 6) if r_l10 is not None else None,
            }
        order_audit[onm] = rec

    # Detailed 17-observable pull breakdown for E18_kp_QU[rev] (c_M2 vs c_opt)
    vv_e18 = vecs_std['E18_kp_QU'][::-1]  # [3.150237, 2.018496, 1.158454]
    c0_e18 = LN_M2_REF / float(vv_e18[1] - vv_e18[2])
    def _rv5_e18(p):
        z = np.exp(-p[4] * (vv_e18 - vv_e18[2]))
        sdc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], dtype=np.float64)
        a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
        out = eval_z10(ts, B0s, Msss, tgt_16, p[1], z, sdc, p[0], a3)
        return out[2] if out is not None else np.ones(17) * 50.0
    o5_e18 = least_squares(_rv5_e18, [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi'], c0_e18],
                           bounds=([0.5, 0.1, -1.0, -1.0, 0.1], [80.0, 0.9, 1.0, 1.0, 20.0]), max_nfev=150)
    z_e18_opt = np.exp(-o5_e18.x[4] * (vv_e18 - vv_e18[2]))
    ev_e18_opt = eval_z10(
        ts, B0s, Msss, tgt_16, o5_e18.x[1], z_e18_opt,
        [o5_e18.x[1], o5_e18.x[1] / LAM38_P6, LAM38_P6 / o5_e18.x[1]],
        o5_e18.x[0], [o5_e18.x[2] * math.pi, o5_e18.x[3] * math.pi, (-o5_e18.x[2] - o5_e18.x[3]) * math.pi]
    )
    e18_detail = {
        'c_opt': round(float(o5_e18.x[4]), 6),
        'M1_opt': round(1.0 / float(z_e18_opt[0]), 4),
        'M2_opt': round(1.0 / float(z_e18_opt[1]), 4),
        'M1/M2^2_opt': round((1.0 / float(z_e18_opt[0])) / ((1.0 / float(z_e18_opt[1])) ** 2), 6),
        'phi^2': round(PHI_GOLD ** 2, 6),
        'chi2_5p': round(ev_e18_opt[0], 4),
        'max17_5p': round(ev_e18_opt[1], 4),
        'params_xi_c25_au_ad': [round(float(x), 6) for x in o5_e18.x[:4]],
        'pulls': {NAMES17[i]: round(float(ev_e18_opt[2][i]), 3) for i in range(17)},
    }

    # Clean JSON copies without numpy arrays
    clean = lambda lst: [{k: v for k, v in d.items() if k != 'base_v'} for d in lst]
    return {
        'worker': 'w1',
        'time': round(time.time() - t0, 2),
        'n_vecs': len(vecs_std),
        'max_std_vs_fg_diff': round(max_ord_diff, 12),
        'target_Rlog': round(RLOG_EXACT, 6),
        'top12_near_2.315': clean(hits_exact[:12]),
        'top12_near_2.0': clean(hits_r2[:12]),
        'e2e_top': e2e,
        'order_audit': order_audit,
        'e18_kp_5p_detail': e18_detail,
    }


# ==============================================================================
# WORKER 2: Task (a) Part 2 — Linear/Polynomial (c, phi) across E12..E38
# ==============================================================================
def w2_multi_pocket_exp_combinations():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    vecs = build_place_quantities('std')

    # Select canonical E12, E13, E18, E25, E38 vectors on QU, UC, EC, QD (plus E38 modem)
    pool = {}
    for nm, v in vecs.items():
        if any(tag in nm for tag in ('E12', 'E13', 'E18', 'E25', 'E38', 'Q12', 'Q13', 'Q18', 'Q25', 'Q38', 'orb_sym', 'orb_raw')):
            if any(sn in nm for sn in ('_QU', '_UC', '_EC', '_QD', '_QU5', '_EC5', '_UC5')):
                if np.all(np.isfinite(v)) and (np.max(v) - np.min(v)) > 1e-8:
                    # Shift & scale invariant normalized direction u = (v - v[2]) / (v[1] - v[2]) if v[1] != v[2]
                    pool[nm] = v

    # 1. Solve exact 2-pocket linear combination a*vA + b*vB matching (ln M1, ln M2, 0)
    # Use clean subset of ~65 representative vectors
    keys = sorted(pool.keys())
    # Keep non-log base quantities + log quantities on EC, QU, UC
    rep_keys = [k for k in keys if ('_EC' in k or '_QU' in k) and 'old_' not in k][:60]
    exact_pairs = []
    target_vec = np.array([LN_M1_REF, LN_M2_REF], dtype=np.float64)

    # Known clean algebraic coefficients to test against (a, b)
    clean_nums = {
        '0': 0.0, '1': 1.0, '-1': -1.0, '2': 2.0, '-2': -2.0, '3': 3.0, '-3': -3.0,
        '4': 4.0, '-4': -4.0, '5': 5.0, '-5': -5.0, '6': 6.0, '-6': -6.0,
        '1/2': 0.5, '-1/2': -0.5, '1/3': 1/3, '-1/3': -1/3, '2/3': 2/3, '3/2': 1.5,
        'phi': PHI_GOLD, '-phi': -PHI_GOLD, '1/phi': 1.0/PHI_GOLD, '-1/phi': -1.0/PHI_GOLD,
        'phi^2': PHI_GOLD**2, '-phi^2': -(PHI_GOLD**2), 'phi^3': PHI_GOLD**3,
        'ln(phi)': LN_PHI, '2ln(phi)': 2*LN_PHI, 'pi': math.pi,
    }

    def nearest_clean_ratio(r):
        best_nm, best_err = None, 1e9
        for cn, cv in clean_nums.items():
            if cv == 0.0:
                continue
            err = abs(r - cv) / abs(cv)
            if err < best_err:
                best_err, best_nm = err, cn
        return best_nm, best_err

    for i in range(len(rep_keys)):
        vA = pool[rep_keys[i]]
        dA = np.array([vA[0] - vA[2], vA[1] - vA[2]], dtype=np.float64)
        if la.norm(dA) < 1e-10:
            continue
        for j in range(i + 1, len(rep_keys)):
            vB = pool[rep_keys[j]]
            dB = np.array([vB[0] - vB[2], vB[1] - vB[2]], dtype=np.float64)
            M = np.column_stack([dA, dB])
            if abs(la.det(M)) < 1e-8 * la.norm(dA) * la.norm(dB):
                continue
            ab = la.solve(M, target_vec)
            a, b = float(ab[0]), float(ab[1])
            if abs(a) < 1e-8 or abs(b) < 1e-8:
                continue
            if max(abs(a), abs(b)) > 20.0:
                continue
            # Check if ratio a/b or a, b individually look clean in (1, phi)
            ra_nm, ra_err = nearest_clean_ratio(a / b)
            ca_nm, ca_err = nearest_clean_ratio(a)
            cb_nm, cb_err = nearest_clean_ratio(b)
            if ra_err < 0.005 or (ca_err < 0.005 and cb_err < 0.005):
                exact_pairs.append({
                    'A': rep_keys[i], 'B': rep_keys[j],
                    'a': round(a, 6), 'b': round(b, 6),
                    'a/b': round(a / b, 6), 'clean_a/b': ra_nm, 'err_a/b_pct': round(ra_err * 100, 4),
                    'clean_a': ca_nm, 'clean_b': cb_nm,
                })

    exact_pairs.sort(key=lambda d: d['err_a/b_pct'])

    # 2. Evaluate locked small-(c, phi) combinations: L = (vA + coeff * vB) and Z10 = exp(-c_M2*(L-L3))
    e2e_locked = []
    # Also test polynomial in (phi_orb, phi) on QU, EC, UC!
    for p_entry in exact_pairs[:8]:
        vA, vB = pool[p_entry['A']], pool[p_entry['B']]
        # Lock a/b to the clean ratio!
        r_lock = clean_nums[p_entry['clean_a/b']]
        v_comb = r_lock * vA + vB
        d23 = float(v_comb[1] - v_comb[2])
        if abs(d23) < 1e-10:
            continue
        c_M2 = LN_M2_REF / d23
        z0 = np.exp(-c_M2 * (v_comb - v_comb[2]))
        if np.any(~np.isfinite(z0)) or np.min(z0) < 1e-8 or np.max(z0) > 1e8:
            continue
        z0 = z0 / np.max(z0)
        ev_4p, x4 = fit_4p_with_z10(ts, B0s, Msss, tgt_16, z0, max_nfev=100)
        e2e_locked.append({
            'combo': f"{p_entry['clean_a/b']}*({p_entry['A']}) + ({p_entry['B']})",
            'c_M2': round(c_M2, 6),
            'M1_pred': round(1.0 / float(z0[0]), 3),
            'M2_pred': round(1.0 / float(z0[1]), 3),
            'chi2_4p': round(ev_4p[0], 2) if ev_4p else 1e9,
            'max17_4p': round(ev_4p[1], 4) if ev_4p else 1e9,
        })

    # 3. Direct polynomial / (c, phi) audit on E38 Mercator phi_orb & Q38/Q25/Q18/Q13/Q12:
    # Check if Z10 = diag(exp(-c*(v-v3))) or (1 + a*v + b*phi*v) fits with clean (a,b,c)
    poly_tests = []
    for nm in ['phi_orb_sym_EC', 'phi_orb_sym_QU', 'N_orb_sym_EC', 'E38_mu2_QU', 'Q38_K8inv2_EC5_sch', 'Q25_EC5_sch']:
        if nm not in vecs:
            continue
        v = vecs[nm]
        # Solve v1, v2, v3 -> s10_ref via quadratic a0 + a1*v + a2*v^2
        Vmat = np.column_stack([np.ones(3), v, v * v])
        if abs(la.det(Vmat)) > 1e-12:
            coef = la.solve(Vmat, S10_REF)
            poly_tests.append({'vec': nm, 'poly2_coef': [round(float(x), 6) for x in coef]})

    return {
        'worker': 'w2',
        'time': round(time.time() - t0, 2),
        'n_rep_vecs': len(rep_keys),
        'n_clean_pair_hits': len(exact_pairs),
        'top15_clean_pairs': exact_pairs[:15],
        'e2e_locked_combos': e2e_locked,
        'poly2_fits_note': poly_tests,
    }


# ==============================================================================
# BUILD 3x3 HERMITIAN MATRICES K_10 ON 10 ROOTS FOR TASK (b)
# ==============================================================================
def build_3x3_K10_pool(ts, B0s, Msss):
    """Construct full non-diagonal 3x3 Hermitian K_10 matrices on Pc={1,2,3} from E8..E38."""
    d8 = nl.d8
    R8 = d8['R_ARR']
    sym_op, _ = _sym_op()
    mats = {}

    idx5_map = {
        'QU': _place_idxs(d8['QUc'][0], Pc + list(P0)),
        'UC': _place_idxs(d8['UCc'][0], Pc + list(P0)),
        'EC': _place_idxs(d8['EC'], Pc + list(P0)),
        'QD': _place_idxs(d8['QDc'][0], Pc + list(P0)),
    }

    # 1. Pocket Q_N and Cartan Green's (C_N^{-1})[:8,:8] (real symmetric -> 3x3 & 5->3 Schur)
    sym_240 = {}
    for N, (CN, MN, PR) in nl.ops['pockets'].items():
        Q8 = (CN @ PR)[:8, :8]
        sym_240[f'Q{N}'] = sym_op(R8 @ Q8 @ R8.T)
    sym_240['Q38_K8inv2'] = sym_op(R8 @ nl.ops['Q_K8inv2'] @ R8.T)
    for N in (10, 12, 13, 18, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        GN8 = np.linalg.inv(CN)[:8, :8]
        sym_240[f'CNinv_E{N}'] = sym_op(R8 @ GN8 @ R8.T)

    # 2. Complex Hermitian H_tower (H38, H25, H18, H13, Hu, Hd, Hl, Hnu)
    herm_240 = {
        'H38': B_RAW['38'],
        'H25': B_RAW['25'],
        'H18': B_RAW['18'],
        'H13': B_RAW['13'],
        'Hu': (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj(),
        'Hd': (B_RAW['38'] + 0.125 * B_RAW['25']).conj(),
        'Hl': B_RAW['25'].conj(),
        'Hnu': (B_RAW['38'] + REF_5P['c25'] * B_RAW['25']).conj(),
    }

    all_240 = {}
    for k, v in sym_240.items():
        all_240[k] = v.astype(np.complex128)
    for k, v in herm_240.items():
        all_240[k] = v.astype(np.complex128)

    for nm, Om in all_240.items():
        for snm, idxs5 in idx5_map.items():
            M5 = np.zeros((5, 5), dtype=np.complex128)
            for a in range(5):
                for b in range(5):
                    M5[a, b] = np.mean(Om[np.ix_(idxs5[a], idxs5[b])])
            M3 = 0.5 * (M5[:3, :3] + M5[:3, :3].conj().T)
            if la.norm(M3) > 1e-12:
                mats[f'{nm}_{snm}_3x3'] = M3
                # Also Gram square M3 @ M3^H (strictly PSD!)
                mats[f'{nm}_{snm}_3sq'] = 0.5 * (M5[:3, :3] @ M5[:3, :3].conj().T +
                                                 (M5[:3, :3] @ M5[:3, :3].conj().T).conj().T)
            if abs(la.det(M5[3:5, 3:5])) > 1e-10:
                Ms = M5[:3, :3] - M5[:3, 3:5] @ la.inv(M5[3:5, 3:5]) @ M5[3:5, :3]
                MsH = 0.5 * (Ms + Ms.conj().T)
                if la.norm(MsH) > 1e-12:
                    mats[f'{nm}_{snm}_sch'] = MsH

    # 3. B_0 B_0^H and G_{10} mapped from Pcp=(12,13,23) to Pc=(3,2,1) (direct 3x3 & 10->3 Schur)
    B0 = B0s['38'] + REF_5P['c25'] * B0s['25']
    Mss = Msss['38'] + REF_5P['c25'] * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    BB = 0.5 * ((B0 @ B0.conj().T)[:10, :10] + (B0 @ B0.conj().T)[:10, :10].conj().T)

    # Order indices: Pcp=[0,1,2] -> Pc=(1,2,3) via [2,1,0], rest=[3..9]
    perm10 = [2, 1, 0, 3, 4, 5, 6, 7, 8, 9]
    for nm, M10 in [('G10', G10), ('B0B0H', BB)]:
        Mp = M10[np.ix_(perm10, perm10)]
        M3 = 0.5 * (Mp[:3, :3] + Mp[:3, :3].conj().T)
        mats[f'{nm}_Pc_3x3'] = M3
        if abs(la.det(Mp[3:, 3:])) > 1e-15:
            Ms = Mp[:3, :3] - Mp[:3, 3:] @ la.inv(Mp[3:, 3:]) @ Mp[3:, :3]
            mats[f'{nm}_Pc_sch10'] = 0.5 * (Ms + Ms.conj().T)

    # 4. Also per-colour (c=0, non-W10-symmetrized) Q38, Q25, H38, H25 on QU, UC
    for nm, Om_raw in [('Q38_c0', R8 @ nl.ops['Q_K8inv'] @ R8.T),
                       ('Q25_c0', R8 @ nl.ops['Q25'] @ R8.T),
                       ('H38_c0', nl.H_BASE['K8inv'].astype(np.complex128)),
                       ('H25_c0', nl.H_BASE['25_J25'].astype(np.complex128))]:
        for snm in ('QU', 'UC'):
            idxs5 = idx5_map[snm]
            M5 = np.zeros((5, 5), dtype=np.complex128)
            for a in range(5):
                for b in range(5):
                    M5[a, b] = np.mean(Om_raw[np.ix_(idxs5[a], idxs5[b])])
            mats[f'{nm}_{snm}_3x3'] = 0.5 * (M5[:3, :3] + M5[:3, :3].conj().T)
            if abs(la.det(M5[3:5, 3:5])) > 1e-10:
                Ms = M5[:3, :3] - M5[:3, 3:5] @ la.inv(M5[3:5, 3:5]) @ M5[3:5, :3]
                mats[f'{nm}_{snm}_sch'] = 0.5 * (Ms + Ms.conj().T)

    return mats


def herm_pow_metric(K10, p):
    """Hermitian Z10 = |K10|^{-p/2} normalized so max(eig(|Z10|)) = 1."""
    ev, V = la.eigh(0.5 * (K10 + K10.conj().T))
    ae = np.abs(ev)
    if np.min(ae) < 1e-12 * np.max(ae):
        return None, None
    lam_p = ae ** (-0.5 * p)
    lam_p = lam_p / np.max(lam_p)
    Z = (V * lam_p[None, :]) @ V.conj().T
    return Z, np.sort(lam_p)


# ==============================================================================
# WORKER 3: Task (b) Part 1 — Full Non-Diagonal 3x3 Hermitian Z10 = K10^{-p/2}
# ==============================================================================
def w3_nondiag_3x3_K10_power():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    sdc_ref = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], dtype=np.float64)
    a3_ref = [REF_5P['au_pi'] * math.pi, REF_5P['ad_pi'] * math.pi, REF_5P['al_pi'] * math.pi]

    mats = build_3x3_K10_pool(ts, B0s, Msss)
    pows = (-12, -10, -8, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 8, 10, 12)

    screen = []
    for nm, K10 in mats.items():
        # Measure off-diagonal weight
        off_frac = float(la.norm(K10 - np.diag(np.diag(K10))) / max(1e-15, la.norm(K10)))
        if off_frac < 1e-6:
            continue  # skip effectively diagonal ones in non-diagonal scan
        ev, V = la.eigh(0.5 * (K10 + K10.conj().T))
        ae = np.abs(ev)
        if np.min(ae) < 1e-10 * np.max(ae):
            continue
        is_psd = bool(np.min(ev) > 0)
        for p in pows:
            lam_p = ae ** (-0.5 * p)
            lam_p /= np.max(lam_p)
            sv_s = np.sort(lam_p)
            if sv_s[0] < 1e-7 or sv_s[1] / sv_s[0] < 1.05 or sv_s[2] / sv_s[1] < 1.05:
                continue
            fac_s10 = float(max(max(sv_s[0] / S10_REF[0], S10_REF[0] / sv_s[0]),
                                max(sv_s[1] / S10_REF[1], S10_REF[1] / sv_s[1])))
            Z10 = (V * lam_p[None, :]) @ V.conj().T
            ev_raw = eval_z10(ts, B0s, Msss, tgt_16, REF_5P['c25'], Z10, sdc_ref, REF_5P['xi_u'], a3_ref)
            if ev_raw is None:
                continue
            screen.append({
                'name': nm, 'p': p, 'is_psd': is_psd, 'off_frac': round(off_frac, 4),
                'fac_s10_eig': round(fac_s10, 4),
                'chi2_5pA': round(ev_raw[0], 2),
                'max17_5pA': round(ev_raw[1], 4),
                'Z10': Z10, 'sv_s': sv_s,
            })

    # Pick top 12 by raw chi2_5pA AND top 12 by fac_s10_eig (deduplicated)
    by_chi2 = sorted(screen, key=lambda d: d['chi2_5pA'])[:12]
    by_fac = sorted(screen, key=lambda d: d['fac_s10_eig'])[:12]
    chosen, seen = [], set()
    for d in by_chi2 + by_fac:
        key = (d['name'], d['p'])
        if key not in seen:
            seen.add(key)
            chosen.append(d)

    # Run 4-param optimization [xi_u, c25, au, ad] for non-diag Z10 AND sorted-diag Z10
    results_opt = []
    for d in chosen[:18]:
        Z10 = d['Z10']
        sv_s = d['sv_s']
        ev4_nd, x4_nd = fit_4p_with_z10(ts, B0s, Msss, tgt_16, Z10, 'ZUZ', max_nfev=100)
        ev4_dg, x4_dg = fit_4p_with_z10(ts, B0s, Msss, tgt_16, np.diag(sv_s), 'ZUZ', max_nfev=100)
        ev4_zut = None
        if np.max(np.abs(Z10.imag)) > 1e-8:
            ev4_zut, _ = fit_4p_with_z10(ts, B0s, Msss, tgt_16, Z10, 'ZUZT', max_nfev=80)
        results_opt.append({
            'name': d['name'], 'p': d['p'], 'is_psd': d['is_psd'],
            'off_frac': d['off_frac'],
            'fac_s10_eig': d['fac_s10_eig'],
            'eigs_Z10': [round(float(x), 7) for x in sv_s],
            'chi2_5pA_nondiag': d['chi2_5pA'],
            'chi2_4p_nondiag': round(ev4_nd[0], 2) if ev4_nd else 1e9,
            'max17_4p_nondiag': round(ev4_nd[1], 4) if ev4_nd else 1e9,
            'chi2_4p_sortdiag': round(ev4_dg[0], 2) if ev4_dg else 1e9,
            'max17_4p_sortdiag': round(ev4_dg[1], 4) if ev4_dg else 1e9,
            'chi2_4p_ZUZT': round(ev4_zut[0], 2) if ev4_zut else None,
        })

    results_opt.sort(key=lambda r: r['chi2_4p_nondiag'])
    return {
        'worker': 'w3',
        'time': round(time.time() - t0, 2),
        'n_mats': len(mats),
        'n_screened': len(screen),
        'top_results': results_opt,
    }


# ==============================================================================
# WORKER 4: Task (b) Part 2 — Non-Diagonal Matrix Exp & Continuous-p/2-Mat Hunt
# ==============================================================================
def w4_nondiag_3x3_exp_and_cont():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    mats = build_3x3_K10_pool(ts, B0s, Msss)

    # Select diverse representative matrices across Q_N, Q_N_sch, H_tower, B0B0H, G10, CNinv
    pick_keys = []
    for prefix in ('Q38_K8inv2', 'Q38', 'Q25', 'Q18', 'Q13', 'H38', 'H25', 'Hu', 'Hd', 'Hl', 'G10_Pc', 'B0B0H_Pc', 'CNinv_E38', 'CNinv_E25'):
        for k in sorted(mats.keys()):
            if k.startswith(prefix) and ('_EC_' in k or '_QU_' in k or '_Pc_' in k):
                if k.endswith('_3x3') or k.endswith('_sch') or k.endswith('_sch10'):
                    pick_keys.append(k)
    pick_keys = list(dict.fromkeys(pick_keys))[:26]

    exp_results = []
    pow_cont_results = []

    for nm in pick_keys:
        K10 = mats[nm]
        off_frac = float(la.norm(K10 - np.diag(np.diag(K10))) / max(1e-15, la.norm(K10)))
        ev, V = la.eigh(0.5 * (K10 + K10.conj().T))
        span = float(np.max(ev) - np.min(ev))
        if span < 1e-10:
            continue
        # Test Z10 = exp(-c * K10) normalized to max eig = 1 (optimizing [xiu, c25, au, ad, c])
        ev_n = (ev - np.min(ev)) / span  # in [0, 1]
        best_exp = None
        for sign in (1.0, -1.0):
            # Initial c estimate so min(exp) ~ 1/1176 -> c ~ 7.07
            c_init = 7.07 * sign

            def rv_exp(p):
                lam_e = np.exp(-p[4] * ev_n)
                lam_e = lam_e / np.max(lam_e)
                Z10 = (V * lam_e[None, :]) @ V.conj().T
                sdc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], dtype=np.float64)
                a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
                out = eval_z10(ts, B0s, Msss, tgt_16, p[1], Z10, sdc, p[0], a3)
                return out[2] if out is not None else np.ones(17) * 50.0

            o = least_squares(
                rv_exp,
                [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi'], c_init],
                bounds=([0.5, 0.1, -1.0, -1.0, -25.0], [80.0, 0.9, 1.0, 1.0, 25.0]),
                max_nfev=90,
            )
            chi2 = float(np.sum(rv_exp(o.x) ** 2))
            if best_exp is None or chi2 < best_exp[0]:
                lam_e = np.exp(-o.x[4] * ev_n)
                lam_e /= np.max(lam_e)
                Z_opt = (V * lam_e[None, :]) @ V.conj().T
                ev_full = eval_z10(ts, B0s, Msss, tgt_16, o.x[1], Z_opt,
                                   [o.x[1], o.x[1] / LAM38_P6, LAM38_P6 / o.x[1]],
                                   o.x[0], [o.x[2]*math.pi, o.x[3]*math.pi, (-o.x[2]-o.x[3])*math.pi])
                best_exp = (chi2, ev_full[1] if ev_full else 1e9, float(o.x[4]), np.sort(lam_e))

        # Compare against diagonal sorted eigenvalues of best_exp
        ev_dg, _ = fit_4p_with_z10(ts, B0s, Msss, tgt_16, np.diag(best_exp[3]), max_nfev=80)
        exp_results.append({
            'name': nm, 'off_frac': round(off_frac, 4),
            'c_opt': round(best_exp[2], 4),
            'eigs_Z10': [round(float(x), 6) for x in best_exp[3]],
            'chi2_5p_exp_nondiag': round(best_exp[0], 2),
            'max17_exp_nondiag': round(best_exp[1], 4),
            'chi2_4p_exp_sortdiag': round(ev_dg[0], 2) if ev_dg else 1e9,
        })

        # Also continuous p in |K10|^{-p/2}
        ae = np.abs(ev)
        if np.min(ae) > 1e-10 * np.max(ae) and (np.max(ae) / np.min(ae)) > 1.2:
            def rv_p(p):
                lam_p = ae ** (-0.5 * p[4])
                lam_p /= np.max(lam_p)
                Z10 = (V * lam_p[None, :]) @ V.conj().T
                sdc = np.array([p[1], p[1] / LAM38_P6, LAM38_P6 / p[1]], dtype=np.float64)
                a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
                out = eval_z10(ts, B0s, Msss, tgt_16, p[1], Z10, sdc, p[0], a3)
                return out[2] if out is not None else np.ones(17) * 50.0

            p0_est = 2.0 * math.log(REF_5P['M1']) / math.log(np.max(ae) / np.min(ae))
            op = least_squares(
                rv_p,
                [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi'], min(15.0, p0_est)],
                bounds=([0.5, 0.1, -1.0, -1.0, -18.0], [80.0, 0.9, 1.0, 1.0, 18.0]),
                max_nfev=90,
            )
            chi2_p = float(np.sum(rv_p(op.x) ** 2))
            pow_cont_results.append({
                'name': nm, 'off_frac': round(off_frac, 4),
                'p_opt': round(float(op.x[4]), 4),
                'chi2_5p_pow_nondiag': round(chi2_p, 2),
            })

    exp_results.sort(key=lambda d: d['chi2_5p_exp_nondiag'])
    pow_cont_results.sort(key=lambda d: d['chi2_5p_pow_nondiag'])
    return {
        'worker': 'w4',
        'time': round(time.time() - t0, 2),
        'n_tested': len(pick_keys),
        'top12_matrix_exp': exp_results[:12],
        'top12_cont_power': pow_cont_results[:12],
    }


# ==============================================================================
# WORKER 5: Task (c) Part 1 — E8 Zamolodchikov Toda M^2 & E9_Phi5 (det = 125)
# ==============================================================================
def _exact_int_kernel(A):
    """Saturated integer kernel basis (rows) of m x n integer matrix A (pure Python ints)."""
    m, n = len(A), len(A[0])
    rows = [[int(A[i][j]) for i in range(m)] + [1 if k == j else 0 for k in range(n)] for j in range(n)]
    r = 0
    for c in range(m):
        while True:
            nz = [i for i in range(r, n) if rows[i][c] != 0]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda i: abs(rows[i][c]))
            for i in nz:
                if i != p:
                    q = rows[i][c] // rows[p][c]
                    rows[i] = [x - q * y for x, y in zip(rows[i], rows[p])]
        nz = [i for i in range(r, n) if rows[i][c] != 0]
        if nz:
            rows[r], rows[nz[0]] = rows[nz[0]], rows[r]
            r += 1
    return [row[m:] for row in rows[r:]]


def _det_int(M):
    """Exact Fraction determinant of small matrix."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n):
                A[r][k] -= f * A[c][k]
    return d


def w5_toda_and_E9_phi5():
    t0 = time.time()
    d8 = nl.d8
    C8 = d8['C8']
    R8 = d8['R_ARR']

    # 1. E8 Zamolodchikov affine Toda M^2 = 30*I - sum_{i=0}^8 n_i s_i (exact integers!)
    marks = (1, 2, 3, 4, 6, 5, 4, 3, 2)  # n_0=1, n_1..8 = theta
    K_nine = np.zeros((8, 8), dtype=np.int64)
    for i in range(9):
        K_nine += marks[i] * e8.S[i]
    M2 = 30 * np.eye(8, dtype=np.int64) - K_nine
    # Verify C8-self-adjointness: C8 @ M2 == (C8 @ M2).T
    CM2 = (C8 @ M2.astype(float))
    assert np.allclose(CM2, CM2.T, atol=1e-10)
    ev_toda = np.sort(la.eigvalsh(CM2, C8))  # generalized eig: M2 v = lam v
    assert abs(np.sum(ev_toda) - 60.0) < 1e-9
    assert abs(np.prod(ev_toda) - 518400.0) < 1e-4

    # Check Toda eigenvalue ratios, sqrt ratios, sums, products against 5*phi^3 and 25*phi^8
    toda_matches = []
    targets = [('5phi^3', FIVE_PHI3), ('25phi^8', TWENTYFIVE_PHI8), ('M2_5pA', REF_5P['M2']), ('M1_5pA', REF_5P['M1'])]

    def check_val(label, val):
        if not np.isfinite(val) or abs(val) < 1e-12:
            return
        av = abs(float(val))
        for tnm, tv in targets:
            rel = abs(av - tv) / tv
            if rel < 0.09:  # flag within 9% for completeness, highlight <0.1%
                toda_matches.append({'src': label, 'val': round(av, 6), 'target': tnm,
                                     'rel_pct': round(rel * 100.0, 4)})

    for i in range(8):
        check_val(f'toda_lam[{i}]', ev_toda[i])
        for j in range(i):
            check_val(f'toda_lam[{i}]/lam[{j}]', ev_toda[i] / ev_toda[j])
            check_val(f'sqrt(toda_lam[{i}]/lam[{j}])', math.sqrt(ev_toda[i] / ev_toda[j]))
            check_val(f'toda_lam[{i}]*lam[{j}]', ev_toda[i] * ev_toda[j])

    # M^2 restricted to 10s (QU, UC, EC) and Pcp (L0)
    idx_QU = _place_idxs(d8['QUc'][0], Pc)
    idx_EC = _place_idxs(d8['EC'], Pc)
    M2_240 = R8 @ CM2 @ R8.T
    M2_QU = np.array([[float(np.mean(M2_240[np.ix_(a, b)])) for b in idx_QU] for a in idx_QU])
    M2_EC = np.array([[float(np.mean(M2_240[np.ix_(a, b)])) for b in idx_EC] for a in idx_EC])
    ev_M2_QU = np.sort(la.eigvalsh(M2_QU))
    ev_M2_EC = np.sort(la.eigvalsh(M2_EC))

    # 2. E9_Phi5 pocket (det = 125 = 5^3) in BOTH FG(9) bipartite order and std_ord(9)
    C9_int = nl.pl.spacetime.cartan(9)
    C9_np = np.array(C9_int, dtype=np.int64)
    e9_info = {}
    for oname, ord9 in [('FG9_bipartite', fg_ord(9)), ('std_ord9', nl.pl.std_ord(9)), ('TICK_STD_0to9', [i if i != 0 else 9 for i in tick.STANDARD_ORDER])]:
        T9 = np.eye(9, dtype=np.int64)
        for k in ord9:
            R_k = np.eye(9, dtype=np.int64)
            R_k[k - 1, :] -= C9_int[k - 1]
            T9 = R_k @ T9
        # Phi_5(T9) = I + T9 + T9^2 + T9^3 + T9^4
        A9 = np.eye(9, dtype=np.int64)
        Tk = np.eye(9, dtype=np.int64)
        for _ in range(4):
            Tk = Tk @ T9
            A9 = A9 + Tk
        ker = _exact_int_kernel(A9.tolist())
        assert len(ker) == 4, f"Expected rank 4 E9_Phi5 kernel, got {len(ker)}"
        K_mat = np.array(ker, dtype=np.int64)  # 4 x 9
        G_pocket = K_mat @ C9_np @ K_mat.T
        det_G = int(_det_int(G_pocket.tolist()))
        ev_G = np.sort(la.eigvalsh(G_pocket.astype(float)))
        # E8 part vs link part (delta = (2,3,4,6,5,4,3,2,1))
        delta = np.array([2, 3, 4, 6, 5, 4, 3, 2, 1], dtype=np.int64)
        # v = e + T * delta with e in E8 (v_9 = T): e = (v - v[8]*delta)[:8]
        E_vecs = np.array([(v - v[8] * delta)[:8] for v in K_mat], dtype=np.int64)
        Ge = E_vecs @ d8['C8_int'] @ E_vecs.T
        assert np.array_equal(Ge, G_pocket), "E9_Phi5 link part vanishes identically!"

        # Projector onto E9_Phi5 inside R^8 (using E_vecs!)
        E_f = E_vecs.astype(float)
        P_phi5_8 = E_f.T @ la.inv(Ge.astype(float)) @ E_f @ C8
        Q_phi5_8 = C8 @ P_phi5_8  # symmetric 8x8 form of E9_Phi5 in E8!
        Q_phi5_240 = R8 @ Q_phi5_8 @ R8.T
        q_ec = [float(np.mean(np.diag(Q_phi5_240)[ii])) for ii in idx_EC]
        q_qu = [float(np.mean(np.diag(Q_phi5_240)[ii])) for ii in idx_QU]

        # Also check eigenvalues of Ge^{-1} * (E_vecs @ ...), and 5 * phi^3 checks
        for val_nm, val in [('det_G', det_G)] + [(f'evG[{i}]', ev_G[i]) for i in range(4)] + [(f'evG_ratio[{i}/{j}]', ev_G[i]/ev_G[j]) for i in range(4) for j in range(i)]:
            check_val(f'{oname}.{val_nm}', val)

        e9_info[oname] = {
            'det_G': det_G,
            'ev_G': [round(float(x), 6) for x in ev_G],
            'det_Ge': int(_det_int(Ge.tolist())),
            'Q_phi5_diag_EC': [round(x, 6) for x in q_ec],
            'Q_phi5_diag_QU': [round(x, 6) for x in q_qu],
        }

    # Check tick W Phi_5 eigenplane in E8 (order 5 part of W)
    W = d8['W']
    W_phi5 = np.eye(8) + W + W@W + W@W@W + W@W@W@W
    # Wait: (W^6)^5 = I -> Phi_5(W^6) = 0 projects onto period-5 4D plane!
    W6 = np.linalg.matrix_power(W, 6)
    _, S_w, Vt_w = la.svd(np.eye(8) + W6 + W6@W6 + W6@W6@W6 + W6@W6@W6@W6)
    B_p5 = Vt_w[S_w < 1e-8]
    Q_Wphi5 = C8 @ B_p5.T @ la.inv(B_p5 @ C8 @ B_p5.T) @ B_p5 @ C8

    return {
        'worker': 'w5',
        'time': round(time.time() - t0, 2),
        'E8_Toda_M2': {
            'trace': int(np.trace(M2)),
            'det': int(round(float(np.prod(ev_toda)))),
            'evals': [round(float(x), 6) for x in ev_toda],
            'sqrt_ratios_to_min': [round(math.sqrt(x / ev_toda[0]), 6) for x in ev_toda],
            'lam_max_over_min': round(float(ev_toda[-1] / ev_toda[0]), 6),
            'M2_QU_eigs': [round(float(x), 6) for x in ev_M2_QU],
            'M2_EC_eigs': [round(float(x), 6) for x in ev_M2_EC],
        },
        'E9_Phi5': e9_info,
        'near_matches_within_9pct': sorted(toda_matches, key=lambda d: d['rel_pct']),
    }


# ==============================================================================
# WORKER 6: Task (c) Part 2 — Coxeter Traces, Cartan Minors, & Salem Invariants E8..E38
# ==============================================================================
def w6_tower_invariants_5phi3():
    t0 = time.time()
    hits = []
    targets = [
        ('5phi^3', FIVE_PHI3),
        ('25phi^8', TWENTYFIVE_PHI8),
        ('M2_5pA', REF_5P['M2']),
        ('M1_5pA', REF_5P['M1']),
        ('phi^3', PHI_GOLD ** 3),
        ('phi^8', PHI_GOLD ** 8),
    ]

    def scan_val(src, val):
        if not np.isfinite(val) or abs(val) < 1e-12:
            return
        av = abs(float(val))
        for tnm, tv in targets:
            rel = abs(av - tv) / tv
            if rel < 0.005:  # strict 0.5% threshold!
                hits.append({
                    'src': src, 'val': round(av, 6), 'target': tnm,
                    'target_val': round(tv, 6), 'rel_pct': round(rel * 100.0, 5),
                })

    tower_table = []
    cum_D = 1.0
    cum_D10 = 1.0
    ord_diff_max = 0.0

    for N in range(8, 39):
        CN = np.array(nl.pl.spacetime.cartan(N), dtype=np.float64)
        det_CN = float(round(la.det(CN))) if N != 9 else 0.0
        TN_std = nl.pl.cox_f(CN, nl.pl.std_ord(N))
        TN_fg = nl.pl.cox_f(CN, fg_ord(N))

        ev_s = np.linalg.eigvals(TN_std)
        ev_f = np.linalg.eigvals(TN_fg)
        lam_s = float(np.max(np.abs(ev_s)))
        lam_f = float(np.max(np.abs(ev_f)))
        ord_diff_max = max(ord_diff_max, abs(lam_s - lam_f))

        if N >= 13 and lam_s > 1.0001:
            cum_D *= lam_s
        if N >= 10 and lam_s > 1.0001:
            cum_D10 *= lam_s

        # Coxeter traces tr(T_N^k) for k=1..30
        Tk = np.eye(N)
        for k in range(1, 31):
            Tk = Tk @ TN_std
            tr_k = float(np.trace(Tk))
            scan_val(f'E{N}_tr(T^{k})', tr_k)

        # Salem powers lam_N^k, D(N), 5*lam_N^k, etc.
        if lam_s > 1.0001:
            for k in range(1, 31):
                lk = lam_s ** k
                scan_val(f'E{N}_lam^{k}', lk)
                scan_val(f'E{N}_5*lam^{k}', 5.0 * lk)
                scan_val(f'E{N}_lam^{k}*phi^3', lk * (PHI_GOLD ** 3))
            scan_val(f'D(E{N})', cum_D)
            scan_val(f'sqrt(D(E{N}))', math.sqrt(cum_D))
            scan_val(f'D10(E{N})', cum_D10)
            scan_val(f'5*D(E{N})', 5.0 * cum_D)
            scan_val(f'D(E{N})*phi^3', cum_D * (PHI_GOLD ** 3))

        # Cartan determinants, leading minors, & (C_N^{-1})[:8,:8] invariants
        scan_val(f'abs(det(C{N}))', abs(det_CN))
        if abs(det_CN) > 0.5:
            CNinv = la.inv(CN)
            G8 = CNinv[:8, :8]
            evG = np.sort(np.abs(la.eigvalsh(G8)))
            scan_val(f'E{N}_tr(Cinv[:8])', float(np.trace(G8)))
            scan_val(f'E{N}_cond(Cinv[:8])', float(evG[-1] / max(1e-12, evG[0])))
            scan_val(f'E{N}_max(abs(Cinv))', float(np.max(np.abs(CNinv))))
            # Also C8 @ G8 invariants
            C8G8 = nl.d8['C8'] @ G8
            evCG = np.sort(np.abs(la.eigvals(C8G8)))
            scan_val(f'E{N}_tr(C8*Cinv[:8])', float(np.trace(C8G8)))
            scan_val(f'E{N}_cond(C8*Cinv[:8])', float(evCG[-1] / max(1e-12, evCG[0])))

        # Save summary row for key storeys
        if N in (8, 9, 10, 12, 13, 14, 18, 25, 38):
            tower_table.append({
                'N': N,
                'det_CN': int(round(det_CN)),
                'lam_N': round(lam_s, 8),
                'D_13_N': round(cum_D, 6),
                'tr_T1': round(float(np.trace(TN_std)), 4),
                'tr_T2': round(float(np.trace(TN_std @ TN_std)), 4),
            })

    # Pocket Q_N, K8, K8inv, and G10 invariants
    for nm, M8 in [('K8', la.inv(nl.ops['K8inv'])), ('K8inv', nl.ops['K8inv']),
                   ('Q38', nl.ops['Q_K8inv']), ('Q25', nl.ops['Q25']),
                   ('Q18', nl.ops['Q18']), ('Q13', nl.ops['Q13']), ('Q12', nl.ops['Q12'])]:
        evM = np.sort(np.abs(la.eigvals(M8)))
        nz = evM[evM > 1e-8]
        if len(nz) >= 2:
            scan_val(f'{nm}_cond_nz', float(nz[-1] / nz[0]))
            scan_val(f'{nm}_tr', float(np.trace(M8)))
            scan_val(f'{nm}_prod_nz', float(np.prod(nz)))

    # Specific check: exact K8inv, kappa_m, and G10 spectrum vs 5*phi^3 and 25*phi^8
    kap_m1 = 9.0 + 8.0 * math.cos(2.0 * math.pi / 30.0) + 4.0 * math.cos(4.0 * math.pi / 30.0)
    scan_val('kappa_max', kap_m1)
    scan_val('kappa_max^2', kap_m1 ** 2)
    B0s, Msss, _ = _make_tier1_ctx()
    B0 = B0s['38'] + REF_5P['c25'] * B0s['25']
    Mss = Msss['38'] + REF_5P['c25'] * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10 = np.sort(np.abs(la.eigvalsh(G10)))
    for i in range(10):
        r_m0 = math.sqrt(ev10[i] / ev10[0])
        scan_val(f'G10_sqrt(ev[{i}]/ev[0])', r_m0)
        scan_val(f'G10_ev[{i}]/ev[0]', ev10[i] / ev10[0])

    hits.sort(key=lambda d: d['rel_pct'])
    return {
        'worker': 'w6',
        'time': round(time.time() - t0, 2),
        'max_std_vs_fg_lam_diff': round(ord_diff_max, 12),
        'targets': {k: round(v, 6) for k, v in targets},
        'key_storeys': tower_table,
        'hits_within_0.5pct': hits[:40],
        'n_total_hits_0.5pct': len(hits),
    }


def main():
    t0 = time.time()
    workers = [
        w1_log_ratio_and_exp_origin,
        w2_multi_pocket_exp_combinations,
        w3_nondiag_3x3_K10_power,
        w4_nondiag_3x3_exp_and_cont,
        w5_toda_and_E9_phi5,
        w6_tower_invariants_5phi3,
    ]
    res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res[nm] = fut.result()

    out_ordered = {res[fn.__name__]['worker']: res[fn.__name__] for fn in workers}
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out_ordered, f, indent=2)

    print(f"RUN 2062 COMPLETED IN {time.time() - t0:.2f}s")
    print("=" * 80)
    for fn in workers:
        out = res[fn.__name__]
        print(f"=== {out['worker']} ({out['time']}s) ===")
        print(json.dumps(out, indent=2))
        print("=" * 80)


if __name__ == '__main__':
    main()
