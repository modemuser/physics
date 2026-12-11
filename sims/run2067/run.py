"""Run 2067: Exact Mechanism of E18's (1 + lam18) & 5 = 3 + 2 Lifted-Mirror Phase Law."""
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
    NAMES17, P0, Pc, Pcp, P10_ORD, Pcp_IDX,
    neu_solve_from_basis, eval_from_mats, score17,
)
from sims.run2057.run import (
    NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6
from sims.run2060.run import eval_5p_phys, FIVE_PHI3
from sims.run2061.run import REF_5P, _place_idxs


def fg_ord(N):
    fn = [i for i in range(1, N + 1) if i in (2, 3) or (i >= 5 and i % 2 == 1)]
    gn = [i for i in range(1, N + 1) if i not in fn]
    return fn + gn


def rev_ord(N):
    return list(range(N, 0, -1))


def int_refl(C, i0):
    M = np.eye(C.shape[0], dtype=np.int64)
    M[i0, :] -= C[i0, :]
    return M


def int_cox(C, ord1):
    M = np.eye(C.shape[0], dtype=np.int64)
    for k in ord1:
        M = int_refl(C, k - 1) @ M
    return M


def eval_5p_angles(ts, B0s, Msss, tgt, M2, xiu, c25, a3_rad):
    """Evaluate 5p_A manifold with arbitrary 3-tuple of phases a3_rad = (a_u, a_d, a_l) in radians."""
    return eval_5p_phys(
        ts, B0s, Msss, tgt, M2, xiu, c25,
        a3_rad[0] / math.pi, a3_rad[1] / math.pi
    )


def eval_5p_3angles(ts, B0s, Msss, tgt, M2, xiu, c25, a_u, a_d, a_l):
    """Direct evaluation allowing independent (a_u, a_d, a_l) even when sum != 0."""
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    B = LAM38_P6 / c25
    cd = -1.0 / M1
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = (v0 + cd * v8)
    vd /= la.norm(vd)

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return None
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], dtype=np.float64)
    sdc = np.array([c25, 1.0 / B, B], dtype=np.float64)

    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * a_u) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a_d) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * a_l) * L_sch)

    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, dpm


# ==============================================================================
# PART 1: EXACT MECHANISM OF E18'S (1 + lam18) & P_cp / d^c TEST
# ==============================================================================
def run_part1_E18(ts, B0s, Msss, tgt_16):
    d8 = nl.d8
    R8 = d8['R_ARR']
    C8 = d8['C8']
    C8_inv = np.linalg.inv(C8)
    C18_int = np.array(nl.pl.spacetime.cartan(18), dtype=np.int64)
    C18 = C18_int.astype(np.float64)

    # Identify exact mover roots in E8: chi_i - chi_j
    movers = {}
    for r in nl.S20_L:
        p = d8['places'][r]
        movers[p] = np.array(r, dtype=np.int64)
    m12 = movers[('1', '2')]
    m23 = movers[('2', '3')]
    m13 = movers[('1', '3')]
    m4X = movers[('4', 'X')]
    assert np.array_equal(m12 + m23, m13)

    # Verify QU, UC, EC, QD differences equal +- movers (or differ by colour/charge root orthogonal to k_-)
    idx_QU = _place_idxs(d8['QUc'][0], Pc)
    idx_UC = _place_idxs(d8['UCc'][0], Pc)
    idx_EC = _place_idxs(d8['EC'], Pc)
    idx_QD = _place_idxs(d8['QDc'][0], Pc)
    idx_DC = _place_idxs(d8['DCc'][0], Pcp)
    idx_LM = _place_idxs(d8['LM'], Pcp)

    r_QU = [R8[ii[0]].astype(np.int64) for ii in idx_QU]
    r_UC = [R8[ii[0]].astype(np.int64) for ii in idx_UC]
    r_EC = [R8[ii[0]].astype(np.int64) for ii in idx_EC]
    r_QD = [R8[ii[0]].astype(np.int64) for ii in idx_QD]

    # Exact old-label generation roots (copies 1, 2, 3)
    old_u = [r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'u' and d8['OLD'][r].generation in (1, 2, 3)]
    old_ec = [r for r in d8['ROOTS'] if d8['OLD'][r].kind == 'e^c' and d8['OLD'][r].generation in (1, 2, 3)]
    r_oldu = [np.array([r for r in old_u if d8['OLD'][r].generation == c][0], dtype=np.int64) for c in (1, 2, 3)]
    r_oldec = [np.array([r for r in old_ec if d8['OLD'][r].generation == c][0], dtype=np.int64) for c in (1, 2, 3)]

    def embed18(v8):
        v = np.zeros(18, dtype=np.int64)
        v[:8] = v8
        return v

    place_diffs_check = {
        'QU(1)-QU(2)': (r_QU[0] - r_QU[1]).tolist(),
        'QU(2)-QU(3)': (r_QU[1] - r_QU[2]).tolist(),
        'QU(1)-QU(2) == m12?': bool(np.array_equal(r_QU[0] - r_QU[1], m12)),
        'QU(2)-QU(3) == m23?': bool(np.array_equal(r_QU[1] - r_QU[2], m23)),
        'UC(1)-UC(2) == -m12?': bool(np.array_equal(r_UC[0] - r_UC[1], -m12)),
        'UC(2)-UC(3) == -m23?': bool(np.array_equal(r_UC[1] - r_UC[2], -m23)),
        'EC(1)-EC(2)': (r_EC[0] - r_EC[1]).tolist(),
        'EC(2)-EC(3)': (r_EC[1] - r_EC[2]).tolist(),
        'QD(1)-QD(2)': (r_QD[0] - r_QD[1]).tolist(),
        'QD(2)-QD(3)': (r_QD[1] - r_QD[2]).tolist(),
        'old_u(1)-old_u(2) == -m12?': bool(np.array_equal(r_oldu[0] - r_oldu[1], -m12)),
        'old_u(2)-old_u(3) == -m23?': bool(np.array_equal(r_oldu[1] - r_oldu[2], -m23)),
        'old_ec(1)-old_ec(2)': (r_oldec[0] - r_oldec[1]).tolist(),
        'old_ec(2)-old_ec(3)': (r_oldec[1] - r_oldec[2]).tolist(),
    }

    # Audit T18 in std_ord, fg_ord, rev_ord
    ord_audit = {}
    std_details = {}
    for onm, ord_list in [('std', nl.pl.std_ord(18)), ('fg', fg_ord(18)), ('rev', rev_ord(18))]:
        T18 = int_cox(C18_int, ord_list)
        T18_inv = int_cox(C18_int, list(reversed(ord_list)))
        assert np.array_equal(T18 @ T18_inv, np.eye(18, dtype=np.int64))

        ev, V = np.linalg.eig(T18.astype(np.float64))
        im = int(np.argmax(ev.real))
        inm = int(np.argmin(np.abs(ev - 1.0 / ev[im].real)))
        lam18 = float(ev[im].real)
        vp = V[:, im].real
        vm = V[:, inm].real
        # Note run2062 normalization: ||vp||_2 = 1 initially, vm = vm / (vp^T C vm)
        vm = vm / float(vp @ C18 @ vm)
        kp_v = (C18 @ vm)[:8]
        km_v = (C18 @ vp)[:8]
        if float(R8[0] @ kp_v) < 0:
            kp_v, km_v = -kp_v, -km_v

        # Exact integer images of m12, m23, m13 under T18 and T18^-1
        m12_e, m23_e, m13_e = embed18(m12), embed18(m23), embed18(m13)
        T_m12 = T18 @ m12_e
        T_m23 = T18 @ m23_e
        Ti_m12 = T18_inv @ m12_e
        Ti_m23 = T18_inv @ m23_e

        # Check inner products with C18 vp (= km_full) and C18 vm (= kp_full)
        km_12 = float(m12 @ km_v)
        km_23 = float(m23 @ km_v)
        km_13 = float(m13 @ km_v)
        kp_12 = float(m12 @ kp_v)
        kp_23 = float(m23 @ kp_v)
        kp_13 = float(m13 @ kp_v)

        # Evaluate k_- and k_+ on QU, EC, old_u
        km_all = np.abs(R8 @ km_v)
        kp_all = np.abs(R8 @ kp_v)
        km_QU = [float(km_all[ii[0]]) for ii in idx_QU]
        kp_QU = [float(kp_all[ii[0]]) for ii in idx_QU]

        ord_audit[onm] = {
            'lam18': round(lam18, 10),
            'T18(m12)': T_m12.tolist(),
            'T18(m23)': T_m23.tolist(),
            'T18^-1(m12)': Ti_m12.tolist(),
            'T18^-1(m23)': Ti_m23.tolist(),
            'T18(m12)==m23?': bool(np.array_equal(T_m12, m23_e)),
            'T18(m12)==-m23?': bool(np.array_equal(T_m12, -m23_e)),
            'T18^-1(m23)==m12?': bool(np.array_equal(Ti_m23, m12_e)),
            'km(m12)/km(m23)': round(km_12 / km_23, 10) if abs(km_23) > 1e-12 else None,
            'km(m13)/km(m23)': round(km_13 / km_23, 10) if abs(km_23) > 1e-12 else None,
            'kp(m12)/kp(m23)': round(kp_12 / kp_23, 10) if abs(kp_23) > 1e-12 else None,
            'kp(m13)/kp(m23)': round(kp_13 / kp_23, 10) if abs(kp_23) > 1e-12 else None,
            'R_km_QU_nat': round((km_QU[0] - km_QU[2]) / (km_QU[1] - km_QU[2]), 10),
            'R_kp_QU_rev': round((kp_QU[2] - kp_QU[0]) / (kp_QU[1] - kp_QU[0]), 10),
        }

        if onm == 'std':
            # Trace step-by-step simple reflections of std_ord(18) on m12 and m23!
            # std_ord(18) = [4, 2, 3, 5, 1, 6, 7, 8, 9..18] (4 applied first -> on the right!)
            step_m12 = [('init', m12_e.tolist())]
            step_m23 = [('init', m23_e.tolist())]
            v12, v23 = m12_e.copy(), m23_e.copy()
            for k in ord_list:
                Rk = int_refl(C18_int, k - 1)
                v12_n = Rk @ v12
                v23_n = Rk @ v23
                if not np.array_equal(v12_n, v12):
                    step_m12.append((f's_{k}', v12_n.tolist()))
                if not np.array_equal(v23_n, v23):
                    step_m23.append((f's_{k}', v23_n.tolist()))
                v12, v23 = v12_n, v23_n

            # Also check T_8 (E8 Coxeter element in std_ord(8)) on m12, m23, and (T18(m12) - ...)
            T8 = int_cox(C18_int[:8, :8], nl.pl.std_ord(8))
            T8_m12 = T8 @ m12
            T8_m23 = T8 @ m23
            # Check what s_9..s_18 do after E8 core: T18 = s_18..s_9 @ T8
            # Also check exact linear relation between T18(m12), T18(m23), m12, m23, and simple roots!
            # Wait: check <T18(m23), v_p> = lam18^-1 <m23, v_p> vs <m12, v_p>!
            # Also check T18^-1 on m12, m23, and check s_k(m12), s_k(m23) for k=1..8!
            std_details = {
                'vp': vp, 'vm': vm, 'kp_v': kp_v, 'km_v': km_v, 'lam18': lam18,
                'step_m12': step_m12,
                'step_m23': step_m23,
                'T8(m12)': T8_m12.tolist(),
                'T8(m23)': T8_m23.tolist(),
                'T18(m23)+m12+m23': (T_m23 + m12_e + m23_e).tolist(),
                'T18(m12)-m23': (T_m12 - m23_e).tolist(),
                'T18^-1(m23)-m12': (Ti_m23 - m12_e).tolist(),
                'diff_T18m23_and_T18invm12': (T_m23 - Ti_m12).tolist(),
                # Check if m12 - lam18 * m23 is orthogonal to C18 vp? Wait: check <m12, vp> / <m23, vp>!
                'k_minus_on_simple_roots_1_to_8': [round(float(km_v[i]), 8) for i in range(8)],
                'k_plus_on_simple_roots_1_to_8': [round(float(kp_v[i]), 8) for i in range(8)],
                'm12_dot_km_v': round(km_12, 10),
                'm23_dot_km_v': round(km_23, 10),
                'm12_dot_kp_v': round(kp_12, 10),
                'm23_dot_kp_v': round(kp_23, 10),
                'r_QU_vals_km': [round(float(x), 8) for x in km_QU],
                'r_QU_vals_kp': [round(float(x), 8) for x in kp_QU],
            }

            # Look for exact integer relation involving T18^k(m12), T18^k(m23) or T8:
            # Check T18(m12) + T18(m23), T18^-1(m12), s_4, s_2, s_3, s_5, s_1, s_6, s_7, s_8!
            # Wait: check what T_n (N=12..38) does on m12, m23 in std_ord(N)!
            other_N = {}
            for N_tst in (9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 38):
                CN_int = np.array(nl.pl.spacetime.cartan(N_tst), dtype=np.int64)
                TN = int_cox(CN_int, nl.pl.std_ord(N_tst))
                evN, VN = np.linalg.eig(TN.astype(np.float64))
                imN = int(np.argmax(evN.real))
                lamN = float(evN[imN].real)
                if lamN > 1.0001:
                    inmN = int(np.argmin(np.abs(evN - 1.0 / lamN)))
                    vpN = VN[:, imN].real
                    vmN = VN[:, inmN].real
                    vmN = vmN / float(vpN @ CN_int.astype(np.float64) @ vmN)
                    kpN = (CN_int.astype(np.float64) @ vmN)[:8]
                    kmN = (CN_int.astype(np.float64) @ vpN)[:8]
                    rk_m = float(m13 @ kmN) / float(m23 @ kmN) if abs(float(m23 @ kmN)) > 1e-12 else None
                    rk_p = float(m13 @ kpN) / float(m12 @ kpN) if abs(float(m12 @ kpN)) > 1e-12 else None
                    other_N[f'E{N_tst}'] = {
                        'lamN': round(lamN, 8),
                        '1+lamN': round(1.0 + lamN, 8),
                        'km(m13)/km(m23)': round(rk_m, 8) if rk_m is not None else None,
                        'kp(m13)/kp(m12)': round(rk_p, 8) if rk_p is not None else None,
                    }
            std_details['other_N_comparison'] = other_N

    # Audit canonical norms of k_- and k_+ and c_opt = 3.548756 (on E18_kp_QU[rev])
    vp = std_details['vp']
    vm = std_details['vm']
    kp_v = std_details['kp_v']
    km_v = std_details['km_v']
    lam18 = std_details['lam18']
    ln_lam18 = math.log(lam18)

    # Note in run2062:
    # vv_kp_rev = [3.150237, 2.018496, 1.158454] -> (L_2 - L_3) = |m12_dot_kp_v| = 0.86004180, c_opt = 3.548756
    # vv_km_nat = [0.049745, 0.088388, 0.117755] -> (L_3 - L_2) = |m23_dot_km_v| = 0.02936650, c_M2 = -103.984089
    d12_kp = abs(float(m12 @ kp_v))   # = 0.86004180 (the smaller step of E18_kp[rev])
    d23_kp = abs(float(m23 @ kp_v))   # = 1.13174142 (the larger step of E18_kp[rev])
    d23_km = abs(float(m23 @ km_v))   # = 0.02936650 (the smaller step of E18_km[nat])
    c_kp_opt = 3.5487561724
    ln_M2_opt = c_kp_opt * d12_kp     # = ln(21.1593) = 3.0520786
    c_km_opt = -ln_M2_opt / d23_km    # = -103.930607

    # Compute various canonical norms of kp_v and km_v in E8 and E18
    norm_kp_2 = float(la.norm(kp_v))
    norm_km_2 = float(la.norm(km_v))
    norm_kp_C8i = math.sqrt(float(kp_v @ C8_inv @ kp_v))
    norm_km_C8i = math.sqrt(float(km_v @ C8_inv @ km_v))
    pair_kp_km_C8i = float(kp_v @ C8_inv @ km_v)
    norm_vp_C18 = math.sqrt(abs(float(vp @ C18 @ vp)))
    norm_vm_C18 = math.sqrt(abs(float(vm @ C18 @ vm)))
    norm_vp_2 = float(la.norm(vp))
    norm_vm_2 = float(la.norm(vm))

    # Symmetric dual normalization: <vp_s, C18 vm_s> = 1 AND ||vp_s||_2 = ||vm_s||_2 (or ||kp_s||_{C8^-1} = ||km_s||_{C8^-1})
    scale_sym_C8i = math.sqrt(norm_kp_C8i / norm_km_C8i)
    # Note: kp_s = kp_v / scale_sym_C8i, km_s = km_v * scale_sym_C8i keeps kp*km invariant!
    c_eff_step = ln_M2_opt  # c when normalized so step (L2 - L3) = 1
    c_norm_kp_2 = c_kp_opt * norm_kp_2
    c_norm_km_2 = abs(c_km_opt) * norm_km_2
    c_norm_kp_C8i = c_kp_opt * norm_kp_C8i
    c_norm_km_C8i = abs(c_km_opt) * norm_km_C8i
    c_sym_C8i = math.sqrt(c_norm_kp_C8i * c_norm_km_C8i)  # invariant under vp -> t vp, vm -> vm/t!
    # Wait: what is c_kp * d23_kp vs c_km * d23_km? Both equal ln(M2_opt) = 3.05208!
    # And what is c_kp * sqrt(kp_23 * km_23)? Look at mu2_23 = 2 * kp_23 * km_23!
    # Let's check c_norm values against ln(lam18), ln(lam38), ln(phi), pi, sqrt(2), etc.
    refs = {
        'ln(lam18)': ln_lam18,
        'ln(lam38)': math.log(LAM38),
        'ln(phi)': math.log(PHI_GOLD),
        'pi': math.pi,
        '1': 1.0,
    }

    def match_ratios(val):
        out = {}
        for rnm, rv in refs.items():
            out[f'val/{rnm}'] = round(val / rv, 6)
        return out

    norm_audit = {
        'run2062_d12_kp_(L2-L3_rev)': round(d12_kp, 8),
        'run2062_d23_kp_(L1-L2_rev)': round(d23_kp, 8),
        'run2062_d23_km_(L3-L2_nat)': round(d23_km, 8),
        'ln(M2_opt)=c_kp*d12_kp': round(ln_M2_opt, 8),
        'ln(M2_opt)_ratios': match_ratios(ln_M2_opt),
        'norms_run2062_gauge': {
            '||vp||_2': round(norm_vp_2, 6),
            '||vm||_2': round(norm_vm_2, 6),
            '||kp_v||_2': round(norm_kp_2, 6),
            '||km_v||_2': round(norm_km_2, 6),
            '||kp_v||_{C8^-1}': round(norm_kp_C8i, 6),
            '||km_v||_{C8^-1}': round(norm_km_C8i, 6),
            '<kp_v, km_v>_{C8^-1}': round(pair_kp_km_C8i, 6),
        },
        'c_when_||kp||_2=1': round(c_norm_kp_2, 6),
        'c_when_||kp||_2=1_ratios': match_ratios(c_norm_kp_2),
        'c_when_||km||_2=1': round(c_norm_km_2, 6),
        'c_when_||km||_2=1_ratios': match_ratios(c_norm_km_2),
        'c_when_||kp||_{C8^-1}=1': round(c_norm_kp_C8i, 6),
        'c_when_||kp||_{C8^-1}=1_ratios': match_ratios(c_norm_kp_C8i),
        'c_when_||km||_{C8^-1}=1': round(c_norm_km_C8i, 6),
        'c_when_||km||_{C8^-1}=1_ratios': match_ratios(c_norm_km_C8i),
        'c_sym_C8i_(invariant)': round(c_sym_C8i, 6),
        'c_sym_C8i_ratios': match_ratios(c_sym_C8i),
        'c_run2062_kp_ratios': match_ratios(c_kp_opt),
        'c_run2062_km_ratios': match_ratios(abs(c_km_opt)),
        'Note_vp_unit_norm_c': round(c_kp_opt, 6),
    }

    # Test k_-(E18) and k_+(E18) on d^c pairs P_cp = [(1,2), (1,3), (2,3)]!
    km_all = np.abs(R8 @ km_v)
    kp_all = np.abs(R8 @ kp_v)
    L_km_dc = np.array([float(np.mean(km_all[ii])) for ii in idx_DC], dtype=np.float64)
    L_kp_dc = np.array([float(np.mean(kp_all[ii])) for ii in idx_DC], dtype=np.float64)
    L_km_lm = np.array([float(np.mean(km_all[ii])) for ii in idx_LM], dtype=np.float64)
    L_kp_lm = np.array([float(np.mean(kp_all[ii])) for ii in idx_LM], dtype=np.float64)

    # Also signed (without abs) values on DC and QU!
    km_signed_dc = [float(np.mean((R8 @ km_v)[ii])) for ii in idx_DC]
    kp_signed_dc = [float(np.mean((R8 @ kp_v)[ii])) for ii in idx_DC]
    km_signed_qu = [float(np.mean((R8 @ km_v)[ii])) for ii in idx_QU]
    kp_signed_qu = [float(np.mean((R8 @ kp_v)[ii])) for ii in idx_QU]

    sdc_ref = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], dtype=np.float64)
    # Test replacing s_dc = exp(-c_d * (L - L_mid)) in SIGMA17_PDG!
    # Also test sorted/permuted assignments of P_cp to s_dc!
    dc_tests = []
    s10_ref = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], dtype=np.float64)
    for lnm, Lvec in [('km_DC_nat', L_km_dc), ('kp_DC_nat', L_kp_dc),
                      ('km_DC_signed', np.array(km_signed_dc)), ('kp_DC_signed', np.array(kp_signed_dc))]:
        # Step ratios among (12, 13, 23)
        d_12_23 = Lvec[0] - Lvec[2]
        d_13_23 = Lvec[1] - Lvec[2]
        r_dc = d_12_23 / d_13_23 if abs(d_13_23) > 1e-12 else None

        # Fit exp(-c_d * Lvec) to s_dc_ref up to overall scale (log-least-squares)
        # s_dc = exp(a0 - c_d * Lvec)
        A_fit = np.column_stack([np.ones(3), -Lvec])
        a0_fit, cd_fit = la.lstsq(A_fit, np.log(sdc_ref))[0]
        pred_sdc = np.exp(a0_fit - cd_fit * Lvec)
        max_fac_sdc = float(np.max(np.maximum(pred_sdc / sdc_ref, sdc_ref / pred_sdc)))

        # Evaluate directly in SIGMA17_PDG (fitting [M2, xiu, c25, au_pi, ad_pi, c_d, a0] or fixing s10 at 5p_A and fitting [xiu, c25, au, ad, c_d, scale])
        def rv_dc(p):
            # p = [xiu, c25, au_pi, ad_pi, c_d, a0]
            sdc_v = np.exp(p[5] - p[4] * Lvec)
            a3 = [p[2] * math.pi, p[3] * math.pi, (-p[2] - p[3]) * math.pi]
            # Evaluate using build_raw blocks via eval_z10-like helper
            M1 = REF_5P['M1']
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[1]})
            if rn is None:
                return np.ones(17) * 50.0
            U10, Unu, r21, _ = rn
            v0, v8 = U10[:, 0], U10[:, 8]
            vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
            U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
            D5 = np.tensordot(vd, ts['TD'], (0, 0))
            L5 = np.tensordot(v0, ts['TL'], (0, 0))
            U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
            D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
            L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
            Uc = (s10_ref[:, None] * s10_ref[None, :]) * (U5[:3, :3] - p[0] * np.exp(1j * a3[0]) * U_sch)
            Dc = (s10_ref[:, None] * sdc_v[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * D_sch)
            Lc = s10_ref[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * L_sch)
            _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
            dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
            return np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])

        opt_dc = least_squares(
            rv_dc,
            [REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi'], cd_fit, a0_fit],
            bounds=([0.5, 0.1, -1.0, -1.0, -500.0, -20.0], [80.0, 0.9, 1.0, 1.0, 500.0, 20.0]),
            max_nfev=120,
        )
        chi2_dc = float(np.sum(rv_dc(opt_dc.x) ** 2))
        sdc_opt = np.exp(opt_dc.x[5] - opt_dc.x[4] * Lvec)
        dc_tests.append({
            'name': lnm,
            'L_Pcp': [round(float(x), 8) for x in Lvec],
            'step_ratio_(12-23)/(13-23)': round(r_dc, 8) if r_dc is not None else None,
            '1+lam18^-1': round(1.0 + 1.0 / lam18, 8),
            'best_fit_to_sdc_ref': [round(float(x), 5) for x in pred_sdc],
            'max_fac_vs_sdc_ref': round(max_fac_sdc, 4),
            'chi2_6p_SIGMA17': round(chi2_dc, 2),
            'sdc_opt': [round(float(x), 5) for x in sdc_opt],
            'c_d_opt': round(float(opt_dc.x[4]), 5),
        })

    return {
        'place_diffs_check': place_diffs_check,
        'ord_audit': ord_audit,
        'std_details': {k: v for k, v in std_details.items() if k not in ('vp', 'vm', 'kp_v', 'km_v')},
        'norm_audit': norm_audit,
        'dc_Pcp_tests': dc_tests,
        'L_km_LM': [round(float(x), 8) for x in L_km_lm],
        'L_kp_LM': [round(float(x), 8) for x in L_kp_lm],
        'km_signed_QU': [round(x, 8) for x in km_signed_qu],
        'kp_signed_QU': [round(x, 8) for x in kp_signed_qu],
    }


# ==============================================================================
# PART 2: TEST 5 = 3 + 2 LIFTED-MIRROR PHASE HYPOTHESIS (CRY-1632 / CRY-1704)
# ==============================================================================
def build_tits_n4X():
    """Exact 240x240 Tits lift n_{4X} = exp(ad e) exp(-ad f) exp(ad e) using src/python/physics/probe_lib eps0."""
    d8 = nl.d8
    m4X = next(r for r in nl.S20_L if d8['places'][r] == ('4', 'X'))
    sb = nl.sgm(m4X)
    nb = e8.neg(m4X)
    # Build 240x240 signed permutation matrix: N[:, j] is image of E_{R_LIST[j]}
    N = np.zeros((240, 240), dtype=np.int64)
    for j, g in enumerate(nl.R_LIST):
        ip = e8.inner(g, m4X)
        if ip == 0:
            c, w = 1, g
        elif abs(ip) == 2:
            c, w = -sb, e8.neg(g)
        elif ip == -1:
            c, w = nl.eps(m4X, g), nl.add(g, m4X)
        else:
            c, w = -sb * nl.eps(nb, g), nl.add(g, nb)
        N[nl.INDEX[w], j] = c
    # Verify exact Lie-algebra automorphism on all 240x56 pairs
    assert np.array_equal(N @ N @ N @ N, np.eye(240, dtype=np.int64))
    return N, m4X


def run_part2_lifted_mirror(ts, B0s, Msss, tgt_16):
    # --------------------------------------------------------------------------
    # 2A. 1-Angle Law: (a_u, a_d, a_l) = (-1, +3/5, +2/5) * Phi_4X
    # --------------------------------------------------------------------------
    c_s3 = math.sqrt(3.0) / (2.0 * PHI_GOLD)
    m2_s3 = 2.1 * (LAM38_P6 / c_s3)
    scale_presets = {
        '5pA_ref': (REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25']),
        '2p_1528': (FIVE_PHI3, 14.0, 15.0 / 28.0),
        '2p_sqrt3': (m2_s3, 14.0, c_s3),
    }

    phi_candidates = [
        ('pi/2', math.pi / 2.0),
        ('pi/2 + pi/24 (=25pi/48)', math.pi / 2.0 + math.pi / 24.0),
        ('pi/2 + 1/24 rad', math.pi / 2.0 + 1.0 / 24.0),
        ('pi/2 + 1/14 rad (1/xi_u)', math.pi / 2.0 + 1.0 / 14.0),
        ('pi/2 + atan(1/14)', math.pi / 2.0 + math.atan(1.0 / 14.0)),
        ('pi/2 + (pi/2)/14', math.pi / 2.0 * (1.0 + 1.0 / 14.0)),
        ('pi/2 + 1/M2_gold (1/(5phi^3))', math.pi / 2.0 + 1.0 / FIVE_PHI3),
        ('pi/2 + atan(1/(5phi^3))', math.pi / 2.0 + math.atan(1.0 / FIVE_PHI3)),
        ('pi/2 + (pi/2)/M2_gold', math.pi / 2.0 * (1.0 + 1.0 / FIVE_PHI3)),
        ('pi/2 + (pi/2)/24 (=25pi/48)', math.pi / 2.0 * (1.0 + 1.0 / 24.0)),
        ('pi/2 + ln(lam38)/2', math.pi / 2.0 + 0.5 * math.log(LAM38)),
        ('pi/2 + (1 - 1/lam18)/5', math.pi / 2.0 + (1.0 - 1.0 / 1.31591443) / 5.0),
    ]

    one_angle_fixed = []
    for pnm, phi_val in phi_candidates:
        au = -1.0 * phi_val
        ad = 0.6 * phi_val
        al = 0.4 * phi_val
        rec = {'law': pnm, 'Phi_4X_over_pi': round(phi_val / math.pi, 6),
               'a_u_d_l_over_pi': [round(au / math.pi, 6), round(ad / math.pi, 6), round(al / math.pi, 6)]}
        # Locked presets (0 free params)
        for snm, (m2v, xuv, c25v) in scale_presets.items():
            ev = eval_5p_angles(ts, B0s, Msss, tgt_16, m2v, xuv, c25v, (au, ad, al))
            wp = int(np.argmax(np.abs(ev[3])))
            rec[f'chi2_{snm}'] = round(ev[0], 3)
            rec[f'max17_{snm}'] = round(ev[1], 4)
            rec[f'pull_{snm}'] = f"{NAMES17[wp]}({ev[3][wp]:+.2f}s)"
        # 3-param scale fit [M2, xiu, c25] at fixed Phi_4X
        def rv_3s(p):
            out = eval_5p_angles(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], (au, ad, al))
            return out[3] if out is not None else np.ones(17) * 50.0
        o3 = least_squares(rv_3s, [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25']],
                           bounds=([10.0, 4.0, 0.2], [40.0, 30.0, 0.9]), max_nfev=150)
        e3 = eval_5p_angles(ts, B0s, Msss, tgt_16, o3.x[0], o3.x[1], o3.x[2], (au, ad, al))
        wp3 = int(np.argmax(np.abs(e3[3])))
        rec['chi2_3s_fit'] = round(e3[0], 3)
        rec['max17_3s_fit'] = round(e3[1], 4)
        rec['pull_3s_fit'] = f"{NAMES17[wp3]}({e3[3][wp3]:+.2f}s)"
        rec['M2_xiu_c25_fit'] = [round(float(x), 4) for x in o3.x]
        one_angle_fixed.append(rec)

    # Fit 1 single Phi_4X: (a) with scales locked to 5pA/2p_1528/2p_sqrt3; (b) with [M2, xiu, c25] free (4p total)
    one_angle_fits = {}
    for snm, (m2v, xuv, c25v) in scale_presets.items():
        def rv_1p(p):
            ph = p[0]
            out = eval_5p_angles(ts, B0s, Msss, tgt_16, m2v, xuv, c25v, (-ph, 0.6 * ph, 0.4 * ph))
            return out[3] if out is not None else np.ones(17) * 50.0
        o1 = least_squares(rv_1p, [0.52 * math.pi], bounds=([0.0], [math.pi]), max_nfev=100)
        e1 = eval_5p_angles(ts, B0s, Msss, tgt_16, m2v, xuv, c25v, (-o1.x[0], 0.6 * o1.x[0], 0.4 * o1.x[0]))
        wp1 = int(np.argmax(np.abs(e1[3])))
        one_angle_fits[f'1p_Phi4X_{snm}'] = {
            'Phi_4X_over_pi': round(float(o1.x[0] / math.pi), 6),
            'Phi_4X_minus_pi/2_rad': round(float(o1.x[0] - math.pi / 2.0), 6),
            'a_u_d_l_over_pi': [round(float(x * o1.x[0] / math.pi), 6) for x in (-1.0, 0.6, 0.4)],
            'chi2': round(e1[0], 3),
            'max17': round(e1[1], 4),
            'max_pull': f"{NAMES17[wp1]}({e1[3][wp1]:+.2f}s)",
        }

    def rv_4p_1ang(p):
        ph = p[3]
        out = eval_5p_angles(ts, B0s, Msss, tgt_16, p[0], p[1], p[2], (-ph, 0.6 * ph, 0.4 * ph))
        return out[3] if out is not None else np.ones(17) * 50.0
    o4 = least_squares(rv_4p_1ang, [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], 0.52 * math.pi],
                       bounds=([10.0, 4.0, 0.2, 0.0], [40.0, 30.0, 0.9, math.pi]), max_nfev=200)
    e4 = eval_5p_angles(ts, B0s, Msss, tgt_16, o4.x[0], o4.x[1], o4.x[2], (-o4.x[3], 0.6 * o4.x[3], 0.4 * o4.x[3]))
    wp4 = int(np.argmax(np.abs(e4[3])))
    one_angle_fits['4p_M2_xiu_c25_Phi4X'] = {
        'Phi_4X_over_pi': round(float(o4.x[3] / math.pi), 6),
        'Phi_4X_minus_pi/2_rad': round(float(o4.x[3] - math.pi / 2.0), 6),
        'a_u_d_l_over_pi': [round(float(x * o4.x[3] / math.pi), 6) for x in (-1.0, 0.6, 0.4)],
        'M2_xiu_c25': [round(float(x), 4) for x in o4.x[:3]],
        'chi2': round(e4[0], 3),
        'max17': round(e4[1], 4),
        'max_pull': f"{NAMES17[wp4]}({e4[3][wp4]:+.2f}s)",
    }

    # Baseline 5p_A and 2p_sqrt3 for comparison
    e_base_5pA = eval_5p_phys(ts, B0s, Msss, tgt_16, REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'],
                              REF_5P['au_pi'], REF_5P['ad_pi'])

    # --------------------------------------------------------------------------
    # 2B. Direct n_{4X} Tits Lift Matrix Action on {4, X} inside U_5, D_5, L_5
    # --------------------------------------------------------------------------
    N240, m4X = build_tits_n4X()
    d8 = nl.d8
    qu5 = nl.get_pl(d8['QUc'][0], Pc + list(P0))
    uc5 = nl.get_pl(d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(d8['QDc'][0], Pc + list(P0))
    dc10 = nl.get_pl(d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(d8['LM'], P10_ORD)

    def sub_lift(roots):
        ii = [nl.INDEX[r] for r in roots]
        M = N240[np.ix_(ii, ii)].astype(np.float64)
        # Verify N240 maps span(roots) into span(roots)!
        assert np.allclose(M.T @ M, np.eye(len(roots)), atol=1e-12)
        return M

    N_qu = sub_lift(qu5)
    N_uc = sub_lift(uc5)
    N_qd = sub_lift(qd5)
    N_dc = sub_lift(dc10)
    N_ec = sub_lift(ec5)
    N_lm = sub_lift(lm10)

    # Verify CRY-1632 properties on light vs heavy!
    assert np.allclose(N_qu[:3, :3], np.eye(3))
    assert np.allclose(N_qu[3:, 3:] @ N_qu[3:, 3:], -np.eye(2))
    assert np.allclose(N_dc[:3, :3], np.eye(3))
    assert np.allclose(N_dc[9, 9], 1.0)  # P0 = {4,X} fixed with +1
    assert np.allclose(N_dc[3:9, 3:9] @ N_dc[3:9, 3:9], -np.eye(6))
    assert np.allclose(N_lm[:3, :3], np.eye(3))
    assert np.allclose(N_lm[9, 9], 1.0)
    assert np.allclose(N_lm[3:9, 3:9] @ N_lm[3:9, 3:9], -np.eye(6))

    # Extract heavy generators J = N|_{heavy} (with J^2 = -I on {4,X} and cross {k4,kX}, 0 on P0)
    J_quH = N_qu[3:5, 3:5]
    J_ucH = N_uc[3:5, 3:5]
    J_qdH = N_qd[3:5, 3:5]
    J_dcH = N_dc[3:, 3:].copy(); J_dcH[6, 6] = 0.0  # 0 on P0 fixed state, J^2 = -I_6 on 6 cross states!
    J_ecH = N_ec[3:5, 3:5]
    J_lmH = N_lm[3:, 3:].copy(); J_lmH[6, 6] = 0.0

    # Build raw U5, D5, L5 at REF_5P['c25']
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF_5P['c25']})
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / REF_5P['M1']) * v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))

    s10 = np.array([1.0 / REF_5P['M1'], 1.0 / REF_5P['M2'], 1.0], dtype=np.float64)
    sdc = np.array([REF_5P['c25'], 1.0 / REF_5P['B'], REF_5P['B']], dtype=np.float64)

    def eval_schur_custom(U_sch, D_sch, L_sch, xiu=REF_5P['xi_u']):
        Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * U_sch)
        Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - D_sch)
        Lc = s10[:, None] * (L5[:3, :3] - L_sch)
        _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
        m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
        dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
        pulls = np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
        return float(np.sum(pulls ** 2)), m17, pulls

    # Also inspect eigenvalues/vectors of N_qu, N_uc, N_dc, N_lm on heavy subspace
    def eig_proj_2x2(J2, sign=+1):
        # J2^2 = -I -> eigenvalues +-i; projector P_s = (I - i*s*J2)/2 has J2 P_s = +i*s*P_s
        return 0.5 * (np.eye(2, dtype=np.complex128) - 1j * sign * J2)

    # Test suite of direct n_{4X} replacements (NO poking!)
    mirror_lift_tests = []

    # 1) Pure real n_{4X} insertion on heavy blocks (both sides, left only, right only, inverse)
    U_base = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_base = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_base = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    real_variants = [
        ('0_baseline_no_phases (a=0)', U_base, D_base, L_base),
        ('real_n4X_left_on_U_D_L',
         U5[:3, 3:5] @ la.inv(N_qu[3:5, 3:5] @ U5[3:5, 3:5]) @ U5[3:5, :3],
         D5[:3, 3:] @ la.pinv(N_qd[3:5, 3:5] @ D5[3:, 3:]) @ D5[3:, :3],
         L5[:3, 3:] @ la.pinv(N_ec[3:5, 3:5] @ L5[3:, 3:]) @ L5[3:, :3]),
        ('real_n4X_right_on_U_D_L',
         U5[:3, 3:5] @ la.inv(U5[3:5, 3:5] @ N_uc[3:5, 3:5]) @ U5[3:5, :3],
         D5[:3, 3:] @ la.pinv(D5[3:, 3:] @ N_dc[3:, 3:]) @ D5[3:, :3],
         L5[:3, 3:] @ la.pinv(L5[3:, 3:] @ N_lm[3:, 3:]) @ L5[3:, :3]),
        ('real_n4X_both_sides_on_U_D_L',
         U5[:3, 3:5] @ la.inv(N_qu[3:5, 3:5] @ U5[3:5, 3:5] @ N_uc[3:5, 3:5]) @ U5[3:5, :3],
         D5[:3, 3:] @ la.pinv(N_qd[3:5, 3:5] @ D5[3:, 3:] @ N_dc[3:, 3:]) @ D5[3:, :3],
         L5[:3, 3:] @ la.pinv(N_ec[3:5, 3:5] @ L5[3:, 3:] @ N_lm[3:, 3:]) @ L5[3:, :3]),
        ('real_n4X_sandwich_N*M_HH^{-1}*N^T',
         U5[:3, 3:5] @ N_qu[3:5, 3:5] @ la.inv(U5[3:5, 3:5]) @ N_uc[3:5, 3:5].T @ U5[3:5, :3],
         D5[:3, 3:] @ N_dc[3:, 3:] @ la.pinv(D5[3:, 3:]) @ N_qd[3:5, 3:5].T @ D5[3:, :3],
         L5[:3, 3:] @ N_lm[3:, 3:] @ la.pinv(L5[3:, 3:]) @ N_ec[3:5, 3:5].T @ L5[3:, :3]),
    ]
    for nm, Us, Ds, Ls in real_variants:
        ev = eval_schur_custom(Us, Ds, Ls)
        wp = int(np.argmax(np.abs(ev[2])))
        mirror_lift_tests.append({
            'mode': nm, 'chi2': round(ev[0], 2), 'max17': round(ev[1], 4),
            'max_pull': f"{NAMES17[wp]}({ev[2][wp]:+.2f}s)",
        })

    # 2) Kept-sector (+i / -i) projections of n_{4X} on heavy {4, X} (CRY-1632 / CRY-1746)
    for sL in (+1, -1):
        for sR in (+1, -1):
            Pq = eig_proj_2x2(J_quH, sL)
            Pu = eig_proj_2x2(J_ucH, sR)
            # In D/L, keep 2x7 restricted to the sL sector of Q_H / e^c_H, and sR sector of cross 5bar!
            U_s = U5[:3, 3:5] @ la.pinv(Pq @ U5[3:5, 3:5] @ Pu) @ U5[3:5, :3]
            P_dc_7 = np.eye(7, dtype=np.complex128)
            P_dc_7[:6, :6] = 0.5 * (np.eye(6, dtype=np.complex128) - 1j * sR * J_dcH[:6, :6])
            P_lm_7 = np.eye(7, dtype=np.complex128)
            P_lm_7[:6, :6] = 0.5 * (np.eye(6, dtype=np.complex128) - 1j * sR * J_lmH[:6, :6])
            P_qd = eig_proj_2x2(J_qdH, sL)
            P_ec = eig_proj_2x2(J_ecH, sL)
            D_s = D5[:3, 3:] @ la.pinv(P_qd @ D5[3:, 3:] @ P_dc_7) @ D5[3:, :3]
            L_s = L5[:3, 3:] @ la.pinv(P_ec @ L5[3:, 3:] @ P_lm_7) @ L5[3:, :3]
            ev = eval_schur_custom(U_s, D_s, L_s)
            wp = int(np.argmax(np.abs(ev[2])))
            mirror_lift_tests.append({
                'mode': f'sector_proj_L({sL:+d}i)_R({sR:+d}i)',
                'chi2': round(ev[0], 2), 'max17': round(ev[1], 4),
                'max_pull': f"{NAMES17[wp]}({ev[2][wp]:+.2f}s)",
            })

    # 3) Matrix exponential exp(a_f * J_4X) on heavy blocks with (a_u, a_d, a_l) = (-1, 3/5, 2/5) * Phi_4X!
    for ph_nm, ph_val in [('pi/2', math.pi / 2.0), ('opt_5pA_0.5207pi', 0.520726 * math.pi)]:
        au, ad, al = -1.0 * ph_val, 0.6 * ph_val, 0.4 * ph_val
        for side in ('left_Q_only', 'right_5bar_uc_only', 'symmetric_half_both'):
            if side == 'left_Q_only':
                U_m = U5[:3, 3:5] @ la.expm(au * J_quH) @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
                D_m = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ la.expm(ad * J_qdH) @ D5[3:, :3]
                L_m = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ la.expm(al * J_ecH) @ L5[3:, :3]
            elif side == 'right_5bar_uc_only':
                U_m = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ la.expm(au * J_ucH) @ U5[3:5, :3]
                D_m = D5[:3, 3:] @ la.expm(ad * J_dcH) @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
                L_m = L5[:3, 3:] @ la.expm(al * J_lmH) @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
            else:
                U_m = U5[:3, 3:5] @ la.expm(0.5 * au * J_quH) @ la.inv(U5[3:5, 3:5]) @ la.expm(0.5 * au * J_ucH) @ U5[3:5, :3]
                D_m = D5[:3, 3:] @ la.expm(0.5 * ad * J_dcH) @ la.pinv(D5[3:, 3:]) @ la.expm(0.5 * ad * J_qdH) @ D5[3:, :3]
                L_m = L5[:3, 3:] @ la.expm(0.5 * al * J_lmH) @ la.pinv(L5[3:, 3:]) @ la.expm(0.5 * al * J_ecH) @ L5[3:, :3]
            ev = eval_schur_custom(U_m, D_m, L_m)
            wp = int(np.argmax(np.abs(ev[2])))
            mirror_lift_tests.append({
                'mode': f'mat_expm_J4X_{side}_Phi={ph_nm}',
                'chi2': round(ev[0], 2), 'max17': round(ev[1], 4),
                'max_pull': f"{NAMES17[wp]}({ev[2][wp]:+.2f}s)",
            })

    return {
        'baseline_5pA': {
            'chi2': round(e_base_5pA[0], 4),
            'max17': round(e_base_5pA[1], 4),
            'au_ad_al_over_pi': [REF_5P['au_pi'], REF_5P['ad_pi'], REF_5P['al_pi']],
        },
        'one_angle_fixed_candidates': one_angle_fixed,
        'one_angle_fits': one_angle_fits,
        'direct_n4X_matrix_tests': mirror_lift_tests,
        'n4X_blocks': {
            'N_qu_heavy': N_qu[3:5, 3:5].tolist(),
            'N_uc_heavy': N_uc[3:5, 3:5].tolist(),
            'N_qd_heavy': N_qd[3:5, 3:5].tolist(),
            'N_ec_heavy': N_ec[3:5, 3:5].tolist(),
            'N_dc_heavy_diag_and_2x2s': N_dc[3:, 3:].tolist(),
        },
    }


def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)

    p1 = run_part1_E18(ts, B0s, Msss, tgt_16)
    p2 = run_part2_lifted_mirror(ts, B0s, Msss, tgt_16)

    out = {
        'runtime_s': round(time.time() - t0, 3),
        'part1_E18': p1,
        'part2_5eq3plus2': p2,
    }
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(out, f, indent=2)

    print(f"RUN 2067 COMPLETED IN {out['runtime_s']:.3f}s")
    print("=" * 80)
    print("=== PART 1: EXACT E18 (1 + lam18) MECHANISM, NORMS, & P_cp ===")
    print(json.dumps(p1, indent=2))
    print("=" * 80)
    print("=== PART 2: 5 = 3 + 2 LIFTED-MIRROR PHASE LAW & DIRECT n4X ===")
    print(json.dumps(p2, indent=2))
    print("=" * 80)


if __name__ == '__main__':
    main()
