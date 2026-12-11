"""Run 2055: Round 5 loop — Coxeter phase sum rule (-8,+6,+2)*pi/15, linear scales (10,15,3,20,10/19), complex G10 on 1-op, <1.005x at MZ, 70-dps check."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import json, time, math, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import (
    P0, Pc, Pcp, CROSS, P10_ORD, Pcp_IDX, H_DN_ALL, H_UP_ALL, NAMES17, DCK_REF,
    B_RAW, SYM_POOL, TGTS, canon_vecs, build_blk_c0, build_tensors_c0,
    precompute_neu_basis, neu_solve_from_basis, eval_from_mats, score17,
    _run_sm_rge, get_sm_target, eval_mp70_vecs,
)

def eval_linear(ts, rn, M1, M2, d1, d2, d3, xi_u, xi_d_ph, xi_l_ph, tanb, tgt, a3, mm=(0, 0.0, 0.0)):
    U10, Unu, r21, _ = rn
    v0 = U10[:, 0]; k_m, cd, cl = mm
    vk = U10[:, k_m] if k_m > 0 else v0
    vd = (v0 + cd * vk); vd /= la.norm(vd); vl = (v0 + cl * vk); vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(vl, ts['TL'], (0, 0))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0], float); sdc = np.array([d1, d2, d3], float)
    Uc = (s10[:, None]*s10[None, :])*(U5[:3, :3] - xi_u*np.exp(1j*a3[0])*U5[:3, 3:5]@la.inv(U5[3:5, 3:5])@U5[3:5, :3])
    Dc = (s10[:, None]*sdc[None, :])*(D5[:3, :3] - xi_d_ph*np.exp(1j*a3[1])*D5[:3, 3:]@la.pinv(D5[3:, 3:])@D5[3:, :3])
    Lc = s10[:, None]*(L5[:3, :3] - xi_l_ph*np.exp(1j*a3[2])*L5[:3, 3:]@la.pinv(L5[3:, 3:])@L5[3:, :3])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb)

def eval_exps(ts, rn, ex7, a3, tgt, mm=(0, 0.0, 0.0)):
    """7 non-zero exponents [s10_0, s10_1, d1, d2, d3, ku, tb] with xi_d_exp=xi_l_exp=0."""
    return eval_linear(ts, rn, nl.LAM38**(-ex7[0]), nl.LAM38**(-ex7[1]),
                       nl.LAM38**ex7[2], nl.LAM38**ex7[3], nl.LAM38**ex7[4],
                       nl.LAM38**ex7[5], 1.0, 1.0, nl.LAM38**ex7[6], tgt, a3, mm)

# ==============================================================================
# WORKER 1: Coxeter phase sum rule au+ad+al=0 & (-8,+6,+2)*pi/15
# ==============================================================================
def w1_coxeter_phase_sum_rule_test():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    rows = []

    # 1. Enforce au + ad + al = 0 (al = -au - ad): k=10 (7 exps + 2 ph + c25) and k=9 (6 mirror exps + 2 ph + c25)
    for tag, is_m in [('sum0_7exp(10p)', False), ('sum0_6mir(9p)', True)]:
        p0 = ([-25.08,-10.74,-2.21, 8.12, 9.61, 3.75] if is_m else [-25.08,-10.74,-2.23,-8.16,8.10,9.61,3.73]) + [-0.53*math.pi, 0.40*math.pi, 0.53]
        lo = ([-40,-40,-15,0,0,-5] if is_m else [-40]*7) + [-math.pi,-math.pi,0.1]
        hi = ([0,0,15,20,25,15] if is_m else [40]*7) + [math.pi,math.pi,1.2]
        def ev(p, m=is_m):
            rn = neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[-1]})
            if rn is None: return 1e9, np.ones(17)*10., 0., 0.
            ex7 = [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]] if m else p[:7]
            au, ad = p[-3], p[-2]
            _, f16, _, dck, dpm = eval_exps(ts, rn, ex7, [au, ad, -au-ad], tgt_2L)
            m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
        r = least_squares(lambda p: np.log(np.maximum(ev(p)[1], 1e-20)), p0, bounds=(lo, hi), max_nfev=450)
        m17, f17, dck, dpm = ev(r.x); wi = int(np.argmax(f17))
        au, ad = r.x[-3]/math.pi, r.x[-2]/math.pi
        rows.append({'tag': tag, 'k': len(p0), 'max17': round(m17,4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                     'd_ckm': round(dck,2), 'd_pmns': round(dpm,2), 'a_pi': [round(au,4), round(ad,4), round(-au-ad,4)],
                     'c25': round(float(r.x[-1]),4), 'ex': np.round(r.x[:-3],3).tolist()})

    # 2. Freeze phases to exact Coxeter sum-zero triples (k_tot = 7 with c25, k_tot = 6 with c25=10/19!)
    cox_ph = [
        ('pi/15*(-8,6,2)', (-8/15, 6/15, 2/15)),
        ('pi/15*(-8,7,1)', (-8/15, 7/15, 1/15)),
        ('pi/15*(-7,5,2)', (-7/15, 5/15, 2/15)),
        ('pi/15*(-9,7,2)', (-9/15, 7/15, 2/15)),
        ('pi/8*(-4,3,1)', (-4/8, 3/8, 1/8)),
        ('pi/24*(-13,10,3)', (-13/24, 10/24, 3/24)),
        ('pi/24*(-13,9,4)', (-13/24, 9/24, 4/24)),
    ]
    cox_hits = []
    for ptag, (au_p, ad_p, al_p) in cox_ph:
        a3 = [au_p*math.pi, ad_p*math.pi, al_p*math.pi]
        # 7p (+c25)
        r7 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(
            ts, neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[6]}), [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a3, tgt_2L)[1],
            eval_exps(ts, neu_solve_from_basis(B0s, Msss, {'38':1.,'25':p[6]}), [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a3, tgt_2L)[3])[1], 1e-20)),
            [-25.08,-10.74,-2.21,8.12,9.61,3.75, 0.53], bounds=([-40,-40,-15,0,0,-5,0.1], [0,0,15,20,25,15,1.2]), max_nfev=350)
        rn7 = neu_solve_from_basis(B0s, Msss, {'38':1.,'25':r7.x[6]})
        _, f7, _, d7, dp7 = eval_exps(ts, rn7, [r7.x[0],r7.x[1],r7.x[2],-r7.x[3],r7.x[3],r7.x[4],r7.x[5]], a3, tgt_2L)
        m7, F7 = score17(f7, d7)
        # 6p (fixed c25 = 10/19)
        rn6 = neu_solve_from_basis(B0s, Msss, {'38':1.,'25':10/19})
        r6 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(
            ts, rn6, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a3, tgt_2L)[1],
            eval_exps(ts, rn6, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a3, tgt_2L)[3])[1], 1e-20)),
            list(r7.x[:6]), bounds=([-40,-40,-15,0,0,-5], [0,0,15,20,25,15]), max_nfev=300)
        _, f6, _, d6, dp6 = eval_exps(ts, rn6, [r6.x[0],r6.x[1],r6.x[2],-r6.x[3],r6.x[3],r6.x[4],r6.x[5]], a3, tgt_2L)
        m6, F6 = score17(f6, d6)
        cox_hits.append((round(m7,4), round(m6,4), ptag, f"{NAMES17[int(np.argmax(F6))]}({np.max(F6):.3f}x)",
                         round(d6,2), round(dp6,2), round(float(r7.x[6]),4), np.round(r6.x, 3).tolist()))
    cox_hits.sort()
    return {'worker': 'w1_coxeter_phase_sum_rule_test', 'elapsed': round(time.time()-t0, 2),
            'sum0_rungs': rows, 'frozen_coxeter_phases_6p_7p': cox_hits}

# ==============================================================================
# WORKER 2: Exact linear-space rational scale hypothesis (10, 15, 3, ~20, ~1165, 10/19)
# ==============================================================================
def w2_exact_linear_scale_test_10_15_3_20():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    a3 = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 10.0/19.0})

    # Convert 6-param optimum to linear scales directly!
    ex6_0 = [-25.08, -10.74, -2.21, 8.12, 9.61, 3.75]
    lin0 = {
        'M1': round(nl.LAM38**25.08, 3), 'M2': round(nl.LAM38**10.74, 3),
        'd1': round(nl.LAM38**-2.21, 4), 'B=1/d2=d3': round(nl.LAM38**8.12, 4),
        'xi_u': round(nl.LAM38**9.61, 4), 'tanb': round(nl.LAM38**3.75, 4),
    }

    rungs = []
    # L_A (5p): xi_u=15, free (M1, M2, d1, B, tanb)
    rA = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], z[2], 1/z[3], z[3], 15.0, 1., 1., z[4], tgt_2L, a3)[1],
                                                          eval_linear(ts, rn, z[0], z[1], z[2], 1/z[3], z[3], 15.0, 1., 1., z[4], tgt_2L, a3)[3])[1], 1e-20)),
                       [1165., 20.5, 0.53, 10.0, 2.9], bounds=([500,5,0.1,2,0.5], [3000,100,2,50,15]), max_nfev=300)
    _, fA, _, dA, dpA = eval_linear(ts, rn, rA.x[0], rA.x[1], rA.x[2], 1/rA.x[3], rA.x[3], 15.0, 1., 1., rA.x[4], tgt_2L, a3)
    mA, FA = score17(fA, dA)
    rungs.append({'rung': 'LA_5p_xiu15', 'k': 5, 'max17': round(mA,4), 'worst17': f"{NAMES17[int(np.argmax(FA))]}({np.max(FA):.3f}x)",
                  'd_ckm': round(dA,2), 'd_pmns': round(dpA,2), 'M1_M2_d1_B_tb': np.round(rA.x, 4).tolist()})

    # L_B (4p): xi_u=15, B=10 -> free (M1, M2, d1, tanb)
    rB = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], z[2], 0.1, 10.0, 15.0, 1., 1., z[3], tgt_2L, a3)[1],
                                                          eval_linear(ts, rn, z[0], z[1], z[2], 0.1, 10.0, 15.0, 1., 1., z[3], tgt_2L, a3)[3])[1], 1e-20)),
                       [1165., 20.5, 0.53, 2.9], bounds=([500,5,0.1,0.5], [3000,100,2,15]), max_nfev=300)
    _, fB, _, dB, _ = eval_linear(ts, rn, rB.x[0], rB.x[1], rB.x[2], 0.1, 10.0, 15.0, 1., 1., rB.x[3], tgt_2L, a3)
    mB, FB = score17(fB, dB)
    rungs.append({'rung': 'LB_4p_xiu15_B10', 'k': 4, 'max17': round(mB,4), 'worst17': f"{NAMES17[int(np.argmax(FB))]}({np.max(FB):.3f}x)",
                  'd_ckm': round(dB,2), 'M1_M2_d1_tb': np.round(rB.x, 4).tolist()})

    # L_C (3p): xi_u=15, B=10, d1=10/19 -> free (M1, M2, tanb)
    rC = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., z[2], tgt_2L, a3)[1],
                                                          eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., z[2], tgt_2L, a3)[3])[1], 1e-20)),
                       [1165., 20.5, 2.9], bounds=([500,5,0.5], [3000,100,15]), max_nfev=250)
    _, fC, _, dC, _ = eval_linear(ts, rn, rC.x[0], rC.x[1], 10/19, 0.1, 10.0, 15.0, 1., 1., rC.x[2], tgt_2L, a3)
    mC, FC = score17(fC, dC)
    rungs.append({'rung': 'LC_3p_xiu15_B10_d1_10_19', 'k': 3, 'max17': round(mC,4), 'worst17': f"{NAMES17[int(np.argmax(FC))]}({np.max(FC):.3f}x)",
                  'd_ckm': round(dC,2), 'M1_M2_tb': np.round(rC.x, 4).tolist()})

    # L_D (2p): tanb=3 too, at 1e16 and 1e14
    for sc_nm, tgt in [('SM1e16', tgt_2L), ('SM1e14', get_sm_target(1e14, True)[0])]:
        rD = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[1],
                                                              eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[3])[1], 1e-20)),
                           [1165., 20.5], bounds=([500,5], [3000,100]), max_nfev=200)
        _, fD, _, dD, _ = eval_linear(ts, rn, rD.x[0], rD.x[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)
        mD, FD = score17(fD, dD)
        rungs.append({'rung': f'LD_2p_tb3_{sc_nm}', 'k': 2, 'max17': round(mD,4), 'worst17': f"{NAMES17[int(np.argmax(FD))]}({np.max(FD):.3f}x)",
                      'd_ckm': round(dD,2), 'M1_M2': np.round(rD.x, 3).tolist()})

    # L_E (0p!): Scan algebraic M1, M2 with (xi_u=15, B=10, d1=10/19, tanb=2.9 vs 3.0)
    z0_hits = []
    M1_cands = [('1152=3*384', 1152.0), ('1155=5*231', 1155.0), ('1156=34^2', 1156.0), ('1160', 1160.0), ('1170', 1170.0), ('1188=33*36', 1188.0), ('1200=48*25', 1200.0)]
    M2_cands = [('20', 20.0), ('41/2', 20.5), ('21', 21.0), ('15*sqrt2', 15*math.sqrt(2)), ('10*phi^2/1.28?', 20.5)]
    for tb_nm, tb_v in (('tb=2.9', 2.9), ('tb=3.0', 3.0), ('tb=20/7', 20.0/7.0), ('tb=11/4', 2.75)):
        for m1n, m1v in M1_cands:
            for m2n, m2v in M2_cands[:4]:
                _, f0, _, d0, dp0 = eval_linear(ts, rn, m1v, m2v, 10/19, 0.1, 10.0, 15.0, 1., 1., tb_v, tgt_2L, a3)
                m0, F0 = score17(f0, d0)
                z0_hits.append((round(m0,4), m1n, m2n, tb_nm, f"{NAMES17[int(np.argmax(F0))]}({np.max(F0):.3f}x)", round(d0,1)))
    z0_hits.sort()
    return {'worker': 'w2_exact_linear_scale_test_10_15_3_20', 'elapsed': round(time.time()-t0, 2),
            'lin_from_ex6': lin0, 'rungs': rungs, 'top6_zero_param': z0_hits[:6]}

# ==============================================================================
# WORKER 3: Sweep log10(mu) from 12 to 19 to find exact unification scale
# ==============================================================================
def w3_exact_scale_where_tanb_is_3_and_b_is_10():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    a3 = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 10.0/19.0})
    rows = []
    for lp in [12.0 + 0.5*i for i in range(15)]:
        mu = 10.0**lp
        tgt, _ = get_sm_target(mu, True)
        # 3p (M1, M2, d1) with xi_u=15, B=10, tanb=3
        r3 = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], z[2], 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[1],
                                                              eval_linear(ts, rn, z[0], z[1], z[2], 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[3])[1], 1e-20)),
                           [1160., 20.5, 0.53], bounds=([500,5,0.1], [3000,100,2]), max_nfev=150)
        _, f3, _, d3, _ = eval_linear(ts, rn, r3.x[0], r3.x[1], r3.x[2], 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)
        m3, F3 = score17(f3, d3)
        # 2p (M1, M2) with d1=10/19 too
        r2 = least_squares(lambda z: np.log(np.maximum(score17(eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[1],
                                                              eval_linear(ts, rn, z[0], z[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)[3])[1], 1e-20)),
                           [r3.x[0], r3.x[1]], bounds=([500,5], [3000,100]), max_nfev=120)
        _, f2, _, d2, _ = eval_linear(ts, rn, r2.x[0], r2.x[1], 10/19, 0.1, 10.0, 15.0, 1., 1., 3.0, tgt, a3)
        m2, F2 = score17(f2, d2)
        rows.append({'log10_mu': lp, '3p_max17': round(m3,4), '3p_d1': round(float(r3.x[2]),4),
                     '2p_max17': round(m2,4), '2p_worst': f"{NAMES17[int(np.argmax(F2))]}({np.max(F2):.3f}x)",
                     'M1_M2': [round(float(r2.x[0]),1), round(float(r2.x[1]),2)], 'd_ckm': round(d2,1)})
    return {'worker': 'w3_exact_scale_where_tanb_is_3_and_b_is_10', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 4: Complex G10 mode mixing on 1-op (E38+c25*E25) & 2-op (Tier2)
# ==============================================================================
def w4_complex_G10_mode_on_1op_and_2op():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    t38 = build_tensors_c0(B_RAW['38'].conj(), B_RAW['38'].conj(), B_RAW['38'].conj())
    t25 = build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())

    def scan_complex(nm, mode_type, x7_0, a3_0):
        # Test shared complex vd=vl = v0 + (cr+1j*ci)*vk across k=1..9 (13p < 17 obs!)
        shared_hits = []
        for km in range(1, 10):
            def ev_s(p, k_=km):
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[10]})
                if rn is None: return 1e9, np.ones(17)*10., 0.0
                if mode_type == '1op': ts = {kk: t38[kk] + p[10]*t25[kk] for kk in ('TU','TD','TL')}
                else: ts = {'TU': t25['TU'], 'TD': t38['TD']+p[10]*t25['TD'], 'TL': t25['TL']}
                c = p[11] + 1j*p[12]
                _, f16, _, dck, _ = eval_exps(ts, rn, p[:7], p[7:10], tgt_2L, (k_, c, c))
                m17, f17 = score17(f16, dck); return m17, f17, dck
            r = least_squares(lambda p: np.log(np.maximum(ev_s(p)[1], 1e-20)), x7_0+a3_0+[0.53, 0.02, 0.02],
                              bounds=([-40]*7+[-math.pi]*3+[0.1,-1.5,-1.5], [40]*7+[math.pi]*3+[1.5,1.5,1.5]), max_nfev=300)
            m17, f17, dck = ev_s(r.x); wi = int(np.argmax(f17))
            shared_hits.append((round(m17,4), km, f"{NAMES17[wi]}({f17[wi]:.3f}x)", round(dck,1), np.round(r.x[10:],4).tolist()))
        shared_hits.sort()
        # Top 2 modes with separate complex (cd, cl): 15p < 17 obs
        sep_hits = []
        for _, km, _, _, _ in shared_hits[:2]:
            def ev_d(p, k_=km):
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[10]})
                if rn is None: return 1e9, np.ones(17)*10., 0.0
                if mode_type == '1op': ts = {kk: t38[kk] + p[10]*t25[kk] for kk in ('TU','TD','TL')}
                else: ts = {'TU': t25['TU'], 'TD': t38['TD']+p[10]*t25['TD'], 'TL': t25['TL']}
                _, f16, _, dck, _ = eval_exps(ts, rn, p[:7], p[7:10], tgt_2L, (k_, p[11]+1j*p[12], p[13]+1j*p[14]))
                m17, f17 = score17(f16, dck); return m17, f17, dck
            r = least_squares(lambda p: np.log(np.maximum(ev_d(p)[1], 1e-20)), x7_0+a3_0+[0.53,0.02,0.02,0.02,0.02],
                              bounds=([-40]*7+[-math.pi]*3+[0.1]+[-1.5]*4, [40]*7+[math.pi]*3+[1.5]+[1.5]*4), max_nfev=350)
            m17, f17, dck = ev_d(r.x); wi = int(np.argmax(f17))
            sep_hits.append((round(m17,4), km, f"{NAMES17[wi]}({f17[wi]:.3f}x)", round(dck,1), np.round(r.x[10:],4).tolist()))
        return {'shared_13p_top3': shared_hits[:3], 'sep_15p_top2': sep_hits}

    res_1op = scan_complex('1op', '1op', [-25.5,-10.7,-3.2,-10.5,7.2,7.2,3.5], [-0.6*math.pi,0.8*math.pi,0.2*math.pi])
    res_2op = scan_complex('2op', '2op', [-25.0,-10.8,-3.2,-9.9,7.4,7.3,3.5], [-0.55*math.pi,0.6*math.pi,0.18*math.pi])
    return {'worker': 'w4_complex_G10_mode_on_1op_and_2op', 'elapsed': round(time.time()-t0, 2), '1op': res_1op, '2op': res_2op}

# ==============================================================================
# WORKER 5: Push direct 2-loop MZ fit below 1.005x across all 17 PDG obs
# ==============================================================================
def w5_push_17obs_below_1p005_at_MZ_2loop():
    t0 = time.time()
    MZ, vEW = 91.1876, 174.104
    _, (g1_g, g2_g, g3_g, lam_g, yt_g) = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    ts = build_tensors_c0((B_RAW['25']-(1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj())

    def ev_mz(w_nu, ex7, a3, mm=(0,0.,0.), nsteps=70):
        rn = neu_solve_from_basis(B0s, Msss, w_nu)
        if rn is None: return 1e9, np.ones(17)*10., 0., 0.
        U10, Unu, _, evn = rn; v0 = U10[:, 0]; k_m, cd, cl = mm
        vk = U10[:, k_m] if k_m > 0 else v0
        vd = (v0 + cd*vk); vd /= la.norm(vd); vl = (v0 + cl*vk); vl /= la.norm(vl)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)); D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(vl, ts['TL'], (0,0))
        s10 = nl.LAM38**np.array([ex7[0],ex7[1],0.]); sdc = nl.LAM38**np.array(ex7[2:5]); tanb = nl.LAM38**ex7[6]
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**ex7[5])*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:,None]*(L5[:3,:3]-np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        sc = yt_g / (la.svd(Uc, compute_uv=False)[0] * tanb)
        YuG, YdG, YeG = (Uc*tanb)*sc, Dc*sc, Lc.conj().T*sc
        mnu_g = np.sqrt(np.maximum(evn, 0)); kapG = Unu.conj()@np.diag(mnu_g/mnu_g[2]*0.05)@Unu.conj().T
        _, _, _, YuM, YdM, YeM, kapM, _ = _run_sm_rge(g1_g, g2_g, g3_g, YuG, YdG, YeG, kapG, 1e16, MZ, True, nsteps, lam_g)
        eu, Uu = np.linalg.eigh(0.5*(YuM@YuM.conj().T+(YuM@YuM.conj().T).conj().T))
        ed, Ud = np.linalg.eigh(0.5*(YdM@YdM.conj().T+(YdM@YdM.conj().T).conj().T))
        el, Ue = np.linalg.eigh(0.5*(YeM@YeM.conj().T+(YeM@YeM.conj().T).conj().T))
        ek, UnuM = np.linalg.eigh(0.5*(kapM.conj().T@kapM+(kapM.conj().T@kapM).conj().T))
        mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vEW, np.sqrt(np.maximum(ed,0))*vEW, np.sqrt(np.maximum(el,0))*vEW, np.sqrt(np.maximum(ek,0))
        r21M = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
        V = Uu.conj().T @ Ud; Up = Ue.conj().T @ UnuM
        s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
        Qc = V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]); Qp = Up[0,1]*Up[1,2]*np.conj(Up[0,2])*np.conj(Up[1,1])
        J, Jp = float(np.imag(Qc)), float(np.imag(Qp))
        V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
        c13q = math.sqrt(max(1e-30, 1 - V02**2)); s12q = min(1.0, V01/c13q); s23q = min(1.0, V12/c13q)
        c12q, c23q = math.sqrt(max(1e-30, 1 - s12q**2)), math.sqrt(max(1e-30, 1 - s23q**2))
        sin_dq = max(-1.0, min(1.0, J/max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)))
        cos_dq = (V10**2-(s12q**2*c23q**2+c12q**2*s23q**2*V02**2))/max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
        dckM = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
        s12p = math.sqrt(min(1.0, float(abs(Up[0,1])**2)/c13)); c12p = math.sqrt(max(1e-30, 1 - s12p**2))
        s23p = math.sqrt(min(1.0, float(abs(Up[1,2])**2)/c13)); c23p = math.sqrt(max(1e-30, 1 - s23p**2))
        sin_dp = max(-1.0, min(1.0, Jp/max(1e-30, s12p*c12p*s23p*c23p*c13*math.sqrt(max(1e-30,s13)))))
        cos_dp = (float(abs(Up[1,0])**2)-(s12p**2*c23p**2+c12p**2*s23p**2*s13))/max(1e-30, 2*s12p*c12p*s23p*c23p*math.sqrt(max(1e-30,s13)))
        dpmM = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
        preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                          mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                          float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21M])
        f16 = np.maximum(preds/TGTS['MZ'], TGTS['MZ']/np.maximum(preds, 1e-30))
        m17, f17 = score17(f16, dckM); return m17, f17, dckM, dpmM

    rungs = []
    # 1. 9p: 6 mirror exps + sum-0 phases + c25
    r9 = least_squares(lambda p: np.log(np.maximum(ev_mz({'38':1.,'25':p[8]}, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], [p[6],p[7],-p[6]-p[7]])[1], 1e-20)),
                       [-25.08,-10.74,-2.23,8.13,9.61,3.73, -0.53*math.pi,0.40*math.pi, 0.528],
                       bounds=([-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1], [0,0,15,20,25,15,math.pi,math.pi,1.2]), max_nfev=80, ftol=1e-7)
    m9, f9, d9, dp9 = ev_mz({'38':1.,'25':r9.x[8]}, [r9.x[0],r9.x[1],r9.x[2],-r9.x[3],r9.x[3],r9.x[4],r9.x[5]], [r9.x[6],r9.x[7],-r9.x[6]-r9.x[7]], nsteps=260)
    rungs.append({'tag': '9p_6mir_sum0_MZ', 'k': 9, 'max17_MZ': round(m9,4), 'worst17': f"{NAMES17[int(np.argmax(f9))]}({np.max(f9):.3f}x)", 'd_ckm': round(d9,2), 'd_pmns': round(dp9,2)})

    # 2. 11p: 6 mirror exps + sum-0 phases + c25 + G10 mode k=8 (cd, cl)
    r11 = least_squares(lambda p: np.log(np.maximum(ev_mz({'38':1.,'25':p[8]}, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], [p[6],p[7],-p[6]-p[7]], (8,p[9],p[10]))[1], 1e-20)),
                        list(r9.x)+[-0.001, -0.003],
                        bounds=([-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,-0.5,-0.5], [0,0,15,20,25,15,math.pi,math.pi,1.2,0.5,0.5]), max_nfev=80, ftol=1e-7)
    m11, f11, d11, dp11 = ev_mz({'38':1.,'25':r11.x[8]}, [r11.x[0],r11.x[1],r11.x[2],-r11.x[3],r11.x[3],r11.x[4],r11.x[5]], [r11.x[6],r11.x[7],-r11.x[6]-r11.x[7]], (8,r11.x[9],r11.x[10]), 260)
    rungs.append({'tag': '11p_6mir_sum0_G10k8_MZ', 'k': 11, 'max17_MZ': round(m11,4), 'worst17': f"{NAMES17[int(np.argmax(f11))]}({np.max(f11):.3f}x)",
                  'd_ckm': round(d11,2), 'd_pmns': round(dp11,2), 'cd_cl': [round(float(r11.x[9]),4), round(float(r11.x[10]),4)]})

    # 3. 13p: 7 exps + 3 phases + c25 + G10 mode k=8 (cd, cl)
    r13 = least_squares(lambda p: np.log(np.maximum(ev_mz({'38':1.,'25':p[10]}, p[:7], p[7:10], (8,p[11],p[12]))[1], 1e-20)),
                        [-25.08,-10.74,-2.23,-8.16,8.10,9.61,3.73, -0.527*math.pi,0.413*math.pi,0.120*math.pi, 0.528, -0.001, -0.003],
                        bounds=([-40]*7+[-math.pi]*3+[0.1,-0.5,-0.5], [40]*7+[math.pi]*3+[1.2,0.5,0.5]), max_nfev=90, ftol=1e-7)
    m13, f13, d13, dp13 = ev_mz({'38':1.,'25':r13.x[10]}, r13.x[:7], r13.x[7:10], (8,r13.x[11],r13.x[12]), 260)
    rungs.append({'tag': '13p_7exp_3ph_G10k8_MZ', 'k': 13, 'max17_MZ': round(m13,4), 'worst17': f"{NAMES17[int(np.argmax(f13))]}({np.max(f13):.3f}x)",
                  'd_ckm': round(d13,2), 'd_pmns': round(dp13,2), 'all17_MZ': {n: round(float(v), 4) for n, v in zip(NAMES17, f13)}})
    return {'worker': 'w5_push_17obs_below_1p005_at_MZ_2loop', 'elapsed': round(time.time()-t0, 2), 'rungs': rungs}

# ==============================================================================
# WORKER 6: Rational H_nu dictionary + exact tower constant dictionary
# ==============================================================================
def w6_exact_algebraic_dictionary_and_c25_10_19():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    c25_pool = [
        ('1/2', 0.5), ('10/19', 10/19), ('17/32', 17/32), ('21/40', 21/40),
        ('19/36', 19/36), ('9/16', 9/16), ('1/lam38^2', 1/nl.LAM38**2), ('1/(1+phi^-2)', 1/(1+phi**-2)),
    ]
    a_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    rows = []
    for tag, c25 in c25_pool:
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        # 6p (frozen Coxeter phases + 6 mirror exps)
        r6 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(ts, rn, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a_cox, tgt_2L)[1],
                                                             eval_exps(ts, rn, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a_cox, tgt_2L)[3])[1], 1e-20)),
                           [-25.08,-10.74,-2.21,8.12,9.61,3.75], max_nfev=250)
        _, f6, _, d6, _ = eval_exps(ts, rn, [r6.x[0],r6.x[1],r6.x[2],-r6.x[3],r6.x[3],r6.x[4],r6.x[5]], a_cox, tgt_2L)
        m6, _ = score17(f6, d6)
        # 9p (free phases + 6 mirror exps)
        r9 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(ts, rn, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], p[6:9], tgt_2L)[1],
                                                             eval_exps(ts, rn, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], p[6:9], tgt_2L)[3])[1], 1e-20)),
                           list(r6.x)+a_cox, bounds=([-40]*6+[-math.pi]*3, [40]*6+[math.pi]*3), max_nfev=300)
        _, f9, _, d9, _ = eval_exps(ts, rn, [r9.x[0],r9.x[1],r9.x[2],-r9.x[3],r9.x[3],r9.x[4],r9.x[5]], r9.x[6:9], tgt_2L)
        m9, _ = score17(f9, d9)
        rows.append({'c25': tag, 'val': round(c25,5), '6p_cox': round(m6,4), '9p_freeph': round(m9,4), 'r21': round(rn[2],5),
                     'ex6': np.round(r6.x, 3).tolist(), 'lin6': [round(nl.LAM38**-r6.x[0],1), round(nl.LAM38**-r6.x[1],2),
                                                                round(nl.LAM38**r6.x[2],4), round(nl.LAM38**r6.x[3],3),
                                                                round(nl.LAM38**r6.x[4],3), round(nl.LAM38**r6.x[5],3)]})
    rows.sort(key=lambda d: d['6p_cox'])
    # Dictionary of tower products around (1165, 20.5)
    tdict = {'DIST_38': round(nl.DIST[38],3), 'DIST_25': round(nl.DIST[25],3), 'SQRT_38': round(nl.SQRT[38],3),
             'SQRT_25': round(nl.SQRT[25],3), '3*DIST_25?': round(3*nl.DIST[25],3), '15*lam38': round(15*nl.LAM38,3),
             '16*lam38': round(16*nl.LAM38,3), '248/12': round(248/12,3), '240/12': 20.0, '30*19/15?': 38.0}
    return {'worker': 'w6_exact_algebraic_dictionary_and_c25_10_19', 'elapsed': round(time.time()-t0, 2),
            'c25_table': rows, 'tower_dict': tdict}

# ==============================================================================
# WORKER 7: Targeted 0-dial hunt (< 1.05x across 17 obs!)
# ==============================================================================
def w7_zero_dial_17obs_under_1p05_hunt():
    t0 = time.time()
    tgt_16, _ = get_sm_target(1e16, True)
    tgt_14, _ = get_sm_target(1e14, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)

    # 1. Integer/half-int LAM38 grid with Coxeter sum-0 phases across 1e16 and 1e14
    cox_list = [(-8/15, 6/15, 2/15), (-8/15, 7/15, 1/15), (-4/8, 3/8, 1/8), (-13/24, 10/24, 3/24), (-13/24, 9/24, 4/24)]
    hits = []
    for st_nm, tgt in (('1e16', tgt_16), ('1e14', tgt_14)):
        for ctag, c25 in (('10/19', 10/19), ('17/32', 17/32), ('1/2', 0.5)):
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
            for au_p, ad_p, al_p in cox_list:
                a3 = [au_p*math.pi, ad_p*math.pi, al_p*math.pi]
                for step in (1.0, 0.5):
                    cur = [-25.0,-10.5,-2.0,-8.0,8.0,9.5,4.0]
                    _, f0, _, d0, _ = eval_exps(ts, rn, cur, a3, tgt)
                    bm17, _ = score17(f0, d0); bdck = d0
                    for _ in range(6):
                        imp = False
                        for j in range(7):
                            for dv in (-step, step):
                                c = list(cur); c[j] += dv
                                _, f16, _, dck, _ = eval_exps(ts, rn, c, a3, tgt)
                                m17, _ = score17(f16, dck)
                                if m17 < bm17 - 1e-6: bm17, cur, bdck, imp = m17, c, dck, True
                        if not imp: break
                    hits.append((round(bm17,4), f"LAM38/{st_nm}/{ctag}/s={step}", [round(au_p,3),round(ad_p,3),round(al_p,3)], round(bdck,1), cur))

    # 2. Pure rational linear-scale grid!
    rn_19 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 10/19})
    a_15 = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    lin_hits = []
    for M1 in (1152, 1155, 1156, 1160, 1164, 1168, 1170, 1176, 1180):
        for M2 in (20, 20.5, 20.75, 21):
            for d1n, d1 in (('1/2',0.5), ('10/19',10/19), ('17/32',17/32), ('8/15',8/15)):
                for B in (10, 9.75, 10.25):
                    for xiu in (14.5, 15, 15.5):
                        for tbn, tb in (('11/4',2.75), ('23/8',2.875), ('3',3.0)):
                            _, f0, _, d0, _ = eval_linear(ts, rn_19, M1, M2, d1, 1/B, B, xiu, 1., 1., tb, tgt_16, a_15)
                            m17, F0 = score17(f0, d0)
                            if m17 < 1.08:
                                lin_hits.append((round(m17,4), M1, M2, d1n, B, xiu, tbn, round(d0,1), f"{NAMES17[int(np.argmax(F0))]}({np.max(F0):.3f}x)"))
    hits.sort(); lin_hits.sort()
    return {'worker': 'w7_zero_dial_17obs_under_1p05_hunt', 'elapsed': round(time.time()-t0, 2),
            'top6_lam38_0dial': hits[:6], 'top6_linear_0dial': lin_hits[:6]}

# ==============================================================================
# WORKER 8: 70-digit mpmath certification of BOTH 6p Coxeter & 13p G10_k8 (<1.008x)
# ==============================================================================
def w8_mp70_certify_coxeter_6p_and_1p0077_k8():
    t0 = time.time()
    import mpmath as mp
    from sims.run2050.run import build_mp70_env
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = (B_RAW['25']-(1/3)*B_RAW['18']).conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)

    # A. Optimize 6p Coxeter at 10/19 & (-8,+6,+2)/15
    rn6 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 10/19})
    a_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    r6 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(ts, rn6, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a_cox, tgt_2L)[1],
                                                         eval_exps(ts, rn6, [p[0],p[1],p[2],-p[3],p[3],p[4],p[5]], a_cox, tgt_2L)[3])[1], 1e-20)),
                       [-25.08,-10.74,-2.21,8.12,9.61,3.75], max_nfev=350)
    p6 = [round(float(v), 6) for v in r6.x]
    ex9_6 = [p6[0], p6[1], p6[2], -p6[3], p6[3], p6[4], 0.0, 0.0, p6[5]]
    _, f16_6, pr6_f, dck6_f, _ = eval_exps(ts, rn6, [p6[0],p6[1],p6[2],-p6[3],p6[3],p6[4],p6[5]], a_cox, tgt_2L)
    m17_6f, _ = score17(f16_6, dck6_f)

    # B. Optimize 13p G10 mode k=8 under fixed c25=17/32 (12p!)
    rn8 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 17/32})
    r12 = least_squares(lambda p: np.log(np.maximum(score17(eval_exps(ts, rn8, p[:7], p[7:10], tgt_2L, (8,p[10],p[11]))[1],
                                                          eval_exps(ts, rn8, p[:7], p[7:10], tgt_2L, (8,p[10],p[11]))[3])[1], 1e-20)),
                        [-25.06,-10.72,-2.32,-8.24,8.04,9.58,3.69, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, -0.001, -0.003],
                        bounds=([-40]*7+[-math.pi]*3+[-1,-1], [40]*7+[math.pi]*3+[1,1]), max_nfev=400)
    p12 = r12.x; ex9_8 = [round(float(p12[i]), 6) for i in range(6)] + [0.0, 0.0, round(float(p12[6]), 6)]
    a8_pi = [round(float(p12[i])/math.pi, 6) for i in range(7, 10)]
    cd8, cl8 = round(float(p12[10]), 6), round(float(p12[11]), 6)
    _, f16_8, pr8_f, dck8_f, _ = eval_exps(ts, rn8, [ex9_8[0],ex9_8[1],ex9_8[2],ex9_8[3],ex9_8[4],ex9_8[5],ex9_8[8]], [v*math.pi for v in a8_pi], tgt_2L, (8, cd8, cl8))
    m17_8f, _ = score17(f16_8, dck8_f)

    # Evaluate BOTH in 70-digit mpmath!
    env = build_mp70_env()
    mp.mp.dps = 70
    B8 = env['B8_SYM']; cj = lambda M: mp.matrix([[mp.conj(M[i,j]) for j in range(8)] for i in range(8)])
    Hu_m = cj(B8['25'] - (mp.mpf(1)/3)*B8['18']); Hd_m = cj(B8['38'] + (mp.mpf(1)/8)*B8['25']); Hl_m = cj(B8['25'])
    Hnu_6 = cj(B8['38'] + (mp.mpf(10)/19)*B8['25']); Hnu_8 = cj(B8['38'] + (mp.mpf(17)/32)*B8['25'])

    p70_6, _, m17_6m, dc6, dp6, Js6, ci6 = eval_mp70_vecs(env, Hu_m, Hd_m, Hl_m, Hnu_6, ex9_6, (-8/15, 6/15, 2/15), tgt_2L)
    err6 = max(abs(float(p70_6[i]) - pr6_f[i]) / max(abs(pr6_f[i]), 1e-30) for i in range(16))

    p70_8, _, m17_8m, dc8, dp8, Js8, ci8 = eval_mp70_vecs(env, Hu_m, Hd_m, Hl_m, Hnu_8, ex9_8, a8_pi, tgt_2L, cd=cd8, cl=cl8, km=8)
    err8 = max(abs(float(p70_8[i]) - pr8_f[i]) / max(abs(pr8_f[i]), 1e-30) for i in range(16))

    return {'worker': 'w8_mp70_certify_coxeter_6p_and_1p0077_k8', 'elapsed': round(time.time()-t0, 2),
            'coxeter_6p': {'max17_f64': round(m17_6f,5), 'max17_mp70': m17_6m, 'rel_diff': f"{err6:.2e}",
                           'color_diff': ci6, 'd_ckm': dc6, 'd_pmns': dp6, 'J_35dps': Js6},
            'g10k8_12p': {'max17_f64': round(m17_8f,5), 'max17_mp70': m17_8m, 'rel_diff': f"{err8:.2e}",
                          'color_diff': ci8, 'cd_cl': [cd8, cl8], 'd_ckm': dc8, 'd_pmns': dp8, 'J_35dps': Js8}}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_coxeter_phase_sum_rule_test, w2_exact_linear_scale_test_10_15_3_20,
               w3_exact_scale_where_tanb_is_3_and_b_is_10, w4_complex_G10_mode_on_1op_and_2op,
               w5_push_17obs_below_1p005_at_MZ_2loop, w6_exact_algebraic_dictionary_and_c25_10_19,
               w7_zero_dial_17obs_under_1p05_hunt, w8_mp70_certify_coxeter_6p_and_1p0077_k8]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res = fut.result()
            out[nm] = res
            print(f"[{nm}] done in {res['elapsed']:.2f}s", flush=True)
    out['_wall_s'] = round(time.time() - t0, 2)
    print(f"\nALL 8 WORKERS DONE IN {out['_wall_s']:.2f}s")
    for fn in workers:
        nm = fn.__name__
        print(f"\n=== {nm} ===")
        print(json.dumps(out[nm], indent=1))
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
