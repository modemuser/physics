"""Run 2115: Stage-2 (-1/3,+1/8) supports, Stage-3 10(i-tan d), & E8->H4+H4' phi^2 audit."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import json, math, sys, time, warnings
from fractions import Fraction as Fr
warnings.filterwarnings('ignore')
sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares, minimize_scalar
import sims.neu_lib as nl
from physics import e8, labels
from sims.run2054.run import (
    B_RAW, H_DN_ALL, H_UP_ALL, P0, P10_ORD, Pcp_IDX, Pc,
    eval_from_mats, mk_m_basis10, neu_solve_from_basis, precompute_neu_basis, score17, sym_op,
)
from sims.run2057.run import SIGMA17_PDG
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import RHO, load_pdg2026, load_sm_boundary_pdg26

fr = lambda x: str(Fr(float(x)).limit_denominator(2000)) if abs(x) > 1e-12 else "0"
RHO6 = RHO ** 6
HERE = os.path.dirname(os.path.abspath(__file__))

def c8_orthonorm(cols, C8):
    basis = []
    for v in cols:
        w = np.array(v, float)
        for b in basis:
            w = w - (b @ C8 @ w) * b
        nrm = w @ C8 @ w
        if nrm > 1e-9:
            basis.append(w / math.sqrt(nrm))
    return np.column_stack(basis) if basis else np.zeros((8, 0))

def support_pairs(rows, cols, Hs, v10, mod='N_sym', cal=None, ru=None, is_lep=False):
    pairs = {}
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
            vh = np.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
            sw = nl.SQRT[nl.mir_of(b, 'max_place')]
            from sims.run2054.run import mod_wt
            mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
            wt = rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * sw * mw
            pairs.setdefault((i, j, ia, ib), 0j)
            pairs[(i, j, ia, ib)] += wt
    return list(pairs.items())

def eval_0p_custom(B, Phi, wd, wl, B0s, Msss, TU, TD, TL, tgt16, dck_ref):
    c25 = RHO6 / B
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), TU, (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return np.ones(17) * 50.0, 1e9, 1e9, np.zeros(16), 0.0, {}
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B ** RHO
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    vd = v0 + (-1.0 / M1) * v8
    vd /= la.norm(vd)
    D5 = np.tensordot(vd, TD, (0, 0))
    L5 = np.tensordot(v0, TL, (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0 / M1, 1.0 / M2, 1.0]), np.array([c25, 1.0 / B, B])
    Ueff = U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch
    Deff = D5[:3, :3] - np.exp(1j * wd * Phi) * D_sch
    Leff = L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch
    Uc = (s10[:, None] * s10[None, :]) * Ueff
    Dc = (s10[:, None] * sdc[None, :]) * Deff
    Lc = s10[:, None] * Leff
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return pulls, float(np.sum(pulls ** 2)), m17, pr16, dck, dict(Ueff=Ueff, Deff=Deff, Leff=Leff, Uc=Uc, Dc=Dc, Lc=Lc, U5=U5, D5=D5, L5=L5, U_sch=U_sch, D_sch=D_sch, L_sch=L_sch)

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2115) ===")
    print("P1 (Part A): Raw/cubic-weighted Gram ratios <H25,H18>_S/<H18,H18>_S on U5 and <H38,H25>_S/<H25,H25>_S on D5 will NOT both equal exact +1/3 and -1/8 to 1e-6; 2D PDG26+rho chi2_17 optimum (c_u18, c_d25) sits within 0.5s of (-1/3, +1/8).")
    print("P2 (Part B): Under E_infty rho + PDG26, projective B=10/cos(d), Phi=pi/2+d gives chi2_17 < 8.0 and max17 < 1.03x, beating B=10 (chi2>20) and 10(1+tan d) (chi2>15), while 10*exp(d^2/2) sits within Dchi2 < 0.5; SU(5) d=pi(a1+a2+a3)/2 worsens chi2 by >5.")
    print("P3 (Part B.2): B0=10 matches |L0|=10, h(E8)/3=10, dim(10_F)=10; raw ||U_eff||_2, ||D_eff||_2, ||L_eff||_2 do NOT equal 3/5 or pi.")
    print("P4 (Part C): c8 eigenplanes {1,11}pi/15 vs {7,13}pi/15 give exact H4+H4' eigenspaces (c8^3+c8^-3 = phi vs -1/phi) with root norm-sq split {1+1/sqrt(5), 1-1/sqrt(5)} (ratio phi^2 or 1/phi^2 on roots), but generation subspaces do NOT directly yield M1/M2^2 = phi^2.\n")

    pdg = load_pdg2026()
    tgt16, g16, aux = load_sm_boundary_pdg26(pdg, mu=1e16)
    dck_ref = pdg['ckm']['d_ckm_deg']['val']
    g1, g2, g3 = g16[:3]
    a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    delta0 = (g2**2 + g3**2) / 8.0
    B0_val, Phi0_val = 10.0 / math.cos(delta0), math.pi / 2.0 + delta0

    B0s, Msss = precompute_neu_basis(('38', '25'))
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    TU_18, TU_25, TU_38 = [mk_m_basis10(B_RAW[k].conj(), qu5, uc5, H_UP_ALL, 'N_sym') for k in ('18', '25', '38')]
    TD_18, TD_25, TD_38 = [mk_m_basis10(B_RAW[k].conj(), qd5, dc10, H_DN_ALL, 'N_sym', None, qu5) for k in ('18', '25', '38')]
    TL_18, TL_25, TL_38 = [mk_m_basis10(B_RAW[k].conj(), ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True) for k in ('18', '25', '38')]
    TU0 = TU_25 - (1.0 / 3.0) * TU_18
    TD0 = TD_38 + (1.0 / 8.0) * TD_25
    TL0 = TL_25

    # ---------------- PART A ----------------
    print("=== PART A: STAGE-2 (-1/3, +1/8) ON ACTUAL YUKAWA & 20x20 SUPPORTS ===")
    c25_0 = RHO6 / B0_val
    U10_0, *_ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25_0})
    v0 = U10_0[:, 0]; M1_0 = (PHI_GOLD**2) * ((B0_val**RHO)**2)
    vd = v0 + (-1.0 / M1_0) * U10_0[:, 8]; vd /= la.norm(vd)

    H0 = {'18': nl.H_BASE['18_J18'].conj(), '25': nl.H_BASE['25_J25'].conj(), '38': nl.H_BASE['K8inv'].conj()}
    Hs = {k: B_RAW[k].conj() for k in ('18', '25', '38')}
    B0_k, Mss_k = precompute_neu_basis(('18', '25', '38'))
    B0_0, Mss_0 = {}, {}
    for k, hm in H0.items():
        b0, ms = np.zeros((20, 20), np.complex128), np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, _, _ in nl.NEU_D:
            b0[i, j] += nl.eps(a, b) * nl.sgm(h) * hm[nl.INDEX[a], nl.INDEX[b]] * nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        for i, j, a, b, s in nl.NEU_M:
            ms[i, j] += nl.eps(a, b) * nl.sgm(s) * hm[nl.INDEX[a], nl.INDEX[b]] * nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        B0_0[k], Mss_0[k] = b0, ms

    idx_L = [nl.INDEX[r] for r in nl.L0_L + nl.LB0_L]
    idx_S = [nl.INDEX[r] for r in nl.S20_L]
    sup_U = support_pairs(qu5, uc5, H_UP_ALL, v0)
    sup_D = support_pairs(qd5, dc10, H_DN_ALL, vd, 'N_sym', None, qu5)
    sup_L = support_pairs(ec5, lm10, H_DN_ALL, v0, 'N_sym', cal10, None, True)

    def gram_ratio(A, B):
        den = float(np.real(np.vdot(B, B)))
        num = np.vdot(B, A)
        return (complex(num).real / den, complex(num).imag / den) if den > 1e-30 else (0.0, 0.0)

    def sup_gram(Hset, sup, row_lim=None, col_lim=None, weighted=False):
        s_f = [((i, j, ia, ib), w) for (i, j, ia, ib), w in sup if (row_lim is None or i in row_lim) and (col_lim is None or j in col_lim)]
        v = {k: np.array([(w if weighted else 1.0) * Hset[k][ia, ib] for (_, _, ia, ib), w in s_f]) for k in ('18', '25', '38')}
        r_u, i_u = gram_ratio(v['25'], v['18'])
        r_d, i_d = gram_ratio(v['38'], v['25'])
        return len(s_f), r_u, i_u, r_d, i_d

    from sims.run2054.run import mk_m
    resA = {'supports': {}, 'blocks': {}, 'casimir': {}, 'scan': {}}
    print("\n[A.1-2a] Root-pair support Gram ratios <H25,H18>/<H18,H18> (target +1/3) & <H38,H25>/<H25,H25> (target -1/8):")
    for tag, Hset in [('W10-sym', Hs), ('Unavg-H0', H0)]:
        for sname, sup, rlim, clim in [
            ('U5_full(5x5)', sup_U, None, None), ('U5_3x3', sup_U, {0,1,2}, {0,1,2}),
            ('U5_3x2(sch)', sup_U, {0,1,2}, {3,4}), ('U5_2x2(heavy)', sup_U, {3,4}, {3,4}),
            ('D5_full(5x10)', sup_D, None, None), ('D5_3x10', sup_D, {0,1,2}, None),
            ('D5_3x3', sup_D, {0,1,2}, {0,1,2}), ('D5_3x7(sch)', sup_D, {0,1,2}, set(range(3,10))),
            ('L5_full(5x10)', sup_L, None, None), ('L5_3x10', sup_L, {0,1,2}, None),
        ]:
            for wt_flag in (False, True):
                np_cnt, ru, iu, rd, id_ = sup_gram(Hset, sup, rlim, clim, wt_flag)
                key = f"{tag}|{sname}|{'wt' if wt_flag else 'unwt'}"
                resA['supports'][key] = dict(n=np_cnt, r25_18=ru, i25_18=iu, r38_25=rd, i38_25=id_)
                if not wt_flag or sname in ('U5_full(5x5)', 'U5_3x3', 'U5_3x2(sch)', 'D5_3x10', 'D5_3x7(sch)', 'L5_3x10'):
                    print(f"  {key:34s} n={np_cnt:3d} | <25,18>/<18>={ru:+.6f}{iu:+.4f}i | <38,25>/<25>={rd:+.6f}{id_:+.4f}i")

    print("\n[A.1-2b] Induced Yukawa & 20x20 block Gram ratios:")
    for tag, Hset, b0d, msd in [('W10-sym', Hs, B0_k, Mss_k), ('Unavg-H0', H0, B0_0, Mss_0)]:
        U5m = {k: mk_m(Hset[k], qu5, uc5, H_UP_ALL, v0, 'N_sym') for k in ('18', '25', '38')}
        D5m = {k: mk_m(Hset[k], qd5, dc10, H_DN_ALL, vd, 'N_sym', None, qu5) for k in ('18', '25', '38')}
        L5m = {k: mk_m(Hset[k], ec5, lm10, H_DN_ALL, v0, 'N_sym', cal10, None, True) for k in ('18', '25', '38')}
        blks = {
            'U5(5x5)': U5m, 'U5(3x3)': {k: M[:3,:3] for k,M in U5m.items()}, 'U5(3x2)': {k: M[:3,3:5] for k,M in U5m.items()},
            'D5(5x10)': D5m, 'D5(3x10)': {k: M[:3,:] for k,M in D5m.items()}, 'D5(3x7)': {k: M[:3,3:] for k,M in D5m.items()},
            'L5(3x10)': {k: M[:3,:] for k,M in L5m.items()},
            '20x20_B0': b0d, '20x20_Mss': msd,
            '20x20_L0LB0': {k: Hset[k][np.ix_(idx_L, idx_L)] for k in ('18', '25', '38')},
            '20x20_S20': {k: Hset[k][np.ix_(idx_S, idx_S)] for k in ('18', '25', '38')},
            '240x240_full': Hset,
        }
        for bname, bm in blks.items():
            ru, iu = gram_ratio(bm['25'], bm['18'])
            rd, id_ = gram_ratio(bm['38'], bm['25'])
            resA['blocks'][f"{tag}|{bname}"] = dict(r25_18=ru, i25_18=iu, r38_25=rd, i38_25=id_)
            print(f"  {tag:8s} {bname:13s}: <25,18>/<18>={ru:+.6f}{iu:+.4f}i | <38,25>/<25>={rd:+.6f}{id_:+.4f}i")

    # Casimir & canonical subalgebra checks on P_18, P_25, P_38
    C8 = nl.d8['C8']; C8_inv = la.inv(C8)
    P_MAP = {18: C8_inv @ nl.ops['Q18'], 25: C8_inv @ nl.ops['Q25'], 38: C8_inv @ nl.ops['Q_K8inv']}
    v_Y = sum(labels.X5[i] * np.array(labels.CS5[i], float) for i in range(5)) / 30.0
    B_su3 = c8_orthonorm([nl.d8['R_ARR'][i] for i, r in enumerate(nl.R_LIST) if nl.TL[r].kind == 'gluon'], C8)
    B_su2 = c8_orthonorm([nl.d8['R_ARR'][i] for i, r in enumerate(nl.R_LIST) if nl.TL[r].kind == 'W'], C8)
    B_u1 = c8_orthonorm([v_Y], C8)
    B_sm = np.hstack([B_su3, B_su2, B_u1])
    B_gen = c8_orthonorm([B_sm[:, i] for i in range(4)] + list(np.eye(8)), C8)[:, 4:]
    SUBS = {'SU3': B_su3, 'SU2': B_su2, 'U1Y': B_u1, 'SM4': B_sm, 'gen4': B_gen}
    print("\n[A.2c] Canonical subalgebra traces Tr(Proj_S @ P_k) & Casimir ratios:")
    for k, Pk in P_MAP.items():
        trs = {sn: float(np.trace(Bm.T @ C8 @ Pk @ Bm)) for sn, Bm in SUBS.items()}
        resA['casimir'][f"P{k}"] = trs
        print(f"  P_{k}: " + " ".join(f"{sn}={fr(v)}({v:.4f})" for sn, v in trs.items()) + f" | tot={fr(np.trace(Pk))}")
    print(f"  P25/P18 ratios: tot={np.trace(P_MAP[25])/np.trace(P_MAP[18]):.6f}, SU3={resA['casimir']['P25']['SU3']/resA['casimir']['P18']['SU3']:.6f}, gen4={resA['casimir']['P25']['gen4']/resA['casimir']['P18']['gen4']:.6f}")
    print(f"  P38/P25 ratios: tot={np.trace(P_MAP[38])/np.trace(P_MAP[25]):.6f}, SU3={resA['casimir']['P38']['SU3']/resA['casimir']['P25']['SU3']:.6f}, gen4={resA['casimir']['P38']['gen4']/resA['casimir']['P25']['gen4']:.6f}")
    # F(R) Casimir-weighted Gram ratios on (U5, D5, L5): w_F(a,b) = F(a) + F(b) using 1e16 couplings
    def f_cas(r):
        t = nl.TL[r]; y = float(t.Y)
        c3 = 4.0/3.0 if t.kind in ('Q', 'u^c', 'd^c', 'ubar(u)', 'dbar') else 0.0
        c2 = 0.75 if t.kind in ('Q', 'L', 'Lbar') else 0.0
        return c3 * a3 + c2 * a2 + (3.0 / 5.0) * (y * y) * a1
    for nm, sup in [('U5_Fcas', sup_U), ('D5_Fcas', sup_D), ('L5_Fcas', sup_L)]:
        v = {k: np.array([w * (f_cas(nl.R_LIST[ia]) + f_cas(nl.R_LIST[ib])) * Hs[k][ia, ib] for (_, _, ia, ib), w in sup]) for k in ('18', '25', '38')}
        ru, iu = gram_ratio(v['25'], v['18']); rd, id_ = gram_ratio(v['38'], v['25'])
        resA['casimir'][nm] = dict(r25_18=ru, i25_18=iu, r38_25=rd, i38_25=id_)
        print(f"  {nm:10s}: <25,18>/<18>={ru:+.6f}{iu:+.4f}i | <38,25>/<25>={rd:+.6f}{id_:+.4f}i")

    # A.3: Sensitivity scan (c_u18, c_d25) under PDG 2026 + rho
    def eval_cd_cu(cu, cd):
        return eval_0p_custom(B0_val, Phi0_val, wd, wl, B0s, Msss, TU_25 + cu * TU_18, TD_38 + cd * TD_25, TL0, tgt16, dck_ref)

    _, c2_0, m17_0, *_ = eval_cd_cu(-1.0/3.0, 1.0/8.0)
    res_cu = least_squares(lambda p: eval_cd_cu(p[0], 1.0/8.0)[0], [-1.0/3.0], bounds=([-0.7], [0.1]), xtol=1e-10)
    cu_opt, scu = float(res_cu.x[0]), 1.0 / math.sqrt(float((res_cu.jac.T @ res_cu.jac)[0, 0]))
    res_cd = least_squares(lambda p: eval_cd_cu(-1.0/3.0, p[0])[0], [1.0/8.0], bounds=([-0.2], [0.5]), xtol=1e-10)
    cd_opt, scd = float(res_cd.x[0]), 1.0 / math.sqrt(float((res_cd.jac.T @ res_cd.jac)[0, 0]))
    res_2d = least_squares(lambda p: eval_cd_cu(p[0], p[1])[0], [-1.0/3.0, 1.0/8.0], bounds=([-0.7, -0.2], [0.1, 0.5]), xtol=1e-10)
    cov2 = la.inv(res_2d.jac.T @ res_2d.jac)
    s2 = (math.sqrt(cov2[0,0]), math.sqrt(cov2[1,1]))
    dv = np.array([-1.0/3.0 - res_2d.x[0], 1.0/8.0 - res_2d.x[1]])
    dchi2_2d = float(dv @ la.inv(cov2) @ dv)
    c2_2d = eval_cd_cu(res_2d.x[0], res_2d.x[1])[1]
    resA['scan'] = dict(chi2_baseline=c2_0, max17_baseline=m17_0, cu_1d=(cu_opt, scu), cd_1d=(cd_opt, scd),
                        opt_2d=(float(res_2d.x[0]), float(res_2d.x[1])), sig_2d=s2, chi2_2d=c2_2d, dchi2_2d=dchi2_2d)
    print(f"\n[A.3] PDG26+rho sensitivity scan around (-1/3={-1/3:.6f}, +1/8=+0.125000):")
    print(f"  Baseline (-1/3, +1/8): chi2_17={c2_0:.4f}, max17={m17_0:.4f}x")
    print(f"  1D c_u18 opt = {cu_opt:+.6f} +- {scu:.6f} (pull from -1/3: {(-1/3 - cu_opt)/scu:+.3f}s)")
    print(f"  1D c_d25 opt = {cd_opt:+.6f} +- {scd:.6f} (pull from +1/8: {(0.125 - cd_opt)/scd:+.3f}s)")
    print(f"  2D opt = ({res_2d.x[0]:+.6f}+-{s2[0]:.6f}, {res_2d.x[1]:+.6f}+-{s2[1]:.6f}), chi2_2d={c2_2d:.4f}, Dchi2={dchi2_2d:.4f} (corr={cov2[0,1]/(s2[0]*s2[1]):+.3f})")
    prof_u = [(round(cu, 4), round(eval_cd_cu(cu, 0.125)[1], 3)) for cu in (-1/3 - 0.01, -1/3 - 0.004, -1/3, -1/3 + 0.004, -1/3 + 0.01)]
    prof_d = [(round(cd, 4), round(eval_cd_cu(-1/3, cd)[1], 3)) for cd in (0.125 - 0.01, 0.125 - 0.004, 0.125, 0.125 + 0.004, 0.125 + 0.01)]
    resA['scan']['prof_u'] = prof_u; resA['scan']['prof_d'] = prof_d
    print(f"  Profile c_u18 (chi2): {prof_u}")
    print(f"  Profile c_d25 (chi2): {prof_d}")

    # ---------------- PART B ----------------
    print("\n=== PART B: STAGE-3 10(i - tan delta) & QUARTER-TURN RENORMALIZATION ===")
    def run_B_var(B, Phi):
        _, c2, m17, pr16, dck, inf = eval_0p_custom(B, Phi, wd, wl, B0s, Msss, TU0, TD0, TL0, tgt16, dck_ref)
        return dict(B=float(B), Phi_deg=math.degrees(Phi), chi2=c2, max17=m17, Vus=float(pr16[8]), b_s=float(pr16[3]), d_ckm=dck, c_u=float(pr16[0])), inf

    d_vars = {
        'baseline_pi(a2+a3)/2': delta0,
        'SU5_pi(a1+a2+a3)/2': 0.5 * math.pi * (a1 + a2 + a3),
        'pure_a3_pi*a3': math.pi * a3,
        'pure_a2_pi*a2': math.pi * a2,
        'casCF_pi(3/4a2+4/3a3)/2': 0.5 * math.pi * (0.75 * a2 + (4.0/3.0) * a3),
        'casCA_pi(2a2+3a3)/2': 0.5 * math.pi * (2.0 * a2 + 3.0 * a3),
        'cu13_pi(a2/3+a3)/2': 0.5 * math.pi * (a2 / 3.0 + a3),
    }
    b_laws = [
        ('(i) 10/cos(d)', 10.0 / math.cos(delta0), math.pi/2 + delta0),
        ('(ii) B=10, Phi=pi/2+d', 10.0, math.pi/2 + delta0),
        ('(ii0) B=10, Phi=pi/2', 10.0, math.pi/2),
        ('(iii) 10*exp(d^2/2)', 10.0 * math.exp(0.5 * delta0**2), math.pi/2 + delta0),
        ('(iv-a) 10*(1+tan d)', 10.0 * (1.0 + math.tan(delta0)), math.pi/2 + delta0),
        ('(iv-b) 10*(1+d^2/2)', 10.0 * (1.0 + 0.5 * delta0**2), math.pi/2 + delta0),
        ('(iv-c) 10*cosh(d)', 10.0 * math.cosh(delta0), math.pi/2 + delta0),
        ('(v-k0.5) 10/cos^0.5(d)', 10.0 / (math.cos(delta0)**0.5), math.pi/2 + delta0),
        ('(v-k2)   10/cos^2(d)', 10.0 / (math.cos(delta0)**2), math.pi/2 + delta0),
        ('(v-k3)   10/cos^3(d)', 10.0 / (math.cos(delta0)**3), math.pi/2 + delta0),
    ]
    resB = {'laws': {}, 'deltas': {}, 'norms': {}}
    print(f"Target PDG26@1e16: Vus={tgt16[8]:.5f}, b/s={tgt16[3]:.3f}, d_ckm={dck_ref:.2f} deg, c/u={tgt16[0]:.2f}")
    print(f"{'Variant':26s} | {'B':>8s} {'Phi(deg)':>8s} | {'chi2_17':>8s} {'max17':>7s} | {'V_us':>7s} {'b/s':>7s} {'d_ckm':>7s} {'c/u':>7s}")
    for nm, Bv, Pv in b_laws:
        row, inf = run_B_var(Bv, Pv)
        resB['laws'][nm] = row
        if nm == '(i) 10/cos(d)':
            inf0 = inf
        print(f"{nm:26s} | {row['B']:8.5f} {row['Phi_deg']:8.4f} | {row['chi2']:8.4f} {row['max17']:7.4f} | {row['Vus']:7.5f} {row['b_s']:7.3f} {row['d_ckm']:7.2f} {row['c_u']:7.2f}")
    for dnm, dv in d_vars.items():
        if dnm == 'baseline_pi(a2+a3)/2':
            continue
        row, _ = run_B_var(10.0 / math.cos(dv), math.pi/2 + dv)
        resB['deltas'][dnm] = row
        print(f"{'d=' + dnm:26s} | {row['B']:8.5f} {row['Phi_deg']:8.4f} | {row['chi2']:8.4f} {row['max17']:7.4f} | {row['Vus']:7.5f} {row['b_s']:7.3f} {row['d_ckm']:7.2f} {row['c_u']:7.2f}")
    k_opt = float(minimize_scalar(lambda k: run_B_var(10.0 / (math.cos(delta0)**k), math.pi/2 + delta0)[0]['chi2'], bounds=(-1.0, 5.0), method='bounded').x)
    print(f"Optimal power k in B = 10/cos^k(delta0): k_opt = {k_opt:.4f} (chi2={run_B_var(10.0/(math.cos(delta0)**k_opt), math.pi/2+delta0)[0]['chi2']:.4f})")

    sv_Ue, sv_De, sv_Le = la.svdvals(inf0['Ueff']), la.svdvals(inf0['Deff']), la.svdvals(inf0['Leff'])
    sv_Uc, sv_Dc, sv_Lc = la.svdvals(inf0['Uc']), la.svdvals(inf0['Dc']), la.svdvals(inf0['Lc'])
    resB['norms'] = dict(sv_Ueff=sv_Ue.tolist(), sv_Deff=sv_De.tolist(), sv_Leff=sv_Le.tolist(),
                         sv_Uc=sv_Uc.tolist(), sv_Dc=sv_Dc.tolist(), sv_Lc=sv_Lc.tolist(), k_opt=k_opt)
    print("\n[B.2] Origin of B0=10 & spectral norms:")
    print(f"  |L0|={len(nl.L0_L)}, h(E8)/3={30//3}, dim(10_F)=10; y_t(1e16)={g16[4]:.6f}, sc_yt/(3/5)={(g16[4]/(math.pi*sv_Uc[0]))/0.6:.6f}")
    print(f"  ||U_eff||_2={sv_Ue[0]:.6f} (sv={np.round(sv_Ue,5)}), ||D_eff||_2={sv_De[0]:.6f}, ||L_eff||_2={sv_Le[0]:.6f}")
    print(f"  ||U_c||_2={sv_Uc[0]:.6f} (kappa0*pi*||U_c||_2={0.6*math.pi*sv_Uc[0]:.6f}), ||D_c||_2={sv_Dc[0]:.6f}, ||L_c||_2={sv_Lc[0]:.6f}")
    print(f"  Ratios: ||U_eff||_2/||D_eff||_2={sv_Ue[0]/sv_De[0]:.6f}, ||U_eff||_2/||L_eff||_2={sv_Ue[0]/sv_Le[0]:.6f}, ||D_eff||_2/||L_eff||_2={sv_De[0]/sv_Le[0]:.6f}")

    # ---------------- PART C ----------------
    print("\n=== PART C: E8 -> H4 + H4' COXETER EIGENPLANES & phi^2 ===")
    c8 = np.array(nl.d8['c8'], float)
    evc, Vc = la.eig(c8); Vci = la.inv(Vc)
    angs_15 = np.round(np.abs(np.angle(evc)) * 15.0 / math.pi).astype(int)
    P_cox = {m: sum(np.outer(Vc[:, k], Vci[k, :]) for k in np.where(angs_15 == m)[0]).real for m in (1, 7, 11, 13)}
    P_par = P_cox[1] + P_cox[11]
    P_perp = P_cox[7] + P_cox[13]
    c8_3_sym = np.linalg.matrix_power(c8, 3) + la.inv(np.linalg.matrix_power(c8, 3))
    err_H4 = float(la.norm(c8_3_sym - (PHI_GOLD * P_par - (1.0 / PHI_GOLD) * P_perp)))
    print(f"  c8^3 + c8^-3 == phi*P_par - (1/phi)*P_perp check err = {err_H4:.2e} (ranks={[int(round(np.trace(P_cox[m]))) for m in (1,7,11,13)]})")

    R_arr = nl.d8['R_ARR']
    npar = np.einsum('ni,ij,nj->n', R_arr, C8 @ P_par, R_arr)
    nperp = np.einsum('ni,ij,nj->n', R_arr, C8 @ P_perp, R_arr)
    u_vals = sorted({round(float(x), 8) for x in npar})
    print(f"  All 240 E8 roots ||P_par r||^2 distinct values: {u_vals} (1+1/sqrt(5)={1+1/math.sqrt(5):.8f}, 1-1/sqrt(5)={1-1/math.sqrt(5):.8f}, ratio={(1+1/math.sqrt(5))/(1-1/math.sqrt(5)):.8f} vs phi^2={PHI_GOLD**2:.8f})")
    n_hi = int(np.sum(npar > 1.0)); n_lo = int(np.sum(npar < 1.0))
    print(f"  Root counts: {n_hi} roots at ||P_par||^2=1+1/sqrt(5) (ratio phi^2), {n_lo} roots at 1-1/sqrt(5) (ratio 1/phi^2)")

    resC = {'err_H4': err_H4, 'root_counts': (n_hi, n_lo), 'subsets': {}, 'ops': {}}
    subsets = {}
    for k in ('QUc', 'UCc'):
        for g, pl in enumerate(('1', '2', '3'), 1):
            subsets[f"{k[:-1]}_g{g}"] = [nl.INDEX[r] for c in range(3) for r in nl.d8[k][c] if nl.d8['places'][r] == (pl,)]
    for pr in (('1','2'), ('1','3'), ('2','3')):
        subsets[f"DC_p{pr[0]}{pr[1]}"] = [nl.INDEX[r] for c in range(3) for r in nl.d8['DCc'][c] if nl.d8['places'][r] == pr]
    for g, pl in enumerate(('1', '2', '3'), 1):
        subsets[f"EC_g{g}"] = [nl.INDEX[r] for r in nl.d8['EC'] if nl.d8['places'][r] == (pl,)]
    for pr in (('1','2'), ('1','3'), ('2','3')):
        subsets[f"LM_p{pr[0]}{pr[1]}"] = [nl.INDEX[r] for r in nl.d8['LM'] if nl.d8['places'][r] == pr]
    for k in ('QUc', 'UCc'):
        for g, pl in enumerate(('1', '2', '3'), 1):
            subsets[f"{k[:-1]}0_g{g}"] = [nl.INDEX[r] for r in nl.d8[k][0] if nl.d8['places'][r] == (pl,)]
    subsets.update({'L0': [nl.INDEX[r] for r in nl.L0_L], 'LB0': [nl.INDEX[r] for r in nl.LB0_L], 'S20': idx_S})

    print("\n  Fermion generation & neutral root projections onto (P_1, P_7, P_11, P_13) & H4/H4':")
    for nm, idxs in subsets.items():
        pts = R_arr[idxs]
        p_m = [float(np.sum(np.einsum('ni,ij,nj->n', pts, C8 @ P_cox[m], pts))) for m in (1, 7, 11, 13)]
        sp, sq = p_m[0] + p_m[2], p_m[1] + p_m[3]
        resC['subsets'][nm] = dict(n=len(idxs), par=sp, perp=sq, ratio=sp/sq, planes=p_m)
        print(f"    {nm:9s}(n={len(idxs):2d}): par={sp:7.4f}, perp={sq:7.4f}, par/perp={sp/sq:8.5f} | P(1,7,11,13)={[round(x,3) for x in p_m]}")

    # Operator projections onto H4 / H4' in R^8 (P_k) and 240x240 (H_k)
    print("\n  Stage-2 operators on R^8 (P_k) & 240x240 (H_k) projected to H4 vs H4':")
    Up, sp_, _ = la.svd(R_arr @ P_par.T, full_matrices=False); V_par = Up[:, sp_ > 1e-8]
    Uq, sq_, _ = la.svd(R_arr @ P_perp.T, full_matrices=False); V_perp = Uq[:, sq_ > 1e-8]
    assert V_par.shape == (240, 4) and V_perp.shape == (240, 4) and la.norm(V_par.T @ V_perp) < 1e-12
    for k in (18, 25, 38):
        Pk = P_MAP[k]
        tp, tq = float(np.trace(P_par @ Pk)), float(np.trace(P_perp @ Pk))
        resC['ops'][f"P_{k}"] = dict(par=tp, perp=tq, ratio=tp/tq)
        print(f"    P_{k:2d} (R^8): Tr(P_par P_{k})={tp:8.5f}, Tr(P_perp P_{k})={tq:8.5f}, ratio={tp/tq:8.5f}")
    for tag, Hm in [('H_18', B_RAW['18']), ('H_25', B_RAW['25']), ('H_38', B_RAW['38']),
                    ('H_u', B_RAW['25'] - B_RAW['18']/3.0), ('H_d', B_RAW['38'] + B_RAW['25']/8.0)]:
        hp = float(la.norm(V_par.T @ Hm @ V_par)**2)
        hq = float(la.norm(V_perp.T @ Hm @ V_perp)**2)
        hc = float(la.norm(V_par.T @ Hm @ V_perp)**2)
        htot = float(la.norm(Hm)**2)
        resC['ops'][tag] = dict(par2=hp, perp2=hq, cross2=hc, tot2=htot, par_perp=(hp/hq if hq>1e-12 else 0.0))
        print(f"    {tag:4s}(240): ||par||^2={hp:8.1f}, ||perp||^2={hq:8.1f}, ||cross||^2={hc:8.1f}, tot={htot:8.1f}, par/perp={hp/hq if hq>1e-12 else 0.0:7.4f}")

    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(dict(A=resA, B=resB, C=resC), f, indent=2)
    print(f"\nDONE in {time.time()-t0:.2f}s.")

if __name__ == '__main__':
    main()
