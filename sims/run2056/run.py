"""Run 2056: Round 6 structural & anti-overfitting probe — unified sw/mod across charged+neutrino, norm ratios, exact int-scale op inversion, split B0/Mss, null control."""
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
from sims.run2053.run import build_E16
from sims.run2054.run import (
    P0, Pc, Pcp, CROSS, P10_ORD, Pcp_IDX, H_DN_ALL, H_UP_ALL, NAMES17, DCK_REF,
    PERM10, PW10, PW10_2, ORB_U_SYM, sym_op, TGTS, canon_vecs, eval_from_mats, score17, get_sm_target,
)

LAM16, H16_RAW = build_E16()
B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13', '13_J13'), ('18', '18_J18'), ('25', '25_J25'), ('38', 'K8inv'))}
B_RAW['12'] = sym_op(nl.H_BASE['Q12'])
B_RAW['16'] = H16_RAW

def mw_flex(mod_mode, iL, iR):
    if mod_mode == 'none': return 1.0
    if mod_mode == 'mw_avg':
        s = 0.0; a, b = iL, iR
        for _ in range(3):
            u = (nl.ORB_U[a] - nl.ORB_U[b]) / (1.0 - nl.ORB_U[a] * nl.ORB_U[b])
            s += (1.0 - u) / (1.0 + u)
            a, b = PERM10[a], PERM10[b]
        return float(s / 3.0)
    u = (ORB_U_SYM[iL] - ORB_U_SYM[iR]) / (1.0 - ORB_U_SYM[iL] * ORB_U_SYM[iR])
    if mod_mode == 'sech2_sym': return float(max(1e-30, 1.0 - u * u))
    if mod_mode == 'psi2_sym': return float((1.0 + u) ** 2)
    return float((1.0 - u) / (1.0 + u))  # N_sym

def sw_flex(sw_mode, a, b):
    if sw_mode == 'none': return 1.0
    if sw_mode == 'col_only': return nl.SQRT[nl.mir_of(b, 'max_place')]
    return nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]

def mk_m_flex(Hm, rows, cols, Hs, v10, sw_mode='col_only', mod_mode='N_sym', cal=None, ru=None, is_lep=False):
    M = np.zeros((len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
        ia = nl.INDEX[a]
        for j, b in enumerate(cols):
            ib = nl.INDEX[b]
            if nl.INNER[ia, ib] != -1: continue
            h = e8.neg(nl.add(a, b))
            if h not in Hs: continue
            cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
            vh = np.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
            sw = sw_flex(sw_mode, a, b)
            mw = mw_flex(mod_mode, ib if is_lep else ia, ia if is_lep else ib)
            M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
    return M

def build_blk_flex(Hu, Hd, Hl, v10, sw_mode='col_only', mod_mode='N_sym', ci=0):
    qu5 = nl.get_pl(nl.d8['QUc'][ci], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][ci], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][ci], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][ci], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = mk_m_flex(Hu, qu5, uc5, H_UP_ALL, v10, sw_mode, mod_mode)
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    D5 = mk_m_flex(Hd, qd5, dc10, H_DN_ALL, v10, sw_mode, mod_mode, None, qu5)
    L5 = mk_m_flex(Hl, ec5, lm10, H_DN_ALL, v10, sw_mode, mod_mode, cal10, None, True)
    sp = lambda M: dict(M33=M[:3, :3], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U3=U5[:3, :3], Uss=U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3], D=sp(D5), L=sp(L5))

def precompute_neu_flex(keys=('38', '25', '18', '16', '13', '12'), sw_mode='sym_ab', mod_mode='none', bg='uniform'):
    w10 = np.ones(10, np.complex128) if bg == 'uniform' else np.array(
        [nl.DIST[nl.mir_of(nl.L0[p], 'max_place')] for p in nl.PAIRS], np.complex128)
    B0s, Msss = {}, {}
    for k in keys:
        Hm = B_RAW[k].conj()
        B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = sw_flex(sw_mode, a, b) * mw_flex(mod_mode, nl.INDEX[a], nl.INDEX[b])
            B0[i, j] += nl.eps(a, b) * nl.sgm(h) * (np.conj(w10[pi]) if ilb else w10[pi]) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = sw_flex(sw_mode, a, b) * mw_flex(mod_mode, nl.INDEX[a], nl.INDEX[b])
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        B0s[k] = B0; Msss[k] = Mss
    return B0s, Msss

def neu_solve_split(B0s, Msss, w_dir, w_maj):
    B0 = sum(w * B0s[k] for k, w in w_dir.items() if w != 0)
    Mss = sum(w * Msss[k] for k, w in w_maj.items() if w != 0)
    if np.linalg.cond(Mss) > 1e11: return None
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    if sv[0] <= 1e-30 * max(1.0, sv[0]) or sv[-1] <= 1e-18 * sv[0]: return None
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10 = canon_vecs(U10)
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return U10, Unu, r21

def eval_6mir(blk, Unu, r21, p6, a3, tgt, tanb_is_exp=True):
    s10 = nl.LAM38**np.array([p6[0], p6[1], 0.0])
    sdc = nl.LAM38**np.array([p6[2], -p6[3], p6[3]])
    Uc = (s10[:, None]*s10[None, :])*(blk['U3'] - (nl.LAM38**p6[4])*np.exp(1j*a3[0])*blk['Uss'])
    Dc = (s10[:, None]*sdc[None, :])*(blk['D']['M33'] - np.exp(1j*a3[1])*blk['D']['M_sch'])
    Lc = s10[:, None]*(blk['L']['M33'] - np.exp(1j*a3[2])*blk['L']['M_sch'])
    tb = nl.LAM38**p6[5] if tanb_is_exp else p6[5]
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tb)

# ==============================================================================
# WORKER 1: 3x5 Grid of sw_mode x mod_mode on charged sectors
# ==============================================================================
def w1_unified_sw_and_mod_matrix_grid():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_flex(('38', '25'), 'sym_ab', 'none', 'uniform')
    Hu = (B_RAW['25'] - (1.0/3.0)*B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125*B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()
    rn_19 = neu_solve_split(B0s, Msss, {'38':1.,'25':10/19}, {'38':1.,'25':10/19})
    a_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]

    # Check c0 == c2 colour invariance under both N_sym and mw_avg
    b_ns0 = build_blk_flex(Hu, Hd, Hl, rn_19[0][:,0], 'col_only', 'N_sym', 0)
    b_ns2 = build_blk_flex(Hu, Hd, Hl, rn_19[0][:,0], 'col_only', 'N_sym', 2)
    _, _, ns0, _, _ = eval_6mir(b_ns0, rn_19[1], rn_19[2], [-25,-11,-2,8,9.5,3.7], a_cox, tgt_2L)
    _, _, ns2, _, _ = eval_6mir(b_ns2, rn_19[1], rn_19[2], [-25,-11,-2,8,9.5,3.7], a_cox, tgt_2L)
    n_sym_col_diff = float(np.max(np.abs(ns0 - ns2) / np.maximum(np.abs(ns0), 1e-30)))
    b_mw0 = build_blk_flex(Hu, Hd, Hl, rn_19[0][:,0], 'sym_ab', 'mw_avg', 0)
    b_mw2 = build_blk_flex(Hu, Hd, Hl, rn_19[0][:,0], 'sym_ab', 'mw_avg', 2)
    _, _, pr0, _, _ = eval_6mir(b_mw0, rn_19[1], rn_19[2], [-25,-11,-2,8,9.5,3.7], a_cox, tgt_2L)
    _, _, pr2, _, _ = eval_6mir(b_mw2, rn_19[1], rn_19[2], [-25,-11,-2,8,9.5,3.7], a_cox, tgt_2L)
    mw_avg_col_diff = float(np.max(np.abs(pr0 - pr2) / np.maximum(np.abs(pr0), 1e-30)))

    rows = []
    for sw in ('col_only', 'sym_ab', 'none'):
        for mod in ('N_sym', 'none', 'mw_avg', 'sech2_sym', 'psi2_sym'):
            blk19 = build_blk_flex(Hu, Hd, Hl, rn_19[0][:,0], sw, mod)
            if blk19 is None: continue
            # Start near rough guess or Tier1 guess
            r6 = least_squares(lambda p: np.log(np.maximum(score17(eval_6mir(blk19, rn_19[1], rn_19[2], p, a_cox, tgt_2L)[1],
                                                                 eval_6mir(blk19, rn_19[1], rn_19[2], p, a_cox, tgt_2L)[3])[1], 1e-20)),
                               [-25,-11,-2,8,9.5,3.7], bounds=([-40,-40,-15,0,-10,-5], [0,0,15,25,25,15]), max_nfev=250)
            _, f6, _, d6, _ = eval_6mir(blk19, rn_19[1], rn_19[2], r6.x, a_cox, tgt_2L)
            m6, F6 = score17(f6, d6)
            # 9p (+sum0 phases + c25)
            def ev9(p):
                rn = neu_solve_split(B0s, Msss, {'38':1.,'25':p[8]}, {'38':1.,'25':p[8]})
                blk = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], sw, mod)
                if blk is None: return 1e9, np.ones(17)*10., 0.
                au, ad = p[6], p[7]
                _, f16, _, dck, _ = eval_6mir(blk, rn[1], rn[2], p[:6], [au, ad, -au-ad], tgt_2L)
                m17, f17 = score17(f16, dck); return m17, f17, dck
            r9 = least_squares(lambda p: np.log(np.maximum(ev9(p)[1], 1e-20)),
                               list(r6.x)+[-0.53*math.pi, 0.40*math.pi, 0.53],
                               bounds=([-40,-40,-15,0,-10,-5,-math.pi,-math.pi,0.1], [0,0,15,25,25,15,math.pi,math.pi,1.2]), max_nfev=300)
            m9, f9, d9 = ev9(r9.x); wi = int(np.argmax(f9))
            lin = [round(nl.LAM38**-r9.x[0],1), round(nl.LAM38**-r9.x[1],2), round(nl.LAM38**r9.x[2],3),
                   round(nl.LAM38**r9.x[3],3), round(nl.LAM38**r9.x[4],3), round(nl.LAM38**r9.x[5],3)]
            rows.append((round(m9,4), round(m6,4), sw, mod, f"{NAMES17[wi]}({f9[wi]:.3f}x)", round(d9,1), lin))
    rows.sort()
    return {'worker': 'w1_unified_sw_and_mod_matrix_grid', 'elapsed': round(time.time()-t0, 2),
            'n_sym_col_diff': n_sym_col_diff, 'mw_avg_col_diff': mw_avg_col_diff, 'table_15': rows}

# ==============================================================================
# WORKER 2: Neutrino sector unified sw/mod/bg conventions
# ==============================================================================
def w2_neutrino_sector_unified_convention():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    Hu = (B_RAW['25'] - (1.0/3.0)*B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125*B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()

    hits = []
    # Pair unified conventions (chg == neu) AND baseline charged ('col_only', 'N_sym') with varied neu
    for sw_n in ('sym_ab', 'col_only', 'none'):
        for mod_n in ('none', 'N_sym', 'mw_avg', 'sech2_sym', 'psi2_sym'):
            for bg_n in ('uniform', 'h_mir_max'):
                B0s, Msss = precompute_neu_flex(('38', '25'), sw_n, mod_n, bg_n)
                for c_tag, (sw_c, mod_c) in [('unified', (sw_n, mod_n)), ('base_chg', ('col_only', 'N_sym'))]:
                    if bg_n == 'h_mir_max' and c_tag == 'base_chg' and mod_n in ('mw_avg','psi2_sym'): continue
                    def ev9(p):
                        rn = neu_solve_split(B0s, Msss, {'38':1.,'25':p[8]}, {'38':1.,'25':p[8]})
                        if rn is None: return 1e9, np.ones(17)*10., 0., 0.
                        blk = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], sw_c, mod_c)
                        if blk is None: return 1e9, np.ones(17)*10., 0., 0.
                        au, ad = p[6], p[7]
                        _, f16, _, dck, dpm = eval_6mir(blk, rn[1], rn[2], p[:6], [au, ad, -au-ad], tgt_2L)
                        m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
                    m_test, _, _, _ = ev9([-25,-11,-2,8,9.5,3.7, -0.53*math.pi,0.40*math.pi, 0.53])
                    if m_test > 1e8: continue
                    r = least_squares(lambda p: np.log(np.maximum(ev9(p)[1], 1e-20)),
                                      [-25,-11,-2,8,9.5,3.7, -0.53*math.pi,0.40*math.pi, 0.53],
                                      bounds=([-40,-40,-15,0,-10,-5,-math.pi,-math.pi,-0.5], [0,0,15,25,25,15,math.pi,math.pi,2.0]), max_nfev=250)
                    m9, f9, d9, dp9 = ev9(r.x); wi = int(np.argmax(f9))
                    hits.append((round(m9,4), c_tag, sw_n, mod_n, bg_n, f"{NAMES17[wi]}({f9[wi]:.3f}x)",
                                 round(float(r.x[8]),4), round(d9,1), [round(float(v),3) for v in f9[12:16]]))
    hits.sort()
    return {'worker': 'w2_neutrino_sector_unified_convention', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 3: 1-op & 2-op rediscovery under clean (sym_ab/none) conventions
# ==============================================================================
def w3_clean_sym_ab_and_none_operator_rediscovery():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    rows = []
    for sw_u, mod_u in [('sym_ab', 'none'), ('sym_ab', 'N_sym'), ('none', 'none'), ('none', 'N_sym')]:
        B0s, Msss = precompute_neu_flex(('38', '25', '18'), sw_u, mod_u, 'uniform')
        # 1-op universal: E38+c*25 & E25+c*18
        best_1 = []; best_2 = []
        for tag, d_op in [
            ('1op_E38', {'38':1.}), ('1op_38+0.5*25', {'38':1.,'25':0.5}), ('1op_38+9/16*25', {'38':1.,'25':9/16}),
            ('1op_38+0.25*25', {'38':1.,'25':0.25}), ('1op_E25', {'25':1.}), ('1op_25-0.25*18', {'25':1.,'18':-0.25}),
        ]:
            H = sum(w * B_RAW[k].conj() for k, w in d_op.items())
            rn = neu_solve_split(B0s, Msss, d_op, d_op)
            if rn is None: continue
            blk = build_blk_flex(H, H, H, rn[0][:,0], sw_u, mod_u)
            if blk is None: continue
            b_m = (1e9,)
            for a0 in ((-0.5*math.pi, 0., 0.5*math.pi), (-0.6*math.pi, 0.8*math.pi, 0.2*math.pi)):
                r = least_squares(lambda p: np.log(np.maximum(score17(eval_6mir(blk, rn[1], rn[2], p[:6], p[6:9], tgt_2L)[1],
                                                                    eval_6mir(blk, rn[1], rn[2], p[:6], p[6:9], tgt_2L)[3])[1], 1e-20)),
                                  [-25,-10,-3,8,8,3, *a0], bounds=([-40,-40,-20,0,-10,-5,-math.pi,-math.pi,-math.pi], [0,0,20,25,25,15,math.pi,math.pi,math.pi]), max_nfev=250)
                _, f, _, d, _ = eval_6mir(blk, rn[1], rn[2], r.x[:6], r.x[6:9], tgt_2L)
                m, F = score17(f, d)
                if m < b_m[0]: b_m = (m, F, d)
            best_1.append((round(b_m[0],4), tag, f"{NAMES17[int(np.argmax(b_m[1]))]}({np.max(b_m[1]):.2f}x)"))
        # 2-op: (u,l) = 25 + c1*18, (d,nu) = 38 + c2*25
        for c1 in (0.0, -0.25, -1/3):
            for c2 in (0.25, 0.5, 9/16):
                Hul = (B_RAW['25'] + c1*B_RAW['18']).conj(); Hdnu = (B_RAW['38'] + c2*B_RAW['25']).conj()
                rn = neu_solve_split(B0s, Msss, {'38':1.,'25':c2}, {'38':1.,'25':c2})
                if rn is None: continue
                blk = build_blk_flex(Hul, Hdnu, Hul, rn[0][:,0], sw_u, mod_u)
                if blk is None: continue
                r = least_squares(lambda p: np.log(np.maximum(score17(eval_6mir(blk, rn[1], rn[2], p[:6], p[6:9], tgt_2L)[1],
                                                                    eval_6mir(blk, rn[1], rn[2], p[:6], p[6:9], tgt_2L)[3])[1], 1e-20)),
                                  [-25,-10,-3,8,8,3, -0.5*math.pi, 0.4*math.pi, 0.15*math.pi], max_nfev=220)
                _, f, _, d, _ = eval_6mir(blk, rn[1], rn[2], r.x[:6], r.x[6:9], tgt_2L)
                m, F = score17(f, d)
                best_2.append((round(m,4), f"ul=25+{c1:.2f}*18/dnu=38+{c2:.3f}*25", f"{NAMES17[int(np.argmax(F))]}({np.max(F):.2f}x)"))
        best_1.sort(); best_2.sort()
        rows.append({'conv': f"{sw_u}/{mod_u}", 'top2_1op': best_1[:2], 'top2_2op': best_2[:2]})
    return {'worker': 'w3_clean_sym_ab_and_none_operator_rediscovery', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 4: Raw Frobenius/spectral norms & origin of xi_u ~ 15, B ~ 10
# ==============================================================================
def w4_raw_matrix_norms_and_xi_origin():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_flex(('38', '25'), 'sym_ab', 'none', 'uniform')
    rn = neu_solve_split(B0s, Msss, {'38':1.,'25':10/19}, {'38':1.,'25':10/19})
    Hu = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(); Hd = (B_RAW['38'] + 0.125*B_RAW['25']).conj(); Hl = B_RAW['25'].conj()

    norms = {}
    for sw, mod in [('col_only','N_sym'), ('sym_ab','N_sym'), ('sym_ab','none'), ('none','none')]:
        blk = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], sw, mod)
        nf = la.norm
        ratios = {
            'F_U3/Uss': round(nf(blk['U3']) / nf(blk['Uss']), 4),
            'Smax_U3/Uss': round(la.svd(blk['U3'], compute_uv=False)[0] / la.svd(blk['Uss'], compute_uv=False)[0], 4),
            'F_D3/Dsch': round(nf(blk['D']['M33']) / nf(blk['D']['M_sch']), 4),
            'F_L3/Lsch': round(nf(blk['L']['M33']) / nf(blk['L']['M_sch']), 4),
            'F_U3/D3': round(nf(blk['U3']) / nf(blk['D']['M33']), 4),
            'F_D3/L3': round(nf(blk['D']['M33']) / nf(blk['L']['M33']), 4),
        }
        norms[f"{sw}/{mod}"] = ratios

    # Test normalized Schur: U3 - (||U3||/||Uss||)*e^{i au}*Uss (removes xi_u dial completely -> 8p!)
    blk0 = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], 'col_only', 'N_sym')
    for rtag, rxi_u, rxi_d, rxi_l in [
        ('Frob_norm_ratio', nf(blk0['U3'])/nf(blk0['Uss']), nf(blk0['D']['M33'])/nf(blk0['D']['M_sch']), nf(blk0['L']['M33'])/nf(blk0['L']['M_sch'])),
        ('Smax_norm_ratio', la.svd(blk0['U3'],compute_uv=False)[0]/la.svd(blk0['Uss'],compute_uv=False)[0],
                            la.svd(blk0['D']['M33'],compute_uv=False)[0]/la.svd(blk0['D']['M_sch'],compute_uv=False)[0],
                            la.svd(blk0['L']['M33'],compute_uv=False)[0]/la.svd(blk0['L']['M_sch'],compute_uv=False)[0]),
    ]:
        def ev_n(p):
            s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array([p[2],-p[3],p[3]])
            Uc = (s10[:,None]*s10[None,:])*(blk0['U3'] - rxi_u*np.exp(1j*p[5])*blk0['Uss'])
            Dc = (s10[:,None]*sdc[None,:])*(blk0['D']['M33'] - rxi_d*np.exp(1j*p[6])*blk0['D']['M_sch'])
            Lc = s10[:,None]*(blk0['L']['M33'] - rxi_l*np.exp(1j*(-p[5]-p[6]))*blk0['L']['M_sch'])
            _, f, _, d, _ = eval_from_mats(Uc, Dc, Lc, rn[1], rn[2], tgt_2L, nl.LAM38**p[4])
            m, F = score17(f, d); return m, F, d
        rn_f = least_squares(lambda p: np.log(np.maximum(ev_n(p)[1], 1e-20)), [-25,-11,-2,8,3.7, -0.53*math.pi, 0.40*math.pi], max_nfev=300)
        mn, Fn, dn = ev_n(rn_f.x)
        norms[rtag] = {'xi_u_d_l': [round(rxi_u,3), round(rxi_d,3), round(rxi_l,3)], 'max17_8p': round(mn,4),
                       'worst17': f"{NAMES17[int(np.argmax(Fn))]}({np.max(Fn):.3f}x)", 'd_ckm': round(dn,1)}
    return {'worker': 'w4_raw_matrix_norms_and_xi_origin', 'elapsed': round(time.time()-t0, 2), 'norms': norms}

# ==============================================================================
# WORKER 5: Fix ALL scales to exact pure integers/rationals -> invert 4 operators!
# ==============================================================================
def w5_inverse_operators_at_exact_integer_scales():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_flex(('38', '25', '18', '13', '12'), 'sym_ab', 'none', 'uniform')
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc+list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc+list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc+list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc+list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    # Note: U5/D5/L5 depend linearly on v10, which depends on nu blend -> build basis10 tensors per op!
    from sims.run2054.run import build_tensors_c0
    ops_t = {k: build_tensors_c0(B_RAW[k].conj(), B_RAW[k].conj(), B_RAW[k].conj()) for k in ('12', '13', '16', '18', '25', '38')}
    a_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]

    rows = []
    for tag, M1, M2, d1, B, xiu, tb in [
        ('int_1152_20_10_15_3', 1152.0, 20.0, 10/19, 10.0, 15.0, 3.0),
        ('int_1152_20_9.75_14.5_3', 1152.0, 20.0, 10/19, 9.75, 14.5, 3.0),
        ('int_1160_20_10_15_3', 1160.0, 20.0, 0.5, 10.0, 15.0, 3.0),
        ('int_1200_20_10_15_3', 1200.0, 20.0, 0.5, 10.0, 15.0, 3.0),
    ]:
        s10 = np.array([1/M1, 1/M2, 1.0]); sdc = np.array([d1, 1/B, B])
        # 4 operator params: (u18, d25, l38, nu25)
        def ev4(p, extra_8=False):
            u18, d25, l38, nu25 = p[:4]
            nu18 = p[7] if extra_8 else 0.0
            rn = neu_solve_split(B0s, Msss, {'38':1.,'25':nu25,'18':nu18}, {'38':1.,'25':nu25,'18':nu18})
            if rn is None: return 1e9, np.ones(17)*10., 0.
            v0 = rn[0][:, 0]
            U5 = np.tensordot(np.conj(v0), ops_t['25']['TU'] + u18*ops_t['18']['TU'] + (p[4]*ops_t['13']['TU'] if extra_8 else 0), (0,0))
            if abs(la.det(U5[3:5,3:5])) < 1e-11: return 1e9, np.ones(17)*10., 0.
            D5 = np.tensordot(v0, ops_t['38']['TD'] + d25*ops_t['25']['TD'] + (p[5]*ops_t['18']['TD'] if extra_8 else 0), (0,0))
            L5 = np.tensordot(v0, ops_t['25']['TL'] + l38*ops_t['38']['TL'] + (p[6]*ops_t['18']['TL'] if extra_8 else 0), (0,0))
            Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*a_cox[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
            Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a_cox[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
            Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a_cox[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
            _, f16, _, dck, _ = eval_from_mats(Uc, Dc, Lc, rn[1], rn[2], tgt_2L, tb)
            m17, f17 = score17(f16, dck); return m17, f17, dck
        r4 = least_squares(lambda p: np.log(np.maximum(ev4(p, False)[1], 1e-20)), [-1/3, 0.125, 0.0, 10/19], bounds=([-1.5,-1.5,-1.5,0.1], [1.5,1.5,1.5,1.5]), max_nfev=300)
        m4, f4, d4 = ev4(r4.x, False)
        r8 = least_squares(lambda p: np.log(np.maximum(ev4(p, True)[1], 1e-20)), list(r4.x)+[0.,0.,0.,0.], bounds=([-1.5]*3+[0.1]+[-1]*4, [1.5]*4+[1]*4), max_nfev=350)
        m8, f8, d8 = ev4(r8.x, True)
        rows.append({'scales': tag, '4op_max17': round(m4,4), '4op_worst': f"{NAMES17[int(np.argmax(f4))]}({np.max(f4):.3f}x)",
                     '4op_val': np.round(r4.x, 4).tolist(),
                     '8op_max17': round(m8,4), '8op_worst': f"{NAMES17[int(np.argmax(f8))]}({np.max(f8):.3f}x)",
                     '8op_val': np.round(r8.x, 4).tolist()})
    return {'worker': 'w5_inverse_operators_at_exact_integer_scales', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 6: Single neutrino lever killing the last 1.3% PMNS residual
# ==============================================================================
def w6_pmns_last_percent_single_lever():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_flex(('38', '25', '18', '16', '13', '12'), 'sym_ab', 'none', 'uniform')
    from sims.run2054.run import build_tensors_c0, eval_from_tensors
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), (B_RAW['38'] + 0.125*B_RAW['25']).conj(), B_RAW['25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)

    levers = [('base_nu25_only(9p)', None), ('+nu18', '18'), ('+nu16', '16'), ('+nu13', '13'), ('+nu12', '12'), ('split_B0_vs_Mss_25', 'split25')]
    rows = []
    for ltag, opk in levers:
        p0 = [-25.08,-10.74,-2.21, 8.12, 9.61, 3.76, -0.528*math.pi, 0.412*math.pi, 0.529] + ([0.0] if opk and opk!='split25' else ([0.529] if opk=='split25' else []))
        lo = [-40,-40,-15,0,0,-5, -math.pi,-math.pi, 0.1] + ([-1.0] if opk and opk!='split25' else ([0.1] if opk=='split25' else []))
        hi = [0,0,15,20,25,15, math.pi,math.pi, 1.5] + ([1.0] if opk and opk!='split25' else ([1.5] if opk=='split25' else []))
        def ev(p):
            wD = {'38':1.,'25':p[8]}
            wM = {'38':1.,'25':p[9]} if opk=='split25' else dict(wD)
            if opk and opk!='split25': wD[opk] = p[9]; wM[opk] = p[9]
            rn = neu_solve_split(B0s, Msss, wD, wM)
            if rn is None: return 1e9, np.ones(17)*10., np.ones(16), 0.
            au, ad = p[6], p[7]
            ex9 = [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]]
            _, f16, _, dck, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, [au, ad, -au-ad], tgt_2L)
            m17, f17 = score17(f16, dck); return m17, f17, f16, dck
        r = least_squares(lambda p: np.log(np.maximum(ev(p)[1], 1e-20)), p0, bounds=(lo, hi), max_nfev=350)
        m17, f17, f16, dck = ev(r.x); wi = int(np.argmax(f17))
        rows.append({'lever': ltag, 'k': len(p0), 'max17': round(m17,4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                     'pmns_4': [round(float(v), 4) for v in f16[12:16]], 'd_ckm': round(dck,2),
                     'extra': np.round(r.x[8:], 4).tolist()})
    return {'worker': 'w6_pmns_last_percent_single_lever', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 7: Split B0 (Dirac) vs Mss (Majorana) across all 36 operator pairs
# ==============================================================================
def w7_split_B0_vs_Mss_36_pairs():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    # Add '38+25/2' into basis linearly via '38'+0.5*'25'
    B0s, Msss = precompute_neu_flex(('12', '13', '16', '18', '25', '38'), 'sym_ab', 'none', 'uniform')
    ops_nu = {'12':{'12':1.}, '13':{'13':1.}, '16':{'16':1.}, '18':{'18':1.}, '25':{'25':1.}, '38':{'38':1.}, '38+25/2':{'38':1.,'25':0.5}}
    Hu = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(); Hd = (B_RAW['38'] + 0.125*B_RAW['25']).conj(); Hl = B_RAW['25'].conj()

    pmns_scan = []
    for nmD, wD in ops_nu.items():
        for nmM, wM in ops_nu.items():
            rn = neu_solve_split(B0s, Msss, wD, wM)
            if rn is None: continue
            blk = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], 'col_only', 'N_sym')
            if blk is None: continue
            # Quick PMNS score with standard s10
            s10 = nl.LAM38**np.array([-25., -11., 0.])
            Lc = s10[:,None]*(blk['L']['M33'] - np.exp(2j*math.pi/15)*blk['L']['M_sch'])
            _, Ue = np.linalg.eigh(0.5*(Lc.conj().T@Lc + (Lc.conj().T@Lc).conj().T))
            Up = Ue.conj().T @ rn[1]
            s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
            f4 = max(max(float(abs(Up[0,1])**2)/c13/tgt_2L[12], tgt_2L[12]/max(1e-30,float(abs(Up[0,1])**2)/c13)),
                     max(float(abs(Up[1,2])**2)/c13/tgt_2L[13], tgt_2L[13]/max(1e-30,float(abs(Up[1,2])**2)/c13)),
                     max(s13/tgt_2L[14], tgt_2L[14]/max(1e-30,s13)),
                     max(rn[2]/tgt_2L[15], tgt_2L[15]/max(1e-30,rn[2])))
            pmns_scan.append((round(f4, 4), nmD, nmM, round(rn[2], 5)))
    pmns_scan.sort()

    # Full 17-obs 8p (6 mirror + sum0, ZERO neu blend params!) on top 8 pairs + E25/E38 explicitly
    pairs_test = list({(d, m) for _, d, m, _ in pmns_scan[:8]} | {('25','38'), ('38','25'), ('38','38'), ('25','25')})
    full_hits = []
    for nmD, nmM in pairs_test:
        rn = neu_solve_split(B0s, Msss, ops_nu[nmD], ops_nu[nmM])
        if rn is None: continue
        blk = build_blk_flex(Hu, Hd, Hl, rn[0][:,0], 'col_only', 'N_sym')
        if blk is None: continue
        r = least_squares(lambda p: np.log(np.maximum(score17(eval_6mir(blk, rn[1], rn[2], p[:6], [p[6],p[7],-p[6]-p[7]], tgt_2L)[1],
                                                            eval_6mir(blk, rn[1], rn[2], p[:6], [p[6],p[7],-p[6]-p[7]], tgt_2L)[3])[1], 1e-20)),
                          [-25,-11,-2,8,9.5,3.7, -0.53*math.pi, 0.40*math.pi], max_nfev=250)
        _, f, _, d, _ = eval_6mir(blk, rn[1], rn[2], r.x[:6], [r.x[6],r.x[7],-r.x[6]-r.x[7]], tgt_2L)
        m, F = score17(f, d); wi = int(np.argmax(F))
        full_hits.append((round(m,4), f"B0={nmD}/Mss={nmM}", f"{NAMES17[wi]}({F[wi]:.3f}x)", round(d,1), round(rn[2],5)))
    full_hits.sort()
    return {'worker': 'w7_split_B0_vs_Mss_36_pairs', 'elapsed': round(time.time()-t0, 2),
            'top8_pmns_split': pmns_scan[:8], 'top10_full17_zero_nu_dial': full_hits[:10]}

# ==============================================================================
# WORKER 8: Hostile +/-30% null-target control + 1.000x exact split check
# ==============================================================================
def w8_hostile_null_control_and_1p000_check():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_flex(('38', '25', '18'), 'sym_ab', 'none', 'uniform')
    from sims.run2054.run import build_tensors_c0, eval_from_tensors
    Hu, Hd, Hl = (B_RAW['25'] - (1/3)*B_RAW['18']).conj(), (B_RAW['38'] + 0.125*B_RAW['25']).conj(), B_RAW['25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    a_cox = [-8*math.pi/15, 6*math.pi/15, 2*math.pi/15]
    rn_17 = neu_solve_split(B0s, Msss, {'38':1.,'25':17/32}, {'38':1.,'25':17/32})
    blk_17 = build_blk_flex(Hu, Hd, Hl, rn_17[0][:,0], 'col_only', 'N_sym')

    rng = np.random.default_rng(2056)
    null_6p = []; null_9p = []
    for it in range(10):
        noise = np.exp(rng.uniform(-0.30, 0.30, 16))
        tgt_fake = tgt_2L * noise
        dck_fake = DCK_REF * math.exp(rng.uniform(-0.30, 0.30))
        # Fit 6p (fixed Coxeter, c25=17/32)
        b6 = 1e9
        for st in range(2):
            p0 = np.array([-25,-11,-2,8,9.5,3.7], float) + (rng.normal(0, 0.5, 6) if st>0 else 0)
            r6 = least_squares(lambda p: np.log(np.maximum(score17(eval_6mir(blk_17, rn_17[1], rn_17[2], p, a_cox, tgt_fake)[1],
                                                                 eval_6mir(blk_17, rn_17[1], rn_17[2], p, a_cox, tgt_fake)[3], dck_fake)[1], 1e-20)),
                               p0, max_nfev=300)
            _, f, _, d, _ = eval_6mir(blk_17, rn_17[1], rn_17[2], r6.x, a_cox, tgt_fake)
            m, _ = score17(f, d, dck_fake); b6 = min(b6, m)
        null_6p.append(round(b6, 4))
        # Fit 9p (sum0 + c25)
        b9 = 1e9
        for st in range(2):
            p0 = np.array([-25,-11,-2,8,9.5,3.7, -0.53*math.pi, 0.40*math.pi, 0.53], float) + (rng.normal(0, 0.3, 9) if st>0 else 0)
            def ev9(p):
                rn = neu_solve_split(B0s, Msss, {'38':1.,'25':p[8]}, {'38':1.,'25':p[8]})
                if rn is None: return 1e9, np.ones(17)*10.
                _, f16, _, dck, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], [p[6],p[7],-p[6]-p[7]], tgt_fake)
                return score17(f16, dck, dck_fake)
            r9 = least_squares(lambda p: np.log(np.maximum(ev9(p)[1], 1e-20)),
                               np.clip(p0, [-40,-40,-15,0,-10,-5,-math.pi,-math.pi,0.1], [0,0,15,25,25,15,math.pi,math.pi,1.5]),
                               bounds=([-40,-40,-15,0,-10,-5,-math.pi,-math.pi,0.1], [0,0,15,25,25,15,math.pi,math.pi,1.5]), max_nfev=250)
            m, _ = ev9(r9.x); b9 = min(b9, m)
        null_9p.append(round(b9, 4))

    # B. Exact 1.000x check combining split B0/Mss + u18 + d25 + nu18 (13p < 17)
    t38, t25, t18 = [build_tensors_c0(B_RAW[k].conj(), B_RAW[k].conj(), B_RAW[k].conj()) for k in ('38','25','18')]
    def ev13(p):
        rn = neu_solve_split(B0s, Msss, {'38':1.,'25':p[8],'18':p[10]}, {'38':1.,'25':p[9],'18':p[10]})
        if rn is None: return 1e9, np.ones(17)*10., 0.
        ts_v = {'TU': t25['TU']+p[11]*t18['TU'], 'TD': t38['TD']+p[12]*t25['TD'], 'TL': t25['TL']}
        _, f16, _, dck, _ = eval_from_tensors(ts_v, rn[0], rn[1], rn[2], [p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], [p[6],p[7],-p[6]-p[7]], tgt_2L)
        m, F = score17(f16, dck); return m, F, dck
    r13 = least_squares(lambda p: np.log(np.maximum(ev13(p)[1], 1e-20)),
                        [-25.08,-10.74,-2.21,8.12,9.61,3.75, -0.53*math.pi,0.40*math.pi, 0.53,0.53,0.,-1/3,0.125],
                        bounds=([-40,-40,-15,0,0,-5,-math.pi,-math.pi,0.1,0.1,-0.5,-1,-1], [0,0,15,20,25,15,math.pi,math.pi,1.5,1.5,0.5,1,1]), max_nfev=400)
    m13, F13, d13 = ev13(r13.x)

    return {'worker': 'w8_hostile_null_control_and_1p000_check', 'elapsed': round(time.time()-t0, 2),
            'null_6p_scores': sorted(null_6p), 'null_6p_median': round(float(np.median(null_6p)),4), 'null_6p_min': min(null_6p),
            'null_9p_scores': sorted(null_9p), 'null_9p_median': round(float(np.median(null_9p)),4), 'null_9p_min': min(null_9p),
            'real_nature_6p': 1.0248, 'real_nature_9p': 1.0151,
            'split_13p_max17': round(m13, 4), 'split_13p_worst': f"{NAMES17[int(np.argmax(F13))]}({np.max(F13):.4f}x)",
            'split_13p_params_nuD_nuM_nu18_u18_d25': np.round(r13.x[8:], 4).tolist(),
            'split_13p_all17': {n: round(float(v), 4) for n, v in zip(NAMES17, F13)}}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_unified_sw_and_mod_matrix_grid, w2_neutrino_sector_unified_convention,
               w3_clean_sym_ab_and_none_operator_rediscovery, w4_raw_matrix_norms_and_xi_origin,
               w5_inverse_operators_at_exact_integer_scales, w6_pmns_last_percent_single_lever,
               w7_split_B0_vs_Mss_36_pairs, w8_hostile_null_control_and_1p000_check]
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
