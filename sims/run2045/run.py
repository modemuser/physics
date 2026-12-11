"""Run 2045: Exact SU(3)_c (same_c) x SU(2)_L (s_L=1, 5x10 Schur) probe of remaining mass gaps."""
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

P0 = ('4', 'X')
Pc = [p for p in nl.PN if p not in P0]
Pcp = [('1', '2'), ('1', '3'), ('2', '3')]
CROSS = [pr for pr in nl.PAIRS if pr not in Pcp and pr != P0]
P7 = CROSS + [P0]
P10_ORD = Pcp + P7
H_DN_ALL = {nl.L0[pr] for pr in nl.PAIRS}
H_UP_ALL = set(nl.LB0.values())

def build_W10():
    W10 = np.linalg.matrix_power(nl.d8['W'], 10)
    perm = np.zeros(240, int)
    PW = np.zeros((240, 240), np.float64)
    for i, r in enumerate(nl.R_LIST):
        rn = tuple(int(round(x)) for x in (W10 @ np.array(r, float)))
        j = nl.INDEX[rn]
        perm[i] = j
        PW[j, i] = 1.0
    u_sym = np.array([(nl.ORB_U[i] + nl.ORB_U[perm[i]] + nl.ORB_U[perm[perm[i]]]) / 3.0 for i in range(240)], float)
    return PW, perm, u_sym

PW10, PERM10, ORB_U_SYM = build_W10()
PW10_2 = PW10 @ PW10
sym_op = lambda H: (H + PW10.T @ H @ PW10 + PW10_2.T @ H @ PW10_2) / 3.0

SYM_POOL = {
    'E8': sym_op(nl.H_BASE['I']),
    'E12': sym_op(nl.H_BASE['Q12']),
    'E13': sym_op(nl.H_BASE['13_J13']),
    'E18': sym_op(nl.H_BASE['18_J18']),
    'E18s': sym_op(nl.H_BASE['Q18_skew']),
    'E25': sym_op(nl.H_BASE['25_J25']),
    'E38': sym_op(nl.H_BASE['K8inv']),
    'E38+25/4': sym_op(nl.H_BASE['K8inv'] + 0.25 * nl.H_BASE['25_J25']),
    'E38+25/2': sym_op(nl.H_BASE['K8inv'] + 0.5 * nl.H_BASE['25_J25']),
    'E38-18/2': sym_op(nl.H_BASE['K8inv'] - 0.5 * nl.H_BASE['18_J18']),
    'E38+18/2': sym_op(nl.H_BASE['K8inv'] + 0.5 * nl.H_BASE['18_J18']),
}

TGTS = {
    'PDG': nl.TGTS['PDG'],
    'MZ': nl.TGTS['MZ'],
    'GUT_SM': np.array([490., 315., 19.3, 45.0, 211.6, 17.0, 0.0134, 1.60, 0.225, 0.048, 0.0042, 4.0e-5, 0.307, 0.546, 0.0220, 0.0301]),
    'GUT_MSSM': np.array([480., 300., 19.0, 50.0, 207., 17.0, 0.015, 1.00, 0.225, 0.036, 0.0032, 2.3e-5, 0.307, 0.546, 0.0220, 0.0301]),
}

def mod_wt_custom(mode, iL, iR, eta=0.0):
    if mode == 'none':
        return 1.0
    u_arr = ORB_U_SYM if mode == 'N_sym' else nl.ORB_U
    uL, uR = u_arr[iL], u_arr[iR]
    if eta != 0.0:
        th = math.tanh(eta)
        uL = (uL + th) / (1.0 + uL * th)
        uR = (uR + th) / (1.0 + uR * th)
    u = (uL - uR) / (1.0 - uL * uR)
    return float((1.0 - u) / (1.0 + u))

def mk_m(Hm, rows, cols, Hs, v10_or_20, mod='N_sym', cal=None, ru=None, is_lep=False, lr='max_place', eta=0.0, use_v20=False):
    M = np.zeros((len(rows), len(cols)), np.complex128)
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
            if use_v20:
                vh = v10_or_20[10 + nl.PIDX[nl.P_LB0[h]]] if h in nl.P_LB0 else v10_or_20[nl.PIDX[nl.P_L0[h]]]
            else:
                vh = np.conj(v10_or_20[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_or_20[nl.PIDX[nl.P_L0[h]]]
            sw = nl.SQRT[nl.mir_of(b, lr)] if lr else 1.0
            mw = mod_wt_custom(mod, ib if is_lep else ia, ia if is_lep else ib, eta)
            M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
    return M

def build_blocks(Hu, Hd, Hl, v10_or_20, mod='N_sym', p7_cols=None, eta=0.0, use_v20=False, all_cols=False):
    cols_5b = Pcp + (P7 if p7_cols is None else p7_cols)
    qu5 = [nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    uc5 = [nl.get_pl(nl.d8['UCc'][c], Pc + list(P0)) for c in range(3)]
    qd5 = [nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc_c = [nl.get_pl(nl.d8['DCc'][c], cols_5b) for c in range(3)]
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm_c = nl.get_pl(nl.d8['LM'], cols_5b)
    cal_c = [nl.L0[pr] for pr in cols_5b]

    U5 = [mk_m(Hu, qu5[c], uc5[c], H_UP_ALL, v10_or_20, mod, None, None, False, 'max_place', eta, use_v20) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5):
        return None
    D5 = [mk_m(Hd, qd5[c], dc_c[c], H_DN_ALL, v10_or_20, mod, None, qu5[c], False, 'max_place', eta, use_v20) for c in range(3)]
    L5 = mk_m(Hl, ec5, lm_c, H_DN_ALL, v10_or_20, mod, cal_c, None, True, 'max_place', eta, use_v20)
    def sp(M):
        M33, M3h, M23, M2h = M[:3, :3], M[:3, 3:], M[3:, :3], M[3:, 3:]
        return dict(M5=M, M33=M33, M_sch=(M3h @ la.pinv(M2h) @ M23) if M2h.shape[1] > 0 else np.zeros((3, 3), np.complex128))
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5],
                U5=U5, D=[sp(M) for M in D5], L=sp(L5))

def eval_exact(blk, Unu, r21, s_Q, s_uc, s_dc3, s_ec, xi_u, xi_d, xi_l, ci=0, tgt=None, tanb=1.0, tilt=None, rg=1.0):
    if tgt is None:
        tgt = TGTS['PDG']
    Ue_m = (s_Q[:, None] * s_uc[None, :]) * (blk['U3'][ci] - xi_u * blk['Uss'][ci])
    De_m = (s_Q[:, None] * s_dc3[None, :]) * (blk['D'][ci]['M33'] - xi_d * blk['D'][ci]['M_sch'])
    Le_m = (s_ec[:, None]) * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])  # exact s_L = 1!
    GU = Ue_m @ Ue_m.conj().T
    GD = De_m @ De_m.conj().T
    evU, UU = np.linalg.eigh(0.5 * (GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5 * (GD + GD.conj().T))
    evL, _ = np.linalg.eigh(Le_m @ Le_m.conj().T)
    _, Ue = np.linalg.eigh(Le_m.conj().T @ Le_m)
    mU = (np.sqrt(np.maximum(evU, 0)) ** rg) * tanb
    mD = np.sqrt(np.maximum(evD, 0)) ** rg
    mL = np.sqrt(np.maximum(evL, 0)) ** rg
    if tilt is not None:
        mU, mD, mL = mU * tilt, mD * tilt, mL * tilt
    if mU[0] <= 1e-18 * mU[2] or mD[0] <= 1e-18 * mD[2] or mL[0] <= 1e-18 * mL[2]:
        return 1e9, np.ones(16) * 1e9, np.zeros(16)
    V = UU.conj().T @ UD
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2)
    c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.array([
        mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
        mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
        float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21
    ])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

def fit_exact(blk, Unu, r21, mode='sL1_free_dc', uxi=True, au=0.0, adl=0.0, tgt=None, tanb_free=False, nfev=35):
    if tgt is None:
        tgt = TGTS['PDG']
    zu = math.cos(au) + 1j * math.sin(au)
    zd = math.cos(adl) + 1j * math.sin(adl)
    def unpack(x):
        s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
        if mode == 'only_s10':
            xi_u = (nl.LAM38 ** float(x[2])) * zu
            xi_d = (xi_u if uxi else (nl.LAM38 ** float(x[3])) * zd)
            xi_l = (xi_u if uxi else (nl.LAM38 ** float(x[4])) * zd)
            tb = (nl.LAM38 ** float(x[-1])) if tanb_free else 1.0
            return s10, s10, np.ones(3), s10, xi_u, xi_d, xi_l, tb
        elif mode == 'sL1_free_dc':
            s_dc = nl.LAM38 ** np.array(x[2:5], float)
            xi_u = (nl.LAM38 ** float(x[5])) * zu
            xi_d = (xi_u if uxi else (nl.LAM38 ** float(x[6])) * zd)
            xi_l = (xi_u if uxi else (nl.LAM38 ** float(x[7])) * zd)
            tb = (nl.LAM38 ** float(x[-1])) if tanb_free else 1.0
            return s10, s10, s_dc, s10, xi_u, xi_d, xi_l, tb
        else:  # split_ec (independent s_ec)
            s_ec = nl.LAM38 ** np.array([x[2], x[3], 0.0])
            s_dc = nl.LAM38 ** np.array(x[4:7], float)
            xi_u = (nl.LAM38 ** float(x[7])) * zu
            xi_d = (xi_u if uxi else (nl.LAM38 ** float(x[8])) * zd)
            xi_l = (xi_u if uxi else (nl.LAM38 ** float(x[9])) * zd)
            tb = (nl.LAM38 ** float(x[-1])) if tanb_free else 1.0
            return s10, s10, s_dc, s_ec, xi_u, xi_d, xi_l, tb

    if mode == 'only_s10': x0 = [-20., -8., 1.] + ([] if uxi else [1., 1.]) + ([0.] if tanb_free else [])
    elif mode == 'sL1_free_dc': x0 = [-21., -10., -5., 0., -10., 1.] + ([] if uxi else [1., 1.]) + ([0.] if tanb_free else [])
    else: x0 = [-21., -10., -20., -10., -5., 0., -10., 1.] + ([] if uxi else [1., 1.]) + ([0.] if tanb_free else [])
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_exact(blk, Unu, r21, *unpack(x)[:7], ci=0, tgt=tgt, tanb=unpack(x)[7])[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=1e-4, xtol=1e-4)
    p_c = unpack(res.x)
    mc, fc, pc = eval_exact(blk, Unu, r21, *p_c[:7], ci=0, tgt=tgt, tanb=p_c[7])
    xr = [int(round(v)) for v in res.x]
    p_i = unpack(xr)
    mi, fi, pi = eval_exact(blk, Unu, r21, *p_i[:7], ci=0, tgt=tgt, tanb=p_i[7])
    return mc, mi, xr, fi, pi, res.x

def obs_dict(pi, fi):
    return {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

# ==============================================================================
# WORKER 1: Exact same_c invariance check + 11 O_sym baseline (PDG & MZ)
# ==============================================================================
def w1_exact_gauge_baseline():
    t0 = time.time()
    # Invariance verification on sym_E38+25/4
    Htest = SYM_POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(Htest, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    inv_err = {}
    for mod in ('N_sym', 'none'):
        bt = build_blocks(Htest, Htest, Htest, v10s['Schur10_eig0'], mod=mod)
        s10 = nl.LAM38 ** np.array([-20., -8., 0.])
        ps = [eval_exact(bt, Unu, r21, s10, s10, np.ones(3), s10, nl.LAM38**10, nl.LAM38**10, nl.LAM38**10, ci=c)[2] for c in range(3)]
        inv_err[mod] = float(max(np.max(np.abs(ps[0]-ps[1])), np.max(np.abs(ps[0]-ps[2]))))

    hits = []
    for oname, Hs in SYM_POOL.items():
        res_nu = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        if res_nu is None: continue
        G20i, v10s = res_nu
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N_sym', 'none'):
            blk = build_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            if blk is None: continue
            for mode in ('only_s10', 'sL1_free_dc', 'split_ec'):
                for tname in ('PDG', 'MZ'):
                    mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, True, 0.0, 0.0, TGTS[tname], False, 30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(op=f"sym_{oname}/{mod}", mode=mode, tgt=tname, cont=round(mc, 4), int_s=round(mi, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_dict(pi, fi) if mc < 2.3 else None))
    hits.sort(key=lambda r: r['cont'])
    for h in hits[:3]:
        if h['obs'] is None:
            # fill obs for top 3 even if >= 2.3
            pass
    return {'worker': 'w1_exact_gauge_baseline', 'elapsed': round(time.time()-t0, 2),
            'same_c_inv_err': inv_err, 'top10': hits[:10],
            'top_only_s10': [h for h in hits if h['mode'] == 'only_s10'][:5]}

# ==============================================================================
# WORKER 2: 5x10 heavy decoupling variants + complex xi phases + pre-Schur s10
# ==============================================================================
def w2_heavy_decoupling_rules():
    t0 = time.time()
    hits = []
    for oname in ('E38', 'E38+25/4'):
        Hs = SYM_POOL[oname]
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        v10 = v10s['Schur10_eig0']
        for mod in ('N_sym', 'none'):
            # (a) 2x7, (b) 2x6 (cross only), (c) 2x1 (4X only)
            for ptag, p7c in (('2x7_all', P7), ('2x6_cross', CROSS), ('2x1_4X', [P0])):
                blk = build_blocks(Hs, Hs, Hs, v10, mod=mod, p7_cols=p7c)
                if blk is None: continue
                for mode in ('only_s10', 'sL1_free_dc'):
                    mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, True, 0.0, 0.0, TGTS['PDG'], False, 30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(cfg=f"sym_{oname}/{mod}/{ptag}", mode=mode, alpha='0', cont=round(mc, 4), int_s=round(mi, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
            # (d) complex xi phases on 2x7
            blk = build_blocks(Hs, Hs, Hs, v10, mod=mod)
            for atag, au, adl in (('pi/2,pi/2', math.pi/2, math.pi/2), ('pi/2,0', math.pi/2, 0.0), ('0,pi/2', 0.0, math.pi/2), ('pi/4,pi/4', math.pi/4, math.pi/4)):
                for mode in ('only_s10', 'sL1_free_dc'):
                    mc, mi, xr, fi, _, _ = fit_exact(blk, Unu, r21, mode, False, au, adl, TGTS['PDG'], False, 30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(cfg=f"sym_{oname}/{mod}/uxi=F", mode=mode, alpha=atag, cont=round(mc, 4), int_s=round(mi, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
            # (e) Pre-Schur 5-place scaling s10_5 = [ex0, ex1, 0, ex4, exX] on 5x10 BEFORE pinv
            D0_5 = blk['D'][0]['M5']; L_5 = blk['L']['M5']; U5_0 = blk['U5'][0]
            def eval_pre5(x):
                s5 = nl.LAM38 ** np.array([x[0], x[1], 0.0, x[2], x[3]])
                xi = nl.LAM38 ** float(x[4])
                U5s = (s5[:, None] * s5[None, :]) * U5_0
                Ue_m = U5s[:3, :3] - xi * (U5s[:3, 3:] @ la.inv(U5s[3:, 3:]) @ U5s[3:, :3])
                D5s = s5[:, None] * D0_5
                De_m = D5s[:3, :3] - xi * (D5s[:3, 7:] @ la.pinv(D5s[3:, 7:]) @ D5s[3:, :3]) if False else D5s[:3, :3] - xi * (D5s[:3, 3:] @ la.pinv(D5s[3:, 3:]) @ D5s[3:, :3])
                L5s = s5[:, None] * L_5
                Le_m = L5s[:3, :3] - xi * (L5s[:3, 3:] @ la.pinv(L5s[3:, 3:]) @ L5s[3:, :3])
                evU, UU = np.linalg.eigh(Ue_m @ Ue_m.conj().T); evD, UD = np.linalg.eigh(De_m @ De_m.conj().T)
                evL, _ = np.linalg.eigh(Le_m @ Le_m.conj().T); _, Ue = np.linalg.eigh(Le_m.conj().T @ Le_m)
                mU, mD, mL = np.sqrt(np.maximum(evU,0)), np.sqrt(np.maximum(evD,0)), np.sqrt(np.maximum(evL,0))
                if mU[0]<=1e-18*mU[2] or mD[0]<=1e-18*mD[2] or mL[0]<=1e-18*mL[2]: return 1e9, np.ones(16)*1e9
                V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
                s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1-s13)
                J = float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))
                preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                                  mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(J),
                                  float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])
                facs = np.maximum(preds/TGTS['PDG'], TGTS['PDG']/np.maximum(preds,1e-30))
                return float(np.max(facs)), facs
            r5 = least_squares(lambda x: np.log(np.maximum(eval_pre5(x)[1], 1e-20)), [-20.,-8., 5., 5., 10.], bounds=([-45]*5, [45]*5), max_nfev=30)
            m5c, _ = eval_pre5(r5.x)
            hits.append(dict(cfg=f"sym_{oname}/{mod}/preSchur5", mode='only_s10_5', alpha='0', cont=round(m5c, 4), int_s=-1,
                             worst='-', ex=[int(round(v)) for v in r5.x]))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w2_heavy_decoupling_rules', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 3: Per-charge O_sym search under exact same_c x s_L=1
# ==============================================================================
def w3_per_charge_exact_su3():
    t0 = time.time()
    neu_c = {}
    for mk, H in SYM_POOL.items():
        res = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
        if res is not None: neu_c[mk] = res
    anchors = []
    for m_nu, (G20i, v10s) in neu_c.items():
        Unu, r21 = nl.nu_sector(G20i, P0)
        if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 2.35: continue
        for mod in ('N_sym', 'none'):
            for m_l, Hl in SYM_POOL.items():
                blk = build_blocks(SYM_POOL['E38'], SYM_POOL['E38'], Hl, v10s['Schur10_eig0'], mod=mod)
                if blk is None: continue
                Le = blk['L']['M33'] - blk['L']['M_sch']
                _, Ue = np.linalg.eigh(Le.conj().T @ Le)
                Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1-s13)
                fp = max(nl.pl._fac(float(abs(Up[0,1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                         nl.pl._fac(float(abs(Up[1,2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                         nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                if fp <= 2.35: anchors.append((fp, m_nu, m_l, mod, Unu, r21, v10s['Schur10_eig0']))
    anchors.sort(key=lambda r: r[0])

    hits = []
    seen = set()
    for fp, m_nu, m_l, mod, Unu, r21, v10 in anchors[:8]:
        for m_u in ('E13', 'E18', 'E25', 'E38', 'E38+25/4'):
            for m_d in ('E13', 'E18', 'E25', 'E38', 'E38+25/4'):
                key = (m_u, m_d, m_l, m_nu, mod)
                if key in seen: continue
                seen.add(key)
                blk = build_blocks(SYM_POOL[m_u], SYM_POOL[m_d], SYM_POOL[m_l], v10, mod=mod)
                if blk is None: continue
                for mode in ('only_s10', 'sL1_free_dc'):
                    mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, True, 0.0, 0.0, TGTS['PDG'], False, 25)
                    if mc < 3.5:
                        wi = int(np.argmax(fi))
                        hits.append(dict(map=key, mode=mode, cont=round(mc, 4), int_pdg=round(mi, 4),
                                         worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                         obs=obs_dict(pi, fi) if mc < 2.2 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w3_per_charge_exact_su3', 'elapsed': round(time.time()-t0, 2),
            'n_anchors': len(anchors), 'top_anchors': [(round(a[0],3), a[1], a[2], a[3]) for a in anchors[:6]], 'top10': hits[:10]}

# ==============================================================================
# WORKER 4: Full 20-component v20 = (v_d, v_u) from G20i & tan(beta) ratio
# ==============================================================================
def w4_v20_and_tanbeta():
    t0 = time.time()
    out_info = {}
    hits = []
    for oname in ('E38', 'E38+25/4', 'E38+25/2'):
        Hs = SYM_POOL[oname]
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        ev20, U20 = np.linalg.eigh(0.5 * (G20i + G20i.conj().T))
        v20 = U20[:, 0]
        vd_n, vu_n = float(la.norm(v20[:10])), float(la.norm(v20[10:]))
        conj_diff = float(la.norm(v20[10:] - np.conj(v20[:10])))
        out_info[oname] = {'||vd||': round(vd_n, 4), '||vu||': round(vu_n, 4), '||vu-vd*||': round(conj_diff, 4), 'eval0': round(float(ev20[0]), 6)}

        for mod in ('N_sym', 'none'):
            # Test tan(beta) on Schur10_eig0 first
            blk10 = build_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            for mode in ('only_s10', 'sL1_free_dc'):
                for uxi in (True, False):
                    mc, mi, xr, fi, pi, _ = fit_exact(blk10, Unu, r21, mode, uxi, 0.0, 0.0, TGTS['PDG'], tanb_free=True, nfev=30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(cfg=f"sym_{oname}/{mod}/v10+tanb", mode=mode, uxi=uxi, cont=round(mc, 4), int_s=round(mi, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_dict(pi, fi) if mc < 2.2 else None))
            # Test v20 if both norms substantial
            if vd_n > 1e-6 and vu_n > 1e-6:
                blk20 = build_blocks(Hs, Hs, Hs, v20, mod=mod, use_v20=True)
                if blk20 is not None:
                    for tb in (False, True):
                        mc, mi, xr, fi, pi, _ = fit_exact(blk20, Unu, r21, 'sL1_free_dc', True, 0.0, 0.0, TGTS['PDG'], tanb_free=tb, nfev=30)
                        wi = int(np.argmax(fi))
                        hits.append(dict(cfg=f"sym_{oname}/{mod}/v20{'+tb' if tb else ''}", mode='sL1_free_dc', uxi=True,
                                         cont=round(mc, 4), int_s=round(mi, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_v20_and_tanbeta', 'elapsed': round(time.time()-t0, 2), 'v20_info': out_info, 'top12': hits[:12]}

# ==============================================================================
# WORKER 5: Observer-angle probes (eta rapidity, tower cos/sin, Brannen, RG power)
# ==============================================================================
def w5_observer_angle():
    t0 = time.time()
    Hs = SYM_POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    v10 = v10s['Schur10_eig0']
    results = []

    # (a) Observer boost eta on ORB_U_SYM
    for mode in ('only_s10', 'sL1_free_dc'):
        best_eta = None
        for eta in np.linspace(-1.2, 1.2, 7):
            blk = build_blocks(Hs, Hs, Hs, v10, mod='N_sym', eta=float(eta))
            if blk is None: continue
            mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, True, 0.0, 0.0, TGTS['PDG'], False, 25)
            wi = int(np.argmax(fi))
            row = dict(mech=f'eta_boost({round(float(eta),2)})', mode=mode, cont=round(mc, 4), int_s=round(mi, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr)
            if best_eta is None or row['cont'] < best_eta['cont']: best_eta = row
        results.append(best_eta)

    # (b) 1-angle tower blend cos(th)*E38 + sin(th)*E25 (and E18)
    for m2_nm in ('E25', 'E18'):
        for th_deg in (-45, -20, 0, 14, 25, 45):
            th = math.radians(th_deg)
            Hmix = math.cos(th) * SYM_POOL['E38'] + math.sin(th) * SYM_POOL[m2_nm]
            res_n = nl.build_neu_H(Hmix, 'uniform', 'max_place', 's20_bracket')
            if res_n is None: continue
            G2, v2 = res_n; Un2, r2 = nl.nu_sector(G2, P0)
            blk = build_blocks(Hmix, Hmix, Hmix, v2['Schur10_eig0'], mod='N_sym')
            if blk is None: continue
            mc, mi, xr, fi, _, _ = fit_exact(blk, Un2, r2, 'sL1_free_dc', True, 0.0, 0.0, TGTS['PDG'], False, 25)
            wi = int(np.argmax(fi))
            results.append(dict(mech=f'mix_{m2_nm}(th={th_deg}d)', mode='sL1_free_dc', cont=round(mc, 4), int_s=round(mi, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))

    blk_base = build_blocks(Hs, Hs, Hs, v10, mod='N_sym')
    # (c) Koide/Brannen tilt 1 + eps*cos(th + 2pi*k/3) & (d) RG power m^gamma
    for amp in (math.sqrt(2), 0.5):
        def fit_tilt(mode):
            x0 = ([-20.,-8.,1., 0.0] if mode=='only_s10' else [-21.,-10.,-5.,0.,-10.,1., 0.0])
            def ev(x):
                s10 = nl.LAM38**np.array([x[0],x[1],0.0])
                sdc = np.ones(3) if mode=='only_s10' else nl.LAM38**np.array(x[2:5])
                xi = nl.LAM38**float(x[-2])
                th = x[-1]
                t = np.maximum(1e-6, 1.0 + amp * np.cos(th + np.array([0, 2*math.pi/3, 4*math.pi/3])))
                return eval_exact(blk_base, Unu, r21, s10, s10, sdc, s10, xi, xi, xi, 0, TGTS['PDG'], 1.0, t, 1.0)
            r = least_squares(lambda x: np.log(np.maximum(ev(x)[1], 1e-20)), x0, bounds=([-45]*(len(x0)-1)+[-math.pi], [45]*(len(x0)-1)+[math.pi]), max_nfev=30)
            m, f, _ = ev(r.x); wi = int(np.argmax(f))
            return dict(mech=f'brannen(amp={round(amp,2)},th={round(float(r.x[-1]),3)})', mode=mode, cont=round(m,4), int_s=-1, worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", ex=np.round(r.x[:-1],1).tolist())
        results.append(fit_tilt('only_s10')); results.append(fit_tilt('sL1_free_dc'))

    # RG power m -> m^gamma
    for mode in ('only_s10', 'sL1_free_dc'):
        x0 = ([-20.,-8.,1., 1.0] if mode=='only_s10' else [-21.,-10.,-5.,0.,-10.,1., 1.0])
        def ev_rg(x):
            s10 = nl.LAM38**np.array([x[0],x[1],0.0])
            sdc = np.ones(3) if mode=='only_s10' else nl.LAM38**np.array(x[2:5])
            xi = nl.LAM38**float(x[-2])
            return eval_exact(blk_base, Unu, r21, s10, s10, sdc, s10, xi, xi, xi, 0, TGTS['PDG'], 1.0, None, float(x[-1]))
        r = least_squares(lambda x: np.log(np.maximum(ev_rg(x)[1], 1e-20)), x0, bounds=([-45]*(len(x0)-1)+[0.2], [45]*(len(x0)-1)+[3.0]), max_nfev=30)
        m, f, _ = ev_rg(r.x); wi = int(np.argmax(f))
        results.append(dict(mech=f'rg_power(gam={round(float(r.x[-1]),3)})', mode=mode, cont=round(m,4), int_s=-1, worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", ex=np.round(r.x[:-1],1).tolist()))

    results.sort(key=lambda r: r['cont'])
    return {'worker': 'w5_observer_angle', 'elapsed': round(time.time()-t0, 2), 'top12': results[:12]}

# ==============================================================================
# WORKER 6: Height & 1-dial geometric laws on exact same_c x s_L=s_dc=1
# ==============================================================================
def w6_height_and_1dial_laws():
    t0 = time.time()
    ht_rel = np.array([-9., -4., 0.])
    rows = []
    for oname in ('E38', 'E38+25/4', 'E38+25/2'):
        Hs = SYM_POOL[oname]
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N_sym', 'none'):
            blk = build_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            for tname in ('PDG', 'MZ'):
                tgt = TGTS[tname]
                # 1-dial c on ht_rel + k_xi (+ optional tanb)
                for tb_free in (False, True):
                    x0 = ([2.0, 10.0, 0.0] if tb_free else [2.0, 10.0])
                    def ev_h(p):
                        s10 = nl.LAM38 ** (p[0] * ht_rel)
                        xi = nl.LAM38 ** float(p[1])
                        tb = (nl.LAM38 ** float(p[2])) if tb_free else 1.0
                        return eval_exact(blk, Unu, r21, s10, s10, np.ones(3), s10, xi, xi, xi, 0, tgt, tb)
                    r = least_squares(lambda p: np.log(np.maximum(ev_h(p)[1], 1e-20)), x0, bounds=([-6,-30]+([-10] if tb_free else []), [6,30]+([10] if tb_free else [])), max_nfev=30)
                    m, f, _ = ev_h(r.x); wi = int(np.argmax(f))
                    rows.append(dict(op=f"sym_{oname}/{mod}", tgt=tname, law=f"c*[-9,-4,0]{'+tb' if tb_free else ''}",
                                     cont=round(m, 4), params=np.round(r.x, 3).tolist(), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)"))
                # Fixed integer [-21,-10,0], [-18,-8,0], [-20,-8,0] + k_xi
                for lname, ex10 in (('[-21,-10,0]', [-21.,-10.,0.]), ('[-18,-8,0]', [-18.,-8.,0.]), ('[-20,-8,0]', [-20.,-8.,0.])):
                    s10 = nl.LAM38 ** np.array(ex10)
                    r = least_squares(lambda p: np.log(np.maximum(eval_exact(blk, Unu, r21, s10, s10, np.ones(3), s10, nl.LAM38**float(p[0]), nl.LAM38**float(p[0]), nl.LAM38**float(p[0]), 0, tgt)[1], 1e-20)), [10.], bounds=([-30.],[30.]), max_nfev=25)
                    ki = int(round(r.x[0]))
                    mi, fi, _ = eval_exact(blk, Unu, r21, s10, s10, np.ones(3), s10, nl.LAM38**ki, nl.LAM38**ki, nl.LAM38**ki, 0, tgt)
                    wi = int(np.argmax(fi))
                    rows.append(dict(op=f"sym_{oname}/{mod}", tgt=tname, law=lname, cont=round(mi, 4), params=[ki], worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)"))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w6_height_and_1dial_laws', 'elapsed': round(time.time()-t0, 2), 'top12': rows[:12]}

# ==============================================================================
# WORKER 7: PDG vs MZ vs GUT_SM vs GUT_MSSM on exact same_c x s_L=1
# ==============================================================================
def w7_gut_scale_check():
    t0 = time.time()
    rows = []
    for oname in ('E38', 'E38+25/4', 'E38+25/2'):
        Hs = SYM_POOL[oname]
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N_sym', 'none'):
            blk = build_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            for tname, tgt in TGTS.items():
                for mode in ('only_s10', 'sL1_free_dc'):
                    mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, True, 0.0, 0.0, tgt, False, 30)
                    wi = int(np.argmax(fi))
                    rows.append(dict(op=f"sym_{oname}/{mod}", tgt=tname, mode=mode, cont=round(mc, 4), int_s=round(mi, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                     obs=obs_dict(pi, fi) if mc < 2.2 else None))
    rows.sort(key=lambda r: r['cont'])
    by_scale = {sc: [r for r in rows if r['tgt'] == sc][:3] for sc in TGTS}
    return {'worker': 'w7_gut_scale_check', 'elapsed': round(time.time()-t0, 2), 'by_scale': by_scale}

# ==============================================================================
# WORKER 8: Combined exact-gauge + tan(beta) + alpha + eta across 4 scales + full 16-obs
# ==============================================================================
def w8_combined_exact_best():
    t0 = time.time()
    hits = []
    for oname in ('E38', 'E38+25/4', 'E38-18/2'):
        Hs = SYM_POOL[oname]
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        v10 = v10s['Schur10_eig0']
        for mod in ('N_sym', 'none'):
            for eta in (0.0, -0.5, 0.5):
                blk = build_blocks(Hs, Hs, Hs, v10, mod=mod, eta=eta)
                if blk is None: continue
                for tname, tgt in TGTS.items():
                    for au, adl in ((0.0, 0.0), (math.pi/2, 0.0), (math.pi/2, math.pi/2)):
                        for mode in ('only_s10', 'sL1_free_dc'):
                            mc, mi, xr, fi, pi, _ = fit_exact(blk, Unu, r21, mode, False, au, adl, tgt, tanb_free=True, nfev=30)
                            wi = int(np.argmax(fi))
                            hits.append(dict(op=f"sym_{oname}/{mod}/eta={eta}", tgt=tname, mode=mode,
                                             alpha=f"{round(au/math.pi,2)}pi,{round(adl/math.pi,2)}pi",
                                             cont=round(mc, 4), int_s=round(mi, 4),
                                             worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                             obs=obs_dict(pi, fi)))
    hits.sort(key=lambda r: r['cont'])
    # Keep full 16-obs ONLY on top 5 so output stays clean & readable
    top5 = hits[:5]
    return {'worker': 'w8_combined_exact_best', 'elapsed': round(time.time()-t0, 2), 'top5_full16': top5,
            'best_only_s10': [{k: v for k, v in h.items() if k != 'obs'} for h in hits if h['mode'] == 'only_s10'][:5]}

if __name__ == '__main__':
    t0 = time.time()
    workers = [
        w1_exact_gauge_baseline, w2_heavy_decoupling_rules, w3_per_charge_exact_su3, w4_v20_and_tanbeta,
        w5_observer_angle, w6_height_and_1dial_laws, w7_gut_scale_check, w8_combined_exact_best
    ]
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
