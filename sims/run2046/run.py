"""Run 2046: Exact SU(3)_c (same_c) x SU(2)_L (s_L=1) with +i seesaw, PMNS-fixing anchors, and xi_l=0 test."""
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
P10_ORD = Pcp + CROSS + [P0]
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
    return PW, u_sym

PW10, ORB_U_SYM = build_W10()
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
}

TGTS = {
    'PDG': nl.TGTS['PDG'],
    'MZ': nl.TGTS['MZ'],
    'GUT_SM': np.array([490., 315., 19.3, 45.0, 211.6, 17.0, 0.0134, 1.60, 0.225, 0.048, 0.0042, 4.0e-5, 0.307, 0.546, 0.0220, 0.0301]),
    'GUT_MSSM': np.array([480., 300., 19.0, 50.0, 207., 17.0, 0.015, 1.00, 0.225, 0.036, 0.0032, 2.3e-5, 0.307, 0.546, 0.0220, 0.0301]),
}

def mod_wt(mode, iL, iR):
    if mode == 'none': return 1.0
    u_arr = ORB_U_SYM if mode == 'N_sym' else nl.ORB_U
    u = (u_arr[iL] - u_arr[iR]) / (1.0 - u_arr[iL] * u_arr[iR])
    return float((1.0 - u) / (1.0 + u))

def mk_m(Hm, rows, cols, Hs, v10, mod='none', cal=None, ru=None, is_lep=False):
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
            sw = nl.SQRT[nl.mir_of(b, 'max_place')]
            mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
            M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
    return M

def build_blk(Hu, Hd, Hl, v10, mod='none'):
    qu5 = [nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    uc5 = [nl.get_pl(nl.d8['UCc'][c], Pc + list(P0)) for c in range(3)]
    qd5 = [nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc10 = [nl.get_pl(nl.d8['DCc'][c], P10_ORD) for c in range(3)]
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = [mk_m(Hu, qu5[c], uc5[c], H_UP_ALL, v10, mod) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5): return None
    D5 = [mk_m(Hd, qd5[c], dc10[c], H_DN_ALL, v10, mod, None, qu5[c]) for c in range(3)]
    L5 = mk_m(Hl, ec5, lm10, H_DN_ALL, v10, mod, cal10, None, True)
    sp = lambda M: dict(M33=M[:3, :3], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5],
                D=[sp(M) for M in D5], L=sp(L5))

def eval_16(blk, Unu, r21, s10, s_dc3, xi_u, xi_d, xi_l, tgt, tanb=1.0):
    Uc = (s10[:, None] * s10[None, :]) * (blk['U3'][0] - xi_u * blk['Uss'][0])
    Dc = (s10[:, None] * s_dc3[None, :]) * (blk['D'][0]['M33'] - xi_d * blk['D'][0]['M_sch'])
    Lc = s10[:, None] * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])  # s_L = 1 exact!
    evU, UU = np.linalg.eigh(0.5 * (Uc @ Uc.conj().T + (Uc @ Uc.conj().T).conj().T))
    evD, UD = np.linalg.eigh(0.5 * (Dc @ Dc.conj().T + (Dc @ Dc.conj().T).conj().T))
    evL, _ = np.linalg.eigh(Lc @ Lc.conj().T)
    _, Ue = np.linalg.eigh(Lc.conj().T @ Lc)
    mU = np.sqrt(np.maximum(evU, 0)) * tanb
    mD, mL = np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16)*1e9, np.zeros(16)
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

def fit_cfg(blk, Unu, r21, free_dc=True, xil_mode='zero', xi_mode='sep', au=math.pi/2, ad=math.pi/2, tgt=None, tanb_free=False, nfev=35):
    """xil_mode: 'zero' (xi_l=0), 'free', or 'same_d'; xi_mode: 'uni' (xi_u=xi_d), 'sep', or 'd_zero'."""
    if tgt is None: tgt = TGTS['MZ']
    zu = math.cos(au) + 1j * math.sin(au)
    zd = math.cos(ad) + 1j * math.sin(ad)
    def unpack(x):
        i = 0
        s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0]); i = 2
        if free_dc:
            sdc = nl.LAM38 ** np.array(x[i:i+3], float); i += 3
        else:
            sdc = np.ones(3)
        xi_u = (nl.LAM38 ** float(x[i])) * zu; i += 1
        if xi_mode == 'uni': xi_d = xi_u
        elif xi_mode == 'd_zero': xi_d = 0.0
        else: xi_d = (nl.LAM38 ** float(x[i])) * zd; i += 1
        if xil_mode == 'zero': xi_l = 0.0
        elif xil_mode == 'same_d': xi_l = xi_d
        else: xi_l = (nl.LAM38 ** float(x[i])) * zd; i += 1
        tb = (nl.LAM38 ** float(x[i])) if tanb_free else 1.0
        return s10, sdc, xi_u, xi_d, xi_l, tb

    x0 = [-22., -10.] + ([0., -8., 6.] if free_dc else []) + [8.]
    if xi_mode == 'sep': x0.append(2.)
    if xil_mode == 'free': x0.append(-10.)
    if tanb_free: x0.append(0.)
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_16(blk, Unu, r21, *unpack(x)[:5], tgt, unpack(x)[5])[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=1e-4, xtol=1e-4)
    mc, _, _ = eval_16(blk, Unu, r21, *unpack(res.x)[:5], tgt, unpack(res.x)[5])
    xr = [int(round(v)) for v in res.x]
    mi, fi, pi = eval_16(blk, Unu, r21, *unpack(xr)[:5], tgt, unpack(xr)[5])
    return mc, mi, xr, fi, pi, res.x

obs_d = lambda pi, fi: {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

# ==============================================================================
# WORKER 1: Per-charge O_sym search with +i seesaw & xi_l=0 vs free
# ==============================================================================
def w1_per_charge_plus_i():
    t0 = time.time()
    neu_c = {mk: res for mk, H in SYM_POOL.items() for res in [nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')] if res is not None}
    anchors = []
    for m_nu, (G20i, v10s) in neu_c.items():
        Unu, r21 = nl.nu_sector(G20i, P0)
        if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 1.85: continue
        for mod in ('none', 'N_sym'):
            for m_l, Hl in SYM_POOL.items():
                blk = build_blk(SYM_POOL['E38'], SYM_POOL['E38'], Hl, v10s['Schur10_eig0'], mod)
                if blk is None: continue
                for xil_v in (0.0, 1.0):
                    Le = blk['L']['M33'] - xil_v * blk['L']['M_sch']
                    _, Ue = np.linalg.eigh(Le.conj().T @ Le)
                    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1-s13)
                    fp = max(nl.pl._fac(float(abs(Up[0,1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                             nl.pl._fac(float(abs(Up[1,2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                             nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                    if fp <= 1.85: anchors.append((fp, m_nu, m_l, mod, xil_v, Unu, r21, v10s['Schur10_eig0']))
    anchors.sort(key=lambda r: r[0])

    hits = []
    seen = set()
    for fp, m_nu, m_l, mod, xil_v, Unu, r21, v10 in anchors[:6]:
        for m_u in ('E13', 'E18', 'E25', 'E38', 'E38+25/4', 'E38-18/2'):
            for m_d in ('E13', 'E18', 'E25', 'E38', 'E38+25/4', 'E38-18/2'):
                key = (m_u, m_d, m_l, m_nu, mod, xil_v)
                if key in seen: continue
                seen.add(key)
                blk = build_blk(SYM_POOL[m_u], SYM_POOL[m_d], SYM_POOL[m_l], v10, mod)
                if blk is None: continue
                for atag, au, ad in (('pi/2,pi/2', math.pi/2, math.pi/2), ('pi/2,0', math.pi/2, 0.0)):
                    for tnm in ('MZ', 'PDG'):
                        mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, True, 'zero' if xil_v==0 else 'free', 'sep', au, ad, TGTS[tnm], True, 28)
                        if mc < 2.2:
                            wi = int(np.argmax(fi))
                            hits.append(dict(map=key, alpha=atag, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                             worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi, fi)))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w1_per_charge_plus_i', 'elapsed': round(time.time()-t0, 2),
            'n_anchors': len(anchors), 'top_anchors': [(round(a[0],3), a[1], a[2], a[3], a[4]) for a in anchors[:8]],
            'top8': hits[:8]}

# ==============================================================================
# WORKER 2: Clean 2-modem quark/lepton split across 4 scales
# ==============================================================================
def w2_quark_lepton_split():
    t0 = time.time()
    hits = []
    for l_op in ('E38+25/2', 'E38+25/4', 'E38'):
        G20i, v10s = nl.build_neu_H(SYM_POOL[l_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); v10 = v10s['Schur10_eig0']
        for q_op in ('E38', 'E38+25/4', 'E38-18/2', 'E18'):
            for mod in ('none', 'N_sym'):
                blk = build_blk(SYM_POOL[q_op], SYM_POOL[q_op], SYM_POOL[l_op], v10, mod)
                if blk is None: continue
                for atag, au, ad in (('0,0', 0.0, 0.0), ('pi/2,pi/2', math.pi/2, math.pi/2), ('-pi/2,-pi/2', -math.pi/2, -math.pi/2), ('pi/2,0', math.pi/2, 0.0)):
                    for xil_m in ('zero', 'free'):
                        for tnm in ('MZ', 'PDG', 'GUT_SM', 'GUT_MSSM'):
                            mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, True, xil_m, 'sep', au, ad, TGTS[tnm], True, 28)
                            if mc < 2.2:
                                wi = int(np.argmax(fi))
                                hits.append(dict(q=q_op, l=l_op, mod=mod, alpha=atag, xil=xil_m, tgt=tnm,
                                                 cont=round(mc,4), int_s=round(mi,4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                                 obs=obs_d(pi, fi) if mc < 1.8 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w2_quark_lepton_split', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 3: Exact xi_l = 0 vs xi_d = 0 vs unified xi diagnosis
# ==============================================================================
def w3_xil_zero_diagnosis():
    t0 = time.time()
    rows = []
    for cname, q_op, l_op in (('uni_E38', 'E38', 'E38'), ('split_38_25/2', 'E38', 'E38+25/2'), ('split_38_25/4', 'E38', 'E38+25/4')):
        G20i, v10s = nl.build_neu_H(SYM_POOL[l_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL[q_op], SYM_POOL[q_op], SYM_POOL[l_op], v10s['Schur10_eig0'], 'none')
        for fdc in (True, False):
            for xim, xlm in (('sep', 'zero'), ('d_zero', 'zero'), ('uni', 'zero'), ('sep', 'free'), ('uni', 'same_d')):
                for tb in (False, True):
                    mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, fdc, xlm, xim, math.pi/2, math.pi/2, TGTS['MZ'], tb, 35)
                    wi = int(np.argmax(fi))
                    rows.append(dict(cfg=cname, dc='free' if fdc else '1', xi=xim, xil=xlm, tb=tb,
                                     cont=round(mc,4), int_s=round(mi,4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w3_xil_zero_diagnosis', 'elapsed': round(time.time()-t0, 2),
            'best_overall': rows[:8], 'best_dc1': [r for r in rows if r['dc']=='1'][:6]}

# ==============================================================================
# WORKER 4: Free continuous phases (alpha_u, alpha_d) — is it exact pi/2?
# ==============================================================================
def w4_free_phase_seesaw():
    t0 = time.time()
    hits = []
    cfgs = [
        ('uni_E38', 'E38', 'E38', 'E38'),
        ('split_38_25/2', 'E38', 'E38', 'E38+25/2'),
        ('per4_18_13_25/2', 'E18', 'E13', 'E38+25/2'),
    ]
    for cname, u_op, d_op, l_op in cfgs:
        G20i, v10s = nl.build_neu_H(SYM_POOL[l_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL[u_op], SYM_POOL[d_op], SYM_POOL[l_op], v10s['Schur10_eig0'], 'none')
        for xil_m in ('zero', 'free'):
            # Fit with continuous phases au, ad in [-pi, pi]
            x0 = [-24., -9., -1., -12., 7., 9., 2.] + ([-10.] if xil_m=='free' else []) + [0., math.pi/2, math.pi/2]
            def ev_ph(x):
                s10 = nl.LAM38**np.array([x[0],x[1],0.]); sdc = nl.LAM38**np.array(x[2:5])
                xi_u = (nl.LAM38**float(x[5])) * np.exp(1j*x[-2])
                xi_d = (nl.LAM38**float(x[6])) * np.exp(1j*x[-1])
                xi_l = 0.0 if xil_m=='zero' else (nl.LAM38**float(x[7])) * np.exp(1j*x[-1])
                tb = nl.LAM38**float(x[-3])
                return eval_16(blk, Unu, r21, s10, sdc, xi_u, xi_d, xi_l, TGTS['MZ'], tb)
            n = len(x0)
            r = least_squares(lambda x: np.log(np.maximum(ev_ph(x)[1], 1e-20)), x0,
                              bounds=([-45]*(n-2)+[-math.pi,-math.pi], [45]*(n-2)+[math.pi,math.pi]), max_nfev=45)
            m, f, _ = ev_ph(r.x); wi = int(np.argmax(f))
            hits.append(dict(cfg=cname, xil=xil_m, cont=round(m,4), au_pi=round(float(r.x[-2]/math.pi),3),
                             ad_pi=round(float(r.x[-1]/math.pi),3), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", ex=np.round(r.x[:-2],1).tolist()))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_free_phase_seesaw', 'elapsed': round(time.time()-t0, 2), 'rows': hits}

# ==============================================================================
# WORKER 5: Height laws c * [-9, -4, 0] + integer laws WITH +i seesaw
# ==============================================================================
def w5_height_laws_plus_i():
    t0 = time.time()
    ht_rel = np.array([-9., -4., 0.])
    rows = []
    for cname, q_op, l_op in (('uni_E38', 'E38', 'E38'), ('split_38_25/2', 'E38', 'E38+25/2')):
        G20i, v10s = nl.build_neu_H(SYM_POOL[l_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL[q_op], SYM_POOL[q_op], SYM_POOL[l_op], v10s['Schur10_eig0'], 'none')
        for tnm in ('MZ', 'PDG', 'GUT_SM'):
            tgt = TGTS[tnm]
            # 1-dial c on ht_rel, s_dc = s_L = 1, +i seesaw
            def ev_c(p):
                s10 = nl.LAM38 ** (p[0] * ht_rel)
                return eval_16(blk, Unu, r21, s10, np.ones(3), 1j*(nl.LAM38**p[1]), 1j*(nl.LAM38**p[2]), 0.0, tgt, nl.LAM38**p[3])
            r = least_squares(lambda p: np.log(np.maximum(ev_c(p)[1], 1e-20)), [2.2, 8., 2., 0.], bounds=([-6,-30,-30,-10],[6,30,30,10]), max_nfev=35)
            m, f, _ = ev_c(r.x); wi = int(np.argmax(f))
            rows.append(dict(cfg=cname, tgt=tnm, law='c*ht (dc=1,+i)', cont=round(m,4), p=np.round(r.x,3).tolist(), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)"))
            # Fixed [-18,-8,0], [-20,-8,0], [-21,-10,0], [-24,-9,0] with free dc & +i
            for ex10 in ([-18.,-8.,0.], [-20.,-8.,0.], [-21.,-10.,0.], [-24.,-9.,0.]):
                s10 = nl.LAM38 ** np.array(ex10)
                def ev_f(p):
                    return eval_16(blk, Unu, r21, s10, nl.LAM38**np.array(p[:3]), 1j*(nl.LAM38**p[3]), 1j*(nl.LAM38**p[4]), 0.0, tgt, nl.LAM38**p[5])
                rf = least_squares(lambda p: np.log(np.maximum(ev_f(p)[1], 1e-20)), [-1.,-10.,7.,9.,2.,0.], bounds=([-40]*6,[40]*6), max_nfev=35)
                mf, ff, _ = ev_f(rf.x); wi = int(np.argmax(ff))
                rows.append(dict(cfg=cname, tgt=tnm, law=f"fixed{ex10}(free_dc,+i)", cont=round(mf,4), p=[int(round(v)) for v in rf.x], worst=f"{nl.NAMES16[wi]}({ff[wi]:.2f}x)"))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w5_height_laws_plus_i', 'elapsed': round(time.time()-t0, 2), 'top12': rows[:12]}

# ==============================================================================
# WORKER 6: Push only_s10 (s_L = s_dc = 1, ZERO 5bar scales) +i across splits
# ==============================================================================
def w6_only_s10_zero_5bar():
    t0 = time.time()
    hits = []
    for l_op in ('E38+25/2', 'E38+25/4', 'E38'):
        G20i, v10s = nl.build_neu_H(SYM_POOL[l_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); v10 = v10s['Schur10_eig0']
        for u_op in ('E38', 'E18', 'E38-18/2', 'E38+25/4'):
            for d_op in (u_op, 'E38', 'E13'):
                for mod in ('none', 'N_sym'):
                    blk = build_blk(SYM_POOL[u_op], SYM_POOL[d_op], SYM_POOL[l_op], v10, mod)
                    if blk is None: continue
                    for atag, au, ad in (('0,0', 0., 0.), ('pi/2,pi/2', math.pi/2, math.pi/2)):
                        for tnm in ('PDG', 'MZ'):
                            mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, False, 'zero', 'sep', au, ad, TGTS[tnm], True, 28)
                            if mc < 2.6:
                                wi = int(np.argmax(fi))
                                hits.append(dict(map=(u_op, d_op, l_op, mod), alpha=atag, tgt=tnm,
                                                 cont=round(mc,4), int_s=round(mi,4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                                 obs=obs_d(pi, fi) if mc < 2.1 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w6_only_s10_zero_5bar', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 7: 1-param quark blend H_q = sym_E38 + c * E25/E18 paired with H_l=E38+25/2
# ==============================================================================
def w7_1param_blend_plus_i():
    t0 = time.time()
    Hl = SYM_POOL['E38+25/2']
    G20i, v10s = nl.build_neu_H(Hl, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0); v10 = v10s['Schur10_eig0']
    hits = []
    for op2_nm in ('E25', 'E18'):
        for c in (-0.5, -0.25, 0.0, 0.25, 0.5):
            Hq = SYM_POOL['E38'] + c * SYM_POOL[op2_nm]
            for mod in ('none', 'N_sym'):
                blk = build_blk(Hq, Hq, Hl, v10, mod)
                if blk is None: continue
                for tnm in ('MZ', 'PDG', 'GUT_SM'):
                    mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, True, 'zero', 'sep', math.pi/2, math.pi/2, TGTS[tnm], True, 30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(q=f"E38+{c}*{op2_nm}", l='E38+25/2', mod=mod, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi, fi) if mc < 1.75 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w7_1param_blend_plus_i', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 8: Deep polish across 4 scales + full 16-obs tables
# ==============================================================================
def w8_deep_16obs_polish():
    t0 = time.time()
    cands = [
        ('uni_E38/none', 'E38', 'E38', 'E38', 'none', 'zero'),
        ('split(38,38,25/2)/none', 'E38', 'E38', 'E38+25/2', 'none', 'zero'),
        ('split(38,38,25/2)/none_xilFree', 'E38', 'E38', 'E38+25/2', 'none', 'free'),
        ('split(38,38,25/4,25/2)/none', 'E38', 'E38', 'E38+25/4', 'none', 'free'),
        ('per4(18,13,25/2)/none', 'E18', 'E13', 'E38+25/2', 'none', 'free'),
        ('split(38-18/2,38,25/2)/N_sym', 'E38-18/2', 'E38', 'E38+25/2', 'N_sym', 'zero'),
    ]
    hits = []
    for cname, u_op, d_op, l_op, mod, xlm in cands:
        nu_op = 'E38+25/2' if '25/2' in cname else l_op
        G20i, v10s = nl.build_neu_H(SYM_POOL[nu_op], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL[u_op], SYM_POOL[d_op], SYM_POOL[l_op], v10s['Schur10_eig0'], mod)
        if blk is None: continue
        for tnm, tgt in TGTS.items():
            for au, ad in ((math.pi/2, math.pi/2), (math.pi/2, 0.0)):
                mc, mi, xr, fi, pi, _ = fit_cfg(blk, Unu, r21, True, xlm, 'sep', au, ad, tgt, True, 60)
                wi = int(np.argmax(fi))
                hits.append(dict(cfg=cname, tgt=tnm, alpha=f"{round(au/math.pi,2)}pi,{round(ad/math.pi,2)}pi",
                                 cont=round(mc,4), int_s=round(mi,4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi, fi)))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w8_deep_16obs_polish', 'elapsed': round(time.time()-t0, 2), 'top6_full16': hits[:6]}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_per_charge_plus_i, w2_quark_lepton_split, w3_xil_zero_diagnosis, w4_free_phase_seesaw,
               w5_height_laws_plus_i, w6_only_s10_zero_5bar, w7_1param_blend_plus_i, w8_deep_16obs_polish]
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
