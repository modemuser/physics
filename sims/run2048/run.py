"""Run 2048: Lock winning exact-gauge identity, compression, 2-modem/1-modem families, and hostile checks."""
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

B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13','13_J13'), ('18','18_J18'), ('25','25_J25'), ('38','K8inv'))}
SYM_POOL = {
    'E13': B_RAW['13'], 'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E38+25/4': B_RAW['38'] + 0.25*B_RAW['25'],
    'E38+25/3': B_RAW['38'] + (1/3)*B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5*B_RAW['25'],
    'E38+3*25/5': B_RAW['38'] + 0.6*B_RAW['25'],
    'E38+13/4': B_RAW['38'] + 0.25*B_RAW['13'],
    'E38+18/4': B_RAW['38'] + 0.25*B_RAW['18'],
    'E25+38/4': B_RAW['25'] + 0.25*B_RAW['38'],
    'E25+18/4': B_RAW['25'] + 0.25*B_RAW['18'],
    'E25-18/4': B_RAW['25'] - 0.25*B_RAW['18'],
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

def mk_m(Hm, rows, cols, Hs, v10, mod='N_sym', cal=None, ru=None, is_lep=False):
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

def build_blk(Hu, Hd, Hl, v10, mod='N_sym'):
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

def eval_16(blk, Unu, r21, s10, s_dc3, xi_u, xi_d, xi_l, tgt, tanb=1.0, ci=0, extra=False):
    Uc = (s10[:, None] * s10[None, :]) * (blk['U3'][ci] - xi_u * blk['Uss'][ci])
    Dc = (s10[:, None] * s_dc3[None, :]) * (blk['D'][ci]['M33'] - xi_d * blk['D'][ci]['M_sch'])
    Lc = s10[:, None] * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])
    evU, UU = np.linalg.eigh(0.5 * (Uc @ Uc.conj().T + (Uc @ Uc.conj().T).conj().T))
    evD, UD = np.linalg.eigh(0.5 * (Dc @ Dc.conj().T + (Dc @ Dc.conj().T).conj().T))
    evL, _ = np.linalg.eigh(Lc @ Lc.conj().T)
    _, Ue = np.linalg.eigh(Lc.conj().T @ Lc)
    mU = np.sqrt(np.maximum(evU, 0)) * tanb
    mD, mL = np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return (1e9, np.ones(16)*1e9, np.zeros(16), {}) if extra else (1e9, np.ones(16)*1e9, np.zeros(16))
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    J_signed = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    J_pmns = float(np.imag(Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J_signed),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    if not extra:
        return float(np.max(facs)), facs, preds
    d_ckm = math.degrees(math.atan2(J_signed, float(np.real(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))))
    d_pmns = math.degrees(math.atan2(J_pmns, float(np.real(Up[0,1]*Up[1,2]*np.conj(Up[0,2])*np.conj(Up[1,1])))))
    return float(np.max(facs)), facs, preds, {'J_ckm': J_signed, 'delta_ckm_deg': round(d_ckm,2), 'J_pmns': J_pmns, 'delta_pmns_deg': round(d_pmns,2)}

def fit_9(blk, Unu, r21, tgt, x0=(-25.,-11.,-3.,-10.,7.,8.,0.,0.,3.), au=math.pi/2, ad=0.0, al=-math.pi/2, nfev=45, fixed_dl=False):
    zu, zd, zl = np.exp(1j * au), np.exp(1j * ad), np.exp(1j * al)
    def unpack(x):
        s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
        sdc = nl.LAM38 ** np.array(x[2:5], float)
        if fixed_dl:
            xi_u, xi_d, xi_l, tb = (nl.LAM38**x[5])*zu, zd, zl, nl.LAM38**x[6]
        else:
            xi_u, xi_d, xi_l, tb = (nl.LAM38**x[5])*zu, (nl.LAM38**x[6])*zd, (nl.LAM38**x[7])*zl, nl.LAM38**x[8]
        return s10, sdc, xi_u, xi_d, xi_l, tb
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_16(blk, Unu, r21, *unpack(x)[:5], tgt, unpack(x)[5])[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=1e-5, xtol=1e-5)
    mc, _, _ = eval_16(blk, Unu, r21, *unpack(res.x)[:5], tgt, unpack(res.x)[5])
    xr = [int(round(v)) for v in res.x]
    mi, fi, pi = eval_16(blk, Unu, r21, *unpack(xr)[:5], tgt, unpack(xr)[5])
    return mc, mi, xr, fi, pi, res.x

obs_d = lambda pi, fi: {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

# ==============================================================================
# WORKER 1: Compress the 1.2331x winner to 0/3/4/5 dials
# ==============================================================================
def w1_compress_1p23x_winner():
    t0 = time.time()
    ht = np.array([-9., -4., 0.])
    rows = []
    for cname, md in (('E25_38p25q_E25_38p25h', 'E38+25/4'), ('E25_E38_E25_38p25h', 'E38')):
        G20i, v10s = nl.build_neu_H(SYM_POOL['E38+25/2'], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL['E25'], SYM_POOL[md], SYM_POOL['E25'], v10s['Schur10_eig0'], 'N_sym')
        for tnm in ('GUT_SM', 'GUT_MSSM', 'MZ', 'PDG'):
            tgt = TGTS[tnm]
            # 0-dial exact on E38+25/4
            m0, f0, p0 = eval_16(blk, Unu, r21, nl.LAM38**np.array([-25.,-11.,0.]), nl.LAM38**np.array([-3.,-10.,7.]),
                                 1j*(nl.LAM38**8), 1.0, -1j, tgt, nl.LAM38**3)
            rows.append(dict(cfg=cname, tgt=tnm, dials=0, law='[-25,-11,0;-3,-10,7;8,0,0;3]', cont=round(m0,4), worst=f"{nl.NAMES16[int(np.argmax(f0))]}({np.max(f0):.2f}x)"))
            # 3-dial (c10, kGJ, k_u), 4-dial (+c0), 5-dial (+tb) with xi_d=1, xi_l=-i
            for nd, lnm, p0_init in [(3, '3dial(c10,kGJ,ku;tb=3)', [2.75, 8.5, 8.]),
                                     (4, '4dial(c10,c0,kGJ,ku;tb=3)', [2.75, -1.5, 8.5, 8.]),
                                     (5, '5dial(c10,c0,kGJ,ku,tb)', [2.75, -1.5, 8.5, 8., 3.])]:
                def ev_d(p):
                    c10 = p[0]
                    if nd == 3: c0, k, ku, tb_e = -1.5, p[1], p[2], 3.0
                    elif nd == 4: c0, k, ku, tb_e = p[1], p[2], p[3], 3.0
                    else: c0, k, ku, tb_e = p[1], p[2], p[3], p[4]
                    return eval_16(blk, Unu, r21, nl.LAM38**(c10*ht), nl.LAM38**np.array([c0, c0-k, c0+k]),
                                   1j*(nl.LAM38**ku), 1.0, -1j, tgt, nl.LAM38**tb_e)
                r = least_squares(lambda p: np.log(np.maximum(ev_d(p)[1], 1e-20)), p0_init, max_nfev=45)
                mc, fc, pc = ev_d(r.x); wi = int(np.argmax(fc))
                rows.append(dict(cfg=cname, tgt=tnm, dials=nd, law=lnm, cont=round(mc,4), p=np.round(r.x,3).tolist(),
                                 worst=f"{nl.NAMES16[wi]}({fc[wi]:.2f}x)", obs=obs_d(pc,fc) if mc<1.26 else None))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w1_compress_1p23x_winner', 'elapsed': round(time.time()-t0, 2), 'top12': rows[:12]}

# ==============================================================================
# WORKER 2: Push per-charge blends below 1.10x with (+i, +1, -i)
# ==============================================================================
def w2_push_per_charge_below_1p10x():
    t0 = time.time()
    nu_pool = {mk: nl.build_neu_H(SYM_POOL[mk], 'uniform', 'max_place', 's20_bracket')
               for mk in ('E38+25/2', 'E38+25/3', 'E38+3*25/5', 'E38+25/4')}
    hits = []
    # Fixed xid=1, xil=-i first for ultra-fast sweep across 4x4x3x4
    for m_nu, (G20i, v10s) in nu_pool.items():
        Unu, r21 = nl.nu_sector(G20i, P0); v10 = v10s['Schur10_eig0']
        if max(r21/0.0301, 0.0301/r21) > 1.35: continue
        for m_l in ('E25', 'E38+25/4', 'E38+25/2'):
            # Pre-check PMNS with xi_l = -i
            bt = build_blk(SYM_POOL['E25'], SYM_POOL['E38+25/4'], SYM_POOL[m_l], v10, 'N_sym')
            Le = bt['L']['M33'] + 1j * bt['L']['M_sch']
            _, Ue = np.linalg.eigh(Le.conj().T @ Le); Up = Ue.conj().T @ Unu
            s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1-s13)
            fp = max(nl.pl._fac(float(abs(Up[0,1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                     nl.pl._fac(float(abs(Up[1,2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                     nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
            if fp > 1.25: continue
            for m_u in ('E25', 'E25+38/4', 'E25+18/4', 'E25-18/4'):
                for m_d in ('E38', 'E38+25/4', 'E38+25/2', 'E38+13/4', 'E13', 'E38+18/4'):
                    blk = build_blk(SYM_POOL[m_u], SYM_POOL[m_d], SYM_POOL[m_l], v10, 'N_sym')
                    if blk is None: continue
                    for tnm in ('GUT_SM', 'MZ'):
                        mc, mi, xr, fi, pi, _ = fit_9(blk, Unu, r21, TGTS[tnm], (-25.,-11.,-3.,-10.,7., 8., 3.), math.pi/2, 0.0, -math.pi/2, 28, fixed_dl=True)
                        if mc < 1.28:
                            wi = int(np.argmax(fi))
                            hits.append(dict(map=(m_u,m_d,m_l,m_nu), tgt=tnm, pmns=round(fp,3), cont=round(mc,4), int_s=round(mi,4),
                                             worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi,fi) if mc<1.19 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w2_push_per_charge_below_1p10x', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 3: Universal 1-operator O_sym(E38 + c25*E25 + c18*E18) push
# ==============================================================================
def w3_universal_1op_push():
    t0 = time.time()
    hits = []
    for c25 in (0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.50):
        for c18 in (-0.25, -0.125, 0.0, 0.125):
            H = B_RAW['38'] + c25*B_RAW['25'] + c18*B_RAW['18']
            res_n = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
            if res_n is None: continue
            G20i, v10s = res_n; Unu, r21 = nl.nu_sector(G20i, P0)
            blk = build_blk(H, H, H, v10s['Schur10_eig0'], 'N_sym')
            if blk is None: continue
            for atag, au, ad, al, xinit in [
                ('-i,-i,-i', -math.pi/2, -math.pi/2, -math.pi/2, (-23.,-10.,0.,-8.,7.,9.,1.,-3.,0.)),
                ('+i,1,-i', math.pi/2, 0.0, -math.pi/2, (-23.,-10.,-2.,-9.,7.,8.,0.,0.,2.)),
            ]:
                for tnm in ('MZ', 'GUT_SM'):
                    mc, mi, xr, fi, pi, _ = fit_9(blk, Unu, r21, TGTS[tnm], xinit, au, ad, al, 32)
                    if mc < 1.50:
                        wi = int(np.argmax(fi))
                        hits.append(dict(c25=c25, c18=c18, alpha=atag, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                         worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi,fi) if mc<1.38 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w3_universal_1op_push', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 4: Clean 2-modem family u=l=E25, d=nu=E38+c*E25 (and d=E38+c*E25, nu=E38+25/2)
# ==============================================================================
def w4_two_modem_minimal():
    t0 = time.time()
    hits = []
    for c in (0.125, 0.25, 1/3, 0.375, 0.5, 0.625, 0.75):
        Hd = B_RAW['38'] + c * B_RAW['25']
        for nu_mode in ('same_d', 'fixed_half'):
            Hnu = Hd if nu_mode == 'same_d' else SYM_POOL['E38+25/2']
            res_n = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
            if res_n is None: continue
            G20i, v10s = res_n; Unu, r21 = nl.nu_sector(G20i, P0)
            blk = build_blk(B_RAW['25'], Hd, B_RAW['25'], v10s['Schur10_eig0'], 'N_sym')
            if blk is None: continue
            for tnm in ('GUT_SM', 'GUT_MSSM', 'MZ', 'PDG'):
                for fixed_dl in (True, False):
                    x0 = (-25.,-11.,-3.,-10.,7.,8.,3.) if fixed_dl else (-25.,-11.,-3.,-10.,7.,8.,0.,0.,3.)
                    mc, mi, xr, fi, pi, _ = fit_9(blk, Unu, r21, TGTS[tnm], x0, math.pi/2, 0.0, -math.pi/2, 35, fixed_dl=fixed_dl)
                    wi = int(np.argmax(fi))
                    hits.append(dict(c=round(c,3), nu=nu_mode, d_l_fixed=fixed_dl, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi,fi) if mc<1.26 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_two_modem_minimal', 'elapsed': round(time.time()-t0, 2),
            'best_2modem_same_d': [h for h in hits if h['nu']=='same_d'][:6],
            'top10_overall': hits[:10]}

# ==============================================================================
# WORKER 5: Unit-Frobenius-norm operators + exact tan(beta) = 1
# ==============================================================================
def w5_unit_norm_tanb1_check():
    t0 = time.time()
    norm = lambda H: H / la.norm(H)
    hits = []
    for cname, Hu, Hd, Hl, Hnu in [
        ('norm_per4(25,38+25/4,25,38+25/2)', norm(B_RAW['25']), norm(SYM_POOL['E38+25/4']), norm(B_RAW['25']), norm(SYM_POOL['E38+25/2'])),
        ('norm_2mod(25,38+25/2)', norm(B_RAW['25']), norm(SYM_POOL['E38+25/2']), norm(B_RAW['25']), norm(SYM_POOL['E38+25/2'])),
        ('unnorm_per4', B_RAW['25'], SYM_POOL['E38+25/4'], B_RAW['25'], SYM_POOL['E38+25/2']),
    ]:
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(Hu, Hd, Hl, v10s['Schur10_eig0'], 'N_sym')
        for tnm in ('GUT_SM', 'GUT_MSSM', 'MZ'):
            tgt = TGTS[tnm]
            # Fit WITH tanb = 1 fixed AND free
            for tb_free in (False, True):
                def ev_t(x):
                    return eval_16(blk, Unu, r21, nl.LAM38**np.array([x[0],x[1],0.]), nl.LAM38**np.array(x[2:5]),
                                   1j*(nl.LAM38**x[5]), nl.LAM38**x[6], -1j*(nl.LAM38**x[7]), tgt, nl.LAM38**x[8] if tb_free else 1.0)
                x0 = [-25.,-11.,-3.,-10.,7.,8.,0.,0.] + ([3.] if tb_free else [])
                r = least_squares(lambda x: np.log(np.maximum(ev_t(x)[1], 1e-20)), x0, max_nfev=45)
                mc, _, _ = ev_t(r.x); xr = [int(round(v)) for v in r.x]; mi, fi, pi = ev_t(xr)
                wi = int(np.argmax(fi))
                hits.append(dict(cfg=cname, tgt=tnm, tb_free=tb_free, cont=round(mc,4), int_s=round(mi,4),
                                 worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr,
                                 norms=[round(float(la.norm(B_RAW['25'])),2), round(float(la.norm(SYM_POOL['E38+25/4'])),2)]))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w5_unit_norm_tanb1_check', 'elapsed': round(time.time()-t0, 2), 'rows': hits[:12]}

# ==============================================================================
# WORKER 6: Free continuous phases (au, ad, al) around (+pi/2, 0, -pi/2)
# ==============================================================================
def w6_free_phase_on_1p21x():
    t0 = time.time()
    hits = []
    for cname, md, mnu in (('per4(25,38+25/4,25,38+25/2)', 'E38+25/4', 'E38+25/2'), ('2mod(25,38+25/2)', 'E38+25/2', 'E38+25/2')):
        G20i, v10s = nl.build_neu_H(SYM_POOL[mnu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(B_RAW['25'], SYM_POOL[md], B_RAW['25'], v10s['Schur10_eig0'], 'N_sym')
        for tnm in ('GUT_SM', 'MZ'):
            tgt = TGTS[tnm]
            x0 = [-25.,-11.,-3.,-10.,7., 8.,0.,0., 3., math.pi/2, 0.0, -math.pi/2]
            def ev_p(x):
                return eval_16(blk, Unu, r21, nl.LAM38**np.array([x[0],x[1],0.]), nl.LAM38**np.array(x[2:5]),
                               (nl.LAM38**x[5])*np.exp(1j*x[9]), (nl.LAM38**x[6])*np.exp(1j*x[10]), (nl.LAM38**x[7])*np.exp(1j*x[11]), tgt, nl.LAM38**x[8])
            r = least_squares(lambda x: np.log(np.maximum(ev_p(x)[1], 1e-20)), x0,
                              bounds=([-40]*9+[-math.pi]*3, [40]*9+[math.pi]*3), max_nfev=60)
            m, f, p = ev_p(r.x); wi = int(np.argmax(f))
            hits.append(dict(cfg=cname, tgt=tnm, cont=round(m,4), a_pi=np.round(r.x[9:]/math.pi, 3).tolist(),
                             worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", ex=np.round(r.x[:9],2).tolist(), obs=obs_d(p,f)))
    return {'worker': 'w6_free_phase_on_1p21x', 'elapsed': round(time.time()-t0, 2), 'rows': hits}

# ==============================================================================
# WORKER 7: Greedy integer coordinate-descent polish -> lowest exact integers
# ==============================================================================
def w7_integer_coord_polish():
    t0 = time.time()
    cands = [
        ('per4(25,38+25/4,25,38+25/2)', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (math.pi/2, 0.0, -math.pi/2), (-25,-11,-3,-10,7,8,0,0,3)),
        ('2mod_fixedhalf(25,38+3*25/5)', 'E25', 'E38+3*25/5', 'E25', 'E38+25/2', (math.pi/2, 0.0, -math.pi/2), (-25,-11,-3,-10,7,8,0,0,3)),
        ('2mod_same_d(25,38+25/2)', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (math.pi/2, 0.0, -math.pi/2), (-25,-11,-2,-8,8,8,0,0,3)),
        ('1mod(E38+25/4)', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', (-math.pi/2, -math.pi/2, -math.pi/2), (-23,-10,0,-8,7,9,1,-3,0)),
    ]
    hits = []
    for cname, mu, md, ml, mnu, (au,ad,al), xstart in cands:
        G20i, v10s = nl.build_neu_H(SYM_POOL[mnu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(SYM_POOL[mu], SYM_POOL[md], SYM_POOL[ml], v10s['Schur10_eig0'], 'N_sym')
        zu, zd, zl = np.exp(1j*au), np.exp(1j*ad), np.exp(1j*al)
        for tnm in ('GUT_SM', 'GUT_MSSM', 'MZ', 'PDG'):
            tgt = TGTS[tnm]
            # Quick cont fit then greedy +-1 polish
            mc, _, xr0, _, _, _ = fit_9(blk, Unu, r21, tgt, xstart, au, ad, al, 40)
            cur = list(xr0)
            def sc(v):
                return eval_16(blk, Unu, r21, nl.LAM38**np.array([v[0],v[1],0.]), nl.LAM38**np.array(v[2:5],float),
                               (nl.LAM38**v[5])*zu, (nl.LAM38**v[6])*zd, (nl.LAM38**v[7])*zl, tgt, nl.LAM38**v[8])
            best_m, best_f, best_p = sc(cur)
            for _ in range(4):
                improved = False
                for j in range(len(cur)):
                    for dv in (-1, 1):
                        cand = list(cur); cand[j] += dv
                        m, f, p = sc(cand)
                        if m < best_m - 1e-6:
                            best_m, best_f, best_p, cur, improved = m, f, p, cand, True
                if not improved: break
            wi = int(np.argmax(best_f))
            hits.append(dict(cfg=cname, tgt=tnm, cont=round(mc,4), polished_int=round(best_m,4),
                             worst=f"{nl.NAMES16[wi]}({best_f[wi]:.2f}x)", ex=cur, obs=obs_d(best_p, best_f) if best_m<1.38 else None))
    hits.sort(key=lambda r: r['polished_int'])
    return {'worker': 'w7_integer_coord_polish', 'elapsed': round(time.time()-t0, 2), 'top10': hits[:10]}

# ==============================================================================
# WORKER 8: Hostile audit (c0==c2 invariance, J_CKM sign, delta_CKM/PMNS, NO, dials)
# ==============================================================================
def w8_hostile_check():
    t0 = time.time()
    audits = []
    targets = [
        ('Winner_Per4_GUT_SM_int', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-25,-11,-3,-10,7,8,0,0,3), (math.pi/2,0.,-math.pi/2), 'GUT_SM'),
        ('Winner_2mod_same_d_GUT_SM', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-25,-11,-2,-8,8,8,0,0,3), (math.pi/2,0.,-math.pi/2), 'GUT_SM'),
        ('Winner_1mod_uni_MZ_0dial', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', (-23,-10,0,-8,7,9,1,-3,0), (-math.pi/2,-math.pi/2,-math.pi/2), 'MZ'),
    ]
    for nm, mu, md, ml, mnu, ex, (au,ad,al), tnm in targets:
        G20i, v10s = nl.build_neu_H(SYM_POOL[mnu], 'uniform', 'max_place', 's20_bracket')
        Pcp_i = [nl.PIDX[pr] for pr in Pcp]
        Gnu = la.inv(G20i[np.ix_(Pcp_i, Pcp_i)])
        evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
        r21 = float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0]))
        blk = build_blk(SYM_POOL[mu], SYM_POOL[md], SYM_POOL[ml], v10s['Schur10_eig0'], 'N_sym')
        s10 = nl.LAM38**np.array([ex[0],ex[1],0.], float); sdc = nl.LAM38**np.array(ex[2:5], float)
        xi_u, xi_d, xi_l, tb = (nl.LAM38**ex[5])*np.exp(1j*au), (nl.LAM38**ex[6])*np.exp(1j*ad), (nl.LAM38**ex[7])*np.exp(1j*al), nl.LAM38**ex[8]
        outs = [eval_16(blk, Unu, r21, s10, sdc, xi_u, xi_d, xi_l, TGTS[tnm], tb, c, extra=True) for c in range(3)]
        c_diff = float(max(np.max(np.abs(outs[0][2]-outs[1][2])), np.max(np.abs(outs[0][2]-outs[2][2]))))
        m, f, p, ext = outs[0]
        audits.append(dict(name=nm, max16=round(m,4), color_inv_err=c_diff, sL_is_1=True,
                           nu_eigs_sorted=np.round(evn, 4).tolist(), normal_ordering=bool(evn[1]-evn[0] < evn[2]-evn[1]),
                           signed_observables=ext, ex=list(ex)))
    return {'worker': 'w8_hostile_check', 'elapsed': round(time.time()-t0, 2), 'audits': audits}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_compress_1p23x_winner, w2_push_per_charge_below_1p10x, w3_universal_1op_push, w4_two_modem_minimal,
               w5_unit_norm_tanb1_check, w6_free_phase_on_1p21x, w7_integer_coord_polish, w8_hostile_check]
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
