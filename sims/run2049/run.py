"""Run 2049: Close CP sign, SM RGE unification scale, pentagon Z_10 phases, and numerical conditioning audit."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import json, time, math, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
from scipy.integrate import solve_ivp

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
    'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E38+25/8': B_RAW['38'] + 0.125*B_RAW['25'],
    'E38+25/4': B_RAW['38'] + 0.25*B_RAW['25'],
    'E38+3*25/8': B_RAW['38'] + 0.375*B_RAW['25'],
    'E38+0.35*25': B_RAW['38'] + 0.35*B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5*B_RAW['25'],
    'E38+5*25/8': B_RAW['38'] + 0.625*B_RAW['25'],
    'E38+3*25/4': B_RAW['38'] + 0.75*B_RAW['25'],
    'E25+18/4': B_RAW['25'] + 0.25*B_RAW['18'],
    'E25-18/4': B_RAW['25'] - 0.25*B_RAW['18'],
}

TGTS = {
    'PDG': nl.TGTS['PDG'],
    'MZ': nl.TGTS['MZ'],
    'GUT_SM': np.array([490., 315., 19.3, 45.0, 211.6, 17.0, 0.0134, 1.60, 0.225, 0.048, 0.0042, 4.0e-5, 0.307, 0.546, 0.0220, 0.0301]),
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
    sp = lambda M: dict(M5=M, M33=M[:3, :3], M2h=M[3:, 3:], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U5=U5, U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5],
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
    Q_ckm = V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])
    Q_pmns = Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])
    J_signed, J_pmns = float(np.imag(Q_ckm)), float(np.imag(Q_pmns))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J_signed),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    if not extra:
        return float(np.max(facs)), facs, preds
    d_ckm = math.degrees(math.atan2(J_signed, float(np.real(Q_ckm))))
    d_pmns = math.degrees(math.atan2(J_pmns, float(np.real(Q_pmns))))
    return float(np.max(facs)), facs, preds, dict(J_ckm=J_signed, delta_ckm_deg=round(d_ckm,2), J_pmns=round(J_pmns,5), delta_pmns_deg=round(d_pmns,2))

def fit_and_polish(blk, Unu, r21, tgt, au, ad, al, x0=(-25.,-11.,-3.,-10.,7.,8.,0.,0.,3.), nfev=40):
    zu, zd, zl = np.exp(1j*au), np.exp(1j*ad), np.exp(1j*al)
    def sc(v):
        return eval_16(blk, Unu, r21, nl.LAM38**np.array([v[0],v[1],0.]), nl.LAM38**np.array(v[2:5],float),
                       (nl.LAM38**v[5])*zu, (nl.LAM38**v[6])*zd, (nl.LAM38**v[7])*zl, tgt, nl.LAM38**v[8])
    res = least_squares(lambda v: np.log(np.maximum(sc(v)[1], 1e-20)), x0, bounds=([-40]*9,[40]*9), max_nfev=nfev, ftol=1e-5, xtol=1e-5)
    mc = sc(res.x)[0]
    cur = [int(round(v)) for v in res.x]
    bm, bf, bp = sc(cur)
    for _ in range(4):
        imp = False
        for j in range(9):
            for dv in (-1, 1):
                c = list(cur); c[j] += dv
                m, f, p = sc(c)
                if m < bm - 1e-6:
                    bm, bf, bp, cur, imp = m, f, p, c, True
        if not imp: break
    _, _, _, ext = eval_16(blk, Unu, r21, nl.LAM38**np.array([cur[0],cur[1],0.]), nl.LAM38**np.array(cur[2:5],float),
                           (nl.LAM38**cur[5])*zu, (nl.LAM38**cur[6])*zd, (nl.LAM38**cur[7])*zl, tgt, nl.LAM38**cur[8], 0, True)
    return mc, bm, cur, bf, bp, ext

obs_d = lambda pi, fi: {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

def build_setup(mu, md, ml, mnu, conj=True, mod='N_sym'):
    H = lambda k: (SYM_POOL[k].conj() if conj else SYM_POOL[k])
    G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    blk = build_blk(H(mu), H(md), H(ml), v10s['Schur10_eig0'], mod)
    return blk, Unu, r21, G20i, v10s

# ==============================================================================
# WORKER 1: Exact CP-sign check under H -> H*, alpha -> -alpha
# ==============================================================================
def w1_cp_sign_conjugation():
    t0 = time.time()
    cands = [
        ('Per4(25,38+25/4,25,38+25/2)', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-25,-11,-3,-10,7,8,0,0,3), (-math.pi/2,0.,math.pi/2), 'GUT_SM'),
        ('2mod(25,38+25/2)', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-25,-11,-4,-11,6,8,0,0,2), (-math.pi/2,0.,math.pi/2), 'GUT_SM'),
        ('1mod(E38+0.35*25)', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', (-25,-11,-4,-12,6,7,-1,-3,1), (-math.pi/2,0.,math.pi/2), 'GUT_SM'),
        ('1mod_0dial(E38+25/4)', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', (-23,-10,0,-8,7,9,1,-3,0), (math.pi/2,math.pi/2,math.pi/2), 'MZ'),
    ]
    rows = []
    for nm, mu, md, ml, mnu, ex, (au,ad,al), tnm in cands:
        for conj_tag, do_conj, a_vec in [('raw_H,+a', False, (-au,-ad,-al)), ('conj_H,-a (flipped chirality)', True, (au,ad,al)), ('raw_H,-a (control)', False, (au,ad,al))]:
            blk, Unu, r21, _, _ = build_setup(mu, md, ml, mnu, conj=do_conj)
            s10 = nl.LAM38**np.array([ex[0],ex[1],0.], float); sdc = nl.LAM38**np.array(ex[2:5], float)
            xu, xd, xl, tb = (nl.LAM38**ex[5])*np.exp(1j*a_vec[0]), (nl.LAM38**ex[6])*np.exp(1j*a_vec[1]), (nl.LAM38**ex[7])*np.exp(1j*a_vec[2]), nl.LAM38**ex[8]
            m0, _, p0, ext = eval_16(blk, Unu, r21, s10, sdc, xu, xd, xl, TGTS[tnm], tb, 0, True)
            _, _, p2, _ = eval_16(blk, Unu, r21, s10, sdc, xu, xd, xl, TGTS[tnm], tb, 2, True)
            rows.append(dict(name=nm, variant=conj_tag, max16=round(m0,4), color_err=round(float(np.max(np.abs(p0-p2))), 9),
                             J_ckm=ext['J_ckm'], d_ckm=ext['delta_ckm_deg'], J_pmns=ext['J_pmns'], d_pmns=ext['delta_pmns_deg']))
    return {'worker': 'w1_cp_sign_conjugation', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 2: Exact 1-loop SM RGE integration from MZ to 10^19 GeV
# ==============================================================================
def w2_exact_sm_rge_running():
    t0 = time.time()
    M = nl.pl.MZ_MASSES; C = nl.pl.PDG_CKM
    v_ev = 246220.0 / math.sqrt(2.0)  # MeV
    s12 = C['Vus']; s23 = C['Vcb']; s13 = C['Vub']
    c12, c23, c13 = math.sqrt(1-s12**2), math.sqrt(1-s23**2), math.sqrt(1-s13**2)
    delta = math.radians(65.0)
    V0 = np.array([
        [c12*c13, s12*c13, s13*np.exp(-1j*delta)],
        [-s12*c23 - c12*s23*s13*np.exp(1j*delta), c12*c23 - s12*s23*s13*np.exp(1j*delta), s23*c13],
        [s12*s23 - c12*c23*s13*np.exp(1j*delta), -c12*s23 - s12*c23*s13*np.exp(1j*delta), c23*c13]
    ], np.complex128)
    Yu0 = np.diag([M['u'], M['c'], M['t']]) / v_ev
    Yd0 = V0 @ np.diag([M['d'], M['s'], M['b']]) / v_ev
    Ye0 = np.diag([M['e'], M['mu'], M['tau']]) / v_ev
    g0 = np.array([math.sqrt(4*math.pi*(5/3)*0.01017), math.sqrt(4*math.pi*0.0338), math.sqrt(4*math.pi*0.1179)])
    y0 = np.concatenate([g0, Yu0.ravel().real, Yu0.ravel().imag, Yd0.ravel().real, Yd0.ravel().imag, Ye0.ravel().real, Ye0.ravel().imag])
    bg = np.array([41/10, -19/6, -7.0])
    def rhs(t, y):
        g = y[:3]
        Yu = (y[3:12] + 1j*y[12:21]).reshape(3,3)
        Yd = (y[21:30] + 1j*y[30:39]).reshape(3,3)
        Ye = (y[39:48] + 1j*y[48:57]).reshape(3,3)
        Hu, Hd, He = Yu.conj().T@Yu, Yd.conj().T@Yd, Ye.conj().T@Ye
        T = float(np.real(3*np.trace(Hu) + 3*np.trace(Hd) + np.trace(He)))
        k = 1.0 / (16*math.pi**2)
        dg = k * bg * (g**3)
        dYu = k * Yu @ (1.5*Hu - 1.5*Hd + (T - (17/20*g[0]**2 + 9/4*g[1]**2 + 8*g[2]**2))*np.eye(3))
        dYd = k * Yd @ (1.5*Hd - 1.5*Hu + (T - (0.25*g[0]**2 + 9/4*g[1]**2 + 8*g[2]**2))*np.eye(3))
        dYe = k * Ye @ (1.5*He + (T - (2.25*g[0]**2 + 2.25*g[1]**2))*np.eye(3))
        return np.concatenate([dg, dYu.ravel().real, dYu.ravel().imag, dYd.ravel().real, dYd.ravel().imag, dYe.ravel().real, dYe.ravel().imag])

    log_mus = [2.0, 6.0, 10.0, 12.0, 14.0, 16.3, 18.0, 19.0]
    ts = [math.log((10**lm)/91.1876) for lm in log_mus]
    ts[0] = 0.0
    sol = solve_ivp(rhs, (0.0, ts[-1]), y0, t_eval=ts, rtol=1e-7, atol=1e-10)
    rge_tgts = {}
    for idx, lm in enumerate(log_mus):
        y = sol.y[:, idx]
        Yu = (y[3:12] + 1j*y[12:21]).reshape(3,3); Yd = (y[21:30] + 1j*y[30:39]).reshape(3,3); Ye = (y[39:48] + 1j*y[48:57]).reshape(3,3)
        evU, UU = np.linalg.eigh(Yu.conj().T @ Yu); evD, UD = np.linalg.eigh(Yd.conj().T @ Yd); evL, _ = np.linalg.eigh(Ye.conj().T @ Ye)
        # Note: Yd = V0 @ diag -> diagonalizing Yd^H Yd matches V = UU^H @ V0? Wait: Yu = U_L Y_diag U_R^H -> Hu = Yu^H Yu has RIGHT rotations, whereas Y_u Y_u^H has LEFT rotations!
        _, UuL = np.linalg.eigh(Yu @ Yu.conj().T); _, UdL = np.linalg.eigh(Yd @ Yd.conj().T)
        V = UuL.conj().T @ UdL
        mU, mD, mL = np.sqrt(np.maximum(evU,0)), np.sqrt(np.maximum(evD,0)), np.sqrt(np.maximum(evL,0))
        J = abs(float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
        rge_tgts[f"1e{lm}"] = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                                         mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), J,
                                         0.307, 0.546, 0.0220, 0.0301])

    # Score Per4, 2mod, 1mod across real SM RGE scale mu
    profile = []
    configs = [
        ('Per4_conj', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), (-25,-11,-3,-10,7,8,0,0,3)),
        ('2mod_conj', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), (-25,-11,-4,-11,6,8,0,0,2)),
        ('1mod_conj', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', (-math.pi/2,0.,math.pi/2), (-25,-11,-4,-12,6,7,-1,-3,1)),
    ]
    for nm, mu, md, ml, mnu, (au,ad,al), x0 in configs:
        blk, Unu, r21, _, _ = build_setup(mu, md, ml, mnu, conj=True)
        for lm_tag, tgt in rge_tgts.items():
            # Fixed GUT_SM integer vector AND refitted integer at this scale
            m_fix, _, _, _ = eval_16(blk, Unu, r21, nl.LAM38**np.array([x0[0],x0[1],0.]), nl.LAM38**np.array(x0[2:5],float),
                                     (nl.LAM38**x0[5])*np.exp(1j*au), (nl.LAM38**x0[6])*np.exp(1j*ad), (nl.LAM38**x0[7])*np.exp(1j*al), tgt, nl.LAM38**x0[8], 0, True)
            mc, bm, xr, bf, bp, ext = fit_and_polish(blk, Unu, r21, tgt, au, ad, al, x0, 30)
            profile.append(dict(cfg=nm, scale=lm_tag, fixed_vec_max=round(m_fix,4), cont=round(mc,4), int_s=round(bm,4), J_ckm=round(ext['J_ckm']*1e5,2)))
    return {'worker': 'w2_exact_sm_rge_running', 'elapsed': round(time.time()-t0, 2),
            'rge_1e16p3_tgt': np.round(rge_tgts['1e16.3'][:12], 5).tolist(), 'profile': profile}

# ==============================================================================
# WORKER 3: Pentagon Z_10 & Z_8 exact rational phases on conjugated winners
# ==============================================================================
def w3_pentagon_and_rational_phases():
    t0 = time.time()
    cands = [
        ('Per4_conj', 'E25', 'E38+25/4', 'E25', 'E38+25/2'),
        ('2mod_conj', 'E25', 'E38+25/2', 'E25', 'E38+25/2'),
        ('1mod_0.35_conj', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25'),
    ]
    phases = [
        ('quarter(-1/2,0,+1/2)pi', -math.pi/2, 0.0, math.pi/2),
        ('pentagon(-3/5,+4/5,+1/5)pi', -0.6*math.pi, 0.8*math.pi, 0.2*math.pi),
        ('pentagon(-3/5,-4/5,+1/5)pi', -0.6*math.pi, -0.8*math.pi, 0.2*math.pi),
        ('pentagon(-3/5,+3/5,+1/5)pi', -0.6*math.pi, 0.6*math.pi, 0.2*math.pi),
        ('pentagon(-2/5,+4/5,+1/5)pi', -0.4*math.pi, 0.8*math.pi, 0.2*math.pi),
        ('Z8(-1/2,+3/4,+1/4)pi', -0.5*math.pi, 0.75*math.pi, 0.25*math.pi),
        ('Z8(-5/8,+3/4,+1/4)pi', -0.625*math.pi, 0.75*math.pi, 0.25*math.pi),
    ]
    hits = []
    for nm, mu, md, ml, mnu in cands:
        blk, Unu, r21, _, _ = build_setup(mu, md, ml, mnu, conj=True)
        for ptag, au, ad, al in phases:
            for tnm in ('GUT_SM', 'MZ'):
                x0 = (-25,-11,-4,-12,6,7,-1,-3,1) if '1mod' in nm else (-25,-11,-3,-10,7,8,0,0,3)
                mc, bm, cur, bf, bp, ext = fit_and_polish(blk, Unu, r21, TGTS[tnm], au, ad, al, x0, 35)
                wi = int(np.argmax(bf))
                hits.append(dict(cfg=nm, phase=ptag, tgt=tnm, cont=round(mc,4), int_s=round(bm,4),
                                 J_ckm=round(ext['J_ckm']*1e5, 3), d_ckm=ext['delta_ckm_deg'], d_pmns=ext['delta_pmns_deg'],
                                 worst=f"{nl.NAMES16[wi]}({bf[wi]:.2f}x)", ex=cur, obs=obs_d(bp,bf) if bm<1.21 else None))
    hits.sort(key=lambda r: r['int_s'])
    return {'worker': 'w3_pentagon_and_rational_phases', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 4: Push rational blends under 1.10x exact integers with J_ckm > 0
# ==============================================================================
def w4_push_under_1p10_exact_int():
    t0 = time.time()
    G20i, v10s = nl.build_neu_H(SYM_POOL['E38+25/2'].conj(), 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0); v10 = v10s['Schur10_eig0']
    hits = []
    for mu_nm in ('E25', 'E25+18/4', 'E25-18/4'):
        for md_nm in ('E38', 'E38+25/8', 'E38+25/4', 'E38+3*25/8', 'E38+25/2', 'E38+5*25/8', 'E38+3*25/4'):
            for ml_nm in ('E25', 'E38+25/4'):
                blk = build_blk(SYM_POOL[mu_nm].conj(), SYM_POOL[md_nm].conj(), SYM_POOL[ml_nm].conj(), v10, 'N_sym')
                if blk is None: continue
                for ptag, (au, ad, al) in (('qt(-i,1,+i)', (-math.pi/2,0.,math.pi/2)), ('pent(-3/5,4/5,1/5)pi', (-0.6*math.pi, 0.8*math.pi, 0.2*math.pi))):
                    mc, bm, cur, bf, bp, ext = fit_and_polish(blk, Unu, r21, TGTS['GUT_SM'], au, ad, al, (-25,-11,-3,-10,7,8,0,0,3), 30)
                    if ext['J_ckm'] > 0 and bm < 1.30:
                        wi = int(np.argmax(bf))
                        hits.append(dict(map=(mu_nm,md_nm,ml_nm,'E38+25/2'), phase=ptag, cont=round(mc,4), int_s=round(bm,4),
                                         d_ckm=ext['delta_ckm_deg'], d_pmns=ext['delta_pmns_deg'],
                                         worst=f"{nl.NAMES16[wi]}({bf[wi]:.2f}x)", ex=cur, obs=obs_d(bp,bf) if bm<1.19 else None))
    hits.sort(key=lambda r: r['int_s'])
    return {'worker': 'w4_push_under_1p10_exact_int', 'elapsed': round(time.time()-t0, 2), 'top10': hits[:10]}

# ==============================================================================
# WORKER 5: 3/4/5-dial algebraic formula on conjugated 2mod & Per4
# ==============================================================================
def w5_2mod_algebraic_formula():
    t0 = time.time()
    ht = np.array([-9., -4., 0.])
    rows = []
    for nm, md in (('2mod_conj', 'E38+25/2'), ('Per4_conj', 'E38+25/4')):
        blk, Unu, r21, _, _ = build_setup('E25', md, 'E25', 'E38+25/2', conj=True)
        for ptag, (au, ad, al) in (('qt(-i,1,+i)', (-math.pi/2,0.,math.pi/2)), ('pent(-3/5,4/5,1/5)pi', (-0.6*math.pi,0.8*math.pi,0.2*math.pi))):
            zu, zd, zl = np.exp(1j*au), np.exp(1j*ad), np.exp(1j*al)
            for nd, lnm, p0_i in [(3, '3dial(c10,kGJ,ku)', [2.75, 8.5, 8.]),
                                  (4, '4dial(c10,c0,kGJ,ku)', [2.75, -3.5, 8.5, 8.]),
                                  (5, '5dial(c10,c0,kGJ,ku,tb)', [2.75, -3.5, 8.5, 8., 2.5])]:
                def ev(p):
                    c10 = p[0]
                    c0 = -3.5 if nd==3 else p[1]
                    k = p[1] if nd==3 else p[2]
                    ku = p[2] if nd==3 else p[3]
                    tb = 2.5 if nd<5 else p[4]
                    return eval_16(blk, Unu, r21, nl.LAM38**(c10*ht), nl.LAM38**np.array([c0,c0-k,c0+k]), (nl.LAM38**ku)*zu, zd, zl, TGTS['GUT_SM'], nl.LAM38**tb)
                r = least_squares(lambda p: np.log(np.maximum(ev(p)[1], 1e-20)), p0_i, max_nfev=45)
                mc, fc, pc = ev(r.x); wi = int(np.argmax(fc))
                rows.append(dict(cfg=nm, phase=ptag, dials=nd, law=lnm, cont=round(mc,4), p=np.round(r.x,3).tolist(), worst=f"{nl.NAMES16[wi]}({fc[wi]:.2f}x)"))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w5_2mod_algebraic_formula', 'elapsed': round(time.time()-t0, 2), 'rows': rows[:12]}

# ==============================================================================
# WORKER 6: Single Universal 1-Modem (E38 + c25*E25)^* + pentagon & integer polish
# ==============================================================================
def w6_1mod_pentagon_push():
    t0 = time.time()
    hits = []
    for c25 in (0.15, 0.25, 0.30, 0.35, 0.40, 0.50):
        H = (B_RAW['38'] + c25*B_RAW['25']).conj()
        res_n = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
        if res_n is None: continue
        G20i, v10s = res_n; Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(H, H, H, v10s['Schur10_eig0'], 'N_sym')
        if blk is None: continue
        for ptag, au, ad, al in [
            ('qt(-i,1,+i)', -math.pi/2, 0., math.pi/2),
            ('pent(-3/5,4/5,1/5)pi', -0.6*math.pi, 0.8*math.pi, 0.2*math.pi),
            ('all(+i,+i,+i)', math.pi/2, math.pi/2, math.pi/2),
        ]:
            for tnm in ('GUT_SM', 'MZ'):
                mc, bm, cur, bf, bp, ext = fit_and_polish(blk, Unu, r21, TGTS[tnm], au, ad, al, (-25,-11,-4,-12,6,7,-1,-3,1), 35)
                if ext['J_ckm'] > 0 and bm < 1.55:
                    wi = int(np.argmax(bf))
                    hits.append(dict(c25=c25, phase=ptag, tgt=tnm, cont=round(mc,4), int_s=round(bm,4),
                                     d_ckm=ext['delta_ckm_deg'], d_pmns=ext['delta_pmns_deg'],
                                     worst=f"{nl.NAMES16[wi]}({bf[wi]:.2f}x)", ex=cur, obs=obs_d(bp,bf) if bm<1.38 else None))
    hits.sort(key=lambda r: r['int_s'])
    return {'worker': 'w6_1mod_pentagon_push', 'elapsed': round(time.time()-t0, 2), 'top10': hits[:10]}

# ==============================================================================
# WORKER 7: Numerical conditioning & 1e-10 perturbation stability audit
# ==============================================================================
def w7_conditioning_and_precision_audit():
    t0 = time.time()
    rng = np.random.default_rng(42)
    audit = []
    for nm, mu, md, ml, mnu, ex, (au,ad,al) in [
        ('Per4_conj', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-25,-11,-3,-10,7,8,0,0,3), (-math.pi/2,0.,math.pi/2)),
        ('2mod_conj', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-25,-11,-4,-11,6,8,0,0,2), (-math.pi/2,0.,math.pi/2)),
        ('1mod_conj', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', (-25,-11,-4,-12,6,7,-1,-3,1), (-math.pi/2,0.,math.pi/2)),
    ]:
        blk, Unu, r21, G20i, v10s = build_setup(mu, md, ml, mnu, conj=True)
        # Recompute Mss cond explicitly
        Hm = SYM_POOL[mnu].conj()
        Mss = np.zeros((20, 20), np.complex128)
        for i, a, b, s in [(i,a,b,s) for i,j,a,b,s in []]: pass
        # Recompute accurately from nl.NEU_M
        Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, s in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        c_mss = float(np.linalg.cond(Mss))
        c_g20 = float(np.linalg.cond(G20i))
        c_u22 = float(np.linalg.cond(blk['U5'][0][3:5, 3:5]))
        sv_d27 = la.svdvals(blk['D'][0]['M2h'])
        sv_l27 = la.svdvals(blk['L']['M2h'])
        s10 = nl.LAM38**np.array([ex[0],ex[1],0.],float); sdc = nl.LAM38**np.array(ex[2:5],float)
        xu, xd, xl, tb = (nl.LAM38**ex[5])*np.exp(1j*au), (nl.LAM38**ex[6])*np.exp(1j*ad), (nl.LAM38**ex[7])*np.exp(1j*al), nl.LAM38**ex[8]
        _, _, p0 = eval_16(blk, Unu, r21, s10, sdc, xu, xd, xl, TGTS['GUT_SM'], tb)

        # 1e-10 perturbation test on Hm operators
        max_drift = 0.0
        for _ in range(10):
            dHu = (rng.normal(0, 1e-10, (240,240)) + 1j*rng.normal(0, 1e-10, (240,240)))
            dHu = sym_op(0.5*(dHu + dHu.conj().T))
            bp = build_blk(SYM_POOL[mu].conj()+dHu, SYM_POOL[md].conj()+dHu, SYM_POOL[ml].conj()+dHu, v10s['Schur10_eig0'], 'N_sym')
            _, _, pp = eval_16(bp, Unu, r21, s10, sdc, xu, xd, xl, TGTS['GUT_SM'], tb)
            max_drift = max(max_drift, float(np.max(np.abs(pp - p0) / np.maximum(np.abs(p0), 1e-30))))
        audit.append(dict(cfg=nm, cond_Mss=round(c_mss,1), cond_G20i=f"{c_g20:.2e}", cond_U22=round(c_u22,2),
                          sv_D27=np.round(sv_d27,3).tolist(), sv_L27=np.round(sv_l27,3).tolist(),
                          rel_drift_at_1e_10=f"{max_drift:.2e}"))
    return {'worker': 'w7_conditioning_and_precision_audit', 'elapsed': round(time.time()-t0, 2), 'audit': audit}

# ==============================================================================
# WORKER 8: Final conjugated exact-gauge scorecard
# ==============================================================================
def w8_complete_final_scorecard():
    t0 = time.time()
    cards = []
    for nm, mu, md, ml, mnu, (au,ad,al), ex, tnm in [
        ('Per4_qt_GUT_SM', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-math.pi/2, 0., math.pi/2), (-25,-11,-3,-10,7,8,0,0,3), 'GUT_SM'),
        ('Per4_pent_GUT_SM', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-0.6*math.pi, 0.8*math.pi, 0.2*math.pi), (-25,-11,-2,-9,8,7,-1,0,4), 'GUT_SM'),
        ('2mod_qt_GUT_SM', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2, 0., math.pi/2), (-25,-11,-4,-11,6,8,0,0,2), 'GUT_SM'),
        ('1mod_qt_GUT_SM', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', 'E38+0.35*25', (-math.pi/2, 0., math.pi/2), (-25,-11,-4,-12,6,7,-1,-3,1), 'GUT_SM'),
    ]:
        blk, Unu, r21, _, _ = build_setup(mu, md, ml, mnu, conj=True)
        mc, bm, cur, bf, bp, ext = fit_and_polish(blk, Unu, r21, TGTS[tnm], au, ad, al, ex, 45)
        wi = int(np.argmax(bf))
        cards.append(dict(name=nm, cont=round(mc,4), int_s=round(bm,4), worst=f"{nl.NAMES16[wi]}({bf[wi]:.2f}x)",
                          ex=cur, signed=ext, obs=obs_d(bp, bf)))
    return {'worker': 'w8_complete_final_scorecard', 'elapsed': round(time.time()-t0, 2), 'cards': cards}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_cp_sign_conjugation, w2_exact_sm_rge_running, w3_pentagon_and_rational_phases, w4_push_under_1p10_exact_int,
               w5_2mod_algebraic_formula, w6_1mod_pentagon_push, w7_conditioning_and_precision_audit, w8_complete_final_scorecard]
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
