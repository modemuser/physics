"""Run 2047: Algebraic law & compression behind the 8 integers of exact-gauge Winner A & Winner B."""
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
    'E13': sym_op(nl.H_BASE['13_J13']),
    'E18': sym_op(nl.H_BASE['18_J18']),
    'E25': sym_op(nl.H_BASE['25_J25']),
    'E38': sym_op(nl.H_BASE['K8inv']),
    'E38+25/4': sym_op(nl.H_BASE['K8inv'] + 0.25 * nl.H_BASE['25_J25']),
    'E38+25/2': sym_op(nl.H_BASE['K8inv'] + 0.5 * nl.H_BASE['25_J25']),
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
    ec5 = [nl.get_pl(nl.d8['EC'], Pc + list(P0)) for _ in (0,)][0]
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
    Lc = s10[:, None] * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])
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

def fit_vec(blk, Unu, r21, tgt, x0, au=-math.pi/2, ad=-math.pi/2, al=-math.pi/2, tanb_free=False, nfev=50, ftol=1e-5):
    zu, zd, zl = np.exp(1j * au), np.exp(1j * ad), np.exp(1j * al)
    def unpack(x):
        s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
        sdc = nl.LAM38 ** np.array(x[2:5], float)
        xi_u, xi_d, xi_l = (nl.LAM38**x[5])*zu, (nl.LAM38**x[6])*zd, (nl.LAM38**x[7])*zl
        tb = (nl.LAM38 ** x[8]) if tanb_free else 1.0
        return s10, sdc, xi_u, xi_d, xi_l, tb
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_16(blk, Unu, r21, *unpack(x)[:5], tgt, unpack(x)[5])[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=ftol, xtol=ftol)
    mc, fc, pc = eval_16(blk, Unu, r21, *unpack(res.x)[:5], tgt, unpack(res.x)[5])
    xr = [int(round(v)) for v in res.x]
    mi, fi, pi = eval_16(blk, Unu, r21, *unpack(xr)[:5], tgt, unpack(xr)[5])
    return mc, mi, xr, fi, pi, res.x

obs_d = lambda pi, fi: {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

def winnerA_setup():
    H = SYM_POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    blk = build_blk(H, H, H, v10s['Schur10_eig0'], 'N_sym')
    return blk, Unu, r21

# ==============================================================================
# WORKER 1: s_10(1,2,3) height & DIST laws on Winner A
# ==============================================================================
def w1_s10_formula_census():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    ht = np.array([-9., -4., 0.])
    dl = np.array([-5.634, -0.880, 0.0])  # -log_lam38(DIST[18,13,9])
    out = {}
    for tnm in ('MZ', 'GUT_SM', 'PDG'):
        tgt = TGTS[tnm]
        rows = []
        # Test fixed s10 laws with (sdc, xi) free (6 dials)
        for tag, ex10 in [('ht*2.5=[-22.5,-10,0]', 2.5*ht), ('ht*2.25=[-20.25,-9,0]', 2.25*ht),
                          ('ht*2.4=[-21.6,-9.6,0]', 2.4*ht), ('ht*2=[-18,-8,0]', 2.0*ht),
                          ('fixed[-23,-10,0]', np.array([-23.,-10.,0.]))]:
            s10 = nl.LAM38 ** ex10
            r = least_squares(lambda p: np.log(np.maximum(eval_16(blk, Unu, r21, s10, nl.LAM38**np.array(p[:3]),
                                                                  -1j*(nl.LAM38**p[3]), -1j*(nl.LAM38**p[4]), -1j*(nl.LAM38**p[5]), tgt)[1], 1e-20)),
                              [0., -8., 7., 9., 1., -3.], bounds=([-35]*6,[35]*6), max_nfev=45)
            m, f, _ = eval_16(blk, Unu, r21, s10, nl.LAM38**np.array(r.x[:3]), -1j*(nl.LAM38**r.x[3]), -1j*(nl.LAM38**r.x[4]), -1j*(nl.LAM38**r.x[5]), tgt)
            wi = int(np.argmax(f))
            rows.append(dict(law=tag, cont=round(m,4), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", rest=np.round(r.x,2).tolist()))
        # Free 1-dial c*ht and c*DIST
        for tag, base in (('c*ht(-9,-4,0)', ht), ('c*(-lnDIST)', dl)):
            r = least_squares(lambda p: np.log(np.maximum(eval_16(blk, Unu, r21, nl.LAM38**(p[0]*base), nl.LAM38**np.array(p[1:4]),
                                                                  -1j*(nl.LAM38**p[4]), -1j*(nl.LAM38**p[5]), -1j*(nl.LAM38**p[6]), tgt)[1], 1e-20)),
                              [2.5, 0., -8., 7., 9., 1., -3.], bounds=([-6]+[-35]*6,[6]+[35]*6), max_nfev=45)
            m, f, _ = eval_16(blk, Unu, r21, nl.LAM38**(r.x[0]*base), nl.LAM38**np.array(r.x[1:4]), -1j*(nl.LAM38**r.x[4]), -1j*(nl.LAM38**r.x[5]), -1j*(nl.LAM38**r.x[6]), tgt)
            wi = int(np.argmax(f))
            rows.append(dict(law=tag, c=round(float(r.x[0]),4), cont=round(m,4), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", rest=np.round(r.x[1:],2).tolist()))
        # Full 8-free
        mc, mi, xr, fi, _, xc = fit_vec(blk, Unu, r21, tgt, [-23.,-10., 0.,-8.,7., 9.,1.,-3.])
        rows.append(dict(law='full_8', cont=round(mc,4), int_s=round(mi,4), ratio_0_1=round(float(xc[0]/xc[1]),4), ex=np.round(xc,3).tolist()))
        out[tnm] = rows
    return {'worker': 'w1_s10_formula_census', 'elapsed': round(time.time()-t0, 2), 'by_scale': out}

# ==============================================================================
# WORKER 2: s_dc Georgi-Jarlskog [0, -k, +k] + factor-of-3 + DCc invariants
# ==============================================================================
def w2_sdc_georgi_jarlskog():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    # In Pcp=(12,13,23) order, [0,-8,7] ~ c0 + [0, -k, +k]
    d = nl.d8; dc3 = nl.get_pl(d['DCc'][0], Pcp)
    ht_dc = np.array([sum(r) for r in dc3], float); ht_dc -= ht_dc[0]
    u_dc = np.array([ORB_U_SYM[nl.INDEX[r]] for r in dc3], float); u_dc -= u_dc[0]
    out = {}
    ln3_in_l38 = math.log(3.0) / nl.LN38  # 3.908!
    for tnm in ('MZ', 'GUT_SM', 'PDG'):
        tgt = TGTS[tnm]
        rows = []
        # Antisymmetric GJ: s_dc = lam38^(c0 + [0, -k, +k])
        for tag, c0_fix, k_fix in [('GJ[0,-7,+7]', 0.0, 7.0), ('GJ[0,-8,+8]', 0.0, 8.0),
                                   ('GJ[-4,-12,+4]', -4.0, 8.0), ('GJ(k_only,c0=0)', 0.0, None),
                                   ('GJ(c0,k)', None, None), ('pow3(1/3,3,1)*c0', None, 'pow3')]:
            def unpack_p(p):
                if k_fix == 'pow3':
                    sdc = (nl.LAM38 ** p[2]) * np.array([1.0, 1/3.0, 3.0])**p[3]
                    idx = 4
                elif c0_fix is not None and k_fix is not None:
                    sdc = nl.LAM38 ** np.array([c0_fix, c0_fix-k_fix, c0_fix+k_fix]); idx = 2
                elif k_fix is None and c0_fix is not None:
                    sdc = nl.LAM38 ** np.array([0.0, -p[2], p[2]]); idx = 3
                else:
                    sdc = nl.LAM38 ** np.array([p[2], p[2]-p[3], p[2]+p[3]]); idx = 4
                s10 = nl.LAM38 ** np.array([p[0], p[1], 0.0])
                return s10, sdc, -1j*(nl.LAM38**p[idx]), -1j*(nl.LAM38**p[idx+1]), -1j*(nl.LAM38**p[idx+2])
            p0 = [-23., -10.] + ([8.] if k_fix is None and c0_fix is not None else ([] if c0_fix is not None else [0., 8. if k_fix!='pow3' else 2.])) + [9., 1., -3.]
            r = least_squares(lambda p: np.log(np.maximum(eval_16(blk, Unu, r21, *unpack_p(p), tgt)[1], 1e-20)),
                              p0, bounds=([-40]*len(p0),[40]*len(p0)), max_nfev=45)
            m, f, _ = eval_16(blk, Unu, r21, *unpack_p(r.x), tgt); wi = int(np.argmax(f))
            rows.append(dict(law=tag, cont=round(m,4), p=np.round(r.x,3).tolist(), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)"))
        # DCc ht & u38_sym linear
        for nm, feat in (('ht_dc(0,4,9)', ht_dc), ('u38_sym_dc', u_dc)):
            r = least_squares(lambda p: np.log(np.maximum(eval_16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]),
                                                                  nl.LAM38**(p[2]+p[3]*feat), -1j*(nl.LAM38**p[4]), -1j*(nl.LAM38**p[5]), -1j*(nl.LAM38**p[6]), tgt)[1], 1e-20)),
                              [-23.,-10., -5., 1.5, 9.,1.,-3.], max_nfev=40)
            m, f, _ = eval_16(blk, Unu, r21, nl.LAM38**np.array([r.x[0],r.x[1],0.]), nl.LAM38**(r.x[2]+r.x[3]*feat), -1j*(nl.LAM38**r.x[4]), -1j*(nl.LAM38**r.x[5]), -1j*(nl.LAM38**r.x[6]), tgt)
            rows.append(dict(law=nm, cont=round(m,4), p=np.round(r.x,3).tolist()))
        out[tnm] = rows
    return {'worker': 'w2_sdc_georgi_jarlskog', 'elapsed': round(time.time()-t0, 2), 'log38_of_3': round(ln3_in_l38, 4), 'by_scale': out}

# ==============================================================================
# WORKER 3: xi = (xi_u, xi_d, xi_l) charge laws
# ==============================================================================
def w3_xi_charge_law():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    vectors = {
        'xi=[9,1,-3]_fixed': (np.array([9., 1., -3.]), 'fixed'),
        'a+4*(2,0,-1)': (np.array([2., 0., -1.]), 'a_only'),
        'a+b*(2,0,-1)': (np.array([2., 0., -1.]), 'ab'),
        'a+b*Q_em(2/3,-1/3,-1)': (np.array([2/3, -1/3, -1.]), 'ab'),
        'a+b*Q2(4/9,1/9,1)': (np.array([4/9, 1/9, 1.]), 'ab'),
        'a+b*(B-L)(1/3,1/3,-1)': (np.array([1/3, 1/3, -1.]), 'ab'),
        'a+b*schur_norm': (np.array([2.794, 6.392, 4.967]), 'ab'),
    }
    out = {}
    for tnm in ('MZ', 'GUT_SM', 'PDG'):
        tgt = TGTS[tnm]
        rows = []
        for nm, (vec, mode) in vectors.items():
            if mode == 'fixed':
                p0 = [-23., -10., 0., -8., 7.]
                def ev(p):
                    return eval_16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                   -1j*(nl.LAM38**vec[0]), -1j*(nl.LAM38**vec[1]), -1j*(nl.LAM38**vec[2]), tgt)
            elif mode == 'a_only':
                p0 = [-23., -10., 0., -8., 7., 1.0]
                def ev(p):
                    xv = p[5] + 4.0 * vec
                    return eval_16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                   -1j*(nl.LAM38**xv[0]), -1j*(nl.LAM38**xv[1]), -1j*(nl.LAM38**xv[2]), tgt)
            else:
                p0 = [-23., -10., 0., -8., 7., 1.0, 4.0]
                def ev(p):
                    xv = p[5] + p[6] * vec
                    return eval_16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                   -1j*(nl.LAM38**xv[0]), -1j*(nl.LAM38**xv[1]), -1j*(nl.LAM38**xv[2]), tgt)
            r = least_squares(lambda p: np.log(np.maximum(ev(p)[1], 1e-20)), p0, bounds=([-45]*len(p0),[45]*len(p0)), max_nfev=45)
            m, f, _ = ev(r.x); wi = int(np.argmax(f))
            rows.append(dict(law=nm, cont=round(m,4), p=np.round(r.x,3).tolist(), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)"))
        out[tnm] = rows
    return {'worker': 'w3_xi_charge_law', 'elapsed': round(time.time()-t0, 2), 'by_scale': out}

# ==============================================================================
# WORKER 4: Joint compressed 0..5-dial formulas on Winner A
# ==============================================================================
def w4_joint_compressed_laws():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    ht = np.array([-9., -4., 0.])
    rows = []
    for tnm in ('MZ', 'GUT_SM', 'PDG', 'GUT_MSSM'):
        tgt = TGTS[tnm]
        # 0-dial laws
        zero_laws = [
            ('0dial(2.5ht, GJ8, xi[9,1,-3])', 2.5*ht, [0., -8., 8.], [9., 1., -3.]),
            ('0dial([-23,-10,0], [0,-8,7], [9,1,-3])', np.array([-23.,-10.,0.]), [0., -8., 7.], [9., 1., -3.]),
            ('0dial([-23,-10,0], [-4,-12,4], [10,1,-2])', np.array([-23.,-10.,0.]), [-4., -12., 4.], [10., 1., -2.]),
        ]
        for nm, e10, edc, exi in zero_laws:
            m, f, pr = eval_16(blk, Unu, r21, nl.LAM38**e10, nl.LAM38**np.array(edc), -1j*(nl.LAM38**exi[0]), -1j*(nl.LAM38**exi[1]), -1j*(nl.LAM38**exi[2]), tgt)
            wi = int(np.argmax(f))
            rows.append(dict(tgt=tnm, dials=0, law=nm, cont=round(m,4), int_s=round(m,4), worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", obs=obs_d(pr,f) if m<1.75 else None))

        # 2-dial (c10, kGJ), 3-dial (+a_xi), 4-dial (+b_xi), 5-dial (+c0_dc)
        for nd, nm, x0 in [(2, '2dial(c10,kGJ)', [2.5, 8.]),
                           (3, '3dial(c10,kGJ,axi)', [2.5, 8., 1.]),
                           (4, '4dial(c10,kGJ,axi,bxi)', [2.5, 8., 1., 4.]),
                           (5, '5dial(c10,c0,kGJ,axi,bxi)', [2.5, 0., 8., 1., 4.])]:
            def unpack_k(p):
                c10 = p[0]
                if nd == 2: c0, k, ax, bx = 0., p[1], 1., 4.
                elif nd == 3: c0, k, ax, bx = 0., p[1], p[2], 4.
                elif nd == 4: c0, k, ax, bx = 0., p[1], p[2], p[3]
                else: c0, k, ax, bx = p[1], p[2], p[3], p[4]
                s10 = nl.LAM38 ** (c10 * ht)
                sdc = nl.LAM38 ** np.array([c0, c0 - k, c0 + k])
                xv = ax + bx * np.array([2., 0., -1.])
                return s10, sdc, -1j*(nl.LAM38**xv[0]), -1j*(nl.LAM38**xv[1]), -1j*(nl.LAM38**xv[2])
            r = least_squares(lambda p: np.log(np.maximum(eval_16(blk, Unu, r21, *unpack_k(p), tgt)[1], 1e-20)), x0, max_nfev=50)
            m, f, pr = eval_16(blk, Unu, r21, *unpack_k(r.x), tgt); wi = int(np.argmax(f))
            rows.append(dict(tgt=tnm, dials=nd, law=nm, cont=round(m,4), params=np.round(r.x,3).tolist(),
                             worst=f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", obs=obs_d(pr,f) if m<1.65 else None))
    rows.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_joint_compressed_laws', 'elapsed': round(time.time()-t0, 2), 'top14': rows[:14]}

# ==============================================================================
# WORKER 5: Base test (lam38 vs lam25, lam18, lam13, phi, sqrt(phi), 3^1/4, sqrt(2))
# ==============================================================================
def w5_exact_base_and_storey_check():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    bases = {
        'lam38': nl.LAM38,
        'lam25': nl.LAMS[25],
        'lam18': nl.LAMS[18],
        'lam13': nl.LAMS[13],
        'phi': (1.0 + math.sqrt(5.0)) / 2.0,
        'sqrt(phi)': math.sqrt((1.0 + math.sqrt(5.0)) / 2.0),
        '3^(1/4)': 3.0 ** 0.25,
        'sqrt(2)': math.sqrt(2.0),
        '2^(1/3)': 2.0 ** (1.0 / 3.0),
    }
    out = {}
    for tnm in ('MZ', 'GUT_SM'):
        mc, mi, xr, fi, pi, xc = fit_vec(blk, Unu, r21, TGTS[tnm], [-23.,-10., 0.,-8.,7., 9.,1.,-3.], nfev=120, ftol=1e-9)
        L_nat = xc * nl.LN38
        b_rows = []
        for bnm, bval in bases.items():
            v = L_nat / math.log(bval)
            rms_int = float(np.sqrt(np.mean((v - np.round(v))**2)))
            rms_half = float(np.sqrt(np.mean((2*v - np.round(2*v))**2)) / 2.0)
            b_rows.append(dict(base=bnm, val=round(bval, 5), rms_int=round(rms_int, 4), rms_half=round(rms_half, 4), vec=np.round(v, 2).tolist()))
        b_rows.sort(key=lambda r: r['rms_int'])
        out[tnm] = {'cont': round(mc, 4), 'xc_lam38': np.round(xc, 3).tolist(), 'bases': b_rows}
    return {'worker': 'w5_exact_base_and_storey_check', 'elapsed': round(time.time()-t0, 2), 'by_scale': out}

# ==============================================================================
# WORKER 6: Sweep single universal O_sym(E38 + c25*E25 + c18*E18) & phase alpha
# ==============================================================================
def w6_push_winnerA_under_1p2x():
    t0 = time.time()
    hits = []
    for c25 in (0.15, 0.25, 0.35, 0.45):
        for c18 in (-0.25, -0.125, 0.0, 0.125):
            H = sym_op(nl.H_BASE['K8inv'] + c25*nl.H_BASE['25_J25'] + c18*nl.H_BASE['18_J18'])
            res_n = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
            if res_n is None: continue
            G20i, v10s = res_n; Unu, r21 = nl.nu_sector(G20i, P0)
            blk = build_blk(H, H, H, v10s['Schur10_eig0'], 'N_sym')
            if blk is None: continue
            for tnm in ('MZ', 'GUT_SM'):
                mc, mi, xr, fi, pi, _ = fit_vec(blk, Unu, r21, TGTS[tnm], [-23.,-10., 0.,-8.,7., 9.,1.,-3.], nfev=40)
                wi = int(np.argmax(fi))
                hits.append(dict(c25=c25, c18=c18, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                 worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi,fi) if mc<1.45 else None))
    # Also sweep angle alpha in (-2pi/5, -pi/2, -3pi/5, pi/2) on E38+25/4
    blk0, Unu0, r21_0 = winnerA_setup()
    for atag, a in (('-2pi/5', -2*math.pi/5), ('-pi/2', -math.pi/2), ('-3pi/5', -3*math.pi/5), ('-pi/3', -math.pi/3)):
        mc, mi, xr, fi, pi, _ = fit_vec(blk0, Unu0, r21_0, TGTS['MZ'], [-23.,-10., 0.,-8.,7., 9.,1.,-3.], a, a, a, False, 45)
        wi = int(np.argmax(fi))
        hits.append(dict(c25=0.25, c18=0.0, alpha=atag, tgt='MZ', cont=round(mc,4), int_s=round(mi,4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w6_push_winnerA_under_1p2x', 'elapsed': round(time.time()-t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 7: Unlock xi_l on Winner B per-charge O_sym
# ==============================================================================
def w7_per_charge_xil_free():
    t0 = time.time()
    cands = [
        ('E25', 'E13', 'E25', 'E38+25/2'),
        ('E25', 'E38+25/4', 'E25', 'E38+25/2'),
        ('E25', 'E38', 'E25', 'E38+25/2'),
        ('E18', 'E13', 'E25', 'E38+25/2'),
        ('E38', 'E38', 'E38+25/4', 'E38+25/2'),
        ('E25', 'E13', 'E38+25/4', 'E38+25/2'),
    ]
    hits = []
    for m_u, m_d, m_l, m_nu in cands:
        G20i, v10s = nl.build_neu_H(SYM_POOL[m_nu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N_sym', 'none'):
            blk = build_blk(SYM_POOL[m_u], SYM_POOL[m_d], SYM_POOL[m_l], v10s['Schur10_eig0'], mod)
            if blk is None: continue
            for tnm in ('MZ', 'GUT_SM'):
                for atag, au, ad, al in (('pi/2,0,-pi/2', math.pi/2, 0.0, -math.pi/2),
                                         ('pi/2,pi/2,pi/2', math.pi/2, math.pi/2, math.pi/2),
                                         ('-pi/2,-pi/2,-pi/2', -math.pi/2, -math.pi/2, -math.pi/2)):
                    mc, mi, xr, fi, pi, _ = fit_vec(blk, Unu, r21, TGTS[tnm], [-25.,-11., -1.,-7.,7., 7.,-2.,-5., 4.], au, ad, al, True, 45)
                    wi = int(np.argmax(fi))
                    hits.append(dict(map=(m_u,m_d,m_l,m_nu,mod), alpha=atag, tgt=tnm, cont=round(mc,4), int_s=round(mi,4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr, obs=obs_d(pi,fi) if mc<1.38 else None))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w7_per_charge_xil_free', 'elapsed': round(time.time()-t0, 2), 'top10': hits[:10]}

# ==============================================================================
# WORKER 8: High-precision continuous anatomy of Winner A & Winner B
# ==============================================================================
def w8_exact_continuous_anatomy():
    t0 = time.time()
    blk, Unu, r21 = winnerA_setup()
    out = {}
    for tnm in ('MZ', 'GUT_SM', 'PDG'):
        mc, mi, xr, fi, pi, xc = fit_vec(blk, Unu, r21, TGTS[tnm], [-23.,-10., 0.,-8.,7., 9.,1.,-3.], nfev=150, ftol=1e-9)
        wi = int(np.argmax(fi))
        out[f"WinnerA_{tnm}"] = {
            'cont': round(mc, 4), 'int_s': round(mi, 4), 'worst_int': f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)",
            'xc': np.round(xc, 3).tolist(), 'xr': xr,
            'ratio_10': round(float(xc[0]/xc[1]), 4),
            'sum_dc_13_23': round(float(xc[3] + xc[4] - 2*xc[2]), 3),
            'xi_steps': [round(float(xc[5]-xc[6]), 3), round(float(xc[6]-xc[7]), 3)],
            'obs': obs_d(pi, fi),
        }
    return {'worker': 'w8_exact_continuous_anatomy', 'elapsed': round(time.time()-t0, 2), 'anatomy': out}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_s10_formula_census, w2_sdc_georgi_jarlskog, w3_xi_charge_law, w4_joint_compressed_laws,
               w5_exact_base_and_storey_check, w6_push_winnerA_under_1p2x, w7_per_charge_xil_free, w8_exact_continuous_anatomy]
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
