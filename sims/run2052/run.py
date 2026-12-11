"""Run 2052: Round 2 loop probe — unfreeze H_nu off 1.0453x wall, fix V10/tanb bugs, 17-obs with delta_ckm, Cartan/orbit 8-counts, discrete snap & 70-digit check."""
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
Pcp_IDX = [nl.PIDX[pr] for pr in Pcp]
H_DN_ALL = {nl.L0[pr] for pr in nl.PAIRS}
H_UP_ALL = set(nl.LB0.values())
NAMES17 = nl.NAMES16 + ['d_ckm']

def build_W10():
    W10 = np.linalg.matrix_power(nl.d8['W'], 10)
    perm = np.zeros(240, int)
    PW = np.zeros((240, 240), np.float64)
    for i, r in enumerate(nl.R_LIST):
        rn = tuple(int(round(x)) for x in (W10 @ np.array(r, float)))
        j = nl.INDEX[rn]
        perm[i] = j; PW[j, i] = 1.0
    u_sym = np.array([(nl.ORB_U[i] + nl.ORB_U[perm[i]] + nl.ORB_U[perm[perm[i]]]) / 3.0 for i in range(240)], float)
    return perm, PW, u_sym

PERM10, PW10, ORB_U_SYM = build_W10()
PW10_2 = PW10 @ PW10
sym_op = lambda H: (H + PW10.T @ H @ PW10 + PW10_2.T @ H @ PW10_2) / 3.0

B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13', '13_J13'), ('18', '18_J18'), ('25', '25_J25'), ('38', 'K8inv'))}
B_RAW['12'] = sym_op(nl.H_BASE['Q12'])
B_RAW['I'] = sym_op(nl.H_BASE['I'])

SYM_POOL = {
    'E12': B_RAW['12'], 'E13': B_RAW['13'], 'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E38+25/8': B_RAW['38'] + 0.125 * B_RAW['25'],
    'E38+25/4': B_RAW['38'] + 0.25 * B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5 * B_RAW['25'],
    'E25-18/4': B_RAW['25'] - 0.25 * B_RAW['18'],
}

TGTS = {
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

def mk_m_basis10(Hm, rows, cols, Hs, mod='N_sym', cal=None, ru=None, is_lep=False):
    T = np.zeros((10, len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
        ia = nl.INDEX[a]
        for j, b in enumerate(cols):
            ib = nl.INDEX[b]
            if nl.INNER[ia, ib] != -1: continue
            h = e8.neg(nl.add(a, b))
            if h not in Hs: continue
            cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
            pk = nl.PIDX[nl.P_LB0[h]] if h in nl.P_LB0 else nl.PIDX[nl.P_L0[h]]
            sw = nl.SQRT[nl.mir_of(b, 'max_place')]
            mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
            T[pk, i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * Hm[ia, ib] * sw * mw
    return T

def build_blk_c0(Hu, Hd, Hl, v10_u, v10_d=None, v10_l=None, mod='N_sym'):
    if v10_d is None: v10_d = v10_u
    if v10_l is None: v10_l = v10_u
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = mk_m(Hu, qu5, uc5, H_UP_ALL, v10_u, mod)
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    D5 = mk_m(Hd, qd5, dc10, H_DN_ALL, v10_d, mod, None, qu5)
    L5 = mk_m(Hl, ec5, lm10, H_DN_ALL, v10_l, mod, cal10, None, True)
    sp = lambda M: dict(M33=M[:3, :3], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U3=U5[:3, :3], Uss=U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3], D=sp(D5), L=sp(L5))

def build_tensors_c0(Hu, Hd, Hl, mod='N_sym'):
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    return dict(
        TU=mk_m_basis10(Hu, qu5, uc5, H_UP_ALL, mod),
        TD=mk_m_basis10(Hd, qd5, dc10, H_DN_ALL, mod, None, qu5),
        TL=mk_m_basis10(Hl, ec5, lm10, H_DN_ALL, mod, cal10, None, True),
    )

def precompute_neu_basis(keys=('38', '25', '18', '13', '12')):
    B0s, Msss = {}, {}
    for k in keys:
        Hm = B_RAW[k].conj()
        B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        B0s[k] = B0; Msss[k] = Mss
    return B0s, Msss

def neu_solve_from_basis(B0s, Msss, weights):
    B0 = sum(w * B0s[k] for k, w in weights.items() if w != 0)
    Mss = sum(w * Msss[k] for k, w in weights.items() if w != 0)
    if np.linalg.cond(Mss) > 1e11: return None
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return U10, Unu, r21, evn

def eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb=1.0):
    evU, UU = np.linalg.eigh(0.5 * (Uc @ Uc.conj().T + (Uc @ Uc.conj().T).conj().T))
    evD, UD = np.linalg.eigh(0.5 * (Dc @ Dc.conj().T + (Dc @ Dc.conj().T).conj().T))
    evL, _ = np.linalg.eigh(0.5 * (Lc @ Lc.conj().T + (Lc @ Lc.conj().T).conj().T))
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
    mU = np.sqrt(np.maximum(evU, 0.0)) * tanb
    mD, mL = np.sqrt(np.maximum(evD, 0.0)), np.sqrt(np.maximum(evL, 0.0))
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    Qc = V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])
    Qp = Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])
    J, Jp = float(np.imag(Qc)), float(np.imag(Qp))
    V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
    c13q = math.sqrt(max(1e-30, 1.0 - V02**2))
    s12q = min(1.0, V01 / c13q); c12q = math.sqrt(max(1e-30, 1.0 - s12q**2))
    s23q = min(1.0, V12 / c13q); c23q = math.sqrt(max(1e-30, 1.0 - s23q**2))
    den_q = max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)
    sin_dq = max(-1.0, min(1.0, J / den_q))
    # Bugfix: |V[1,0]|^2 = s12^2 c23^2 + c12^2 s23^2 s13^2 + 2 s12 c12 s23 c23 s13 cos d
    cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    s12p = math.sqrt(min(1.0, float(abs(Up[0, 1])**2)/c13)); c12p = math.sqrt(max(1e-30, 1.0 - s12p**2))
    s23p = math.sqrt(min(1.0, float(abs(Up[1, 2])**2)/c13)); c23p = math.sqrt(max(1e-30, 1.0 - s23p**2))
    den_p = max(1e-30, s12p*c12p*s23p*c23p*c13*math.sqrt(max(1e-30, s13)))
    sin_dp = max(-1.0, min(1.0, Jp / den_p))
    cos_dp = (float(abs(Up[1, 0])**2) - (s12p**2 * c23p**2 + c12p**2 * s23p**2 * s13)) / max(1e-30, 2*s12p*c12p*s23p*c23p*math.sqrt(max(1e-30, s13)))
    d_pmns = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds, d_ckm, d_pmns

def eval_blk16(blk, Unu, r21, s10, s_dc3, xi_u, xi_d, xi_l, tgt, tanb=1.0):
    Uc = (s10[:, None] * s10[None, :]) * (blk['U3'] - xi_u * blk['Uss'])
    Dc = (s10[:, None] * s_dc3[None, :]) * (blk['D']['M33'] - xi_d * blk['D']['M_sch'])
    Lc = s10[:, None] * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb)

def eval_from_tensors(ts, U10, Unu, r21, ex9, a3, tgt, mode_mix=(0, 0.0, 0.0)):
    v0 = U10[:, 0]
    k_m, cd, cl = mode_mix
    vk = U10[:, k_m] if k_m > 0 else v0
    vd = (v0 + cd * vk); vd /= la.norm(vd)
    vl = (v0 + cl * vk); vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(vl, ts['TL'], (0, 0))
    s10 = nl.LAM38**np.array([ex9[0], ex9[1], 0.0]); sdc = nl.LAM38**np.array(ex9[2:5])
    Uc = (s10[:, None]*s10[None, :])*(U5[:3, :3] - (nl.LAM38**ex9[5])*np.exp(1j*a3[0])*U5[:3, 3:5]@la.inv(U5[3:5, 3:5])@U5[3:5, :3])
    Dc = (s10[:, None]*sdc[None, :])*(D5[:3, :3] - (nl.LAM38**ex9[6])*np.exp(1j*a3[1])*D5[:3, 3:]@la.pinv(D5[3:, 3:])@D5[3:, :3])
    Lc = s10[:, None]*(L5[:3, :3] - (nl.LAM38**ex9[7])*np.exp(1j*a3[2])*L5[:3, 3:]@la.pinv(L5[3:, 3:])@L5[3:, :3])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, nl.LAM38**ex9[8])

# Clean SM RGE helpers
def _ckm_pdg(Vus, Vcb, Vub, delta):
    s13, s12, s23 = Vub, Vus / math.sqrt(1 - Vub**2), Vcb / math.sqrt(1 - Vub**2)
    c12, c23, c13 = math.sqrt(1 - s12**2), math.sqrt(1 - s23**2), math.sqrt(1 - s13**2)
    e = np.exp(1j * delta)
    return np.array([
        [c12*c13, s12*c13, s13*np.conj(e)],
        [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
        [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]
    ], np.complex128)

def _run_rge(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, model='SM', nsteps=200, lamH=0.258):
    k16 = 1.0 / (16.0 * math.pi**2); dt = math.log(mu1 / mu0) / nsteps
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, lH = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        if model == 'SM':
            T = 3*Tu + 3*Td + Te
            dg1 = k16*(41/10)*g1_**3; dg2 = k16*(-19/6)*g2_**3; dg3 = k16*(-7.0)*g3_**3
            dU = k16*((T - (17/20*g1_**2 + 9/4*g2_**2 + 8*g3_**2))*U + 1.5*(UU - DD)@U)
            dD = k16*((T - (1/4*g1_**2 + 9/4*g2_**2 + 8*g3_**2))*D + 1.5*(DD - UU)@D)
            dE = k16*((T - (9/4*g1_**2 + 9/4*g2_**2))*E + 1.5*(EE@E))
            dK = k16*((-3.0*g2_**2 + 4.0*lH + 2.0*T)*K - 1.5*(EE.T@K + K@EE))
            T4 = float(np.trace(3*(UU@UU) + 3*(DD@DD) + (EE@EE)).real)
            dlH = k16*(12*lH**2 - (9/5*g1_**2 + 9*g2_**2)*lH + 9/4*(3/25*g1_**4 + 2/5*g1_**2*g2_**2 + g2_**4) + 4*T*lH - 4*T4)
        else:
            dg1 = k16*(33/5)*g1_**3; dg2 = k16*1.0*g2_**3; dg3 = k16*(-3.0)*g3_**3
            dU = k16*((3*Tu - (13/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2))*U + (3*UU + DD)@U)
            dD = k16*((3*Td + Te - (7/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2))*D + (3*DD + UU)@D)
            dE = k16*((3*Td + Te - (9/5*g1_**2 + 3*g2_**2))*E + 3*(EE@E))
            dK = k16*((6*Tu - (6/5*g1_**2 + 6*g2_**2))*K + (EE.T@K + K@EE))
            dlH = 0.0
        return (dg1, dg2, dg3, dU, dD, dE, dK, dlH)
    for _ in range(nsteps):
        s0 = (g1, g2, g3, Yu, Yd, Ye, kap, lamH)
        k1 = rhs(s0)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
        g1, g2, g3, Yu, Yd, Ye, kap, lamH = tuple(a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4))
    return g1, g2, g3, Yu, Yd, Ye, kap, lamH

def get_sm_1e16():
    MZ, vEW = 91.1876, 174.104; MZ_M = nl.pl.MZ_MASSES
    V0 = _ckm_pdg(nl.pl.PDG_CKM['Vus'], nl.pl.PDG_CKM['Vcb'], nl.pl.PDG_CKM['Vub'], 1.144)
    U0 = _ckm_pdg(math.sqrt(0.307*(1-0.0217)), math.sqrt(0.533*(1-0.0217)), math.sqrt(0.0217), -math.pi/2)
    Yu0 = np.diag([MZ_M['u'], MZ_M['c'], MZ_M['t']]) / (vEW * 1000.0)
    Yd0 = V0 @ (np.diag([MZ_M['d'], MZ_M['s'], MZ_M['b']]) / (vEW * 1000.0))
    Ye0 = np.diag([MZ_M['e'], MZ_M['mu'], MZ_M['tau']]) / (vEW * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + 7.42e-5), math.sqrt(0.001**2 + 2.465e-3)])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_rge(math.sqrt(5/3)*0.3574, 0.6518, 1.217, Yu0, Yd0, Ye0, kap0, MZ, 1e16, 'SM', 300)
    eu, Uu = np.linalg.eigh(0.5*(Yu@Yu.conj().T+(Yu@Yu.conj().T).conj().T))
    ed, Ud = np.linalg.eigh(0.5*(Yd@Yd.conj().T+(Yd@Yd.conj().T).conj().T))
    el, Ue = np.linalg.eigh(0.5*(Ye@Ye.conj().T+(Ye@Ye.conj().T).conj().T))
    ek, Unu = np.linalg.eigh(0.5*(kap.conj().T@kap+(kap.conj().T@kap).conj().T))
    mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vEW, np.sqrt(np.maximum(ed,0))*vEW, np.sqrt(np.maximum(el,0))*vEW, np.sqrt(np.maximum(ek,0))
    r21 = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
    V = Uu.conj().T @ Ud; Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
    J = abs(float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
    tgt16 = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), J,
                      float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])
    return tgt16, (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))

# ==============================================================================
# WORKER 1: Unfreeze H_nu & scan exact r21/31 + PMNS across rational blends
# ==============================================================================
def w1_hnu_unfreeze_and_r21_scan():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis()
    ts25 = build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())
    ts38h = build_tensors_c0(SYM_POOL['E38+25/2'].conj(), SYM_POOL['E38+25/2'].conj(), SYM_POOL['E38+25/2'].conj())
    s10_t1 = nl.LAM38**np.array([-25., -11., 0.])

    def eval_pmns(w_nu, tsL, xi_l=1j):
        rn = neu_solve_from_basis(B0s, Msss, w_nu)
        if rn is None: return None
        U10, Unu, r21, _ = rn; v0 = U10[:, 0]
        L5 = np.tensordot(v0, tsL, (0, 0))
        Lc = s10_t1[:, None] * (L5[:3, :3] - xi_l * L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3])
        _, Ue = np.linalg.eigh(0.5*(Lc.conj().T@Lc + (Lc.conj().T@Lc).conj().T))
        Up = Ue.conj().T @ Unu
        s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
        s12, s23 = float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13
        fac4 = max(max(s12/0.307,0.307/s12), max(s23/0.546,0.546/s23), max(s13/0.022,0.022/s13), max(r21/0.0301,0.0301/r21))
        return round(fac4, 4), round(r21, 5), round(s12, 4), round(s23, 4), round(s13, 5)

    # 1. Fine 1-param scan E38 + c25*E25
    scan_1 = []
    for k in range(1, 25):
        c25 = k / 16.0
        r = eval_pmns({'38': 1.0, '25': c25}, ts25['TL'], 1j)
        if r and r[0] < 1.15: scan_1.append((r[0], round(c25, 4), r[1], r[2], r[3], r[4]))
    scan_1.sort()
    # Simple rationals k/12, k/8
    rats_1 = []
    for num, den in [(1,3),(3,8),(5,12),(7,16),(1,2),(9,16),(7,12),(5,8),(2,3),(3,4),(5,6)]:
        r = eval_pmns({'38': 1.0, '25': num/den}, ts25['TL'], 1j)
        if r: rats_1.append((f"{num}/{den}", r[0], r[1], r[2], r[3], r[4]))

    # 2. 2-term blends E38 + c25*E25 + c_x*E_x
    scan_2 = []
    for c25 in (0.25, 0.375, 0.5, 0.625, 0.75):
        for ex_k in ('18', '13', '12'):
            for cx in (-0.5, -0.25, -0.125, 0.125, 0.25, 0.5):
                r = eval_pmns({'38': 1.0, '25': c25, ex_k: cx}, ts25['TL'], 1j)
                if r and r[0] < 1.08: scan_2.append((r[0], f"38+{c25}*25+{cx}*{ex_k}", r[1], r[2], r[3], r[4]))
    scan_2.sort()

    # Same for Tier3 Hl = E38+25/2 with pentagon phase exp(0.2j*pi)
    scan_t3 = []
    for c25 in (0.25, 0.375, 0.5, 0.625, 0.75):
        for ex_k in ('18', '13', '12'):
            for cx in (-0.25, -0.125, 0.0, 0.125, 0.25):
                r = eval_pmns({'38': 1.0, '25': c25, ex_k: cx}, ts38h['TL'], (nl.LAM38**-1)*np.exp(0.2j*math.pi))
                if r and r[0] < 1.15: scan_t3.append((r[0], f"38+{c25}*25+{cx}*{ex_k}", r[1], r[2], r[3], r[4]))
    scan_t3.sort()
    return {'worker': 'w1_hnu_unfreeze_and_r21_scan', 'elapsed': round(time.time()-t0, 2),
            'best_1param_k16': scan_1[:8], 'rationals_1param': rats_1,
            'best_2param_E25hl': scan_2[:10], 'best_2param_Tier3hl': scan_t3[:8]}

# ==============================================================================
# WORKER 2: Strictly overdetermined ladder (k <= 14) with unfrozen H_nu
# ==============================================================================
def _run_unfrozen_ladder(cfg_nm, mu, md, ml, x0, a0, tgt, fit_mode_mix=False):
    B0s, Msss = precompute_neu_basis(('38', '25', '18'))
    H = lambda k: SYM_POOL[k].conj()
    ts = build_tensors_c0(H(mu), H(md), H(ml))
    def ev_fn(ex9, a3, c25, c18=0.0, mm=(0, 0.0, 0.0)):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25, '18': c18})
        if rn is None: return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
        U10, Unu, r21, _ = rn
        return eval_from_tensors(ts, U10, Unu, r21, ex9, a3, tgt, mm)

    out = []
    # Fixed a0, +c25 (10 params)
    for tag, n_c, use_a, n_h in [('ex9+c25', 9, False, 1), ('ex9+a3+c25', 9, True, 1), ('ex9+a3+c25+c18', 9, True, 2)]:
        best = (1e9,)
        for s in range(3):
            p0 = np.array(list(x0) + (list(a0) if use_a else []) + ([0.5] if n_h == 1 else [0.5, 0.0]), float)
            if s > 0: p0[:9] += np.random.default_rng(10+s).normal(0, 0.8, 9)
            lo = [-40]*9 + ([-math.pi]*3 if use_a else []) + ([0.05] if n_h == 1 else [0.05, -0.8])
            hi = [40]*9 + ([math.pi]*3 if use_a else []) + ([1.5] if n_h == 1 else [1.5, 0.8])
            def rfn(p, ua=use_a, nh=n_h):
                a3 = p[9:12] if ua else a0
                c25 = p[12 if ua else 9]; c18 = p[13] if (ua and nh == 2) else 0.0
                return np.log(np.maximum(ev_fn(p[:9], a3, c25, c18)[1], 1e-20))
            r = least_squares(rfn, np.clip(p0, lo, hi), bounds=(lo, hi), max_nfev=450, ftol=1e-9)
            p = r.x; a3 = p[9:12] if use_a else a0
            c25 = p[12 if use_a else 9]; c18 = p[13] if (use_a and n_h == 2) else 0.0
            m, f, _, dck, dpm = ev_fn(p[:9], a3, c25, c18)
            if m < best[0]: best = (m, f, p, dck, dpm)
        m, f, p, dck, dpm = best; wi = int(np.argmax(f))
        out.append({'rung': tag, 'k': n_c + (3 if use_a else 0) + n_h, 'max16': round(m, 4),
                    'worst': f"{nl.NAMES16[wi]}({f[wi]:.3f}x)", 'd_ckm': round(dck, 1), 'd_pmns': round(dpm, 1),
                    'c25_18': np.round(p[9+(3 if use_a else 0):], 4).tolist(),
                    'ex': np.round(p[:9], 2).tolist(),
                    'a_pi': np.round(np.asarray(p[9:12] if use_a else a0, float)/math.pi, 3).tolist()})
    return out

def w2_unfrozen_hnu_ladder_to_1p0():
    t0 = time.time()
    tgt_sm16, _ = get_sm_1e16()
    res = {}
    for nm, mu, md, ml, x0, a0 in [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2)),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', [-25,-11,-4,-11,6,8,0,0,2], (-math.pi/2,0.,math.pi/2)),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', [-26,-11,-4,-11,7,7,-1,-1,4], (-0.6*math.pi,0.8*math.pi,0.2*math.pi)),
    ]:
        res[nm] = {'vs_GUT_SM': _run_unfrozen_ladder(nm, mu, md, ml, x0, a0, TGTS['GUT_SM']),
                   'vs_SM1e16': _run_unfrozen_ladder(nm, mu, md, ml, x0, a0, tgt_sm16)}
    return {'worker': 'w2_unfrozen_hnu_ladder_to_1p0', 'elapsed': round(time.time()-t0, 2), 'res': res}

# ==============================================================================
# WORKER 3: G10 mode k + unfrozen H_nu on Tier2 (2 ops) & Tier3 (1 op!)
# ==============================================================================
def w3_g10_mode_k3_unfrozen_hnu():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    H = lambda k: SYM_POOL[k].conj()
    rows = []
    for nm, mu, md, ml, x0, a0 in [
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', [-25,-11,-4,-11,6,8,0,0,2], (-math.pi/2,0.,math.pi/2)),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', [-26,-11,-4,-11,7,7,-1,-1,4], (-0.6*math.pi,0.8*math.pi,0.2*math.pi)),
    ]:
        ts = build_tensors_c0(H(mu), H(md), H(ml))
        mode_hits = []
        for k_m in (1, 2, 3, 4, 5):
            def rfn(p, km=k_m):
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[12]})
                if rn is None: return np.ones(16)*20.0
                U10, Unu, r21, _ = rn
                _, f, _, _, _ = eval_from_tensors(ts, U10, Unu, r21, p[:9], p[9:12], TGTS['GUT_SM'], (km, p[13], p[14]))
                return np.log(np.maximum(f, 1e-20))
            p0 = np.array(list(x0) + list(a0) + [0.5, 0.0, 1.0], float)
            lo = [-40]*9 + [-math.pi]*3 + [0.05, -2.0, -2.0]
            hi = [40]*9 + [math.pi]*3 + [1.5, 2.0, 2.0]
            r = least_squares(rfn, np.clip(p0, lo, hi), bounds=(lo, hi), max_nfev=400, ftol=1e-9)
            p = r.x; rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[12]})
            m, f, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], p[:9], p[9:12], TGTS['GUT_SM'], (k_m, p[13], p[14]))
            wi = int(np.argmax(f))
            mode_hits.append((round(m, 4), k_m, f"{nl.NAMES16[wi]}({f[wi]:.3f}x)", round(dck, 1), round(dpm, 1),
                              round(float(p[12]), 3), round(float(p[13]), 3), round(float(p[14]), 3)))
        mode_hits.sort()
        # Discrete rational check at best k_m
        best_km = mode_hits[0][1]; disc_hits = []
        rn_fix = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 0.5625})
        for cd in (-0.25, -0.125, 0.0, 0.125, 0.25):
            for cl in (-1.25, -1.0, 0.5, 1.0, 1.25, 1.5):
                r = least_squares(lambda p: np.log(np.maximum(eval_from_tensors(
                    ts, rn_fix[0], rn_fix[1], rn_fix[2], p[:9], p[9:12], TGTS['GUT_SM'], (best_km, cd, cl))[1], 1e-20)),
                    list(x0)+list(a0), bounds=([-40]*9+[-math.pi]*3, [40]*9+[math.pi]*3), max_nfev=250)
                m, f, _, dck, dpm = eval_from_tensors(ts, rn_fix[0], rn_fix[1], rn_fix[2], r.x[:9], r.x[9:12], TGTS['GUT_SM'], (best_km, cd, cl))
                disc_hits.append((round(m, 4), cd, cl, round(dck, 1), f"{nl.NAMES16[int(np.argmax(f))]}({np.max(f):.2f}x)"))
        disc_hits.sort()
        rows.append({'cfg': nm, 'top_modes_15p': mode_hits[:3], 'top_discrete_c25_9_16': disc_hits[:5]})
    return {'worker': 'w3_g10_mode_k3_unfrozen_hnu', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 4: Fixed RGE (with tanb & V10 fix) + direct MZ optimization
# ==============================================================================
def w4_fixed_rge_direct_MZ_fit():
    t0 = time.time()
    MZ, vEW = 91.1876, 174.104
    tgt16, (g1_g, g2_g, g3_g, lam_g, yt_g) = get_sm_1e16()
    H = lambda k: SYM_POOL[k].conj()
    # Assert V10 delta_ckm fix on Tier1 baseline!
    G20_t1, v10_t1 = nl.build_neu_H(H('E38+25/2'), 'uniform', 'max_place', 's20_bracket')
    Unu_t1, r21_t1 = nl.nu_sector(G20_t1, P0)
    blk_t1 = build_blk_c0(H('E25-18/4'), H('E38+25/8'), H('E25'), v10_t1['Schur10_eig0'])
    ex_t1 = [-25,-11,-3,-9,8,9,0,0,3]
    _, _, _, dck_t1, dpm_t1 = eval_blk16(blk_t1, Unu_t1, r21_t1, nl.LAM38**np.array([ex_t1[0],ex_t1[1],0.]),
                                         nl.LAM38**np.array(ex_t1[2:5],float), (nl.LAM38**ex_t1[5])*(-1j),
                                         nl.LAM38**ex_t1[6], (nl.LAM38**ex_t1[7])*(1j), TGTS['GUT_SM'], nl.LAM38**ex_t1[8])
    assert abs(dck_t1 - 68.70) < 0.25, f"Expected 68.70, got {dck_t1}"

    def run_down_mz(Uc, Dc, Lc, Unu, evn, tanb, nsteps=200):
        sc = yt_g / (la.svd(Uc, compute_uv=False)[0] * tanb)
        YuG = (Uc * tanb) * sc; YdG = Dc * sc; YeG = Lc.conj().T * sc
        mnu_g = np.sqrt(np.maximum(evn, 0))
        kapG = Unu.conj() @ np.diag(mnu_g / mnu_g[2] * 0.05) @ Unu.conj().T
        _, _, _, YuM, YdM, YeM, kapM, _ = _run_rge(g1_g, g2_g, g3_g, YuG, YdG, YeG, kapG, 1e16, MZ, 'SM', nsteps, lam_g)
        eu, Uu = np.linalg.eigh(0.5*(YuM@YuM.conj().T+(YuM@YuM.conj().T).conj().T))
        ed, Ud = np.linalg.eigh(0.5*(YdM@YdM.conj().T+(YdM@YdM.conj().T).conj().T))
        el, Ue = np.linalg.eigh(0.5*(YeM@YeM.conj().T+(YeM@YeM.conj().T).conj().T))
        ek, UnuM = np.linalg.eigh(0.5*(kapM.conj().T@kapM+(kapM.conj().T@kapM).conj().T))
        mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vEW, np.sqrt(np.maximum(ed,0))*vEW, np.sqrt(np.maximum(el,0))*vEW, np.sqrt(np.maximum(ek,0))
        r21M = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
        V = Uu.conj().T @ Ud; Up = Ue.conj().T @ UnuM
        s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
        Qc = V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]); J = float(np.imag(Qc))
        V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
        c13q = math.sqrt(max(1e-30, 1 - V02**2)); s12q = min(1.0, V01/c13q); s23q = min(1.0, V12/c13q)
        c12q, c23q = math.sqrt(max(1e-30, 1 - s12q**2)), math.sqrt(max(1e-30, 1 - s23q**2))
        sin_dq = max(-1.0, min(1.0, J / max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)))
        cos_dq = (V10**2 - (s12q**2*c23q**2 + c12q**2*s23q**2*V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
        dckM = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
        preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                          mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                          float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21M])
        facs = np.maximum(preds/TGTS['MZ'], TGTS['MZ']/np.maximum(preds, 1e-30))
        return float(np.max(facs)), facs, preds, dckM, float(mD[2]), float(mL[2])

    fixed_mz = {}
    for nm, mu, md, ml, mnu, (au,ad,al), ex in [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
    ]:
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)]); evn, Unu = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T))
        blk = build_blk_c0(H(mu), H(md), H(ml), v10s['Schur10_eig0'])
        s10 = nl.LAM38**np.array([ex[0], ex[1], 0.], float); sdc = nl.LAM38**np.array(ex[2:5], float)
        Uc = (s10[:,None]*s10[None,:])*(blk['U3']-(nl.LAM38**ex[5])*np.exp(1j*au)*blk['Uss'])
        Dc = (s10[:,None]*sdc[None,:])*(blk['D']['M33']-(nl.LAM38**ex[6])*np.exp(1j*ad)*blk['D']['M_sch'])
        Lc = s10[:,None]*(blk['L']['M33']-(nl.LAM38**ex[7])*np.exp(1j*al)*blk['L']['M_sch'])
        m_mz, f_mz, p_mz, dck_mz, mb_mz, mtau_mz = run_down_mz(Uc, Dc, Lc, Unu, evn, nl.LAM38**ex[8], 240)
        wi = int(np.argmax(f_mz))
        fixed_mz[nm] = {'max16_MZ': round(m_mz, 4), 'worst': f"{nl.NAMES16[wi]}({f_mz[wi]:.3f}x)",
                        'mb_MZ': round(mb_mz, 3), 'mtau_MZ': round(mtau_mz, 3), 'dck_MZ': round(dck_mz, 2),
                        'pct_err': {n: round(float((p/t-1)*100), 2) for n, p, t in zip(nl.NAMES16, p_mz, TGTS['MZ'])}}

    # Direct MZ optimization on Tier1 with unfrozen H_nu = E38 + c25*E25 (13 params)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    ts_t1 = build_tensors_c0(H('E25-18/4'), H('E38+25/8'), H('E25'))
    def rfn_mz(p):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[12]})
        if rn is None: return np.ones(16)*20.0
        U10, Unu, _, evn = rn; v0 = U10[:, 0]
        U5 = np.tensordot(np.conj(v0), ts_t1['TU'], (0,0)); D5 = np.tensordot(v0, ts_t1['TD'], (0,0)); L5 = np.tensordot(v0, ts_t1['TL'], (0,0))
        s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**p[5])*np.exp(1j*p[9])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-(nl.LAM38**p[6])*np.exp(1j*p[10])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:,None]*(L5[:3,:3]-(nl.LAM38**p[7])*np.exp(1j*p[11])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        _, f_mz, _, _, _, _ = run_down_mz(Uc, Dc, Lc, Unu, evn, nl.LAM38**p[8], 60)
        return np.log(np.maximum(f_mz, 1e-20))
    p0_mz = np.array([-25,-11,-3,-9,8,9,0,0,3, -math.pi/2, 0.0, math.pi/2, 0.5], float)
    r_mz = least_squares(rfn_mz, p0_mz, bounds=([-40]*9+[-math.pi]*3+[0.1], [40]*9+[math.pi]*3+[1.5]), max_nfev=90, ftol=1e-7)
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': r_mz.x[12]})
    v0 = rn[0][:,0]; U5 = np.tensordot(np.conj(v0), ts_t1['TU'], (0,0)); D5 = np.tensordot(v0, ts_t1['TD'], (0,0)); L5 = np.tensordot(v0, ts_t1['TL'], (0,0))
    s10 = nl.LAM38**np.array([r_mz.x[0],r_mz.x[1],0.]); sdc = nl.LAM38**np.array(r_mz.x[2:5])
    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**r_mz.x[5])*np.exp(1j*r_mz.x[9])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-(nl.LAM38**r_mz.x[6])*np.exp(1j*r_mz.x[10])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:,None]*(L5[:3,:3]-(nl.LAM38**r_mz.x[7])*np.exp(1j*r_mz.x[11])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
    m_opt, f_opt, p_opt, dck_opt, _, _ = run_down_mz(Uc, Dc, Lc, rn[1], rn[3], nl.LAM38**r_mz.x[8], 240)
    return {'worker': 'w4_fixed_rge_direct_MZ_fit', 'elapsed': round(time.time()-t0, 2),
            'dck_tier1_check': round(dck_t1, 3), 'fixed_baselines_at_MZ': fixed_mz,
            'direct_MZ_opt_13p': {'max16_MZ': round(m_opt, 4), 'worst': f"{nl.NAMES16[int(np.argmax(f_opt))]}({np.max(f_opt):.3f}x)",
                                  'c25': round(float(r_mz.x[12]), 4), 'dck_MZ': round(dck_opt, 2),
                                  'a_pi': np.round(r_mz.x[9:12]/math.pi, 3).tolist(), 'ex': np.round(r_mz.x[:9], 2).tolist()}}

# ==============================================================================
# WORKER 5: Zero-dial discrete phase + integer/half-integer snaps
# ==============================================================================
def w5_discrete_phase_and_int_snap():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    cands = [
        ('Tier1_c25_0.5', 'E25-18/4', 'E38+25/8', 'E25', 0.5, [-25,-11,-2,-9,9,9,-1,0,4]),
        ('Tier1_c25_9_16', 'E25-18/4', 'E38+25/8', 'E25', 9/16, [-25,-11,-2,-9,9,9,-1,0,4]),
        ('Tier1_c25_5_8', 'E25-18/4', 'E38+25/8', 'E25', 0.625, [-25,-11,-2,-9,9,9,-1,0,4]),
        ('Tier2_c25_9_16', 'E25', 'E38+25/2', 'E25', 9/16, [-25,-11,-3,-10,7,8,-1,0,3]),
    ]
    ph_grid = [
        (-1/2, 0, 1/2), (-1/2, -1/12, 1/8), (-1/2, 0, 1/8), (-1/2, -1/8, 1/8),
        (-1/2, -1/12, 1/6), (-1/2, 0, 1/6), (-5/12, 0, 1/8), (-7/12, -1/12, 1/8),
        (-1/2, 1/12, 1/8), (-1/2, 0, 1/4), (-5/8, 0, 1/8), (-1/2, -1/6, 1/8),
    ]
    out = []
    for nm, mu, md, ml, c25, x0 in cands:
        U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        blk = build_blk_c0(H(mu), H(md), H(ml), U10[:, 0])
        hits = []
        for au_p, ad_p, al_p in ph_grid:
            zu, zd, zl = np.exp(1j*au_p*math.pi), np.exp(1j*ad_p*math.pi), np.exp(1j*al_p*math.pi)
            for step in (1.0, 0.5):
                cur = list(x0)
                bm, _, _, bdck, bdpm = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([cur[0],cur[1],0.],float),
                                                  nl.LAM38**np.array(cur[2:5],float), (nl.LAM38**cur[5])*zu,
                                                  (nl.LAM38**cur[6])*zd, (nl.LAM38**cur[7])*zl, TGTS['GUT_SM'], nl.LAM38**cur[8])
                for _ in range(6):
                    imp = False
                    for j in range(9):
                        for dv in (-step, step):
                            c = list(cur); c[j] += dv
                            m, _, _, dck, dpm = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([c[0],c[1],0.],float),
                                                           nl.LAM38**np.array(c[2:5],float), (nl.LAM38**c[5])*zu,
                                                           (nl.LAM38**c[6])*zd, (nl.LAM38**c[7])*zl, TGTS['GUT_SM'], nl.LAM38**c[8])
                            if m < bm - 1e-6: bm, cur, bdck, bdpm, imp = m, c, dck, dpm, True
                    if not imp: break
                hits.append((round(bm, 4), f"step={step}", [round(au_p,3), round(ad_p,3), round(al_p,3)], round(bdck, 1), round(bdpm, 1), cur))
        hits.sort()
        out.append({'cfg': nm, 'top4_zero_dial': hits[:4]})
    return {'worker': 'w5_discrete_phase_and_int_snap', 'elapsed': round(time.time()-t0, 2), 'rows': out}

# ==============================================================================
# WORKER 6: Compressed algebraic lines + 5D Cartan axes + 8 Coxeter orbits
# ==============================================================================
def w6_algebraic_cartan_and_orbit_law():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 0.5625})
    blk = build_blk_c0(H('E25-18/4'), H('E38+25/8'), H('E25'), U10[:, 0])

    # A. Compressed symmetric lines in 1.05x phase basin (Tier1, c25=9/16)
    lines = {}
    def eval_a(ex9, a3):
        return eval_blk16(blk, Unu, r21, nl.LAM38**np.array([ex9[0],ex9[1],0.]), nl.LAM38**np.array(ex9[2:5]),
                          (nl.LAM38**ex9[5])*np.exp(1j*a3[0]), (nl.LAM38**ex9[6])*np.exp(1j*a3[1]),
                          (nl.LAM38**ex9[7])*np.exp(1j*a3[2]), TGTS['GUT_SM'], nl.LAM38**ex9[8])
    a_disc = (-math.pi/2, -math.pi/12, math.pi/8)
    # 2-dial line: (c10, b) -> s10=c10*(-9,-4,0), sdc=[-2, -b, b], xi=[b, -1, 0], tb=4
    r2 = least_squares(lambda z: np.log(np.maximum(eval_a([-9*z[0],-4*z[0], -2., -z[1], z[1], z[1], -1., 0., 4.], a_disc)[1], 1e-20)), [2.75, 9.0])
    m2, f2, _, dck2, _ = eval_a([-9*r2.x[0],-4*r2.x[0], -2., -r2.x[1], r2.x[1], r2.x[1], -1., 0., 4.], a_disc)
    lines['2dial_discPhase'] = {'max16': round(m2, 4), 'z': np.round(r2.x, 3).tolist(), 'd_ckm': round(dck2, 1)}
    # 3-dial line: (c10, a, b) -> s10=c10*(-9,-4,0), sdc=[-a, -b, b], xi=[b, -1, 0], tb=4
    r3 = least_squares(lambda z: np.log(np.maximum(eval_a([-9*z[0],-4*z[0], -z[1], -z[2], z[2], z[2], -1., 0., 4.], a_disc)[1], 1e-20)), [2.75, 2.0, 9.0])
    m3, f3, _, dck3, _ = eval_a([-9*r3.x[0],-4*r3.x[0], -r3.x[1], -r3.x[2], r3.x[2], r3.x[2], -1., 0., 4.], a_disc)
    lines['3dial_discPhase'] = {'max16': round(m3, 4), 'z': np.round(r3.x, 3).tolist(), 'd_ckm': round(dck3, 1)}
    # 3-dial + 3 free phases (6 params)
    r6 = least_squares(lambda z: np.log(np.maximum(eval_a([-9*z[0],-4*z[0], -z[1], -z[2], z[2], z[2], -1., 0., 4.], z[3:])[1], 1e-20)), [2.75, 2.0, 9.0, *a_disc],
                       bounds=([1,-10,1,-math.pi,-math.pi,-math.pi], [5,15,20,math.pi,math.pi,math.pi]))
    m6, f6, _, dck6, _ = eval_a([-9*r6.x[0],-4*r6.x[0], -r6.x[1], -r6.x[2], r6.x[2], r6.x[2], -1., 0., 4.], r6.x[3:])
    lines['3dial+3phases(6p)'] = {'max16': round(m6, 4), 'z': np.round(r6.x[:3], 3).tolist(), 'a_pi': np.round(r6.x[3:]/math.pi, 3).tolist(), 'd_ckm': round(dck6, 1)}
    # 5-dial + 3 free phases (8 params total): (c10, d1, d2, d3, tb) with xi=[d3, xd=-0.7, xl=0]
    r8 = least_squares(lambda z: np.log(np.maximum(eval_a([-9*z[0],-4*z[0], z[1], z[2], z[3], z[3], -0.7, 0., z[4]], z[5:])[1], 1e-20)), [2.75,-2,-9,9,4,*a_disc])
    m8, f8, _, dck8, _ = eval_a([-9*r8.x[0],-4*r8.x[0], r8.x[1], r8.x[2], r8.x[3], r8.x[3], -0.7, 0., r8.x[4]], r8.x[5:])
    lines['5dial+3phases(8p)'] = {'max16': round(m8, 4), 'd_ckm': round(dck8, 1), 'worst': f"{nl.NAMES16[int(np.argmax(f8))]}({np.max(f8):.3f}x)"}

    # B. Exact 5D SU(3)xSU(2)-invariant Cartan subspace of E8!
    diffs = []
    for pr in Pc + list(P0):
        q0 = nl.get_pl(nl.d8['QUc'][0], [pr])[0]; d0 = nl.get_pl(nl.d8['QDc'][0], [pr])[0]
        diffs.append(np.array(q0, float) - np.array(d0, float))  # alpha_2 weak step
        for c in (1, 2):
            qc = nl.get_pl(nl.d8['QUc'][c], [pr])[0]
            diffs.append(np.array(qc, float) - np.array(q0, float))  # SU(3)_c steps
    for pr in Pcp + [P0]:
        dc_0 = nl.get_pl(nl.d8['DCc'][0], [pr])[0]
        for c in (1, 2):
            dc_c = nl.get_pl(nl.d8['DCc'][c], [pr])[0]
            diffs.append(np.array(dc_c, float) - np.array(dc_0, float))
    D_gauge = np.array(diffs)
    _, sg_d, Vt_d = la.svd(D_gauge @ nl.d8['C8'])
    rank_gauge = int(np.sum(sg_d > 1e-8))
    B5 = Vt_d[rank_gauge:]  # (5, 8) or whatever 8 - rank_gauge is, orthonormal rows: (D @ C8) B5.T = 0
    # Wait: how do reps QUc, UCc, EC, QDc, DCc, LM project onto B5?
    R_QU = np.array([nl.get_pl(nl.d8['QUc'][0], Pc)[i] for i in range(3)], float)
    R_UC = np.array([nl.get_pl(nl.d8['UCc'][0], Pc)[i] for i in range(3)], float)
    R_EC = np.array([nl.get_pl(nl.d8['EC'], Pc)[i] for i in range(3)], float)
    R_QD = np.array([nl.get_pl(nl.d8['QDc'][0], Pc)[i] for i in range(3)], float)
    R_DC = np.array([nl.get_pl(nl.d8['DCc'][0], Pcp)[i] for i in range(3)], float)
    R_LM = np.array([nl.get_pl(nl.d8['LM'], Pcp)[i] for i in range(3)], float)
    # Precompute Cartan projection C8 @ B5.T (8, 5)
    CB5 = nl.d8['C8'] @ B5.T
    P_QU, P_UC, P_EC, P_QD, P_DC, P_LM = [R @ CB5 for R in (R_QU, R_UC, R_EC, R_QD, R_DC, R_LM)]
    # Notice P_QU == P_QD identically because Q difference is in ker(C8 B5^T)!
    max_weak_leak = float(np.max(np.abs(P_QU - P_QD)))
    # Test pure 5-Cartan weights h5 (5 params) + xi_exps(3) = 8 params, WITH SU(3)xSU(2) automatically satisfied!
    def ev_cartan5(z):
        h5, k_u, k_d, k_l = z[:5], z[5], z[6], z[7]
        wQ = nl.LAM38**(P_QU @ h5); wU = nl.LAM38**(P_UC @ h5); wE = nl.LAM38**(P_EC @ h5)
        wD = nl.LAM38**(P_DC @ h5); wL = nl.LAM38**(P_LM @ h5)
        Uc = (wQ[:,None]*wU[None,:])*(blk['U3']-(nl.LAM38**k_u)*(-1j)*blk['Uss'])
        Dc = (wQ[:,None]*wD[None,:])*(blk['D']['M33']-(nl.LAM38**k_d)*blk['D']['M_sch'])
        Lc = (wE[:,None]*wL[None,:])*(blk['L']['M33']-(nl.LAM38**k_l)*(1j)*blk['L']['M_sch'])
        return eval_from_mats(Uc, Dc, Lc, Unu, r21, TGTS['GUT_SM'], 1.0)
    best_c5 = (1e9,)
    for s in range(4):
        z0 = np.random.default_rng(100+s).normal(0, 2.0, 8)
        rc = least_squares(lambda z: np.log(np.maximum(ev_cartan5(z)[1], 1e-20)), z0, bounds=([-15]*8, [15]*8), max_nfev=300)
        mc, fc, _, dckc, _ = ev_cartan5(rc.x)
        if mc < best_c5[0]: best_c5 = (mc, fc, rc.x, dckc)

    # C. Count exact c8 Coxeter orbits (size 30) & W10-averaged distinct u_sym values
    c8 = nl.d8['c8']
    visited = set(); c8_orbits = []
    for i in range(240):
        if i in visited: continue
        orb = []; cur = nl.R_ARR[i]
        for _ in range(30):
            r_int = tuple(int(round(x)) for x in cur)
            j = nl.INDEX[r_int]; orb.append(j); visited.add(j)
            cur = c8 @ cur
        c8_orbits.append(orb)
    u_orb_distinct = sorted({round(nl.ORB_U[orb[0]], 6) for orb in c8_orbits})
    u_sym_distinct = sorted({round(float(x), 6) for x in ORB_U_SYM})
    return {'worker': 'w6_algebraic_cartan_and_orbit_law', 'elapsed': round(time.time()-t0, 2),
            'compressed_lines': lines,
            'E8_gauge_rank': rank_gauge, 'Cartan_free_dim': 8 - rank_gauge, 'weak_leak': max_weak_leak,
            'cartan5_plus_xi3_8p': {'max16': round(best_c5[0], 4), 'worst': f"{nl.NAMES16[int(np.argmax(best_c5[1]))]}({np.max(best_c5[1]):.2f}x)",
                                    'd_ckm': round(best_c5[3], 1), 'z': np.round(best_c5[2], 3).tolist()},
            'n_c8_orbits': len(c8_orbits), 'n_distinct_u_orb': len(u_orb_distinct), 'n_distinct_W10_u_sym': len(u_sym_distinct),
            'u_sym_distinct': u_sym_distinct}

# ==============================================================================
# WORKER 7: Exact 17-observable optimization including delta_ckm = 65.7 deg
# ==============================================================================
def w7_exact_17obs_with_delta_ckm():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis(('38', '25', '18'))
    H = lambda k: SYM_POOL[k].conj()
    tgt_sm16, _ = get_sm_1e16()
    dck_ref = 65.7

    def run_17(nm, mu, md, ml, x0, a0, use_c25=False, use_c18=False, use_g10_k=0, tgt16=TGTS['GUT_SM']):
        ts = build_tensors_c0(H(mu), H(md), H(ml))
        n_par = 12 + (1 if use_c25 else 0) + (1 if use_c18 else 0) + (2 if use_g10_k > 0 else 0)
        best = (1e9,)
        for s in range(4):
            p0 = list(x0) + list(a0)
            if use_c25: p0 += [0.5]
            if use_c18: p0 += [0.0]
            if use_g10_k > 0: p0 += [0.0, 0.0]
            p0 = np.array(p0, float)
            if s > 0: p0[:9] += np.random.default_rng(200+s).normal(0, 1.0, 9)
            lo = [-40]*9 + [-math.pi]*3 + ([0.05] if use_c25 else []) + ([-0.8] if use_c18 else []) + ([-2.0,-2.0] if use_g10_k > 0 else [])
            hi = [40]*9 + [math.pi]*3 + ([1.5] if use_c25 else []) + ([0.8] if use_c18 else []) + ([2.0,2.0] if use_g10_k > 0 else [])
            def eval17(p):
                idx = 12
                w25 = p[idx] if use_c25 else 0.5; idx += (1 if use_c25 else 0)
                w18 = p[idx] if use_c18 else 0.0; idx += (1 if use_c18 else 0)
                cd, cl = (p[idx], p[idx+1]) if use_g10_k > 0 else (0.0, 0.0)
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': w25, '18': w18})
                if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
                _, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], p[:9], p[9:12], tgt16, (use_g10_k, cd, cl))
                fd = max(dck / dck_ref, dck_ref / dck) if dck > 5.0 else 10.0
                f17 = np.append(f16, fd)
                return float(np.max(f17)), f17, dck, dpm
            r = least_squares(lambda p: np.log(np.maximum(eval17(p)[1], 1e-20)), np.clip(p0, lo, hi), bounds=(lo, hi), max_nfev=450, ftol=1e-9)
            m, f17, dck, dpm = eval17(r.x)
            if m < best[0]: best = (m, f17, r.x, dck, dpm)
        m, f17, p, dck, dpm = best; wi = int(np.argmax(f17))
        return {'cfg': nm, 'k': n_par, 'max17': round(m, 4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                'd_ckm': round(dck, 2), 'd_pmns': round(dpm, 2), 'extra': np.round(p[12:], 3).tolist(),
                'ex': np.round(p[:9], 2).tolist(), 'a_pi': np.round(p[9:12]/math.pi, 3).tolist()}

    rows = [
        run_17('Tier1_frozenHnu(12p)', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2)),
        run_17('Tier1_+c25(13p)', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2), True),
        run_17('Tier1_+c25_c18(14p)', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2), True, True),
        run_17('Tier1_+c25+G10k3(15p)', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2), True, False, 3),
        run_17('Tier2_+c25+G10k3(15p)', 'E25', 'E38+25/2', 'E25', [-25,-11,-4,-11,6,8,0,0,2], (-math.pi/2,0.,math.pi/2), True, False, 3),
        run_17('Tier3_+c25+G10k3(15p)', 'E38+25/2', 'E38+25/2', 'E38+25/2', [-26,-11,-4,-11,7,7,-1,-1,4], (-0.6*math.pi,0.8*math.pi,0.2*math.pi), True, False, 3),
        run_17('Tier1_+c25(SM1e16,13p)', 'E25-18/4', 'E38+25/8', 'E25', [-25,-11,-3,-9,8,9,0,0,3], (-math.pi/2,0.,math.pi/2), True, False, 0, tgt_sm16),
    ]
    return {'worker': 'w7_exact_17obs_with_delta_ckm', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 8: Independent 70-digit mpmath check on the 1.05x discrete-phase basin
# ==============================================================================
def w8_mp70_spotcheck_1p05_basin():
    t0 = time.time()
    from sims.run2050.run import build_mp70_env, eval_mp70_candidate
    env = build_mp70_env()
    c1 = eval_mp70_candidate(env, 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-2,-9,9,9,-1,0,4], (-1/2, -1/12, 1/8), TGTS['GUT_SM'])
    c2 = eval_mp70_candidate(env, 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-2,-9,9,9,-1,0,4], (-1/2, 0.0, 1/8), TGTS['GUT_SM'])
    return {'worker': 'w8_mp70_spotcheck_1p05_basin', 'elapsed': round(time.time()-t0, 2),
            'Tier1_basin_m1_12_p1_8': c1, 'Tier1_basin_0_p1_8': c2}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_hnu_unfreeze_and_r21_scan, w2_unfrozen_hnu_ladder_to_1p0, w3_g10_mode_k3_unfrozen_hnu,
               w4_fixed_rge_direct_MZ_fit, w5_discrete_phase_and_int_snap, w6_algebraic_cartan_and_orbit_law,
               w7_exact_17obs_with_delta_ckm, w8_mp70_spotcheck_1p05_basin]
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
