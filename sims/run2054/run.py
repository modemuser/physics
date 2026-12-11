"""Run 2054: Round 4 loop — clean 1/3 & 1-op+G10_k9 push to ~1.000x, algebraic 7-exp collapse, direct 2-loop MZ fit, 70-digit certification."""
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
DCK_REF = 65.7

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
SYM_POOL = {
    'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E25-18/3': B_RAW['25'] - (1.0/3.0)*B_RAW['18'],
    'E25-18/4': B_RAW['25'] - 0.25*B_RAW['18'],
    'E38+25/8': B_RAW['38'] + 0.125*B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5*B_RAW['25'],
    'E38+17/32*25': B_RAW['38'] + (17.0/32.0)*B_RAW['25'],
    'E38+9/16*25': B_RAW['38'] + (9.0/16.0)*B_RAW['25'],
    'E38+21/40*25': B_RAW['38'] + (21.0/40.0)*B_RAW['25'],
}
TGTS = {
    'MZ': nl.TGTS['MZ'],
    'GUT_SM': np.array([490., 315., 19.3, 45.0, 211.6, 17.0, 0.0134, 1.60, 0.225, 0.048, 0.0042, 4.0e-5, 0.307, 0.546, 0.0220, 0.0301]),
}

def canon_vecs(U):
    """Canonical U(1) phase per column: largest-magnitude entry made real & positive."""
    U_c = U.copy()
    for k in range(U.shape[1]):
        idx = int(np.argmax(np.abs(U_c[:, k])))
        z = U_c[idx, k]
        if abs(z) > 1e-30:
            U_c[:, k] *= np.conj(z) / abs(z)
    return U_c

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

def precompute_neu_basis(keys=('38', '25', '18', '13')):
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
    U10 = canon_vecs(U10)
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
    sin_dq = max(-1.0, min(1.0, J / max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)))
    cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    s12p = math.sqrt(min(1.0, float(abs(Up[0, 1])**2)/c13)); c12p = math.sqrt(max(1e-30, 1.0 - s12p**2))
    s23p = math.sqrt(min(1.0, float(abs(Up[1, 2])**2)/c13)); c23p = math.sqrt(max(1e-30, 1.0 - s23p**2))
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12p*c12p*s23p*c23p*c13*math.sqrt(max(1e-30, s13)))))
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

def score17(f16, dck, dck_ref=DCK_REF):
    fd = max(dck / dck_ref, dck_ref / dck) if dck > 5.0 else 10.0
    f17 = np.append(f16, fd)
    return float(np.max(f17)), f17

# 2-loop SM & 1-loop MSSM RGE helpers
def _ckm_pdg(Vus, Vcb, Vub, delta):
    s13, s12, s23 = Vub, Vus / math.sqrt(1 - Vub**2), Vcb / math.sqrt(1 - Vub**2)
    c12, c23, c13 = math.sqrt(1 - s12**2), math.sqrt(1 - s23**2), math.sqrt(1 - s13**2)
    e = np.exp(1j * delta)
    return np.array([
        [c12*c13, s12*c13, s13*np.conj(e)],
        [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
        [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]
    ], np.complex128)

def _run_sm_rge(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, two_loop=True, nsteps=220, lamH=0.129):
    k16 = 1.0 / (16.0 * math.pi**2); k16_2 = k16 * k16; dt = math.log(mu1 / mu0) / nsteps
    Bg = ((199/50, 27/10, 44/5), (9/10, 35/6, 12.0), (11/10, 9/2, -26.0))
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, lH = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        T = 3*Tu + 3*Td + Te
        g1_2, g2_2, g3_2 = g1_*g1_, g2_*g2_, g3_*g3_
        dg1 = k16*(41/10)*(g1_**3); dg2 = k16*(-19/6)*(g2_**3); dg3 = k16*(-7.0)*(g3_**3)
        dU = k16*((T - (17/20*g1_2 + 9/4*g2_2 + 8*g3_2))*U + 1.5*(UU - DD)@U)
        dD = k16*((T - (1/4*g1_2 + 9/4*g2_2 + 8*g3_2))*D + 1.5*(DD - UU)@D)
        dE = k16*((T - (9/4*g1_2 + 9/4*g2_2))*E + 1.5*(EE@E))
        dK = k16*((-3.0*g2_2 + 8.0*lH + 2.0*T)*K - 1.5*(EE.T@K + K@EE))
        T4 = float(np.trace(3*(UU@UU) + 3*(DD@DD) + (EE@EE)).real)
        dlH = k16*(24*lH**2 - (9/5*g1_2 + 9*g2_2)*lH + 27/200*g1_2**2 + 9/20*g1_2*g2_2 + 9/8*g2_2**2 + 4*T*lH - 2*T4)
        if two_loop:
            dg1 += k16_2*(g1_**3)*(Bg[0][0]*g1_2 + Bg[0][1]*g2_2 + Bg[0][2]*g3_2 - 17/10*Tu - 1/2*Td - 3/2*Te)
            dg2 += k16_2*(g2_**3)*(Bg[1][0]*g1_2 + Bg[1][1]*g2_2 + Bg[1][2]*g3_2 - 3/2*Tu - 3/2*Td - 1/2*Te)
            dg3 += k16_2*(g3_**3)*(Bg[2][0]*g1_2 + Bg[2][1]*g2_2 + Bg[2][2]*g3_2 - 2*Tu - 2*Td)
            Y4 = (27/4)*float(np.trace(UU@UU + DD@DD).real) - 1.5*float(np.trace(UU@DD).real) + (9/4)*float(np.trace(EE@EE).real)
            Y2_g = (85/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Tu + (25/12*g1_2 + 45/4*g2_2 + 40*g3_2)*Td + (25/4*g1_2 + 15/4*g2_2)*Te
            Cu_g = 1187/600*g1_2**2 - 23/4*g2_2**2 - 108*g3_2**2 - 9/20*g1_2*g2_2 + 19/15*g1_2*g3_2 + 9*g2_2*g3_2 + 6*lH**2
            Cd_g = -127/600*g1_2**2 - 23/4*g2_2**2 - 108*g3_2**2 - 27/20*g1_2*g2_2 + 31/15*g1_2*g3_2 + 9*g2_2*g3_2 + 6*lH**2
            Ce_g = 1371/200*g1_2**2 - 23/4*g2_2**2 + 27/20*g1_2*g2_2 + 6*lH**2
            Mu2 = (1.5*(UU@UU) - (DD@UU) + 11/4*(DD@DD)
                   + (223/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 12*lH - 9/4*T)*UU
                   + (-43/80*g1_2 + 9/16*g2_2 - 16*g3_2 + 5/4*T)*DD)
            Md2 = (1.5*(DD@DD) - (UU@DD) + 11/4*(UU@UU)
                   + (187/80*g1_2 + 135/16*g2_2 + 16*g3_2 - 12*lH - 9/4*T)*DD
                   + (-79/80*g1_2 + 9/16*g2_2 - 16*g3_2 + 5/4*T)*UU)
            Me2 = (1.5*(EE@EE) + (387/80*g1_2 + 135/16*g2_2 - 12*lH - 9/4*T)*EE)
            dU += k16_2 * ((Cu_g + Y2_g - Y4)*U + Mu2 @ U)
            dD += k16_2 * ((Cd_g + Y2_g - Y4)*D + Md2 @ D)
            dE += k16_2 * ((Ce_g + Y2_g - Y4)*E + Me2 @ E)
        return (dg1, dg2, dg3, dU, dD, dE, dK, dlH)
    for _ in range(nsteps):
        s0 = (g1, g2, g3, Yu, Yd, Ye, kap, lamH)
        k1 = rhs(s0)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
        g1, g2, g3, Yu, Yd, Ye, kap, lamH = tuple(a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4))
    return g1, g2, g3, Yu, Yd, Ye, kap, lamH

def _run_mssm_1L(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, nsteps=220):
    k16 = 1.0 / (16.0 * math.pi**2); dt = math.log(mu1 / mu0) / nsteps
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        dg1 = k16*(33/5)*(g1_**3); dg2 = k16*(g2_**3); dg3 = k16*(-3.0)*(g3_**3)
        dU = k16*((3*Tu - (13/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2))*U + (3*UU + DD)@U)
        dD = k16*((3*Td + Te - (7/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2))*D + (3*DD + UU)@D)
        dE = k16*((3*Td + Te - (9/5*g1_**2 + 3*g2_**2))*E + 3*(EE@E))
        dK = k16*((6*Tu - (6/5*g1_**2 + 6*g2_**2))*K + (EE.T@K + K@EE))
        return (dg1, dg2, dg3, dU, dD, dE, dK)
    for _ in range(nsteps):
        s0 = (g1, g2, g3, Yu, Yd, Ye, kap)
        k1 = rhs(s0)
        k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
        k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
        k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
        g1, g2, g3, Yu, Yd, Ye, kap = tuple(a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4))
    return g1, g2, g3, Yu, Yd, Ye, kap

def _extract_tgt(Yu, Yd, Ye, kap, vu, vd):
    eu, Uu = np.linalg.eigh(0.5*(Yu@Yu.conj().T+(Yu@Yu.conj().T).conj().T))
    ed, Ud = np.linalg.eigh(0.5*(Yd@Yd.conj().T+(Yd@Yd.conj().T).conj().T))
    el, Ue = np.linalg.eigh(0.5*(Ye@Ye.conj().T+(Ye@Ye.conj().T).conj().T))
    ek, Unu = np.linalg.eigh(0.5*(kap.conj().T@kap+(kap.conj().T@kap).conj().T))
    mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vu, np.sqrt(np.maximum(ed,0))*vd, np.sqrt(np.maximum(el,0))*vd, np.sqrt(np.maximum(ek,0))
    r21 = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
    V = Uu.conj().T @ Ud; Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
    J = abs(float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
    return np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                     mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), J,
                     float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])

def get_sm_target(mu=1e16, two_loop=True):
    MZ, vEW = 91.1876, 174.104; MZ_M = nl.pl.MZ_MASSES
    V0 = _ckm_pdg(nl.pl.PDG_CKM['Vus'], nl.pl.PDG_CKM['Vcb'], nl.pl.PDG_CKM['Vub'], 1.144)
    U0 = _ckm_pdg(math.sqrt(0.307*(1-0.0217)), math.sqrt(0.533*(1-0.0217)), math.sqrt(0.0217), -math.pi/2)
    Yu0 = np.diag([MZ_M['u'], MZ_M['c'], MZ_M['t']]) / (vEW * 1000.0)
    Yd0 = V0 @ (np.diag([MZ_M['d'], MZ_M['s'], MZ_M['b']]) / (vEW * 1000.0))
    Ye0 = np.diag([MZ_M['e'], MZ_M['mu'], MZ_M['tau']]) / (vEW * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + 7.42e-5), math.sqrt(0.001**2 + 2.465e-3)])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(math.sqrt(5/3)*0.3574, 0.6518, 1.217, Yu0, Yd0, Ye0, kap0, MZ, mu, two_loop, 240)
    return _extract_tgt(Yu, Yd, Ye, kap, vEW, vEW), (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))

def get_mssm_target(tb=10.0, mu=1e16):
    MZ, vEW = 91.1876, 174.104; MZ_M = nl.pl.MZ_MASSES
    V0 = _ckm_pdg(nl.pl.PDG_CKM['Vus'], nl.pl.PDG_CKM['Vcb'], nl.pl.PDG_CKM['Vub'], 1.144)
    U0 = _ckm_pdg(math.sqrt(0.307*(1-0.0217)), math.sqrt(0.533*(1-0.0217)), math.sqrt(0.0217), -math.pi/2)
    sb, cb = tb/math.sqrt(1+tb**2), 1.0/math.sqrt(1+tb**2)
    vu, vd = vEW * math.sqrt(2)*sb, vEW * math.sqrt(2)*cb
    Yu0 = np.diag([MZ_M['u'], MZ_M['c'], MZ_M['t']]) / (vu * 1000.0)
    Yd0 = V0 @ (np.diag([MZ_M['d'], MZ_M['s'], MZ_M['b']]) / (vd * 1000.0))
    Ye0 = np.diag([MZ_M['e'], MZ_M['mu'], MZ_M['tau']]) / (vd * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + 7.42e-5), math.sqrt(0.001**2 + 2.465e-3)])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T
    _, _, _, Yu, Yd, Ye, kap = _run_mssm_1L(math.sqrt(5/3)*0.3574, 0.6518, 1.217, Yu0, Yd0, Ye0, kap0, MZ, mu, 240)
    return _extract_tgt(Yu, Yd, Ye, kap, vu, vd)

# ==============================================================================
# WORKER 1: Tier1 with Hu = E25 - 1/3*E18, Hd = E38 + 1/8*E25, Hl = E25 (10p, 12p, 0-dial!)
# ==============================================================================
def w1_tier1_minus_third_clean_10p_and_0dial():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)

    cont_rows = []
    for ctag, c25 in [('1/2', 0.5), ('17/32', 17/32), ('9/16', 9/16), ('21/40', 21/40)]:
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        blk = build_blk_c0(Hu, Hd, Hl, rn[0][:, 0])
        for n_e, p0_i, pack in [
            ('10p_7exp', [-25,-11,-2,-8,8,10,4, -0.53*math.pi, 0.35*math.pi, 0.15*math.pi],
             lambda p: ([p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10])),
            ('12p_9exp', [-25,-11,-2,-8,8,10,0,0,4, -0.53*math.pi, 0.35*math.pi, 0.15*math.pi],
             lambda p: (p[:9], p[9:12])),
        ]:
            def ev17(p):
                ex9, a3 = pack(p)
                m16, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, a3, tgt_2L)
                m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
            lo = [-40]*len(p0_i[:-3]) + [-math.pi]*3; hi = [40]*len(p0_i[:-3]) + [math.pi]*3
            r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), p0_i, bounds=(lo, hi), max_nfev=450)
            m17, f17, dck, dpm = ev17(r.x); wi = int(np.argmax(f17))
            cont_rows.append((round(m17, 4), f"{n_e}/{ctag}", f"{NAMES17[wi]}({f17[wi]:.3f}x)", round(dck, 2), round(dpm, 2),
                              np.round(r.x[:-3], 3).tolist(), np.round(r.x[-3:]/math.pi, 3).tolist()))
    cont_rows.sort()

    # 0-dial discrete integer & half-integer scan across rational phases!
    ph_grid = [(-1/2, 1/3, 1/6), (-1/2, 3/8, 1/6), (-1/2, 1/3, 1/8), (-7/12, 1/3, 1/8), (-1/2, 1/4, 1/6),
               (-1/2, 0, 1/6), (-1/2, -1/12, 1/8), (-13/24, 3/8, 1/8)]
    int_hits = []; half_hits = []
    for ctag, c25 in [('1/2', 0.5), ('17/32', 17/32), ('9/16', 9/16)]:
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        blk = build_blk_c0(Hu, Hd, Hl, rn[0][:, 0])
        for au, ad, al in ph_grid:
            zu, zd, zl = np.exp(1j*au*math.pi), np.exp(1j*ad*math.pi), np.exp(1j*al*math.pi)
            for step, bucket in ((1.0, int_hits), (0.5, half_hits)):
                for mask_7 in (True, False):
                    cur = [-25,-11,-2,-8,8,10,0,0,4]
                    bm16, bf, _, bdck, bdpm = eval_blk16(blk, rn[1], rn[2], nl.LAM38**np.array([cur[0],cur[1],0.],float),
                                                         nl.LAM38**np.array(cur[2:5],float), (nl.LAM38**cur[5])*zu,
                                                         (nl.LAM38**cur[6])*zd, (nl.LAM38**cur[7])*zl, tgt_2L, nl.LAM38**cur[8])
                    bm17, _ = score17(bf, bdck)
                    idxs = (0,1,2,3,4,5,8) if mask_7 else range(9)
                    for _ in range(6):
                        imp = False
                        for j in idxs:
                            for dv in (-step, step):
                                c = list(cur); c[j] += dv
                                m16, f16, _, dck, dpm = eval_blk16(blk, rn[1], rn[2], nl.LAM38**np.array([c[0],c[1],0.],float),
                                                                   nl.LAM38**np.array(c[2:5],float), (nl.LAM38**c[5])*zu,
                                                                   (nl.LAM38**c[6])*zd, (nl.LAM38**c[7])*zl, tgt_2L, nl.LAM38**c[8])
                                m17, _ = score17(f16, dck)
                                if m17 < bm17 - 1e-6: bm17, bm16, cur, bdck, bdpm, imp = m17, m16, c, dck, dpm, True
                        if not imp: break
                    bucket.append((round(bm17, 4), f"c25={ctag}/7e={mask_7}", [round(au,3),round(ad,3),round(al,3)], round(bdck,1), round(bdpm,1), cur))
    int_hits.sort(); half_hits.sort()
    return {'worker': 'w1_tier1_minus_third_clean_10p_and_0dial', 'elapsed': round(time.time()-t0, 2),
            'cont_top6': cont_rows[:6], 'top5_int_0dial': int_hits[:5], 'top5_half_0dial': half_hits[:5]}

# ==============================================================================
# WORKER 2: Single-operator universal E38 + c25*E25 + G10 mode k=9 deep dive
# ==============================================================================
def w2_single_op_G10_k9_deep_dive():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    t38, t25 = build_tensors_c0(B_RAW['38'].conj(), B_RAW['38'].conj(), B_RAW['38'].conj()), build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())
    x_seed = [-26,-11,-4,-11,7,7,-1,-1,4, -0.6*math.pi, 0.8*math.pi, 0.2*math.pi]

    def eval_1op(ex9, a3, c25, cd, cl):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
        if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
        ts = {kk: t38[kk] + c25*t25[kk] for kk in ('TU', 'TD', 'TL')}
        _, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, a3, tgt_2L, (9, cd, cl))
        m17, f17 = score17(f16, dck); return m17, f17, dck, dpm

    # 1. 15p full -> 13p (7 nonzero exps) -> 12p (shared vd=vl, cd=cl) -> 11p (fixed c25=17/32)
    rungs = []
    # Find 15p first (4 starts over cd, cl signs to escape local min)
    best15 = (1e9,)
    for cd0, cl0 in [(0.,0.), (-0.05,-0.02), (0.05,0.02), (-0.1,0.1)]:
        r = least_squares(lambda p: np.log(np.maximum(eval_1op(p[:9], p[9:12], p[12], p[13], p[14])[1], 1e-20)),
                          x_seed + [0.53, cd0, cl0], bounds=([-40]*9+[-math.pi]*3+[0.1,-2,-2], [40]*9+[math.pi]*3+[1.5,2,2]), max_nfev=450)
        m17, f17, dck, dpm = eval_1op(r.x[:9], r.x[9:12], r.x[12], r.x[13], r.x[14])
        if m17 < best15[0]: best15 = (m17, f17, r.x, dck, dpm)
    m17, f17, p15, dck, dpm = best15; wi = int(np.argmax(f17))
    rungs.append({'rung': '15p_full', 'k': 15, 'max17': round(m17,4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                  'd_ckm': round(dck,2), 'd_pmns': round(dpm,2), 'ex9': np.round(p15[:9],3).tolist(),
                  'a_pi': np.round(p15[9:12]/math.pi,3).tolist(), 'c25_cd_cl': np.round(p15[12:],4).tolist(),
                  'all17': {n: round(float(v), 4) for n, v in zip(NAMES17, f17)}})

    # 13p (7 non-zero exps)
    p13_0 = [p15[0],p15[1],p15[2],p15[3],p15[4],p15[5],p15[8], p15[9],p15[10],p15[11], p15[12],p13_0_cd:=p15[13], p15[14]]
    r13 = least_squares(lambda p: np.log(np.maximum(eval_1op([p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], p[10], p[11], p[12])[1], 1e-20)),
                        p13_0, bounds=([-40]*7+[-math.pi]*3+[0.1,-2,-2], [40]*7+[math.pi]*3+[1.5,2,2]), max_nfev=400)
    m13, f13, d13, dp13 = eval_1op([r13.x[0],r13.x[1],r13.x[2],r13.x[3],r13.x[4],r13.x[5],0.,0.,r13.x[6]], r13.x[7:10], r13.x[10], r13.x[11], r13.x[12])
    rungs.append({'rung': '13p_7exp', 'k': 13, 'max17': round(m13,4), 'worst17': f"{NAMES17[int(np.argmax(f13))]}({np.max(f13):.3f}x)",
                  'd_ckm': round(d13,2), 'c25_cd_cl': np.round(r13.x[10:],4).tolist(), 'ex7': np.round(r13.x[:7],3).tolist()})

    # 12p shared vd = vl (cd = cl)
    p12_0 = list(r13.x[:10]) + [r13.x[10], 0.5*(r13.x[11]+r13.x[12])]
    r12 = least_squares(lambda p: np.log(np.maximum(eval_1op([p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], p[10], p[11], p[11])[1], 1e-20)),
                        p12_0, bounds=([-40]*7+[-math.pi]*3+[0.1,-2], [40]*7+[math.pi]*3+[1.5,2]), max_nfev=400)
    m12, f12, d12, _ = eval_1op([r12.x[0],r12.x[1],r12.x[2],r12.x[3],r12.x[4],r12.x[5],0.,0.,r12.x[6]], r12.x[7:10], r12.x[10], r12.x[11], r12.x[11])
    rungs.append({'rung': '12p_7exp_sharedHdHl', 'k': 12, 'max17': round(m12,4), 'worst17': f"{NAMES17[int(np.argmax(f12))]}({np.max(f12):.3f}x)",
                  'd_ckm': round(d12,2), 'c25_c': np.round(r12.x[10:],4).tolist()})

    # 11p fixed c25=17/32 & shared c
    r11 = least_squares(lambda p: np.log(np.maximum(eval_1op([p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], 17/32, p[10], p[10])[1], 1e-20)),
                        list(r12.x[:10])+[r12.x[11]], bounds=([-40]*7+[-math.pi]*3+[-2], [40]*7+[math.pi]*3+[2]), max_nfev=350)
    m11, f11, d11, _ = eval_1op([r11.x[0],r11.x[1],r11.x[2],r11.x[3],r11.x[4],r11.x[5],0.,0.,r11.x[6]], r11.x[7:10], 17/32, r11.x[10], r11.x[10])
    rungs.append({'rung': '11p_c25_17_32_shared', 'k': 11, 'max17': round(m11,4), 'worst17': f"{NAMES17[int(np.argmax(f11))]}({np.max(f11):.3f}x)",
                  'd_ckm': round(d11,2), 'c': round(float(r11.x[10]),4)})

    # 0-dial half/int snap at c25=17/32, rational cd, cl near p15
    rn_r = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 17/32})
    ts_r = {kk: t38[kk] + (17/32)*t25[kk] for kk in ('TU', 'TD', 'TL')}
    snap_hits = []
    for step in (1.0, 0.5):
        cur = [int(round(v)) if step==1.0 else round(2*v)/2.0 for v in p15[:9]]
        a3_r = [round(12*v/math.pi)*math.pi/12.0 for v in p15[9:12]]
        cd_r, cl_r = round(16*p15[13])/16.0, round(16*p15[14])/16.0
        bm16, bf, _, bdck, _ = eval_from_tensors(ts_r, rn_r[0], rn_r[1], rn_r[2], cur, a3_r, tgt_2L, (9, cd_r, cl_r))
        bm17, _ = score17(bf, bdck)
        for _ in range(5):
            imp = False
            for j in range(9):
                for dv in (-step, step):
                    c = list(cur); c[j] += dv
                    _, f16, _, dck, _ = eval_from_tensors(ts_r, rn_r[0], rn_r[1], rn_r[2], c, a3_r, tgt_2L, (9, cd_r, cl_r))
                    m17, _ = score17(f16, dck)
                    if m17 < bm17 - 1e-6: bm17, cur, bdck, imp = m17, c, dck, True
            if not imp: break
        snap_hits.append({'step': step, 'max17': round(bm17,4), 'd_ckm': round(bdck,1), 'cd_cl': [cd_r, cl_r],
                          'a_pi_twelfths': [round(v/math.pi, 3) for v in a3_r], 'ex': cur})
    return {'worker': 'w2_single_op_G10_k9_deep_dive', 'elapsed': round(time.time()-t0, 2), 'rungs': rungs, 'snaps_0dial': snap_hits}

# ==============================================================================
# WORKER 3: Combine Tier1 (E25-18/3, E38+25/8, E25) + G10 mode k (to push 1.012x -> ~1.000x!)
# ==============================================================================
def w3_tier1_minus_third_plus_G10_k9_to_1p000():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    Hu, Hd, Hl = SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    t18, t25 = build_tensors_c0(B_RAW['18'].conj(), B_RAW['18'].conj(), B_RAW['18'].conj()), build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())
    x7_0 = [-25.06,-10.72,-2.32,-8.24,8.04,9.58,3.69, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi]

    # 1. Scan all G10 modes k=1..9 with 7 non-zero exps + c25 + cd + cl (13p < 17 obs!)
    mode_scan = []
    for km in range(1, 10):
        def ev17(p, k_=km):
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[10]})
            if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
            ex9 = [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]]
            _, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, p[7:10], tgt_2L, (k_, p[11], p[12]))
            m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
        r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), x7_0+[0.526,0.,0.],
                          bounds=([-40]*7+[-math.pi]*3+[0.1,-1,-1], [40]*7+[math.pi]*3+[1.5,1,1]), max_nfev=350)
        m17, f17, dck, dpm = ev17(r.x); wi = int(np.argmax(f17))
        mode_scan.append((round(m17,4), km, f"{NAMES17[wi]}({f17[wi]:.3f}x)", round(dck,2), round(dpm,2), np.round(r.x[10:],4).tolist()))
    mode_scan.sort()

    # 2. Best mode + u18 & d25 free (15p < 17 obs!)
    best_km = mode_scan[0][1]
    def ev15(p):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[10]})
        if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
        ts_var = {'TU': t25['TU'] + p[13]*t18['TU'], 'TD': build_tensors_c0(B_RAW['38'].conj(), B_RAW['38'].conj(), B_RAW['38'].conj())['TD'] + p[14]*t25['TD'], 'TL': t25['TL']}
        ex9 = [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]]
        _, f16, _, dck, dpm = eval_from_tensors(ts_var, rn[0], rn[1], rn[2], ex9, p[7:10], tgt_2L, (best_km, p[11], p[12]))
        m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
    r15 = least_squares(lambda p: np.log(np.maximum(ev15(p)[1], 1e-20)), x7_0+[0.526, 0., 0., -1/3, 1/8],
                        bounds=([-40]*7+[-math.pi]*3+[0.1,-1,-1,-1,-1], [40]*7+[math.pi]*3+[1.5,1,1,1,1]), max_nfev=450)
    m15, f15, d15, dp15 = ev15(r15.x); wi15 = int(np.argmax(f15))
    return {'worker': 'w3_tier1_minus_third_plus_G10_k9_to_1p000', 'elapsed': round(time.time()-t0, 2),
            'top4_modes_13p': mode_scan[:4],
            '15p_with_best_mode': {'k_mode': best_km, 'max17': round(m15,4), 'worst17': f"{NAMES17[wi15]}({f15[wi15]:.3f}x)",
                                   'd_ckm': round(d15,2), 'd_pmns': round(dp15,2),
                                   'x7': np.round(r15.x[:7],3).tolist(), 'a_pi': np.round(r15.x[7:10]/math.pi,3).tolist(),
                                   'nu25_cd_cl_u18_d25': np.round(r15.x[10:],4).tolist(),
                                   'all17_facs': {n: round(float(v), 4) for n, v in zip(NAMES17, f15)}}}

# ==============================================================================
# WORKER 4: Direct 2-loop SM running to MZ optimization for BOTH champions (17 PDG obs!)
# ==============================================================================
def w4_direct_2loop_MZ_optimization():
    t0 = time.time()
    MZ, vEW = 91.1876, 174.104
    _, (g1_g, g2_g, g3_g, lam_g, yt_g) = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))

    def eval_at_mz(ts, w_nu, ex9, a3, mm=(0, 0.0, 0.0), nsteps=70):
        rn = neu_solve_from_basis(B0s, Msss, w_nu)
        if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0, 0.0, 0.0
        U10, Unu, _, evn = rn
        v0 = U10[:, 0]; k_m, cd, cl = mm
        vk = U10[:, k_m] if k_m > 0 else v0
        vd = (v0 + cd*vk); vd /= la.norm(vd); vl = (v0 + cl*vk); vl /= la.norm(vl)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)); D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(vl, ts['TL'], (0,0))
        if abs(la.det(U5[3:5,3:5])) < 1e-11: return 1e9, np.ones(17)*10.0, 0.0, 0.0, 0.0, 0.0
        s10 = nl.LAM38**np.array([ex9[0],ex9[1],0.]); sdc = nl.LAM38**np.array(ex9[2:5]); tanb = nl.LAM38**ex9[8]
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**ex9[5])*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-(nl.LAM38**ex9[6])*np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:,None]*(L5[:3,:3]-(nl.LAM38**ex9[7])*np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        sc = yt_g / (la.svd(Uc, compute_uv=False)[0] * tanb)
        YuG = (Uc * tanb) * sc; YdG = Dc * sc; YeG = Lc.conj().T * sc
        mnu_g = np.sqrt(np.maximum(evn, 0))
        kapG = Unu.conj() @ np.diag(mnu_g / mnu_g[2] * 0.05) @ Unu.conj().T
        _, _, _, YuM, YdM, YeM, kapM, _ = _run_sm_rge(g1_g, g2_g, g3_g, YuG, YdG, YeG, kapG, 1e16, MZ, True, nsteps, lam_g)
        eu, Uu = np.linalg.eigh(0.5*(YuM@YuM.conj().T+(YuM@YuM.conj().T).conj().T))
        ed, Ud = np.linalg.eigh(0.5*(YdM@YdM.conj().T+(YdM@YdM.conj().T).conj().T))
        el, Ue = np.linalg.eigh(0.5*(YeM@YeM.conj().T+(YeM@YeM.conj().T).conj().T))
        ek, UnuM = np.linalg.eigh(0.5*(kapM.conj().T@kapM+(kapM.conj().T@kapM).conj().T))
        mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vEW, np.sqrt(np.maximum(ed,0))*vEW, np.sqrt(np.maximum(el,0))*vEW, np.sqrt(np.maximum(ek,0))
        if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]: return 1e9, np.ones(17)*10., 0., 0., 0., 0.
        r21M = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
        V = Uu.conj().T @ Ud; Up = Ue.conj().T @ UnuM
        s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
        Qc = V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]); Qp = Up[0,1]*Up[1,2]*np.conj(Up[0,2])*np.conj(Up[1,1])
        J, Jp = float(np.imag(Qc)), float(np.imag(Qp))
        V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
        c13q = math.sqrt(max(1e-30, 1 - V02**2)); s12q = min(1.0, V01/c13q); s23q = min(1.0, V12/c13q)
        c12q, c23q = math.sqrt(max(1e-30, 1 - s12q**2)), math.sqrt(max(1e-30, 1 - s23q**2))
        sin_dq = max(-1.0, min(1.0, J/max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)))
        cos_dq = (V10**2 - (s12q**2*c23q**2 + c12q**2*s23q**2*V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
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
        m17, f17 = score17(f16, dckM)
        return m17, f17, dckM, dpmM, float(mD[2]), float(mL[2])

    res = {}
    # A. Tier1 (Hu=E25-18/3, Hd=E38+25/8, Hl=E25), 11p (7 exps + 3 ph + c25) directly at MZ (2-loop)
    ts_t1 = build_tensors_c0(SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj())
    r1 = least_squares(lambda p: np.log(np.maximum(eval_at_mz(ts_t1, {'38':1.,'25':p[10]}, [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10])[1], 1e-20)),
                       [-25.06,-10.72,-2.32,-8.24,8.04,9.58,3.69, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526],
                       bounds=([-40]*7+[-math.pi]*3+[0.1], [40]*7+[math.pi]*3+[1.5]), max_nfev=90, ftol=1e-7)
    p = r1.x
    m17, f17, dck, dpm, mb, mtau = eval_at_mz(ts_t1, {'38':1.,'25':p[10]}, [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], nsteps=260)
    res['Tier1_1_3_11p_at_MZ'] = {'max17_MZ_2L': round(m17,4), 'worst17': f"{NAMES17[int(np.argmax(f17))]}({np.max(f17):.3f}x)",
                                  'd_ckm_MZ': round(dck,2), 'd_pmns_MZ': round(dpm,2), 'mb_MZ': round(mb,3), 'mtau_MZ': round(mtau,3),
                                  'x7': np.round(p[:7],3).tolist(), 'a_pi': np.round(p[7:10]/math.pi,3).tolist(), 'c25': round(float(p[10]),4),
                                  'all17': {n: round(float(v), 4) for n, v in zip(NAMES17, f17)}}

    # B. 1-op (E38 + c25*E25) + G10 mode k=9 (13p) directly at MZ (2-loop)
    t38, t25 = build_tensors_c0(B_RAW['38'].conj(), B_RAW['38'].conj(), B_RAW['38'].conj()), build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())
    def ev_1op_mz(p, ns=70):
        ts = {kk: t38[kk] + p[10]*t25[kk] for kk in ('TU','TD','TL')}
        return eval_at_mz(ts, {'38':1.,'25':p[10]}, [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], (9, p[11], p[12]), ns)
    r2 = least_squares(lambda p: np.log(np.maximum(ev_1op_mz(p, 70)[1], 1e-20)),
                       [-25.5,-10.7,-3.5,-10.5,7.2,7.2,3.5, -0.6*math.pi, 0.8*math.pi, 0.2*math.pi, 0.53, -0.05, -0.02],
                       bounds=([-40]*7+[-math.pi]*3+[0.1,-1,-1], [40]*7+[math.pi]*3+[1.5,1,1]), max_nfev=90, ftol=1e-7)
    m2, f2, dck2, dpm2, mb2, mt2 = ev_1op_mz(r2.x, 260)
    res['1op_G10k9_13p_at_MZ'] = {'max17_MZ_2L': round(m2,4), 'worst17': f"{NAMES17[int(np.argmax(f2))]}({np.max(f2):.3f}x)",
                                  'd_ckm_MZ': round(dck2,2), 'd_pmns_MZ': round(dpm2,2), 'mb_MZ': round(mb2,3), 'mtau_MZ': round(mt2,3),
                                  'c25_cd_cl': np.round(r2.x[10:],4).tolist()}
    return {'worker': 'w4_direct_2loop_MZ_optimization', 'elapsed': round(time.time()-t0, 2), 'res': res}

# ==============================================================================
# WORKER 5: Algebraic compression of the 7 non-zero exponents (6 -> 3 exps)
# ==============================================================================
def w5_algebraic_anatomy_of_7_exponents():
    t0 = time.time()
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    ts = build_tensors_c0(SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj())

    def fit_law(tag, n_par, pack, x0, lo, hi):
        best = (1e9,)
        for s in range(3):
            ps = np.array(x0, float)
            if s > 0: ps += np.random.default_rng(500+s).normal(0, 0.15, len(ps))
            def ev17(p):
                ex9, a3, c25 = pack(p)
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
                if rn is None: return 1e9, np.ones(17)*10.0, 0.0
                _, f16, _, dck, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, a3, tgt_2L)
                m17, f17 = score17(f16, dck); return m17, f17, dck
            r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), np.clip(ps, lo, hi), bounds=(lo, hi), max_nfev=400)
            m17, f17, dck = ev17(r.x)
            if m17 < best[0]: best = (m17, f17, r.x, dck)
        m17, f17, p, dck = best; wi = int(np.argmax(f17))
        return {'law': tag, 'k_tot': n_par, 'max17': round(m17,4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                'd_ckm': round(dck,2), 'p': np.round(p, 3).tolist()}

    rows = [
        # 6-exp: d2=-b, d3=+b (mirror +/-b!) + a3 + c25 = 10p
        fit_law('6exp_mirror_b+a3+c25(10p)', 10, lambda p: ([p[0],p[1],p[2],-p[3],p[3],p[4],0.,0.,p[5]], p[6:9], p[9]),
                [-25,-11,-2.3, 8.1, 9.5, 3.7, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526],
                [-40,-40,-15,0,0,-5, -math.pi,-math.pi,-math.pi, 0.1], [0,0,15,20,25,15, math.pi,math.pi,math.pi, 1.2]),
        # 5-exp: s10=c10*(-9,-4,0), sdc=[-a,-b,+b], ku, tb + a3 + c25 = 9p
        fit_law('5exp_ht_mirror+a3+c25(9p)', 9, lambda p: ([-9*p[0],-4*p[0],-p[1],-p[2],p[2],p[3],0.,0.,p[4]], p[5:8], p[8]),
                [2.75, 2.3, 8.1, 9.5, 3.7, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526],
                [1.5,-5,2,0,-5, -math.pi,-math.pi,-math.pi, 0.1], [4,10,15,25,15, math.pi,math.pi,math.pi, 1.2]),
        # 4-exp: s10=c10*(-9,-4,0), sdc=[-a,-b,+b], ku=b, tb + a3 + c25 = 8p
        fit_law('4exp_ku=b+a3+c25(8p)', 8, lambda p: ([-9*p[0],-4*p[0],-p[1],-p[2],p[2],p[2],0.,0.,p[3]], p[4:7], p[7]),
                [2.75, 2.3, 8.5, 3.7, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526],
                [1.5,-5,2,-5, -math.pi,-math.pi,-math.pi, 0.1], [4,10,20,15, math.pi,math.pi,math.pi, 1.2]),
        # 3-exp: fixed s10=[-25,-11,0], sdc=[-a,-b,+b], ku=b+1.5, tb=4 + a3 + c25 = 6p
        fit_law('2exp(a,b)_fixS10(-25,-11)+a3+c25(6p)', 6, lambda p: ([-25.,-11.,-p[0],-p[1],p[1],p[1]+1.5,0.,0.,4.], p[2:5], p[5]),
                [2.3, 8.1, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526],
                [-5,2, -math.pi,-math.pi,-math.pi, 0.1], [10,15, math.pi,math.pi,math.pi, 1.2]),
    ]
    return {'worker': 'w5_algebraic_anatomy_of_7_exponents', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 6: Scale scan (SM 1e12..1e19 & MSSM tanb=3,10,30) on clean Tier1 -1/3*E18
# ==============================================================================
def w6_scale_and_MSSM_2loop_check():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    ts = build_tensors_c0(SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj())
    rows = []
    targets = [('SM_1e12', get_sm_target(1e12, True)[0]), ('SM_1e14', get_sm_target(1e14, True)[0]),
               ('SM_1e16', get_sm_target(1e16, True)[0]), ('SM_1e19', get_sm_target(1e19, True)[0]),
               ('MSSM_tb3', get_mssm_target(3.0, 1e16)), ('MSSM_tb10', get_mssm_target(10.0, 1e16)),
               ('MSSM_tb30', get_mssm_target(30.0, 1e16))]
    p0 = [-25.06,-10.72,-2.32,-8.24,8.04,9.58,3.69, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi, 0.526]
    for nm, tgt in targets:
        def ev17(p):
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[10]})
            if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
            _, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], tgt)
            m17, f17 = score17(f16, dck); return m17, f17, dck, dpm
        r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), p0,
                          bounds=([-40]*7+[-math.pi]*3+[0.1], [40]*7+[math.pi]*3+[1.5]), max_nfev=350)
        m17, f17, dck, dpm = ev17(r.x); wi = int(np.argmax(f17))
        rows.append({'scale': nm, 'max17': round(m17,4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                     'd_ckm': round(dck,2), 'tanb_exp': round(float(r.x[6]),2), 'c25': round(float(r.x[10]),4)})
    return {'worker': 'w6_scale_and_MSSM_2loop_check', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# Independent 70-digit mpmath helper supporting arbitrary U10 mode mixing
# ==============================================================================
def eval_mp70_vecs(env, Hu_8, Hd_8, Hl_8, Hnu_8, ex9, a_pi, tgt_f64, cd=0.0, cl=0.0, km=9, check_c2=True):
    import mpmath as mp
    mp.mp.dps = 70
    LAM38, SQRT70, R_mp, u_sym70 = env['LAM38'], env['SQRT70'], env['R_mp'], env['u_sym70']
    def H_ent(B8, ia, ib): return (R_mp[ia].T * B8 * R_mp[ib])[0, 0]
    def sw_r(r): return SQRT70[nl.mir_of(r, 'max_place')]
    def mw_idx(iL, iR):
        u = (u_sym70[iL] - u_sym70[iR]) / (1 - u_sym70[iL]*u_sym70[iR])
        return (1 - u) / (1 + u)

    B0 = mp.zeros(20, 20); Mss = mp.zeros(20, 20)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    for i, j, a, b, s in nl.NEU_M:
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    Me = -B0 * mp.inverse(Mss) * B0.H
    MMh = Me * Me.H
    ev20, U20 = mp.eigh(mp.matrix([[0.5*(MMh[i,j]+mp.conj(MMh[j,i])) if i!=j else mp.re(MMh[i,i]) for j in range(20)] for i in range(20)]))
    G20i = U20 * mp.diag([1 / ev20[i] for i in range(20)]) * U20.H
    G10_sub = mp.matrix([[0.5*(G20i[i,j]+mp.conj(G20i[j,i])) if i!=j else mp.re(G20i[i,i]) for j in range(10)] for i in range(10)])
    G10_inv = mp.inverse(G10_sub)
    G10 = mp.matrix([[0.5*(G10_inv[i,j]+mp.conj(G10_inv[j,i])) if i!=j else mp.re(G10_inv[i,i]) for j in range(10)] for i in range(10)])
    _, U10 = mp.eigh(G10)
    # Canonical phase alignment per column matching canon_vecs()
    cols = []
    for k in range(10):
        col = [U10[i, k] for i in range(10)]
        idx_m = max(range(10), key=lambda i: float(abs(col[i])))
        z = col[idx_m]; ph = mp.conj(z) / abs(z)
        col = [x * ph for x in col]
        nv = mp.sqrt(sum(abs(x)**2 for x in col))
        cols.append([x / nv for x in col])
    v0 = cols[0]; vk = cols[km]
    def mix_v(c):
        if c == 0: return v0
        cm = mp.mpf(c) if isinstance(c, (int, float)) else c
        w = [v0[i] + cm*vk[i] for i in range(10)]
        nw = mp.sqrt(sum(abs(x)**2 for x in w))
        return [x / nw for x in w]
    vu, vd, vl = v0, mix_v(cd), mix_v(cl)

    Pcp_i = [nl.PIDX[pr] for pr in Pcp]
    Gnu = mp.inverse(mp.matrix([[G20i[r, c] for c in Pcp_i] for r in Pcp_i]))
    evn, Unu = mp.eigh(mp.matrix([[0.5*(Gnu[i,j]+mp.conj(Gnu[j,i])) if i!=j else mp.re(Gnu[i,i]) for j in range(3)] for i in range(3)]))
    r21 = (evn[1] - evn[0]) / (evn[2] - evn[0])

    def mk70(B8, rows, cols_r, Hs, v10_v, cal=None, ru=None, is_lep=False):
        M = mp.zeros(len(rows), len(cols_r))
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = nl.INDEX[a]
            for j, b in enumerate(cols_r):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1: continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs: continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = mp.conj(v10_v[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_v[nl.PIDX[nl.P_L0[h]]]
                mw = mw_idx(ib if is_lep else ia, ia if is_lep else ib)
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * H_ent(B8, ia, ib) * sw_r(b) * mw
        return M

    au_pi, ad_pi, al_pi = a_pi
    ex = [mp.mpf(str(x)) for x in ex9]
    s10 = [LAM38**ex[0], LAM38**ex[1], mp.mpf(1)]; sdc = [LAM38**ex[2], LAM38**ex[3], LAM38**ex[4]]
    xi_u = (LAM38**ex[5]) * mp.exp(1j * mp.mpf(str(au_pi)) * mp.pi)
    xi_d = (LAM38**ex[6]) * mp.exp(1j * mp.mpf(str(ad_pi)) * mp.pi)
    xi_l = (LAM38**ex[7]) * mp.exp(1j * mp.mpf(str(al_pi)) * mp.pi)
    tb = LAM38**ex[8]

    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD); cal10 = [nl.L0[pr] for pr in P10_ORD]
    L5 = mk70(Hl_8, ec5, lm10, H_DN_ALL, vl, cal10, None, True)
    L2h = L5[3:, 3:]
    L_eff = L5[:3, :3] - xi_l * (L5[:3, 3:] * (L2h.H * mp.inverse(L2h * L2h.H)) * L5[3:, :3])
    Lc = mp.matrix([[s10[i] * L_eff[i, j] for j in range(3)] for i in range(3)])
    GL = Lc * Lc.H; evL, _ = mp.eigh(mp.matrix([[0.5*(GL[i,j]+mp.conj(GL[j,i])) if i!=j else mp.re(GL[i,i]) for j in range(3)] for i in range(3)]))
    GLR = Lc.H * Lc; _, Ue = mp.eigh(mp.matrix([[0.5*(GLR[i,j]+mp.conj(GLR[j,i])) if i!=j else mp.re(GLR[i,i]) for j in range(3)] for i in range(3)]))
    mL = [mp.sqrt(evL[i]) for i in range(3)]

    def eval_col(ci):
        qu5 = nl.get_pl(nl.d8['QUc'][ci], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][ci], Pc + list(P0))
        qd5 = nl.get_pl(nl.d8['QDc'][ci], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][ci], P10_ORD)
        U5 = mk70(Hu_8, qu5, uc5, H_UP_ALL, vu); D5 = mk70(Hd_8, qd5, dc10, H_DN_ALL, vd, None, qu5)
        U22 = U5[3:, 3:]; U_eff = U5[:3, :3] - xi_u * (U5[:3, 3:] * mp.inverse(U22) * U5[3:, :3])
        D2h = D5[3:, 3:]; D_eff = D5[:3, :3] - xi_d * (D5[:3, 3:] * (D2h.H * mp.inverse(D2h * D2h.H)) * D5[3:, :3])
        Uc = mp.matrix([[s10[i]*s10[j]*U_eff[i, j] for j in range(3)] for i in range(3)])
        Dc = mp.matrix([[s10[i]*sdc[j]*D_eff[i, j] for j in range(3)] for i in range(3)])
        GU = Uc*Uc.H; GD = Dc*Dc.H
        evU, UU = mp.eigh(mp.matrix([[0.5*(GU[i,j]+mp.conj(GU[j,i])) if i!=j else mp.re(GU[i,i]) for j in range(3)] for i in range(3)]))
        evD, UD = mp.eigh(mp.matrix([[0.5*(GD[i,j]+mp.conj(GD[j,i])) if i!=j else mp.re(GD[i,i]) for j in range(3)] for i in range(3)]))
        mU = [mp.sqrt(evU[i]) * tb for i in range(3)]; mD = [mp.sqrt(evD[i]) for i in range(3)]
        V = UU.H * UD; Up = Ue.H * Unu
        s13 = abs(Up[0, 2])**2; c13 = 1 - s13
        Q_c = V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1]); Q_p = Up[0,1]*Up[1,2]*mp.conj(Up[0,2])*mp.conj(Up[1,1])
        J_s, J_p = mp.im(Q_c), mp.im(Q_p)
        V01, V12, V02, V10 = abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(V[1,0])
        c13q = mp.sqrt(1 - V02**2); s12q = V01/c13q; c12q = mp.sqrt(1 - s12q**2); s23q = V12/c13q; c23q = mp.sqrt(1 - s23q**2)
        cos_dq = (V10**2 - (s12q**2*c23q**2 + c12q**2*s23q**2*V02**2)) / (2*s12q*c12q*s23q*c23q*V02)
        d_ckm = float(mp.atan2(J_s / (s12q*c12q*s23q*c23q*c13q*c13q*V02), cos_dq) * 180 / mp.pi)
        d_pmns = float(mp.atan2(J_p, mp.re(Q_p)) * 180 / mp.pi)
        preds = [mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                 mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J_s),
                 abs(Up[0,1])**2/c13, abs(Up[1,2])**2/c13, s13, r21]
        return preds, J_s, d_ckm, d_pmns

    p0_70, Js0, dc0, dp0 = eval_col(0)
    col_inv = None
    if check_c2:
        p2_70, _, _, _ = eval_col(2)
        col_inv = mp.nstr(max(abs(a-b)/max(abs(a), mp.mpf('1e-30')) for a, b in zip(p0_70, p2_70)), 6)
    facs70 = [max(float(p0_70[i])/tgt_f64[i], tgt_f64[i]/float(p0_70[i])) for i in range(16)]
    m17_70, _ = score17(np.array(facs70), dc0)
    return p0_70, facs70, round(m17_70, 5), round(dc0, 5), round(dp0, 5), mp.nstr(Js0, 35), col_inv

# ==============================================================================
# WORKER 7 & 8: 70-digit certification of BOTH 1.012x Tier1(-1/3) and 1-op+G10_k9
# ==============================================================================
def w7_mp70_certify_tier1_minus_third_1p012():
    t0 = time.time()
    import mpmath as mp
    from sims.run2050.run import build_mp70_env
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    c25 = 17.0 / 32.0
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    Hu, Hd, Hl = SYM_POOL['E25-18/3'].conj(), SYM_POOL['E38+25/8'].conj(), SYM_POOL['E25'].conj()
    ts = build_tensors_c0(Hu, Hd, Hl)
    p0 = [-25.06,-10.72,-2.32,-8.24,8.04,9.58,3.69, -0.53*math.pi, 0.37*math.pi, 0.15*math.pi]
    r = least_squares(lambda p: np.log(np.maximum(score17(eval_from_tensors(
        ts, rn[0], rn[1], rn[2], [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], tgt_2L)[1],
        eval_from_tensors(ts, rn[0], rn[1], rn[2], [p[0],p[1],p[2],p[3],p[4],p[5],0.,0.,p[6]], p[7:10], tgt_2L)[3])[1], 1e-20)),
        p0, bounds=([-40]*7+[-math.pi]*3, [40]*7+[math.pi]*3), max_nfev=400)
    ex9 = [round(float(r.x[i]), 6) for i in range(6)] + [0.0, 0.0, round(float(r.x[6]), 6)]
    a_pi = [round(float(r.x[i])/math.pi, 6) for i in range(7, 10)]
    _, f16_f, p16_f, dck_f, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, [v*math.pi for v in a_pi], tgt_2L)
    m17_f, _ = score17(f16_f, dck_f)

    env = build_mp70_env()
    mp.mp.dps = 70
    c = lambda M: mp.matrix([[mp.conj(M[i,j]) for j in range(8)] for i in range(8)])
    B8 = env['B8_SYM']
    Hu_m = c(B8['25'] - (mp.mpf(1)/3)*B8['18']); Hd_m = c(B8['38'] + (mp.mpf(1)/8)*B8['25'])
    Hl_m = c(B8['25']); Hnu_m = c(B8['38'] + (mp.mpf(17)/32)*B8['25'])
    p70, facs70, m17_70, dc70, dp70, Js70, col_inv = eval_mp70_vecs(env, Hu_m, Hd_m, Hl_m, Hnu_m, ex9, a_pi, tgt_2L)
    rel_diff = max(abs(float(p70[i]) - p16_f[i]) / max(abs(p16_f[i]), 1e-30) for i in range(16))
    return {'worker': 'w7_mp70_certify_tier1_minus_third_1p012', 'elapsed': round(time.time()-t0, 2),
            'max17_f64': round(m17_f, 5), 'max17_mp70': m17_70, 'max_rel_diff_mp70_vs_f64': f"{rel_diff:.2e}",
            'color_rel_diff_70dps': col_inv, 'd_ckm_deg': dc70, 'd_pmns_deg': dp70, 'J_ckm_35dps': Js70,
            'preds_30dps': {nl.NAMES16[i]: mp.nstr(p70[i], 30) for i in (0, 2, 4, 8, 11, 13, 15)}}

def w8_mp70_certify_1op_G10_k9_1p022():
    t0 = time.time()
    import mpmath as mp
    from sims.run2050.run import build_mp70_env
    tgt_2L, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    t38, t25 = build_tensors_c0(B_RAW['38'].conj(), B_RAW['38'].conj(), B_RAW['38'].conj()), build_tensors_c0(B_RAW['25'].conj(), B_RAW['25'].conj(), B_RAW['25'].conj())
    c25 = 17.0 / 32.0
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    ts = {kk: t38[kk] + c25*t25[kk] for kk in ('TU', 'TD', 'TL')}
    p0 = [-26,-11,-4,-11,7,7,-1,-1,4, -0.6*math.pi, 0.8*math.pi, 0.2*math.pi, -0.055, -0.023]
    def ev17(p):
        _, f16, pr, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], p[:9], p[9:12], tgt_2L, (9, p[12], p[13]))
        m17, f17 = score17(f16, dck); return m17, f17, pr, dck
    r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), p0,
                      bounds=([-40]*9+[-math.pi]*3+[-2,-2], [40]*9+[math.pi]*3+[2,2]), max_nfev=450)
    ex9 = [round(float(v), 6) for v in r.x[:9]]
    a_pi = [round(float(v)/math.pi, 6) for v in r.x[9:12]]
    cd, cl = round(float(r.x[12]), 6), round(float(r.x[13]), 6)
    m17_f, _, p16_f, dck_f = ev17(list(ex9) + [v*math.pi for v in a_pi] + [cd, cl])

    env = build_mp70_env()
    mp.mp.dps = 70
    B8 = env['B8_SYM']
    H_m = mp.matrix([[mp.conj(B8['38'][i,j] + (mp.mpf(17)/32)*B8['25'][i,j]) for j in range(8)] for i in range(8)])
    p70, facs70, m17_70, dc70, dp70, Js70, col_inv = eval_mp70_vecs(env, H_m, H_m, H_m, H_m, ex9, a_pi, tgt_2L, cd=cd, cl=cl, km=9)
    rel_diff = max(abs(float(p70[i]) - p16_f[i]) / max(abs(p16_f[i]), 1e-30) for i in range(16))
    return {'worker': 'w8_mp70_certify_1op_G10_k9_1p022', 'elapsed': round(time.time()-t0, 2),
            'max17_f64': round(m17_f, 5), 'max17_mp70': m17_70, 'max_rel_diff_mp70_vs_f64': f"{rel_diff:.2e}",
            'color_rel_diff_70dps': col_inv, 'cd_cl': [cd, cl], 'd_ckm_deg': dc70, 'd_pmns_deg': dp70, 'J_ckm_35dps': Js70}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_tier1_minus_third_clean_10p_and_0dial, w2_single_op_G10_k9_deep_dive,
               w3_tier1_minus_third_plus_G10_k9_to_1p000, w4_direct_2loop_MZ_optimization,
               w5_algebraic_anatomy_of_7_exponents, w6_scale_and_MSSM_2loop_check,
               w7_mp70_certify_tier1_minus_third_1p012, w8_mp70_certify_1op_G10_k9_1p022]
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
