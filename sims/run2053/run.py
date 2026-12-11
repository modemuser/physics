"""Run 2053: Round 3 tight loop — E16 & 7+1 anatomy, (Hu,Hd,Hl) 17-obs push to 1.00x, 7-nonzero-exp law, 0-dial ints, 2-loop SM RGE, 70-dps check."""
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
from physics import e8, spacetime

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

def build_E16():
    C16 = np.array(spacetime.cartan(16), dtype=np.float64)
    M16 = nl.pl.cox_f(C16, nl.pl.std_ord(16))
    ev, V = np.linalg.eig(M16)
    lam16 = float(max(ev.real))
    umask = np.abs(np.abs(ev) - 1.0) < 1e-6
    cols = []
    for k in np.where(umask)[0]:
        cols.append(V[:, k].real); cols.append(V[:, k].imag)
    U, S, _ = la.svd(np.column_stack(cols), full_matrices=False)
    B = U[:, S > 1e-7].T
    PR16 = B.T @ la.inv(B @ C16 @ B.T) @ B @ C16
    ang = np.angle(ev)
    eigJ = np.where(umask & (np.abs(np.sin(ang)) > 1e-6), 1j * np.sign(np.sin(ang)), 0.0)
    J16 = (V @ np.diag(eigJ) @ la.inv(V)).real
    Q16 = (C16 @ PR16)[:8, :8]
    Q16_J = (C16 @ J16 @ PR16)[:8, :8]
    assert np.allclose(Q16, Q16.T, atol=1e-7), np.max(np.abs(Q16 - Q16.T))
    assert np.allclose(Q16_J, -Q16_J.T, atol=1e-7), np.max(np.abs(Q16_J + Q16_J.T))
    H16 = sym_op(nl.R_ARR @ (Q16 + 1j * Q16_J) @ nl.R_ARR.T)
    return lam16, H16

LAM16, H16_RAW = build_E16()

B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13', '13_J13'), ('18', '18_J18'), ('25', '25_J25'), ('38', 'K8inv'))}
B_RAW['12'] = sym_op(nl.H_BASE['Q12'])
B_RAW['14'] = sym_op(nl.H_BASE['Q14'])
B_RAW['16'] = H16_RAW
B_RAW['I'] = sym_op(nl.H_BASE['I'])

SYM_POOL = {
    'E12': B_RAW['12'], 'E13': B_RAW['13'], 'E16': B_RAW['16'], 'E18': B_RAW['18'],
    'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E38+25/8': B_RAW['38'] + 0.125 * B_RAW['25'],
    'E38+25/4': B_RAW['38'] + 0.25 * B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5 * B_RAW['25'],
    'E38+9/16*25': B_RAW['38'] + (9.0 / 16.0) * B_RAW['25'],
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

def precompute_neu_basis(keys=('38', '25', '18', '16', '13', '12')):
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

def eval_from_tensors(ts, U10, Unu, r21, ex9, a3, tgt, mode_mix=(0, 0.0, 0.0), base=nl.LAM38):
    v0 = U10[:, 0]
    k_m, cd, cl = mode_mix
    vk = U10[:, k_m] if k_m > 0 else v0
    vd = (v0 + cd * vk); vd /= la.norm(vd)
    vl = (v0 + cl * vk); vl /= la.norm(vl)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return 1e9, np.ones(16)*1e9, np.zeros(16), 0.0, 0.0
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(vl, ts['TL'], (0, 0))
    s10 = base**np.array([ex9[0], ex9[1], 0.0]); sdc = base**np.array(ex9[2:5])
    Uc = (s10[:, None]*s10[None, :])*(U5[:3, :3] - (base**ex9[5])*np.exp(1j*a3[0])*U5[:3, 3:5]@la.inv(U5[3:5, 3:5])@U5[3:5, :3])
    Dc = (s10[:, None]*sdc[None, :])*(D5[:3, :3] - (base**ex9[6])*np.exp(1j*a3[1])*D5[:3, 3:]@la.pinv(D5[3:, 3:])@D5[3:, :3])
    Lc = s10[:, None]*(L5[:3, :3] - (base**ex9[7])*np.exp(1j*a3[2])*L5[:3, 3:]@la.pinv(L5[3:, 3:])@L5[3:, :3])
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, base**ex9[8])

def score17(f16, dck, dck_ref=DCK_REF):
    fd = max(dck / dck_ref, dck_ref / dck) if dck > 5.0 else 10.0
    f17 = np.append(f16, fd)
    return float(np.max(f17)), f17

# 1-loop & 2-loop SM RGE helpers
def _ckm_pdg(Vus, Vcb, Vub, delta):
    s13, s12, s23 = Vub, Vus / math.sqrt(1 - Vub**2), Vcb / math.sqrt(1 - Vub**2)
    c12, c23, c13 = math.sqrt(1 - s12**2), math.sqrt(1 - s23**2), math.sqrt(1 - s13**2)
    e = np.exp(1j * delta)
    return np.array([
        [c12*c13, s12*c13, s13*np.conj(e)],
        [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
        [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]
    ], np.complex128)

def _run_sm_rge(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, two_loop=True, nsteps=250, lamH=0.129):
    """SM 1-loop or 2-loop RGE (lamH in V = +lamH |H|^4 convention so mH^2 = 2 lamH v_246^2 => lamH(MZ)~0.129)."""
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

def get_sm_target(mu=1e16, two_loop=False):
    MZ, vEW = 91.1876, 174.104; MZ_M = nl.pl.MZ_MASSES
    V0 = _ckm_pdg(nl.pl.PDG_CKM['Vus'], nl.pl.PDG_CKM['Vcb'], nl.pl.PDG_CKM['Vub'], 1.144)
    U0 = _ckm_pdg(math.sqrt(0.307*(1-0.0217)), math.sqrt(0.533*(1-0.0217)), math.sqrt(0.0217), -math.pi/2)
    Yu0 = np.diag([MZ_M['u'], MZ_M['c'], MZ_M['t']]) / (vEW * 1000.0)
    Yd0 = V0 @ (np.diag([MZ_M['d'], MZ_M['s'], MZ_M['b']]) / (vEW * 1000.0))
    Ye0 = np.diag([MZ_M['e'], MZ_M['mu'], MZ_M['tau']]) / (vEW * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + 7.42e-5), math.sqrt(0.001**2 + 2.465e-3)])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T
    g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_sm_rge(math.sqrt(5/3)*0.3574, 0.6518, 1.217, Yu0, Yd0, Ye0, kap0, MZ, mu, two_loop, 280)
    eu, Uu = np.linalg.eigh(0.5*(Yu@Yu.conj().T+(Yu@Yu.conj().T).conj().T))
    ed, Ud = np.linalg.eigh(0.5*(Yd@Yd.conj().T+(Yd@Yd.conj().T).conj().T))
    el, Ue = np.linalg.eigh(0.5*(Ye@Ye.conj().T+(Ye@Ye.conj().T).conj().T))
    ek, Unu = np.linalg.eigh(0.5*(kap.conj().T@kap+(kap.conj().T@kap).conj().T))
    mU, mD, mL, mnu = np.sqrt(np.maximum(eu,0))*vEW, np.sqrt(np.maximum(ed,0))*vEW, np.sqrt(np.maximum(el,0))*vEW, np.sqrt(np.maximum(ek,0))
    r21 = float((mnu[1]**2 - mnu[0]**2)/max(1e-40, mnu[2]**2 - mnu[0]**2))
    V = Uu.conj().T @ Ud; Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1 - s13)
    J = abs(float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
    tgt = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                    mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), J,
                    float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])
    return tgt, (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0])), (float(mU[2]), float(mD[2]), float(mL[2]))

# ==============================================================================
# WORKER 1: E16 & 7+1 tower anatomy
# ==============================================================================
def w1_e16_and_7p1_tower_anatomy():
    t0 = time.time()
    lam16_err = abs(LAM16 - nl.LAMS[16])
    assert lam16_err < 1e-8, lam16_err
    B0s, Msss = precompute_neu_basis(('38', '25', '16', '18'))
    H = lambda k: SYM_POOL[k].conj()
    # Rescale 1.0494x Tier1 exponents into LAM16 basis
    x38 = np.array([-24.94, -10.72, -1.86, -8.94, 8.71, 9.41, -0.61, 0.40, 3.62])
    ln_ratio = math.log(nl.LAM38) / math.log(LAM16)
    x16 = x38 * ln_ratio

    # Test E16 universally & as perturbations on Tier1
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 0.5})
    results = {'lam16': round(LAM16, 8), 'ln38_over_ln16': round(ln_ratio, 5),
               'x38_17obs': x38.tolist(), 'x16_17obs': np.round(x16, 3).tolist()}
    # Universal E16
    rn16 = neu_solve_from_basis(B0s, Msss, {'16': 1.0})
    if rn16 is None: results['univ_E16'] = 'nu_singular'
    else:
        b16 = build_blk_c0(H('E16'), H('E16'), H('E16'), rn16[0][:,0])
        results['univ_E16'] = 'u_singular' if b16 is None else 'ok'
    # E16 perturbations on Tier1 (c in {-0.25, -0.125, +0.125, +0.25}) scored on 17 obs
    tgt16, _, _ = get_sm_target(1e16, False)
    perts = []
    for sec in ('u', 'd', 'l', 'nu'):
        for c in (-0.25, -0.125, 0.125, 0.25):
            Hu = (SYM_POOL['E25-18/4'] + (c*B_RAW['16'] if sec=='u' else 0)).conj()
            Hd = (SYM_POOL['E38+25/8'] + (c*B_RAW['16'] if sec=='d' else 0)).conj()
            Hl = (SYM_POOL['E25'] + (c*B_RAW['16'] if sec=='l' else 0)).conj()
            w_nu = {'38': 1.0, '25': 0.52, '16': (c if sec=='nu' else 0.0)}
            rn = neu_solve_from_basis(B0s, Msss, w_nu)
            if rn is None: continue
            ts = build_tensors_c0(Hu, Hd, Hl)
            def ev17(p):
                _, f16, _, dck, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], p[:9], p[9:12], tgt16)
                return score17(f16, dck)
            p0 = list(x38) + [-0.555*math.pi, -0.109*math.pi, 0.133*math.pi]
            r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), p0,
                              bounds=([-40]*9+[-math.pi]*3, [40]*9+[math.pi]*3), max_nfev=250)
            m17, f17 = ev17(r.x); wi = int(np.argmax(f17))
            perts.append((round(m17, 4), f"{sec}+{c}*E16", f"{NAMES17[wi]}({f17[wi]:.3f}x)"))
    perts.sort()
    results['top8_E16_perts_17obs'] = perts[:8]
    return {'worker': 'w1_e16_and_7p1_tower_anatomy', 'elapsed': round(time.time()-t0, 2), 'res': results}

# ==============================================================================
# WORKER 2: Scan clean rational (Hu, Hd, Hl) 2-term tower blends on 17 obs
# ==============================================================================
def w2_optimize_Hu_Hd_Hl_blends_17obs():
    t0 = time.time()
    tgt16, _, _ = get_sm_target(1e16, False)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    rn_nu = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': 17.0/32.0})
    v0, Unu, r21 = rn_nu[0][:, 0], rn_nu[1], rn_nu[2]
    x_init = [-24.94, -10.72, -1.86, -8.94, 8.71, 9.41, -0.61, 0.40, 3.62, -0.555*math.pi, -0.109*math.pi, 0.133*math.pi]

    # Precompute 3x3 blocks for individual basis ops under v0!
    ops_k = ('12', '13', '16', '18', '25', '38')
    U5s = {k: mk_m(B_RAW[k].conj(), nl.get_pl(nl.d8['QUc'][0], Pc+list(P0)), nl.get_pl(nl.d8['UCc'][0], Pc+list(P0)), H_UP_ALL, v0) for k in ops_k}
    D5s = {k: mk_m(B_RAW[k].conj(), nl.get_pl(nl.d8['QDc'][0], Pc+list(P0)), nl.get_pl(nl.d8['DCc'][0], P10_ORD), H_DN_ALL, v0, 'N_sym', None, nl.get_pl(nl.d8['QUc'][0], Pc+list(P0))) for k in ops_k}
    L5s = {k: mk_m(B_RAW[k].conj(), nl.get_pl(nl.d8['EC'], Pc+list(P0)), nl.get_pl(nl.d8['LM'], P10_ORD), H_DN_ALL, v0, 'N_sym', [nl.L0[pr] for pr in P10_ORD], None, True) for k in ops_k}

    def eval_choice(hu_tag, Hu5, hd_tag, Hd5, hl_tag, Hl5, nfev=140):
        if abs(la.det(Hu5[3:5, 3:5])) < 1e-11: return None
        blk = dict(U3=Hu5[:3,:3], Uss=Hu5[:3,3:5]@la.inv(Hu5[3:5,3:5])@Hu5[3:5,:3],
                   D=dict(M33=Hd5[:3,:3], M_sch=Hd5[:3,3:]@la.pinv(Hd5[3:,3:])@Hd5[3:,:3]),
                   L=dict(M33=Hl5[:3,:3], M_sch=Hl5[:3,3:]@la.pinv(Hl5[3:,3:])@Hl5[3:,:3]))
        def ev17(p):
            _, f16, _, dck, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                           (nl.LAM38**p[5])*np.exp(1j*p[9]), (nl.LAM38**p[6])*np.exp(1j*p[10]),
                                           (nl.LAM38**p[7])*np.exp(1j*p[11]), tgt16, nl.LAM38**p[8])
            return score17(f16, dck)
        r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), x_init, bounds=([-40]*9+[-math.pi]*3, [40]*9+[math.pi]*3), max_nfev=nfev)
        m17, f17 = ev17(r.x); wi = int(np.argmax(f17))
        return (round(m17, 4), hu_tag, hd_tag, hl_tag, f"{NAMES17[wi]}({f17[wi]:.3f}x)", np.round(r.x[:9], 2).tolist())

    # Fast 1-sector scans first around Tier1 baseline (Hu0='25-0.25*18', Hd0='38+0.125*25', Hl0='25')
    Hu0 = U5s['25'] - 0.25*U5s['18']; Hd0 = D5s['38'] + 0.125*D5s['25']; Hl0 = L5s['25']
    hu_hits = []; hd_hits = []; hl_hits = []
    for k in ('12', '13', '16', '18', '38'):
        for c in (-0.5, -0.375, -0.25, -0.125, 0.125, 0.25, 0.375, 0.5):
            r = eval_choice(f"25+{c}*{k}", U5s['25']+c*U5s[k], "38+0.125*25", Hd0, "25", Hl0, 120)
            if r: hu_hits.append(r)
    for k in ('12', '13', '16', '18', '25'):
        for c in (-0.375, -0.25, -0.125, 0.125, 0.25, 0.375, 0.5):
            r = eval_choice("25-0.25*18", Hu0, f"38+{c}*{k}", D5s['38']+c*D5s[k], "25", Hl0, 120)
            if r: hd_hits.append(r)
    for k in ('12', '13', '16', '18', '38'):
        for c in (-0.375, -0.25, -0.125, 0.125, 0.25, 0.375, 0.5):
            r = eval_choice("25-0.25*18", Hu0, "38+0.125*25", Hd0, f"25+{c}*{k}", L5s['25']+c*L5s[k], 120)
            if r: hl_hits.append(r)
    hu_hits.sort(); hd_hits.sort(); hl_hits.sort()
    # Combine top 3 of each sector jointly!
    joint_hits = []
    for _, hut, _, _, _, _ in hu_hits[:3]:
        k_u, c_u = hut.split('+')[1].split('*') if '+' in hut else ('18', '0')
        Hu5 = U5s['25'] + float(c_u.split('*')[0] if False else hut.split('+')[1].split('*')[0])*U5s[hut.split('*')[1]]
        for _, _, hdt, _, _, _ in hd_hits[:3]:
            c_d, k_d = hdt.split('+')[1].split('*'); Hd5 = D5s['38'] + float(c_d)*D5s[k_d]
            for _, _, _, hlt, _, _ in hl_hits[:3]:
                c_l, k_l = hlt.split('+')[1].split('*'); Hl5 = L5s['25'] + float(c_l)*L5s[k_l]
                rj = eval_choice(hut, Hu5, hdt, Hd5, hlt, Hl5, 350)
                if rj: joint_hits.append(rj)
    joint_hits.sort()
    return {'worker': 'w2_optimize_Hu_Hd_Hl_blends_17obs', 'elapsed': round(time.time()-t0, 2),
            'top4_Hu': hu_hits[:4], 'top4_Hd': hd_hits[:4], 'top4_Hl': hl_hits[:4], 'top8_joint_17obs': joint_hits[:8]}

# ==============================================================================
# WORKER 3: 7-nonzero exponents (xi_d=xi_l=pure phase) & 5-exp line on 16/17 obs
# ==============================================================================
def w3_7nonzero_exponents_clean_10p_to_1p0():
    t0 = time.time()
    tgt_g = TGTS['GUT_SM']; tgt_16, _, _ = get_sm_target(1e16, False)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    H = lambda k: SYM_POOL[k].conj()
    ts = build_tensors_c0(H('E25-18/4'), H('E38+25/8'), H('E25'))

    def run_cfg(tag, n_par, pack_fn, xinit, lo, hi, tgt, use_17=True, base=nl.LAM38):
        best = (1e9,)
        for s in range(4):
            ps = np.array(xinit, float)
            if s > 0: ps += np.random.default_rng(300+s).normal(0, 0.2, len(ps))
            def ev(p):
                ex9, a3, c25 = pack_fn(p)
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
                if rn is None: return 1e9, np.ones(17 if use_17 else 16)*10.0, 0.0, 0.0
                m16, f16, _, dck, dpm = eval_from_tensors(ts, rn[0], rn[1], rn[2], ex9, a3, tgt, (0,0,0), base)
                if use_17:
                    m, f = score17(f16, dck); return m, f, dck, dpm
                return m16, f16, dck, dpm
            r = least_squares(lambda p: np.log(np.maximum(ev(p)[1], 1e-20)), np.clip(ps, lo, hi), bounds=(lo, hi), max_nfev=450)
            m, f, dck, dpm = ev(r.x)
            if m < best[0]: best = (m, f, r.x, dck, dpm)
        m, f, p, dck, dpm = best; wi = int(np.argmax(f))
        nm_list = NAMES17 if use_17 else nl.NAMES16
        return {'cfg': tag, 'k': n_par, 'max': round(m, 4), 'worst': f"{nm_list[wi]}({f[wi]:.3f}x)",
                'd_ckm': round(dck, 2), 'd_pmns': round(dpm, 2), 'params': np.round(p, 3).tolist()}

    rows = []
    # A. 7 non-zero exps + 3 phases (10p, fixed c25=9/16) vs + c25 (11p), xi_d_exp = xi_l_exp = 0
    p7 = lambda p: ([p[0],p[1],p[2],p[3],p[4],p[5],0.0,0.0,p[6]], p[7:10], p[10] if len(p)>10 else 0.5625)
    x7_10 = [-25,-11,-2,-9,9,9,4, -0.55*math.pi, -0.1*math.pi, 0.13*math.pi]
    lo7 = [-40]*2 + [-25]*3 + [0, -5] + [-math.pi]*3; hi7 = [0]*2 + [25]*3 + [25, 15] + [math.pi]*3
    rows.append(run_cfg('7exp+3ph(10p,c25=9/16)_16obs', 10, p7, x7_10, lo7, hi7, tgt_16, False))
    rows.append(run_cfg('7exp+3ph(10p,c25=9/16)_17obs', 10, p7, x7_10, lo7, hi7, tgt_16, True))
    rows.append(run_cfg('7exp+3ph+c25(11p)_16obs', 11, p7, x7_10+[0.52], lo7+[0.1], hi7+[1.2], tgt_16, False))
    rows.append(run_cfg('7exp+3ph+c25(11p)_17obs', 11, p7, x7_10+[0.52], lo7+[0.1], hi7+[1.2], tgt_16, True))
    # Same in LAM16 basis
    r_16 = math.log(nl.LAM38)/math.log(LAM16)
    rows.append(run_cfg('7exp+3ph+c25(11p,LAM16)_17obs', 11, p7, [v*r_16 for v in x7_10[:7]]+x7_10[7:]+[0.52],
                        [v*r_16 for v in lo7[:7]]+lo7[7:]+[0.1], [v*r_16 for v in hi7[:7]]+hi7[7:]+[1.2], tgt_16, True, LAM16))
    # B. Ultra-clean 5-exp line + 3 phases + c25 (9p): s10=c10*(-9,-4,0), sdc=[-a,-b,+b], xi=[+b,0,0], tanb=tb -> (c10, a, b, tb, a3, c25)
    p5 = lambda p: ([-9*p[0], -4*p[0], -p[1], -p[2], p[2], p[2], 0.0, 0.0, p[3]], p[4:7], p[7])
    rows.append(run_cfg('5exp_line+3ph+c25(8p)_17obs', 8, p5, [2.78, 1.9, 9.0, 3.7, -0.55*math.pi, -0.1*math.pi, 0.13*math.pi, 0.52],
                        [1.5,-5,4,0,-math.pi,-math.pi,-math.pi,0.1], [4,10,15,10,math.pi,math.pi,math.pi,1.2], tgt_16, True))
    return {'worker': 'w3_7nonzero_exponents_clean_10p_to_1p0', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 4: Pure integer & half-integer 0-dial winners on 16 & 17 obs
# ==============================================================================
def w4_pure_integer_exponents_below_1p05():
    t0 = time.time()
    tgt_16, _, _ = get_sm_target(1e16, False)
    B0s, Msss = precompute_neu_basis(('38', '25'))
    c25_grid = [('1/2', 0.5), ('17/32', 17/32), ('9/16', 9/16)]
    op_sets = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25'),
        ('Tier1_d25_4', 'E25-18/4', 'E38+25/4', 'E25'),
    ]
    ph_grid = [(-1/2, 0, 1/2), (-1/2, -1/12, 1/8), (-1/2, -1/8, 1/8), (-7/12, -1/12, 1/8), (-5/8, -1/12, 1/8), (-1/2, 0, 1/6)]
    int_hits = []; half_hits = []
    for otag, mu, md, ml in op_sets:
        Hu, Hd, Hl = SYM_POOL[mu].conj(), SYM_POOL[md].conj(), SYM_POOL[ml].conj()
        for ctag, c25 in c25_grid:
            rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
            blk = build_blk_c0(Hu, Hd, Hl, rn[0][:, 0])
            for au, ad, al in ph_grid:
                zu, zd, zl = np.exp(1j*au*math.pi), np.exp(1j*ad*math.pi), np.exp(1j*al*math.pi)
                for step, bucket in ((1.0, int_hits), (0.5, half_hits)):
                    for x0 in ([-25,-11,-2,-9,9,9,-1,0,4], [-25,-11,-3,-9,8,9,0,0,3]):
                        cur = list(x0)
                        bm16, bf, _, bdck, bdpm = eval_blk16(blk, rn[1], rn[2], nl.LAM38**np.array([cur[0],cur[1],0.],float),
                                                             nl.LAM38**np.array(cur[2:5],float), (nl.LAM38**cur[5])*zu,
                                                             (nl.LAM38**cur[6])*zd, (nl.LAM38**cur[7])*zl, tgt_16, nl.LAM38**cur[8])
                        bm17, _ = score17(bf, bdck)
                        for _ in range(6):
                            imp = False
                            for j in range(9):
                                for dv in (-step, step):
                                    c = list(cur); c[j] += dv
                                    m16, f16, _, dck, dpm = eval_blk16(blk, rn[1], rn[2], nl.LAM38**np.array([c[0],c[1],0.],float),
                                                                       nl.LAM38**np.array(c[2:5],float), (nl.LAM38**c[5])*zu,
                                                                       (nl.LAM38**c[6])*zd, (nl.LAM38**c[7])*zl, tgt_16, nl.LAM38**c[8])
                                    m17, _ = score17(f16, dck)
                                    if m17 < bm17 - 1e-6: bm17, bm16, cur, bdck, bdpm, imp = m17, m16, c, dck, dpm, True
                            if not imp: break
                        bucket.append((round(bm17,4), round(bm16,4), f"{otag}/{ctag}", [round(au,3),round(ad,3),round(al,3)], round(bdck,1), round(bdpm,1), cur))
    int_hits.sort(); half_hits.sort()
    return {'worker': 'w4_pure_integer_exponents_below_1p05', 'elapsed': round(time.time()-t0, 2),
            'top5_int_17obs': int_hits[:5], 'top5_half_17obs': half_hits[:5]}

# ==============================================================================
# WORKER 5: 2-loop SM RGE exact threshold & MZ scores
# ==============================================================================
def w5_2loop_SM_RGE_exact_threshold():
    t0 = time.time()
    MZ, vEW = 91.1876, 174.104
    t16_1, g16_1, m16_1 = get_sm_target(1e16, False)
    t16_2, g16_2, m16_2 = get_sm_target(1e16, True)
    # Sanity checks on 2-loop SM at 1e16
    assert 50.0 < m16_2[0] < 120.0, m16_2
    assert 1.1 < t16_2[7] < 2.2, t16_2
    assert 0.45 < g16_2[2] < 0.60, g16_2
    rel_1vs2 = {n: round(float((b/a - 1)*100), 2) for n, a, b in zip(nl.NAMES16, t16_1, t16_2)}
    assert max(abs(v) for v in rel_1vs2.values()) < 10.0, rel_1vs2

    # Run Tier1 exact candidates DOWN from 1e16 -> MZ under 2-loop SM RGEs!
    H = lambda k: SYM_POOL[k].conj()
    B0s, Msss = precompute_neu_basis(('38', '25', '18'))
    g1_g, g2_g, g3_g, lam_g, yt_g = g16_2
    cases = [
        ('Tier1_int_1.1444', {'38':1.,'25':0.5}, [-25,-11,-3,-9,8,9,0,0,3], (-0.5, 0.0, 0.5)),
        ('Tier1_0dial_1.0931', {'38':1.,'25':9/16}, [-25,-10.5,-1.5,-9,9,9.5,-1,0,4], (-7/12, -1/12, 1/8)),
        ('Tier1_14p_1.026', {'38':1.,'25':0.524,'18':0.0059}, [-25.19,-10.85,-2.09,-8.97,8.80,8.73,-0.71,-0.24,4.26], (-0.556,-0.057,0.182)),
        ('Tier1_17obs14p', {'38':1.,'25':0.518,'18':0.008}, [-24.94,-10.72,-1.86,-8.94,8.71,9.41,-0.61,0.40,3.62], (-0.555,-0.109,0.133)),
    ]
    mz_scores = {}
    for nm, w_nu, ex, a_pi in cases:
        rn = neu_solve_from_basis(B0s, Msss, w_nu)
        U10, Unu, _, evn = rn
        blk = build_blk_c0(H('E25-18/4'), H('E38+25/8'), H('E25'), U10[:,0])
        s10 = nl.LAM38**np.array([ex[0], ex[1], 0.], float); sdc = nl.LAM38**np.array(ex[2:5], float)
        tanb = nl.LAM38**ex[8]
        Uc = (s10[:,None]*s10[None,:])*(blk['U3']-(nl.LAM38**ex[5])*np.exp(1j*a_pi[0]*math.pi)*blk['Uss'])
        Dc = (s10[:,None]*sdc[None,:])*(blk['D']['M33']-(nl.LAM38**ex[6])*np.exp(1j*a_pi[1]*math.pi)*blk['D']['M_sch'])
        Lc = s10[:,None]*(blk['L']['M33']-(nl.LAM38**ex[7])*np.exp(1j*a_pi[2]*math.pi)*blk['L']['M_sch'])
        sc = yt_g / (la.svd(Uc, compute_uv=False)[0] * tanb)
        YuG = (Uc * tanb) * sc; YdG = Dc * sc; YeG = Lc.conj().T * sc
        mnu_g = np.sqrt(np.maximum(evn, 0))
        kapG = Unu.conj() @ np.diag(mnu_g / mnu_g[2] * 0.05) @ Unu.conj().T
        _, _, _, YuM, YdM, YeM, kapM, _ = _run_sm_rge(g1_g, g2_g, g3_g, YuG, YdG, YeG, kapG, 1e16, MZ, True, 250, lam_g)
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
        m17, _ = score17(facs, dckM); wi = int(np.argmax(facs))
        mz_scores[nm] = {'max16_MZ_2L': round(float(np.max(facs)),4), 'max17_MZ_2L': round(m17,4),
                         'worst16': f"{nl.NAMES16[wi]}({facs[wi]:.3f}x)", 'd_ckm_MZ': round(dckM, 2),
                         'mb_MZ': round(float(mD[2]), 3), 'mtau_MZ': round(float(mL[2]), 3)}
    return {'worker': 'w5_2loop_SM_RGE_exact_threshold', 'elapsed': round(time.time()-t0, 2),
            'sm_1e16_2L_mt_mb_mtau': [round(v, 3) for v in m16_2], 'sm_1e16_2L_g3': round(g16_2[2], 4),
            'pct_diff_2L_vs_1L_at_1e16': rel_1vs2, 'mz_2loop_scores': mz_scores}

# ==============================================================================
# WORKER 6: Scan ALL G10 modes k=1..9 on 2-op & 1-op models across 17 obs
# ==============================================================================
def w6_2op_and_1op_17obs_push():
    t0 = time.time()
    tgt_16, _, _ = get_sm_target(1e16, False)
    B0s, Msss = precompute_neu_basis(('38', '25', '18'))
    H = lambda k: SYM_POOL[k].conj()
    out = {}
    for nm, mu, md, ml, x0, a0 in [
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', [-25,-11,-4,-11,6,8,0,0,2], (-math.pi/2, 0., math.pi/2)),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', [-26,-11,-4,-11,7,7,-1,-1,4], (-0.6*math.pi, 0.8*math.pi, 0.2*math.pi)),
    ]:
        ts = build_tensors_c0(H(mu), H(md), H(ml))
        hits = []
        for km in range(1, 10):
            def ev17(p, k_=km):
                rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': p[12]})
                if rn is None: return 1e9, np.ones(17)*10.0, 0.0
                _, f16, _, dck, _ = eval_from_tensors(ts, rn[0], rn[1], rn[2], p[:9], p[9:12], tgt_16, (k_, p[13], p[14]))
                m17, f17 = score17(f16, dck)
                return m17, f17, dck
            p0 = list(x0) + list(a0) + [0.52, 0.0, 0.5]
            r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), p0,
                              bounds=([-40]*9+[-math.pi]*3+[0.1,-2,-2], [40]*9+[math.pi]*3+[1.5,2,2]), max_nfev=300)
            m17, f17, dck = ev17(r.x); wi = int(np.argmax(f17))
            hits.append((round(m17,4), km, f"{NAMES17[wi]}({f17[wi]:.3f}x)", round(dck,1), round(float(r.x[12]),3), round(float(r.x[13]),3), round(float(r.x[14]),3)))
        hits.sort()
        out[nm] = hits[:4]
    return {'worker': 'w6_2op_and_1op_17obs_push', 'elapsed': round(time.time()-t0, 2), 'res': out}

# ==============================================================================
# WORKER 7: Overdetermined 17-obs threshold probe (7 nonzero exps + tower blends)
# ==============================================================================
def w7_exact_17obs_1p00_threshold_probe():
    t0 = time.time()
    tgt_1L, _, _ = get_sm_target(1e16, False)
    tgt_2L, _, _ = get_sm_target(1e16, True)
    B0s, Msss = precompute_neu_basis(('38', '25', '18'))
    ops_t = {k: build_tensors_c0(B_RAW[k].conj(), B_RAW[k].conj(), B_RAW[k].conj()) for k in ('13', '18', '25', '38')}

    # Parameterization: 7 non-zero exponents + 3 phases (=10) + optional tower blends (up to +5 => k <= 15 < 17)
    def run_ladder(tgt, label):
        rungs = []
        # Rungs: (tag, extra_init, lo_ex, hi_ex, unpack)
        # x7 = [s10_0, s10_1, d1, d2, d3, ku, tb], a3=[au,ad,al], extras=[nu25, nu18, u18, d25, l18]
        configs = [
            ('10p_Tier1_fixNu9_16', 10, [], [], []),
            ('11p_+nu25', 11, [0.52], [0.1], [1.2]),
            ('12p_+nu25_nu18', 12, [0.52, 0.0], [0.1, -0.5], [1.2, 0.5]),
            ('14p_+nu25_u18_d25_l18', 14, [0.52, -0.25, 0.125, 0.0], [0.1,-1,-1,-1], [1.2,1,1,1]),
            ('15p_+nu25_nu18_u18_d25_l18', 15, [0.52, 0.0, -0.25, 0.125, 0.0], [0.1,-0.5,-1,-1,-1], [1.2,0.5,1,1,1]),
        ]
        prev_best = None
        for tag, k_p, ex_i, lo_e, hi_e in configs:
            best = (1e9,)
            for s in range(4):
                p0 = np.array([-25,-11,-2,-9,9,9,4, -0.55*math.pi, -0.1*math.pi, 0.13*math.pi] + ex_i, float)
                if prev_best is not None and s == 0:
                    p0[:10] = prev_best[:10]
                if s > 0: p0[:10] += np.random.default_rng(400+s).normal(0, 0.25, 10)
                lo = [-40,-40,-25,-25,-25,0,-5, -math.pi,-math.pi,-math.pi] + lo_e
                hi = [0,0,25,25,25,25,15, math.pi,math.pi,math.pi] + hi_e
                def ev17(p, k=k_p):
                    nu25 = 9/16 if k==10 else p[10]
                    nu18 = p[11] if k in (12, 15) else 0.0
                    u18 = -0.25 if k in (10,11,12) else p[11 if k==14 else 12]
                    d25 = 0.125 if k in (10,11,12) else p[12 if k==14 else 13]
                    l18 = 0.0 if k in (10,11,12) else p[13 if k==14 else 14]
                    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': nu25, '18': nu18})
                    if rn is None: return 1e9, np.ones(17)*10.0, 0.0, 0.0
                    v0 = rn[0][:, 0]
                    U5 = np.tensordot(np.conj(v0), ops_t['25']['TU'] + u18*ops_t['18']['TU'], (0,0))
                    if abs(la.det(U5[3:5,3:5])) < 1e-11: return 1e9, np.ones(17)*10.0, 0.0, 0.0
                    D5 = np.tensordot(v0, ops_t['38']['TD'] + d25*ops_t['25']['TD'], (0,0))
                    L5 = np.tensordot(v0, ops_t['25']['TL'] + l18*ops_t['18']['TL'], (0,0))
                    s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
                    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**p[5])*np.exp(1j*p[7])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
                    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-np.exp(1j*p[8])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
                    Lc = s10[:,None]*(L5[:3,:3]-np.exp(1j*p[9])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
                    _, f16, _, dck, dpm = eval_from_mats(Uc, Dc, Lc, rn[1], rn[2], tgt, nl.LAM38**p[6])
                    m17, f17 = score17(f16, dck)
                    return m17, f17, dck, dpm
                r = least_squares(lambda p: np.log(np.maximum(ev17(p)[1], 1e-20)), np.clip(p0, lo, hi), bounds=(lo, hi), max_nfev=450, ftol=1e-10)
                m17, f17, dck, dpm = ev17(r.x)
                if m17 < best[0]: best = (m17, f17, r.x, dck, dpm)
            m17, f17, p, dck, dpm = best; wi = int(np.argmax(f17))
            prev_best = p
            row = {'tag': tag, 'k': k_p, 'max17': round(m17, 4), 'worst17': f"{NAMES17[wi]}({f17[wi]:.3f}x)",
                   'd_ckm': round(dck, 2), 'd_pmns': round(dpm, 2), 'x7': np.round(p[:7], 3).tolist(),
                   'a_pi': np.round(p[7:10]/math.pi, 3).tolist(), 'blends': np.round(p[10:], 4).tolist()}
            if k_p == 15:
                row['all17_facs'] = {n: round(float(v), 4) for n, v in zip(NAMES17, f17)}
            rungs.append(row)
        return rungs

    return {'worker': 'w7_exact_17obs_1p00_threshold_probe', 'elapsed': round(time.time()-t0, 2),
            'vs_SM1e16_1L': run_ladder(tgt_1L, '1L'), 'vs_SM1e16_2L': run_ladder(tgt_2L, '2L')}

# ==============================================================================
# WORKER 8: 70-digit mpmath certification of 0-dial 1.0931x winner
# ==============================================================================
def w8_mp70_certify_best_0dial_1p0931():
    t0 = time.time()
    import mpmath as mp
    import sims.run2050.run as r50
    env = r50.build_mp70_env()
    mp.mp.dps = 70
    env['B8_SYM']['E38+9/16*25'] = env['B8_SYM']['E38'] + (mp.mpf(9) / mp.mpf(16)) * env['B8_SYM']['E25']
    r50.SYM_POOL['E38+9/16*25'] = B_RAW['38'] + (9.0 / 16.0) * B_RAW['25']
    res = r50.eval_mp70_candidate(env, 'E25-18/4', 'E38+25/8', 'E25', 'E38+9/16*25',
                                  [-25.0, -10.5, -1.5, -9.0, 9.0, 9.5, -1.0, 0.0, 4.0],
                                  (-7.0/12.0, -1.0/12.0, 1.0/8.0), TGTS['GUT_SM'])
    return {'worker': 'w8_mp70_certify_best_0dial_1p0931', 'elapsed': round(time.time()-t0, 2), 'verdict': res}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_e16_and_7p1_tower_anatomy, w2_optimize_Hu_Hd_Hl_blends_17obs, w3_7nonzero_exponents_clean_10p_to_1p0,
               w4_pure_integer_exponents_below_1p05, w5_2loop_SM_RGE_exact_threshold, w6_2op_and_1op_17obs_push,
               w7_exact_17obs_1p00_threshold_probe, w8_mp70_certify_best_0dial_1p0931]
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
