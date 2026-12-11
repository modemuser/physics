"""Run 2051: Round 1 tight probe-and-build loop (RGE yardstick, overdetermined ablation, SU(5)/5bar warp, pre-Schur warp, G10 modes, E12/tower sums, 8-param algebraic law)."""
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
    return perm, PW, u_sym

PERM10, PW10, ORB_U_SYM = build_W10()
PW10_2 = PW10 @ PW10
sym_op = lambda H: (H + PW10.T @ H @ PW10 + PW10_2.T @ H @ PW10_2) / 3.0

B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13', '13_J13'), ('18', '18_J18'), ('25', '25_J25'), ('38', 'K8inv'))}
B_RAW['12'] = sym_op(nl.H_BASE['Q12'])
B_RAW['14'] = sym_op(nl.H_BASE['Q14'])
B_RAW['I'] = sym_op(nl.H_BASE['I'])
B_RAW['18s'] = sym_op(nl.H_BASE['Q18_skew'])
B_RAW['I+13'] = sym_op(nl.H_BASE['I+13J13'])
_Q2 = nl.ops['Q_K8inv2']
B_RAW['38_2'] = sym_op(nl.R_ARR @ (_Q2 + 1j * (_Q2 @ nl.d8['J'])) @ nl.R_ARR.T)

SYM_POOL = {
    'E12': B_RAW['12'], 'E13': B_RAW['13'], 'E14': B_RAW['14'],
    'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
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
    """Exact tensor decomposition M(v10) = sum_k basis[k] * (conj(v10[k]) if up else v10[k])."""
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
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0))
    uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0))
    dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = mk_m(Hu, qu5, uc5, H_UP_ALL, v10_u, mod)
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    D5 = mk_m(Hd, qd5, dc10, H_DN_ALL, v10_d, mod, None, qu5)
    L5 = mk_m(Hl, ec5, lm10, H_DN_ALL, v10_l, mod, cal10, None, True)
    sp = lambda M: dict(M33=M[:3, :3], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U3=U5[:3, :3], Uss=U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3],
                D=sp(D5), L=sp(L5), U5=U5, D5=D5, L5=L5)

def build_tensors_c0(Hu, Hd, Hl, mod='N_sym'):
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0))
    uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0))
    dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    return dict(
        TU=mk_m_basis10(Hu, qu5, uc5, H_UP_ALL, mod),
        TD=mk_m_basis10(Hd, qd5, dc10, H_DN_ALL, mod, None, qu5),
        TL=mk_m_basis10(Hl, ec5, lm10, H_DN_ALL, mod, cal10, None, True),
    )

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
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    J_pmns = float(np.imag(Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])))
    d_ckm = math.degrees(math.atan2(J, abs(V[0, 1]*V[1, 2]*V[0, 2]*V[1, 1])*math.cos(0.0) if False else
                                    float(np.real(V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1]))) +
                                    abs(V[0, 1]*V[0, 2]*V[1, 1]*V[1, 2])*0.0))
    # Standard PDG invariant extraction for delta_CP
    V00, V01, V02 = abs(V[0,0]), abs(V[0,1]), abs(V[0,2])
    V10, V11, V12 = abs(V[1,0]), abs(V[1,1]), abs(V[1,2])
    V20, V21, V22 = abs(V[2,0]), abs(V[2,1]), abs(V[2,2])
    c13q = math.sqrt(max(1e-30, 1.0 - V02**2))
    s12q = min(1.0, V01 / c13q); c12q = math.sqrt(max(1e-30, 1.0 - s12q**2))
    s23q = min(1.0, V12 / c13q); c23q = math.sqrt(max(1e-30, 1.0 - s23q**2))
    den_q = max(1e-30, s12q*c12q*s23q*c23q*c13q*c13q*V02)
    sin_dq = max(-1.0, min(1.0, J / den_q))
    # Cos sign from |V21|^2 = s12^2 c23^2 + c12^2 s23^2 s13^2 + 2 s12 c12 s23 c23 s13 cos d
    cos_dq = (V21**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / max(1e-30, 2*s12q*c12q*s23q*c23q*V02)
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    s12p = math.sqrt(min(1.0, float(abs(Up[0, 1])**2)/c13)); c12p = math.sqrt(max(1e-30, 1.0 - s12p**2))
    s23p = math.sqrt(min(1.0, float(abs(Up[1, 2])**2)/c13)); c23p = math.sqrt(max(1e-30, 1.0 - s23p**2))
    den_p = max(1e-30, s12p*c12p*s23p*c23p*c13*math.sqrt(max(1e-30, s13)))
    sin_dp = max(-1.0, min(1.0, J_pmns / den_p))
    cos_dp = (float(abs(Up[1, 0])**2) - (s12p**2 * c23p**2 + c12p**2 * s23p**2 * s13)) / max(1e-30, 2*s12p*c12p*s23p*c23p*math.sqrt(max(1e-30, s13)))
    d_pmns = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds, d_ckm, d_pmns

def eval_blk16(blk, Unu, r21, s10, s_dc3, xi_u, xi_d, xi_l, tgt, tanb=1.0, s_L3=None, GJ_22=1.0):
    Uc = (s10[:, None] * s10[None, :]) * (blk['U3'] - xi_u * blk['Uss'])
    Dc = (s10[:, None] * s_dc3[None, :]) * (blk['D']['M33'] - xi_d * blk['D']['M_sch'])
    sLc = np.ones(3, float) if s_L3 is None else s_L3
    Lc = (s10[:, None] * sLc[None, :]) * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])
    if GJ_22 != 1.0:
        Lc = Lc.copy(); Lc[1, 1] *= GJ_22
    return eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb)

# ==============================================================================
# WORKER 1: Exact 1-loop SM & 2HDM/MSSM RGE running of actual 3x3 Yukawa matrices
# ==============================================================================
def _ckm_pdg(Vus, Vcb, Vub, delta):
    s13, s12, s23 = Vub, Vus / math.sqrt(1 - Vub**2), Vcb / math.sqrt(1 - Vub**2)
    c12, c23, c13 = math.sqrt(1 - s12**2), math.sqrt(1 - s23**2), math.sqrt(1 - s13**2)
    e = np.exp(1j * delta)
    return np.array([
        [c12*c13, s12*c13, s13*np.conj(e)],
        [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
        [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]
    ], np.complex128)

def _rge_step(g1, g2, g3, Yu, Yd, Ye, kap, dt, model='SM', lamH=0.258):
    k16 = 1.0 / (16.0 * math.pi**2)
    def rhs(st):
        g1_, g2_, g3_, U, D, E, K, lH = st
        UU, DD, EE = U @ U.conj().T, D @ D.conj().T, E @ E.conj().T
        Tu, Td, Te = float(np.trace(UU).real), float(np.trace(DD).real), float(np.trace(EE).real)
        if model == 'SM':
            b1, b2, b3 = 41/10, -19/6, -7.0
            T = 3*Tu + 3*Td + Te
            dg1 = k16 * b1 * g1_**3; dg2 = k16 * b2 * g2_**3; dg3 = k16 * b3 * g3_**3
            dU = k16 * ((T - (17/20*g1_**2 + 9/4*g2_**2 + 8*g3_**2)) * U + 1.5 * (UU - DD) @ U)
            dD = k16 * ((T - (1/4*g1_**2 + 9/4*g2_**2 + 8*g3_**2)) * D + 1.5 * (DD - UU) @ D)
            dE = k16 * ((T - (9/4*g1_**2 + 9/4*g2_**2)) * E + 1.5 * (EE @ E))
            dK = k16 * ((-3.0*g2_**2 + 4.0*lH + 2.0*T) * K - 1.5 * (EE.T @ K + K @ EE))
            T4 = float(np.trace(3*(UU@UU) + 3*(DD@DD) + (EE@EE)).real)
            dlH = k16 * (12*lH**2 - (9/5*g1_**2 + 9*g2_**2)*lH + 9/4*(3/25*g1_**4 + 2/5*g1_**2*g2_**2 + g2_**4) + 4*T*lH - 4*T4)
        else:
            # MSSM 1-loop (SUSY scale ~ MZ for benchmark)
            b1, b2, b3 = 33/5, 1.0, -3.0
            dg1 = k16 * b1 * g1_**3; dg2 = k16 * b2 * g2_**3; dg3 = k16 * b3 * g3_**3
            dU = k16 * ((3*Tu - (13/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2)) * U + (3*UU + DD) @ U)
            dD = k16 * ((3*Td + Te - (7/15*g1_**2 + 3*g2_**2 + 16/3*g3_**2)) * D + (3*DD + UU) @ D)
            dE = k16 * ((3*Td + Te - (9/5*g1_**2 + 3*g2_**2)) * E + 3*(EE @ E))
            dK = k16 * ((6*Tu - (6/5*g1_**2 + 6*g2_**2)) * K + (EE.T @ K + K @ EE))
            dlH = 0.0
        return (dg1, dg2, dg3, dU, dD, dE, dK, dlH)
    s0 = (g1, g2, g3, Yu, Yd, Ye, kap, lamH)
    k1 = rhs(s0)
    k2 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k1)))
    k3 = rhs(tuple(a + 0.5*dt*b for a, b in zip(s0, k2)))
    k4 = rhs(tuple(a + dt*b for a, b in zip(s0, k3)))
    return tuple(a + (dt/6.0)*(b1 + 2*b2 + 2*b3 + b4) for a, b1, b2, b3, b4 in zip(s0, k1, k2, k3, k4))

def _run_rge(g1, g2, g3, Yu, Yd, Ye, kap, mu0, mu1, model='SM', nsteps=320, lamH=0.258):
    dt = math.log(mu1 / mu0) / nsteps
    for _ in range(nsteps):
        g1, g2, g3, Yu, Yd, Ye, kap, lamH = _rge_step(g1, g2, g3, Yu, Yd, Ye, kap, dt, model, lamH)
    return g1, g2, g3, Yu, Yd, Ye, kap, lamH

def _obs_from_yuk(Yu, Yd, Ye, kap, v=174.104, tanb=1.0, ref_tgt=None):
    # v_u = v sin b, v_d = v cos b
    sb = tanb / math.sqrt(1 + tanb**2); cb = 1.0 / math.sqrt(1 + tanb**2)
    eu, Uu = np.linalg.eigh(0.5*(Yu@Yu.conj().T + (Yu@Yu.conj().T).conj().T))
    ed, Ud = np.linalg.eigh(0.5*(Yd@Yd.conj().T + (Yd@Yd.conj().T).conj().T))
    el, Ue = np.linalg.eigh(0.5*(Ye@Ye.conj().T + (Ye@Ye.conj().T).conj().T))
    ek, Unu = np.linalg.eigh(0.5*(kap.conj().T @ kap + (kap.conj().T @ kap).conj().T))
    mU = np.sqrt(np.maximum(eu, 0)) * (v * math.sqrt(2)*sb if tanb != 1.0 else v)
    mD = np.sqrt(np.maximum(ed, 0)) * (v * math.sqrt(2)*cb if tanb != 1.0 else v)
    mL = np.sqrt(np.maximum(el, 0)) * (v * math.sqrt(2)*cb if tanb != 1.0 else v)
    mnu = np.sqrt(np.maximum(ek, 0))
    r21 = float((mnu[1]**2 - mnu[0]**2) / max(1e-40, mnu[2]**2 - mnu[0]**2))
    V = Uu.conj().T @ Ud; Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1 - s13)
    J = abs(float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), J,
                      float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])
    res = dict(preds=np.round(preds, 6).tolist(), mt=round(float(mU[2]), 3), mb=round(float(mD[2]), 3), mtau=round(float(mL[2]), 3))
    if ref_tgt is not None:
        facs = np.maximum(preds / ref_tgt, ref_tgt / np.maximum(preds, 1e-30))
        wi = int(np.argmax(facs))
        res['max16'] = round(float(np.max(facs)), 4)
        res['worst'] = f"{nl.NAMES16[wi]}({facs[wi]:.3f}x)"
        res['rel_err_pct'] = {n: round(float((p/t - 1.0)*100.0), 2) for n, p, t in zip(nl.NAMES16, preds, ref_tgt)}
    return res

def w1_exact_rge_yardstick():
    t0 = time.time()
    MZ, vEW = 91.1876, 174.104
    g1_0 = math.sqrt(5/3) * 0.3574
    g2_0, g3_0 = 0.6518, 1.217
    MZ_M = nl.pl.MZ_MASSES
    V0 = _ckm_pdg(nl.pl.PDG_CKM['Vus'], nl.pl.PDG_CKM['Vcb'], nl.pl.PDG_CKM['Vub'], 1.144)
    U0 = _ckm_pdg(math.sqrt(0.307*(1-0.0217)), math.sqrt(0.533*(1-0.0217)), math.sqrt(0.0217), -math.pi/2)
    Yu0 = np.diag([MZ_M['u'], MZ_M['c'], MZ_M['t']]) / (vEW * 1000.0)
    Yd0 = V0 @ (np.diag([MZ_M['d'], MZ_M['s'], MZ_M['b']]) / (vEW * 1000.0))
    Ye0 = np.diag([MZ_M['e'], MZ_M['mu'], MZ_M['tau']]) / (vEW * 1000.0)
    mnu0 = np.array([0.001, math.sqrt(0.001**2 + 7.42e-5), math.sqrt(0.001**2 + 2.465e-3)])
    kap0 = U0.conj() @ np.diag(mnu0) @ U0.conj().T

    # 1. Exact SM UP tables
    sm_tables = {}
    g16 = None
    for tag, mu in [('1e12', 1e12), ('1e14', 1e14), ('1e16', 1e16), ('1e19', 1e19)]:
        g1, g2, g3, Yu, Yd, Ye, kap, lam = _run_rge(g1_0, g2_0, g3_0, Yu0, Yd0, Ye0, kap0, MZ, mu, 'SM')
        sm_tables[tag] = _obs_from_yuk(Yu, Yd, Ye, kap, vEW)
        sm_tables[tag]['yt'] = round(float(la.svd(Yu, compute_uv=False)[0]), 4)
        if tag == '1e16':
            g16 = (g1, g2, g3, lam, float(la.svd(Yu, compute_uv=False)[0]))
    # Sanity check per plan
    assert 50.0 < sm_tables['1e16']['mt'] < 120.0, sm_tables['1e16']
    assert 1.1 < sm_tables['1e16']['preds'][7] < 2.2, sm_tables['1e16']

    # 2. MSSM UP tables at tanb in (3, 10, 30) to 1e16
    mssm_1e16 = {}
    for tb in (3.0, 10.0, 30.0):
        sb, cb = tb / math.sqrt(1 + tb**2), 1.0 / math.sqrt(1 + tb**2)
        Yut = Yu0 / (math.sqrt(2)*sb) * 1.0; Ydt = Yd0 / (math.sqrt(2)*cb); Yet = Ye0 / (math.sqrt(2)*cb)
        g1, g2, g3, Yu, Yd, Ye, kap, _ = _run_rge(g1_0, g2_0, g3_0, Yut, Ydt, Yet, kap0, MZ, 1e16, 'MSSM')
        mssm_1e16[f'tb{int(tb)}'] = _obs_from_yuk(Yu, Yd, Ye, kap, vEW, tb)
        mssm_1e16[f'tb{int(tb)}']['yt'] = round(float(la.svd(Yu, compute_uv=False)[0]), 4)

    # 3. Run Tier1, Tier2_2mod, Tier3_1mod DOWN from 1e16 -> MZ in SM!
    g1_g, g2_g, g3_g, lam_g, yt_g = g16
    cands = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
    ]
    down_mz = {}
    for nm, mu, md, ml, mnu, (au,ad,al), ex in cands:
        H = lambda k: SYM_POOL[k].conj()
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Pcp_idx = [nl.PIDX[pr] for pr in Pcp]
        Gnu = la.inv(G20i[np.ix_(Pcp_idx, Pcp_idx)])
        evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
        blk = build_blk_c0(H(mu), H(md), H(ml), v10s['Schur10_eig0'])
        s10 = nl.LAM38**np.array([ex[0], ex[1], 0.], float); s_dc = nl.LAM38**np.array(ex[2:5], float)
        Uc = (s10[:,None]*s10[None,:])*(blk['U3'] - (nl.LAM38**ex[5])*np.exp(1j*au)*blk['Uss'])
        Dc = (s10[:,None]*s_dc[None,:])*(blk['D']['M33'] - (nl.LAM38**ex[6])*np.exp(1j*ad)*blk['D']['M_sch'])
        Lc = s10[:,None]*(blk['L']['M33'] - (nl.LAM38**ex[7])*np.exp(1j*al)*blk['L']['M_sch'])
        # Normalize overall Yukawa scale so top Yukawa at 1e16 equals SM yt(1e16), while keeping b/t and tau/b fixed by E8
        sc_u = yt_g / la.svd(Uc, compute_uv=False)[0]
        YuG = Uc * sc_u; YdG = Dc * sc_u; YeG = Lc.conj().T * sc_u
        mnu_g = np.sqrt(np.maximum(evn, 0))
        kapG = Unu.conj() @ np.diag(mnu_g / mnu_g[2] * 0.05) @ Unu.conj().T
        _, _, _, YuM, YdM, YeM, kapM, _ = _run_rge(g1_g, g2_g, g3_g, YuG, YdG, YeG, kapG, 1e16, MZ, 'SM', 320, lam_g)
        down_mz[nm] = _obs_from_yuk(YuM, YdM, YeM, kapM, vEW, 1.0, TGTS['MZ'])
        # Compare vs hand-typed GUT_SM
        r21 = float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0]))
        mg, _, _, _, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, TGTS['GUT_SM'])
        down_mz[nm]['gut_sm_hand'] = round(mg, 4)
        # Also score against true SM(1e16) exact RGE table
        m_true16, fg, _, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, np.array(sm_tables['1e16']['preds']))
        down_mz[nm]['vs_exact_sm16'] = round(m_true16, 4)
        down_mz[nm]['d_ckm'] = round(dck, 2); down_mz[nm]['d_pmns'] = round(dpm, 2)
    return {'worker': 'w1_exact_rge_yardstick', 'elapsed': round(time.time()-t0, 2),
            'sm_1e16_preds': sm_tables['1e16'], 'sm_1e12_mt': sm_tables['1e12']['mt'],
            'sm_1e19_mt': sm_tables['1e19']['mt'], 'mssm_1e16': mssm_1e16, 'down_to_MZ': down_mz}

# ==============================================================================
# WORKER 2: Converged 9-param & 12-param continuous landscape
# ==============================================================================
def _fit_9_12(blk, Unu, r21, x0, a0, tgt, fit_phases=False, n_starts=5, max_nfev=600):
    rng = np.random.default_rng(42)
    best = (1e9, None, None, None, 0.0, 0.0)
    p0 = list(x0) + (list(a0) if fit_phases else [])
    for s in range(n_starts):
        ps = np.array(p0, float)
        if s > 0:
            ps[:9] += rng.normal(0.0, 1.2, 9)
            if fit_phases: ps[9:] += rng.normal(0.0, 0.25, 3)
        def res_fn(p):
            zu = np.exp(1j*(p[9] if fit_phases else a0[0]))
            zd = np.exp(1j*(p[10] if fit_phases else a0[1]))
            zl = np.exp(1j*(p[11] if fit_phases else a0[2]))
            _, f, _, _, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                       (nl.LAM38**p[5])*zu, (nl.LAM38**p[6])*zd, (nl.LAM38**p[7])*zl, tgt, nl.LAM38**p[8])
            return np.log(np.maximum(f, 1e-20))
        lo = [-40]*9 + ([-math.pi]*3 if fit_phases else [])
        hi = [40]*9 + ([math.pi]*3 if fit_phases else [])
        r = least_squares(res_fn, np.clip(ps, lo, hi), bounds=(lo, hi), max_nfev=max_nfev, ftol=1e-10, xtol=1e-10)
        p = r.x
        zu = np.exp(1j*(p[9] if fit_phases else a0[0]))
        zd = np.exp(1j*(p[10] if fit_phases else a0[1]))
        zl = np.exp(1j*(p[11] if fit_phases else a0[2]))
        m, f, pr, dck, dpm = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                                        (nl.LAM38**p[5])*zu, (nl.LAM38**p[6])*zd, (nl.LAM38**p[7])*zl, tgt, nl.LAM38**p[8])
        if m < best[0]: best = (m, p, f, pr, dck, dpm)
    return best

def w2_converged_8param_landscape():
    t0 = time.time()
    cfgs = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3_1mod', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
        ('Univ_E38', 'E38', 'E38', 'E38', 'E38', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
        ('Univ_E25', 'E25', 'E25', 'E25', 'E25', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
        ('Univ_E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
    ]
    rows = []
    for nm, mu, md, ml, mnu, a0, x0 in cfgs:
        H = lambda k: SYM_POOL[k].conj()
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); blk = build_blk_c0(H(mu), H(md), H(ml), v10s['Schur10_eig0'])
        if blk is None: rows.append({'cfg': nm, 'err': 'singular'}); continue
        m9, p9, f9, _, dck9, dpm9 = _fit_9_12(blk, Unu, r21, x0, a0, TGTS['GUT_SM'], False)
        m12, p12, f12, _, dck12, dpm12 = _fit_9_12(blk, Unu, r21, x0, a0, TGTS['GUT_SM'], True)
        wi9, wi12 = int(np.argmax(f9)), int(np.argmax(f12))
        rows.append(dict(
            cfg=nm, m9=round(m9,4), w9=f"{nl.NAMES16[wi9]}({f9[wi9]:.2f}x)",
            x9=np.round(p9, 3).tolist(), s10_ratio=round(float(p9[0]/p9[1]), 3),
            sdc_diff=[round(float(p9[3]-p9[2]), 3), round(float(p9[4]-p9[3]), 3)],
            m12=round(m12,4), w12=f"{nl.NAMES16[wi12]}({f12[wi12]:.2f}x)",
            x12=np.round(p12[:9], 3).tolist(), a12_pi=np.round(p12[9:]/math.pi, 3).tolist(),
            dck12=round(dck12, 1), dpm12=round(dpm12, 1)
        ))
    return {'worker': 'w2_converged_8param_landscape', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 3: Strictly overdetermined ablation ladder (n_params < 16 at every rung)
# ==============================================================================
def w3_overdetermined_ablation_to_1p0():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    H13, H18, H25, H38 = [B_RAW[k].conj() for k in ('13', '18', '25', '38')]
    bases = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3], (0,-0.25,1,0, 0,0,0.125,1, 0,0,1,0)),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2], (0,0,1,0, 0,0,0.5,1, 0,0,1,0)),
    ]
    out = {}
    for nm, mu, md, ml, mnu, x0, w0 in bases:
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        ev10, U10 = np.linalg.eigh(0.5*(la.pinvh(0.5*(G20i[:10,:10]+G20i[:10,:10].conj().T)) + la.pinvh(0.5*(G20i[:10,:10]+G20i[:10,:10].conj().T)).conj().T))
        Unu, r21 = nl.nu_sector(G20i, P0); v0 = v10s['Schur10_eig0']
        blk = build_blk_c0(H(mu), H(md), H(ml), v0)
        ts = build_tensors_c0(H(mu), H(md), H(ml))
        a0 = (-math.pi/2, 0.0, math.pi/2)
        m0, f0, _, _, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([x0[0],x0[1],0.]), nl.LAM38**np.array(x0[2:5],float),
                                     (nl.LAM38**x0[5])*np.exp(1j*a0[0]), (nl.LAM38**x0[6])*np.exp(1j*a0[1]),
                                     (nl.LAM38**x0[7])*np.exp(1j*a0[2]), TGTS['GUT_SM'], nl.LAM38**x0[8])
        rungs = [{'rung': 'L0_int(0_cont)', 'k': 0, 'max16': round(m0,4), 'worst': f"{nl.NAMES16[int(np.argmax(f0))]}({np.max(f0):.2f}x)"}]
        m9, p9, f9, _, _, _ = _fit_9_12(blk, Unu, r21, x0, a0, TGTS['GUT_SM'], False, 3, 500)
        rungs.append({'rung': 'L1_ex9', 'k': 9, 'max16': round(m9,4), 'worst': f"{nl.NAMES16[int(np.argmax(f9))]}({np.max(f9):.2f}x)"})
        m12, p12, f12, _, _, _ = _fit_9_12(blk, Unu, r21, x0, a0, TGTS['GUT_SM'], True, 3, 500)
        rungs.append({'rung': 'L2_ex9+a3', 'k': 12, 'max16': round(m12,4), 'worst': f"{nl.NAMES16[int(np.argmax(f12))]}({np.max(f12):.2f}x)"})

        # L3: + GJ factor on Lc[1,1]: r_GJ * exp(i phi_GJ) (14 params)
        def fit_custom(k_extra, xinit, fn_eval, lo_ex, hi_ex):
            p_init = np.concatenate([p12, xinit])
            lo = [-40]*9 + [-math.pi]*3 + list(lo_ex); hi = [40]*9 + [math.pi]*3 + list(hi_ex)
            r = least_squares(lambda p: np.log(np.maximum(fn_eval(p)[1], 1e-20)), p_init, bounds=(lo, hi), max_nfev=400, ftol=1e-9)
            m, f, _, _, _ = fn_eval(r.x)
            wi = int(np.argmax(f))
            return round(m, 4), f"{nl.NAMES16[wi]}({f[wi]:.2f}x)", np.round(r.x[12:], 3).tolist()
        m14g, w14g, ex14g = fit_custom(2, [1.0, 0.0], lambda p: eval_blk16(
            blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
            (nl.LAM38**p[5])*np.exp(1j*p[9]), (nl.LAM38**p[6])*np.exp(1j*p[10]), (nl.LAM38**p[7])*np.exp(1j*p[11]),
            TGTS['GUT_SM'], nl.LAM38**p[8], GJ_22=p[12]*np.exp(1j*p[13])), [0.2, -math.pi], [5.0, math.pi])
        rungs.append({'rung': 'L3_+GJ22_complex', 'k': 14, 'max16': m14g, 'worst': w14g, 'extra': ex14g})

        # L4: + s_L = lam38^(l1, l2, 0) on Lc & M_nu (14 params)
        B0_raw = np.zeros((20, 20), np.complex128); Mss_raw = np.zeros((20, 20), np.complex128)
        Hm_nu = H(mnu)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            B0_raw[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm_nu[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            Mss_raw[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm_nu[nl.INDEX[a], nl.INDEX[b]] * w
        Mss_inv = la.inv(Mss_raw); Pcp_idx = [nl.PIDX[pr] for pr in Pcp]
        BM_B = -B0_raw @ Mss_inv @ B0_raw.conj().T
        def eval_L4(p):
            sL = nl.LAM38**np.array([p[12], p[13], 0.0])
            w20 = np.ones(20, float)
            for idx_k, pk in enumerate(Pcp_idx): w20[pk] = sL[idx_k]; w20[10+pk] = sL[idx_k]
            Me = (w20[:,None]*w20[None,:]) * BM_B
            U, sv, _ = la.svd(Me); G20w = (U*(1.0/np.maximum(sv, 1e-120)**2))@U.conj().T
            Gnu = la.inv(G20w[np.ix_(Pcp_idx, Pcp_idx)])
            evn, Unuw = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T))
            r21w = float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0]))
            G10w = la.pinvh(0.5*(G20w[:10,:10]+G20w[:10,:10].conj().T))
            _, U10w = np.linalg.eigh(0.5*(G10w+G10w.conj().T))
            vw = U10w[:, 0]
            U5 = np.tensordot(np.conj(vw), ts['TU'], (0,0)); D5 = np.tensordot(vw, ts['TD'], (0,0)); L5 = np.tensordot(vw, ts['TL'], (0,0))
            Uc = (nl.LAM38**np.array([p[0],p[1],0.])[:,None]*nl.LAM38**np.array([p[0],p[1],0.])[None,:]) * (U5[:3,:3] - (nl.LAM38**p[5])*np.exp(1j*p[9])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
            Dc = (nl.LAM38**np.array([p[0],p[1],0.])[:,None]*nl.LAM38**np.array(p[2:5])[None,:]) * (D5[:3,:3] - (nl.LAM38**p[6])*np.exp(1j*p[10])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
            Lc = (nl.LAM38**np.array([p[0],p[1],0.])[:,None]*sL[None,:]) * (L5[:3,:3] - (nl.LAM38**p[7])*np.exp(1j*p[11])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
            return eval_from_mats(Uc, Dc, Lc, Unuw, r21w, TGTS['GUT_SM'], nl.LAM38**p[8])
        m14l, w14l, ex14l = fit_custom(2, [0.0, 0.0], eval_L4, [-12, -12], [12, 12])
        rungs.append({'rung': 'L4_+sL_on_Lc_Mnu', 'k': 14, 'max16': m14l, 'worst': w14l, 'extra': ex14l})

        # L5: + 2 G10 second-mode Higgs mixing c_d*U10[:,1] on Hd, c_l*U10[:,1] on Hl (14 params, test best k=1..3)
        best_l5 = (1e9, None, None, None)
        for kk in (1, 2, 3):
            vk = U10[:, kk]
            def eval_L5(p, vk_=vk):
                vd = v0 + p[12]*vk_; vd /= la.norm(vd); vl = v0 + p[13]*vk_; vl /= la.norm(vl)
                D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(vl, ts['TL'], (0,0))
                s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
                Uc = (s10[:,None]*s10[None,:])*(blk['U3']-(nl.LAM38**p[5])*np.exp(1j*p[9])*blk['Uss'])
                Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-(nl.LAM38**p[6])*np.exp(1j*p[10])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
                Lc = s10[:,None]*(L5[:3,:3]-(nl.LAM38**p[7])*np.exp(1j*p[11])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
                return eval_from_mats(Uc, Dc, Lc, Unu, r21, TGTS['GUT_SM'], nl.LAM38**p[8])
            ml5, wl5, exl5 = fit_custom(2, [0.0, 0.0], eval_L5, [-2.0, -2.0], [2.0, 2.0])
            if ml5 < best_l5[0]: best_l5 = (ml5, wl5, kk, exl5)
        rungs.append({'rung': f'L5_+G10_mode_k{best_l5[2]}', 'k': 14, 'max16': best_l5[0], 'worst': best_l5[1], 'extra': best_l5[3]})

        # L6: + 3 continuous blend weights on Hu(E18), Hd(E25), Hl(E18) (15 params)
        tU_18 = build_tensors_c0(H18, H18, H18)['TU']; tL_18 = build_tensors_c0(H18, H18, H18)['TL']
        tD_25 = build_tensors_c0(H25, H25, H25)['TD']
        U5_0, D5_0, L5_0 = np.tensordot(np.conj(v0), ts['TU'], (0,0)), np.tensordot(v0, ts['TD'], (0,0)), np.tensordot(v0, ts['TL'], (0,0))
        U5_18, D5_25, L5_18 = np.tensordot(np.conj(v0), tU_18, (0,0)), np.tensordot(v0, tD_25, (0,0)), np.tensordot(v0, tL_18, (0,0))
        def eval_L6(p):
            U5 = U5_0 + p[12]*U5_18; D5 = D5_0 + p[13]*D5_25; L5 = L5_0 + p[14]*L5_18
            if abs(la.det(U5[3:5,3:5])) < 1e-11: return 1e9, np.ones(16)*1e9, None, 0, 0
            s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
            Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-(nl.LAM38**p[5])*np.exp(1j*p[9])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
            Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3]-(nl.LAM38**p[6])*np.exp(1j*p[10])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
            Lc = s10[:,None]*(L5[:3,:3]-(nl.LAM38**p[7])*np.exp(1j*p[11])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
            return eval_from_mats(Uc, Dc, Lc, Unu, r21, TGTS['GUT_SM'], nl.LAM38**p[8])
        m15b, w15b, ex15b = fit_custom(3, [0.0, 0.0, 0.0], eval_L6, [-1.5,-1.5,-1.5], [1.5,1.5,1.5])
        rungs.append({'rung': 'L6_+3_op_blends', 'k': 15, 'max16': m15b, 'worst': w15b, 'extra': ex15b})
        out[nm] = rungs
    return {'worker': 'w3_overdetermined_ablation_to_1p0', 'elapsed': round(time.time()-t0, 2), 'ladders': out}

# ==============================================================================
# WORKER 4: SU(5) 5-bar warping s_L on both L_c and M_nu
# ==============================================================================
def w4_SU5_5bar_L_and_nu_warp():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    cfgs = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2]),
        ('Univ_E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', [-25,-11,-3,-9,8,8,0,0,3]),
    ]
    Pcp_idx = [nl.PIDX[pr] for pr in Pcp]
    rows = []
    for nm, mu, md, ml, mnu, x0 in cfgs:
        Hm_nu = H(mnu)
        B0_raw = np.zeros((20, 20), np.complex128); Mss_raw = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            B0_raw[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm_nu[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
            Mss_raw[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm_nu[nl.INDEX[a], nl.INDEX[b]] * w
        BM_B = -B0_raw @ la.inv(Mss_raw) @ B0_raw.conj().T
        ts = build_tensors_c0(H(mu), H(md), H(ml))
        # Verify tensor matches build_blk_c0 once
        G20_0, v10_0 = nl.build_neu_H(Hm_nu, 'uniform', 'max_place', 's20_bracket')
        blk0 = build_blk_c0(H(mu), H(md), H(ml), v10_0['Schur10_eig0'])
        assert np.allclose(np.tensordot(v10_0['Schur10_eig0'], ts['TD'], (0,0)), blk0['D5'], atol=1e-12)

        def eval_sL(p, sL_mode='free', GJ22=1.0):
            s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
            if sL_mode == 'strict_SU5': sL = sdc / sdc[2]
            elif sL_mode == 'scaled_alpha': sL = (sdc / sdc[2])**p[9]
            else: sL = nl.LAM38**np.array([p[9], p[10], 0.0])
            w20 = np.ones(20, float)
            for k, pk in enumerate(Pcp_idx): w20[pk] = sL[k]; w20[10+pk] = sL[k]
            Me = (w20[:,None]*w20[None,:]) * BM_B
            U, sv, _ = la.svd(Me); G20w = (U*(1.0/np.maximum(sv, 1e-120)**2))@U.conj().T
            Gnu = la.inv(G20w[np.ix_(Pcp_idx, Pcp_idx)])
            evn, Unuw = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T))
            r21w = float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0]))
            G10w = la.pinvh(0.5*(G20w[:10,:10]+G20w[:10,:10].conj().T))
            _, U10w = np.linalg.eigh(0.5*(G10w+G10w.conj().T)); vw = U10w[:, 0]
            U5 = np.tensordot(np.conj(vw), ts['TU'], (0,0)); D5 = np.tensordot(vw, ts['TD'], (0,0)); L5 = np.tensordot(vw, ts['TL'], (0,0))
            if abs(la.det(U5[3:5,3:5])) < 1e-12: return 1e9, np.ones(16)*1e9, None, 0, 0
            Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - (nl.LAM38**p[5])*(-1j)*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
            Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - (nl.LAM38**p[6])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
            Lc = (s10[:,None]*sL[None,:])*(L5[:3,:3] - (nl.LAM38**p[7])*(1j)*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
            if GJ22 != 1.0: Lc = Lc.copy(); Lc[1, 1] *= GJ22
            return eval_from_mats(Uc, Dc, Lc, Unuw, r21w, TGTS['GUT_SM'], nl.LAM38**p[8])

        res = {'cfg': nm}
        # 1. Strict SU(5)
        r1 = least_squares(lambda p: np.log(np.maximum(eval_sL(p, 'strict_SU5')[1], 1e-20)), x0, max_nfev=250)
        m1, f1, _, _, _ = eval_sL(r1.x, 'strict_SU5')
        res['strict_SU5'] = {'max16': round(m1,4), 'worst': f"{nl.NAMES16[int(np.argmax(f1))]}({np.max(f1):.2f}x)"}
        # 2. Scaled alpha + GJ options
        for tag, gj in [('alpha', 1.0), ('alpha_GJ-3', -3.0), ('alpha_GJ+3', 3.0)]:
            r2 = least_squares(lambda p: np.log(np.maximum(eval_sL(p, 'scaled_alpha', gj)[1], 1e-20)), list(x0)+[0.0],
                               bounds=([-40]*9+[-3], [40]*9+[3]), max_nfev=250)
            m2, f2, _, _, _ = eval_sL(r2.x, 'scaled_alpha', gj)
            res[tag] = {'max16': round(m2,4), 'alpha': round(float(r2.x[9]), 3),
                        'worst': f"{nl.NAMES16[int(np.argmax(f2))]}({np.max(f2):.2f}x)"}
        # 3. Free (l1, l2)
        r3 = least_squares(lambda p: np.log(np.maximum(eval_sL(p, 'free')[1], 1e-20)), list(x0)+[0.0, 0.0],
                           bounds=([-40]*9+[-12,-12], [40]*9+[12,12]), max_nfev=300)
        m3, f3, _, _, _ = eval_sL(r3.x, 'free')
        res['free_l12'] = {'max16': round(m3,4), 'l12': np.round(r3.x[9:], 3).tolist(),
                           'worst': f"{nl.NAMES16[int(np.argmax(f3))]}({np.max(f3):.2f}x)"}
        rows.append(res)
    return {'worker': 'w4_SU5_5bar_L_and_nu_warp', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 5: Pre-Schur 5x10 heavy column/row warping & U5 heavy diag shift
# ==============================================================================
def w5_pre_schur_5x10_warping():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    cfgs = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2]),
    ]
    rows = []
    for nm, mu, md, ml, mnu, x0 in cfgs:
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); blk0 = build_blk_c0(H(mu), H(md), H(ml), v10s['Schur10_eig0'])
        U5, D5, L5 = blk0['U5'], blk0['D5'], blk0['L5']
        def eval_pre(p, xi_free=True, use_u_shift=False):
            k_cr, k_p0, k_4x = p[9], p[10], p[11]
            wc = np.array([1.0]*3 + [nl.LAM38**k_cr]*6 + [nl.LAM38**k_p0], float)
            wr5 = np.array([1.0, 1.0, 1.0, nl.LAM38**k_4x, nl.LAM38**k_4x], float)
            Dw = (wr5[:,None]*wc[None,:]) * D5; Lw = (wr5[:,None]*wc[None,:]) * L5
            Uw = U5.copy()
            if use_u_shift:
                Uw[3, 3] += nl.LAM38**p[12]; Uw[4, 4] += nl.LAM38**p[13]
            Uss = Uw[:3,3:5] @ la.inv(Uw[3:5,3:5]) @ Uw[3:5,:3]
            Dss = Dw[:3,3:] @ la.pinv(Dw[3:,3:]) @ Dw[3:,:3]
            Lss = Lw[:3,3:] @ la.pinv(Lw[3:,3:]) @ Lw[3:,:3]
            xiu = (nl.LAM38**p[5] if xi_free else 1.0)*(-1j)
            xid = (nl.LAM38**p[6] if xi_free else 1.0)
            xil = (nl.LAM38**p[7] if xi_free else 1.0)*(1j)
            s10 = nl.LAM38**np.array([p[0],p[1],0.]); sdc = nl.LAM38**np.array(p[2:5])
            return eval_from_mats((s10[:,None]*s10[None,:])*(Uw[:3,:3]-xiu*Uss),
                                  (s10[:,None]*sdc[None,:])*(Dw[:3,:3]-xid*Dss),
                                  s10[:,None]*(Lw[:3,:3]-xil*Lss), Unu, r21, TGTS['GUT_SM'], nl.LAM38**p[8])
        res = {'cfg': nm}
        r1 = least_squares(lambda p: np.log(np.maximum(eval_pre(p, True, False)[1], 1e-20)), list(x0)+[0.,0.,0.],
                           bounds=([-40]*9+[-12]*3, [40]*9+[12]*3), max_nfev=350)
        m1, f1, _, _, _ = eval_pre(r1.x, True, False)
        res['pre5x10_warp'] = {'max16': round(m1,4), 'k_cr_p0_4x': np.round(r1.x[9:12], 3).tolist(),
                               'worst': f"{nl.NAMES16[int(np.argmax(f1))]}({np.max(f1):.2f}x)"}
        r2 = least_squares(lambda p: np.log(np.maximum(eval_pre(p, True, True)[1], 1e-20)), list(x0)+[0.,0.,0.,-10.,-10.],
                           bounds=([-40]*9+[-12]*3+[-25,-25], [40]*9+[12]*3+[25,25]), max_nfev=350)
        m2, f2, _, _, _ = eval_pre(r2.x, True, True)
        res['pre5x10+Udiag'] = {'max16': round(m2,4), 'k5': np.round(r2.x[9:14], 3).tolist(),
                                'worst': f"{nl.NAMES16[int(np.argmax(f2))]}({np.max(f2):.2f}x)"}
        rows.append(res)
    return {'worker': 'w5_pre_schur_5x10_warping', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 6: G10 Higgs eigenmodes k=0..9 & 2-Higgs / 45_H split
# ==============================================================================
def w6_G10_higgs_modes_and_GJ():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    cfgs = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2]),
        ('Univ_E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', [-25,-11,-3,-9,8,8,0,0,3]),
    ]
    rows = []
    for nm, mu, md, ml, mnu, x0 in cfgs:
        G20i, _ = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        G10 = la.pinvh(0.5*(G20i[:10,:10]+G20i[:10,:10].conj().T))
        ev10, U10 = np.linalg.eigh(0.5*(G10+G10.conj().T))
        Unu, r21 = nl.nu_sector(G20i, P0); ts = build_tensors_c0(H(mu), H(md), H(ml))
        v0 = U10[:, 0]
        # 1. Single universal U10[:, k]
        single_modes = []
        for k in range(10):
            vk = U10[:, k]
            blk_k = build_blk_c0(H(mu), H(md), H(ml), vk)
            if blk_k is None: continue
            r = least_squares(lambda p: np.log(np.maximum(eval_blk16(
                blk_k, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                (nl.LAM38**p[5])*(-1j), nl.LAM38**p[6], (nl.LAM38**p[7])*(1j), TGTS['GUT_SM'], nl.LAM38**p[8])[1], 1e-20)), x0, max_nfev=150)
            mk, _, _, _, _ = eval_blk16(blk_k, Unu, r21, nl.LAM38**np.array([r.x[0],r.x[1],0.]), nl.LAM38**np.array(r.x[2:5]),
                                        (nl.LAM38**r.x[5])*(-1j), nl.LAM38**r.x[6], (nl.LAM38**r.x[7])*(1j), TGTS['GUT_SM'], nl.LAM38**r.x[8])
            single_modes.append((round(mk, 4), k))
        single_modes.sort()
        # 2. Split v_u = v0, v_d = norm(v0 + cd*vk), v_l = norm(v0 + cl*vk)
        U5_0 = np.tensordot(np.conj(v0), ts['TU'], (0,0)); Uss0 = U5_0[:3,3:5]@la.inv(U5_0[3:5,3:5])@U5_0[3:5,:3]
        best_same, best_sep = (1e9,), (1e9,)
        for k in range(1, 10):
            vk = U10[:, k]
            for c in (-1.0, -0.5, -0.25, 0.25, 0.5, 1.0, -0.5j, 0.5j, -1j, 1j):
                vd = (v0 + c*vk) / la.norm(v0 + c*vk)
                D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(vd, ts['TL'], (0,0))
                blk_s = dict(U3=U5_0[:3,:3], Uss=Uss0,
                             D=dict(M33=D5[:3,:3], M_sch=D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3]),
                             L=dict(M33=L5[:3,:3], M_sch=L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3]))
                m_s, _, _, _, _ = eval_blk16(blk_s, Unu, r21, nl.LAM38**np.array([x0[0],x0[1],0.]), nl.LAM38**np.array(x0[2:5],float),
                                             (nl.LAM38**x0[5])*(-1j), nl.LAM38**x0[6], (nl.LAM38**x0[7])*(1j), TGTS['GUT_SM'], nl.LAM38**x0[8])
                if m_s < best_same[0]: best_same = (m_s, k, c, blk_s)
                # Also v_l = v0 + 0 (only Hd mixed) and v_l = v0 - 3*c*vk
                for tag, vl in (('vl=v0', v0), ('vl=v0-3c', (v0-3*c*vk)/la.norm(v0-3*c*vk))):
                    L5s = np.tensordot(vl, ts['TL'], (0,0))
                    blk_d = dict(U3=U5_0[:3,:3], Uss=Uss0, D=blk_s['D'],
                                 L=dict(M33=L5s[:3,:3], M_sch=L5s[:3,3:]@la.pinv(L5s[3:,3:])@L5s[3:,:3]))
                    m_d, _, _, _, _ = eval_blk16(blk_d, Unu, r21, nl.LAM38**np.array([x0[0],x0[1],0.]), nl.LAM38**np.array(x0[2:5],float),
                                                 (nl.LAM38**x0[5])*(-1j), nl.LAM38**x0[6], (nl.LAM38**x0[7])*(1j), TGTS['GUT_SM'], nl.LAM38**x0[8])
                    if m_d < best_sep[0]: best_sep = (m_d, k, c, tag, blk_d)
        # Polish top discrete hits on 9 exponents
        r_s = least_squares(lambda p: np.log(np.maximum(eval_blk16(
            best_same[3], Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
            (nl.LAM38**p[5])*(-1j), nl.LAM38**p[6], (nl.LAM38**p[7])*(1j), TGTS['GUT_SM'], nl.LAM38**p[8])[1], 1e-20)), x0, max_nfev=250)
        ms_p, fs_p, _, _, _ = eval_blk16(best_same[3], Unu, r21, nl.LAM38**np.array([r_s.x[0],r_s.x[1],0.]), nl.LAM38**np.array(r_s.x[2:5]),
                                         (nl.LAM38**r_s.x[5])*(-1j), nl.LAM38**r_s.x[6], (nl.LAM38**r_s.x[7])*(1j), TGTS['GUT_SM'], nl.LAM38**r_s.x[8])
        r_d = least_squares(lambda p: np.log(np.maximum(eval_blk16(
            best_sep[4], Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
            (nl.LAM38**p[5])*(-1j), nl.LAM38**p[6], (nl.LAM38**p[7])*(1j), TGTS['GUT_SM'], nl.LAM38**p[8])[1], 1e-20)), x0, max_nfev=250)
        md_p, fd_p, _, _, _ = eval_blk16(best_sep[4], Unu, r21, nl.LAM38**np.array([r_d.x[0],r_d.x[1],0.]), nl.LAM38**np.array(r_d.x[2:5]),
                                         (nl.LAM38**r_d.x[5])*(-1j), nl.LAM38**r_d.x[6], (nl.LAM38**r_d.x[7])*(1j), TGTS['GUT_SM'], nl.LAM38**r_d.x[8])
        rows.append(dict(cfg=nm, top_single_modes=single_modes[:4],
                         split_same_vd_vl={'k': best_same[1], 'c': str(best_same[2]), 'max16': round(ms_p,4), 'worst': f"{nl.NAMES16[int(np.argmax(fs_p))]}({np.max(fs_p):.2f}x)"},
                         split_GJ_vl={'k': best_sep[1], 'c': str(best_sep[2]), 'tag': best_sep[3], 'max16': round(md_p,4), 'worst': f"{nl.NAMES16[int(np.argmax(fd_p))]}({np.max(fd_p):.2f}x)"}))
    return {'worker': 'w6_G10_higgs_modes_and_GJ', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 7: Full E8..E38 tower operators (E12, E14, K8inv2, canonical tower sums)
# ==============================================================================
def w7_full_tower_E8_E12_E14_resolvents():
    t0 = time.time()
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    Ns = [12, 13, 18, 25, 38]
    lams = {N: (1.0 if N == 12 else nl.LAMS[N]) for N in Ns}
    # Canonical parameter-free tower sums over [12, 13, 18, 25, 38]
    tower_ops = {k: B_RAW[k] for k in ('I', '12', '13', '14', '18', '18s', '25', '38', '38_2', 'I+13')}
    tower_ops['sum_unif'] = sum(B_RAW[str(N)] for N in Ns) / 5.0
    tower_ops['sum_1/N'] = sum(B_RAW[str(N)] / N for N in Ns)
    tower_ops['sum_1/(N-8)'] = sum(B_RAW[str(N)] / (N - 8) for N in Ns)
    tower_ops['sum_1/lam'] = sum(B_RAW[str(N)] / lams[N] for N in Ns)
    tower_ops['sum_1/lam2'] = sum(B_RAW[str(N)] / (lams[N]**2) for N in Ns)
    for tag, r in [('r=0.5', 0.5), ('r=1/3', 1/3), ('r=0.25', 0.25), ('r=1/lam38', 1/nl.LAM38), ('r=1/lam38^2', 1/nl.LAM38**2), ('r=1/phi', 1/phi)]:
        tower_ops[f'geom_{tag}'] = sum((r**(4-k)) * B_RAW[str(N)] for k, N in enumerate(Ns))
    # Also test without E12 (13, 18, 25, 38)
    tower_ops['geom38_no12_r0.5'] = B_RAW['38'] + 0.5*B_RAW['25'] + 0.25*B_RAW['18'] + 0.125*B_RAW['13']
    tower_ops['geom38_no12_r0.25'] = B_RAW['38'] + 0.25*B_RAW['25'] + 0.0625*B_RAW['18'] + (0.25**3)*B_RAW['13']

    univ_hits = []
    for nm, H0 in tower_ops.items():
        H = H0.conj()
        rn = nl.build_neu_H(H, 'uniform', 'max_place', 's20_bracket')
        if rn is None: univ_hits.append((999.0, nm, 'nu_sing')); continue
        G20i, v10s = rn; Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk_c0(H, H, H, v10s['Schur10_eig0'])
        if blk is None: univ_hits.append((999.0, nm, 'u_sing')); continue
        best_m = 1e9; best_a = None; best_x = None
        for a0 in ((-math.pi/2, 0., math.pi/2), (-0.6*math.pi, 0.8*math.pi, 0.2*math.pi)):
            r = least_squares(lambda p: np.log(np.maximum(eval_blk16(
                blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                (nl.LAM38**p[5])*np.exp(1j*a0[0]), (nl.LAM38**p[6])*np.exp(1j*a0[1]),
                (nl.LAM38**p[7])*np.exp(1j*a0[2]), TGTS['GUT_SM'], nl.LAM38**p[8])[1], 1e-20)),
                [-25,-11,-3,-9,8,8,0,0,3], max_nfev=150)
            m, f, _, _, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([r.x[0],r.x[1],0.]), nl.LAM38**np.array(r.x[2:5]),
                                       (nl.LAM38**r.x[5])*np.exp(1j*a0[0]), (nl.LAM38**r.x[6])*np.exp(1j*a0[1]),
                                       (nl.LAM38**r.x[7])*np.exp(1j*a0[2]), TGTS['GUT_SM'], nl.LAM38**r.x[8])
            if m < best_m: best_m, best_a, best_x = m, a0, r.x
        if best_x is None: univ_hits.append((999.0, nm, 999.0, 'rank_deg')); continue
        xi = [int(round(v)) for v in best_x]
        mi, fi, _, _, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([xi[0],xi[1],0.]), nl.LAM38**np.array(xi[2:5],float),
                                     (nl.LAM38**xi[5])*np.exp(1j*best_a[0]), (nl.LAM38**xi[6])*np.exp(1j*best_a[1]),
                                     (nl.LAM38**xi[7])*np.exp(1j*best_a[2]), TGTS['GUT_SM'], nl.LAM38**xi[8])
        univ_hits.append((round(best_m,4), nm, round(mi,4), f"{nl.NAMES16[int(np.argmax(fi))]}({np.max(fi):.2f}x)"))
    univ_hits.sort()

    # E12 & I perturbations on Tier1 & Tier2
    perts = []
    for base_nm, mu, md, ml, mnu, x0 in [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2', 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2]),
    ]:
        for add_nm in ('12', 'I', '38_2'):
            for c in (-0.25, -0.125, 0.125, 0.25):
                for sec in ('u', 'd', 'l', 'all'):
                    Hu = (SYM_POOL[mu] + (c*B_RAW[add_nm] if sec in ('u','all') else 0)).conj()
                    Hd = (SYM_POOL[md] + (c*B_RAW[add_nm] if sec in ('d','all') else 0)).conj()
                    Hl = (SYM_POOL[ml] + (c*B_RAW[add_nm] if sec in ('l','all') else 0)).conj()
                    Hnu = (SYM_POOL[mnu] + (c*B_RAW[add_nm] if sec == 'all' else 0)).conj()
                    rn = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
                    if rn is None: continue
                    G20i, v10s = rn; Unu, r21 = nl.nu_sector(G20i, P0)
                    blk = build_blk_c0(Hu, Hd, Hl, v10s['Schur10_eig0'])
                    if blk is None: continue
                    r = least_squares(lambda p: np.log(np.maximum(eval_blk16(
                        blk, Unu, r21, nl.LAM38**np.array([p[0],p[1],0.]), nl.LAM38**np.array(p[2:5]),
                        (nl.LAM38**p[5])*(-1j), nl.LAM38**p[6], (nl.LAM38**p[7])*(1j), TGTS['GUT_SM'], nl.LAM38**p[8])[1], 1e-20)), x0, max_nfev=120)
                    m, f, _, _, _ = eval_blk16(blk, Unu, r21, nl.LAM38**np.array([r.x[0],r.x[1],0.]), nl.LAM38**np.array(r.x[2:5]),
                                               (nl.LAM38**r.x[5])*(-1j), nl.LAM38**r.x[6], (nl.LAM38**r.x[7])*(1j), TGTS['GUT_SM'], nl.LAM38**r.x[8])
                    perts.append((round(m,4), base_nm, f"{sec}+{c}*{add_nm}", f"{nl.NAMES16[int(np.argmax(f))]}({np.max(f):.2f}x)"))
    perts.sort()
    return {'worker': 'w7_full_tower_E8_E12_E14_resolvents', 'elapsed': round(time.time()-t0, 2),
            'top12_univ': univ_hits[:12], 'top10_perts': perts[:10]}

# ==============================================================================
# WORKER 8: Algebraic 8-param pattern & parameter-line compression detector
# ==============================================================================
def w8_algebraic_law_detector():
    t0 = time.time()
    H = lambda k: SYM_POOL[k].conj()
    cfgs = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
        ('Per4', 'E25', 'E38+25/4', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-10,7,8,0,0,3]),
        ('38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
        ('E38', 'E38', 'E38', 'E38', 'E38', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
        ('E25', 'E25', 'E25', 'E25', 'E25', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
        ('38+25/8', 'E38+25/8', 'E38+25/8', 'E38+25/8', 'E38+25/8', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,8,0,0,3]),
    ]
    X_list = []; names = []; blks = {}
    for nm, mu, md, ml, mnu, a0, x0 in cfgs:
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); blk = build_blk_c0(H(mu), H(md), H(ml), v10s['Schur10_eig0'])
        if blk is None: continue
        m9, p9, _, _, _, _ = _fit_9_12(blk, Unu, r21, x0, a0, TGTS['GUT_SM'], False, 3, 400)
        X_list.append(p9); names.append(nm); blks[nm] = (blk, Unu, r21, a0, p9, m9)
    X = np.array(X_list)
    Xc = X - X.mean(axis=0, keepdims=True)
    _, S_full, Vt_full = np.linalg.svd(X, full_matrices=False)
    _, S_cent, Vt_cent = np.linalg.svd(Xc, full_matrices=False)

    # Exact constants in lam38-log units
    ln38 = nl.LN38; phi = (1+math.sqrt(5))/2
    consts = {
        'log38(2)': math.log(2)/ln38, 'log38(3)': math.log(3)/ln38, 'log38(5)': math.log(5)/ln38,
        'log38(phi)': math.log(phi)/ln38, 'log38(pi)': math.log(math.pi)/ln38,
        'log38(lam25)': math.log(nl.LAMS[25])/ln38, 'log38(lam18)': math.log(nl.LAMS[18])/ln38,
        'log38(lam13)': math.log(nl.LAMS[13])/ln38, '9*log38(phi)': 9*math.log(phi)/ln38,
        '4*log38(phi)': 4*math.log(phi)/ln38, '2*log38(3)': 2*math.log(3)/ln38,
    }
    # Test 2-dial, 3-dial, 4-dial compressed algebraic laws on Tier1, Tier2, Tier3
    comp_results = {}
    for nm in ('Tier1', 'Tier2', 'Tier3'):
        blk, Unu, r21, a0, _, m_full = blks[nm]
        def ev_law(ex9):
            return eval_blk16(blk, Unu, r21, nl.LAM38**np.array([ex9[0],ex9[1],0.]), nl.LAM38**np.array(ex9[2:5]),
                              (nl.LAM38**ex9[5])*np.exp(1j*a0[0]), (nl.LAM38**ex9[6])*np.exp(1j*a0[1]),
                              (nl.LAM38**ex9[7])*np.exp(1j*a0[2]), TGTS['GUT_SM'], nl.LAM38**ex9[8])
        # Law 2-dial: s10 = c10*(-9,-4,0), s_dc = c0 + kGJ*(0, 1, 2) or (0,-1,1)? Check converged Tier1 [-25,-11,-3,-9,8]:
        # Notice d1=-3, d2=-9, d3=8! Wait: (-3 - 8) ~ -11? No: (-3, -9, +8): d2-d1 = -6, d3-d2 = +17, d3-d1 = +11!
        # Wait: -d1 - d2? No, look at [-25,-11,-3,-9,8]: -(-3)=3, -(-9)=9 (3:1!), and +8!
        laws = {}
        # A. 3-dial: c10*(-9,-4,0), [d0, d0-d12, d0+d23], [x_u, 0, x_l], tanb=tb
        # Try 3-dial: (c10, kGJ, x_u) with s_dc = -kGJ/2 + [0, -kGJ, +kGJ]?, x_d=0, x_l=0, tb=kGJ/something?
        # Fit 4-dial: [c10, d1, kGJ, tb] -> s10=c10*(-9,-4,0), sdc=[d1, d1-kGJ*0.75, d1+kGJ*1.25], xi=[9, 0, 0]
        r3 = least_squares(lambda z: np.log(np.maximum(ev_law([
            -9*z[0], -4*z[0], z[1], z[1]-0.75*z[2], z[1]+1.25*z[2], z[0]*3.2, 0.0, 0.0, z[0]*1.1])[1], 1e-20)),
            [2.75, -3.0, 9.0], max_nfev=200)
        laws['3dial_scaled'] = round(ev_law([-9*r3.x[0], -4*r3.x[0], r3.x[1], r3.x[1]-0.75*r3.x[2], r3.x[1]+1.25*r3.x[2], r3.x[0]*3.2, 0, 0, r3.x[0]*1.1])[0], 4)
        # B. 4-dial free ratios: s10 = c10*(-9,-4,0), sdc = [d1, d2, d3] -> actually (c10, d1, kGJ, ku)
        r4 = least_squares(lambda z: np.log(np.maximum(ev_law([
            -9*z[0], -4*z[0], z[1], z[1]-z[2], z[1]+1.8*z[2], z[3], 0.0, 0.0, 3.0])[1], 1e-20)),
            [2.75, -3.0, 6.0, 9.0], max_nfev=200)
        laws['4dial_tb3'] = round(ev_law([-9*r4.x[0], -4*r4.x[0], r4.x[1], r4.x[1]-r4.x[2], r4.x[1]+1.8*r4.x[2], r4.x[3], 0, 0, 3.0])[0], 4)
        # C. Free 5-dial: s10 = c10*(-9,-4,0), s_dc = [d1, d2, d3], xi_u = ku, xi_d=0, xi_l=0, tb=3
        r5 = least_squares(lambda z: np.log(np.maximum(ev_law([
            -9*z[0], -4*z[0], z[1], z[2], z[3], z[4], 0.0, 0.0, 3.0])[1], 1e-20)),
            [2.77, -3.0, -9.0, 8.0, 9.0], max_nfev=250)
        laws['5dial_tb3_xdxl0'] = {'max16': round(ev_law([-9*r5.x[0], -4*r5.x[0], r5.x[1], r5.x[2], r5.x[3], r5.x[4], 0, 0, 3.0])[0], 4),
                                   'z': np.round(r5.x, 3).tolist()}
        laws['full9'] = round(m_full, 4)
        comp_results[nm] = laws

    return {'worker': 'w8_algebraic_law_detector', 'elapsed': round(time.time()-t0, 2),
            'names': names, 'X_mean': np.round(X.mean(axis=0), 3).tolist(),
            'S_full': np.round(S_full, 3).tolist(), 'S_centered': np.round(S_cent, 3).tolist(),
            'top2_centered_dirs': np.round(Vt_cent[:2], 3).tolist(),
            'consts_in_lam38': {k: round(v, 4) for k, v in consts.items()},
            'compressed': comp_results}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_exact_rge_yardstick, w2_converged_8param_landscape, w3_overdetermined_ablation_to_1p0,
               w4_SU5_5bar_L_and_nu_warp, w5_pre_schur_5x10_warping, w6_G10_higgs_modes_and_GJ,
               w7_full_tower_E8_E12_E14_resolvents, w8_algebraic_law_detector]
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
