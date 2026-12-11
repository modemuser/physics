"""Run 2044: Fix 5x10 down/lepton decoupling & exact W^10 colour symmetry (8-core structural probe)."""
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
Pc = [p for p in nl.PN if p not in P0]            # ['1', '2', '3']
Pcp = [('1', '2'), ('1', '3'), ('2', '3')]         # 3 light pairs in 5bar
CROSS = [pr for pr in nl.PAIRS if pr not in Pcp and pr != P0]  # 6 heavy/light cross pairs
P7 = CROSS + [P0]                                  # 7 heavy columns in 5bar
P10_ORD = Pcp + P7                                 # full 10 columns in 5bar
H_DN_ALL = {nl.L0[pr] for pr in nl.PAIRS}
H_UP_ALL = set(nl.LB0.values())

POOL = {
    'E8': nl.H_BASE['I'],
    'E38': nl.H_BASE['K8inv'],
    'E38+25/4': nl.H_BASE['K8inv'] + 0.25 * nl.H_BASE['25_J25'],
    'E38+25/2': nl.H_BASE['K8inv'] + 0.5 * nl.H_BASE['25_J25'],
}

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

def sym_op(H):
    return (H + PW10.T @ H @ PW10 + PW10_2.T @ H @ PW10_2) / 3.0

def mod_wt_ex(mode, iL, iR):
    if mode == 'none':
        return 1.0
    u_arr = ORB_U_SYM if mode == 'N_sym' else nl.ORB_U
    u = (u_arr[iL] - u_arr[iR]) / (1.0 - u_arr[iL] * u_arr[iR])
    return float((1.0 - u) / (1.0 + u))

def mk_custom(Hm, rows, cols, Hs, v10, mod='N', cal=None, ru=None, is_lep=False, lr='max_place', strip_signs=False):
    M = np.zeros((len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        rs = (nl.eps(nl.W_TICK, ru[i]) if (ru is not None and not strip_signs) else 1)
        ia = nl.INDEX[a]
        for j, b in enumerate(cols):
            ib = nl.INDEX[b]
            if nl.INNER[ia, ib] != -1:
                continue
            h = e8.neg(nl.add(a, b))
            if h not in Hs:
                continue
            cs = (nl.eps(nl.W_ROOT, cal[j]) if (cal is not None and not strip_signs) else 1)
            vh = np.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
            sw = nl.SQRT[nl.mir_of(b, lr)] if lr else 1.0
            mw = mod_wt_ex(mod, ib if is_lep else ia, ia if is_lep else ib)
            sgn = 1.0 if strip_signs else (rs * cs * nl.eps(a, b) * nl.sgm(h))
            M[i, j] += sgn * vh * Hm[ia, ib] * sw * mw
    return M

def build_5x10_blocks(Hu, Hd, Hl, v10, mod='N', lr='max_place', hs_all=True, strip_signs=False):
    Hs_dn = H_DN_ALL if hs_all else ({nl.L0[P0]} | {nl.L0[pr] for pr in Pcp})
    qu5 = [nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    uc5 = [nl.get_pl(nl.d8['UCc'][c], Pc + list(P0)) for c in range(3)]
    qd5 = [nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc10 = [nl.get_pl(nl.d8['DCc'][c], P10_ORD) for c in range(3)]
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    U5 = [mk_custom(Hu, qu5[c], uc5[c], H_UP_ALL, v10, mod, None, None, False, lr, strip_signs) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5):
        return None
    D5x10 = [mk_custom(Hd, qd5[c], dc10[c], Hs_dn, v10, mod, None, qu5[c], False, lr, strip_signs) for c in range(3)]
    L5x10 = mk_custom(Hl, ec5, lm10, Hs_dn, v10, mod, cal10, None, True, lr, strip_signs)

    # Schur integrate 5x10 -> 3x3: M_eff(xi) = M[:3, :3] - xi * M[:3, 3:] @ pinv(M[3:, 3:]) @ M[3:, :3]
    def split_schur(M):
        M33 = M[:3, :3]
        M37 = M[:3, 3:]
        M23 = M[3:, :3]
        M27 = M[3:, 3:]
        M_sch = M37 @ la.pinv(M27) @ M23
        return dict(M5x10=M, M33=M33, M37=M37, M23=M23, M27=M27, M_sch=M_sch)

    D_sp = [split_schur(M) for M in D5x10]
    L_sp = split_schur(L5x10)
    Uss = [m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5]
    return dict(U3=[m[:3, :3] for m in U5], Uss=Uss, D=D_sp, L=L_sp,
                D5x10=D5x10, L5x10=L5x10, v10=v10)

def eval_3x3(blk, Unu, r21, s_Q, s_uc, s_dc3, s_L3, s_ec, xi_u, xi_d, xi_l, ut='U_tr', tgt=None):
    """Evaluate 16 observables using clean 3x3 Schur-decoupled U, D, L (or 3x10 when xi_d='3x10')."""
    if tgt is None:
        tgt = nl.TGTS['PDG']
    Uc = [(s_Q[:, None] * s_uc[None, :]) * (blk['U3'][c] - xi_u * blk['Uss'][c]) for c in range(3)]
    Dc = [(s_Q[:, None] * s_dc3[None, :]) * (blk['D'][c]['M33'] - xi_d * blk['D'][c]['M_sch']) for c in range(3)]
    Leff = (s_ec[:, None] * s_L3[None, :]) * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])

    if ut == 'U_tr':
        GU = sum(U @ U.conj().T for U in Uc)
        GD = sum(D @ D.conj().T for D in Dc)
    elif ut in ('U_c0', 'U_c1', 'U_c2'):
        ci = int(ut[-1])
        GU = Uc[ci] @ Uc[ci].conj().T
        GD = sum(D @ D.conj().T for D in Dc)
    elif ut == 'omega':
        Uo = Uc[0] + nl.OMEGA_C * Uc[1] + (nl.OMEGA_C**2) * Uc[2]
        Do = Dc[0] + nl.OMEGA_C * Dc[1] + (nl.OMEGA_C**2) * Dc[2]
        GU = Uo @ Uo.conj().T
        GD = Do @ Do.conj().T
    else:  # omega2
        Uo = Uc[0] + (nl.OMEGA_C**2) * Uc[1] + nl.OMEGA_C * Uc[2]
        Do = Dc[0] + (nl.OMEGA_C**2) * Dc[1] + nl.OMEGA_C * Dc[2]
        GU = Uo @ Uo.conj().T
        GD = Do @ Do.conj().T

    evU, UU = np.linalg.eigh(0.5 * (GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5 * (GD + GD.conj().T))
    evL, _ = np.linalg.eigh(Leff @ Leff.conj().T)
    _, Ue = np.linalg.eigh(Leff.conj().T @ Leff)

    mU = np.sqrt(np.maximum(evU, 0))
    mD = np.sqrt(np.maximum(evD, 0))
    mL = np.sqrt(np.maximum(evL, 0))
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

def fit_schur(blk, Unu, r21, ut='U_tr', mode='sL1_free_dc', unified_xi=True, alpha=0.0, tgt=None, nfev=35):
    if tgt is None:
        tgt = nl.TGTS['PDG']
    za = math.cos(alpha) + 1j * math.sin(alpha)
    def unpack(x):
        s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
        if mode == 'sL1_only_s10':
            # 3 params: ex10_0, ex10_1, k_xi (or + k_xid, k_xil)
            s_one = np.ones(3)
            xi_u = (nl.LAM38 ** float(x[2])) * za
            xi_d = xi_u if unified_xi else (nl.LAM38 ** float(x[3])) * za
            xi_l = xi_u if unified_xi else (nl.LAM38 ** float(x[4])) * za
            return s10, s10, s_one, s_one, s10, xi_u, xi_d, xi_l
        elif mode == 'sL1_free_dc':
            # s_L = 1, s_10 shared (2 exps), s_dc3 free (3 exps)
            s_dc = nl.LAM38 ** np.array(x[2:5], float)
            xi_u = (nl.LAM38 ** float(x[5])) * za
            xi_d = xi_u if unified_xi else (nl.LAM38 ** float(x[6])) * za
            xi_l = xi_u if unified_xi else (nl.LAM38 ** float(x[7])) * za
            return s10, s10, s_dc, np.ones(3), s10, xi_u, xi_d, xi_l
        else:  # 'rigid5b_3' (s_L = s_dc on Pcp, 3 exps!)
            s_5b = nl.LAM38 ** np.array(x[2:5], float)
            xi_u = (nl.LAM38 ** float(x[5])) * za
            xi_d = xi_u if unified_xi else (nl.LAM38 ** float(x[6])) * za
            xi_l = xi_u if unified_xi else (nl.LAM38 ** float(x[7])) * za
            return s10, s10, s_5b, s_5b, s10, xi_u, xi_d, xi_l

    if mode == 'sL1_only_s10':
        x0 = [-21., -10., 1.] if unified_xi else [-21., -10., 1., 1., 1.]
    else:
        x0 = [-21., -10., -10., -5., -20., 1.] if unified_xi else [-21., -10., -10., -5., -20., 1., 1., 1.]
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_3x3(blk, Unu, r21, *unpack(x), ut=ut, tgt=tgt)[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=1e-4, xtol=1e-4)
    mc, _, _ = eval_3x3(blk, Unu, r21, *unpack(res.x), ut=ut, tgt=tgt)
    xr = [int(round(v)) for v in res.x]
    mi, fi, pi = eval_3x3(blk, Unu, r21, *unpack(xr), ut=ut, tgt=tgt)
    mz, _, _ = eval_3x3(blk, Unu, r21, *unpack(xr), ut=ut, tgt=nl.TGTS['MZ'])
    return mc, mi, mz, xr, fi, pi

# ==============================================================================
# WORKER 1: True SU(3)_c check — does O_sym + u38_sym/none make c0==c1==c2?
# ==============================================================================
def w1_true_su3_check():
    t0 = time.time()
    out = {}
    for oname in ('E8', 'E38', 'E38+25/4'):
        Hs = sym_op(POOL[oname])
        res_nu = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        if res_nu is None:
            continue
        _, v10s = res_nu
        v10 = v10s['Schur10_eig0']
        out[oname] = {}
        for mod in ('N', 'N_sym', 'none'):
            for strip in (False, True):
                blk = build_5x10_blocks(Hs, Hs, Hs, v10, mod=mod, strip_signs=strip)
                if blk is None:
                    continue
                svU = [la.svdvals(m) for m in blk['U3']]
                svD = [la.svdvals(d['M33']) for d in blk['D']]
                svD5 = [la.svdvals(m) for m in blk['D5x10']]
                dU01 = float(np.max(np.abs(svU[0] - svU[1])))
                dU02 = float(np.max(np.abs(svU[0] - svU[2])))
                dD01 = float(np.max(np.abs(svD[0] - svD[1])))
                dD02 = float(np.max(np.abs(svD[0] - svD[2])))
                dD501 = float(np.max(np.abs(svD5[0] - svD5[1])))
                tag = f"{mod}{'_noSigns' if strip else ''}"
                out[oname][tag] = {
                    'dU_sv(0-1,0-2)': [round(dU01, 7), round(dU02, 7)],
                    'dD33_sv(0-1,0-2)': [round(dD01, 7), round(dD02, 7)],
                    'dD5x10_sv(0-1)': round(dD501, 7),
                    'svU0': np.round(svU[0], 5).tolist(),
                    'svU1': np.round(svU[1], 5).tolist(),
                }
    return {'worker': 'w1_true_su3_check', 'elapsed': round(time.time() - t0, 2), 'checks': out}

# ==============================================================================
# WORKER 2: True colour-invariant (O_sym + N_sym / none) 16-obs fits
# ==============================================================================
def w2_true_su3_fit():
    t0 = time.time()
    hits = []
    for oname in ('E38', 'E38+25/4', 'E38+25/2'):
        Hs = sym_op(POOL[oname])
        res_nu = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        if res_nu is None:
            continue
        G20i, v10s = res_nu
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N_sym', 'none'):
            blk = build_5x10_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            if blk is None:
                continue
            for ut in ('U_tr', 'U_c0', 'omega', 'omega2'):
                for mode in ('rigid5b_3', 'sL1_free_dc', 'sL1_only_s10'):
                    mc, mi, mz, xr, fi, _ = fit_schur(blk, Unu, r21, ut, mode, unified_xi=True, nfev=30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(op=f"sym_{oname}/{mod}", ut=ut, mode=mode, cont=round(mc, 4),
                                     int_pdg=round(mi, 4), int_mz=round(mz, 4),
                                     worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w2_true_su3_fit', 'elapsed': round(time.time() - t0, 2), 'top12': hits[:12]}

# ==============================================================================
# WORKER 3: Full 5x10 block anatomy (ranks, svs, Ue non-diagonality)
# ==============================================================================
def w3_full_5x10_inspect():
    t0 = time.time()
    out = {}
    for oname, Hs in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('sym_E38+25/4', sym_op(POOL['E38+25/4']))):
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        v10 = v10s['Schur10_eig0']
        out[oname] = {}
        for mod in ('N', 'N_sym', 'none'):
            blk = build_5x10_blocks(Hs, Hs, Hs, v10, mod=mod)
            if blk is None:
                continue
            L = blk['L']
            D0 = blk['D'][0]
            Leff = L['M33'] - L['M_sch']
            _, Ue_eff = np.linalg.eigh(Leff.conj().T @ Leff)
            # Measure how far Ue_eff is from anti-diagonal/permutation
            max_col_L = np.max(np.abs(Ue_eff), axis=0)
            out[oname][mod] = {
                'sv_L5x10': np.round(la.svdvals(L['M5x10']), 5).tolist(),
                'sv_L33': np.round(la.svdvals(L['M33']), 5).tolist(),
                'sv_L37': np.round(la.svdvals(L['M37']), 5).tolist(),
                'sv_L23': np.round(la.svdvals(L['M23']), 5).tolist(),
                'sv_L27': np.round(la.svdvals(L['M27']), 5).tolist(),
                'sv_Leff_xi1': np.round(la.svdvals(Leff), 5).tolist(),
                'Ue_eff_max_entries': np.round(max_col_L, 4).tolist(),
                'sv_D0_5x10': np.round(la.svdvals(D0['M5x10']), 5).tolist(),
                'sv_D0_33': np.round(la.svdvals(D0['M33']), 5).tolist(),
                'sv_D0_27': np.round(la.svdvals(D0['M27']), 5).tolist(),
                'sv_Deff0_xi1': np.round(la.svdvals(D0['M33'] - D0['M_sch']), 5).tolist(),
            }
    return {'worker': 'w3_full_5x10_inspect', 'elapsed': round(time.time() - t0, 2), 'anatomy': out}

# ==============================================================================
# WORKER 4: 5x10 Schur-decoupled with EXACT s_L = 1 (SU(2)_L conserved!)
# ==============================================================================
def w4_schur_5x10_sL1():
    t0 = time.time()
    hits = []
    for oname, Hu, Hd, Hl, Hnu in [
        ('E38 uni', POOL['E38'], POOL['E38'], POOL['E38'], POOL['E38']),
        ('E38+25/4 uni', POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4']),
        ('sym_E38+25/4', sym_op(POOL['E38+25/4']), sym_op(POOL['E38+25/4']), sym_op(POOL['E38+25/4']), sym_op(POOL['E38+25/4'])),
    ]:
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N', 'N_sym', 'none'):
            blk = build_5x10_blocks(Hu, Hd, Hl, v10s['Schur10_eig0'], mod=mod)
            if blk is None:
                continue
            for ut in ('U_tr', 'U_c0', 'omega2'):
                for uxi in (True, False):
                    for alpha_tag, alpha in (('0', 0.0), ('pi/2', math.pi / 2)):
                        if not uxi and alpha != 0.0:
                            continue
                        mc, mi, mz, xr, fi, pi = fit_schur(blk, Unu, r21, ut, 'sL1_free_dc', uxi, alpha, nfev=35)
                        wi = int(np.argmax(fi))
                        hits.append(dict(op=f"{oname}/{mod}", ut=ut, uxi=uxi, alpha=alpha_tag,
                                         cont=round(mc, 4), int_pdg=round(mi, 4), int_mz=round(mz, 4),
                                         worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_schur_5x10_sL1', 'elapsed': round(time.time() - t0, 2), 'top14': hits[:14]}

# ==============================================================================
# WORKER 5: 5x10 Schur rigid SU(5) vs 3-param ONLY-s10 (s_L = s_dc = 1)
# ==============================================================================
def w5_schur_5x10_rigid5b():
    t0 = time.time()
    hits = []
    for oname, Hs in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('sym_E38+25/4', sym_op(POOL['E38+25/4']))):
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N', 'N_sym', 'none'):
            blk = build_5x10_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            if blk is None:
                continue
            for ut in ('U_tr', 'U_c0', 'omega2'):
                for mode in ('rigid5b_3', 'sL1_only_s10'):
                    for uxi in (True, False):
                        mc, mi, mz, xr, fi, _ = fit_schur(blk, Unu, r21, ut, mode, uxi, 0.0, nfev=35)
                        wi = int(np.argmax(fi))
                        hits.append(dict(op=f"{oname}/{mod}", ut=ut, mode=mode, uxi=uxi,
                                         cont=round(mc, 4), int_pdg=round(mi, 4), int_mz=round(mz, 4),
                                         worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w5_schur_5x10_rigid5b', 'elapsed': round(time.time() - t0, 2),
            'best_only_s10': [r for r in hits if r['mode'] == 'sL1_only_s10'][:6],
            'best_rigid5b_3': [r for r in hits if r['mode'] == 'rigid5b_3'][:6]}

# ==============================================================================
# WORKER 6: Controls (pure 3x3 no-4X, full 3x10 with s_L=1, bg vs Schur10 v10)
# ==============================================================================
def w6_3x3_and_3x10_controls():
    t0 = time.time()
    Hs = POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    res = {}
    for vtag in ('Schur10_eig0', 'bg'):
        blk = build_5x10_blocks(Hs, Hs, Hs, v10s[vtag], mod='N')
        # 1) Pure 3x3 (xi_d = xi_l = 0, no 4X) with sL=1 vs rigid5b_3
        def ev_3x3_only(s_dc, s_L, x):
            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
            return eval_3x3(blk, Unu, r21, s10, s10, s_dc, s_L, s10, nl.LAM38 ** float(x[-1]), 0.0, 0.0, 'U_c0')
        # fit sL=1, free s_dc3
        r_sL1 = least_squares(lambda x: np.log(np.maximum(eval_3x3(blk, Unu, r21, nl.LAM38**np.array([x[0],x[1],0.]), nl.LAM38**np.array([x[0],x[1],0.]),
                                                                   nl.LAM38**np.array(x[2:5]), np.ones(3), nl.LAM38**np.array([x[0],x[1],0.]),
                                                                   nl.LAM38**float(x[5]), 0.0, 0.0, 'U_c0')[1], 1e-20)),
                              [-21., -10., -10., -5., -20., 1.], bounds=([-45]*6, [45]*6), max_nfev=35)
        m_33_sL1, f1, _ = eval_3x3(blk, Unu, r21, nl.LAM38**np.array([r_sL1.x[0],r_sL1.x[1],0.]), nl.LAM38**np.array([r_sL1.x[0],r_sL1.x[1],0.]),
                                   nl.LAM38**np.array(r_sL1.x[2:5]), np.ones(3), nl.LAM38**np.array([r_sL1.x[0],r_sL1.x[1],0.]),
                                   nl.LAM38**float(r_sL1.x[5]), 0.0, 0.0, 'U_c0')
        r_rig = least_squares(lambda x: np.log(np.maximum(eval_3x3(blk, Unu, r21, nl.LAM38**np.array([x[0],x[1],0.]), nl.LAM38**np.array([x[0],x[1],0.]),
                                                                   nl.LAM38**np.array(x[2:5]), nl.LAM38**np.array(x[2:5]), nl.LAM38**np.array([x[0],x[1],0.]),
                                                                   nl.LAM38**float(x[5]), 0.0, 0.0, 'U_c0')[1], 1e-20)),
                              [-21., -10., -10., -5., -20., 1.], bounds=([-45]*6, [45]*6), max_nfev=35)
        m_33_rig, f2, _ = eval_3x3(blk, Unu, r21, nl.LAM38**np.array([r_rig.x[0],r_rig.x[1],0.]), nl.LAM38**np.array([r_rig.x[0],r_rig.x[1],0.]),
                                   nl.LAM38**np.array(r_rig.x[2:5]), nl.LAM38**np.array(r_rig.x[2:5]), nl.LAM38**np.array([r_rig.x[0],r_rig.x[1],0.]),
                                   nl.LAM38**float(r_rig.x[5]), 0.0, 0.0, 'U_c0')
        # 2) Full 3x10 with s_L = 1 (all 10 columns of L and D, top-3 rows Pc)
        D310 = [m[:3, :] for m in blk['D5x10']]
        L310 = blk['L5x10'][:3, :]
        def ev_3x10(x):
            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
            sdc3 = nl.LAM38 ** np.array(x[2:5], float)
            sdc10 = np.concatenate([sdc3, np.ones(7)])
            Uc = [(s10[:, None]*s10[None, :])*(blk['U3'][c] - (nl.LAM38**float(x[5]))*blk['Uss'][c]) for c in range(3)]
            Dc = [s10[:, None]*D310[c]*sdc10[None, :] for c in range(3)]
            GU = Uc[0]@Uc[0].conj().T; GD = sum(D@D.conj().T for D in Dc)
            evU, UU = np.linalg.eigh(0.5*(GU+GU.conj().T)); evD, UD = np.linalg.eigh(0.5*(GD+GD.conj().T))
            Lm = s10[:, None] * L310  # s_L = 1 on all 10!
            evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
            _, _, Vhl = la.svd(Lm); Ua, _, Vha = la.svd(Vhl[:3, :3].conj().T); Ue = Ua @ Vha
            mU, mD, mL = np.sqrt(np.maximum(evU,0)), np.sqrt(np.maximum(evD,0)), np.sqrt(np.maximum(evL,0))
            if mU[0]<=1e-18*mU[2] or mD[0]<=1e-18*mD[2] or mL[0]<=1e-18*mL[2]: return 1e9, np.ones(16)*1e9
            V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
            s13 = float(abs(Up[0,2])**2); c13 = max(1e-30, 1-s13)
            J = float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))
            preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                              mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(J),
                              float(abs(Up[0,1])**2)/c13, float(abs(Up[1,2])**2)/c13, s13, r21])
            facs = np.maximum(preds/nl.TGTS['PDG'], nl.TGTS['PDG']/np.maximum(preds,1e-30))
            return float(np.max(facs)), facs
        r_310 = least_squares(lambda x: np.log(np.maximum(ev_3x10(x)[1], 1e-20)), [-21., -10., -10., -5., -20., 1.], bounds=([-45]*6, [45]*6), max_nfev=35)
        m_310, _ = ev_3x10(r_310.x)
        # 3) 5x10 Schur with sL=1 on this v10
        m_sch, _, _, x_sch, _, _ = fit_schur(blk, Unu, r21, 'U_c0', 'sL1_free_dc', True, 0.0, nfev=35)
        res[vtag] = {
            '3x3_no4X_sL1': round(m_33_sL1, 4), '3x3_no4X_rig5b': round(m_33_rig, 4),
            '3x10_all10_sL1': round(m_310, 4), '5x10_schur_sL1': round(m_sch, 4), '5x10_ex': x_sch
        }
    return {'worker': 'w6_3x3_and_3x10_controls', 'elapsed': round(time.time() - t0, 2), 'controls': res}

# ==============================================================================
# WORKER 7: Georgi-Jarlskog & colour-sum vs lepton ratio without scales
# ==============================================================================
def w7_georgi_jarlskog_ratio():
    t0 = time.time()
    out = {}
    for oname, Hs in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('sym_E38+25/4', sym_op(POOL['E38+25/4']))):
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        out[oname] = {}
        for mod in ('N', 'N_sym', 'none'):
            blk = build_5x10_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            if blk is None:
                continue
            for xi_val in (0.0, 1.0, nl.LAM38):
                L_eff = blk['L']['M33'] - xi_val * blk['L']['M_sch']
                Deff = [blk['D'][c]['M33'] - xi_val * blk['D'][c]['M_sch'] for c in range(3)]
                mL = np.sqrt(np.maximum(np.linalg.eigvalsh(L_eff @ L_eff.conj().T), 0))
                ratios = {}
                for ut in ('U_tr', 'U_c0', 'omega', 'omega2'):
                    if ut == 'U_tr':
                        GD = sum(D @ D.conj().T for D in Deff)
                    elif ut == 'U_c0':
                        GD = Deff[0] @ Deff[0].conj().T
                    elif ut == 'omega':
                        Do = Deff[0] + nl.OMEGA_C*Deff[1] + (nl.OMEGA_C**2)*Deff[2]; GD = Do @ Do.conj().T
                    else:
                        Do = Deff[0] + (nl.OMEGA_C**2)*Deff[1] + nl.OMEGA_C*Deff[2]; GD = Do @ Do.conj().T
                    mD = np.sqrt(np.maximum(np.linalg.eigvalsh(0.5*(GD+GD.conj().T)), 0))
                    ratios[ut] = np.round(mD / np.maximum(mL, 1e-30), 3).tolist()
                out[oname][f"{mod}_xi{round(xi_val,2)}"] = ratios
    return {'worker': 'w7_georgi_jarlskog_ratio', 'elapsed': round(time.time() - t0, 2), 'mD_over_mL': out}

# ==============================================================================
# WORKER 8: Zero/1-dial tests with integer MZ & height exponents on 5x10 Schur
# ==============================================================================
def w8_zero_dial_MZ_check():
    t0 = time.time()
    laws_10 = {
        'MZ_approx(-21,-10,0)': [-21., -10., 0.],
        'double_ht(-18,-8,0)': [-18., -8., 0.],
        'ht(-9,-4,0)': [-9., -4., 0.],
        'tower(-25,-15,0)': [-25., -15., 0.],
        'lep_MZ(-19,-10,0)': [-19., -10., 0.],
    }
    rows = []
    for oname, Hs in (('E38+25/4', POOL['E38+25/4']), ('sym_E38+25/4', sym_op(POOL['E38+25/4']))):
        G20i, v10s = nl.build_neu_H(Hs, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        for mod in ('N', 'N_sym'):
            blk = build_5x10_blocks(Hs, Hs, Hs, v10s['Schur10_eig0'], mod=mod)
            if blk is None:
                continue
            for lname, ex10 in laws_10.items():
                s10 = nl.LAM38 ** np.array(ex10, float)
                for ut in ('U_tr', 'U_c0', 'omega2'):
                    # 1-dial: only k_xi free (s_dc = s_L = 1)
                    r1 = least_squares(lambda p: np.log(np.maximum(eval_3x3(blk, Unu, r21, s10, s10, np.ones(3), np.ones(3), s10,
                                                                             nl.LAM38**float(p[0]), nl.LAM38**float(p[0]), nl.LAM38**float(p[0]), ut, nl.TGTS['MZ'])[1], 1e-20)),
                                       [1.0], bounds=([-20.], [20.]), max_nfev=25)
                    k_int = int(round(r1.x[0]))
                    m_mz, fm, _ = eval_3x3(blk, Unu, r21, s10, s10, np.ones(3), np.ones(3), s10,
                                           nl.LAM38**k_int, nl.LAM38**k_int, nl.LAM38**k_int, ut, nl.TGTS['MZ'])
                    m_pdg, fp, _ = eval_3x3(blk, Unu, r21, s10, s10, np.ones(3), np.ones(3), s10,
                                            nl.LAM38**k_int, nl.LAM38**k_int, nl.LAM38**k_int, ut, nl.TGTS['PDG'])
                    rows.append(dict(op=f"{oname}/{mod}", law=lname, ut=ut, k_xi=k_int,
                                     mz_int=round(m_mz, 4), pdg_int=round(m_pdg, 4)))
    rows.sort(key=lambda r: min(r['mz_int'], r['pdg_int']))
    return {'worker': 'w8_zero_dial_MZ_check', 'elapsed': round(time.time() - t0, 2), 'top12': rows[:12]}

if __name__ == '__main__':
    t0 = time.time()
    workers = [
        w1_true_su3_check, w2_true_su3_fit, w3_full_5x10_inspect, w4_schur_5x10_sL1,
        w5_schur_5x10_rigid5b, w6_3x3_and_3x10_controls, w7_georgi_jarlskog_ratio, w8_zero_dial_MZ_check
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
