"""Run 2043: Four conceptual probes (SU(2)_L vs SU(5), W^10 colour symmetry, native integer origin, combined exact symmetries)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import json, time, math, itertools, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import sims.neu_lib as nl

POOL = {
    'E8': nl.H_BASE['I'], 'E12': nl.H_BASE['Q12'], 'E13': nl.H_BASE['13_J13'],
    'E18': nl.H_BASE['18_J18'], 'E18s': nl.H_BASE['Q18_skew'], 'E25': nl.H_BASE['25_J25'],
    'E38': nl.H_BASE['K8inv'], 'E38+25/4': nl.H_BASE['K8inv'] + 0.25*nl.H_BASE['25_J25'],
    'E38+25/2': nl.H_BASE['K8inv'] + 0.5*nl.H_BASE['25_J25'],
}
P0 = ('4', 'X')
P_TO_S5B_IDX = {pr: i for i, pr in enumerate([('1', '2'), ('1', '3'), ('2', '3')])} | {P0: 3}

def build_W10_perm():
    W10 = np.linalg.matrix_power(nl.d8['W'], 10)
    P_W10 = np.zeros((240, 240), np.float64)
    for i, r in enumerate(nl.d8['ROOTS']):
        rn = tuple(int(round(x)) for x in (W10 @ np.array(r, float)))
        j = nl.d8['INDEX'][rn]
        P_W10[j, i] = 1.0
    return W10, P_W10

def sym_op(H, PW):
    PW2 = PW @ PW
    return (H + PW.T @ H @ PW + PW2.T @ H @ PW2) / 3.0

def eval_general(blk, Unu, r21, s_Q, s_uc, s_dc, s_L, s_ec, xi4_val, ut='U_c0', tgt=None, ue_mode='Ls'):
    """Evaluate 16 observables with explicit per-multiplet weights (s_L=1 allowed cleanly)."""
    if tgt is None: tgt = nl.TGTS['PDG']
    Uc = [(s_Q[:, None] * s_uc[None, :]) * (blk['U3'][c] - xi4_val * blk['Uss'][c]) for c in range(3)]
    Dc = [(s_Q[:, None] * s_dc[None, :]) * blk['Dw0'][c] for c in range(3)]
    if ut == 'U_tr':
        GU = sum(U @ U.conj().T for U in Uc); GD = sum(D @ D.conj().T for D in Dc)
    elif ut in ('U_c0', 'U_c1', 'U_c2'):
        c = int(ut[-1])
        GU = Uc[c] @ Uc[c].conj().T; GD = sum(D @ D.conj().T for D in Dc)
    elif ut == 'omega':
        Uo = Uc[0] + nl.OMEGA_C*Uc[1] + (nl.OMEGA_C**2)*Uc[2]
        Do = Dc[0] + nl.OMEGA_C*Dc[1] + (nl.OMEGA_C**2)*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    else:  # omega^2
        Uo = Uc[0] + (nl.OMEGA_C**2)*Uc[1] + nl.OMEGA_C*Uc[2]
        Do = Dc[0] + (nl.OMEGA_C**2)*Dc[1] + nl.OMEGA_C*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = s_ec[:, None] * blk['Ls0'] * s_L[:3][None, :]
    Lm = s_ec[:, None] * blk['Lw0'] * s_L[None, :]
    evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
    if ue_mode == 'Ls':
        _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    else:
        _, _, Vhl = la.svd(Lm); Ua, _, Vha = la.svd(Vhl[:3, :3].conj().T); Ue = Ua @ Vha
    mU, mD, mL = np.sqrt(np.maximum(evU, 0)), np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16)*1e9, np.zeros(16)
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds/tgt, tgt/np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

def fit_unscaled_L(blk, Unu, r21, ut='U_c0', mode='shared_10', alpha=0.0, tgt=None, x0=None, nfev=35):
    """Exact s_L = 1 (pure SU(2)_L invariant).
    mode='shared_10': x = [ex10_0, ex10_1, exdc_0..3, k_xi] (7 DOF, same DOF count as rigid 5bar!)
    mode='ec_span29': x = [ex10_0, ex10_1, exdc_0..3, k_xi, ec_mid] with ec=[ec0_29, ec_mid, 0] or [0, ec_mid, 29] -> 8/7 DOF.
    mode='split_ec':  x = [ex10_0, ex10_1, exec_0, exec_1, exdc_0..3, k_xi] (9 DOF)
    """
    if tgt is None: tgt = nl.TGTS['PDG']
    s_L = np.ones(4, float)
    z_a = math.cos(alpha) + 1j * math.sin(alpha)
    def unpack(x):
        if mode == 'shared_10':
            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
            s_dc = nl.LAM38 ** np.array(x[2:6], float)
            return s10, s10, s_dc, s_L, s10, (nl.LAM38 ** float(x[6])) * z_a
        elif mode == 'split_ec':
            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
            s_ec = nl.LAM38 ** np.array([x[2], x[3], 0.0])
            s_dc = nl.LAM38 ** np.array(x[4:8], float)
            return s10, s10, s_dc, s_L, s_ec, (nl.LAM38 ** float(x[8])) * z_a
        elif mode == 'ec_free_shift':
            # Same internal ratio for ec except overall offset or span 29 check
            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0])
            s_ec = nl.LAM38 ** np.array([29.0, x[2], 0.0])
            s_dc = nl.LAM38 ** np.array(x[3:7], float)
            return s10, s10, s_dc, s_L, s_ec, (nl.LAM38 ** float(x[7])) * z_a
    if x0 is None:
        if mode == 'shared_10': x0 = [-25., -15., -20., -6., -34., -29., 1.]
        elif mode == 'split_ec': x0 = [-25., -15., -29., -19., -20., -6., -34., -29., 1.]
        else: x0 = [-25., -15., 19., -20., -6., -34., -29., 1.]
    n = len(x0)
    res = least_squares(lambda x: np.log(np.maximum(eval_general(blk, Unu, r21, *unpack(x), ut=ut, tgt=tgt)[1], 1e-20)),
                        x0, bounds=([-45]*n, [45]*n), max_nfev=nfev, ftol=1e-4, xtol=1e-4)
    mc, _, _ = eval_general(blk, Unu, r21, *unpack(res.x), ut=ut, tgt=tgt)
    xr = [int(round(v)) for v in res.x]
    mi, fi, pi = eval_general(blk, Unu, r21, *unpack(xr), ut=ut, tgt=tgt)
    mz, _, _ = eval_general(blk, Unu, r21, *unpack(xr), ut=ut, tgt=nl.TGTS['MZ'])
    return mc, mi, mz, xr, fi, pi, res.x

# ==============================================================================
# WORKER 1: Mystery 1A — Exact s_L = 1 (unscaled L^0 & L^- -> exact SU(2)_L)
# ==============================================================================
def w1_unscaled_L_su2():
    t0 = time.time()
    cfgs = [
        ('E38+25/4 uni', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', ('U_c0', 'omega', 'omega2', 'U_tr')),
        ('omega (38,18,25,38)', 'E38', 'E18', 'E25', 'E38', ('omega', 'omega2', 'U_c0')),
        ('omega2 (38,18+25/4,25,38)', 'E38', 'E38', 'E25', 'E38', ('omega2', 'U_c0')),
        ('U_tr (18,38,38,38)', 'E18', 'E38', 'E38', 'E38', ('U_tr',)),
        ('U_tr (18,13,25,38)', 'E18', 'E13', 'E25', 'E38', ('U_tr',)),
        ('per4 (25/4,38,25/4,25/2)', 'E38+25/4', 'E38', 'E38+25/4', 'E38+25/2', ('U_c0', 'U_tr', 'omega2')),
    ]
    results = []
    for cname, u, d, l, nu, uts in cfgs:
        G20i, v10s = nl.build_neu_H(POOL[nu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        Hd = POOL[d] if cname != 'omega2 (38,18+25/4,25,38)' else (POOL['E18'] + 0.25*POOL['E25'])
        for mod in ('N', 'sech2') if u == 'E18' else ('N',):
            blk = nl.build_sector_blocks(POOL[u], Hd, POOL[l], P0, 'max_place', v10s['Schur10_eig0'], mod)
            if blk is None: continue
            # Also get baseline rigid-5bar score
            for ut in uts:
                m_rig, _, x_rig = nl.fit_ex(blk, Unu, r21, ut, max_nfev=30)
                for smode in ('shared_10', 'split_ec', 'ec_free_shift'):
                    x0 = None
                    if smode == 'shared_10':
                        # Try both sign conventions on ec (-29 vs +29)
                        best_t = None
                        for xinit in ([-25., -15., -20., -6., -34., -29., 1.], [-29., -19., -20., -6., -34., -29., 1.], [29., 19., -20., -6., -34., -29., 1.]):
                            cand = fit_unscaled_L(blk, Unu, r21, ut, smode, 0.0, None, xinit, nfev=30)
                            if best_t is None or cand[0] < best_t[0]: best_t = cand
                        mc, mi, mz, xr, fi, pi, xc = best_t
                    else:
                        xinit = ([-25.,-15., 29., 19., -20.,-6.,-34.,-29., 1.] if smode == 'split_ec' else [-25.,-15., 19., -20.,-6.,-34.,-29., 1.])
                        mc, mi, mz, xr, fi, pi, xc = fit_unscaled_L(blk, Unu, r21, ut, smode, 0.0, None, xinit, nfev=30)
                    wi = int(np.argmax(fi))
                    results.append(dict(cfg=f"{cname}/{mod}", ut=ut, mode=smode, rigid_5b=round(m_rig, 4),
                                        cont=round(mc, 4), int_pdg=round(mi, 4), int_mz=round(mz, 4),
                                        worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    results.sort(key=lambda r: r['cont'])
    return {'worker': 'w1_unscaled_L_su2', 'elapsed': round(time.time()-t0, 2), 'top10': results[:10],
            'best_shared10': [r for r in results if r['mode']=='shared_10'][:4],
            'best_utr': [r for r in results if r['ut']=='U_tr'][:4]}

# ==============================================================================
# WORKER 2: Mystery 1B — Rigid SU(5) with S_20 weights inside M_S
# ==============================================================================
def w2_su5_seesaw_cancel():
    t0 = time.time()
    Hnu, Hu, Hd, Hl = POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4']
    B0 = np.zeros((20, 20), np.complex128)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hnu[nl.INDEX[a], nl.INDEX[b]] * w
    Mss = np.zeros((20, 20), np.complex128)
    for i, j, a, b, s in nl.NEU_M:
        w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hnu[nl.INDEX[a], nl.INDEX[b]] * w
    # Map S20_L ordered pairs (p, q) and L0/LB0 unordered pairs to s5b weights!
    s20_pq = [nl.d8['places'][r] for r in nl.S20_L]  # list of (p, q)
    # Build fundamental 5-place weights from pair weights? Let's test direct pair weights & place weights!
    def eval_rule(rule_name, ex, gam=1.0):
        s5b = nl.LAM38 ** np.array(ex[2:6], float)
        w_pair = np.array([s5b[P_TO_S5B_IDX[pr]] if pr in P_TO_S5B_IDX else 1.0 for pr in nl.PAIRS], float)
        rw_L = np.concatenate([w_pair, w_pair]) ** gam
        # Place weights for S20(p,q): fit fundamental place weights p_w['1'..'X'] from s5b or test inverse L
        if rule_name == 'B_S_cancel_noL':
            # D_L = 1, only S20 scaled -> test if S20 cancels inside B M_S^{-1} B^H
            rw_L_use = np.ones(20, float)
            rw_S = np.ones(20, float)
            for idx_s, (p, q) in enumerate(s20_pq):
                pr = tuple(sorted((p, q)))
                rw_S[idx_s] = (s5b[P_TO_S5B_IDX[pr]] if pr in P_TO_S5B_IDX else 1.0) ** gam
            Bs = B0 * rw_S[None, :]
            Ms = (rw_S[:, None] * Mss) * rw_S[None, :]
        else:
            # Rigid SU(5): rw_L IS scaled on L^0, test whether rw_S (p*q or p/q or pair) cancels or stays huge
            rw_L_use = rw_L
            rw_S = np.ones(20, float)
            # Also try fundamental place scales on PN=('1','2','3','4','X'): approximate least-squares log(w_pair) ~ a_p + a_q
            # Wait: for rule 'fund_pq', map L0 pairs by a_p + a_q and S20 by exp(a_p +- a_q)!
            for idx_s, (p, q) in enumerate(s20_pq):
                pr = tuple(sorted((p, q)))
                val = (s5b[P_TO_S5B_IDX[pr]] if pr in P_TO_S5B_IDX else 1.0) ** gam
                if rule_name == 'L_and_S_same': rw_S[idx_s] = val
                elif rule_name == 'L_and_S_inv': rw_S[idx_s] = 1.0 / val
                elif rule_name == 'L_and_S_B_no_MS': rw_S[idx_s] = 1.0 / val
            Bs = (rw_L_use[:, None] * B0) * (1.0 if rule_name == 'L_and_S_B_no_MS' else rw_S[None, :])
            Ms = Mss if rule_name == 'L_and_S_B_no_MS' else ((rw_S[:, None] * Mss) * rw_S[None, :])
        try:
            Me = -Bs @ la.inv(Ms) @ Bs.conj().T
            U, sv, _ = la.svd(Me)
        except Exception:
            return 1e9, np.ones(16)*1e9, np.zeros(16)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
        Unu, r21 = nl.nu_sector(G20i, P0)
        G10 = la.pinvh(0.5*(G20i[:10, :10] + G20i[:10, :10].conj().T))
        _, U10 = np.linalg.eigh(0.5*(G10 + G10.conj().T))
        blk = nl.build_sector_blocks(Hu, Hd, Hl, P0, 'max_place', U10[:, 0], 'N')
        if blk is None: return 1e9, np.ones(16)*1e9, np.zeros(16)
        return nl.eval_scales(blk, Unu, r21, ex, 'U_c0')

    # Also test exact fundamental 5-place weights (p1,p2,p3,p4,pX) on L^0/d^c/S20
    ex0 = [-25., -15., -20., -6., -34., -29., 1.]
    summary = []
    for rname in ('B_S_cancel_noL', 'L_and_S_same', 'L_and_S_inv', 'L_and_S_B_no_MS'):
        for gam in (1.0, 0.25):
            mc_fixed, _, _ = eval_rule(rname, ex0, gam)
            res = least_squares(lambda x: np.log(np.maximum(eval_rule(rname, x, gam)[1], 1e-20)),
                                ex0, bounds=([-45]*6+[-20], [45]*6+[20]), max_nfev=30, ftol=1e-4, xtol=1e-4)
            mc_fit, _, _ = eval_rule(rname, res.x, gam)
            xr = [int(round(v)) for v in res.x]
            mi_fit, fi, _ = eval_rule(rname, xr, gam)
            summary.append(dict(rule=rname, gam=gam, fixed_ex0=round(mc_fixed, 4) if mc_fixed < 1e8 else 1e9,
                                fit_cont=round(mc_fit, 4), fit_int=round(mi_fit, 4), ex=xr))
    return {'worker': 'w2_su5_seesaw_cancel', 'elapsed': round(time.time()-t0, 2), 'rows': summary}

# ==============================================================================
# WORKER 3: Mystery 2A — Exact W^{10} colour-symmetrized operators O_sym
# ==============================================================================
def w3_color_sym_ops():
    t0 = time.time()
    W10, PW = build_W10_perm()
    # Algebraic diagnostics: check how W10 acts on colour of Q/u^c/d^c and how O_sym affects blocks
    diag = {}
    for k, H in POOL.items():
        if '+' in k: continue
        Hs = sym_op(H, PW)
        comm_err = float(la.norm(PW @ H - H @ PW) / max(1e-30, la.norm(H)))
        diag[k] = round(comm_err, 4)

    SYM_POOL = {k: sym_op(H, PW) for k, H in POOL.items()}
    # Verify U3[0] vs U3[1] vs U3[2] spectral equivalence under O_sym
    G20i_base, v10s_base = nl.build_neu_H(SYM_POOL['E38'], 'uniform', 'max_place', 's20_bracket')
    Unu_b, r21_b = nl.nu_sector(G20i_base, P0)
    blk_test = nl.build_sector_blocks(SYM_POOL['E38+25/4'], SYM_POOL['E38+25/4'], SYM_POOL['E38+25/4'], P0, 'max_place', v10s_base['Schur10_eig0'], 'N')
    col_diff = {}
    for nm, mats in (('U3', blk_test['U3']), ('Dw0', blk_test['Dw0'])):
        svs = [np.round(la.svdvals(m), 6).tolist() for m in mats]
        diffs = [float(la.norm(mats[0] - mats[1])), float(la.norm(mats[1] - mats[2]))]
        col_diff[nm] = {'svs': svs, 'raw_diffs': [round(d, 5) for d in diffs]}
    lep_vs_dn = float(la.norm(blk_test['Dw0'][0] - blk_test['Lw0']))

    # Scan single & blended O_sym (both rigid 5bar and exact s_L=1) across U_c0, U_tr, omega, omega2
    hits = []
    # Also include asymmetric nu? Check both nu=SYM_POOL[nu] and original POOL[nu]
    for cname, u, d, l, nu in [
        ('sym_E38', 'E38', 'E38', 'E38', 'E38'),
        ('sym_E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4'),
        ('sym_E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2'),
        ('sym_(18,38,38,38)', 'E18', 'E38', 'E38', 'E38'),
        ('sym_(38,18,25,38)', 'E38', 'E18', 'E25', 'E38'),
        ('sym_(18,13,25,38)', 'E18', 'E13', 'E25', 'E38'),
        ('sym_(38+25/4,38,38+25/4,38+25/2)', 'E38+25/4', 'E38', 'E38+25/4', 'E38+25/2'),
    ]:
        res_nu = nl.build_neu_H(SYM_POOL[nu], 'uniform', 'max_place', 's20_bracket')
        if res_nu is None: continue
        G20i, v10s = res_nu
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = nl.build_sector_blocks(SYM_POOL[u], SYM_POOL[d], SYM_POOL[l], P0, 'max_place', v10s['Schur10_eig0'], 'N')
        if blk is None: continue
        for ut in ('U_tr', 'U_c0', 'omega', 'omega2'):
            mc, fc, xc = nl.fit_ex(blk, Unu, r21, ut, max_nfev=30)
            mi, mz, xr, fi, _ = nl.polish_int(blk, Unu, r21, xc, ut)
            mcL, miL, mzL, xrL, fiL, _, _ = fit_unscaled_L(blk, Unu, r21, ut, 'shared_10', 0.0, None, [-25.,-15.,-20.,-6.,-34.,-29.,1.], nfev=30)
            hits.append(dict(cfg=cname, ut=ut, rig_cont=round(mc, 4), rig_int=round(mi, 4), rig_mz=round(mz, 4),
                             sL1_cont=round(mcL, 4), sL1_int=round(miL, 4), rig_ex=xr, sL1_ex=xrL))
    hits.sort(key=lambda r: min(r['rig_cont'], r['sL1_cont']))
    return {'worker': 'w3_color_sym_ops', 'elapsed': round(time.time()-t0, 2),
            'W10_comm_err': diag, 'col_diff': col_diff, 'lep_vs_dn_norm': round(lep_vs_dn, 5), 'top12': hits[:12]}

# ==============================================================================
# WORKER 4: Mystery 2B — W^10 Fourier modes + omega^2 + i-seesaw depth
# ==============================================================================
def w4_color_fourier_omega2():
    t0 = time.time()
    _, PW = build_W10_perm()
    PW2 = PW @ PW
    om = nl.OMEGA_C
    fourier_norms = {}
    for k, H in POOL.items():
        if '+' in k: continue
        Hk = [(H + (om**(-m))*(PW.T @ H @ PW) + (om**(-2*m))*(PW2.T @ H @ PW2))/3.0 for m in (0, 1, 2)]
        tot = max(1e-30, la.norm(H))
        fourier_norms[k] = [round(float(la.norm(x)/tot), 4) for x in Hk]

    # Deepen omega^2 + alpha sweep on best configs
    H18p = nl.H_BASE['18_J18'] + 0.25*nl.H_BASE['25_J25']
    cfgs = [
        ('(38, 18+25/4, 25, 38)', POOL['E38'], H18p, POOL['E25'], POOL['E38']),
        ('(38, 18+25/4, 25, 38+25/4)', POOL['E38'], H18p, POOL['E25'], POOL['E38+25/4']),
        ('(38, 18+25/4, 25, 38+25/2)', POOL['E38'], H18p, POOL['E25'], POOL['E38+25/2']),
        ('(38, 18, 25, 38)', POOL['E38'], POOL['E18'], POOL['E25'], POOL['E38']),
        ('sym_(38, 18+25/4, 25, 38)', sym_op(POOL['E38'], PW), sym_op(H18p, PW), sym_op(POOL['E25'], PW), sym_op(POOL['E38'], PW)),
    ]
    alpha_hits = []
    for cname, Hu, Hd, Hl, Hnu in cfgs:
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = nl.build_sector_blocks(Hu, Hd, Hl, P0, 'max_place', v10s['Schur10_eig0'], 'N')
        if blk is None: continue
        for ut in ('omega2', 'omega', 'U_tr'):
            for a_tag, alpha in (('0', 0.0), ('pi/4', math.pi/4), ('pi/2', math.pi/2), ('-pi/2', -math.pi/2)):
                for sL_mode in ('rigid5b', 'sL1'):
                    if sL_mode == 'sL1':
                        mc, mi, mz, xr, fi, pi, _ = fit_unscaled_L(blk, Unu, r21, ut, 'shared_10', alpha, None, [-21.,-15.,-23.,-2.,-8.,-31.,1.], nfev=30)
                    else:
                        z_a = math.cos(alpha) + 1j * math.sin(alpha)
                        s_one = np.ones(3)
                        def ev_r(x):
                            s10 = nl.LAM38 ** np.array([x[0], x[1], 0.0]); s5b = nl.LAM38 ** np.array(x[2:6], float)
                            return eval_general(blk, Unu, r21, s10, s10, s5b, s5b, s10, (nl.LAM38**float(x[6]))*z_a, ut)
                        res = least_squares(lambda x: np.log(np.maximum(ev_r(x)[1], 1e-20)), [-21.,-15.,-23.,-2.,-8.,-31.,1.],
                                            bounds=([-45]*6+[-20], [45]*6+[20]), max_nfev=30, ftol=1e-4, xtol=1e-4)
                        mc, _, _ = ev_r(res.x); xr = [int(round(v)) for v in res.x]
                        mi, fi, pi = ev_r(xr); mz = mi
                    wi = int(np.argmax(fi))
                    alpha_hits.append(dict(cfg=cname, ut=ut, alpha=a_tag, sL=sL_mode, cont=round(mc, 4), int_pdg=round(mi, 4),
                                           worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    alpha_hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w4_color_fourier_omega2', 'elapsed': round(time.time()-t0, 2),
            'fourier_Z3_norms': fourier_norms, 'top12': alpha_hits[:12]}

# ==============================================================================
# WORKER 5: Mystery 3A — Native E8..E38 integer coordinate census & 0/1-dial tests
# ==============================================================================
def w5_native_integer_census():
    t0 = time.time()
    d = nl.d8
    W1 = d['W']; Wc = d['c8']
    # Build c8 and W orbit positions from a chosen base root per orbit
    def orbit_steps(M, r0):
        cur = np.array(r0, float)
        mp = {}
        for k in range(40):
            rt = tuple(int(round(x)) for x in cur)
            if rt in mp: break
            mp[rt] = k
            cur = M @ cur
        return mp

    # Representative roots for (1, 2, 3, 4, X) in QUc, UCc, EC and pairs in L0, LM, DCc
    rep_10 = {}
    for name, rlist in (('QUc_c0', d['QUc'][0]), ('UCc_c0', d['UCc'][0]), ('EC', d['EC'])):
        by_gen = {}
        for r in rlist:
            g = d['places'][r][0]
            by_gen.setdefault(g, []).append(r)
        rep_10[name] = by_gen

    Pcp_all = [('1','2'), ('1','3'), ('2','3'), ('4','X')]
    rep_5b = {'L0': {pr: d['L0'][pr] for pr in Pcp_all},
              'LM': {d['places'][r]: r for r in d['LM'] if d['places'][r] in Pcp_all}}

    # Inspect integer coordinates on EC (all 6 roots? Check!) and QUc_c0 and L0
    tables = {}
    for nm, by_g in rep_10.items():
        tables[nm] = {}
        for g in ('1', '2', '3'):
            rows = []
            for r in by_g[g]:
                ht = int(sum(r))
                mir = nl.mir_of(r, 'max_place')
                qbits = [int(round(np.real(nl.H_BASE[q][nl.INDEX[r], nl.INDEX[r]]))) for q in ('I','Q12','Q14')]
                ol = d['OL'][r]
                rows.append(dict(r=r, ht=ht, mir=mir, u38=round(float(nl.ORB_U[nl.INDEX[r]]), 5),
                                 tl_gen=d['TL'][r].generation, ol=str((ol.kind, ol.generation, ol.colour))))
            tables[nm][g] = rows
    tables['L0'] = {}
    for pr in Pcp_all:
        r = rep_5b['L0'][pr]
        ol = d['OL'][r]
        tables['L0'][''.join(pr)] = dict(r=r, ht=int(sum(r)), mir=nl.mir_of(r, 'max_place'),
                                         u38=round(float(nl.ORB_U[nl.INDEX[r]]), 5),
                                         lnN=round(math.log((1-nl.ORB_U[nl.INDEX[r]])/(1+nl.ORB_U[nl.INDEX[r]]))/nl.LN38, 3),
                                         tl=str((d['TL'][r].kind, d['TL'][r].generation)),
                                         ol=str((ol.kind, ol.generation, ol.colour)))

    # Test 0-dial & 1-dial integer coordinate hierarchies on our best backgrounds
    H1 = POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(H1, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    blk = nl.build_sector_blocks(H1, H1, H1, P0, 'max_place', v10s['Schur10_eig0'], 'N')

    # Check specific integer coordinate vectors for 10 (1,2,3) and 5b (12,13,23,4X)
    ht_10 = np.array([tables['EC'][g][0]['ht'] for g in ('1','2','3')], float)
    ht_10_c = ht_10 - ht_10[2]
    ht_5b = np.array([tables['L0'][''.join(pr)]['ht'] for pr in Pcp_all], float)
    mir_10 = np.array([nl.PMIR[g] for g in ('1','2','3')], float) - nl.PMIR['3']  # [9, 4, 0]
    arith_10 = np.array([-25., -15., 0.])  # or [-20,-10,0]
    arith_5b = np.array([-20., -6., -34., -29.])

    # Evaluate 1-dial (only k_xi or 1 slope) and exact 0-dial arithmetic formulas
    dial_tests = []
    candidates = [
        ('0dial exact[-25,-15,0;-20,-6,-34,-29;1]', [-25.,-15., -20.,-6.,-34.,-29., 1.]),
        ('0dial exact[-24,-14,0;-18,-6,-32,-28;2]', [-24.,-14., -18.,-6.,-32.,-28., 2.]),
        ('0dial arith_step5 [-25,-15,-20,-6,-34,-29,3]', [-25.,-15., -20.,-6.,-34.,-29., 3.]),
        ('0dial sL1[-25,-15,0 | dc:-20,-6,-34,-29]', None),
    ]
    for name, ex in candidates:
        if ex is not None:
            m, f, _ = nl.eval_scales(blk, Unu, r21, ex, 'U_c0')
            mz, _, _ = nl.eval_scales(blk, Unu, r21, ex, 'U_c0', nl.TGTS['MZ'])
            dial_tests.append((name, round(m, 4), round(mz, 4)))
        else:
            s10 = nl.LAM38 ** np.array([-25., -15., 0.])
            sdc = nl.LAM38 ** np.array([-20., -6., -34., -29.])
            m, _, _ = eval_general(blk, Unu, r21, s10, s10, sdc, np.ones(4), s10, nl.LAM38**1.0, 'U_c0')
            dial_tests.append((name, round(m, 4), -1.0))

    # Optimize 1-dial / 2-dial linear scale on ht(r)
    f_ht = lambda p: [p[0]*ht_10_c[0], p[0]*ht_10_c[1], p[1]*ht_5b[0]+p[2], p[1]*ht_5b[1]+p[2], p[1]*ht_5b[2]+p[2], p[1]*ht_5b[3]+p[2], p[3]]
    r_ht = least_squares(lambda p: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, f_ht(p), 'U_c0')[1], 1e-20)), [1., 1., -10., 1.], max_nfev=40)
    m_ht, _, _ = nl.eval_scales(blk, Unu, r21, f_ht(r_ht.x), 'U_c0')

    return {'worker': 'w5_native_integer_census', 'elapsed': round(time.time()-t0, 2),
            'ht_10_EC': ht_10.tolist(), 'ht_10_QUc': [tables['QUc_c0'][g][0]['ht'] for g in ('1','2','3')],
            'ht_10_UCc': [tables['UCc_c0'][g][0]['ht'] for g in ('1','2','3')],
            'ht_5b_L0': ht_5b.tolist(), 'L0_table': tables['L0'],
            'EC_gen1_roots': tables['EC']['1'], 'EC_gen2_roots': tables['EC']['2'], 'EC_gen3_roots': tables['EC']['3'],
            'ht_4p_fit': round(m_ht, 4), 'ht_4p_ex': np.round(f_ht(r_ht.x), 2).tolist(),
            'dial_tests': dial_tests}

# ==============================================================================
# WORKER 6: Mystery 3B — lam38^29, Weyl inner products, and MZ vs PDG ratios
# ==============================================================================
def w6_ht_and_29_origin():
    t0 = time.time()
    # Exact powers of lam38 vs fermion mass ratios (PDG & MZ)
    pow_table = {}
    targets = {'mu/e_PDG': 206.768, 'tau/mu_PDG': 16.817, 'tau/e_PDG': 3477.228,
               'c/u_MZ': nl.TGTS['MZ'][0], 't/c_MZ': nl.TGTS['MZ'][1],
               's/d_MZ': nl.TGTS['MZ'][2], 'b/s_MZ': nl.TGTS['MZ'][3],
               'mu/e_MZ': nl.TGTS['MZ'][4], 'tau/mu_MZ': nl.TGTS['MZ'][5],
               'c/u_PDG': nl.TGTS['PDG'][0], 't/c_PDG': nl.TGTS['PDG'][1],
               's/d_PDG': nl.TGTS['PDG'][2], 'b/s_PDG': nl.TGTS['PDG'][3]}
    for k, val in targets.items():
        pow_table[k] = round(math.log(val) / nl.LN38, 4)

    # Check ALL EC/QUc/UCc/DCc/L0 roots in simple-root basis: ht(r), norm^2, inner with rho (sum of fund weights), and E8 Cartan Coxeter eigvals
    d = nl.d8
    # Wait: inner product with theta (highest root of E8 = (2,3,4,6,5,4,3,2) in simple basis!)
    # Find highest root by max sum(r)
    all_r = d['ROOTS']
    theta = max(all_r, key=lambda r: sum(r))
    # Cartan inner product <theta, r> using C8_int
    C8i = np.array(d['C8_int'], float)
    th_v = np.array(theta, float)
    def ip_th(r): return int(round(th_v @ C8i @ np.array(r, float)))

    # Print EC, QUc_c0, DCc_c0, L0 root coords & <theta, r> & ht(r)
    ec_info = []
    for r in d['EC']:
        ec_info.append(dict(gen=d['TL'][r].generation[0], ht=int(sum(r)), ip_theta=ip_th(r), mir=nl.mir_of(r, 'max_place'),
                            ol_kind=d['OL'][r].kind, ol_gen=str(d['OL'][r].generation), ol_col=str(d['OL'][r].colour)))
    dc_info = []
    for r in d['DCc'][0]:
        dc_info.append(dict(gen=str(d['TL'][r].generation), pr=str(d['places'][r]), ht=int(sum(r)), ip_theta=ip_th(r), mir=nl.mir_of(r, 'max_place')))
    l0_info = []
    for pr, r in d['L0'].items():
        l0_info.append(dict(pr=''.join(pr), ht=int(sum(r)), ip_theta=ip_th(r), mir=nl.mir_of(r, 'max_place'),
                            ol_col=str(d['OL'][r].colour)))

    # Also test MZ vs PDG fit on our best models with rigid 5bar vs s_L=1
    H1 = POOL['E38+25/4']
    G20i, v10s = nl.build_neu_H(H1, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P0)
    blk = nl.build_sector_blocks(H1, H1, H1, P0, 'max_place', v10s['Schur10_eig0'], 'N')
    def ev_rig_mz(x): return nl.eval_scales(blk, Unu, r21, x, 'U_c0', nl.TGTS['MZ'])
    res_mz = least_squares(lambda x: np.log(np.maximum(ev_rig_mz(x)[1], 1e-20)), [-25.,-15.,-20.,-6.,-34.,-29.,1.],
                           bounds=([-45]*6+[-20], [45]*6+[20]), max_nfev=35, ftol=1e-4, xtol=1e-4)
    mz_rig_c, _, _ = ev_rig_mz(res_mz.x)
    mz_rig_xi = [int(round(v)) for v in res_mz.x]
    mz_rig_i, _, _ = ev_rig_mz(mz_rig_xi)
    mz_sL1 = fit_unscaled_L(blk, Unu, r21, 'U_c0', 'shared_10', 0.0, nl.TGTS['MZ'], [-25.,-15.,-20.,-6.,-34.,-29.,1.], nfev=35)

    return {'worker': 'w6_ht_and_29_origin', 'elapsed': round(time.time()-t0, 2),
            'theta': theta, 'lam38_exps_of_masses': pow_table,
            'lam38_pow_checks': {'29': round(nl.LAM38**29, 3), '19': round(nl.LAM38**19, 3), '10': round(nl.LAM38**10, 3)},
            'ec_info': ec_info, 'dc_info': dc_info[:8], 'l0_info': l0_info,
            'MZ_rig': dict(cont=round(mz_rig_c, 4), int=round(mz_rig_i, 4), ex=mz_rig_xi),
            'MZ_sL1': dict(cont=round(mz_sL1[0], 4), int=round(mz_sL1[2], 4), ex=mz_sL1[3])}

# ==============================================================================
# WORKER 7: Mystery 4A — BOTH exact SU(3)_c (O_sym) AND exact SU(2)_L (s_L=1)
# ==============================================================================
def w7_exact_su3_and_su2():
    t0 = time.time()
    _, PW = build_W10_perm()
    SYM = {k: sym_op(H, PW) for k, H in POOL.items()}
    # Filter top (m_nu, m_l) PMNS anchors first
    neu_c = {}
    for mk in ('E8', 'E12', 'E13', 'E18', 'E18s', 'E25', 'E38', 'E38+25/4', 'E38+25/2'):
        res = nl.build_neu_H(SYM[mk], 'uniform', 'max_place', 's20_bracket')
        if res is not None: neu_c[mk] = res
    anchors = []
    for m_nu, (G20i, v10s) in neu_c.items():
        Unu, r21 = nl.nu_sector(G20i, P0)
        if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 2.4: continue
        for m_l in ('E8', 'E12', 'E13', 'E18', 'E25', 'E38', 'E38+25/4'):
            blk = nl.build_sector_blocks(SYM['E38'], SYM['E38'], SYM[m_l], P0, 'max_place', v10s['Schur10_eig0'], 'N')
            if blk is None: continue
            _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
            Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1-s13)
            fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                     nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                     nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
            if fp <= 2.4: anchors.append((fp, m_nu, m_l, Unu, r21, v10s['Schur10_eig0']))
    anchors.sort(key=lambda r: r[0])

    # Search best anchors x (m_u, m_d) with BOTH O_sym AND s_L=1 (shared_10 & split_ec) & alpha in (0, pi/2)
    hits = []
    seen = set()
    for fp, m_nu, m_l, Unu, r21, v10 in anchors[:8]:
        for m_u in ('E13', 'E18', 'E25', 'E38', 'E38+25/4'):
            for m_d in ('E13', 'E18', 'E25', 'E38', 'E38+25/4'):
                key = (m_u, m_d, m_l, m_nu)
                if key in seen: continue
                seen.add(key)
                blk = nl.build_sector_blocks(SYM[m_u], SYM[m_d], SYM[m_l], P0, 'max_place', v10, 'N')
                if blk is None: continue
                for alpha_tag, alpha in (('0', 0.0), ('pi/2', math.pi/2)):
                    mc, mi, mz, xr, fi, _, _ = fit_unscaled_L(blk, Unu, r21, 'U_tr', 'shared_10', alpha, None, [-25.,-15.,-20.,-6.,-34.,-29.,1.], nfev=25)
                    if mc < 4.0:
                        wi = int(np.argmax(fi))
                        hits.append(dict(map=key, alpha=alpha_tag, mode='shared_10', cont=round(mc, 4), int_pdg=round(mi, 4),
                                         int_mz=round(mz, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w7_exact_su3_and_su2', 'elapsed': round(time.time()-t0, 2),
            'n_anchors': len(anchors), 'top_anchors': [(round(a[0],3), a[1], a[2]) for a in anchors[:6]],
            'top10': hits[:10]}

# ==============================================================================
# WORKER 8: Mystery 4B — s_L=1 + i-seesaw + per-charge modems (PDG & MZ)
# ==============================================================================
def w8_unscaled_L_plus_i_seesaw():
    t0 = time.time()
    H18p = nl.H_BASE['18_J18'] + 0.25*nl.H_BASE['25_J25']
    cfgs = [
        ('E38+25/4 uni', POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], 'N', ('U_c0', 'omega', 'omega2', 'U_tr')),
        ('(38, 18+25/4, 25, 38)', POOL['E38'], H18p, POOL['E25'], POOL['E38'], 'N', ('omega2', 'omega', 'U_c0', 'U_tr')),
        ('(25/4, 38, 25/4, 25/2)', POOL['E38+25/4'], POOL['E38'], POOL['E38+25/4'], POOL['E38+25/2'], 'N', ('U_c0', 'omega2', 'U_tr')),
        ('(18, 38, 38, 38) sech2', POOL['E18'], POOL['E38'], POOL['E38'], POOL['E38'], 'sech2', ('U_tr', 'omega2')),
        ('(18, 13, 25, 38) N', POOL['E18'], POOL['E13'], POOL['E25'], POOL['E38'], 'N', ('U_tr', 'omega2', 'U_c0')),
    ]
    hits = []
    for cname, Hu, Hd, Hl, Hnu, mod, uts in cfgs:
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = nl.build_sector_blocks(Hu, Hd, Hl, P0, 'max_place', v10s['Schur10_eig0'], mod)
        if blk is None: continue
        for ut in uts:
            for atag, alpha in (('0', 0.0), ('pi/2', math.pi/2), ('-pi/2', -math.pi/2)):
                for smode in ('shared_10', 'split_ec'):
                    x0 = [-25.,-15.,-20.,-6.,-34.,-29.,1.] if smode=='shared_10' else [-25.,-15.,29.,19.,-20.,-6.,-34.,-29.,1.]
                    mc, mi, mz, xr, fi, pi, _ = fit_unscaled_L(blk, Unu, r21, ut, smode, alpha, None, x0, nfev=30)
                    wi = int(np.argmax(fi))
                    hits.append(dict(cfg=cname, ut=ut, alpha=atag, mode=smode, cont=round(mc, 4), int_pdg=round(mi, 4),
                                     int_mz=round(mz, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
    hits.sort(key=lambda r: r['cont'])
    return {'worker': 'w8_unscaled_L_plus_i_seesaw', 'elapsed': round(time.time()-t0, 2),
            'top12': hits[:12], 'best_shared10': [r for r in hits if r['mode']=='shared_10'][:5]}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_unscaled_L_su2, w2_su5_seesaw_cancel, w3_color_sym_ops, w4_color_fourier_omega2,
               w5_native_integer_census, w6_ht_and_29_origin, w7_exact_su3_and_su2, w8_unscaled_L_plus_i_seesaw]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res = fut.result()
            out[nm] = res
            print(f"[{nm}] done in {res['elapsed']:.2f}s", flush=True)
    out['_wall_s'] = round(time.time() - t0, 2)
    print(f"\nALL 8 CONCEPTUAL WORKERS DONE IN {out['_wall_s']:.2f}s")
    for nm in [fn.__name__ for fn in workers]:
        print(f"\n=== {nm} ===")
        print(json.dumps(out[nm], indent=1)[:2200])
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
