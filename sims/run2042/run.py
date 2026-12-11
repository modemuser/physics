"""Run 2042: Hardware-saturated 8-core parallel discovery sweep across 8 tracks (pure float64)."""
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
    'E38+25/3': nl.H_BASE['K8inv'] + (1/3)*nl.H_BASE['25_J25'],
    'E38+25/2': nl.H_BASE['K8inv'] + 0.5*nl.H_BASE['25_J25'],
}

def eval_custom(blk, Unu, r21, ex, ut='U_c0', tgt=None, ue_mode='Ls', alpha=0.0, gen_tilt=None, col4_ph=0.0, ds=False, ls=False):
    if tgt is None: tgt = nl.TGTS['PDG']
    s10 = nl.LAM38 ** np.array([ex[0], ex[1], 0.0])
    s5b = nl.LAM38 ** np.array(ex[2:6], float)
    xi4 = (nl.LAM38 ** float(ex[6])) * (math.cos(alpha) + 1j * math.sin(alpha))
    Uc = [(s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c]) for c in range(3)]
    Dc = [s10[:, None]*blk['Dw0'][c]*s5b[None, :] for c in range(3)]
    if col4_ph != 0.0:
        z4 = math.cos(col4_ph) + 1j * math.sin(col4_ph)
        for c in range(3): Dc[c][:, 3] *= z4
    if ds: Dc = [D[:, :3] for D in Dc]
    if ut == 'U_tr':
        GU = sum(U @ U.conj().T for U in Uc); GD = sum(D @ D.conj().T for D in Dc)
    elif ut in ('U_c0', 'U_c1', 'U_c2'):
        GU = Uc[int(ut[-1])] @ Uc[int(ut[-1])].conj().T; GD = sum(D @ D.conj().T for D in Dc)
    elif ut == 'omega':
        Uo = Uc[0] + nl.OMEGA_C*Uc[1] + (nl.OMEGA_C**2)*Uc[2]
        Do = Dc[0] + nl.OMEGA_C*Dc[1] + (nl.OMEGA_C**2)*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    else:
        Uo = Uc[0] + (nl.OMEGA_C**2)*Uc[1] + nl.OMEGA_C*Uc[2]
        Do = Dc[0] + (nl.OMEGA_C**2)*Dc[1] + nl.OMEGA_C*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T)); evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = s10[:, None]*blk['Ls0']*s5b[:3][None, :]
    Lm = s10[:, None]*blk['Lw0']*s5b[None, :]
    if col4_ph != 0.0: Lm[:, 3] *= (math.cos(col4_ph) + 1j * math.sin(col4_ph))
    Leff = Ls if ls else Lm
    evL, _ = np.linalg.eigh(Leff @ Leff.conj().T)
    if ue_mode == 'Ls' or ls:
        _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    else:
        _, _, Vhl = la.svd(Lm); Ua, _, Vha = la.svd(Vhl[:3, :3].conj().T); Ue = Ua @ Vha
    mU, mD, mL = np.sqrt(np.maximum(evU, 0)), np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if gen_tilt is not None: mU, mD, mL = mU*gen_tilt, mD*gen_tilt, mL*gen_tilt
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

def fit_c(blk, Unu, r21, ut, x0=(-24.,-14.,-18.,-6.,-32.,-28.,2.), tgt=None, ue='Ls', alpha=0.0, col4_ph=0.0, ds=False, ls=False, nfev=30):
    res = least_squares(lambda x: np.log(np.maximum(eval_custom(blk, Unu, r21, x, ut, tgt, ue, alpha, None, col4_ph, ds, ls)[1], 1e-20)),
                        x0, bounds=([-45]*6+[-20], [45]*6+[20]), max_nfev=nfev, ftol=1e-4, xtol=1e-4)
    xr = [int(round(v)) for v in res.x]
    mc, _, _ = eval_custom(blk, Unu, r21, res.x, ut, tgt, ue, alpha, None, col4_ph, ds, ls)
    mi, fi, pi = eval_custom(blk, Unu, r21, xr, ut, tgt, ue, alpha, None, col4_ph, ds, ls)
    mz, _, _ = eval_custom(blk, Unu, r21, xr, ut, nl.TGTS['MZ'], ue, alpha, None, col4_ph, ds, ls)
    return mc, mi, mz, xr, fi, pi, res.x

def make_bm(mr, im_k='J'):
    kp, km, lam = nl.ops['kp'], nl.ops['km'], nl.LAM38
    m_mat = mr[:, None] - mr[None, :]
    re = (lam**m_mat)*np.outer(km, kp) + (lam**(-m_mat))*np.outer(kp, km)
    if im_k == 'Om': im = (lam**m_mat)*np.outer(km, kp) - (lam**(-m_mat))*np.outer(kp, km)
    else: im = nl.d8['R_ARR'] @ (nl.d8['C8'] @ nl.d8['J']) @ nl.d8['R_ARR'].T
    return re + 1j * im

# Worker 1: Phased/Signed P-Seesaw
def w1_phased_seesaw():
    t0 = time.time()
    cfgs = [
        ('E38+25/4 uni', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'N', ('U_c0', 'omega', 'U_tr')),
        ('per4 (25/4,38,25/4,25/2)', 'E38+25/4', 'E38', 'E38+25/4', 'E38+25/2', 'N', ('U_c0',)),
        ('(E18,E38,E38,E38)', 'E18', 'E38', 'E38', 'E38', 'sech2', ('U_tr',)),
        ('(E18,E13,E25,E38)', 'E18', 'E13', 'E25', 'E38', 'N', ('U_tr',)),
        ('(E38,E18,E25,E38)', 'E38', 'E18', 'E25', 'E38', 'N', ('U_c0', 'omega')),
    ]
    P = ('4', 'X'); best = {}
    for cname, u, d, l, nu, mod, uts in cfgs:
        G20i, v10s = nl.build_neu_H(POOL[nu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P)
        blk = nl.build_sector_blocks(POOL[u], POOL[d], POOL[l], P, 'max_place', v10s['Schur10_eig0'], mod)
        for ut in uts:
            for al in [k * math.pi / 4 for k in range(8)]:
                mc, mi, mz, xr, fi, pi, x0 = fit_c(blk, Unu, r21, ut, alpha=al, nfev=28)
                cur = (mc, mi, mz, cname, round(al/math.pi, 3), xr, [round(float(x),3) for x in fi])
                if ut not in best or cur[0] < best[ut][0]: best[ut] = cur
    return dict(worker='w1_phased_seesaw', elapsed=round(time.time()-t0, 2), best=best)

# Worker 2: All neutral Higgs v(h) + lr/usq rules
def w2_higgs_and_lr():
    t0 = time.time(); P = ('4', 'X'); best = {}
    for cname, Hu, Hd, Hl, Hnu, mod, ut in [
        ('E38+25/4 U_c0', POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], 'N', 'U_c0'),
        ('(E18,38,38,38) U_tr', POOL['E18'], POOL['E38'], POOL['E38'], POOL['E38'], 'sech2', 'U_tr'),
        ('(E38,18,25,38) omega', POOL['E38'], POOL['E18'], POOL['E25'], POOL['E38'], 'N', 'omega'),
    ]:
        for lr in (None, 'max_place', 'root_storey'):
            for usq in (True, False):
                sc = nl.SQRT if usq else nl.DIST
                w10 = np.ones(10, np.complex128)
                B0 = np.zeros((20, 20), np.complex128)
                for i, j, a, b, h, pi, ilb in nl.NEU_D:
                    w = (sc[nl.mir_of(a, lr)]*sc[nl.mir_of(b, lr)]) if lr else 1.0
                    B0[i, j] += nl.eps(a, b)*nl.sgm(h)*Hnu[nl.INDEX[a], nl.INDEX[b]]*w
                Mss = np.zeros((20, 20), np.complex128)
                for i, j, a, b, s in nl.NEU_M:
                    w = (sc[nl.mir_of(a, lr)]*sc[nl.mir_of(b, lr)]) if lr else 1.0
                    Mss[i, j] += nl.eps(a, b)*nl.sgm(s)*Hnu[nl.INDEX[a], nl.INDEX[b]]*w
                if np.linalg.cond(Mss) > 1e11: continue
                Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
                G20i = (U*(1.0/np.maximum(sv, 1e-120)**2)) @ U.conj().T
                Unu, r21 = nl.nu_sector(G20i, P)
                G10 = la.pinvh(0.5*(G20i[:10,:10]+G20i[:10,:10].conj().T))
                _, U10 = np.linalg.eigh(0.5*(G10+G10.conj().T)); _, U20 = np.linalg.eigh(0.5*(G20i+G20i.conj().T))
                v_pureP = np.zeros(10, np.complex128); v_pureP[nl.PIDX[P]] = 1.0
                v_map = {'bg': w10/la.norm(w10), 'S0': U10[:,0], 'S1': U10[:,1], 'S2': U10[:,2], 'G0': U20[:10,0]/max(1e-12,la.norm(U20[:10,0])), 'pureP': v_pureP}
                for vk, v10 in v_map.items():
                    blk = nl.build_sector_blocks(Hu, Hd, Hl, P, lr, v10, mod)
                    if blk is None: continue
                    mc, mi, mz, xr, fi, _, _ = fit_c(blk, Unu, r21, ut, nfev=25)
                    cur = (mc, mi, mz, cname, f"lr={lr} usq={usq} v={vk}", xr)
                    if ut not in best or cur[0] < best[ut][0]: best[ut] = cur
    return dict(worker='w2_higgs_and_lr', elapsed=round(time.time()-t0, 2), best=best)

# Worker 3: Per-charge sub-modem x per-charge Mercator mode
def w3_charge_x_modem():
    t0 = time.time(); P = ('4', 'X'); best = {}
    G20i, v10s = nl.build_neu_H(POOL['E38+25/4'], 'uniform', 'max_place', 's20_bracket')
    G20k, v10k = nl.build_neu_H(POOL['E38'], 'uniform', 'max_place', 's20_bracket')
    Unu_b, r21_b = nl.nu_sector(G20i, P); Unu_k, r21_k = nl.nu_sector(G20k, P)
    # Build sector matrices separately per mod so mixing is instant!
    cache = {}
    def get_single(hm_k, v10, mod, key):
        k = (hm_k, mod, key)
        if k not in cache:
            Hm = POOL[hm_k]
            cache[k] = nl.build_sector_blocks(Hm, Hm, Hm, P, 'max_place', v10, mod)
        return cache[k]
    for nu_k, (Unu, r21, v10) in (('E38+25/4', (Unu_b, r21_b, v10s['Schur10_eig0'])), ('E38', (Unu_k, r21_k, v10k['Schur10_eig0']))):
        for ut, u_ops, d_ops, l_ops in [
            ('U_c0', ('E38+25/4', 'E38', 'E18'), ('E38', 'E18', 'E38+25/4'), ('E38+25/4', 'E25', 'E38')),
            ('U_tr', ('E18', 'E18s'), ('E38', 'E13', 'E25'), ('E38', 'E25')),
            ('omega', ('E38', 'E38+25/4', 'E18'), ('E18', 'E13', 'E38'), ('E25', 'E38+25/4')),
        ]:
            for u_op in u_ops:
                for d_op in d_ops:
                    for l_op in l_ops:
                        for um in ('N', 'sech2'):
                            for dm in ('N', 'sech2', 'psi2'):
                                for lm in ('N', 'sech2'):
                                    bu, bd, bl = get_single(u_op, v10, um, nu_k), get_single(d_op, v10, dm, nu_k), get_single(l_op, v10, lm, nu_k)
                                    if bu is None or bd is None or bl is None: continue
                                    blk = dict(U3=bu['U3'], Uss=bu['Uss'], Dw0=bd['Dw0'], Lw0=bl['Lw0'], Ls0=bl['Ls0'])
                                    mc, mi, mz, xr, _, _, _ = fit_c(blk, Unu, r21, ut, nfev=25)
                                    cur = (mc, mi, mz, f"({u_op}/{um}, {d_op}/{dm}, {l_op}/{lm}, nu={nu_k})", xr)
                                    if ut not in best or cur[0] < best[ut][0]: best[ut] = cur
    return dict(worker='w3_charge_x_modem', elapsed=round(time.time()-t0, 2), best=best)

# Worker 4: Deep 100% colour-invariant U_tr hunt (<1.3x)
def w4_utr_deep():
    t0 = time.time()
    mir_min = np.array([min(nl.PMIR[p] for p in nl.d8['places'][r]) if nl.d8['places'][r] else 0 for r in nl.R_LIST], int)
    bm_min = make_bm(mir_min, 'J')
    P_LIST = (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4'))
    best = (9e9,)
    for Hnu_k, Hnu in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('E38+25/2', POOL['E38+25/2'])):
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        v10 = v10s['Schur10_eig0']
        for P in P_LIST:
            Unu, r21 = nl.nu_sector(G20i, P)
            if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 2.3: continue
            for Hl_nm, Hl in (('E38', POOL['E38']), ('E25', POOL['E25']), ('E38+25/4', POOL['E38+25/4'])):
                for mod in ('sech2', 'N'):
                    bl = nl.build_sector_blocks(Hl, Hl, Hl, P, 'max_place', v10, mod)
                    if bl is None: continue
                    _, Ue = np.linalg.eigh(bl['Ls0'].conj().T @ bl['Ls0'])
                    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                    fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                             nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                             nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                    if fp > 2.3: continue
                    for Hu_nm, Hu in (('E18', POOL['E18']), ('E18+1/2*38', POOL['E18']+0.5*POOL['E38']), ('E18-1/2*38', POOL['E18']-0.5*POOL['E38']), ('Bm+iJ', bm_min)):
                        bu = nl.build_sector_blocks(Hu, Hu, Hl, P, 'max_place', v10, mod)
                        if bu is None: continue
                        for Hd_nm, Hd in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('E13', POOL['E13']), ('E38-1/2*18', POOL['E38']-0.5*POOL['E18'])):
                            bd = nl.build_sector_blocks(Hu, Hd, Hl, P, 'max_place', v10, mod)
                            blk = dict(U3=bu['U3'], Uss=bu['Uss'], Dw0=bd['Dw0'], Lw0=bl['Lw0'], Ls0=bl['Ls0'])
                            for al in (0.0, math.pi, math.pi/2):
                                mc, mi, mz, xr, fi, pi, _ = fit_c(blk, Unu, r21, 'U_tr', alpha=al, nfev=25)
                                if mc < best[0]:
                                    best = (mc, mi, mz, f"({Hu_nm},{Hd_nm},{Hl_nm},{Hnu_k}) P={''.join(P)} mod={mod} al={round(al/math.pi,2)}pi", xr, [round(float(x),3) for x in fi], [float(x) for x in pi])
    return dict(worker='w4_utr_deep', elapsed=round(time.time()-t0, 2), best=best)

# Worker 5: Deep coherent omega & omega^2 hunt
def w5_omega_deep():
    t0 = time.time(); best = (9e9,)
    for Hnu_k, Hnu in (('E38', POOL['E38']), ('E38+25/4', POOL['E38+25/4']), ('E38+25/2', POOL['E38+25/2'])):
        G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        v10 = v10s['Schur10_eig0']
        for P in (('4', 'X'), ('2', '4'), ('3', '4')):
            Unu, r21 = nl.nu_sector(G20i, P)
            if max(r21/0.0301, 0.0301/max(1e-30, r21)) > 2.3: continue
            for Hl_nm, Hl in (('E25', POOL['E25']), ('E38+25/4', POOL['E38+25/4']), ('E38', POOL['E38'])):
                for mod in ('N', 'sech2'):
                    bl = nl.build_sector_blocks(Hl, Hl, Hl, P, 'max_place', v10, mod)
                    if bl is None: continue
                    _, Ue = np.linalg.eigh(bl['Ls0'].conj().T @ bl['Ls0'])
                    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                    fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                             nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                             nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                    if fp > 2.3: continue
                    for Hu_nm, Hu in (('E38-1/2*25', POOL['E38']-0.5*POOL['E25']), ('E38+25/4', POOL['E38+25/4']), ('E38', POOL['E38']), ('E18', POOL['E18'])):
                        bu = nl.build_sector_blocks(Hu, Hu, Hl, P, 'max_place', v10, mod)
                        if bu is None: continue
                        for Hd_nm, Hd in (('E18+25/4', POOL['E18']+0.25*POOL['E25']), ('E18', POOL['E18']), ('E38+25/4', POOL['E38+25/4'])):
                            bd = nl.build_sector_blocks(Hu, Hd, Hl, P, 'max_place', v10, mod)
                            blk = dict(U3=bu['U3'], Uss=bu['Uss'], Dw0=bd['Dw0'], Lw0=bl['Lw0'], Ls0=bl['Ls0'])
                            for ut in ('omega', 'omega2'):
                                for al in (0.0, math.pi, math.pi/2):
                                    mc, mi, mz, xr, fi, pi, _ = fit_c(blk, Unu, r21, ut, alpha=al, nfev=25)
                                    if mc < best[0]:
                                        best = (mc, mi, mz, f"{ut} ({Hu_nm},{Hd_nm},{Hl_nm},{Hnu_k}) P={''.join(P)} mod={mod} al={round(al/math.pi,2)}pi", xr, [round(float(x),3) for x in fi], [float(x) for x in pi])
    return dict(worker='w5_omega_deep', elapsed=round(time.time()-t0, 2), best=best)

# Worker 6: Heavy P-column phase / ds / ls / rank-1 Schur on dn & lep
def w6_all_sector_seesaw():
    t0 = time.time(); P = ('4', 'X'); res_map = {}
    for cname, u, d, l, nu, mod, ut in [
        ('E38+25/4 U_c0', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'N', 'U_c0'),
        ('(E18,E38,E38,E38) U_tr', 'E18', 'E38', 'E38', 'E38', 'sech2', 'U_tr'),
        ('omega (38-25/2,18+25/4,25,38)', 'E38', 'E18', 'E25', 'E38', 'N', 'omega'),
    ]:
        G20i, v10s = nl.build_neu_H(POOL[nu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P)
        blk = nl.build_sector_blocks(POOL[u], POOL[d], POOL[l], P, 'max_place', v10s['Schur10_eig0'], mod)
        hits = []
        for ds, ls in ((False, False), (True, False), (False, True), (True, True)):
            for c4 in (0.0, math.pi/2, math.pi):
                if ds and ls and c4 != 0.0: continue
                mc, mi, mz, xr, _, _, _ = fit_c(blk, Unu, r21, ut, col4_ph=c4, ds=ds, ls=ls, nfev=28)
                hits.append((mc, mi, mz, f"ds={ds} ls={ls} c4ph={round(c4/math.pi,2)}pi", xr))
        hits.sort(key=lambda r: r[0]); res_map[cname] = hits[0]
    return dict(worker='w6_all_sector_seesaw', elapsed=round(time.time()-t0, 2), best=res_map)

# Worker 7: Low-parameter (2-4 param) structural laws on U_c0, omega, AND U_tr sech2
def w7_low_param_laws():
    t0 = time.time(); P = ('4', 'X'); out = {}
    for cname, u, d, l, nu, mod, ut in [
        ('E38+25/4 U_c0', POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], POOL['E38+25/4'], 'N', 'U_c0'),
        ('(E18,E38,E38,E38) U_tr sech2', POOL['E18'], POOL['E38'], POOL['E38'], POOL['E38'], 'sech2', 'U_tr'),
        ('(E38,E18,E25,E38) omega', POOL['E38'], POOL['E18'], POOL['E25'], POOL['E38'], 'N', 'omega'),
    ]:
        G20i, v10s = nl.build_neu_H(nu, 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P)
        blk = nl.build_sector_blocks(u, d, l, P, 'max_place', v10s['Schur10_eig0'], mod)
        best_l = (9e9,)
        for r10 in ((5, 3), (3, 2), (2, 1), (8, 5)):
            for perm in itertools.permutations([0, 1, 2]):
                def _ex(p, r10=r10, perm=perm):
                    e5 = [0, 0, 0]
                    for rk, idx in enumerate(perm): e5[idx] = p[1] + rk*p[2]
                    return [-r10[0]*p[0], -r10[1]*p[0], e5[0], e5[1], e5[2], p[3], p[4]]
                res = least_squares(lambda p: np.log(np.maximum(eval_custom(blk, Unu, r21, _ex(p), ut)[1], 1e-20)),
                                    [4.5, -6.0, -14.0, -25.0, 2.0], max_nfev=30, ftol=1e-4, xtol=1e-4)
                m, _, _ = eval_custom(blk, Unu, r21, _ex(res.x), ut)
                if m < best_l[0]:
                    best_l = (round(m, 4), f"r10={r10} perm={perm}", [round(float(v),2) for v in _ex(res.x)], [round(float(v),3) for v in res.x])
        out[cname] = best_l
    return dict(worker='w7_low_param_laws', elapsed=round(time.time()-t0, 2), best=out)

# Worker 8: Direct high-scale M_Z (TGTS['MZ']) optimization & joint PDG+MZ
def w8_mz_highscale():
    t0 = time.time(); P = ('4', 'X'); out = {}
    for cname, u, d, l, nu, mod, ut in [
        ('E38+25/4 U_c0', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', 'N', 'U_c0'),
        ('per4 (25/4,38,25/4,25/2) U_c0', 'E38+25/4', 'E38', 'E38+25/4', 'E38+25/2', 'N', 'U_c0'),
        ('per4 (38,38,25/4,25/2) U_c0', 'E38', 'E38', 'E38+25/4', 'E38+25/2', 'N', 'U_c0'),
        ('(E18,E38,E38,E38) U_tr sech2', 'E18', 'E38', 'E38', 'E38', 'sech2', 'U_tr'),
        ('(E18,E13,E25,E38) U_tr N', 'E18', 'E13', 'E25', 'E38', 'N', 'U_tr'),
        ('(E38,E18,E25,E38) omega', 'E38', 'E18', 'E25', 'E38', 'N', 'omega'),
    ]:
        G20i, v10s = nl.build_neu_H(POOL[nu], 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P)
        blk = nl.build_sector_blocks(POOL[u], POOL[d], POOL[l], P, 'max_place', v10s['Schur10_eig0'], mod)
        best_mz = (9e9,)
        for al in (0.0, math.pi, math.pi/2):
            mc, mi, mz, xr, fi, pi, _ = fit_c(blk, Unu, r21, ut, tgt=nl.TGTS['MZ'], alpha=al, nfev=30)
            pdg_chk, _, _ = eval_custom(blk, Unu, r21, xr, ut, nl.TGTS['PDG'], 'Ls', al)
            if mz < best_mz[0]:
                wi = int(np.argmax(fi))
                best_mz = (round(mz, 4), round(mc, 4), round(pdg_chk, 4), f"al={round(al/math.pi,2)}pi worst={nl.NAMES16[wi]}({fi[wi]:.2f}x)", xr)
        out[cname] = best_mz
    return dict(worker='w8_mz_highscale', elapsed=round(time.time()-t0, 2), best=out)

if __name__ == '__main__':
    T0 = time.time()
    workers = [w1_phased_seesaw, w2_higgs_and_lr, w3_charge_x_modem, w4_utr_deep,
               w5_omega_deep, w6_all_sector_seesaw, w7_low_param_laws, w8_mz_highscale]
    results = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            r = fut.result()
            results[r['worker']] = r
            print(f"[{r['worker']}] done in {r['elapsed']}s", flush=True)

    print("\n=== SUMMARY ACROSS ALL 8 P-CORE TRACKS ===")
    for fn in workers:
        r = results[fn.__name__]
        print(f"\n-- {r['worker']} ({r['elapsed']}s) --")
        b = r['best']
        if isinstance(b, dict):
            for k, v in b.items(): print(f"  {k}: {v}")
        else:
            print(f"  best: {b[:5]}")
            if len(b) > 6:
                print("    16-obs:", {n: f"{p:.4g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, b[6], b[5])})
    print(f"\nTotal 8-core wall time: {time.time()-T0:.2f}s")
    json.dump({'wall_s': round(time.time()-T0, 2), 'workers': results}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
