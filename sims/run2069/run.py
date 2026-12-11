"""Run 2069: Two-scale ordering M_ss >> Lam_4X >> M_Z (N_nu = 3, CRY-1695)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import Pcp_IDX, B_RAW, canon_vecs, eval_from_mats
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

REF = {'M2': 21.192537, 'xi_u': 13.976348, 'c25': 0.535474, 'au_pi': -0.520726, 'ad_pi': 0.303030}
PMNS_T = np.array([NUFIT24['s2_12'], NUFIT24['s2_23'], NUFIT24['s2_13'],
                   NUFIT24['dm2_21'] / NUFIT24['dm2_31']])
PMNS_S = SIGMA17_PDG[12:16]

def build_M4X_20(Hnu, d8):
    S4X = {r for r in nl.S20_L if d8['places'][r] in (('4', 'X'), ('X', '4'))}
    L20 = nl.L0_L + nl.LB0_L
    M = np.zeros((20, 20), np.complex128)
    for i, a in enumerate(L20):
        ia = d8['INDEX'][a]
        for j, b in enumerate(L20):
            ib = d8['INDEX'][b]
            if d8['INNER'][ia, ib] != -1: continue
            s = e8.neg(nl.add(a, b))
            if s in S4X:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                M[i, j] += nl.eps(a, b) * nl.sgm(s) * Hnu[ia, ib] * w
    return M

def nu_from_Ginv(Gi, idx=Pcp_IDX):
    Gnu = la.inv(0.5 * (Gi[np.ix_(idx, idx)] + Gi[np.ix_(idx, idx)].conj().T))
    ev, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    return Unu, float((ev[1] - ev[0]) / max(1e-30, ev[2] - ev[0])), ev

def nu_from_Meff_Pcp(Me):
    M3 = Me[np.ix_(Pcp_IDX, Pcp_IDX)]
    H3 = 0.5 * (M3 @ M3.conj().T + (M3 @ M3.conj().T).conj().T)
    ev, Unu = np.linalg.eigh(H3)
    return Unu, float((ev[1] - ev[0]) / max(1e-30, ev[2] - ev[0])), ev

def nu_from_8x8_block(M8):
    U8, sv8, _ = la.svd(M8)
    G8i = (U8 * (1.0 / np.maximum(sv8, 1e-120) ** 2)) @ U8.conj().T
    return nu_from_Ginv(G8i, [0, 1, 2]) + (np.sort(sv8),)

def charged_5pA(ts, v0, vd, p):
    M1 = (PHI_GOLD ** 2) * (p['M2'] ** 2)
    B = LAM38_P6 / p['c25']
    s10 = np.array([1.0 / M1, 1.0 / p['M2'], 1.0])
    sdc = np.array([p['c25'], 1.0 / B, B])
    au, ad = p['au_pi'] * math.pi, p['ad_pi'] * math.pi
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - p['xi_u'] * np.exp(1j * au) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * (-au - ad)) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
    return Uc, Dc, Lc, Ue

def eval_all(Uc, Dc, Lc, Ue, Unu, r21, tgt_16):
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt_16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2]) ** 2); c13 = max(1e-30, 1.0 - s13)
    pm = np.array([float(abs(Up[0, 1]) ** 2) / c13, float(abs(Up[1, 2]) ** 2) / c13, s13, r21])
    c2_pm = float(np.sum((np.log(np.maximum(pm / PMNS_T, 1e-12)) / PMNS_S) ** 2))
    return float(np.sum(pulls ** 2)), c2_pm, pm, float(np.max(np.abs(pulls))), pulls

def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    c25 = REF['c25']
    B0, Mss = B0s['38'] + c25 * B0s['25'], Msss['38'] + c25 * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U_e, sv_e, _ = la.svd(Me)
    G20i_0 = (U_e * (1.0 / np.maximum(sv_e, 1e-120) ** 2)) @ U_e.conj().T
    G10_0 = la.pinvh(0.5 * (G20i_0[:10, :10] + G20i_0[:10, :10].conj().T))
    _, U10_0 = np.linalg.eigh(0.5 * (G10_0 + G10_0.conj().T))
    U10_0 = canon_vecs(U10_0)
    v0_0 = U10_0[:, 0]
    vd_0 = (v0_0 + (-1.0 / ((PHI_GOLD ** 2) * (REF['M2'] ** 2))) * U10_0[:, 8]); vd_0 /= la.norm(vd_0)
    Uc0, Dc0, Lc0, Ue0 = charged_5pA(ts, v0_0, vd_0, REF)

    M4X = build_M4X_20((B_RAW['38'] + c25 * B_RAW['25']).conj(), nl.d8)
    pcp_p0_20 = Pcp_IDX + [nl.PIDX[('4', 'X')]] + [10 + i for i in Pcp_IDX] + [10 + nl.PIDX[('4', 'X')]]
    cr_idx = [i for i in range(10) if i not in Pcp_IDX and i != nl.PIDX[('4', 'X')]]
    sv4x = np.sort(la.svdvals(M4X))
    print("=== CHECK M4X_20 SUPPORT & SPECTRUM ===")
    print("norm:", round(la.norm(M4X), 3), "Pcp+P0:", la.norm(M4X[np.ix_(pcp_p0_20, pcp_p0_20)]),
          "L0-L0:", la.norm(M4X[:10, :10]), "LB0-LB0:", la.norm(M4X[10:, 10:]), "rank:", np.linalg.matrix_rank(M4X, tol=1e-9))
    print("M4X_20 nonzero svs (12):", np.round(sv4x[8:], 4))

    Unu_G, r21_G, _ = nu_from_Ginv(G20i_0)
    Unu_M, r21_M, _ = nu_from_Meff_Pcp(Me)
    Unu_8, r21_8, _, sv8 = nu_from_8x8_block(Me[np.ix_(pcp_p0_20, pcp_p0_20)])

    print("\n=== PART 1: M_low = eps*M_eff + Lam_4X*M_4X_20 (eps=1) ===")
    print("sv(M_eff) [20]:", np.round(np.sort(sv_e), 5))
    for lam in (1e6, 1e12):
        Mlow = Me + lam * M4X
        U, sv, _ = la.svd(Mlow)
        svs = np.sort(sv)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
        Unu_L, r21_L, _ = nu_from_Ginv(G20i)
        c2, c2_pm, pm, _, _ = eval_all(Uc0, Dc0, Lc0, Ue0, Unu_L, r21_L, tgt_16)
        print(f"Lam={lam:.0e}: sv[:8]={np.round(svs[:8], 5)} | sv[8:10]=({svs[8]:.3e},{svs[9]:.3e}) .. sv[-1]={svs[-1]:.3e}")
        print(f"  PMNS={np.round(pm, 6)} chi2_PMNS={c2_pm:.2f} chi2_5pA={c2:.2f}")
        print(f"  diag|Unu^H Unu_G|={np.round(np.diag(np.abs(Unu_L.conj().T@Unu_G)),5)} | diag|Unu^H Unu_M|={np.round(np.diag(np.abs(Unu_L.conj().T@Unu_M)),5)} | diag|Unu^H Unu_8|={np.round(np.diag(np.abs(Unu_L.conj().T@Unu_8)),5)}")
    c2_8, c2pm_8, pm_8, _, _ = eval_all(Uc0, Dc0, Lc0, Ue0, Unu_8, r21_8, tgt_16)
    print(f"Exact Meff[Pcp+P0,Pcp+P0] (Lam->inf): sv={np.round(sv8, 5)} | PMNS={np.round(pm_8,6)} chi2_PMNS={c2pm_8:.2f} chi2_5pA={c2_8:.2f}")

    print("\n=== PART 2: G20i[Pcp,Pcp]^-1 vs direct M_eff[Pcp,Pcp] ===")
    for nm, Unu, r21 in (('G20i[Pcp,Pcp]^-1', Unu_G, r21_G), ('M_eff[Pcp,Pcp]', Unu_M, r21_M)):
        c2, c2_pm, pm, mp, _ = eval_all(Uc0, Dc0, Lc0, Ue0, Unu, r21, tgt_16)
        print(f"{nm}: s2_12={pm[0]:.6f} s2_23={pm[1]:.6f} s2_13={pm[2]:.6f} r21={pm[3]:.6f} | chi2_PMNS={c2_pm:.3f} chi2_5pA={c2:.3f} max|pull|={mp:.2f}")
    print("  |Unu_G^H Unu_M| diag:", np.round(np.diag(np.abs(Unu_G.conj().T @ Unu_M)), 6))
    print("  Fro norms Me[Pcp,Pcp]:", round(la.norm(Me[np.ix_(Pcp_IDX, Pcp_IDX)]), 3),
          "Me[Pcp,P0]:", round(la.norm(Me[np.ix_(Pcp_IDX, [nl.PIDX[('4','X')]])]), 3),
          "Me[Pcp,CR]:", round(la.norm(Me[np.ix_(Pcp_IDX, cr_idx)]), 3),
          "Me[Pcp,LB0_Pcp]:", round(la.norm(Me[np.ix_(Pcp_IDX, [10+i for i in Pcp_IDX])]), 3))

    print("\n=== PART 3: Scan H_nu = H_38 + c25*H_25 + c18*H_18 (c25,c18 in [-2,2]) ===")
    grid = np.linspace(-2.0, 2.0, 41)
    best = {'Meff_Pcp': (1e9, None), 'Meff_8x8': (1e9, None)}
    for x25 in grid:
        for x18 in grid:
            B0t = B0s['38'] + x25 * B0s['25'] + x18 * B0s['18']
            Msst = Msss['38'] + x25 * Msss['25'] + x18 * Msss['18']
            if np.linalg.cond(Msst) > 1e10: continue
            Met = -B0t @ la.inv(Msst) @ B0t.conj().T
            U_m, r_m, _ = nu_from_Meff_Pcp(Met)
            c2_m, c2pm_m, pm_m, _, _ = eval_all(Uc0, Dc0, Lc0, Ue0, U_m, r_m, tgt_16)
            if c2pm_m < best['Meff_Pcp'][0]: best['Meff_Pcp'] = (c2pm_m, (x25, x18, pm_m, c2_m))
            U_8, r_8, _, _ = nu_from_8x8_block(Met[np.ix_(pcp_p0_20, pcp_p0_20)])
            c2_8t, c2pm_8t, pm_8t, _, _ = eval_all(Uc0, Dc0, Lc0, Ue0, U_8, r_8, tgt_16)
            if c2pm_8t < best['Meff_8x8'][0]: best['Meff_8x8'] = (c2pm_8t, (x25, x18, pm_8t, c2_8t))
    for k, (cp, info) in best.items():
        print(f"Grid best {k}: c25={info[0]:.2f} c18={info[1]:.2f} chi2_PMNS={cp:.2f} chi2_5pA={info[3]:.2f} pm={np.round(info[2],5)}")

    for k in ('Meff_Pcp', 'Meff_8x8'):
        def res(x):
            x25, x18, M2, xiu, au_p, ad_p = x
            B0t, Msst = B0s['38']+x25*B0s['25']+x18*B0s['18'], Msss['38']+x25*Msss['25']+x18*Msss['18']
            Met = -B0t @ la.inv(Msst) @ B0t.conj().T
            Unu_t, r21_t = nu_from_Meff_Pcp(Met)[:2] if k == 'Meff_Pcp' else nu_from_8x8_block(Met[np.ix_(pcp_p0_20, pcp_p0_20)])[:2]
            Uc, Dc, Lc, Ue = charged_5pA(ts, v0_0, vd_0, {'M2': M2, 'xi_u': xiu, 'c25': REF['c25'], 'au_pi': au_p, 'ad_pi': ad_p})
            return eval_all(Uc, Dc, Lc, Ue, Unu_t, r21_t, tgt_16)[4]
        opt = least_squares(res, [best[k][1][0], best[k][1][1], REF['M2'], REF['xi_u'], REF['au_pi'], REF['ad_pi']],
                            bounds=([-3,-3,5,1,-1,-1],[3,3,60,40,1,1]), max_nfev=120)
        p = res(opt.x)
        print(f"Opt 6p {k}: c25={opt.x[0]:.4f} c18={opt.x[1]:.4f} chi2_5pA={np.sum(p**2):.2f} chi2_PMNS={np.sum(p[12:16]**2):.2f}")
    print(f"Elapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
