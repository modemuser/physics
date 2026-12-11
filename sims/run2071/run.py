"""Run 2071: True P0={4,X} Higgs VEV + Honest N_nu=3 (6x6 P_cp PMNS) Check."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from sims.run2054.run import P0, Pcp, Pcp_IDX, canon_vecs, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

P0_I, CHG_I, PM_I = nl.PIDX[P0], list(range(12)) + [16], [12, 13, 14, 15]
CR_I = [i for i in range(10) if i not in Pcp_IDX and i != P0_I]
P5A = [21.192537, 13.976348, 0.535474, LAM38_P6 / 0.535474, -0.520726, 0.303030]
LB, UB = [1.5, 0.05, 0.02, 0.05, -1.0, -1.0], [120.0, 120.0, 8.0, 25.0, 1.0, 1.0]

def solve_6x6_pmns(B0s, Msss, c25=0.371, c18=-0.381):
    pcp_set = set(Pcp) | {(b, a) for (a, b) in Pcp}
    iL = Pcp_IDX + [10 + i for i in Pcp_IDX]
    iS = [i for i, r in enumerate(nl.S20_L) if nl.d8['places'][r] in pcp_set]
    B6 = (B0s['38'] + c25 * B0s['25'] + c18 * B0s['18'])[np.ix_(iL, iS)]
    M6 = (Msss['38'] + c25 * Msss['25'] + c18 * Msss['18'])[np.ix_(iS, iS)]
    Me6 = -B6 @ la.inv(M6) @ B6.conj().T
    U6, sv6, _ = la.svd(Me6)
    G6i = (U6 * (1.0 / sv6 ** 2)) @ U6.conj().T
    Gnu = la.inv(0.5 * (G6i[:3, :3] + G6i[:3, :3].conj().T))
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    return Unu, float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))

def full_G10_Meff(B0s, Msss, c25, c18):
    B0, Mss = B0s['38'] + c25 * B0s['25'] + c18 * B0s['18'], Msss['38'] + c25 * Msss['25'] + c18 * Msss['18']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    return canon_vecs(U10), G10, Me[:10, :10]

def get_5blk(ts, vH):
    return (np.tensordot(np.conj(vH), ts['TU'], (0, 0)),
            np.tensordot(vH, ts['TD'], (0, 0)), np.tensordot(vH, ts['TL'], (0, 0)))

def pulls_from_5blk(U5, D5, L5, Unu, r21, tgt, p):
    if abs(la.det(U5[3:5, 3:5])) < 1e-12:
        return np.ones(17) * 50.0, 1e9, np.zeros(4)
    M2, xiu, c25d, B, au_p, ad_p = p
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    s10, sdc, al_p = np.array([1.0 / M1, 1.0 / M2, 1.0]), np.array([c25d, 1.0 / B, B]), -au_p - ad_p
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_p * math.pi) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_p * math.pi) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_p * math.pi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if np.any(f16 >= 1e8):
        return np.ones(17) * 50.0, 1e9, np.zeros(4)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return pulls, m17, pr16[12:16]

def fit_6p(U5, D5, L5, Unu, r21, tgt):
    best = (1e9, 1e9, P5A, np.ones(17) * 50.0)
    for s0 in (P5A, [12.0, 8.0, 0.5, 1.5, -0.5, 0.3]):
        x0 = np.clip(s0, np.array(LB) + 1e-4, np.array(UB) - 1e-4)
        opt = least_squares(lambda p: pulls_from_5blk(U5, D5, L5, Unu, r21, tgt, p)[0], x0, bounds=(LB, UB), max_nfev=90)
        pl, m17, _ = pulls_from_5blk(U5, D5, L5, Unu, r21, tgt, opt.x)
        c2 = float(np.sum(pl ** 2))
        if c2 < best[0]:
            best = (c2, m17, list(opt.x), pl)
    return best

def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18'))
    tgt, _ = get_sm_3L_Mt(1e16, True)
    Unu, r21 = solve_6x6_pmns(B0s, Msss, 0.371, -0.381)
    eP0 = np.zeros(10, np.complex128); eP0[P0_I] = 1.0

    # Check honest 6x6 vs 5p_A Ue0
    U10_5p, _, _ = full_G10_Meff(B0s, Msss, 0.535474, 0.0)
    U5r, D5r, L5r = get_5blk(ts, U10_5p[:, 0])
    plr, _, pmr = pulls_from_5blk(U5r, D5r, L5r, Unu, r21, tgt, P5A)
    print(f"=== 0. HONEST 6x6 PMNS AT (0.371,-0.381) WITH 5p_A CHARGED ===")
    print(f"pmns={np.round(pmr, 5)} | chi2_pmns={np.sum(plr[PM_I]**2):.2f} | chi2_chg={np.sum(plr[CHG_I]**2):.2f} | chi2_17={np.sum(plr**2):.2f}")

    # 1. Pure e_{P0}
    U5_0, D5_0, L5_0 = get_5blk(ts, eP0)
    pl0, _, _ = pulls_from_5blk(U5_0, D5_0, L5_0, Unu, r21, tgt, P5A)
    print("\n=== 1. PURE e_{P0} ===")
    print(f"sv(U5)={np.round(la.svdvals(U5_0),4)} |U32|={la.norm(U5_0[:3,3:5]):.4f} |U33|={la.norm(U5_0[:3,:3]):.4f} |D37|={la.norm(D5_0[:3,3:]):.4f} |L37|={la.norm(L5_0[:3,3:]):.4f} chi2_5pA={np.sum(pl0**2):.1f}")

    # 2. Eigenmodes U10[:, k] of full G10
    for tag, (c25, c18) in [('G10_5pA(0.535,0)', (0.535474, 0.0)), ('G10_Hnu(0.371,-0.381)', (0.371, -0.381))]:
        U10, _, _ = full_G10_Meff(B0s, Msss, c25, c18)
        print(f"\n=== 2. EIGENMODES {tag} (k=0..9) ===")
        for k in range(10):
            vk = U10[:, k]
            wP0, wCR = float(abs(vk[P0_I])**2), float(np.sum(np.abs(vk[CR_I])**2))
            U5, D5, L5 = get_5blk(ts, vk)
            pla, _, _ = pulls_from_5blk(U5, D5, L5, Unu, r21, tgt, P5A)
            c2f, m17f, xf, plf = fit_6p(U5, D5, L5, Unu, r21, tgt)
            print(f"k={k}: wP0={wP0:.4f} wCR={wCR:.4f} | 5pA={np.sum(pla**2):10.2f} (chg={np.sum(pla[CHG_I]**2):10.2f}) | 6p_fit={c2f:10.2f} (chg={np.sum(plf[CHG_I]**2):10.2f}, pm={np.sum(plf[PM_I]**2):8.2f}, m17={m17f:.2f})")

    # 3. P0-anchored resolvent v_H(eps) = normalize(e_P0 + eps * v_pert)
    print("\n=== 3. P0-ANCHORED RESOLVENT ===")
    eps_grid = np.concatenate([-np.logspace(-4, 2, 13), np.logspace(-4, 2, 13)])
    for htag, (c25, c18) in [('5pA_H(0.535,0)', (0.535474, 0.0)), ('Hnu(0.371,-0.381)', (0.371, -0.381))]:
        _, G10, Me10 = full_G10_Meff(B0s, Msss, c25, c18)
        for ptag, vp in [('Meff@eP0', Me10 @ eP0), ('G10^-1@eP0', la.pinvh(G10) @ eP0)]:
            bg = min((float(np.sum(pulls_from_5blk(*get_5blk(ts, (eP0+ep*vp)/la.norm(eP0+ep*vp)), Unu, r21, tgt, P5A)[0]**2)), float(ep)) for ep in eps_grid)
            best7 = (1e9, None, None)
            for e0 in sorted({bg[1], 0.05, -0.05, 0.5, -0.5, 2.0, -2.0}, key=abs):
                x0 = np.clip([e0] + P5A, [-500.0] + LB, [500.0] + UB)
                opt = least_squares(lambda x: pulls_from_5blk(*get_5blk(ts, (eP0+x[0]*vp)/la.norm(eP0+x[0]*vp)), Unu, r21, tgt, x[1:])[0], x0, bounds=([-500.0]+LB, [500.0]+UB), max_nfev=120)
                pl = pulls_from_5blk(*get_5blk(ts, (eP0+opt.x[0]*vp)/la.norm(eP0+opt.x[0]*vp)), Unu, r21, tgt, opt.x[1:])[0]
                if float(np.sum(pl**2)) < best7[0]: best7 = (float(np.sum(pl**2)), opt.x, pl)
            vH = (eP0 + best7[1][0] * vp); vH /= la.norm(vH)
            print(f"{htag} | {ptag}: grid=(eps={bg[1]:.3g},c2={bg[0]:.1f}) | opt7 c2={best7[0]:.2f} (chg={np.sum(best7[2][CHG_I]**2):.2f}, pm={np.sum(best7[2][PM_I]**2):.2f}) eps={best7[1][0]:.4g} wP0={abs(vH[P0_I])**2:.4f} wCR={np.sum(np.abs(vH[CR_I])**2):.4f}")
    print(f"Elapsed: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
