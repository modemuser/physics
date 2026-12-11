"""Run 2083: Degree-2 Complex Pocket Polynomial B2_MN, E12/E13 Quark-Split, & Shared 5-Pocket Poly."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, time, math, warnings
warnings.filterwarnings('ignore')
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, B_RAW, SYM_POOL, sym_op, build_tensors_c0, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, precompute_neu_basis
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2082.run import PKS, PK_KEYS, FIVE_P_A

PAIRS = [(PKS[i], PKS[j]) for i in range(5) for j in range(i + 1, 5)]
SUB3 = [PAIRS.index(p) for p in ((13, 18), (13, 25), (18, 25))]
E12_IDX = [0, 1, 5, 6, 7, 8]

def cond_max(U5, D5, L5):
    return max(np.linalg.cond(U5[3:5, 3:5]), np.linalg.cond(D5[3:, 3:]), np.linalg.cond(L5[3:, 3:]))

def eval_cfg(U5, D5, L5, Unu, r21, tgt16, s10, sdc, xiu, a3, Um=None, Dm=None, Lm=None, mode='full', base_sch=None):
    Um, Dm, Lm = (U5, D5, L5) if Um is None else (Um, Dm, Lm)
    cm = max(cond_max(U5, D5, L5), cond_max(Um, Dm, Lm) if mode == 'full' and Um is not U5 else 0.0)
    if cm > 1e8 or abs(la.det(U5[3:5, 3:5])) < 1e-11 or (mode == 'full' and abs(la.det(Um[3:5, 3:5])) < 1e-11):
        return 1e9, 1e9, np.full(17, 1e4), np.zeros(16), 0.0, cm, (0.0, 0.0, 0.0)
    Ui, Di, Li = (U5, D5, L5) if mode == '3H' else (Um, Dm, Lm)
    Us, Ds, Ls = Um[:3, 3:] @ la.inv(Ui[3:5, 3:5]) @ Um[3:, :3], Dm[:3, 3:] @ la.pinv(Di[3:, 3:]) @ Dm[3:, :3], Lm[:3, 3:] @ la.pinv(Li[3:, 3:]) @ Lm[3:, :3]
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * a3[0]) * Us)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * a3[1]) * Ds)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * a3[2]) * Ls)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    if dck == 0.0 and np.max(f16) > 1e8: return 1e9, 1e9, np.full(17, 1e4), pr16, 0.0, cm, (0.0, 0.0, 0.0)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    ia = tuple(math.degrees(np.angle(np.vdot(b, s))) / 180.0 for b, s in zip(base_sch, (Us, Ds, Ls))) if base_sch else (0.0, 0.0, 0.0)
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, dck, cm, ia

def fit_lsq(res_fn, starts, max_nfev=150):
    best = None
    for x0 in starts:
        opt = least_squares(res_fn, x0, method='lm', max_nfev=max_nfev, ftol=1e-8, xtol=1e-8)
        c2 = float(np.sum(opt.fun ** 2))
        if best is None or c2 < best[0]: best = (c2, opt.x)
    return best[1]

def main():
    t0 = time.time()
    d8, ops = nl.d8, nl.ops; C8i, R = la.inv(d8['C8']), d8['R_ARR']
    Hs = {N: ops['pair_ops'][PK_KEYS[N]][0] + 1j * ops['pair_ops'][PK_KEYS[N]][1] for N in PKS}
    B1 = [sym_op(R @ Hs[N] @ R.T).conj() for N in PKS]
    B2 = [sym_op(R @ (Hs[M] @ C8i @ Hs[N]) @ R.T).conj() for M, N in PAIRS]
    B0s, Msss = precompute_neu_basis(('38', '25')); tgt16, _ = get_sm_3L_Mt(1e16, True)
    M2, xiu0, c25, au_pi, ad_pi = FIVE_P_A
    M1 = (PHI_GOLD ** 2) * (M2 ** 2); cd0 = -1.0 / M1; B_val = LAM38_P6 / c25
    s10_0, sdc_0 = np.array([1.0 / M1, 1.0 / M2, 1.0]), np.array([c25, 1.0 / B_val, B_val])
    a3_0 = np.array([au_pi, ad_pi, -au_pi - ad_pi]) * math.pi
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]; vd = (v0 + cd0 * v8) / math.sqrt(1.0 + cd0 * cd0)
    c5 = lambda H: (lambda t: (np.tensordot(np.conj(v0), t['TU'], (0, 0)), np.tensordot(vd, t['TD'], (0, 0)),
                               np.tensordot(v0, t['TL'], (0, 0)), np.tensordot(v0, t['TD'], (0, 0)), np.tensordot(v8, t['TD'], (0, 0))))(build_tensors_c0(H, H, H))
    U5b, D5b, L5b = c5((B_RAW['25'] - B_RAW['18'] / 3.0).conj())[0], c5(SYM_POOL['E38+25/8'].conj())[1], c5(SYM_POOL['E25'].conj())[2]
    base_sch = (U5b[:3, 3:] @ la.inv(U5b[3:5, 3:5]) @ U5b[3:, :3], D5b[:3, 3:] @ la.pinv(D5b[3:, 3:]) @ D5b[3:, :3], L5b[:3, 3:] @ la.pinv(L5b[3:, 3:]) @ L5b[3:, :3])
    S_all = [c5(H) for H in (B1 + B2)]
    SU, SD, SL, SD0, SD8 = [np.array([s[i] for s in S_all]) for i in range(5)]

    print(f"Precompute: {time.time()-t0:.2f}s | B12 norms: |U|={np.max(np.abs(SU[0])):.3f}, |D|={np.max(np.abs(SD[0])):.3f}, |L|={np.max(np.abs(SL[0])):.2e}")
    van = [PAIRS[i] for i in range(10) if min(np.max(np.abs(B2[i])), np.max(np.abs(SU[5+i])), np.max(np.abs(SD[5+i])), np.max(np.abs(SL[5+i]))) < 1e-10]
    print(f"Vanishing B2_MN (any |B2|,|U|,|D|,|L|<1e-10): {van if van else 'NONE'}")
    c0, m0, _, _, _, cm0, _ = eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, xiu0, a3_0, base_sch=base_sch)
    c_a0, m_a0, *_ = eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, xiu0, np.zeros(3))
    print(f"5p_A baseline: chi2={c0:.3f}, max17={m0:.4f}x, cond={cm0:.1f} | (a_f=0, xi_u=5pA): chi2={c_a0:.1f}, max17={m_a0:.2f}x")

    print("\n=== TEST 1: DEGREE-2 B2_MN ON 2-HOP SCHUR PATH (a_u=a_d=a_l=0) ===")
    r1_rng = np.random.default_rng(42)
    for mode in ('3H', 'full'):
        print(f"  [Mode={mode}] (a) Single B2_MN (xi_u=1 [dof=17] / xi_u free [dof=16]):")
        for i, p in enumerate(PAIRS):
            Um, Dm, Lm = SU[5+i], SD[5+i], SL[5+i]
            r1 = eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, 1.0, np.zeros(3), Um, Dm, Lm, mode, base_sch)
            xf = fit_lsq(lambda z: eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, math.exp(z[0]), np.zeros(3), Um, Dm, Lm, mode, base_sch)[2], [[math.log(xiu0)], [0.0]], 50)
            rf = eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, math.exp(xf[0]), np.zeros(3), Um, Dm, Lm, mode, base_sch)
            print(f"    B2_{p[0]}*{p[1]}: xi=1 chi2={r1[0]:9.1f} m={r1[1]:6.2f}x | xi={math.exp(xf[0]):5.2f} chi2={rf[0]:9.1f} m={rf[1]:6.2f}x cond={rf[5]:.1e} ind_a/pi=({rf[6][0]:+.3f},{rf[6][1]:+.3f},{rf[6][2]:+.3f})")
        for lbl, idxs in (('3-pair', [5+j for j in SUB3]), ('10-pair', list(range(5, 15)))):
            SU_s, SD_s, SL_s = SU[idxs], SD[idxs], SL[idxs]; k, xb_fix = len(idxs), None
            for xfree in (False, True):
                def eval_1b(z, k=k, xfree=xfree, mode=mode, SU_s=SU_s, SD_s=SD_s, SL_s=SL_s):
                    w, xi = z[:k], (math.exp(z[k]) if xfree else 1.0)
                    return eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc_0, xi, np.zeros(3), U5b + np.tensordot(w, SU_s, (0, 0)), D5b + np.tensordot(w, SD_s, (0, 0)), L5b + np.tensordot(w, SL_s, (0, 0)), mode, base_sch)
                st = ([np.append(xb_fix, 0.0), np.append(xb_fix, math.log(xiu0))] if xfree else [np.zeros(k)]) + [np.concatenate([r1_rng.normal(0, s, k), [math.log(xiu0)] if xfree else []]) for s in ((0.2, 0.5, 0.8) if k == 10 else (0.2, 0.5))]
                xb = fit_lsq(lambda z: eval_1b(z)[2], st, 150)
                if not xfree: xb_fix = xb
                rb = eval_1b(xb)
                print(f"  [Mode={mode}] (b) {lbl:7s} xi={'free' if xfree else '1   '} (dof={17-len(xb):2d}): chi2={rb[0]:8.2f}, max17={rb[1]:.4f}x, xi={math.exp(xb[k]) if xfree else 1.0:.3f}, cond={rb[5]:.1e}, ind_a/pi=({rb[6][0]:+.3f},{rb[6][1]:+.3f},{rb[6][2]:+.3f})")

    print("\n=== TEST 2: QUARK-ONLY E12/E13 REPLACING s_{d^c} = (1,1,1) ===")
    sdc1, idx_qdl, r2_rng = np.ones(3), [2, 3, 6, 7], np.random.default_rng(7)
    rb2 = eval_cfg(U5b, D5b, L5b, Unu, r21, tgt16, s10_0, sdc1, xiu0, a3_0)
    print(f"  Baseline s_dc=(1,1,1) no-E12: chi2={rb2[0]:.1f}, max17={rb2[1]:.2f}x | pulls[s/d,b/s,b/t,tau/b]={np.round(rb2[2][idx_qdl],1)}")
    SU_e, SD_e, SL_e = SU[E12_IDX], SD[E12_IDX], SL[E12_IDX]
    for shared in (False, True):
        xb_fix = None
        for refit in (False, True):
            def eval_t2(z, shared=shared, refit=refit):
                w, xi = z[:6], (math.exp(z[6]) if refit else xiu0)
                a3 = np.array([z[7], z[8], -z[7]-z[8]]) if refit else a3_0
                dU, dL = (np.tensordot(w, SU_e, (0, 0)), np.tensordot(w, SL_e, (0, 0))) if shared else (0.0, 0.0)
                return eval_cfg(U5b+dU, D5b+np.tensordot(w, SD_e, (0, 0)), L5b+dL, Unu, r21, tgt16, s10_0, sdc1, xi, a3)
            tail = [math.log(xiu0), a3_0[0], a3_0[1]] if refit else []
            st = ([np.concatenate([xb_fix, tail])] if refit else [np.zeros(6)]) + [np.concatenate([r2_rng.normal(0, 0.5, 6), tail]) for _ in range(4)]
            xb = fit_lsq(lambda z: eval_t2(z)[2], st, 150)
            if not refit: xb_fix = xb
            rb = eval_t2(xb)
            print(f"  {'Shared' if shared else 'D5-only':7s} {'refit(xi,a)' if refit else 'fixed(xi,a)':11s} (dof={17-len(xb):2d}): chi2={rb[0]:9.2f}, max17={rb[1]:6.3f}x, cond={rb[5]:.1e} | pulls[s/d,b/s,b/t,tau/b]={np.round(rb[2][idx_qdl],2)}")

    print("\n=== TEST 3: SINGLE SHARED 15-TERM H_poly ACROSS U,D,L (s_dc=1, a_f=0, xi_u=1) ===")
    xb3_fix, r3_rng = None, np.random.default_rng(123)
    for mfree in (False, True):
        def eval_t3(z, mfree=mfree):
            w, m1, m2 = z[:15], *( (math.exp(z[15]), math.exp(z[16])) if mfree else (M1, M2) )
            s10, cd = np.array([1.0/m1, 1.0/m2, 1.0]), -1.0/m1
            return eval_cfg(np.tensordot(w, SU, (0, 0)), (np.tensordot(w, SD0, (0, 0))+cd*np.tensordot(w, SD8, (0, 0)))/math.sqrt(1.0+cd*cd), np.tensordot(w, SL, (0, 0)), Unu, r21, tgt16, s10, sdc1, 1.0, np.zeros(3), base_sch=base_sch)
        z_25 = np.zeros(15); z_25[3] = 1.0
        mt = [math.log(M1), math.log(M2)] if mfree else []
        st = ([np.concatenate([xb3_fix, mt])] if mfree else [z_25]) + [np.concatenate([r3_rng.normal(0, 0.4, 15), mt]) for _ in range(10)]
        xb = fit_lsq(lambda z: eval_t3(z)[2], st, 220)
        if not mfree: xb3_fix = xb
        rb = eval_t3(xb); wi = int(np.argmax(np.abs(rb[2])))
        print(f"  M1,M2 {'free ' if mfree else 'fixed'} (dof_nom={17-len(xb)}, dof_eff={18-len(xb)}): chi2={rb[0]:9.2f}, max17={rb[1]:6.3f}x, cond={rb[5]:.1e} | worst={NAMES17[wi]}({rb[2][wi]:+.1f}s) | ind_a/pi=({rb[6][0]:+.3f},{rb[6][1]:+.3f},{rb[6][2]:+.3f})")
    print(f"\nTotal runtime: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
