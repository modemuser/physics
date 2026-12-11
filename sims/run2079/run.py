"""Run 2079: True Square Heavy Propagator, Algebraic Origin of xi_u ~ 14, & Locked 40x40 Neutral Check."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la

warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import (P0, Pc, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL, B_RAW,
    neu_solve_from_basis, eval_from_mats, score17, mod_wt)
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2066.run import build_4x_adjoint_blocks

REF = dict(M2=21.192537, xi_u=13.976348, c25=0.535474, au=-0.520726 * math.pi, ad=0.303030 * math.pi)
REF['M1'], REF['B'], REF['al'] = (PHI_GOLD ** 2) * (REF['M2'] ** 2), LAM38_P6 / REF['c25'], -REF['au'] - REF['ad']

def chi2_17(Uc, Dc, Lc, Unu, r21, tgt, tb=math.pi):
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tb)
    if m16 >= 1e8: return 1e9, 1e9
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    return float(np.sum(np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16]) ** 2)), m17

def pmns_chi2(Ue, Unu, r21, tgt):
    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2]) ** 2); c13 = max(1e-30, 1.0 - s13)
    pm = np.array([float(abs(Up[0, 1]) ** 2) / c13, float(abs(Up[1, 2]) ** 2) / c13, s13, r21])
    return float(np.sum((np.log(np.maximum(pm / tgt[12:16], 1e-12)) / SIGMA17_PDG[12:16]) ** 2)), pm

def mk_blk(d8, rows, cols, Hm, mset=None, Hs=None, v10=None, is_lep=False):
    M, idxm = np.zeros((len(rows), len(cols)), np.complex128), d8['INDEX']
    for i, a in enumerate(rows):
        ia = idxm[a]
        for j, b in enumerate(cols):
            ib = idxm[b]
            if d8['INNER'][ia, ib] != -1: continue
            s = e8.neg(nl.add(a, b))
            if (mset is not None and s not in mset) or (Hs is not None and s not in Hs): continue
            vh = 1.0 if v10 is None else (np.conj(v10[nl.PIDX[nl.P_LB0[s]]]) if s in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[s]]])
            mw = 1.0 if Hs is None else mod_wt('N_sym', ib if is_lep else ia, ia if is_lep else ib)
            w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')] if Hs is None else nl.SQRT[nl.mir_of(b, 'max_place')]
            M[i, j] += nl.eps(a, b) * nl.sgm(s) * vh * Hm[ia, ib] * w * mw
    return M

def main():
    t0, d8 = time.time(), nl.d8
    B0s, Msss, ts = _make_tier1_ctx(('38', '25')); tgt, _ = get_sm_3L_Mt(1e16, True)
    U10, Unu0, r21_0, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF['c25']})
    v0, vd = U10[:, 0], (U10[:, 0] - (1.0 / REF['M1']) * U10[:, 8]); vd /= la.norm(vd)
    s10, sdc = np.array([1.0 / REF['M1'], 1.0 / REF['M2'], 1.0]), np.array([REF['c25'], 1.0 / REF['B'], REF['B']])
    U5, D5, L5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)), np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Uc0 = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - REF['xi_u'] * np.exp(1j * REF['au']) * U_sch)
    Dc0 = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * REF['ad']) * D_sch)
    Lc0 = s10[:, None] * (L5[:3, :3] - np.exp(1j * REF['al']) * L_sch)
    c2_ref, m17_ref = chi2_17(Uc0, Dc0, Lc0, Unu0, r21_0, tgt)
    _, Ue0 = np.linalg.eigh(0.5 * (Lc0.conj().T @ Lc0 + (Lc0.conj().T @ Lc0).conj().T))

    print(f"=== PART 1: ANATOMY OF inv(2x2) vs pinv(2x7) IN 5p_A (chi2={c2_ref:.3f}, max17={m17_ref:.4f}x) ===")
    for nm, M5, Msch, Minv, sR in [('U', U5, U_sch, la.inv(U5[3:5, 3:5]), s10),
                                   ('D', D5, D_sch, la.pinv(D5[3:, 3:]), sdc),
                                   ('L', L5, L_sch, la.pinv(L5[3:, 3:]), np.ones(3))]:
        M33, M2H = M5[:3, :3], M5[3:, 3:]
        n33, nsch, ninv = la.norm(M33), la.norm(Msch), la.norm(Minv)
        Ms33, Mssch = (s10[:, None] * sR[None, :]) * M33, (s10[:, None] * sR[None, :]) * Msch
        print(f"[{nm}] ||M33||F={n33:.5f} ||Msch||F={nsch:.5f} ||M33||/||Msch||={n33/nsch:.4f} | ||M2H+||F={ninv:.5f} | ||sM33||/||sMsch||={la.norm(Ms33)/la.norm(Mssch):.4f}")
        print(f"    sv(M33)={np.round(la.svdvals(M33), 5)} sv(M2H)={np.round(la.svdvals(M2H), 5)} sv(Msch)={np.round(la.svdvals(Msch), 5)}")
        print(f"    |M33|:\n{np.round(np.abs(M33), 5)}\n    |Msch|:\n{np.round(np.abs(Msch), 5)}\n    |Msch|/|M33|:\n{np.round(np.abs(Msch)/np.maximum(np.abs(M33), 1e-12), 4)}")
    sU33, sUsch = (s10[:, None] * s10[None, :]) * U5[:3, :3], (s10[:, None] * s10[None, :]) * U_sch
    Uc_xi1 = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - np.exp(1j * REF['au']) * U_sch)
    c2_xi1, _ = chi2_17(Uc_xi1, Dc0, Lc0, Unu0, r21_0, tgt); sv_xi1, sv_xi14 = la.svdvals(Uc_xi1), la.svdvals(Uc0)
    print(f"U33 diag={np.round(np.abs(np.diag(U5[:3,:3])), 12)} | ||U_sch||/|U_sch[2,2]|={la.norm(U_sch)/abs(U_sch[2,2]):.4f} | |(sU33)[2,1]|={abs(sU33[2,1]):.5f} vs |(sUsch)[2,2]|={abs(sUsch[2,2]):.5f}")
    print(f"At xi_u=1: t/c={sv_xi1[0]/sv_xi1[1]:.2f} chi2={c2_xi1:.1f} vs xi_u=13.98: t/c={sv_xi14[0]/sv_xi14[1]:.2f} (tgt={tgt[1]:.2f}) chi2={c2_ref:.3f}")

    print("\n=== PART 2a: EXACT 5x5 HERMITIAN SCHUR OF M_5 M_5^H (ZERO pinv) ===")
    def herm_schur(M5, sL=None, sR=None, lam=1.0):
        M = M5.copy()
        if sL is not None: M[:3, :] *= sL[:, None]; M[:, :3] *= sR[None, :]
        M[:, 3:] *= lam; M[3:, :] *= lam; H = M @ M.conj().T
        ev, V = np.linalg.eigh(0.5 * ((He := H[:3, :3] - H[:3, 3:] @ la.inv(H[3:, 3:]) @ H[3:, :3]) + He.conj().T))
        return np.sqrt(np.maximum(ev, 0.0)), V, np.linalg.cond(H[3:, 3:])
    for tag, sl, su_r, sd_r, sl_r, lm in [('raw_M5', None, None, None, None, 1.0), ('leg_scaled_M5', s10, s10, sdc, np.ones(3), 1.0), ('leg_scaled_lam10', s10, s10, sdc, np.ones(3), 10.0)]:
        mUh, VUh, cU = herm_schur(U5, sl, su_r, lm); mDh, VDh, cD = herm_schur(D5, sl, sd_r, lm); mLh, _, cL = herm_schur(L5, sl, sl_r, lm)
        V = np.abs(VUh.conj().T @ VDh)
        print(f"[{tag}] cond=({cU:.1f},{cD:.1f},{cL:.1f}) | mU=({mUh[1]/mUh[0]:.1f},{mUh[2]/mUh[1]:.1f}) mD=({mDh[1]/mDh[0]:.1f},{mDh[2]/mDh[1]:.1f}) mL=({mLh[1]/mLh[0]:.1f},{mLh[2]/mLh[1]:.1f}) | V=({V[0,1]:.4f},{V[1,2]:.4f},{V[0,2]:.4f})")

    print("\n=== PART 2b: TRUE SQUARE VECTOR-LIKE PROPAGATOR (Lam10 * M4X^(10), Lam5 * M4X^(5bar), mu_P0) ===")
    S_4X = {r for r in d8['ROOTS'] if d8['TL'][r].kind == 'nu^c/singlet' and d8['places'][r] in {('4', 'X'), ('X', '4')}}
    Hu, Hd, Hl = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj(), (B_RAW['38'] + 0.125 * B_RAW['25']).conj(), B_RAW['25'].conj()
    qu5, uc5 = nl.get_pl(d8['QUc'][0], Pc + list(P0)), nl.get_pl(d8['UCc'][0], Pc + list(P0))
    qd5, dc10 = nl.get_pl(d8['QDc'][0], Pc + list(P0)), nl.get_pl(d8['DCc'][0], P10_ORD)
    ec5, lm10 = nl.get_pl(d8['EC'], Pc + list(P0)), nl.get_pl(d8['LM'], P10_ORD)
    MQu, Muc = mk_blk(d8, qu5[3:], [e8.neg(r) for r in qu5[3:]], Hu, S_4X), mk_blk(d8, [e8.neg(r) for r in uc5[3:]], uc5[3:], Hu, S_4X)
    MQd, Mdc = mk_blk(d8, qd5[3:], [e8.neg(r) for r in qd5[3:]], Hd, S_4X), mk_blk(d8, [e8.neg(r) for r in dc10[3:]], dc10[3:], Hd, S_4X)
    Mec, Mlm = mk_blk(d8, ec5[3:], [e8.neg(r) for r in ec5[3:]], Hl, S_4X), mk_blk(d8, [e8.neg(r) for r in lm10[3:]], lm10[3:], Hl, S_4X)
    Yu_t = mk_blk(d8, [e8.neg(r) for r in uc5[3:]], [e8.neg(r) for r in qu5[3:]], Hu, None, H_DN_ALL, v0)
    Yd_t = mk_blk(d8, [e8.neg(r) for r in dc10[3:]], [e8.neg(r) for r in qd5[3:]], Hd, None, H_UP_ALL, vd)
    Yl_t = mk_blk(d8, [e8.neg(r) for r in lm10[3:]], [e8.neg(r) for r in ec5[3:]], Hl, None, H_UP_ALL, v0, True)
    PP0 = np.diag([0, 0, 0, 0, 0, 0, 1.0]); r_spec = float(la.norm(MQu) / la.norm(Mdc))
    print(f"||M4X||F: Qu={la.norm(MQu):.3f} uc={la.norm(Muc):.3f} Qd={la.norm(MQd):.3f} dc={la.norm(Mdc):.3f} ec={la.norm(Mec):.3f} lm={la.norm(Mlm):.3f} | r_spec={r_spec:.4f}")
    for Lam5 in (1.0, 10.0, 100.0):
        for r in (1.0, r_spec, 0.01, 1e-4, 14.0):
            if Lam5 < 100.0 and r == 1e-4: continue
            Lam10, mu_p0 = r * Lam5, Lam5
            Us = U5[:3, 3:] @ la.inv(np.block([[U5[3:, 3:], Lam10 * MQu], [Lam10 * Muc, Yu_t]]))[:2, :2] @ U5[3:, :3]
            Ds = D5[:3, 3:] @ la.inv(np.block([[D5[3:, 3:], Lam10 * MQd], [Lam5 * Mdc + mu_p0 * PP0, Yd_t]]))[:7, :2] @ D5[3:, :3]
            Ls = L5[:3, 3:] @ la.inv(np.block([[L5[3:, 3:], Lam10 * Mec], [Lam5 * Mlm + mu_p0 * PP0, Yl_t]]))[:7, :2] @ L5[3:, :3]
            ru, rd, rl = la.norm(Us) / la.norm(U_sch), la.norm(Ds) / la.norm(D_sch), la.norm(Ls) / la.norm(L_sch)
            c2, m17 = chi2_17((s10[:, None] * s10[None, :]) * (U5[:3, :3] - Us), (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - Ds), s10[:, None] * (L5[:3, :3] - Ls), Unu0, r21_0, tgt)
            print(f"  [L5={Lam5:g} r={r:g}] xi_u/d={ru/max(rd,1e-30):.4f} xi_l/d={rl/max(rd,1e-30):.4f} norms=({ru:.4f},{rd:.4f},{rl:.4f}) chi2={c2:.1f} max17={m17:.2f}x")

    print("\n=== PART 3: LOCKED 40x40 NEUTRAL CHECK (c25=0.535474, c18=c13=0, ZERO FITTING) ===")
    B0, Mss = B0s['38'] + REF['c25'] * B0s['25'], Msss['38'] + REF['c25'] * Msss['25']
    M4X_20, M4X_ss, _, _ = build_4x_adjoint_blocks((B_RAW['38'] + REF['c25'] * B_RAW['25']).conj(), d8)
    M4X_40, MP0 = la.block_diag(M4X_20, M4X_ss), np.zeros((40, 40), np.complex128)
    MP0[9, 19] = MP0[19, 9] = MP0[35, 39] = MP0[39, 35] = 1.0
    M_ss40 = np.block([[np.zeros((20, 20), np.complex128), B0], [B0.conj().T, Mss]])
    for L4x, mp0 in [(10.0, 10.0), (100.0, 100.0), (1e3, 1e3), (1e3, 10.0)]:
        U40, sv40, _ = la.svd(M_ss40 + L4x * M4X_40 + mp0 * MP0); cond40 = float(sv40[0] / max(sv40[-1], 1e-300))
        G40i = (U40 * (1.0 / sv40 ** 2)) @ U40.conj().T
        G10i = 0.5 * (G40i[:10, :10] + G40i[:10, :10].conj().T)
        Gpi = 0.5 * (G40i[np.ix_(Pcp_IDX, Pcp_IDX)] + G40i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T)
        ev10, U10_40 = np.linalg.eigh(0.5 * (la.inv(G10i) + la.inv(G10i).conj().T))
        evp, Unu_p = np.linalg.eigh(0.5 * (la.inv(Gpi) + la.inv(Gpi).conj().T))
        m10 = np.sqrt(np.maximum(ev10, 0.0)); Nnu_10, Nnu_5p = int(np.sum(m10 < 10.0 * m10[2])), int(np.sum(m10 < 0.05 * m10[-1]))
        c2p, pm_p = pmns_chi2(Ue0, Unu_p, float((evp[1] - evp[0]) / max(1e-30, evp[2] - evp[0])), tgt)
        U3e, _ = np.linalg.qr(U10_40[Pcp_IDX, :3])
        c2e, _ = pmns_chi2(Ue0, U3e, float((ev10[1] - ev10[0]) / max(1e-30, ev10[2] - ev10[0])), tgt)
        print(f"  (Lam4X={L4x:g}, muP0={mp0:g}): cond40={cond40:.2e} (<1e8:{cond40<1e8}) Nnu(<10m3/<5%max)={Nnu_10}/{Nnu_5p} m4/m3={m10[3]/m10[2]:.2f} m5/m3={m10[4]/m10[2]:.2f} | chi2_pcp={c2p:.1f} pm_pcp={np.round(pm_p,4)} | chi2_eig3={c2e:.1f}")
    print(f"Elapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
