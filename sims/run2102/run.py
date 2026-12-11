"""Run 2102: Track 3A (Stage-4 N_nu=3 Lagrangians, Anti-Hermitian Theorem, Mode-8 Tadpole)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import B_RAW, canon_vecs
from sims.run2057.run import _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2098.run import A, Q, stage3_mats, score_0p, gnu_exact
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

def polar_u(M):
    U, _, Vh = la.svd(M); return U @ Vh

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: Lag A (37x37) decouples Q->Lam_D leaving N_nu=3, converging to M_AA (PMNS=13328, NOT 0.4508).")
    print("P2: Lag B (K_L=diag(I_3,k^-2 I_17)) gives N_nu=3 with m4/m3~k, G_nu & PMNS=0.4508 invariant, bare G10->chi2=7.3759.")
    print("P3: Lag C (40x40): C1 (sym) -> M_nu (PMNS~1461), C2 (asym) -> G_nu (PMNS=0.4508); both N_nu=3?")
    print("P4: Lag D (S_20 scaling): (B0 R, R Mss R) cancels identically; (B0, R Mss R) gives 17 light; (B0 R, Mss) breaks PMNS/N_nu.")
    print("P5: H_nu is Hermitian (H_nu^dag=H_nu), eps antisym, sgm sym => M_ss^dag=-M_ss => M_eff^dag=-M_eff.")
    print("P6: Mode-8 tadpole Sigma_d[8,0] gives large dv_d[8] weight; -lam_0 and -1/M_1 track or cross near c25=0.539.")

    B0s, Msss, ts = _make_tier1_ctx(('38', '25'))
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
    delta = (g16[1]**2 + g16[2]**2) / 8.0; B = 10.0 / math.cos(delta); c25 = LAM38_P6 / B
    M2 = B**nl.LAM38; M1 = (PHI_GOLD**2)*(M2**2)
    B0, Mss = B0s['38'] + c25*B0s['25'], Msss['38'] + c25*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U_sv, sv_me, _ = la.svd(Me); G20i = (U_sv * (1.0 / np.maximum(sv_me, 1e-120)**2)) @ U_sv.conj().T
    G10 = la.pinvh(0.5*(G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10 = np.linalg.eigh(0.5*(G10 + G10.conj().T)); U10 = canon_vecs(U10)
    v0, v8 = U10[:, 0], U10[:, 8]; vd0 = (v0 - (1.0/M1)*v8); vd0 /= la.norm(vd0)
    _, (Uc0, Dc0, Lc0) = stage3_mats(ts, v0, vd0, v0, delta, B, c25, g16)
    Gn1 = gnu_exact(Me); pm_s = lambda G: score_0p(Uc0, Dc0, Lc0, G, tgt16)[1]
    chi2_0p, pm_0p, _, _ = score_0p(Uc0, Dc0, Lc0, Gn1, tgt16)
    M_AA = Me[np.ix_(A, A)]
    print(f"\nBaseline: B={B:.6f} c25={c25:.6f} M1={M1:.4f} | chi2={chi2_0p:.4f} PMNS={pm_0p:.4f} | M_AA PMNS={pm_s(M_AA@M_AA.conj().T):.1f}")

    print("\n=== TEST 1: FOUR LAGRANGIAN REALIZATIONS OF N_nu=3 ===")
    E_Q, E_A = np.eye(20)[:, Q], np.eye(20)[:, A]
    print("-- Lag A (37x37 external Dirac mass) --")
    for lamD in (1e3, 1e4, 1e6):
        M37 = np.zeros((37, 37), np.complex128)
        M37[:20, :20] = Me; M37[:20, 20:] = E_Q * lamD; M37[20:, :20] = E_Q.T * lamD
        sva = la.svdvals(M37)[::-1]; c37 = float(sva[-1] / sva[0]); M_QA = Me[np.ix_(Q, A)]
        X_A = la.inv(M_AA); G_A = la.inv(X_A.conj().T @ (np.eye(3) + (M_QA.conj().T @ M_QA)/(lamD**2)) @ X_A)
        pm_svd = float('nan')
        if c37 < 1e8:
            U37, _, _ = la.svd(M37); U_l = polar_u(U37[:, ::-1][A, :3])
            pm_svd = pm_s(U_l @ np.diag(sva[:3]**2) @ U_l.conj().T)
        print(f"  LamD={lamD:g}: cond={c37:.2e} Nnu={int(np.sum(sva<10*sva[2]))} m4/m3={sva[3]/sva[2]:.3e} sv[:4]={np.round(sva[:4],4)} | PMNS_blk={pm_s(G_A):.1f} PMNS_svd={pm_svd:.1f}")

    print("-- Lag B (Left K_L=diag(I_3, k^-2 I_17), bare G10 -> v0) --")
    sv_nu = np.sqrt(np.linalg.eigvalsh(0.5*(Gn1 + Gn1.conj().T))); sv_Qmin = la.svdvals(Me[Q, :])[-1]
    for k in (1e2, 1e4, 1e6, 1e11):
        d20 = np.ones(20); d20[Q] = k; Me_k = np.diag(d20) @ Me; c_k = float(np.linalg.cond(Me_k))
        if c_k < 1e8:
            svb = la.svdvals(Me_k)[::-1]; m4_m3 = svb[3]/svb[2]; nnu = int(np.sum(svb < 10*svb[2])); Gn_b = gnu_exact(Me_k)
        else:
            m4_m3 = (k * sv_Qmin) / sv_nu[2]; nnu = 3 if m4_m3 > 10 else -1; Gn_b = Gn1
        c2_b, pm_b, _, _ = score_0p(Uc0, Dc0, Lc0, Gn_b, tgt16)
        print(f"  k={k:g}: cond(Dk*Me)={c_k:.2e} Nnu={nnu} m4/m3={m4_m3:.3e} | PMNS={pm_b:.4f} chi2_0p={c2_b:.4f}")

    print("-- Lag C (40x40 Type-I seesaw at k=1e4, 1e8) --")
    X0 = la.solve(Me, E_A)
    M_nu = M_AA - Me[np.ix_(A, Q)] @ la.solve(Me[np.ix_(Q, Q)], Me[np.ix_(Q, A)])
    print(f"  M_nu M_nu^H PMNS={pm_s(M_nu @ M_nu.conj().T):.4f} | sv(B0)[0,-1]=({la.svdvals(B0)[-1]:.2e},{la.svdvals(B0)[0]:.2e}) sv(Mss)[0,-1]=({la.svdvals(Mss)[-1]:.2e},{la.svdvals(Mss)[0]:.2e})")
    for k4 in (1e4, 1e8):
        Dk = np.diag([1.0 if i in A else k4 for i in range(20)]); Dki = np.diag([1.0 if i in A else 1.0/k4 for i in range(20)])
        for tag, M40, Xc in [
            (f"C1 sym k={k4:g}", np.block([[np.zeros((20,20)), Dk@B0], [B0.conj().T@Dk, Mss]]), Dki @ X0),
            (f"C2 asym k={k4:g}", np.block([[np.zeros((20,20)), Dk@B0], [B0.conj().T, Mss]]),    X0),
        ]:
            sv40 = la.svdvals(M40)[::-1]
            Gn_c = la.inv(0.5*(Xc.conj().T @ Xc + (Xc.conj().T @ Xc).conj().T))
            print(f"  {tag:<17s}: cond={sv40[-1]/sv40[0]:.2e} N_heavy={int(np.sum(sv40>0.1*k4))} Nnu={int(np.sum(sv40<10*sv40[2]))} m4/m3={sv40[3]/sv40[2]:.2e} sv[:6]={np.round(sv40[:6],3)} | PMNS_blk={pm_s(Gn_c):.4f}")

    print("-- Lag D (S_20 scaling diag(1,1,1, 1000..1000) & diag(1,1,1, 1..1000)) --")
    for rname, rvec in [("const1000", np.array([1.0]*3 + [1000.0]*17)), ("ramp_1..1000", np.array([1.0]*3 + list(np.linspace(1.0, 1000.0, 17))))]:
        R = np.diag(rvec)
        for vname, B0p, Mssp in [("(B0 R, R Mss R)", B0@R, R@Mss@R), ("(B0, R Mss R)", B0, R@Mss@R), ("(B0 R, Mss)", B0@R, Mss)]:
            Mep = -B0p @ la.inv(Mssp) @ B0p.conj().T; svp = la.svdvals(Mep)[::-1]; cd = float(svp[-1]/svp[0])
            pm_d = pm_s(gnu_exact(Mep)) if cd < 1e8 else float('nan')
            print(f"  {rname:12s} {vname:15s}: cond={cd:.2e} Nnu={int(np.sum(svp<10*svp[2]))} m4/m3={svp[3]/svp[2]:.2e} sv[:5]={np.round(svp[:5],3)} PMNS={pm_d:.2f}")

    print("\n=== TEST 2: ALGEBRAIC PROOF OF M_eff^dag = -M_eff ===")
    H_nu = (B_RAW['38'] + c25 * B_RAW['25']).conj()
    for nm, M in [("B_RAW['38']", B_RAW['38']), ("B_RAW['25']", B_RAW['25']), ("H_nu", H_nu)]:
        n = la.norm(M, 'fro')
        print(f"  {nm:<10s}: ||M-M^T||/||M||={la.norm(M-M.T,'fro')/n:.2e} ||M-M^H||/||M||={la.norm(M-M.conj().T,'fro')/n:.2e}")
    print(f"  M_ss      : ||M+M^H||/||M||={la.norm(Mss+Mss.conj().T,'fro')/la.norm(Mss,'fro'):.2e} ||M-M^T||/||M||={la.norm(Mss-Mss.T,'fro')/la.norm(Mss,'fro'):.2e}")
    print(f"  B_0       : ||B0[L0,:]-conj(B0[LB0,:])||/||B0||={la.norm(B0[:10,:]-np.conj(B0[10:,:]),'fro')/la.norm(B0,'fro'):.2e}")
    print(f"  M_eff     : ||Me+Me^H||/||Me||={la.norm(Me+Me.conj().T,'fro')/la.norm(Me,'fro'):.2e}")

    print("\n=== TEST 3: MODE-8 TADPOLE & c25 SWEEP ===")
    print("  G10 ev10:", np.array2string(ev10, precision=4, suppress_small=False))
    Y_raw, Y_s3 = {'u': [], 'd': [], 'ell': []}, {'u': [], 'd': [], 'ell': []}
    for k in range(10):
        (ru, rd, rl), (su, sd, sl) = stage3_mats(ts, U10[:, k], U10[:, k], U10[:, k], delta, B, c25, g16)
        Y_raw['u'].append(ru); Y_raw['d'].append(rd); Y_raw['ell'].append(rl)
        Y_s3['u'].append(su);  Y_s3['d'].append(sd);  Y_s3['ell'].append(sl)
    for lvl, Yd in [("RAW", Y_raw), ("STAGE-3", Y_s3)]:
        print(f" -- {lvl} Sigma_f[j,k] & dv_f[k] = -Sigma_f[k,0]/(lam_k-lam_0) --")
        for f, nc in (('u', 3.0), ('d', 3.0), ('ell', 1.0)):
            Sig = np.array([[nc*np.trace(Yd[f][j].conj().T @ Yd[f][k]) for k in range(10)] for j in range(10)])
            dv = np.array([-Sig[k, 0] / (ev10[k] - ev10[0]) for k in range(1, 10)])
            w = np.abs(dv)**2 / np.sum(np.abs(dv)**2); km = int(np.argmax(w)) + 1
            print(f"  {f:<3s}: max k={km} wt={w[km-1]:.4f} | |Sig[1,0]|={abs(Sig[1,0]):.3e} |Sig[8,0]|={abs(Sig[8,0]):.3e} | dv_k8={dv[7]:+.3e} (|dv8|={abs(dv[7]):.2e}, wt8={w[7]:.4f}) | -1/M1={-1.0/M1:+.6f}")

    print(" -- c_25 sweep [0.40 .. 0.70]: lam_0(G10) vs 1/M_1(c_25) --")
    for c25_t in np.linspace(0.40, 0.70, 7):
        Bt = LAM38_P6 / c25_t; M2t = Bt**nl.LAM38; M1t = (PHI_GOLD**2)*(M2t**2)
        B0t, Msst = B0s['38'] + c25_t*B0s['25'], Msss['38'] + c25_t*Msss['25']
        Met = -B0t @ la.inv(Msst) @ B0t.conj().T; Ut, svt, _ = la.svd(Met)
        G20it = (Ut*(1.0/np.maximum(svt,1e-120)**2))@Ut.conj().T
        G10t = la.pinvh(0.5*(G20it[:10,:10] + G20it[:10,:10].conj().T))
        lam0t = float(np.linalg.eigvalsh(0.5*(G10t + G10t.conj().T))[0])
        print(f"  c25={c25_t:.3f}: lam0={lam0t:.6f}  1/M1={1.0/M1t:.6f}  diff={lam0t - 1.0/M1t:+.6f}  ratio={lam0t*M1t:.4f}")
    print(f"\nElapsed: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
