"""Run 2098: Gap A (Stage 4: N_nu=3 kinetic/Schur decoupling & Mode 8 c_d=-1/M1 origin)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
from scipy.optimize import minimize_scalar
import sims.neu_lib as nl
from sims.run2054.run import P0, Pcp_IDX, CROSS, canon_vecs, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

P0_IDX = nl.PIDX[P0]; CR_IDX = [nl.PIDX[p] for p in CROSS]
A = list(Pcp_IDX); Q7 = CR_IDX + [P0_IDX]; Q10 = list(range(10, 20)); Q = [i for i in range(20) if i not in A]

def perm_mat(pw):
    Wp = np.linalg.matrix_power(np.array(nl.d8['W'], float), pw)
    P = np.zeros((10, 10), float)
    for i, r in enumerate(nl.L0_L):
        P[nl.PIDX[nl.P_L0[tuple(int(round(x)) for x in (Wp @ np.array(r, float)))]], i] = 1.0
    return P

def stage3_mats(ts, v_u, v_d, v_l, delta, B, c25, g16):
    a1, a2, a3 = [g**2 / (4*math.pi) for g in g16[:3]]
    wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0); wd, wl = wd_g/(wd_g+wl_g), wl_g/(wd_g+wl_g)
    Phi = 0.5*math.pi + delta; M2 = B**nl.LAM38; M1 = (PHI_GOLD**2)*(M2**2)
    U5, D5, L5 = np.tensordot(np.conj(v_u), ts['TU'], (0, 0)), np.tensordot(v_d, ts['TD'], (0, 0)), np.tensordot(v_l, ts['TL'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.pinv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    xiu = float(la.svdvals(U_sch)[0] / max(1e-30, abs(U_sch[2, 2])))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:, None]*s10[None, :]) * (U5[:3, :3] - xiu * np.exp(-1j*Phi) * U_sch)
    Dc = (s10[:, None]*sdc[None, :]) * (D5[:3, :3] - np.exp(1j*wd*Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j*wl*Phi) * L_sch)
    return (U5[:3, :3], D5[:3, :3], L5[:3, :3]), (Uc, Dc, Lc)

def score_0p(Uc, Dc, Lc, G_nu, tgt16):
    evn, Unu = np.linalg.eigh(0.5*(G_nu + G_nu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), float(np.sum(pulls[12:16]**2)), m17, pr16[12:16]

def gnu_exact(Me_k):
    X = la.solve(Me_k, np.eye(20)[:, A])
    return la.inv(0.5*(X.conj().T @ X + (X.conj().T @ X).conj().T))

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: M_eff is non-Hermitian, non-symmetric, non-normal; cond(M_QQ)<1e5, cond(G_QQ)>1e8 (squaring).")
    print("P2: Under D_k M_eff, G_nu & PMNS=0.4508 are invariant; mirror-only preserves v0 & chi2=7.3759;")
    print("    full 17-state D_k gives N_nu=3 gap ~k, concentrates v0(k7) onto Pcp and breaks 0p chi2.")
    print("P3: Linear Schur M_nu @ M_nu^H != G_nu (non-normal M_eff), giving worse PMNS > 0.4508; M_AA worse still.")
    print("P4: Mode 8 has distinct CR/P0 & Yukawa overlap; c=-1/M1 improves chi2 over 0 and +1/M1.")
    B0s, Msss, ts = _make_tier1_ctx(('38', '25'))
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
    delta = (g16[1]**2 + g16[2]**2) / 8.0; B = 10.0 / math.cos(delta); c25 = LAM38_P6 / B
    M2 = B**nl.LAM38; M1 = (PHI_GOLD**2)*(M2**2)
    B0, Mss = B0s['38'] + c25*B0s['25'], Msss['38'] + c25*Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T; G20 = Me @ Me.conj().T

    print("\n=== 1. SYMMETRY AUDIT OF M_eff ===")
    nM, nG = la.norm(Me, 'fro'), la.norm(G20, 'fro')
    print(f"  ||M-M^H||/||M||={la.norm(Me-Me.conj().T,'fro')/nM:.6f}  ||M+M^H||/||M||={la.norm(Me+Me.conj().T,'fro')/nM:.2e}  "
          f"||M-M^T||/||M||={la.norm(Me-Me.T,'fro')/nM:.6f}  ||[M,M^H]||/||G||={la.norm(Me@Me.conj().T - Me.conj().T@Me,'fro')/nG:.2e}")
    print(f"  cond(Mss)={np.linalg.cond(Mss):.2e}  cond(Me)={np.linalg.cond(Me):.2e}  "
          f"cond(M_QQ)={np.linalg.cond(Me[np.ix_(Q,Q)]):.2e}  cond(G_QQ)={np.linalg.cond(G20[np.ix_(Q,Q)]):.2e} [>=1e8!]")

    U, sv, _ = la.svd(Me); G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5*(G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10 = np.linalg.eigh(0.5*(G10 + G10.conj().T)); U10 = canon_vecs(U10)
    v0, v8 = U10[:, 0], U10[:, 8]; vd0 = (v0 - (1.0/M1)*v8); vd0 /= la.norm(vd0)
    _, (Uc0, Dc0, Lc0) = stage3_mats(ts, v0, vd0, v0, delta, B, c25, g16)
    Gn1 = gnu_exact(Me); c2_ref, pm_ref, m17_ref, _ = score_0p(Uc0, Dc0, Lc0, Gn1, tgt16)
    print(f"  Baseline 0p: B={B:.6f} c25={c25:.6f} M1={M1:.4f} | chi2={c2_ref:.4f} max17={m17_ref:.4f} PMNS={pm_ref:.4f}")

    print("\n=== 2. DIRAC LEFT RESCALING D_k @ M_eff ===")
    for cname, pairs in [("Case1(Mirror)", [(1,1),(1,10),(1,1e3),(1,1e6)]), ("Case2(Full17)", [(1,1),(2,2),(10,10),(100,100),(1e4,1e4),(1e6,1e6)])]:
        print(f" -- {cname} --")
        for k7, k10 in pairs:
            d20 = np.ones(20); d20[Q7] = k7; d20[Q10] = k10; Dk = np.diag(d20)
            Me_k = Dk @ Me; sva = la.svdvals(Me_k)[::-1]; Gk = Dk @ G20 @ Dk
            cQ = float(np.linalg.cond(Gk[np.ix_(Q, Q)]))
            Gk_sch = Gk[np.ix_(A, A)] - Gk[np.ix_(A, Q)] @ la.solve(Gk[np.ix_(Q, Q)], Gk[np.ix_(Q, A)]) if cQ < 1e16 else None
            Gk_ex = gnu_exact(Me_k); d_sch = la.norm(Gk_sch - Gn1, 'fro')/la.norm(Gn1, 'fro') if Gk_sch is not None else float('nan')
            d_ex = la.norm(Gk_ex - Gn1, 'fro')/la.norm(Gn1, 'fro'); _, pm_ex, _, _ = score_0p(Uc0, Dc0, Lc0, Gk_ex, tgt16)
            Dk7 = np.diag(d20[:10]); _, Uk = np.linalg.eigh(0.5*(Dk7@G10@Dk7 + (Dk7@G10@Dk7).conj().T)); Uk = canon_vecs(Uk)
            v0k, v8k = Uk[:, 0], Uk[:, 8]; vdk = v0k - (1.0/M1)*v8k; vdk /= la.norm(vdk)
            _, (Uck, Dck, Lck) = stage3_mats(ts, v0k, vdk, v0k, delta, B, c25, g16)
            print(f"  k=({k7:g},{k10:g}) Nnu={int(np.sum(sva<10*sva[2]))} m4/m3={sva[3]/sva[2]:.3e} cGQQ={cQ:.1e} | "
                  f"dG_sch={d_sch:.2e} dG_ex={d_ex:.2e} PMNS={pm_ex:.4f} | Pcp(v0k)={np.sum(np.abs(v0k[A])**2):.4f} chi2(v0k)={score_0p(Uck,Dck,Lck,Gk_ex,tgt16)[0]:.2f}")

    print("\n=== 3. MAJORANA SYMMETRIC RESCALING D_k @ M_eff @ D_k & LINEAR SCHUR M_nu ===")
    M_AA, M_AQ, M_QQ, M_QA = Me[np.ix_(A, A)], Me[np.ix_(A, Q)], Me[np.ix_(Q, Q)], Me[np.ix_(Q, A)]
    M_nu = M_AA - M_AQ @ la.solve(M_QQ, M_QA)
    for tag, G_m in [("Baseline G_nu", Gn1), ("Linear Schur M_nu M_nu^H", M_nu @ M_nu.conj().T), ("M_AA M_AA^H (no Schur)", M_AA @ M_AA.conj().T)]:
        _, pm, _, p4 = score_0p(Uc0, Dc0, Lc0, G_m, tgt16)
        print(f"  {tag:<26s} | PMNS={pm:9.4f} | (s12^2,s23^2,s13^2,r21)=({p4[0]:.4f},{p4[1]:.4f},{p4[2]:.5f},{p4[3]:.5f})")
    for k in (100.0, 1e4):
        d20 = np.ones(20); d20[Q] = k; sva = la.svdvals(np.diag(d20) @ Me @ np.diag(d20))[::-1]
        print(f"  D_{k:g} M_eff D_{k:g} | Nnu={int(np.sum(sva<10*sva[2]))} m4/m3={sva[3]/sva[2]:.3e} | sv[:4]={np.round(sva[:4], 4)}")

    print("\n=== 4. G10 MODES k=0..9 ANATOMY, c_d ORIGIN & YUKAWA OVERLAPS ===")
    PW10, PW6 = perm_mat(10), perm_mat(6)
    (rU0, rD0, rL0), _ = stage3_mats(ts, v0, v0, v0, delta, B, c25, g16)
    _, (sU0, sD0, sL0) = stage3_mats(ts, v0, vd0, v0, delta, B, c25, g16)
    for k in range(10):
        vk = U10[:, k]; p = np.abs(vk)**2
        w10, w6 = float(abs(np.vdot(vk, PW10 @ vk))), float(abs(np.vdot(vk, PW6 @ vk)))
        def c2_at(c):
            vd = v0 + c*vk; vd /= la.norm(vd); _, (Uc, Dc, Lc) = stage3_mats(ts, v0, vd, v0, delta, B, c25, g16)
            return score_0p(Uc, Dc, Lc, Gn1, tgt16)[0]
        grid = np.linspace(-0.1, 0.1, 41); cg = float(grid[int(np.argmin([c2_at(c) for c in grid]))])
        res = minimize_scalar(c2_at, bounds=(max(-0.1, cg-0.01), min(0.1, cg+0.01)), method='bounded')
        (rUk, rDk, rLk), (sUk, sDk, sLk) = stage3_mats(ts, vk, vk, vk, delta, B, c25, g16)
        ov_r = [abs(np.trace(a.conj().T @ b)) for a, b in ((rU0,rUk),(rD0,rDk),(rL0,rLk))]
        ov_s = [abs(np.trace(a.conj().T @ b)) for a, b in ((sU0,sUk),(sD0,sDk),(sL0,sLk))]
        n_s = [la.norm(m, 'fro') for m in (sUk, sDk, sLk)]
        print(f"  k={k} lam={ev10[k]:9.3g} w=({np.sum(p[A]):.3f},{np.sum(p[CR_IDX]):.3f},{p[P0_IDX]:.3f}) W10/6=({w10:.2f},{w6:.2f}) | "
              f"c2(-/+)={c2_at(-1/M1):5.2f}/{c2_at(1/M1):5.2f} c*={res.x:+.6f}({res.fun:5.2f}) | "
              f"Tr_raw=({ov_r[0]:.3f},{ov_r[1]:.3f},{ov_r[2]:.3f}) Tr_s3=({ov_s[0]:.2e},{ov_s[1]:.2e},{ov_s[2]:.2e}) ||s3||=({n_s[0]:.2e},{n_s[1]:.2e},{n_s[2]:.2e})")
    print(" -- Stage-4-native c_d candidates on Mode 8 --")
    for nm, cd in [("-1/M1 (ref)", -1/M1), ("-lam0", -ev10[0]), ("-lam0/lam1", -ev10[0]/ev10[1]),
                   ("-sqrt(lam0/lam8)", -math.sqrt(ev10[0]/ev10[8])), ("-1/sqrt(lam8*lam9)", -1/math.sqrt(ev10[8]*ev10[9])),
                   ("-1/lam8", -1/ev10[8]), ("-sqrt(lam0/lam9)", -math.sqrt(ev10[0]/ev10[9]))]:
        vd = v0 + cd*v8; vd /= la.norm(vd); _, (Uc, Dc, Lc) = stage3_mats(ts, v0, vd, v0, delta, B, c25, g16)
        c2, _, m17, _ = score_0p(Uc, Dc, Lc, Gn1, tgt16)
        print(f"  {nm:<20s}: cd={cd:+.7f} -> chi2={c2:8.4f}, max17={m17:.4f}x")
    print(f"\nElapsed: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()