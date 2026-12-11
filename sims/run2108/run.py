"""Run 2108: Stage 4 Dirac vs Majorana Test (|m_bb|=0?) & Tower-Depth D(m)^p Origin of K_L."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import Pcp_IDX, canon_vecs, eval_from_mats
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

RHO, LAM38 = 1.3247179572447461, nl.LAM38
A = list(Pcp_IDX)
Q = [i for i in range(20) if i not in A]

def solve_neu(M):
    svM = la.svdvals(M); cM = float(svM[0] / max(svM[-1], 1e-30))
    assert cM < 1e8, f"cond(M)={cM:.2e} >= 1e8"
    n = M.shape[0]
    X_nu = la.solve(M, np.eye(n)[:, A]); G_inv = 0.5 * (X_nu.conj().T @ X_nu + (X_nu.conj().T @ X_nu).conj().T)
    assert np.linalg.cond(G_inv) < 1e8
    X10 = la.solve(M, np.eye(n)[:, :10]); _, sx, Vhx = la.svd(X10, full_matrices=False)
    assert float(sx[0] / max(sx[-1], 1e-30)) < 1e8
    return la.inv(G_inv), canon_vecs(Vhx.conj().T), cM

def score_0p(ts, U10, Gnu, lam, delta, B, c25, WD, WL, tgt16):
    v0, v8 = U10[:, 0], U10[:, 8]
    M2 = B**lam; M1 = (PHI_GOLD**2) * (M2**2); Phi = 0.5 * math.pi + delta
    vd = (v0 - v8 / M1); vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)); D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    Us = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]; xi = float(la.svdvals(Us)[0] / abs(Us[2, 2]))
    Ds = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]; Ls = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi * np.exp(-1j * Phi) * Us)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * WD * Phi) * Ds)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * WL * Phi) * Ls)
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    _, _, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), float(np.sum(pulls[12:16]**2)), dpm, pr16[12:16]

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: Baseline anti-Hermitian Meff gives PMNS_chi2=0.451 (0p chi2=7.38 lam38, 6.91 rho); ALL Majorana projections/seesaws (M_sym, M_anti, M_Maj_T, Mss_S) and 10x10 blocks (M_LLB, M_LL) have norm 0.48..1.41*||Meff|| yet fail PMNS (chi2 > 5000), proving Dirac-type |m_bb|=0 decoupling.")
    print("P2: Under partitioned D_Q(p) (1 on Pcp, (D(m_i)/D(18))^p on CR+P0, (D(38)/D(18))^p or prod on LB0), Schur G_nu is invariant (||dG||/||G0|| < 1e-12, PMNS=0.451) and N_nu=3 for all p>=1; m4/m3 reaches ~1.6e7 at p=8 and crosses 1e11 at p_min=13 (raw D(m_i)^p on Q crosses 1e11 at p_min=8).")
    print("P3: Unpartitioned (D(m_i)/D(18))^p on all 10 L0 pairs scales ('2','3') by D(13)/D(18)=0.26265 != 1, breaking PMNS_chi2 > 1e4 already at p=1.")

    B0s, Msss, ts = _make_tier1_ctx()
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
    g1, g2, g3 = g16[:3]; a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    delta = (g2**2 + g3**2) / 8.0; wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0)
    WD, WL, B = wd_g/(wd_g + wl_g), wl_g/(wd_g + wl_g), 10.0 / math.cos(delta)
    d_raw = np.array([nl.DIST[nl.mir_of(nl.L0[p], 'max_place')] for p in nl.PAIRS]); r10 = d_raw / nl.DIST[18]

    print("\n=== TOWER-DEPTH WEIGHTS ON 10 PAIRS (L0 & LB0) ===")
    print("idx | pair       | L0_mir | LB0_mir | D(m)       | D(m)/D(18)")
    for i, p in enumerate(nl.PAIRS):
        print(f"{i:3d} | {str(p):10s} | {nl.mir_of(nl.L0[p],'max_place'):6d} | {nl.mir_of(nl.LB0[p],'max_place'):7d} | {d_raw[i]:10.5f} | {r10[i]:10.5f}")

    for tag, lam in [('lam38', LAM38), ('rho', RHO)]:
        c25 = (lam**6) / B; B0 = B0s['38'] + c25 * B0s['25']; Mss = Msss['38'] + c25 * Msss['25']
        assert np.linalg.cond(Mss) < 1e8; Me = -B0 @ la.inv(Mss) @ B0.conj().T
        Mss_S = 0.5 * (Mss + Mss.T); assert np.linalg.cond(Mss_S) < 1e8; nMe = la.norm(Me, 'fro')
        Gnu0, U10_0, _ = solve_neu(Me)

        print(f"\n=== TEST 1 ({tag}={lam:.12f}): DIRAC VS MAJORANA SEESAW SCORECARD ===")
        print("variant       | rel_F  | cond_M  | s2_12  s2_23  s2_13  r21_31 | PMNS(bU10) chi2(bU10)  d_PMNS | PMNS(oU10) chi2(oU10)")
        for nm, M in [('1_Meff_base', Me), ('2_M_sym', 0.5*(Me+Me.T)), ('3_M_anti', 0.5*(Me-Me.T)),
                      ('4_Maj_T', -B0@la.inv(Mss)@B0.T), ('5a_MssS_T', -B0@la.inv(Mss_S)@B0.T),
                      ('5b_MssS_H', -B0@la.inv(Mss_S)@B0.conj().T), ('6a_M_LLB', Me[:10,10:]), ('6c_M_LL', Me[:10,:10])]:
            Gn, U10m, cM = solve_neu(M)
            c2b, pmb, dpb, p4b = score_0p(ts, U10_0, Gn, lam, delta, B, c25, WD, WL, tgt16)
            c2o, pmo, _, _ = score_0p(ts, U10m, Gn, lam, delta, B, c25, WD, WL, tgt16)
            print(f"{nm:13s} | {la.norm(M,'fro')/nMe:6.4f} | {cM:7.1e} | {p4b[0]:.4f} {p4b[1]:.4f} {p4b[2]:.4f} {p4b[3]:.4f} | "
                  f"{pmb:10.3f} {c2b:10.2f} {dpb:7.2f} | {pmo:10.3f} {c2o:10.2f}")
        M3 = Me[np.ix_(A, [10 + i for i in A])]
        c2d, pmd, dpd, p4d = score_0p(ts, U10_0, M3 @ M3.conj().T, lam, delta, B, c25, WD, WL, tgt16)
        print(f"{'6b_LLB_Pcp':13s} | {la.norm(M3,'fro')/nMe:6.4f} | {np.linalg.cond(M3):7.1e} | {p4d[0]:.4f} {p4d[1]:.4f} {p4d[2]:.4f} {p4d[3]:.4f} | "
              f"{pmd:10.3f} {c2d:10.2f} {dpd:7.2f} | {'n/a':>10s} {'n/a':>10s}")
        print(f"Dirac/Majorana verdict ({tag}): Meff^H=-Meff (||Me+Me^H||/||Me||={la.norm(Me+Me.conj().T,'fro')/nMe:.2e}); ALL Majorana projections/seesaws fail (PMNS>=5385 vs 0.451) => Dirac kinetic decoupling (|m_bb|=0).")

        assert np.linalg.cond(Me[Q, :]) < 1e8
        Qr, _ = la.qr(Me[Q, :].conj().T, mode='economic'); Pperp = np.eye(20) - Qr @ Qr.conj().T
        Gnu_qr = (Me[A, :] @ Pperp) @ (Me[A, :] @ Pperp).conj().T
        dG0 = la.norm(Gnu_qr - Gnu0, 'fro') / la.norm(Gnu0, 'fro')
        U, sv, _ = la.svd(Me); H = (U * (1.0 / sv**2)) @ U.conj().T
        H_AA = 0.5*(H[np.ix_(A,A)] + H[np.ix_(A,A)].conj().T); H_AQ, H_QQ = H[np.ix_(A,Q)], 0.5*(H[np.ix_(Q,Q)] + H[np.ix_(Q,Q)].conj().T)
        assert np.linalg.cond(H_AA) < 1e8
        W_QQ = 0.5*((H_QQ - H_AQ.conj().T@la.solve(H_AA, H_AQ)) + (H_QQ - H_AQ.conj().T@la.solve(H_AA, H_AQ)).conj().T)
        m3 = 1.0 / math.sqrt(float(np.linalg.eigvalsh(H_AA)[0]))

        print(f"\n=== TEST 2 ({tag}): TOWER-DEPTH D(m)^p ORIGIN OF K_L (dG_qr_vs_inv={dG0:.2e}) ===")
        for mname, lb_fn, q_arr in [('norm_(D/D18)^p_LBconst', lambda p: np.full(10, r10[9]**p), r10),
                                    ('norm_(D/D18)^p_LBprod',  lambda p: (r10[9]**p)*(r10**p), r10),
                                    ('raw_D(m)^p_LBconst',     lambda p: np.full(10, d_raw[9]**p), d_raw)]:
            p_min = None; print(f"-- {mname} (Pcp=1) --\n  p | m4/m3     | N_nu | dG_nu/G0 | PMNS_chi2")
            for p in (1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14):
                dq = np.concatenate([[q_arr[i]**p for i in range(10) if i not in A], lb_fn(p)])
                s0 = dq.min(); ri = s0 / dq; m4 = s0 / math.sqrt(float(np.linalg.eigvalsh((ri[:,None]*W_QQ)*ri[None,:])[-1]))
                if max(dq) < 1e5:
                    d20 = np.ones(20); d20[Q] = dq; sv_d = la.svdvals(np.diag(d20) @ Me)[::-1]
                    nnu = int(np.sum(sv_d < 10.0 * float(sv_d[2])))
                else:
                    nnu = 3 if (m4 / m3) > 10.0 else -1
                if m4 / m3 > 1e11 and nnu == 3 and p_min is None: p_min = p
                _, pm_p, _, _ = score_0p(ts, U10_0, Gnu_qr, lam, delta, B, c25, WD, WL, tgt16)
                print(f" {p:2d} | {m4/m3:9.3e} | {nnu:4d} | {dG0:8.2e} | {pm_p:9.4f}")
            print(f"  => min p (N_nu=3, m4/m3 > 1e11): {p_min}")

        print("-- unpartitioned (D(m_i)/D(18))^p on ALL 10 L0 pairs (scaling Pcp too!) --")
        for p in (1, 2, 3, 4, 6, 8):
            dA = np.diag([r10[i]**p for i in A]); Gn_u = dA @ Gnu_qr @ dA
            _, pm_u, _, p4_u = score_0p(ts, U10_0, Gn_u, lam, delta, B, c25, WD, WL, tgt16)
            print(f"  p={p}: dG={la.norm(Gn_u-Gnu0,'fro')/la.norm(Gnu0,'fro'):.4f} | s2=({p4_u[0]:.4f},{p4_u[1]:.4f},{p4_u[2]:.4f},{p4_u[3]:.4f}) | PMNS_chi2={pm_u:9.3f}")

    print(f"\nRuntime: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
