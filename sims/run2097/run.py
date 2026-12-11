"""Run 2097: Stage-4 Chiral L0 vs LB0 Split (N_nu=3) & Stage-3 Salem/Place Scaling."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, Pcp_IDX, B_RAW, canon_vecs, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

P0_IDX = nl.PIDX[('4', 'X')]
CR_IDX = [i for i in range(10) if i not in Pcp_IDX and i != P0_IDX]
LAM38 = nl._salem(38)

def schur_from_svd(U, sv, rows):
    Ur, sr, _ = la.svd(U[rows, :] / sv[None, :], full_matrices=False)
    return 1.0 / sr, Ur

def solve_M(M, is_10=False):
    U, sv, _ = la.svd(M)
    cond = float(sv[0] / max(sv[-1], 1e-300))
    if not np.isfinite(cond) or cond >= 1e8: return None, cond
    svs = sv[::-1]; n_nu = int(np.sum(svs < 10.0 * svs[2]))
    m10, U10 = (svs, U[:, ::-1]) if is_10 else schur_from_svd(U, sv, list(range(10)))
    U10 = canon_vecs(U10); mp, Unu = schur_from_svd(U, sv, Pcp_IDX); evn = mp**2
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return dict(U10=U10, Unu=Unu, r21=r21, evn=evn, m10=m10, svs=svs, cond=cond, n_nu=n_nu, gap=(float(m10[3]/m10[2]), float(m10[9]/m10[0]))), cond

def eval_0p_rn(rn, delta, g16, tgt16):
    a1, a2, a3 = [g**2/(4*math.pi) for g in g16[:3]]
    wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0)
    wd, wl = wd_g/(wd_g+wl_g), wl_g/(wd_g+wl_g)
    B = 10.0 / math.cos(delta); phi_pi = 0.5 + delta / math.pi; c25 = LAM38_P6 / B
    U10, Unu, r21 = rn['U10'], rn['Unu'], rn['r21']
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = float(la.svdvals(U_sch)[0] / max(1e-30, abs(U_sch[2, 2])))
    M2 = B ** LAM38; M1 = (PHI_GOLD**2) * (M2**2)
    vd = v0 + (-1.0/M1)*v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu*np.exp(-1j*phi_pi*math.pi)*U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*wd*phi_pi*math.pi)*D_sch)
    Lc = s10[:,None] * (L5[:3,:3] - np.exp(1j*wl*phi_pi*math.pi)*L_sch)
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    wp = int(np.argmax(np.abs(pulls)))
    return dict(chi2=float(np.sum(pulls**2)), max17=m17, pmns=float(np.sum(pulls[12:16]**2)), worst=f"{NAMES17[wp]}({pulls[wp]:+.2f}s)")

def report(tag, rn, delta, g16, tgt16, vref, cMss, cMe=None):
    if rn is None:
        ce = f"{cMe:.2e}" if cMe is not None else "n/a"
        print(f"  {tag:<36s} | REJECTED cond >= 1e8 (cMss={cMss:.2e}, cMe={ce})"); return
    ev = eval_0p_rn(rn, delta, g16, tgt16); v0 = rn['U10'][:, 0]
    wp, wc, w0 = float(np.sum(np.abs(v0[Pcp_IDX])**2)), float(np.sum(np.abs(v0[CR_IDX])**2)), float(np.sum(np.abs(v0[P0_IDX])**2))
    ov = float(abs(np.vdot(v0, vref))); g43, g10 = rn['gap']
    print(f"  {tag:<36s} | cMss={cMss:.2e} cMe={rn['cond']:.2e} Nnu={rn['n_nu']:<2d} gap=({g43:.1f}x,{g10:.1f}x) "
          f"v0=({wp:.3f},{wc:.3f},{w0:.3f}|ov={ov:.3f}) | PMNS={ev['pmns']:.3f} chi2={ev['chi2']:.4f} m17={ev['max17']:.4f} {ev['worst']}")

def build_custom(c25, p_B=0.5, p_M=0.5, sBL=None, sBS=None, sMS=None):
    Hm = (B_RAW['38'] + c25 * B_RAW['25']).conj()
    B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        w = (nl.DIST[nl.mir_of(a, 'max_place')]**p_B) * (nl.DIST[nl.mir_of(b, 'max_place')]**p_B)
        if sBL is not None: w *= sBL[i]
        if sBS is not None: w *= sBS[j]
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
    for i, j, a, b, s in nl.NEU_M:
        w = (nl.DIST[nl.mir_of(a, 'max_place')]**p_M) * (nl.DIST[nl.mir_of(b, 'max_place')]**p_M)
        if sMS is not None: w *= sMS[i] * sMS[j]
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
    return B0, Mss

def main():
    global ts; t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25'))
    tgt16, g16 = get_sm_3L_Mt(1e16, True)
    delta = math.pi * (g16[1]**2/(4*math.pi) + g16[2]**2/(4*math.pi)) / 2.0
    B = 10.0 / math.cos(delta); c25 = LAM38_P6 / B
    B0 = B0s['38'] + c25 * B0s['25']; Mss = Msss['38'] + c25 * Msss['25']
    cMss = float(np.linalg.cond(Mss)); assert cMss < 1e8
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    rn_ref, _ = solve_M(Me); vref = rn_ref['U10'][:, 0]
    print(f"=== BENCHMARK run2093 0p: delta={delta:.6f}, B={B:.5f}, c25={c25:.6f} ===")
    report("Baseline 20x20", rn_ref, delta, g16, tgt16, vref, cMss)
    print(f"  sv[:8]/sv[2] (Baseline): {np.round(rn_ref['svs'][:8]/rn_ref['svs'][2], 2)}")
    print("\n=== TEST 1: ANATOMY OF M_eff (10x10 BLOCKS) ===")
    for nm, blk in (('M_LL', Me[:10,:10]), ('M_LLB', Me[:10,10:]), ('M_LBL', Me[10:,:10]), ('M_LBLB', Me[10:,10:])):
        svb = np.sort(la.svdvals(blk))
        print(f"  {nm:<6s}: ||.||_F={la.norm(blk,'fro'):.4f}, cond={svb[-1]/svb[0]:.2f}, sv={np.round(svb, 4)}")
    print("\n=== TEST 1a: PURE CHIRAL 10x10 M_LL = -B_L0 Mss^-1 B_L0^H ===")
    M_LL = -B0[:10, :] @ la.inv(Mss) @ B0[:10, :].conj().T
    rn_ll, _ = solve_M(M_LL, is_10=True)
    report("1a. Chiral 10x10 (G10 Schur)", rn_ll, delta, g16, tgt16, vref, cMss)
    print(f"  sv[:8]/sv[2] (M_LL): {np.round(rn_ll['svs'][:8]/rn_ll['svs'][2], 2)}")
    U3d, _ = la.qr(rn_ll['U10'][Pcp_IDX, :3], mode='economic')
    r21_d = float((rn_ll['m10'][1]**2 - rn_ll['m10'][0]**2) / (rn_ll['m10'][2]**2 - rn_ll['m10'][0]**2))
    ev_d = eval_0p_rn({**rn_ll, 'Unu': U3d, 'r21': r21_d}, delta, g16, tgt16)
    U3s, svs_s, _ = la.svd(M_LL[np.ix_(Pcp_IDX, Pcp_IDX)]); svs_s = svs_s[::-1]
    ev_s = eval_0p_rn({**rn_ll, 'Unu': U3s[:, ::-1], 'r21': float((svs_s[1]**2-svs_s[0]**2)/(svs_s[2]**2-svs_s[0]**2))}, delta, g16, tgt16)
    print(f"  1a Direct M_LL light-3 QR : PMNS={ev_d['pmns']:.3f}, chi2={ev_d['chi2']:.4f}, m17={ev_d['max17']:.4f} {ev_d['worst']}")
    print(f"  1a Direct M_LL[Pcp,Pcp]   : PMNS={ev_s['pmns']:.3f}, chi2={ev_s['chi2']:.4f}, m17={ev_s['max17']:.4f} {ev_s['worst']}")
    print("\n=== TEST 1b: ASYMMETRIC MIRROR B_LB0 -> eps*B_LB0 & MIRROR-ONLY MAJORANA ===")
    for eps in (0.0, 0.1, 0.5, 1.0, 2.0, 10.0):
        B_ep = B0.copy(); B_ep[10:, :] *= eps
        rn_ep, c_ep = solve_M(-B_ep @ la.inv(Mss) @ B_ep.conj().T)
        report(f"1b-eps={eps:g}", rn_ep, delta, g16, tgt16, vref, cMss, c_ep)
    n_me = float(la.svdvals(Me)[0])
    P_lb = {'I10': np.eye(10), 'Pcp': np.diag([1. if i in Pcp_IDX else 0. for i in range(10)]),
            'CR+P0': np.diag([0. if i in Pcp_IDX else 1. for i in range(10)]), 'P0': np.diag([1. if i == P0_IDX else 0. for i in range(10)])}
    for knm, K10 in P_lb.items():
        for fac in (10.0, 100.0, 1e4):
            rn_l, c_l = solve_M(Me + (fac * n_me) * la.block_diag(np.zeros((10,10)), K10))
            report(f"1b-Lam({knm}) x{fac:g}", rn_l, delta, g16, tgt16, vref, cMss, c_l)
    print("\n=== TEST 2a: SALEM EXPONENT D^p ON B0 AND Mss (cond < 1e8) ===")
    exps = (0.0, 0.25, 0.5, 1.0, 1.5, 2.0)
    for pB in exps:
        for pM in exps:
            if pB == 0.5 and pM == 0.5: continue
            B_p, M_p = build_custom(c25, p_B=pB, p_M=pM); c_m = float(np.linalg.cond(M_p))
            if c_m >= 1e8: report(f"2a (pB={pB:g}, pM={pM:g})", None, delta, g16, tgt16, vref, c_m); continue
            rn_p, c_e = solve_M(-B_p @ la.inv(M_p) @ B_p.conj().T)
            report(f"2a (pB={pB:g}, pM={pM:g})", rn_p, delta, g16, tgt16, vref, c_m, c_e)
    print("\n=== TEST 2b: STAGE-3 PLACE WEIGHTS s5=(1/M1,1/M2,1,1,1) IN B0 AND Mss ===")
    M2 = B ** LAM38; M1 = (PHI_GOLD**2) * (M2**2); wp5 = {'1': 1.0/M1, '2': 1.0/M2, '3': 1.0, '4': 1.0, 'X': 1.0}
    mk_sw = lambda roots, mode: np.array([wp5[p1]*wp5[p2] if mode=='prod' else math.sqrt(wp5[p1]*wp5[p2]) for p1, p2 in (nl.d8['places'][r] for r in roots)], float)
    for p0 in (0.5, 0.0):
        for mode in ('prod', 'sqrt'):
            sL = mk_sw(nl.L0_L + nl.LB0_L, mode); sS = mk_sw(nl.S20_L, mode)
            for tag, kw in ((f"2b-p{p0:g}-{mode} S20 in Mss", dict(sMS=sS)), (f"2b-p{p0:g}-{mode} S20 in B0", dict(sBS=sS)),
                            (f"2b-p{p0:g}-{mode} L0 in B0", dict(sBL=sL)), (f"2b-p{p0:g}-{mode} ALL", dict(sBL=sL, sBS=sS, sMS=sS))):
                B_s, M_s = build_custom(c25, p0, p0, **kw); c_m = float(np.linalg.cond(M_s))
                if c_m >= 1e8: report(tag, None, delta, g16, tgt16, vref, c_m); continue
                rn_s, c_e = solve_M(-B_s @ la.inv(M_s) @ B_s.conj().T)
                report(tag, rn_s, delta, g16, tgt16, vref, c_m, c_e)
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
