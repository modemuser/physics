"""Run 2096: Stage-4 Mercator Clock Modem (N_sym), Self-Consistent v_0, and Mode-8 Anatomy."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, P0, Pcp_IDX, CROSS, B_RAW, ORB_U_SYM, canon_vecs,
    eval_from_mats, score17, _run_sm_rge,
)
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx

PHI_GOLD = (1.0 + math.sqrt(5.0)) / 2.0
LAM38 = nl.LAM38; LAM38_P6 = LAM38 ** 6
CR_IDX = [nl.PIDX[pr] for pr in CROSS]; P0_IDX = nl.PIDX[P0]; PM_IDX = [12, 13, 14, 15]
_, _, TS = _make_tier1_ctx(('38', '25'))

def mw_sym(ia, ib, ori):
    if ori == 0: return 1.0
    iL, iR = (ia, ib) if ori > 0 else (ib, ia)
    u = (ORB_U_SYM[iL] - ORB_U_SYM[iR]) / (1.0 - ORB_U_SYM[iL] * ORB_U_SYM[iR])
    return float((1.0 - u) / (1.0 + u))

def solve_stage4(c25, w10=None, ori_B0=0, ori_Mss=0):
    Hm = (B_RAW['38'] + c25 * B_RAW['25']).conj()
    w_vec = np.ones(10, np.complex128) if w10 is None else np.asarray(w10, np.complex128)
    B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        wt = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')] * mw_sym(nl.INDEX[a], nl.INDEX[b], ori_B0)
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * (np.conj(w_vec[pi]) if ilb else w_vec[pi]) * Hm[nl.INDEX[a], nl.INDEX[b]] * wt
    for i, j, a, b, s in nl.NEU_M:
        wt = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')] * mw_sym(nl.INDEX[a], nl.INDEX[b], ori_Mss)
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * wt
    cMss = float(np.linalg.cond(Mss))
    if cMss >= 1e8: return dict(ok=False, cond_mss=cMss, msg=f"COND_FAIL(Mss={cMss:.2e})")
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me); cMe = float(sv[0] / max(sv[-1], 1e-300))
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10_sub = 0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T)
    Gnu_sub = 0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T)
    cG10, cGnu = float(np.linalg.cond(G10_sub)), float(np.linalg.cond(Gnu_sub))
    flags = [k for k, v in (('G10>=1e8', cG10), ('Gnu>=1e8', cGnu), ('Me>=1e8', cMe)) if v >= 1e8]
    if cG10 >= 1e12 or cGnu >= 1e8:
        return dict(ok=False, cond_mss=cMss, cond_me=cMe, cond_g10=cG10, cond_gnu=cGnu, sv=sv, msg=f"COND_FAIL(cMe={cMe:.1e},cG10={cG10:.1e},cGnu={cGnu:.1e})")
    G10 = la.pinvh(G10_sub); ev10, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T)); U10 = canon_vecs(U10)
    Gnu = la.inv(Gnu_sub); evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return dict(ok=True, cond_mss=cMss, cond_g10=cG10, cond_gnu=cGnu, cond_me=cMe, sv=sv, flag=','.join(flags),
                ev10=ev10, U10=U10, Unu=Unu, r21=r21, evn=evn,
                m43=math.sqrt(ev10[3]/ev10[2]), m101=math.sqrt(ev10[9]/ev10[0]))

def wts(v):
    p = np.abs(v)**2; return float(np.sum(p[Pcp_IDX])), float(np.sum(p[CR_IDX])), float(p[P0_IDX])

def eval_0p(s4, cd_on, g_tup, tgt, mMt, mt_ref, delta, B, c25, do_rge=True):
    g1, g2, g3, lam, yt = g_tup
    a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0); wd, wl = wd_g/(wd_g+wl_g), wl_g/(wd_g+wl_g)
    phi = 0.5*math.pi + delta; M2 = B ** LAM38; M1 = (PHI_GOLD**2)*(M2**2)
    U10, Unu, r21, evn = s4['U10'], s4['Unu'], s4['r21'], s4['evn']
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = (v0 + (-1.0/M1)*v8) if cd_on else v0.copy(); vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), TS['TU'], (0, 0))
    D5, L5 = np.tensordot(vd, TS['TD'], (0, 0)), np.tensordot(v0, TS['TL'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:]) * (U5[:3,:3] - xiu * np.exp(-1j*phi) * U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*wd*phi) * D_sch)
    Lc = s10[:,None] * (L5[:3,:3] - np.exp(1j*wl*phi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    chi2 = float(np.sum(pulls**2)); pmns = float(np.sum(pulls[PM_IDX]**2)); wp = int(np.argmax(np.abs(pulls)))
    mtp = vH = float('nan')
    if do_rge:
        kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn*(NUFIT24['dm2_31']/max(1e-30, evn[2]-evn[0]))))) @ Unu.conj().T
        sc = yt / (la.svd(Uc, compute_uv=False)[0] * math.pi)
        run_dn = lambda s: _run_sm_rge(g1, g2, g3, Uc*math.pi*s, Dc*s, (Lc*s).conj().T, kap, 1e16, MT_POLE, True, 90, lam)
        H = lambda Y: np.sqrt(np.maximum(np.linalg.eigvalsh(0.5*(Y@Y.conj().T + (Y@Y.conj().T).conj().T)), 0.0)) * VEW_VAL * 1e3
        _, _, _, _, _, Ye0, _, _ = run_dn(sc); vH = (math.sqrt(2.0)*VEW_VAL)*(mMt['tau']/H(Ye0)[2]); sc *= mMt['tau']/H(Ye0)[2]
        for _ in range(2): _, _, _, Yu, _, Ye, _, _ = run_dn(sc); sc *= mMt['tau']/H(Ye)[2]
        mtp = MT_POLE * ((H(Yu)[2]/1e3) / mt_ref)
    return dict(chi2=chi2, pmns=pmns, max17=m17, worst=f"{NAMES17[wp]}({pulls[wp]:+.2f}s)", mtp=mtp, vH=vH)

t0 = time.time()
tgt16, g16 = get_sm_3L_Mt(1e16, True); _, mMt16, _ = compute_msbar_at_MZ_Mt(); mt_ref16 = mMt16['t'] / 1e3
a2, a3 = g16[1]**2/(4*math.pi), g16[2]**2/(4*math.pi)
delta = math.pi * (a2 + a3) / 2.0; B = 10.0 / math.cos(delta); c25 = LAM38_P6 / B
M2 = B ** LAM38; M1 = (PHI_GOLD**2) * (M2**2)
print(f"Benchmark: delta={delta:.6f}, B={B:.5f}, c25={c25:.6f}, Phi={0.5*math.pi+delta:.6f}, M1={M1:.3f}, -1/M1={-1/M1:.6f}")

print("\n=== TEST 1: N_sym IN STAGE 4 (B0, Mss) ===")
t1_cfgs = [('0_base', 0, 0), ('a_B0_only', 1, 0), ('b_Mss_only', 0, 1), ('c_both', 1, 1), ('d_revB0', -1, 0), ('d_revBoth', -1, -1)]
s4_res = {}
for tag, oB, oM in t1_cfgs:
    s4 = solve_stage4(c25, None, oB, oM); s4_res[tag] = s4
    if not s4['ok']: print(f"  {tag:<11s} | {s4['msg']}"); continue
    pcp, cr, p0w = wts(s4['U10'][:, 0])
    r1 = eval_0p(s4, True, g16, tgt16, mMt16, mt_ref16, delta, B, c25, True)
    r0 = eval_0p(s4, False, g16, tgt16, mMt16, mt_ref16, delta, B, c25, True)
    print(f"  {tag:<11s} | cMss={s4['cond_mss']:.1e} cMe={s4['cond_me']:.1e} cG10={s4['cond_g10']:.1e} cGnu={s4['cond_gnu']:.1e} [{s4['flag']}] | m4/m3={s4['m43']:.3f} m10/m1={s4['m101']:.2f} | v0=({pcp:.4f},{cr:.4f},{p0w:.4f}) | PMNS={r1['pmns']:.3f}")
    print(f"    cd=-1/M1: chi2={r1['chi2']:.4f} max17={r1['max17']:.4f} worst={r1['worst']:<14s} Mt={r1['mtp']:.3f} vH={r1['vH']:.2f}")
    print(f"    cd=0    : chi2={r0['chi2']:.4f} max17={r0['max17']:.4f} worst={r0['worst']:<14s} Mt={r0['mtp']:.3f} vH={r0['vH']:.2f}")

print("\n=== TEST 2A: 1-STEP PHYSICAL DIRAC B0(v0) ===")
s4_base = s4_res['0_base']; v0_base = s4_base['U10'][:, 0]
for nsym_tag, oB, oM in [('no_Nsym', 0, 0), ('Nsym_both', 1, 1)]:
    v0_r = solve_stage4(c25, None, oB, oM)['U10'][:, 0]
    for wtag, wv in [('v0', v0_r), ('|v0|', np.abs(v0_r)), ('v0*', np.conj(v0_r))]:
        s4 = solve_stage4(c25, wv, oB, oM); sv = s4['sv']; n_sv = int(np.sum(sv > 1e-10*sv[0]))
        r1 = eval_0p(s4, True, g16, tgt16, mMt16, mt_ref16, delta, B, c25, False)
        r0 = eval_0p(s4, False, g16, tgt16, mMt16, mt_ref16, delta, B, c25, False)
        print(f"  {nsym_tag:<9s} w={wtag:<4s} | cMss={s4['cond_mss']:.1e} cG10={s4['cond_g10']:.1e} cGnu={s4['cond_gnu']:.1e} [{s4['flag']}] N_sv={n_sv} | m4/m3={s4['m43']:.3f} m10/m1={s4['m101']:.2e} | PMNS={r1['pmns']:.2f} | cd=-1/M1:{r1['chi2']:.2f} cd=0:{r0['chi2']:.2f}")

print("\n=== TEST 2B: ITERATED FIXED POINT w -> U10[:,0](w) ===")
for nsym_tag, oB, oM in [('no_Nsym', 0, 0), ('Nsym_both', 1, 1)]:
    for st_tag, w_init in [('ones', np.ones(10, np.complex128)/math.sqrt(10.0)), ('v0', v0_base.copy())]:
        for alpha in (0.5, 0.2):
            w = w_init.copy(); dw = 1e9; s4_last = None; it_1e8 = None; it_fail = None
            for it in range(1, 41):
                s4 = solve_stage4(c25, w, oB, oM)
                if not s4['ok']: it_fail = (it, s4['msg']); break
                if it_1e8 is None and (s4['cond_g10'] >= 1e8 or s4['cond_gnu'] >= 1e8): it_1e8 = (it, s4['cond_g10'], s4['cond_gnu'])
                s4_last = (it, w.copy(), s4, dw)
                wn = (1.0 - alpha) * w + alpha * s4['U10'][:, 0]; wn /= la.norm(wn)
                dw = float(la.norm(wn - w)); w = wn
                if dw < 1e-10: break
            it_l, wl, s4l, dwl = s4_last; pcp, cr, p0w = wts(wl)
            r1 = eval_0p(s4l, True, g16, tgt16, mMt16, mt_ref16, delta, B, c25, False)
            r0 = eval_0p(s4l, False, g16, tgt16, mMt16, mt_ref16, delta, B, c25, False)
            print(f"  {nsym_tag:<9s} init={st_tag:<4s} a={alpha} | last_ok_it={it_l:2d} dw={dwl:.2e} cMss={s4l['cond_mss']:.1e} cG10={s4l['cond_g10']:.1e} cGnu={s4l['cond_gnu']:.1e} | w=({pcp:.4f},{cr:.4f},{p0w:.4f}) | m4/m3={s4l['m43']:.3f} m10/m1={s4l['m101']:.2e} | PMNS={r1['pmns']:.2f} chi2(-1/M1)={r1['chi2']:.1f} chi2(0)={r0['chi2']:.1f} | 1e8@{it_1e8} | fail@{it_fail}")

print("\n=== TEST 3: ANATOMY OF G10 MODE 8 (c_d = -1/M_1) ===")
print("  G10 eigenvalues (base):", [float(f"{x:.6g}") for x in s4_base['ev10']])
v8_base = s4_base['U10'][:, 8]; print(f"  Mode 8 weights (Pcp, CR, P0): {wts(v8_base)}")
u0_1s = solve_stage4(c25, v0_base, 0, 0)['U10'][:, 0]
print("  |<U10_base[:,k] | u0_1step(v0)>|:", [round(float(abs(np.vdot(s4_base['U10'][:,k], u0_1s))), 5) for k in range(10)])
for tag, s4 in s4_res.items():
    r0 = eval_0p(s4, False, g16, tgt16, mMt16, mt_ref16, delta, B, c25, False)
    print(f"  {tag:<11s} | |<v8_base|v0>|={abs(np.vdot(v8_base, s4['U10'][:,0])):.5f} | cd=0 chi2={r0['chi2']:.4f}")
print(f"Elapsed: {time.time()-t0:.2f}s")
