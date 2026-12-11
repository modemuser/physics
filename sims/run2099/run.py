"""Run 2099: Stage 3 Action/Spectral Anatomy of 10(i - tan delta), s10/sdc, Casimirs, tan(beta)=pi."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, P10_ORD, Pc, Pcp, B_RAW, ORB_U_SYM,
    neu_solve_from_basis, eval_from_mats, score17,
)
from sims.run2057.run import MT_POLE, NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary, compute_e8_phase_ratio, evaluate_0p

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (Run 2099) ===")
    print("P1: Phi0=pi/2 sets quadrature alignment between M3 & M_sch; +3.97 deg delta tunes light ratios/CKM; Phi=0,pi break d_ckm/hierarchies.")
    print("P2: C2(d^c)/C2(L) > 1.50 > w_d/w_l (1.389), so replacing 3:2-weighted w_d:w_l by pure C2(d^c):C2(L) worsens 0p chi2.")
    print("P3: max_place groups ('1','2')&('1','3') at mir=18 vs ('2','3') at mir=13; root_storey/ORB_U/W-planes/H38[r,r] separate Gen1 from Gen2,3.")
    print("P4: Raw sv3(U3)/sv3(D3) is O(1); s10,sdc bring sv3(Uc)/sv3(Dc) to ~(y_t/y_b)/pi ~ 24; sc*pi is a clean O(1) normalization.\n")

    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
    g1, g2, g3, _, yt16 = g16
    a1, a2, a3 = g1**2 / (4*math.pi), g2**2 / (4*math.pi), g3**2 / (4*math.pi)
    delta = (g2**2 + g3**2) / 8.0
    chi2_0, m17_0, _, pr_0, _, dck_0, info = evaluate_0p(delta, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
    B, c25, Phi, M2, M1, xi_u, wd, wl = (info[k] for k in ('B', 'c25', 'Phi', 'M2', 'M1', 'xi_u', 'wd', 'wl'))
    Uc, Dc, Lc, Unu, _ = info['mats']
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, _, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)

    # 1. Raw E8 Direct-vs-Schur Phase & Magnitude Alignment
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    U3, U_sch = U5[:3, :3], U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D3, D_sch = D5[:3, :3], D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L3, L_sch = L5[:3, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    print(f"=== 1. RAW E8 DIRECT vs SCHUR ALIGNMENT (0p chi2={chi2_0:.4f}, max17={m17_0:.4f}x) ===")
    for nm, M3, Msch in [('U', U3, U_sch), ('D', D3, D_sch), ('L', L3, L_sch)]:
        tr_ph = np.angle(np.trace(M3.conj().T @ Msch)) / math.pi
        sv3_m, sv3_s = la.svdvals(M3), la.svdvals(Msch)
        print(f"Sector {nm}: ||M3||F={la.norm(M3):.5f}, ||Msch||F={la.norm(Msch):.5f}, argTr(M3^H Msch)/pi={tr_ph:+.5f}")
        print(f"  sv(M3)  = {np.round(sv3_m, 6).tolist()}")
        print(f"  sv(Msch)= {np.round(sv3_s, 6).tolist()}")
        dom = [(i, j, abs(M3[i, j]), abs(Msch[i, j]), np.angle(M3[i, j] / Msch[i, j]) / math.pi)
               for i in range(3) for j in range(3) if max(abs(M3[i, j]), abs(Msch[i, j])) > 1e-4]
        for i, j, a3m, asm, ph in sorted(dom, key=lambda x: -max(x[2], x[3]))[:6]:
            print(f"  ({i},{j}): |M3|={a3m:.5f}, |Msch|={asm:.5f}, arg(M3/Msch)/pi={ph:+.5f}")

    s10 = np.array([1.0/M1, 1.0/M2, 1.0])
    sdc = np.array([c25, 1.0/B, B])
    idx_show = [0, 1, 2, 3, 4, 5, 8, 11]
    print("\nPhi Sweep (B, c25, M1, M2, xi_u, wd, wl locked):")
    print(f"  {'Phi_tag':12s} {'c/u':>7s} {'t/c':>7s} {'s/d':>7s} {'b/s':>7s} {'mu/e':>7s} {'tau/mu':>7s} {'Vus':>7s} {'J_CKM':>9s} {'d_ckm':>7s} {'chi2':>8s}")
    for tag, ph in [('0', 0.0), ('pi/2', math.pi/2), ('pi/2+delta', Phi), ('pi', math.pi)]:
        U_p = (s10[:, None]*s10[None, :])*(U3 - xi_u*np.exp(-1j*ph)*U_sch)
        D_p = (s10[:, None]*sdc[None, :])*(D3 - np.exp(1j*wd*ph)*D_sch)
        L_p = s10[:, None]*(L3 - np.exp(1j*wl*ph)*L_sch)
        _, f16, pr, dck, _ = eval_from_mats(U_p, D_p, L_p, Unu, r21, tgt16, math.pi)
        dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
        pl = np.append(np.log(np.maximum(pr/tgt16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
        vals = [pr[i] for i in idx_show]
        print(f"  {tag:12s} {vals[0]:7.2f} {vals[1]:7.2f} {vals[2]:7.3f} {vals[3]:7.2f} {vals[4]:7.2f} {vals[5]:7.3f} {vals[6]:7.4f} {vals[7]:9.2e} {dck:7.2f} {np.sum(pl**2):8.2f}")

    # 2. Exact 10^16 GeV Gauge Couplings & SU(5) Casimir Audit
    print("\n=== 2. 10^16 GeV GAUGE COUPLINGS & SU(5) CASIMIR AUDIT ===")
    for nm, g, a in [('1', g1, a1), ('2', g2, a2), ('3', g3, a3)]:
        print(f"  g{nm}={g:.7f}, a{nm}={a:.7f}, 1/a{nm}={1/a:.4f}, g{nm}^2/(16pi^2)={g**2/(16*math.pi**2):.7f}")
    print(f"  g2^2/4={g2**2/4:.7f}, g3^2/4={g3**2/4:.7f}, delta=(g2^2+g3^2)/8={delta:.7f} rad ({math.degrees(delta):.4f} deg)")
    wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0)
    c2_Q = (4/3)*a3 + (3/4)*a2 + (1/60)*a1
    c2_uc, c2_dc = (4/3)*a3 + (4/15)*a1, (4/3)*a3 + (1/15)*a1
    c2_L, c2_ec = (3/4)*a2 + (3/20)*a1, (3/5)*a1
    gam_D, gam_E = 8*a3 + (9/4)*a2 + (1/4)*a1, (9/4)*a2 + (9/4)*a1
    print(f"  3:2 weighted wd/wl   = {wd_g/wl_g:.6f}  (wd={wd_g/(wd_g+wl_g):.6f}, wl={wl_g/(wd_g+wl_g):.6f})")
    print(f"  C2(d^c)/C2(L)        = {c2_dc/c2_L:.6f}  (C2_dc={c2_dc:.6f}, C2_L={c2_L:.6f})")
    print(f"  (C2Q+C2dc)/(C2L+C2ec)= {(c2_Q+c2_dc)/(c2_L+c2_ec):.6f},  gam_D/gam_E(1L) = {gam_D/gam_E:.6f},  C2_10/C2_5b = {((3/5)*c2_Q+(2/5)*c2_uc)/((3/5)*c2_dc+(2/5)*c2_L):.6f}")
    # Score exact C2(d^c):C2(L) inside 0p
    wd_c, wl_c = c2_dc/(c2_dc+c2_L), c2_L/(c2_dc+c2_L)
    Dc_c = (s10[:, None]*sdc[None, :])*(D3 - np.exp(1j*wd_c*Phi)*D_sch)
    Lc_c = s10[:, None]*(L3 - np.exp(1j*wl_c*Phi)*L_sch)
    _, f16c, prc, dckc, _ = eval_from_mats(Uc, Dc_c, Lc_c, Unu, r21, tgt16, math.pi)
    m17c, _ = score17(f16c, dckc, NUFIT24['d_ckm'])
    dtc = math.log(dckc/NUFIT24['d_ckm']) if dckc > 5.0 else -5.0 - (5.0 - dckc)/50.0
    plc = np.append(np.log(np.maximum(prc/tgt16, 1e-12))/SIGMA17_PDG[:16], dtc/SIGMA17_PDG[16])
    print(f"  0p w/ C2(dc):C2(L)   : chi2={np.sum(plc**2):.4f}, max17={m17c:.4f}x (vs locked Gauge-1.389 chi2={chi2_0:.4f}, max17={m17_0:.4f}x)")

    # 3. Generation-by-Generation E8..E38 Spectral Anatomy
    print("\n=== 3. GENERATION-BY-GENERATION E8..E38 SPECTRAL ANATOMY ===")
    W, C8 = np.array(nl.d8['W'], float), np.array(nl.d8['C8'], float)
    C8inv = la.inv(C8)
    evW, VW = la.eig(W); Vinv = la.inv(VW)
    angs = np.round(np.abs(np.angle(evW)) / math.pi, 6)
    uangs = np.unique(angs)
    P_W = {a: sum(np.outer(VW[:, k], Vinv[k, :]) for k in np.where(angs == a)[0]).real for a in uangs}
    print(f"  W eigenplane |angle|/pi: {[round(float(a), 5) for a in uangs]}")
    reps = [
        ('QUc0', nl.get_pl(nl.d8['QUc'][0], Pc), Pc),
        ('UCc0', nl.get_pl(nl.d8['UCc'][0], Pc), Pc),
        ('QDc0', nl.get_pl(nl.d8['QDc'][0], Pc), Pc),
        ('EC',   nl.get_pl(nl.d8['EC'], Pc),     Pc),
        ('DCc0', nl.get_pl(nl.d8['DCc'][0], Pcp), Pcp),
        ('LM',   nl.get_pl(nl.d8['LM'], Pcp),     Pcp),
    ]
    for rep_nm, roots, labs in reps:
        print(f"  [{rep_nm}]")
        for g_i, (r, lb) in enumerate(zip(roots, labs)):
            idx = nl.INDEX[r]
            mm, ms = nl.mir_of(r, 'max_place'), nl.mir_of(r, 'root_storey')
            rv = np.array(r, float)
            wfracs = [float(rv @ C8 @ P_W[a] @ rv) / 2.0 for a in uangs]
            hdiag = [float(B_RAW[k][idx, idx].real) for k in ('38', '25', '18')]
            nrm_inv = float(rv @ C8inv @ rv)
            wf_str = ','.join(f"{w:.3f}" for w in wfracs)
            print(f"    g{g_i+1} {str(lb):10s}: mir(mx,st)=({mm:2d},{ms:2d}) DIST={nl.DIST[mm]:8.2f} u=({nl.ORB_U[idx]:+.4f},{ORB_U_SYM[idx]:+.4f}) "
                  f"Hdiag=({hdiag[0]:+.4f},{hdiag[1]:+.4f},{hdiag[2]:+.4f}) rC8i={nrm_inv:.1f} W=[{wf_str}]")
    print(f"  ln(s10): {[round(math.log(x), 4) for x in s10]}  (s10={np.round(s10, 6).tolist()})")
    print(f"  ln(sdc): {[round(math.log(x), 4) for x in sdc]}  (sdc={np.round(sdc, 6).tolist()})")

    # 4. Step-by-Step y_t/y_b, y_tau/y_b, and tan(beta)=pi Decomposition
    print("\n=== 4. STEP-BY-STEP y_t/y_b, y_tau/y_b & tan(beta)=pi DECOMPOSITION ===")
    U_sub = U3 - xi_u * np.exp(-1j * Phi) * U_sch
    D_sub = D3 - np.exp(1j * wd * Phi) * D_sch
    L_sub = L3 - np.exp(1j * wl * Phi) * L_sch
    sv3 = lambda M: float(la.svdvals(M)[0])
    stages = [
        ('(a0) Raw M3',       sv3(U3),    sv3(D3),    sv3(L3)),
        ('(a1) Raw M_sch',    sv3(U_sch), sv3(D_sch), sv3(L_sch)),
        ('(b)  Schur sub',    sv3(U_sub), sv3(D_sub), sv3(L_sub)),
        ('(c)  w/ s10,sdc',   sv3(Uc),    sv3(Dc),    sv3(Lc)),
        ('(d)  w/ tanb=pi',   math.pi*sv3(Uc), sv3(Dc), sv3(Lc)),
    ]
    for st, su, sd, sl in stages:
        print(f"  {st:18s}: sv3(U,D,L)=({su:9.5f}, {sd:9.5f}, {sl:9.5f})  U/D={su/sd:8.4f}  L/D={sl/sd:7.4f}")
    yb16 = yt16 * tgt16[6]
    ytau16 = yb16 * tgt16[7]
    sc = yt16 / (math.pi * sv3(Uc))
    print(f"  SM @ 10^16 GeV    : (y_t,y_b,y_tau)=({yt16:9.6f}, {yb16:9.6f}, {ytau16:9.6f})  y_t/y_b={1/tgt16[6]:8.4f}  y_tau/y_b={tgt16[7]:7.4f}")
    print(f"  Overall norm      : sc = y_t/(pi*sv3(Uc)) = {sc:.6f},  sc*pi = {sc*math.pi:.6f},  1/sc = {1/sc:.4f}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
