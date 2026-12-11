"""Run 2103: Track 3B-1 Gap B Deep Dive (SU(5)/E8 trace origin of 3:2, 3/5, tan(beta)=pi, 10(i - tan delta))."""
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
from physics import e8
from sims.run2054.run import (
    P10_ORD, Pc, P0, B_RAW, H_UP_ALL, H_DN_ALL, mod_wt,
    neu_solve_from_basis, eval_from_mats,
)
from sims.run2057.run import MT_POLE, NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary, compute_e8_phase_ratio, evaluate_0p


def mk_var(Hm, rows, cols, Hs, v10, use_sw=True, mod='N_sym', use_signs=True, cal=None, ru=None, is_lep=False):
    """Parameterised variant of run2054.mk_m to factorize Stage-1/Stage-3 multipliers."""
    M = np.zeros((len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        rs = nl.eps(nl.W_TICK, ru[i]) if (use_signs and ru is not None) else 1
        ia = nl.INDEX[a]
        for j, b in enumerate(cols):
            ib = nl.INDEX[b]
            if nl.INNER[ia, ib] != -1:
                continue
            h = e8.neg(nl.add(a, b))
            if h not in Hs:
                continue
            cs = nl.eps(nl.W_ROOT, cal[j]) if (use_signs and cal is not None) else 1
            vh = np.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
            sw = nl.SQRT[nl.mir_of(b, 'max_place')] if use_sw else 1.0
            mw = 1.0 if mod == 'none' else mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
            M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
    return M


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (Run 2103) ===")
    print("P1: F(10) = 3*F(5bar) identically for any (a1,a2,a3); pure 3*a3/(2*a2)=1.5196 worsens 0p chi2 > 15 (vs 7.38).")
    print("P2: Raw E8 incidence (f0) gives U3/D3 ~ O(1-2); H_u/H_d, sqrt(D), and N_sym supply the 46.09x factor; sc ~ 0.60 = 3/5.")
    print("P3: At 10^16 GeV, 1/a2~45.6, 1/a3~45.0 sit near dim(SO(10))=45 (~1.3% off for 1/a2), not an exact integer match.\n")

    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
    g1, g2, g3, _, yt16 = g16
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    delta = (g2**2 + g3**2) / 8.0
    chi2_0, _, _, _, _, _, info = evaluate_0p(delta, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
    B, c25, Phi, M2, M1 = (info[k] for k in ('B', 'c25', 'Phi', 'M2', 'M1'))
    Uc, Dc, Lc, Unu, _ = info['mats']

    # --- TEST 1: 3:2 Multiplet-Traced Force Sum & SU(5) 3/5 ---
    print("=== TEST 1: MULTIPLET-TRACED FORCE SUM F(R) & SU(5) 3/5 ===")
    print(f"SM @ 10^16 GeV: a1={a1:.8f}, a2={a2:.8f}, a3={a3:.8f}")
    F_dc = 3 * (a3 + a1 * (3 / 5) * (1 / 3)**2)
    F_L  = 2 * (a2 + a1 * (3 / 5) * (-1 / 2)**2)
    F_Q  = 6 * (a3 + a2 + a1 * (3 / 5) * (1 / 6)**2)
    F_uc = 3 * (a3 + a1 * (3 / 5) * (-2 / 3)**2)
    F_ec = 1 * (0.0 + a1 * (3 / 5) * (1.0)**2)
    F_5b, F_10 = F_dc + F_L, F_Q + F_uc + F_ec
    print(f"  F(d^c) = {F_dc:.8f}  [3*a3 + (1/5)*a1  = {3*a3 + a1/5:.8f}]")
    print(f"  F(L)   = {F_L:.8f}  [2*a2 + (3/10)*a1 = {2*a2 + 0.3*a1:.8f}]")
    print(f"  F(Q)   = {F_Q:.8f}  [6*a3 + 6*a2 + (1/10)*a1 = {6*a3 + 6*a2 + 0.1*a1:.8f}]")
    print(f"  F(u^c) = {F_uc:.8f}  [3*a3 + (4/5)*a1  = {3*a3 + 0.8*a1:.8f}]")
    print(f"  F(e^c) = {F_ec:.8f}  [(3/5)*a1         = {0.6*a1:.8f}]")
    print(f"  F(5b)  = {F_5b:.8f}  [3*a3 + 2*a2 + (1/2)*a1]")
    print(f"  F(10)  = {F_10:.8f}  [9*a3 + 6*a2 + (3/2)*a1]")
    print(f"  F(10)/F(5b) = {F_10/F_5b:.12f} | F(d^c)/F(L) = {F_dc/F_L:.6f} | F(d^c):F(L):F(10) = {F_dc/F_5b:.6f} : {F_L/F_5b:.6f} : {F_10/F_5b:.6f}")
    wd_na, wl_na = (3 * a3) / (3 * a3 + 2 * a2), (2 * a2) / (3 * a3 + 2 * a2)
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = rn[0][:, 0], rn[0][:, 8]
    vd = (v0 - v8 / M1); vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    s10, sdc = np.array([1 / M1, 1 / M2, 1.0]), np.array([c25, 1 / B, B])
    D_na = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd_na * Phi) * D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3])
    L_na = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl_na * Phi) * L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3])
    _, _, pr_n, dck_n, _ = eval_from_mats(Uc, D_na, L_na, Unu, rn[2], tgt16, math.pi)
    dt_n = math.log(dck_n / NUFIT24['d_ckm']) if dck_n > 5 else -5.0 - (5.0 - dck_n) / 50.0
    chi2_na = float(np.sum(np.append(np.log(np.maximum(pr_n / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt_n / SIGMA17_PDG[16])**2))
    print(f"  Pure non-Abelian 3*a3/(2*a2)={3*a3/(2*a2):.6f} (wd={wd_na:.6f}, wl={wl_na:.6f}) -> chi2={chi2_na:.4f} (vs 0p chi2={chi2_0:.4f})")

    # --- TEST 2: Factorizing Raw U3/D3 = 46.09, tan(beta)=pi, sc=3/5 ---
    print("\n=== TEST 2: FACTORIZING U3/D3 = 46.0945, L3/D3 = 1.4208, sc vs 3/5 ===")
    P5 = Pc + list(P0)
    qu5, uc5 = nl.get_pl(nl.d8['QUc'][0], P5), nl.get_pl(nl.d8['UCc'][0], P5)
    qd5, dc10 = nl.get_pl(nl.d8['QDc'][0], P5), nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5, lm10 = nl.get_pl(nl.d8['EC'], P5), nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    Hu, Hd, Hl = (B_RAW['25'] - B_RAW['18'] / 3.0).conj(), (B_RAW['38'] + 0.125 * B_RAW['25']).conj(), B_RAW['25'].conj()
    H1, v_unif = np.ones((240, 240), np.complex128), np.ones(10, np.complex128) / math.sqrt(10.0)
    sv3 = lambda M: float(la.svdvals(M[:3, :3])[0])
    steps = [
        ('(f0) E8 incidence (unif,noH)', H1, H1, H1, v_unif, v_unif, False, 'none', False),
        ('(f0b) + rs,cs signs only',     H1, H1, H1, v_unif, v_unif, False, 'none', True),
        ('(f1) + H_u,H_d,H_l (no sign)', Hu, Hd, Hl, v_unif, v_unif, False, 'none', False),
        ('(f1b)+ H_u,H_d,H_l (+rs,cs)',  Hu, Hd, Hl, v_unif, v_unif, False, 'none', True),
        ('(f2) + seesaw v0,vd',          Hu, Hd, Hl, v0,     vd,     False, 'none', True),
        ('(f3) + sqrt(D(b))',            Hu, Hd, Hl, v0,     vd,     True,  'none', True),
        ('(f4) + N_sym modem (full M3)', Hu, Hd, Hl, v0,     vd,     True,  'N_sym', True),
    ]
    prev_ud = prev_ld = None
    for tag, hu, hd, hl, vu, vdv, usw, md, usg in steps:
        u = sv3(mk_var(hu, qu5, uc5, H_UP_ALL, vu, usw, md, usg))
        d = sv3(mk_var(hd, qd5, dc10, H_DN_ALL, vdv, usw, md, usg, None, qu5))
        l = sv3(mk_var(hl, ec5, lm10, H_DN_ALL, vu, usw, md, usg, cal10, None, True))
        ud, ld = u / d, l / d
        f_ud = f"{ud/prev_ud:6.3f}x" if prev_ud else "   --- "
        f_ld = f"{ld/prev_ld:6.3f}x" if prev_ld else "   --- "
        print(f"  {tag:30s}: sv3=({u:7.4f},{d:7.4f},{l:7.4f}) U/D={ud:8.4f} ({f_ud}) L/D={ld:7.4f} ({f_ld})")
        prev_ud, prev_ld = ud, ld

    print("  Norm/Trace/Spectrum of B_RAW & Sector H_k:")
    for nm, H in [('H38', B_RAW['38']), ('H25', B_RAW['25']), ('H18', B_RAW['18']), ('Hu', Hu), ('Hd', Hd), ('Hl', Hl)]:
        ev = la.svdvals(H)
        print(f"    {nm:4s}: ||H||_F={la.norm(H):8.4f}, ||H||_2={ev[0]:8.4f}, tr={np.trace(H).real:+9.4f}, sv_top3={np.round(ev[:3], 4).tolist()}")
    sc = yt16 / (math.pi * float(la.svdvals(Uc)[0]))
    print(f"  sc = yt16/(pi*sv3(Uc)) = {sc:.6f}  (vs 3/5 = 0.600000, diff = {(sc-0.6)/0.6:+.4%}; sc*pi = {sc*math.pi:.6f})")

    # --- TEST 3: Geometry of 10(i - tan delta) and 10^16 GeV Couplings ---
    print("\n=== TEST 3: GEOMETRY OF 10(i - tan delta) & 10^16 GeV COUPLINGS ===")
    z = 10.0 * (1j - math.tan(delta))
    print(f"  delta = {delta:.8f} rad ({math.degrees(delta):.5f} deg), 10*delta = {10*delta:.6f}, 10*sin(delta) = {10*math.sin(delta):.6f}")
    print(f"  z = 10(i - tan delta): Re(z) = {z.real:.6f}, Im(z) = {z.imag:.6f}, |z| = {abs(z):.6f} (= B), arg(z) = {math.degrees(np.angle(z)):.5f} deg")
    print(f"  |Re(z)| = 10*tan(delta) = {-z.real:.6f} vs (5/4)*(g2^2+g3^2) = 10*delta = {1.25*(g2**2+g3**2):.6f} (diff {(-z.real - 10*delta):.6f})")
    _, g_23, _, _ = load_sm_1e16_boundary(10**16.4121, 0.1180, MT_POLE)
    a1_23, a2_23, a3_23 = g_23[0]**2 / (4 * math.pi), g_23[1]**2 / (4 * math.pi), g_23[2]**2 / (4 * math.pi)
    print(f"  At 10^16.0000 GeV: 1/a1={1/a1:.5f}, 1/a2={1/a2:.5f}, 1/a3={1/a3:.5f}")
    print(f"  At 10^16.4121 GeV: 1/a1={1/a1_23:.5f}, 1/a2={1/a2_23:.5f}, 1/a3={1/a3_23:.5f}")
    for val_nm, val in [('1/a2(1e16)', 1 / a2), ('1/a3(1e16)', 1 / a3), ('1/a23(1e16.41)', 1 / a2_23)]:
        cands = [('30(h_E8)', 30.0), ('42', 42.0), ('45(dimSO10)', 45.0), ('45.6', 45.6), ('46', 46.0), ('48', 48.0)]
        best = min(cands, key=lambda c: abs(c[1] - val))
        print(f"    {val_nm:16s} = {val:.5f} | closest {best[0]}={best[1]} (diff={val-best[1]:+.5f}, {(val-best[1])/best[1]:+.3%})")
    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()
