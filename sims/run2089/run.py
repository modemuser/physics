"""Run 2089: SU(5)->3+2 & E8 1+1+2+4 Heavy-Exchange Phase Bridge at 10^16 GeV."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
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
from sims.run2054.run import NAMES17, P10_ORD, Pc, P0, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

LAM18 = nl.LAMS[18]
m1_of = lambda M2, mode: (PHI_GOLD ** 2) * (M2 ** 2) if mode == 'std' else M2 ** (1.0 + LAM18)
XIU_INTR = lambda U5, Us: float(la.svdvals(Us)[0] / abs(Us[2, 2]))

def eval_model(ts, B0s, Msss, tgt, M2, c25, xiu_fn, au_pi, ad_pi, al_pi, mode):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = xiu_fn(U5, U_sch) if callable(xiu_fn) else float(xiu_fn)
    M1 = m1_of(M2, mode); B = LAM38_P6 / c25
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float); sdc = np.array([c25, 1.0 / B, B], float)
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * L_sch)
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if m16 >= 1e8:
        return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, xiu

def fit_mod(fn, p0, lo, hi, max_nfev=350):
    opt = least_squares(lambda p: (lambda r: np.ones(17)*50.0 if r is None else r[2])(fn(p)),
                        p0, bounds=(lo, hi), ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=max_nfev)
    chi2, m17, pulls, xiu = fn(opt.x)
    wp = int(np.argmax(np.abs(pulls)))
    return opt.x, chi2, m17, f"{NAMES17[wp]}({pulls[wp]:+.2f}s)", xiu

def w_projections():
    d8 = nl.d8; W, C8 = np.array(d8['W'], float), np.array(d8['C8'], float)
    evW, VW = la.eig(W); Vinv = la.inv(VW)
    angs = np.round(np.abs(np.angle(evW)) / math.pi, 6)
    P_W = {a: sum(np.outer(VW[:, k], Vinv[k, :]) for k in np.where(angs == a)[0]).real for a in np.unique(angs)}
    sets = {'DC': nl.get_pl(d8['DCc'][0], P10_ORD), 'LM': nl.get_pl(d8['LM'], P10_ORD),
            'QD': nl.get_pl(d8['QDc'][0], Pc+list(P0)), 'EC': nl.get_pl(d8['EC'], Pc+list(P0))}
    print("=== E8 30-tick W-eigenplane projections (1+1+2+4) ===")
    c8_res, euc_res = {}, {}
    for nm, rs in sets.items():
        c8w = {a: sum(float(np.array(r) @ C8 @ P @ np.array(r)) for r in rs) for a, P in P_W.items()}
        euw = {a: sum(abs((Vinv @ np.array(r, float))[k])**2 for r in rs for k in np.where(angs == a)[0]) for a in np.unique(angs)}
        c8_res[nm], euc_res[nm] = c8w, euw
        print(f"  {nm} (N={len(rs):2d}) C8 : " + ", ".join(f"{a:.4f}pi:{v:6.3f}" for a, v in sorted(c8w.items())))
        print(f"  {nm} (N={len(rs):2d}) Euc: " + ", ".join(f"{a:.4f}pi:{v:6.3f}" for a, v in sorted(euw.items())))
    return c8_res, euc_res

def quat_diag(tag, ad_pi, al_pi, weights):
    ad, al = ad_pi * math.pi, al_pi * math.pi
    print(f"\n=== Quaternion Diagnostic [{tag}]: ad={ad_pi:+.5f}pi, al={al_pi:+.5f}pi ===")
    for nm, (r1, r2) in weights:
        q = np.array([r1 * math.cos(ad), r1 * math.sin(ad), r2 * math.cos(al), r2 * math.sin(al)])
        q /= la.norm(q)
        half_ang = math.acos(np.clip(q[0], -1.0, 1.0))
        u = q[1:] / la.norm(q[1:])
        print(f"  {nm:<22s}: q0={q[0]:+.5f}, half_ang={half_ang/math.pi:.5f}pi ({math.degrees(half_ang):.2f} deg), u_hat=({u[0]:+.5f}, {u[1]:+.5f}, {u[2]:+.5f})")

def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt, (g1, g2, g3, lamH, yt) = get_sm_3L_Mt(1e16, True)
    a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    print(f"1e16 GeV SM (3L+Mt): a1^-1={1/a1:.4f}, a2^-1={1/a2:.4f}, a3^-1={1/a3:.4f} | a1={a1:.6f}, a2={a2:.6f}, a3={a3:.6f}")

    c8_res, euc_res = w_projections()
    p3 = [k for k in c8_res['DC'] if abs(k - 2/3) < 1e-4][0]
    p2 = [k for k in c8_res['LM'] if abs(k - 1.0) < 1e-4][0]

    # Exact non-fished candidates (wd_raw, wl_raw)
    cands = [
        ("1_SU5_3+2",           3.0,                          2.0),
        ("2a_Casimir_dc_L",     (4/3)*a3 + (1/15)*a1,         (3/4)*a2 + (3/20)*a1),
        ("2b_Yuk1L_Yd_Ye",      8*a3 + (9/4)*a2 + (1/4)*a1,   (9/4)*a2 + (9/4)*a1),
        ("2b_Yuk1L_Yu_Ye",      8*a3 + (9/4)*a2 + (17/20)*a1, (9/4)*a2 + (9/4)*a1),
        ("2c_3a3_2a2",          3*a3,                         2*a2),
        ("2c_3(a3+Y2a1)_2(a2+)",3*(a3 + (1/15)*a1),           2*(a2 + (3/20)*a1)),
        ("2c_3Cas_2Cas",        3*((4/3)*a3 + (1/15)*a1),     2*((3/4)*a2 + (3/20)*a1)),
        ("2d_E8_C8_DC3_LM2",    c8_res['DC'][p3],             c8_res['LM'][p2]),
        ("2d_E8_Euc_DC3_LM2",   euc_res['DC'][p3],            euc_res['LM'][p2]),
    ]

    best_info = None
    for mode, mname in [('std', 'Std (M1=phi^2*M2^2)'), ('e18', 'E18 (M1=M2^(1+lam18))')]:
        print(f"\n==================== {mname} ====================")
        x5, c5, m5, w5, _ = fit_mod(lambda p: eval_model(ts, B0s, Msss, tgt, p[0], p[1], p[2], p[3], p[4], -p[3]-p[4], mode),
                                    [21.19, 0.5355, 13.98, -0.5207, 0.3030], [10.0, 0.2, 4.0, -1.0, -1.0], [40.0, 0.9, 30.0, 1.0, 1.0])
        x4i, c4i, m4i, w4i, xi4 = fit_mod(lambda p: eval_model(ts, B0s, Msss, tgt, p[0], p[1], XIU_INTR, p[2], p[3], -p[2]-p[3], mode),
                                          [x5[0], x5[1], x5[3], x5[4]], [10.0, 0.2, -1.0, -1.0], [40.0, 0.9, 1.0, 1.0])
        print(f"Baseline 5p_A: chi2={c5:.3f} max17={m5:.4f}x worst={w5} | ad/al={x5[4]/(-x5[3]-x5[4]):.4f}")
        print(f"Baseline 4p  : chi2={c4i:.3f} max17={m4i:.4f}x worst={w4i} | xiu={xi4:.5f}")
        print(f"{'Candidate':<22s} {'wd':>7s} {'wd/wl':>7s} | {'4p_chi2':>8s} {'max17':>7s} {'Phi/pi':>7s} {'worst_4p':<16s} | {'3p_chi2':>8s} {'max17':>7s} {'Phi/pi':>7s} {'worst_3p':<16s}")
        for nm, rd, rl in cands:
            wd = rd / (rd + rl); wl = 1.0 - wd; rat = wd / wl
            x4, c4, m4, wp4, _ = fit_mod(lambda p, wd=wd, wl=wl: eval_model(ts, B0s, Msss, tgt, p[0], p[1], p[2], -p[3], wd*p[3], wl*p[3], mode),
                                         [x5[0], x5[1], x5[2], -x5[3]], [10.0, 0.2, 4.0, 0.05], [40.0, 0.9, 30.0, 1.2])
            x3, c3, m3, wp3, _ = fit_mod(lambda p, wd=wd, wl=wl: eval_model(ts, B0s, Msss, tgt, p[0], p[1], XIU_INTR, -p[2], wd*p[2], wl*p[2], mode),
                                         [x4[0], x4[1], x4[3]], [10.0, 0.2, 0.05], [40.0, 0.9, 1.2])
            print(f"{nm:<22s} {wd:7.5f} {rat:7.4f} | {c4:8.3f} {m4:7.4f} {x4[3]:7.5f} {wp4:<16s} | {c3:8.3f} {m3:7.4f} {x3[2]:7.5f} {wp3:<16s}")
            if best_info is None or c4 < best_info[0]:
                best_info = (c4, f"{mode}/{nm} (4p)", wd*x4[3], wl*x4[3], wd, wl)

    _, tag, ad_b, al_b, wd_b, wl_b = best_info
    quat_diag(tag, ad_b, al_b, [('(1,1)/sqrt(2)', (1.0, 1.0)), ('(sqrt(3),sqrt(2))', (math.sqrt(3), math.sqrt(2))),
                                  ('(sqrt(wd),sqrt(wl))', (math.sqrt(wd_b), math.sqrt(wl_b)))])
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
