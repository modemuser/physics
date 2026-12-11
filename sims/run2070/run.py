"""Run 2070: Unified colour-breaking exponential hypothesis Z_{5bar} = exp(-c_d * Delta_col)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, time, math, warnings
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import Pcp, PERM10, sym_op, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD

REF_5P = dict(M2=21.192537, xi_u=13.976348, c25=0.535474, au_pi=-0.520726, ad_pi=0.303030)
SDC_REF = np.array([0.535474, 0.099096, 10.091253], float)
LOG_S = np.log(SDC_REF)
OMEGA = np.exp(2j * math.pi / 3.0)

def collect_features():
    d8, R8 = nl.d8, nl.d8['R_ARR']
    idx_LM = np.array([nl.INDEX[r] for p in Pcp for r in d8['LM'] if d8['places'][r] == p])
    idx_DC = np.array([[nl.INDEX[r] for p in Pcp for r in d8['DCc'][c] if d8['places'][r] == p] for c in range(3)])
    raw_feats, uniq, L_err, diag_tbl = {}, {}, 0.0, []

    def reg(nm, v, l_err):
        nonlocal L_err
        L_err = max(L_err, float(l_err))
        v = np.array(v, float)
        if np.max(np.abs(v)) <= 1e-11 or np.ptp(v) <= 1e-11: return
        raw_feats[nm] = v
        vn = v / la.norm(v)
        for unm, uv in uniq.items():
            un = uv / la.norm(uv)
            if la.norm(vn - un) < 1e-7 or la.norm(vn + un) < 1e-7: return
        uniq[nm] = v

    def add_mat(nm, M, show=False):
        dr, ds = np.diag(M).real, np.diag(sym_op(M)).real
        le = float(np.max(np.abs(dr[idx_LM] - ds[idx_LM])))
        dc, dsym = dr[idx_DC], ds[idx_DC]
        rms = np.sqrt(np.mean((dc - dsym)**2, axis=0))
        c0b = np.abs(dc[0] - dsym[0])
        F1 = (dc[0] + OMEGA * dc[1] + (OMEGA**2) * dc[2]) / 3.0
        if show: diag_tbl.append((nm, le, rms, c0b))
        reg(f"{nm}.brk_rms", rms, le); reg(f"{nm}.brk_c0", c0b, le)
        reg(f"{nm}.sgn_c0", dc[0] - dsym[0], le)
        reg(f"{nm}.F1_re", F1.real, le); reg(f"{nm}.F1_im", F1.imag, le)

    def add_arr(nm, arr, show=False, cols=False):
        le = float(np.max(np.abs(arr[idx_LM] - arr[PERM10[idx_LM]])))
        dc = arr[idx_DC]; avg = dc.mean(axis=0)
        rms = np.sqrt(np.mean((dc - avg)**2, axis=0))
        F1 = (dc[0] + OMEGA * dc[1] + (OMEGA**2) * dc[2]) / 3.0
        if show: diag_tbl.append((nm, le, rms, np.abs(dc[0] - avg)))
        reg(f"{nm}.rms", rms, le); reg(f"{nm}.c0_diff", dc[0] - avg, le)
        reg(f"{nm}.F1_re", F1.real, le); reg(f"{nm}.F1_im", F1.imag, le)
        if cols:
            for c in range(3): reg(f"{nm}.dL_c{c}", dc[c] - arr[idx_LM], le)

    for N, (CN, _, PR) in nl.ops['pockets'].items(): add_mat(f"Q{N}", R8 @ (CN @ PR)[:8, :8] @ R8.T, True)
    add_mat("Q38_K8inv2", R8 @ nl.ops['Q_K8inv2'] @ R8.T, True)
    add_mat("Q38_K8inv", R8 @ nl.ops['Q_K8inv'] @ R8.T, True)
    for k in ('13_J13', '18_J18', '25_J25', 'K8inv'): add_mat(f"H_{k}", nl.H_BASE[k], k != 'K8inv')
    for N in (10, 12, 13, 18, 25, 38):
        CN = np.array(nl.pl.spacetime.cartan(N), float)
        ev, V = np.linalg.eig(nl.pl.cox_f(CN, nl.pl.std_ord(N)))
        im = int(np.argmax(ev.real)); inm = int(np.argmin(np.abs(ev - 1.0 / ev[im].real)))
        vp, vm = V[:, im].real, V[:, inm].real; vm /= float(vp @ CN @ vm)
        kpv, kmv = (CN @ vm)[:8], (CN @ vp)[:8]
        if float(R8[0] @ kpv) < 0: kpv, kmv = -kpv, -kmv
        kp, km = np.abs(R8 @ kpv), np.abs(R8 @ kmv)
        add_arr(f"E{N}_kp", kp, N in (10, 38)); add_arr(f"E{N}_km", km, N in (10, 38)); add_arr(f"E{N}_mu2", 2*kp*km, N in (10, 38))
    add_arr("phi_orb", np.arctanh(np.clip(nl.ORB_U, -0.999999, 0.999999)), True, True)
    return raw_feats, uniq, L_err, diag_tbl

def eval_zdc(ts, B0s, Msss, tgt, Zdc, M2, xiu, c25, au_pi, ad_pi):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None: return None
    U10, Unu, r21, _ = rn; v0, v8 = U10[:, 0], U10[:, 8]
    M1 = (PHI_GOLD**2) * (M2**2); vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0]); al_pi = -au_pi - ad_pi
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
    Dc = (s10[:, None] * Zdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls

def main():
    t0 = time.time()
    raw_f, uniq, L_err, tbl = collect_features()
    print(f"Raw={len(raw_f)}, Unique={len(uniq)} | max |Delta_col(L)| = {L_err:.3e}")
    print("Delta_col summary [(1,2),(1,3),(2,3)]:")
    for nm, le, rms, c0 in tbl: print(f"  {nm:12s} L={le:.1e} rms={np.round(rms,5)} c0={np.round(c0,5)}")

    log_s_c = LOG_S - LOG_S.mean()
    h1_c, h1_s, unms = [], [], list(uniq.keys())
    for nm, v in uniq.items():
        vc = v - v.mean(); cd_c = -float(vc @ LOG_S / (vc @ vc)); Zc = np.exp(-cd_c * vc)
        f_ex = float(np.max(np.maximum(Zc / SDC_REF, SDC_REF / Zc)))
        f_sh = float(np.max(np.maximum(Zc / np.exp(log_s_c), np.exp(log_s_c) / Zc)))
        h1_c.append((f_sh, f_ex, nm, Zc, np.array([cd_c]), 'c'))
        c0, cd = la.lstsq(np.column_stack([np.ones(3), v]), LOG_S)[0]; Zs = np.exp(c0 + cd * v)
        f_s = float(np.max(np.maximum(Zs / SDC_REF, SDC_REF / Zs)))
        h1_s.append((f_s, f_s, nm, Zs, np.array([c0, cd]), 's'))
    h1_c.sort(key=lambda x: x[0]); h1_s.sort(key=lambda x: x[0])

    h2 = []
    for i in range(len(unms)):
        for j in range(i + 1, len(unms)):
            A = np.column_stack([-uniq[unms[i]], -uniq[unms[j]]])
            if np.linalg.cond(A) > 1e6: continue
            c1, c2 = la.lstsq(A, LOG_S)[0]
            Z2 = np.exp(np.clip(-c1 * uniq[unms[i]] - c2 * uniq[unms[j]], -15, 15))
            f2 = float(np.max(np.maximum(Z2 / SDC_REF, SDC_REF / Z2)))
            h2.append((f2, f2, (unms[i], unms[j]), Z2, np.array([c1, c2]), '2'))
    h2.sort(key=lambda x: x[0])

    print("\nTop 5 centered 1-feat:"); [print(f"  {x[2]:18s} sh={x[0]:.4f} ex={x[1]:.4f} cd={x[4][0]:.3f} Z={np.round(x[3],4)}") for x in h1_c[:5]]
    print("Top 5 shifted 1-feat:"); [print(f"  {x[2]:18s} ex={x[0]:.4f} c0,cd={np.round(x[4],3)} Z={np.round(x[3],4)}") for x in h1_s[:5]]
    print("Top 5 2-feat:"); [print(f"  {x[2][0]+' + '+x[2][1]:32s} ex={x[0]:.4f} c={np.round(x[4],3)} Z={np.round(x[3],4)}") for x in h2[:5]]

    B0s, Msss, ts = _make_tier1_ctx(); tgt_16, _ = get_sm_3L_Mt(1e16, True)
    p5 = [REF_5P['M2'], REF_5P['xi_u'], REF_5P['c25'], REF_5P['au_pi'], REF_5P['ad_pi']]
    print("\nTop 8 distinct hits in 5p_A (baseline chi2=2.71, max17=1.0124):")
    hits8 = h1_c[:2] + h1_s[:2] + h2[:4]
    for _, _, nm, Zdc, prm, kind in hits8:
        lbl = f"1{kind}:{nm}" if kind != '2' else f"2f:{nm[0]}+{nm[1]}"
        ev0 = eval_zdc(ts, B0s, Msss, tgt_16, Zdc, *p5)
        opt = least_squares(lambda p: (lambda r: r[2] if r else np.ones(17)*50)(eval_zdc(ts, B0s, Msss, tgt_16, Zdc, *p)),
                            p5, bounds=([10, 4, 0.1, -1, -1], [40, 30, 0.9, 1, 1]), max_nfev=120)
        evf = eval_zdc(ts, B0s, Msss, tgt_16, Zdc, *opt.x)
        def mkZ(q):
            if kind == 'c': v = uniq[nm]; return np.exp(np.clip(-q[0]*(v - v.mean()), -15, 15))
            if kind == 's': v = uniq[nm]; return np.exp(np.clip(q[0] + q[1]*v, -15, 15))
            return np.exp(np.clip(-q[0]*uniq[nm[0]] - q[1]*uniq[nm[1]], -15, 15))
        k_p = len(prm); q0 = list(prm) + list(opt.x)
        lo = [-1e4]*k_p + [10, 4, 0.1, -1, -1]; hi = [1e4]*k_p + [40, 30, 0.9, 1, 1]
        optj = least_squares(lambda q: (lambda r: r[2] if r else np.ones(17)*50)(eval_zdc(ts, B0s, Msss, tgt_16, mkZ(q[:k_p]), *q[k_p:])),
                             q0, bounds=(lo, hi), max_nfev=150)
        evj = eval_zdc(ts, B0s, Msss, tgt_16, mkZ(optj.x[:k_p]), *optj.x[k_p:])
        print(f"  {lbl:34s} | fix:{ev0[0]:7.2f}({ev0[1]:.3f}) | fit5p:{evf[0]:6.2f}({evf[1]:.3f}) | jnt:{evj[0]:5.2f}({evj[1]:.3f})")
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
