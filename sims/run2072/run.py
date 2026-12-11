"""Run 2072: Q13 [2,3,1] Colour-Invariance, E18 Z10 Ladder s_dc Fit, & Why (1,2) Carries c25."""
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
from sims.run2054.run import Pcp, sym_op, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

C25_REF, C25_RAT, C25_ALG = 0.535474, 15.0 / 28.0, math.sqrt(3.0) / (2.0 * PHI_GOLD)

def eigs_kpm(N, R8):
    CN = np.array(nl.pl.spacetime.cartan(N), float)
    ev, V = np.linalg.eig(nl.pl.cox_f(CN, nl.pl.std_ord(N)))
    im = int(np.argmax(ev.real)); inm = int(np.argmin(np.abs(ev - 1.0 / ev[im].real)))
    vp, vm = V[:, im].real, V[:, inm].real; vm /= float(vp @ CN @ vm)
    kpv, kmv = (CN @ vm)[:8], (CN @ vp)[:8]
    if float(R8[0] @ kpv) < 0: kpv, kmv = -kpv, -kmv
    return float(ev[im].real), np.abs(R8 @ kpv), np.abs(R8 @ kmv)

def part1_colour_invariance(idx_DC, R8):
    print("=== PART 1: Q13, Q25, Q38 W10-Breaking Across All 3 Colours on d^c (Pcp=[(1,2),(1,3),(2,3)]) ===")
    out = {}
    for N in (13, 25, 38):
        CN, _, PR = nl.ops['pockets'][N]
        M = (R8 @ (CN @ PR)[:8, :8] @ R8.T).real
        dM = M - sym_op(M).real
        ds = np.diag(dM)[idx_DC]
        da = np.abs(ds)
        mn, rms, prd = da.mean(axis=0), np.sqrt(np.mean(da**2, axis=0)), np.prod(da, axis=0)
        print(f"\nQ{N} signed diag(M-sym) [rows c=0,1,2]:\n{np.round(ds, 6)}")
        print(f"Q{N} abs    diag(M-sym) [rows c=0,1,2]:\n{np.round(da, 6)}")
        for c in range(3):
            r = da[c] / np.min(da[c]) if np.min(da[c]) > 1e-12 else da[c] / (4.0 / 21.0)
            print(f"  c={c} ratio={np.round(r, 5)}")
        print(f"  SU(3) mean={np.round(mn, 6)}  rms={np.round(rms, 6)}  prod={np.round(prd, 6)}")
        for j, p in enumerate(Pcp):
            ev_d = np.sort(np.linalg.eigvals(dM[np.ix_(idx_DC[:, j], idx_DC[:, j])]).real)
            ev_m = np.sort(np.linalg.eigvals(M[np.ix_(idx_DC[:, j], idx_DC[:, j])]).real)
            print(f"  pair {p}: eigs(dM_col)={np.round(ev_d, 5)} | eigs(M_col)={np.round(ev_m, 5)}")
        out[N] = (da, mn, rms)
    return out

def eval_e18_sdc(ts, B0s, Msss, tgt, lam18, Delta, step, M2, xiu, c25, au_pi, ad_pi, cd_override=None):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None: return None
    U10, Unu, r21, _ = rn; v0, v8 = U10[:, 0], U10[:, 8]
    M1 = M2 ** (1.0 + lam18)
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11: return None
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
    cd = (math.log(LAM38_P6 / c25) / step) if cd_override is None else cd_override
    sdc = np.array([c25, 1.0, 1.0]) * np.exp(-cd * (Delta - Delta[0]))
    al_pi = -au_pi - ad_pi
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, sdc, cd

def part2_e18_ladder(q_out, lam18, dL23):
    print("\n=== PART 2: s_dc = (c25,1,1)*exp(-c_d*(Delta-Delta_12)) in E18 Z10 Ladder (M1=M2^(1+lam18)) ===")
    B0s, Msss, ts = _make_tier1_ctx(); tgt, _ = get_sm_3L_Mt(1e16, True)
    D_c0, D_mn, D_rms = q_out[13][0][0], q_out[13][1], q_out[13][2]
    step_c0 = 4.0 / 21.0
    B_ref = LAM38_P6 / C25_REF
    cd_ref = math.log(B_ref) / step_c0
    sdc_chk = np.array([C25_REF, 1.0, 1.0]) * np.exp(-cd_ref * (D_c0 - D_c0[0]))
    print(f"Identity check Q13.brk_c0: cd={cd_ref:.6f}, max|sdc - (c25,1/B,B)| = {np.max(np.abs(sdc_chk - [C25_REF, 1/B_ref, B_ref])):.2e}")

    def run_fit(lbl, Delta, step, p0, lo, hi, unpack):
        opt = least_squares(lambda p: eval_e18_sdc(ts, B0s, Msss, tgt, lam18, Delta, step, *unpack(p))[2], p0, bounds=(lo, hi), max_nfev=200)
        chi2, m17, _, sdc, cd = eval_e18_sdc(ts, B0s, Msss, tgt, lam18, Delta, step, *unpack(opt.x))
        dof = 17 - len(p0)
        print(f"  {lbl:34s}: chi2={chi2:7.3f} (/{dof:2d}={chi2/dof:6.3f}) max17={m17:.4f} cd={cd:7.3f} sdc={np.round(sdc, 4)}")

    run_fit("5p Q13.brk_c0 (exact 1/B,B)", D_c0, step_c0, [21.159, 13.984, 0.5359, -0.5214, 0.3086], [18,10,0.4,-0.8,0.1], [25,18,0.7,-0.2,0.5], lambda p: p)
    run_fit("2p Q13.brk_c0 (5*phi^3, 14, 15/28)", D_c0, step_c0, [-0.5209, 0.3053], [-0.8, 0.1], [-0.2, 0.5], lambda p: (5*PHI_GOLD**3, 14.0, C25_RAT, p[0], p[1]))
    run_fit("2p Q13.brk_c0 (5*phi^3, 14, s3/2phi)", D_c0, step_c0, [-0.5206, 0.3051], [-0.8, 0.1], [-0.2, 0.5], lambda p: (5*PHI_GOLD**3, 14.0, C25_ALG, p[0], p[1]))
    run_fit("2p Q13.brk_c0 (lam18^100/9,14,15/28)", D_c0, step_c0, [-0.5215, 0.3137], [-0.8, 0.1], [-0.2, 0.5], lambda p: (lam18**(100/9), 14.0, C25_RAT, p[0], p[1]))
    run_fit("2p Q13.brk_c0 (exp(59/8*lnp*dL),14)", D_c0, step_c0, [-0.5211, 0.3079], [-0.8, 0.1], [-0.2, 0.5], lambda p: (math.exp(59/8*math.log(PHI_GOLD)*dL23), 14.0, C25_RAT, p[0], p[1]))
    run_fit("5p Q13.brk_mean (step=D12-D23)", D_mn, D_mn[0] - D_mn[2], [21.159, 13.984, 0.5359, -0.5214, 0.3086], [18,10,0.4,-0.8,0.1], [25,18,0.7,-0.2,0.5], lambda p: p)
    run_fit("5p Q13.brk_rms (step=D12-D23)", D_rms, D_rms[0] - D_rms[2], [21.159, 13.984, 0.5359, -0.5214, 0.3086], [18,10,0.4,-0.8,0.1], [25,18,0.7,-0.2,0.5], lambda p: p)

def part3_pair12_scan(idx_DC, idx_LM, idx_L0, R8):
    print(f"\n=== PART 3: Pair ('1','2') vs ('1','3'),('2','3') Across E12,13,18,25,38 vs c25={C25_REF:.5f} ===")
    feats = []
    for N in (12, 13, 18, 25, 38):
        CN, _, PR = nl.ops['pockets'][N]
        M = (R8 @ (CN @ PR)[:8, :8] @ R8.T).real
        dm, ds = np.diag(M), np.diag(sym_op(M).real)
        for snm, idx in (('L0', idx_L0), ('LM', idx_LM), ('DC0', idx_DC[0]), ('DC1', idx_DC[1]), ('DC2', idx_DC[2])):
            feats.append((f"Q{N}.{snm}", np.abs(dm[idx])))
        feats.append((f"Q{N}.DC_mn", np.abs(dm[idx_DC]).mean(axis=0)))
        feats.append((f"Q{N}.brk_c0", np.abs(dm - ds)[idx_DC[0]]))
        _, kp, km = eigs_kpm(N, R8)
        for knm, arr in ((f"E{N}_kp", kp), (f"E{N}_km", km)):
            for snm, idx in (('L0', idx_L0), ('LM', idx_LM), ('DC0', idx_DC[0])):
                feats.append((f"{knm}.{snm}", arr[idx]))
            feats.append((f"{knm}.DC_mn", arr[idx_DC].mean(axis=0)))

    hits = []
    for nm, v in feats:
        for rnm, rv in (('v12/v13', v[0]/max(1e-15, v[1])), ('v12/v23', v[0]/max(1e-15, v[2])),
                        ('v12/mn13_23', v[0]/max(1e-15, 0.5*(v[1]+v[2]))),
                        ('v13/v23', v[1]/max(1e-15, v[2])), ('v23/v13', v[2]/max(1e-15, v[1])),
                        ('sqrt(v12/v13)', math.sqrt(max(0.0, v[0]/max(1e-15, v[1]))))):
            if 0.01 < rv < 10.0:
                err = abs(rv / C25_REF - 1.0)
                if err < 0.04: hits.append((err, nm, rnm, rv, v))
    hits.sort(key=lambda x: x[0])
    print("Top ratios within 4% of c25=0.535474 (15/28=0.53571, sqrt3/2phi=0.53523):")
    for err, nm, rnm, rv, v in hits[:15]:
        print(f"  {nm:14s} {rnm:14s} = {rv:.6f} ({(rv/C25_REF-1)*100:+.3f}%) | v={np.round(v, 5)}")
    print("\nKey exact ('1','2') separations (Q13, Q18, E18_kp/km):")
    for nm, v in feats:
        if nm in ('Q13.L0', 'Q13.LM', 'Q13.DC0', 'Q13.brk_c0', 'Q18.L0', 'Q18.LM', 'Q18.DC0', 'E18_kp.L0', 'E18_kp.LM', 'E18_km.L0', 'E18_km.LM', 'E18_km.DC0'):
            print(f"  {nm:12s} = {np.round(v, 6)}")

def main():
    t0 = time.time()
    d8, R8 = nl.d8, nl.d8['R_ARR']
    idx_DC = np.array([[nl.INDEX[r] for p in Pcp for r in d8['DCc'][c] if d8['places'][r] == p] for c in range(3)])
    idx_LM = np.array([nl.INDEX[r] for p in Pcp for r in d8['LM'] if d8['places'][r] == p])
    idx_L0 = np.array([nl.INDEX[nl.L0[p]] for p in Pcp])
    q_out = part1_colour_invariance(idx_DC, R8)
    lam18, kp18, _ = eigs_kpm(18, R8)
    m12 = [r for r in nl.S20_L if d8['places'][r] == ('1', '2')][0]
    dL23 = float(kp18[nl.INDEX[m12]])
    part2_e18_ladder(q_out, lam18, dL23)
    part3_pair12_scan(idx_DC, idx_LM, idx_L0, R8)
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
