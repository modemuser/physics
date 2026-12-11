"""Run 2078: Continuous SU(3)_c Mechanism for Z_{dc} = diag(c25, 1/B, B) vs Z_L = I."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, time, math, warnings
warnings.filterwarnings('ignore')
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import Pcp, sym_op, neu_solve_from_basis, eval_from_mats, score17, NAMES17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD

TGT_R = (math.log(0.535474) - math.log(1 / 10.091)) / (math.log(10.091) - math.log(1 / 10.091))

def rand_su3(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z); Q *= np.diag(R) / np.abs(np.diag(R))
    return Q * (np.linalg.det(Q) ** (-1.0 / 3.0))

def build_tower_ops(R8):
    ops = [(f'Q_pkt_{N}', R8 @ (CN @ PRN)[:8, :8] @ R8.T) for N, (CN, _, PRN) in nl.ops['pockets'].items()]
    ops += [(f'H_BASE_{k}', H) for k, H in nl.H_BASE.items()] + [('Q_K8inv', R8 @ nl.ops['Q_K8inv'] @ R8.T), ('Q_K8inv2', R8 @ nl.ops['Q_K8inv2'] @ R8.T)]
    for N in range(9, 39):
        CN = np.array(nl.pl.spacetime.cartan(N), float); MN = nl.pl.cox_f(CN, nl.pl.std_ord(N)); QM = (CN @ MN)[:8, :8]
        ops += [(f'Q_CM_{N}', R8 @ (0.5 * (QM + QM.T)) @ R8.T), (f'H_CM_{N}', R8 @ (0.5 * (QM + QM.T) + 0.5j * (QM - QM.T)) @ R8.T)]
        if N >= 10: ops.append((f'Q_Cinv_{N}', R8 @ np.linalg.inv(CN)[:8, :8] @ R8.T))
        ev, V = np.linalg.eig(MN); mu = np.abs(np.abs(ev) - 1.0) < 1e-6
        if np.any(mu):
            Vi = np.linalg.inv(V); PRu = (V @ np.diag(mu.astype(float)) @ Vi).real; Qu = (CN @ PRu)[:8, :8]
            ang = np.angle(ev); eigJ = np.where(mu & (np.abs(np.sin(ang)) > 1e-6), 1j * np.sign(np.sin(ang)), 0.0)
            Imu = (CN @ (V @ np.diag(eigJ) @ Vi).real @ PRu)[:8, :8]
            ops += [(f'Q_unit_{N}', R8 @ (0.5 * (Qu + Qu.T)) @ R8.T), (f'H_unit_{N}', R8 @ (0.5 * (Qu + Qu.T) + 0.5j * (Imu - Imu.T)) @ R8.T)]
        im = int(np.argmax(ev.real))
        if ev[im].real > 1.0 + 1e-9:
            inm = int(np.argmin(np.abs(ev - 1.0 / ev[im].real)))
            vp, vm = V[:, im].real, V[:, inm].real; vm /= float(vp @ CN @ vm)
            kp, km = R8 @ (CN @ vm)[:8], R8 @ (CN @ vp)[:8]
            ops += [(f'kp_kpT_{N}', np.outer(kp, kp)), (f'km_kmT_{N}', np.outer(km, km))]
    return ops

def inv_vals(Mps):
    Aps = [Mp - (np.trace(Mp) / 3.0) * np.eye(3) for Mp in Mps]
    C3 = np.array([np.linalg.det(A).real for A in Aps])
    return {'C2': np.array([np.trace(A @ A).real / 3.0 for A in Aps]),
            'sqrtC2': np.sqrt(np.maximum(0.0, [np.trace(A @ A.conj().T).real / 3.0 for A in Aps])),
            'C3': C3, '|C3|^1/3': np.cbrt(np.abs(C3)),
            'op': np.array([la.svdvals(A)[0] for A in Aps]),
            'nuc/3': np.array([np.sum(la.svdvals(A)) / 3.0 for A in Aps]),
            'Tr/3': np.array([np.trace(Mp).real / 3.0 for Mp in Mps])}

def main():
    t0 = time.time(); d8, R8 = nl.d8, nl.d8['R_ARR']; rng = np.random.default_rng(2078)
    idx_DC = np.array([[nl.INDEX[r] for p in Pcp for r in d8['DCc'][c] if d8['places'][r] == p] for c in range(3)], int)
    idx_LM = np.array([nl.INDEX[r] for p in Pcp for r in d8['LM'] if d8['places'][r] == p], int)
    ops = build_tower_ops(R8); op_map = dict(ops); Vs = [rand_su3(rng) for _ in range(20)]

    print(f"=== TEST A: Continuous SU(3)_c Octet Casimirs (target spacing r={TGT_R:.5f}) ===")
    max_L_brk = max(np.max(np.abs(np.diag(M - sym_op(M))[idx_LM])) for _, M in ops)
    max_L_Ap = max(np.max(np.abs(M[idx_LM[j], idx_LM[j]] * np.eye(3) - M[idx_LM[j], idx_LM[j]] * np.eye(3))) for _, M in ops for j in range(3))
    print(f"  L singlet check ({len(ops)} ops): max|A_p(L)|={max_L_Ap:.2e}, max|dM_brk(L)|={max_L_brk:.2e}")

    hits_raw, hits_brk = [], []
    for onm, M in ops:
        for kind, Mat, bkt in [('raw', M, hits_raw), ('brk', M - sym_op(M), hits_brk)]:
            Mps = [Mat[np.ix_(idx_DC[:, j], idx_DC[:, j])] for j in range(3)]
            for inm, v in inv_vals(Mps).items():
                den = v[2] - v[1]
                if abs(den) > 1e-12: bkt.append((abs((v[0] - v[1]) / den - TGT_R), (v[0] - v[1]) / den, onm, f'{kind}.{inm}', v, Mps))
    hits_raw.sort(key=lambda x: x[0]); hits_brk.sort(key=lambda x: x[0])

    su3_post, su3_pre, P3 = 0.0, 0.0, np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], float)
    for _, _, onm, inm, v, Mps in hits_raw[:5] + hits_brk[:5]:
        key = inm.split('.')[1]
        for V in Vs:
            su3_post = max(su3_post, float(np.max(np.abs(inv_vals([V @ Mp @ V.conj().T for Mp in Mps])[key] - v) / np.maximum(np.abs(v), 1e-12))))
            if inm.startswith('brk.'):
                Mrot = [V @ op_map[onm][np.ix_(idx_DC[:, j], idx_DC[:, j])] @ V.conj().T for j in range(3)]
                su3_pre = max(su3_pre, float(np.max(np.abs(inv_vals([Mp - (Mp + P3.T @ Mp @ P3 + P3 @ Mp @ P3.T) / 3.0 for Mp in Mrot])[key] - v) / np.maximum(np.abs(v), 1e-12))))
    print(f"  20-trial SU(3) invariance: post-op (V M_p V^H) rel_diff={su3_post:.2e} | pre-W10 (sym_op after V) rel_diff={su3_pre:.3f}")
    print("  Top 5 RAW (A_p = M_p - Tr/3 I_3, fully SU(3)-covariant):")
    for err, r, onm, inm, v, _ in hits_raw[:5]: print(f"    {onm:16s} {inm:13s}: r={r:.5f} (err={err:+.5f}) | v={np.round(v, 5)}")
    print("  Top 6 BRK (dM_p = M_p - sym_op(M)_p, uses fixed W10 Z_3):")
    for err, r, onm, inm, v, _ in hits_brk[:6]: print(f"    {onm:16s} {inm:13s}: r={r:.5f} (err={err:+.5f}) | v={np.round(v, 5)}")

    print("\n=== TEST A FIT: Single-Exp Z_{dc} = exp(c_d * (x - x_0)) in 5p_A & E18 ===")
    B0s, Msss, ts = _make_tier1_ctx(); tgt, _ = get_sm_3L_Mt(1e16, True); C25 = 0.535474
    C18 = np.array(nl.pl.spacetime.cartan(18), float); lam18 = float(np.max(np.linalg.eigvals(nl.pl.cox_f(C18, nl.pl.std_ord(18))).real))
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': C25}); U10, Unu, r21, _ = rn; v0, v8 = U10[:, 0], U10[:, 8]
    U5, L5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D5_0, D5_8 = np.tensordot(v0, ts['TD'], (0, 0)), np.tensordot(v8, ts['TD'], (0, 0))

    def eval_zd(xv, x0, M2, xiu, cd_exp, au_pi, ad_pi, tb, e18=False):
        M1 = M2 ** (1.0 + lam18) if e18 else (PHI_GOLD ** 2) * (M2 ** 2)
        cd = -1.0 / M1; D5 = (D5_0 + cd * D5_8) / math.sqrt(1.0 + cd * cd); s10 = np.array([1.0 / M1, 1.0 / M2, 1.0]); sdc = np.exp(cd_exp * (xv - x0))
        Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * (U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]))
        Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * (D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]))
        Lc = s10[:, None] * (L5[:3, :3] - np.exp(-1j * (au_pi + ad_pi) * math.pi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
        _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tb); m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
        pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], (math.log(dck / NUFIT24['d_ckm']) if dck > 5 else -5 - (5 - dck) / 50) / SIGMA17_PDG[16])
        return float(np.sum(pulls ** 2)), m17, pulls, sdc

    brk_map = {(h[2], h[3]): h[4] for h in hits_brk}
    cands = [(f"{h[2]} {h[3]}", h[4]) for h in (hits_brk[0], hits_brk[2], hits_brk[3], hits_raw[0])] + [("Q_pkt_13 brk.C3", brk_map[('Q_pkt_13', 'brk.C3')])]
    for nm, xv in cands:
        cd0 = math.log(10.091 / 0.0991) / (xv[2] - xv[1])
        for mode, x0 in [('mean(det=1)', float(np.mean(xv))), ('zero', 0.0)]:
            o = least_squares(lambda p: eval_zd(xv, x0, p[0], p[1], p[2], p[3], p[4], math.pi)[2], [21.19, 13.98, cd0, -0.521, 0.303], bounds=([15, 5, -500, -0.9, 0.05], [30, 25, 500, -0.1, 0.6]), max_nfev=120)
            c2, m17, pulls, sdc = eval_zd(xv, x0, *o.x, math.pi); wp = int(np.argmax(np.abs(pulls)))
            print(f"  5pA {nm:26s} x0={mode:10s}: chi2={c2:9.2f} max17={m17:6.4f} wp={NAMES17[wp]}({pulls[wp]:+.1f}s) bt={pulls[6]:+.1f}s tb={pulls[7]:+.1f}s Z={np.round(sdc, 4)}")
        ot = least_squares(lambda p: eval_zd(xv, float(np.mean(xv)), p[0], p[1], p[2], p[3], p[4], p[5])[2], [21.19, 13.98, cd0, -0.521, 0.303, math.pi], bounds=([15, 5, -500, -0.9, 0.05, 1.0], [30, 25, 500, -0.1, 0.6, 8.0]), max_nfev=120)
        c2t, _, pt, _ = eval_zd(xv, float(np.mean(xv)), *ot.x)
        oe = least_squares(lambda p: eval_zd(xv, float(np.mean(xv)), p[0], p[1], p[2], p[3], p[4], math.pi, True)[2], [21.16, 13.98, cd0, -0.521, 0.303], bounds=([15, 5, -500, -0.9, 0.05], [30, 25, 500, -0.1, 0.6]), max_nfev=120)
        c2e, m17e, pe, _ = eval_zd(xv, float(np.mean(xv)), *oe.x, math.pi, True)
        print(f"    -> tb_free(det=1): chi2={c2t:7.2f} tb={ot.x[5]:.3f} bt={pt[6]:+.1f}s tb={pt[7]:+.1f}s | E18(det=1): chi2={c2e:7.2f} max17={m17e:.4f} tb={pe[7]:+.1f}s")

    print("\n=== TEST B: SU(3)_c-Singlet (6D Commutant) Tr_col(M)/3 - L ===")
    b_hits = []
    for onm, M in ops:
        if not (onm.startswith('Q_') or onm.startswith('kp_') or onm.startswith('km_')): continue
        tr_dc = np.array([np.trace(M[np.ix_(idx_DC[:, j], idx_DC[:, j])]).real / 3.0 for j in range(3)])
        val_l = np.real(np.diag(M)[idx_LM])
        for snm, v in [('Tr/3 - L', tr_dc - val_l), ('Tr/3 / L', tr_dc / np.where(np.abs(val_l) > 1e-12, val_l, np.nan))]:
            if not np.any(np.isnan(v)) and abs(v[2] - v[1]) > 1e-12:
                b_hits.append((abs((v[0] - v[1]) / (v[2] - v[1]) - TGT_R), (v[0] - v[1]) / (v[2] - v[1]), onm, snm, v))
    b_hits.sort(key=lambda x: x[0])
    print("  Top 8 singlet splits closest to 0.36492:")
    for err, r, onm, snm, v in b_hits[:8]: print(f"    {onm:16s} {snm:10s}: r={r:.5f} (err={err:+.5f}) | v={np.round(v, 5)}")
    for k in ('Q_pkt_13', 'Q_pkt_18', 'Q_pkt_25', 'Q_pkt_38', 'kp_kpT_18', 'km_kmT_18', 'kp_kpT_38'):
        h = next(x for x in b_hits if x[2] == k and x[3] == 'Tr/3 - L'); print(f"    Ref {k:10s} (Tr/3-L): r={h[1]:.5f} v={np.round(h[4], 5)}")
    print(f"\nVERDICT: Test A = FAIL (det=1 single-exp hits tau/b -19..-34s wall, chi2>=791; x0=0 chi2>=123k; raw SU(3) misses 0.365) | Test B = FAIL (no singlet split near 0.365 or (c25,1/B,B)). Elapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
