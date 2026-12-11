"""Run 2082: 5-Pocket Complex Polynomial Reconstruction of Part 3 Leg Weights & Phases."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, time, math, warnings
warnings.filterwarnings('ignore')
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import Pc, Pcp, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

PKS = (12, 13, 18, 25, 38)
PK_KEYS = {12: 'Q12', 13: '13_J13', 18: '18_J18', 25: '25_J25', 38: 'K8inv'}
FIVE_P_A = (21.192537, 13.976348, 0.535474, -0.520726, 0.303030)  # M2, xiu, c25, au_pi, ad_pi

def get_pocket_ops():
    d8, ops = nl.d8, nl.ops
    C8 = d8['C8']; C8i = la.inv(C8)
    Qs = {12: ops['Q12'], 13: ops['Q13'], 18: ops['Q18'], 25: ops['Q25'], 38: ops['Q_K8inv']}
    Q2s = {N: Qs[N] @ C8i @ Qs[N] for N in PKS}
    Hs = {N: ops['pair_ops'][PK_KEYS[N]][0] + 1j * ops['pair_ops'][PK_KEYS[N]][1] for N in PKS}
    C12, M12, PR12 = ops['pockets'][12]
    ev12, V12 = la.eig(M12); ang12 = np.angle(ev12)
    m12 = (np.abs(np.abs(ev12) - 1.0) < 1e-6) & (np.abs(np.sin(ang12)) > 1e-6)
    J12 = (V12 @ np.diag(np.where(m12, 1j * np.sign(np.sin(ang12)), 0.0)) @ la.inv(V12)).real
    Hs_m12 = dict(Hs); Hs_m12[12] = Qs[12] + 1j * (C12 @ J12 @ PR12)[:8, :8]
    return C8i, Qs, Q2s, Hs, Hs_m12

def leg_roots():
    d8 = nl.d8; get = nl.get_pl
    qu = np.array([[get(d8['QUc'][c], Pc)[k] for c in range(3)] for k in range(3)], float)
    qd = np.array([[get(d8['QDc'][c], Pc)[k] for c in range(3)] for k in range(3)], float)
    uc = np.array([[get(d8['UCc'][c], Pc)[k] for c in range(3)] for k in range(3)], float)
    ec = np.array([[get(d8['EC'], Pc)[k]] * 3 for k in range(3)], float)
    dc = np.array([[get(d8['DCc'][c], Pcp)[k] for c in range(3)] for k in range(3)], float)
    lm = np.array([[get(d8['LM'], Pcp)[k]] * 3 for k in range(3)], float)
    return {'QU': qu, 'QD': qd, 'UC': uc, 'EC': ec, 'DC': dc, 'L': lm}

def cavg_quad(R, M):
    return np.mean(np.einsum('gci,ij,gcj->gc', R, M, R), axis=1)

def poly2_feats(X):
    n, p = X.shape
    cols = [np.ones(n)] + [X[:, i] for i in range(p)] + [X[:, i] * X[:, j] for i in range(p) for j in range(i, p)]
    nms = ['1'] + [f'x{i}' for i in range(p)] + [f'x{i}*x{j}' for i in range(p) for j in range(i, p)]
    return np.column_stack(cols), nms

def fit_report(name, A, y, col_names):
    n, m = A.shape
    rk = int(np.linalg.matrix_rank(A, tol=1e-10))
    dof = n - rk
    c, _, _, _ = la.lstsq(A, y)
    res = A @ c - y
    rmse = float(np.sqrt(np.mean(res ** 2)))
    mx = float(np.max(np.abs(res)))
    top = sorted(zip(np.abs(c) * np.maximum(np.std(A, axis=0), 1e-12), col_names, c), reverse=True)[:4]
    top_s = ", ".join(f"{nm}:{val:+.3f}" for _, nm, val in top)
    print(f"  {name:34s} | shape=({n:2d},{m:2d}) rk={rk:2d} dof={dof:2d} | RMSE={rmse:.4f} max|d|={mx:.4f} ({math.exp(mx):.3f}x) | top:[{top_s}]")
    return c, A @ c, rk, dof, rmse, mx

def eval_5p_with_legs(ts, B0s, Msss, tgt16, s10, sdc, sL):
    M2, xiu, c25, au_pi, ad_pi = FIVE_P_A
    M1 = (PHI_GOLD ** 2) * (M2 ** 2); cd = -1.0 / M1; al_pi = -au_pi - ad_pi
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, _ = rn; v0, v8 = U10[:, 0], U10[:, 8]
    vd = (v0 + cd * v8) / math.sqrt(1.0 + cd * cd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    Us = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    Ds = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    Ls = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * Us)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * Ds)
    Lc = (s10[:, None] * sL[None, :]) * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * Ls)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    chi2 = float(np.sum(np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16]) ** 2))
    return chi2, m17

def main():
    t0 = time.time()
    C8i, Qs, Q2s, Hs, Hs_m12 = get_pocket_ops()
    legs = leg_roots()
    secs = ('QU', 'QD', 'UC', 'EC', 'DC', 'L')
    q_tab = {s: np.column_stack([cavg_quad(legs[s], Qs[N]) for N in PKS]) for s in secs}
    q2_tab = {s: np.column_stack([cavg_quad(legs[s], Q2s[N]) for N in PKS]) for s in secs}
    r_tab = {s: np.where(np.abs(q_tab[s]) > 1e-12, q2_tab[s] / np.where(np.abs(q_tab[s]) > 1e-12, q_tab[s], 1.0), 0.0) for s in secs}
    u_tab = {s: np.where(np.abs(q_tab[s]) > 1e-12, 1.0 - 2.0 * r_tab[s], 1.0) for s in secs}

    print("=== PART (A): SU(3)_c-AVERAGED 5-POCKET INVARIANTS (q_N, q2_N, u_N) ===")
    for s in secs:
        lbls = ('1', '2', '3') if s in ('QU', 'QD', 'UC', 'EC') else ('12', '13', '23')
        for g in range(3):
            qs = " ".join(f"{q_tab[s][g,i]:6.3f}" for i in range(5))
            us = " ".join(f"{u_tab[s][g,i]:+6.3f}" for i in range(5))
            print(f"  {s:2s}({lbls[g]:2s}): q=[{qs}] | u=[{us}]")
    print("  10-plet sector agreement max|diff| per pocket (12,13,18,25,38):")
    for a, b in (('QU', 'QD'), ('QU', 'UC'), ('QU', 'EC'), ('UC', 'EC')):
        dq = np.max(np.abs(q_tab[a] - q_tab[b]), axis=0); du = np.max(np.abs(u_tab[a] - u_tab[b]), axis=0)
        print(f"    |{a}-{b}|: max|dq|={np.round(dq, 4)} | max|du|={np.round(du, 4)}")
    c_var = {s: np.max([np.ptp(np.einsum('gci,ij,gcj->gc', legs[s], Qs[N], legs[s]), axis=1) for N in PKS]) for s in ('QU', 'QD', 'UC', 'DC')}
    print("  Colour spread max_g ptp_c(q_N):", {k: round(float(v), 4) for k, v in c_var.items()})

    print("\n=== PART (B): POLYNOMIAL SPAN TEST FOR 5p_A LOG-LEG WEIGHTS ===")
    M2, _, c25, _, _ = FIVE_P_A
    M1 = (PHI_GOLD ** 2) * (M2 ** 2); B = LAM38_P6 / c25
    s10_t = np.array([1.0 / M1, 1.0 / M2, 1.0]); sdc_t = np.array([c25, 1.0 / B, B]); sL_t = np.ones(3)
    y9 = np.log(np.concatenate([s10_t, sdc_t, sL_t]))
    y15 = np.log(np.concatenate([s10_t, s10_t, s10_t, sdc_t, sL_t]))
    B0s, Msss, ts = _make_tier1_ctx(); tgt16, _ = get_sm_3L_Mt(1e16, True)
    chi0, m0 = eval_5p_with_legs(ts, B0s, Msss, tgt16, s10_t, sdc_t, sL_t)
    print(f"  5p_A baseline: chi2_17={chi0:.3f}, max17={m0:.4f}x | log_tgts: s10={np.round(np.log(s10_t),4)}, sdc={np.round(np.log(sdc_t),4)}, sL=[0,0,0]")

    q10_avg = 0.25 * (q_tab['QU'] + q_tab['QD'] + q_tab['UC'] + q_tab['EC'])
    u10_avg = 0.25 * (u_tab['QU'] + u_tab['QD'] + u_tab['UC'] + u_tab['EC'])
    r10_avg = 0.25 * (r_tab['QU'] + r_tab['QD'] + r_tab['UC'] + r_tab['EC'])
    q210_avg = 0.25 * (q2_tab['QU'] + q2_tab['QD'] + q2_tab['UC'] + q2_tab['EC'])

    X9_q = np.vstack([q10_avg, q_tab['DC'], q_tab['L']])
    X9_u = np.vstack([u10_avg, u_tab['DC'], u_tab['L']])
    X9_r = np.vstack([r10_avg, r_tab['DC'], r_tab['L']])
    X9_q2 = np.vstack([q210_avg, q2_tab['DC'], q2_tab['L']])
    X15_q = np.vstack([q_tab['QU'], q_tab['UC'], q_tab['EC'], q_tab['DC'], q_tab['L']])
    X15_u = np.vstack([u_tab['QU'], u_tab['UC'], u_tab['EC'], u_tab['DC'], u_tab['L']])

    pk_n = [f'q{N}' for N in PKS]; uk_n = [f'u{N}' for N in PKS]; rk_n = [f'r{N}' for N in PKS]
    C2_15 = np.array([4/3]*6 + [0.0]*3 + [4/3]*3 + [0.0]*3)
    Y_15 = np.array([1/6]*3 + [-2/3]*3 + [1.0]*3 + [1/3]*3 + [-1/2]*3)
    C2_9_ec = np.array([0.0]*3 + [4/3]*3 + [0.0]*3)
    Y_9_ec = np.array([1.0]*3 + [1/3]*3 + [-1/2]*3)
    X9_q_ec = np.vstack([q_tab['EC'], q_tab['DC'], q_tab['L']])
    X9_u_ec = np.vstack([u_tab['EC'], u_tab['DC'], u_tab['L']])

    fits = [
        ("9L pure-5pkt lin(q) no-int", X9_q, y9, pk_n),
        ("9L pure-5pkt lin(q)+1", np.column_stack([np.ones(9), X9_q]), y9, ['1'] + pk_n),
        ("9L pure-5pkt lin(u)+1", np.column_stack([np.ones(9), X9_u]), y9, ['1'] + uk_n),
        ("9L pure-5pkt lin(r)+1", np.column_stack([np.ones(9), X9_r]), y9, ['1'] + rk_n),
        ("9L pure-5pkt lin(q,q2)+1", np.column_stack([np.ones(9), X9_q, X9_q2]), y9, ['1'] + pk_n + [f'q2_{N}' for N in PKS]),
        ("9L pure-5pkt deg2(q) [OVERFIT?]", *poly2_feats(X9_q)[:1], y9, poly2_feats(X9_q)[1]),
        ("9L pure-5pkt deg2(u) [OVERFIT?]", *poly2_feats(X9_u)[:1], y9, poly2_feats(X9_u)[1]),
        ("9L(EC) 5pkt+SM lin(q)+C2+Y+1", np.column_stack([np.ones(9), X9_q_ec, C2_9_ec, Y_9_ec]), y9, ['1'] + pk_n + ['C2', 'Y']),
        ("9L(EC) 5pkt+SM lin(u)+C2+Y+1", np.column_stack([np.ones(9), X9_u_ec, C2_9_ec, Y_9_ec]), y9, ['1'] + uk_n + ['C2', 'Y']),
        ("15L pure-5pkt lin(q)+1", np.column_stack([np.ones(15), X15_q]), y15, ['1'] + pk_n),
        ("15L pure-5pkt lin(u)+1", np.column_stack([np.ones(15), X15_u]), y15, ['1'] + uk_n),
        ("15L pure-5pkt deg2(q)", poly2_feats(X15_q)[0], y15, poly2_feats(X15_q)[1]),
        ("15L pure-5pkt deg2(u)", poly2_feats(X15_u)[0], y15, poly2_feats(X15_u)[1]),
        ("15L 5pkt+SM lin(q)+C2+Y+1", np.column_stack([np.ones(15), X15_q, C2_15, Y_15]), y15, ['1'] + pk_n + ['C2', 'Y']),
        ("15L 5pkt+SM lin(u)+C2+Y+1", np.column_stack([np.ones(15), X15_u, C2_15, Y_15]), y15, ['1'] + uk_n + ['C2', 'Y']),
        ("15L 5pkt+SM deg2(q)+C2+Y", np.column_stack([poly2_feats(X15_q)[0], C2_15, Y_15]), y15, poly2_feats(X15_q)[1] + ['C2', 'Y']),
    ]
    for nm, A, y, cnms in fits:
        _, yhat, rk, dof, _, _ = fit_report(nm, A, y, cnms)
        if dof > 0 or nm.startswith("9L(EC) 5pkt+SM") or "deg2" in nm:
            if len(yhat) == 9:
                c2, mx17 = eval_5p_with_legs(ts, B0s, Msss, tgt16, np.exp(yhat[:3]), np.exp(yhat[3:6]), np.exp(yhat[6:9]))
            else:
                s10m = np.exp((yhat[:3] + yhat[3:6] + yhat[6:9]) / 3.0)
                c2, mx17 = eval_5p_with_legs(ts, B0s, Msss, tgt16, s10m, np.exp(yhat[9:12]), np.exp(yhat[12:15]))
            print(f"      -> 17-obs check: chi2_17={c2:.3e}, max17={mx17:.4f}x")

    print("\n=== PART (C): COMPLEX DEGREE-2 POCKET PRODUCTS H_M C8^-1 H_N (M != N) ===")
    for tag, Hset in [('probe_lib H_N', Hs), ('intrinsic J12 H_N', Hs_m12)]:
        print(f"  [{tag}] Diagonal r^T (H_M C8^-1 H_N) r (colour-avg) for M<N:")
        best_p = []
        for i, M in enumerate(PKS):
            for N in PKS[i + 1:]:
                P = Hset[M] @ C8i @ Hset[N]
                vals = {s: cavg_quad(legs[s], P) for s in secs}
                max_im = max(float(np.max(np.abs(v.imag))) for v in vals.values())
                ph_rng = max(float(np.ptp(np.angle(v) / math.pi)) for v in vals.values())
                best_p.append((max_im, M, N, vals))
        best_p.sort(reverse=True)
        for max_im, M, N, vals in best_p[:5]:
            print(f"    H_{M}*H_{N}: max|Im|={max_im:.4f}")
            for s in ('QU', 'UC', 'EC', 'DC', 'L'):
                z = vals[s]
                print(f"      {s:2s}: |z|={np.round(np.abs(z),3)} | arg/pi={np.round(np.angle(z)/math.pi, 4)}")
    print("  Off-diagonal join a^T (H_M C8^-1 H_N) b (colour-avg over c, diagonal gen g=g) for top H_25*H_38 & H_13*H_18:")
    for M, N in ((25, 38), (18, 25), (13, 18), (12, 38)):
        P = Hs[M] @ C8i @ Hs[N]
        yu = np.mean(np.einsum('gci,ij,gcj->gc', legs['QU'], P, legs['UC']), axis=1)
        yd = np.mean(np.einsum('gci,ij,gcj->gc', legs['QD'], P, legs['DC']), axis=1)
        yl = np.mean(np.einsum('gci,ij,gcj->gc', legs['EC'], P, legs['L']), axis=1)
        print(f"    H_{M}*H_{N}: arg(U)/pi={np.round(np.angle(yu)/math.pi,4)} | arg(D)/pi={np.round(np.angle(yd)/math.pi,4)} | arg(L)/pi={np.round(np.angle(yl)/math.pi,4)}")
    print(f"\nCompleted in {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
