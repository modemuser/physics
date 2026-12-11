"""Run 2111: Stage-4 Closure (S_3 K_L Protection, P_0 Phase Rule for v_8, Mode-8 Anatomy)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True; warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)

import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, Pcp, Pcp_IDX, canon_vecs, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

RHO, LAM38 = 1.3247179572447461, nl._salem(38)
A, Q = list(Pcp_IDX), [i for i in range(20) if i not in Pcp_IDX]

def eval_vd(ts, Unu, r21, v0, vd, lam, delta, B, c25, wd, wl, tgt16):
    M2 = B ** lam; M1 = (PHI_GOLD ** 2) * (M2 ** 2); Phi = 0.5 * math.pi + delta
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)); D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
    Us = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]; xi = float(la.svdvals(Us)[0] / abs(Us[2, 2]))
    Ds = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]; Ls = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0 / M1, 1.0 / M2, 1.0]), np.array([c25, 1.0 / B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi * np.exp(-1j * Phi) * Us)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd * Phi) * Ds)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * Ls)
    _, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, pr16, f17, dck, float(np.sum(pulls[12:16] ** 2)), dpm

def solve_stage4(B0s, Msss, c25):
    B0 = B0s['38'] + c25 * B0s['25']; Mss = Msss['38'] + c25 * Msss['25']
    assert np.linalg.cond(Mss) < 1e8
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    assert np.linalg.cond(Me) < 1e8 and np.linalg.cond(Me[Q, :]) < 1e8
    X = la.inv(Me); X10, Xnu, XQ = X[:, :10], X[:, A], X[:, Q]
    _, sx, Vhx = la.svd(X10, full_matrices=False)
    assert float(sx[0] / sx[-1]) < 1e8 and np.linalg.cond(Xnu) < 1e8
    U10 = canon_vecs(Vhx.conj().T)
    H_AA = 0.5 * (Xnu.conj().T @ Xnu + (Xnu.conj().T @ Xnu).conj().T)
    assert np.linalg.cond(H_AA) < 1e8
    Gnu0 = la.inv(H_AA)
    Qr, _ = la.qr(Me[Q, :].conj().T, mode='economic')
    Mp = Me[A, :] @ (np.eye(20) - Qr @ Qr.conj().T)
    Gnu_qr = 0.5 * (Mp @ Mp.conj().T + (Mp @ Mp.conj().T).conj().T)
    G0 = Me @ Me.conj().T
    G_QQ = 0.5 * (G0[np.ix_(Q, Q)] + G0[np.ix_(Q, Q)].conj().T)
    G_sch = G0[np.ix_(A, A)] - G0[np.ix_(A, Q)] @ la.solve(G_QQ, G0[np.ix_(Q, A)])
    Qnu, _ = la.qr(Xnu, mode='economic')
    YQ = XQ - Qnu @ (Qnu.conj().T @ XQ)
    m3 = 1.0 / float(la.svdvals(Xnu)[0])
    return Me, U10, Gnu0, Gnu_qr, G_sch, YQ, m3, np.linalg.cond(G_QQ), np.linalg.cond(Me[Q, :])

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1 (Part A): (n_heavy==0 and chi==0) picks Pcp=[('1','2'),('1','3'),('2','3')] identically (3/20); D_{n_heavy}(p) with D(38)^p on LB0 keeps N_nu=3, dG_nu/G0 < 1e-12, PMNS_chi2 ~ 0.451 via QR Schur (cond(Me[Q,:]) < 1e8 while cond(G_QQ) > 1e8), and hits m4/m3 > 1e11 at p=7 (whereas D(m)^p*D(38) stalls < 1e5).")
    print("P2 (Part B): Hypothesis that v_8[9]/v_0[9] real-negative (P0-) or real-positive (P0+) reproduces canon_vecs's 180-deg phase & chi2 < 10 will BE TESTED (fails with chi2 > 130 if arg(v_8[9]/v_0[9]) != 0/180 deg).")
    print("P3 (Part C): Mode-8 improvement (chi2 ~ 16.95 -> 6.91 under rho) decomposes across P0 (k=9) vs ('3','4') (k=7); k=7 alone drives the improvement while k=9 alone worsens chi2.")

    B0s, Msss, ts = _make_tier1_ctx()
    tgt16, g16, *_ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
    g1, g2, g3 = g16[:3]; a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    WD, WL = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    delta = (g2 ** 2 + g3 ** 2) / 8.0; B = 10.0 / math.cos(delta)

    print("\n=== PART A: 20 NEUTRAL STATES (L0 + LB0) & S_3 LIGHT-PLACE PROTECTION ===")
    picked, mirs = [], []
    for idx, r in enumerate(nl.L0_L + nl.LB0_L):
        chi, pr, pls = (0 if idx < 10 else 1), nl.PAIRS[idx % 10], nl.d8['places'][r]
        nh, mir = len(set(pls) & {'4', 'X'}), nl.mir_of(r, 'max_place'); mirs.append(mir)
        if nh == 0 and chi == 0: picked.append(pr)
        print(f"  {idx:2d}: pair={str(pr):10s} chi={chi} n_heavy={nh} mir={mir:2d}{' <-- Pcp' if nh==0 and chi==0 else ''}")
    assert picked == Pcp and len(picked) == 3
    print(f"Verified (n_heavy==0 and chi==0) == Pcp = {picked} (3/20 states).")
    d_raw = np.array([nl.DIST[m] for m in mirs])

    for tag, lam in [('lam38', LAM38), ('rho', RHO)]:
        c25 = (lam ** 6) / B; M2 = B ** lam; M1 = (PHI_GOLD ** 2) * (M2 ** 2)
        Me, U10, Gnu0, Gnu_qr, G_sch, YQ, m3, cGqq, cMeQ = solve_stage4(B0s, Msss, c25)
        dG_qr, dG_sch = la.norm(Gnu_qr - Gnu0)/la.norm(Gnu0), la.norm(G_sch - Gnu0)/la.norm(Gnu0)
        evn, Unu = np.linalg.eigh(Gnu_qr); r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
        v0, v8 = U10[:, 0], U10[:, 8]
        vd0 = (v0 - v8 / M1); vd0 /= la.norm(vd0)
        *_, pm0, _ = eval_vd(ts, Unu, r21, v0, vd0, lam, delta, B, c25, WD, WL, tgt16)
        print(f"\n--- PART A ({tag}={lam:.12f}): cond(G_QQ)={cGqq:.2e} (>1e8), cond(Me[Q,:])={cMeQ:.2e} (<1e8), dG_qr={dG_qr:.2e}, dG_sch={dG_sch:.2e} ---")
        for mname, lb_fn in [('D(38)^p on LB0', lambda p: np.full(10, nl.DIST[38] ** p)),
                             ('D(m)^p*D(38) on LB0', lambda p: (d_raw[10:] ** p) * nl.DIST[38])]:
            print(f"  [{mname}]  p | N_nu | m4/m3     | dG_nu/G0 | PMNS_chi2")
            for p in (1, 2, 4, 7, 13):
                dq = np.concatenate([[d_raw[i] ** p for i in range(10) if i not in A], lb_fn(p)])
                s0 = dq.min(); m4 = s0 / float(la.svdvals(YQ * (s0 / dq)[None, :])[0])
                nnu = int(np.sum(la.svdvals(np.diag(np.where(np.arange(20)[:, None] == Q, dq[:, None], 1.0).sum(1) if False else np.array([1.0 if i in A else dq[Q.index(i)] for i in range(20)])) @ Me)[::-1] < 10.0 * float(la.svdvals(np.diag([1.0 if i in A else dq[Q.index(i)] for i in range(20)]) @ Me)[::-1][2]))) if max(dq) < 1e4 else (3 if m4 / m3 > 10.0 else -1)
                print(f"                  {p:2d} | {nnu:4d} | {m4/m3:9.3e} | {dG_qr:8.2e} | {pm0:9.4f}")

        print(f"\n=== PART B ({tag}): v_0 vs v_8 COMPONENT TABLE & P_0 PHASE ALIGNMENT ===")
        print("  k | pair       | |v0[k]|  | |v8[k]|  | |v8/v0|  | arg(v8/v0) deg")
        for k, pr in enumerate(nl.PAIRS):
            rt = v8[k] / v0[k]
            print(f"  {k} | {str(pr):10s} | {abs(v0[k]):.6f} | {abs(v8[k]):.6f} | {abs(rt):8.4f} | {math.degrees(np.angle(rt)):+9.3f}")
        phi9, phi7, phi4 = [math.degrees(np.angle(v8[k] / v0[k])) for k in (9, 7, 4)]
        tests = [('canon (-v8, th=180)', 180.0, -v8), ('canon (+v8, th=0)', 0.0, v8),
                 ('P0- (-v8*e^-iphi9)', (180.0 - phi9) % 360.0, -v8 * np.exp(-1j * math.radians(phi9))),
                 ('P0+ (+v8*e^-iphi9)', (-phi9) % 360.0, v8 * np.exp(-1j * math.radians(phi9))),
                 ('k7- (-v8*e^-iphi7)', (180.0 - phi7) % 360.0, -v8 * np.exp(-1j * math.radians(phi7))),
                 ('k7+ (+v8*e^-iphi7)', (-phi7) % 360.0, v8 * np.exp(-1j * math.radians(phi7))),
                 ('k4- (-v8*e^-iphi4)', (180.0 - phi4) % 360.0, -v8 * np.exp(-1j * math.radians(phi4))),
                 ('k4+ (+v8*e^-iphi4)', (-phi4) % 360.0, v8 * np.exp(-1j * math.radians(phi4)))]
        for lbl, th, v8a in tests:
            vd = v0 + v8a / M1; vd /= la.norm(vd)
            c2, m17, pl, *_ = eval_vd(ts, Unu, r21, v0, vd, lam, delta, B, c25, WD, WL, tgt16)
            wi = int(np.argmax(np.abs(pl)))
            print(f"  {lbl:20s}: theta={th:7.3f} deg (d_vs_180={(th-180+180)%360-180:+8.3f}) | chi2={c2:8.4f} | max17={m17:.4f}x | worst={NAMES17[wi]}({pl[wi]:+.2f}s)")

        if tag == 'rho':
            print(f"\n=== PART C (rho): MODE-8 COMPONENT ABLATION & c_d=0 REFERENCE ===")
            for lbl, idxs in [('(i) k=9 only (P0)', [9]), ('(ii) k=7 only (3,4)', [7]), ('(iii) k in {7,9}', [7, 9]),
                              ('(iv) CR w/o P0', [2, 3, 5, 6, 7, 8]), ('(v) full v8', list(range(10))), ('(vi) cd=0 (no v8)', [])]:
                v8m = np.zeros_like(v8);
                if idxs: v8m[idxs] = v8[idxs]
                vd = v0 - v8m / M1; vd /= la.norm(vd)
                c2, m17, pl, pr16, f17, dck, _, _ = eval_vd(ts, Unu, r21, v0, vd, lam, delta, B, c25, WD, WL, tgt16)
                wi = int(np.argmax(np.abs(pl)))
                print(f"  {lbl:20s}: chi2={c2:7.4f} | max17={m17:.4f}x | worst={NAMES17[wi]:7s}({pl[wi]:+6.2f}s) | b/s={pl[3]:+6.2f}s")
            print("\n--- FULL 17-OBSERVABLE PULL TABLE (c_d = 0 under rho) ---")
            for i in range(17):
                pv, tv = (pr16[i], tgt16[i]) if i < 16 else (dck, NUFIT24['d_ckm'])
                print(f"  {NAMES17[i]:7s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pl[i]:+6.2f}s")
    print(f"\nRuntime: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
