"""Run 2110: Island commutants, R^8 pocket/SM subspace traces, root-multiplet means, and 3/5 check."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import time, math
from fractions import Fraction as Fr
import numpy as np
import numpy.linalg as la

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from sims.run2054.run import B_RAW
from physics import labels

fr = lambda x: str(Fr(float(x)).limit_denominator(10000)) if abs(x) > 1e-12 else "0"

def c8_orthonorm(cols, C8):
    """Gram-Schmidt in C8 metric (v^T C8 w = delta), returning 8 x d basis."""
    basis = []
    for v in cols:
        w = np.array(v, dtype=np.float64)
        for b in basis:
            w = w - (b @ C8 @ w) * b
        nrm = w @ C8 @ w
        if nrm > 1e-9:
            basis.append(w / math.sqrt(nrm))
    return np.column_stack(basis) if basis else np.zeros((8, 0))

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: All P_N = inv(C8) @ Q_N are C8-self-adjoint with real eigenvalues; P_38 = K8inv is rank 8.")
    print("P2: Stage-2 coeffs -1/3 (P_u = P25 - P18/3) or +1/8 (P_d = P38 + P25/8) zero/equalize an SM vs gen trace.")
    print("P3: In B_RAW multiplet means, H_u or H_d zeros or hits 3/5 on quark-lepton gaps (QU-EC, DC-LM, 10-5bar).")
    print("P4: 3/5 is uniquely the SU(5) Y normalization (Tr(Y^2), |P_c|/|P_5|), not an E8 pocket trace ratio.\n")

    d8, ops, C8 = nl.d8, nl.ops, nl.d8['C8']
    C8_inv = la.inv(C8)
    Q_MAP = {12: ops['Q12'], 13: ops['Q13'], 18: ops['Q18'], 25: ops['Q25'], 38: ops['Q_K8inv']}
    P_MAP = {N: C8_inv @ Q for N, Q in Q_MAP.items()}
    P_MAP['u'] = P_MAP[25] - (1.0 / 3.0) * P_MAP[18]
    P_MAP['d'] = P_MAP[38] + (1.0 / 8.0) * P_MAP[25]

    # Build SM Cartan subspaces in C8 metric
    gluon_vecs = [d8['R_ARR'][i] for i, r in enumerate(nl.R_LIST) if nl.TL[r].kind == 'gluon']
    w_vecs = [d8['R_ARR'][i] for i, r in enumerate(nl.R_LIST) if nl.TL[r].kind == 'W']
    v_Y = sum(labels.X5[i] * np.array(labels.CS5[i], dtype=np.float64) for i in range(5)) / 30.0
    assert np.allclose(d8['R_ARR'] @ C8 @ v_Y, [float(nl.TL[r].Y) for r in nl.R_LIST], atol=1e-9)

    B_su3 = c8_orthonorm(gluon_vecs, C8)
    B_su2 = c8_orthonorm(w_vecs, C8)
    B_u1 = c8_orthonorm([v_Y], C8)
    assert B_su3.shape[1] == 2 and B_su2.shape[1] == 1 and B_u1.shape[1] == 1
    assert np.allclose(B_su3.T @ C8 @ B_su2, 0, atol=1e-10)
    assert np.allclose(B_su3.T @ C8 @ B_u1, 0, atol=1e-10)
    assert np.allclose(B_su2.T @ C8 @ B_u1, 0, atol=1e-10)

    B_sm = np.hstack([B_su3, B_su2, B_u1])
    # Orthogonal complement for SU(5)_gen
    B_full = c8_orthonorm([B_sm[:, i] for i in range(4)] + list(np.eye(8)), C8)
    B_gen = B_full[:, 4:]
    assert B_gen.shape == (8, 4) and np.allclose(B_sm.T @ C8 @ B_gen, 0, atol=1e-10)
    SUBS = {'SU3_c': B_su3, 'SU2_L': B_su2, 'U1_Y': B_u1, 'SU5_SM': B_sm, 'SU5_gen': B_gen}

    print("=== TEST 1: R^8 POCKET RANK, EIGENVALUES, & SUBSPACE TRACES ===")
    for k, P in P_MAP.items():
        csym = float(np.max(np.abs(P.T @ C8 - C8 @ P)))
        evs = sorted(la.eigvals(P).real)
        rk = int(np.sum(np.abs(evs) > 1e-8))
        tr = float(np.trace(P))
        print(f"P_{k}: rk={rk} tr={fr(tr)} ({tr:.6f}) c8sym={csym:.1e} evs={[round(e, 6) for e in evs]}")
    print("\nRestricted Traces Tr(Proj_S @ P_N) as exact Fractions:")
    hdr = f"{'Op':>5} | " + " | ".join(f"{s:>12}" for s in SUBS) + " | " + f"{'Total':>12}"
    print(hdr)
    print("-" * len(hdr))
    for k, P in P_MAP.items():
        trs = [float(np.trace(B.T @ C8 @ P @ B)) for B in SUBS.values()]
        tot = float(np.trace(P))
        print(f"{str(k):>5} | " + " | ".join(f"{fr(v):>12}" for v in trs) + f" | {fr(tot):>12}")
    print("\nFloat check of restricted traces:")
    for k, P in P_MAP.items():
        trs = [float(np.trace(B.T @ C8 @ P @ B)) for B in SUBS.values()]
        print(f"{str(k):>5} | " + " | ".join(f"{v:12.6f}" for v in trs) + f" | {trs[3]+trs[4]:12.6f}")
    print("E6xA2 check: ||P_12 - 0.75*Proj_SU3|| =", f"{la.norm(P_MAP[12] - 0.75*(B_su3 @ B_su3.T @ C8)):.2e}")
    ev18, V18 = la.eig(P_MAP[18])
    v18_1 = V18[:, int(np.argmin(np.abs(ev18 - 1.0)))].real
    v18_1 /= math.sqrt(float(v18_1 @ C8 @ v18_1))
    print("P_18 eig=1.0 overlaps with (SU3, SU2, U1, gen):", [round(float(la.norm(B.T @ C8 @ v18_1)), 4) for B in (B_su3, B_su2, B_u1, B_gen)])
    P14 = C8_inv @ ops['Q14']
    print("P_14 (m=5): rk=", int(np.sum(np.abs(la.eigvals(P14).real)>1e-8)), "tr=", fr(np.trace(P14)),
          "traces=", [fr(np.trace(B.T @ C8 @ P14 @ B)) for B in SUBS.values()])

    # Test 2: Root-multiplet diagonal & off-diagonal means
    print("\n=== TEST 2: ROOT-MULTIPLET MEANS (B_RAW) ===")
    H_MATS = {
        'B18': B_RAW['18'], 'B25': B_RAW['25'], 'B38': B_RAW['38'],
        'H_u': B_RAW['25'] - (1.0 / 3.0) * B_RAW['18'],
        'H_d': B_RAW['38'] + (1.0 / 8.0) * B_RAW['25'],
        'H_l': B_RAW['25'],
    }
    POOLS = {
        'QU': [nl.INDEX[r] for c in range(3) for r in d8['QUc'][c]],
        'UC': [nl.INDEX[r] for c in range(3) for r in d8['UCc'][c]],
        'QD': [nl.INDEX[r] for c in range(3) for r in d8['QDc'][c]],
        'DC': [nl.INDEX[r] for c in range(3) for r in d8['DCc'][c]],
        'EC': [nl.INDEX[r] for r in d8['EC']],
        'LM': [nl.INDEX[r] for r in d8['LM']],
        'L0': [nl.INDEX[r] for r in nl.L0_L],
        'LB0': [nl.INDEX[r] for r in nl.LB0_L],
        'S20': [nl.INDEX[r] for r in nl.S20_L],
        'gluons': [i for i, r in enumerate(nl.R_LIST) if nl.TL[r].kind == 'gluon'],
    }
    POOLS['10_rep'] = POOLS['QU'] + POOLS['UC'] + POOLS['EC']
    POOLS['10_fullQ'] = POOLS['QU'] + POOLS['QD'] + POOLS['UC'] + POOLS['EC']
    POOLS['5bar_LM'] = POOLS['DC'] + POOLS['LM']
    POOLS['5bar_L0'] = POOLS['DC'] + POOLS['L0']
    print("Pool sizes:", {k: len(v) for k, v in POOLS.items()})

    for nm, H in H_MATS.items():
        diag = np.diag(H).real
        means = {p: float(np.mean(diag[idx])) for p, idx in POOLS.items()}
        rms = {p: float(la.norm(H[np.ix_(idx, idx)] - np.diag(np.diag(H[np.ix_(idx, idx)]))) / len(idx))
               for p, idx in POOLS.items()}
        print(f"\n[{nm}] diag means:")
        print("  " + " ".join(f"{p}={means[p]:.6f}" for p in ('QU','UC','QD','DC','EC','LM','L0','LB0','S20','gluons')))
        print(f"[{nm}] off-diag RMS/N:")
        print("  " + " ".join(f"{p}={rms[p]:.6f}" for p in ('QU','UC','QD','DC','EC','LM','L0','LB0','S20','gluons')))
        print(f"[{nm}] gaps: QU-EC={means['QU']-means['EC']:.6f} ({fr(means['QU']-means['EC'])}), "
              f"DC-LM={means['DC']-means['LM']:.6f} ({fr(means['DC']-means['LM'])}), "
              f"10-5bar(LM)={means['10_rep']-means['5bar_LM']:.6f} ({fr(means['10_rep']-means['5bar_LM'])}), "
              f"10f-5bar(L0)={means['10_fullQ']-means['5bar_L0']:.6f} ({fr(means['10_fullQ']-means['5bar_L0'])})")

    # Solve exact c_u, c_d that would zero QU-EC, DC-LM, 10-5bar
    d18, d25, d38 = [np.diag(H_MATS[k]).real for k in ('B18', 'B25', 'B38')]
    for gap_nm, pA, pB in [('QU-EC', 'QU', 'EC'), ('DC-LM', 'DC', 'LM'), ('10-5bar(LM)', '10_rep', '5bar_LM')]:
        g18 = float(np.mean(d18[POOLS[pA]]) - np.mean(d18[POOLS[pB]]))
        g25 = float(np.mean(d25[POOLS[pA]]) - np.mean(d25[POOLS[pB]]))
        g38 = float(np.mean(d38[POOLS[pA]]) - np.mean(d38[POOLS[pB]]))
        cu = -g25 / g18 if abs(g18) > 1e-12 else float('nan')
        cd = -g38 / g25 if abs(g25) > 1e-12 else float('nan')
        print(f"Zero-gap coeffs for {gap_nm}: c_u(B25+c*B18)={cu:.6f} ({fr(cu)}), c_d(B38+c*B25)={cd:.6f} ({fr(cd)})")

    # Test 3: Exact 3/5 structural trace check
    print("\n=== TEST 3: EXACT 3/5 STRUCTURAL TRACE CHECK ===")
    gen1_sm = [r for r in nl.R_LIST if nl.TL[r].kind in ('Q', 'u^c', 'd^c', 'L', 'e^c') and nl.d8['places'][r] in (('1',), ('1','2'))]
    y2_Q = sum(float(nl.TL[r].Y)**2 for r in d8['QUc'][0][:1]*3) # 1 place, 3 colors
    # Standard 1-gen SM sum over 15 Weyl states: Q(6* (1/6)^2) + u^c(3*(2/3)^2) + d^c(3*(1/3)^2) + L(2*(1/2)^2) + e^c(1*1^2)
    tr_Y2 = 6*(1/6)**2 + 3*(2/3)**2 + 3*(1/3)**2 + 2*(1/2)**2 + 1*(1.0)**2
    tr_T3_2 = 3*(2*(0.5)**2) + 2*(0.5)**2  # Q(3 colors * 2 * (1/2)^2) + L(2*(1/2)^2)
    print(f"SM 1-gen: Tr(T3^2)={fr(tr_T3_2)} ({tr_T3_2}), Tr(Y^2)={fr(tr_Y2)} ({tr_Y2}), k_Y = Tr(T3^2)/Tr(Y^2) = {fr(tr_T3_2/tr_Y2)}")
    print(f"5-place colour/all ratio: |P_c|/|P_5| = 3/5 = {3/5}")
    # Check 1/a3(10^16) vs GUT coupling
    a_em_mz, s2w_mz, a3_mz = 1.0/127.951, 0.23122, 0.1179
    a1_mz_gut = (5.0/3.0) * a_em_mz / (1.0 - s2w_mz)
    a2_mz = a_em_mz / s2w_mz
    ln_r = math.log(1e16 / 91.1876)
    b1, b2, b3 = 41.0/10.0, -19.0/6.0, -7.0
    inv_a1_16 = 1.0/a1_mz_gut - b1/(2*math.pi)*ln_r
    inv_a2_16 = 1.0/a2_mz - b2/(2*math.pi)*ln_r
    inv_a3_16 = 1.0/a3_mz - b3/(2*math.pi)*ln_r
    print(f"1-loop SM at 1e16 GeV: 1/a1_GUT={inv_a1_16:.3f}, 1/a2={inv_a2_16:.3f}, 1/a3={inv_a3_16:.3f} (3/5 of 1/a1_unnorm={inv_a1_16*3/5:.3f})")
    print(f"Normalized E8 traces: Tr(P25)/Tr(P38)={np.trace(P_MAP[25]).real/np.trace(P_MAP[38]).real:.6f} ({fr(np.trace(P_MAP[25]).real/np.trace(P_MAP[38]).real)})")
    print(f"  Tr(B25)/Tr(B38)={np.trace(B_RAW['25']).real/np.trace(B_RAW['38']).real:.6f}")
    # Check U5 vs D5 root-matrix traces
    qu5 = [nl.INDEX[r] for r in nl.get_pl(d8['QUc'][0], ['1','2','3','4','X'])]
    uc5 = [nl.INDEX[r] for r in nl.get_pl(d8['UCc'][0], ['1','2','3','4','X'])]
    qd5 = [nl.INDEX[r] for r in nl.get_pl(d8['QDc'][0], ['1','2','3','4','X'])]
    dc10 = [nl.INDEX[r] for r in nl.get_pl(d8['DCc'][0], nl.PAIRS)]
    for nm, H in H_MATS.items():
        trU = float(np.trace(H[np.ix_(qu5, qu5)]).real + np.trace(H[np.ix_(uc5, uc5)]).real)
        trD = float(np.trace(H[np.ix_(qd5, qd5)]).real + 0.5*np.trace(H[np.ix_(dc10, dc10)]).real)
        print(f"  [{nm}] Tr(QU5+UC5)={trU:.6f}, Tr(QD5+DC10/2)={trD:.6f}, ratio={trU/trD if abs(trD)>1e-12 else 0:.6f}")

    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
