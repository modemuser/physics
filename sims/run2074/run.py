"""Run 2074: Strict (cond<1e8) 6x6 P_cp scan, M_ss-only m_4X, and bg='h_mir_max'."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import P0, Pcp, Pcp_IDX, CROSS, B_RAW, canon_vecs, precompute_neu_basis, NAMES17
from sims.run2057.run import SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx, MT_POLE
from sims.run2058.run import PHI_GOLD
from sims.run2071.run import P5A, LB, UB, CHG_I, PM_I, get_5blk, pulls_from_5blk, full_G10_Meff

COND_MAX = 1e8
CR10, P0_I = [nl.PIDX[pr] for pr in CROSS], nl.PIDX[P0]
iL6 = Pcp_IDX + [10 + i for i in Pcp_IDX]
iS6 = [i for i, r in enumerate(nl.S20_L) if nl.d8['places'][r] in (set(Pcp) | {(b, a) for (a, b) in Pcp})]
lin = lambda M, x: M['38'] + x[0]*M['25'] + x[1]*M['18'] + x[2]*M['13']

def csv(M):
    sv = la.svdvals(M); m = float(sv[-1])
    return (float(sv[0]) / m if m > 0 else np.inf), m

def solve_6x6(B0, Mss):
    B6, M6 = B0[np.ix_(iL6, iS6)], Mss[np.ix_(iS6, iS6)]
    cM, sM = csv(M6)
    if cM >= COND_MAX: return None
    Me6 = -B6 @ la.inv(M6) @ B6.conj().T; U6, sv6, _ = la.svd(Me6)
    cMe, sMe = float(sv6[0] / max(sv6[-1], 1e-300)), float(sv6[-1])
    if cMe >= COND_MAX: return None
    G6i = (U6 * (1.0 / sv6 ** 2)) @ U6.conj().T; G3i = 0.5 * (G6i[:3, :3] + G6i[:3, :3].conj().T)
    cG, sG = csv(G3i)
    if cG >= COND_MAX: return None
    evn, Unu = np.linalg.eigh(0.5 * (la.inv(G3i) + la.inv(G3i).conj().T))
    return Unu, float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0])), [('M6', cM, sM), ('Me6', cMe, sMe), ('G3i', cG, sG)]

def solve_10x10(B0, Mss):
    cM, sM = csv(Mss); logs = [('Mss', cM, sM)]
    if cM >= COND_MAX: return False, logs
    Me = -B0 @ la.inv(Mss) @ B0.conj().T; U, sv, _ = la.svd(Me)
    cMe, sMe = float(sv[0] / max(sv[-1], 1e-300)), float(sv[-1]); logs.append(('Me', cMe, sMe))
    if cMe >= COND_MAX: return False, logs
    G20i = (U * (1.0 / sv ** 2)) @ U.conj().T; G10i = 0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T)
    cG10, sG10 = csv(G10i); logs.append(('G10i', cG10, sG10))
    if cG10 >= COND_MAX: return False, logs
    ev10, U10 = np.linalg.eigh(0.5 * (la.inv(G10i) + la.inv(G10i).conj().T))
    Gpi = 0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T)
    cGp, sGp = csv(Gpi); logs.append(('Gpi', cGp, sGp))
    if cGp >= COND_MAX: return False, logs
    evp, Upcp = np.linalg.eigh(0.5 * (la.inv(Gpi) + la.inv(Gpi).conj().T))
    U3p, _ = np.linalg.qr(U10[Pcp_IDX, :3])
    return True, (canon_vecs(U10), np.sqrt(np.maximum(ev10, 0.0)), Upcp, float((evp[1] - evp[0]) / max(1e-30, evp[2] - evp[0])),
                  U3p, float((ev10[1] - ev10[0]) / max(1e-30, ev10[2] - ev10[0])), logs)

def pmns_Ue(Ue, Unu, r21, tgt):
    Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2]) ** 2); c13 = max(1e-30, 1.0 - s13)
    pm = np.array([float(abs(Up[0, 1]) ** 2) / c13, float(abs(Up[1, 2]) ** 2) / c13, s13, r21])
    pl = np.log(np.maximum(pm / tgt[12:16], 1e-12)) / SIGMA17_PDG[12:16]
    return float(np.sum(pl ** 2)), pm, pl

def scan_6x6(B0s, Msss, Ue0, tgt):
    g, hits = np.linspace(-2.0, 2.0, 15), []
    for c25 in g:
        for c18 in g:
            for c13 in g:
                r = solve_6x6(lin(B0s, (c25, c18, c13)), lin(Msss, (c25, c18, c13)))
                if r is not None:
                    c2, pm, _ = pmns_Ue(Ue0, r[0], r[1], tgt)
                    if c2 < 500.0: hits.append((c2, (c25, c18, c13), pm))
    hits.sort(key=lambda x: x[0])
    best = (1e9,)
    for sd in [(0.371, -0.381, 0.0), (0.535474, 0.0, 0.0)] + [h[1] for h in hits[:10]]:
        o1 = least_squares(lambda x: np.ones(4)*50.0 if (r:=solve_6x6(lin(B0s,x),lin(Msss,x))) is None else pmns_Ue(Ue0,r[0],r[1],tgt)[2], sd, bounds=([-5]*3,[5]*3), max_nfev=100)
        if (r1 := solve_6x6(lin(B0s, o1.x), lin(Msss, o1.x))) is not None:
            c2, pm, _ = pmns_Ue(Ue0, r1[0], r1[1], tgt)
            if c2 < best[0]: best = (c2, o1.x, pm, r1[2], r1[0], r1[1])
    return len(hits), len(g)**3, hits, best

def build_bg(bg='uniform'):
    w10 = np.ones(10, np.complex128) if bg == 'uniform' else np.array(
        [nl.DIST[nl.mir_of(nl.L0[p], 'max_place' if bg == 'h_mir_max' else 'root_storey')] for p in nl.PAIRS], np.complex128)
    B0s, Msss = {}, {}
    for k in ('38', '25', '18', '13'):
        Hm = B_RAW[k].conj(); B0, Mss = np.zeros((20, 20), np.complex128), np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            B0[i, j] += nl.eps(a, b) * nl.sgm(h) * (np.conj(w10[pi]) if ilb else w10[pi]) * Hm[nl.INDEX[a], nl.INDEX[b]] * nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        for i, j, a, b, s in nl.NEU_M:
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
        B0s[k], Msss[k] = B0, Mss
    return B0s, Msss

def main():
    t0 = time.time(); B0s, Msss = precompute_neu_basis(('38', '25', '18', '13'))
    _, _, ts = _make_tier1_ctx(('38', '25')); tgt, _ = get_sm_3L_Mt(1e16, True)
    U5r, D5r, L5r = get_5blk(ts, full_G10_Meff(B0s, Msss, 0.535474, 0.0)[0][:, 0])
    s10 = np.array([1.0 / ((PHI_GOLD ** 2) * (P5A[0] ** 2)), 1.0 / P5A[0], 1.0])
    Lc0 = s10[:, None] * (L5r[:3, :3] - np.exp(1j * (-P5A[4] - P5A[5]) * math.pi) * (L5r[:3, 3:] @ la.pinv(L5r[3:, 3:]) @ L5r[3:, :3]))
    _, Ue0 = np.linalg.eigh(0.5 * (Lc0.conj().T @ Lc0 + (Lc0.conj().T @ Lc0).conj().T))

    print(f"=== 1. EXHAUSTIVE 6x6 P_cp SCAN (cond < {COND_MAX:.0e}, N_nu=3 exact, Mt_pole={MT_POLE}) ===")
    nh, nt, hits, bf = scan_6x6(B0s, Msss, Ue0, tgt)
    best_j = (1e9,)
    for sd in [tuple(bf[1])] + [h[1] for h in hits[:6]]:
        o2 = least_squares(lambda x: np.ones(17)*50.0 if (r:=solve_6x6(lin(B0s,x[:3]),lin(Msss,x[:3]))) is None else pulls_from_5blk(U5r,D5r,L5r,r[0],r[1],tgt,x[3:])[0], list(sd)+P5A, bounds=([-5]*3+LB,[5]*3+UB), max_nfev=120)
        if (r2 := solve_6x6(lin(B0s, o2.x[:3]), lin(Msss, o2.x[:3]))) is not None:
            pl, m17, pm = pulls_from_5blk(U5r, D5r, L5r, r2[0], r2[1], tgt, o2.x[3:])
            if float(np.sum(pl**2)) < best_j[0]: best_j = (float(np.sum(pl**2)), float(np.sum(pl[PM_I]**2)), float(np.sum(pl[CHG_I]**2)), m17, o2.x, pm, r2[2])
    print(f"Grid hits<500: {nh}/{nt} | Fixed-Ue0 best: c={np.round(bf[1],4)} chi2_pmns={bf[0]:.2f} pmns={np.round(bf[2],5)} conds={[(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in bf[3]]}")
    plf, m17f, _ = pulls_from_5blk(U5r, D5r, L5r, bf[4], bf[5], tgt, P5A)
    print(f"  @5pA: chi2_17={np.sum(plf**2):.2f} chi2_chg={np.sum(plf[CHG_I]**2):.2f} max17={m17f:.3f}x | pulls={dict(zip(NAMES17, np.round(plf,2)))}")
    print(f"  Joint-9p: c={np.round(best_j[4][:3],4)} chi2_17={best_j[0]:.2f} chi2_pmns={best_j[1]:.2f} chi2_chg={best_j[2]:.2f} max17={best_j[3]:.2f}x pmns={np.round(best_j[5],5)}")
    ok_bf10, r_bf10 = solve_10x10(lin(B0s, bf[1]), lin(Msss, bf[1]))
    print(f"  10x10 @best6x6: {'FAIL '+str([(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in r_bf10]) if not ok_bf10 else f'm4/m3={r_bf10[1][3]/max(r_bf10[1][2],1e-30):.2f} n_lt={int(np.sum(r_bf10[1]<0.05*r_bf10[1][-1]))} chi2_pcp={pmns_Ue(Ue0,r_bf10[2],r_bf10[3],tgt)[0]:.2f}'}")

    print(f"\n=== 2. m_4X ONLY IN M_ss (ALL 10 L0 IN B0, cond < {COND_MAX:.0e}) ===")
    S4X = {r for r in nl.S20_L if nl.d8['places'][r] in (('4', 'X'), ('X', '4'))}; i4X = [i for i, r in enumerate(nl.S20_L) if r in S4X]
    M_s4x = np.zeros((20, 20), np.complex128)
    for i, j, a, b, s in nl.NEU_M:
        if s in S4X: M_s4x[i, j] += nl.eps(a, b) * nl.sgm(s) * B_RAW['38'].conj()[nl.INDEX[a], nl.INDEX[b]] * nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
    P4X = np.zeros((20, 20), np.complex128); P4X[i4X, i4X] = 1.0
    P_B0cr = np.zeros((20, 20), np.complex128); P_B0cr[CR10 + [P0_I], CR10 + [P0_I]] = 1.0
    for ctag, cvec in [('(0.371,-0.381,0)', (0.371, -0.381, 0.0)), ('best6x6', tuple(bf[1]))]:
        B0_b, Mss_b = lin(B0s, cvec), lin(Msss, cvec)
        for tag, dM, lam in [('M_s4x', M_s4x, 1e2), ('M_s4x', M_s4x, 1e3), ('M_s4x+10*P4X', M_s4x+10*P4X, 1e2), ('M_s4x+B0cr', M_s4x+0.01*(B0_b.conj().T@P_B0cr@B0_b), 1e2)]:
            ok, res = solve_10x10(B0_b, Mss_b + lam * dM)
            if not ok: print(f"{ctag} {tag} L={lam:.0e}: FAIL {[(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in res]}"); continue
            ev_m, c2p, c2e = res[1], pmns_Ue(Ue0, res[2], res[3], tgt)[0], pmns_Ue(Ue0, res[4], res[5], tgt)[0]
            print(f"{ctag} {tag} L={lam:.0e}: rk={np.linalg.matrix_rank(dM,1e-9)} m4/m3={ev_m[3]/max(ev_m[2],1e-30):.2f} n_lt={int(np.sum(ev_m<0.05*ev_m[-1]))} wPcp3={float(np.sum(np.abs(res[0][Pcp_IDX,:3])**2)):.2f} chi2_pcp={c2p:.1f} chi2_eig3={c2e:.1f} conds={[(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in res[6]]}")
    o_m = least_squares(lambda x: np.ones(4)*50.0 if not (r:=solve_10x10(lin(B0s,x[:3]),lin(Msss,x[:3])+1e2*(M_s4x+x[3]*P4X)))[0] else pmns_Ue(Ue0,r[1][2],r[1][3],tgt)[2], [0.371,-0.381,0.0,10.0], bounds=([-3,-3,-3,-100],[3,3,3,100]), max_nfev=80)
    ok_m, rm = solve_10x10(lin(B0s, o_m.x[:3]), lin(Msss, o_m.x[:3]) + 1e2 * (M_s4x + o_m.x[3] * P4X))
    if ok_m: print(f"Opt M_ss(c,alpha) L=1e2: x={np.round(o_m.x,4)} m4/m3={rm[1][3]/max(rm[1][2],1e-30):.2f} n_lt={int(np.sum(rm[1]<0.05*rm[1][-1]))} chi2_pcp={pmns_Ue(Ue0,rm[2],rm[3],tgt)[0]:.2f} chi2_eig3={pmns_Ue(Ue0,rm[4],rm[5],tgt)[0]:.2f}")

    print(f"\n=== 3. MIRROR BACKGROUNDS bg='h_mir_max' & 'h_mir_root' (cond < {COND_MAX:.0e}) ===")
    for bg in ('h_mir_max', 'h_mir_root'):
        Bbg, Mbg = build_bg(bg); nhb, ntb, _, bbf = scan_6x6(Bbg, Mbg, Ue0, tgt)
        print(f"{bg} 6x6_scan: hits<500={nhb}/{ntb} best_c={np.round(bbf[1],4)} chi2={bbf[0]:.2f} pmns={np.round(bbf[2],5)} conds={[(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in bbf[3]]}")
        for tag, x in [('(0.371,-0.381,0)', (0.371, -0.381, 0.0)), ('opt6x6', tuple(bbf[1]))]:
            ok10, r10 = solve_10x10(lin(Bbg, x), lin(Mbg, x))
            print(f"  {bg} 10x10 @{tag}: {'FAIL '+str([(k,f'{c:.2e}',f'{m:.2e}') for k,c,m in r10]) if not ok10 else f'm4/m3={r10[1][3]/max(r10[1][2],1e-30):.2f} n_lt={int(np.sum(r10[1]<0.05*r10[1][-1]))} chi2_pcp={pmns_Ue(Ue0,r10[2],r10[3],tgt)[0]:.2f}'}")
    print(f"Elapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
