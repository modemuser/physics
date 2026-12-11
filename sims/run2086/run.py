"""Run 2086: Complex Part-2 Tower Weights vs Part-3 Phases (cond < 1e8 checked everywhere)."""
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
from sims.run2054.run import P0, Pc, P10_ORD, Pcp_IDX, H_DN_ALL, H_UP_ALL, NAMES17, B_RAW, canon_vecs, mk_m_basis10, precompute_neu_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

CHG_IDX = list(range(12)) + [16]
PMNS_IDX = [12, 13, 14, 15]
COND_MAX = 1e8

def build_basis_tensors():
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    Bc = {k: B_RAW[k].conj() for k in ('38', '25', '18')}
    return {
        'TU25': mk_m_basis10(Bc['25'], qu5, uc5, H_UP_ALL, 'N_sym'),
        'TU18': mk_m_basis10(Bc['18'], qu5, uc5, H_UP_ALL, 'N_sym'),
        'TD38': mk_m_basis10(Bc['38'], qd5, dc10, H_DN_ALL, 'N_sym', None, qu5),
        'TD25': mk_m_basis10(Bc['25'], qd5, dc10, H_DN_ALL, 'N_sym', None, qu5),
        'TL25': mk_m_basis10(Bc['25'], ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True),
        'TL18': mk_m_basis10(Bc['18'], ec5, lm10, H_DN_ALL, 'N_sym', cal10, None, True),
    }

def neu_solve_c(B0s, Msss, c25_c):
    # H_nu = B_38 + c25 * B_25 => Hm_nu = H_nu.conj() = B_38.conj() + conj(c25) * B_25.conj()
    B0 = B0s['38'] + np.conj(c25_c) * B0s['25']
    Mss = Msss['38'] + np.conj(c25_c) * Msss['25']
    if np.linalg.cond(Mss) >= COND_MAX: return None
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10 = canon_vecs(U10)
    Gsub = G20i[np.ix_(Pcp_IDX, Pcp_IDX)]
    if np.linalg.cond(Gsub) >= COND_MAX: return None
    Gnu = la.inv(Gsub)
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return U10, Unu, r21

def eval_general(ts, B0s, Msss, tgt, M2, c25_abs, th25_pi, xiu_arg, au_pi, ad_pi, al_pi, cu, cd, cl=0.0):
    rn = neu_solve_c(B0s, Msss, c25_abs * np.exp(1j * th25_pi * math.pi))
    if rn is None: return None
    U10, Unu, r21 = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    B, cd_mix = LAM38_P6 / c25_abs, -1.0 / M1
    vd = v0 + cd_mix * v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU25'], (0, 0)) + np.conj(cu) * np.tensordot(np.conj(v0), ts['TU18'], (0, 0))
    D5 = np.tensordot(vd, ts['TD38'], (0, 0)) + np.conj(cd) * np.tensordot(vd, ts['TD25'], (0, 0))
    L5 = np.tensordot(v0, ts['TL25'], (0, 0)) + np.conj(cl) * np.tensordot(v0, ts['TL18'], (0, 0))
    if np.linalg.cond(U5[3:5, 3:5]) >= COND_MAX or np.linalg.cond(D5[3:, 3:]) >= COND_MAX or np.linalg.cond(L5[3:, 3:]) >= COND_MAX:
        return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    xiu = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2])) if xiu_arg == '4p' else float(xiu_arg)
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
    sdc = np.array([c25_abs, 1.0 / B, B], float)
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * L_sch)
    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if m16 >= COND_MAX: return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return dict(chi2=float(np.sum(pulls**2)), chi2_chg=float(np.sum(pulls[CHG_IDX]**2)),
                chi2_pmns=float(np.sum(pulls[PMNS_IDX]**2)), max17=m17, pulls=pulls, xiu=xiu,
                mats=(U5[:3, :3], U_sch, D5[:3, :3], D_sch, L5[:3, :3], L_sch))

def fit_box(fn, p0, lo, hi, max_nfev=300):
    opt = least_squares(lambda p: (lambda r: np.ones(17)*50.0 if r is None else r['pulls'])(fn(p)),
                        p0, bounds=(lo, hi), ftol=1e-11, xtol=1e-11, gtol=1e-11, max_nfev=max_nfev)
    return opt.x, fn(opt.x)

def wrap_pi(x): return ((x / math.pi + 1.0) % 2.0) - 1.0

def rel_phases(m, m0):
    out = []
    for k in range(3):
        M3, Ms, M30, Ms0 = m[2*k], m[2*k+1], m0[2*k], m0[2*k+1]
        d_frob = wrap_pi(np.angle(np.vdot(M3, Ms)) - np.angle(np.vdot(M30, Ms0)))
        d_22 = wrap_pi(np.angle(Ms[2, 2] / M3[2, 2]) - np.angle(Ms0[2, 2] / M30[2, 2]))
        out.append((d_frob, d_22))
    return out

def fmt(r):
    wp = int(np.argmax(np.abs(r['pulls'])))
    return f"chi2={r['chi2']:.3f} (chg={r['chi2_chg']:.3f}, pmns={r['chi2_pmns']:.3f}) max17={r['max17']:.4f}x worst={NAMES17[wp]}({r['pulls'][wp]:+.2f}s)"

def main():
    t0 = time.time()
    B0s, Msss = precompute_neu_basis(('38', '25'))
    ts = build_basis_tensors()
    tgt, _ = get_sm_3L_Mt(1e16, True)
    p5_0 = [21.1925, 0.53547, 13.9763, -0.52073, 0.30303]
    x5, r5 = fit_box(lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], 0.0, p[2], p[3], p[4], -p[3]-p[4], -1/3, 1/8),
                     p5_0, [10, 0.2, 4, -1, -1], [40, 0.9, 30, 1, 1], 400)
    x4, r4 = fit_box(lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], 0.0, '4p', p[2], p[3], -p[2]-p[3], -1/3, 1/8),
                     [x5[0], x5[1], x5[3], x5[4]], [10, 0.2, -1, -1], [40, 0.9, 1, 1], 400)
    m0 = eval_general(ts, B0s, Msss, tgt, x5[0], x5[1], 0.0, x5[2], 0, 0, 0, -1/3, 1/8)['mats']
    print(f"[Base 5p_A] {fmt(r5)} | M2={x5[0]:.4f} c25={x5[1]:.5f} xiu={x5[2]:.4f} au={x5[3]:+.4f}pi ad={x5[4]:+.4f}pi al={-x5[3]-x5[4]:+.4f}pi ad/al={x5[4]/(-x5[3]-x5[4]):.4f}")
    print(f"[Base 4p  ] {fmt(r4)} | M2={x4[0]:.4f} c25={x4[1]:.5f} xiu={r4['xiu']:.4f} au={x4[2]:+.4f}pi ad={x4[3]:+.4f}pi al={-x4[2]-x4[3]:+.4f}pi ad/al={x4[3]/(-x4[2]-x4[3]):.4f}")

    # Test 1: Complex c25 in H_nu ONLY, au=ad=al=0 (24-pt grid + 4D refine)
    _, r0_noa = fit_box(lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], 0.0, p[2], 0, 0, 0, -1/3, 1/8),
                        [x5[0], x5[1], x5[2]], [10, 0.15, 2], [45, 1.2, 40], 150)
    g1 = []
    for th in np.linspace(-1.0, 1.0, 24, endpoint=False):
        xg, rg = fit_box(lambda p, t=th: eval_general(ts, B0s, Msss, tgt, p[0], p[1], t, p[2], 0, 0, 0, -1/3, 1/8),
                         [x5[0], x5[1], x5[2]], [10, 0.15, 2], [45, 1.2, 40], 60)
        if rg is not None: g1.append((rg['chi2'], th, xg, rg))
    g1.sort(key=lambda z: z[0])
    best1 = min((fit_box(lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[2], p[3], 0, 0, 0, -1/3, 1/8),
                         [xg[0], xg[1], th, xg[2]], [10, 0.15, -1.0, 2], [45, 1.2, 1.0, 40], 250) for _, th, xg, _ in g1[:3]),
                key=lambda z: 1e9 if z[1] is None else z[1]['chi2'])
    print(f"\n[Test 1] th25=0 (au=ad=al=0): {fmt(r0_noa)}")
    print(f"  Grid top3 th/pi={[round(float(z[1]),3) for z in g1[:3]]} chi2={[round(z[0],1) for z in g1[:3]]}")
    print(f"  Refined: {fmt(best1[1])} | M2={best1[0][0]:.4f} |c25|={best1[0][1]:.5f} th25={best1[0][2]:+.4f}pi xiu={best1[0][3]:.4f}")

    # Test 2: Complex (th_nu, th_u, th_d) on (c25, -1/3, +1/8), au=ad=al=0
    rng = np.random.default_rng(42)
    def run_t2(name, fn, p0s, lo, hi):
        cand = []
        for p0 in p0s:
            x, r = fit_box(fn, p0, lo, hi, 65)
            if r is not None: cand.append((r['chi2'], x))
        cand.sort(key=lambda z: z[0])
        xb, rb = min((fit_box(fn, x, lo, hi, 260) for _, x in cand[:2]), key=lambda z: 1e9 if z[1] is None else z[1]['chi2'])
        rp = rel_phases(rb['mats'], m0)
        print(f"  {name}: {fmt(rb)}")
        print(f"    params={np.round(xb, 5).tolist()} | eff_Schur(Frob)=[{rp[0][0]:+.3f}, {rp[1][0]:+.3f}, {rp[2][0]:+.3f}]pi (22)=[{rp[0][1]:+.3f}, {rp[1][1]:+.3f}, {rp[2][1]:+.3f}]pi")
        return xb, rb

    print("\n[Test 2] Complex Part-2 weights, au=ad=al=0:")
    b1 = best1[0]
    s2a = [[b1[0], b1[1], b1[3], b1[2], 0, 0], [x5[0], x5[1], x5[2], 0, 0, 0]] + [[x5[0], x5[1], x5[2], *rng.uniform(-1, 1, 3)] for _ in range(10)]
    x2a, _ = run_t2("2a fixed(1/3,1/8,cl=0)", lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[3], p[2], 0, 0, 0, -(1/3)*np.exp(1j*p[4]*math.pi), (1/8)*np.exp(1j*p[5]*math.pi), 0.0),
                    s2a, [10, 0.15, 2, -1, -1, -1], [45, 1.2, 40, 1, 1, 1])
    s2b = [list(x2a) + [0.2, t] for t in np.linspace(-1, 1, 6, endpoint=False)] + [list(x2a) + [rng.uniform(0.05, 0.8), rng.uniform(-1, 1)] for _ in range(6)]
    x2b, _ = run_t2("2b +complex cl18     ", lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[3], p[2], 0, 0, 0, -(1/3)*np.exp(1j*p[4]*math.pi), (1/8)*np.exp(1j*p[5]*math.pi), p[6]*np.exp(1j*p[7]*math.pi)),
                    s2b, [10, 0.15, 2, -1, -1, -1, 0, -1], [45, 1.2, 40, 1, 1, 1, 1.5, 1])
    s2c = [list(x2a) + [1/3, 1/8]] + [[x5[0], rng.uniform(0.3, 0.8), x5[2], *rng.uniform(-1, 1, 3), rng.uniform(0.05, 1.0), rng.uniform(0.05, 1.0)] for _ in range(11)]
    run_t2("2c free |cu|,|cd|    ", lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[3], p[2], 0, 0, 0, -p[6]*np.exp(1j*p[4]*math.pi), p[7]*np.exp(1j*p[5]*math.pi), 0.0),
           s2c, [10, 0.15, 2, -1, -1, -1, 0, 0], [45, 1.2, 40, 1, 1, 1, 2.0, 2.0])
    s2d = [list(x2b) + [1/3, 1/8]] + [[x2b[0], x2b[1], x2b[2], *rng.uniform(-1, 1, 3), rng.uniform(0.05, 0.8), rng.uniform(-1, 1), rng.uniform(0.1, 1.0), rng.uniform(0.05, 0.8)] for _ in range(9)]
    run_t2("2d free |cu|,|cd|+cl ", lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[3], p[2], 0, 0, 0, -p[8]*np.exp(1j*p[4]*math.pi), p[9]*np.exp(1j*p[5]*math.pi), p[6]*np.exp(1j*p[7]*math.pi)),
           s2d, [10, 0.15, 2, -1, -1, -1, 0, -1, 0, 0], [45, 1.2, 40, 1, 1, 1, 1.5, 1, 2.0, 2.0])

    # Test 3: Complex th25 alongside 5p_A and 4p
    print("\n[Test 3] Complex th25 alongside 5p_A and 4p:")
    fn5c = lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[5], p[2], p[3], p[4], -p[3]-p[4], -1/3, 1/8)
    xl5, rl5 = fit_box(fn5c, list(x5) + [0.0], [10, 0.2, 4, -1, -1, -1], [40, 0.9, 30, 1, 1, 1], 280)
    g3 = sorted([(lambda z: (1e9 if z[1] is None else z[1]['chi2'], z[0], z[1]))(fit_box(fn5c, list(x5)+[t], [10,0.2,4,-1,-1,-1], [40,0.9,30,1,1,1], 80)) for t in np.linspace(-1, 1, 8, endpoint=False)], key=lambda z: z[0])
    xg5, rg5 = fit_box(fn5c, g3[0][1], [10, 0.2, 4, -1, -1, -1], [40, 0.9, 30, 1, 1, 1], 280)
    for tag, x, r in [("5p_A+th25(loc)", xl5, rl5), ("5p_A+th25(glb)", xg5, rg5)]:
        print(f"  {tag}: {fmt(r)} | M2={x[0]:.4f} |c25|={x[1]:.5f} xiu={x[2]:.4f} th25={x[5]:+.4f}pi au={x[3]:+.4f}pi ad={x[4]:+.4f}pi al={-x[3]-x[4]:+.4f}pi ad/al={x[4]/(-x[3]-x[4]):.4f}")
    fn4c = lambda p: eval_general(ts, B0s, Msss, tgt, p[0], p[1], p[4], '4p', p[2], p[3], -p[2]-p[3], -1/3, 1/8)
    xl4, rl4 = fit_box(fn4c, list(x4) + [0.0], [10, 0.2, -1, -1, -1], [40, 0.9, 1, 1, 1], 280)
    g4 = sorted([(lambda z: (1e9 if z[1] is None else z[1]['chi2'], z[0], z[1]))(fit_box(fn4c, list(x4)+[t], [10,0.2,-1,-1,-1], [40,0.9,1,1,1], 80)) for t in np.linspace(-1, 1, 8, endpoint=False)], key=lambda z: z[0])
    xg4, rg4 = fit_box(fn4c, g4[0][1], [10, 0.2, -1, -1, -1], [40, 0.9, 1, 1, 1], 280)
    for tag, x, r in [("4p+th25(loc)  ", xl4, rl4), ("4p+th25(glb)  ", xg4, rg4)]:
        print(f"  {tag}: {fmt(r)} | M2={x[0]:.4f} |c25|={x[1]:.5f} xiu={r['xiu']:.4f} th25={x[4]:+.4f}pi au={x[2]:+.4f}pi ad={x[3]:+.4f}pi al={-x[2]-x[3]:+.4f}pi ad/al={x[3]/(-x[2]-x[3]):.4f}")
    print(f"\nElapsed: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
