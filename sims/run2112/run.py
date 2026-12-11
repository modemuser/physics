"""Run 2112: RG-Scale Triple-Intersection Test & W-Walk / T_infty Transfer-Matrix Anatomy."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import math, time, warnings
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np, scipy.linalg as la
from scipy.optimize import minimize_scalar, brentq
import sims.neu_lib as nl
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary, compute_e8_phase_ratio
from sims.run2054.run import P10_ORD, eval_from_mats, neu_solve_from_basis, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD

RHO = 1.3247179572447461  # plastic constant: x^3 - x - 1 = 0
RHO_P6 = RHO ** 6

def eval_stage3_rho(delta, tanb, B0s, Msss, ts, g_tup, tgt):
    g1, g2, g3, _, yt = g_tup
    a1, a2, a3 = g1*g1/(4*math.pi), g2*g2/(4*math.pi), g3*g3/(4*math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    B, Phi = 10.0 / math.cos(delta), math.pi / 2.0 + delta
    c25 = RHO_P6 / B
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B ** RHO
    M1 = (PHI_GOLD ** 2) * (M2 ** 2)
    vd = v0 + (-1.0 / M1) * v8; vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None]*s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None]*sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd * Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, tanb)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    sc = yt / (math.pi * float(la.svd(Uc, compute_uv=False)[0]))
    return float(np.sum(pulls ** 2)), m17, sc, B, pr16

def eval_at_logmu(logmu, B0s, Msss, ts, cache):
    key = round(float(logmu), 9)
    if key not in cache:
        tgt, g_tup, _, _ = load_sm_1e16_boundary(10.0 ** float(logmu))
        cache[key] = (tgt, g_tup)
    tgt, g_tup = cache[key]
    g1, g2, g3 = g_tup[:3]
    a1, a2, a3 = g1*g1/(4*math.pi), g2*g2/(4*math.pi), g3*g3/(4*math.pi)
    dg = (g2*g2 + g3*g3) / 8.0
    c2, m17, sc, B, pr16 = eval_stage3_rho(dg, math.pi, B0s, Msss, ts, g_tup, tgt)
    dopt = minimize_scalar(lambda d: eval_stage3_rho(d, math.pi, B0s, Msss, ts, g_tup, tgt)[0],
                           bounds=(0.04, 0.28), method='bounded', options={'xatol': 1e-6}).x
    tb_opt = math.pi * (pr16[6] / tgt[6])
    return dict(logmu=float(logmu), ia1=1.0/a1, ia2=1.0/a2, ia3=1.0/a3, dg=dg, B=B,
                chi2=c2, max17=m17, sc=sc, dopt=float(dopt), tbopt=float(tb_opt))

def test2_walk_and_transfer(B_16):
    d8 = nl.d8
    W, J, c8, C8 = np.array(d8['W'], float), np.array(d8['J'], float), np.array(d8['c8'], float), np.array(d8['C8'], float)
    evW, VW = la.eig(W); Vinv = la.inv(VW)
    evJ, _ = la.eig(J); evc8, _ = la.eig(c8)
    fmt = lambda ev: sorted([(round(float(np.angle(z)/math.pi), 6), round(float(abs(z)), 8)) for z in ev])
    print("\n=== TEST 2: W-WALK, J, c8, AND T_infty TRANSFER-MATRIX ANATOMY ===")
    print(f"W  eig (ang/pi, |z|): {fmt(evW)}\nJ  eig (ang/pi, |z|): {fmt(evJ)}\nc8 eig (ang/pi, |z|): {fmt(evc8)}")
    print(f"commutator ||[W,J]||_F = {la.norm(W@J - J@W):.6f}, ||[c8,J]||_F = {la.norm(c8@J - J@c8):.3e}")
    u_angs = np.unique(np.round(np.abs(np.angle(evW)) / math.pi, 6))
    P_W = {float(a): sum(np.outer(VW[:, k], Vinv[k, :]) for k in np.where(np.round(np.abs(np.angle(evW))/math.pi, 6) == a)[0]).real for a in u_angs}
    sets = {f"{k}{g}": nl.get_pl(d8[k][g], nl.PN if k != 'DCc' else P10_ORD) for k in ('QUc', 'UCc', 'DCc') for g in range(3)}
    sets.update({'LM': nl.get_pl(d8['LM'], P10_ORD), 'EC': nl.get_pl(d8['EC'], nl.PN)})
    targets = {'pi': math.pi, 'phi2': PHI_GOLD**2, 'rho6': RHO_P6, 'B_rho': B_16**RHO}
    best_hits = {k: (1e9, '') for k in targets}
    for nm, roots in sets.items():
        arr = np.array(roots, float)
        proj = [float(sum(r @ C8 @ P_W[a] @ r for r in arr)) for a in u_angs]
        tot = sum(proj)
        print(f"  {nm:4s} (n={len(roots):2d}, tot={tot:4.0f}) W-fracs: {[round(p/tot, 6) for p in proj]}")
        for i, p in enumerate(proj):
            if abs(p) > 1e-9:
                for tn, tv in targets.items():
                    for lbl, val in [(f"{nm}[{u_angs[i]:.3f}]/tot", tot/p), (f"{nm}[{u_angs[i]:.3f}]/n", p/len(roots))]:
                        err = abs(val - tv) / tv
                        if err < best_hits[tn][0]: best_hits[tn] = (err, f"{lbl}={val:.6f}")
    for a in u_angs:
        qsum = sum(float(r @ C8 @ P_W[a] @ r) for g in range(3) for r in sets[f'QUc{g}'] + sets[f'UCc{g}'])
        dsum = sum(float(r @ C8 @ P_W[a] @ r) for g in range(3) for r in sets[f'DCc{g}'])
        if abs(dsum) > 1e-9 and abs(qsum) > 1e-9:
            for tn, tv in targets.items():
                for lbl, val in [(f"10/dc({a:.3f})", qsum/dsum), (f"dc/10({a:.3f})", dsum/qsum)]:
                    err = abs(val - tv) / tv
                    if err < best_hits[tn][0]: best_hits[tn] = (err, f"{lbl}={val:.6f}")
    T_inf = np.array([[0., 1., 0.], [0., 0., 1.], [1., 1., 0.]])
    evT = la.eigvals(T_inf)
    wd_e8, wl_e8 = compute_e8_phase_ratio()
    print(f"Pure-E8 4:3 phase ratio (DC p3 vs LM p2): wd={wd_e8:.6f}, wl={wl_e8:.6f}, wd/wl={wd_e8/wl_e8:.6f}")
    print(f"T_inf eigvals: {[round(z.real, 8) if abs(z.imag)<1e-10 else complex(round(z.real,6), round(z.imag,6)) for z in evT]}")
    print("Closest E8 W-walk ratios vs Stage-3 constants (NO numerology):")
    for tn, (err, desc) in best_hits.items():
        print(f"  target {tn:5s} ({targets[tn]:.6f}): closest {desc} (rel_err={err*100:.3f}%)")

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: chi2_0p(mu) with RHO=1.3247179572447461 minimizes near log10(mu) ~ 16.0 (in [15.8, 16.2]).")
    print("P2: All 4 scales (mu_min, mu_delta, mu_tanb, mu_3_5) converge within [15.7, 16.3] (~10^16 GeV).")
    print("P3: No exact E8 W-walk/J operator ratio equals tanb=pi or B^rho; they remain empirical boundary laws.")
    B0s, Msss, ts = _make_tier1_ctx()
    cache = {}
    grid = (14.0, 14.5, 15.0, 15.5, 15.8, 15.9, 15.95, 16.0, 16.05, 16.1, 16.2, 16.5, 17.0, 17.5, 18.0)
    print("\n=== TEST 1: RG-SCALE TRIPLE-INTERSECTION SCAN (RHO = 1.3247179572447461) ===")
    print("log10(mu) |   chi2_0p | max17  | sc=yt/(pi*sv3) |  delta_g | delta_opt | tanb_opt |    1/a1   1/a2   1/a3")
    rows = [eval_at_logmu(lm, B0s, Msss, ts, cache) for lm in grid]
    for r in rows:
        print(f"{r['logmu']:9.2f} | {r['chi2']:9.4f} | {r['max17']:.4f} | {r['sc']:14.6f} | {r['dg']:.6f} |  {r['dopt']:.6f} | {r['tbopt']:.6f} | {r['ia1']:7.3f} {r['ia2']:6.3f} {r['ia3']:6.3f}")
    lm_min = float(minimize_scalar(lambda x: eval_at_logmu(x, B0s, Msss, ts, cache)['chi2'], bounds=(14.0, 18.0), method='bounded', options={'xatol': 1e-4}).x)
    def find_root(fn):
        vals = [fn(r['logmu']) for r in rows]
        for i in range(len(rows) - 1):
            if vals[i] * vals[i+1] <= 0:
                return float(brentq(fn, rows[i]['logmu'], rows[i+1]['logmu'], xtol=1e-4))
        return None
    lm_del = find_root(lambda x: (lambda r: r['dopt'] - r['dg'])(eval_at_logmu(x, B0s, Msss, ts, cache)))
    lm_tb  = find_root(lambda x: eval_at_logmu(x, B0s, Msss, ts, cache)['tbopt'] - math.pi)
    lm_sc  = find_root(lambda x: eval_at_logmu(x, B0s, Msss, ts, cache)['sc'] - 0.6)
    print("\n=== FOUR CROSSING SCALES ===")
    print("label     | log10(mu) |    1/a1 |    1/a2 |    1/a3 |  delta_g |        B |   chi2_0p | max17")
    for lbl, lm in [('mu_min', lm_min), ('mu_delta', lm_del), ('mu_tanb', lm_tb), ('mu_3_5', lm_sc)]:
        r = eval_at_logmu(lm, B0s, Msss, ts, cache)
        print(f"{lbl:9s} | {r['logmu']:9.4f} | {r['ia1']:7.3f} | {r['ia2']:7.3f} | {r['ia3']:7.3f} | {r['dg']:.6f} | {r['B']:.6f} | {r['chi2']:9.4f} | {r['max17']:.4f}")
    test2_walk_and_transfer(rows[7]['B'])
    print(f"\nDONE in {time.time()-t0:.2f}s.")

if __name__ == '__main__':
    main()
