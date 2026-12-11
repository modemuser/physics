"""Run 2084: Scale flow of 5p_A, E18 5p, and 6p_tb across 1e3..1e19 GeV + M_U."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, neu_solve_from_basis, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx, eval_linear
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

t0 = time.time()
C18 = np.array(nl.pl.spacetime.cartan(18), float)
ev18 = np.linalg.eigvals(nl.pl.cox_f(C18, nl.pl.std_ord(18)))
LAM18 = float(np.max(ev18.real))
B0s, Msss, ts = _make_tier1_ctx()

def find_alpha12_unif():
    """Bisect log10(mu) in [12, 16] for g1(mu) == g2(mu) under 2-loop SM RGE."""
    lo, hi = 12.0, 16.0
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        _, (_, g1, g2, _, _, _) = (None, (0,) + get_sm_3L_Mt(10.0**mid, True)[1])
        # g1 > g2 above M_U
        if g1 > g2:
            hi = mid
        else:
            lo = mid
    return 10.0**(0.5 * (lo + hi))

MU_U = find_alpha12_unif()
SCALES_BASE = [1e3, 1e6, 1e9, 1e12, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19]
SCALES = sorted(SCALES_BASE + [MU_U])

tgts = {}
print(f"=== SM 3L+Mt Targets (M_U(a1=a2) = {MU_U:.4e} GeV) ===")
for mu in SCALES:
    try:
        tgt, ginfo = get_sm_3L_Mt(mu, True)
        g1, g2, g3, lamH, yt = ginfo
        if np.all(np.isfinite(tgt)) and np.all(tgt > 0) and all(math.isfinite(x) for x in ginfo):
            tgts[mu] = (tgt, ginfo)
            tag = " [M_U]" if abs(mu - MU_U) < 1e-6*MU_U else ""
            print(f"  mu={mu:.3e}{tag:6s}: a1^-1={4*math.pi/g1**2:6.2f} a2^-1={4*math.pi/g2**2:6.2f} "
                  f"a3^-1={4*math.pi/g3**2:6.2f} lamH={lamH:+.4f} yt={yt:.4f} b/t={tgt[6]:.5f} tau/b={tgt[7]:.4f}")
        else:
            print(f"  mu={mu:.3e}: SKIPPED (non-finite / Landau pole)")
    except Exception as exc:
        print(f"  mu={mu:.3e}: FAILED ({exc})")

def eval_model(tgt, M2, xiu, c25, au_pi, ad_pi, tb, e18=False):
    M1 = M2**(1.0 + LAM18) if e18 else (PHI_GOLD**2) * (M2**2)
    B = LAM38_P6 / c25
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    a3 = [au_pi * math.pi, ad_pi * math.pi, (-au_pi - ad_pi) * math.pi]
    _, f16, pr16, dck, _ = eval_linear(ts, rn, M1, M2, c25, 1.0 / B, B, xiu, tb, tgt, a3, (8, -1.0 / M1, 0.0))
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, B

def fit_scale(tgt, p0, lo, hi, e18=False, free_tb=False):
    p_init = np.clip(np.array(p0, float), np.array(lo) + 1e-6, np.array(hi) - 1e-6)
    def res_fn(p):
        tb = p[5] if free_tb else math.pi
        out = eval_model(tgt, p[0], p[1], p[2], p[3], p[4], tb, e18)
        return np.ones(17) * 1e4 if out is None else out[2]
    opt = least_squares(res_fn, p_init, bounds=(lo, hi), max_nfev=350, ftol=1e-10, xtol=1e-10)
    tb = opt.x[5] if free_tb else math.pi
    chi2, m17, pulls, B = eval_model(tgt, opt.x[0], opt.x[1], opt.x[2], opt.x[3], opt.x[4], tb, e18)
    wp = int(np.argmax(np.abs(pulls)))
    return opt.x, chi2, m17, B, tb, f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"

def run_sweep(name, p0_16, lo, hi, e18=False, free_tb=False):
    valid_scales = [m for m in SCALES if m in tgts]
    idx16 = valid_scales.index(1e16)
    results = {}
    # Fit 1e16 first, then downward and upward warm-starts
    x16 = fit_scale(tgts[1e16][0], p0_16, lo, hi, e18, free_tb)
    results[1e16] = x16
    p_cur = x16[0]
    for i in range(idx16 - 1, -1, -1):
        mu = valid_scales[i]
        results[mu] = fit_scale(tgts[mu][0], p_cur, lo, hi, e18, free_tb)
        p_cur = results[mu][0]
    p_cur = x16[0]
    for i in range(idx16 + 1, len(valid_scales)):
        mu = valid_scales[i]
        results[mu] = fit_scale(tgts[mu][0], p_cur, lo, hi, e18, free_tb)
        p_cur = results[mu][0]

    print(f"\n=== {name} ===")
    hdr = f"{'mu':>10s} {'chi2':>7s} {'max17':>7s} {'M2':>7s} {'c25':>7s} {'xi_u':>7s} {'au/pi':>8s} {'ad/pi':>7s} {'al/pi':>7s} {'ad/al':>7s} {'M2/B':>7s}"
    if free_tb:
        hdr += f" {'tanb':>7s}"
    hdr += "  worst_pull"
    print(hdr)
    for mu in valid_scales:
        x, chi2, m17, B, tb, wp = results[mu]
        M2, xiu, c25, au_pi, ad_pi = x[:5]
        al_pi = -au_pi - ad_pi
        ad_al = ad_pi / al_pi if abs(al_pi) > 1e-9 else float('nan')
        tag = "*" if abs(mu - MU_U) < 1e-6*MU_U else " "
        row = (f"{mu:9.2e}{tag}{chi2:7.3f} {m17:7.4f} {M2:7.4f} {c25:7.5f} {xiu:7.3f} "
               f"{au_pi:8.5f} {ad_pi:7.5f} {al_pi:7.5f} {ad_al:7.4f} {M2/B:7.4f}")
        if free_tb:
            row += f" {tb:7.4f}"
        row += f"  {wp}"
        print(row)
    return results

lo5, hi5 = [3.0, 2.0, 0.15, -0.95, -0.95], [80.0, 60.0, 0.90, 0.95, 0.95]
r_5pA = run_sweep("Model (a) Standard 5p_A (M1=phi^2*M2^2, tanb=pi)", [21.1925, 13.9763, 0.53547, -0.52073, 0.30303], lo5, hi5, e18=False, free_tb=False)
r_E18 = run_sweep("Model (b) E18 5p (M1=M2^(1+lam18), tanb=pi)", [21.17, 14.0, 15/28, -25/48, 0.6*(25/48)], lo5, hi5, e18=True, free_tb=False)
r_6ptb = run_sweep("Model (c) 6p_tb (5p_A + free tanb)", [21.1925, 13.9763, 0.53547, -0.52073, 0.30303, math.pi], lo5 + [0.5], hi5 + [20.0], e18=False, free_tb=True)

print("\n=== Summary Checks ===")
for nm, res in [("5p_A", r_5pA), ("E18_5p", r_E18), ("6p_tb", r_6ptb)]:
    ms = sorted(res.keys())
    best_mu = min(ms, key=lambda m: res[m][1])
    aus = [(m, res[m][0][3]) for m in ms]
    ad_als = [(m, res[m][0][4] / (-res[m][0][3] - res[m][0][4])) for m in ms]
    au_cross = [f"{ms[i]:.2e}..{ms[i+1]:.2e}" for i in range(len(ms)-1) if (aus[i][1]+0.5)*(aus[i+1][1]+0.5) <= 0]
    adal_cross = [f"{ms[i]:.2e}..{ms[i+1]:.2e}" for i in range(len(ms)-1) if (ad_als[i][1]-1.5)*(ad_als[i+1][1]-1.5) <= 0]
    print(f"{nm:6s}: min chi2={res[best_mu][1]:.3f} at mu={best_mu:.3e} | "
          f"au/pi range=[{min(v for _,v in aus):.5f},{max(v for _,v in aus):.5f}] cross(-0.5)={au_cross} | "
          f"ad/al range=[{min(v for _,v in ad_als):.4f},{max(v for _,v in ad_als):.4f}] cross(1.5)={adal_cross}")
tbs = [(m, r_6ptb[m][4]) for m in sorted(r_6ptb.keys())]
print(f"6p_tb tanb range: [{min(v for _,v in tbs):.4f}, {max(v for _,v in tbs):.4f}], vs pi={math.pi:.4f}; "
      f"crosses pi in {[f'{tbs[i][0]:.2e}..{tbs[i+1][0]:.2e}' for i in range(len(tbs)-1) if (tbs[i][1]-math.pi)*(tbs[i+1][1]-math.pi) <= 0]}")
print(f"Elapsed: {time.time()-t0:.2f}s")
