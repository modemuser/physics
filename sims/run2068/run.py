"""Run 2068: E18 Z10=(1+lam18) Scaling Across 5p->4p->3p->2p, Mt RGE, & ln(M2)/c Audit."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
from fractions import Fraction
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, neu_solve_from_basis, eval_from_mats, score17, _run_sm_rge, _extract_tgt
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps
from sims.run2058.run import LN38_EXACT, PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6

t0 = time.time()
NATURE_EXP = math.log(1175.821) / math.log(21.1925)  # 2.315172
print(f"=== (a) 1 + lam_N vs Nature = {NATURE_EXP:.6f} (N = 10..38) ===")
lam18 = 0.0
for N in range(10, 39):
    CN = np.array(nl.pl.spacetime.cartan(N), float)
    ev = np.linalg.eigvals(nl.pl.cox_f(CN, nl.pl.std_ord(N))).real
    lamN = float(np.max(ev))
    if N == 18: lam18 = lamN
    mark = " <-- E18" if N == 18 else ""
    print(f"E{N:2d}: lam={lamN:.8f}  1+lam={1+lamN:.8f}  diff={1+lamN-NATURE_EXP:+.6f}{mark}")

# Exact E18 dL23 (canonical run2062/2067 gauge: ||vp||_2=1, vp^T C18 vm = 1, kp=(C18@vm)[:8])
C18 = np.array(nl.pl.spacetime.cartan(18), float)
ev18, V18 = np.linalg.eig(nl.pl.cox_f(C18, nl.pl.std_ord(18)))
im = int(np.argmax(ev18.real)); inm = int(np.argmin(np.abs(ev18 - 1.0/ev18[im].real)))
vp, vm = V18[:, im].real, V18[:, inm].real
vm = vm / float(vp @ C18 @ vm)
kp_v = (C18 @ vm)[:8]
m12 = np.array([r for r in nl.S20_L if nl.d8['places'][r] == ('1', '2')], float)[0]
dL23 = abs(float(m12 @ kp_v))
print(f"\nE18 exact: lam18={lam18:.10f}, 1+lam18={1+lam18:.10f}, dL23={dL23:.10f}")

# (c) Search clean multiples of basis constants for ln(M2)=3.05365 and c=3.54876
basis = {'1': 1.0, 'ln(lam18)': math.log(lam18), 'ln(lam38)': LN38_EXACT,
         'pi': math.pi, 'phi': PHI_GOLD, 'ln(phi)': math.log(PHI_GOLD), '2/9': 2.0/9.0,
         'pi*ln(lam18)': math.pi*math.log(lam18), 'phi*ln(lam18)': PHI_GOLD*math.log(lam18)}
def find_clean(name, target, topk=8):
    hits = []
    for bnm, bv in basis.items():
        r = target / bv
        for q in range(1, 13):
            p = round(r * q)
            if p <= 0 or math.gcd(p, q) != 1: continue
            val = (p / q) * bv
            rel = (val / target - 1.0) * 100.0
            hits.append((abs(rel), rel, f"{p}/{q} * {bnm}" if q > 1 else f"{p} * {bnm}", val, p, q, bnm))
    hits.sort(key=lambda x: x[0])
    print(f"\nClean matches for {name} = {target:.6f}:")
    for _, rel, expr, val, *_ in hits[:topk]:
        print(f"  {expr:26s} = {val:.6f}  ({rel:+.4f}%)")
    return hits

print("\n=== (c) Clean-multiple scan for ln(M2) and canonical c ===")
h_lnM2 = find_clean("ln(M2)_ref", math.log(21.192537))
h_c = find_clean("c_ref", 3.548756)
print("\nRational k in M2 = exp(k * ln(lam18)) (q=1..12):")
for q in range(1, 13):
    p = round((math.log(21.192537)/math.log(lam18)) * q)
    if math.gcd(p, q) == 1:
        m2k = lam18**(p/q)
        if abs(m2k/21.192537 - 1.0) < 0.015:
            print(f"  k={p}/{q} ({p/q:.6f}): M2={m2k:.6f} ({(m2k/21.192537-1)*100:+.3f}%)")

# (b) Evaluate & Fit Z10 = [1/M1, 1/M2, 1], M1 = M2**(1 + lam18), M2 = exp(c * dL23)
B0s, Msss, ts = _make_tier1_ctx()
tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, _ = compute_msbar_at_MZ_Mt()

def eval_z10(M2, xiu, c25, au_pi, ad_pi):
    M1 = M2 ** (1.0 + lam18)
    B = LAM38_P6 / c25
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None: return None
    ex9 = [-math.log(M1)/LN38_EXACT, -math.log(M2)/LN38_EXACT, math.log(c25)/LN38_EXACT,
           -math.log(B)/LN38_EXACT, math.log(B)/LN38_EXACT, math.log(xiu)/LN38_EXACT, 0.0, 0.0, math.log(math.pi)/LN38_EXACT]
    a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi - ad_pi)*math.pi]
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt_16, (8, -1.0/M1, 0.0))
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, M1, rn, a3, B

def rge_check(M2, M1, xiu, c25, a3, B, rn):
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0/M1)*v8; vd /= la.norm(vd)
    U5, D5, L5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)), np.tensordot(vd, ts['TD'], (0,0)), np.tensordot(v0, ts['TL'], (0,0))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
    sc_all = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    kap_uv = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn*(NUFIT24['dm2_31']/max(1e-30, evn[2]-evn[0]))))) @ Unu.conj().T
    _, _, _, Yu, Yd, Ye, _, _ = _run_sm_rge(g1_16, g2_16, g3_16, Uc*math.pi*sc_all, Dc*sc_all, (Lc*sc_all).conj().T, kap_uv, 1e16, MT_POLE, True, 200, lam_16)
    eu = np.linalg.eigvalsh(Yu@Yu.conj().T); ed = np.linalg.eigvalsh(Yd@Yd.conj().T); el = np.linalg.eigvalsh(Ye@Ye.conj().T)
    mU, mD, mL = np.sqrt(np.maximum(eu,0))*VEW_VAL*1e3, np.sqrt(np.maximum(ed,0))*VEW_VAL*1e3, np.sqrt(np.maximum(el,0))*VEW_VAL*1e3
    preds = {'u':mU[0],'c':mU[1],'t':mU[2],'d':mD[0],'s':mD[1],'b':mD[2],'e':mL[0],'mu':mL[1],'tau':mL[2]}
    errs = {k: (preds[k]/mMt_ref[k]-1.0)*100 for k in preds}
    return max(abs(v) for v in errs.values()), errs

def fit_case(name, p0, lo, hi, unpack, do_rge=True):
    opt = least_squares(lambda p: eval_z10(*unpack(p))[2], p0, bounds=(lo, hi), max_nfev=250)
    M2, xiu, c25, au_pi, ad_pi = unpack(opt.x)
    chi2, m17, pulls, M1, rn, a3, B = eval_z10(M2, xiu, c25, au_pi, ad_pi)
    wp = int(np.argmax(np.abs(pulls)))
    rge_s = ""
    if do_rge:
        mx_pct, errs = rge_check(M2, M1, xiu, c25, a3, B, rn)
        rge_s = f" | Mt_max%={mx_pct:.2f}% (e={errs['e']:+.2f}%,mu={errs['mu']:+.2f}%,u={errs['u']:+.2f}%)"
    print(f"{name:28s}: chi2={chi2:6.3f} (/{17-len(p0):2d}={chi2/(17-len(p0)):.3f}) max17={m17:.4f} wp={NAMES17[wp]}({pulls[wp]:+.2f}s) | M2={M2:.5f} c={math.log(M2)/dL23:.5f} xiu={xiu:.4f} c25={c25:.5f} au={au_pi:.5f} ad={ad_pi:.5f}{rge_s}")
    return M2, chi2

print("\n=== (b) E18 Z10 = exp(-c*(k_-(E18)-L3)), M1=M2^(1+lam18) Fits & Mt RGE ===")
M2_5p, _ = fit_case("5p_E18", [21.1925, 13.9763, 0.53547, -0.52073, 0.30303], [15,8,0.4,-0.8,0.1], [30,22,0.7,-0.2,0.5], lambda p: (p[0],p[1],p[2],p[3],p[4]))
s3_2p = math.sqrt(3.0)/(2.0*PHI_GOLD)
fit_case("4p_c25=15/28", [21.19, 13.98, -0.5207, 0.3030], [15,8,-0.8,0.1], [30,22,-0.2,0.5], lambda p: (p[0],p[1],15/28,p[2],p[3]))
fit_case("4p_c25=sqrt3/2phi", [21.19, 13.98, -0.5207, 0.3030], [15,8,-0.8,0.1], [30,22,-0.2,0.5], lambda p: (p[0],p[1],s3_2p,p[2],p[3]))
fit_case("3p_15/28_xiu=14", [21.19, -0.5207, 0.3030], [15,-0.8,0.1], [30,-0.2,0.5], lambda p: (p[0],14.0,15/28,p[1],p[2]))
fit_case("3p_s3/2p_xiu=14", [21.19, -0.5207, 0.3030], [15,-0.8,0.1], [30,-0.2,0.5], lambda p: (p[0],14.0,s3_2p,p[1],p[2]))

# 2p locks (only au, ad free): c25 in {15/28, sqrt3/2phi}, xiu=14, M2 from clean (c) hits
c_locks = [("M2=lam18^(100/9)", lam18**(100/9)), ("M2=lam18^(89/8)", lam18**(89/8)),
           ("M2=5*phi^3", 5*PHI_GOLD**3), ("M2=exp(59/8*lnphi*dL)", math.exp((59/8)*math.log(PHI_GOLD)*dL23)),
           ("M2=exp(101/8*ln38*dL)", math.exp((101/8)*LN38_EXACT*dL23)), ("M2=exp(155/12*ln18*dL)", math.exp((155/12)*math.log(lam18)*dL23)),
           ("M2=exp(32/9*dL23)", math.exp((32/9)*dL23)), ("M2=exp(71/20*dL23)", math.exp((71/20)*dL23))]
for cnm, cv in [("15/28", 15/28), ("s3/2p", s3_2p)]:
    for mnm, mv in c_locks:
        fit_case(f"2p_{cnm}_{mnm}", [-0.5207, 0.3030], [-0.8, 0.1], [-0.2, 0.5], lambda p, mv=mv, cv=cv: (mv, 14.0, cv, p[0], p[1]), do_rge=("100/9" in mnm or "89/8" in mnm or "59/8" in mnm or "101/8" in mnm))
print(f"\nDONE in {time.time()-t0:.2f}s")
