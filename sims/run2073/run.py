"""Run 2073: E18 Slope c, 5=3+2 vs 2pi/9 Phase Shift, & Mt Check."""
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

import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import sims.neu_lib as nl
from sims.run2054.run import NAMES17, neu_solve_from_basis, score17, _run_sm_rge
from sims.run2057.run import MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG, compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps
from sims.run2058.run import LN38_EXACT, PHI_GOLD
from sims.run2059.run import LAM38, LAM38_P6
from sims.run2060.run import FIVE_PHI3

t0 = time.time()
C18 = np.array(nl.pl.spacetime.cartan(18), float)
cox18 = nl.pl.cox_f(C18, nl.pl.std_ord(18))
ev18, V18 = np.linalg.eig(cox18)
im = int(np.argmax(ev18.real)); lam18 = float(ev18[im].real)
inm = int(np.argmin(np.abs(ev18 - 1.0 / lam18)))
vp, vm = V18[:, im].real, V18[:, inm].real
vm /= float(vp @ C18 @ vm)
kp_v = (C18 @ vm)[:8]
m12 = np.array([r for r in nl.S20_L if nl.d8['places'][r] == ('1', '2')], float)[0]
dL23 = abs(float(m12 @ kp_v))

B0s, Msss, ts = _make_tier1_ctx()
tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
_, mMt_ref, _ = compute_msbar_at_MZ_Mt()

def eval_mod(M2, xiu, c25, a3_pi, e18=True):
    M1 = M2**(1.0 + lam18) if e18 else (PHI_GOLD**2)*(M2**2)
    B = LAM38_P6 / c25
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None: return None
    ex9 = [-math.log(M1)/LN38_EXACT, -math.log(M2)/LN38_EXACT, math.log(c25)/LN38_EXACT,
           -math.log(B)/LN38_EXACT, math.log(B)/LN38_EXACT, math.log(xiu)/LN38_EXACT, 0.0, 0.0, math.log(math.pi)/LN38_EXACT]
    a3 = [x*math.pi for x in a3_pi]
    _, f16, pr16, dck, _ = eval_exps(ts, rn, ex9, a3, tgt_16, (8, -1.0/M1, 0.0))
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls, M1, rn, a3, B

def mt_max_err(M2, M1, xiu, c25, a3, B, rn):
    U10, Unu, r21, evn = rn; v0, v8 = U10[:, 0], U10[:, 8]
    vd = v0 + (-1.0/M1)*v8; vd /= la.norm(vd)
    U5, D5, L5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)), np.tensordot(vd, ts['TD'], (0,0)), np.tensordot(v0, ts['TL'], (0,0))
    s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
    Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
    Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
    Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
    sc = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
    kap = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn*(NUFIT24['dm2_31']/max(1e-30, evn[2]-evn[0]))))) @ Unu.conj().T
    _, _, _, Yu, Yd, Ye, _, _ = _run_sm_rge(g1_16, g2_16, g3_16, Uc*math.pi*sc, Dc*sc, (Lc*sc).conj().T, kap, 1e16, MT_POLE, True, 200, lam_16)
    H = lambda Y: np.linalg.eigh(0.5*(Y@Y.conj().T + (Y@Y.conj().T).conj().T))[0]
    mU, mD, mL = [np.sqrt(np.maximum(H(Y),0))*VEW_VAL*1e3 for Y in (Yu, Yd, Ye)]
    p = {'u':mU[0],'c':mU[1],'t':mU[2],'d':mD[0],'s':mD[1],'b':mD[2],'e':mL[0],'mu':mL[1],'tau':mL[2]}
    errs = {k: (p[k]/mMt_ref[k]-1.0)*100 for k in p}
    wk = max(errs, key=lambda k: abs(errs[k]))
    return abs(errs[wk]), f"{wk}({errs[wk]:+.2f}%)"

def run_fit(name, p0, lo, hi, unpack, e18=True):
    if len(p0):
        opt = least_squares(lambda p: eval_mod(*unpack(p), e18)[2], p0, bounds=(lo, hi), max_nfev=220)
        M2, xiu, c25, a3_pi = unpack(opt.x)
    else:
        M2, xiu, c25, a3_pi = unpack([])
    chi2, m17, pulls, M1, rn, a3, B = eval_mod(M2, xiu, c25, a3_pi, e18)
    wp = int(np.argmax(np.abs(pulls)))
    mx, wms = mt_max_err(M2, M1, xiu, c25, a3, B, rn)
    c_sl = math.log(M2)/dL23
    print(f"{name:32s}: chi2={chi2:6.3f} max17={m17:.4f} wp={NAMES17[wp]}({pulls[wp]:+.2f}s) Mt={mx:.2f}%[{wms}] | M2={M2:.4f} c={c_sl:.4f} xiu={xiu:.3f} c25={c25:.5f} a=({a3_pi[0]:.4f},{a3_pi[1]:.4f},{a3_pi[2]:.4f})")
    return chi2, M2, xiu, c25, a3_pi

c_1528, c_s3 = 15/28, math.sqrt(3.0)/(2.0*PHI_GOLD)
M2_598 = math.exp((59/8)*math.log(PHI_GOLD)*dL23)
M2_101 = math.exp((101/8)*LN38_EXACT*dL23)
print("=== PART 1: E18 Z10 Phase Laws (3p -> 1p -> 0p) & Mt Check ===")
for lnm, ad_p, al_p in [("2pi/9_3pi/10", 0.3, 2/9), ("ln2_3pi/10", 0.3, math.log(2)/math.pi), ("5=3+2_Phi4X=25pi/48", 0.6*(25/48), 0.4*(25/48))]:
    au_p = -ad_p - al_p
    run_fit(f"{lnm}_3p", [21.16, 14.0, c_1528], [15,8,0.4], [30,22,0.7], lambda p, au=au_p, ad=ad_p, al=al_p: (p[0],p[1],p[2],(au,ad,al)))
    for cnm, cv in [("15/28", c_1528), ("s3/2p", c_s3)]:
        run_fit(f"{lnm}_1p_{cnm}", [21.16], [15], [30], lambda p, cv=cv, au=au_p, ad=ad_p, al=al_p: (p[0],14.0,cv,(au,ad,al)))
    for mnm, mv in [("59/8lnphi", M2_598), ("5phi3", FIVE_PHI3), ("101/8ln38", M2_101)]:
        run_fit(f"{lnm}_0p_15/28_{mnm}", [], [], [], lambda _, mv=mv, au=au_p, ad=ad_p, al=al_p: (mv,14.0,c_1528,(au,ad,al)))
    run_fit(f"{lnm}_0p_s3/2p_59/8lnphi", [], [], [], lambda _, au=au_p, ad=ad_p, al=al_p: (M2_598,14.0,c_s3,(au,ad,al)))

print("\n--- 5=3+2 Phi_4X free (4p -> 2p -> 1p) on E18 ---")
run_fit("5=3+2_4p_PhiFree", [21.16, 14.0, c_1528, 25/48], [15,8,0.4,0.3], [30,22,0.7,0.7], lambda p: (p[0],p[1],p[2],(-p[3],0.6*p[3],0.4*p[3])))
for cnm, cv in [("15/28", c_1528), ("s3/2p", c_s3)]:
    run_fit(f"5=3+2_2p_{cnm}_PhiFree", [21.16, 25/48], [15,0.3], [30,0.7], lambda p, cv=cv: (p[0],14.0,cv,(-p[1],0.6*p[1],0.4*p[1])))
run_fit("5=3+2_1p_15/28_59/8_PhiFree", [25/48], [0.3], [0.7], lambda p: (M2_598,14.0,c_1528,(-p[0],0.6*p[0],0.4*p[0])))

print("\n=== PART 2: 0.018 Shift from (3/5, 2/5) -> (3/5-d, 2/5+d) ===")
a_gut = (g2_16**2)/(4*math.pi); a_1 = (g1_16**2)/(4*math.pi); a_3 = (g3_16**2)/(4*math.pi)
print(f"SM 1e16: alpha_1={a_1:.6f} (1/{1/a_1:.2f}), alpha_2={a_gut:.6f} (1/{1/a_gut:.2f}), alpha_3={a_3:.6f} (1/{1/a_3:.2f}), g1/g2={g1_16/g2_16:.4f}")
for md_nm, e18_f in [("E18", True), ("5pA_phi2M2^2", False)]:
    print(f"-- Model {md_nm}: 5p_free_d (M2,xiu,c25,Phi,d) & 2p_fixed_25pi48_d --")
    _, m2o, xio, c25o, a3o = run_fit(f"{md_nm}_free_all", [21.17,14.0,c_1528,0.52,-0.015], [15,8,0.4,0.3,-0.1], [30,22,0.7,0.7,0.1],
        lambda p: (p[0],p[1],p[2],(-p[3], (0.6-p[4])*p[3], (0.4+p[4])*p[3])), e18=e18_f)
    print(f"  => observed d = {a3o[1]/abs(a3o[0]) - 0.6:+.6f} (ad/|au|={a3o[1]/abs(a3o[0]):.5f}, al/|au|={a3o[2]/abs(a3o[0]):.5f})")
    run_fit(f"{md_nm}_d=0_25pi/48", [21.17,14.0,c_1528], [15,8,0.4], [30,22,0.7],
        lambda p: (p[0],p[1],p[2],(-25/48, 0.6*(25/48), 0.4*(25/48))), e18=e18_f)
    deltas = [("4/9*a_gut(Q^2diff)", (4/9)*a_gut), ("(1-1/9)/2*a1", (4/9)*a_1), ("a_gut/2", 0.5*a_gut),
              ("1/54(Q_d^2/6=2/9/12)", 1/54), ("1/55", 1/55), ("1/56(1/4/xiu)", 1/56),
              ("3/8/M2_5phi3", (3/8)/FIVE_PHI3), ("1/(18*pi)", 1/(18*math.pi)), ("(3/8)*a_gut", (3/8)*a_gut),
              ("1/(2*27)", 1/54), ("2/9*a_gut", (2/9)*a_gut), ("1/14*(1-3/8)/3", (5/8)/(14*3))]
    for dnm, dv in deltas:
        run_fit(f"{md_nm}_3p_d={dnm}", [21.17,14.0,c_1528], [15,8,0.4], [30,22,0.7],
            lambda p, dv=dv: (p[0],p[1],p[2],(-25/48, (0.6-dv)*(25/48), (0.4+dv)*(25/48))), e18=e18_f)

print("\n=== PART 3: Spectral Audit of ln(M2)=3.05208, ln(M1)=7.06835, c_norm=3.54876 ===")
C38 = np.array(nl.pl.spacetime.cartan(38), float); cox38 = nl.pl.cox_f(C38, nl.pl.std_ord(38))
ln_M2, ln_M1, c_norm = math.log(21.15926), (1+lam18)*math.log(21.15926), math.log(21.15926)/dL23
spec = {'1': 1.0, 'lam18': lam18, 'lam38': LAM38, 'ln(lam18)': math.log(lam18), 'ln(lam38)': LN38_EXACT,
        'ln(detC18)': math.log(abs(la.det(C18))), 'ln(detC38)': math.log(abs(la.det(C38))),
        'ln(det(I-cox18))': math.log(abs(la.det(np.eye(18)-cox18))), 'ln(det(I+cox18))': math.log(abs(la.det(np.eye(18)+cox18))),
        'ln(det(I+cox38))': math.log(abs(la.det(np.eye(38)+cox38))), 'tr(C18^2)': float(np.trace(C18@C18)),
        'pi': math.pi, 'phi': PHI_GOLD, 'ln(phi)': math.log(PHI_GOLD), '2/9': 2/9, 'dL23': dL23,
        'phi*ln(lam18)': PHI_GOLD*math.log(lam18), 'pi*ln(lam18)': math.pi*math.log(lam18)}
for k, v in [('ln_detC18', spec['ln(detC18)']), ('ln_detC38', spec['ln(detC38)']), ('tr_cox18', float(np.trace(cox18))),
             ('tr_cox38', float(np.trace(cox38))), ('ln_det_I-cox18', spec['ln(det(I-cox18))']), ('ln_det_I+cox18', spec['ln(det(I+cox18))']),
             ('ln_det_I+cox38', spec['ln(det(I+cox38))']), ('dL23', dL23)]:
    print(f"  {k:16s} = {v:.8f}")
for tnm, tv in [('ln(M2)', ln_M2), ('ln(M1)', ln_M1), ('c_norm', c_norm)]:
    hits = []
    for snm, sv in spec.items():
        if abs(sv) < 1e-9: continue
        r = tv / sv
        for q in range(1, 13):
            p = round(r * q)
            if p > 0 and math.gcd(p, q) == 1:
                val = (p/q)*sv; rel = (val/tv - 1)*100
                if abs(rel) < 0.25:
                    hits.append((abs(rel), rel, f"{p}/{q}*{snm}" if q>1 else f"{p}*{snm}", val))
    hits.sort()
    print(f"Hits <0.25% for {tnm} = {tv:.6f}: " + ", ".join(f"{e}={v:.6f}({rel:+.4f}%)" for _,rel,e,v in hits[:6]))
print(f"Elapsed: {time.time()-t0:.2f}s")
