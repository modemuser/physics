"""Run 2085: Exact Internal Anatomy, Sum-Zero Error Bar & Matrix-Intrinsic xi_u on 5p_A at 1e16 GeV."""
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
from sims.run2054.run import NAMES17, neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6

LAM18 = nl.LAMS[18]

def m1_of(M2, mode):
    return (PHI_GOLD ** 2) * (M2 ** 2) if mode == 'std' else M2 ** (1.0 + LAM18)

def eval_model(ts, B0s, Msss, tgt, M2, c25, xiu_fn, au_pi, ad_pi, al_pi, mode):
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c25)})
    if rn is None:
        return None
    U10, Unu, r21, _ = rn
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    if abs(la.det(U5[3:5, 3:5])) < 1e-11:
        return None
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xiu = xiu_fn(U5, U_sch) if callable(xiu_fn) else float(xiu_fn)
    M1 = m1_of(M2, mode)
    B, cd = LAM38_P6 / c25, -1.0 / M1
    vd = v0 + cd * v8; vd /= la.norm(vd)
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0], float)
    sdc = np.array([c25, 1.0 / B, B], float)
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xiu * np.exp(1j * au_pi * math.pi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * ad_pi * math.pi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * al_pi * math.pi) * L_sch)
    m16, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    if m16 >= 1e8:
        return None
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls ** 2)), m17, pulls, xiu

def fit_and_jac(res_fn, p0, lo, hi, max_nfev=600):
    def wrapped(p):
        out = res_fn(p)
        return np.ones(17) * 50.0 if out is None else out[2]
    opt = least_squares(wrapped, p0, bounds=(lo, hi), ftol=1e-12, xtol=1e-12, gtol=1e-12, max_nfev=max_nfev)
    x = opt.x
    chi2, m17, pulls, xiu = res_fn(x)
    J = np.zeros((17, len(x)), float)
    for j in range(len(x)):
        h = 1e-6 * max(0.05, abs(x[j]))
        xp, xm = x.copy(), x.copy(); xp[j] += h; xm[j] -= h
        J[:, j] = (wrapped(xp) - wrapped(xm)) / (2.0 * h)
    cov = la.inv(J.T @ J)
    return {'x': x, 'chi2': chi2, 'max17': m17, 'pulls': pulls, 'xiu': xiu, 'J': J, 'cov': cov, 'dof': 17 - len(x)}

def run_variant(ts, B0s, Msss, tgt, label, mode):
    print(f"\n==================== {label} ====================")
    p0_5 = [21.1925, 0.53547, 13.9763, -0.52073, 0.30303]
    lo_5, hi_5 = [10.0, 0.2, 4.0, -1.0, -1.0], [40.0, 0.9, 30.0, 1.0, 1.0]
    r5 = fit_and_jac(lambda p: eval_model(ts, B0s, Msss, tgt, p[0], p[1], p[2], p[3], p[4], -p[3] - p[4], mode), p0_5, lo_5, hi_5)
    x5, cov5, J5 = r5['x'], r5['cov'], r5['J']
    wp5 = int(np.argmax(np.abs(r5['pulls'])))
    print(f"[5p_A] chi2={r5['chi2']:.4f} (dof={r5['dof']}, chi2/dof={r5['chi2']/r5['dof']:.4f}) max17={r5['max17']:.5f}x worst={NAMES17[wp5]}({r5['pulls'][wp5]:+.3f}s)")

    # 1. Sum-zero phase law test (6p_A)
    p0_6 = list(x5) + [-x5[3] - x5[4]]
    r6 = fit_and_jac(lambda p: eval_model(ts, B0s, Msss, tgt, p[0], p[1], p[2], p[3], p[4], p[5], mode), p0_6, lo_5 + [-1.0], hi_5 + [1.0])
    c_sum = np.array([0.0, 0.0, 0.0, 1.0, 1.0, 1.0])
    s_pi = float(c_sum @ r6['x'])
    sig_s_pi = math.sqrt(float(c_sum @ r6['cov'] @ c_sum))
    sig_s_scaled = sig_s_pi * math.sqrt(r6['chi2'] / r6['dof'])
    wp6 = int(np.argmax(np.abs(r6['pulls'])))
    print(f"[1. 6p_A sum-zero] chi2={r6['chi2']:.4f} (dof={r6['dof']}) max17={r6['max17']:.5f}x worst={NAMES17[wp6]}({r6['pulls'][wp6]:+.3f}s) | Dchi2(5p-6p)={r5['chi2']-r6['chi2']:.4f}")
    print(f"    au+ad+al = {s_pi:+.6f} +/- {sig_s_pi:.6f} pi ({s_pi*180:+.3f} +/- {sig_s_pi*180:.3f} deg) | dist={abs(s_pi)/sig_s_pi:.3f}s (unit-sig) / {abs(s_pi)/sig_s_scaled:.3f}s (Birge-scaled)")

    # 2. Zero-parameter xi_u test (4p)
    xi_rules = [
        ("||U_sch||_F/|U_sch[2,2]|", lambda U5, Us: float(la.norm(Us) / abs(Us[2, 2]))),
        ("||U_33||_F/|U_sch[2,2]|",  lambda U5, Us: float(la.norm(U5[:3, :3]) / abs(Us[2, 2]))),
        ("||U_sch||_2/|U_sch[2,2]|", lambda U5, Us: float(la.svdvals(Us)[0] / abs(Us[2, 2]))),
        ("||U_33||_F/||U_sch||_F",   lambda U5, Us: float(la.norm(U5[:3, :3]) / la.norm(Us))),
    ]
    print("[2. 4p zero-param xi_u]")
    for nm, xfn in xi_rules:
        r4 = fit_and_jac(lambda p, fn=xfn: eval_model(ts, B0s, Msss, tgt, p[0], p[1], fn, p[2], p[3], -p[2] - p[3], mode),
                         [x5[0], x5[1], x5[3], x5[4]], [10.0, 0.2, -1.0, -1.0], [40.0, 0.9, 1.0, 1.0])
        wp4 = int(np.argmax(np.abs(r4['pulls'])))
        print(f"    {nm:<25s}: xi_u={r4['xiu']:.5f} chi2={r4['chi2']:.3f} max17={r4['max17']:.4f}x worst={NAMES17[wp4]}({r4['pulls'][wp4]:+.2f}s) Dchi2={r4['chi2']-r5['chi2']:+.3f}")

    # 3. Exact Jacobian covariance & parameter rigidity of 5p_A
    print("[3. 5p_A Exact Unit-Sigma Covariance (inv(J^T J))]")
    sig5 = np.sqrt(np.diag(cov5))
    nms5 = ['M2', 'c25', 'xi_u', 'au/pi', 'ad/pi']
    for j, nm in enumerate(nms5):
        print(f"    {nm:<6s} = {x5[j]:+.6f} +/- {sig5[j]:.6f} ({sig5[j]/abs(x5[j])*100:.3f}%)")
    def dval(fn):
        v0 = fn(x5); g = np.zeros(5)
        for j in range(5):
            h = 1e-6 * max(0.05, abs(x5[j]))
            xp, xm = x5.copy(), x5.copy(); xp[j] += h; xm[j] -= h
            g[j] = (fn(xp) - fn(xm)) / (2.0 * h)
        s = math.sqrt(float(g @ cov5 @ g))
        return v0, s, s / abs(v0) * 100.0
    for nm, fn in [('al/pi', lambda q: -q[3] - q[4]), ('ad/al', lambda q: q[4] / (-q[3] - q[4])),
                   ('M2/B', lambda q: q[0] * q[1] / LAM38_P6), ('M1', lambda q: m1_of(q[0], mode)),
                   ('B', lambda q: LAM38_P6 / q[1])]:
        v0, s, rp = dval(fn)
        print(f"    {nm:<6s} = {v0:+.6f} +/- {s:.6f} ({rp:.3f}%)")
    corr = cov5 / np.outer(sig5, sig5)
    print("    5x5 Correlation Matrix (M2, c25, xi_u, au/pi, ad/pi):")
    for j in range(5):
        print("      " + " ".join(f"{corr[j, k]:+7.4f}" for k in range(5)))
    Jr = J5 * np.abs(x5)[None, :]
    Ur, sr, Vtr = la.svd(Jr, full_matrices=False)
    print(f"    Fractional-param SVD of J (cond={sr[0]/sr[-1]:.2f}):")
    for k in range(5):
        p_idx = np.argsort(np.abs(Vtr[k]))[::-1][:3]
        o_idx = np.argsort(np.abs(Ur[:, k]))[::-1][:3]
        ps = ", ".join(f"{nms5[i]}({Vtr[k,i]:+.2f})" for i in p_idx)
        os_ = ", ".join(f"{NAMES17[i]}({Ur[i,k]:+.2f})" for i in o_idx)
        print(f"      mode {k}: s={sr[k]:7.2f} (1/s={100/sr[k]:.3f}%) | params=[{ps}] | obs=[{os_}]")

def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt, _ = get_sm_3L_Mt(1e16, True)
    print(f"Setup complete in {time.time()-t0:.2f}s | LAM18={LAM18:.10f}, 1+LAM18={1+LAM18:.10f}")
    run_variant(ts, B0s, Msss, tgt, "(A) Standard 5p_A (M1 = phi^2 * M2^2)", 'std')
    run_variant(ts, B0s, Msss, tgt, "(B) E18 5p (M1 = M2^(1 + lam_18))", 'e18')
    print(f"\nTotal elapsed: {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
