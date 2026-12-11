"""Run 2109: Item 3C — Stage 3 Action Geometry (2p (B, Phi) under rho, Tilt Laws, E_n -> E_inf)."""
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
from physics import spacetime
from sims.probe_lib import cox_f, std_ord
import sims.neu_lib as nl
from sims.run2054.run import neu_solve_from_basis, eval_from_mats, score17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, MT_POLE, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

RHO = 1.3247179572447461
RHO6 = RHO ** 6

def eval_rho(B, Phi, r_M, B0s, Msss, ts, g16, tgt16):
    g1, g2, g3 = g16[:3]
    a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    c25 = RHO6 / B
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B ** RHO
    M1 = r_M * (M2 ** 2)
    vd = (v0 + (-1.0 / M1) * v8); vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd * Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return pulls, float(np.sum(pulls ** 2)), m17

def qn_coeffs(n):
    num = [0] * (n + 2)
    num[0], num[2], num[3] = 1, -1, -1
    num[n - 2] += 1; num[n - 1] += 1; num[n + 1] -= 1
    q, rem = [], num[0]
    for k in range(n + 1):
        q.append(rem); rem += num[k + 1]
    assert rem == 0
    return np.array(q, dtype=np.int64)

def salem_newton(n):
    x = RHO
    for _ in range(12):
        f = (x**(n-2)) * (x**3 - x - 1.0) + (x**3 + x**2 - 1.0)
        df = (n-2)*(x**(n-3))*(x**3 - x - 1.0) + (x**(n-2))*(3*x**2 - 1.0) + (3*x**2 + 2*x)
        x -= f / df
    return x

def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS ===")
    print("P1: 2p (B, Phi) under rho fits near (10/cos(d), pi/2+d) within <1s; chi2_2p ~ 7.2-7.5.")
    print("P2: 1p delta fits within <0.5s of (g2^2+g3^2)/8; g3^2/4 and g2^2/4 pulled >2s.")
    print("P3: Tilt 10/cos(d) beats cosh(d), exp(d^2/2), and B=10 (B=10 disfavored by >15 chi2).")
    print("P4: 1D r_M = M1/M2^2 fits within <0.5s of phi^2 = 2.618034.")
    print("P5: Coxeter poly P_n(x)==Q_n(x) exact for n=10..25; (rho-lam_n)*rho^n -> rho^2(rho^3+rho^2-1)/(3*rho^2-1) != (rho^3+rho^2-1)/[rho^2(3*rho^2-1)].\n")

    B0s, Msss, ts = _make_tier1_ctx(); tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
    g1, g2, g3 = g16[:3]; d_g23 = (g2**2 + g3**2) / 8.0; B0, Phi0 = 10.0 / math.cos(d_g23), math.pi / 2.0 + d_g23
    res2 = least_squares(lambda p: eval_rho(p[0], p[1], PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)[0],
                         [B0, Phi0], bounds=([5.0, 0.5], [20.0, 3.0]), xtol=1e-11, ftol=1e-11); B_opt, Phi_opt = res2.x
    cov2 = la.inv(res2.jac.T @ res2.jac); sB, sPhi = math.sqrt(cov2[0, 0]), math.sqrt(cov2[1, 1])
    _, chi2_2p, m17_2p = eval_rho(B_opt, Phi_opt, PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)
    dv = np.array([B0 - B_opt, Phi0 - Phi_opt])
    print("=== TEST 1A: 2p (B, Phi) FIT UNDER RHO ===")
    print(f"RHO = {RHO:.16f}, RHO^6 = {RHO6:.12f}")
    print(f"B_opt   = {B_opt:.6f} +- {sB:.6f} | B0 = {B0:.6f} (pull {(B0-B_opt)/sB:+.3f}s)")
    print(f"Phi_opt = {math.degrees(Phi_opt):.4f} +- {math.degrees(sPhi):.4f} deg | Phi0 = {math.degrees(Phi0):.4f} deg (pull {(Phi0-Phi_opt)/sPhi:+.3f}s)")
    print(f"chi2_2p = {chi2_2p:.4f}, max17 = {m17_2p:.4f}x, corr(B,Phi) = {cov2[0,1]/(sB*sPhi):+.4f}, joint Dchi2(2p->0p) = {float(dv@la.inv(cov2)@dv):.4f}")

    res1 = least_squares(lambda p: eval_rho(10.0/math.cos(p[0]), math.pi/2.0+p[0], PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)[0],
                         [d_g23], bounds=([0.0], [1.0]), xtol=1e-11, ftol=1e-11)
    d_opt, s_d = float(res1.x[0]), 1.0 / math.sqrt(float((res1.jac.T @ res1.jac)[0, 0]))
    _, chi2_1p, m17_1p = eval_rho(10.0/math.cos(d_opt), math.pi/2.0+d_opt, PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)
    print("\n=== TEST 1B: 1p DELTA FIT UNDER RHO ===")
    print(f"delta_opt = {d_opt:.6f} +- {s_d:.6f} rad ({math.degrees(d_opt):.4f} +- {math.degrees(s_d):.4f} deg), chi2_1p = {chi2_1p:.4f}, max17 = {m17_1p:.4f}x")
    for nm, dv_c in [('(g2^2+g3^2)/8', d_g23), ('g3^2/4=pi*a3', g3**2/4.0), ('g2^2/4=pi*a2', g2**2/4.0)]:
        _, c2_c, m17_c = eval_rho(10.0/math.cos(dv_c), math.pi/2.0+dv_c, PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)
        print(f"  {nm:14s} = {dv_c:.6f} ({math.degrees(dv_c):.4f} deg): pull={(dv_c-d_opt)/s_d:+.3f}s, chi2={c2_c:.4f}, max17={m17_c:.4f}x")

    print("\n=== TEST 1C: TILT-LAW DISCRIMINATOR AT delta=(g2^2+g3^2)/8 ===")
    tilts = [('Circular 10/cos(d)', 10.0/math.cos(d_g23), Phi0), ('Hyperbolic 10*cosh(d)', 10.0*math.cosh(d_g23), Phi0),
             ('Exp 10*exp(d^2/2)', 10.0*math.exp(0.5*d_g23**2), Phi0), ('Exact B=10, Phi=pi/2+d', 10.0, Phi0),
             ('Exact B=10, Phi=pi/2', 10.0, math.pi/2.0)] + [
             (f'QFT 1L c={c}', 10.0*math.exp(c*(g2**2+g3**2)/(16.0*math.pi**2)), Phi0) for c in (0.5, 0.75, 1.0, 2.0, 4.0)]
    for nm, Bv, Pv in tilts:
        _, c2_t, m17_t = eval_rho(Bv, Pv, PHI_GOLD**2, B0s, Msss, ts, g16, tgt16)
        print(f"  {nm:23s}: B={Bv:9.6f}, chi2={c2_t:8.4f}, Dchi2_2p={c2_t-chi2_2p:+7.4f}, max17={m17_t:.4f}x")

    res_r = least_squares(lambda p: eval_rho(B0, Phi0, p[0], B0s, Msss, ts, g16, tgt16)[0], [PHI_GOLD**2], bounds=([1.5], [4.0]), xtol=1e-11, ftol=1e-11)
    rM_opt, s_rM = float(res_r.x[0]), 1.0 / math.sqrt(float((res_r.jac.T @ res_r.jac)[0, 0])); _, chi2_rM, m17_rM = eval_rho(B0, Phi0, rM_opt, B0s, Msss, ts, g16, tgt16)
    print("\n=== TEST 1D: 1D FIT OF r_M = M1/M2^2 UNDER RHO ===")
    print(f"r_M_opt = {rM_opt:.6f} +- {s_rM:.6f} | phi^2 = {PHI_GOLD**2:.6f} (pull {(PHI_GOLD**2-rM_opt)/s_rM:+.3f}s), chi2={chi2_rM:.4f}, max17={m17_rM:.4f}x")

    print("\n=== TEST 2: EXACT COXETER POLYNOMIAL P_n(x) == Q_n(x) ===")
    max_err_all, all_exact = 0.0, True
    for n in range(10, 26):
        Mn = cox_f(np.array(spacetime.cartan(n), dtype=np.float64), std_ord(n))
        p_raw = np.poly(Mn); p_int = np.rint(p_raw).astype(np.int64)
        err = float(np.max(np.abs(p_raw - p_int))); max_err_all = max(max_err_all, err)
        eq = bool(np.array_equal(p_int, qn_coeffs(n))); all_exact = all_exact and eq
        if n in (10, 12, 13, 14, 16, 18, 20, 25):
            print(f"  n={n:2d}: max|P_raw-Z|={err:.2e}, P_n==Q_n: {eq}, lam_n={max(np.linalg.eigvals(Mn).real):.12f}")
    lam38_q = float(max(r.real for r in np.roots(qn_coeffs(38)) if abs(r.imag) < 1e-8))
    print(f"ALL n=10..25 exact match: {all_exact}, max round err={max_err_all:.2e}; n=38 Q_38 vs _salem(38) diff={abs(lam38_q-nl._salem(38)):.2e}")

    C_num = (RHO**2) * (RHO**3 + RHO**2 - 1.0) / (3.0 * RHO**2 - 1.0)
    C_inv = (RHO**3 + RHO**2 - 1.0) / ((RHO**2) * (3.0 * RHO**2 - 1.0))
    print(f"\nAsymptotic (rho-lam_n)*rho^n: Newton C = {C_num:.12f} vs inverted C_inv = {C_inv:.12f}")
    for n in (18, 25, 30, 34, 38, 42, 50, 60):
        ln = salem_newton(n); prod = (RHO - ln) * (RHO ** n)
        print(f"  n={n:2d}: lam_n={ln:.15f}, (rho-lam_n)*rho^n={prod:.10f}, ratio/C={prod/C_num:.8f}")

    print("\n=== TEST 3: ALGEBRAIC MINIMAL-PISOT PAIR (rho, phi) ===")
    print(f"rho^3-rho-1={RHO**3-RHO-1:.2e} (disc=-23, Mahler=rho); phi^2-phi-1={PHI_GOLD**2-PHI_GOLD-1:.2e} (disc=+5, Mahler=phi)")
    print(f"rho^6={RHO6:.12f}, (rho+1)^2={(RHO+1)**2:.12f} (diff={abs(RHO6-(RHO+1)**2):.2e}); rho-lam38={RHO-lam38_q:.8f}")
    print("Derived: E_n->E_inf lam_n->rho & rate; phi^2=M1/M2^2, Gauge-1.389, matrix xi_u, B=10/cos(d), Phi=pi/2+d.")
    print("Empirical/assumed: base B0=10, exact 1-Higgs SM 3L+Mt RGE boundary, and E38 vs E_inf finite-n gap.")
    print(f"\nDONE in {time.time()-t0:.2f}s.")

if __name__ == '__main__':
    main()
