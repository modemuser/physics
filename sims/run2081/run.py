"""Run 2081: Complex Pole Resolvent, Matrix Polynomial, & Heavy-Column Weights for Part 3 Schur."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'): os.environ[_v] = '1'
import sys, math, time, warnings; sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import minimize
warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
from sims.run2054.run import neu_solve_from_basis
from sims.run2057.run import get_sm_3L_Mt, _make_tier1_ctx
from sims.run2079.run import REF, chi2_17

def eff_stats(Meff, Msch):
    n_s, n_e = la.norm(Msch), la.norm(Meff)
    zp = np.vdot(Msch, Meff) / max(1e-300, np.vdot(Msch, Msch))
    return n_e / max(1e-300, n_s), math.atan2(zp.imag, zp.real) / math.pi, abs(np.vdot(Msch, Meff)) / max(1e-300, n_s * n_e)

def build_fixed():
    B0s, Msss, ts = _make_tier1_ctx(('38', '25')); tgt, _ = get_sm_3L_Mt(1e16, True)
    U10, Unu0, r21_0, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': REF['c25']})
    v0, vd = U10[:, 0], (U10[:, 0] - (1.0 / REF['M1']) * U10[:, 8]); vd /= la.norm(vd)
    s10, sdc = np.array([1.0 / REF['M1'], 1.0 / REF['M2'], 1.0]), np.array([REF['c25'], 1.0 / REF['B'], REF['B']])
    U5, D5, L5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)), np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    U_sch, D_sch, L_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3], D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    return U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt

def eval_resolvent(mode, zr, zi, U5, D5, L5, s10, sdc, Unu0, r21_0, tgt):
    z = complex(zr, zi)
    Meffs, conds = [], []
    for idx, (M5, is_u) in enumerate([(U5, True), (D5, False), (L5, False)]):
        MH = M5[3:, 3:]
        if mode == 'A1' and is_u:
            A = MH - z * np.eye(2, dtype=np.complex128)
            sv = la.svdvals(A); cnd = float(sv[0] / max(sv[-1], 1e-300))
            if cnd >= 1e8: return 1e9, 1e9, None, (cnd,)
            R = la.inv(A)
        else:
            G = MH @ MH.conj().T
            sh = (abs(z)**2 if mode == 'A1' else z * (la.norm(MH)**2 if mode == 'A2_norm' else 1.0))
            A = G - sh * np.eye(2, dtype=np.complex128)
            sv = la.svdvals(A); cnd = float(sv[0] / max(sv[-1], 1e-300))
            if cnd >= 1e8: return 1e9, 1e9, None, (cnd,)
            R = MH.conj().T @ la.inv(A)
        Meffs.append(M5[:3, 3:] @ R @ M5[3:, :3]); conds.append(cnd)
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - Meffs[0])
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - Meffs[1])
    Lc = s10[:, None] * (L5[:3, :3] - Meffs[2])
    c2, m17 = chi2_17(Uc, Dc, Lc, Unu0, r21_0, tgt)
    return c2, m17, Meffs, tuple(conds)

def run_part_A(U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt):
    print("=== PART (A): COMPLEX-SHIFTED RESOLVENT (cond < 1e8) ===")
    for mode, grids in [
        ('A1', [0.0, 0.02, 0.05, 0.15, 0.3, 1.0, 2.0]),
        ('A2_raw', [0.0, 5e-4, 0.01, 0.07, 0.5, 2.5, 10.0]),
        ('A2_norm', [0.0, 0.004, 0.007, 0.025, 0.1, 0.5, 1.0]),
    ]:
        best = (1e9, None)
        seeds = [(r, i) for r in ([0.0] + grids + [-g for g in grids if g > 0])
                 for i in ([0.0] + grids + [-g for g in grids if g > 0])]
        if mode == 'A1':
            seeds += [(float(ev.real), float(ev.imag)) for ev in la.eigvals(U5[3:5, 3:5])]
        # Coarse scan -> top 6 seeds -> Nelder-Mead
        scored = []
        for zr, zi in seeds:
            c2, m17, Me, cnd = eval_resolvent(mode, zr, zi, U5, D5, L5, s10, sdc, Unu0, r21_0, tgt)
            if Me is not None: scored.append((c2, zr, zi))
        scored.sort(key=lambda x: x[0])
        for _, zr0, zi0 in scored[:6]:
            res = minimize(lambda p: eval_resolvent(mode, p[0], p[1], U5, D5, L5, s10, sdc, Unu0, r21_0, tgt)[0],
                           [zr0, zi0], method='Nelder-Mead', options={'maxiter': 250, 'xatol': 1e-6, 'fatol': 1e-4})
            c2, m17, Me, cnd = eval_resolvent(mode, res.x[0], res.x[1], U5, D5, L5, s10, sdc, Unu0, r21_0, tgt)
            if Me is not None and c2 < best[0]: best = (c2, (res.x[0], res.x[1], m17, Me, cnd))
        c2, (zr, zi, m17, Me, cnd) = best
        st = [eff_stats(Me[k], S) for k, S in enumerate((U_sch, D_sch, L_sch))]
        print(f"[{mode}] z=({zr:+.5f}{zi:+.5f}j) chi2={c2:.2f} max17={m17:.3f}x | cond=({cnd[0]:.2e},{cnd[1]:.2e},{cnd[2]:.2e})")
        print(f"   xi=({st[0][0]:.4f},{st[1][0]:.4f},{st[2][0]:.4f}) a/pi=({st[0][1]:+.4f},{st[1][1]:+.4f},{st[2][1]:+.4f}) cos=({st[0][2]:.4f},{st[1][2]:.4f},{st[2][2]:.4f})")

def poly_eval(mode, p, M5s, s10, sdc, Unu0, r21_0, tgt):
    c1, c2, c3 = complex(p[0], p[1]), complex(p[2], p[3]), complex(p[4], p[5])
    if max(abs(c1), abs(c2), abs(c3)) < 1e-12: return 1e9, 1e9, None
    Ys, Meffs = [], []
    for idx, (M5, sR) in enumerate([(M5s[0], s10), (M5s[1], sdc), (M5s[2], np.ones(3))]):
        M = M5 / la.norm(M5) if mode == 'B_frob' else M5
        H = M.conj().T @ M
        if mode == 'B_tr': H = H / float(np.trace(H).real)
        P = c1 * M + c2 * (M @ H) + c3 * (M @ H @ H)
        P3 = P[:3, :3]
        Ys.append((s10[:, None] * sR[None, :]) * P3)
        Meffs.append(-(P3 / c1 - M[:3, :3]) if abs(c1) > 1e-12 else -P3)
    chi2, m17 = chi2_17(Ys[0], Ys[1], Ys[2], Unu0, r21_0, tgt)
    return chi2, m17, Meffs

def run_part_B(U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt):
    print("\n=== PART (B): LOW-DEGREE COMPLEX MATRIX POLYNOMIAL IN M_5 (ZERO inv/pinv) ===")
    M5s = (U5, D5, L5)
    for mode in ('B_raw', 'B_frob', 'B_tr'):
        rng = np.random.default_rng(2081)
        inits = [[1, 0, -1, 0, 0, 0], [1, 0, 0, 1, 0, -0.5], [1, 0, -10, 5, 1, 0], [0, 0, 1, 0, -1, 0]]
        for _ in range(24):
            sc = 10.0 ** rng.uniform(-2, 2)
            inits.append(list(np.concatenate([[1.0, 0.0], rng.normal(0, sc, 4)])))
        best = (1e9, None)
        scored = sorted([(poly_eval(mode, p, M5s, s10, sdc, Unu0, r21_0, tgt)[0], p) for p in inits], key=lambda x: x[0])
        for _, p0 in scored[:4]:
            res = minimize(lambda p: poly_eval(mode, p, M5s, s10, sdc, Unu0, r21_0, tgt)[0],
                           p0, method='Powell', options={'maxiter': 400, 'ftol': 1e-4})
            c2, m17, Me = poly_eval(mode, res.x, M5s, s10, sdc, Unu0, r21_0, tgt)
            if Me is not None and c2 < best[0]: best = (c2, (res.x, m17, Me))
        c2, (px, m17, Me) = best
        st = [eff_stats(Me[k], S) for k, S in enumerate((U_sch, D_sch, L_sch))]
        print(f"[{mode}] chi2={c2:.2f} max17={m17:.3f}x | c=({px[0]:+.3g}{px[1]:+.3g}j, {px[2]:+.3g}{px[3]:+.3g}j, {px[4]:+.3g}{px[5]:+.3g}j)")
        print(f"   xi=({st[0][0]:.4f},{st[1][0]:.4f},{st[2][0]:.4f}) a/pi=({st[0][1]:+.4f},{st[1][1]:+.4f},{st[2][1]:+.4f}) cos=({st[0][2]:.4f},{st[1][2]:.4f},{st[2][2]:.4f})")

def run_part_C(D5, L5, D_sch, L_sch):
    print("\n=== PART (C): COMPLEX HEAVY-COLUMN WEIGHTS S_7 BEFORE pinv(2x7) ===")
    for nm, M5, Msch in [('D', D5, D_sch), ('L', L5, L_sch)]:
        B37, H27, C23 = M5[:3, 3:], M5[3:, 3:], M5[3:, :3]
        print(f"[{nm}] ||H_CR||F={la.norm(H27[:,:6]):.4f} ||h_P0||={la.norm(H27[:,6]):.4f} ||b_P0||={la.norm(B37[:,6]):.5f} | sv(H_CR)={np.round(la.svdvals(H27[:,:6]),4)}")
        for tag, diag7 in [
            ('unit', [1.0]*7), ('phase_CR_90', [1j]*6 + [1.0]), ('phase_P0_90', [1.0]*6 + [1j]),
            ('phase_diff', [np.exp(0.3j*math.pi)]*6 + [np.exp(-0.7j*math.pi)]),
            ('CR_distinct', [np.exp(1j * 0.37 * k) for k in range(6)] + [1.0]),
            ('rho=0.01', [1.0]*6 + [0.01]), ('rho=100', [1.0]*6 + [100.0]),
            ('rho=10_cplx', [1.0]*6 + [10.0 * np.exp(0.4j * math.pi)]),
        ]:
            S7 = np.diag(diag7)
            Hp = H27 @ S7; sv = la.svdvals(Hp); cnd = float(sv[0] / max(sv[-1], 1e-300))
            Ms = (B37 @ S7) @ la.pinv(Hp) @ C23
            xi, ap, cs = eff_stats(Ms, Msch)
            print(f"  [{tag:11s}] cond={cnd:8.2f} xi={xi:.6f} a/pi={ap:+.6f} cos={cs:.6f} ||dM||={la.norm(Ms-Msch):.2e}")

def main():
    t0 = time.time()
    U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt = build_fixed()
    c2_ref, m17_ref = chi2_17((s10[:,None]*s10[None,:])*(U5[:3,:3]-REF['xi_u']*np.exp(1j*REF['au'])*U_sch),
                              (s10[:,None]*sdc[None,:])*(D5[:3,:3]-np.exp(1j*REF['ad'])*D_sch),
                              s10[:,None]*(L5[:3,:3]-np.exp(1j*REF['al'])*L_sch), Unu0, r21_0, tgt)
    print(f"REF 5p_A: chi2={c2_ref:.3f}, max17={m17_ref:.4f}x")
    run_part_A(U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt)
    run_part_B(U5, D5, L5, U_sch, D_sch, L_sch, s10, sdc, Unu0, r21_0, tgt)
    run_part_C(D5, L5, D_sch, L_sch)
    print(f"Elapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
