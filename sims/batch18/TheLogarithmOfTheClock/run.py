"""B12 TheLogarithmOfTheClock: E8..E13 periodic/additive/multiplicative table, c_+(alpha) vs f(alpha), and decay to v_+ vs gap to u=1."""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G


def Sm(G, i):
    Mat = np.eye(len(G), dtype=np.int64)
    Mat[i - 1, :] -= G[i - 1]
    return Mat


def wordM(G, ws):
    Mat = np.eye(len(G), dtype=np.int64)
    for k in ws:
        Mat = Sm(G, k) @ Mat
    return Mat


def outward(n):
    return [4, 2, 3, 5, 1] + list(range(6, n + 1))


def generate_e8_roots(G8):
    """Generate all 240 E8 roots in simple-root basis by Coxeter reflection closure."""
    simples = [tuple(int(x) for x in np.eye(8, dtype=np.int64)[i]) for i in range(8)]
    seen = set(simples + [tuple(-x for x in r) for r in simples])
    queue = list(seen)
    S_mats = [Sm(G8, i) for i in range(1, 9)]
    while queue:
        cur = queue.pop()
        vec = np.array(cur, dtype=np.int64)
        for S in S_mats:
            nxt = tuple(int(x) for x in (S @ vec))
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    roots = sorted(seen)
    assert len(roots) == 240
    return np.array(roots, dtype=np.int64)


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B12: TheLogarithmOfTheClock ===")
    x_sym = sp.Symbol("x")
    table = []
    C_mats = {}
    G_mats = {}
    eigs_data = {}

    log("\n1. E8..E13 exact Cartan determinant, charpoly, spectral radius, ln(rho_n), and action:")
    log(f"  {'n':>2s} | {'det(G_n)':>8s} | {'rho_n':>14s} | {'ln(rho_n)':>12s} | {'action & spectral structure':45s} | charpoly")
    for n in range(8, 14):
        G = cart(n)
        C = wordM(G, outward(n))
        G_mats[n] = G
        C_mats[n] = C
        detG = int(round(float(sp.Matrix(G.tolist()).det())))
        assert detG == 9 - n

        cp_poly = sp.Matrix(C.tolist()).charpoly(x_sym)
        cp_expr = cp_poly.as_expr()
        # High-precision roots via mpmath from integer coefficients
        coeffs = [int(c) for c in cp_poly.all_coeffs()]
        mp_roots = mp.polyroots(coeffs, maxsteps=200, extraprec=30)
        moduli = sorted([float(abs(r)) for r in mp_roots], reverse=True)
        real_pos = sorted([float(mp.re(r)) for r in mp_roots if abs(mp.im(r)) < 1e-20 and mp.re(r) > 0], reverse=True)
        rho_n = float(real_pos[0]) if real_pos and abs(real_pos[0] - moduli[0]) < 1e-8 else moduli[0]
        ln_rho = math.log(rho_n)

        # Eigenvalue classification
        n_gt1 = sum(1 for m in moduli if m > 1.0 + 1e-8)
        n_lt1 = sum(1 for m in moduli if m < 1.0 - 1e-8)
        n_unit = len(moduli) - n_gt1 - n_lt1

        if n == 8:
            # Verify order 30
            P = np.eye(8, dtype=np.int64)
            order = None
            for k in range(1, 61):
                P = P @ C
                if np.array_equal(P, np.eye(8, dtype=np.int64)):
                    order = k
                    break
            action_desc = f"Periodic: C_8^{order} = I (all |lambda|=1)"
        elif n == 9:
            # Verify Jordan block: (C_9^30 - I)^2 == 0, non-zero nilpotent shift along delta_9
            C30 = np.linalg.matrix_power(C, 30) - np.eye(9, dtype=np.int64)
            assert np.any(C30 != 0) and np.all((C30 @ C30) == 0)
            action_desc = "Additive: C_9^30 = I + nilp (x -> x + f*delta)"
        else:
            action_desc = f"Multiplicative: rho={rho_n:.6f}, {n_unit} on |z|=1, 1/rho={1/rho_n:.5f}"

        log(f"  {n:2d} | {detG:8d} | {rho_n:14.10f} | {ln_rho:12.8f} | {action_desc:45s} | {sp.sstr(cp_expr)}")
        table.append({
            "n": n, "det_G": detG, "charpoly": sp.sstr(cp_expr),
            "rho_n": rho_n, "ln_rho_n": ln_rho,
            "n_gt1": n_gt1, "n_unit": n_unit, "n_lt1": n_lt1,
            "action": action_desc,
        })
        eigs_data[n] = (coeffs, mp_roots, rho_n, ln_rho)

    # 2. E8 roots: compute f(alpha) from E9 shift and c_+(alpha) from E10..E12 Perron mode
    log("\n2. E9 additive day shift f(alpha) vs E10..E12 link coordinate c_+(alpha) on all 240 E8 roots:")
    roots8 = generate_e8_roots(G_mats[8])

    # E9 null root delta_9 (minimal positive integer null vector of G_9)
    ns = sp.Matrix(G_mats[9].tolist()).nullspace()
    assert len(ns) == 1
    d9 = ns[0]
    lcm_d = sp.ilcm(*[sp.fraction(x)[1] for x in d9])
    delta9 = np.array([int(x * lcm_d) for x in d9], dtype=np.int64)
    if delta9[8] < 0:
        delta9 = -delta9
    # Normalize so C_9^30 e_i - e_i = f_raw(e_i) * delta9 -> let's find exact relation to affine component!
    C9_30_mI = np.linalg.matrix_power(C_mats[9], 30) - np.eye(9, dtype=np.int64)
    # Every column j of C9_30_mI (for j=0..7) is a scalar multiple of delta9
    f_vals = []
    for r in roots8:
        r9 = np.concatenate([r, [0]])
        diff9 = C9_30_mI @ r9
        # ratio diff9 / delta9 (using index 8 where delta9[8] != 0)
        assert delta9[8] != 0
        assert diff9[8] % delta9[8] == 0
        m = int(diff9[8] // delta9[8])
        assert np.array_equal(diff9, m * delta9)
        f_vals.append(m)
    f_arr = np.array(f_vals, dtype=np.float64)
    # Check f range and zero count (expect +-1..+-6 and 28 zeros up to overall sign/multiple of 30)
    # Notice delta9[8] = 1, and each tick has affine shift? Let's print set of f_vals!
    log(f"  E9 null vector delta_9 = {delta9.tolist()}")
    log(f"  Distinct C_9^30 shifts f_day(alpha) in units of delta_9: {sorted(set(f_vals))} (n_zero={int(np.sum(f_arr==0))})")

    # Wait: let's also extract per-tick link-9 jump on turn 1: g1(alpha) = (C_10 r)_9 or (C_9 r)_8!
    g_tick1 = np.array([(C_mats[9] @ np.concatenate([r, [0]]))[8] for r in roots8], dtype=np.float64)
    log(f"  First-tick E9 link jump g_tick1 = (C_9 r)_8 distinct values: {sorted(set(int(x) for x in g_tick1))}")

    corr_results = {}
    for n in (10, 11, 12):
        G = G_mats[n].astype(np.float64)
        C = C_mats[n].astype(np.float64)
        rho = eigs_data[n][2]

        # Right eigenvectors for rho and 1/rho via exact float + iterative power refinement
        evals, evecs = np.linalg.eig(C)
        idx_p = int(np.argmax(np.abs(evals)))
        idx_m = int(np.argmin(np.abs(evals)))
        vp = np.real(evecs[:, idx_p])
        vm = np.real(evecs[:, idx_m])
        # Fix sign so vp[-1] > 0 (growth positive on outermost link)
        if vp[-1] < 0:
            vp = -vp
        # Normalize vp[8] = 1 (first new link coordinate = 1, as in CRY-1206: (1, rho, rho^2, ...))
        vp = vp / vp[8]
        # Verify inner product <v_+, v_+>_G = 0 and <v_+, v_-> != 0
        ip_pp = float(vp @ G @ vp)
        ip_mm = float(vm @ G @ vm)
        ip_pm = float(vp @ G @ vm)
        # Normalize vm so <v_+, v_-> = -1 (as in CRY-1206)
        vm = vm / (-ip_pm)
        assert abs(float(vp @ G @ vm) + 1.0) < 1e-10

        # Compute c_+(alpha) = <alpha, v_-> / <v_+, v_-> = -(alpha_n^T G vm) for all 240 E8 roots
        roots_n = np.zeros((240, n), dtype=np.float64)
        roots_n[:, :8] = roots8.astype(np.float64)
        c_plus = -(roots_n @ G @ vm)
        abs_c = np.abs(c_plus)
        min_abs_c = float(np.min(abs_c))
        max_abs_c = float(np.max(abs_c))
        ln_abs_c = np.log(abs_c)

        # Verify asymptotic C^t r / rho^t -> c_+ v_+ at t = 40 (where residual ~ rho^-40)
        C_40 = np.linalg.matrix_power(C, 40)
        link9_40 = (roots_n @ C_40.T)[:, 8] / (rho ** 40)  # since vp[8] = 1
        max_proj_err = float(np.max(np.abs(link9_40 - c_plus)))

        # Correlations with f_arr and |f_arr| and g_tick1
        def pearson(a, b):
            if np.std(a) < 1e-12 or np.std(b) < 1e-12:
                return 0.0
            return float(np.corrcoef(a, b)[0, 1])

        corr_lnc_f = pearson(ln_abs_c, f_arr)
        corr_lnc_absf = pearson(ln_abs_c, np.abs(f_arr))
        corr_lnc_f2 = pearson(ln_abs_c, f_arr ** 2)
        corr_c_f = pearson(c_plus, f_arr)
        corr_c_g1 = pearson(c_plus, g_tick1)

        # Check mean ln|c_+| conditioned on |f|
        by_absf = {}
        for fv in sorted(set(int(abs(x)) for x in f_vals)):
            mask = (np.abs(f_arr) == fv)
            vals = ln_abs_c[mask]
            by_absf[fv] = (int(np.sum(mask)), float(np.mean(vals)), float(np.min(vals)), float(np.max(vals)))

        log(f"  E{n} (rho={rho:.8f}, <v+,v+>_G={ip_pp:.2e}, max|link9/rho^40 - c+|={max_proj_err:.2e}):")
        log(f"    |c_+(alpha)| in [{min_abs_c:.6f}, {max_abs_c:.6f}] (zero count = {int(np.sum(abs_c < 1e-12))})")
        log(f"    ln|c_+| range [{float(np.min(ln_abs_c)):.4f}, {float(np.max(ln_abs_c)):.4f}]")
        log(f"    corr(ln|c_+|, f) = {corr_lnc_f:+.6f} (exact 0 by +/- symmetry), corr(ln|c_+|, |f|) = {corr_lnc_absf:+.6f}, corr(c_+, f) = {corr_c_f:+.6f}, corr(c_+, g1) = {corr_c_g1:+.6f}")
        for fv, (cnt, mn, lo, hi) in by_absf.items():
            log(f"      |f|={fv}: count={cnt:3d}, mean(ln|c_+|)={mn:+.4f}  [{lo:+.4f}, {hi:+.4f}]")

        corr_results[f"E{n}"] = {
            "rho": rho, "ip_pp": ip_pp, "max_proj_err_t40": max_proj_err,
            "min_abs_c": min_abs_c, "max_abs_c": max_abs_c,
            "corr_lnc_f": corr_lnc_f, "corr_lnc_absf": corr_lnc_absf,
            "corr_lnc_f2": corr_lnc_f2, "corr_c_f": corr_c_f, "corr_c_g1": corr_c_g1,
            "by_absf": {str(k): {"count": v[0], "mean": v[1], "min": v[2], "max": v[3]} for k, v in by_absf.items()},
        }

    # 3. Walker gap after t ticks vs root distance from v_+ after t turns
    log("\n3. Walker's gap to the limit after t ticks vs E10 root's distance from v_+ after t turns:")
    G10 = G_mats[10].astype(np.float64)
    C10 = C_mats[10].astype(np.float64)
    rho10 = eigs_data[10][2]
    ln_rho10 = eigs_data[10][3]
    # Recompute vp, vm for E10
    evals, evecs = np.linalg.eig(C10)
    vp10 = np.real(evecs[:, int(np.argmax(np.abs(evals)))])
    vm10 = np.real(evecs[:, int(np.argmin(np.abs(evals)))])
    if vp10[-1] < 0:
        vp10 = -vp10
    vp10 = vp10 / vp10[8]
    vm10 = vm10 / (-float(vp10 @ G10 @ vm10))
    # Pick first E8 simple root alpha_1
    r0 = np.zeros(10, dtype=np.float64)
    r0[0] = 1.0
    c0 = -float(r0 @ G10 @ vm10)
    # Choose matched M_10 so kappa = 1/(4 M_10) = ln(rho_10) => M_10 = 1/(4 * ln_rho10)
    M_matched = 1.0 / (4.0 * ln_rho10)
    log(f"   At E10: rho_10 = {rho10:.8f}, ln(rho_10) = {ln_rho10:.8f}, matched M_10 = 1/(4 ln rho_10) = {M_matched:.6f}")
    log(f"   Compare E10 normalized vector residual D(t) = || C10^t r / rho10^t - c_+ v_+ ||_2")
    log(f"   against smooth walker gap N(t) = 2 * kappa * delta_rho(t) ~ N_0 * exp(-kappa * t), kappa = 1/(4M):")
    dist_rows = []
    cur = r0.copy()
    for t in (1, 2, 5, 10, 15, 20, 30, 40):
        C_t_r = np.linalg.matrix_power(C10, t) @ r0
        res_vec = C_t_r / (rho10 ** t) - c0 * vp10
        d_vec = float(np.linalg.norm(res_vec))
        # Exact smooth radial fall asymptotic: (rho(t) - M/2) ~ delta_0 exp(-t/(2M)), N(t) ~ s/4M ~ exp(-t/(4M)) = rho10^{-t}
        N_smooth = math.exp(-ln_rho10 * t)
        gap_smooth = math.exp(-2.0 * ln_rho10 * t)  # rho - M/2 ~ exp(-t/(2M)) = rho_10^{-2t}!
        ratio = d_vec / N_smooth
        log(f"     t={t:2d}: D_E10(t)={d_vec:.6e}, exp(-t ln rho)={N_smooth:.6e}, ratio D/exp(-t ln rho)={ratio:.4f}, exp(-2 t ln rho)={gap_smooth:.6e}")
        dist_rows.append({"t": t, "D_E10": d_vec, "exp_minus_t_lnrho": N_smooth, "ratio": ratio, "gap_rho": gap_smooth})

    log("   Observation on rates & same function:")
    log("     - In E10..E13 (Salem spectrum), all non-Perron eigenvalues except 1/rho_n lie on the unit circle |lambda|=1.")
    log("     - So C_n^t r / rho_n^t - c_+ v_+ has bounded oscillatory unit-circle modes and decays EXACTLY as |lambda_unit / rho_n|^t = rho_n^{-t} = exp(-t ln rho_n).")
    log("     - Meanwhile for the falling lattice walker at matched M_n = 1/(4 ln rho_n):")
    log("       N(t) (proper gap kappa * s(t)) decays as exp(-t/(4M)) = exp(-t ln rho_n) = rho_n^{-t},")
    log("       while coordinate gap delta_rho(t) = rho(t) - M/2 = N^2 * ... decays TWICE as fast as exp(-t/(2M)) = rho_n^{-2t}.")
    log("     - Honest separation: the functional law exp(-rate * t) (power 1/base^t turned additive in the exponent by ln) is the SAME mathematical form,")
    log("       with N(t) matching rho_n^{-t} iff B/4M or time-per-turn is scaled so kappa = ln rho_n (B5 found M_n = 1.54..1.01, order-1 lattice size).")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")

    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({
            "table": table,
            "correlations": corr_results,
            "distance_vs_gap_E10": dist_rows,
            "matched_M10": M_matched,
        }, f, indent=2)
    log("\nDone B12.")


if __name__ == "__main__":
    main()
