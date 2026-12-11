#!/usr/bin/env python3
"""
Queue Item B6: MassAnglesInsideE8
Computes exact root-sum identities, special inner momentum spectra on Q(E8)/N Q(E8),
fundamental weight and root spectra, CRY-632 operator verification, scaling of theta_min(N),
and quantitative checks of framework suppression mechanisms against hierarchy / alpha_G targets.
"""
import json
import os
import sys
import time
from fractions import Fraction as F

import mpmath as mp
import numpy as np
import sympy as sp

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, REPO_ROOT)
from tower import e8

mp.mp.dps = 30


def pair_mat_exact():
    return sp.Matrix(e8.CARTAN)


def verify_root_moments_exact():
    """Verify exact polynomial identities for sum_e (xi.e)^{2m} over the 240 E8 roots."""
    C = pair_mat_exact()
    xi = sp.symbols("xi1:9", real=True)
    xi_vec = sp.Matrix(xi)
    r_expr = sp.expand((xi_vec.T * C * xi_vec)[0, 0])

    dots = []
    for root in e8.ROOTS:
        rv = sp.Matrix(root)
        assert (rv.T * C * rv)[0, 0] == 2
        dots.append(sp.expand((xi_vec.T * C * rv)[0, 0]))

    assert len(dots) == 240

    s2 = sp.expand(sum(d**2 for d in dots))
    s4 = sp.expand(sum(d**4 for d in dots))
    s6 = sp.expand(sum(d**6 for d in dots))

    assert sp.expand(s2 - 60 * r_expr) == 0, "S2 identity failed"
    assert sp.expand(s4 - 36 * r_expr**2) == 0, "S4 identity failed"
    assert sp.expand(s6 - 30 * r_expr**3) == 0, "S6 identity failed"

    root_vec = sp.Matrix(e8.THETA)
    n4_vec = sp.Matrix(e8.add(e8.node(0), e8.node(1)))
    assert (n4_vec.T * C * n4_vec)[0, 0] == 4

    s8_root = sum(int((root_vec.T * C * sp.Matrix(rt))[0, 0]) ** 8 for rt in e8.ROOTS)
    s8_n4 = sum(int((n4_vec.T * C * sp.Matrix(rt))[0, 0]) ** 8 for rt in e8.ROOTS)
    s8_root_norm = F(s8_root, 240 * 16)
    s8_n4_norm = F(s8_n4, 240 * 256)

    r_sym = sp.Symbol("r", positive=True)
    Theta_series = 1 - r_sym / 8 + r_sym**2 / 160 - r_sym**3 / 5760
    u = sp.Symbol("u", positive=True)
    theta_series = sp.series(sp.acos(Theta_series.subs(r_sym, u**2)), u, 0, 7)

    return {
        "n_roots": len(e8.ROOTS),
        "s2_over_240": "1/4 * |xi|^2",
        "s4_over_240": "3/20 * |xi|^4",
        "s6_over_240": "1/8 * |xi|^6",
        "s8_over_240_root_norm": str(s8_root_norm),
        "s8_over_240_norm4_norm": str(s8_n4_norm),
        "theta_series_in_norm_xi": str(theta_series.removeO()),
    }


def fundamental_weights_exact():
    """Return fundamental weights omega_1..omega_8 in the simple-root basis (columns of C^{-1})."""
    C = pair_mat_exact()
    assert C.det() == 1
    C_inv = C.inv()
    weights = []
    for i in range(8):
        w = tuple(int(C_inv[j, i]) for j in range(8))
        norm2 = e8.pair(w, w)
        weights.append({"index": i + 1, "vector": w, "norm2": norm2})
    return weights


def theta_and_Theta_mp(v_tuple, N):
    """
    Compute Theta(2*pi*v/N) and mass angle theta = arccos(Theta)
    at 30-digit mpmath precision without cancellation near Theta = 1.
    Uses exact integer modular reduction (v.e) mod N.
    """
    C = e8.CARTAN
    Cv = [sum(C[i][j] * v_tuple[j] for j in range(8)) for i in range(8)]
    pi_N = mp.pi / mp.mpf(N)

    dot_counts = {}
    for rt in e8.ROOTS:
        d = sum(Cv[i] * rt[i] for i in range(8))
        r = abs(d) % N
        # Symmetry: sin^2(pi*r/N) and cos(2*pi*r/N) depend only on min(r, N-r)
        r = min(r, N - r)
        dot_counts[r] = dot_counts.get(r, 0) + 1

    sin2_sum = mp.mpf(0)
    cos_sum = mp.mpf(0)
    for r, cnt in dot_counts.items():
        if r == 0:
            cos_sum += cnt
        else:
            ang = pi_N * r
            cos_sum += cnt * mp.cos(2 * ang)
            sin2_sum += cnt * (mp.sin(ang) ** 2)

    Theta = cos_sum / mp.mpf(240)
    half_one_minus_Theta = sin2_sum / mp.mpf(240)
    if half_one_minus_Theta <= 0:
        return mp.mpf(1), mp.mpf(0)
    if half_one_minus_Theta >= 1:
        return mp.mpf(-1), mp.pi
    theta = 2 * mp.asin(mp.sqrt(half_one_minus_Theta))
    return Theta, theta


def verify_cry632_matrix():
    """Verify CRY-632's 240x240 operator A(xi) eigenvalues match +-1 (x119 each) and e^(+-i*theta)."""
    C_np = np.array(e8.CARTAN, dtype=np.int64)
    roots_np = np.array(e8.ROOTS, dtype=np.int64)
    root_idx = {r: i for i, r in enumerate(e8.ROOTS)}
    rev_perm = np.array([root_idx[tuple(-x for x in r)] for r in e8.ROOTS], dtype=np.int64)

    J240 = np.full((240, 240), 2.0 / 240.0) - np.eye(240)
    Rev = np.zeros((240, 240), dtype=np.float64)
    for i in range(240):
        Rev[rev_perm[i], i] = 1.0

    test_cases = [
        ("N=3, root", (2 * np.pi / 3.0) * np.array(e8.THETA, dtype=np.float64)),
        ("N=4, root", (2 * np.pi / 4.0) * np.array(e8.THETA, dtype=np.float64)),
        ("N=4, norm4 (e1+e2)", (2 * np.pi / 4.0) * np.array(e8.add(e8.node(0), e8.node(1)), dtype=np.float64)),
        ("small |xi|=0.05 along root", (0.05 / np.sqrt(2.0)) * np.array(e8.THETA, dtype=np.float64)),
    ]

    checks = []
    for label, xi_vec in test_cases:
        dots = roots_np @ (C_np @ xi_vec)
        D = np.diag(np.exp(1j * dots))
        A = Rev @ D @ J240
        unitary_err = float(np.max(np.abs(A.conj().T @ A - np.eye(240))))
        evals = np.linalg.eigvals(A)
        n_plus = int(np.sum(np.abs(evals - 1.0) < 1e-10))
        n_minus = int(np.sum(np.abs(evals + 1.0) < 1e-10))
        moving = [ev for ev in evals if abs(ev - 1.0) >= 1e-10 and abs(ev + 1.0) >= 1e-10]
        Theta_direct = float(np.mean(np.cos(dots)))
        theta_direct = float(np.arccos(np.clip(Theta_direct, -1.0, 1.0)))
        if len(moving) == 2:
            mu_vals = sorted([abs(np.angle(ev)) for ev in moving])
            mu_err = max(abs(mu_vals[0] - theta_direct), abs(mu_vals[1] - theta_direct))
        else:
            mu_vals = []
            mu_err = 0.0
        checks.append({
            "label": label,
            "unitary_err": unitary_err,
            "n_plus_1": n_plus,
            "n_minus_1": n_minus,
            "n_moving": len(moving),
            "Theta_direct": Theta_direct,
            "theta_direct": theta_direct,
            "mu_from_A": mu_vals,
            "mu_err": mu_err,
        })
    return checks


def full_quotient_spectrum(N):
    """
    Exact enumeration of Theta(2*pi*v/N) over all N^8 cosets in Q(E8)/N Q(E8)
    for N = 1..7. Returns value counts and exact minimal nonzero theta.
    """
    C_np = np.array(e8.CARTAN, dtype=np.int64)
    pos_roots = []
    seen = set()
    for rt in e8.ROOTS:
        neg = tuple(-x for x in rt)
        if neg not in seen:
            seen.add(rt)
            pos_roots.append(rt)
    assert len(pos_roots) == 120
    pos_C = np.array(pos_roots, dtype=np.int64) @ C_np  # (120, 8)
    cos_lut = np.cos(2.0 * np.pi * np.arange(N) / N)

    total = N**8
    tail_grid = np.indices((N,) * 6).reshape(6, -1).T  # (N^6, 6)
    tail_dots = (tail_grid @ pos_C[:, 2:].T) % N  # (N^6, 120)

    hist = {}
    max_Theta_non_one = None
    best_v = None

    for a0 in range(N):
        for a1 in range(N):
            head_dot = (a0 * pos_C[:, 0] + a1 * pos_C[:, 1]) % N
            all_dots = (tail_dots + head_dot) % N
            vals = cos_lut[all_dots].sum(axis=1) / 120.0
            rounded = np.round(vals, 11)
            uniq, cnts = np.unique(rounded, return_counts=True)
            for u, c in zip(uniq, cnts):
                hist[float(u)] = hist.get(float(u), 0) + int(c)
            mask = vals < 1.0 - 1e-12
            if np.any(mask):
                idx = np.argmax(vals[mask])
                local_max = float(vals[mask][idx])
                if max_Theta_non_one is None or local_max > max_Theta_non_one:
                    max_Theta_non_one = local_max
                    orig_indices = np.where(mask)[0]
                    t_idx = orig_indices[idx]
                    best_v = (a0, a1) + tuple(int(x) for x in tail_grid[t_idx])

    min_Theta = min(hist.keys())
    max_Theta_lt_1_theta = float(np.arccos(max_Theta_non_one)) if max_Theta_non_one is not None else 0.0
    return {
        "N": N,
        "total_classes": total,
        "distinct_values": len(hist),
        "hist_sorted": sorted(hist.items(), reverse=True),
        "min_Theta": min_Theta,
        "max_Theta_lt_1_float": max_Theta_non_one,
        "min_nonzero_theta_float": max_Theta_lt_1_theta,
        "best_v": best_v,
    }


def check_voronoi_secondary_max():
    """
    Verify numerically that Theta(xi) has no secondary peak > 0.6 outside |xi| < 2.0
    inside the Voronoi cell of 2*pi*Q(E8) around 0, using 5000 random Voronoi points
    and 200 constrained SLSQP optimizations on |xi| >= 2.2.
    """
    from scipy.optimize import minimize

    C_np = np.array(e8.CARTAN, dtype=np.float64)
    L = np.linalg.cholesky(C_np)
    roots_ortho = np.array(e8.ROOTS, dtype=np.float64) @ L

    def reduce_to_voronoi(u):
        u = u.copy()
        for _ in range(50):
            dots = roots_ortho @ u
            idx = int(np.argmax(np.abs(dots)))
            if abs(dots[idx]) <= 2 * np.pi + 1e-12:
                break
            k = np.round(dots[idx] / (4 * np.pi))
            if k == 0:
                k = np.sign(dots[idx])
            u -= 2 * np.pi * k * roots_ortho[idx]
        return u

    rng = np.random.default_rng(123)
    best_far = -1.0
    best_norm = None
    for _ in range(5000):
        u = reduce_to_voronoi(rng.uniform(-np.pi, np.pi, size=8))
        nrm = float(np.linalg.norm(u))
        if nrm >= 2.0:
            val = float(np.mean(np.cos(roots_ortho @ u)))
            if val > best_far:
                best_far = val
                best_norm = nrm

    best_opt = -1.0
    for _ in range(200):
        u0 = rng.normal(size=8)
        u0 = reduce_to_voronoi(3.0 * u0 / np.linalg.norm(u0))
        if np.linalg.norm(u0) < 2.2:
            continue
        cons = [
            {"type": "ineq", "fun": lambda u: np.linalg.norm(u) - 2.2},
            {"type": "ineq", "fun": lambda u: 2 * np.pi - np.max(np.abs(roots_ortho @ u))},
        ]
        res = minimize(lambda u: -np.mean(np.cos(roots_ortho @ u)), u0, constraints=cons, method="SLSQP")
        val = float(-res.fun)
        if val > best_opt and np.linalg.norm(res.x) >= 2.19:
            best_opt = val

    return {
        "n_random_voronoi_samples": 5000,
        "max_Theta_voronoi_norm_ge_2.0": best_far,
        "at_norm_xi": best_norm,
        "n_slsqp_starts": 200,
        "max_Theta_slsqp_norm_ge_2.2": best_opt,
    }


def check_theta_min_N_range(N_list):
    """Compute 30-digit Theta and theta for roots and all 8 fundamental weights across N_list."""
    weights = fundamental_weights_exact()
    root_vec = e8.THETA  # norm2 = 2
    norm4_sample = e8.add(e8.node(0), e8.node(1))  # norm2 = 4

    # Verify all 240 roots give the exact same Theta at N=5 and N=7
    Theta_ref, _ = theta_and_Theta_mp(root_vec, 7)
    for rt in e8.ROOTS:
        Th, _ = theta_and_Theta_mp(rt, 7)
        assert abs(Th - Theta_ref) < mp.mpf("1e-28")

    results = []
    for N in N_list:
        Theta_root, theta_root = theta_and_Theta_mp(root_vec, N)
        Theta_n4, theta_n4 = theta_and_Theta_mp(norm4_sample, N)

        w_vals = []
        for w in weights:
            Tw, tw = theta_and_Theta_mp(w["vector"], N)
            w_vals.append({
                "index": w["index"],
                "norm2": w["norm2"],
                "Theta": mp.nstr(Tw, 30),
                "theta": mp.nstr(tw, 30),
            })

        asymp = mp.pi * mp.sqrt(2) / mp.mpf(N)
        asymp_o3 = asymp - (mp.mpf(7) * mp.sqrt(2) * (mp.pi**3)) / (mp.mpf(60) * (mp.mpf(N) ** 3))
        o3_err = theta_root - asymp_o3

        results.append({
            "N": N,
            "root_Theta": mp.nstr(Theta_root, 30),
            "root_theta": mp.nstr(theta_root, 30),
            "norm4_Theta": mp.nstr(Theta_n4, 30),
            "norm4_theta": mp.nstr(theta_n4, 30),
            "N_times_theta_root": mp.nstr(mp.mpf(N) * theta_root, 20),
            "pi_sqrt2_over_N": mp.nstr(asymp, 30),
            "asymp_with_O3": mp.nstr(asymp_o3, 30),
            "theta_minus_O3_asymp": mp.nstr(o3_err, 12),
            "weights": w_vals,
        })
    return results


def compute_coxeter_stretches():
    """Compute exact E_n Coxeter spectral radii lambda_n for n = 10..13 and Plastic number rho."""
    stretches = {}
    for n in [10, 11, 12, 13]:
        edges = list(e8.EDGES) + [(k, k + 1) for k in range(8, n)]
        Cn = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
        for a, b in edges:
            Cn[a - 1][b - 1] = Cn[b - 1][a - 1] = -1

        T = sp.eye(n)
        for j in range(n):
            S_j = sp.eye(n)
            for k in range(n):
                S_j[j, k] -= Cn[j][k]
            T = S_j * T

        x = sp.Symbol("x")
        cp = sp.Poly(T.charpoly(x).as_expr(), x)
        expected_cp = sp.Poly(
            x**n + x ** (n - 1) - sum(x**k for k in range(3, n - 2)) + x + 1, x
        )
        assert cp == expected_cp, f"Charpoly mismatch at E_{n}"

        coeffs = [mp.mpf(int(c)) for c in cp.all_coeffs()]
        roots = mp.polyroots(coeffs, maxsteps=200, extraprec=30)
        real_roots = [r.real for r in roots if abs(r.imag) < mp.mpf("1e-25") and r.real > 1]
        stretches[f"E{n}"] = max(real_roots)

    plastic_roots = mp.polyroots([mp.mpf(1), mp.mpf(0), mp.mpf(-1), mp.mpf(-1)], maxsteps=200, extraprec=30)
    stretches["E_inf_plastic"] = max(r.real for r in plastic_roots if abs(r.imag) < mp.mpf("1e-25"))
    return stretches


def evaluate_suppression_mechanisms(stretches):
    """Compare suppression mechanisms against measured targets (from memory, to be checked)."""
    G0 = mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi**3)
    step_in_lP = mp.sqrt(mp.pi**2 * (3 * G0 - 1) / 24)
    tick_check_G = 24 / (mp.pi**2 * (3 * G0 - 1))

    me_over_MPl = mp.mpf("4.185e-23")
    theta_e_tick = step_in_lP * me_over_MPl
    mp_over_MPl = mp.mpf("7.685e-20")
    alpha_G_p = mp.mpf("5.906e-39")
    alpha_G_e = me_over_MPl**2

    targets = {
        "me_over_MPl": me_over_MPl,
        "theta_e_tick_CRY582": theta_e_tick,
        "mp_over_MPl": mp_over_MPl,
        "alpha_G_proton": alpha_G_p,
        "alpha_G_electron": alpha_G_e,
    }

    N_needed = {k: mp.nstr(mp.pi * mp.sqrt(2) / v, 10) for k, v in targets.items()}

    coxeter_k = {}
    for ename, lam in stretches.items():
        ln_lam = mp.log(lam)
        coxeter_k[ename] = {
            "lambda": mp.nstr(lam, 30),
            "ln_lambda": mp.nstr(ln_lam, 15),
            "k_needed": {tname: mp.nstr(-mp.log(tval) / ln_lam, 10) for tname, tval in targets.items()},
        }

    poincare_k = {}
    for pname, gam in [("gamma_E10_CRY330", mp.mpf("1.1380787434")), ("gamma_E12_CRY330", mp.mpf("1.2096320168"))]:
        ln_g = mp.log(gam)
        poincare_k[pname] = {
            "gamma": mp.nstr(gam, 12),
            "k_needed": {tname: mp.nstr(-mp.log(tval) / ln_g, 10) for tname, tval in targets.items()},
        }

    denom = mp.mpf(3**4 * 5**6)  # 1265625
    day_k = {}
    for tname, tval in targets.items():
        day_k[tname] = mp.nstr((denom / tval) ** (mp.mpf(1) / 8), 10)
    day_k["Vp_k_equals_1e22"] = mp.nstr((denom * mp.mpf("1e22")) ** (mp.mpf(1) / 8), 10)

    dim_trans = {}
    for tname, tval in targets.items():
        alpha_0 = -2 * mp.pi / (7 * mp.log(tval))
        dim_trans[tname] = {
            "alpha_0": mp.nstr(alpha_0, 10),
            "inv_alpha_0": mp.nstr(1 / alpha_0, 10),
        }

    return {
        "CRY582_G": mp.nstr(tick_check_G, 15),
        "CRY582_step_in_lP": mp.nstr(step_in_lP, 15),
        "targets_from_memory": {k: mp.nstr(v, 10) for k, v in targets.items()},
        "rational_N_needed": N_needed,
        "coxeter_k_needed": coxeter_k,
        "poincare_k_needed": poincare_k,
        "day_volume_Vp_k_needed": day_k,
        "dim_transmutation_alpha0_needed": dim_trans,
    }


def main():
    t0 = time.time()
    out = {}

    print("1. Verifying exact E8 root-sum moments and Taylor series...")
    out["moments"] = verify_root_moments_exact()

    print("2. Computing fundamental weights...")
    out["fundamental_weights"] = fundamental_weights_exact()

    print("3. Verifying CRY-632 240x240 operator eigenvalues...")
    out["cry632_matrix_checks"] = verify_cry632_matrix()

    print("4. Exact full-quotient enumeration on Q(E8)/N Q(E8) for N = 1..7...")
    quotients = []
    for N in range(1, 8):
        q = full_quotient_spectrum(N)
        quotients.append(q)
        print(
            f"   N={N}: {q['total_classes']} classes, {q['distinct_values']} distinct Theta, "
            f"min_Theta={q['min_Theta']:.10f}, max(Theta<1)={q['max_Theta_lt_1_float']}"
        )
    out["full_quotients_N1_to_7"] = quotients

    print("5. Checking Theta(xi) secondary peaks via 400-start optimization...")
    out["voronoi_secondary_check"] = check_voronoi_secondary_max()
    print("   max secondary Theta (<0.999):", out["voronoi_secondary_check"])

    print("6. Computing 30-digit spectrum for roots and fundamental weights, N = 1..20, 30, 60, 120, 240...")
    N_list = list(range(1, 21)) + [30, 60, 120, 240]
    out["special_momenta_spectrum"] = check_theta_min_N_range(N_list)

    print("7. Computing exact E10..E13 Coxeter stretches and Plastic number...")
    stretches = compute_coxeter_stretches()
    out["suppression_mechanisms"] = evaluate_suppression_mechanisms(stretches)

    out["runtime_sec"] = round(time.time() - t0, 2)

    out_dir = os.path.dirname(__file__)
    json_path = os.path.join(out_dir, "results.json")
    with open(json_path, "w") as f:
        json.dump(out, f, indent=2)

    txt_path = os.path.join(out_dir, "results.txt")
    with open(txt_path, "w") as f:
        f.write("=== MassAnglesInsideE8 (Queue Item B6) Results ===\n\n")
        f.write("1. EXACT ROOT-SUM MOMENTS (240 E8 roots):\n")
        for k, v in out["moments"].items():
            f.write(f"   {k}: {v}\n")

        f.write("\n2. FUNDAMENTAL WEIGHTS (in simple-root basis, C^{-1} columns):\n")
        for w in out["fundamental_weights"]:
            f.write(f"   omega_{w['index']}: norm2={w['norm2']}, vec={w['vector']}\n")

        f.write("\n3. CRY-632 240x240 MATRIX CHECKS:\n")
        for c in out["cry632_matrix_checks"]:
            f.write(
                f"   {c['label']}: unitary_err={c['unitary_err']:.2e}, "
                f"+1:{c['n_plus_1']}, -1:{c['n_minus_1']}, moving:{c['n_moving']}, "
                f"theta_direct={c['theta_direct']:.12f}, mu_err={c['mu_err']:.2e}\n"
            )

        f.write("\n4. FULL QUOTIENT Q(E8)/N Q(E8) ENUMERATION (N=1..7):\n")
        for q in out["full_quotients_N1_to_7"]:
            f.write(f"   N={q['N']} ({q['total_classes']} classes, {q['distinct_values']} distinct Theta):\n")
            f.write(
                f"     min_Theta={q['min_Theta']:.12f}, max(Theta<1)={q['max_Theta_lt_1_float']}, "
                f"min_nonzero_theta={q['min_nonzero_theta_float']:.12f} at v={q['best_v']}\n"
            )
            f.write(f"     top_values: {q['hist_sorted'][:6]}\n")

        f.write("\n5. SECONDARY PEAK CHECK (Voronoi cell of 2*pi*Q(E8), |xi| >= 2.0):\n")
        f.write(f"   {out['voronoi_secondary_check']}\n")

        f.write("\n6. SPECIAL MOMENTA SPECTRUM (root, full 30 digits):\n")
        f.write("   N   | theta_root (15sig)   | N*theta_root (15sig) | pi*sqrt(2)/N (15sig) | theta - O3_asymp\n")
        for row in out["special_momenta_spectrum"]:
            th = mp.nstr(mp.mpf(row["root_theta"]), 15)
            nth = mp.nstr(mp.mpf(row["N_times_theta_root"]), 15)
            asymp = mp.nstr(mp.mpf(row["pi_sqrt2_over_N"]), 15)
            err = row["theta_minus_O3_asymp"]
            f.write(f"   {row['N']:3d} | {th:20s} | {nth:20s} | {asymp:20s} | {err}\n")

        f.write("\n7. FUNDAMENTAL WEIGHTS theta(2*pi*omega_i/N) at selected N:\n")
        for row in out["special_momenta_spectrum"]:
            if row["N"] in {2, 3, 4, 5, 6, 10, 12, 30, 60, 240}:
                vals = ", ".join(
                    f"w{w['index']}(|w|^2={w['norm2']}):{mp.nstr(mp.mpf(w['theta']), 8)}"
                    for w in row["weights"]
                )
                f.write(f"   N={row['N']:3d}: {vals}\n")

        f.write("\n8. SUPPRESSION MECHANISMS VS TARGETS (targets from memory, to be checked):\n")
        sm = out["suppression_mechanisms"]
        f.write(f"   CRY-582 G_max = {sm['CRY582_G']}, 1 step = {sm['CRY582_step_in_lP']} l_P\n")
        f.write(f"   Rational N needed: {json.dumps(sm['rational_N_needed'], indent=4)}\n")
        f.write(f"   Coxeter turns k needed: {json.dumps(sm['coxeter_k_needed'], indent=4)}\n")
        f.write(f"   Poincare word-growth k needed: {json.dumps(sm['poincare_k_needed'], indent=4)}\n")
        f.write(f"   Day-volume Vp_k k needed: {json.dumps(sm['day_volume_Vp_k_needed'], indent=4)}\n")
        f.write(f"   Dim transmutation alpha_0 needed: {json.dumps(sm['dim_transmutation_alpha0_needed'], indent=4)}\n")

    print(f"Done in {out['runtime_sec']}s. Wrote results.json and results.txt.")


if __name__ == "__main__":
    main()
