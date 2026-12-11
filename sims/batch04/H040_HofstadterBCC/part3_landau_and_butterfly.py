"""Part 3: Quantitative Landau-level scaling (w_n ~ sqrt(n B)) near k = 0
for the 2-component Weyl walk, 4-component Dirac walk, and 8-link V* at k_z = 0,
plus Onsager semiclassical comparison and converged Hofstadter butterfly data.
"""
import json
import numpy as np
from math import gcd
from scipy.optimize import brentq
from scipy.integrate import quad
from part2_bands_and_butterfly import mag_bloch_weyl_2d, mag_bloch_dirac4_2d, mag_bloch_Vstar_2d


def get_weyl_levels(q, K1=0.0, K2=0.0):
    """Return sorted quasi-energies near 0 for Phi = 2*pi/q."""
    M = mag_bloch_weyl_2d(1, q, K1, K2)
    ang = np.angle(np.linalg.eigvals(M))
    near0 = np.sort(ang[np.abs(ang) < 1.1])
    return near0


def onsager_weyl_area(E):
    """Exact k-space area enclosed by arccos(cos(kx/2)*cos(ky/2)) <= E in cube-side units."""
    # In half-angle variables a = kx/2, b = ky/2, area in (a,b) is A_ab, and A_k = 4 * A_ab.
    # For cos(a)*cos(b) = cos(E), b(a) = arccos(cos(E)/cos(a)) for a in [0, E].
    # By 4-fold symmetry: A_ab = 4 * int_0^E arccos(cos(E)/cos(a)) da.
    # So A_k = 16 * int_0^E arccos(cos(E)/cos(a)) da.
    val, _ = quad(lambda a: np.arccos(np.clip(np.cos(E) / np.cos(a), -1.0, 1.0)), 0.0, E, limit=200)
    return 16.0 * val


def onsager_weyl_level(Phi, n):
    """Solve A_k(E) = 2*pi * B * n = 4*pi * Phi * n (since B = 2*Phi)."""
    target = 4.0 * np.pi * Phi * n
    return float(brentq(lambda E: onsager_weyl_area(E) - target, 1e-10, 1.2))


def analyze_landau():
    qs = [20, 40, 80, 160, 320]
    landau_data = {}
    fit_pts = []  # (q, n, n*B, omega_n)
    print("=== 2-component Weyl Landau Levels at k_z = 0 (Phi = 2*pi/q, B = 2*Phi) ===")
    for q in qs:
        Phi = 2.0 * np.pi / q
        B = 2.0 * Phi
        e_00 = get_weyl_levels(q, 0.0, 0.0)
        e_kr = get_weyl_levels(q, 0.7, 0.3)
        flatness = float(np.max(np.abs(e_00 - e_kr)))
        # Separate n=0 (closest to 0) and positive levels n >= 1
        # Check degeneracy and exact value of n=0:
        idx_zero = int(np.argmin(np.abs(e_00)))
        w0 = float(e_00[idx_zero])
        pos = e_00[e_00 > 1e-6]
        # Note: in 2-comp Weyl at k_z=0, let's see if positive levels are simple or degenerate!
        # Group within 1e-7
        levels = []
        for val in pos:
            if levels and abs(val - levels[-1][-1]) < 1e-6:
                levels[-1].append(float(val))
            else:
                levels.append([float(val)])
        n_show = min(6, len(levels))
        rows = []
        for n in range(1, n_show + 1):
            wn = float(np.mean(levels[n - 1]))
            mult = len(levels[n - 1])
            w_dirac = float(np.sqrt(n * Phi))  # c * sqrt(2*n*B) = 0.5*sqrt(4*n*Phi) = sqrt(n*Phi)
            w_ons = onsager_weyl_level(Phi, n)
            rows.append({
                "n": n, "mult": mult, "omega_n": wn,
                "continuum": w_dirac, "onsager": w_ons,
                "rel_err_continuum": (wn - w_dirac) / w_dirac,
                "rel_err_onsager": (wn - w_ons) / w_ons,
            })
            if q >= 40 and n <= 5:
                fit_pts.append((q, n, n * B, wn))
        landau_data[q] = {
            "Phi": Phi, "B": B, "flatness_max_diff": flatness,
            "w0": w0, "near0_sample": [round(float(x), 10) for x in e_00[:8]],
            "levels": rows,
        }
        print(f"\nq={q:3d} (Phi={Phi:.6f}, B={B:.6f}): flatness={flatness:.2e}, w0={w0:.3e}")
        for r in rows:
            print(f"  n={r['n']} (x{r['mult']}): w={r['omega_n']:.8f} | "
                  f"sqrt(n*Phi)={r['continuum']:.8f} (rel {r['rel_err_continuum']:+.3e}) | "
                  f"Onsager={r['onsager']:.8f} (rel {r['rel_err_onsager']:+.3e})")

    # Log-log linear regression: log(w_n) = alpha * log(n * B) + beta
    fit_x = np.array([np.log(pt[2]) for pt in fit_pts])
    fit_y = np.array([np.log(pt[3]) for pt in fit_pts])
    slope, intercept = np.polyfit(fit_x, fit_y, 1)
    prefactor = float(np.exp(intercept))
    expected_prefactor = 1.0 / np.sqrt(2.0)  # since w_n = sqrt(n*B/2)
    mask_asym = np.array([pt[0] in (160, 320) and pt[1] <= 3 for pt in fit_pts])
    slope_asym, intercept_asym = np.polyfit(fit_x[mask_asym], fit_y[mask_asym], 1)
    pref_asym = float(np.exp(intercept_asym))
    print(f"\nLog-log fit (q=40..320, n=1..5): slope = {slope:.6f} (pred 0.5), prefactor = {prefactor:.6f} (pred 1/sqrt(2) = {expected_prefactor:.6f})")
    print(f"Log-log fit (q=160,320, n=1..3): slope = {slope_asym:.6f}, prefactor = {pref_asym:.6f}")

    # Check 4-component Dirac walk at q=160, m=0.20
    m_test = 0.20
    M_d = mag_bloch_dirac4_2d(1, 160, 0.0, 0.0, m_angle=m_test)
    ang_d = np.sort(np.angle(np.linalg.eigvals(M_d)))
    pos_d = ang_d[(ang_d > 0) & (ang_d < 0.7)]
    dirac_levels = []
    for val in pos_d:
        if dirac_levels and abs(val - dirac_levels[-1][-1]) < 1e-6:
            dirac_levels[-1].append(float(val))
        else:
            dirac_levels.append([float(val)])
    Phi160 = 2.0 * np.pi / 160
    print(f"\nDirac4 Landau levels at q=160, m={m_test}:")
    dirac_rows = []
    for n, grp in enumerate(dirac_levels[:6]):
        wn_d = float(np.mean(grp))
        # Exact mapping from Weyl levels w_n^Weyl: arccos(cos(m)*cos(w_n^Weyl))
        w_weyl_ref = 0.0 if n == 0 else landau_data[160]["levels"][n - 1]["omega_n"]
        w_exact_map = float(np.arccos(np.cos(m_test) * np.cos(w_weyl_ref)))
        w_cont = float(np.sqrt(m_test**2 + n * Phi160))
        dirac_rows.append({"n": n, "mult": len(grp), "omega_D": wn_d, "exact_map": w_exact_map, "cont_sqrt": w_cont})
        print(f"  n={n} (x{len(grp)}): w_D={wn_d:.8f} | arccos(cos m cos w_W)={w_exact_map:.8f} (diff {abs(wn_d - w_exact_map):.2e}) | sqrt(m^2+n*Phi)={w_cont:.8f}")

    # Cross-check V*_2D at q=120 (matches run1791/c2_landau.py Qp=240!)
    M_v = mag_bloch_Vstar_2d(1, 120, 0.0, 0.0)
    ang_v = np.sort(np.angle(np.linalg.eigvals(M_v)))
    pos_v = ang_v[(ang_v > 1e-6) & (ang_v < 0.5)]
    v_levels = []
    for val in pos_v:
        if v_levels and abs(val - v_levels[-1][-1]) < 1e-5:
            v_levels[-1].append(float(val))
        else:
            v_levels.append([float(val)])
    print(f"\nV*_2D at q=120 (Phi = 2*pi/120, beta = pi/120 = 2*pi/240, matching run1791 Qp=240):")
    v_rows = [(round(float(np.mean(g)), 7), len(g)) for g in v_levels[:10]]
    print("  levels (val, mult):", v_rows)

    return {
        "weyl_landau": landau_data,
        "fit_all": {"slope": float(slope), "prefactor": prefactor, "expected_prefactor": expected_prefactor},
        "fit_asym": {"slope": float(slope_asym), "prefactor": pref_asym},
        "dirac4_q160": dirac_rows,
        "Vstar_q120_sample": v_rows,
    }


def generate_clean_butterfly():
    """Exact branch-cut-free Hofstadter butterfly intervals for 2D Weyl walk, q <= 20 and q = 24."""
    butterfly = []
    for q in list(range(1, 21)) + [24]:
        for p in range(0, q + 1):
            if p == 0 and q > 1:
                continue
            if p > 0 and gcd(p, q) != 1:
                continue
            if q == 1:
                butterfly.append({
                    "p": p, "q": q, "phi_over_2pi": float(p / q),
                    "n_sheets": 2, "n_gapped_bands": 1, "intervals": [[0.0, round(2*np.pi, 5)]]
                })
                continue
            nk = 36 if q <= 6 else (28 if q <= 12 else 20)
            k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
            k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
            eigs = np.array([
                np.angle(np.linalg.eigvals(mag_bloch_weyl_2d(p, q, K1, K2))) % (2 * np.pi)
                for K1 in k1s for K2 in k2s
            ])
            all_ang = np.sort(eigs.ravel())
            diffs = np.append(np.diff(all_ang), (all_ang[0] + 2 * np.pi) - all_ang[-1])
            imax = int(np.argmax(diffs))
            cut = (all_ang[imax] + 0.5 * diffs[imax]) % (2 * np.pi)
            shifted = np.sort(((eigs - cut) % (2 * np.pi)) + cut, axis=1)
            mins = shifted.min(axis=0)
            maxs = shifted.max(axis=0)
            # Merge sheets whose gap <= 1e-4 (odd q Dirac touchings at +-pi/2)
            ivs = [[float(mins[0]), float(maxs[0])]]
            for j in range(1, 2 * q):
                if mins[j] - ivs[-1][1] <= 1e-3:
                    ivs[-1][1] = max(ivs[-1][1], float(maxs[j]))
                else:
                    ivs.append([float(mins[j]), float(maxs[j])])
            if len(ivs) > 1 and (ivs[0][0] + 2 * np.pi) - ivs[-1][1] <= 1e-3:
                ivs[0][0] = ivs[-1][0] - 2 * np.pi
                ivs.pop()
            butterfly.append({
                "p": p, "q": q, "phi_over_2pi": float(p / q),
                "n_sheets": 2 * q,
                "n_gapped_bands": len(ivs),
                "intervals": [[round(a, 5), round(b, 5)] for a, b in ivs],
            })
    return butterfly


def main():
    landau_res = analyze_landau()
    butterfly = generate_clean_butterfly()
    # Verify butterfly band counts against the theorem: 2q for q even, 2q-2 for odd q >= 3
    mismatches = []
    for entry in butterfly:
        q = entry["q"]
        if q == 1:
            continue
        expected = 2 * q if q % 2 == 0 else 2 * q - 2
        if entry["n_gapped_bands"] != expected:
            mismatches.append((entry["p"], q, entry["n_gapped_bands"], expected))
    print(f"\nButterfly check across {len(butterfly)} rational fluxes (q <= 20, 24): mismatches vs 2q / (2q-2) = {mismatches}")
    with open("<local-path>", "w") as f:
        json.dump({"landau": landau_res, "butterfly": butterfly, "mismatches": mismatches}, f, indent=2)


if __name__ == "__main__":
    main()
