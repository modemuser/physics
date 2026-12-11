"""E2 GrowthUnderTheTwelveTurn: minimal polynomial of C_12, lambda_12 vs 2^(1/3), walk redshift & stretch."""
import json
import math
import os
import sys
import sympy as sp
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

HERE = os.path.dirname(os.path.abspath(__file__))


def run_e2():
    C12_turn = ln9.C12_TURN  # 12 x 12 integer matrix K * c
    M_sp = sp.Matrix(C12_turn.tolist())
    x = sp.Symbol("x")
    char_poly_expr = sp.expand(M_sp.charpoly(x).as_expr())
    char_poly = sp.factor(char_poly_expr)
    # Squarefree product of irreducible factors over Q (equals minpoly if M is diagonalizable/squarefree factors)
    _, flist = sp.factor_list(char_poly_expr, x)
    sqfree = sp.prod(fac for fac, _ in flist)
    poly_obj = sp.Poly(sqfree, x)
    # Verify sqfree annihilates M_sp:
    ann = sp.zeros(12, 12)
    coeffs = poly_obj.all_coeffs()
    deg = len(coeffs) - 1
    P_k = sp.eye(12)
    for k, c_val in enumerate(reversed(coeffs)):
        ann += int(c_val) * P_k
        if k < deg:
            P_k = M_sp * P_k
    min_poly = sp.factor(sqfree) if ann == sp.zeros(12, 12) else char_poly
    # Exact check of x^3 - 2 dividing char_poly:
    quot, rem = sp.div(sp.Poly(char_poly_expr, x), sp.Poly(x**3 - 2, x))
    rem_eval_at_2cuberoot = float(abs((2.0 ** (1.0 / 3.0)) ** 3 - 2.0))

    # Numerical eigendecomposition of C12_turn
    evals, evecs = np.linalg.eig(C12_turn.astype(float))
    # Sort eigenvalues by |lambda| descending:
    order = np.argsort(-np.abs(evals))
    evals_sorted = evals[order]
    evecs_sorted = evecs[:, order]

    real_gt1_idx = [i for i in range(12) if abs(evals[i].imag) < 1e-10 and evals[i].real > 1.01][0]
    real_lt1_idx = [i for i in range(12) if abs(evals[i].imag) < 1e-10 and 0.0 < evals[i].real < 0.99][0]
    lambda_12 = float(evals[real_gt1_idx].real)
    inv_lambda_12 = float(evals[real_lt1_idx].real)
    assert abs(lambda_12 * inv_lambda_12 - 1.0) < 1e-12

    two_cube_root = 2.0 ** (1.0 / 3.0)
    lam12_cubed = lambda_12 ** 3
    ln_lam12 = math.log(lambda_12)
    doubling_ticks = math.log(2.0) / ln_lam12

    # Check nullity and bilinear form on v_+ and v_- in E12!
    C12_gram = np.array(ln9.C12, dtype=float)
    vp = evecs[:, real_gt1_idx].real
    vp = vp / (np.linalg.norm(vp[:8]) if np.linalg.norm(vp[:8]) > 0 else 1.0)
    # Normalize vp so <vp, vm> = -1 or +1? Check <vp, vp>, <vm, vm>, <vp, vm>:
    vm = evecs[:, real_lt1_idx].real
    vp_norm2 = float(vp @ C12_gram @ vp)
    vm_norm2 = float(vm @ C12_gram @ vm)
    vp_vm = float(vp @ C12_gram @ vm)
    # Unit-circle pairs:
    unit_angles = sorted(
        abs(float(np.angle(ev)))
        for ev in evals
        if ev.imag > 1e-10
    )

    # Link shares of v_+ (same calculation as run 1763, using simple-root -> split link coords):
    # v_+ in split basis (e8, links):
    vp_split = ln9.BASIS_INV12.T @ vp
    # Check timelike link part vs E8 part:
    L_gram = ln9.BASIS_MAT12[8:] @ C12_gram @ ln9.BASIS_MAT12[8:].T
    vp_links = vp_split[8:]
    vp_links_norm2 = float(vp_links @ L_gram @ vp_links)
    vp_e8 = vp_split[:8]
    vp_e8_norm2 = float(vp_e8 @ ln9.C8.astype(float) @ vp_e8)
    link_shares = (np.abs(vp_links) / np.sum(np.abs(vp_links))).tolist()

    # Check C_12|_E8 internal action on 240 E8 roots in Reading A and Reading B:
    C12_e8 = C12_turn[:8, :8]
    # Verify C12_e8 == word8([4,2,3,5,1,6,7,8]) (c_8):
    c8_check = ln9.word8([4, 2, 3, 5, 1, 6, 7, 8])
    c12_e8_is_c8 = bool((C12_e8 == c8_check).all())
    # Order of C12_e8:
    P = np.eye(8, dtype=np.int64)
    c8_order = None
    for k in range(1, 40):
        P = C12_e8 @ P
        if (P == ln9.I8).all():
            c8_order = k
            break

    frame_walk_checks = {}
    for frame in ("A", "B"):
        fr = ln9.get_frame(frame)
        lbls = fr["labels"]
        if frame == "A":
            e0 = [i for i, l in enumerate(lbls) if l["kind"] == "L" and l["Q"] == -1][0]
            e_desc = lambda idx: {"kind": lbls[idx]["kind"], "Q": str(lbls[idx]["Q"]), "Y": str(lbls[idx]["Y"]), "tl": str(lbls[idx]["tl"])}
        else:
            e0 = [i for i, l in enumerate(lbls) if l["name"] == "e" and l["copy"] == 1][0]
            e_desc = lambda idx: {"cls": lbls[idx]["cls"], "name": lbls[idx]["name"], "copy": lbls[idx]["copy"], "Q": str(lbls[idx]["Q"])}
        orbit = []
        cur = e0
        for t in range(6):
            orbit.append({"t": t, **e_desc(cur)})
            nxt_r = tuple(int(x) for x in (C12_e8 @ np.array(ln9.ROOTS[cur], dtype=int)))
            cur = ln9.ROOT_INDEX[nxt_r]
        frame_walk_checks[frame] = {"e_orbit_under_C12_e8_t0_to_5": orbit}

    # Walk / wavepacket test under C_12:
    # Compare (i) equal-time spatial displacement x_rot inside the 10D unit-circle subspace perp to (v+, v-)
    # vs (ii) expanding boost-plane displacement along v_+ for k = 1..5 steps!
    # Pick a representative spatial unit vector inside 10D unit-circle subspace (real part of an eigenvector on unit circle):
    rot_idx = [i for i in range(12) if abs(abs(evals[i]) - 1.0) < 1e-8][0]
    u_rot = evecs[:, rot_idx].real
    u_rot = u_rot / math.sqrt(float(u_rot @ C12_gram @ u_rot))

    # Plane-wave phase exp(i k_0 . x) pushed forward by C_12^t (x' = C_12^t x => k' = (C_12^T)^{-t} k):
    # Track wavevectors aligned with dual of v_+ (k_+ along C12_gram @ vp) vs in 10D rotation plane:
    C12_invT = np.linalg.inv(C12_turn.astype(float)).T
    k_boost_0 = C12_gram @ vm  # dual to v_+ (<k_boost_0, v_+> != 0, <k_boost_0, v_-> = 0!)
    # Cross-time redshift 1 + z(t) = omega(0) / omega(t) for wave along v_+ vs equal-time norm in rotation subspace:
    step_growth = []
    C12_f = C12_turn.astype(float)
    M_pow = np.eye(12, dtype=float)
    MinvT_pow = np.eye(12, dtype=float)
    for t in range(0, 7):
        v_t = M_pow @ vp
        r_t = M_pow @ u_rot
        k_t = MinvT_pow @ k_boost_0
        # 1+1D Dirac walk dispersion cos(omega) = cos(m) cos(k_z) with m = 0.25 at k_z = 0.05 * |k_t| / |k_boost_0|
        scale_t = float(np.linalg.norm(v_t) / np.linalg.norm(vp))
        redshift_1_plus_z = float(np.linalg.norm(k_boost_0) / np.linalg.norm(k_t))
        rot_len = math.sqrt(float(r_t @ C12_gram @ r_t))
        step_growth.append({
            "t": t,
            "v_plus_stretch_factor": round(scale_t, 8),
            "expected_lam12_pow_t": round(lambda_12 ** t, 8),
            "1_plus_z_wavelength_stretch": round(redshift_1_plus_z, 8),
            "10D_rot_subspace_length": round(rot_len, 10),
        })
        M_pow = C12_f @ M_pow
        MinvT_pow = C12_invT @ MinvT_pow

    # Eigenvalues of 4x4 link block D of C_12 on links: tetranacci characteristic polynomial x^4 - x^3 - x^2 - x - 1
    D4 = np.zeros((4, 4), dtype=int)
    for j in range(4):
        D4[:, j] = (ln9.LINKS_INT[j] @ C12_turn.T @ ln9.BASIS_INV12)[8:]
    D4_sp = sp.Matrix(D4.tolist())
    D4_charpoly = sp.factor(D4_sp.charpoly(x).as_expr())

    res = {
        "char_poly_C12": str(char_poly),
        "min_poly_C12": str(min_poly),
        "rem_mod_x3_minus_2": str(rem.as_expr()),
        "lambda_12": round(lambda_12, 12),
        "inv_lambda_12": round(inv_lambda_12, 12),
        "two_to_one_third": round(two_cube_root, 12),
        "lambda_12_cubed": round(lam12_cubed, 12),
        "lambda_12_cubed_minus_2": round(lam12_cubed - 2.0, 12),
        "rel_diff_from_2_pow_1_3_pct": round(100.0 * abs(lambda_12 - two_cube_root) / two_cube_root, 6),
        "ln_lambda_12_hubble_rate_per_turn": round(ln_lam12, 10),
        "ticks_per_doubling": round(doubling_ticks, 8),
        "unit_circle_half_angles_rad": [round(a, 8) for a in unit_angles],
        "v_plus_norm2": round(vp_norm2, 12),
        "v_minus_norm2": round(vm_norm2, 12),
        "v_plus_dot_v_minus": round(vp_vm, 8),
        "v_plus_e8_norm2": round(vp_e8_norm2, 8),
        "v_plus_L_norm2": round(vp_links_norm2, 8),
        "v_plus_link_abs_shares": [round(s, 6) for s in link_shares],
        "C12_e8_eq_c8": c12_e8_is_c8,
        "C12_e8_order": c8_order,
        "D4_link_block_charpoly": str(D4_charpoly),
        "step_growth_and_redshift": step_growth,
        "internal_label_orbits": frame_walk_checks,
        "registry_comparison": {
            "ln_lambda_12": round(ln_lam12, 6),
            "run614_clock_slowed_growth_per_tick": 0.52,
            "BOT118_doubling_ln2": round(math.log(2.0), 6),
            "CRY781_run1763_reported_lambda_E12": 1.26123,
        },
    }
    return res


if __name__ == "__main__":
    res = run_e2()
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    txt = json.dumps(res, indent=2)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print("E2 done.")
    print("  char_poly_C12:", res["char_poly_C12"])
    print("  rem mod (x^3-2):", res["rem_mod_x3_minus_2"])
    print("  lambda_12:", res["lambda_12"], "vs 2^(1/3):", res["two_to_one_third"], "lam^3:", res["lambda_12_cubed"])
    print("  ln(lambda_12):", res["ln_lambda_12_hubble_rate_per_turn"], "doubling_ticks:", res["ticks_per_doubling"])
    print("  v+ dot v-:", res["v_plus_dot_v_minus"], "v+^2:", res["v_plus_norm2"], "v-^2:", res["v_minus_norm2"])
    print("  D4 link block charpoly:", res["D4_link_block_charpoly"])
