import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_bcc(L: int):
    half = L // 2
    idx = np.arange(L, dtype=np.float64)
    ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
    X0, Y0, Z0 = ii - half, jj - half, kk - half
    X1, Y1, Z1 = X0 + 0.5, Y0 + 0.5, Z0 + 0.5
    X = np.stack([X0, X1], axis=0)
    Y = np.stack([Y0, Y1], axis=0)
    Z = np.stack([Z0, Z1], axis=0)
    R = np.sqrt(X * X + Y * Y + Z * Z)
    return X, Y, Z, R


def mean_neighbors(F: np.ndarray) -> np.ndarray:
    m0 = np.zeros_like(F[1])
    m1 = np.zeros_like(F[0])
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                m0 += np.roll(np.roll(np.roll(F[1], bx, axis=0), by, axis=1), bz, axis=2)
                m1 += np.roll(np.roll(np.roll(F[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
    out = np.empty_like(F)
    out[0] = 0.125 * m0
    out[1] = 0.125 * m1
    return out


def boundary_shell(mask: np.ndarray) -> np.ndarray:
    nbr_full = np.ones_like(mask)
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                n1 = np.roll(np.roll(np.roll(mask[1], bx, axis=0), by, axis=1), bz, axis=2)
                n0 = np.roll(np.roll(np.roll(mask[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
                nbr_full[0] &= n1
                nbr_full[1] &= n0
    return mask & (~nbr_full)


def count_boundary_faces(mask: np.ndarray) -> int:
    faces = 0
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                nbr1 = np.roll(np.roll(np.roll(mask[1], bx, axis=0), by, axis=1), bz, axis=2)
                faces += int(np.sum(mask[0] & (~nbr1)))
    return faces


def binary_entropy_arr(omega: np.ndarray) -> np.ndarray:
    w = np.clip(omega, 0.0, 1.0)
    a = 1.0 - w
    out = np.zeros_like(w)
    mw = w > 1e-15
    ma = a > 1e-15
    out[mw] -= w[mw] * np.log(w[mw])
    out[ma] -= a[ma] * np.log(a[ma])
    return out


def solve_merger_books(L=32, B=30, R_src=3.5, M_each=3.8, seps=(12.0, 8.0, 5.0, 3.0, 0.0), n_iter=360):
    X, Y, Z, R = build_bcc(L)
    R_bound = L / 2.0 - 1.5
    outer_mask = R >= R_bound
    r_fit_mask = (R >= 10.5) & (R <= 13.5)
    near_full_thresh = 1.0 - 2.0 / B

    rows = []
    for mode in ("pass_on", "clip", "refuse"):
        for d in seps:
            z1, z2 = -0.5 * d, 0.5 * d
            r1 = np.sqrt(X * X + Y * Y + (Z - z1) ** 2)
            r2 = np.sqrt(X * X + Y * Y + (Z - z2) ** 2)
            u_bc = 0.5 * M_each * ((1.0 / np.maximum(r1, 0.5)) + (1.0 / np.maximum(r2, 0.5)))

            s1 = (r1 <= R_src).astype(np.float64)
            s2 = (r2 <= R_src).astype(np.float64)
            s1 *= (2.0 * M_each / np.sum(s1)) * (math.pi / 4.0)
            s2 *= (2.0 * M_each / np.sum(s2)) * (math.pi / 4.0)
            src = s1 + s2

            u = np.minimum(1.0, u_bc.copy())
            over = np.zeros_like(u)
            for _ in range(n_iter):
                if mode == "pass_on":
                    u_tot = mean_neighbors(u + over) + src
                    over = np.maximum(0.0, u_tot - 1.0)
                    u = np.minimum(u_tot, 1.0)
                elif mode == "clip":
                    u = np.minimum(mean_neighbors(u) + src, 1.0)
                else:
                    m_nbr = mean_neighbors(u)
                    u_cand = m_nbr + src
                    u_new = np.where(u >= 0.999999, 1.0, np.minimum(1.0, u_cand))
                    u = 0.5 * u + 0.5 * u_new
                u[outer_mask] = u_bc[outer_mask]

            M_far = float(2.0 * M_each * np.mean(u[r_fit_mask]) / np.mean(u_bc[r_fit_mask]))
            core_mask = u >= near_full_thresh
            shell_mask = boundary_shell(core_mask)
            n_full = int(np.sum(core_mask))
            n_shell = int(np.sum(shell_mask))
            n_links = count_boundary_faces(core_mask)

            omega = 0.5 * (1.0 + np.clip(u, 0.0, 1.0))
            H = binary_entropy_arr(omega)
            exact_full = u >= 0.999999
            S_int_exact = float(np.sum(H[exact_full]))
            S_shell = float(np.sum(H[shell_mask]))
            S_zone = float(np.sum(H[(u >= 0.5) & (u < 0.999999)]))

            rows.append({
                "mode": mode, "sep": float(d), "M_far": M_far,
                "dM_frac": (M_far - 2.0 * M_each) / (2.0 * M_each),
                "n_full": n_full, "n_shell": n_shell, "links_cross": n_links,
                "core_bits": int(n_full * B),
                "S_exact_full": S_int_exact,
                "S_shell": S_shell,
                "S_zone": S_zone,
            })
    return rows


def main():
    rows = solve_merger_books()
    lines = [
        "J7 TheBooksAgain (Merger 4 books: M_far, n_shell, B*n_full, and shell entanglement S_ent)",
        "=" * 96,
        "  mode      sep    M_far   dM/M     n_full  n_shell   links    B*n_full   S(om=1)   S_shell    S_zone(0.5<=u<1)",
    ]
    for r in rows:
        lines.append(
            f"  {r['mode']:7s}  {r['sep']:4.1f}   {r['M_far']:6.3f}  {r['dM_frac']:+6.3f}    "
            f"{r['n_full']:5d}   {r['n_shell']:6d}   {r['links_cross']:5d}     {r['core_bits']:6d}    "
            f"{r['S_exact_full']:6.3f}    {r['S_shell']:7.3f}     {r['S_zone']:9.3f}"
        )

    lines.extend([
        "",
        "Continuum 4-book comparison for equal-mass merger (M1=M2=M):",
        "  Case A (0% loss, M_f = 2 M):",
        "    Area / Surface places (S ~ M^2): ratio = 2.000^2 / 2 = 2.0000 (+100% -> grows)",
        "    Shell entanglement S_ent ~ M^2:  ratio = 2.0000 (+100% -> tracks area book, zero un-writing!)",
        "    Interior bits B*n_full ~ M^3:    ratio = 2.000^3 / 2 = 4.0000 (+300% -> grows)",
        "    Linear active mass M_marks ~ M:  ratio = 1.0000 (0% change; static pass_on matches)",
        "  Case B (4.6% GW loss f_rad = 0.046, M_f = 1.908 M, from memory):",
        f"    Area / Surface places:           ratio = {(1.908**2)/2:.4f} (+82.0% -> grows)",
        f"    Shell entanglement (J6+S6):      ratio = {(1.908**2)/2:.4f} (+82.0% -> grows)",
        f"    Interior bits (product H=0):     ratio = {(1.908**3)/2:.4f} (+247.3% -> grows)",
        "    Linear active mass (marks fed):  ratio = 0.9540 (-4.6% -> ONLY book that shrinks; requires un-writing/radiating)",
    ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
