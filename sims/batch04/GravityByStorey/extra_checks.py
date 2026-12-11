#!/usr/bin/env python3
"""
Supplementary high-radius d=7 check (|x| ~ 84, < 0.1% from leading) and
large-n (n = 8..64) 4D infinite-stack scaling check.
"""
import json
import math
import numpy as np
import sympy as sp

from part1_simplex_green import build_simplex_coords, exact_leading_constant, bessel_laplace_G_fast
from part2_glued_substages import G2D_massive_vec
from part3_stack_bridges import make_duffy_grid


def main():
    # 1. d=7 at |x| ~ 84
    d = 7
    vecs = build_simplex_coords(d)
    C_sym, _ = exact_leading_constant(d)
    C7 = float(sp.N(C_sym, 25))
    d7_far = []
    for name, base, k in [("link_a1", [1, 0, 0, 0, 0, 0, 0, 0], 90), ("half_a1111", [1, 1, 1, 1, 0, 0, 0, 0], 60)]:
        a = [k * c for c in base]
        xv = sum((a[j] * vecs[j] for j in range(8)), sp.zeros(7, 1))
        x2 = float((xv.T * xv)[0])
        r = math.sqrt(x2)
        G, gap = bessel_laplace_G_fast(7, a, x2, T0=4.0 * x2 + 600.0)
        lead = C7 / (r**5)
        rel_dev = (G - lead) / lead
        d7_far.append({"dir": name, "k": k, "x_norm": r, "G_num": G, "G_lead": lead, "rel_dev": rel_dev, "gap_T0": gap})
        print(f"d=7 {name} k={k} |x|={r:.3f}: G={G:.12e}, lead={lead:.12e}, rel_dev={rel_dev:+.4e}, gap={gap:.2e}")

    # 2. 4D infinite stack large-n (n = 8..64)
    A, B, ww = make_duffy_grid(48, 48)
    m2_1 = 4.0 * (np.sin(0.5 * A) ** 2 + np.sin(0.5 * B) ** 2)
    m2_3 = 4.0 * (np.sin(0.5 * B) ** 2 + np.sin(0.5 * A) ** 2)
    G1 = G2D_massive_vec(m2_1, 0, 0)
    G3 = G2D_massive_vec(m2_3, 0, 0)

    def F_line_fn(k0, k1):
        Am2 = 2.0 * (np.sin(0.5 * k0) ** 2 + np.sin(0.5 * k1) ** 2)
        A_ = 2.0 + Am2
        phi = 0.5 * (k0 + k1)
        Rs = 2.0 * np.cos(phi)
        R = np.abs(Rs)
        tmr = np.where(Rs >= 0.0, 4.0 * (np.sin(0.5 * phi) ** 2), 2.0 - R)
        return 1.0 / (2.0 * np.sqrt(np.maximum((Am2 + tmr) * (A_ + R), 1e-300)))

    F1 = F_line_fn(A, B)
    F3 = F_line_fn(B, A)
    Nv = 160
    nv, wv = np.polynomial.legendre.leggauss(Nv)
    v = 0.5 * (nv + 1.0)
    kn = np.pi * (v**3)
    dkn = 3.0 * np.pi * (v**2) * 0.5 * wv / np.pi

    stack_4d_far = []
    for n in [8, 16, 24, 32, 48, 64]:
        up = 0.0
        ul = 0.0
        for k, w in zip(kn, dkn):
            mB1 = m2_1 + 4.0 * np.sin(0.5 * k) ** 2
            mB3 = m2_3 + 4.0 * np.sin(0.5 * k) ** 2
            d1 = 1.0 / G1 + np.sqrt(mB1 * (mB1 + 4.0)) - m2_1
            d3 = 1.0 / G3 + np.sqrt(mB3 * (mB3 + 4.0)) - m2_3
            up += w * math.cos(k * n) * (np.sum(ww * 8.0 / d1) + np.sum(ww * 8.0 / d3))
            ul += w * math.cos(k * n) * (np.sum(ww * 8.0 * (F1 / G1) / d1) + np.sum(ww * 8.0 * (F3 / G3) / d3))
        row = {
            "n": n,
            "u_point": up,
            "n4_up_over_ln2": (n**4 * up) / (math.log(n) ** 2),
            "u_line": ul,
            "n3_ul_over_ln": (n**3 * ul) / math.log(n),
            "n3_ul_over_ln2": (n**3 * ul) / (math.log(n) ** 2),
        }
        stack_4d_far.append(row)
        print(f"4D n={n:2d}: u_pt={up:.4e} (n^4*u/ln^2={row['n4_up_over_ln2']:.4f}), u_ln={ul:.4e} (n^3*u/ln={row['n3_ul_over_ln']:.4f}, n^3*u/ln^2={row['n3_ul_over_ln2']:.4f})")

    with open("sims/batch4/GravityByStorey/extra_checks.json", "w") as f:
        json.dump({"d7_far": d7_far, "stack_4d_far": stack_4d_far}, f, indent=2)


if __name__ == "__main__":
    main()
