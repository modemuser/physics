#!/usr/bin/env python3
"""C3 ReviewStoreyCharges: independent verification of spine/storey-charges.md against CRY-1048, CRY-1054, run 1850."""
import collections
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp

ROOT_DIR = Path("<local-path>")
sys.path.insert(0, str(ROOT_DIR / "sims/batch9"))
import lib_batch9 as ln9
sys.path.insert(0, str(ROOT_DIR / "sims/batch7"))
import lib_hinge as lh

OUT_DIR = Path(__file__).resolve().parent

R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = np.array(ln9.C8, dtype=np.int64)
W = ln9.W_MAT.astype(np.int64)
IDX = dict(ln9.ROOT_INDEX)


def mat_inv_exact(M):
    return sp.Matrix(M.tolist()).inv()


def main():
    C_sp = sp.Matrix(C8.tolist())
    # Fundamental coweights c_n inside E_n (n = 1..8) in simple-root coordinates
    coweights = []
    norms = []
    ratios = []
    for n in range(1, 9):
        Cn = C_sp[:n, :n]
        det_prev = 1 if n == 1 else int(C_sp[: n - 1, : n - 1].det())
        det_n = int(Cn.det())
        ratio = sp.Rational(det_prev, det_n)
        # c_n in E_n satisfies Cn * v = e_n (last unit vector in E_n)
        rhs = sp.Matrix([1 if i == n - 1 else 0 for i in range(n)])
        vn = Cn.LUsolve(rhs)
        v8 = list(vn) + [sp.Rational(0)] * (8 - n)
        coweights.append(v8)
        v_vec = sp.Matrix(v8)
        nrm = (v_vec.T * C_sp * v_vec)[0, 0]
        norms.append(nrm)
        ratios.append(ratio)
        assert nrm == ratio

    Cmat = sp.Matrix(coweights)  # 8 x 8 rows = c_1..c_8
    gram_c = Cmat * C_sp * Cmat.T
    # Check orthogonality
    for i in range(8):
        for j in range(8):
            if i != j:
                assert gram_c[i, j] == 0

    c8_eq_theta = (list(coweights[7]) == list(ln9.THETA8))
    assert c8_eq_theta

    # Check periods of c_n under W
    W_sp = sp.Matrix(W.tolist())
    periods = []
    for i in range(8):
        v = sp.Matrix(coweights[i])
        cur = W_sp * v
        p = 1
        while cur != v:
            cur = W_sp * cur
            p += 1
        periods.append(p)

    # Check b = sum x_n c_n with x = (2, 3, 3, -5/2, -2, -3/2, -1, -1/2)
    b_vec = sp.Matrix([3, 6, 8, 15, 10, 6, 3, 1])
    x_coeffs = [sp.Rational(v) for v in [2, 3, 3, sp.Rational(-5, 2), -2, sp.Rational(-3, 2), -1, sp.Rational(-1, 2)]]
    b_check = sum((x_coeffs[i] * sp.Matrix(coweights[i]) for i in range(8)), sp.zeros(8, 1))
    b_check_sign = 1 if b_check == b_vec else (-1 if b_check == -b_vec else 0)
    assert b_check_sign != 0, f"b_check={list(b_check)} vs b_vec={list(b_vec)}"

    # Check gain g(r) = <W r, theta> = <W r, c_8> histogram
    th = np.array(ln9.THETA8, dtype=np.int64)
    g_hist = collections.Counter(int((W @ r) @ C8 @ th) for r in R)
    assert dict(sorted(g_hist.items())) == {-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}

    # Check copy values of c_6, c_7, c_8 on copies +1..+4 (and -1..-4)
    copy_vals = {6: collections.defaultdict(set), 7: collections.defaultdict(set), 8: collections.defaultdict(set)}
    # Check c_4 pairing vs root-coord r_4 and Y_old = -(5/6) c_4 vs -(5/6) r_4 + r_5
    # From lib_hinge, what is Y_old? Let's compute Y_old via E8 Cartan/hypercharge on copy 1..4 & all 240 roots
    # Recall SU(5) simple roots alpha_1..alpha_4: Y = (-1/3, -1/3, -1/3, 1/2, 1/2) in A4 weights, which is -(5/6)*w_4(A4) in A4!
    # Inside E8: root r has Dynkin labels <r, alpha_i> = (C8 @ r)_i.
    # Let's check exact pairing <c_n, r> vs simple-root coordinate r_n on all 240 roots and inside E_n!
    cn_vs_rn_diff_240 = {}
    for n in range(1, 9):
        cn_sp = sp.Matrix(coweights[n - 1])
        mismatches = 0
        mismatches_in_En = 0
        for r in R:
            pairing = (cn_sp.T * C_sp * sp.Matrix(r.tolist()))[0, 0]
            if pairing != int(r[n - 1]):
                mismatches += 1
            if all(r[m] == 0 for m in range(n, 8)):
                if pairing != int(r[n - 1]):
                    mismatches_in_En += 1
        cn_vs_rn_diff_240[f"c_{n}"] = {"mismatch_on_240": mismatches, "mismatch_inside_En": mismatches_in_En}

    # Check Y_old = (-5/6) <c_4, r> vs (-5/6) r_4 + r_5 on all 240 roots & on matter 128!
    c4_sp = sp.Matrix(coweights[3])
    y_coweight_eq_yold_240 = 0
    y_coord_eq_yold_240 = 0
    y_coweight_eq_yold_matter = 0
    y_coord_eq_yold_matter = 0
    y_diff_240 = 0
    y_diff_matter = 0
    # Compute Y_old directly from RB labels in lib_batch9 (Wait: RB['labels'] has exact Y!)
    RB_labs = ln9.RB["labels"]
    for i, r in enumerate(R):
        cp = lh.copy_of(ln9.ROOTS[i]) or 0
        if cp != 0:
            for k in (6, 7, 8):
                val = (sp.Matrix(coweights[k - 1]).T * C_sp * sp.Matrix(r.tolist()))[0, 0]
                copy_vals[k][cp].add(str(val))
        # Compare formulas against RB['labels'][i]['Y']
        # First check RB has Y key or compute from nodes 1..4 of SO(10)xU(1)
        y_cw = sp.Rational(-5, 6) * (c4_sp.T * C_sp * sp.Matrix(r.tolist()))[0, 0]
        # Wait: what is -(5/6) r_4 + r_5 vs -(5/6) <c_4, r> + <c_5, r>? Wait: <c_4, r> = r_4 - (6/5) r_5!
        # Let's check:
        y_rc = sp.Rational(-5, 6) * int(r[3]) + int(r[4])  # -(5/6) r_4 + r_5 (note r[3]=r_4, r[4]=r_5)
        y_rb = sp.Rational(str(RB_labs[i]["Y"]))
        if y_cw == y_rb:
            y_coweight_eq_yold_240 += 1
        if y_rc == y_rb:
            y_coord_eq_yold_240 += 1
        if y_cw == y_rc:
            y_diff_240 += 1
        if abs(cp) in (1, 2, 3, 4):
            if y_cw == y_rb:
                y_coweight_eq_yold_matter += 1
            if y_rc == y_rb:
                y_coord_eq_yold_matter += 1
            if y_cw == y_rc:
                y_diff_matter += 1

    # B-L check: on E5 roots vs E8, can B-L be a linear combo of c_1..c_8? Check on matter!
    # Standard GUT: (B-L)/2 = -(1/5)(4Y + ...) Wait: Q_X = 5(B-L) - 4Y = -4 <c_5, r> on matter!
    # Actually let's check B-L in A5 = D5: on D5 (E5), B-L = -(4/5)<c_5,r> + (4/5)Y = -(4/5)<c_5,r> - (2/3)<c_4,r> (not a single storey!)
    # Check E9 delta pairs to 0 with all 9 affine simple roots, and E10..E16 coweight norms (k-2)/(k-1) & -k/(k-1)
    def cartan_Ek(m):
        # Nodes 1..m (m >= 9): E8 edges (1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8) + chain 8-9-10-...-m
        M = sp.zeros(m, m)
        for i in range(m):
            M[i, i] = 2
        edges = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7)] + [(i, i + 1) for i in range(7, m - 1)]
        for a, b in edges:
            M[a, b] = -1
            M[b, a] = -1
        return M

    e_high_norms = {}
    for m in range(10, 17):
        Cm = cartan_Ek(m)
        # coweight of node m (index m-1) has norm (Cm^-1)[m-1, m-1] = det(Cm[:m-1,:m-1])/det(Cm)
        # coweight of node 9 (index 8) has norm (Cm^-1)[8, 8]
        Cinv = Cm.inv()
        e_high_norms[f"E{m}"] = {
            "norm_c9": str(Cinv[8, 8]),
            f"norm_c{m}": str(Cinv[m - 1, m - 1]),
        }

    results = {
        "coweights": [[str(x) for x in row] for row in coweights],
        "norms": [str(x) for x in norms],
        "gram_diagonal": all(gram_c[i, j] == 0 for i in range(8) for j in range(8) if i != j),
        "c8_eq_theta": c8_eq_theta,
        "W_periods": periods,
        "b_in_c_coeffs": [str(x) for x in x_coeffs],
        "b_in_c_sum_equals_sign_b": b_check_sign,
        "b_check_coords": [str(v) for v in b_check],
        "gain_hist": {str(k): v for k, v in sorted(g_hist.items())},
        "copy_values_c6_c7_c8": {str(k): {str(cp): sorted(vs) for cp, vs in sorted(d.items())} for k, d in copy_vals.items()},
        "cn_pairing_vs_rn_coord": cn_vs_rn_diff_240,
        "hypercharge_checks": {
            "y_coweight_eq_RB_on_240": y_coweight_eq_yold_240,
            "y_rootcoord_eq_RB_on_240": y_coord_eq_yold_240,
            "y_coweight_eq_RB_on_matter128": y_coweight_eq_yold_matter,
            "y_rootcoord_eq_RB_on_matter128": y_coord_eq_yold_matter,
            "y_coweight_eq_y_rootcoord_on_240": y_diff_240,
            "y_coweight_eq_y_rootcoord_on_matter128": y_diff_matter,
        },
        "E10_to_E16_coweight_norms": e_high_norms,
    }
    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"Norms <c_n, c_n> (n=1..8): {[str(x) for x in norms]} | diagonal Gram: {results['gram_diagonal']} | c8 == theta: {c8_eq_theta}",
        f"W periods on c_1..c_8: {periods}",
        f"b = sum x_n c_n gives sign {b_check_sign} * b_vec ({list(b_check)}) with x={x_coeffs}",
        f"Gain <W r, theta> hist: {dict(sorted(g_hist.items()))}",
        f"Copy values on +1..+4 & -1..-4 for c6..c8: {results['copy_values_c6_c7_c8']}",
        f"<c_n, r> == r_n mismatches on 240 roots vs inside E_n: {cn_vs_rn_diff_240}",
        f"Hypercharge check: Y = -(5/6)<c_4, r> matches RB['Y'] on {y_coweight_eq_yold_240}/240 ({y_coweight_eq_yold_matter}/128); "
        f"-(5/6)r_4 + r_5 matches RB['Y'] on {y_coord_eq_yold_240}/240 ({y_coord_eq_yold_matter}/128); "
        f"the two formulas agree on {y_diff_240}/240 ({y_diff_matter}/128)",
        f"E10..E16 c9 and c_m norms: {e_high_norms}",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
