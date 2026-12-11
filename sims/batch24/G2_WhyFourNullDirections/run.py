#!/usr/bin/env python3
"""G2: Why Four Null Directions (Observer side, a reading)."""

import importlib.util
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

spec_f9 = importlib.util.spec_from_file_location("F9_mod", HERE.parent / "F9_TurnsAboutAChi" / "run.py")
F9 = importlib.util.module_from_spec(spec_f9)
spec_f9.loader.exec_module(F9)

spec_f6 = importlib.util.spec_from_file_location("F6_mod", HERE.parent / "F6_QuaternionTurnsOfE8" / "run.py")
F6 = importlib.util.module_from_spec(spec_f6)
spec_f6.loader.exec_module(F6)

C = Q1.C
dayVec = [int(x) for x in Q1.dayVec]
OUT_DIR = HERE


def dot_e8_frac(u, v):
    s = Fraction(0)
    for i in range(8):
        for j in range(8):
            if C[i][j]:
                s += u[i] * int(C[i][j]) * v[j]
    return s


def analyze_four(name, b_vecs):
    vecs = [[Fraction(int(x)) for x in b] for b in b_vecs]
    mean = [sum(vecs[k][i] for k in range(4)) / 4 for i in range(8)]
    d = [[vecs[k][i] - mean[i] for i in range(8)] for k in range(4)]

    G_b = [[int(dot_e8_frac(vecs[i], vecs[j])) for j in range(4)] for i in range(4)]
    G_d = [[dot_e8_frac(d[i], d[j]) for j in range(4)] for i in range(4)]
    mean_norm_sq = dot_e8_frac(mean, mean)

    diag_vals = {G_d[i][i] for i in range(4)}
    off_vals = {G_d[i][j] for i in range(4) for j in range(4) if i != j}
    is_s4_symmetric = (len(diag_vals) == 1 and len(off_vals) == 1)

    # Check if G_b - c J equals s * (I - J) for any (c, s), or G_d + c J equals s * (I - J)
    # Any c*J shift changes G_ij by +c identically; so for I - J (off-diag -s, diag 0),
    # we need all diag equal AND all off-diag equal AND diag - off_diag = s > 0, with shift c = -diag(G)
    # giving (G - diag*J) = (diag - off_diag)*(I - J)? Wait:
    # (G_ij + c) = s*(delta_ij - 1): for i=j: diag + c = 0 => c = -diag; for i!=j: off + c = -s => s = diag - off.
    # For (I - J) proportionality of G_d + c J: works iff all diag equal and all off equal!
    # Also check rank of G_d:
    import sympy as sp
    rk_d = int(sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in G_d]).rank())
    rk_b = int(sp.Matrix(G_b).rank())

    return {
        "name": name,
        "G_b": G_b,
        "rank_b": rk_b,
        "mean_norm_sq": str(mean_norm_sq),
        "G_d": [[str(x) for x in row] for row in G_d],
        "rank_d": rk_d,
        "diag_values": sorted(str(x) for x in diag_vals),
        "off_diag_values": sorted(str(x) for x in off_vals),
        "all_off_diag_equal": (len(off_vals) == 1),
        "can_shift_by_cJ_to_I_minus_J": is_s4_symmetric,
    }


def main():
    import numpy as np
    # L2 Latch fixed vectors: [dayVec, s0(dayVec), s0(s1(dayVec)), s1(dayVec)]
    def s_refl(idx, v):
        r = [0]*8
        r[idx] = 1
        p = int(sum(int(v[i]) * int(C[i][j]) * r[j] for i in range(8) for j in range(8)))
        res = list(v)
        res[idx] -= p
        return res

    latch_b = [dayVec, s_refl(0, dayVec), s_refl(0, s_refl(1, dayVec)), s_refl(1, dayVec)]

    # F9 fixed vectors: Batch14 W7_8^3 acting on dayVec (g^k @ dayVec)
    W7_8 = F9.refl_col(F9.THETA7) @ F9.S0[6] @ F9.S0[5] @ F9.S0[0] @ F9.S0[4] @ F9.S0[2] @ F9.S0[1] @ F9.S0[3]
    g_f9 = np.linalg.matrix_power(W7_8, 3)
    b0 = np.array(dayVec, dtype=np.int64)
    f9_b = [(np.linalg.matrix_power(g_f9, k) @ b0).tolist() for k in range(4)]

    # F6 quaternion I, J, K from saved results.json
    f6_res = json.loads((HERE.parent / "F6_QuaternionTurnsOfE8" / "results.json").read_text())
    I_m = np.array(f6_res["I"], dtype=np.int64)
    J_m = np.array(f6_res["J"], dtype=np.int64)
    K_m = np.array(f6_res["K"], dtype=np.int64)
    f6_b = [dayVec, (I_m @ b0).tolist(), (J_m @ b0).tolist(), (K_m @ b0).tolist()]

    results = [
        analyze_four("L2_Latch", latch_b),
        analyze_four("F9_W7_8_cube", f9_b),
        analyze_four("F6_Quaternion_example", f6_b),
    ]

    out = {
        "note": "Observer side (a reading): Gram of b_k - mean(b) vs E12 FourNullLinks (I - J, sig (3,1), det -3).",
        "results": results,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    lines = []
    for r in results:
        lines.append(f"[{r['name']}] rank_b={r['rank_b']}, rank_d={r['rank_d']}, mean_sq={r['mean_norm_sq']}, s4_shift={r['can_shift_by_cJ_to_I_minus_J']}")
        lines.append(f"  G_b = {r['G_b']}")
        lines.append(f"  G_d = {r['G_d']}")
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print("G2 ok")


if __name__ == "__main__":
    main()
