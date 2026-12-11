#!/usr/bin/env python3
"""
Batch 23 — S1: HistoryOnTheStack
1. Exact E9 stack history: 240 roots started at level 0 shifted daily by f = pairD(Tvec, alpha)
   (106 climb f > 0, 106 fall f < 0, 28 stay f = 0; CRY-080).
   Compute share above level 0 and mean |level| across days d = 0..100: NO logistic law!
2. Exact E10 multiplicative history: all 240 roots lifted as (alpha, 0, 0) under T10^t:
   all 240/240 have c_+(alpha) != 0 (120 positive, 120 negative by +-alpha symmetry),
   so positive-root share -> 1/2 exponentially as |c_+| rho^t (NO logistic saturation!).
"""
import json
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "OneRootThroughNine"))
from check import cartan_mat, gen_240_e8_roots

OUT_DIR = Path(__file__).resolve().parent


def main():
    C8 = cartan_mat(8)
    C10 = cartan_mat(10)
    T10 = np.array([
        [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
        [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        [-1, -1, 0, 1, 1, 0, 0, 0, 0, 0],
        [-1, -1, 0, 1, 0, 1, 0, 0, 0, 0],
        [-1, -1, 0, 1, 0, 0, 1, 0, 0, 0],
        [-1, -1, 0, 1, 0, 0, 0, 1, 0, 0],
        [-1, -1, 0, 1, 0, 0, 0, 0, 1, 0],
        [-1, -1, 0, 1, 0, 0, 0, 0, 0, 1],
        [-1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ], dtype=object)

    # Tvec = sum_{k=0}^{29} W_8^k? In DayClosedForm, exact integer vector f = pair(alpha, Tvec)
    # Wait: let's compute the exact E9 level shift f(alpha) directly from T9 = coxeter_T(9):
    # (T9^30 * (alpha, 0))[8] gives -f(alpha) directly! Let's check exact counts (106, 106, 28)!
    def cox9():
        C9 = cartan_mat(9)
        T = np.eye(9, dtype=int)
        for k in range(9):
            S = np.eye(9, dtype=int)
            S[k, :] -= C9[k, :]
            T = S @ T
        return T

    T9 = cox9()
    T9_30 = np.linalg.matrix_power(T9, 30)
    roots = gen_240_e8_roots()
    fs = np.array([int((T9_30 @ np.concatenate([r, [0]]))[8]) for r in roots], dtype=int)
    n_pos = int(np.sum(fs > 0))
    n_neg = int(np.sum(fs < 0))
    n_zero = int(np.sum(fs == 0))
    assert (n_pos, n_neg, n_zero) == (106, 106, 28), (n_pos, n_neg, n_zero)

    lines = ["=== S1: HistoryOnTheStack ==="]
    lines.append(f"E8 root shift counts (T9^30 frame coord): climb={n_pos}, fall={n_neg}, stay={n_zero} (total 240)")
    e9_rows = []
    for d in [0, 1, 2, 5, 10, 50, 100]:
        levels = fs * d
        share_gt0 = float(np.mean(levels > 0))
        share_ge0 = float(np.mean(levels >= 0))
        mean_abs = float(np.mean(np.abs(levels)))
        e9_rows.append({"d": d, "share_gt0": share_gt0, "share_ge0": share_ge0, "mean_abs_level": mean_abs})
        lines.append(f"  E9 d={d:3d}: share(>0)={share_gt0:.6f}, share(>=0)={share_ge0:.6f}, mean|n|={mean_abs:.4f}")

    # Multiplicative E10 growth under T10^t on (alpha, 0, 0), checking coordinate 9 (the 10th node)
    T10_f = T10.astype(float)
    evals, evecs = np.linalg.eig(T10_f)
    idx_p = int(np.argmax(np.real(evals)))
    rho = float(np.real(evals[idx_p]))
    u_p = np.real(evecs[:, idx_p])
    idx_m = int(np.argmin(np.abs(evals - 1.0 / rho)))
    u_m = np.real(evecs[:, idx_m])
    l_p = C10 @ u_m
    l_p = l_p / float(l_p @ u_p)
    c_plus = np.array([float(l_p @ np.concatenate([r, [0, 0]])) for r in roots])

    e10_rows = []
    v_mat = np.array([np.concatenate([r, [0, 0]]) for r in roots], dtype=float)
    M_t = np.eye(10, dtype=float)
    for t in range(41):
        if t in (0, 1, 5, 10, 20, 30, 40):
            vals_9 = (M_t @ v_mat.T)[9, :]
            sh_pos = float(np.mean(vals_9 > 0))
            mean_abs9 = float(np.mean(np.abs(vals_9)))
            e10_rows.append({"t": t, "share_coord9_pos": sh_pos, "mean_abs_coord9": mean_abs9, "rho_pow_t": rho ** t})
            lines.append(
                f"  E10 t={t:2d}: share(v_9 > 0)={sh_pos:.4f}, mean|v_9|={mean_abs9:10.3f}, "
                f"mean|v_9|/rho^t={mean_abs9 / (rho ** t):.4f}"
            )
        M_t = T10_f @ M_t

    out = {
        "counts": {"climb": n_pos, "fall": n_neg, "stay": n_zero},
        "e9_history": e9_rows,
        "e10_history": e10_rows,
        "c_plus_pos_count": int(np.sum(c_plus > 0)),
        "c_plus_neg_count": int(np.sum(c_plus < 0)),
        "rho_E10": rho,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
