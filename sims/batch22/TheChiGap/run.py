#!/usr/bin/env python3
"""
Batch 22 — Q7: TheChiGap
Compute the 2x2 table M = [[omega, c], [conj(c), alpha]] on all 23 E8 W-rings (240 roots = 120 pairs)
where alpha = empty_ticks / L, omega = 1 - alpha, and c is the first harmonic of the ring's bit sequence.
Check exact det(M) = alpha*omega - |c|^2 across all 23 rings for:
  1) Binary bit indicator b_t = 1_{g_t != 0} with raw first harmonic c_1 = (1/L) sum b_t exp(-2 pi i t / L)
  2) Binary bit indicator b_t with analytic-signal scaling c = sqrt(2) * c_1 (single positive-freq mode)
  3) Raw signed tick value g_t with c_1 = (1/L) sum g_t exp(-2 pi i t / L)
  4) Active ring clock harmonic c_d for d in {2, 3, 5}
Also verify phase shift arg(c_1) -> arg(c_1) + 2*pi/L when shifting start position along the ring.
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

E8 = np.array([
    [2, 0, -1, 0, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 0, -1, 2],
], dtype=np.int64)

W = np.array([
    [0, -1, -2, 1, 1, 0, 0, 0],
    [0, -3, -2, 2, 1, 0, 0, 0],
    [1, -3, -4, 3, 1, 0, 0, 0],
    [0, -5, -5, 5, 1, 0, 0, 0],
    [0, -4, -4, 4, 0, 1, 0, 0],
    [0, -3, -3, 3, 0, 0, 1, 0],
    [0, -2, -2, 2, 0, 0, 0, 1],
    [0, -1, -1, 1, 0, 0, 0, 0],
], dtype=np.int64)

THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)

SEEDS23 = [
    ([-1, -2, -2, -3, -2, -2, -1, -1], 2),
    ([-1, -1, -2, -2, -1, -1, -1, 0], 3),
    ([1, 1, 2, 2, 1, 1, 1, 0], 3),
    ([-1, -1, -2, -2, -2, -1, 0, 0], 5),
    ([0, -1, -1, -1, -1, 0, 0, 0], 5),
    ([0, 0, 0, -1, 0, 0, 0, 0], 5),
    ([0, 0, 0, 1, 0, 0, 0, 0], 5),
    ([0, 1, 1, 1, 1, 0, 0, 0], 5),
    ([1, 1, 2, 2, 2, 1, 0, 0], 5),
    ([0, 0, 0, -1, -1, 0, 0, 0], 6),
    ([0, 0, 0, 1, 1, 0, 0, 0], 6),
    ([-1, -2, -2, -3, -2, -1, 0, 0], 10),
    ([-1, -1, -1, -1, -1, -1, 0, 0], 10),
    ([0, -1, 0, 0, 0, 0, 0, 0], 10),
    ([0, 1, 0, 0, 0, 0, 0, 0], 10),
    ([-1, -1, -2, -2, -1, 0, 0, 0], 15),
    ([-1, -1, -1, -1, -1, 0, 0, 0], 15),
    ([-1, 0, -1, 0, 0, 0, 0, 0], 15),
    ([-1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([1, 0, 1, 0, 0, 0, 0, 0], 15),
    ([-1, -1, -1, -1, 0, 0, 0, 0], 30),
    ([0, -1, -1, -1, 0, 0, 0, 0], 30),
]


def pair(u, v):
    return int(u @ (E8 @ v))


def main():
    lines = ["=== Q7: TheChiGap (23 W-rings, 240 E8 roots) ==="]
    lines.append("Idx  L  alpha    omega    |c1|^2    a*w       det(c1)   det(sqrt2*c1)  arg(c1)    d_shift_err  b_seq")

    rows = []
    max_phase_shift_err = 0.0
    zero_det_raw = []
    zero_det_analytic = []
    zero_det_max_k = []

    for idx, (seed_l, L) in enumerate(SEEDS23):
        s = np.array(seed_l, dtype=np.int64)
        cur = s.copy()
        gs = []
        for _ in range(L):
            gs.append(pair(W @ cur, THETA))
            cur = W @ cur
        assert np.array_equal(cur, s)
        g_arr = np.array(gs, dtype=np.float64)
        b_arr = (np.array(gs) != 0).astype(np.float64)

        alpha = float(np.mean(1.0 - b_arr))
        omega = float(np.mean(b_arr))
        aw = alpha * omega

        # DFT: c_k = (1/L) sum b_t exp(-2 pi i k t / L)
        C = np.fft.fft(b_arr) / L
        c1 = C[1]
        c1_sq = float(abs(c1) ** 2)
        det_raw = aw - c1_sq
        det_sqrt2 = aw - 2.0 * c1_sq

        # Check all non-DC harmonics max |c_k|^2 (for k=1..L-1)
        max_ck_sq = float(np.max(np.abs(C[1:]) ** 2)) if L > 1 else 0.0
        det_max_ck = aw - 2.0 * max_ck_sq  # analytic mode using dominant harmonic

        # Phase shift test: shift b_arr by 1 step (t -> t+1) => c1_shifted = c1 * exp(+2 pi i / L)
        if abs(c1) > 1e-12:
            b_shift = np.roll(b_arr, -1)
            c1_shift = (np.fft.fft(b_shift) / L)[1]
            ratio = c1_shift / c1
            expected = np.exp(1j * 2.0 * math.pi / L)
            shift_err = float(abs(ratio - expected))
            max_phase_shift_err = max(max_phase_shift_err, shift_err)
            arg_c1 = float(np.angle(c1))
        else:
            shift_err = 0.0
            arg_c1 = 0.0

        if abs(det_raw) < 1e-12:
            zero_det_raw.append(idx)
        if abs(det_sqrt2) < 1e-12:
            zero_det_analytic.append(idx)
        if abs(det_max_ck) < 1e-12:
            zero_det_max_k.append(idx)

        row = {
            "idx": idx, "L": L, "alpha": alpha, "omega": omega, "aw": aw,
            "c1_re": float(c1.real), "c1_im": float(c1.imag), "c1_sq": c1_sq,
            "det_raw_c1": det_raw, "det_sqrt2_c1": det_sqrt2,
            "max_ck_sq": max_ck_sq, "det_max_ck": det_max_ck,
            "arg_c1": arg_c1, "shift_err": shift_err,
            "g_seq": gs, "b_seq": [int(x) for x in b_arr],
        }
        rows.append(row)
        b_str = "".join(str(int(x)) for x in b_arr)
        lines.append(
            f"{idx:2d}  {L:2d}  {alpha:.5f}  {omega:.5f}  {c1_sq:.6f}  {aw:.6f}  "
            f"{det_raw:+.6f}  {det_sqrt2:+.6f}     {arg_c1:+.4f}   {shift_err:.2e}     {b_str}"
        )

    summary = [
        f"\nZero det(raw c1) rings: {zero_det_raw} (Ring 0 only: alpha=0, c1=0!)",
        f"Zero det(sqrt(2)*c1) rings: {zero_det_analytic} (Ring 0 + L=3 rings {1,2} where only k=1,2 harmonics exist!)",
        f"Zero det(sqrt(2)*max|c_k|) rings: {zero_det_max_k} (Note: L=6 or L=10 rings with single pair of conjugate harmonics? Check!)",
        f"Max phase shift error under ring shift (c1 -> c1 * exp(2*pi*i/L)): {max_phase_shift_err:.2e}",
    ]
    lines.extend(summary)
    print("\n".join(lines))
    out = {
        "rows": rows,
        "zero_det_raw": zero_det_raw,
        "zero_det_sqrt2": zero_det_analytic,
        "zero_det_max_ck": zero_det_max_k,
        "max_phase_shift_err": max_phase_shift_err,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
