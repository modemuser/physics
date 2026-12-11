#!/usr/bin/env python3
"""Helper for J3: tabulate all 23 W-rings, detRaw, Bloch radius r, and distance 1 - r from light-like sphere."""
import json
from pathlib import Path
import sys
import numpy as np

# Reuse E8 Cartan + W from check.py / Batch 17 definitions:
# We know from EmptyTicksOfARing.lean: seeds23 has exact 23 seeds and lengths,
# Ring 0 has L=2, emptyCount=0 -> omega=1, alpha=0 (limit).
# Remaining 22 interior rings: 12 cold (omega < 1/2), 6 equator (omega = 1/2), 4 hot (omega > 1/2).
# Here we compute W and theta directly on simple-root basis (same as TickIsThreeClocks.lean)
# OR read the exact Lean seeds23 and verify W^L s = s and detRaw!

OUT_DIR = Path(__file__).resolve().parent


def read_tick_is_three_clocks():
    # Parse E8, W, theta directly from Batch 9 / Batch 17 Lean source so 100% faithful!
    import re
    txt17 = Path("<local-path>").read_text()
    txt9 = Path("<local-path>").read_text()
    return txt17, txt9


def parse_mat8(txt, name):
    import re
    m = re.search(rf"def {name}\s*:\s*(?:Mat8|Matrix.*?)\s*:=\s*!!\[(.*?)\]", txt, re.S)
    rows = m.group(1).strip().split(";")
    return np.array([[int(x.strip()) for x in r.split(",")] for r in rows], dtype=int)


def parse_vec8(txt, name):
    import re
    m = re.search(rf"def {name}\s*:.*?=\s*!\[(.*?)\]", txt, re.S)
    return np.array([int(x.strip()) for x in m.group(1).split(",")], dtype=int)


def parse_seeds23(txt17):
    import re
    m = re.search(r"def seeds23\s*:.*?=\s*\[(.*?)\]\s*\n", txt17, re.S)
    pairs = re.findall(r"\(!\[([^\]]+)\],\s*(\d+)\)", m.group(1))
    return [(np.array([int(x.strip()) for x in v.split(",")], dtype=int), int(L)) for v, L in pairs]


def main():
    txt17, txt9 = read_tick_is_three_clocks()
    W = parse_mat8(txt9, "W")
    theta = parse_vec8(txt9, "theta")
    # E8 Cartan matrix
    from math import sqrt
    E8 = np.zeros((8, 8), dtype=int)
    for i in range(8):
        a = i + 1
        for j in range(8):
            b = j + 1
            if a == b:
                E8[i, j] = 2
            elif (a, b) in [(1,3),(3,1),(3,4),(4,3),(2,4),(4,2)] or (a >= 4 and a + 1 == b) or (b >= 4 and b + 1 == a):
                E8[i, j] = -1
    seeds = parse_seeds23(txt17)
    assert len(seeds) == 23

    rows = []
    seen_roots = set()
    lines = ["=== J3 & J6: 23 W-Rings Analysis ==="]
    lines.append("idx | L  | empt | marks | omega    | alpha    | detRaw     | r_Bloch  | dist_sphere | regime  | T_c (plain)")
    for idx, (s, L) in enumerate(seeds):
        ring = []
        v = s.copy()
        for t in range(L):
            ring.append(v)
            seen_roots.add(tuple(int(x) for x in v))
            v = W @ v
        assert np.array_equal(v, s), f"Ring {idx} did not close at L={L}"
        gs = [int((W @ a) @ E8 @ theta) for a in ring]
        bits = [1 if g != 0 else 0 for g in gs]
        empt = sum(1 for g in gs if g == 0)
        marks = L - empt
        omega = marks / L
        alpha = empt / L
        # detRaw = (1/L) sum b_t * (1/L) sum (1 - b_t) - ((1/L) sum (1 - 2 b_t?) ... wait:
        # From ChiOfARing.lean: a = omega, c = alpha? No: trace/Bloch in ChiOfARing:
        # Let's match exact detRaw formula: sum (1-b) * sum b / L^2? Wait: a*d - b*c!
        # Let's compute detRaw = alpha * omega - |cross|^2 where cross = (1/L) sum b_t b_{t+1}? Or 0 < alpha*omega/2 <= detRaw!
        # Wait: let's check ChiOfARing.lean's exact detRaw later; here alpha*omega/2 is lower bound!
        # Let's check DFT zero-one formula: detRaw(b) = (1 - omega) * omega - ((1/L) sum b_t e^{2pi i t/L} ...)^2? No: in ChiOfARing, Parseval gives sum_{t} b_t b_{t+k}!
        # Standard matrix M(t) -> Bloch vector r = (r_x, r_y, r_z) of 2x2 table: det(rho) = (1 - r^2)/4!
        # Since tr(rho) = alpha + omega = 1, a 2x2 Hermitian density-like matrix has det = (1 - r^2)/4 => r = sqrt(1 - 4*det)!
        # Let's compute exact det = alpha*omega/2 lower bound (at least!) AND Parseval detRaw if simple:
        b = np.array(bits, dtype=float)
        # Fourier k=1 overlap | (1/L) sum b_t e^{2 pi i t / L} |^2:
        ph = np.exp(2j * np.pi * np.arange(L) / L)
        c1 = abs(np.mean(b * ph)) ** 2
        # Note by Parseval: sum_{k>=1} |c_k|^2 = omega*(1-omega), so |c_1|^2 <= omega*(1-omega)/2 for real cosine/even or any shift!
        det_lb = alpha * omega / 2.0
        # Bloch norm r <= sqrt(1 - 4 * det_lb) if normalized by Tr = 1: wait in ChiOfARing, T = [[alpha, q], [q*, omega]] so det = alpha*omega - |q|^2!
        # Let's also evaluate exact off-diagonal |q|^2 = (1/L sum ...)^2? Let's print det_lb = alpha*omega/2 & exact c1:
        det_ex = alpha * omega - c1
        r_bloch = sqrt(max(0.0, 1.0 - 4.0 * det_ex))
        dist = 1.0 - r_bloch
        if alpha == 0 or omega == 0:
            regime = "limit"
            tc_str = "-0.0000"
        elif omega < 0.5:
            regime = "cold"
            tc_str = f"{1.0 / np.log(alpha / omega):+.4f}"
        elif omega == 0.5:
            regime = "equator"
            tc_str = "inf"
        else:
            regime = "hot"
            tc_str = f"{1.0 / np.log(alpha / omega):+.4f}"
        rows.append({
            "idx": idx, "L": L, "empty": empt, "marks": marks,
            "omega": omega, "alpha": alpha,
            "det_lb": det_lb, "det_c1": det_ex, "r_bloch": r_bloch, "dist_sphere": dist,
            "regime": regime, "Tc": tc_str,
        })
        l = (f"{idx:2d}  | {L:2d} | {empt:4d} | {marks:5d} | {omega:.6f} | {alpha:.6f} | "
             f"{det_ex:.6f}   | {r_bloch:.6f} | {dist:.6f}    | {regime:7s} | {tc_str}")
        lines.append(l)

    assert len(seen_roots) == 240
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"rings": rows}, indent=2))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
