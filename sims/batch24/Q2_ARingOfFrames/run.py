#!/usr/bin/env python3
"""Q2: All 23 W-rings of latch frames (Machine side, E8 only)."""
import importlib.util
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

ROOTS, NR, W_PERM, FRAMES = Q1.ROOTS, Q1.NR, Q1.W_PERM, Q1.FRAMES


def main():
    seen = set()
    rings = []
    for i in range(NR):
        if i in seen:
            continue
        ring = []
        cur = i
        while cur not in seen:
            seen.add(cur)
            ring.append(cur)
            cur = W_PERM[cur]
        rings.append(ring)

    table = []
    for r_id, ring in enumerate(sorted(rings, key=lambda rg: (len(rg), int(FRAMES[rg[0], 0])))):
        seq = FRAMES[ring]
        f0 = int(seq[0, 0])
        uniq = len({tuple(row.tolist()) for row in seq})
        is_const = (uniq == 1)
        rsum = seq.sum(axis=0).tolist()
        table.append({
            "ring_id": r_id,
            "length": len(ring),
            "f_val": f0,
            "distinct_frames": uniq,
            "is_constant": is_const,
            "ring_sum": rsum,
            "frames_sample": seq[:min(6, len(ring))].tolist(),
        })

    const_rings = [r for r in table if r["is_constant"]]
    zero_sum_rings = [r for r in table if r["ring_sum"] == [0, 0, 0, 0]]
    res = {
        "total_rings": len(table),
        "constant_frame_rings_count": len(const_rings),
        "turning_frame_rings_count": len(table) - len(const_rings),
        "zero_sum_rings_count": len(zero_sum_rings),
        "rings": table,
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        f.write(f"total_rings: {res['total_rings']}, constant: {res['constant_frame_rings_count']}, turning: {res['turning_frame_rings_count']}, zero_sum: {res['zero_sum_rings_count']}\n")
        for r in table:
            f.write(
                f"  ring {r['ring_id']:2d}: L={r['length']:2d}, f={r['f_val']:+d}, "
                f"uniq={r['distinct_frames']:2d}, const={r['is_constant']}, sum={r['ring_sum']}\n"
            )
    print("Q2 ok: constant =", res["constant_frame_rings_count"], "turning =", res["turning_frame_rings_count"], "zero_sum =", res["zero_sum_rings_count"])


if __name__ == "__main__":
    main()
