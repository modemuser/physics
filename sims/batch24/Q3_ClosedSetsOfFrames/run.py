#!/usr/bin/env python3
"""Q3: Closed Sets of Frames (Machine side, E8 only)."""

import importlib.util
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

RL = [tuple(int(x) for x in r) for r in Q1.ROOTS]
FRAMES_MAP = {tuple(int(x) for x in Q1.ROOTS[i]): tuple(int(x) for x in Q1.FRAMES[i]) for i in range(len(RL))}
OUT_DIR = HERE


def main():
    frames = FRAMES_MAP
    rl_set = set(RL)

    triangles = set()
    for i, a in enumerate(RL):
        for j in range(i + 1, len(RL)):
            b = RL[j]
            c = tuple(-a[k] - b[k] for k in range(8))
            if c in rl_set and a != c and b != c:
                tri = tuple(sorted((a, b, c)))
                triangles.add(tri)

    assert len(triangles) == 2240, f"Expected 2240 triangles, got {len(triangles)}"

    all_zero_sum = True
    zero_vertex_counts = Counter()
    distinct_frame_counts = Counter()
    all_zero_frames = 0
    for a, b, c in triangles:
        fa, fb, fc = frames[a], frames[b], frames[c]
        s = tuple(fa[k] + fb[k] + fc[k] for k in range(4))
        if s != (0, 0, 0, 0):
            all_zero_sum = False
        nz = sum(1 for f in (fa, fb, fc) if f == (0, 0, 0, 0))
        zero_vertex_counts[nz] += 1
        distinct_frame_counts[len({fa, fb, fc})] += 1
        if fa == fb == fc == (0, 0, 0, 0):
            all_zero_frames += 1

    # Also check opposite pairs
    opp_sum_zero = all(
        tuple(frames[r][k] + frames[tuple(-x for x in r)][k] for k in range(4)) == (0, 0, 0, 0)
        for r in RL
    )

    out = {
        "triangles_count": len(triangles),
        "ordered_closed_triples": len(triangles) * 6,
        "all_triangles_frame_sum_zero": all_zero_sum,
        "all_opposite_pairs_sum_zero": opp_sum_zero,
        "zero_frame_vertices_per_triangle": dict(sorted(zero_vertex_counts.items())),
        "distinct_frames_per_triangle": dict(sorted(distinct_frame_counts.items())),
        "all_three_frames_zero_triangles": all_zero_frames,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    lines = [f"{k}: {v}" for k, v in out.items()]
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print(f"Q3 ok: triangles={len(triangles)}, sum_zero={all_zero_sum}, zero_vert={out['zero_frame_vertices_per_triangle']}")


if __name__ == "__main__":
    main()
