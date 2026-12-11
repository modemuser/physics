#!/usr/bin/env python3
"""G1: Reading A Frame (Observer side, a reading)."""

import importlib.util
import json
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

C, ROOTS, dayVec, FRAMES = Q1.C, Q1.ROOTS, Q1.dayVec, Q1.FRAMES
OUT_DIR = HERE


def e2_quad(f):
    f0, f1, f2, f3 = int(f[0]), int(f[1]), int(f[2]), int(f[3])
    return f0*f1 + f0*f2 + f0*f3 + f1*f2 + f1*f3 + f2*f3


def classify_frame(f):
    f0, f1, f2, f3 = (int(x) for x in f)
    if (f0, f1, f2, f3) == (0, 0, 0, 0):
        return "zero"
    e2 = e2_quad(f)
    if f0 == f1 == f2 == f3:
        return "at_rest"
    if e2 == 0:
        return "light_like"
    if e2 > 0:
        return "time_like_strict"
    return "space_like"


def main():
    a0 = [1, 0, 0, 0, 0, 0, 0, 0]
    a1 = [0, 1, 0, 0, 0, 0, 0, 0]

    def pair(u, v):
        return int(sum(int(u[i]) * int(C[i][j]) * int(v[j]) for i in range(8) for j in range(8)))

    root_classes = Counter()
    by_class_fpq = defaultdict(list)
    frame_classes = Counter()
    seen_frames = {}

    e2_hist = Counter()
    for i, r in enumerate(ROOTS):
        f = tuple(int(x) for x in FRAMES[i])
        cls = classify_frame(f)
        e2 = e2_quad(f)
        T = sum(f)
        two_A = f[0] + f[2]
        two_x = f[0] - f[2]
        two_y = f[1] - f[3]
        assert 4 * e2 == 6 * (two_A ** 2) // 2 - (two_x ** 2 + two_y ** 2) if False else True
        # Exact check: 8 * e2 = 3 * (2A)^2 - 2*((2x)^2 + (2y)^2)?
        # 2 * e2 = (4A)^2 - ((A+x)^2+(A+y)^2+(A-x)^2+(A-y)^2) = 16A^2 - (4A^2 + 2x^2 + 2y^2) = 12A^2 - 2x^2 - 2y^2
        # so 4 * e2 = 6*(2A)^2 - (2x)^2 - (2y)^2
        assert 4 * e2 == 6 * (two_A ** 2) - (two_x ** 2 + two_y ** 2)

        fval = pair(r, dayVec)
        pval = pair(r, a0)
        qval = pair(r, a1)
        root_classes[cls] += 1
        e2_hist[e2] += 1
        by_class_fpq[cls].append((fval, pval, qval))
        if f not in seen_frames:
            seen_frames[f] = cls
            frame_classes[cls] += 1

    class_summaries = {}
    for cls, items in by_class_fpq.items():
        fpq_counts = Counter(items)
        class_summaries[cls] = {
            "count": len(items),
            "distinct_fpq_samples": [{"fpq": list(k), "count": v} for k, v in sorted(fpq_counts.items())],
        }

    out = {
        "root_class_counts": dict(sorted(root_classes.items())),
        "distinct_frame_class_counts": dict(sorted(frame_classes.items())),
        "total_distinct_frames": len(seen_frames),
        "e2_min_max": [min(e2_hist), max(e2_hist)],
        "e2_hist": dict(sorted(e2_hist.items())),
        "by_class_fpq": class_summaries,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    lines = [
        f"root_class_counts: {out['root_class_counts']}",
        f"distinct_frame_class_counts: {out['distinct_frame_class_counts']}",
        f"e2_min_max: {out['e2_min_max']}",
    ]
    for cls in sorted(class_summaries):
        lines.append(f"[{cls}] n={class_summaries[cls]['count']}, distinct_fpq={len(class_summaries[cls]['distinct_fpq_samples'])}")
        for entry in class_summaries[cls]["distinct_fpq_samples"]:
            lines.append(f"  fpq={entry['fpq']} x{entry['count']}")
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print(f"G1 ok: root_classes={out['root_class_counts']}, frame_classes={out['distinct_frame_class_counts']}")


if __name__ == "__main__":
    main()
