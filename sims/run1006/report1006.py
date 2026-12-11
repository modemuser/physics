"""Run 1006 report: results/summary.txt and a table on the screen."""
import json, os, glob, math
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
runs = [json.load(open(p)) for p in glob.glob(os.path.join(here, "results", "*.json"))]
balls = sorted([r for r in runs if r["kind"] == "ball"], key=lambda r: (r["k"], r["geom"]["R"]))
boxes = sorted([r for r in runs if r["kind"] == "box"], key=lambda r: (r["k"], r["geom"]["L"]))
lines = []
for k in sorted({r["k"] for r in balls}):
    prev = None
    for r in [b for b in balls if b["k"] == k]:
        R, M = r["geom"]["R"], r["M"]
        rate = ""
        if prev and r["gap_centre"] > 0 and prev["gap_centre"] > 0:
            rate = f"{-(math.log(r['gap_centre']) - math.log(prev['gap_centre'])) / (R - prev['geom']['R']):.3f}"
        far = max(abs(v) for d in r["dev"] for x, v in zip(d["r_over_rs"], d["rel"]) if x >= 4)
        near = max(abs(v) for d in r["dev"] for x, v in zip(d["r_over_rs"], d["rel"]) if x < 1.2)
        lines.append(f"ball R={R:4d} k={k:<4} n={r['n']:9d} M={M:10.4f} M/2-R={M / 2 - R:8.4f} gap={r['gap_centre']:.3e} rate={rate:>6} "
                     f"skin={r['skin_share']:.4f} nskin={r['n_skin']:8d} kM={r['kappaM']['avg']:.6f} far={far:.1e} near={near:.1e} "
                     f"cg={r['cg_iters']} t={r['t_total']:.0f}s")
        prev = r
for r in boxes:
    L, M = r["geom"]["L"], r["M"]
    lines.append(f"box L={L:4d} k={r['k']:<4} n={r['n']:9d} M={M:10.4f} M/L={M / L:.5f} M/(L+1)={M / (L + 1):.5f} M/(L+2)={M / (L + 2):.5f} gap={r['gap']:.3e} skin={r['skin_share']:.4f}")
open(os.path.join(here, "results", "summary.txt"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
