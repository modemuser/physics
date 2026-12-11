"""run2229 analysis: compact tables from out.txt (departure of fires from equal weight, chi2/dof of the hidden law)
by window, by kind, by K. Usage: .venv/bin/python sims/run2229/analysis.py > sims/run2229/analysis.out
"""
import json
import math
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = {}
for line in (HERE / "out.txt").read_text().splitlines():
    k, sep, v = line.partition(": ")
    if sep and not line.startswith("==="):
        try:
            D[k] = json.loads(v)
        except json.JSONDecodeError:
            pass


def row(r):
    return f"{r['events']:>7} ev  chi2/dof {r['chi2/dof']:>7}  fires {r['fires']:>6} / eq {r['fires_eq']:>9.1f}  " \
           f"dep {100 * r['departure']:+7.2f} %  z {r['z']:+7.2f}"


def windows(label, kinds=("same_first", "same_repeat", "cross_first", "cross_repeat", "comoving")):
    d = D.get(label)
    if not d:
        return
    print(f"\n{label}")
    for w, rr in d.items():
        if w == "all_ticks":
            continue
        for k in kinds:
            if k in rr:
                print(f"  {w:>13} {k:<13} {row(rr[k])}")
        if "four_links_pooled_fires" in rr:
            p = rr["four_links_pooled_fires"]
            print(f"  {w:>13} {'4 links':<13} fires {p['fires']} / eq {p['fires_eq']}  dep {100 * p['departure']:+.2f} %  "
                  f"z {p['z']:+.2f}")


print("=== (1) one E8, unbounded")
for arm in ("none", "L", "O"):
    windows(f"1_{arm}")
print("\n=== (2a) one E8 on the quotient torus (regular raster)")
for s in (3, 4, 5, 6, 8, 12):
    for arm in ("L", "O"):
        windows(f"2a_one_E8_torus{s}_arm{arm}")

print("\n=== (2b) disordered plate, by K: pooled over seeds, late windows [900, 3000)")
agg = defaultdict(lambda: defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0, 0.0]))   # ev, fires, eq, var, chi2*dof, dof
for key, d in D.items():
    if not (key.startswith("2b_L") and "_seed" in key) or key.endswith(("_trajectory", "_firings_(link_events)")):
        continue
    L = key.split("_")[1]
    K = key.split("_")[2]
    for w, rr in d.items():
        if w == "all_ticks":
            continue
        for k, r in rr.items():
            if "events" not in r:
                continue
            a = agg[(L, K, w)][k]
            a[0] += r["events"]
            a[1] += r["fires"]
            a[2] += r["fires_eq"]
            p = r["fires_eq"] / r["events"]
            a[3] += r["events"] * p * (1 - p)
            a[4] += r["chi2/dof"] * r["events"]
            a[5] += r["events"]
for (L, K, w) in sorted(agg, key=lambda x: (x[0], int(x[1][1:]), int(x[2][1:].split(",")[0]))):
    for k, a in agg[(L, K, w)].items():
        if a[0] == 0:
            continue
        dep = (a[1] - a[2]) / a[2] if a[2] else float("nan")
        z = (a[1] - a[2]) / math.sqrt(a[3]) if a[3] else float("nan")
        print(f"  {L:>4} {K:>4} {w:>13} {k:<13} {a[0]:>8} ev  chi2/dof(ev-wtd) {a[4] / a[5]:7.3f}  "
              f"dep {100 * dep:+7.2f} %  z {z:+7.2f}")
for K in (4, 16):
    windows(f"2b_phases_L8_K{K}")

print("\n=== (2c) the hop plate")
for L, Ks in ((24, (1, 4, 16, 64)), (48, (4, 16, 64))):
    for K in Ks:
        windows(f"2c_hop_plate_L{L}_K{K}", kinds=("same_first", "same_repeat", "cross_first", "cross_repeat"))

print("\n=== (4) the (0,0) fibre and the single-chronon marginal at the last tick")
for key, d in D.items():
    if key.endswith("_trajectory"):
        last = d[-1]
        a = last.get("(0,0)_link0_(A2,A4,shareA2)") or last.get("(0,0)_(A2,A4,shareA2)")
        m = last.get("marginal_link0_(chi2/dof,TV)") or last.get("marginal_(chi2/dof,TV)")
        print(f"  {key[:-11]:<40} t {last['t']:>5}  fires {last['fires_so_far']:>7}  (0,0) A2,A4,share {a}  "
              f"visited both {last['chronons_that_visited_both_A2_and_A4']:>5}  marginal chi2/dof,TV {m}")

# ---------------------------------------------------------------- added after parts two and three
for f in ("out_b.txt", "out_c.txt"):
    p = HERE / f
    if p.exists():
        for line in p.read_text().splitlines():
            k, sep, v = line.partition(": ")
            if sep and v.startswith("{"):
                try:
                    D[k] = json.loads(v)
                except json.JSONDecodeError:
                    pass
print("\n=== pooled readings (four links, every exactly-two meeting) by window: departure % (z)")
for key, d in D.items():
    if not isinstance(d, dict) or "all_ticks" not in d or key.startswith("2c") or key.startswith("C2"):
        continue
    cells = []
    for w, rr in d.items():
        if w != "all_ticks" and "four_links_pooled_fires" in rr:
            p = rr["four_links_pooled_fires"]
            cells.append(f"{w} {100 * p['departure']:+.2f} ({p['z']:+.1f})")
    ev = d["all_ticks"].get("every_meeting")
    print(f"  {key:<45} " + "  ".join(cells))
    if ev:
        print(f"  {'':<45} every meeting, rendering 0, whole run: {ev['events']} ev, dep {100 * ev['departure']:+.2f} % "
              f"(z {ev['z']:+.1f}), chi2/dof {ev['chi2/dof']}")
print("\n=== hop plate, every meeting pooled, whole run")
for key, d in D.items():
    if isinstance(d, dict) and "all_ticks" in d and (key.startswith("2c") or key.startswith("C2")):
        ev = d["all_ticks"]["every_meeting"]
        print(f"  {key:<45} {ev['events']} ev, dep {100 * ev['departure']:+.2f} % (z {ev['z']:+.1f}), chi2/dof {ev['chi2/dof']}")
