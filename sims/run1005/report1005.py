"""Run 1005 report."""
import json, os, math
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
G0 = 1.3932039297
def load(tag):
    p = os.path.join(here, f"res_{tag}.json")
    return json.load(open(p)) if os.path.exists(p) else None

print("P1  matter at rest: Q per site, last ticks; proven one site 2/(1+G0) = %.6f, adjacent pair 1/G0 = %.6f" % (2 / (1 + G0), 1 / G0))
for tag in ("rest_even", "rest_odd", "rest_pair", "zigzag_0"):
    r = load(tag)
    if not r: print("  ", tag, "missing"); continue
    QA, QB = r["QA"], r["QB"]
    print(f"  {tag:10s} sheet A, last 4 ticks: " + " ".join(f"{q:.6f}" for q in QA[-4:]) +
          "   sheet B: " + " ".join(f"{q:.6f}" for q in QB[-4:]) + f"   B deviation from uniform {r['B_dev']:.1e}")

def field_table(tag, v, sm=""):
    r = load(tag)
    if not r or ("axisA" + sm) not in r: print("  ", tag, "missing"); return
    c0, cx = r["c0"], r["centre"][0]
    UA = lambda j: 2 - 2 * r["axisA" + sm][48 + j]          # even site c0 + 2 j at tick T, sheet A
    UB = lambda j: 2 - 2 * r["axisB_prev" + sm][48 + j]     # the same site at tick T - 1, sheet B
    SA = lambda j: 2 - 2 * r["sideA" + sm][j]
    SB = lambda j: 2 - 2 * r["sideB_prev" + sm][j]
    g = 1 / math.sqrt(1 - v * v)
    Q = np.array(r["QA"]); Qb = np.array(r["QB"])
    per = 30
    print(f"  {tag}: v = {v:.3f}, 1/sqrt(1-v^2) = {g:.4f}; Q on A over the last {per} ticks: mean {Q[-per:].mean():.5f}, "
          f"swing {(Q[-per:].max() - Q[-per:].min()) / max(Q[-per:].mean(), 1e-30) * 100:.1f}%; on B: mean {Qb[-per:].mean():.5f}; "
          f"B deviation {r['B_dev']:.1e}; A in [{r['A_min']:.3f}, {r['A_max']:.3f}]")
    for name, U, S, tc in (("A", UA, SA, cx), ("B", UB, SB, cx - v)):
        if name == "B" and r["B_dev"] == 0.0:
            print("     sheet B: untouched"); continue
        # best constant shift s of the centre: ahead (D - s) U(+D) = behind (D + s) U(-D), from D = 24, 32, 48
        rows = []
        for j in (8, 12, 16, 24, 32):
            D = 2 * j
            off = c0 - tc                               # the line is centred on c0; the matter is at tc
            a, b = U(j), U(-j)
            rows.append((D, a, b, off))
        s_est = [(a - b) / (a + b) * D for D, a, b, off in rows if 24 <= D <= 48 and (a + b) != 0]
        s = float(np.mean(s_est)) if s_est else 0.0
        print(f"     sheet {name}: fitted shift of the centre {s:+.3f} sites (nominal centre minus line centre {-(rows[0][3]):+.3f})")
        for D, a, b, off in rows:
            sd = S(D // 2)                              # even site (c0, D, 0)
            ah, be = (D - s) * a, (D + s) * b
            print(f"        D={D:3d}  r U ahead {ah:8.5f}  behind {be:8.5f}  side {D * sd:8.5f}   ahead/behind {ah / be if be else float('nan'):7.4f}   side/mean {D * sd / ((ah + be) / 2) if (ah + be) else float('nan'):7.4f}")

print("\nP2  smooth blob on all sites")
field_table("blob_13", 1 / 3); field_table("blob_35", 0.6)
print("\nP3  point matter in motion")
field_table("jump_13", 1 / 3); field_table("zigzag_13", 1 / 3); field_table("zigzag_35", 0.6)
print("\nfor scale: zigzag at rest")
field_table("zigzag_0", 0.0)

print("\nThe same, with the field smoothed over 3 sites (Gaussian) before reading")
for tag, v in (("blob_13", 1 / 3), ("jump_13", 1 / 3), ("zigzag_13", 1 / 3), ("zigzag_35", 0.6), ("zigzag_0", 0.0)):
    field_table(tag, v, "_s")
