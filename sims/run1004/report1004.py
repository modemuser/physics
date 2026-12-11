"""Run 1004 report: the four variants side by side, with run 982 as the check on V0."""
import json, os, math
here = os.path.dirname(os.path.abspath(__file__))
def load(p):
    return json.load(open(p)) if os.path.exists(p) else None
for v in ("0.0", "0.1", "0.3", "0.6"):
    ref = load(os.path.join(here, "..", "run982", f"res_v{v}.json"))
    g = 1 / math.sqrt(1 - float(v) ** 2)
    print(f"\nv = {v}   1/sqrt(1 - v^2) = {g:.4f}")
    print("  variant   Q final    tau min   tau max   d    d*U ahead   behind     side    side/behind   Q/pi")
    for var in ("V0", "V3", "V1", "V2"):
        r = load(os.path.join(here, f"res_{var}_v{v}.json"))
        if r is None:
            print(f"  {var}: missing"); continue
        for row in r["rows"]:
            if row["d"] not in (8, 24, 40):
                continue
            print(f"  {var}      {r['Q_final']:9.6f} {r['tau_min']:9.4f} {r['tau_max']:9.4f}  {row['d']:3d}  {row['ahead']:10.5f} {row['behind']:10.5f} {row['side']:10.5f}"
                  f"   {row['side'] / row['behind']:8.4f}   {r['Q_final'] / math.pi:8.5f}")
        if var == "V0" and ref:
            dev = max(abs(a[key] - b[key]) for a, b in zip(r["rows"], ref["rows"]) for key in ("ahead", "behind", "side"))
            print(f"  V0 against run 982: largest difference in d*U {dev:.1e}; Q {abs(r['Q_final'] - ref['Q_final']):.1e}")

print("\nV3 with distances measured from where the matter is half a tick later (xf + v/2); V0 from xf")
print("   v     d   V3 ahead    V3 behind    V0 ahead    V0 behind")
for v in ("0.1", "0.3", "0.6"):
    r3 = load(os.path.join(here, f"res_V3_v{v}.json")); r0 = load(os.path.join(here, f"res_V0_v{v}.json"))
    s = float(v) / 2
    for d in (8, 16, 24, 32):
        U3 = lambda j: 2 - 2 * r3["axis_line"][48 + j]
        U0 = lambda j: 2 - 2 * r0["axis_line"][48 + j]
        print(f"  {v}  {d:3d}  {(d - s) * U3(d):9.5f}   {(d + s) * U3(-d):9.5f}   {d * U0(d):9.5f}   {d * U0(-d):9.5f}")
print("\ntau on the axis behind the matter, 4 to 20 cells (1 = far value)")
for v in ("0.3",):
    for var in ("V0", "V3", "V1", "V2"):
        r = load(os.path.join(here, f"res_{var}_v{v}.json"))
        print(f"  v={v} {var}: " + " ".join(f"{r['axis_line'][48 - j]:.3f}" for j in (4, 8, 12, 16, 20)))
