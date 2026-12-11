import sys
sys.dont_write_bytecode = True
import json
import math

B = 100
lines = [f"=== U10: TheMarkOnTheChart (B={B}) ==="]
lines.append("k -> k-1 | Delta theta (rad) | Delta phi (chart) | mirror rho_k' -> rho_{k-1}' (M=1)")
rows = []
for k in [50, 25, 10, 5, 3, 2, 1]:
    th_k = math.asin((B - 2*k)/B)
    th_km1 = math.asin((B - 2*(k - 1))/B)
    dth = th_km1 - th_k
    phi_k = 0.5 * math.log((B - k)/k)
    dphi = 0.5 * math.log(((B - k + 1)*k)/((B - k)*(k - 1))) if k > 1 else float('inf')
    rho_kp = 0.5 - k / B
    rho_km1p = 0.5 - (k - 1) / B
    lines.append(f"  {k:2d} -> {k-1:2d} | {dth:.6f}          | {f'{dphi:.6f}' if math.isfinite(dphi) else '+inf    '}          | {rho_kp:.4f} -> {rho_km1p:.4f} (+1/B)")
    rows.append({"k": k, "dth": dth, "dphi": dphi if math.isfinite(dphi) else "inf"})

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheMarkOnTheChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheMarkOnTheChart/results.json", "w") as f:
    json.dump(rows, f, indent=2)
print(out)
