import sys
sys.dont_write_bytecode = True
import json
import math

def t_of_phi(M, phi):
    e4 = math.exp(-4.0 * phi)
    return 8.0 * M * phi + 2.0 * M * math.log(1.0 - e4) - 2.0 * M / (1.0 - e4)

B = 100
M = 10.0
lam = 1.0  # steady feed rate per far tick

lines = [f"=== U3: WholeCountsOnTheChart (B={B}, M={M}, feed lambda={lam}) ==="]
lines.append("k (empty), alpha_k, theta_k, pi/2 - theta_k, phi_k, N_k, t_k/M, Delta_mark_ticks=(B-k)/(lam*k), Delta_theta_to_prev:")

rows = []
total_mark_time = 0.0
prev_th = math.pi / 2
for k in range(1, B // 2):
    alpha_k = k / B
    u_k = (B - 2 * k) / B
    th_k = math.asin(u_k)
    comp = math.pi / 2 - th_k
    phi_k = 0.5 * math.log((B - k) / k)
    N_k = k / (B - k)
    tk_M = t_of_phi(1.0, phi_k)
    dt_mark = (B - k) / (lam * k)
    total_mark_time += dt_mark
    dth = prev_th - th_k
    prev_th = th_k
    rows.append((k, alpha_k, th_k, comp, phi_k, N_k, tk_M, dt_mark, dth))
    if k in (1, 2, 3, 4, 5, 10, 20, 30, 45, 49):
        lines.append(f"  k={k:2d}: th={th_k:.5f} (gap={comp:.5f}, dth={dth:.5f}), phi={phi_k:.5f}, N={N_k:.5f}, t/M={tk_M:7.3f}, dt_mark={dt_mark:6.2f}")

exact_sum = sum((B - k) / (lam * k) for k in range(1, B // 2 + 1))
approx_sum = (B / lam) * (math.log(B / 2) + 0.5772156649 - 0.5)
lines.append(f"\nLast step k=1 -> k=0: on sphere dtheta = {2*math.asin(1/math.sqrt(B)):.6f} rad (approx 2/sqrt(B) = {2/math.sqrt(B):.6f});")
lines.append(f"  on chart phi_1 = {0.5*math.log(B-1):.5f} -> phi_0 = +inf; mean ticks for last mark dt_1 = {(B-1)/lam:.2f} ticks (FINITE).")
lines.append(f"Total mean ticks from k=B/2 to k=0: exact={exact_sum:.3f}, (B/lam)(ln(B/2)+gamma-1/2)={approx_sum:.3f}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/WholeCountsOnTheChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/WholeCountsOnTheChart/results.json", "w") as f:
    json.dump({"B": B, "total_mark_time": exact_sum, "rows": rows[:10]}, f, indent=2)
print(out)
