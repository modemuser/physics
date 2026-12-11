import sys
sys.dont_write_bytecode = True
import json
import math

u_ph = 2.0 - math.sqrt(3.0)
th_ph = math.asin(u_ph)
phi_ph = math.atanh(u_ph)
N_ph = (1 - u_ph)/(1 + u_ph)

u_isco = 5.0 - 2.0 * math.sqrt(6.0)
th_isco = math.asin(u_isco)
phi_isco = math.atanh(u_isco)
N_isco = (1 - u_isco)/(1 + u_isco)

# Check ray slopes d phi / d varphi_az for M = 1, b = 10 (escaping) and b = 3.0 (captured, < sqrt(27)=5.19615)
def dphi_daz(M, b, phi):
    u = math.tanh(phi)
    n_rho = (M / (2 * u)) * (1 + u)**3 / (1 - u)
    if n_rho < b:
        return None
    return (u / (1 - u**2)) * math.sqrt((n_rho / b)**2 - 1.0)

lines = ["=== U8: LightOnTheChart ==="]
lines.append(f"Photon sphere R = 3M: u = 2 - sqrt(3) = {u_ph:.8f}, theta = {th_ph:.6f} rad ({math.degrees(th_ph):.3f} deg), phi = {phi_ph:.6f}, N = 1/sqrt(3) = {N_ph:.6f}")
lines.append(f"ISCO          R = 6M: u = 5 - 2*sqrt(6) = {u_isco:.8f}, theta = {th_isco:.6f} rad ({math.degrees(th_isco):.3f} deg), phi = {phi_isco:.6f}, N = sqrt(2/3) = {N_isco:.6f}")

lines.append("\nNull ray slope |d phi / d varphi_az| vs phi (NOT constant => NOT rhumb lines on Mercator's chart):")
for b in [10.0, 3.0]:
    lines.append(f"  b/M = {b}:")
    for p in [0.01, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0]:
        s = dphi_daz(1.0, b, p)
        lines.append(f"    phi={p:4.2f} (u={math.tanh(p):.4f}): |dphi/daz| = {f'{s:.6f}' if s is not None else 'forbidden (past turning pt)'}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/LightOnTheChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/LightOnTheChart/results.json", "w") as f:
    json.dump({"u_ph": u_ph, "N_ph": N_ph, "u_isco": u_isco, "N_isco": N_isco}, f, indent=2)
print(out)
