import sys
sys.dont_write_bytecode = True
import json
import math
import sympy as sp

M, phi, rho, m, phi0 = sp.symbols('M phi rho m phi0', positive=True)

u = sp.tanh(phi)
rho_phi = M / (2 * u)
psi = 1 + u
N = (1 - u) / (1 + u)

drho_dphi = sp.diff(rho_phi, phi)
dt_dphi = sp.simplify((-psi**2 / N) * drho_dphi)
dt_dphi_target = 8 * M / (1 - sp.exp(-4 * phi))**2
res_dtdphi = sp.simplify(dt_dphi.rewrite(sp.exp) - dt_dphi_target)

t_phi = 8 * M * phi + 2 * M * sp.log(1 - sp.exp(-4 * phi)) - 2 * M / (1 - sp.exp(-4 * phi))
res_t_deriv = sp.simplify(sp.diff(t_phi, phi) - dt_dphi_target)

# Compare with Schwarzschild tortoise coordinate -r*(R) where R = rho * (1 + M/(2*rho))^2
R_rho = rho * (1 + M / (2 * rho))**2
r_star = R_rho + 2 * M * sp.log((R_rho - 2 * M) / (2 * M))
# Substitute rho = M/(2 tanh phi)
t_in_rho = 4 * M * sp.log((2*rho + M)/(2*rho - M)) + 2 * M * sp.log(8*M*rho/(2*rho + M)**2) - (2*rho + M)**2 / (4*rho)
# Check numeric match for M=1.7, rho=2.5 (> M/2 = 0.85)
M_v, rho_v = 1.7, 2.5
u_v = M_v / (2 * rho_v)
phi_v = math.atanh(u_v)
t_val = 8*M_v*phi_v + 2*M_v*math.log(1 - math.exp(-4*phi_v)) - 2*M_v/(1 - math.exp(-4*phi_v))
R_v = rho_v * (1 + u_v)**2
rstar_val = R_v + 2*M_v*math.log((R_v - 2*M_v)/(2*M_v))
diff_tortoise = abs(t_val + rstar_val)

# Proper distance s(phi)
s_phi = M / sp.sinh(2 * phi) - M * sp.log(sp.tanh(phi))
ds_dphi = sp.simplify(sp.diff(s_phi, phi).rewrite(sp.exp))
target_ds = sp.simplify((-N * dt_dphi_target).rewrite(sp.exp))
res_ds = sp.simplify(ds_dphi - target_ds)

# Check series of s(phi)
x_sym = sp.Symbol('x', positive=True)
s_exp = s_phi.rewrite(sp.exp).subs(sp.exp(phi), 1 / sp.sqrt(x_sym))
s_series = sp.series(s_exp, x_sym, 0, 4)

lines = [
    "=== T2: TicksAreTheFlatChart ===",
    f"dt/dphi - 8M/(1 - e^-4phi)^2 = {res_dtdphi}",
    f"d/dphi[t(phi)] - 8M/(1 - e^-4phi)^2 = {res_t_deriv}",
    f"|t(phi) - (-r*(R))| at M=1.7, rho=2.5: {diff_tortoise:.3e}",
    f"ds/dphi - (-N dt/dphi) = {res_ds}",
]

# Boundedness table and massive turn-back
lines.append("\nphi, u, theta, t(phi)/M, (t(phi)-8M*phi)/M, s(phi)/M, s(phi)/(4M e^-2phi):")
for p_v in [0.1, 0.5, 1.0, 2.0, 4.0, 8.0]:
    th_v = math.asin(math.tanh(p_v))
    t_m = 8*p_v + 2*math.log(1 - math.exp(-4*p_v)) - 2/(1 - math.exp(-4*p_v))
    corr_m = t_m - 8*p_v
    s_m = 1.0/math.sinh(2*p_v) - math.log(math.tanh(p_v))
    ratio = s_m / (4*math.exp(-2*p_v))
    lines.append(f"  phi={p_v:4.1f}: u={math.tanh(p_v):.6f}, th={th_v:.6f}, t/M={t_m:8.4f}, corr/M={corr_m:8.4f}, s/M={s_m:.6e}, s/(4Me^-2phi)={ratio:.6f}")

lines.append("\nMassive turn-back height phi_turn (from phi0 = 0.01, N0 = 0.9802):")
phi0_v = 0.01
for mv in [0.001, 0.01, 0.1, 0.3, 0.5, 1.0]:
    phi_t = phi0_v + 0.5 * math.log((math.pi - mv)/mv)
    u_t = math.tanh(phi_t)
    th_t = math.asin(u_t)
    lines.append(f"  m={mv:5.3f}: phi_turn={phi_t:7.4f}, theta_turn={th_t:.6f} (pi/2 - th = {math.pi/2 - th_t:.4e}), u_turn={u_t:.8f}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TicksAreTheFlatChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TicksAreTheFlatChart/results.json", "w") as f:
    json.dump({
        "res_dtdphi": str(res_dtdphi),
        "res_t_deriv": str(res_t_deriv),
        "diff_tortoise": diff_tortoise,
        "res_ds": str(res_ds),
    }, f, indent=2)
print(out)
