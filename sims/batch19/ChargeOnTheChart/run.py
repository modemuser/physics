import sys
sys.dont_write_bytecode = True
import json
import math
import cmath
import sympy as sp

M, Q, rho, phi_s = sp.symbols('M Q rho phi_s', positive=True)
rho_H = sp.sqrt(M**2 - Q**2) / 2
u_p = (M + Q) / (2 * rho)
u_m = (M - Q) / (2 * rho)
psi_sq = (1 + u_p) * (1 + u_m)
N = (1 - u_p * u_m) / psi_sq

rho_inv = rho_H**2 / rho
u_p_inv = sp.simplify(u_p.subs(rho, rho_inv))
u_m_inv = sp.simplify(u_m.subs(rho, rho_inv))
N_inv = sp.simplify(N.subs(rho, rho_inv))
psi_sq_inv = sp.simplify(psi_sq.subs(rho, rho_inv))
drho_inv = sp.diff(rho_inv, rho)

res_N = sp.simplify(N_inv + N)
res_rad = sp.simplify(psi_sq_inv**2 * drho_inv**2 - psi_sq**2)
res_ang = sp.simplify(psi_sq_inv**2 * rho_inv**2 - psi_sq**2 * rho**2)

# Radial light ray in phi_*: rho = rho_H / tanh(phi_s)
rho_of_p = rho_H / sp.tanh(phi_s)
dt_dphi = sp.simplify((-(psi_sq / N) * sp.diff(rho_of_p, phi_s)).subs(rho, rho_of_p))
R_of_p = M + 2 * rho_H / sp.tanh(2 * phi_s)
dt_dphi_target = R_of_p**2 / rho_H

# Numerical verification of complex period and analytic continuation rho = rho_H e^{i alpha}
M_v, Q_v = 2.5, 1.5
rH = 0.5 * math.sqrt(M_v**2 - Q_v**2)
R_plus = M_v + 2 * rH
R_minus = M_v - 2 * rH
kappa_plus = math.sqrt(M_v**2 - Q_v**2) / R_plus**2
kappa_minus = math.sqrt(M_v**2 - Q_v**2) / R_minus**2

# Numerical check of dt/dphi_* vs R(phi_*)^2 / rho_H
max_dt_err = 0.0
for pv in [0.2, 0.7, 1.5, 3.0]:
    rhov = rH / math.tanh(pv)
    up = (M_v + Q_v)/(2*rhov)
    um = (M_v - Q_v)/(2*rhov)
    ps2 = (1 + up)*(1 + um)
    Nv = (1 - up*um)/ps2
    dr = -rH / math.sinh(pv)**2
    dt_num = -(ps2 / Nv) * dr
    R_v = M_v + 2 * rH / math.tanh(2 * pv)
    dt_tgt = R_v**2 / rH
    max_dt_err = max(max_dt_err, abs(dt_num - dt_tgt))

# Analytic antiderivative check: R(phi) = M + 2 rH + 4 rH e^{-4phi}/(1 - e^{-4phi})
# => R^2 / rH = R_+^2/rH + (8 R_+ e^{-4phi})/(1 - e^{-4phi}) + 16 rH e^{-8phi}/(1 - e^{-4phi})^2
# Check shift under phi_* -> phi_* + i pi
def t_RN(p):
    e4 = cmath.exp(-4 * p)
    # R_+^2/rH * phi + 2 R_+ ln(1 - e4) + 4 rH [ -e4/(1 - e4)? Wait: d/dphi( 1/(1-e4) ) = -4 e4/(1-e4)^2,
    # and e^{-8phi}/(1-e4)^2 = e4/(1-e4)^2 - e4/(1-e4) -> integral is (1/4)/(1-e4) + (1/4) ln(1-e4) ]
    # Specifically: d/dphi [ (R_+^2/rH)*phi + 2*(R_+ - 2*rH)*ln(1-e4) ? Wait: 2 R_+ ln(1-e4) + 4*rH*(1/(4*(1-e4)) + 1/4 ln(1-e4)) ]
    # Let's differentiate directly!
    return (R_plus**2 / rH) * p + (2 * R_plus + rH) * cmath.log(1 - e4) - rH / (1 - e4)

# Wait: check derivative of (2 R_+ + rH) ln(1-e4) - rH/(1-e4):
# = (2 R_+ + rH) * 4 e4/(1-e4) + rH * 4 e4/(1-e4)^2 ? No: d/dp(-1/(1-e4)) = +4 e4/(1-e4)^2!
# Wait: 4 rH * (4 rH e^{-8phi}/(1-e4)^2) needs 16 rH e^{-8phi}/(1-e4)^2!
# Let's compute R_+^2/rH + 8 R_+ e4/(1-e4) + 16 rH e4^2/(1-e4)^2
# = R_+^2/rH + (8 R_+ - 16 rH) e4/(1-e4) + 16 rH e4/(1-e4)^2  [since e4^2 = e4 - e4(1-e4)]
# Wait: 8 R_+ - 16 rH = 8 M_v! So integral is (R_+^2/rH)*p + 2*M_v*ln(1-e4) - 4*rH/(1-e4)? No: d/dp[-4*rH/(1-e4)] = +16*rH*e4/(1-e4)^2!
def t_RN_exact(p):
    e4 = cmath.exp(-4 * p)
    return (R_plus**2 / rH) * p + 2 * M_v * cmath.log(1 - e4) - 4 * rH / (1 - e4)

# Verify numerical derivative of t_RN_exact vs R^2/rH
eps = 1e-6
p_test = 1.2 + 0.3j
deriv_num = (t_RN_exact(p_test + eps) - t_RN_exact(p_test - eps)) / (2 * eps)
R_test = M_v + 2 * rH / cmath.tanh(2 * p_test)
deriv_exact = R_test**2 / rH
deriv_err = abs(deriv_num - deriv_exact)
period_err = abs((t_RN_exact(p_test + 1j * math.pi) - t_RN_exact(p_test)) - 2j * math.pi / kappa_plus)

# Extremal proper distance check as Q -> M
ext_rows = []
for eps_q in [0.1, 0.01, 0.001]:
    Qv = M_v * (1 - eps_q)
    rHv = 0.5 * math.sqrt(M_v**2 - Qv**2)
    Tp = math.sqrt(M_v**2 - Qv**2) / (2 * math.pi * (M_v + 2 * rHv)**2)
    # proper distance from rho_H to rho_0 = 5.0: integral of psi^2 drho
    rhos = [rHv * 1.0001 * (5.0 / (rHv * 1.0001))**(i / 2000.0) for i in range(2001)]
    s_tot = 0.0
    for i in range(2000):
        rm = 0.5 * (rhos[i] + rhos[i+1])
        ps = (1 + (M_v + Qv)/(2*rm)) * (1 + (M_v - Qv)/(2*rm))
        s_tot += ps * (rhos[i+1] - rhos[i])
    ext_rows.append((eps_q, rHv, Tp, s_tot))

lines = [
    "=== U5: ChargeOnTheChart ===",
    f"SymPy N(rho') + N(rho) = {res_N}",
    f"SymPy radial metric invariance = {res_rad}",
    f"SymPy angular metric invariance = {res_ang}",
    f"max |dt/dphi_* - R(phi_*)^2/rho_H| (M={M_v}, Q={Q_v}): {max_dt_err:.3e}",
    f"complex derivative check |t_RN'(p) - R^2/rho_H|: {deriv_err:.3e}",
    f"complex period check |Delta t(+i pi) - 2*pi*i/kappa_+|: {period_err:.3e}",
    f"Outer/inner horizons (M={M_v}, Q={Q_v}): R_+={R_plus:.4f} (T_+={kappa_plus/(2*math.pi):.6f}), R_-={R_minus:.4f} (T_-={kappa_minus/(2*math.pi):.6f})",
    "\nExtremal limit Q -> M (rho_0 = 5.0):",
]
for eq, rhv, tp, st in ext_rows:
    lines.append(f"  1 - Q/M = {eq:.3f}: rho_H={rhv:.5f}, T_+={tp:.6f}, proper dist s(rho_H -> 5)={st:.4f}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/ChargeOnTheChart/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/ChargeOnTheChart/results.json", "w") as f:
    json.dump({"res_N": str(res_N), "max_dt_err": max_dt_err, "deriv_err": deriv_err, "period_err": period_err}, f, indent=2)
print(out)
