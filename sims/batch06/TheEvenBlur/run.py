"""B6 TheEvenBlur: exact SymPy PPN parameters gamma(u_bg), beta(u_bg), shear, and bounds."""
import json
import sympy as sp

rho, M, u_bg = sp.symbols('rho M u_bg', positive=True)
eps = sp.Symbol('eps')  # expansion parameter M_phys / r_phys

# Tower metric rules (CRY-904, CRY-572):
u = u_bg + M / (2 * rho)
N = (1 - u) / (1 + u)
psi = 1 + u

# 1. Compute exact Einstein tensor shear in isotropic spherical coordinates (t, rho, theta, phi)
# ds^2 = -N(rho)^2 dt^2 + psi(rho)^4 (drho^2 + rho^2 dtheta^2 + rho^2 sin^2 theta dphi^2)
# Standard isotropic spherical metric Ricci / Einstein components:
# Using exact differential expressions for metric g = diag(-A, B, B*rho^2, B*rho^2*sin^2(theta))
# where A = N^2, B = psi^4.
th = sp.Symbol('theta', real=True)
coords = [sp.Symbol('t'), rho, th, sp.Symbol('phi')]
A = N**2
B = psi**4
g = sp.diag(-A, B, B * rho**2, B * rho**2 * sp.sin(th)**2)
ginv = g.inv()

# Christoffel symbols Gamma^l_{ij}
Gamma = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
for l in range(4):
    for i in range(4):
        for j in range(i, 4):
            val = sum(ginv[l, k] * (sp.diff(g[j, k], coords[i]) + sp.diff(g[i, k], coords[j]) - sp.diff(g[i, j], coords[k])) for k in range(4)) / 2
            val = sp.simplify(val)
            Gamma[l][i][j] = val
            Gamma[l][j][i] = val

# Ricci tensor R_{ij}
Ric = sp.zeros(4, 4)
for i in range(4):
    for j in range(i, 4):
        val = sum(sp.diff(Gamma[k][i][j], coords[k]) - sp.diff(Gamma[k][i][k], coords[j]) for k in range(4))
        val += sum(Gamma[k][k][l] * Gamma[l][i][j] - Gamma[k][i][l] * Gamma[l][k][j] for k in range(4) for l in range(4))
        Ric[i, j] = sp.simplify(val)
        Ric[j, i] = Ric[i, j]

R_scalar = sp.simplify(sum(ginv[i, j] * Ric[i, j] for i in range(4) for j in range(4)))
G_mixed = sp.zeros(4, 4)
for i in range(4):
    for j in range(4):
        G_mixed[i, j] = sp.simplify(sum(ginv[i, k] * Ric[k, j] for k in range(4)) - (sp.Integer(1) / 2 if i == j else 0) * R_scalar)

G00 = sp.factor(G_mixed[0, 0])
Grr = sp.factor(G_mixed[1, 1])
Gtt = sp.factor(G_mixed[2, 2])
Gpp = sp.factor(G_mixed[3, 3])

assert sp.simplify(G00) == 0, f"G00 = {G00}"
assert sp.simplify(Gtt - Gpp) == 0
assert sp.simplify(Grr + 2 * Gtt) == 0  # traceless spatial shear!

# Leading M / rho^3 coefficient of Grr:
Grr_series = sp.series(Grr.subs(rho, 1 / sp.Symbol('s', positive=True)), sp.Symbol('s', positive=True), 0, 4)
# Extract coefficient of M * u_bg / rho^3 directly:
s = sp.Symbol('s', positive=True)
Grr_s = sp.series(Grr.subs(rho, 1 / s), s, 0, 5)

# 2. Exact PPN parameters gamma(u_bg) and beta(u_bg) in asymptotic observer coordinates
# t_phys = N_bg * t, r_phys = psi_bg^2 * rho
N_bg = (1 - u_bg) / (1 + u_bg)
psi_bg = 1 + u_bg
# In terms of r_phys: u = u_bg + (M * psi_bg^2) / (2 * r_phys)
# Define M_phys so g_{00} = -1 + 2 * M_phys / r_phys + ...
# Let m_bar = M * psi_bg^2 / 2, and x = m_bar / r_phys
x = sp.Symbol('x')
u_x = u_bg + x
N_phys_sq = sp.simplify(((1 - u_x) / (1 + u_x) / N_bg)**2)
psi_phys_4 = sp.simplify(((1 + u_x) / psi_bg)**4)

N_ser = sp.series(N_phys_sq, x, 0, 4)
# g_00 = -N_phys_sq = -1 + c1 * x - c2 * x^2 + ...
# In PPN isotropic coordinates: -g_00 = 1 - 2 Phi + 2 beta Phi^2 + ..., g_ij = (1 + 2 gamma Phi + ...) delta_ij
# Here Phi = M_phys / r_phys is defined by the coefficient of x:
Phi_coeff = sp.simplify(-N_ser.coeff(x, 1) / 2)  # so 2 Phi = (2*Phi_coeff) * x
Phi = sp.Symbol('Phi')
x_of_Phi = sp.simplify(Phi / Phi_coeff)

g00_of_Phi = sp.series(-N_phys_sq.subs(x, x_of_Phi), Phi, 0, 4)
grr_of_Phi = sp.series(psi_phys_4.subs(x, x_of_Phi), Phi, 0, 4)

gamma_exact = sp.simplify(grr_of_Phi.coeff(Phi, 1) / 2)
beta_exact = sp.simplify(-g00_of_Phi.coeff(Phi, 2) / 2)

light_bending_factor = sp.simplify((1 + gamma_exact) / 2)
shapiro_factor = sp.simplify((1 + gamma_exact) / 2)
perihelion_factor = sp.simplify((2 + 2 * gamma_exact - beta_exact) / 3)

# Also check the exact M_phys / M relation
M_phys_over_M = sp.simplify(Phi_coeff * psi_bg**2 / 2)

# 3. Bounds from solar-system tests (from memory & HOLLOW-DIAMONDS.md):
# Cassini: |gamma - 1| < 4.4e-5 (2.1 +- 2.3 e-5 -> 1-sigma upper ~ 4.4e-5)
# VLBI light bending: |gamma - 1| < 2e-4 (from memory)
# Mercury perihelion (MESSENGER): |(2+2gamma-beta)/3 - 1| < 1e-4 (from memory; older HOLLOW-DIAMONDS.md beta-1 ~ 3e-3)
bounds = {
    "Cassini_Shapiro_gamma_minus_1_4p4e_5": 4.4e-5,
    "VLBI_light_bending_gamma_minus_1_2e_4": 2.0e-4,
    "Mercury_perihelion_1e_4_prec_gives_u_bg": 2.0 * 1e-4,
    "LLR_beta_minus_1_2e_4_gives_u_bg": 2.0 * 2e-4,
}

# 4. Expected u_bg if 54 kinds carry W_54 ~ (54/15) * 5.4 = 19.44 times baryonic matter:
W_54 = (54.0 / 15.0) * 5.4
# Newtonian potential scale Phi_bar ~ G M / R (from memory):
# Galaxy (v ~ 220 km/s -> Phi ~ (v/c)^2 ~ 5.4e-7)
# Cluster (v ~ 1000 km/s -> Phi ~ 1.1e-5)
# Hubble volume (Omega_b ~ 0.049, W_54 * Omega_b ~ 0.95 -> u_bg ~ (3/4) * Omega_54 ~ 0.7)
est_u_bg = {
    "W_54_scaled_from_5p4": W_54,
    "galaxy_scale_cutoff_Phi_5p4e_7": W_54 * 5.4e-7,
    "cluster_scale_cutoff_Phi_1p1e_5": W_54 * 1.1e-5,
    "Hubble_scale_cutoff_Omega_b_0p049": 0.5 * W_54 * 0.049,  # ~ (1/2) Omega H^2 R_H^2
    "infinite_homogeneous_net": "diverges as R^2 (CRY-904)",
}

out = {
    "G00": str(G00),
    "Grr": str(Grr),
    "Gtt": str(Gtt),
    "Grr_plus_2Gtt": str(sp.simplify(Grr + 2 * Gtt)),
    "Grr_leading_term": str(sp.simplify(Grr_s.coeff(s, 3)) / rho**3),
    "M_phys_over_M": str(M_phys_over_M),
    "g00_of_Phi": str(g00_of_Phi),
    "grr_of_Phi": str(grr_of_Phi),
    "gamma_exact": str(gamma_exact),
    "beta_exact": str(beta_exact),
    "light_bending_factor": str(light_bending_factor),
    "shapiro_factor": str(shapiro_factor),
    "perihelion_factor": str(perihelion_factor),
    "bounds_on_u_bg": bounds,
    "estimated_u_bg": est_u_bg,
}

with open("sims/batch6/TheEvenBlur/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("TheEvenBlur OK")
print("Grr =", Grr)
print("Grr leading =", out["Grr_leading_term"])
print("gamma =", gamma_exact, "| beta =", beta_exact)
print("bending =", light_bending_factor, "| shapiro =", shapiro_factor, "| perihelion =", perihelion_factor)
print("estimated u_bg:", est_u_bg)
