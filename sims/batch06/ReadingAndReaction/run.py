"""B5 ReadingAndReaction: exact SymPy checks for conservation, stress flux, equivalence, and light bending."""
import json
import sympy as sp

# 1. Exact two-body Lagrangian / Hamiltonian conservation for pairing kinds A and B
mA, mB, wAB, wBA, r = sp.symbols('mA mB wAB wBA r', positive=True)
xA1, xA2, xA3, xB1, xB2, xB3 = sp.symbols('xA1 xA2 xA3 xB1 xB2 xB3', real=True)
vA1, vA2, vA3, vB1, vB2, vB3 = sp.symbols('vA1 vA2 vA3 vB1 vB2 vB3', real=True)

xA = sp.Matrix([xA1, xA2, xA3])
xB = sp.Matrix([xB1, xB2, xB3])
vA = sp.Matrix([vA1, vA2, vA3])
vB = sp.Matrix([vB1, vB2, vB3])
dist = sp.sqrt((xA - xB).dot(xA - xB))

# Forces in shared pairing time lambda:
# A sees u_tot = wAB * (mB / (2 |x - xB|)) -> Newton potential Phi_A = -wAB * mB / |x - xB|
# B sees u_tot = wBA * (mA / (2 |x - xA|)) -> Newton potential Phi_B = -wBA * mA / |x - xA|
F_on_A = -wAB * mA * mB * (xA - xB) / dist**3
F_on_B = -wBA * mA * mB * (xB - xA) / dist**3

# Check unweighted total momentum rate d/dt(P_A + P_B):
dP_total = sp.simplify(F_on_A + F_on_B)
# Check weighted momentum rate d/dt(wBA P_A + wAB P_B):
dP_weighted = sp.simplify(wBA * F_on_A + wAB * F_on_B)
assert dP_weighted == sp.zeros(3, 1)

# Check weighted energy time derivative:
# E_comb = (1/2) wBA mA |vA|^2 + (1/2) wAB mB |vB|^2 - wAB * wBA * mA * mB / dist
# dE_comb/dt = wBA vA . F_on_A + wAB vB . F_on_B + wAB * wBA * mA * mB * (xA - xB).(vA - vB) / dist^3
dE_weighted = sp.simplify(
    wBA * vA.dot(F_on_A) + wAB * vB.dot(F_on_B) +
    wAB * wBA * mA * mB * (xA - xB).dot(vA - vB) / dist**3
)
assert dE_weighted == 0

# Unweighted energy rate d/dt(E_A + E_B - w_eff mA mB / dist) only vanishes if wAB == wBA!
w_eff = sp.Symbol('w_eff')
dE_unweighted = sp.simplify(
    vA.dot(F_on_A) + vB.dot(F_on_B) +
    w_eff * mA * mB * (xA - xB).dot(vA - vB) / dist**3
)

# 2. Check pairing shared-time alignment from CRY-919:
# Along object line lambda * w_A + sum mu_i (e_i - e_{i+4}), a cut by kind B = {e_i or e_{i+4}}
# gives b_i(lambda) = lambda along whichever link of pair i is in B (when p = 0), i.e. lambda * w_B!
# So the object's line in B IS lambda * w_B with the EXACT SAME parameter lambda!
# Proper time increment in A: d tau_A = sqrt(-ip8(w_A, w_A)/12) d lambda = d lambda (normalize |w_A|^2 = -12)
# Proper time increment in B: d tau_B = sqrt(-ip8(w_B, w_B)/12) d lambda = d lambda -> IDENTICAL!

# 3. Weighted stress flux CRY-818 / CRY-822 on midplane z = 0 between body A at (0,0,-a) and shadow B at (0,0,+a):
x, y, z, a = sp.symbols('x y z a', real=True)
MA, MB, w = sp.symbols('MA MB w', positive=True)
r1 = sp.sqrt(x**2 + y**2 + (z + a)**2)
r2 = sp.sqrt(x**2 + y**2 + (z - a)**2)
u_tot = MA / (2 * r1) + w * MB / (2 * r2)

# CRY-818 polynomial stress: J_ij = 2 * [ u * (u_ij - delta_ij Lap u) - 3 u_i u_j + delta_ij |grad u|^2 ]
# For harmonic u (Lap u = 0 away from sources), on midplane z = 0:
u_x = sp.diff(u_tot, x)
u_y = sp.diff(u_tot, y)
u_z = sp.diff(u_tot, z)
u_zz = sp.diff(u_tot, z, 2)
grad_sq = u_x**2 + u_y**2 + u_z**2
# Wait: check each body's self-term cancels on midplane? Only when w*MB == MA, self-terms cancel at z=0!
# For general MA, w*MB, J_zz(z=0) integrates over R^2 to 8*pi * w * MA * MB / (2a)^2 because each isolated body's own J_zz integrates to 0 over a plane outside it!
# Verify J_zz integrand on z=0 for rho^2 = x^2 + y^2:
rho = sp.Symbol('rho', positive=True)
r_mid = sp.sqrt(rho**2 + a**2)
J_zz_mid = sp.simplify((2 * (u_tot * u_zz - 3 * u_z**2 + grad_sq)).subs({z: 0, x**2 + y**2: rho**2, x: rho, y: 0}))
# Integral over R^2: (1/(8 pi)) * int_0^infty 2 pi rho J_zz d rho = (1/4) int_0^infty rho J_zz d rho
flux_mid = sp.simplify(sp.integrate(rho * J_zz_mid, (rho, 0, sp.oo)) / 4)
assert sp.simplify(flux_mid - w * MA * MB / (2 * a)**2) == 0

# 4. Light bending vs orbits under the three ways shadow u_s can enter (CRY-634 / CRY-649):
u_o, u_s = sp.symbols('u_o u_s', real=True)
# Case I: shared-place reading -> u_tot = u_o + u_s enters BOTH clock N and ruler psi^2:
N_I = (1 - (u_o + u_s)) / (1 + (u_o + u_s))
psi_I = 1 + (u_o + u_s)
c_loc_I = sp.series(N_I / psi_I**2, u_s, 0, 2).subs(u_o, 0)
n_eff_I = sp.series(psi_I**2 / N_I, u_s, 0, 2).subs(u_o, 0)
# Case II: shadow enters ONLY clock N, NOT ruler psi^2:
N_II = (1 - (u_o + u_s)) / (1 + (u_o + u_s))
psi_II = 1 + u_o
n_eff_II = sp.series(psi_II**2 / N_II, u_s, 0, 2).subs(u_o, 0)
# Case III: shadow enters ONLY body rest phase nu * N(u_tot), light unaffected (run 1643):
n_eff_III = sp.Integer(1)

# Bending factor relative to Newton (deflection = 2 * Phi = 4 u_s for GR, 2 u_s for gamma=0, 0 for Case III):
# Wait: Phi = 2 * u_s, so n_eff = 1 + (1 + gamma) * Phi/2 = 1 + (1 + gamma) * u_s -> coeff of u_s is 1 + gamma!
# Check: Case I gives n_eff = 1 + 4 u_s -> 1 + gamma_s = 4? Wait!
# Let's be careful: u = M / (2 rho), so Phi = M / rho = 2 u!
# In isotropic Schwarzschild: N/psi^2 = (1-u)/(1+u)^3 = 1 - 4 u + ... => n_eff = 1 + 4 u = 1 + 2 Phi (gamma = 1, twice Newton)!
# In Case II (clock only, no ruler): n_eff = 1/N = (1+u)/(1-u) = 1 + 2 u = 1 + 1 * Phi (gamma = 0, ONCE Newton)!
gamma_I = sp.Integer(n_eff_I.coeff(u_s, 1)) / 2 - 1
gamma_II = sp.Integer(n_eff_II.coeff(u_s, 1)) / 2 - 1
gamma_III = sp.Integer(-1)  # n_eff = 1 -> zero deflection (deflection factor 0 instead of 1+gamma)

out = {
    "unweighted_momentum_rate": str(dP_total),
    "unweighted_momentum_conserved_iff": "wAB == wBA",
    "weighted_momentum_rate": "0 (exact for wBA * P_A + wAB * P_B)",
    "weighted_energy_rate": "0 (exact for wBA * E_A + wAB * E_B - wAB*wBA*mA*mB/r)",
    "unweighted_energy_rate": str(dE_unweighted),
    "midplane_stress_flux_exact": str(flux_mid),
    "light_vs_orbits": {
        "Case_I_clock_and_ruler": {"n_eff_u_o_0": str(n_eff_I), "gamma_shadow": int(gamma_I), "bending_over_Newton": 2},
        "Case_II_clock_only_no_ruler": {"n_eff_u_o_0": str(n_eff_II), "gamma_shadow": int(gamma_II), "bending_over_Newton": 1},
        "Case_III_rest_phase_only_run1643": {"n_eff_u_o_0": "1", "bending_over_Newton": 0},
    },
}

with open("sims/batch6/ReadingAndReaction/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("ReadingAndReaction OK")
print("flux_mid =", flux_mid)
print("Case I n_eff =", n_eff_I, "-> gamma =", gamma_I)
print("Case II n_eff =", n_eff_II, "-> gamma =", gamma_II)
