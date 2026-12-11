"""B1 WhatFixesBAtTheLimit: candidates for B(M, a, rho), scaling, T = dM/dS, and self-consistent shell."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt, log
import sympy as sp

OUT = {}
M, a, rho, rho0, B, k = sp.symbols('M a rho rho0 B k', positive=True)
u = M / (2 * rho)
alpha = (1 - u) / 2
omega = (1 + u) / 2
N = sp.simplify(alpha / omega)       # (2*rho - M) / (2*rho + M)
psi = 1 + u                          # (2*rho + M) / (2*rho)
ell = sp.sqrt(3) * a / 2             # BCC link coordinate length
L_cube = 8                           # undirected links per BCC cube

# Proper distance from M/2 (exact integral of psi^2)
s_expr = sp.simplify(sp.integrate(psi**2, (rho, M/2, rho)))
# Rewrite log((2*rho/M)**M) cleanly as M*log(2*rho/M) for numeric stability
s_clean = (rho - M/2) + M * sp.log(2 * rho / M) - M**2 / (4 * rho) + M / 2
assert sp.simplify(sp.diff(s_clean, rho) - psi**2) == 0
assert sp.simplify(s_clean.subs(rho, M/2)) == 0
OUT['s_exact'] = str(s_clean)

# Coordinate thickness of shell 0 (rho_1 - M/2) and proper thickness
rho_k = sp.simplify(M / 2 * B / (B - 2 * k))
rho_1 = rho_k.subs(k, 1)
delta_rho_0 = sp.simplify(rho_1 - M / 2)
delta_s_0 = sp.simplify(s_clean.subs(rho, rho_1))
OUT['rho_1'] = str(rho_1)
OUT['delta_rho_0'] = str(delta_rho_0)
OUT['delta_s_0'] = str(delta_s_0)

# Leading large-B expansion of delta_s_0
delta_s_0_asymp = sp.series(delta_s_0.subs(B, 1 / sp.Symbol('eps', positive=True)),
                            sp.Symbol('eps', positive=True), 0, 3)
print("Exact proper distance s(rho):", s_expr)
print("Shell 0 coordinate thickness rho_1 - M/2:", delta_rho_0)
print("Shell 0 proper thickness s(rho_1):", delta_s_0)

# Places in shell 0 (from run 1894, p=2):
f_area = sp.expand(4 * sp.pi * rho**2 * psi**2)
F_area = sp.integrate(f_area, rho)
P0_exact = sp.simplify((L_cube / a**3) * (F_area.subs(rho, rho_1) - F_area.subs(rho, M / 2)))
print("P0_exact =", P0_exact)
OUT['P0_exact'] = str(P0_exact)

# Exact fall time integral from rho to rho0 (light speed dx/dt = -N/psi^2)
integrand_fall = sp.simplify(psi**2 / N)
t_fall_exact = sp.simplify(sp.integrate(integrand_fall, (rho, rho, rho0)))
# Extract leading log residue at rho = M/2
res_at_limit = sp.simplify(sp.limit((rho - M/2) * integrand_fall, rho, M/2))
print("Integrand psi^2/N =", sp.factor(integrand_fall))
print("Residue of psi^2/N at rho = M/2:", res_at_limit, "(so leading log is 4*M*ln(...))")
OUT['integrand_fall'] = str(sp.factor(integrand_fall))
OUT['fall_log_coeff'] = str(res_at_limit)

# Candidate evaluation helpers (A_lim = 16 pi M^2)
# For B = beta * M / a (large M): P0 = (2 / beta) * A_lim / a^2 = 32 pi M^2 / (beta a^2)
# If S = P0 = c * A_lim / a^2, c = 2 / beta, T = dM/dS = a^2 / (32 pi c M) = beta * a^2 / (64 pi M).
# T = 1/(8 pi M) iff a^2 = 4*c = 8/beta -> a = 2*sqrt(2/beta) l_P.
# CRY-582 bound: axis step >= 1.1435 l_P; if cube side a = 2*step then bound is a >= 2.2870 l_P.

a_bound_cube = 2 * 1.14349  # 2.28698 l_P
a_bound_step = 1.14349

def eval_linear_M(name, beta_val, note):
    c_val = 2.0 / beta_val
    a_eq = 2.0 * sqrt(c_val)
    T_ratio_a1 = 1.0 / (4.0 * c_val)  # T / T_H at a = 1 l_P
    # Check shell-0 proper thickness in BCC links (ell = sqrt(3)/2 a)
    places_across = (4.0 / (sqrt(3) / 2.0)) / beta_val
    return {
        'candidate': name,
        'scaling_B': 'M/a',
        'beta': beta_val,
        'c_places': c_val,
        'S_places_scaling': 'M^2',
        'T_scaling': '1/M',
        'a_eq_lP': a_eq,
        'passes_cube_bound_2.287': a_eq >= a_bound_cube,
        'passes_step_bound_1.1435': a_eq >= a_bound_step,
        'T_over_TH_at_a1': T_ratio_a1,
        'places_across_shell0': places_across,
        'note': note
    }

results_table = []

# Candidate (a1): 1/N(rho) at 1 proper link s = ell = sqrt(3)/2 a
# Near M/2, N = kappa * s = s / (4M) => 1/N(s=ell) = 4M / ell = (8/sqrt(3)) * M / a
beta_a1 = 8.0 / sqrt(3.0)
results_table.append(eval_linear_M(
    '(a1) ticks per place 1/N at s = ell',
    beta_a1,
    'Exact cancellation of a gives beta = 8/sqrt(3) = 4.6188; shell thickness = 1.000 place.'
))

# Candidate (a2): psi^2/N(rho) (ticks per link) at s = ell
beta_a2 = 32.0 / sqrt(3.0)
results_table.append(eval_linear_M(
    '(a2) ticks per link psi^2/N at s = ell',
    beta_a2,
    'Factor psi^2 = 4 increases beta by 4 to 32/sqrt(3) = 18.475; shell thickness = 0.25 place.'
))

# Candidate (a3): 1/N(rho) at 1 axis step s = a/2
beta_a3 = 8.0
results_table.append(eval_linear_M(
    '(a3) ticks per place 1/N at s = a/2',
    beta_a3,
    '1/(kappa * (a/2)) = 8 M/a; c = 1/4, a_eq = 1.000 l_P, shell thickness = 0.577 place.'
))

# Candidate (b): far fall time t_fall(rho_0 -> rho_1)
# Solve B = t_fall(rho_1(B)) numerically for M = 10, 100, 1e4, 1e6 with rho_0 = 2*M (or fixed rho_0 = 1e6)
def t_fall_num(Mv, rhov, rho0v):
    # exact integral of (2r+M)^3 / (4 r^2 (2r-M)) = r + 2M ln(r) + 4M ln(2r-M) + ... let's use exact SymPy antiderivative
    # Better: numerically integrate or evaluate SymPy lambdified antiderivative
    def anti(r):
        return r + 2*Mv*log(r) - Mv**2/(4*r) + 4*Mv*log(2*r - Mv) - 2*Mv*log(r)  # wait: check exact!
    return None

# Get exact antiderivative from SymPy
F_fall_anti = sp.integrate(integrand_fall, rho)
print("Antiderivative of psi^2/N:", sp.simplify(F_fall_anti))
OUT['fall_antideriv'] = str(sp.simplify(F_fall_anti))
f_anti_num = sp.lambdify((M, rho), F_fall_anti, 'math')

b_fixed_rho0 = {}
for Mv in (10.0, 100.0, 1000.0, 1e4, 1e6):
    r0 = 10.0 * Mv  # outer radius proportional to M (fixed u0 = 0.05)
    # Solve B = f_anti(M, r0) - f_anti(M, (M/2)*B/(B-2))
    lo, hi = 2.5, 1e10
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        r1 = 0.5 * Mv * mid / (mid - 2.0)
        val = f_anti_num(Mv, r0) - f_anti_num(Mv, r1)
        if val > mid:
            lo = mid
        else:
            hi = mid
    B_sol = 0.5 * (lo + hi)
    b_fixed_rho0[str(Mv)] = {'B': B_sol, 'B_over_M': B_sol / Mv, 'B_over_MlnM': B_sol / (Mv * log(Mv))}
print("Candidate (b) self-consistent B (u0=0.05):", b_fixed_rho0)
OUT['cand_b_u0_005'] = b_fixed_rho0

# Also test fixed rho0 = 1e7 * a (independent of M):
b_const_rho0 = {}
for Mv in (10.0, 100.0, 1000.0, 1e4, 1e6):
    r0 = 1e7
    lo, hi = 2.5, 1e12
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        r1 = 0.5 * Mv * mid / (mid - 2.0)
        val = f_anti_num(Mv, r0) - f_anti_num(Mv, r1)
        if val > mid:
            lo = mid
        else:
            hi = mid
    B_sol = 0.5 * (lo + hi)
    b_const_rho0[str(Mv)] = {'B': B_sol, 'B_over_M': B_sol / Mv, 'B_over_MlnM': B_sol / (Mv * log(Mv))}
print("Candidate (b) self-consistent B (rho0=1e7):", b_const_rho0)
OUT['cand_b_const_rho0'] = b_const_rho0

results_table.append({
    'candidate': '(b) far fall time t_fall(rho0 -> rho1)',
    'scaling_B': 'M ln M (or M ln(rho0/a))',
    'beta': 'diverges as ~ 4 ln M (or 4 ln(rho0/a))',
    'c_places': '~ 1 / (2 ln M)',
    'S_places_scaling': 'M^2 / ln M',
    'T_scaling': '(ln M) / M',
    'a_eq_lP': 'scales as 1/sqrt(ln M) -> 0 (fails bound)',
    'passes_cube_bound_2.287': False,
    'passes_step_bound_1.1435': False,
    'T_over_TH_at_a1': None,
    'places_across_shell0': '1/(sqrt(3) ln M) -> 0',
    'note': 'Depends on arbitrary outer radius rho0; gives S ~ M^2/ln M, NOT area law and NOT M/ln M.'
})

# Candidate (c): ticks between two marks at a place under steady feeding
results_table.append({
    'candidate': '(c1) mark interval at fixed far body rate Gamma_inf',
    'scaling_B': 'M^2 / (Gamma_inf a^2)',
    'beta': 'proportional to M',
    'c_places': 'proportional to 1/M',
    'S_places_scaling': 'M (linear in M!)',
    'T_scaling': 'constant (independent of M)',
    'a_eq_lP': None,
    'passes_cube_bound_2.287': False,
    'passes_step_bound_1.1435': False,
    'T_over_TH_at_a1': None,
    'places_across_shell0': '~ 1/M -> 0',
    'note': '1 walker per far tick shared among ~ M^2 places gives ~ M^2 far ticks per mark at one place; then P0 ~ M.'
})
results_table.append({
    'candidate': '(c2) mark interval at fixed local rate Gamma_loc per place',
    'scaling_B': 'M / (Gamma_loc a) if at s=ell',
    'beta': 'depends on Gamma_loc',
    'c_places': 'depends on Gamma_loc',
    'S_places_scaling': 'M^2',
    'T_scaling': '1/M',
    'a_eq_lP': None,
    'passes_cube_bound_2.287': None,
    'passes_step_bound_1.1435': None,
    'T_over_TH_at_a1': None,
    'places_across_shell0': None,
    'note': 'Free feeding rate Gamma_loc is an external parameter, not fixed by the model.'
})

# Candidate (d): e-folding time of gap
results_table.append(eval_linear_M(
    '(d1) e-folding time 1/(2 kappa) = 2 M (of R - 2M)',
    2.0,
    '2M/a -> beta = 2; c = 1, a_eq = 2.000 l_P (passes 1.1435, fails 2.287), shell thickness = 2.309 places.'
))
results_table.append(eval_linear_M(
    '(d2) e-folding time 1/kappa = 4 M (of rho - M/2)',
    4.0,
    '4M/a -> beta = 4; c = 1/2, a_eq = 1.4142 l_P (passes 1.1435, fails 2.287), shell thickness = 1.155 places.'
))

# Candidate (e): day (30) or frame (120) times (a1) and (d1)/(d2)
for mult_name, mult in [('day (30)', 30.0), ('frame (120)', 120.0)]:
    for base_name, b_val in [('(a1) 8/sqrt(3)', beta_a1), ('(d1) 2', 2.0), ('(d2) 4', 4.0)]:
        results_table.append(eval_linear_M(
            f'(e) {mult_name} x {base_name}',
            mult * b_val,
            f'Multiplies beta by {int(mult)}, shrinking c and a_eq by sqrt({int(mult)}).'
        ))

# Candidate (f): places across shell x ticks per place
# Let shell have coordinate width Delta_rho (proper width Delta_s = psi^2 * Delta_rho).
# At outer edge rho_edge = M/2 + Delta_rho:
#   places_across = Delta_s / ell
#   ticks_per_place = 1 / N(rho_edge) = (M/2 + Delta_rho + M/2) / Delta_rho = M / Delta_rho + 1 = 4M / Delta_s + 1 (at leading order)
# Exact symbolic product as function of x = Delta_rho (with rho_edge = M/2 + x):
x = sp.Symbol('x', positive=True)
n_across_exact = sp.simplify(s_clean.subs(rho, M/2 + x) / ell)
ticks_per_place_edge = sp.simplify(1 / N.subs(rho, M/2 + x))
prod_f_exact = sp.simplify(n_across_exact * ticks_per_place_edge)
limit_f = sp.simplify(sp.limit(prod_f_exact, x, 0))
print("Candidate (f) exact product (places across x 1/N) limit as Delta_rho -> 0:", limit_f)
OUT['cand_f_limit'] = str(limit_f)

# Self-consistency of (f) at rho_1 = (M/2)*B/(B-2), i.e., x = M/(B-2):
# s_clean(rho_1) = M/(B-2) + M*ln(B/(B-2)) - M*(B-2)/(2*B) + M/2 = M * [1/(B-2) + 1/B + ln(B/(B-2))]
n_across_at_rho1 = (M / ell) * (1 / (B - 2) + 1 / B + sp.log(B / (B - 2)))
assert sp.simplify(sp.expand(s_clean.subs(rho, rho_1) / ell - n_across_at_rho1)).subs({M: 3, a: 1, B: 10}).evalf() < 1e-12
print("n_across at rho_1:", n_across_at_rho1)
OUT['n_across_at_rho1'] = str(n_across_at_rho1)

# Solve n_across(B) = B / (B - 1) numerically for M/a = 10, 100, 1000, 1e4, 1e6
f_self = {}
def n_across_fn(Mv, av, Bv):
    return (Mv / (sqrt(3.0) * av / 2.0)) * (1.0 / (Bv - 2.0) + 1.0 / Bv + math.log(Bv / (Bv - 2.0)))
for Mv in (10.0, 100.0, 1000.0, 1e4, 1e6):
    lo, hi = 2.5, 1e9
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        lhs = n_across_fn(Mv, 1.0, mid) * (mid - 1.0)
        if lhs > mid:
            lo = mid
        else:
            hi = mid
    B_sol = 0.5 * (lo + hi)
    f_self[str(Mv)] = {
        'B': B_sol,
        'B_over_M': B_sol / Mv,
        'beta_target': beta_a1,
        'n_across': n_across_fn(Mv, 1.0, B_sol)
    }
print("Candidate (f) self-consistent B = n_across * (1/N(rho_1)):", f_self)
OUT['cand_f_self'] = f_self

results_table.append(eval_linear_M(
    '(f) (places across shell) x (ticks per place 1/N)',
    beta_a1,
    'Shell width cancels at leading order -> 4M/ell = (8/sqrt(3)) M/a. Setting B = prod at rho_1 forces n_across = B/(B-1) -> 1 (one place thick!).'
))

# Check (a) self-consistency with psi^2/N(rho_1) = B:
# psi^2/N at rho_1 = (2 - 2/B)^2 * (B - 1) = 4*(B-1)^3 / B^2
eq_a2 = sp.Eq(4 * (B - 1)**3 / B**2, B)
sol_a2 = sp.solve(eq_a2, B)
print("Solutions to psi^2/N(rho_1) = B:", sol_a2)
OUT['sol_psi2_over_N_eq_B'] = [str(s) for s in sol_a2]

# Check self-consistency of B(rho) = psi^2 / N(rho) = B_0 at fixed s = ell vs rho_1:
# What if B(rho) = 1/N(rho) + 1 = 2*omega / alpha? Then at rho_1, 1/N = B - 1 => B(rho_1) = B is an identity for ALL rho!
# What if B(rho) = 1/N(rho)? Then at rho_1, B = B - 1 => no solution!
# What if B(rho) = s(rho) / ell * ... no, s(rho)/ell grows outward!
# What if B(rho) = 4 * M / ell (constant in rho, set by local gap scale kappa^-1 / ell) or B(rho) = (rho - M/2)^{-1}?
# Let's test B(rho) = C * M / a * (rho / (M/2))^0 vs B(rho) = (psi^2 / N) at fixed proper scale:
# Wait: what if B(rho) = (1 / N(rho))? Solve 1 - M/(2*rho_1) = 2/B(rho_1) with B(rho) = 1/N(rho):
#   (1 - u)/(1 + u) = 1/B => 1 - u = (1+u)/B, while rho_1 has 1 - u = 2/B => 1 + u = 2 => u = 1 => rho_1 = M/2 (singular).
# What if B(rho) = psi(rho)^2 / N(rho)? Then u_1 = 1 - 2/B => B = (1+u_1)^3 / (1-u_1) = 4*(B-1)^3/B^2 => 3B^3 - 12B^2 + 12B - 4 = 0 -> unique real root B = 2.6817 (constant in M, NOT growing with M)!
real_roots_a2 = [complex(s.evalf()).real for s in sol_a2 if abs(complex(s.evalf()).imag) < 1e-10]
OUT['real_roots_psi2_over_N_eq_B'] = real_roots_a2
print("Real root of 4(B-1)^3/B^2 = B:", real_roots_a2)

# Print summary table
print("\n=== SUMMARY TABLE OF CANDIDATES ===")
for row in results_table:
    print(f"{row['candidate']:48s} | B~{row['scaling_B']:24s} | beta={str(row['beta'])[:8]:8s} | S~{row['S_places_scaling']:10s} | a_eq={str(row['a_eq_lP'])[:8]:8s}")

OUT['table'] = results_table
with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("\nSaved results.json successfully.")
