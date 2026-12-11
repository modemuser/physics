"""B3 WhichCountIsTheEntropy: five counts on the shell, mass bookkeeping, Legendre pair, Boltzmann weights, Tolman vs dM/dS."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import lgamma, log, pi, sqrt, exp
import sympy as sp

OUT = {}
M, a, B, k = sp.symbols('M a B k', positive=True)
beta_val = 8.0 / sqrt(3.0)
L_cube = 8

# Exact shell-k places from run 1894 (p = 2)
rho = sp.Symbol('rho', positive=True)
u = M / (2 * rho)
psi = 1 + u
rho_k = M / 2 * B / (B - 2 * k)
f_area = sp.expand(4 * sp.pi * rho**2 * psi**2)
F_area = sp.integrate(f_area, rho)
Pk_expr = sp.simplify((L_cube / a**3) * (F_area.subs(rho, rho_k.subs(k, k + 1)) - F_area.subs(rho, rho_k)))
print("Exact Pk(M, a, B, k) =", Pk_expr)
OUT['Pk_exact'] = str(Pk_expr)

# Large-M asymptotic with B = beta * M / a
beta_sym = sp.Symbol('beta', positive=True)
Pk_asymp = sp.simplify(sp.limit(Pk_expr.subs(B, beta_sym * M / a) / M**2, M, sp.oo)) * M**2
print("Asymptotic Pk(B = beta*M/a) =", Pk_asymp, "-> for beta=8/sqrt(3):", sp.simplify(Pk_asymp.subs(beta_sym, 8 / sp.sqrt(3))))
OUT['Pk_asymp'] = str(Pk_asymp)

def Pk_num(Mv, Bv, kv, av=1.0):
    return float(Pk_expr.subs({M: Mv, B: Bv, k: kv, a: av}))

def slope(vals_x, vals_y):
    return math.log(vals_y[-1] / vals_y[0]) / math.log(vals_x[-1] / vals_x[0])

# 1. Five counts on shell k=1 (innermost non-full shell, Q = B - 1) and k=0 (Q = B)
Ms = [100.0, 1000.0, 10000.0]
counts_table = []
for kv in (0, 1, 2):
    series = {name: [] for name in ('places', 'bits', 'empties', 'arrangements', 'marks_fed')}
    for Mv in Ms:
        Bv = beta_val * Mv
        Pk = Pk_num(Mv, Bv, kv)
        Qk = Bv - kv
        series['places'].append(Pk)
        series['bits'].append(Pk * Qk)
        series['empties'].append(Pk * kv)
        if kv == 0:
            series['arrangements'].append(0.0)
        else:
            lnC = lgamma(Bv + 1.0) - lgamma(kv + 1.0) - lgamma(Bv - kv + 1.0)
            series['arrangements'].append(Pk * lnC)
        series['marks_fed'].append(Mv)  # proportional to M at fixed mu (1 mark adds mu to M)
    print(f"\n=== Shell k={kv} (B = (8/sqrt(3)) M/a, a=1) ===")
    for name in ('places', 'bits', 'empties', 'arrangements', 'marks_fed'):
        v0, v1, v2 = series[name]
        if v0 > 0 and v2 > 0:
            sc = slope(Ms, series[name])
            # Also effective M-exponent vs ln M
            sc_high = math.log(v2 / v1) / math.log(Ms[2] / Ms[1])
            print(f"  {name:14s}: M=100 -> {v0:12.4e} | M=1e4 -> {v2:12.4e} | exp={sc:.4f} (high={sc_high:.4f})")
            counts_table.append({'k': kv, 'count': name, 'val_100': v0, 'val_1e4': v2, 'exp_100_1e4': sc, 'exp_1e3_1e4': sc_high})
        else:
            print(f"  {name:14s}: 0 identically")
            counts_table.append({'k': kv, 'count': name, 'val_100': 0.0, 'val_1e4': 0.0, 'exp_100_1e4': None, 'exp_1e3_1e4': None})

OUT['five_counts'] = counts_table

# 2. Mass bookkeeping: sum E_inf = sum N * E_loc on shell k=1
# N_k = k / (B - k).
# Test over (a) places P_1 and (b) bits present P_1 * Q_1, with E_loc in {1 (tick), 1/B, m_angle=0.3}
print("\n=== Mass bookkeeping sum E_inf = N * E_loc on shell k=1 (a=1) ===")
bookkeeping = []
for Mv in Ms:
    Bv = beta_val * Mv
    P1 = Pk_num(Mv, Bv, 1)
    Q1 = Bv - 1.0
    N1 = 1.0 / (Bv - 1.0)
    row = {
        'M': Mv,
        'places_x_N_x_1': P1 * N1 * 1.0,             # ~ (3 pi / 2) * M
        'places_x_N_x_1_over_M': (P1 * N1) / Mv,
        'bits_x_N_x_1': P1 * Q1 * N1 * 1.0,          # = 1 * P1 ~ M^2
        'bits_x_N_x_1_over_B': P1 * Q1 * N1 / Bv,    # = P1 / B ~ M^1
        'bits_x_N_x_1_over_B_over_M': (P1 * Q1 * N1 / Bv) / Mv,
        'places_x_N_x_m03': P1 * N1 * 0.3,
    }
    bookkeeping.append(row)
    print(f"  M={Mv:7.1f} | sum_places(N*1)/M = {row['places_x_N_x_1_over_M']:.6f} (exact 3pi/2={1.5*pi:.6f}) | "
          f"sum_bits(N*1) = {row['bits_x_N_x_1']:.4e} (~M^2) | "
          f"sum_bits(N*(1/B))/M = {row['bits_x_N_x_1_over_B_over_M']:.6f}")
OUT['bookkeeping'] = bookkeeping

# 3. Legendre pair B*H(Q/B) = Q*ln(N) - B*ln(alpha) evaluated on shells k=1,2,3
print("\n=== Legendre pair on shells k=1, 2, 3 (M=1000, B=4618.802) ===")
Bv = beta_val * 1000.0
legendre = []
for kv in (1, 2, 3):
    Qk = Bv - kv
    ak = kv / Bv
    wk = Qk / Bv
    Nk = ak / wk
    BH = -Qk * log(wk) - kv * log(ak)
    rhs = Qk * log(Nk) - Bv * log(ak)
    lnC = lgamma(Bv + 1.0) - lgamma(kv + 1.0) - lgamma(Qk + 1.0)
    row = {
        'k': kv, 'B': Bv, 'Q': Qk, 'N': Nk,
        'BH': BH, 'Q_lnN_minus_B_lna': rhs, 'diff_identity': abs(BH - rhs),
        'ln_binom': lnC, 'stirling_gap_BH_minus_lnC': BH - lnC,
        'lnC_approx': kv * (log(Bv / kv) + 1.0)
    }
    legendre.append(row)
    print(f"  k={kv} | N={Nk:.3e} | B*H={BH:.6f} | QlnN - Blna={rhs:.6f} (err={abs(BH-rhs):.2e}) | ln C(B,k)={lnC:.6f}")
OUT['legendre'] = legendre

# 4. Two Boltzmann weights exp(-f*N) vs N^q, and Tolman temperature vs dM/dS
# Lambert W(1) = 0.5671432904097838
W1 = 0.567143290409783873
print(f"\n=== Two Boltzmann weights & Tolman vs dM/dS (W(1) = {W1:.6f}) ===")
tolman_rows = []
for Mv in (10.0, 100.0, 1000.0, 1e4, 1e6):
    Bv = beta_val * Mv
    N1 = 1.0 / (Bv - 1.0)
    # Ratio of arrangements removing 1 bit: C(B, Q-1) / C(B, Q) = Q / (B - Q + 1) = (B-1)/2 vs N^{-1} = B-1
    # Wait: adding 1 bit (Q -> Q+1) vs removing 1 bit (Q -> Q-1) for general k=10:
    # At shell k=10, C(B, B-10-1)/C(B, B-10) = (B-10)/11, whereas N = 10/(B-10), so 1/N = (B-10)/10 (power law N^{-1}!)
    # Compare exp(-f*N1) vs N1^q at f=q=1:
    w_exp = exp(-N1)
    w_pow = N1
    # Crowd Tolman far temperature (E_loc = 1 per bit): |T_far_crowd| = N1 / |ln N1| = 1 / ((B-1) ln(B-1))
    T_far_crowd = N1 / log(Bv - 1.0)
    # T_dM/dS for places (P1 ~ 4 sqrt(3) pi M^2): T_places = dM/dP1 = 1 / (8 sqrt(3) pi M)
    T_places = 1.0 / (8.0 * sqrt(3.0) * pi * Mv)
    # T_dM/dS for arrangements S_arr = P1 * ln(B): dS_arr/dM = 4 sqrt(3) pi * (2 M ln B + M)
    dS_arr_dM = 4.0 * sqrt(3.0) * pi * (2.0 * Mv * log(Bv) + Mv)
    T_arr = 1.0 / dS_arr_dM
    # Hawking 1 / (8 pi M)
    T_H = 1.0 / (8.0 * pi * Mv)
    row = {
        'M': Mv, 'B': Bv, 'N1': N1,
        'exp_minus_N1': w_exp, 'N1_pow_1': w_pow,
        'T_far_crowd': T_far_crowd,
        'T_places': T_places,
        'T_arr': T_arr,
        'T_H': T_H,
        'T_far_crowd_over_T_places': T_far_crowd / T_places,
        'T_far_crowd_over_T_arr': T_far_crowd / T_arr,
        'T_far_crowd_over_TH': T_far_crowd / T_H,
    }
    tolman_rows.append(row)
    print(f"  M={Mv:8.1f} | T_crowd/T_places={row['T_far_crowd_over_T_places']:.4f} (~1/lnM) | "
          f"T_crowd/T_arr={row['T_far_crowd_over_T_arr']:.4f} (const -> {64*pi/(beta_val**2):.4f}) | "
          f"T_crowd/T_H={row['T_far_crowd_over_TH']:.4f}")

OUT['tolman_vs_dMdS'] = tolman_rows
OUT['const_ratio_Tcrowd_over_Tarr'] = 64.0 * pi / (beta_val**2)
OUT['lambert_W1'] = W1

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
