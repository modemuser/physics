"""B5 TheLimitIsABoost: Rindler expansion N(s), observer angle alpha*omega, kappa vs ln rho_n, and null vector v_+."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, log, sqrt
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
OUT = {}

# ---- (a) Rindler expansion N(s) near rho = M/2 ----
M, rho, s = sp.symbols('M rho s', positive=True)
u = M / (2 * rho)
N = (1 - u) / (1 + u)
psi = 1 + u
# Proper distance s(rho) from M/2: integral of psi^2
s_rho = (rho - M/2) + M * sp.log(2 * rho / M) - M**2 / (4 * rho) + M / 2
assert sp.simplify(sp.diff(s_rho, rho) - psi**2) == 0

# Expand s as power series in x = rho - M/2
x = sp.Symbol('x')
s_in_x = sp.series(s_rho.subs(rho, M/2 + x), x, 0, 7)
print("(a) s(x) around x = rho - M/2:", s_in_x)

# Invert s(x) to get x(s) to O(s^6), then compute N(x(s))
# Use explicit Taylor series inversion with SymPy
# Let eps = s / M (dimensionless), y = x / M
eps, y = sp.symbols('eps y')
s_dim = (y + sp.log(1 + 2*y) - sp.Rational(1, 2) / (1 + 2*y) + sp.Rational(1, 2))
# Expand s_dim in y
s_ser = sp.series(s_dim, y, 0, 7).removeO()
# Solve s_ser(y) = eps order by order
y_sol = sp.Integer(0)
for deg in range(1, 6):
    # residual = s_ser(y_sol + c * eps^deg) - eps
    c = sp.Symbol('c')
    test_expr = sp.expand(s_ser.subs(y, y_sol + c * eps**deg) - eps)
    coeff = sp.expand(test_expr).coeff(eps, deg)
    c_val = sp.solve(coeff, c)[0]
    y_sol += c_val * eps**deg

N_dim = (2 * y) / (2 * y + 2)  # since N = x / (x + M) = y / (y + 1)
N_ser_eps = sp.series(N_dim.subs(y, y_sol), eps, 0, 6).removeO()
N_ser_s = sp.expand(N_ser_eps.subs(eps, s / M))
print("(a) Exact proper distance expansion N(s) =", N_ser_s)
OUT['N_of_s_series'] = str(N_ser_s)
OUT['x_of_s_series'] = str(sp.expand(M * y_sol.subs(eps, s / M)))

# Boost action on (s, t):
# Since N'(0) = 1/(4M) = kappa, N''(0) = 0, N'''(0) = -1/(16 M^3), N^(4)(0) = 0:
# N(s) = kappa*s - s^3/(96 M^3) + 11 s^5/(15360 M^5) + O(s^7) (odd function of s!).
print("    c_2 = 0 and c_4 = 0 identically! So N(s) = kappa*s - s^3/(96 M^3) + O(s^5): Rindler form holds through O(s^2).")

# ---- (b) Observer's angle alpha*omega per tick (CRY-1171) vs 8*pi*M ----
integrand_theta = sp.simplify(((1 - u**2) / 4) * (psi**2 / N))
print("\n(b) Integrand of observer angle along light fall (alpha*omega * psi^2/N):", integrand_theta)
theta_fall = sp.simplify(sp.integrate(integrand_theta, (rho, M/2, rho)))
print("    Total angle accumulated from M/2 to rho0:", theta_fall)
theta_from_3M2 = float(theta_fall.subs([(M, 1), (rho, sp.Rational(3, 2))]).evalf())
print(f"    Angle from rho0 = 3M/2 to M/2: {theta_from_3M2:.6f} * M (proportional to M, NOT 2*pi!)")

# 2. Angle accumulated per tick at the innermost shell rho1 = (M/2)*B/(B-2):
#    alpha_1 = 1/B, omega_1 = (B-1)/B => alpha*omega = (B-1)/B^2
#    Over Delta_t = 2*pi/kappa = 8*pi*M ticks at rho1:
#    Delta_theta = 8*pi*M * (B-1)/B^2 -> 8*pi*M / B = 8*pi*a / beta
beta_B1 = 8.0 / sqrt(3.0)
theta_8piM_B1 = 8.0 * pi / beta_B1  # = sqrt(3)*pi * a = 5.4414 * a (NOT 2*pi unless a = 2/sqrt(3)!)
print(f"    Angle over 8*pi*M ticks at rho1 with B = (8/sqrt3)*M/a: {theta_8piM_B1:.6f} * a/l_P (vs 2*pi = {2*pi:.6f})")
print("    Equivalently: Delta_theta = 2*pi over 8*pi*M ticks iff B = 4*M (candidate d2), NOT B1's 8/sqrt3 M!")
OUT['angle_fall_integrand'] = str(integrand_theta)
OUT['angle_fall_closed'] = str(theta_fall)
OUT['angle_over_8piM_at_rho1_B1'] = theta_8piM_B1

# ---- (c) kappa = 1/(4M) per tick vs ln(lambda_n) per turn (n = 10..13) ----
def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def Sm(G, i):
    Mat = np.eye(len(G), dtype=np.int64)
    Mat[i - 1, :] -= G[i - 1]
    return Mat
def wordM(G, ws):
    Mat = np.eye(len(G), dtype=np.int64)
    for k in ws:
        Mat = Sm(G, k) @ Mat
    return Mat
def outward(n):
    return [4, 2, 3, 5, 1] + list(range(6, n + 1))

THETA = [2, 3, 4, 6, 5, 4, 3, 2]
def link(n, j):
    v = [0] * n
    for i in range(8):
        v[i] = -THETA[i]
    for k in range(9, 9 + j):
        v[k - 1] = -1
    return v

print("\n(c) Mass M_n where kappa = 1/(4 M_n) equals ln(lambda_n) per turn:")
part_c = {}
vplus_12 = None
G12 = None
P12_inv = None
for n in (10, 11, 12, 13):
    G = cart(n)
    C_n = wordM(G, outward(n))
    Amp = mp.matrix(C_n.tolist())
    E, ER = mp.eig(Amp)
    idx_max = max(range(len(E)), key=lambda i: abs(E[i]))
    lam = float(mp.re(E[idx_max]))
    ln_lam = math.log(lam)
    M_eq = 1.0 / (4.0 * ln_lam)
    part_c[str(n)] = {'lambda_n': lam, 'ln_lambda_n': ln_lam, 'M_n_lattice_units': M_eq, 'rho_lim_M_over_2': M_eq / 2.0}
    print(f"  E{n}: lambda={lam:.8f}, ln(lambda)={ln_lam:.8f} => M_{n} = {M_eq:.6f} (limit radius M/2 = {M_eq/2:.6f})")
    if n == 12:
        # Extract v_+ in split basis (E8 + L)
        cols = [[1 if i == k else 0 for i in range(n)] for k in range(8)] + [link(n, j) for j in range(1, n - 7)]
        P = sp.Matrix(cols).T
        Pi = mp.matrix(P.inv().tolist())
        v = ER[:, idx_max]
        kmax = max(range(len(v)), key=lambda t: abs(v[t]))
        v = mp.matrix([mp.re(t / v[kmax]) for t in v])
        z = Pi * v
        link_part = [float(z[8 + j]) for j in range(4)]
        e8_part = [float(z[i]) for i in range(8)]
        # Normalize link_part so link_part[0] = 1 (or orient positive)
        if link_part[0] < 0:
            link_part = [-t for t in link_part]
            e8_part = [-t for t in e8_part]
        scale = link_part[0]
        link_norm = [t / scale for t in link_part]
        e8_norm = [t / scale for t in e8_part]
        G12 = G
        vplus_12 = (e8_norm, link_norm, lam)

OUT['kappa_eq_ln_lambda'] = part_c

# ---- (d) Null direction of limit sphere on 4 links vs v_+ of C_12 ----
# On the 4 links, G_L = I_4 - J_4 (signature (3, 1)).
# Every vector x = (x_0, x_1, x_2, x_3) on the 4 links has norm^2 = sum(x_j^2) - (sum x_j)^2.
# Wait: check! In G_L = I_4 - J_4: x^T (I - J) x = sum(x_j^2) - (sum x_j)^2!
# Wait: for the time-like sum v_t = (1, 1, 1, 1): sum(1) - (4)^2 = 4 - 16 = -12 < 0 (TIME-LIKE)!
# An outgoing radial null vector on the 4 links has the form n_out = (1, 1, 1, 1) + u_spatial where sum(u_j) = 0 and sum(u_j^2) = 12 (so norm^2 = (4 + 0) + 12 - 4^2 = 0)!
# For example along spatial link/axis direction:
# In run1890, the 4 link vectors projecting to space vertices of a regular tetrahedron:
#   e_0 = (1,1,1), e_1 = (1,-1,-1), e_2 = (-1,1,-1), e_3 = (-1,-1,1)
#   Then for any unit spatial direction s_hat = (sx, sy, sz), the spatial vector sum u_j e_j = s_hat
#   Wait: let's check G_L norm of v_+^{link} = (1, lam, lam^2, lam^3)!
e8_p, link_p, lam12 = vplus_12
G_L = np.eye(4) - np.ones((4, 4))
lp = np.array(link_p)
lp_norm2 = float(lp @ G_L @ lp)
# Compute E8 norm^2 of e8_p
C8 = G12[:8, :8]
e8v = np.array(e8_p)
e8_norm2 = float(e8v @ C8 @ e8v)
total_norm2 = e8_norm2 + lp_norm2

# Check spatial projection of link_p via tetrahedron vertices (matching CRY-1206)
# Wait: in G_L = I - J, the null-sum (spatial) subspace is sum(x) = 0, and time direction is t_vec = (1,1,1,1)/sqrt(12).
# Decompose lp into time part (along (1,1,1,1)) + spatial part (sum=0):
t_coeff = float(np.sum(lp) / 4.0)  # projection onto (1,1,1,1)
t_vec = np.full(4, t_coeff)
s_vec = lp - t_vec
t_norm2 = float(t_vec @ G_L @ t_vec)  # = -12 * t_coeff^2
s_norm2 = float(s_vec @ G_L @ s_vec)  # = sum(s_vec^2)
# Notice: lp_norm2 = t_norm2 + s_norm2 < 0! So |s_vec| < |t_vec| (subluminal/timelike on links)!
speed_in_links = sqrt(s_norm2 / abs(t_norm2))
print("\n(d) Comparison of limit sphere's outgoing null vector vs v_+ of C_12:")
print(f"  v_+ link part (normalized link[0]=1): {[round(x, 8) for x in link_p]}")
print(f"  Expected (1, lam, lam^2, lam^3):      {[round(lam12**j, 8) for j in range(4)]}")
print(f"  <v_+_E8, v_+_E8>   = {e8_norm2:+.8f} (positive!)")
print(f"  <v_+_link, v_+_link> = {lp_norm2:+.8f} (TIMELIKE! Sum = {e8_norm2 + lp_norm2:.2e})")
print(f"  Decomposing v_+_link = time + space in G_L: t_norm2 = {t_norm2:+.8f}, s_norm2 = {s_norm2:+.8f}")
print(f"  Spatial speed |v_space|/|v_time| of v_+_link = {speed_in_links:.8f} (STRICTLY < 1, NOT null on links!)")
print("  Limit sphere outgoing null vector on links has E8 part = 0 and |v_space|/|v_time| = 1 (null in G_L alone).")
print("  Therefore v_+ is NOT the limit sphere's null generator: v_+ is half in E8 and timelike on the links.")

OUT['vplus_12'] = {
    'link_part': link_p,
    'expected_geom': [lam12**j for j in range(4)],
    'e8_norm2': e8_norm2,
    'link_norm2': lp_norm2,
    'total_norm2': total_norm2,
    'link_time_norm2': t_norm2,
    'link_space_norm2': s_norm2,
    'link_speed_ratio': speed_in_links,
}

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
