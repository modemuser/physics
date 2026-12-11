"""Independent verification of CRY-859 parts (a), (b), and (c).
Does NOT import anything from sims/run1791/.
"""
import json
import sympy as sp
import mpmath as mp

mp.mp.dps = 35
results = {}

print("=" * 70)
print("PART (a): One-body Reissner-Nordstrom (full symbolic 4D spherical + Cartesian)")
print("=" * 70)

# 1. Symbolic 4D isotropic spherical coordinates (t, rho, th, ph)
t, rho, th, ph = sp.symbols('t rho theta phi', positive=True)
M, Q = sp.symbols('M Q', real=True)
X_sph = [t, rho, th, ph]

u_s = M / (2 * rho)
tau_s = Q / (2 * rho)
psi2_s = (1 + u_s)**2 - tau_s**2
N_s = (1 - u_s**2 + tau_s**2) / psi2_s
At_s = 2 * tau_s / psi2_s

g_sph = sp.diag(
    -N_s**2,
    psi2_s**2,
    psi2_s**2 * rho**2,
    psi2_s**2 * rho**2 * sp.sin(th)**2
)
gi_sph = g_sph.inv()

def christoffel_4d(g, gi, coords):
    n = 4
    G = [[[sp.Integer(0)] * n for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(b, n):
                val = sp.Rational(1, 2) * sum(
                    gi[a, d] * (sp.diff(g[d, b], coords[c])
                                + sp.diff(g[d, c], coords[b])
                                - sp.diff(g[b, c], coords[d]))
                    for d in range(n)
                )
                val = sp.simplify(val)
                G[a][b][c] = val
                G[a][c][b] = val
    return G

def ricci_4d(Gm, coords):
    n = 4
    R = sp.zeros(n)
    for b in range(n):
        for c in range(b, n):
            val = (sum(sp.diff(Gm[a][b][c], coords[a]) for a in range(n))
                   - sum(sp.diff(Gm[a][b][a], coords[c]) for a in range(n))
                   + sum(Gm[a][a][d] * Gm[d][b][c] for a in range(n) for d in range(n))
                   - sum(Gm[a][c][d] * Gm[d][b][a] for a in range(n) for d in range(n)))
            val = sp.simplify(val)
            R[b, c] = val
            R[c, b] = val
    return R

Gm_sph = christoffel_4d(g_sph, gi_sph, X_sph)
Ric_sph = ricci_4d(Gm_sph, X_sph)
Rs_sph = sp.simplify(sum(gi_sph[a, b] * Ric_sph[a, b] for a in range(4) for b in range(4)))
Ein_sph = sp.Matrix(4, 4, lambda a, b: sp.simplify(Ric_sph[a, b] - Rs_sph * g_sph[a, b] / 2))

A_sph = [At_s, sp.Integer(0), sp.Integer(0), sp.Integer(0)]
F_sph = sp.Matrix(4, 4, lambda a, b: sp.simplify(sp.diff(A_sph[b], X_sph[a]) - sp.diff(A_sph[a], X_sph[b])))
Fup_sph = sp.Matrix(4, 4, lambda a, b: sp.simplify(sum(gi_sph[a, m] * F_sph[m, n] * gi_sph[n, b] for m in range(4) for n in range(4))))
F2_sph = sp.simplify(sum(F_sph[a, b] * Fup_sph[a, b] for a in range(4) for b in range(4)))

# Gaussian units: G = 1, T_{mu nu} = (F_{mu a} F_nu^a - 1/4 g_{mu nu} F^2) / (4 pi)
# Equivalently 8 pi T_{mu nu} = 2 (F_{mu a} F_nu^a - 1/4 g_{mu nu} F^2)
EightPiT_sph = sp.Matrix(4, 4, lambda m, n: sp.simplify(
    2 * (sum(F_sph[m, a] * F_sph[n, b] * gi_sph[a, b] for a in range(4) for b in range(4))
         - g_sph[m, n] * F2_sph / 4)
))

res_sph = [[sp.simplify(Ein_sph[a, b] - EightPiT_sph[a, b]) for b in range(4)] for a in range(4)]
all_zero_sph = all(res_sph[a][b] == 0 for a in range(4) for b in range(4))

sqrt_neg_g_sph = sp.simplify(N_s * psi2_s**3 * rho**2 * sp.sin(th))
maxw_sph = [sp.simplify(sum(sp.diff(sqrt_neg_g_sph * Fup_sph[a, b], X_sph[a]) for a in range(4)) / sqrt_neg_g_sph) for b in range(4)]
all_maxw_zero_sph = all(m == 0 for m in maxw_sph)

R_areal = rho * psi2_s
id_N2 = sp.simplify(N_s**2 - (1 - 2 * M / R_areal + Q**2 / R_areal**2))
id_At = sp.simplify(At_s - Q / R_areal)
id_1N = sp.simplify((1 + N_s) * psi2_s - 2 * (1 + u_s))
id_Ric_scalar = Rs_sph  # traceless EM stress => R = 0

print("All 16 Einstein-Maxwell components zero symbolically (4D spherical):", all_zero_sph)
print("All 4 Maxwell equations nabla_mu F^{mu nu} = 0 symbolically:", all_maxw_zero_sph)
print("Ricci scalar R =", id_Ric_scalar)
print("N^2 - (1 - 2M/R + Q^2/R^2) =", id_N2)
print("A_t - Q/R =", id_At)
print("(1 + N)*psi^2 - 2*(1 + u) =", id_1N)

assert all_zero_sph and all_maxw_zero_sph
assert id_Ric_scalar == 0 and id_N2 == 0 and id_At == 0 and id_1N == 0

results['a'] = {
    'spherical_16_components_zero': all_zero_sph,
    'spherical_4_maxwell_zero': all_maxw_zero_sph,
    'ricci_scalar': str(id_Ric_scalar),
    'N2_identity_residual': str(id_N2),
    'At_identity_residual': str(id_At),
    'one_plus_N_psi2_residual': str(id_1N),
}

print("\n" + "=" * 70)
print("PART (b): Flat-space Maxwell stress tensor flux between two charges")
print("=" * 70)

# Analytic radial integral on plane z = z0 for charges at z = -a, +a (d = 2a)
s, z0, a, Q1, Q2 = sp.symbols('s z0 a Q1 Q2', real=True)
assume_pos = (a > 0, s >= 0)
Rmax = sp.Symbol('Rmax', positive=True)
dz1 = z0 + a
dz2 = z0 - a
r1 = sp.sqrt(s**2 + dz1**2)
r2 = sp.sqrt(s**2 + dz2**2)

phi_b = Q1 / r1 + Q2 / r2
# Cylindrical symmetry: E_s = -d phi/ds, E_z = -d phi/dz0
Es = -sp.diff(phi_b, s)
Ez = -sp.diff(phi_b, z0)
# T_{zz} = (E_x^2 + E_y^2 - E_z^2)/(8 pi) = (E_s^2 - E_z^2)/(8 pi)
integrand_b = sp.simplify(2 * sp.pi * s * (Es**2 - Ez**2) / (8 * sp.pi))

# Closed-form antiderivative for Maxwell stress radial integral:
# Self term: d/ds [ -Q_i^2 * s^2 / (8 * r_i^4) ] = Q_i^2 * s * (s^2 - dz_i^2) / (4 * r_i^6)
# Cross term: d/ds [ Q1*Q2*(s^2 + dz1*dz2) / (2 * (2*a)^2 * r1 * r2) ] = Q1*Q2 * s * (s^2 - dz1*dz2) / (2 * r1^3 * r2^3)
antideriv_b = (
    -Q1**2 * s**2 / (8 * r1**4)
    - Q2**2 * s**2 / (8 * r2**4)
    + Q1 * Q2 * (s**2 + dz1 * dz2) / (2 * (2 * a)**2 * r1 * r2)
)
# Verify derivative matches integrand identically
assert sp.simplify(sp.diff(antideriv_b, s) - integrand_b) == 0

# Evaluate limits for z0 in (-a, +a) vs z0 > a and z0 < -a
flux_between = sp.limit(antideriv_b.subs({a: 1, z0: sp.Rational(1, 3)}), s, sp.oo) - antideriv_b.subs({a: 1, z0: sp.Rational(1, 3), s: 0})
flux_above = sp.limit(antideriv_b.subs({a: 1, z0: 2}), s, sp.oo) - antideriv_b.subs({a: 1, z0: 2, s: 0})
flux_below = sp.limit(antideriv_b.subs({a: 1, z0: -2}), s, sp.oo) - antideriv_b.subs({a: 1, z0: -2, s: 0})
print("Symbolic flux (a=1, d=2) at z0=1/3 (between):", sp.simplify(flux_between), "expected Q1*Q2/4")
print("Symbolic flux (a=1, d=2) at z0=2 (above both):", sp.simplify(flux_above))
print("Symbolic flux (a=1, d=2) at z0=-2 (below both):", sp.simplify(flux_below))

# Check finite-Rmax asymptotic expansion at z0 = 0
asymp_Rmax = sp.series(
    (antideriv_b.subs({a: 1, z0: 0, s: Rmax}) - antideriv_b.subs({a: 1, z0: 0, s: 0})),
    Rmax, sp.oo, 5
)
print("Finite-cutoff Rmax expansion at z0=0, d=2:", asymp_Rmax)

# 35-digit mpmath numeric check across planes, opposite charges, and cutoffs
def maxwell_flux_num(q1, q2, z0_val, a_val=1.0, R_cut=None):
    q1, q2, z0v, av = mp.mpf(q1), mp.mpf(q2), mp.mpf(z0_val), mp.mpf(a_val)
    dz1v, dz2v = z0v + av, z0v - av
    def f(sv):
        r1v = mp.sqrt(sv**2 + dz1v**2)
        r2v = mp.sqrt(sv**2 + dz2v**2)
        Esv = q1 * sv / r1v**3 + q2 * sv / r2v**3
        Ezv = q1 * dz1v / r1v**3 + q2 * dz2v / r2v**3
        # 2 pi s * (E_s^2 - E_z^2) / (8 pi) = s * (E_s^2 - E_z^2) / 4
        return sv * (Esv**2 - Ezv**2) / 4
    if R_cut is None:
        return mp.quad(f, [0, 0.5, 2, 10, 50, mp.inf])
    return mp.quad(f, [0, 0.5, 2, 10, mp.mpf(R_cut)])

b_checks = {}
for label, (q1, q2) in [('like (0.3, 0.7)', ('0.3', '0.7')), ('opposite (0.3, -0.7)', ('0.3', '-0.7'))]:
    expected = mp.mpf(q1) * mp.mpf(q2) / 4
    for z_val in ('0', '-0.5', '0.4', '0.99', '2.0'):
        fl = maxwell_flux_num(q1, q2, z_val)
        exp_val = expected if abs(float(z_val)) < 1.0 else mp.mpf(0)
        diff = abs(fl - exp_val)
        print(f"  {label}, z0={z_val}: flux={mp.nstr(fl, 25)}, expected={mp.nstr(exp_val, 10)}, |diff|={mp.nstr(diff, 4)}")
        b_checks[f"{label}_z={z_val}"] = {'flux': mp.nstr(fl, 28), 'expected': mp.nstr(exp_val, 15), 'diff': mp.nstr(diff, 5)}

cutoffs = {}
for Rc in (10, 50, 200, 1000):
    fl = maxwell_flux_num('0.3', '0.7', '0', R_cut=Rc)
    err = fl - mp.mpf('0.0525')
    print(f"  Cutoff Rmax={Rc}: flux={mp.nstr(fl, 15)}, err={mp.nstr(err, 6)}, err*Rmax^2={mp.nstr(err * Rc**2, 6)}")
    cutoffs[str(Rc)] = {'flux': mp.nstr(fl, 18), 'err': mp.nstr(err, 6)}

# Also check gravitational J_{zz} and its split -4 S_{zz}(u) + 2(u u_{zz} - u_z^2)
u_b = (Q1 / (2 * r1) + Q2 / (2 * r2))  # here Q1, Q2 stand in for M1, M2
u_s = sp.diff(u_b, s)
u_z = sp.diff(u_b, z0)
u_zz = sp.diff(u_b, z0, 2)
# J_{zz} = 2*(u*u_zz - 3*u_z^2 + u_s^2 + u_z^2) = 2*(u*u_zz - 2*u_z^2 + u_s^2)
J_zz_b = sp.simplify(2 * (u_b * u_zz - 3 * u_z**2 + u_s**2 + u_z**2))
S_part_b = sp.simplify(-4 * (u_z**2 - (u_s**2 + u_z**2) / 2))
R_part_b = sp.simplify(2 * (u_b * u_zz - u_z**2))
assert sp.simplify(J_zz_b - S_part_b - R_part_b) == 0
# Notice S_part_b = -4 * (u_z^2 - |grad u|^2/2) = 2 * (u_s^2 - u_z^2) where u = Q1/(2r1) + Q2/(2r2)
# So 2*pi*s * S_part_b / (8*pi) = (1/2) * (integrand_b with Q -> Q/2? Wait: u has factor 1/2, and S has factor 2 instead of 1/4:
# 2*pi*s*S_part_b/(8*pi) = s*(u_s^2 - u_z^2)/2 = (1/2) * [ s*(E_s^2 - E_z^2)/4 ]!
anti_S = sp.Rational(1, 2) * antideriv_b
fl_S = sp.simplify(sp.limit(anti_S.subs({a: 1, z0: sp.Rational(1, 3)}), s, sp.oo) - anti_S.subs({a: 1, z0: sp.Rational(1, 3), s: 0}))
anti_R = -s * u_b * u_s / 2 + anti_S
# Verify derivatives at rational test point (symbolic cross-check)
pt_b = {a: 1, z0: sp.Rational(1, 3), Q1: sp.Rational(3, 10), Q2: sp.Rational(7, 10), s: sp.Rational(5, 7)}
assert sp.simplify((sp.diff(anti_S, s) - 2 * sp.pi * s * S_part_b / (8 * sp.pi)).subs(pt_b)) == 0
assert sp.simplify((sp.diff(anti_R, s) - 2 * sp.pi * s * R_part_b / (8 * sp.pi)).subs(pt_b)) == 0
fl_R = sp.simplify(sp.limit(anti_R.subs({a: 1, z0: sp.Rational(1, 3)}), s, sp.oo) - anti_R.subs({a: 1, z0: sp.Rational(1, 3), s: 0}))
print("Symbolic J split at z0=1/3, d=2: S_part flux =", fl_S, ", R_part flux =", fl_R)
assert sp.simplify(fl_S - Q1 * Q2 / 8) == 0 and sp.simplify(fl_R - Q1 * Q2 / 8) == 0

results['b'] = {
    'symbolic_between': str(sp.simplify(flux_between)),
    'symbolic_above': str(sp.simplify(flux_above)),
    'symbolic_below': str(sp.simplify(flux_below)),
    'asymp_Rmax': str(asymp_Rmax),
    'checks': b_checks,
    'cutoffs': cutoffs,
    'J_split_S': str(fl_S),
    'J_split_R': str(fl_R),
}

print("\n" + "=" * 70)
print("PART (c): Two-body Einstein-Maxwell (symbolic tensor identities + 35-digit check)")
print("=" * 70)

# Symbolic derivation for arbitrary functions u(x,y,z), tau(x,y,z) of metric -N^2 dt^2 + P^2 (dx^2+dy^2+dz^2)
# where P = psi^2 = (1+u)^2 - tau^2, N = (1 - u^2 + tau^2)/P, A_t = 2*tau/P
x, y, z = sp.symbols('x y z', real=True)
C3 = [x, y, z]
uf = sp.Function('u')(x, y, z)
tf = sp.Function('tau')(x, y, z)

# First, verify the 3+1 static reduction against full 4D Einstein-Maxwell at a generic numeric point!
# For arbitrary P(x,y,z), N(x,y,z), A_t(x,y,z):
# Let's express Ricci tensor of conformal flat metric g_{ij} = P^2 delta_{ij} cleanly via conformal transformation:
# With P = exp(sigma) or directly:
# For g_{ij} = psi^4 delta_{ij} = P^2 delta_{ij}:
# Recall for g_{ij} = Omega^2 delta_{ij} (here Omega = P):
# Gamma^k_{ij} = (delta^k_i d_j P + delta^k_j d_i P - delta_{ij} d^k P) / P
# R_{ij}(g) = -(d_i d_j P)/P + 2 (d_i P)(d_j P)/P^2 - delta_{ij} (Lap P / P)
# Let's verify this textbook conformal formula in 3D explicitly by building Gamma and Ricci on symbolic functions P, N, At!
Pf = sp.Function('P')(x, y, z)
Nf = sp.Function('N')(x, y, z)
Af = sp.Function('At')(x, y, z)

# Build 4D metric in terms of Pf, Nf, Af (symbolic functions, quick 4D derivatives!)
X4 = [t, x, y, z]
g4_sym = sp.diag(-Nf**2, Pf**2, Pf**2, Pf**2)
gi4_sym = sp.diag(-1 / Nf**2, 1 / Pf**2, 1 / Pf**2, 1 / Pf**2)
Gm4_sym = christoffel_4d(g4_sym, gi4_sym, X4)
Ric4_sym = ricci_4d(Gm4_sym, X4)
Rs4_sym = sp.simplify(sum(gi4_sym[a, b] * Ric4_sym[a, b] for a in range(4) for b in range(4)))
Ein4_sym = sp.Matrix(4, 4, lambda a, b: sp.simplify(Ric4_sym[a, b] - Rs4_sym * g4_sym[a, b] / 2))

A4_sym = [Af, 0, 0, 0]
F4_sym = sp.Matrix(4, 4, lambda a, b: sp.diff(A4_sym[b], X4[a]) - sp.diff(A4_sym[a], X4[b]))
F4up_sym = sp.Matrix(4, 4, lambda a, b: sp.simplify(sum(gi4_sym[a, m] * F4_sym[m, n] * gi4_sym[n, b] for m in range(4) for n in range(4))))
F4_2 = sp.simplify(sum(F4_sym[a, b] * F4up_sym[a, b] for a in range(4) for b in range(4)))
T4_8pi = sp.Matrix(4, 4, lambda m, n: sp.simplify(
    2 * (sum(F4_sym[m, a] * F4_sym[n, b] * gi4_sym[a, b] for a in range(4) for b in range(4))
         - g4_sym[m, n] * F4_2 / 4)
))
EM4_res = sp.Matrix(4, 4, lambda a, b: sp.simplify(Ein4_sym[a, b] - T4_8pi[a, b]))
sqrtg4 = Nf * Pf**3
Maxw4_res = [sp.simplify(sum(sp.diff(sqrtg4 * F4up_sym[a, b], X4[a]) for a in range(4))) for b in range(4)]

print("4D symbolic check for general static (N, P, At):")
print("  G_{0i} - 8 pi T_{0i} =", [EM4_res[0, i] for i in range(1, 4)])
print("  Maxwell spatial components (nu=1,2,3) =", Maxw4_res[1:])
assert all(EM4_res[0, i] == 0 and EM4_res[i, 0] == 0 for i in range(1, 4))
assert all(m == 0 for m in Maxw4_res[1:])

# Now substitute P = (1+u)^2 - tau^2, N = (1 - u^2 + tau^2)/P, At = 2*tau/P
# in terms of first and second partials of u and tau (using abstract jet symbols so sympy simplifies instantaneously!)
u0, t0 = sp.symbols('u tau', real=True)
ux, uy, uz = sp.symbols('ux uy uz', real=True)
tx, ty, tz = sp.symbols('tx ty tz', real=True)
uxx, uyy, uzz, uxy, uxz, uyz = sp.symbols('uxx uyy uzz uxy uxz uyz', real=True)
txx, tyy, tzz, txy, txz, tyz = sp.symbols('txx tyy tzz txy txz tyz', real=True)

P_expr = (1 + uf)**2 - tf**2
N_expr = (1 - uf**2 + tf**2) / P_expr
A_expr = 2 * tf / P_expr

jet_subs = {
    sp.diff(uf, x, 2): uxx, sp.diff(uf, y, 2): uyy, sp.diff(uf, z, 2): uzz,
    sp.diff(uf, x, y): uxy, sp.diff(uf, x, z): uxz, sp.diff(uf, y, z): uyz,
    sp.diff(tf, x, 2): txx, sp.diff(tf, y, 2): tyy, sp.diff(tf, z, 2): tzz,
    sp.diff(tf, x, y): txy, sp.diff(tf, x, z): txz, sp.diff(tf, y, z): tyz,
    sp.diff(uf, x): ux, sp.diff(uf, y): uy, sp.diff(uf, z): uz,
    sp.diff(tf, x): tx, sp.diff(tf, y): ty, sp.diff(tf, z): tz,
    uf: u0, tf: t0,
}

def eval_jet(expr):
    e = expr.subs({Pf: P_expr, Nf: N_expr, Af: A_expr}).doit()
    return sp.factor(e.subs(jet_subs))

# Impose harmonic condition Delta u = 0, Delta tau = 0 via uzz = -(uxx + uyy), tzz = -(txx + tyy)
harm_subs = {uzz: -(uxx + uyy), tzz: -(txx + tyy)}

E00_harm = sp.factor(eval_jet(EM4_res[0, 0]).subs(harm_subs))
Max0_harm = sp.factor(eval_jet(Maxw4_res[0]).subs(harm_subs))
print("\nExact symbolic residuals when Delta u = 0, Delta tau = 0:")
print("  G_{00} - 8 pi T_{00} =", E00_harm)
print("  nabla_mu F^{mu 0} (scaled by sqrt(-g)) =", Max0_harm)

# Check common ratio tau = lam * u:
lam = sp.symbols('lam', real=True)
lam_subs = {t0: lam * u0, tx: lam * ux, ty: lam * uy, tz: lam * uz,
            txx: lam * uxx, tyy: lam * uyy, txy: lam * uxy, txz: lam * uxz, tyz: lam * uyz}
E00_lam = sp.factor(E00_harm.subs(lam_subs))
Max0_lam = sp.factor(Max0_harm.subs(lam_subs))
print("At common ratio tau = lam * u (Delta u = 0):")
print("  G_{00} - 8 pi T_{00} =", E00_lam)
print("  Maxwell 0 =", Max0_lam)
assert E00_lam == 0 and Max0_lam == 0

# Compute N * P * (G_{ij} - 8 pi T_{ij}) at tau = lam * u AND at MP (lam = +-1)!
NP_expr = (1 - u0**2 + t0**2)  # since N * P = 1 - u^2 + tau^2
spatial_lam = {}
J_u = {
    (1, 1): 2 * (u0 * uxx - 3 * ux**2 + ux**2 + uy**2 + uz**2),
    (2, 2): 2 * (u0 * uyy - 3 * uy**2 + ux**2 + uy**2 + uz**2),
    (3, 3): 2 * (u0 * (-uxx - uyy) - 3 * uz**2 + ux**2 + uy**2 + uz**2),
    (1, 2): 2 * (u0 * uxy - 3 * ux * uy),
    (1, 3): 2 * (u0 * uxz - 3 * ux * uz),
    (2, 3): 2 * (u0 * uyz - 3 * uy * uz),
}
for (i, j), Jij in J_u.items():
    Eij_lam = sp.factor(eval_jet(EM4_res[i, j]).subs(harm_subs).subs(lam_subs))
    weighted = sp.simplify(NP_expr.subs(lam_subs) * Eij_lam)
    diff_J = sp.simplify(weighted - (1 - lam**2) * Jij)
    spatial_lam[f"{i}{j}"] = str(diff_J)
    print(f"  N*psi^2*(G_{i}{j} - 8pi T_{i}{j}) - (1 - lam^2)*J_{i}{j} =", diff_J)
    assert diff_J == 0

# Check unequal ratios: verify which of the 16 components and 4 Maxwell equations fail!
unequal_nonzero = []
for a in range(4):
    for b in range(a, 4):
        comp = sp.factor(eval_jet(EM4_res[a, b]).subs(harm_subs))
        if comp != 0:
            unequal_nonzero.append((a, b))
print("\nFor generic harmonic u, tau (unequal Q/M), non-vanishing (a,b) in G_{ab} - 8pi T_{ab}:", unequal_nonzero)

# Exact perturbative eps-expansion under (u, tau) -> (eps*u, eps*tau) for unequal ratios:
eps = sp.Symbol('eps')
eps_subs = {
    u0: eps * u0, t0: eps * t0,
    ux: eps * ux, uy: eps * uy, uz: eps * uz,
    tx: eps * tx, ty: eps * ty, tz: eps * tz,
    uxx: eps * uxx, uyy: eps * uyy, uxy: eps * uxy, uxz: eps * uxz, uyz: eps * uyz,
    txx: eps * txx, tyy: eps * tyy, txy: eps * txy, txz: eps * txz, tyz: eps * tyz,
}
E00_ser = sp.expand(sp.series(E00_harm.subs(eps_subs), eps, 0, 5).removeO())
Max0_ser = sp.expand(sp.series(Max0_harm.subs(eps_subs), eps, 0, 5).removeO())
assert E00_ser.coeff(eps, 1) == 0 and E00_ser.coeff(eps, 2) == 0
assert Max0_ser.coeff(eps, 1) == 0 and Max0_ser.coeff(eps, 2) == 0
vx = u0 * tx - t0 * ux
vy = u0 * ty - t0 * uy
vz = u0 * tz - t0 * uz
v_vec = [vx, vy, vz]
v2 = vx**2 + vy**2 + vz**2
assert sp.simplify(E00_ser.coeff(eps, 3) - 8 * (tx * (-vx) + ty * (-vy) + tz * (-vz))) == 0
assert sp.simplify(Max0_ser.coeff(eps, 3) - 4 * (ux * (-vx) + uy * (-vy) + uz * (-vz))) == 0
print("Perturbative orders verified: E00 and Max0 vanish at O(eps^1), O(eps^2) and start at O(eps^3).")

# Check all 6 spatial weighted components W_{ij} = N*psi^2*(G_{ij} - 8*pi*T_{ij}) at O(eps^1..4):
W_orders = {}
for (i, j), Jij in J_u.items():
    Eij_harm = eval_jet(EM4_res[i, j]).subs(harm_subs)
    Wij = sp.factor(NP_expr * Eij_harm)
    W_ser = sp.expand(sp.series(Wij.subs(eps_subs), eps, 0, 5).removeO())
    c1 = sp.factor(W_ser.coeff(eps, 1))
    c2 = sp.factor(W_ser.coeff(eps, 2))
    c3 = sp.factor(W_ser.coeff(eps, 3))
    c4 = sp.factor(W_ser.coeff(eps, 4))
    J_tau = Jij.subs({u0: t0, ux: tx, uy: ty, uz: tz, uxx: txx, uyy: tyy, uxy: txy, uxz: txz, uyz: tyz})
    expected_c4 = 8 * (v_vec[i - 1] * v_vec[j - 1] - (sp.Rational(1, 2) if i == j else 0) * v2)
    assert c1 == 0
    assert sp.simplify(c2 - (Jij - J_tau)) == 0
    assert c3 == 0
    assert sp.simplify(c4 - expected_c4) == 0
    W_orders[f"{i}{j}"] = {'O3': str(c3), 'O4': str(c4)}
    print(f"  W_{i}{j}: O(eps^1)=0, O(eps^2)=J(u)-J(tau), O(eps^3)={c3}, O(eps^4)=8*(v_i v_j - 1/2 delta_ij |v|^2) verified")

# Numeric 35-digit checks for two bodies at z = -1, +1 (d = 2)
def two_body_eval(m1, m2, q1, q2, pt):
    r1_v = sp.sqrt(x**2 + y**2 + (z + 1)**2)
    r2_v = sp.sqrt(x**2 + y**2 + (z - 1)**2)
    u_v = sp.Rational(m1) / (2 * r1_v) + sp.Rational(m2) / (2 * r2_v)
    t_v = sp.Rational(q1) / (2 * r1_v) + sp.Rational(q2) / (2 * r2_v)
    subs_v = {
        u0: u_v, t0: t_v,
        ux: sp.diff(u_v, x), uy: sp.diff(u_v, y), uz: sp.diff(u_v, z),
        tx: sp.diff(t_v, x), ty: sp.diff(t_v, y), tz: sp.diff(t_v, z),
        uxx: sp.diff(u_v, x, 2), uyy: sp.diff(u_v, y, 2), uxy: sp.diff(u_v, x, y),
        uxz: sp.diff(u_v, x, z), uyz: sp.diff(u_v, y, z),
        txx: sp.diff(t_v, x, 2), tyy: sp.diff(t_v, y, 2), txy: sp.diff(t_v, x, y),
        txz: sp.diff(t_v, x, z), tyz: sp.diff(t_v, y, z),
    }
    pt_sub = {x: pt[0], y: pt[1], z: pt[2]}
    E00_v = mp.mpf(str(sp.N(E00_harm.subs(subs_v).subs(pt_sub), 40)))
    Max0_v = mp.mpf(str(sp.N(Max0_harm.subs(subs_v).subs(pt_sub), 40)))
    # Also check all spatial components
    Eij_vals = {}
    for i in range(1, 4):
        for j in range(i, 4):
            expr = eval_jet(EM4_res[i, j]).subs(harm_subs).subs(subs_v).subs(pt_sub)
            Eij_vals[f"{i}{j}"] = mp.mpf(str(sp.N(expr, 40)))
    return E00_v, Max0_v, Eij_vals

pt_test = (sp.Rational(3, 10), sp.Rational(1, 5), sp.Rational(1, 7))
cases_c = {
    'MP_plus': (sp.Rational(1, 5), sp.Rational(3, 10), sp.Rational(1, 5), sp.Rational(3, 10)),
    'MP_minus': (sp.Rational(1, 5), sp.Rational(3, 10), -sp.Rational(1, 5), -sp.Rational(3, 10)),
    'common_half': (sp.Rational(1, 5), sp.Rational(3, 10), sp.Rational(1, 10), sp.Rational(3, 20)),
    'mixed_MP_signs': (sp.Rational(1, 5), sp.Rational(3, 10), sp.Rational(1, 5), -sp.Rational(3, 10)),
    'generic_unequal': (sp.Rational(1, 5), sp.Rational(3, 10), sp.Rational(1, 10), -sp.Rational(1, 7)),
}
c_num = {}
for name, (m1, m2, q1, q2) in cases_c.items():
    e00, m0, eij = two_body_eval(m1, m2, q1, q2, pt_test)
    max_eij = max(abs(v) for v in eij.values())
    print(f"  {name}: |00|={mp.nstr(abs(e00), 6)}, |maxw0|={mp.nstr(abs(m0), 6)}, max|ij|={mp.nstr(max_eij, 6)}")
    c_num[name] = {
        '00': mp.nstr(e00, 10),
        'maxw0': mp.nstr(m0, 10),
        'ij': {k: mp.nstr(v, 10) for k, v in eij.items()},
    }

# Check weighted flux for unequal ratio (mixed_MP_signs) across planes z0 = 0, 0.35, -0.5
m1, m2, q1, q2 = 0.2, 0.3, 0.2, -0.3
r1_v = sp.sqrt(x**2 + y**2 + (z + 1)**2)
r2_v = sp.sqrt(x**2 + y**2 + (z - 1)**2)
u_v = sp.Rational(1, 10) / r1_v + sp.Rational(3, 20) / r2_v
t_v = sp.Rational(1, 10) / r1_v - sp.Rational(3, 20) / r2_v
subs_mix = {
    u0: u_v, t0: t_v,
    ux: sp.diff(u_v, x), uy: sp.diff(u_v, y), uz: sp.diff(u_v, z),
    tx: sp.diff(t_v, x), ty: sp.diff(t_v, y), tz: sp.diff(t_v, z),
    uxx: sp.diff(u_v, x, 2), uyy: sp.diff(u_v, y, 2), uxy: sp.diff(u_v, x, y),
    uxz: sp.diff(u_v, x, z), uyz: sp.diff(u_v, y, z),
    txx: sp.diff(t_v, x, 2), tyy: sp.diff(t_v, y, 2), txy: sp.diff(t_v, x, y),
    txz: sp.diff(t_v, x, z), tyz: sp.diff(t_v, y, z),
}
# Also avoid slow sp.simplify on full 2-body r1,r2 expressions in W33_expr; substitute into jet polynomial directly:
W33_jet = sp.factor(NP_expr * eval_jet(EM4_res[3, 3]).subs(harm_subs))
W33_expr = W33_jet.subs(subs_mix).subs(y, 0)
W33_fn = sp.lambdify((x, z), W33_expr, 'mpmath')
mix_fluxes = {}
for z0v in ('0', '0.35', '-0.5'):
    zz = mp.mpf(z0v)
    I = mp.quad(lambda s: 2 * mp.pi * s * W33_fn(s, zz), [0, 0.5, 1, 2, 5, 20, mp.inf]) / (8 * mp.pi)
    print(f"  mixed_MP_signs flux z0={z0v}: {mp.nstr(I, 18)} (vs (M1M2-Q1Q2)/d^2 = 0.03)")
    mix_fluxes[z0v] = mp.nstr(I, 20)

# Also test eps-scaling of flux deviation for mixed_MP_signs (Q1=M1, Q2=-M2) under (M,Q) -> eps*(M,Q):
flux_eps_scaling = {}
for eps_val in ('1', '0.1', '0.01'):
    ev = sp.Rational(eps_val)
    subs_e = {k: ev * val for k, val in subs_mix.items()}
    W33_e = W33_jet.subs(subs_e).subs(y, 0)
    W33_e_fn = sp.lambdify((x, z), W33_e, 'mpmath')
    I0 = mp.quad(lambda s: 2 * mp.pi * s * W33_e_fn(s, mp.mpf('0')), [0, 0.5, 1, 2, 5, 20, mp.inf]) / (8 * mp.pi)
    I1 = mp.quad(lambda s: 2 * mp.pi * s * W33_e_fn(s, mp.mpf('0.35')), [0, 0.5, 1, 2, 5, 20, mp.inf]) / (8 * mp.pi)
    lead_e = mp.mpf('0.03') * mp.mpf(eps_val)**2
    d_lead = I0 - lead_e
    d_plane = I1 - I0
    print(f"  eps={eps_val:4s}: flux(0)-lead = {mp.nstr(d_lead, 6)} (scaled/eps^4 = {mp.nstr(d_lead / mp.mpf(eps_val)**4, 6)}), "
          f"flux(0.35)-flux(0) = {mp.nstr(d_plane, 6)} (scaled/eps^4 = {mp.nstr(d_plane / mp.mpf(eps_val)**4, 6)})")
    flux_eps_scaling[eps_val] = {
        'flux_0_minus_lead': mp.nstr(d_lead, 10),
        'flux_035_minus_0': mp.nstr(d_plane, 10),
    }

results['c'] = {
    'E00_harm': str(E00_harm),
    'Max0_harm': str(Max0_harm),
    'common_ratio_J_identity': spatial_lam,
    'W_orders': W_orders,
    'unequal_nonzero_components': [f"{a}{b}" for a, b in unequal_nonzero],
    'numeric_cases': c_num,
    'mixed_fluxes': mix_fluxes,
    'flux_eps_scaling': flux_eps_scaling,
}

with open('<local-path>', 'w') as f:
    json.dump(results, f, indent=2)
print("\nSaved verify_abc.json")
