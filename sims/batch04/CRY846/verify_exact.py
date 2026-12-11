"""Independent SymPy verification of exact algebraic claims in CRY-846."""
import sympy as sp

out = []
def log(msg):
    print(msg)
    out.append(str(msg))

# 1. Hop-weighted matrix M = I + Z + Z^dagger and characteristic polynomial
s, c, delta = sp.symbols('s c delta', real=True)
u = sp.exp(sp.I * delta)
hr = sp.symbols('hr0:3', real=True)
hi = sp.symbols('hi0:3', real=True)
h = [hr[k] + sp.I * hi[k] for k in range(3)]

def E_ij(i, j):
    m = sp.zeros(3, 3)
    m[i, j] = 1
    return m

M_hop = sp.zeros(3, 3)
for b in range(3):
    i, j, k = b, (b + 1) % 3, (b + 2) % 3
    M_hop += c * (E_ij(i, i) - E_ij(j, j)) + E_ij(k, k)
    M_hop += s * (sp.conjugate(u) * h[b] * E_ij(i, j) + u * sp.conjugate(h[b]) * E_ij(j, i))

M_hop = sp.simplify(M_hop)
log("1. Diagonal of M_hop: " + str([M_hop[a, a] for a in range(3)]))
assert [M_hop[a, a] for a in range(3)] == [1, 1, 1]

# Express in terms of z_b = x_b + i y_b
x = sp.symbols('x0:3', real=True)
y = sp.symbols('y0:3', real=True)
z = [x[b] + sp.I * y[b] for b in range(3)]
Mz = sp.eye(3)
for b in range(3):
    i, j = b, (b + 1) % 3
    Mz += z[b] * E_ij(i, j) + sp.conjugate(z[b]) * E_ij(j, i)

lam = sp.symbols('lambda', real=True)
char_poly = sp.expand((lam * sp.eye(3) - Mz).det())
S = sum(x[b]**2 + y[b]**2 for b in range(3))
R = sp.expand(sp.re(z[0] * z[1] * z[2]))
expected_cp = sp.expand(lam**3 - 3 * lam**2 + (3 - S) * lam - (1 - S + 2 * R))
diff_cp = sp.simplify(char_poly - expected_cp)
log("   Characteristic polynomial diff: " + str(diff_cp))
assert diff_cp == 0

trM = sp.simplify(Mz.trace())
trM2 = sp.simplify((Mz * Mz).trace())
detM = sp.simplify(Mz.det())
log(f"   tr(M) = {trM}, tr(M^2) - (3 + 2S) = {sp.simplify(trM2 - (3 + 2*S))}, det(M) - (1 - S + 2R) = {sp.simplify(detM - (1 - S + 2*R))}")
assert trM == 3
assert sp.simplify(trM2 - (3 + 2*S)) == 0
assert sp.simplify(detM - (1 - S + 2*R)) == 0

# Koide relation for nonnegative eigenvalues: Q = sum(lam^2) / (sum(lam))^2 = (3 + 2S)/9
# Exact check on circulant base s = 1/sqrt(2), delta = 2/9
S_circ = sp.simplify(3 * s**2)
R_circ = sp.simplify(s**3 * sp.cos(3 * delta))
Mz_circ = Mz.subs([(x[b], s * sp.cos(delta)) for b in range(3)] + [(y[b], -s * sp.sin(delta)) for b in range(3)])
cp_circ = sp.simplify((lam * sp.eye(3) - Mz_circ).det() - (lam**3 - 3*lam**2 + (3 - S_circ)*lam - (1 - S_circ + 2*R_circ)))
log("   Circulant char poly diff: " + str(cp_circ))
assert cp_circ == 0

# 2. Pure phase h = exp(i * kappa * F)
kappa = sp.symbols('kappa', real=True)
# Edges: 0=(12), 1=(23), 2=(13); sides (12),(13),(23) have F_u = (1,0,-1), F_d = (3,2,1)
Fu_edges = [1, -1, 0]
Fd_edges = [3, 1, 2]
assert [Fd_edges[b] - Fu_edges[b] for b in range(3)] == [2, 2, 2]
# Rephasing D = diag(exp(i*p0), exp(i*p1), exp(i*p2)) acts on z_b -> z_b * exp(i*(p_b - p_{b+1}))
p = [kappa, sp.Integer(0), kappa]
rephase_diff = [p[b] - p[(b + 1) % 3] for b in range(3)]
log("2. Pure phase h = exp(i kappa F): rephasing p=(kappa,0,kappa) gives p_b - p_{b+1} = " + str(rephase_diff) + " == kappa * Fu_edges")
assert rephase_diff == [kappa * f for f in Fu_edges]
# Therefore D^dagger M_u D has hops s_u * exp(-i delta_u), and D^dagger M_d D has hops s_d * exp(-i (delta_d - 2 kappa))
# Both become circulants under the SAME diagonal unitary D!
# Wait: what if D^dagger M_u D = circulant? Then M_u = D C_u D^dagger, M_d = D C_d D^dagger -> U_u = D F P_u, U_d = D F P_d
# -> U_u^dagger U_d = P_u^dagger F^dagger D^dagger D F P_d = P_u^dagger P_d, a permutation matrix (times diagonal phases)!
log("   Verified: both M_u and M_d become circulants under the SAME rephasing D = diag(e^{i kappa}, 1, e^{i kappa}) with delta_d -> delta_d - 2 kappa.")

# 3. Real shared amounts theorem (electron on fixed base (sqrt(2), 2/9), branch (+++))
h_real = sp.symbols('h0:3', real=True)
se_fixed = 1 / sp.sqrt(2)
de_fixed = sp.Rational(2, 9)
Se_real = sp.simplify(sum((se_fixed * h_real[b])**2 for b in range(3)))
Re_real = sp.simplify(se_fixed**3 * sp.cos(3 * de_fixed) * h_real[0] * h_real[1] * h_real[2])
Se_target = sp.Rational(3, 2)
Re_target = sp.cos(sp.Rational(2, 3)) / (2 * sp.sqrt(2))
log(f"3. Real shared amounts on (sqrt(2), 2/9): S_e = {Se_real}, R_e = {Re_real}")
assert sp.simplify(Se_real - Se_target - sp.Rational(1, 2) * (sum(hb**2 for hb in h_real) - 3)) == 0
assert sp.simplify(Re_real - Re_target - (sp.cos(sp.Rational(2, 3)) / (2 * sp.sqrt(2))) * (h_real[0]*h_real[1]*h_real[2] - 1)) == 0

# Algebraic identity: (sum h_b^2 / 3)^3 - (h0 h1 h2)^2 >= 0?
# Check with Lagrange multipliers on sum h_b^2 = 3, maximizing (h0 h1 h2)^2
L = sp.symbols('L', real=True)
obj = h_real[0]**2 * h_real[1]**2 * h_real[2]**2
con = sum(hb**2 for hb in h_real) - 3
grad = [sp.diff(obj - L * con, hb) for hb in h_real] + [con]
sols = sp.solve(grad, list(h_real) + [L], dict=True)
nonzero_prod_sols = []
for so in sols:
    vals = [so.get(hb, hb) for hb in h_real]
    p2 = sp.simplify((vals[0]*vals[1]*vals[2])**2)
    if p2 != 0:
        nonzero_prod_sols.append((vals, p2))
log("   Lagrange critical points with nonzero product: " + str(nonzero_prod_sols))
for vals, p2 in nonzero_prod_sols:
    assert all(sp.Abs(v) == 1 for v in vals)
    assert p2 == 1

# Also verify the small-deviation expansion WITHOUT assuming sum eta == 0:
eta = sp.symbols('eta0:3', real=True)
hh = [1 + eta[b] for b in range(3)]
eps1 = sp.expand(sum(v**2 for v in hh) - 3)
eps2 = sp.expand(hh[0]*hh[1]*hh[2] - 1)
diff_eps = sp.expand(eps1 - 2 * eps2)
spread_sq = sp.expand(sp.Rational(2, 3) * ((eta[0]-eta[1])**2 + (eta[1]-eta[2])**2 + (eta[2]-eta[0])**2))
rem = sp.expand(diff_eps - spread_sq)
log("   Small deviation exact identity: (sum h^2 - 3) - 2(prod h - 1) - (2/3) sum_{b<c}(eta_b - eta_c)^2 = " + str(rem))
# rem should be -(1/3)(sum eta)^2 - 2 eta0 eta1 eta2
expected_rem = sp.expand(-sp.Rational(1, 3) * (eta[0] + eta[1] + eta[2])**2 - 2 * eta[0] * eta[1] * eta[2])
assert sp.simplify(rem - expected_rem) == 0

# 4. What if (A_e, delta_e) are NOT fixed?
# If delta_e is free, R_e = s_e^3 cos(3 delta_e) prod h, S_e = s_e^2 sum h^2.
# Necessary condition for real h is |R_e| / (S_e/3)^(3/2) = |prod h| / (sum h^2 / 3)^(3/2) * |cos(3 delta_e)| <= 1,
# so g_h := |prod h| / (sum h^2 / 3)^(3/2) >= R_E0 / (S_E0/3)^(3/2) = cos(2/3) = 0.785887...
# That allows unequal real h as long as g_h >= cos(2/3)! (Down solutions have g_d ~ 0.91-0.93 >= 0.786!)
log("4. Edge case: if delta_e were free, real h requires only g_h >= cos(2/3) = " + str(float(sp.cos(sp.Rational(2, 3)))))

# 5. Rephasing D_d = diag(1, -1, 1) on h_d = (-1, -1, 1)
Dd = sp.diag(1, -1, 1)
Md_sign = Mz.subs([(x[0], -1), (x[1], -1), (x[2], 1), (y[0], 0), (y[1], 0), (y[2], 0)])
Md_ones = Mz.subs([(x[0], 1), (x[1], 1), (x[2], 1), (y[0], 0), (y[1], 0), (y[2], 0)])
assert sp.simplify(Dd * Md_ones * Dd - Md_sign) == sp.zeros(3, 3)
log("5. Sign pattern h_d = (-1, -1, 1): Dd * M(1,1,1) * Dd = M(-1,-1,1) verified.")

# 6. Whole weighting diagonal
w = sp.symbols('w0:3', real=True)
Mw = sp.zeros(3, 3)
for b in range(3):
    i, j, k = b, (b + 1) % 3, (b + 2) % 3
    Mw += w[b] * (c * (E_ij(i, i) - E_ij(j, j)) + E_ij(k, k) + s * (sp.conjugate(u) * E_ij(i, j) + u * E_ij(j, i)))
log("6. Whole weighting diagonal: " + str([sp.simplify(Mw[a, a]) for a in range(3)]))

# 7. Exact algebraic check of |1 + c F|^2
cr, ci, F = sp.symbols('cr ci F', real=True)
modsq = sp.expand((1 + (cr + sp.I * ci) * F) * (1 + (cr - sp.I * ci) * F))
log("7. |1 + c F|^2 = " + str(modsq) + " (NOT even unless Re(c) = cr = 0)")
assert modsq == 1 + 2 * cr * F + cr**2 * F**2 + ci**2 * F**2

with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
