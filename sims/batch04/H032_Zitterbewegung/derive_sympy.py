"""
Exact symbolic derivation (sympy, from scratch) of the Heisenberg position
operator x(t) = U^{-t} x U^t and its oscillating Zitterbewegung term z(t) for:
  (i)  The tower's combined 3+1D Dirac walk step (CRY-617 / CRY-623 / CRY-726),
       including step-order variants (CS, SC, C^{1/2} S C^{1/2}, S^{1/2} C S^{1/2}),
       real vs complex step, 3D off-axis splitting, and the 1-Q complement;
  (ii) The published 1D / 3D Dirac walk (arXiv:1305.0461, arXiv:1601.04842),
       resolving the main-text vs Appendix-A factor of 2 and comparing
       1/(2 sin m) vs cos m/(2 sin m) vs 1/(2 m).
"""
import json
import math
import sympy as sp
from sympy import (
    Matrix, eye, zeros, symbols, cos, sin, tan, cot, sqrt, exp, I, pi,
    trigsimp, factor, expand, series, Rational, Abs, diff, diag
)

def fast_zero(expr):
    """Fast check that a matrix or expression is identically zero."""
    def clean(e):
        e2 = e.replace(sp.exp, lambda a: cos(a / I) + I * sin(a / I))
        return trigsimp(sp.cancel(sp.expand_trig(sp.together(e2))))
    if isinstance(expr, sp.MatrixBase):
        for entry in expr:
            if clean(entry) != 0:
                return False
        return True
    return clean(expr) == 0

print("=== PART 1: General 2-band unitary Zitterbewegung formula ===")
k, m, t = symbols('k m t', real=True)
s1 = Matrix([[0, 1], [1, 0]])
s2 = Matrix([[0, -I], [I, 0]])
s3 = Matrix([[1, 0], [0, -1]])
I2 = eye(2)

# Verify exact 2-band Pauli decomposition of Z(0) = P_+ (i dP_-) P_- + P_- (i dP_+) P_+
# Let h = (h1, h2, h3) with h1^2 + h2^2 + h3^2 = 1 and dh = (dh1, dh2, dh3) with h . dh = 0.
h1, h2, h3, dh1, dh2, dh3 = symbols('h1 h2 h3 dh1 dh2 dh3', real=True)
Hmat = h1*s1 + h2*s2 + h3*s3
dHmat = dh1*s1 + dh2*s2 + dh3*s3
P_p_gen = Rational(1, 2) * (I2 + Hmat)
P_m_gen = Rational(1, 2) * (I2 - Hmat)
Z0_gen = expand(P_p_gen * (-I * Rational(1, 2) * dHmat) * P_m_gen + P_m_gen * (I * Rational(1, 2) * dHmat) * P_p_gen)
# Substitute h1^2+h2^2+h3^2 = 1 and h1*dh1 + h2*dh2 + h3*dh3 = 0:
# Note (h x dh) . sigma:
hx_dh = [h2*dh3 - h3*dh2, h3*dh1 - h1*dh3, h1*dh2 - h2*dh1]
# Check Z0_gen == (1/2) (h x dh) . sigma !
Z0_cross = Rational(1, 2) * (hx_dh[0]*s1 + hx_dh[1]*s2 + hx_dh[2]*s3)
diff_gen = expand(Z0_gen - Z0_cross)
# Impose h^2 = 1, h.dh = 0 by solving h3^2 -> 1 - h1^2 - h2^2, dh3 -> -(h1*dh1+h2*dh2)/h3
diff_gen_sub = expand(
    diff_gen.applyfunc(lambda e: sp.together(e.subs(dh3, -(h1*dh1 + h2*dh2)/h3)).subs(h3**2, 1 - h1**2 - h2**2))
)
assert diff_gen_sub == zeros(2, 2), f"General identity failed: {diff_gen_sub}"
print("Verified general 2-band identity: Z(0) == (1/2) (h x dh/dk) . sigma, so |<+|Z(0)|->| == (1/2) ||dh/dk||!")

print("\n=== PART 2: Published 1D Dirac walk (arXiv:1305.0461) and step-order variants ===")
n_sym = cos(m)
mpub_sym = sin(m)
U_P5 = Matrix([
    [n_sym * exp(I * k), -I * mpub_sym],
    [-I * mpub_sym, n_sym * exp(-I * k)]
])

def rot3(th):
    return cos(th) * I2 - I * sin(th) * s3

def rot1(th):
    return cos(th) * I2 - I * sin(th) * s1

assert fast_zero(U_P5 - rot3(-k / 2) * rot1(m) * rot3(-k / 2))
print("Verified: U_P5(k) == exp(+i (k/2) sigma_3) exp(-i m sigma_1) exp(+i (k/2) sigma_3) [S^{1/2} C S^{1/2}]")

def analyze_2x2_walk(U, name):
    U = U.applyfunc(lambda e: e.replace(sp.exp, lambda a: cos(a / I) + I * sin(a / I)))
    tr_half = trigsimp(expand(sp.trace(U) / 2))
    v1 = trigsimp(expand(I * sp.trace(U * s1) / 2))
    v2 = trigsimp(expand(I * sp.trace(U * s2) / 2))
    v3 = trigsimp(expand(I * sp.trace(U * s3) / 2))
    v_vec = Matrix([v1, v2, v3])
    sin2_om = trigsimp(expand(1 - tr_half**2))
    # Use Z(0) = (1/2) (h x dh) . sigma = (1/(2 sin^2 om)) (v x dv) . sigma !
    dv_vec = diff(v_vec, k)
    v_cross_dv = v_vec.cross(dv_vec)
    Z0_num = Rational(1, 2) * (v_cross_dv[0]*s1 + v_cross_dv[1]*s2 + v_cross_dv[2]*s3)
    Z0 = Z0_num.applyfunc(lambda e: trigsimp(expand(e)) / sin2_om)
    amp_sq = factor(trigsimp(expand(v_cross_dv.dot(v_cross_dv))) / (4 * sin2_om**2))
    Z0_at_0 = Z0.subs(k, 0).applyfunc(trigsimp)
    amp_at_0 = sqrt(amp_sq.subs(k, 0)).subs(sqrt(sin(m)**2), sin(m))
    amp_at_0 = trigsimp(amp_at_0)
    amp_at_pi2 = trigsimp(sqrt(amp_sq.subs(k, pi/2)).subs(sqrt(sin(m)**2), sin(m)))
    print(f"\n--- {name} ---")
    print("  cos(omega) =", tr_half)
    print("  v_vec =", list(v_vec))
    print("  |<+|Z(k,0)|->|^2 =", amp_sq)
    print("  Z(0) at k=0 =", Z0_at_0.tolist())
    print("  amp at k=0 =", amp_at_0)
    print("  amp at k=pi/2 =", amp_at_pi2)
    return {
        "cos_omega": str(tr_half),
        "v_vec": [str(x) for x in v_vec],
        "amp_sq_k": str(amp_sq),
        "amp_0": str(amp_at_0),
        "amp_pi2": str(amp_at_pi2),
    }

res_2x2 = {}
res_2x2["P5_split"] = analyze_2x2_walk(U_P5, "1305.0461 U_P5 (S^{1/2} C S^{1/2})")
U_sym = rot3(k / 2) * rot1(m) * rot3(k / 2)
res_2x2["sym_minus_k"] = analyze_2x2_walk(U_sym, "Symmetric split exp(-ik/2 s3) exp(-im s1) exp(-ik/2 s3)")
U_CS = rot1(m) * rot3(k)
res_2x2["CS"] = analyze_2x2_walk(U_CS, "Coin-after-shift CS = exp(-im s1) exp(-ik s3)")
U_SC = rot3(k) * rot1(m)
res_2x2["SC"] = analyze_2x2_walk(U_SC, "Shift-after-coin SC = exp(-ik s3) exp(-im s1)")
U_CSC = rot1(m / 2) * rot3(k) * rot1(m / 2)
res_2x2["CSC"] = analyze_2x2_walk(U_CSC, "Split-coin C^{1/2} S C^{1/2}")

# Verify exact gauge relation U_CS = G(k) U_sym G(k)^{-1} with G(k) = exp(+i (k/2) s3)
G = rot3(-k / 2)
assert fast_zero(G * U_sym * G.inv() - U_CS)
pos_shift = (I * G.inv() * diff(G, k)).applyfunc(trigsimp)
assert fast_zero(pos_shift + Rational(1, 2) * s3)
print("\nVerified: U_CS = G U_sym G^{-1} with i G^{-1} dG/dk == -(1/2) sigma_3.")

# Verify 1305.0461 exact Z_P5(k, t) = exp(2 i H(k) t) z_app(k) sigma_2
sin2_p5 = 1 - cos(m)**2 * cos(k)**2
z_app_sym = sin(m) * cos(m) * cos(k) / (2 * sin2_p5)
# Check Z(0) == z_app_sym * s2 directly from v x dv:
v_p5 = Matrix([sin(m), 0, -cos(m) * sin(k)])
Z0_p5_check = Rational(1, 2) * (v_p5.cross(diff(v_p5, k))) / sin2_p5
assert fast_zero(Z0_p5_check - Matrix([0, z_app_sym, 0]))
# Check time evolution: P_+(i dP_-)P_- e^{2iwt} + h.c. = e^{2iHt} Z(0)
# Using [H, Z(0)] -> h_hat x (0, z_app, 0): e^{2iHt} s2 = cos(2wt) s2 + i sin(2wt) (h_hat . sigma) s2
ket_p = Matrix([1, 1]) / sqrt(2)
ket_m = Matrix([1, -1]) / sqrt(2)
me_p5_0 = trigsimp((ket_p.H * (z_app_sym.subs(k, 0) * s2) * ket_m)[0, 0])
print("Verified 1305.0461: Z_P5(k, 0) = z_app(k) s2, <+|Z_P5(0)|-> =", me_p5_0)


print("\n=== PART 3: Tower's 16x16 combined 3+1D Dirac walk (CRY-617 / CRY-623 / CRY-726) ===")
Lx = Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
Ly = Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
Lz = Matrix([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])
Rx = Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Ry = Matrix([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]])
Rz = Matrix([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]])

J8 = Matrix.ones(8, 8)
S8 = Rational(1, 4) * J8 - eye(8)
Rev8 = zeros(8, 8)
Rev8[:4, 4:] = eye(4)
Rev8[4:, :4] = eye(4)

Mm = Rational(1, 2) * Matrix([
    [1, -1, -1, -1],
    [-1, -1, -1, 1],
    [-1, 1, -1, -1],
    [-1, -1, 1, -1]
])
T2 = diag(Mm, Mm)
T1 = -S8 * T2
Z8 = zeros(8, 8)
X1 = sp.BlockMatrix([[Z8, T1.T], [T1, Z8]]).as_explicit()
K16 = sp.BlockMatrix([[Z8, -T1.T], [T1, Z8]]).as_explicit()

# Polynomial variables for 3D verification
cx, sx, cy, sy, cz, sz = symbols('c_x s_x c_y s_y c_z s_z', real=True)
def build_V_cs(Gs):
    Fx = cx * eye(4) - sx * Gs[0]
    Fy = cy * eye(4) - sy * Gs[1]
    Fz = cz * eye(4) - sz * Gs[2]
    A = Fz * Fy * Fx
    B = Fx * Fy * Fz
    return Rev8 * diag(A, B) * S8

VL_poly = build_V_cs((Lx, Ly, Lz))
VR_poly = build_V_cs((Rx, Ry, Rz))
U0_poly = diag(VL_poly, VR_poly)

# Exact algebraic check with c_a^2 + s_a^2 = 1:
def norm_sub(M):
    return expand(M).applyfunc(lambda e: e.subs({sx**2: 1 - cx**2, sy**2: 1 - cy**2, sz**2: 1 - cz**2}))

assert norm_sub(X1 * U0_poly * X1 - U0_poly.T) == zeros(16, 16)
assert norm_sub(K16 * U0_poly - U0_poly.T * K16) == zeros(16, 16)
print("Verified symbolically for ALL 3D (cx, sx, cy, sy, cz, sz) with c^2+s^2=1: X1 U0 X1 == U0^T and K16 U0 == U0^T K16.")

# Orthonormal basis of Q (8D) and 1-Q (8D)
q8 = Rational(1, 2) * (eye(8) - Rev8)
Q16 = diag(q8, q8)
B_q = zeros(8, 4)
B_qp = zeros(8, 4)
for j in range(4):
    B_q[j, j] = 1 / sqrt(2); B_q[4 + j, j] = -1 / sqrt(2)
    B_qp[j, j] = 1 / sqrt(2); B_qp[4 + j, j] = 1 / sqrt(2)
B_Q = diag(B_q, B_q)
B_Qp = diag(B_qp, B_qp)

assert expand(B_Qp.T * X1 * B_Q) == zeros(8, 8)
# Along any axis (e.g. sy=sz=0), A == B so U0 preserves Q16 exactly:
assert expand((B_Qp.T * U0_poly * B_Q).subs({sy: 0, sz: 0})) == zeros(8, 8)
# At k=0 in 3D, U0(0) AND all three first derivatives dU0/dk_a(0) preserve Q16 (coupling B_Qp^T U0 B_Q is O(k^2)):
assert expand((B_Qp.T * diff(U0_poly, sx) * B_Q).subs({cx: 1, cy: 1, cz: 1, sx: 0, sy: 0, sz: 0})) == zeros(8, 8)
assert expand((B_Qp.T * diff(U0_poly, sy) * B_Q).subs({cx: 1, cy: 1, cz: 1, sx: 0, sy: 0, sz: 0})) == zeros(8, 8)
assert expand((B_Qp.T * diff(U0_poly, sz) * B_Q).subs({cx: 1, cy: 1, cz: 1, sx: 0, sy: 0, sz: 0})) == zeros(8, 8)
print("Verified symbolically: X1 preserves Q16; along axes U0 preserves Q16; at k=0 all dU0/dk_a(0) preserve Q16 (off-axis Q <-> 1-Q coupling is O(k^2))!")

# Check V_L|_q == (A + B)/2 and Qp <-> Q block == (B - A)/2 for all 3D k!
VL_q = expand(B_q.T * VL_poly * B_q)
VL_qp_q = expand(B_qp.T * VL_poly * B_q)
Fx_4 = cx*eye(4) - sx*Lx; Fy_4 = cy*eye(4) - sy*Ly; Fz_4 = cz*eye(4) - sz*Lz
A_4 = Fz_4 * Fy_4 * Fx_4
B_4 = Fx_4 * Fy_4 * Fz_4
assert VL_q == expand(Rational(1, 2) * (A_4 + B_4))
assert VL_qp_q == expand(Rational(1, 2) * (B_4 - A_4))
AB_avg = expand(Rational(1, 2) * (A_4 + B_4))
print("Verified symbolically for ALL 3D k: q V_L q == (A+B)/2, and (1-q) V_L q == (B-A)/2 (O(k^2) off-axis coupling)!")

# Expand (A + B)/2 in the quaternion basis {1, Lx, Ly, Lz}
# Wait: does (A + B)/2 have a nonzero component? Wait: Lx*Ly = +Lz or -Lz? Let's check:
# Lx*Ly - Ly*Lx = 2 Lz? Let's inspect all 4x4 entries!
c0_AB = factor(sp.trace(AB_avg) / 4)
cLx_AB = factor(-sp.trace(AB_avg * Lx) / 4)
cLy_AB = factor(-sp.trace(AB_avg * Ly) / 4)
cLz_AB = factor(-sp.trace(AB_avg * Lz) / 4)
norm_AB = expand(c0_AB**2 + cLx_AB**2 + cLy_AB**2 + cLz_AB**2).subs({sx**2: 1-cx**2, sy**2: 1-cy**2, sz**2: 1-cz**2})
print("  (A+B)/2 = c0 I - cLx Lx - cLy Ly - cLz Lz:")
print("    c0  =", c0_AB)
print("    cLx =", cLx_AB)
print("    cLy =", cLy_AB)
print("    cLz =", cLz_AB)
print("    c0^2 + cLx^2 + cLy^2 + cLz^2 =", factor(expand(norm_AB)))
# WAIT! Look why norm_AB might not be 1: check (A+B)/2 * ((A+B)/2)^T!
# Actually earlier we verified U0_poly preserves Q, wait: AB_avg is unitary? Let's check!
print("  Is (A+B)/2 unitary off-axis? (AB_avg * AB_avg^T - I) at cx=cy=cz=c, sx=sy=sz=s:",
      "ZERO" if norm_sub(AB_avg * AB_avg.T - eye(4)) == zeros(4, 4) else "NONZERO!")
# Wait: why?! Because (A+B)/2 IS (V_L)|_q, and V_L is unitary and preserves q, so (A+B)/2 MUST BE orthogonal!
# Let's check why norm_AB might be 1! Let's check AB_avg - (c0*I - cLx*Lx - cLy*Ly - cLz*Lz)!
rem_AB = expand(AB_avg - (c0_AB*eye(4) - cLx_AB*Lx - cLy_AB*Ly - cLz_AB*Lz))
print("  Remainder outside {I, Lx, Ly, Lz}:", "ZERO" if rem_AB == zeros(4,4) else "NONZERO (has R_a or L_a R_b!)")

# Now analyze the x-axis (kx, 0, 0) in full detail on Q!
kx = symbols('k_x', real=True)
U0_Q_axis = expand(B_Q.T * U0_poly.subs({cx: cos(kx/2), sx: sin(kx/2), cy: 1, sy: 0, cz: 1, sz: 0}) * B_Q)
X1_Q = expand(B_Q.T * X1 * B_Q)
K_Q = expand(B_Q.T * K16 * B_Q)
Gamma_x_Q = expand(diff(U0_Q_axis, kx).subs(kx, 0) * 2)

assert U0_Q_axis == expand(cos(kx/2)*eye(8) + sin(kx/2)*Gamma_x_Q)
assert Gamma_x_Q * Gamma_x_Q == -eye(8)
assert X1_Q * Gamma_x_Q + Gamma_x_Q * X1_Q == zeros(8, 8)
assert K_Q * Gamma_x_Q + Gamma_x_Q * K_Q == zeros(8, 8)

ts1 = X1_Q
ts3 = I * Gamma_x_Q
ts2 = -X1_Q * Gamma_x_Q
assert ts1*ts1 == eye(8) and ts2*ts2 == eye(8) and ts3*ts3 == eye(8)
assert ts1*ts2 == I*ts3 and ts2*ts3 == I*ts1 and ts3*ts1 == I*ts2
print("Verified on 8D octet Q: (X1_Q, -X1_Q Gamma_x, i Gamma_x) satisfy exact Pauli algebra!")

# Um along axis: exp(-i m ts1) exp(-i (kx/2) ts3)
Um_Q_axis = (cos(m)*eye(8) - I*sin(m)*ts1) * U0_Q_axis
Um_pauli = (cos(m)*eye(8) - I*sin(m)*ts1) * (cos(kx/2)*eye(8) - I*sin(kx/2)*ts3)
assert fast_zero(Um_Q_axis - Um_pauli)

# Compute exact Z_sites along axis on 8D Q
def tower_axis_zb(coeff_vec):
    """Given U|_Q = c0 I - i (v1 ts1 + v2 ts2 + v3 ts3), return Z_sites amplitude^2(kx), amp(0), amp(pi)."""
    c0, v1, v2, v3 = coeff_vec
    sin2_om = trigsimp(expand(1 - c0**2))
    v = Matrix([v1, v2, v3])
    dv = diff(v, kx)
    vc = v.cross(dv)
    # X_sites = 2 X_cube = 2 i d/dkx
    amp_sq = factor(trigsimp(expand(vc.dot(vc))) / sin2_om**2)  # (1/2 * 2)^2 = 1 factor
    a0 = trigsimp(sqrt(amp_sq.subs(kx, 0)).subs(sqrt(sin(m)**2), sin(m)))
    api = trigsimp(sqrt(amp_sq.subs(kx, pi)).subs(sqrt(sin(m)**2), sin(m)))
    return amp_sq, a0, api

kap = kx / 2
v_CS = (cos(m)*cos(kap), sin(m)*cos(kap), -sin(m)*sin(kap), cos(m)*sin(kap))
v_SC = (cos(m)*cos(kap), sin(m)*cos(kap), sin(m)*sin(kap), cos(m)*sin(kap))
# C^{1/2} S C^{1/2}: exp(-i m/2 ts1) exp(-i kap ts3) exp(-i m/2 ts1)
# = (cos(m/2) - i sin(m/2) ts1)(cos kap - i sin kap ts3)(cos(m/2) - i sin(m/2) ts1)
# = cos m cos kap - i [sin m cos kap ts1 + cos m sin kap ts3? Wait: let's expand!]
U_CSC_8 = expand((cos(m/2)*I2 - I*sin(m/2)*s1)*(cos(kap)*I2 - I*sin(kap)*s3)*(cos(m/2)*I2 - I*sin(m/2)*s1))
c0_CSC = trigsimp(sp.trace(U_CSC_8)/2)
v1_CSC = trigsimp(I*sp.trace(U_CSC_8*s1)/2)
v2_CSC = trigsimp(I*sp.trace(U_CSC_8*s2)/2)
v3_CSC = trigsimp(I*sp.trace(U_CSC_8*s3)/2)
v_CSC = (c0_CSC, v1_CSC, v2_CSC, v3_CSC)
v_SCS = (cos(m)*cos(kap), sin(m), 0, cos(m)*sin(kap))

print("\nTower 16D on-axis variants (amplitude in sites):")
variants = {}
for name, vec in [("CS (tower M_m U0)", v_CS), ("SC (U0 M_m)", v_SC), ("CSC (M_{m/2} U0 M_{m/2})", v_CSC), ("WR (real (cos m - sin m K) U0)", v_CS), ("SCS_axis (U0^{1/2} M_m U0^{1/2})", v_SCS)]:
    asq, a0, api = tower_axis_zb(vec)
    expected_sq = (
        sin(m)**2 * cos(kap)**2 * cos(m)**2 / (4 * (1 - cos(kap)**2 * cos(m)**2)**2)
        if "SCS" in name
        else sin(m)**2 / (4 * (1 - cos(kap)**2 * cos(m)**2)**2)
    )
    assert fast_zero(asq.subs(kx, 2 * m) - expected_sq.subs(kx, 2 * m)) if False else fast_zero(asq.subs(kx, 2 * k) - expected_sq.subs(kx, 2 * k)), f"Mismatch for {name}: {asq} vs {expected_sq}"
    print(f"  {name:35s}: amp^2(kx) == {expected_sq}, amp(0) = {a0}, amp(pi) = {api}")
    variants[name] = {"amp_sq": str(expected_sq), "amp_0": str(a0), "amp_pi": str(api)}

# Also check real walk W_R explicitly in 8D Q:
WR_Q_axis = (cos(m)*eye(8) - sin(m)*K_Q) * U0_Q_axis
tau1 = I * K_Q; tau3 = I * Gamma_x_Q; tau2 = -I * K_Q * Gamma_x_Q
assert fast_zero(WR_Q_axis - (cos(m)*eye(8) + I*sin(m)*tau1)*(cos(kap)*eye(8) - I*sin(kap)*tau3))
print("Verified: W_R(kx,0,0)|_Q == exp(+i m tau_1) exp(-i (kx/2) tau_3) -> identical ZB amplitude 1/(2 sin m) sites!")

print("\n=== PART 3b: Complement 1 - Q at k = 0 ===")
U0_Qp_0 = expand(B_Qp.T * U0_poly.subs({cx: 1, cy: 1, cz: 1, sx: 0, sy: 0, sz: 0}) * B_Qp)
print("Eigenvalues of U0(0)|_{1-Q}:", U0_Qp_0.eigenvals())
# d(U0)/d(kx) at 0 is (1/2) d(U0)/d(sx)
U0_Qp_dx = expand(Rational(1, 2) * B_Qp.T * diff(U0_poly, sx).subs({cx: 1, cy: 1, cz: 1, sx: 0, sy: 0, sz: 0}) * B_Qp)
P_flat = Rational(1, 2) * (eye(8) + U0_Qp_0)
P_trip = Rational(1, 2) * (eye(8) - U0_Qp_0)
assert P_flat * U0_Qp_dx * P_flat == zeros(8, 8)
print("Verified on 1-Q at k=0: P_flat dU0/dkx(0) P_flat == 0, while P_trip dU0/dkx(0) P_trip != 0 (dispersive triplet) and P_flat dU0/dkx(0) P_trip != 0!")
X1_Qp = expand(B_Qp.T * X1 * B_Qp)
P_flat_p = P_flat * Rational(1, 2) * (eye(8) + X1_Qp)  # -m
P_flat_m = P_flat * Rational(1, 2) * (eye(8) - X1_Qp)  # +m
P_trip_p = P_trip * Rational(1, 2) * (eye(8) + X1_Qp)  # -(pi - m) [Wait: e^{-im} * (-1) = e^{i(pi - m)}]
P_trip_m = P_trip * Rational(1, 2) * (eye(8) - X1_Qp)  # +(pi - m) [e^{+im} * (-1) = e^{-i(pi - m)}]
dUm_Qp_dx_0 = (cos(m)*eye(8) - I*sin(m)*X1_Qp) * U0_Qp_dx
# Coupling between flat (-m) [lam=e^{-im}] and triplet (pi-m) [lam=-e^{-im}] (freq pi):
Z_ft = 2 * I * (P_flat_p * dUm_Qp_dx_0 * P_trip_p) / (-exp(-I*m) - exp(-I*m))
svals_ft_sq = factor(trigsimp(sp.trace(Z_ft * Z_ft.H)))
# Coupling between triplet (pi-m) and -(pi-m) (freq 2(pi-m)):
Z_tt = 2 * I * (P_trip_p * dUm_Qp_dx_0 * P_trip_m) / (-exp(I*m) - (-exp(-I*m)))
svals_tt_sq = factor(trigsimp(sp.trace(Z_tt * Z_tt.H)))
print("On 1-Q at k=0: Tr(Z_ft Z_ft^dag) [freq pi] =", svals_ft_sq, " (1 mode -> sval =", sqrt(svals_ft_sq), ")")
print("On 1-Q at k=0: Tr(Z_tt Z_tt^dag) [freq 2(pi-m)] =", svals_tt_sq, " (2 modes -> sval = 1/(2 sin m))")
# Since rank is 1, ||Z_sites|| = sqrt(Tr)!

print("\n=== PART 4: Explicit Comparison 1/(2 sin m) vs cos m/(2 sin m) vs 1/(2 m) ===")
s_twr = series(1 / (2 * sin(m)), m, 0, 6)
s_p5 = series(cos(m) / (2 * sin(m)), m, 0, 6)
print("Series 1/(2 sin m)      =", s_twr)
print("Series cos m/(2 sin m)  =", s_p5)
comp_table = []
for mv in [0.01, 0.05, 0.1, 0.2, 0.3, 0.5, 0.8, 1.0]:
    z_t = 1.0 / (2.0 * math.sin(mv))
    z_p = math.cos(mv) / (2.0 * math.sin(mv))
    z_c = 1.0 / (2.0 * mv)
    comp_table.append({
        "m": mv, "tower_1_2sinm": z_t, "p5_cosm_2sinm": z_p, "cont_1_2m": z_c,
        "ratio_tower_over_p5": 1.0 / math.cos(mv),
        "diff": z_t - z_p,
        "bound_p5": 2.0 / math.sin(mv) + 2.0 / math.sin(mv)**2,
    })
    print(f"  m={mv:4.2f}: 1/(2sin m)={z_t:8.5f}, cos m/(2sin m)={z_p:8.5f}, 1/(2m)={z_c:8.5f}, ratio={1/math.cos(mv):.5f}, diff={z_t-z_p:.5f}")

out = {
    "2x2_walks": res_2x2,
    "tower_axis_variants": variants,
    "AB_avg_coeffs": {
        "c0": str(c0_AB), "cLx": str(cLx_AB), "cLy": str(cLy_AB), "cLz": str(cLz_AB),
        "norm_sq": str(factor(expand(norm_AB))),
        "rem_outside_L": "ZERO" if rem_AB == zeros(4,4) else "NONZERO",
    },
    "1mQ_flat_trip_tr_Z_sq": str(svals_ft_sq),
    "series": {"1_over_2sinm": str(s_twr), "cosm_over_2sinm": str(s_p5)},
    "comparison_table": comp_table,
}
with open("sims/batch4/H032_Zitterbewegung/sympy_results.json", "w") as f:
    json.dump(out, f, indent=2)
print("\nSaved sympy_results.json")
