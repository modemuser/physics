"""Option B: Direct algebraic comparison of the S_8 = -1 three-vector band (CRY-805, CRY-820)
against the pair of Weyl walkers (CRY-622 and 2-component BCC Weyl walk).

Checks:
1. Exact symbolic small-K expansions of:
   - S_8 = -1 three-vector band of V*(K): theta(K) with cos(2 theta) = prod cos(K_a), carrier -1.
   - CRY-622 pair at q = 0: omega_s(K) = 2 theta(K/2) with cos(omega_s) = prod cos(K_a/2), carrier +1.
   - 2-component Weyl pair at q = 0: 2 phi_+(K/2) (same order) and phi_+(K/2) + phi_-(K/2) (rev order).
2. Exact rational-momentum eigenvalue & characteristic polynomial check at:
   - K = (pi/2, pi/2, 0) (face diagonal)
   - K = (pi/2, pi/2, pi/2) (body diagonal)
   - Generic rational half-angle point: tan(K_a/8) = (1/2, 1/3, 1/5) so cos(K_a/2), sin(K_a/2), cos(K_a), sin(K_a) are ALL rational!
   Tests whether -exp(+- i theta(K)) appears ANYWHERE among the 64 eigenvalues of V_L(K/2) (x) conj(V_R(-K/2))
   or the 4 eigenvalues of W_L(K/2) (x) conj(W_R(-K/2)).
3. Algebraic origin of the S_8 = -1 three-vector band in V*(K):
   - Exact sympy block form of V*(K) in the Walsh basis: shows phiVec block [2:5, 2:5] is
     -(cx cy cz I_3 + i (cy cz sx S_x + ...)) = -(A(K) + B(K))/2 restricted to Im(H) subset H,
     with S_8 = -1 exact (zero overlap with 1_+) because (V^2 - 1)(W - 2C) e_0 = 0.
4. Pryce's composite-photon trade-off (quantitative check of Bose commutator vs Maxwell defect).
"""
import numpy as np
import sympy as sp


def run_symbolic_expansions():
    print("=== 1. Exact symbolic small-K expansions ===")
    kappa = sp.Symbol("kappa", positive=True)
    nx, ny, nz = sp.symbols("nx ny nz", real=True)
    # Use n_x^2 + n_y^2 + n_z^2 = 1 via substitution nz^2 = 1 - nx^2 - ny^2 in final Q
    K = [kappa * nx, kappa * ny, kappa * nz]

    # 1a. theta(K) from cos(2 theta) = cos(Kx) cos(Ky) cos(Kz)
    Ct = sp.cos(K[0]) * sp.cos(K[1]) * sp.cos(K[2])
    # 2 theta = acos(Ct), expand around kappa = 0
    # Easier: Ct = 1 - (2 theta)^2/2 + (2 theta)^4/24 - ... => theta^2
    Ct_ser = sp.series(Ct, kappa, 0, 7).removeO()
    # Let 2 theta = kappa * (a1 + a3 * kappa^2 + a5 * kappa^4)
    a1, a3 = sp.symbols("a1 a3")
    two_th = kappa * (a1 + a3 * kappa**2)
    rhs = sp.series(sp.cos(two_th), kappa, 0, 5).removeO()
    diff_th = sp.Poly(Ct_ser - rhs, kappa)
    # solve order kappa^2 and kappa^4 with n^2 = 1
    n2 = nx**2 + ny**2 + nz**2
    Q = nx**2 * ny**2 + nx**2 * nz**2 + ny**2 * nz**2
    c2_coeff = sp.expand(diff_th.coeff_monomial(kappa**2))
    # c2_coeff = -n2/2 + a1^2/2 = 0 => a1 = 1 (when n2=1)
    c4_coeff = sp.expand(diff_th.coeff_monomial(kappa**4).subs(a1, 1))
    # Solve for a3 using n2 = 1 => nx^4+ny^4+nz^4 = 1 - 2 Q
    c4_sub = sp.simplify(c4_coeff.subs(nz**2, 1 - nx**2 - ny**2))
    a3_sol = sp.simplify(sp.solve(c4_sub, a3)[0])
    # Express a3_sol in terms of Q:
    Q_sub = sp.simplify(Q.subs(nz**2, 1 - nx**2 - ny**2))
    ratio_th = sp.simplify(a3_sol / Q_sub)
    print(f"S_8=-1 band theta(K): theta = (K/2) * (1 + ({ratio_th}) * Q * K^2 + O(K^4))")

    # 1b. omega_s(K) = 2 theta(K/2) from cos(omega_s) = cos(Kx/2) cos(Ky/2) cos(Kz/2)
    Cs = sp.cos(K[0] / 2) * sp.cos(K[1] / 2) * sp.cos(K[2] / 2)
    Cs_ser = sp.series(Cs, kappa, 0, 7).removeO()
    b1, b3 = sp.symbols("b1 b3")
    om_s = kappa * (b1 + b3 * kappa**2)
    rhs_om = sp.series(sp.cos(om_s), kappa, 0, 5).removeO()
    diff_om = sp.Poly(Cs_ser - rhs_om, kappa)
    d4_coeff = sp.expand(diff_om.coeff_monomial(kappa**4).subs(b1, sp.Rational(1, 2)))
    d4_sub = sp.simplify(d4_coeff.subs(nz**2, 1 - nx**2 - ny**2))
    b3_sol = sp.simplify(sp.solve(d4_sub, b3)[0])
    ratio_om = sp.simplify((2 * b3_sol) / Q_sub)
    print(f"CRY-622 pair omega_s(K) = 2 theta(K/2): omega_s = (K/2) * (1 + ({ratio_om}) * Q * K^2 + O(K^4))")

    # 1c. 2-comp Weyl walk at K/2: cos(phi_+(K/2)) = c_x c_y c_z - s_x s_y s_z with c_a = cos(K_a/4), s_a = sin(K_a/4)
    c4 = [sp.cos(K[a] / 4) for a in range(3)]
    s4 = [sp.sin(K[a] / 4) for a in range(3)]
    Cplus = c4[0] * c4[1] * c4[2] - s4[0] * s4[1] * s4[2]
    Cminus = c4[0] * c4[1] * c4[2] + s4[0] * s4[1] * s4[2]
    Cp_ser = sp.series(Cplus, kappa, 0, 5).removeO()
    Cm_ser = sp.series(Cminus, kappa, 0, 5).removeO()
    # phi_+(K/2) = K/4 - (1/8) * K^2 * nx*ny*nz + O(K^3)!! Wait let's solve!
    p1, p2, p3 = sp.symbols("p1 p2 p3")
    phi_p = kappa * p1 + kappa**2 * p2 + kappa**3 * p3
    diff_p = sp.Poly(Cp_ser - sp.series(sp.cos(phi_p), kappa, 0, 5).removeO(), kappa)
    # order kappa^2: -n2/32 + p1^2/2 = 0 => p1 = 1/4
    p2_coeff = sp.expand(diff_p.coeff_monomial(kappa**3).subs(p1, sp.Rational(1, 4)))
    p2_sol = sp.simplify(sp.solve(p2_coeff, p2)[0])
    p3_coeff = sp.expand(diff_p.coeff_monomial(kappa**4).subs({p1: sp.Rational(1, 4), p2: p2_sol, nz**2: 1 - nx**2 - ny**2}))
    p3_sol = sp.simplify(sp.solve(p3_coeff, p3)[0])
    print(f"2-comp Weyl walk 2*phi_+(K/2) = K/2 + ({2*p2_sol}) * K^2 + ({sp.factor(2*p3_sol)}) * K^3 + O(K^4)")

    # Sum phi_+(K/2) + phi_-(K/2): note p2 flips sign for phi_-, so phi_+(K/2) + phi_-(K/2) cancels p2!
    phi_m_p2 = -p2_sol
    diff_m = sp.Poly(Cm_ser - sp.series(sp.cos(kappa * sp.Rational(1, 4) + kappa**2 * phi_m_p2 + kappa**3 * p3), kappa, 0, 5).removeO(), kappa)
    p3m_coeff = sp.expand(diff_m.coeff_monomial(kappa**4).subs(nz**2, 1 - nx**2 - ny**2))
    p3m_sol = sp.simplify(sp.solve(p3m_coeff, p3)[0])
    sum_p3 = sp.simplify(p3_sol + p3m_sol)
    print(f"2-comp rev-order phi_+(K/2) + phi_-(K/2) = K/2 + ({sp.factor(sum_p3)}) * K^3 + O(K^4)")
    print(f"  Compare O(K^3) terms at n = (1,1,1)/sqrt(3) (Q = 1/3, nx*ny*nz = 1/(3 sqrt 3)):")
    sub_111 = {nx: 1 / sp.sqrt(3), ny: 1 / sp.sqrt(3), nz: 1 / sp.sqrt(3)}
    print(f"    S_8 = -1 band theta(K):       K/2 - (1/36) K^3 = {sp.N(-sp.Rational(1,36), 6)} K^3")
    print(f"    CRY-622 pair omega_s(K):      K/2 - (1/144) K^3 = {sp.N(-sp.Rational(1,144), 6)} K^3")
    print(f"    2-comp rev phi_+ + phi_-:     K/2 + ({sp.simplify(sum_p3.subs(sub_111))}) K^3 = {sp.N(sum_p3.subs(sub_111), 6)} K^3")
    # Also check (phi_+ + phi_-)(K/2) vs omega_s(K):
    # Wait: cos(phi_+) + cos(phi_-) = 2 cos((phi_+ + phi_-)/2) cos((phi_+ - phi_-)/2) = 2 c_x c_y c_z = 2 cos(omega_s)!


def run_exact_spectral_comparison():
    print("\n=== 2. Exact spectral & characteristic-polynomial check ===")
    # Build exact sympy V*(K) and W_L2(K/2)
    Lm = [
        sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]),
        sp.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]),
        sp.Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]),
    ]
    Z4 = sp.zeros(4)
    I4 = sp.eye(4)
    Rev = sp.Matrix.from_blocks(Z4, I4, I4, Z4) if hasattr(sp.Matrix, "from_blocks") else sp.BlockMatrix([[Z4, I4], [I4, Z4]]).as_explicit()
    S8 = sp.ones(8, 8) / 4 - sp.eye(8)

    def Vs_cs(cx, sx, cy, sy, cz, sz):
        Fx = cx * I4 - sx * Lm[0]
        Fy = cy * I4 - sy * Lm[1]
        Fz = cz * I4 - sz * Lm[2]
        A = Fz * Fy * Fx
        B = Fx * Fy * Fz
        D = sp.BlockMatrix([[A, Z4], [Z4, B]]).as_explicit()
        return Rev * D * S8

    # Quarter-angle rational parameterization: t_a = tan(K_a/4) in {1/2, 1/3, 1/5}
    # Then for K/2: c2_a = cos(K_a/2) = (1 - t_a^2)/(1 + t_a^2), s2_a = 2 t_a/(1 + t_a^2)
    # And for K:   c_a = cos(K_a) = c2_a^2 - s2_a^2, s_a = 2 c2_a s2_a? Wait:
    # In V*(K), arguments are c_half = cos(K_a/2), s_half = sin(K_a/2)!
    # So let tan(K_a/4) = t_a:
    #   for V_L(K/2): arguments are cos(K_a/4), sin(K_a/4) -> Wait: cos(K_a/4) = (1-u^2)/(1+u^2) if u = tan(K_a/8)!
    # Let u_a = tan(K_a/8) in {1/2, 1/3, 1/5}:
    #   c4, s4 = cos(K_a/4), sin(K_a/4) are rational -> V_L(K/2) is EXACT rational!
    #   c2, s2 = cos(K_a/2), sin(K_a/2) = c4^2 - s4^2, 2 c4 s4 are rational -> V*(K) is EXACT rational!
    u_vals = [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 5)]
    c4 = [(1 - u**2) / (1 + u**2) for u in u_vals]
    s4 = [2 * u / (1 + u**2) for u in u_vals]
    c2 = [c4[i]**2 - s4[i]**2 for i in range(3)]
    s2 = [2 * c4[i] * s4[i] for i in range(3)]

    V_K = Vs_cs(c2[0], s2[0], c2[1], s2[1], c2[2], s2[2])
    V_Khalf = Vs_cs(c4[0], s4[0], c4[1], s4[1], c4[2], s4[2])

    # Characteristic polynomials over Q!
    z = sp.Symbol("z")
    char_VK = sp.factor(V_K.charpoly(z).as_expr())
    char_VKh = sp.factor(V_Khalf.charpoly(z).as_expr())
    print("At exact rational point u = tan(K/8) = (1/2, 1/3, 1/5):")
    print("  charpoly(V*(K))     =", char_VK)
    print("  charpoly(V*(K/2))   =", char_VKh)

    # Specifically, the S_8 = -1 moving band of V*(K) has eigenvalues -e^{+- i theta(K)},
    # which satisfy z^2 + 2 cos(theta(K)) z + 1 = 0? No: -e^{+- i theta} are roots of
    # (z + e^{i theta})(z + e^{-i theta}) = z^2 + 2 cos(theta) z + 1, OR since cos(2 theta) = Pi,
    # their squares are e^{+- 2i theta}, roots of z^2 - 2 Pi z + 1 = 0, so the quartet is
    # z^4 - 2 Pi z^2 + 1 = (z^2 - 2 cos(theta) z + 1)(z^2 + 2 cos(theta) z + 1)!
    Pi_K = sp.simplify(sp.prod(c2[i]**2 - s2[i]**2 for i in range(3)))
    quartet_poly = sp.expand(z**4 - 2 * Pi_K * z**2 + 1)
    print("  Quartet factor z^4 - 2 Pi(K) z^2 + 1 =", sp.factor(quartet_poly))

    # Compare numerically (high precision) all 64 eigenvalues of V_L(K/2) (x) V_L(K/2)
    # against -exp(+- i theta(K)):
    VKh_num = np.array(V_Khalf.evalf().tolist(), dtype=float)
    VK_num = np.array(V_K.evalf().tolist(), dtype=float)
    ev_K = np.linalg.eigvals(VK_num)
    ev_Kh = np.linalg.eigvals(VKh_num)
    ev_pair64 = np.outer(ev_Kh, ev_Kh).ravel()
    # S_8 = -1 moving eigenvalues of V*(K):
    th_K = 0.5 * np.arccos(float(Pi_K.evalf()))
    targets = [-np.exp(1j * th_K), -np.exp(-1j * th_K)]
    min_dist_64 = min(abs(t - p) for t in targets for p in ev_pair64)
    print(f"  Exact Pi(K) = {Pi_K}, theta(K) = {th_K:.10f}")
    print(f"  Min distance between -exp(+- i theta(K)) and ALL 64 eigenvalues of V_L(K/2)(x)conj(V_R(-K/2)): {min_dist_64:.8f}")

    # Also test K = (pi/2, pi/2, 0) (where cos 2theta(K) = 0 => theta(K) = pi/4, -exp(+-i theta) = -(1 +- i)/sqrt(2)):
    def Vs_k(Kvec):
        return Vs_cs(
            sp.cos(Kvec[0] / 2), sp.sin(Kvec[0] / 2),
            sp.cos(Kvec[1] / 2), sp.sin(Kvec[1] / 2),
            sp.cos(Kvec[2] / 2), sp.sin(Kvec[2] / 2),
        )
    K_face = [sp.pi / 2, sp.pi / 2, 0]
    VK_face = np.array(Vs_k(K_face).evalf().tolist(), dtype=float)
    VKh_face = np.array(Vs_k([x / 2 for x in K_face]).evalf().tolist(), dtype=float)
    ev_Kh_face = np.linalg.eigvals(VKh_face)
    ev_pair64_face = np.outer(ev_Kh_face, ev_Kh_face).ravel()
    targets_face = [-np.exp(1j * np.pi / 4), -np.exp(-1j * np.pi / 4)]
    min_dist_face = min(abs(t - p) for t in targets_face for p in ev_pair64_face)
    print(f"  At K = (pi/2, pi/2, 0): S8=-1 moving eigenvalues = -exp(+- i pi/4),")
    print(f"    while CRY-622 pair (theta,theta) has phases +- omega_s = +- pi/3;")
    print(f"    min distance across ALL 64 pair eigenvalues = {min_dist_face:.8f}")

    # Also check 2-comp Weyl walk at K = (pi/2, pi/2, 0) and generic u = (1/2, 1/3, 1/5):
    def W2_num(k, sign=-1, rev=False):
        I2n = np.eye(2, dtype=complex)
        sigs = [
            np.array([[0, 1], [1, 0]], complex),
            np.array([[0, -1j], [1j, 0]], complex),
            np.array([[1, 0], [0, -1]], complex),
        ]
        Fs = [np.cos(k[a] / 2) * I2n + sign * 1j * np.sin(k[a] / 2) * sigs[a] for a in range(3)]
        return (Fs[0] @ Fs[1] @ Fs[2]) if rev else (Fs[2] @ Fs[1] @ Fs[0])

    K_gen_num = [8 * float(sp.atan(u).evalf()) for u in u_vals]  # since u = tan(K/8)
    ev_w2_same = np.outer(np.linalg.eigvals(W2_num([x / 2 for x in K_gen_num])),
                          np.linalg.eigvals(W2_num([x / 2 for x in K_gen_num]))).ravel()
    ev_w2_rev = np.outer(np.linalg.eigvals(W2_num([x / 2 for x in K_gen_num], rev=False)),
                         np.linalg.eigvals(W2_num([x / 2 for x in K_gen_num], rev=True))).ravel()
    print(f"  Min dist to 2-comp Weyl pair (same order) at generic K: {min(abs(t - p) for t in targets for p in ev_w2_same):.8f}")
    print(f"  Min dist to 2-comp Weyl pair (rev order)  at generic K: {min(abs(t - p) for t in targets for p in ev_w2_rev):.8f}")
    # Also check after stripping (-1)^t carrier from V*(K) (i.e. exp(+- i theta(K))):
    targets_stripped = [np.exp(1j * th_K), np.exp(-1j * th_K)]
    print(f"  Even after stripping (-1)^t carrier (comparing exp(+- i theta(K))):")
    print(f"    min dist to 64 eigenvalues of CRY-622 pair:      {min(abs(t - p) for t in targets_stripped for p in ev_pair64):.8f}")
    print(f"    min dist to 4 eigenvalues of 2-comp (same):      {min(abs(t - p) for t in targets_stripped for p in ev_w2_same):.8f}")
    print(f"    min dist to 4 eigenvalues of 2-comp (rev):       {min(abs(t - p) for t in targets_stripped for p in ev_w2_rev):.8f}")


def run_quaternion_origin_check():
    print("\n=== 3. Algebraic origin of the S_8 = -1 three-vector in V*(K) ===")
    cx, sx, cy, sy, cz, sz = sp.symbols("cx sx cy sy cz sz", real=True)
    Lm = [
        sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]),
        sp.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]),
        sp.Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]),
    ]
    I4 = sp.eye(4); Z4 = sp.zeros(4)
    Rev = sp.BlockMatrix([[Z4, I4], [I4, Z4]]).as_explicit()
    S8 = sp.ones(8, 8) / 4 - sp.eye(8)
    Fx = cx * I4 - sx * Lm[0]; Fy = cy * I4 - sy * Lm[1]; Fz = cz * I4 - sz * Lm[2]
    A = Fz * Fy * Fx; B = Fx * Fy * Fz
    Vs = Rev * sp.BlockMatrix([[A, Z4], [Z4, B]]).as_explicit() * S8

    walshRaw = sp.Matrix([
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, -1, -1, -1, -1],
        [1, -1, 1, -1, 1, -1, 1, -1],
        [1, -1, -1, 1, 1, -1, -1, 1],
        [1, 1, -1, -1, 1, 1, -1, -1],
        [1, -1, 1, -1, -1, 1, -1, 1],
        [1, -1, -1, 1, -1, 1, 1, -1],
        [1, 1, -1, -1, -1, -1, 1, 1],
    ]) / sp.sqrt(8)
    Vw = sp.simplify(walshRaw * Vs * walshRaw.T)

    # Check the 3x3 phiVec block [2:5, 2:5] against -(cx cy cz I_3 + i * sum S_a ...)
    Sx = sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]])
    Sy = sp.Matrix([[0, 0, sp.I], [0, 0, 0], [-sp.I, 0, 0]])
    Sz = sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]])
    block_phi = Vw[2:5, 2:5]
    expected_block = -(cx * cy * cz * sp.eye(3) + sp.I * (cy * cz * sx * Sx + cx * cz * sy * Sy + cx * cy * sz * Sz))
    print("Check phiVec 3x3 block of Vw:")
    print("  Vw[2:5, 2:5] =\n", block_phi)
    assert sp.simplify(block_phi - expected_block) == sp.zeros(3)
    print("Verified EXACTLY: Vw[2:5, 2:5] = -(cx cy cz I_3 + i (cy cz sx S_x + cx cz sy S_y + cx cy sz S_z))")

    # Also check how this arises from -(A + B)/2 on Im(H) subset H!
    # Basis of H in R^4: w0 = (1,1,1,1)/2 (identity 1_H), v_a = -L_a w0 (pure imaginary i, j, k).
    w0 = sp.Matrix([1, 1, 1, 1]) / 2
    B4 = sp.Matrix.hstack(w0, -Lm[0] * w0, -Lm[1] * w0, -Lm[2] * w0)
    assert sp.simplify(B4.T * B4 - sp.eye(4)) == sp.zeros(4)
    M_avg = sp.simplify(B4.T * (-(A + B) / 2) * B4)
    assert sp.simplify(M_avg[1:4, 1:4] - block_phi) == sp.zeros(3)
    print("Verified EXACTLY: Vw[2:5, 2:5] = -(A(K) + B(K))/2 restricted to Im(H) subset H.")
    print("  (And S_8 = -1 on the whole theta-quartet because 1_+ = e_0 lies in (V^2-1)(W-2C) = 0,")
    print("   orthogonal to all four theta eigenstates.)")


def run_pryce_tradeoff():
    print("\n=== 4. Pryce's composite-photon obstruction (quantitative) ===")
    # Consider a composite boson operator a_K = sum_q f_K(q) c_L(K/2+q) c_Rbar(K/2-q)
    # normalized by sum_q |f_K(q)|^2 = 1.
    # For a Gaussian packet f_K(q) ~ exp(-|q|^2 / (4 sigma^2)) on a discrete grid of spacing dq,
    # 1) Pauli saturation / Bose commutator deviation in state |N_K> with N photons:
    #    <0| [a_K, a_K^dag] |0> = 1, while on a 1-photon state |1_K> = a_K^dag |0>:
    #    || (a_K^dag)^2 |0> ||^2 = 2 (1 - sum_q |f_K(q)|^4)  (note: = 0 when f is supported on a single q!)
    # 2) Maxwell / dispersion defect when |q| ~ sigma:
    #    frequency variance Delta omega / omega ~ (sigma / |K|)^2 (for transverse q),
    #    and singlet / longitudinal leakage amplitude ~ sigma / |K|.
    Kmag = 0.1
    dq = 0.005
    grid = np.arange(-0.15, 0.15 + dq / 2, dq)
    QX, QY, QZ = np.meshgrid(grid, grid, grid, indexing="ij")
    Q2 = QX**2 + QY**2 + QZ**2
    print("Trade-off between Bose two-photon norm ||(a_K^dag)^2|0>||^2 = 2(1 - sum |f|^4)")
    print("and Maxwell singlet/longitudinal leak ~ sigma_q / |K| at |K| = 0.1:")
    for sigma in [0.001, 0.005, 0.01, 0.02, 0.05]:
        w = np.exp(-Q2 / (2 * sigma**2))
        f2 = w / np.sum(w)  # |f(q)|^2
        # For pure single-q (sigma -> 0), sum |f|^4 -> 1 => ||(a^dag)^2|0>||^2 -> 0
        two_photon_norm = 2.0 * (1.0 - np.sum(f2**2))
        rms_q = np.sqrt(np.sum(f2 * Q2))
        # Leading-order frequency shift from transverse q: sqrt((K/2)^2 + q_perp^2) - K/2 ~ q_perp^2 / K
        # Note <q_perp^2> = (2/3) <q^2>
        rel_freq_spread = (2.0 / 3.0) * rms_q**2 / (Kmag * (Kmag / 2.0))
        singlet_leak = rms_q / Kmag
        print(f"  sigma={sigma:.3f}: ||(a^dag)^2|0>||^2={two_photon_norm:.4f} (Bose=2), "
              f"rms(|q|)/|K|={singlet_leak:.3f}, Delta_omega/omega~{rel_freq_spread:.3f}")


if __name__ == "__main__":
    run_symbolic_expansions()
    run_exact_spectral_comparison()
    run_quaternion_origin_check()
    run_pryce_tradeoff()
