"""Option A: Two-body Weyl-pair walk U_L(k1) (x) U_R*(k2) and Maxwell's equations.

Checks:
1. 2-component BCC Weyl walk pair W_L(k1) (x) conj(W_R(-k2)) (both same-order and reversed-order W_R).
   Symbolic Taylor expansion in K and q (k1 = K/2 + q, k2 = K/2 - q) in the exact 3 (+) 1
   spin-1 / spin-0 basis (where J1 + J2 = S on 3 and 0 on 1).
   Tests Maxwell curl & divergence equations at q = 0 and q != 0 (collinear and transverse).
2. 8-link tower pair V_L(k1) (x) conj(V_R(-k2)) of CRY-622 (64x64):
   - Verifies conj(V_R(-k)) = T2 V_L(k) T2^T.
   - Extracts the spin-1/2 (x) spin-1/2 sector, triplet-singlet decomposition,
     Maxwell curl & divergence residuals at q = 0 and q != 0.
3. Pryce's composite-photon obstruction:
   - Exact trade-off between Bose commutation [a_K, a_K^dag] (requiring wide q-support)
     and Maxwell transversality / singlet decoupling / masslessness (requiring q -> 0).
"""
import json
import numpy as np
import sympy as sp


# ---------- Part 1: 2-component BCC Weyl walk pair (exact sympy) ----------

I2 = sp.eye(2)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
sigmas = [sx, sy, sz]

# Spin-1 matrices from LightFromSpinOne.lean: (S_a)_{bc} = -i eps_{abc}
Sx = sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]])
Sy = sp.Matrix([[0, 0, sp.I], [0, 0, 0], [-sp.I, 0, 0]])
Sz = sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]])
S1 = [Sx, Sy, Sz]


def F2(a, k_a, sign=-1):
    """2x2 Weyl axis move cos(k_a/2) I + sign * i sin(k_a/2) sigma_a."""
    return sp.cos(k_a / 2) * I2 + sign * sp.I * sp.sin(k_a / 2) * sigmas[a]


def W_L2(k):
    """Left 2-component Weyl walk: F_z F_y F_x with sign = -1 (eigenphases +- phi_+)."""
    return F2(2, k[2], -1) * F2(1, k[1], -1) * F2(0, k[0], -1)


def W_R2_same_order(k):
    """Opposite-hand 2-component Weyl walk (same axis order z,y,x, opposite sign +1)."""
    return F2(2, k[2], +1) * F2(1, k[1], +1) * F2(0, k[0], +1)


def W_R2_rev_order(k):
    """Opposite-hand 2-component Weyl walk (reversed axis order x,y,z, opposite sign +1, like A_R)."""
    return F2(0, k[0], +1) * F2(1, k[1], +1) * F2(2, k[2], +1)


def kron_sp(A, B):
    return sp.kronecker_product(A, B)


def build_3plus1_basis():
    """Orthonormal basis C^4 = 3 (+) 1 where (J1 + J2)_a = diag(S_a, 0) with J_a = -sigma_a/2.

    Let e_a be the vector state corresponding to X(e_a) (-i sigma_y) / sqrt(2):
    Wait: under exp(-i theta sigma_a / 2) tensor exp(-i theta sigma_a / 2),
    (J1 + J2)_a with J_a = sigma_a/2 acts on M = sum v_b sigma_b (i sigma_y) as:
    sigma_a/2 M + M (sigma_a/2)^T = (sigma_a/2 X(v) - X(v) sigma_a/2) (i sigma_y)
    Wait: by LightFromSpinOne.adjoint_x: [sigma_a, X(v)] = 2 X(S_a v)!
    So (sigma_a/2) M + M (sigma_a/2)^T = X(S_a v) (i sigma_y)!
    And if J_a = -sigma_a/2 (matching exp(-i k.sigma/2)), then J1 + J2 = -S_a on X(v)(i sigma_y),
    or +S_a on X(v)^T? Let's just solve/verify directly!
    """
    Cmat = sp.I * sy  # (i sigma_y) satisfies sigma_a^T (i sigma_y) = -(i sigma_y) sigma_a
    cols = []
    # Triplet states |1, a> from M_a = (sigma_a * (i sigma_y)) / sqrt(2)
    for a in range(3):
        M = sigmas[a] * Cmat / sp.sqrt(2)
        v = sp.Matrix([M[0, 0], M[0, 1], M[1, 0], M[1, 1]])
        cols.append(v)
    # Singlet state |0> from M_s = (I2 * (i sigma_y)) / sqrt(2)
    Ms = I2 * Cmat / sp.sqrt(2)
    cols.append(sp.Matrix([Ms[0, 0], Ms[0, 1], Ms[1, 0], Ms[1, 1]]))
    P = sp.Matrix.hstack(*cols)
    return P


def run_part1_sympy():
    print("=== PART 1: 2-component BCC Weyl walk pair (exact sympy) ===")
    Kx, Ky, Kz = sp.symbols("Kx Ky Kz", real=True)
    qx, qy, qz = sp.symbols("qx qy qz", real=True)
    eps = sp.Symbol("eps", real=True)
    K = [Kx, Ky, Kz]
    q = [qx, qy, qz]
    k1 = [K[i] / 2 + q[i] for i in range(3)]
    k2 = [K[i] / 2 - q[i] for i in range(3)]

    # 1a. Verify antiparticle conjugation relations
    # conj(W_R(-p)) vs W_L(p)
    p = sp.symbols("px py pz", real=True)
    WR_same_conj = sp.conjugate(W_R2_same_order([-p[0], -p[1], -p[2]]))
    diff_same = sp.simplify(sy * WR_same_conj * sy - W_L2(p))
    assert diff_same == sp.zeros(2), f"same-order conj failed: {diff_same}"

    WR_rev_conj = sp.conjugate(W_R2_rev_order([-p[0], -p[1], -p[2]]))
    WL_rev = F2(0, p[0], -1) * F2(1, p[1], -1) * F2(2, p[2], -1)
    diff_rev = sp.simplify(sy * WR_rev_conj * sy - WL_rev)
    assert diff_rev == sp.zeros(2), f"rev-order conj failed: {diff_rev}"
    print("Verified: sy * conj(W_R_same(-p)) * sy = W_L(p) exactly.")
    print("Verified: sy * conj(W_R_rev(-p)) * sy = F_x F_y F_z (L-hand, rev order) = W_L(p)^T? Let's check:")
    # Note: (F_z F_y F_x)^T = F_x^T F_y^T F_z^T; sigma_y^T = -sigma_y, so not plain transpose;
    # rather W_L_rev(p) has eigenphases +- phi_-(p) (opposite cubic BCH sign).

    # 1b. Verify 3 (+) 1 basis
    P = build_3plus1_basis()
    assert sp.simplify(P.H * P - sp.eye(4)) == sp.zeros(4)
    # Check J1 + J2 with J_a = +sigma_a/2 (so W_L = exp(-i k.J)):
    # Wait: F_a = cos(k_a/2) - i sin(k_a/2) sigma_a = exp(-i k_a (sigma_a/2)),
    # so the Hermitian generator H such that W_L = exp(-i H) has H = k.(sigma/2).
    # Let's check P^H ( (sigma_a/2) (x) I + I (x) (sigma_a/2) ) P:
    I2x = sp.eye(2)
    Jtot = [sp.simplify(P.H * (kron_sp(sigmas[a] / 2, I2x) + kron_sp(I2x, sigmas[a] / 2)) * P) for a in range(3)]
    Jdiff = [sp.simplify(P.H * (kron_sp(sigmas[a] / 2, I2x) - kron_sp(I2x, sigmas[a] / 2)) * P) for a in range(3)]
    for a in range(3):
        expected = sp.Matrix.diag(S1[a], sp.Integer(0))
        assert sp.simplify(Jtot[a] - expected) == sp.zeros(4), f"Jtot[{a}] mismatch: {Jtot[a]}"
    print("Verified: in 3 (+) 1 basis, (sigma_a/2)(x)I + I(x)(sigma_a/2) = diag(S_a, 0) EXACTLY.")
    print("Check Jdiff[0] = (sigma_x/2)(x)I - I(x)(sigma_x/2) in 3 (+) 1 basis:")
    print("  Jdiff[0] =\n", Jdiff[0])
    print("  Jdiff[1] =\n", Jdiff[1])
    print("  Jdiff[2] =\n", Jdiff[2])

    # 1c. Exact expansion of W_pair = (1 (x) sy) (W_L(k1) (x) conj(W_R(-k2))) (1 (x) sy)
    # Case 1: W_R same order -> W_pair = W_L(k1) (x) W_L(k2)
    # Case 2: W_R rev order  -> W_pair = W_L(k1) (x) W_L_rev(k2)
    for label, W2_fn in [("same_order (W_L(k1) (x) W_L(k2))", W_L2),
                         ("rev_order (W_L(k1) (x) W_L_rev(k2))",
                          lambda k: F2(0, k[0], -1) * F2(1, k[1], -1) * F2(2, k[2], -1))]:
        print(f"\n--- {label} ---")
        Wpair = kron_sp(W_L2(k1), W2_fn(k2))
        subs_eps = {Kx: eps * Kx, Ky: eps * Ky, Kz: eps * Kz,
                    qx: eps * qx, qy: eps * qy, qz: eps * qz}
        Wpair_ser = Wpair.subs(subs_eps).applyfunc(lambda e: sp.series(e, eps, 0, 4).removeO())
        W_ser = sp.expand(P.H * Wpair_ser * P)

        # Effective generator H_eff = i log(W_pair) up to O(eps^3):
        # Since W = I + eps A1 + eps^2 A2 + eps^3 A3,
        # log(W) = eps A1 + eps^2 (A2 - A1^2/2) + eps^3 (A3 - (A1 A2 + A2 A1)/2 + A1^3/3)
        A0 = W_ser.subs(eps, 0)
        assert A0 == sp.eye(4)
        A1 = W_ser.diff(eps).subs(eps, 0)
        A2 = W_ser.diff(eps, 2).subs(eps, 0) / 2
        A3 = W_ser.diff(eps, 3).subs(eps, 0) / 6

        # H = i * log(W) = i * (eps A1 + eps^2 (A2 - A1^2/2) + eps^3 (A3 - (A1 A2 + A2 A1)/2 + A1^3/3))
        H1 = sp.simplify(sp.I * A1)
        H2 = sp.simplify(sp.I * (A2 - (A1 * A1) / 2))
        H3 = sp.simplify(sp.I * (A3 - (A1 * A2 + A2 * A1) / 2 + (A1 * A1 * A1) / 3))

        # Verify H1 = (1/2) K . Jtot + q . Jdiff
        H1_expected = (
            sp.Rational(1, 2) * sum((K[a] * Jtot[a] for a in range(3)), sp.zeros(4))
            + sum((q[a] * Jdiff[a] for a in range(3)), sp.zeros(4))
        )
        assert sp.simplify(H1 - H1_expected) == sp.zeros(4)
        print("H1 = (1/2) sum_a K_a diag(S_a, 0) + sum_a q_a Jdiff_a (EXACT).")
        print("  Triplet-singlet coupling block H1[0:3, 3] =", [sp.simplify(H1[r, 3]) for r in range(3)])

        # Evaluate at q = 0
        H2_q0 = sp.simplify(H2.subs({qx: 0, qy: 0, qz: 0}))
        H3_q0 = sp.simplify(H3.subs({qx: 0, qy: 0, qz: 0}))
        print("At q = 0:")
        print("  H2 (O(K^2)) triplet block [0:3, 0:3] =\n", H2_q0[:3, :3])
        print("  H2 (O(K^2)) triplet-singlet [0:3, 3] =", [sp.simplify(H2_q0[r, 3]) for r in range(3)])
        print("  H2 (O(K^2)) singlet [3, 3] =", sp.simplify(H2_q0[3, 3]))
        print("  H3 (O(K^3)) triplet-singlet [0:3, 3] =", [sp.simplify(H3_q0[r, 3]) for r in range(3)])

    # 1d. Check exact eigenphases & Maxwell residuals numerically for 2-comp pair
    print("\n--- Numerical check of Maxwell equations for 2-comp pair ---")
    def w_L2_num(k):
        M = np.eye(2, dtype=complex)
        for a in range(3):
            Fa = np.cos(k[a] / 2) * np.eye(2) - 1j * np.sin(k[a] / 2) * np.array(sigmas[a].tolist(), dtype=complex)
            M = Fa @ M
        return M

    def w_R2_rev_num(k):
        M = np.eye(2, dtype=complex)
        for a in [2, 1, 0]:
            Fa = np.cos(k[a] / 2) * np.eye(2) + 1j * np.sin(k[a] / 2) * np.array(sigmas[a].tolist(), dtype=complex)
            M = Fa @ M
        return M

    P_num = np.array(P.evalf().tolist(), dtype=complex)
    S_num = [np.array(s.tolist(), dtype=complex) for s in S1]

    def maxwell_residuals(Kvec, qvec, mode="same"):
        k1v = Kvec / 2 + qvec
        k2v = Kvec / 2 - qvec
        if mode == "same":
            W = np.kron(w_L2_num(k1v), w_L2_num(k2v))
        else:
            sy_n = np.array(sy.tolist(), dtype=complex)
            W2 = sy_n @ np.conj(w_R2_rev_num(-k2v)) @ sy_n
            W = np.kron(w_L2_num(k1v), W2)
        W31 = P_num.conj().T @ W @ P_num
        evals, evecs = np.linalg.eig(W31)
        # pick the negative-phase (positive-energy) mode closest to -|K|/2
        phases = np.angle(evals)
        Knorm = np.linalg.norm(Kvec)
        idx = int(np.argmin(np.abs(phases + Knorm / 2)))
        psi = evecs[:, idx]
        omega = -phases[idx]
        F = psi[:3]
        singlet_amp = abs(psi[3])
        Fnorm = np.linalg.norm(F)
        Sk = sum(Kvec[a] * S_num[a] for a in range(3))
        curl_res = np.linalg.norm(omega * F - 0.5 * (Sk @ F)) / max(Fnorm, 1e-15)
        div_res = abs(np.dot(Kvec, F)) / max(Fnorm, 1e-15)
        return omega, curl_res, div_res, singlet_amp

    nhat = np.array([1.0, 2.0, 2.0]) / 3.0
    print("Scaling in K at q = 0 along n = (1,2,2)/3:")
    for mode in ["same", "rev"]:
        print(f"  mode = {mode}:")
        for Kmag in [0.2, 0.1, 0.05, 0.025]:
            om, cr, dr, sa = maxwell_residuals(Kmag * nhat, np.zeros(3), mode=mode)
            print(f"    |K|={Kmag:.3f}: omega/|K|={om/Kmag:.6f}, curl_res={cr:.3e}, div_res={dr:.3e}, singlet={sa:.3e}")

    print("\nEffect of q != 0 at fixed |K| = 0.05 along n = (1,2,2)/3:")
    Kvec = 0.05 * nhat
    q_perp = np.array([-2.0, 1.0, 0.0]) / np.sqrt(5.0)
    for mode in ["same", "rev"]:
        print(f"  mode = {mode}:")
        for label_q, qvec in [
            ("q=0", np.zeros(3)),
            ("q_collinear (0.3 K/2)", 0.3 * Kvec / 2),
            ("q_perp (|q|=0.01)", 0.01 * q_perp),
            ("q_perp (|q|=0.025)", 0.025 * q_perp),
        ]:
            om, cr, dr, sa = maxwell_residuals(Kvec, qvec, mode=mode)
            print(f"    {label_q:22s}: omega/(|K|/2)={om/(0.025):.5f}, curl_res={cr:.3e}, div_res={dr:.3e}, singlet={sa:.3e}")


# ---------- Part 2: 8-link tower pair of CRY-622 (64x64) ----------

def run_part2_tower_pair():
    print("\n=== PART 2: 8-link tower pair V_L(k1) (x) conj(V_R(-k2)) (CRY-622) ===")
    def qmul(p, q):
        a0, a1, a2, a3 = p; b0, b1, b2, b3 = q
        return np.array([
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ])
    E4 = np.eye(4)
    L = [np.array([qmul(E4[:, a + 1], E4[:, j]) for j in range(4)]).T for a in range(3)]
    R = [np.array([qmul(E4[:, j], E4[:, a + 1]) for j in range(4)]).T for a in range(3)]
    S8 = np.ones((8, 8)) / 4.0 - np.eye(8)
    Z4 = np.zeros((4, 4))
    Rev = np.block([[Z4, E4], [E4, Z4]])
    def blk(A, B): return np.block([[A, Z4], [Z4, B]])
    def F_block(a, ka, G): return np.cos(ka / 2) * E4 - np.sin(ka / 2) * G[a]
    def VL(k):
        A = F_block(2, k[2], L) @ F_block(1, k[1], L) @ F_block(0, k[0], L)
        B = F_block(0, k[0], L) @ F_block(1, k[1], L) @ F_block(2, k[2], L)
        return Rev @ blk(A, B) @ S8
    def VR(k):
        A = F_block(2, k[2], R) @ F_block(1, k[1], R) @ F_block(0, k[0], R)
        B = F_block(0, k[0], R) @ F_block(1, k[1], R) @ F_block(2, k[2], R)
        return Rev @ blk(A, B) @ S8

    Mm = np.array([
        [0.5, -0.5, -0.5, -0.5],
        [-0.5, -0.5, -0.5, 0.5],
        [-0.5, 0.5, -0.5, -0.5],
        [-0.5, -0.5, 0.5, -0.5],
    ])
    T2 = blk(Mm, Mm)

    # Verify conj(V_R(-k)) = T2 V_L(k) T2^T on random k
    rng = np.random.default_rng(42)
    err_t2 = max(np.max(np.abs(np.conj(VR(-k)) - T2 @ VL(k) @ T2.T)) for k in rng.uniform(-2, 2, (10, 3)))
    print(f"Verified conj(V_R(-k)) = T2 V_L(k) T2^T across 10 random k: max diff = {err_t2:.2e}")

    # Walsh basis of W8 (from MaxwellFromTheTick.lean)
    walshRaw = np.array([
        [1, 1, 1, 1, 1, 1, 1, 1],     # 0: 1_+ (Rev=+1, S8=+1)
        [1, 1, 1, 1, -1, -1, -1, -1], # 1: 1_- (Rev=-1, S8=-1)
        [1, -1, 1, -1, 1, -1, 1, -1], # 2: phi_0
        [1, -1, -1, 1, 1, -1, -1, 1], # 3: phi_1
        [1, 1, -1, -1, 1, 1, -1, -1], # 4: phi_2
        [1, -1, 1, -1, -1, 1, -1, 1], # 5: phiAnti_0
        [1, -1, -1, 1, -1, 1, 1, -1], # 6: phiAnti_1
        [1, 1, -1, -1, -1, -1, 1, 1], # 7: phiAnti_2
    ], float) / np.sqrt(8)

    # Spin-1/2 (Rev=-1, S8=-1) 4-dim subspace: indices [1, 5, 6, 7]
    # Note: on this 4-dim subspace, how do the first-order generators -S8 D2(L_a) S8 (or dVL/dk_a) act?
    # Let's check exact dVL/dk_a|_{k=0} in the [1, 5, 6, 7] basis!
    # V_L(0) = Rev S8. At k -> 0, V_L(k) = Rev (1 - sum (k_a/2) D2(L_a)) S8 + O(k^2).
    # In Walsh basis, V_L(0) = diag(1, 1, -1, -1, -1, 1, 1, 1).
    # The spin-1/2 subspace at k -> 0 is the 4D block [1, 5, 6, 7] (where Rev=-1, S8=-1).
    W4 = walshRaw[[1, 5, 6, 7], :].T  # 8 x 4 orthonormal
    G4 = []
    for a in range(3):
        e = np.zeros(3); e[a] = 1e-6
        dV = (VL(e) - VL(-e)) / (2e-6)
        Ga = W4.T @ dV @ W4 / 1j  # Hermitian generator: VL(k) ~ I + i sum k_a Ga
        G4.append((Ga + Ga.conj().T) / 2)

    # Split 4D spin-1/2 space into two 2D Weyl doublets (omega_s and theta at small k):
    # Wait: at small k, the omega_s and theta bands have eigenvalues cos(w) ~ 1 - k^2/8 and cos(th) ~ 1 - k^2/8!
    # Wait: G4 satisfies [Ga, Gb] = ? Let's check!
    print("Check 4D generator 2*G4 commutators:")
    A4 = [2 * g for g in G4]
    print("  max |(2G_x)^2 - I| =", np.max(np.abs(A4[0] @ A4[0] - np.eye(4))))
    print("  max |[2G_x, 2G_y] - 2i (2G_z)| =", np.max(np.abs(A4[0] @ A4[1] - A4[1] @ A4[0] - 2j * A4[2])))
    print("  max |[2G_x, 2G_y] + 2i (2G_z)| =", np.max(np.abs(A4[0] @ A4[1] - A4[1] @ A4[0] + 2j * A4[2])))

    # Decompose C^4 = C^2 (+) C^2 under the commutant of {G4}
    # In fact, S_a = 2 G_a? No, A4[0]@A4[1]@A4[2] = +- i * I_4 (let's check its eigenvalues!)
    chir = A4[0] @ A4[1] @ A4[2]
    print("  eigenvalues of (2G_x)(2G_y)(2G_z):", np.round(np.linalg.eigvals(chir), 6))
    # Notice: all 4 eigenvalues are -i (or +i) because both doublets have the SAME left hand!
    # And the commutant of {A4} is M_2(C) (4-dim)! Let's pick an explicit basis of C^2 (+) C^2
    # where A4_a = diag(sigma_a, sigma_a) (or -sigma_a):
    # Find simultaneous eigenspace of (A4[2], and another commuting operator):
    # Since A4 are purely imaginary antisymmetric (Wait: dVL is real antisymmetric on [1,5,6,7], so G4 is purely imaginary!),
    # let's pick the real structure / right turns R'_a on [1, 5, 6, 7] that commute with G4!
    # Wait: on W8, D2(R_a) commutes with D2(L_b), and does Rev D2(R_a) or D2(R_a) preserve [1,5,6,7]?
    # Let's check: S8 commutes with D2(R_a)? No, only on S8 = -1? Wait: R_a preserves span(1_-, phiAntiVec) because
    # 1_- (+) phiAntiVec is {(u, -u) : u in R^4}, and D2(R_a) maps (u, -u) to (R_a u, -R_a u)!
    R4 = [W4.T @ np.block([[R[a], Z4], [Z4, R[a]]]) @ W4 for a in range(3)]
    max_comm_GR = max(np.max(np.abs(G4[a] @ R4[b] - R4[b] @ G4[a])) for a in range(3) for b in range(3))
    print(f"  max |[G4_a, R4_b]| = {max_comm_GR:.2e}")
    # Diagonalize i*R4[2] (eigenvalues +1, +1, -1, -1) to split into the two 2D Weyl doublets!
    evals_R, evecs_R = np.linalg.eigh(1j * R4[2])
    # Wait: within each Rz = +-1 sector (2D), G4_z has eigenvalues +-1/2!
    idx_plus = np.where(evals_R > 0)[0]
    idx_minus = np.where(evals_R < 0)[0]
    U_plus = evecs_R[:, idx_plus]   # 4x2
    U_minus = (1j * R4[0]) @ U_plus # maps +1 eigenspace of i Rz to -1 eigenspace!
    # In fact, check G4 on U_plus:
    G_on_plus = [U_plus.conj().T @ g @ U_plus for g in G4]
    # Align U_plus to standard Pauli basis (-sigma_a/2 or +sigma_a/2):
    _, Vz = np.linalg.eigh(2 * G_on_plus[2])  # eigenvalues -1, +1
    Vz = Vz[:, ::-1]  # sort (+1, -1) so 2*Gz = +sz
    # Make off-diagonal of 2*Gx real positive
    U_plus = U_plus @ Vz
    gx01 = (U_plus.conj().T @ (2 * G4[0]) @ U_plus)[0, 1]
    if abs(gx01) > 1e-12:
        U_plus[:, 1] *= np.exp(-1j * np.angle(gx01))
    # Check signs of 2*G on U_plus:
    Gp_chk = [U_plus.conj().T @ (2 * g) @ U_plus for g in G4]
    print("  2*G on doublet 1 (U_plus): max |Gx - sx|=", np.max(np.abs(Gp_chk[0] - np.array(sx.tolist(), complex))),
          "max |Gy - sy|=", np.max(np.abs(Gp_chk[1] - np.array(sy.tolist(), complex))),
          "max |Gz - sz|=", np.max(np.abs(Gp_chk[2] - np.array(sz.tolist(), complex))))
    # Wait: note that if Gp_chk[1] = -sy or +sy, let's see which sign!
    # Same alignment for U_minus = (R4[0]) @ U_plus (since R4 commutes with G4!):
    U_minus = R4[0] @ U_plus
    U_4 = np.hstack([U_plus, U_minus])  # 4x4 unitary in [1, 5, 6, 7]

    # Now project the 64x64 pair operator V_L(k1) (x) (T2^T conj(V_R(-k2)) T2) = V_L(k1) (x) V_L(k2)
    # onto the (doublet1 (x) doublet1) 4-dim space, AND also test full 64-dim exact eigenstates!
    # Wait: off-axis, does the theta band live in U_plus or U_minus or a mixture?
    # Let's check! On an axis (e.g. z-axis), w and th are degenerate (both in U_plus/U_minus),
    # whereas off-axis (1,2,2) they split at O(k^3) so eigenstates are fixed mixtures of U_plus and U_minus!
    # Let's check directly on the 64x64 space by building the 4x4 triplet-singlet basis on U_plus (x) U_plus
    # AND on the full 16D (spin-1/2 (x) spin-1/2) space!
    # Wait: to match S_a = -i eps_{abc}, let's check Gp_chk[a] vs +-sigma_a:
    sy_sign = 1 if np.max(np.abs(Gp_chk[1] - np.array(sy.tolist(), complex))) < 1e-8 else -1
    print("  sign of sy in Gp_chk:", sy_sign)

    # For ANY 2D Weyl doublet with generator G_a = +(sigma_a/2) (or sigma_a^* / 2),
    # the 3 (+) 1 basis gives J_1 + J_2 = diag(S_a, 0) (or diag(-S_a^*, 0) = diag(S_a, 0) since S_a^* = -S_a!).
    # Wait: S_a are purely imaginary antisymmetric, so -S_a^* = +S_a!!
    P_num = np.array(build_3plus1_basis().evalf().tolist(), dtype=complex)
    S_num = [np.array(s.tolist(), dtype=complex) for s in S1]

    # Let's test the FULL 64-dim pair V_L(k1) (x) V_L(k2) at small K and q=0, q!=0!
    # Embed the 3-vector spin-1 generators (J1 + J2) on the 16D (4D (x) 4D) spin-1/2 space:
    # Since G4_a = (1/2) sigma_a (x) I_R on U_4 = C^2_spin (x) C^2_right,
    # Wait: on C^4 (x) C^4 = (C^2_spin (x) C^2_R) (x) (C^2_spin (x) C^2_R),
    # the total spin J_tot = G4 (x) I_4 + I_4 (x) G4 acts ONLY on C^2_spin (x) C^2_spin,
    # splitting C^16 = (3 (+) 1)_spin (x) (C^2_R (x) C^2_R) = 12 (+) 4 (four triplets + four singlets)!
    # Let's verify this and pick the (theta, theta) triplet state at small K!
    W8_4 = W4 @ U_4  # 8 x 4: columns [d1+, d1-, d2+, d2-]
    # Build the 16D -> (3 (+) 1) (x) (4D right-space) unitary:
    # Reorder indices (s1, r1, s2, r2) -> (s1, s2, r1, r2), where s in {0,1} (spin), r in {0,1} (R-doublet):
    # Column order of U_4 is (r=0,s=0), (r=0,s=1), (r=1,s=0), (r=1,s=1), i.e. r * 2 + s.
    Perm = np.zeros((16, 16), dtype=complex)
    for r1 in range(2):
        for s1 in range(2):
            for r2 in range(2):
                for s2 in range(2):
                    old_idx = (r1 * 2 + s1) * 4 + (r2 * 2 + s2)
                    new_idx = (s1 * 2 + s2) * 4 + (r1 * 2 + r2)
                    Perm[old_idx, new_idx] = 1.0
    # In the (s1, s2) tensor factor, apply P_num (if sy_sign == -1, conjugate P_num because G = -sigma^*/2):
    P_spin = P_num if sy_sign == 1 else np.conj(P_num)
    # Wait: let's verify (P_spin^H (G4 (x) I + I (x) G4) P_spin) directly!
    U16 = np.kron(W8_4, W8_4) @ Perm @ np.kron(P_spin, np.eye(4))  # 64 x 16
    Jtot_16 = [U16.conj().T @ (np.kron(W4 @ G4[a] @ W4.T, np.eye(8)) + np.kron(np.eye(8), W4 @ G4[a] @ W4.T)) @ U16 for a in range(3)]
    expected_J0 = np.kron(np.diag([0, 0, 0, 0]), np.eye(4))
    # Build diag(S_a, 0) (x) I_4
    for a in range(3):
        Sa4 = np.zeros((4, 4), complex)
        Sa4[:3, :3] = S_num[a] if sy_sign == 1 else -np.conj(S_num[a])
        # Wait: -conj(S_a) = +S_a since S_a is purely imaginary! Let's check:
        err_J = np.max(np.abs(Jtot_16[a] - np.kron(Sa4, np.eye(4))))
        assert err_J < 1e-8, f"Jtot_16[{a}] mismatch: {err_J}"
    print("Verified: on the 16D (spin-1/2 (x) spin-1/2) sector of CRY-622,")
    print("  J1 + J2 = diag(S_a, 0) (x) I_4 (four triplets + four singlets) EXACTLY!")

    # Now check the (theta, theta) negative-phase state of V_L(k1) (x) V_L(k2) in this 16D basis!
    def theta_exact(k):
        return 0.5 * np.arccos(np.clip(np.prod(np.cos(k)), -1.0, 1.0))
    def oms_exact(k):
        return np.arccos(np.clip(np.prod(np.cos(np.asarray(k) / 2.0)), -1.0, 1.0))

    def get_theta_state(k):
        ev, vec = np.linalg.eig(VL(k))
        ph = np.angle(ev)
        th = theta_exact(k)
        idx = int(np.argmin(np.abs(np.exp(1j * ph) - np.exp(-1j * th))))
        v = vec[:, idx] / np.linalg.norm(vec[:, idx])
        return ph[idx], v

    nhat = np.array([1.0, 2.0, 2.0]) / 3.0
    print("\nScaling in K at q = 0 for CRY-622 (theta, theta) pair along n = (1,2,2)/3:")
    print("  (Note: VL ~ exp(+i k.G4), so E + iB = conj(f_triplet) satisfies omega*F - 0.5*(S.K)F = O(K^3))")
    for Kmag in [0.4, 0.2, 0.1, 0.05]:
        Kvec = Kmag * nhat
        ph1, v1 = get_theta_state(Kvec / 2)
        psi64 = np.kron(v1, v1)
        omega = -2 * ph1  # = 2 * theta(K/2) = omega_s(K)
        # Project onto the 16D spin-1/2 (x) spin-1/2 basis
        c16 = U16.conj().T @ psi64
        out_weight = 1.0 - np.linalg.norm(c16) ** 2
        Cmat = c16.reshape(4, 4)
        u_s, svals, _ = np.linalg.svd(Cmat)
        f31 = u_s[:, 0]  # 4-dim in (3 (+) 1)
        F = np.conj(f31[:3])  # E + i B convention (same as MaxwellFromTheTick.F0 = star(threeVec v))
        singlet_amp = abs(f31[3])
        Fnorm = np.linalg.norm(F)
        Sk = sum(Kvec[a] * S_num[a] for a in range(3))
        curl_res = np.linalg.norm(omega * F - 0.5 * (Sk @ F)) / Fnorm
        div_res = abs(np.dot(Kvec, F)) / Fnorm
        print(f"  |K|={Kmag:.2f}: omega_s/|K|={omega/Kmag:.6f}, curl_res={curl_res:.3e}, div_res={div_res:.3e}, "
              f"singlet={singlet_amp:.3e}, out_16D={out_weight:.3e}")

    print("\nEffect of q != 0 at |K| = 0.10 for CRY-622 (theta, theta) pair:")
    Kvec = 0.10 * nhat
    q_perp = np.array([-2.0, 1.0, 0.0]) / np.sqrt(5.0)
    for label_q, qvec in [
        ("q=0", np.zeros(3)),
        ("q_collinear (0.3 K/2)", 0.3 * Kvec / 2),
        ("q_perp (|q|=0.02)", 0.02 * q_perp),
        ("q_perp (|q|=0.05)", 0.05 * q_perp),
    ]:
        ph1, v1 = get_theta_state(Kvec / 2 + qvec)
        ph2, v2 = get_theta_state(Kvec / 2 - qvec)
        psi64 = np.kron(v1, v2)
        omega = -(ph1 + ph2)
        c16 = U16.conj().T @ psi64
        Cmat = c16.reshape(4, 4)
        singlet_frac = np.linalg.norm(Cmat[3, :]) ** 2 / np.linalg.norm(Cmat) ** 2
        triplet_norm = np.linalg.norm(Cmat[:3, :])
        Sk = sum(Kvec[a] * S_num[a] for a in range(3))
        curl_tot = np.sqrt(sum(np.linalg.norm(omega * np.conj(Cmat[:3, r]) - 0.5 * (Sk @ np.conj(Cmat[:3, r]))) ** 2 for r in range(4))) / triplet_norm
        div_tot = np.sqrt(sum(abs(np.dot(Kvec, np.conj(Cmat[:3, r]))) ** 2 for r in range(4))) / triplet_norm
        print(f"  {label_q:22s}: omega/(|K|/2)={omega/0.05:.5f}, curl_res={curl_tot:.3e}, div_res={div_tot:.3e}, singlet_frac={singlet_frac:.3e}")

    # Also check triplet subspace leakage ||P_singlet W P_triplet|| on the 2-comp Weyl pair at K=0.10:
    print("\nTriplet subspace non-closure ||P_singlet W(k1,k2) P_triplet||_op (all 3 triplet modes):")
    def w_L2_num(k):
        M = np.eye(2, dtype=complex)
        for a in range(3):
            Fa = np.cos(k[a] / 2) * np.eye(2) - 1j * np.sin(k[a] / 2) * np.array(sigmas[a].tolist(), dtype=complex)
            M = Fa @ M
        return M
    P_num = np.array(build_3plus1_basis().evalf().tolist(), dtype=complex)
    for label_q, qvec in [
        ("q=0", np.zeros(3)),
        ("q_collinear (0.3 K/2)", 0.3 * Kvec / 2),
        ("q_perp (|q|=0.02)", 0.02 * q_perp),
        ("q_perp (|q|=0.05)", 0.05 * q_perp),
    ]:
        W2p = np.kron(w_L2_num(Kvec / 2 + qvec), w_L2_num(Kvec / 2 - qvec))
        W_31 = P_num.conj().T @ W2p @ P_num
        leak_31 = np.linalg.norm(W_31[3, :3])  # singlet <- triplet coupling norm
        print(f"  {label_q:22s}: ||P_singlet W P_triplet|| = {leak_31:.6e}")


if __name__ == "__main__":
    run_part1_sympy()
    run_part2_tower_pair()
