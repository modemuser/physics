"""Independent verification of Renou functional SOS bound, symmetries, and tower algebra.
Does NOT import anything from sims/run1790/.
"""
import numpy as np
from scipy.optimize import minimize

PAIRS = [(0, 1), (0, 2), (1, 2)]
OUTCOMES = [(0, 0), (0, 1), (1, 0), (1, 1)]


def signs_1790(b):
    b1, b2 = b
    return [(-1) ** b1, (-1) ** b2, -((-1) ** (b1 + b2))]


def signs_plus_one(b):
    b1, b2 = b
    return [(-1) ** b1, (-1) ** b2, ((-1) ** (b1 + b2))]


def eval_functional(rho_ab1, rho_b2c, A_ops, C_ops, Pi_b, sign_fn=signs_1790):
    """Evaluate T = sum_b sum_{j=1..3} [ s_{P_j}(b) (<A_P C_j0>_b + <A_P C_j1>_b)
                                         + s_{Q_j}(b) (<A_Q C_j0>_b - <A_Q C_j1>_b) ]
    directly from density matrices on (A, B1) and (B2, C).
    """
    dA, dB1 = int(round(np.sqrt(rho_ab1.shape[0]))), None
    # infer dims from A_ops[0] and C_ops[0]
    dA = A_ops[0].shape[0]
    dC = C_ops[0].shape[0]
    dB1 = rho_ab1.shape[0] // dA
    dB2 = rho_b2c.shape[0] // dC

    # Build rho_total in order (A, B1, B2, C)
    rho = np.kron(rho_ab1, rho_b2c).reshape(dA, dB1, dB2, dC, dA, dB1, dB2, dC)
    total = 0.0
    p_bs = []
    for k, b in enumerate(OUTCOMES):
        Pb = Pi_b[k].reshape(dB1, dB2, dB1, dB2)
        # Contract B1, B2 with Pb: tr_B((I_A x Pb x I_C) rho)
        # rho[a,b1,b2,c, a',b1',b2',c'] * Pb[b1',b2', b1,b2] -> rhoAC[a,c,a',c']
        rhoAC = np.einsum('abcdABCD,BDbd->acAC', rho, Pb, optimize=True).reshape(dA * dC, dA * dC)
        p_b = float(np.real(np.trace(rhoAC)))
        p_bs.append(p_b)
        s = sign_fn(b)
        G = np.zeros((dA * dC, dA * dC), dtype=complex)
        for j, (P, Q) in enumerate(PAIRS):
            c0, c1 = C_ops[2 * j], C_ops[2 * j + 1]
            G = G + s[P] * np.kron(A_ops[P], c0 + c1) + s[Q] * np.kron(A_ops[Q], c0 - c1)
        total += float(np.real(np.trace(G @ rhoAC)))
    return total, p_bs


def check_part1_sos_and_symmetries():
    print("=== PART 1: Functional T, SOS Upper Bound, and Sign Symmetries ===")
    # 1. Check sign vectors
    for name, sfn in [("run1790 (s1*s2*s3 = -1)", signs_1790), ("+1 product (s1*s2*s3 = +1)", signs_plus_one)]:
        prods = [np.prod(sfn(b)) for b in OUTCOMES]
        vecs = [sfn(b) for b in OUTCOMES]
        print(f"  {name}: vectors={vecs}, products={prods}")

    # 2. Check exact SOS identity on random complex Hermitian contractions (A_x^2 <= I, C_z^2 <= I)
    rng = np.random.default_rng(42)
    max_sos_err = 0.0
    for trial in range(10):
        dA, dC = 3, 4
        def rand_contraction(d):
            M = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            M = (M + M.conj().T) / 2
            w, V = np.linalg.eigh(M)
            w = np.clip(w, -1.0, 1.0)
            return (V * w) @ V.conj().T

        A = [rand_contraction(dA) for _ in range(3)]
        C = [rand_contraction(dC) for _ in range(6)]
        IA = np.eye(dA, dtype=complex)
        IC = np.eye(dC, dtype=complex)
        IAC = np.eye(dA * dC, dtype=complex)

        for b in OUTCOMES:
            s = signs_1790(b)
            for j, (P, Q) in enumerate(PAIRS):
                A0 = s[P] * np.kron(A[P], IC)
                A1 = s[Q] * np.kron(A[Q], IC)
                C0 = np.kron(IA, C[2 * j])
                C1 = np.kron(IA, C[2 * j + 1])
                S_bj = A0 @ (C0 + C1) + A1 @ (C0 - C1)
                R0 = A0 - (C0 + C1) / np.sqrt(2)
                R1 = A1 - (C0 - C1) / np.sqrt(2)
                slack = (
                    (IAC - A0 @ A0)
                    + (IAC - A1 @ A1)
                    + (IAC - C0 @ C0)
                    + (IAC - C1 @ C1)
                )
                rhs = (R0 @ R0 + R1 @ R1 + slack) / np.sqrt(2)
                lhs = 2 * np.sqrt(2) * IAC - S_bj
                err = np.linalg.norm(lhs - rhs)
                max_sos_err = max(max_sos_err, err)
                # Verify PSD of lhs
                evals = np.linalg.eigvalsh((lhs + lhs.conj().T) / 2)
                assert np.min(evals) > -1e-12, f"Negative eigenvalue {np.min(evals)}"
    print(f"  Exact operator SOS identity 2*sqrt(2)*I - S_bj == (R0^2+R1^2+slack)/sqrt(2): max diff = {max_sos_err:.2e}")

    # 3. Verify complex strategy saturation and equivalence between signs_1790 and signs_plus_one
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    P3 = [Z, X, Y]
    C_cplx = []
    for p, q in PAIRS:
        C_cplx.append((P3[p] + P3[q]) / np.sqrt(2))
        C_cplx.append((P3[p] - P3[q]) / np.sqrt(2))

    phi_plus = np.array([1, 0, 0, 1], dtype=complex) / np.sqrt(2)
    rho_phi = np.outer(phi_plus, phi_plus.conj())

    Pi_bell = []
    bell_corrs = []
    for b1, b2 in OUTCOMES:
        U = np.linalg.matrix_power(X, b1) @ np.linalg.matrix_power(Z, b2)
        v = np.kron(U, I2) @ phi_plus
        Pi_bell.append(np.outer(v, v.conj()))
        # check <ZZ>, <XX>, <YY> on v
        bell_corrs.append([float(np.real(v.conj() @ np.kron(O, O) @ v)) for O in P3])
    print("  Bell basis expectation values (<ZZ>, <XX>, <YY>):", bell_corrs)
    print("  Matches signs_1790:", all(np.allclose(bc, signs_1790(b)) for bc, b in zip(bell_corrs, OUTCOMES)))

    T_cplx, p_bs = eval_functional(rho_phi, rho_phi, P3, C_cplx, Pi_bell, signs_1790)
    print(f"  Complex strategy T = {T_cplx:.15f}, 6*sqrt(2) = {6*np.sqrt(2):.15f}, diff = {abs(T_cplx - 6*np.sqrt(2)):.2e}")
    print(f"  p(b) = {p_bs}")

    # Equivalence with signs_plus_one: flip A[2] -> -A[2] (or conjugate C)
    P3_flipY = [Z, X, -Y]
    T_eq1, _ = eval_functional(rho_phi, rho_phi, P3_flipY, C_cplx, Pi_bell, signs_plus_one)
    # Alternatively, swap C_{20}<->C_{21} and C_{30}<->C_{31} (or conjugate C -> C* which sends Y -> -Y)
    C_conj = [c.conj() for c in C_cplx]
    # Note: for (Phi+), (I x C*) gives <YY> -> -<YY>, wait: also need Bell basis conjugated (no change since real? No, XZ|Phi+> is imag!)
    Pi_bell_conj = [p.conj() for p in Pi_bell]
    T_eq2, _ = eval_functional(rho_phi, rho_phi, P3, C_conj, Pi_bell_conj, signs_plus_one)
    print(f"  Equivalence check (signs_plus_one with A3->-A3): T = {T_eq1:.15f}")
    print(f"  Equivalence check (signs_plus_one with C->C*, Pi->Pi*): T = {T_eq2:.15f}")

    # Spectrum of total Bell operator sum_b G_AC(b) x Pi_b
    B_op = np.zeros((16, 16), dtype=complex)
    for k, b in enumerate(OUTCOMES):
        s = signs_1790(b)
        G = np.zeros((4, 4), dtype=complex)
        for j, (P, Q) in enumerate(PAIRS):
            c0, c1 = C_cplx[2 * j], C_cplx[2 * j + 1]
            G = G + s[P] * np.kron(P3[P], c0 + c1) + s[Q] * np.kron(P3[Q], c0 - c1)
        # Reorder to A, B1, B2, C
        G4 = G.reshape(2, 2, 2, 2)
        P4 = Pi_bell[k].reshape(2, 2, 2, 2)
        term = np.einsum('acAC,bdBD->abcdABCD', G4, P4).reshape(16, 16)
        B_op += term
    evals = np.sort(np.linalg.eigvalsh((B_op + B_op.conj().T) / 2))
    print(f"  Bell operator eigenvalues (min, max): {evals[0]:.6f}, {evals[-1]:.6f}; mult of 6*sqrt(2): {np.sum(np.abs(evals - 6*np.sqrt(2)) < 1e-10)}")


def check_part2_tower_algebra():
    print("\n=== PART 2: Tower Operators and Algebraic Structure ===")
    # Copied directly from Physics/SpaceTime/CombinedTick.lean and RightHandIsBackward.lean
    Lx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]], float)
    Ly = np.array([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]], float)
    Lz = np.array([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], float)
    Rx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]], float)
    Ry = np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]], float)
    Rz = np.array([[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]], float)

    I4 = np.eye(4)
    O4 = np.zeros((4, 4))
    D2 = lambda X, Y: np.block([[X, O4], [O4, Y]])
    Rev = np.block([[O4, I4], [I4, O4]])
    Zfb = D2(I4, -I4)
    Jh = lambda X: Rev @ D2(X, X)

    JL = Jh(Lx)
    JR = Jh(Rx)
    e0 = np.zeros(8); e0[0] = 1.0

    # Verify quaternion relations & commutativity
    for nm, (X, Y, Z) in [("L", (Lx, Ly, Lz)), ("R", (Rx, Ry, Rz))]:
        assert np.allclose(X @ X, -I4) and np.allclose(Y @ Y, -I4) and np.allclose(Z @ Z, -I4)
        assert np.allclose(X.T, -X) and np.allclose(Y.T, -Y) and np.allclose(Z.T, -Z)
    assert np.allclose(Lx @ Ly, Lz) and np.allclose(Rx @ Ry, -Rz) # right mult satisfies i*j = k on right -> R_x R_y = -R_z
    for La in [Lx, Ly, Lz]:
        for Ra in [Rx, Ry, Rz]:
            assert np.allclose(La @ Ra, Ra @ La)

    def mat_algebra_dim(gens, n):
        basis = [np.eye(n).ravel()]
        def try_add(M):
            v = M.ravel()
            B = np.array(basis).T
            coef, *_ = np.linalg.lstsq(B, v, rcond=None)
            if np.linalg.norm(v - B @ coef) > 1e-9:
                basis.append(v)
                return True
            return False
        for g in gens:
            try_add(g)
        changed = True
        while changed:
            changed = False
            for a in list(basis):
                for b in list(basis):
                    if try_add(a.reshape(n, n) @ b.reshape(n, n)):
                        changed = True
        return [b.reshape(n, n) for b in basis]

    def commutant_basis(gens, n):
        # M g - g M = 0 -> linear system on vec(M)
        eqs = []
        I = np.eye(n)
        for g in gens:
            # row-major: (M g)_{ij} = sum_k M_{ik} g_{kj} -> kron(I, g.T) vec(M)
            # (g M)_{ij} = sum_k g_{ik} M_{kj} -> kron(g, I) vec(M)
            eqs.append(np.kron(I, g.T) - np.kron(g, I))
        A = np.vstack(eqs)
        _, s, vt = np.linalg.svd(A)
        tol = 1e-9 * max(s[0], 1.0)
        null = vt[s <= tol]
        return [v.reshape(n, n) for v in null]

    for label, J, I_list in [
        ("Left (J_L, I=D2(Ra,Ra))", JL, [D2(Rx, Rx), D2(Ry, Ry), D2(Rz, Rz)]),
        ("Right (J_R, I=D2(La,La))", JR, [D2(Lx, Lx), D2(Ly, Ly), D2(Lz, Lz)]),
    ]:
        print(f"  -- {label} --")
        assert np.allclose(J @ J, -np.eye(8)) and np.allclose(J.T, -J)
        assert np.allclose(Zfb @ J, -J @ Zfb)
        gens = [Zfb, J @ Zfb]
        alg = mat_algebra_dim(gens, 8)
        com = commutant_basis(gens, 8)
        dcom = commutant_basis(com, 8)
        # Centre of algebra and commutant
        alg_centre = [c for c in alg if all(np.allclose(c @ a, a @ c) for a in alg)]
        com_centre = [c for c in com if all(np.allclose(c @ a, a @ c) for a in com)]
        # Rebit plane projector
        e1 = J @ e0
        P_plane = np.outer(e0, e0) + np.outer(e1, e1)
        B_plane = np.column_stack([e0, e1])
        obs_plane = [B_plane.T @ g @ B_plane for g in gens]
        com_plane = commutant_basis(obs_plane, 2)
        print(f"    dim(alg{{Z, JZ}}) = {len(alg)}, dim(commutant) = {len(com)}, dim(double commutant) = {len(dcom)}")
        print(f"    dim(plane commutant) = {len(com_plane)}")

        for ax, I in zip(['x', 'y', 'z'], I_list):
            assert np.allclose(I @ I, -np.eye(8))
            assert np.allclose(I.T, -I)
            assert np.allclose(I @ Zfb, Zfb @ I) and np.allclose(I @ J, J @ I)
            p_norm = np.linalg.norm(P_plane @ I @ e0)
            Y = I @ J
            assert np.allclose(Y, Y.T) and np.allclose(Y @ Y, np.eye(8))
            assert np.allclose(Y @ Zfb, -Zfb @ Y) and np.allclose(Y @ (J @ Zfb), -(J @ Zfb) @ Y)
            alg3 = mat_algebra_dim([Zfb, J @ Zfb, Y], 8)
            com3 = commutant_basis([Zfb, J @ Zfb, Y], 8)
            print(f"    axis {ax}: |P I e0|={p_norm:.2e}, dim(alg{{Z,JZ,IJ}})={len(alg3)}, dim(com3)={len(com3)}")

    # Check pair state psi and overlaps with ALL 9 axis pairs
    psi = (np.outer(e0, e0) + np.outer(JL @ e0, JR @ e0)) / np.sqrt(2)
    psi_vec = psi.reshape(-1)
    assert np.allclose(JL @ psi + psi @ JR.T, 0)
    print("  -- Tower pair psi --")
    print("    (J_L x 1 + 1 x J_R) psi = 0 verified")

    I_left = [D2(Rx, Rx), D2(Ry, Ry), D2(Rz, Rz)]
    I_right_L = [D2(Lx, Lx), D2(Ly, Ly), D2(Lz, Lz)]
    I_right_R = [D2(Rx, Rx), D2(Ry, Ry), D2(Rz, Rz)]

    max_ov_RL = 0.0
    max_norm_err_RL = 0.0
    for a, I1 in enumerate(I_left):
        for b, I2 in enumerate(I_right_L):
            ov = abs(float(psi_vec @ np.kron(I1, I2) @ psi_vec))
            nrm = float(np.linalg.norm((np.kron(I1, np.eye(8)) - np.kron(np.eye(8), I2)) @ psi_vec))
            max_ov_RL = max(max_ov_RL, ov)
            max_norm_err_RL = max(max_norm_err_RL, abs(nrm - np.sqrt(2)))
    print(f"    All 9 pairs (D2(Ra,Ra) x D2(Lb,Lb)): max |<psi|(I1 x I2)|psi>| = {max_ov_RL:.2e}, max ||(I1 x 1 - 1 x I2)psi| - sqrt(2)| = {max_norm_err_RL:.2e}")

    max_ov_RR = 0.0
    for a, I1 in enumerate(I_left):
        for b, I2 in enumerate(I_right_R):
            ov = abs(float(psi_vec @ np.kron(I1, I2) @ psi_vec))
            max_ov_RR = max(max_ov_RR, ov)
    print(f"    All 9 pairs (D2(Ra,Ra) x D2(Rb,Rb)): max |<psi|(I1 x I2)|psi>| = {max_ov_RR:.2e}")

    # Evaluate Options C, R0, internal I = second factor, and R' (2-sector)
    rho_psi = np.outer(psi_vec, psi_vec.conj())
    # Note: source 1 = (A:L, B1:R), source 2 = (B2:L, C:R) -> both use psi = (e0 x e0 + J_L e0 x J_R e0)/sqrt2!
    # Wait! In source 2, B2 is L and C is R, so rho_b2c is STILL rho_psi!
    # Check Bob's Bell basis on (B1:R, B2:L):
    psi_B1B2 = (np.outer(e0, e0) + np.outer(JR @ e0, JL @ e0)) / np.sqrt(2)
    psi_B_vec = psi_B1B2.reshape(-1)
    X_B1 = JR @ Zfb
    Z_B1 = Zfb
    PiB = []
    for b1, b2 in OUTCOMES:
        Op = np.linalg.matrix_power(X_B1, b1) @ np.linalg.matrix_power(Z_B1, b2)
        v = np.kron(Op, np.eye(8)) @ psi_B_vec
        PiB.append(np.outer(v, v.conj()))
    rest = np.eye(64) - sum(PiB)
    rho1_B1 = np.trace(rho_psi.reshape(8, 8, 8, 8), axis1=0, axis2=2)
    rho2_B2 = np.trace(rho_psi.reshape(8, 8, 8, 8), axis1=1, axis2=3)
    w_rest = float(np.real(np.trace(rest @ np.kron(rho1_B1, rho2_B2))))
    print(f"    Weight of Bob's complement projector 'rest' on tower sources: {w_rest:.2e}")
    PiB_comp = [PiB[0] + rest] + PiB[1:]

    # Option C: central i
    PA_C = [Zfb.astype(complex), (JL @ Zfb).astype(complex), 1j * JL]
    PC_C = [Zfb.astype(complex), (JR @ Zfb).astype(complex), 1j * JR]
    C_C = []
    for p, q in PAIRS:
        C_C += [(PC_C[p] + PC_C[q]) / np.sqrt(2), (PC_C[p] - PC_C[q]) / np.sqrt(2)]
    TC, pC = eval_functional(rho_psi, rho_psi, PA_C, C_C, PiB_comp)
    print(f"    Option C (central i): T = {TC:.15f}, diff from 6*sqrt(2) = {abs(TC - 6*np.sqrt(2)):.2e}, p(b)={pC}")

    # Check pair correlations under central i
    cZZ = float(np.real(psi_vec @ np.kron(Zfb, Zfb) @ psi_vec))
    cXX = float(np.real(psi_vec @ np.kron(JL @ Zfb, JR @ Zfb) @ psi_vec))
    cYY = float(np.real(psi_vec.conj() @ np.kron(1j * JL, 1j * JR) @ psi_vec))
    print(f"    Tower pair correlations under central i: ZZ={cZZ:.6f}, XX={cXX:.6f}, YY={cYY:.6f}")

    # Option: internal i = second factor I
    I_A = D2(Rz, Rz); I_C = D2(Lz, Lz)
    PA_I = [Zfb, JL @ Zfb, I_A @ JL]
    PC_I = [Zfb, JR @ Zfb, I_C @ JR]
    C_I = []
    for p, q in PAIRS:
        C_I += [(PC_I[p] + PC_I[q]) / np.sqrt(2), (PC_I[p] - PC_I[q]) / np.sqrt(2)]
    TI, pI = eval_functional(rho_psi, rho_psi, PA_I, C_I, PiB_comp)
    print(f"    Internal second-factor I (Y=IJ, tower pair): T = {TI:.15f}, 4*sqrt(2) = {4*np.sqrt(2):.15f}, diff = {abs(TI - 4*np.sqrt(2)):.2e}")

    # Option R0: tower analysers A(a) = cos 2a Z + sin 2a JZ, real Bell measurement
    def AnL(a): return np.cos(2 * a) * Zfb + np.sin(2 * a) * (JL @ Zfb)
    def AnR(a): return np.cos(2 * a) * Zfb + np.sin(2 * a) * (JR @ Zfb)
    PiB_real = [p.real for p in PiB_comp]
    Phi_pure = np.einsum('ab,cd->abcd', psi, psi)
    def eval_R0_fast(A_ops, C_ops):
        tot = 0.0
        for k, b in enumerate(OUTCOMES):
            s = signs_1790(b)
            G = np.zeros((64, 64))
            for j, (P, Q) in enumerate(PAIRS):
                c0, c1 = C_ops[2 * j], C_ops[2 * j + 1]
                G += s[P] * np.kron(A_ops[P], c0 + c1) + s[Q] * np.kron(A_ops[Q], c0 - c1)
            G4 = G.reshape(8, 8, 8, 8)
            P4 = PiB_real[k].reshape(8, 8, 8, 8)
            X = np.einsum('acAC,bdBD,ABCD->abcd', G4, P4, Phi_pure, optimize=True)
            tot += float(np.sum(Phi_pure * X))
        return tot
    def neg_R0(x):
        A_r = [AnL(t) for t in x[:3]]
        C_r = [AnR(t) for t in x[3:]]
        return -eval_R0_fast(A_r, C_r)
    best_R0 = -1.0
    rng = np.random.default_rng(123)
    for _ in range(100):
        res = minimize(neg_R0, rng.uniform(0, np.pi, 9), method='BFGS')
        best_R0 = max(best_R0, -res.fun)
    print(f"    Option R0 (tower analysers only, real Bell meas, 100 BFGS): max T = {best_R0:.15f}, 4+2*sqrt(2) = {4+2*np.sqrt(2):.15f}")


if __name__ == "__main__":
    check_part1_sos_and_symmetries()
    check_part2_tower_algebra()
