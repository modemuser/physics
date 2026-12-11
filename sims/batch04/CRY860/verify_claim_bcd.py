"""Independent verification of E1 claims (b), (c), (d) for CRY-860.

All tower operators are built directly from the Lean definitions in:
- Physics/SpaceTime/CombinedTick.lean
- Physics/Matter/RightHandIsBackward.lean
- Physics/SpaceTime/BellOnThePair.lean
No scripts from run1793 (or run1790/1741/1696) are imported.
"""
import numpy as np


# === 1. Exact tower operators from Lean ===
Lx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]], dtype=float)
Ly = np.array([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]], dtype=float)
Lz = np.array([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=float)

Rx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]], dtype=float)
Ry = np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=float)
Rz = np.array([[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]], dtype=float)

I4 = np.eye(4)
O4 = np.zeros((4, 4))
I8 = np.eye(8)


def D2(X, Y):
    return np.block([[X, O4], [O4, Y]])


Rev = np.block([[O4, I4], [I4, O4]])
S8 = np.ones((8, 8)) / 4.0 - I8
Zfb = D2(I4, -I4)


def F_left(M, k_comp):
    return np.cos(0.5 * k_comp) * I4 - np.sin(0.5 * k_comp) * M


def V_left(k):
    kx, ky, kz = k
    A = F_left(Lz, kz) @ F_left(Ly, ky) @ F_left(Lx, kx)
    B = F_left(Lx, kx) @ F_left(Ly, ky) @ F_left(Lz, kz)
    return Rev @ D2(A, B) @ S8


def V_right(k):
    kx, ky, kz = k
    AR = F_left(Rz, kz) @ F_left(Ry, ky) @ F_left(Rx, kx)
    BR = F_left(Rx, kx) @ F_left(Ry, ky) @ F_left(Rz, kz)
    return Rev @ D2(AR, BR) @ S8


Mm = 0.5 * np.array([
    [1, -1, -1, -1],
    [-1, -1, -1, 1],
    [-1, 1, -1, -1],
    [-1, -1, 1, -1],
], dtype=float)
T2 = D2(Mm, Mm)
T1 = -S8 @ T2

JL = Rev @ D2(Lx, Lx)
JR = Rev @ D2(Rx, Rx)
e0 = np.zeros(8)
e0[0] = 1.0


def sanity_check_lean():
    for M in (Lx, Ly, Lz, Rx, Ry, Rz):
        assert np.allclose(M @ M, -I4)
        assert np.allclose(M.T, -M)
    for L in (Lx, Ly, Lz):
        for R in (Rx, Ry, Rz):
            assert np.allclose(L @ R, R @ L)
    # Quaternion conventions: Lx Ly = Lz, Rx Ry = -Rz
    assert np.allclose(Lx @ Ly, Lz)
    assert np.allclose(Rx @ Ry, -Rz)
    assert np.allclose(S8 @ S8, I8)
    assert np.allclose(Rev @ Rev, I8)
    k_test = np.array([0.7, -1.2, 0.4])
    VL, VR = V_left(k_test), V_right(k_test)
    assert np.allclose(VL @ VL.T, I8) and np.allclose(VR @ VR.T, I8)
    assert np.allclose(T1 @ VL @ T1.T, VR.T)
    assert np.allclose(JL @ JL, -I8) and np.allclose(JR @ JR, -I8)
    assert np.allclose(Zfb @ JL, -JL @ Zfb) and np.allclose(Zfb @ JR, -JR @ Zfb)
    print("Lean matrix sanity checks PASSED.")


def qt(V, tol=1e-7):
    A = 0.5 * (V - V.T)
    evals, evecs = np.linalg.eigh(-A @ A)
    keep = evals > tol**2
    s_inv = np.zeros_like(evals)
    s_inv[keep] = 1.0 / np.sqrt(evals[keep])
    J = A @ ((evecs * s_inv) @ evecs.T)
    P = evecs[:, keep] @ evecs[:, keep].T
    return J, P


def realify(M):
    """Realify complex n x n matrix M onto R^{2n} via v = (Re, Im)."""
    return np.block([[M.real, -M.imag], [M.imag, M.real]])


# === 2. Claim (b) ===
def check_claim_b():
    print("\n=== Claim (b): central i (I_c) vs sgn(omega) J_time ===")
    for k_name, k in [("axis (1,0,0)", np.array([1.0, 0.0, 0.0])),
                      ("axis (-1,0,0)", np.array([-1.0, 0.0, 0.0])),
                      ("generic (0.8,-1.1,0.4)", np.array([0.8, -1.1, 0.4]))]:
        V = V_left(k)
        J_t, P_mov = qt(V)
        P_stat = I8 - P_mov

        # Realified V on R^16 = R^8 (+) R^8:
        V_real16 = realify(V.astype(complex))
        I_c = realify(1j * I8)
        J_t16, P_mov16 = qt(V_real16)
        assert np.allclose(J_t16, realify(J_t.astype(complex)))

        S16 = I_c @ J_t16  # equals realify(i * J_t)
        print(f"\n[{k_name}]")
        print(f"  rank(P_mov) = {int(round(np.trace(P_mov)))}, rank(P_stat) = {int(round(np.trace(P_stat)))}")
        print(f"  |[I_c, J_t16]| = {np.max(np.abs(I_c @ J_t16 - J_t16 @ I_c)):.2e}")
        print(f"  |S16^2 - P_mov16| = {np.max(np.abs(S16 @ S16 - P_mov16)):.2e}")
        print(f"  |I_c + J_t16 S16| on FULL R^16 = {np.max(np.abs(I_c + J_t16 @ S16)):.4f} (1.0 on static bands!)")
        print(f"  |I_c + J_t16 S16| on MOVING subspace = {np.max(np.abs((I_c + J_t16 @ S16) @ P_mov16)):.2e}")

        # Check eigenvalues and I_c J_t on every eigenmode of V*(k):
        evals, evecs = np.linalg.eig(V)
        for idx in range(len(evals)):
            u = evecs[:, idx]
            th = np.angle(evals[idx])  # V u = e^{i th} u
            ij_exp = np.vdot(u, (1j * J_t) @ u)
            assert abs(ij_exp.imag) < 1e-12
            if abs(np.sin(th)) < 1e-7:
                assert abs(ij_exp.real) < 1e-12
            else:
                # V u = (cos|th| + i sgn(th) sin|th|) u => J_t u = i sgn(th) u => i J_t u = -sgn(th) u
                assert abs(ij_exp.real + np.sign(th)) < 1e-12
        print("  Eigenmodes verified: i*J_t u = -sgn(theta) u for V u = e^{i theta} u (theta != 0,pi), and 0 on theta in {0,pi}.")

        # Now check run 1790's qubit e0, J_L e0, Y_L = i J_L!
        w_stat = np.linalg.norm(P_stat @ e0)**2
        w_mov = np.linalg.norm(P_mov @ e0)**2
        comm_JL_Pmov = np.max(np.abs(JL @ P_mov - P_mov @ JL))
        diff_JL_Jt = np.max(np.abs(P_mov @ JL @ P_mov - J_t))
        # Action of J_L on static subspace (2D):
        JL_stat = P_stat @ JL @ P_stat
        print(f"  run1790 vector e0: weight on static={w_stat:.4f}, moving={w_mov:.4f}")
        print(f"  |[J_L, P_mov]| = {comm_JL_Pmov:.2e}; |P_mov J_L P_mov - J_time| = {diff_JL_Jt:.2e}")
        print(f"  |(i J_L) - (i J_time)| on full C^8 = {np.max(np.abs(1j * JL - 1j * J_t)):.4f}")
        print(f"  |(i J_L) - S| on moving subspace = {np.max(np.abs((1j * JL - 1j * J_t) @ P_mov)):.4f}")
        # Check whether J_L preserves static subspace on axis, and swaps omega=0 and omega=pi:
        if comm_JL_Pmov < 1e-12:
            # Find static +1 and -1 eigenvectors
            v_plus = evecs[:, np.argmin(np.abs(evals - 1.0))].real
            v_minus = evecs[:, np.argmin(np.abs(evals + 1.0))].real
            v_plus /= np.linalg.norm(v_plus)
            v_minus /= np.linalg.norm(v_minus)
            ov = abs(np.dot(v_minus, JL @ v_plus))
            print(f"  On axis: |<v_{{-1}}, J_L v_{{+1}}>| = {ov:.4f} (J_L maps theta=0 <-> theta=pi!)")


# === 3. Claim (c) ===
def complex_schmidt(psi_mat, J1, J2, tol=1e-9):
    """Given real matrix psi_mat on V1 x V2 with J1^2=-1, J2^2=-1,
    project onto identified sector (J1 x 1 = 1 x J2) and compute complex Schmidt values."""
    # Check sector: (J1 x 1 - 1 x J2) psi = J1 psi - psi J2^T
    d1, d2 = psi_mat.shape
    err_id = np.linalg.norm(J1 @ psi_mat - psi_mat @ J2.T)
    err_anti = np.linalg.norm(J1 @ psi_mat + psi_mat @ J2.T)
    psi_id = 0.5 * (psi_mat - J1 @ psi_mat @ J2.T)  # since J1(J1 psi - psi J2^T) -> wait:
    # Note: (J1 x J2) psi = J1 psi J2^T. On identified: J1 psi = psi J2^T => J1 psi J2^T = psi (J2^T)^2 = -psi.
    # Projector onto J1 x J2 = -1 (identified) is (I - J1 x J2)/2:
    # (psi - J1 psi J2^T)/2. Let's double check:
    assert np.linalg.norm(J1 @ psi_id - psi_id @ J2.T) < 1e-12
    # Build complex orthonormal basis for (V1, J1): eigenvectors of J1 with eigenvalue +i?
    # Wait: if e_a is a real orthonormal J-basis {v_a, J v_a}, then u_a = (v_a - i J v_a)/sqrt(2) satisfies J u_a = +i u_a!
    # Check: J (v - i J v) = J v + i v = +i (v - i J v).
    # Let's build U1 (complex d1 x d1/2) with J1 U1 = +i U1, and U2 with J2 U2 = +i U2.
    def cbasis(J):
        w, Q = np.linalg.eig(J)
        cols = Q[:, w.imag > 0.5]
        U, _ = np.linalg.qr(cols)
        assert np.allclose(J @ U, 1j * U)
        return U

    U1 = cbasis(J1)
    U2 = cbasis(J2)
    # Wait: if psi_id = sum_{a,b} (Re Z_{ab} (v_a x w_b - J1 v_a x J2 w_b)/sqrt2 + Im Z_{ab} (J1 v_a x w_b + v_a x J2 w_b)/sqrt2),
    # then <u_a^*, psi_id u_b^*> ? Wait: U1^H psi_id conj(U2):
    # Let u_a = (v_a - i J1 v_a)/sqrt2, so u_a^H = (v_a^T + i (J1 v_a)^T)/sqrt2.
    # For real matrix M = (v x w - J1 v x J2 w)/sqrt2:
    # u^H M conj(w_u) = 1/(2 sqrt2) (v^T + i (J1 v)^T)(v w^T - J1 v (J2 w)^T)(w + i J2 w)
    # = 1/(2 sqrt2) [ 1 - i^2 ] = 1/sqrt2!
    # Wait: what if M = (J1 v x w + v x J2 w)/sqrt2?
    # u^H M conj(w_u) = 1/(2 sqrt2) [ i + i ] = i / sqrt2!
    # So Z = sqrt(2) * U1.conj().T @ psi_id @ U2.conj() preserves norm: ||Z||_F = ||psi_id||_F!
    Z = np.sqrt(2.0) * (U1.conj().T @ psi_id @ U2.conj())
    assert abs(np.linalg.norm(Z) - np.linalg.norm(psi_id)) < 1e-11
    sv = np.linalg.svd(Z, compute_uv=False)
    return err_id, err_anti, np.linalg.norm(psi_id)**2, sv


def check_claim_c():
    print("\n=== Claim (c): BellOnThePair state read with J_time ===")
    psi = (np.outer(e0, e0) + np.outer(JL @ e0, JR @ e0)) / np.sqrt(2.0)
    assert np.allclose(JL @ psi + psi @ JR.T, 0.0)

    for label, k in [("axis (1,0,0)", np.array([1.0, 0.0, 0.0])),
                     ("axis (-1,0,0)", np.array([-1.0, 0.0, 0.0])),
                     ("axis (0,1.3,0)", np.array([0.0, 1.3, 0.0])),
                     ("generic (0.8,-1.1,0.4)", np.array([0.8, -1.1, 0.4]))]:
        VL, VR = V_left(k), V_right(k)
        J1, P1 = qt(VL)
        J2, P2 = qt(VR)
        Q1, Q2 = I8 - P1, I8 - P2

        w_mm = np.linalg.norm(P1 @ psi @ P2.T)**2
        w_ms = np.linalg.norm(P1 @ psi @ Q2.T)**2
        w_sm = np.linalg.norm(Q1 @ psi @ P2.T)**2
        w_ss = np.linalg.norm(Q1 @ psi @ Q2.T)**2
        print(f"\n[{label}] weights: mov*mov={w_mm:.4f}, mov*stat={w_ms:.4f}, stat*mov={w_sm:.4f}, stat*stat={w_ss:.4f}")

        # Moving orthonormal bases (8 x 6)
        B1 = np.linalg.eigh(P1)[1][:, -6:]
        B2 = np.linalg.eigh(P2)[1][:, -6:]
        psi_m = B1.T @ psi @ B2
        j1_m = B1.T @ J1 @ B1
        j2_m = B2.T @ J2 @ B2

        # 1. Forward time on both (j1_m, j2_m)
        e_id_fwd, e_an_fwd, w_id_fwd, sv_fwd = complex_schmidt(psi_m, j1_m, j2_m)
        # 2. Backward time on right hand (j1_m, -j2_m)
        e_id_bwd, e_an_bwd, w_id_bwd, sv_bwd = complex_schmidt(psi_m, j1_m, -j2_m)
        print(f"  Forward (J_L, +J_R): |(J1-J2)psi_m|={e_id_fwd:.4f}, |(J1+J2)psi_m|={e_an_fwd:.4f}, "
              f"identified weight={w_id_fwd:.4f}, Schmidt={np.round(sv_fwd, 5)}")
        print(f"  Backward (J_L, -J_R): |(J1-(-J2))psi_m|={e_id_bwd:.4f}, |(J1+(-J2))psi_m|={e_an_bwd:.4f}, "
              f"identified weight={w_id_bwd:.4f}, Schmidt={np.round(sv_bwd, 5)}")

        # Also check T1 J(V*) T1^T == -J(V_R) = J(V_R^T)
        assert np.allclose(T1 @ J1 @ T1.T, -J2)


# === 4. Claim (d) ===
def extract_band(V, omega, tol=1e-7):
    C = 0.5 * (V + V.T)
    w, U = np.linalg.eigh(C)
    return U[:, np.abs(w - np.cos(omega)) < tol]


def real_algebra_dim(mats, n, tol=1e-9):
    """Compute dimension of real associative algebra generated by mats (+ identity)."""
    basis = [np.eye(n)]

    def try_add(M):
        v = M.reshape(-1)
        B = np.column_stack([b.reshape(-1) for b in basis])
        coeffs, *_ = np.linalg.lstsq(B, v, rcond=None)
        if np.linalg.norm(v - B @ coeffs) > tol:
            basis.append(M)
            return True
        return False

    for M in mats:
        try_add(M)
    changed = True
    while changed:
        changed = False
        for a in list(basis):
            for b in list(basis):
                if try_add(a @ b):
                    changed = True
    return len(basis), basis


def renou_T(phi1, phi2, A, C, Pi):
    """Independent implementation of Renou et al.'s functional from run1790/lab_notes.md."""
    # Pairs: j=0:(0,1), j=1:(0,2), j=2:(1,2)
    pairs = [(0, 1), (0, 2), (1, 2)]
    bs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    Phi = np.einsum('ab,cd->abcd', phi1, phi2)
    total = 0.0
    for k, (b1, b2) in enumerate(bs):
        s = [(-1)**b1, (-1)**b2, -((-1)**(b1 + b2))]
        G = np.zeros((A[0].shape[0] * C[0].shape[0], A[0].shape[0] * C[0].shape[0]), dtype=complex)
        for j, (P, Q) in enumerate(pairs):
            G += s[P] * np.kron(A[P], C[2 * j] + C[2 * j + 1]) + s[Q] * np.kron(A[Q], C[2 * j] - C[2 * j + 1])
        dA, dB1 = phi1.shape
        dB2, dC = phi2.shape
        G4 = G.reshape(dA, dC, dA, dC)
        P4 = Pi[k].reshape(dB1, dB2, dB1, dB2)
        X = np.einsum('ACac,BDbd,abdc->ABDC', G4, P4, Phi)
        total += np.vdot(Phi, X).real
    return float(total)


def check_claim_d():
    print("\n=== Claim (d): Light-band qubit on a cube axis ===")
    ops_all = {
        'Rev': Rev,
        'D2(Lx,Lx)': D2(Lx, Lx),
        'D2(Ly,Ly)': D2(Ly, Ly),
        'D2(Lz,Lz)': D2(Lz, Lz),
        'D2(Rx,Rx)': D2(Rx, Rx),
        'D2(Ry,Ry)': D2(Ry, Ry),
        'D2(Rz,Rz)': D2(Rz, Rz),
        'Rev D2(Ry,Ry)': Rev @ D2(Ry, Ry),
        'Rev D2(Rz,Rz)': Rev @ D2(Rz, Rz),
        'S8': S8,
        'Zfb': Zfb,
        'JL Zfb': JL @ Zfb,
        'Rev Zfb': Rev @ Zfb,
    }

    for axis_name, k in [("x +1.0", np.array([1.0, 0.0, 0.0])),
                         ("x -1.0", np.array([-1.0, 0.0, 0.0])),
                         ("x +2.5", np.array([2.5, 0.0, 0.0])),
                         ("y +1.0", np.array([0.0, 1.0, 0.0])),
                         ("z +1.0", np.array([0.0, 0.0, 1.0]))]:
        V = V_left(k)
        J_t, _ = qt(V)
        om = np.linalg.norm(k) / 2.0
        E = extract_band(V, om)
        print(f"\n[Axis {axis_name}] light band real dim = {E.shape[1]}")
        assert E.shape[1] == 4
        j = E.T @ J_t @ E
        assert np.allclose(j @ j, -np.eye(4))
        assert np.allclose(j.T, -j)

        # Check CRY-860's listed operators on E:
        listed = ['Rev', 'D2(Lx,Lx)', 'D2(Rx,Rx)', 'D2(Ry,Ry)', 'D2(Rz,Rz)', 'Rev D2(Ry,Ry)', 'Rev D2(Rz,Rz)', 'S8']
        # Note on y and z axes: D2(Lx,Lx) is replaced by D2(Ly,Ly) or D2(Lz,Lz)! Let's inspect ALL ops:
        j_lin_mats = []
        for nm, M in ops_all.items():
            leak = np.linalg.norm((I8 - E @ E.T) @ M @ E)
            Mc = E.T @ M @ E
            lin = 0.5 * (Mc - j @ Mc @ j)
            anti = 0.5 * (Mc + j @ Mc @ j)
            is_listed = nm in listed
            if axis_name == "x +1.0" or is_listed:
                print(f"  {nm:14s}: leak={leak:.2e}, |lin|={np.linalg.norm(lin):.3f}, |anti|={np.linalg.norm(anti):.2e}")
            if is_listed and leak < 1e-9 and np.linalg.norm(anti) < 1e-9:
                j_lin_mats.append(Mc)

        # Check algebra generated by CRY-860's listed operators (WITH and WITHOUT adding j explicitly!)
        dim_without_j, _ = real_algebra_dim(j_lin_mats, 4)
        dim_with_j, basis_8 = real_algebra_dim(j_lin_mats + [j], 4)
        # Compute center of this 8-dim algebra:
        center_dim = 0
        # Build commutant of basis_8 inside M_4(R), intersect with span(basis_8):
        B = np.column_stack([b.reshape(-1) for b in basis_8])
        comm_rows = [np.kron(np.eye(4), b) - np.kron(b.T, np.eye(4)) for b in basis_8]
        _, sv, Vt = np.linalg.svd(np.vstack(comm_rows))
        comm_vecs = Vt[sv < 1e-9]
        # Count how many commutant elements lie in span(basis_8):
        for row in comm_vecs:
            coeffs, *_ = np.linalg.lstsq(B, row, rcond=None)
            if np.linalg.norm(row - B @ coeffs) < 1e-9:
                center_dim += 1
        print(f"  Listed J-linear count={len(j_lin_mats)}/8; algebra dim (no explicit j)={dim_without_j}, "
              f"(with j)={dim_with_j}, center dim={center_dim}")

        # Check Pauli algebra sigma_a = -J D2(R_a, R_a)|_E
        sig = [-j @ (E.T @ D2(R, R) @ E) for R in (Rx, Ry, Rz)]
        for a_idx, sa in enumerate(sig):
            assert np.allclose(sa.T, sa), f"sigma_{a_idx} not symmetric"
            assert np.allclose(sa @ sa, np.eye(4)), f"sigma_{a_idx}^2 != I"
            assert np.allclose(sa @ j, j @ sa), f"sigma_{a_idx} not J-linear"
        for a_idx, b_idx in [(0, 1), (0, 2), (1, 2)]:
            assert np.allclose(sig[a_idx] @ sig[b_idx] + sig[b_idx] @ sig[a_idx], 0.0)
        err_plus = np.max(np.abs(sig[0] @ sig[1] - j @ sig[2]))
        err_minus = np.max(np.abs(sig[0] @ sig[1] + j @ sig[2]))
        print(f"  Pauli sigma_a = -J D2(R_a,R_a)|_E: |sx sy - J sz|={err_plus:.2e}, |sx sy + J sz|={err_minus:.2e}")

        # Also check S8|_E and Rev|_E explicitly on x +1.0:
        if axis_name == "x +1.0":
            print("  S8|_E eigenvalues:", np.round(np.linalg.eigvalsh(E.T @ S8 @ E), 6))
            print("  Rev|_E eigenvalues:", np.round(np.linalg.eigvalsh(E.T @ Rev @ E), 6))
            print("  |S8|_E + I| =", np.max(np.abs(E.T @ S8 @ E + np.eye(4))))
            # Wait: check what D2(Rx,Rx) and Rev are in terms of sigmas!
            print("  |sigma_z - (E^T S8 E)| =", np.max(np.abs(sig[2] - E.T @ S8 @ E)))
            print("  |sigma_x - (E^T Rev E)| =", np.max(np.abs(sig[0] - E.T @ Rev @ E)))

    # Independent Renou functional check directly on C^2 x C^2 from sigma_a on E_L and E_R!
    k = np.array([1.0, 0.0, 0.0])
    VL, VR = V_left(k), V_right(k)
    JLt, _ = qt(VL)
    JRt, _ = qt(VR)
    EL = extract_band(VL, 0.5)
    ER = extract_band(VR, 0.5)
    jL = EL.T @ JLt @ EL
    jR = -(ER.T @ JRt @ ER)  # transported i = -J(V_R)

    # Convert J-linear 4x4 real matrices on E to 2x2 complex matrices on C^2
    def cbasis_4(jmat):
        w, Q = np.linalg.eig(jmat)
        cols = Q[:, w.imag > 0.5]
        U, _ = np.linalg.qr(cols)
        assert np.allclose(jmat @ U, 1j * U)
        return U

    UL = cbasis_4(jL)
    UR = cbasis_4(jR)
    sigL_4 = [-jL @ (EL.T @ D2(R, R) @ EL) for R in (Rx, Ry, Rz)]
    # On right walker V_R (built from R_a), the light-band qubit's symmetries are D2(L_a, L_a), NOT D2(R_a, R_a)!
    # Since L_x L_y = +L_z (opposite to R_x R_y = -R_z), +jR D2(L_a, L_a) satisfies sx sy = +jR sz.
    sigR_4 = [+jR @ (ER.T @ D2(L, L) @ ER) for L in (Lx, Ly, Lz)]
    print("\n[Light-band Renou check]")
    print("  Check D2(R_y,R_y) leakage on ER:", np.linalg.norm((I8 - ER @ ER.T) @ D2(Ry, Ry) @ ER))
    print("  Check D2(L_a,L_a) leakage on ER:", [round(np.linalg.norm((I8 - ER @ ER.T) @ D2(L, L) @ ER), 15) for L in (Lx, Ly, Lz)])
    print("  On ER with +jR D2(L_a,L_a): |sx sy - jR sz| =",
          np.max(np.abs(sigR_4[0] @ sigR_4[1] - jR @ sigR_4[2])))
    # Notice: sigma_a on C^2 via U^H M U:
    sigL_2 = [UL.conj().T @ M @ UL for M in sigL_4]
    sigR_2 = [UR.conj().T @ M @ UR for M in sigR_4]
    # Check Pauli relations in C^2:
    # Note: since sigR_4 uses jR = -J(VR), sigR_2[0] @ sigR_2[1] = +i sigR_2[2] still holds because jR^2 = -1!
    for idx_m, M in enumerate(sigL_2 + sigR_2):
        h_err = np.max(np.abs(M - M.conj().T))
        sq_err = np.max(np.abs(M @ M - np.eye(2)))
        print(f"  sigma[{idx_m}]: |M - M^H|={h_err:.2e}, |M^2 - I|={sq_err:.2e}")
        assert h_err < 1e-11 and sq_err < 1e-11
    assert np.allclose(sigL_2[0] @ sigL_2[1], 1j * sigL_2[2])
    assert np.allclose(sigR_2[0] @ sigR_2[1], 1j * sigR_2[2])

    # Build standard Bell state |Phi+> in C^2 x C^2 adapted to (sigL_2, sigR_2):
    # Specifically, find unitary W_L, W_R diagonalizing sig_z and mapping sig_x, sig_y to standard Pauli,
    # or just find the unique joint +1 eigenstate of (sigL_2[2] x sigR_2[2]) and (sigL_2[0] x sigR_2[0])!
    M_zz = np.kron(sigL_2[2], sigR_2[2])
    M_xx = np.kron(sigL_2[0], sigR_2[0])
    M_yy = np.kron(sigL_2[1], sigR_2[1])
    P_phi = 0.25 * (np.eye(4) + M_zz) @ (np.eye(4) + M_xx)
    w, Vp = np.linalg.eigh(P_phi)
    phi_vec = Vp[:, -1]
    assert abs(w[-1] - 1.0) < 1e-12
    assert abs(np.vdot(phi_vec, M_yy @ phi_vec) + 1.0) < 1e-12  # <YY> = -1!
    phi_mat = phi_vec.reshape(2, 2)

    # Alice = [Z, X, Y] using sigL_2; Charlie = [(P+-Q)/sqrt2] using sigR_2
    A_obs = [sigL_2[2], sigL_2[0], sigL_2[1]]
    R_obs = [sigR_2[2], sigR_2[0], sigR_2[1]]
    C_obs = []
    for p, q in [(0, 1), (0, 2), (1, 2)]:
        C_obs.extend([(R_obs[p] + R_obs[q]) / np.sqrt(2.0), (R_obs[p] - R_obs[q]) / np.sqrt(2.0)])
    # Bob: Bell basis on B1 (right hand of source 1) x B2 (left hand of source 2)
    # Build Bell state phi_B for (sigR_2, sigL_2)
    P_phiB = 0.25 * (np.eye(4) + np.kron(sigR_2[2], sigL_2[2])) @ (np.eye(4) + np.kron(sigR_2[0], sigL_2[0]))
    _, Vb = np.linalg.eigh(P_phiB)
    phiB = Vb[:, -1]
    PiB = []
    for b1, b2 in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        op = np.linalg.matrix_power(sigR_2[0], b1) @ np.linalg.matrix_power(sigR_2[2], b2)
        v = np.kron(op, np.eye(2)) @ phiB
        PiB.append(np.outer(v, v.conj()))
    T_val = renou_T(phi_mat, phi_mat, A_obs, C_obs, PiB)
    print(f"  Renou functional with tower light-band Pauli ops sigma_a: T = {T_val:.12f}, 6*sqrt(2) = {6*np.sqrt(2):.12f}")
    assert abs(T_val - 6 * np.sqrt(2)) < 1e-12


if __name__ == '__main__':
    sanity_check_lean()
    check_claim_b()
    check_claim_c()
    check_claim_d()
    print("\nALL CLAIMS (b), (c), (d) CHECKS COMPLETE.")
