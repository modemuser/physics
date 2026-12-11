"""Batch 4 / E3: Independent calculation for BellOnTheLightBand.

Re-bases the Bell and Renou network tests onto the twofold light eigenspace E
of the walk's step V*(k) along a cube axis, with the quarter turn of time J as
the imaginary unit (J_L = J_R = i) and Pauli operators sigma_a = -J D2(R_a, R_a).
"""
import json
import os
import sys
import numpy as np

# Only import renou.py for its swapping functional Tval (per E3 instructions).
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../run1790")))
import renou as RN  # noqa: E402

# -----------------------------------------------------------------------------
# 1. Independent construction of the tower's operators from Lean definitions
# -----------------------------------------------------------------------------
I4 = np.eye(4, dtype=float)
O4 = np.zeros((4, 4), dtype=float)
I8 = np.eye(8, dtype=float)

Lx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]], dtype=float)
Ly = np.array([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]], dtype=float)
Lz = np.array([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=float)

Rx = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]], dtype=float)
Ry = np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=float)
Rz = np.array([[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]], dtype=float)

L_axes = {"x": Lx, "y": Ly, "z": Lz}
R_axes = {"x": Rx, "y": Ry, "z": Rz}


def D2(X, Y):
    return np.block([[X, O4], [O4, Y]])


J8 = np.ones((8, 8), dtype=float)
S8 = 0.25 * J8 - I8
Rev = np.block([[O4, I4], [I4, O4]])
q_proj = 0.5 * (I8 - Rev)  # projector onto {(w, -w) : w in R^4}


def F_mat(L_mat, c, s):
    return c * I4 - s * L_mat


def Vs_k(kx, ky, kz):
    cx, sx = np.cos(kx / 2.0), np.sin(kx / 2.0)
    cy, sy = np.cos(ky / 2.0), np.sin(ky / 2.0)
    cz, sz = np.cos(kz / 2.0), np.sin(kz / 2.0)
    Fx, Fy, Fz = F_mat(Lx, cx, sx), F_mat(Ly, cy, sy), F_mat(Lz, cz, sz)
    A = Fz @ Fy @ Fx
    B = Fx @ Fy @ Fz
    return Rev @ D2(A, B) @ S8


def quarter_turn(V, tol=1e-9):
    """J = A (-A^2)^{-1/2} on (ker A)^perp, where A = (V - V^T)/2."""
    A = 0.5 * (V - V.T)
    w, U = np.linalg.eigh(-(A @ A))
    keep = w > tol
    s = np.sqrt(w[keep])
    U_k = U[:, keep]
    J = A @ (U_k * (1.0 / s)) @ U_k.T
    P_mov = U_k @ U_k.T
    return J, P_mov


def light_band_basis(V, theta, tol=1e-9):
    """Orthonormal basis for the 2*cos(theta) eigenspace of V + V^T."""
    W = V + V.T
    evals, evecs = np.linalg.eigh(W)
    mask = np.abs(evals - 2.0 * np.cos(theta)) < tol
    return evecs[:, mask]


def max_abs(M):
    return float(np.max(np.abs(M)))


# -----------------------------------------------------------------------------
# 2. Check all 3 cube axes & momenta, build light-band qubit, CHSH & Renou
# -----------------------------------------------------------------------------
results = {"axes": {}}
chsh_angles = (0.0, np.pi / 4.0, np.pi / 8.0, -np.pi / 8.0)

for axis_name in ("x", "y", "z"):
    results["axes"][axis_name] = {}
    La = L_axes[axis_name]
    for ka in (0.3, 1.0, 2.0):
        k_vec = [0.0, 0.0, 0.0]
        idx = {"x": 0, "y": 1, "z": 2}[axis_name]
        k_vec[idx] = ka
        V = Vs_k(*k_vec)
        theta = abs(ka) / 2.0
        c, s = np.cos(ka / 2.0), np.sin(ka / 2.0)

        # (a) Light eigenspace E vs im(q)
        B_E = light_band_basis(V, theta)
        P_E = B_E @ B_E.T
        err_PE_q = max_abs(P_E - q_proj)
        err_Vq = max_abs(V @ q_proj - (c * I8 - s * D2(La, La)) @ q_proj)

        # (b) Time quarter turn J restricted to E
        J_time, _ = quarter_turn(V)
        J_E = P_E @ J_time @ P_E  # 8x8 operator supported on E
        J_expected = -D2(La, La) @ q_proj
        err_J_E = max_abs(J_E - J_expected)
        err_J2 = max_abs(J_E @ J_E + P_E)

        # (c) Pauli operators sigma_a = -J D2(R_a, R_a) on E (as 8x8 operators on E)
        sig8 = {}
        leak_errs = {}
        jlin_errs = {}
        sym_errs = {}
        sq_errs = {}
        for rname, Ra in R_axes.items():
            D_Ra = D2(Ra, Ra)
            op = -J_E @ D_Ra
            leak_errs[rname] = max_abs((I8 - P_E) @ op @ P_E)
            jlin_errs[rname] = max_abs(J_E @ op - op @ J_E)
            sym_errs[rname] = max_abs(op.T - op)
            sq_errs[rname] = max_abs(op @ op - P_E)
            sig8[rname] = op

        anti_errs = {
            "xy": max_abs(sig8["x"] @ sig8["y"] + sig8["y"] @ sig8["x"]),
            "yz": max_abs(sig8["y"] @ sig8["z"] + sig8["z"] @ sig8["y"]),
            "zx": max_abs(sig8["z"] @ sig8["x"] + sig8["x"] @ sig8["z"]),
        }
        cyc_errs = {
            "xy-Jz": max_abs(sig8["x"] @ sig8["y"] - J_E @ sig8["z"]),
            "yz-Jx": max_abs(sig8["y"] @ sig8["z"] - J_E @ sig8["x"]),
            "zx-Jy": max_abs(sig8["z"] @ sig8["x"] - J_E @ sig8["y"]),
        }

        # (d) Explicit orthonormal complex basis {|0>, |1>} in C^8 with J|ket> = +i |ket>
        # Pick real v0 in E (+1 eigenstate of sig_z), and v1 = sig_x v0 (-1 eigenstate of sig_z)
        evals_z, evecs_z = np.linalg.eigh(sig8["z"] - 10.0 * (I8 - P_E))
        # The two +1 eigenvalues of sig8["z"] on E are at the top
        v0 = evecs_z[:, -1]
        assert abs(np.linalg.norm(P_E @ v0) - 1.0) < 1e-12
        v1 = sig8["x"] @ v0
        ket0 = (v0 - 1j * (J_E @ v0)) / np.sqrt(2.0)
        ket1 = (v1 - 1j * (J_E @ v1)) / np.sqrt(2.0)

        # Verify complex orthonormality, J|ket> = +i |ket>, and standard Pauli action
        err_ortho = max_abs(
            np.array(
                [
                    [np.vdot(ket0, ket0) - 1.0, np.vdot(ket0, ket1)],
                    [np.vdot(ket1, ket0), np.vdot(ket1, ket1) - 1.0],
                ]
            )
        )
        err_J_ket = max(
            max_abs(J_E @ ket0 - 1j * ket0),
            max_abs(J_E @ ket1 - 1j * ket1),
        )
        # Check matrix elements of sigma_x, sigma_y, sigma_z in {|0>, |1>}
        basis_C8 = np.column_stack([ket0, ket1])  # 8 x 2
        sx_2 = basis_C8.conj().T @ sig8["x"] @ basis_C8
        sy_2 = basis_C8.conj().T @ sig8["y"] @ basis_C8
        sz_2 = basis_C8.conj().T @ sig8["z"] @ basis_C8

        X_std = np.array([[0, 1], [1, 0]], dtype=complex)
        Y_std = np.array([[0, -1j], [1j, 0]], dtype=complex)
        Z_std = np.array([[1, 0], [0, -1]], dtype=complex)
        # Note: Y_std matches up to overall sign of J*v0 vs sig_y*v0; verify Pauli algebra holds
        # Regardless of basis sign, verify exact 2x2 Hermitian Pauli relations and det=-1, tr=0:
        err_pauli_2 = max(
            max_abs(sx_2 - X_std),
            max_abs(sz_2 - Z_std),
            # sy_2 must be +/- Y_std (specifically +Y_std if sig_x sig_y = +i sig_z)
            max_abs(sy_2 - (-1j * sz_2 @ sx_2)),
            max_abs(sx_2 @ sy_2 - 1j * sz_2),
        )

        # (e) Explicit Bell state |Phi+> in C^8 (x) C^8 with J_L = J_R = i
        phi_plus_8 = (np.kron(ket0, ket0) + np.kron(ket1, ket1)) / np.sqrt(2.0)
        err_ident = max(
            max_abs(np.kron(J_E, I8) @ phi_plus_8 - 1j * phi_plus_8),
            max_abs(np.kron(I8, J_E) @ phi_plus_8 - 1j * phi_plus_8),
        )

        def obs8(alpha):
            return np.cos(2.0 * alpha) * sig8["z"] + np.sin(2.0 * alpha) * sig8["x"]

        def E_corr_8(alpha, beta):
            val = np.vdot(phi_plus_8, np.kron(obs8(alpha), obs8(beta)) @ phi_plus_8)
            assert abs(val.imag) < 1e-13
            return float(val.real)

        a, ap, b, bp = chsh_angles
        S_chsh = E_corr_8(a, b) + E_corr_8(a, bp) + E_corr_8(ap, b) - E_corr_8(ap, bp)
        err_chsh = abs(S_chsh - 2.0 * np.sqrt(2.0))

        # Check E(alpha, beta) == cos 2(alpha - beta) on a grid
        grid_err = max(
            abs(E_corr_8(al, be) - np.cos(2.0 * (al - be)))
            for al in np.linspace(0, np.pi, 7)
            for be in np.linspace(-np.pi / 2, np.pi / 2, 7)
        )

        # Realified check in E (x)_R E: Phi+_R = (v0(x)v0 - Jv0(x)Jv0 + v1(x)v1 - Jv1(x)Jv1)/2
        jv0 = J_E @ v0
        jv1 = J_E @ v1
        phi_plus_real = 0.5 * (
            np.kron(v0, v0) - np.kron(jv0, jv0) + np.kron(v1, v1) - np.kron(jv1, jv1)
        )
        err_real_ident = max_abs((np.kron(J_E, I8) - np.kron(I8, J_E)) @ phi_plus_real)
        real_corrs = {
            "zz": float(phi_plus_real @ np.kron(sig8["z"], sig8["z"]) @ phi_plus_real),
            "xx": float(phi_plus_real @ np.kron(sig8["x"], sig8["x"]) @ phi_plus_real),
            "yy": float(phi_plus_real @ np.kron(sig8["y"], sig8["y"]) @ phi_plus_real),
        }

        # (f) Renou swapping functional on two copies of |Phi+> using tower operators
        # 1) Directly via renou.Tval in the 2D complex qubit (basis {|0>, |1>})
        phi_mat_2 = np.eye(2, dtype=complex) / np.sqrt(2.0)
        A_2 = [sz_2, sx_2, sy_2]  # [Z, X, Y] satisfying A_0 A_1 = i A_2, i.e. sx sy = i sz
        # Note: PAIRS = [(0,1), (0,2), (1,2)]
        C_2 = []
        for p, q_idx in RN.PAIRS:
            C_2.append((A_2[p] + A_2[q_idx]) / np.sqrt(2.0))
            C_2.append((A_2[p] - A_2[q_idx]) / np.sqrt(2.0))
        PiB_2 = []
        for b1, b2 in RN.BS:
            M_b = np.linalg.matrix_power(sx_2, b1) @ np.linalg.matrix_power(sz_2, b2)
            v_b = np.kron(M_b, np.eye(2, dtype=complex)) @ phi_mat_2.reshape(4)
            PiB_2.append(np.outer(v_b, v_b.conj()))

        T_renou_2 = RN.Tval(phi_mat_2, phi_mat_2, A_2, C_2, PiB_2)

        # 2) Independently in the full 8x8 complex space C^8 (x) C^8 (x) C^8 (x) C^8
        # Build Phi_AB1B2C in (8^4) using phi_plus_8 on A B1 and B2 C, and 8x8 tower matrices!
        A_8 = [sig8["z"].astype(complex), sig8["x"].astype(complex), sig8["y"].astype(complex)]
        C_8 = []
        for p, q_idx in RN.PAIRS:
            C_8.append((A_8[p] + A_8[q_idx]) / np.sqrt(2.0))
            C_8.append((A_8[p] - A_8[q_idx]) / np.sqrt(2.0))
        PiB_8 = []
        probs_b = []
        for b1, b2 in RN.BS:
            # M_b in 8x8 acting on E (note sig8["x"]^0 should be P_E on E, so restrict to E):
            M_b = np.eye(8, dtype=complex)
            if b1 == 1:
                M_b = A_8[1] @ M_b
            if b2 == 1:
                M_b = M_b @ A_8[0]
            if b1 == 0 and b2 == 0:
                M_b = P_E.astype(complex)
            vec_b = np.kron(M_b, np.eye(8, dtype=complex)) @ phi_plus_8
            PiB_8.append(np.outer(vec_b, vec_b.conj()))

        # Compute T directly from expectation values of A_x (x) Pi_b (x) C_z
        Phi_4 = np.kron(phi_plus_8, phi_plus_8)  # 8^4 vector? Too big: 8^4 = 4096, totally tiny!
        # Let's factor cleanly: <Phi_AC | ... > via 64x64? 4096 is tiny! Even faster: factor (A x C) on 64 and Pi_b on 64!
        T_direct_8 = 0.0
        phi1_mat_8 = phi_plus_8.reshape(8, 8)
        phi2_mat_8 = phi_plus_8.reshape(8, 8)
        for k_b, b_tup in enumerate(RN.BS):
            s_b = RN.signs(b_tup)
            # rho_{AC|b} as 64x64: reuse exact tensor contraction independently
            P_b = PiB_8[k_b].reshape(8, 8, 8, 8)
            # Phi[a,b1,b2,c] = phi1[a,b1] * phi2[b2,c]
            # First contract P_b with phi1, phi2:
            # psi_b[a, b1', b2', c] = sum_{b1,b2} P_b[b1',b2',b1,b2] phi1[a,b1] phi2[b2,c]
            psi_b = np.einsum("BDbd,ab,dc->aBDc", P_b, phi1_mat_8, phi2_mat_8)
            p_b = float(np.real(np.sum(psi_b * np.conj(np.einsum("ab,dc->abdc", phi1_mat_8, phi2_mat_8)))))
            probs_b.append(p_b)
            # <A_x C_z>_b = sum conj(phi1[a,b1] phi2[b2,c]) (A_x[a,a'] C_z[c,c']) psi_b[a',b1,b2,c']
            Phi_conj = np.einsum("ab,dc->abdc", phi1_mat_8.conj(), phi2_mat_8.conj())
            term = 0.0 + 0.0j
            for j, (P_idx, Q_idx) in enumerate(RN.PAIRS):
                c0, c1 = C_8[2 * j], C_8[2 * j + 1]
                c_plus = c0 + c1
                c_minus = c0 - c1
                val_P = np.einsum("abdc,ae,cf,ebdf->", Phi_conj, A_8[P_idx], c_plus, psi_b)
                val_Q = np.einsum("abdc,ae,cf,ebdf->", Phi_conj, A_8[Q_idx], c_minus, psi_b)
                term += s_b[P_idx] * val_P + s_b[Q_idx] * val_Q
            T_direct_8 += float(np.real(term))

        err_renou_2 = abs(T_renou_2 - 6.0 * np.sqrt(2.0))
        err_renou_8 = abs(T_direct_8 - 6.0 * np.sqrt(2.0))

        rec = {
            "err_PE_q": err_PE_q,
            "err_Vq": err_Vq,
            "err_J_E": err_J_E,
            "err_J2": err_J2,
            "max_leak": max(leak_errs.values()),
            "max_jlin": max(jlin_errs.values()),
            "max_sym": max(sym_errs.values()),
            "max_sq": max(sq_errs.values()),
            "max_anti": max(anti_errs.values()),
            "max_cyc": max(cyc_errs.values()),
            "err_ortho": err_ortho,
            "err_J_ket": err_J_ket,
            "err_pauli_2": err_pauli_2,
            "err_ident": err_ident,
            "S_chsh": S_chsh,
            "err_chsh": err_chsh,
            "grid_err": grid_err,
            "err_real_ident": err_real_ident,
            "real_corrs": real_corrs,
            "T_renou_2": T_renou_2,
            "T_direct_8": T_direct_8,
            "err_renou_2": err_renou_2,
            "err_renou_8": err_renou_8,
            "probs_b": probs_b,
        }
        results["axes"][axis_name][str(ka)] = rec

out_dir = os.path.dirname(__file__)
with open(os.path.join(out_dir, "results.json"), "w") as f:
    json.dump(results, f, indent=2)

# Pretty summary print
print("BellOnTheLightBand numerical verification summary:")
print(f"2*sqrt(2) = {2*np.sqrt(2):.15f}")
print(f"6*sqrt(2) = {6*np.sqrt(2):.15f}")
for ax in ("x", "y", "z"):
    for ka in ("0.3", "1.0", "2.0"):
        r = results["axes"][ax][ka]
        print(
            f"axis={ax} k={ka}: |PE-q|={r['err_PE_q']:.1e}, |JE-Jexp|={r['err_J_E']:.1e}, "
            f"cyc={r['max_cyc']:.1e}, CHSH={r['S_chsh']:.12f} (err {r['err_chsh']:.1e}), "
            f"Renou2={r['T_renou_2']:.12f}, Renou8={r['T_direct_8']:.12f} (err {r['err_renou_8']:.1e}), "
            f"real_yy={r['real_corrs']['yy']:.12f}"
        )
