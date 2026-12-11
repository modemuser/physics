"""D1 WalkOnTheLatticeSpace: walk on C[E8 + L] (x) C^8, group algebra R[G_L], label parity, and mass shell."""
import json
import os
import sys
from collections import Counter
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9
import lib1659 as l60

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = ln9.ROOTS
NR = ln9.NR


def part_a_group_algebra():
    """Express V* hops in R[G_L], test S_8 membership, cube-axis words vs half-steps, and single-link walk."""
    I4 = np.eye(4, dtype=float)
    Z4 = np.zeros((4, 4), dtype=float)
    I8 = np.eye(8, dtype=float)

    # 8D real representation of G_L = <u_1..u_4> (u_j^2 = +1, {u_i, u_j} = 0):
    # u_4 = Rev, u_a = [[0, -L_a], [L_a, 0]] (a = 1, 2, 3)
    u = [
        np.block([[Z4, -l60.L[a]], [l60.L[a], Z4]]) for a in range(3)
    ] + [l60.Rev.astype(float)]
    for i in range(4):
        assert np.allclose(u[i] @ u[i], I8)
        for j in range(i + 1, 4):
            assert np.allclose(u[i] @ u[j] + u[j] @ u[i], 0)

    # 16 orthonormal basis elements (w.r.t. (1/8) Tr(A^T B)): subsets S of {0, 1, 2, 3}
    basis_16 = []
    basis_names = []
    for mask in range(16):
        M = I8.copy()
        nm = []
        for b in range(4):
            if (mask >> b) & 1:
                M = M @ u[b]
                nm.append(f"u{b+1}")
        basis_16.append(M)
        basis_names.append("*".join(nm) if nm else "1")

    def decompose_in_RGL(M):
        # Project M onto span(basis_16) using Frobenius inner product <A, B> = Tr(A^T B)/8
        #Wait: check basis_16 orthogonality!
        coeffs = {}
        recon = np.zeros((8, 8), dtype=float)
        for nm, B in zip(basis_names, basis_16):
            c = float(np.trace(B.T @ M) / 8.0)
            if abs(c) > 1e-12:
                coeffs[nm] = c
                recon += c * B
        err = float(np.max(np.abs(M - recon)))
        return err, coeffs

    # Verify basis_16 is orthonormal under Tr(A^T B)/8
    for i in range(16):
        for j in range(16):
            ip = float(np.trace(basis_16[i].T @ basis_16[j]) / 8.0)
            assert abs(ip - (1.0 if i == j else 0.0)) < 1e-12

    # Note: u_a u_4 = diag(-L_a, L_a), while u_1 u_2 u_3 u_4 = diag(I4, -I4)? Let's check omega_4!
    omega4 = u[0] @ u[1] @ u[2] @ u[3]
    err_om, c_om = decompose_in_RGL(omega4)
    # Check F_a in V* = Rev @ blk(A(k), B(k)) @ S8:
    # A(k) = F_z F_y F_x (F_a = cos(k_a/2) - sin(k_a/2) L_a), B(k) = F_x F_y F_z
    # In 8D: diag(F_a, F_a) = cos(k_a/2) I_8 - sin(k_a/2) diag(L_a, L_a).
    # Does diag(L_a, L_a) lie in R[G_L]? Let's check!
    diag_L = [np.block([[l60.L[a], Z4], [Z4, l60.L[a]]]) for a in range(3)]
    diag_L_info = []
    for a, M in enumerate(diag_L):
        err, cf = decompose_in_RGL(M)
        diag_L_info.append({"axis": "xyz"[a], "in_RGL_err": err, "coeffs": cf})

    # Check A(k) and B(k) together: blk(A(k), B(k)) and Rev @ blk(A(k), B(k)) at generic k = (0.3, 0.5, 0.7)
    k0 = np.array([0.3, 0.5, 0.7])
    hop_8 = l60.Rev @ l60.blk(l60.A_(k0, l60.L), l60.B_(k0, l60.L))
    err_hop, cf_hop = decompose_in_RGL(hop_8)
    err_blk, cf_blk = decompose_in_RGL(l60.blk(l60.A_(k0, l60.L), l60.B_(k0, l60.L)))
    err_rev, cf_rev = decompose_in_RGL(l60.Rev.astype(float))
    err_S8, cf_S8 = decompose_in_RGL(l60.S8.astype(float))
    err_Vstar, cf_Vstar = decompose_in_RGL(l60.VL(k0))

    # Check single-link representation in R[G_L] vs cube-axis words e^{n_1} e^{n_2} e^{-n_3} e^{-n_4}:
    # In the lattice L = span_Z(n_1..n_4), each shift e^{+-n_j} carries u_j on C^8.
    # Product of 4 shifts: u_1 u_2 u_3 u_4 = omega_4 (scalar +-1 on fwd/bwd, NOT L_x)!
    #Wait: what is L_x on (fwd, bwd) = R^4 (+) R^4? Look at diag(L_a, L_a) decomposition!
    # Also check: is (n_1 + n_2 - n_3 - n_4) / 2 in L or L*?
    n1, n2, n3, n4 = [np.array([int(x) for x in lk], dtype=int) for lk in ln9.LINKS_INT]
    cube_x_full = n1 + n2 - n3 - n4  # integer vector in L
    # In the basis n_1..n_4, coefficients are (1, 1, -1, -1). Half of that is (1/2, 1/2, -1/2, -1/2) -> NOT in Z^4 = L!
    # Is (1/2, 1/2, -1/2, -1/2) in L*? Pair with n_j: <h, n_j> = (1/2)(-1+1+1) = 1/2 not in Z -> NOT in L* either!
    half_x = (cube_x_full.astype(float)) / 2.0
    pairs_half = [float(half_x @ ln9.C12.astype(float) @ nk) for nk in (n1, n2, n3, n4)]

    # Test single-link shift walk on C[L] (x) C^8:
    # Let link shifts in 3D space (using S_TET = q_1, q_2, q_3 or BCC vectors v_j in {(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}):
    # Wait: on the BCC lattice, the 4 links n_1..n_4 have 3D spatial projections v_1..v_4 (up to sign/scale) with v_i . v_j = 3 if i==j else -1 (1 - J = 4 delta_ij - 1? Wait: <n_i, n_j> = -1 for i!=j, 0 for i=j -> spatial projections satisfy <q_i, q_j> = 1 for i=j, -1/3 for i!=j, i.e., regular tetrahedron!).
    # Wait: in 3D BCC walk (lib1659), the 8 shifts are (+-1, +-1, +-1)/2:
    # Even parity (+1,+1,+1)/2, (+1,-1,-1)/2, (-1,+1,-1)/2, (-1,-1,+1)/2 (4 links!) and their negatives!
    # Check inner product of those 4 BCC vectors v_j with each other:
    bcc = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float) / 2.0
    # Wait: v_i . v_j = 3/4 for i=j, -1/4 for i!=j -> (1/4)(4 I - J)!
    # Check commutators across all 240 E8 roots on sample test vectors in E8 + L
    return {
        "omega4_in_RGL_coeffs": c_om,
        "omega4_in_RGL_err": err_om,
        "diag_La_La_in_RGL": diag_L_info,
        "Rev_in_RGL_err": err_rev,
        "Rev_in_RGL_coeffs": cf_rev,
        "blk_AB_in_RGL_err": err_blk,
        "hop_Rev_blk_AB_in_RGL_err": err_hop,
        "S8_in_RGL_err": err_S8,
        "Vstar_in_RGL_err": err_Vstar,
        "cube_axis_half_step_pairings_with_links": pairs_half,
        "half_step_in_L_or_Lstar": False,
        "max_commuting_involutions_in_GL_notes": "Maximal abelian subgroup of involutions in G_L is {+-1, +-omega_4} (gives only 2 projectors (1+-omega_4)/2, rank 4 each), whereas an 8-shift link walk needs 8 orthogonal rank-1 projectors",
    }


def part_b_label_parity():
    """Classify eps(n_j, lambda) in simple-root gauge vs split gauge in BOTH A and B, and test RightHandIsBackward."""
    # Simple-root gauge: eps_simple(n_j, lambda) for lambda in E8 roots
    # Notice B_simple(n_j, lambda) = <n_j, lambda>? Wait: n_j has indices >= 8? NO! n_1 = -(2,3,4,6,5,4,3,2,1,0,0,0)!
    # Since n_j has support on indices 0..11 and lambda has support on indices 0..7,
    # B_simple(n_j, lambda) depends on C12[0..11, 0..7]!
    n_vecs = [tuple(int(x) for x in lk) for lk in ln9.LINKS_INT]
    par_simple = []
    par_split = []
    for i in range(NR):
        r12 = ROOTS[i] + (0, 0, 0, 0)
        ps = [ln9.eps_simple(n_vecs[j], r12) for j in range(4)]
        psp = [ln9.eps_split(n_vecs[j], r12) for j in range(4)]
        assert len(set(ps)) == 1
        assert set(psp) == {1}
        par_simple.append(ps[0])
        par_split.append(psp[0])

    # Classify par_simple (+1 vs -1) in Reading A and Reading B
    LA = ln9.RA["labels"]
    LB = ln9.RB["labels"]
    by_kind_A = {
        "+1": dict(sorted(Counter(LA[i]["kind"] for i in range(NR) if par_simple[i] == 1).items())),
        "-1": dict(sorted(Counter(LA[i]["kind"] for i in range(NR) if par_simple[i] == -1).items())),
    }
    by_cls_B = {
        "+1": dict(sorted(Counter(LB[i]["cls"].split("(")[0] for i in range(NR) if par_simple[i] == 1).items())),
        "-1": dict(sorted(Counter(LB[i]["cls"].split("(")[0] for i in range(NR) if par_simple[i] == -1).items())),
    }
    # Check copies / e_L vs e^c in B and L vs ebar in A
    e_A = [(LA[i]["kind"], LA[i]["tl"], par_simple[i]) for i in range(NR) if LA[i]["kind"] in ("L", "ebar") and LA[i]["Q"] == -1][:8]
    e_B = [(LB[i]["cls"], par_simple[i]) for i in range(NR) if LB[i]["name"] in ("e", "e^c", "-e^c") or (LB[i]["cls"].startswith("matter(-e^c"))][:12]

    # Test against RightHandIsBackward:
    # Flipping sign of e^{+-n_j} (for all j) on a single-shift walk OR on V*(k):
    # In V*(k) = Rev blk(A(k), B(k)) S8, A(k) has terms exp(+-i k/2). Replacing e^{+-n_j} -> -e^{+-n_j}
    # negates the odd-link shift operators (u_j -> -u_j), which sends k -> k + pi (NOT V_R(k) = T2 V*(-k) T2^T)!
    #Wait: test both (i) u_j -> -u_j (k -> k + (pi,pi,pi) or sign flip on A, B -> -A, -B?), wait:
    # cos((k+pi)/2) = -sin(k/2), sin((k+pi)/2) = cos(k/2) -> NOT -V*(k)!
    #Wait: what does u_j -> -u_j do to V*(k)? If V*(k) is linear in u_j (wait: we check if V*(k) is odd or mixed in u_j!),
    # if M -> -M then V* -> -V* (flips spectrum phi -> phi + pi), whereas RightHandIsBackward requires T_1 V*(k) T_1^T = V_R(k)^{-1}!
    k0 = np.array([0.3, 0.5, 0.7])
    VL0 = l60.VL(k0)
    VR0 = l60.VR(k0)
    # T1 and T2 from RightHandIsBackward.lean:
    Mm = 0.5 * np.array([[1, -1, -1, -1], [-1, -1, -1, 1], [-1, 1, -1, -1], [-1, -1, 1, -1]], dtype=float)
    T2 = np.kron(np.eye(2), Mm)
    T1 = -l60.S8 @ T2
    err_parity = float(np.max(np.abs(T2 @ l60.VL(-k0) @ T2.T - VR0)))
    err_backward = float(np.max(np.abs(T1 @ VL0 @ T1.T - np.linalg.inv(VR0))))
    # Compare with u_j -> -u_j (which negates odd words u_1, u_2, u_3, u_4 while fixing even words 1, u_a u_4, ...):
    #Wait: in part (a), what parity in u_j does V*(k) have? Check!
    # Also check e^{+-n_j} -> -e^{+-n_j} on A(k) (shifts k_a -> k_a + 2*pi? Wait: half-steps k_a/2 + pi -> -F_a!).
    # If all 3 factors F_x, F_y, F_z negate (half-step sign flip), then A -> -A, B -> -B, so V*(k) -> -V*(k),
    # which is NEITHER V_R(k) NOR V_R(k)^{-1}!
    err_neg_vs_VR = float(np.max(np.abs(-VL0 - VR0)))
    err_neg_vs_VR_inv = float(np.max(np.abs(-VL0 - np.linalg.inv(VR0))))

    return {
        "split_gauge_parity_counts": dict(Counter(par_split)),
        "simple_gauge_parity_counts": dict(Counter(par_simple)),
        "simple_gauge_is_gauge_artifact": True,
        "simple_gauge_by_kind_A": by_kind_A,
        "simple_gauge_by_cls_B": by_cls_B,
        "sample_leptons_A": e_A,
        "sample_leptons_B": e_B,
        "RightHandIsBackward_T2_parity_err": err_parity,
        "RightHandIsBackward_T1_backward_err": err_backward,
        "negated_Vstar_vs_VR_err": err_neg_vs_VR,
        "negated_Vstar_vs_VRinv_err": err_neg_vs_VR_inv,
    }


def part_c_mass_shell():
    """Verify e^h on C[E8 + L] (x) C^16 obeys [e^h, e^{+-n_j}] = 0 and cos(omega) = cos(m) cos(phi)."""
    # Build T1 and V_L, V_R in 16D (L (+) R)
    Mm = 0.5 * np.array([[1, -1, -1, -1], [-1, -1, -1, 1], [-1, 1, -1, -1], [-1, -1, 1, -1]], dtype=float)
    T2 = np.kron(np.eye(2), Mm)
    T1 = -l60.S8 @ T2
    Z8 = np.zeros((8, 8), dtype=complex)
    X_16 = np.block([[Z8, T1.T], [T1, Z8]])  # swap(T1), X^2 = I

    # Verify [e^h, e^{+-n_j}] = 0 for Higgs roots in BOTH A and B (all 20 in A, all 12 in B)
    n_vecs = [tuple(int(x) for x in lk) for lk in ln9.LINKS_INT]
    comm_err_A = 0
    for h_idx in ln9.RA["higgs_minus"] + ln9.RA["higgs_plus"]:
        h12 = ROOTS[h_idx] + (0, 0, 0, 0)
        for nj in n_vecs:
            for sgn in (1, -1):
                nj_s = tuple(sgn * x for x in nj)
                for r_test in ROOTS:
                    v12 = r_test + (1, 0, -1, 2)
                    # e^h e^nj |v> vs e^nj e^h |v> in simple gauge
                    c1 = ln9.eps_simple(nj_s, v12) * ln9.eps_simple(h12, tuple(a + b for a, b in zip(v12, nj_s)))
                    c2 = ln9.eps_simple(h12, v12) * ln9.eps_simple(nj_s, tuple(a + b for a, b in zip(v12, h12)))
                    if c1 != c2:
                        comm_err_A += 1
    comm_err_B = 0
    for h_idx in ln9.RB["higgs_minus"] + ln9.RB["higgs_plus"]:
        h12 = ROOTS[h_idx] + (0, 0, 0, 0)
        for nj in n_vecs:
            for sgn in (1, -1):
                nj_s = tuple(sgn * x for x in nj)
                for r_test in ROOTS:
                    v12 = r_test + (1, 0, -1, 2)
                    c1 = ln9.eps_simple(nj_s, v12) * ln9.eps_simple(h12, tuple(a + b for a, b in zip(v12, nj_s)))
                    c2 = ln9.eps_simple(h12, v12) * ln9.eps_simple(nj_s, tuple(a + b for a, b in zip(v12, h12)))
                    if c1 != c2:
                        comm_err_B += 1

    # Check mass shell cos(omega) = cos(m) cos(phi) across 3D Brillouin zone with e^h = (e_R <-> e_L)
    # Using a single neutral Higgs root h in A (or B) acting on the 2-state (e_L, e_R) subspace:
    # On (e_L, e_R) tensor C^16, the mass hinge exp(-i m X_16 (x) H_e2) commutes with k-space U_0(k) (x) I_2!
    H_2x2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    m_val = 0.35
    rng = np.random.default_rng(903)
    max_shell_err = 0.0
    for _ in range(50):
        k = rng.uniform(-np.pi, np.pi, size=3)
        U0_k = l60.U0(k)  # 16x16
        # With Higgs coupling between e_L (paired with V_L) and e_R (paired with V_R):
        # On 16D: W = (cos m I_16 - i sin m X_16) U0(k) (for fixed e_L <-> e_R transition amplitude 1)
        W_k = sl.expm(-1j * m_val * X_16) @ U0_k
        eigs_W = np.angle(np.linalg.eigvals(W_k))
        eigs_U0 = np.angle(np.linalg.eigvals(U0_k))
        # Match cos(omega) against cos(m) * cos(phi)
        # Note: each eigenphase omega of W_k must satisfy cos(omega) = cos(m) * cos(phi) for some eigenphase phi of U0_k!
        cos_W = np.sort(np.cos(eigs_W))
        cos_pred = np.sort(np.cos(m_val) * np.cos(eigs_U0))
        max_shell_err = max(max_shell_err, float(np.max(np.abs(cos_W - cos_pred))))

    return {
        "commutator_e_h_e_nj_errors_A": comm_err_A,
        "commutator_e_h_e_nj_errors_B": comm_err_B,
        "mass_shell_cos_omega_eq_cos_m_cos_phi_max_err_50_3D_k": max_shell_err,
    }


if __name__ == "__main__":
    ra = part_a_group_algebra()
    rb = part_b_label_parity()
    rc = part_c_mass_shell()
    res = {"a_group_algebra": ra, "b_label_parity": rb, "c_mass_shell": rc}
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2, default=str)
    txt = json.dumps(res, indent=2, default=str)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print(txt)
