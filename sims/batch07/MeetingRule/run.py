"""B2 MeetingRule: test unitarity, charge conservation, fixed-P vs real-space equivalence,
and state-space sizes for BOTH Candidate (i) (contact on F_2) and Candidate (ii) (1 <-> 2 bracket on F_1+F_2+F_3)."""
import json
import os
import sys
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_hinge as lh
sys.path.insert(0, "<local-path>")
import fock1d

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def test_candidate_i():
    """Verify Candidate (i) unitarity, charge conservation, and real-space vs fixed-P match on N=8."""
    N = 8
    m_e = 0.25
    eL1 = lh.copy_member("e", 1)
    eL2 = lh.copy_member("e", 2)
    nuL1 = lh.copy_member("nu", 1)
    # Build E8 Casimir contact on {e_L[1], nu_L[1]} (to test W exchange too)
    labels = [eL1, nuL1]
    O_cas = fock1d.build_e8_contact_matrix(labels, labels, mode="casimir_all")
    O_wire = fock1d.build_e8_contact_matrix(labels, labels, mode="wire_all")
    O_phot = fock1d.build_e8_contact_matrix(labels, labels, mode="wire_photon")

    # Check Hermiticity
    herm_err = float(np.max(np.abs(O_cas - O_cas.conj().T)))

    # Build fixed-P=0 solver for N=8, g_c = 0.3
    g_c = 0.3
    solver_P0 = fock1d.ContactF2FixedP(N, P=0.0, masses1=[m_e, m_e], masses2=[m_e, m_e], O_e8=O_cas, g_c=g_c)
    U_P0 = solver_P0.build_full_matrix()
    unit_err_P0 = float(np.max(np.abs(U_P0.conj().T @ U_P0 - np.eye(U_P0.shape[0]))))

    # Build full real-space N^2 * D solver on N=8 for direct comparison!
    D = solver_P0.D  # 16
    dim_real = N * N * D
    U_real = np.zeros((dim_real, dim_real), dtype=complex)
    for x1 in range(N):
        for x2 in range(N):
            for idx in range(D):
                # l1, w1, l2, w2
                l1 = idx // (2 * 2 * 2)
                rem = idx % 8
                w1 = rem // 4
                l2 = (rem % 4) // 2
                w2 = rem % 2
                d1 = 1 if w1 == 0 else -1
                d2 = 1 if w2 == 0 else -1
                x1p = (x1 + d1) % N
                x2p = (x2 + d2) % N
                c = (x1 * N + x2) * D + idx
                # Apply shift, then U_mass, then U_contact if x1p == x2p
                vec_loc = np.zeros(D, dtype=complex)
                vec_loc[idx] = 1.0
                vec_loc = solver_P0.U_mass @ vec_loc
                if x1p == x2p:
                    vec_loc = solver_P0.U_contact_r0 @ vec_loc
                U_real[(x1p * N + x2p) * D : (x1p * N + x2p + 1) * D, c] = vec_loc
    unit_err_real = float(np.max(np.abs(U_real.conj().T @ U_real - np.eye(dim_real))))

    # Project random P=0 state into real space and evolve 12 steps
    rng = np.random.default_rng(11)
    phi0 = rng.normal(size=(N, D)) + 1j * rng.normal(size=(N, D))
    phi0 /= np.linalg.norm(phi0)
    psi_real = np.zeros((N, N, D), dtype=complex)
    for x1 in range(N):
        for r in range(N):
            psi_real[x1, (x1 + r) % N, :] = phi0[r, :] / np.sqrt(N)

    phi = phi0.copy()
    psi = psi_real.reshape(-1)
    for _ in range(12):
        phi = solver_P0.step(phi)
        psi = U_real @ psi

    psi_back = np.zeros_like(phi)
    psi_3d = psi.reshape(N, N, D)
    for x1 in range(N):
        for r in range(N):
            psi_back[r, :] += psi_3d[x1, (x1 + r) % N, :] / np.sqrt(N)
    equiv_err = float(np.max(np.abs(phi - psi_back)))

    # Charge conservation check: Q(e_L) = -1, Q(nu_L) = 0
    q_diag = np.zeros(D)
    qs = [-1.0, 0.0]
    for l1 in range(2):
        for w1 in range(2):
            for l2 in range(2):
                for w2 in range(2):
                    idx = ((l1 * 2 + w1) * 2 + l2) * 2 + w2
                    q_diag[idx] = qs[l1] + qs[l2]
    Q_op = np.kron(np.eye(N), np.diag(q_diag))
    q_comm_err = float(np.max(np.abs(U_P0 @ Q_op - Q_op @ U_P0)))

    return {
        "O_cas_herm_err": herm_err,
        "O_cas_2x2_diag_vals": [float(np.real(O_cas[0, 0])), float(np.real(O_cas[1, 1])), float(np.real(O_cas[3, 3]))],
        "O_cas_W_swap_amp": float(np.real(O_cas[2, 1])),
        "O_phot_vals": [float(np.real(O_phot[0, 0])), float(np.real(O_phot[1, 1])), float(np.real(O_phot[3, 3]))],
        "unitarity_err_fixedP_N8": unit_err_P0,
        "unitarity_err_real_N8": unit_err_real,
        "fixedP_vs_real_12steps_err": equiv_err,
        "charge_commutator_err": q_comm_err,
    }


def test_candidate_ii():
    """Verify Candidate (ii) unitarity, charge conservation, and real-space vs fixed-P match on N=6."""
    N = 6
    m_e = 0.25
    # Species: e- (m_e), photon gamma (0)
    # Channels: F1: [gamma]; F2: [(e-, e-)]; F3: [(e-, e-, gamma)]
    species_masses = {"e-": m_e, "gamma": 0.0}
    f1_sp = ["gamma"]
    f2_ch = [("e-", "e-")]
    f3_ch = [("e-", "e-", "gamma")]

    # E8 photon coupling: <e_L[1], H_Q>/|Q| = -sqrt(3)/2 (symmetric on L and R for vector photon, /sqrt(2) on w_gamma)
    g_ph = -np.sqrt(3.0) / 2.0
    W_emit = np.zeros((4, 2), dtype=complex)
    # w_in = 0 -> (w'=0, w_g=0) and (w'=0, w_g=1); w_in = 1 -> (w'=1, w_g=0) and (w'=1, w_g=1)
    for w in range(2):
        for wg in range(2):
            W_emit[w * 2 + wg, w] = g_ph / np.sqrt(2.0)

    verts = [
        ("2to3_leg1", 0, 0, W_emit),
        ("2to3_leg2", 0, 0, W_emit),
    ]
    g = 0.2
    sys_ii = fock1d.BracketF123FixedP(N, P=0.0, species_masses=species_masses,
                                      f1_species=f1_sp, f2_channels=f2_ch, f3_channels=f3_ch,
                                      vertices=verts, g=g)
    H_herm_err = float(np.max(np.abs((sys_ii.H_v - sys_ii.H_v.conj().T).toarray())))
    U_w = sys_ii.U_walk.toarray()
    walk_unit_err = float(np.max(np.abs(U_w.conj().T @ U_w - np.eye(sys_ii.dim))))
    U_v = sl.expm(-1j * g * sys_ii.H_v.toarray())
    U_full = U_v @ U_w
    full_unit_err = float(np.max(np.abs(U_full.conj().T @ U_full - np.eye(sys_ii.dim))))

    # Also build FULL real-space F_2 + F_3 (dim = N^2*4 + N^3*8) on N=6 to cross-check P=0!
    dim_r2 = N * N * 4
    dim_r3 = N * N * N * 8
    dim_r = dim_r2 + dim_r3
    # Build real-space U_walk_real and H_v_real
    U_wr = np.zeros((dim_r, dim_r), dtype=complex)
    M_e = np.array([[np.cos(m_e), -1j * np.sin(m_e)], [-1j * np.sin(m_e), np.cos(m_e)]], dtype=complex)
    M_ee = np.kron(M_e, M_e)
    M_eeg = np.kron(M_ee, np.eye(2, dtype=complex))
    for x1 in range(N):
        for x2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    col = (x1 * N + x2) * 4 + w1 * 2 + w2
                    x1p = (x1 + (1 if w1 == 0 else -1)) % N
                    x2p = (x2 + (1 if w2 == 0 else -1)) % N
                    for wout in range(4):
                        U_wr[(x1p * N + x2p) * 4 + wout, col] += M_ee[wout, w1 * 2 + w2]
    for x1 in range(N):
        for x2 in range(N):
            for x3 in range(N):
                for w1 in range(2):
                    for w2 in range(2):
                        for w3 in range(2):
                            col = dim_r2 + ((x1 * N + x2) * N + x3) * 8 + w1 * 4 + w2 * 2 + w3
                            x1p = (x1 + (1 if w1 == 0 else -1)) % N
                            x2p = (x2 + (1 if w2 == 0 else -1)) % N
                            x3p = (x3 + (1 if w3 == 0 else -1)) % N
                            for wout in range(8):
                                U_wr[dim_r2 + ((x1p * N + x2p) * N + x3p) * 8 + wout, col] += M_eeg[wout, w1 * 4 + w2 * 2 + w3]

    H_vr = np.zeros((dim_r, dim_r), dtype=complex)
    for x1 in range(N):
        for x2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    col = (x1 * N + x2) * 4 + w1 * 2 + w2
                    # leg 1 emits gamma at x3 = x1
                    for w1p in range(2):
                        for wg in range(2):
                            amp = W_emit[w1p * 2 + wg, w1]
                            row = dim_r2 + ((x1 * N + x2) * N + x1) * 8 + w1p * 4 + w2 * 2 + wg
                            H_vr[row, col] += amp
                            H_vr[col, row] += np.conj(amp)
                    # leg 2 emits gamma at x3 = x2
                    for w2p in range(2):
                        for wg in range(2):
                            amp = W_emit[w2p * 2 + wg, w2]
                            row = dim_r2 + ((x1 * N + x2) * N + x2) * 8 + w1 * 4 + w2p * 2 + wg
                            H_vr[row, col] += amp
                            H_vr[col, row] += np.conj(amp)

    U_full_r = sl.expm(-1j * g * H_vr) @ U_wr

    # Project a random P=0 F2 state to real space, evolve 8 steps in both, compare
    rng = np.random.default_rng(22)
    phi_p = np.zeros(sys_ii.dim, dtype=complex)
    phi_p[sys_ii.off2 : sys_ii.off3] = rng.normal(size=sys_ii.dim2) + 1j * rng.normal(size=sys_ii.dim2)
    phi_p /= np.linalg.norm(phi_p)

    psi_r = np.zeros(dim_r, dtype=complex)
    for x1 in range(N):
        for r2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    x2 = (x1 + r2) % N
                    psi_r[(x1 * N + x2) * 4 + w1 * 2 + w2] = phi_p[sys_ii.idx2(0, r2, w1, w2)] / np.sqrt(N)

    cur_p = phi_p.copy()
    cur_r = psi_r.copy()
    for _ in range(8):
        cur_p = sys_ii.step(cur_p)
        cur_r = U_full_r @ cur_r

    # Project cur_r back to fixed-P=0
    back_p = np.zeros_like(cur_p)
    for x1 in range(N):
        for r2 in range(N):
            x2 = (x1 + r2) % N
            for w1 in range(2):
                for w2 in range(2):
                    back_p[sys_ii.idx2(0, r2, w1, w2)] += cur_r[(x1 * N + x2) * 4 + w1 * 2 + w2] / np.sqrt(N)
        for r2 in range(N):
            for r3 in range(N):
                x2 = (x1 + r2) % N
                x3 = (x1 + r3) % N
                for w1 in range(2):
                    for w2 in range(2):
                        for w3 in range(2):
                            back_p[sys_ii.idx3(0, r2, r3, w1, w2, w3)] += cur_r[
                                dim_r2 + ((x1 * N + x2) * N + x3) * 8 + w1 * 4 + w2 * 2 + w3
                            ] / np.sqrt(N)

    equiv_err = float(np.max(np.abs(cur_p - back_p)))
    f3_weight = float(np.sum(np.abs(cur_p[sys_ii.off3 :]) ** 2))

    # Charge conservation: Q(gamma)=0 (F1), Q(e-e-)=-2 (F2), Q(e-e-gamma)=-2 (F3)
    q_diag = np.zeros(sys_ii.dim)
    q_diag[sys_ii.off1 : sys_ii.off2] = 0.0
    q_diag[sys_ii.off2 : sys_ii.off3] = -2.0
    q_diag[sys_ii.off3 :] = -2.0
    Q_op = np.diag(q_diag)
    q_comm_err = float(np.max(np.abs(U_full @ Q_op - Q_op @ U_full)))

    # State space sizes table for N = 16, 32, 48, 64
    sizes = []
    for Ns in (16, 32, 48, 64):
        # 2-wire chiral active-sector sizes (1 matter species + 1 carrier) vs all 248 labels (16 wires)
        sizes.append({
            "N": Ns,
            "cand_i_fixedP_active": Ns * 4,
            "cand_i_full_active": (Ns ** 2) * 4,
            "cand_i_full_all16x248": (Ns ** 2) * ((16 * 248) ** 2),
            "cand_ii_fixedP_F123_active": 2 + Ns * 4 + (Ns ** 2) * 8,
            "cand_ii_full_F123_active": Ns * 2 + (Ns ** 2) * 4 + (Ns ** 3) * 8,
            "cand_ii_full_F3_all16x248": (Ns ** 3) * ((16 * 248) ** 3),
        })

    return {
        "H_v_herm_err": H_herm_err,
        "U_walk_unit_err": walk_unit_err,
        "U_full_unit_err": full_unit_err,
        "fixedP_vs_real_8steps_err": equiv_err,
        "f3_excited_weight_after_8steps": f3_weight,
        "charge_commutator_err": q_comm_err,
        "state_space_sizes": sizes,
    }


def main():
    res = {
        "candidate_i": test_candidate_i(),
        "candidate_ii": test_candidate_ii(),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
