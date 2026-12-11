"""B3 TwoElectrons: scattering of two approaching electrons on a 1D line under
Candidate (i) (contact on F_2) and Candidate (ii) (dynamical wire on F_2 + F_3)."""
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


def build_p0_two_packet_state(N, r0, q0, sigma, m1, m2, antisym=False):
    """Build P=0 relative-coordinate state phi(r, w1, w2) for walker 1 at 0 (+q0) and walker 2 at r0 (-q0).
    In relative coord r = x2 - x1: walker 1 moving right, walker 2 moving left => r decreases from r0 -> 0 -> -r0 (mod N).
    """
    p1 = fock1d.make_1d_packet(N, 0.0, +q0, sigma, m1, energy_sign=+1)   # (2, N)
    p2 = fock1d.make_1d_packet(N, float(r0), -q0, sigma, m2, energy_sign=+1)  # (2, N)
    phi = np.zeros((N, 2, 2), dtype=complex)
    for r in range(N):
        # sum_x p1(w1, x) * p2(w2, (x+r)%N)
        p2_shift = np.roll(p2, -r, axis=1)
        phi[r] = p1 @ p2_shift.T
    if antisym:
        # Antisymmetrize under (1 <-> 2): r -> (-r)%N, (w1 <-> w2)
        phi_ex = np.zeros_like(phi)
        for r in range(N):
            phi_ex[r] = phi[(-r) % N].T
        phi = phi - phi_ex
    phi /= np.linalg.norm(phi)
    return phi


def run_candidate_i_collision(N=64, r0=20, q0=0.6, sigma=3.5, m1=0.25, m2=0.25, g_c=0.2,
                              O_e8=None, chirality_op="I", antisym=False, T_steps=None):
    if O_e8 is None:
        O_e8 = np.array([[2.0]], dtype=complex)
    solver_int = fock1d.ContactF2FixedP(N, 0.0, [m1], [m2], O_e8, g_c=g_c, chirality_op=chirality_op)
    solver_free = fock1d.ContactF2FixedP(N, 0.0, [m1], [m2], O_e8, g_c=0.0, chirality_op=chirality_op)

    _, om1 = fock1d.dirac_spinor_1d(q0, m1, +1)
    _, om2 = fock1d.dirac_spinor_1d(-q0, m2, +1)
    vg1 = np.cos(m1) * np.sin(q0) / np.sin(om1)
    vg2 = np.cos(m2) * np.sin(q0) / np.sin(om2)
    v_rel = vg1 + vg2  # rate of decrease of r
    if T_steps is None:
        # Travel from r0=20 to r=-16 (=48) => delta_r = 36
        T_steps = int(round(36.0 / v_rel))

    phi0 = build_p0_two_packet_state(N, r0, q0, sigma, m1, m2, antisym=antisym)
    phi_i = phi0.reshape(N, 4).copy()
    phi_f = phi0.reshape(N, 4).copy()
    for _ in range(T_steps):
        phi_i = solver_int.step(phi_i)
        phi_f = solver_free.step(phi_f)

    # Measure reflection R (r in [2, N//2 - 2]) vs transmission T (r in [N//2 + 2, N - 2])
    # Wait: initially packet is at r0=20 in [2, 30]; after passing r=0 it moves into [N-30, N-2] = [34, 62]!
    wt_i = np.sum(np.abs(phi_i) ** 2, axis=1)
    wt_f = np.sum(np.abs(phi_f) ** 2, axis=1)
    refl_mask = np.zeros(N, dtype=bool)
    refl_mask[2 : N // 2 - 1] = True
    tran_mask = np.zeros(N, dtype=bool)
    tran_mask[N // 2 + 1 : N - 1] = True

    R_prob = float(np.sum(wt_i[refl_mask]))
    T_prob = float(np.sum(wt_i[tran_mask]))
    R_free = float(np.sum(wt_f[refl_mask]))
    T_free = float(np.sum(wt_f[tran_mask]))

    # Transmitted overlap phase shift delta_T = arg(<phi_free | P_tran | phi_int>)
    ov_tran = np.vdot(phi_f[tran_mask].reshape(-1), phi_i[tran_mask].reshape(-1))
    delta_T = float(np.angle(ov_tran))

    # Signed relative position shift in transmitted region (signed r in [-N/2, N/2))
    r_signed = np.arange(N, dtype=float)
    r_signed[r_signed >= N / 2] -= N
    r_mean_i = float(np.sum(r_signed[tran_mask] * wt_i[tran_mask]) / max(T_prob, 1e-15))
    r_mean_f = float(np.sum(r_signed[tran_mask] * wt_f[tran_mask]) / max(T_free, 1e-15))
    # Delay: if packet took LONGER (slowed down / reflected delay), r_mean_i is LESS negative (closer to 0), so r_mean_i - r_mean_f > 0
    time_delay = float((r_mean_i - r_mean_f) / v_rel)

    return {
        "E_total": float(om1 + om2),
        "v_rel": float(v_rel),
        "T_steps": T_steps,
        "R_prob": R_prob,
        "T_prob": T_prob,
        "R_free_leak": R_free,
        "T_free": T_free,
        "delta_T_rad": delta_T,
        "time_delay_steps": time_delay,
        "norm_err": float(abs(np.linalg.norm(phi_i) - 1.0)),
    }


def small_ring_energy_shift_cand_i(N=12, m=0.25, g_c=0.2, O_val=2.0):
    """Exact diagonalization of N=12 P=0 ring to read the energy shift Delta E = E(g) - E(0)
    of the lowest symmetric (r=0 non-vanishing) positive-energy 2-particle state."""
    O = np.array([[O_val]], dtype=complex)
    U_int = fock1d.ContactF2FixedP(N, 0.0, [m], [m], O, g_c=g_c).build_full_matrix()
    U_fre = fock1d.ContactF2FixedP(N, 0.0, [m], [m], O, g_c=0.0).build_full_matrix()
    # Ground positive-energy two-particle state at q=0 on EVEN r ONLY (since dr in {-2, 0, +2} decouples odd r from r=0!)
    v0, om0 = fock1d.dirac_spinor_1d(0.0, m, +1)
    r_even = np.array([1.0 if r % 2 == 0 else 0.0 for r in range(N)], dtype=complex)
    r_even /= np.linalg.norm(r_even)
    psi_ref = np.kron(r_even, np.kron(v0, v0))
    # Note: in free U_fre, psi_ref is an EXACT eigenstate at phase -2*m = -0.5!
    # In U_int, the N-fold degenerate r-states mix into 1 shifted r=0 symmetric state + (N-1) unshifted node-at-0 states.
    # So pick the eigenstate of U_int whose energy is NEAREST -0.5 AND has largest overlap with psi_ref (or largest |<psi_ref|evec>| excluding unshifted ones)!
    evals_f, evecs_f = np.linalg.eig(U_fre)
    evals_i, evecs_i = np.linalg.eig(U_int)
    E0 = 2.0 * m
    # Find eigenvalues of U_int within 0.3 of E0 that have overlap > 0.1 with psi_ref
    ovs_i = np.abs(evecs_i.conj().T @ psi_ref) ** 2
    cands = []
    for k in range(len(evals_i)):
        Ek = -float(np.angle(evals_i[k]))
        if ovs_i[k] > 0.05 and abs(Ek - E0) < 0.35:
            cands.append((ovs_i[k], Ek))
    cands.sort(reverse=True)
    # First-order expectation on even-r state: weight at r=0 is 2/N, so first-order shift is 2 * g_c * O_val / N!
    Eg = cands[0][1]
    return {"E0": E0, "Eg": Eg, "delta_E": Eg - E0, "first_order_pred": 2.0 * g_c * O_val / N, "ref_overlap_int": cands[0][0]}


def run_candidate_ii_collision(N=40, r0=12, q0=0.6, sigma=3.0, m1=0.25, m2=0.25, g=0.15,
                               wire_mode="walk_full", photon_only=True, species_pair=("e-", "e-")):
    """Test Candidate (ii) dynamical wire exchange in F_2 + F_3 at P=0.
    Also runs a single-particle dressed-product reference (interaction turned on ONLY for leg 1, then ONLY for leg 2?
    Even cleaner: compare Q_2 = -1 (like) vs Q_2 = +1 (unlike t-channel) vs Q_2 = 0 (unpaired self-energy control)!)
    """
    eL1 = lh.copy_member("e", 1)
    eL2 = lh.copy_member("e", 2)
    nuL1 = lh.copy_member("nu", 1)
    sp_roots = {
        "e-": (eL1, lh.copy_member("e^c", 2, neg=True)),
        "e+_t": (lh.e8.neg(lh.copy_member("e^c", 2, neg=True)), lh.e8.neg(eL1)),  # opposite Q=+1 for t-channel sign comparison
        "mu-": (eL2, lh.copy_member("e^c", 1, neg=True)),
        "nu": (nuL1, lh.copy_member("nu^c", 2, neg=True)),
    }
    sA, sB = species_pair
    rAL, rAR = sp_roots[sA]
    rBL, rBR = sp_roots[sB]

    if photon_only:
        wires = [("gamma", lh.Qv, lh.ip(lh.Qv, lh.Qv), 0.0)]
    else:
        # Use photon (massless) + Z (mass M_Z=0.32 from A3) + room_0..3 (or effective total wire)
        wires = []
        for idx_w, (wnm, wv, n2) in enumerate(zip(lh.CARTAN_ORTH_NAMES, lh.CARTAN_ORTH_VECS, lh.CARTAN_ORTH_NSQ)):
            # Keep only photon, Z, and room wires (colour=0 for leptons)
            if wnm.startswith("colour"):
                continue
            mw = 0.0 if wnm == "photon" else 0.30
            wires.append((wnm, wv, n2, mw))

    masses = {sA: m1, sB: m2}
    for wnm, _, _, mw in wires:
        masses[wnm] = mw

    f2_ch = [(sA, sB)]
    f3_ch = [(sA, sB, wnm) for wnm, _, _, _ in wires]
    verts = []
    for c3, (wnm, wv, n2, _) in enumerate(wires):
        nrm = float(np.sqrt(float(n2)))
        cAL = float(lh.ip(rAL, wv)) / nrm
        cAR = float(lh.ip(rAR, wv)) / nrm
        cBL = float(lh.ip(rBL, wv)) / nrm
        cBR = float(lh.ip(rBR, wv)) / nrm
        W1 = np.zeros((4, 2), dtype=complex)
        W2 = np.zeros((4, 2), dtype=complex)
        for wg in range(2):
            W1[0 * 2 + wg, 0] = cAL / np.sqrt(2.0)
            W1[1 * 2 + wg, 1] = cAR / np.sqrt(2.0)
            W2[0 * 2 + wg, 0] = cBL / np.sqrt(2.0)
            W2[1 * 2 + wg, 1] = cBR / np.sqrt(2.0)
        if np.max(np.abs(W1)) > 0:
            verts.append(("2to3_leg1", 0, c3, W1))
        if np.max(np.abs(W2)) > 0:
            verts.append(("2to3_leg2", 0, c3, W2))

    sys_int = fock1d.BracketF123FixedP(N, 0.0, masses, [], f2_ch, f3_ch, verts, g=g)
    sys_free = fock1d.BracketF123FixedP(N, 0.0, masses, [], f2_ch, f3_ch, verts, g=0.0)

    # If wire_mode == 'pos_energy_proj', replace the gamma shift in F3 by positive-energy dispersion exp(-i |q_gamma|)
    if wire_mode == "pos_energy_proj":
        assert len(wires) == 1
        # Build unitary positive-energy propagator on wire coordinate r3 in F3 (with electron walk unchanged)
        # In Fourier space of r3 (x3 - x1): wait, x3 shifts by +1 (w3=0) or -1 (w3=1);
        # positive-energy dispersion omega = +|q3| acts by exp(-i |q3|) in x3-momentum!
        # Let's build U_pos_gamma cleanly: in F3, replace U_walk by:
        # 1) shift & mass on (1, 2) ONLY (d3 = 0), then 2) FFT on r3 -> multiply by exp(-i |q3|) -> IFFT on r3!
        pass  # handled below in custom step loop

    def step_pos_proj(sys_obj, state, do_int=True):
        # First apply (e1, e2) walk without moving gamma (using a temporary m_gamma=0 zero-shift walk? Even simpler:
        # apply sys_obj.U_walk, then undo the naive w3 shift and apply exp(-i |q3|) on r3!)
        # Wait: w3=0 shifted r3 by +1 (e^{-i q3}), w3=1 shifted r3 by -1 (e^{+i q3}).
        # For positive-energy wire, BOTH w3=0 and w3=1 should carry phase exp(-i |q3|)!
        # Let's test directly by modifying U_walk on F3 in FFT of r3:
        psi = sys_obj.U_walk @ state
        f3 = psi[sys_obj.off3:].reshape(N, N, 2, 2, 2)
        # Undo w3=+1/-1 shift on r3 and apply exp(-i |q3|):
        f3_fix = np.empty_like(f3)
        f3_fix[:, :, :, :, 0] = np.roll(f3[:, :, :, :, 0], -1, axis=1)
        f3_fix[:, :, :, :, 1] = np.roll(f3[:, :, :, :, 1], +1, axis=1)
        q3 = 2 * np.pi * np.fft.fftfreq(N, 1.0)
        phase_pos = np.exp(-1j * np.abs(q3))[None, :, None, None, None]
        f3_pos = np.fft.ifft(np.fft.fft(f3_fix, axis=1) * phase_pos, axis=1)
        psi_out = psi.copy()
        psi_out[sys_obj.off3:] = f3_pos.reshape(-1)
        if do_int and sys_obj.g != 0.0:
            from scipy.sparse.linalg import expm_multiply
            psi_out = expm_multiply(-1j * sys_obj.g * sys_obj.H_v, psi_out)
        return psi_out

    _, om1 = fock1d.dirac_spinor_1d(q0, m1, +1)
    _, om2 = fock1d.dirac_spinor_1d(-q0, m2, +1)
    v_rel = np.cos(m1) * np.sin(q0) / np.sin(om1) + np.cos(m2) * np.sin(q0) / np.sin(om2)
    T_steps = int(round(24.0 / v_rel))

    phi0 = build_p0_two_packet_state(N, r0, q0, sigma, m1, m2, antisym=False)
    st_i = np.zeros(sys_int.dim, dtype=complex)
    st_i[sys_int.off2 : sys_int.off3] = phi0.reshape(-1)
    st_f = st_i.copy()

    for _ in range(T_steps):
        if wire_mode == "walk_full":
            st_i = sys_int.step(st_i)
            st_f = sys_free.step(st_f)
        else:
            st_i = step_pos_proj(sys_int, st_i, True)
            st_f = step_pos_proj(sys_free, st_f, False)

    f2_i = st_i[sys_int.off2 : sys_int.off3].reshape(N, 4)
    f2_f = st_f[sys_free.off2 : sys_free.off3].reshape(N, 4)
    f3_weight = float(np.sum(np.abs(st_i[sys_int.off3 :]) ** 2))

    wt_i = np.sum(np.abs(f2_i) ** 2, axis=1)
    wt_f = np.sum(np.abs(f2_f) ** 2, axis=1)
    refl_mask = np.zeros(N, dtype=bool)
    refl_mask[2 : N // 2 - 1] = True
    tran_mask = np.zeros(N, dtype=bool)
    tran_mask[N // 2 + 1 : N - 1] = True

    R_prob = float(np.sum(wt_i[refl_mask]))
    T_prob = float(np.sum(wt_i[tran_mask]))
    ov_tran = np.vdot(f2_f[tran_mask].reshape(-1), f2_i[tran_mask].reshape(-1))
    delta_T = float(np.angle(ov_tran))

    return {
        "wire_mode": wire_mode,
        "photon_only": photon_only,
        "species": list(species_pair),
        "g": g,
        "T_steps": T_steps,
        "R_prob": R_prob,
        "T_prob": T_prob,
        "F3_weight": f3_weight,
        "delta_T_rad": delta_T,
        "norm_err": float(abs(np.linalg.norm(st_i) - 1.0)),
    }


def small_ring_energy_shift_cand_ii(N=8, m=0.25, g=0.15, wire_mode="walk_full", same_vs_opp=1.0):
    """Exact diagonalization on N=8 in F_2 + F_3 (dim = 32 + 512 = 544) to read Delta E = E(g) - E(0)
    of the lowest 2-electron state for Cand (ii). `same_vs_opp = +1` (e-e-) vs `-1` (e-e+ t-channel)."""
    masses = {"e-": m, "p2": m, "gamma": 0.0}
    g_ph = -np.sqrt(3.0) / 2.0
    W1 = np.zeros((4, 2), dtype=complex)
    W2 = np.zeros((4, 2), dtype=complex)
    for w in range(2):
        for wg in range(2):
            W1[w * 2 + wg, w] = g_ph / np.sqrt(2.0)
            W2[w * 2 + wg, w] = same_vs_opp * g_ph / np.sqrt(2.0)
    verts = [("2to3_leg1", 0, 0, W1), ("2to3_leg2", 0, 0, W2)]
    sys_int = fock1d.BracketF123FixedP(N, 0.0, masses, [], [("e-", "p2")], [("e-", "p2", "gamma")], verts, g=g)

    U_w = sys_int.U_walk.toarray()
    if wire_mode == "pos_energy_proj":
        # Replace F3 wire block propagator with exp(-i |q3|)
        F3_blk = U_w[sys_int.off3:, sys_int.off3:].copy()
        # Apply basis-by-basis or directly in matrix
        q3 = 2 * np.pi * np.fft.fftfreq(N, 1.0)
        phase_pos = np.exp(-1j * np.abs(q3))[None, :, None, None, None]
        for col in range(sys_int.dim3):
            f3 = F3_blk[:, col].reshape(N, N, 2, 2, 2)
            f3_fix = np.empty_like(f3)
            f3_fix[:, :, :, :, 0] = np.roll(f3[:, :, :, :, 0], -1, axis=1)
            f3_fix[:, :, :, :, 1] = np.roll(f3[:, :, :, :, 1], +1, axis=1)
            f3_pos = np.fft.ifft(np.fft.fft(f3_fix, axis=1) * phase_pos, axis=1)
            F3_blk[:, col] = f3_pos.reshape(-1)
        U_w[sys_int.off3:, sys_int.off3:] = F3_blk

    U_free = U_w
    U_int = sl.expm(-1j * g * sys_int.H_v.toarray()) @ U_w

    v0, om0 = fock1d.dirac_spinor_1d(0.0, m, +1)
    psi_ref = np.zeros(sys_int.dim, dtype=complex)
    psi_ref[sys_int.off2 : sys_int.off3] = np.kron(np.ones(N, dtype=complex) / np.sqrt(N), np.kron(v0, v0))

    def eig_near_ref(U):
        evals, evecs = np.linalg.eig(U)
        ovs = np.abs(evecs.conj().T @ psi_ref) ** 2
        idx = int(np.argmax(ovs))
        return -float(np.angle(evals[idx])), float(ovs[idx])

    E0, ov0 = eig_near_ref(U_free)
    Eg, ovg = eig_near_ref(U_int)
    return {"wire_mode": wire_mode, "same_vs_opp": same_vs_opp, "E0": E0, "Eg": Eg, "delta_E": Eg - E0, "ov_free": ov0, "ov_int": ovg}


def main():
    eL1 = lh.copy_member("e", 1)
    eL2 = lh.copy_member("e", 2)
    nuL1 = lh.copy_member("nu", 1)

    O_ee_11_all = fock1d.build_e8_contact_matrix([eL1], [eL1], "wire_all")
    O_ee_11_ph = fock1d.build_e8_contact_matrix([eL1], [eL1], "wire_photon")
    O_ee_12_all = fock1d.build_e8_contact_matrix([eL1], [eL2], "wire_all")
    O_enu_ph = fock1d.build_e8_contact_matrix([eL1], [nuL1], "wire_photon")
    O_enu_all = fock1d.build_e8_contact_matrix([eL1], [nuL1], "wire_all")

    # Candidate (i): energy & coupling sweep + controls
    cand_i = {
        "e1_e1_all_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ee_11_all),
        "e1_e1_all_gc_minus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=-0.2, O_e8=O_ee_11_all),
        "e1_e1_all_gc_plus_0.4_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.4, O_e8=O_ee_11_all),
        "e1_e1_all_gc_plus_0.2_q0.3": run_candidate_i_collision(q0=0.3, g_c=+0.2, O_e8=O_ee_11_all),
        "e1_e1_all_gc_plus_0.2_q1.0": run_candidate_i_collision(q0=1.0, g_c=+0.2, O_e8=O_ee_11_all),
        "e1_e1_antisym_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ee_11_all, antisym=True),
        "e1_e1_photon_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ee_11_ph),
        "e1_e2_all_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ee_12_all),
        "e1_nu1_photon_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_enu_ph),
        "e1_nu1_all_gc_plus_0.2_q0.6": run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_enu_all),
        "small_ring_E_shift_plus": small_ring_energy_shift_cand_i(g_c=+0.2, O_val=2.0),
        "small_ring_E_shift_minus": small_ring_energy_shift_cand_i(g_c=-0.2, O_val=2.0),
    }

    # Candidate (ii): dynamical wire exchange (weak coupling g=0.08 to keep perturbative regime clean, plus g=0.15)
    # Note: e1_nu1 has Q1=-1, Q2=0 so its shift vs free IS the pure leg-1 self-energy dressing!
    # Comparing e1_e1 (Q1=-1, Q2=-1) against e1_e+_t (Q1=-1, Q2=+1) cancels self-energy identically!
    cand_ii = {
        "e1_e1_walk_full_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="walk_full", photon_only=True, species_pair=("e-", "e-")),
        "e1_ep_t_walk_full_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="walk_full", photon_only=True, species_pair=("e-", "e+_t")),
        "e1_nu1_walk_full_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="walk_full", photon_only=True, species_pair=("e-", "nu")),
        "e1_e1_pos_proj_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "e-")),
        "e1_ep_t_pos_proj_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "e+_t")),
        "e1_nu1_pos_proj_photon_g0.03": run_candidate_ii_collision(g=0.03, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "nu")),
        "e1_e1_walk_full_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="walk_full", photon_only=True, species_pair=("e-", "e-")),
        "e1_ep_t_walk_full_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="walk_full", photon_only=True, species_pair=("e-", "e+_t")),
        "e1_nu1_walk_full_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="walk_full", photon_only=True, species_pair=("e-", "nu")),
        "e1_e1_pos_proj_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "e-")),
        "e1_ep_t_pos_proj_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "e+_t")),
        "e1_nu1_pos_proj_photon_g0.08": run_candidate_ii_collision(g=0.08, wire_mode="pos_energy_proj", photon_only=True, species_pair=("e-", "nu")),
        "e1_e1_walk_full_photon_g0.15": run_candidate_ii_collision(g=0.15, wire_mode="walk_full", photon_only=True, species_pair=("e-", "e-")),
        "e1_nu1_walk_full_photon_g0.15": run_candidate_ii_collision(g=0.15, wire_mode="walk_full", photon_only=True, species_pair=("e-", "nu")),
        "small_ring_E_shift_walk_full_like": small_ring_energy_shift_cand_ii(wire_mode="walk_full", same_vs_opp=+1.0),
        "small_ring_E_shift_walk_full_unlike": small_ring_energy_shift_cand_ii(wire_mode="walk_full", same_vs_opp=-1.0),
        "small_ring_E_shift_pos_proj_like": small_ring_energy_shift_cand_ii(wire_mode="pos_energy_proj", same_vs_opp=+1.0),
        "small_ring_E_shift_pos_proj_unlike": small_ring_energy_shift_cand_ii(wire_mode="pos_energy_proj", same_vs_opp=-1.0),
    }

    res = {"candidate_i": cand_i, "candidate_ii": cand_ii}
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
