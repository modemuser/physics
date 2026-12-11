"""D2 TwoElectrons3D:
1. Exact lattice size & memory budget for 3D F_3 (OUT OF REACH -> STOP) vs fixed-P=0 F_2.
2. Exact fixed-P=0 3D F_2 (Candidate i, local contact at r=0) on N=24^3 lattice comparing
   b=0 head-on vs b=6,10 finite impact parameters, +-g_c signs, e1+nu1 control, and Pauli antisymmetrized opposite-helicity.
"""
import json
import os
import sys
import time
import numpy as np
import scipy.fft as sfft

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

sys.path.insert(0, "<local-path>")
import lib03
import packet as pk1803

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def compute_memory_budget():
    rows = []
    for N in [8, 12, 16, 20, 24, 32]:
        f3_full_bytes = 2048 * (N ** 6) * 16
        f3_red_bytes = 8 * (N ** 6) * 16
        f2_full_bytes = 256 * (N ** 3) * 16
        rows.append({
            "N": N,
            "F3_full_2048_GB": round(f3_full_bytes / 1e9, 4),
            "F3_reduced_8_GB": round(f3_red_bytes / 1e9, 4),
            "F2_full_256_MB": round(f2_full_bytes / 1e6, 4),
        })
    return rows


def single_particle_k_profile(N, sig, q0, nh, m_e, x0_shift, helicity=+1):
    """Normalized 16-component k-space amplitude C(16, N, N, N) on the N^3 FFT grid."""
    P = pk1803.make_packet(N, sig, q0, nh, m_e, x0_shift, helicity=helicity)
    C = pk1803.kspace_state(P, 0)
    nrm = float(np.sqrt(np.sum(np.abs(C) ** 2)))
    if nrm == 0:
        raise RuntimeError("Zero norm packet")
    return C / nrm, P


def build_rel_state(C1, C2, antisym=False):
    """Fixed-P=0 relative state psi_rel with layout (N, N, N, 16, 16) for contiguous batched @."""
    N = C1.shape[1]
    idx_neg = (-np.arange(N)) % N
    C2_neg = C2[:, idx_neg[:, None, None], idx_neg[None, :, None], idx_neg[None, None, :]]
    C_rel = np.einsum("aijk,bijk->ijkab", C1, C2_neg)
    if antisym:
        C_exch = C_rel[idx_neg[:, None, None], idx_neg[None, :, None], idx_neg[None, None, :], :, :]
        C_exch = np.transpose(C_exch, (0, 1, 2, 4, 3))
        C_rel = C_rel - C_exch
    psi_rel = sfft.ifftn(C_rel, axes=(0, 1, 2), workers=2)
    nrm = float(np.sqrt(np.sum(np.abs(psi_rel) ** 2)))
    psi_rel /= nrm
    return np.ascontiguousarray(psi_rel)


def precompute_u_grids(N, m_e):
    """Precompute U_b(q, m_e) and U_b(-q, m_e)^T with shape (N, N, N, 16, 16)."""
    ax = 2.0 * np.pi * np.fft.fftfreq(N, 1.0)
    QX, QY, QZ = np.meshgrid(ax, ax, ax, indexing="ij")
    Q_pos = np.stack([QX, QY, QZ], axis=-1).reshape(-1, 3)
    U_pos = lib03.U_b(Q_pos, m_e).reshape(N, N, N, 16, 16)
    U_neg_T = np.ascontiguousarray(np.swapaxes(lib03.U_b(-Q_pos, m_e).reshape(N, N, N, 16, 16), -1, -2))
    q_perp_sq = QY ** 2 + QZ ** 2
    return np.ascontiguousarray(U_pos), U_neg_T, q_perp_sq, QY ** 2 + QZ ** 2 > 0.5 ** 2


def evolve_f2_3d(psi0, U_pos, U_neg_T, contact_angle, T_ticks, track_r0=False):
    """Evolve relative state psi(N, N, N, 16, 16) for T_ticks under free Ub(q)xUb(-q) + r=0 contact phase."""
    psi = psi0.copy()
    contact_phase = np.exp(-1j * contact_angle)
    peak_r0 = 0.0
    for t in range(T_ticks + 1):
        if track_r0:
            d0 = float(np.sum(np.abs(psi[0, 0, 0]) ** 2))
            if d0 > peak_r0:
                peak_r0 = d0
        if t == T_ticks:
            break
        C = sfft.fftn(psi, axes=(0, 1, 2), workers=2)
        C_next = U_pos @ C @ U_neg_T
        psi = sfft.ifftn(C_next, axes=(0, 1, 2), workers=2)
        if contact_angle != 0.0:
            psi[0, 0, 0] *= contact_phase
    return psi, peak_r0


def k_observables(psi, q_perp_sq):
    C = sfft.fftn(psi, axes=(0, 1, 2), workers=2)
    w_q = np.sum(np.abs(C) ** 2, axis=(3, 4))
    tot = float(np.sum(w_q))
    return float(np.sum(w_q * q_perp_sq) / tot)


def main():
    t0 = time.time()
    budget = compute_memory_budget()

    N = 20
    SIG = 2.0
    m_e = 0.25
    T_ticks = 14
    nh_x = np.array([1.0, 0.0, 0.0])
    s, _ = pk1803.solve_k0(nh_x, m_e, 0.5)
    q0 = s * nh_x

    eL1 = lh.copy_member("e", 1)
    nuL1 = lh.copy_member("nu", 1)
    splits_ee = lh.wire_pairing_split(eL1, eL1)
    splits_enu = lh.wire_pairing_split(eL1, nuL1)

    U_pos, U_neg_T, q_perp_sq, wide_mask = precompute_u_grids(N, m_e)

    # Single-step unitarity check
    psi_test = build_rel_state(
        single_particle_k_profile(N, SIG, q0, nh_x, m_e, np.array([-3.5, 0.0, 0.0]), +1)[0],
        single_particle_k_profile(N, SIG, -q0, -nh_x, m_e, np.array([+3.5, 0.0, 0.0]), +1)[0],
    )
    psi_test_1, _ = evolve_f2_3d(psi_test, U_pos, U_neg_T, 1.0, 1)
    unit_err = float(abs(np.sum(np.abs(psi_test_1) ** 2) - 1.0))

    cases = []
    # Impact parameter scan b in [0, 5, 8]
    # Note: relative separation at t=0 is r0 = (-7, b, 0); crossing r_x=0 near t=7; final r_x=+7 at t=14.
    for b in [0.0, 5.0, 8.0]:
        C1_p, _ = single_particle_k_profile(N, SIG, q0, nh_x, m_e, np.array([-3.5, 0.5 * b, 0.0]), +1)
        C2_p, _ = single_particle_k_profile(N, SIG, -q0, -nh_x, m_e, np.array([+3.5, -0.5 * b, 0.0]), +1)
        C2_m, _ = single_particle_k_profile(N, SIG, -q0, -nh_x, m_e, np.array([+3.5, -0.5 * b, 0.0]), -1)

        psi0_same = build_rel_state(C1_p, C2_p, antisym=False)
        psi_free, peak_r0_free = evolve_f2_3d(psi0_same, U_pos, U_neg_T, 0.0, T_ticks, track_r0=True)
        kp2_free = k_observables(psi_free, q_perp_sq)

        run_specs = [
            ("e1+e1_all8_g+0.5", +0.5 * float(splits_ee["total"]), False, psi0_same, psi_free, kp2_free, peak_r0_free),
            ("e1+e1_all8_g-0.5", -0.5 * float(splits_ee["total"]), False, psi0_same, psi_free, kp2_free, peak_r0_free),
            ("e1+e1_photon_g+0.5", +0.5 * float(splits_ee["photon"]), False, psi0_same, psi_free, kp2_free, peak_r0_free),
            ("e1+nu1_photon_g+0.5", +0.5 * float(splits_enu["photon"]), False, psi0_same, psi_free, kp2_free, peak_r0_free),
        ]

        if b in (0.0, 8.0):
            psi0_pauli = build_rel_state(C1_p, C2_m, antisym=True)
            psi_free_pauli, peak_r0_pauli = evolve_f2_3d(psi0_pauli, U_pos, U_neg_T, 0.0, T_ticks, track_r0=True)
            kp2_free_pauli = k_observables(psi_free_pauli, q_perp_sq)
            run_specs.append(
                ("e1+e1_pauli_opphel_all8_g+0.5", +0.5 * float(splits_ee["total"]), True, psi0_pauli, psi_free_pauli, kp2_free_pauli, peak_r0_pauli)
            )

        for label, angle, is_pauli, p0, pfree, kp_f, pk_r0 in run_specs:
            p_int, _ = evolve_f2_3d(p0, U_pos, U_neg_T, angle, T_ticks)
            nrm_dev = float(abs(np.sum(np.abs(p_int) ** 2) - 1.0))
            ov = np.vdot(pfree, p_int)
            delta_T = float(np.angle(ov))
            scatt_norm_sq = float(np.sum(np.abs(p_int - pfree) ** 2))
            kp2_int = k_observables(p_int, q_perp_sq)
            C_diff = sfft.fftn(p_int - pfree, axes=(0, 1, 2), workers=2)
            diff_w = np.sum(np.abs(C_diff) ** 2, axis=(3, 4))
            wide_frac = float(np.sum(diff_w * wide_mask) / np.sum(diff_w)) if np.sum(diff_w) > 1e-30 else 0.0
            cases.append({
                "b": b,
                "label": label,
                "pauli_antisym": is_pauli,
                "contact_angle": angle,
                "peak_r0_free_density": pk_r0,
                "norm_dev": nrm_dev,
                "delta_T": delta_T,
                "abs_ov": float(abs(ov)),
                "scattered_norm_sq": scatt_norm_sq,
                "delta_k_perp_sq": float(kp2_int - kp_f),
                "wide_angle_scattered_frac": wide_frac,
            })

    out = {
        "N": N,
        "sigma": SIG,
        "m_e": m_e,
        "T_ticks": T_ticks,
        "q0_mag": float(np.linalg.norm(q0)),
        "E8_pairings_ee": {k: float(v) for k, v in splits_ee.items()},
        "E8_pairings_enu": {k: float(v) for k, v in splits_enu.items()},
        "memory_budget": budget,
        "step_unitarity_err": unit_err,
        "f2_contact_cases": cases,
        "runtime_sec": round(time.time() - t0, 2),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(out, f, indent=2)

    print("Memory budget (N=24): F3_full =", budget[4]["F3_full_2048_GB"], "GB, F3_red =", budget[4]["F3_reduced_8_GB"], "GB, F2 =", budget[4]["F2_full_256_MB"], "MB")
    print("Unitarity err:", unit_err)
    for c in cases:
        print(f"b={c['b']:4.1f} {c['label']:28s} | ang={c['contact_angle']:+.4f} | pk_r0={c['peak_r0_free_density']:.2e} | scatt_sq={c['scattered_norm_sq']:.3e} | d_kp2={c['delta_k_perp_sq']:+.3e} | dT={c['delta_T']:+.5f} | wide={c['wide_angle_scattered_frac']:.3f}")
    print("Runtime:", out["runtime_sec"], "s")


if __name__ == "__main__":
    main()
