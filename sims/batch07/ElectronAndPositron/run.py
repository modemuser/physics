"""B4 ElectronAndPositron: (a) scattering sign vs B3; (b) 1-photon vs 2-photon annihilation
using massless photon wire H_Q from A3."""
import json
import os
import sys
import numpy as np

sys.path.insert(0, "<local-path>")
import lib_hinge as lh
sys.path.insert(0, "<local-path>")
import fock1d
sys.path.insert(0, "<local-path>")
import run as b3

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def part_a_scattering_vs_b3():
    eL1 = lh.copy_member("e", 1)
    meL1 = lh.e8.neg(eL1)
    O_ep_all = fock1d.build_e8_contact_matrix([eL1], [meL1], "wire_all")
    O_ep_ph = fock1d.build_e8_contact_matrix([eL1], [meL1], "wire_photon")
    O_ee_all = fock1d.build_e8_contact_matrix([eL1], [eL1], "wire_all")

    res_ee = b3.run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ee_all)
    res_ep_all = b3.run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ep_all)
    res_ep_ph = b3.run_candidate_i_collision(q0=0.6, g_c=+0.2, O_e8=O_ep_ph)
    e_shift_ee = b3.small_ring_energy_shift_cand_i(g_c=+0.2, O_val=+2.0)
    e_shift_ep = b3.small_ring_energy_shift_cand_i(g_c=+0.2, O_val=-2.0)

    return {
        "cand_i_e_e_gc_plus_0.2": res_ee,
        "cand_i_e_pos_all_gc_plus_0.2": res_ep_all,
        "cand_i_e_pos_photon_gc_plus_0.2": res_ep_ph,
        "small_ring_E_shift_ee": e_shift_ee,
        "small_ring_E_shift_ep": e_shift_ep,
    }


def test_1photon_forbidden(N=48, m_e=0.25, q0=0.6, g=0.15):
    """Test e- + e+ -> 1 gamma in F_2(e-, e+) + F_1(gamma) at P=0."""
    masses = {"e-": m_e, "e+": m_e, "gamma": 0.0}
    g_ph = np.sqrt(3.0) / 2.0  # |<e_L, H_Q>| / |Q|
    # Pair (e-, e+) annihilates on opposite chiralities (w1=0, w2=1) and (w1=1, w2=0) into gamma (wg=0,1)
    W_ann = np.zeros((4, 2), dtype=complex)  # rows w1*2+w2, cols wg
    for wg in range(2):
        W_ann[0 * 2 + 1, wg] = g_ph / np.sqrt(2.0)
        W_ann[1 * 2 + 0, wg] = g_ph / np.sqrt(2.0)
    verts = [("1to2", 0, 0, W_ann)]
    sys_1g = fock1d.BracketF123FixedP(N, 0.0, masses, ["gamma"], [("e-", "e+")], [], verts, g=g)

    phi0 = b3.build_p0_two_packet_state(N, r0=14, q0=q0, sigma=3.0, m1=m_e, m2=m_e)
    st = np.zeros(sys_1g.dim, dtype=complex)
    st[sys_1g.off2 : sys_1g.off3] = phi0.reshape(-1)

    _, om = fock1d.dirac_spinor_1d(q0, m_e, +1)
    v_rel = 2.0 * np.cos(m_e) * np.sin(q0) / np.sin(om)
    T_overlap = int(round(14.0 / v_rel))
    T_final = int(round(28.0 / v_rel))

    f1_weights = []
    for t in range(1, T_final + 1):
        st = sys_1g.step(st)
        f1_weights.append(float(np.sum(np.abs(st[: sys_1g.off2]) ** 2)))

    return {
        "E_total": float(2 * om),
        "T_overlap_step": T_overlap,
        "T_final_step": T_final,
        "peak_F1_weight_during_collision": float(max(f1_weights)),
        "final_F1_weight_separated": f1_weights[-1],
    }


def test_2photon_annihilation(N=40, m_e=0.25, q0=0.6, g_list=(0.05, 0.10, 0.15)):
    """Test e- + e+ -> 2 gamma via F_2(e-,e+) -> F_3(e-,e+,gamma) -> F_2(gamma,gamma) at P=0."""
    masses = {"e-": m_e, "e+": m_e, "gamma": 0.0}
    f1_sp = ["gamma"]
    f2_ch = [("e-", "e+"), ("gamma", "gamma")]  # 0: e-e+, 1: gamma-gamma
    f3_ch = [("e-", "e+", "gamma")]             # 0: e-e+gamma

    g_ph = np.sqrt(3.0) / 2.0
    # Leg 1 (e-): -g_ph * I_2
    W_e = np.zeros((4, 2), dtype=complex)
    # Leg 2 (e+): +g_ph * I_2
    W_p = np.zeros((4, 2), dtype=complex)
    for w in range(2):
        for wg in range(2):
            W_e[w * 2 + wg, w] = -g_ph / np.sqrt(2.0)
            W_p[w * 2 + wg, w] = +g_ph / np.sqrt(2.0)

    # Pair annihilation (e-, e+) -> gamma_2 (at r2=0 in F3 -> F2("gamma", "gamma"))
    # Rows: w_gamma2 (0,1), cols: w1*2 + w2
    W_merge = np.zeros((2, 4), dtype=complex)
    for wg in range(2):
        W_merge[wg, 0 * 2 + 1] = g_ph / np.sqrt(2.0)
        W_merge[wg, 1 * 2 + 0] = g_ph / np.sqrt(2.0)

    # Also allow F2(e-,e+) <-> F1(gamma) s-channel as in full bracket
    W_ann1 = W_merge.T.conj()  # (4, 2)

    verts = [
        ("1to2", 0, 0, W_ann1),
        ("2to3_leg1", 0, 0, W_e),
        ("2to3_leg2", 0, 0, W_p),
        ("2to3_merge12_to_leg1", 0, 1, W_merge),
    ]

    _, om_e = fock1d.dirac_spinor_1d(q0, m_e, +1)
    v_rel = 2.0 * np.cos(m_e) * np.sin(q0) / np.sin(om_e)
    r0 = 10
    # After collision at t ~ r0 / v_rel, evolve until photons separate by ~14 sites (speed 2.0 sites/step -> +7 steps)
    T_coll = int(round(r0 / v_rel))
    T_total = T_coll + 8

    phi0 = b3.build_p0_two_packet_state(N, r0=r0, q0=q0, sigma=2.8, m1=m_e, m2=m_e)
    runs = []
    for g in g_list:
        sys_2g = fock1d.BracketF123FixedP(N, 0.0, masses, f1_sp, f2_ch, f3_ch, verts, g=g)
        st = np.zeros(sys_2g.dim, dtype=complex)
        # initial state in F2 channel 0 ("e-", "e+")
        st[sys_2g.off2 : sys_2g.off2 + N * 4] = phi0.reshape(-1)

        gg_hist = []
        r_mean_gg_hist = []
        for t in range(1, T_total + 1):
            st = sys_2g.step(st)
            gg = st[sys_2g.off2 + N * 4 : sys_2g.off3].reshape(N, 4)
            p_gg = float(np.sum(np.abs(gg) ** 2))
            gg_hist.append(p_gg)
            if p_gg > 1e-16:
                wt_r = np.sum(np.abs(gg) ** 2, axis=1) / p_gg
                # Fold r into [0, N//2] to measure |x2 - x1| separation of the 2 photons!
                abs_r = np.minimum(np.arange(N), N - np.arange(N))
                r_mean_gg_hist.append(float(np.sum(abs_r * wt_r)))
            else:
                r_mean_gg_hist.append(0.0)

        # Momentum spectrum of outgoing (gamma, gamma) state at T_total:
        # In relative coord r = x2 - x1, FFT gives q_rel = q_gamma2 (since P = q1 + q2 = 0 => q2 = -q1)
        gg_end = st[sys_2g.off2 + N * 4 : sys_2g.off3].reshape(N, 2, 2)
        p_gg_end = gg_hist[-1]
        # Measure positive-energy outgoing pairs: (w1=0, w2=1) at q_rel < 0 (meaning q1 > 0 right, q2 < 0 left)
        # and (w1=1, w2=0) at q_rel > 0 (meaning q1 < 0 left, q2 > 0 right)
        gg_q = np.fft.fft(gg_end, axis=0) / np.sqrt(N)
        q_grid = 2 * np.pi * np.fft.fftfreq(N, 1.0)
        spec_q = np.sum(np.abs(gg_q) ** 2, axis=(1, 2))
        # Check weight on opposite-moving massless pairs: (w1=0,w2=1) + (w1=1,w2=0) vs same-chirality
        w_opp_chirality = float(np.sum(np.abs(gg_end[:, 0, 1]) ** 2 + np.abs(gg_end[:, 1, 0]) ** 2) / max(p_gg_end, 1e-20))
        # Peak |q_gamma| in positive-energy opposite-moving modes:
        pos_q_mask = q_grid > 0
        # For (w1=1, w2=0): walker 1 is left-mover (energy +|q1| for q1<0 => q_rel = q2 > 0), walker 2 is right-mover (+q2)!
        spec_pos_10 = np.abs(gg_q[:, 1, 0]) ** 2
        spec_pos_01 = np.abs(gg_q[:, 0, 1]) ** 2
        # Combine positive-energy weights by |q|
        abs_q_weights = np.zeros(N // 2 + 1)
        for j in range(N):
            if q_grid[j] > 0:
                abs_q_weights[j] += spec_pos_10[j]
            elif q_grid[j] < 0:
                abs_q_weights[N - j] += spec_pos_01[j]
            else:
                abs_q_weights[0] += spec_pos_10[0] + spec_pos_01[0]
        q_pos = q_grid[: N // 2 + 1]
        pos_energy_frac = float(np.sum(abs_q_weights) / max(p_gg_end, 1e-20))
        if np.sum(abs_q_weights) > 0:
            q_peak = float(q_pos[int(np.argmax(abs_q_weights))])
            q_mean = float(np.sum(q_pos * abs_q_weights) / np.sum(abs_q_weights))
        else:
            q_peak = 0.0
            q_mean = 0.0

        # Photon relative separation speed over last 4 steps (after formation)
        speed_rel = (r_mean_gg_hist[-1] - r_mean_gg_hist[-5]) / 4.0

        runs.append({
            "g": g,
            "P_2gamma": p_gg_end,
            "P_2gamma_over_g4": p_gg_end / (g ** 4),
            "F1_end": float(np.sum(np.abs(st[: sys_2g.off2]) ** 2)),
            "F3_end": float(np.sum(np.abs(st[sys_2g.off3 :]) ** 2)),
            "opp_chirality_frac": w_opp_chirality,
            "pos_energy_opp_moving_frac": pos_energy_frac,
            "photon_energy_target_omega_e": float(om_e),
            "photon_q_peak": q_peak,
            "photon_q_mean": q_mean,
            "rel_separation_speed_sites_per_step": float(speed_rel),
            "norm_err": float(abs(np.linalg.norm(st) - 1.0)),
        })

    return {"omega_e_initial": float(om_e), "T_coll": T_coll, "T_total": T_total, "runs": runs}


def main():
    res = {
        "a_scattering_vs_b3": part_a_scattering_vs_b3(),
        "b_1photon_forbidden": test_1photon_forbidden(),
        "b_2photon_annihilation": test_2photon_annihilation(),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
