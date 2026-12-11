"""C1 SmashHarder: e- + e+ -> mu- + mu+ across threshold, rate vs energy,
ratio to e-e+ (s-channel) and 2-gamma, and 3/5 room-wire share."""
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


def run_s_channel_collision(N=64, m_e=0.15, m_mu=0.45, q0=0.6, g=0.12, wires_mode="photon_only"):
    """Simulate e_L[1] + (-e_L[1]) -> mu_L[2] + (-mu_L[2]) (+ elastic s-channel proxy)
    in F_1(wires) + F_2(e-e+, mu-mu+, e3-e3+) on N=64 with wide packet sigma=5.5 to resolve threshold cleanly.
    """
    eL1 = lh.copy_member("e", 1)
    muL2 = lh.copy_member("e", 2)
    eL3 = lh.copy_member("e", 3)

    if wires_mode == "photon_only":
        wires = [("gamma", lh.Qv, lh.ip(lh.Qv, lh.Qv), 0.0)]
    elif wires_mode == "all8_massless":
        wires = [(wnm, wv, n2, 0.0) for wnm, wv, n2 in zip(lh.CARTAN_ORTH_NAMES, lh.CARTAN_ORTH_VECS, lh.CARTAN_ORTH_NSQ)
                 if not wnm.startswith("colour")]
    elif wires_mode == "all8_A3massive":
        wires = [(wnm, wv, n2, 0.0 if wnm == "photon" else 0.35)
                 for wnm, wv, n2 in zip(lh.CARTAN_ORTH_NAMES, lh.CARTAN_ORTH_VECS, lh.CARTAN_ORTH_NSQ)
                 if not wnm.startswith("colour")]
    else:
        raise ValueError(wires_mode)

    masses = {"e-": m_e, "e+": m_e, "mu-": m_mu, "mu+": m_mu, "e3-": m_e, "e3+": m_e}
    for wnm, _, _, mw in wires:
        masses[wnm] = mw

    f1_sp = [w[0] for w in wires]
    f2_ch = [("e-", "e+"), ("mu-", "mu+"), ("e3-", "e3+")]  # 0: e, 1: mu, 2: s-channel e-copy-3 reference

    verts = []
    for c1, (wnm, wv, n2, _) in enumerate(wires):
        nrm = float(np.sqrt(float(n2)))
        c_e = float(lh.ip(eL1, wv)) / nrm
        c_mu = float(lh.ip(muL2, wv)) / nrm
        c_e3 = float(lh.ip(eL3, wv)) / nrm
        for c2, amp in ((0, c_e), (1, c_mu), (2, c_e3)):
            if abs(amp) == 0:
                continue
            W = np.zeros((4, 2), dtype=complex)
            for wg in range(2):
                W[0 * 2 + wg, 0] = amp / np.sqrt(2.0)
                W[1 * 2 + wg, 1] = amp / np.sqrt(2.0)
            verts.append(("1to2", c1, c2, W))

    # Note: for s-channel elastic reference, e3 and mu both have same <e_L[1], wv> = <mu_L[2], wv> = <e_L[3], wv>
    # EXCEPT for self-coupling e_L[1] -> e_L[1], where <e_L[1], e_L[1]> = 2 vs <e_L[1], e_L[2]> = 1!
    # Wait: in our vertex, c_e for e-e+ -> wire -> e3-e3+ is <e_L[1], e_L[3]> = 1!
    # So we compute BOTH: P(e1 -> mu2) AND P(e1 -> e1_s_ch) via exact ratio (2 / 1)^2 = 4 in 8-wire, or direct simulation of (e1 -> e1') with c_e' = c_e!
    sys_s = fock1d.BracketF123FixedP(N, 0.0, masses, f1_sp, f2_ch, [], verts, g=g)
    # Also run an identical-coupling s-channel e' copy (with c_e' = c_e and mass m_e) in a separate clean run for exact ratio!
    verts_ee = []
    for c1, (wnm, wv, n2, _) in enumerate(wires):
        nrm = float(np.sqrt(float(n2)))
        c_e = float(lh.ip(eL1, wv)) / nrm
        W = np.zeros((4, 2), dtype=complex)
        for wg in range(2):
            W[0 * 2 + wg, 0] = c_e / np.sqrt(2.0)
            W[1 * 2 + wg, 1] = c_e / np.sqrt(2.0)
        verts_ee.append(("1to2", c1, 0, W))
        verts_ee.append(("1to2", c1, 1, W))
    sys_ee = fock1d.BracketF123FixedP(N, 0.0, {"e-": m_e, "e+": m_e, "e_p-": m_e, "e_p+": m_e, **{w[0]: w[3] for w in wires}},
                                      f1_sp, [("e-", "e+"), ("e_p-", "e_p+")], [], verts_ee, g=g)

    _, om_e = fock1d.dirac_spinor_1d(q0, m_e, +1)
    v_rel = 2.0 * np.cos(m_e) * np.sin(q0) / np.sin(om_e)
    r0 = 18
    T_total = int(round(36.0 / v_rel))
    phi0 = b3.build_p0_two_packet_state(N, r0=r0, q0=q0, sigma=5.5, m1=m_e, m2=m_e)

    st = np.zeros(sys_s.dim, dtype=complex)
    st[sys_s.off2 : sys_s.off2 + N * 4] = phi0.reshape(-1)
    for _ in range(T_total):
        st = sys_s.step(st)

    st_ee = np.zeros(sys_ee.dim, dtype=complex)
    st_ee[sys_ee.off2 : sys_ee.off2 + N * 4] = phi0.reshape(-1)
    for _ in range(T_total):
        st_ee = sys_ee.step(st_ee)

    mu_vec = st[sys_s.off2 + N * 4 : sys_s.off2 + 2 * N * 4].reshape(N, 4)
    ee_vec = st_ee[sys_ee.off2 + N * 4 :].reshape(N, 4)
    abs_r = np.minimum(np.arange(N), N - np.arange(N))
    sep_mask = abs_r >= 6

    p_mu_tot = float(np.sum(np.abs(mu_vec) ** 2))
    p_mu = float(np.sum(np.abs(mu_vec[sep_mask]) ** 2))
    p_ee_sch = float(np.sum(np.abs(ee_vec[sep_mask]) ** 2))
    if p_mu > 1e-16:
        wt_r = np.sum(np.abs(mu_vec[sep_mask]) ** 2, axis=1) / p_mu
        mu_sep = float(np.sum(abs_r[sep_mask] * wt_r))
    else:
        mu_sep = 0.0

    return {
        "q0": q0,
        "E_total": float(2 * om_e),
        "threshold_2m_mu": 2.0 * m_mu,
        "above_threshold": bool(2 * om_e > 2 * m_mu),
        "wires_mode": wires_mode,
        "P_mumu_total": p_mu_tot,
        "P_mumu": p_mu,
        "P_ee_same_copy_sch": p_ee_sch,
        "ratio_mumu_to_ee_sch": (p_mu / p_ee_sch) if p_ee_sch > 1e-16 else 0.0,
        "mu_mean_separation": mu_sep,
        "norm_err": float(abs(np.linalg.norm(st) - 1.0)),
    }


def main():
    m_e = 0.15
    m_mu = 0.45  # 2 * m_mu = 0.90
    q_sweep = [0.25, 0.38, 0.44, 0.50, 0.65, 0.85, 1.15]

    sweep_photon = [run_s_channel_collision(m_e=m_e, m_mu=m_mu, q0=q, wires_mode="photon_only") for q in q_sweep]
    sweep_all8_ml = [run_s_channel_collision(m_e=m_e, m_mu=m_mu, q0=q, wires_mode="all8_massless") for q in [0.38, 0.65, 1.15]]
    sweep_all8_A3 = [run_s_channel_collision(m_e=m_e, m_mu=m_mu, q0=q, wires_mode="all8_A3massive") for q in [0.38, 0.65, 1.15]]

    # Exact E8 wire-amplitude predictions across all chiralities (LL, LR, RL, RR)
    eL1 = lh.copy_member("e", 1)
    eR1 = lh.copy_member("e^c", 1, neg=True)
    muL2 = lh.copy_member("e", 2)
    muR2 = lh.copy_member("e^c", 2, neg=True)
    exact_ratios = {}
    for ch_name, (a, b) in [
        ("LL -> LL", (eL1, muL2)),
        ("LL -> RR", (eL1, muR2)),
        ("RR -> RR", (eR1, muR2)),
        ("RR -> LL", (eR1, muL2)),
    ]:
        sp_ab = lh.wire_pairing_split(a, b)
        sp_aa = lh.wire_pairing_split(a, a)
        exact_ratios[ch_name] = {
            "amp_photon_mu_over_e": str(sp_ab["photon"] / sp_aa["photon"]),
            "rate_photon_mu_over_e": str((sp_ab["photon"] / sp_aa["photon"]) ** 2),
            "amp_all8_mumu": str(sp_ab["total"]),
            "amp_all8_ee": str(sp_aa["total"]),
            "rate_all8_mumu_over_ee": str((sp_ab["total"] / sp_aa["total"]) ** 2),
            "room_share_of_e_wire": str(sp_aa["room"] / sp_aa["total"]),
        }

    # Compare against B4's 2-gamma rate at g=0.12 (extrapolated as 0.15 * g^4 ~ 3.1e-5 at m_e=0.25)
    # Run explicit 2-gamma at m_e=0.15, q0=0.85, g=0.12 on N=40 for direct comparison
    import ElectronAndPositron.run as b4
    res_2g = b4.test_2photon_annihilation(N=40, m_e=m_e, q0=0.85, g_list=(0.12,))["runs"][0]

    res = {
        "exact_E8_ratios": exact_ratios,
        "sweep_photon_only": sweep_photon,
        "sweep_all8_massless": sweep_all8_ml,
        "sweep_all8_A3massive": sweep_all8_A3,
        "direct_2gamma_comparison_q0.85_g0.12": res_2g,
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print("=== EXACT RATIOS ===")
    print(json.dumps(exact_ratios, indent=2))
    print("=== PHOTON SWEEP ===")
    for row in sweep_photon:
        print(f"q={row['q0']:.2f} E={row['E_total']:.4f} above={row['above_threshold']} P_mu={row['P_mumu']:.6e} P_ee={row['P_ee_same_copy_sch']:.6e} ratio={row['ratio_mumu_to_ee_sch']:.4f}")
    print("=== ALL8 MASSLESS ===")
    for row in sweep_all8_ml:
        print(f"q={row['q0']:.2f} E={row['E_total']:.4f} P_mu={row['P_mumu']:.6e} P_ee={row['P_ee_same_copy_sch']:.6e} ratio={row['ratio_mumu_to_ee_sch']:.4f}")
    print("=== 2-GAMMA AT q=0.85, g=0.12 ===", res_2g["P_2gamma"])


if __name__ == "__main__":
    main()
