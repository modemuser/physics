"""C2 ElectronMeetsOtherCopy: e_L[1] + (-e_L[2]) <-> c_12 neutral room carrier,
A3 mass of c_12, fusion, reverse decay, and flavour-violation implications."""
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


def check_c12_properties():
    eL1 = lh.copy_member("e", 1)
    meL2 = lh.copy_member("e", 2, neg=True)
    nuL1 = lh.copy_member("nu", 1)
    mnuL2 = lh.copy_member("nu", 2, neg=True)
    c12 = lh.e8.add(eL1, meL2)
    assert c12 in lh.ROOT_SET
    assert lh.e8.add(nuL1, mnuL2) == c12
    n_e_mu = lh.bracket_N(eL1, meL2)
    n_nu_numu = lh.bracket_N(nuL1, mnuL2)
    # Check charges of c12
    charges_c12 = {
        "root": list(c12),
        "kind": lh.classify_root(c12),
        "Q": str(lh.charges.electric(c12)),
        "twoT3": int(lh.ip(c12, lh.N2)),
        "Y": str(lh.charges.hyper_A(c12)),
        "BL": str(lh.ip(c12, lh.BLv)),
        "colour": [int(lh.ip(c12, lh.N1)), int(lh.ip(c12, lh.N3))],
        "N(e_L[1], -e_L[2])": n_e_mu,
        "N(nu_L[1], -nu_L[2])": n_nu_numu,
    }

    # Check ad(h) on c12 under: (a) 1 pair on {1,2}&{3,4}, (b) 1 pair on {1,3}&{2,4}, (c) generic 6 pairs
    idx_c12 = lh.ROOT_INDEX[c12]
    H0 = lh.HIGGS_NEUTRAL_ROOTS
    seen = set()
    pairs = []
    for r in H0:
        if r not in seen:
            seen.add(r); seen.add(lh.e8.neg(r))
            pairs.append(r)

    ad_norms = {}
    for label, psub in [("pair0_{12,34}", pairs[:1]), ("pair2_{14,23}", [pairs[2]]), ("all_6_pairs", pairs)]:
        coeffs = {}
        for idx_r, r in enumerate(psub):
            w = 0.25 * (idx_r + 1) / len(psub)
            coeffs[r] = w
            coeffs[lh.e8.neg(r)] = w
        P248 = lh.adjoint_matrix_248_orth(coeffs)
        ad_norms[label] = float(np.linalg.norm(P248[:, idx_c12]))

    return charges_c12, ad_norms


def simulate_fusion_and_decay():
    """1) Boosted collision e_L[1] + (-e_L[2]) -> c_12 at P > 0 so c_12 can be produced near shell!
       2) Prepared c_12 at rest decaying into e_L[1] + (-e_L[2]) and nu_L[1] + (-nu_L[2]).
    """
    m_e = 0.15
    m_mu = 0.45
    m_c12 = 0.70  # > m_e + m_mu = 0.60, so both decay AND fusion are kinematically open!
    N = 48
    g = 0.12

    masses = {"e-": m_e, "mu+": m_mu, "nu": 0.0, "numu_bar": 0.0, "c12": m_c12}
    f1_sp = ["c12"]
    f2_ch = [("e-", "mu+"), ("nu", "numu_bar")]

    # Bracket vertex acts on L-chirality (w1=0 of e-, w2=1 of mu+ where -e_L[2] sits on R-wires!
    # Wait: remember A1(b): e_L[1] sits on L (w=0), and -e_L[2] sits on R (w=1)!
    # So e_L[1] + (-e_L[2]) = c12 acts SPECIFICALLY at (w1=0, w2=1)!)
    # And N(e_L[1], -e_L[2]) = N(nu_L[1], -nu_L[2]) (let's pass exact bracket_N).
    n_e = float(lh.bracket_N(lh.copy_member("e", 1), lh.copy_member("e", 2, neg=True)))
    n_nu = float(lh.bracket_N(lh.copy_member("nu", 1), lh.copy_member("nu", 2, neg=True)))

    We = np.zeros((4, 2), dtype=complex)
    Wnu = np.zeros((4, 2), dtype=complex)
    for wc in range(2):
        We[0 * 2 + 1, wc] = n_e / np.sqrt(2.0)
        Wnu[0 * 2 + 1, wc] = n_nu / np.sqrt(2.0)

    verts = [("1to2", 0, 0, We), ("1to2", 0, 1, Wnu)]

    # 1. Collision e- + mu+ -> c12 -> e- + mu+ / nu + numu_bar (at P=0, q0=0.4: E_tot = 0.427 + 0.602 = 1.029 > 0.70)
    # Wait: at P=0, a single c12 has q=0 => energy m_c12 = 0.70; at P=0.84, c12 has energy arccos(cos(0.7)*cos(0.42)) = 0.796!
    # Let's test boosted collision at P = 2*pi*6/N = 0.7854 with q1=0.65, q2=P-q1=0.1354 -> check resonance!
    P_boost = 2.0 * np.pi * 6 / N
    # On resonance: match E_tot(q1, P-q1) == omega_c12(P)!
    _, om_cP = fock1d.dirac_spinor_1d(P_boost, m_c12, +1)
    # Also test P=0 with m_c12 = 1.03 (exact resonance with E_tot(q0=0.4))!
    m_c_res = 1.03
    sys_coll = fock1d.BracketF123FixedP(N, 0.0, {"e-": m_e, "mu+": m_mu, "nu": 0.0, "numu_bar": 0.0, "c12": m_c_res},
                                        f1_sp, f2_ch, [], verts, g=g)
    q0 = 0.4
    _, om_e = fock1d.dirac_spinor_1d(q0, m_e, +1)
    _, om_mu = fock1d.dirac_spinor_1d(-q0, m_mu, +1)
    v_rel = np.cos(m_e) * np.sin(q0) / np.sin(om_e) + np.cos(m_mu) * np.sin(q0) / np.sin(om_mu)
    T_coll_end = int(round(24.0 / v_rel))
    phi0 = b3.build_p0_two_packet_state(N, r0=10, q0=q0, sigma=3.0, m1=m_e, m2=m_mu)
    st = np.zeros(sys_coll.dim, dtype=complex)
    st[sys_coll.off2 : sys_coll.off2 + N * 4] = phi0.reshape(-1)
    c12_peak = 0.0
    nu_final = 0.0
    for t in range(1, T_coll_end + 1):
        st = sys_coll.step(st)
        c12_peak = max(c12_peak, float(np.sum(np.abs(st[: sys_coll.off2]) ** 2)))
    c12_end = float(np.sum(np.abs(st[: sys_coll.off2]) ** 2))
    nu_final = float(np.sum(np.abs(st[sys_coll.off2 + N * 4 :]) ** 2))

    # 2. Reverse decay: prepare a c_12 walker at rest (P=0, positive energy m_c = 0.80 > m_e + m_mu = 0.60)
    m_c_dec = 0.80
    sys_dec = fock1d.BracketF123FixedP(N, 0.0, {"e-": m_e, "mu+": m_mu, "nu": 0.0, "numu_bar": 0.0, "c12": m_c_dec},
                                       f1_sp, f2_ch, [], verts, g=0.10)
    vc0, _ = fock1d.dirac_spinor_1d(0.0, m_c_dec, +1)
    st_dec = np.zeros(sys_dec.dim, dtype=complex)
    st_dec[0:2] = vc0
    decay_hist = []
    for t in range(1, 21):
        st_dec = sys_dec.step(st_dec)
        p_c = float(np.sum(np.abs(st_dec[0:2]) ** 2))
        p_emu = float(np.sum(np.abs(st_dec[sys_dec.off2 : sys_dec.off2 + N * 4]) ** 2))
        p_nunu = float(np.sum(np.abs(st_dec[sys_dec.off2 + N * 4 :]) ** 2))
        if t in (1, 5, 10, 15, 20):
            decay_hist.append({"t": t, "P_c12": p_c, "P_e_mu": p_emu, "P_nu_numu": p_nunu})

    return {
        "resonant_collision_P0": {
            "E_total": float(om_e + om_mu),
            "M_c12": m_c_res,
            "T_steps": T_coll_end,
            "peak_c12_weight": c12_peak,
            "end_c12_weight": c12_end,
            "outgoing_nu_numu_from_c12": nu_final,
            "norm_err": float(abs(np.linalg.norm(st) - 1.0)),
        },
        "reverse_decay_from_rest": {
            "M_c12": m_c_dec,
            "m_e_plus_m_mu": m_e + m_mu,
            "history": decay_hist,
            "norm_err": float(abs(np.linalg.norm(st_dec) - 1.0)),
        },
    }


def main():
    c12_props, ad_norms = check_c12_properties()
    sim = simulate_fusion_and_decay()
    res = {"c12_properties": c12_props, "c12_ad_h_norms": ad_norms, "simulations": sim}
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
