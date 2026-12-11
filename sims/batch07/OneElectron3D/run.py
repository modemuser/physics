"""D1 OneElectron3D: A1 + A3 labelled electron in 3D with the exact step of run 1803."""
import json
import os
import sys
import time
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

sys.path.insert(0, "<local-path>")
import lib03
import packet as pk1803
import realcheck as rc1803

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def find_electron_pair_higgs_root():
    eL1 = lh.copy_member("e", 1)
    mec2 = lh.copy_member("e^c", 2, neg=True)
    for r in lh.HIGGS_NEUTRAL_ROOTS:
        if lh.e8.add(eL1, r) == mec2 or lh.e8.add(eL1, lh.e8.neg(r)) == mec2:
            return r
    raise RuntimeError("No neutral Higgs root joining e_L[1] and -e^c[2]")


def build_3968_unitary(q_vec, ad_h):
    """Build exact 3968 x 3968 matrix (248 labels x 16 wires) for one 3D pair step at momentum q_vec:
    U_3968(q) = exp(-i X16 (x) ad(h)) * (I_248 (x) U_b(q, 0)),
    Wait: in lib03, U_b(q, m) = exp(-i m X16) * diag(V_L(q), V_R(q)), so U_b(q, 0) = diag(V_L(q), V_R(q))!
    Since X16^2 = I_16, exp(-i X16 (x) ad_h) = P_+ (x) exp(-i ad_h) + P_- (x) exp(+i ad_h).
    Here ordering of indices is (label 0..247, wire 0..15) so index = lbl*16 + wire.
    """
    Ub0 = lib03.U_b(q_vec[None, :], 0.0)[0]  # (16, 16) = diag(V_L(q), V_R(q))
    X16 = lib03.X16.astype(complex)
    I16 = np.eye(16, dtype=complex)
    Pp = 0.5 * (I16 + X16)
    Pm = 0.5 * (I16 - X16)
    E_m = sl.expm(-1j * ad_h)  # (248, 248)
    E_p = sl.expm(+1j * ad_h)  # (248, 248)
    return np.kron(E_m, Pp @ Ub0) + np.kron(E_p, Pm @ Ub0)


def main():
    t0 = time.time()
    r1 = find_electron_pair_higgs_root()
    eL1 = lh.copy_member("e", 1)
    mec2 = lh.copy_member("e^c", 2, neg=True)
    i_eL1 = lh.ROOT_INDEX[eL1]
    i_mec2 = lh.ROOT_INDEX[mec2]

    m_e = 0.25
    P248_single = lh.adjoint_matrix_248_orth({r1: m_e, lh.e8.neg(r1): m_e})
    coupling_val = P248_single[i_mec2, i_eL1]
    phase_h = complex(coupling_val / abs(coupling_val))

    # Subspace indices in 3968 = 248 x 16:
    # L wires (0..7) carry e_L[1]; R wires (8..15) carry -e^c[2] (and its antiparticle mirror L:-e^c[2], R:e_L[1]).
    # Wait: the 16D electron sector is {|w_L, e_L[1]> for w in 0..7} U {|w_R, -e^c[2]> for w in 8..15}.
    sub16_idx = [i_eL1 * 16 + w for w in range(8)] + [i_mec2 * 16 + w for w in range(8, 16)]
    other_idx = sorted(set(range(3968)) - set(sub16_idx))

    # Basis change matrix B_16 (3968 x 16) absorbing phase_h on R wires
    B16 = np.zeros((3968, 16), dtype=complex)
    for w in range(8):
        B16[i_eL1 * 16 + w, w] = 1.0
    for w in range(8, 16):
        B16[i_mec2 * 16 + w, w] = phase_h

    # Generic 3-pair Higgs (joins copy 1<->2, 2<->3, 1<->3) for negative control
    H_pairs = []
    seen = set()
    for r in lh.HIGGS_NEUTRAL_ROOTS:
        if r not in seen:
            H_pairs.append(r)
            seen.add(r)
            seen.add(lh.e8.neg(r))
    # Pick 3 independent-copy pairs
    h_3pair = {}
    for k, rp in enumerate([H_pairs[0], H_pairs[2], H_pairs[4]]):
        c = 0.15 + 0.05 * k
        h_3pair[rp] = c
        h_3pair[lh.e8.neg(rp)] = c
    P248_3pair = lh.adjoint_matrix_248_orth(h_3pair)

    q_tests = {
        "axis": np.array([0.52, 0.0, 0.0]),
        "diag": np.array([0.35, 0.35, 0.35]),
        "generic": np.array([0.41, 0.27, 0.18]),
    }

    leakage_checks = {}
    for qname, qv in q_tests.items():
        U3968 = build_3968_unitary(qv, P248_single)
        unit_err = float(np.max(np.abs(U3968.conj().T @ U3968 - np.eye(3968))))
        # Action on B16:
        U_sub_full = U3968 @ B16
        in_sub = B16.conj().T @ U_sub_full
        leak_mat = U_sub_full - B16 @ in_sub
        leak_norm = float(np.linalg.norm(leak_mat))
        Ub_direct = lib03.U_b(qv[None, :], m_e)[0]
        match_1803_err = float(np.max(np.abs(in_sub - Ub_direct)))

        # Also check 3-pair Higgs leakage
        U3968_3p = build_3968_unitary(qv, P248_3pair)
        U_sub_3p = U3968_3p @ B16
        leak_3p = U_sub_3p - B16 @ (B16.conj().T @ U_sub_3p)
        # Measure fractional norm leaked per normalized basis state averaged
        leak_3p_rms = float(np.sqrt(np.mean(np.sum(np.abs(leak_3p) ** 2, axis=0))))

        leakage_checks[qname] = {
            "q": qv.tolist(),
            "U3968_unit_err": unit_err,
            "single_pair_leak_norm": leak_norm,
            "match_run1803_Ub_max_err": match_1803_err,
            "three_pair_leak_rms_per_basis": leak_3p_rms,
        }

    # Exact charges of e_L[1] and -e^c[2] from lib_hinge
    def root_charges(v):
        return {
            "Q": float(lh.ip(v, lh.Qv)),
            "T3": float(lh.ip(v, lh.T3v)),
            "Y": float(lh.ip(v, lh.Yv)),
            "B_minus_L": float(lh.ip(v, lh.BLv)),
            "col_sq": float(lh.colour_sq(v)),
        }

    q_eL1 = root_charges(eL1)
    q_mec2 = root_charges(mec2)

    # 3D movie on N = 24^3 (sig=3.0) for both helicities + N=32 (sig=4.0) wrap check
    T_ticks = 10
    dirs = {
        "axis": np.array([1.0, 0.0, 0.0]),
        "diag": np.ones(3) / np.sqrt(3.0),
    }
    movie_specs = [
        ("axis", 24, 3.0, +1),
        ("axis", 24, 3.0, -1),
        ("diag", 24, 3.0, +1),
        ("diag", 24, 3.0, -1),
        ("diag", 32, 4.0, +1),
    ]

    movie_cases = []
    for dname, N, SIG, hel in movie_specs:
        nh = dirs[dname]
        f_target = 0.5
        s, vmax = pk1803.solve_k0(nh, m_e, f_target)
        q0 = s * nh
        D = f_target * T_ticks
        x0 = np.array([N / 2.0, N / 2.0, N / 2.0]) - 0.5 * D * nh
        P = pk1803.make_packet(N, SIG, q0, nh, m_e, x0, helicity=hel)
        q0_snap = P["q0"]
        nh_ = q0_snap / np.linalg.norm(q0_snap)
        v_pred, E_avg, wfrac = pk1803.predict(P)
        K = pk1803.kmoment_setup(P)

        # Initial real-space state from kspace_state(P, 0)
        C0 = pk1803.kspace_state(P, 0)
        psi_real = pk1803.to_real(C0)
        nrm0 = float(np.sum(np.abs(psi_real) ** 2))
        psi_real = psi_real / np.sqrt(nrm0)  # normalize to unit probability

        # Evolve tick-by-tick using rc1803.pair_real and compare against kspace_state(P, t)
        psi_cur = psi_real.copy()
        real_vs_k_errs = []
        centroids = []
        k_centroids = []
        fL_series = []
        norms = []
        charges_series = []

        for t in range(T_ticks + 1):
            C_exact = pk1803.kspace_state(P, t)
            psi_k_real = pk1803.to_real(C_exact) / np.sqrt(nrm0)
            rk_err = float(np.max(np.abs(psi_cur - psi_k_real)))
            real_vs_k_errs.append(rk_err)

            rho = np.sum(np.abs(psi_cur) ** 2, axis=0)
            tot_nrm = float(rho.sum())
            norms.append(tot_nrm)
            cen_r, cov_r = pk1803.moments(rho, N, nh_)
            cen_k, cov_k, _ = pk1803.kmoments(P, K, t)
            centroids.append(cen_r.tolist())
            k_centroids.append(cen_k.tolist())

            wL = float(np.sum(np.abs(psi_cur[:8]) ** 2) / tot_nrm)
            wR = 1.0 - wL
            fL_series.append(wL)
            # Expectation values of E8 charges from exact label weights (wL on e_L[1], wR on -e^c[2])
            Q_exp = wL * q_eL1["Q"] + wR * q_mec2["Q"]
            BL_exp = wL * q_eL1["B_minus_L"] + wR * q_mec2["B_minus_L"]
            T3_exp = wL * q_eL1["T3"] + wR * q_mec2["T3"]
            Y_exp = wL * q_eL1["Y"] + wR * q_mec2["Y"]
            col_exp = wL * q_eL1["col_sq"] + wR * q_mec2["col_sq"]
            charges_series.append({"t": t, "Q": Q_exp, "B_minus_L": BL_exp, "T3": T3_exp, "Y": Y_exp, "col_sq": col_exp})

            if t < T_ticks:
                psi_cur = rc1803.pair_real(psi_cur, m_e)

        # Unwrapped centroid velocity along ticks 0..T_ticks
        tt = np.arange(T_ticks + 1, dtype=float)
        kc_arr = np.array(k_centroids)
        rc_arr = np.array(centroids)
        # Unwrap real centroids relative to k_centroids
        rc_unwrap = kc_arr + (((rc_arr - kc_arr + N / 2.0) % N) - N / 2.0)
        v_meas_real = np.array([np.polyfit(tt, rc_unwrap[:, a], 1)[0] for a in range(3)])
        v_meas_k = np.array([np.polyfit(tt, kc_arr[:, a], 1)[0] for a in range(3)])
        speed_pred = float(np.linalg.norm(v_pred))
        speed_meas_real = float(np.linalg.norm(v_meas_real))
        speed_meas_k = float(np.linalg.norm(v_meas_k))

        # Check Z_k0 expectation from run1803
        ref_vec, hval = P["refs"][hel]
        Z_k0 = float(np.real(ref_vec.conj() @ lib03.Zc @ ref_vec))
        fL_k0 = 0.5 * (1.0 + Z_k0)

        movie_cases.append({
            "dir": dname,
            "helicity": hel,
            "nh": nh.tolist(),
            "N": N,
            "sigma": SIG,
            "m_e": m_e,
            "T_ticks": T_ticks,
            "q0_snap": q0_snap.tolist(),
            "E_avg_packet": float(E_avg),
            "w_type_weight": float(wfrac),
            "hval": float(hval),
            "v_pred": v_pred.tolist(),
            "speed_pred": speed_pred,
            "v_meas_real": v_meas_real.tolist(),
            "speed_meas_real": speed_meas_real,
            "speed_meas_k": speed_meas_k,
            "rel_speed_err_real": float((speed_meas_real - speed_pred) / speed_pred),
            "rel_speed_err_k": float((speed_meas_k - speed_pred) / speed_pred),
            "vec_dev_real": float(np.linalg.norm(v_meas_real - v_pred) / speed_pred),
            "real_vs_kspace_max_err": float(max(real_vs_k_errs)),
            "real_vs_kspace_com_max_diff": float(np.max(np.abs(rc_unwrap - kc_arr))),
            "norm_max_dev": float(max(abs(n - 1.0) for n in norms)),
            "fL_t0": fL_series[0],
            "fL_t10": fL_series[-1],
            "fL_mean": float(np.mean(fL_series)),
            "fL_k0_pred": fL_k0,
            "Z_k0": Z_k0,
            "Q_max_dev_from_minus1": float(max(abs(c["Q"] + 1.0) for c in charges_series)),
            "BL_max_dev_from_minus1": float(max(abs(c["B_minus_L"] + 1.0) for c in charges_series)),
            "col_max": float(max(c["col_sq"] for c in charges_series)),
            "T3_t0": charges_series[0]["T3"],
            "T3_t10": charges_series[-1]["T3"],
            "Y_t0": charges_series[0]["Y"],
            "Y_t10": charges_series[-1]["Y"],
            "cen_t0": rc_unwrap[0].tolist(),
            "cen_t10": rc_unwrap[-1].tolist(),
        })

    out = {
        "r1_higgs_root": list(r1),
        "coupling_val": float(np.real(coupling_val)),
        "phase_h": float(np.real(phase_h)),
        "charges_eL1": q_eL1,
        "charges_minus_ec2": q_mec2,
        "full_3968_leakage_checks": leakage_checks,
        "movie_cases": movie_cases,
        "runtime_sec": round(time.time() - t0, 2),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(out, f, indent=2)

    print("Higgs root:", r1, "coupling:", out["coupling_val"], "phase_h:", out["phase_h"])
    for qname, lc in leakage_checks.items():
        print(f"3968 check [{qname}]: unit={lc['U3968_unit_err']:.2e}, leak_1pair={lc['single_pair_leak_norm']:.2e}, match_1803={lc['match_run1803_Ub_max_err']:.2e}, leak_3pair={lc['three_pair_leak_rms_per_basis']:.4f}")
    for mc in movie_cases:
        print(f"Movie [{mc['dir']} N={mc['N']} hel={mc['helicity']:+d}]: v_pred={mc['speed_pred']:.6f}, v_k={mc['speed_meas_k']:.6f} ({mc['rel_speed_err_k']:.2e}), v_real={mc['speed_meas_real']:.6f} ({mc['rel_speed_err_real']:.2e}), rk_err={mc['real_vs_kspace_max_err']:.2e}, fL={mc['fL_t0']:.4f}->{mc['fL_t10']:.4f} (k0={mc['fL_k0_pred']:.4f}), Q_dev={mc['Q_max_dev_from_minus1']:.2e}, BL_dev={mc['BL_max_dev_from_minus1']:.2e}")
    print("Runtime:", out["runtime_sec"], "s")


if __name__ == "__main__":
    main()
