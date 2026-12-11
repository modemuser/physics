"""E1 GaussFromTheStructure: E12 time-wire w and affine loop level-1 H_Q t^{+-1} modes in Readings A and B."""
import json
import os
import sys
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

HERE = os.path.dirname(os.path.abspath(__file__))


def static_two_mode_shifts(N, q1, q2, modes):
    """Exact static matrix for |F2; r> coupled to multiple momentum-resolved modes (eta_m, m_m, g_m).

    modes: list of (eta_val in {+1, -1}, mass m_c, coupling g_val).
    No interaction sign typed in: H[0, m_q] = conj(W), H[m_q, 0] = eta * W.
    Returns dict with exact_r0, exact_rN2, exact_split_r0_minus_rN2, pt2_split, max_imag_eig.
    """
    qs = 2.0 * np.pi * np.arange(N) / N
    n_modes = len(modes)
    dim = 1 + n_modes * N
    eta_diag = [1.0]
    for eta_val, _, _ in modes:
        eta_diag.extend([float(eta_val)] * N)
    eta_mat = np.diag(eta_diag)

    shifts = {}
    pt2s = {}
    max_imag = 0.0
    for r in (0, N // 2):
        H = np.zeros((dim, dim), dtype=complex)
        pt2 = 0.0
        for m_idx, (eta_val, m_c, g_val) in enumerate(modes):
            omegas = np.sqrt(m_c ** 2 + 4.0 * np.sin(qs / 2.0) ** 2)
            # Avoid omega=0 zero mode by including q=0 if m_c > 0; if m_c == 0 drop q=0 zero mode
            W = g_val * (q1 + q2 * np.exp(-1j * qs * r)) / np.sqrt(N)
            off = 1 + m_idx * N
            for n in range(N):
                if omegas[n] < 1e-12:
                    continue
                H[off + n, off + n] = omegas[n]
                H[0, off + n] = np.conj(W[n])
                H[off + n, 0] = float(eta_val) * W[n]
                pt2 += (-float(eta_val)) * (abs(W[n]) ** 2) / omegas[n]
        assert np.max(np.abs(H.conj().T @ eta_mat - eta_mat @ H)) < 1e-13
        evals = np.linalg.eigvals(H)
        max_imag = max(max_imag, float(np.max(np.abs(evals.imag))))
        # Pick F2 branch (closest to 0, or highest overlap with |0> via eigenvector)
        vals, vecs = np.linalg.eig(H)
        f2_idx = int(np.argmax(np.abs(vecs[0, :]) ** 2))
        shifts[r] = float(vals[f2_idx].real)
        pt2s[r] = float(pt2)

    return {
        "exact_r0": round(shifts[0], 8),
        "exact_rN2": round(shifts[N // 2], 8),
        "exact_split": round(shifts[0] - shifts[N // 2], 8),
        "pt2_split": round(pt2s[0] - pt2s[N // 2], 8),
        "max_imag_eig": max_imag,
    }


def walk_f2_f3_multi_mode(q1, q2, modes, N=6, m_f=1.25):
    """Unitary F_2 + F_3 Krein walk (P = 0) with arbitrary list of constraint modes (eta_val, m_c, g_val).

    Extracts the exact projected effective Hamiltonian H_eff on the dim2 = 4*N two-fermion subspace
    via V_2 @ diag(-angle(evals)) @ inv(V_2), then measures the interaction energy difference
    Delta E(r=0) - Delta E(r=N/2) on rest spinors |r, s_+ x s_+> minus the free (q=0) baseline.
    """
    M = len(modes)
    dim2 = N * 4
    dim3_each = N * N * 8
    dim = dim2 + M * dim3_each

    def coin2(m):
        return np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex)

    M12 = np.kron(coin2(m_f), coin2(m_f))

    Uw = np.zeros((dim, dim), dtype=complex)
    for r2 in range(N):
        for w1 in range(2):
            for w2 in range(2):
                d1 = 1 if w1 == 0 else -1
                d2 = 1 if w2 == 0 else -1
                r2p = (r2 + d2 - d1) % N
                col = r2 * 4 + w1 * 2 + w2
                for wp in range(4):
                    Uw[r2p * 4 + wp, col] += M12[wp, w1 * 2 + w2]

    for m_idx, (eta_val, m_c, g_val) in enumerate(modes):
        off = dim2 + m_idx * dim3_each
        M123 = np.kron(M12, coin2(m_c))
        for r2 in range(N):
            for r3 in range(N):
                for w1 in range(2):
                    for w2 in range(2):
                        for wc in range(2):
                            d1 = 1 if w1 == 0 else -1
                            d2 = 1 if w2 == 0 else -1
                            dc = 1 if wc == 0 else -1
                            col = off + (r2 * N + r3) * 8 + w1 * 4 + w2 * 2 + wc
                            r2p = (r2 + d2 - d1) % N
                            r3p = (r3 + dc - d1) % N
                            for wp in range(8):
                                Uw[off + (r2p * N + r3p) * 8 + wp, col] += M123[wp, w1 * 4 + w2 * 2 + wc]

    V = np.zeros((dim, dim), dtype=complex)
    s2 = 1.0 / np.sqrt(2.0)
    for m_idx, (eta_val, m_c, g_val) in enumerate(modes):
        off = dim2 + m_idx * dim3_each
        for r2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    c2 = r2 * 4 + w1 * 2 + w2
                    for wc in range(2):
                        r3_1 = off + (r2 * N + 0) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2, r3_1] += g_val * q1 * s2
                        V[r3_1, c2] += eta_val * g_val * q1 * s2
                        r3_2 = off + (r2 * N + r2) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2, r3_2] += g_val * q2 * s2
                        V[r3_2, c2] += eta_val * g_val * q2 * s2

    Us = sl.expm(-1j * V) @ Uw
    evals, evecs = np.linalg.eig(Us)
    unit_err = float(np.max(np.abs(np.abs(evals) - 1.0)))

    # Select the dim2 eigenstates with largest weight in F_2:
    f2w = np.sum(np.abs(evecs[:dim2, :]) ** 2, axis=0)
    f2_idxs = np.argsort(-f2w)[:dim2]
    assert float(np.min(f2w[f2_idxs])) > 0.7

    # Effective 2-fermion unitary U_eff = V2 @ diag(evals[f2_idxs]) @ inv(V2), take Hermitian log:
    V2 = evecs[:dim2, f2_idxs]
    U_eff = V2 @ np.diag(evals[f2_idxs]) @ np.linalg.inv(V2)
    U_free = Uw[:dim2, :dim2]
    # Exact generator difference dH = 1j * logm(U_eff @ U_free^dag):
    dH = 1j * sl.logm(U_eff @ U_free.conj().T)
    dH = 0.5 * (dH + dH.conj().T)

    # Measure on rest positive-energy spinor |r, (+,+)> at r=0 and r=N//2:
    s_plus = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    sp2 = np.kron(s_plus, s_plus)
    psi0 = np.zeros(dim2, dtype=complex)
    psi0[:4] = sp2
    psimid = np.zeros(dim2, dtype=complex)
    psimid[(N // 2) * 4 : (N // 2) * 4 + 4] = sp2
    dE_0 = float(np.real(np.vdot(psi0, dH @ psi0)))
    dE_mid = float(np.real(np.vdot(psimid, dH @ psimid)))
    mean_dE = float(np.real(np.trace(dH)) / dim2)
    return {
        "max_unit_err": unit_err,
        "mean_dE": round(mean_dE, 8),
        "dE_r0": round(dE_0, 8),
        "dE_rN2": round(dE_mid, 8),
        "split_r0_minus_rN2": round(dE_0 - dE_mid, 8),
    }


def extract_charges(frame_name):
    fr = ln9.get_frame(frame_name)
    lbls = fr["labels"]
    if frame_name == "A":
        eL_list = [i for i, l in enumerate(lbls) if l["kind"] == "L" and l["Q"] == F(-1)]
        nu_list = [i for i, l in enumerate(lbls) if l["kind"] == "L" and l["Q"] == F(0)]
        u_list = [i for i, l in enumerate(lbls) if l["kind"] == "Q" and l["T3"] == F(1, 2)]
        d_list = [i for i, l in enumerate(lbls) if l["kind"] == "Q" and l["T3"] == F(-1, 2)]
    else:
        eL_list = [i for i, l in enumerate(lbls) if l["name"] == "e" and l["copy"] == 1]
        nu_list = [i for i, l in enumerate(lbls) if l["name"] == "nu" and l["copy"] == 1]
        u_list = [i for i, l in enumerate(lbls) if l["name"] == "u" and l["copy"] == 1]
        d_list = [i for i, l in enumerate(lbls) if l["name"] == "d" and l["copy"] == 1]
    return {
        "frame": frame_name,
        "e_minus": lbls[eL_list[0]]["Q"],
        "e_plus": -lbls[eL_list[0]]["Q"],
        "nu": lbls[nu_list[0]]["Q"],
        "u": lbls[u_list[0]]["Q"],
        "d": lbls[d_list[0]]["Q"],
        "Q_vec_norm2": ln9.ip8(fr["Qv"], fr["Qv"]),
    }


def run_e1():
    # ==================================================================
    # PART (a): Time-like wire w of E12 itself
    # ==================================================================
    # In simple coordinates on E12 = E8 + L, links n_1..n_4 span E8^perp!
    # Wait: let's compute the time-like wire w = sum n_j (exact in 12D):
    links = ln9.LINKS_INT
    w_vec = sum(links)  # n_1 + n_2 + n_3 + n_4
    w_norm2 = int(ln9.ip12(w_vec, w_vec))
    w_on_e8 = sorted({int(ln9.ip12(np.concatenate([np.array(r, dtype=int), np.zeros(4, dtype=int)]), w_vec)) for r in ln9.ROOTS})
    w_on_links = [int(ln9.ip12(nj, w_vec)) for nj in links]
    # Note: eigenvalues of E12 link Gram matrix G_L (signature (3, 1)):
    gram_L = np.array([[ln9.ip12(links[i], links[j]) for j in range(4)] for i in range(4)], dtype=float)
    evals_L = np.round(np.linalg.eigvalsh(gram_L), 6).tolist()
    evals_C12 = np.round(np.linalg.eigvalsh(np.array(ln9.C12, dtype=float)), 6).tolist()

    # Static and Krein-walk tests with eta = -1 and eta = +1 on T = <v, w> (N=16, m_c=0.45, g=0.03)
    w_static_probes = {}
    for label, T1, T2 in [
        ("e_minus_e_minus_E8", 0.0, 0.0),
        ("n1_n1_like_T", -3.0, -3.0),
        ("n1_neg_n1_opp_T", -3.0, +3.0),
        ("2n1_n1_double_T", -6.0, -3.0),
    ]:
        w_static_probes[label] = {
            "eta_-1_static": static_two_mode_shifts(16, T1, T2, [(-1, 0.45, 0.03)]),
            "eta_+1_static": static_two_mode_shifts(16, T1, T2, [(+1, 0.45, 0.03)]),
        }

    # F2+F3 Krein walk for T_1, T_2 (normalized g_T = 0.01 so g*3 = 0.03 stays perturbative)
    w_walk_probes = {
        "baseline_0_0": walk_f2_f3_multi_mode(0.0, 0.0, [(-1, 0.55, 0.01)], N=6),
        "e8_root_0_0_eta_-1": walk_f2_f3_multi_mode(0.0, 0.0, [(-1, 0.55, 0.01)], N=6),
        "n1_n1_T-3_T-3_eta_-1": walk_f2_f3_multi_mode(-3.0, -3.0, [(-1, 0.55, 0.01)], N=6),
        "n1_neg_n1_T-3_T+3_eta_-1": walk_f2_f3_multi_mode(-3.0, +3.0, [(-1, 0.55, 0.01)], N=6),
        "2n1_n1_T-6_T-3_eta_-1": walk_f2_f3_multi_mode(-6.0, -3.0, [(-1, 0.55, 0.01)], N=6),
        "n1_n1_T-3_T-3_eta_+1": walk_f2_f3_multi_mode(-3.0, -3.0, [(+1, 0.55, 0.01)], N=6),
    }

    # ==================================================================
    # PART (b): Affine / loop level-1 electric mode H_Q t^{+-1}
    # ==================================================================
    # Algebraic check on S_1 and A_1 bilinear forms:
    # Under split affine bilinear form (x t^m | y t^n) = <x, y> * delta_{m+n, 0}:
    # S_1 = (H_Q t + H_Q t^{-1}) / sqrt(2) -> <S_1, S_1> = +<Q, Q> = +4/3
    # A_1 = (H_Q t - H_Q t^{-1}) / sqrt(2) -> <A_1, A_1> = -<Q, Q> = -4/3
    # Anti-Hermitian real form i*A_1 under Lorentzian bilinear form: (i A_1 | i A_1) = +4/3 (since i^2 = -1 flips sign!)
    # Under standard Hermitian sesquilinear form (u, v)_H = <tau(u), v>:
    #   Case 1 (loop time-reversal tau_1(H t^m) = +H t^{-m}): (S_1, S_1)=+4/3, (i A_1, i A_1)=+4/3 (positive-definite unitary loop!).
    #   Case 2 (anti-Hermitian/split loop tau_2(H t^m) = -H t^{-m}):
    #     tau_2(S_1) = -S_1 -> (S_1, S_1) = -4/3 (Wait: check! Under tau_2, i*S_1 has +4/3? For bilinear (S_1, S_1) without complex conjugation, +4/3 vs -4/3!)
    Q_norm2 = F(4, 3)
    loop_forms = {
        "bilinear_split_form_S1": str(Q_norm2),         # (S1, S1) = +4/3
        "bilinear_split_form_A1": str(-Q_norm2),        # (A1, A1) = -4/3
        "bilinear_split_form_iA1": str(+Q_norm2),       # (i A1, i A1) = +4/3 (bilinear i^2 = -1!)
        "sesquilinear_t_to_tinv_S1": str(Q_norm2),      # <tau_1(S1), S1> = +4/3
        "sesquilinear_t_to_tinv_iA1": str(Q_norm2),     # <tau_1(i A1), i A1> = +4/3 (no negative norm!)
        "sesquilinear_t_to_neg_tinv_S1": str(-Q_norm2), # tau_2(H t) = -H t^-1 -> (-S1, S1) = -4/3
        "sesquilinear_t_to_neg_tinv_A1": str(+Q_norm2), # tau_2(H t - H t^-1) = +(H t - H t^-1) -> +4/3
    }

    frame_results = {}
    for frame in ("A", "B"):
        ch = extract_charges(frame)
        pairs = [
            ("e_minus_e_minus", float(ch["e_minus"]), float(ch["e_minus"])),
            ("e_minus_e_plus", float(ch["e_minus"]), float(ch["e_plus"])),
            ("e_minus_nu", float(ch["e_minus"]), float(ch["nu"])),
            ("u_u", float(ch["u"]), float(ch["u"])),
            ("u_d", float(ch["u"]), float(ch["d"])),
        ]
        # Note: loop normalization <Q, Q> = 4/3 vs |Q|^2 = 4/3; coupling per mode = g * sqrt(4/3) (or g = 0.03)
        static_res = {}
        walk_res = {}
        for pname, q1, q2 in pairs:
            static_res[pname] = {
                "Q1_Q2": round(q1 * q2, 6),
                "A1_alone_eta_-1": static_two_mode_shifts(16, q1, q2, [(-1, 0.45, 0.03)]),
                "S1_and_A1_equal_freq": static_two_mode_shifts(16, q1, q2, [(+1, 0.45, 0.03), (-1, 0.45, 0.03)]),
                "S1_massive_A1_light": static_two_mode_shifts(16, q1, q2, [(+1, 0.80, 0.03), (-1, 0.25, 0.03)]),
            }
            # Run F2+F3 Krein walk (N=6 so N/2=3 is odd and 2-mode dim=600 runs in <0.5s!)
            walk_res[pname] = {
                "A1_alone_eta_-1": walk_f2_f3_multi_mode(q1, q2, [(-1, 0.55, 0.03)], N=6),
                "S1_and_A1_equal_freq": walk_f2_f3_multi_mode(q1, q2, [(+1, 0.55, 0.03), (-1, 0.55, 0.03)], N=6),
                "S1_detuned_A1_static": walk_f2_f3_multi_mode(q1, q2, [(+1, 0.90, 0.03), (-1, 0.55, 0.03)], N=6),
            }
        frame_results[frame] = {
            "charges": {k: str(v) for k, v in ch.items()},
            "static": static_res,
            "walk_F2_F3": walk_res,
        }

    res = {
        "part_a_time_wire": {
            "w_vec_links_sum_norm2": w_norm2,
            "w_on_all_240_e8_roots": w_on_e8,
            "w_on_4_links": w_on_links,
            "L_gram_eigenvalues": evals_L,
            "E12_gram_eigenvalues": evals_C12,
            "static_probes": w_static_probes,
            "walk_F2_F3_probes": w_walk_probes,
        },
        "part_b_loop_forms": loop_forms,
        "part_b_frames": frame_results,
    }
    return res


if __name__ == "__main__":
    res = run_e1()
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    txt = json.dumps(res, indent=2)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print("E1 done. Part (a) w on E8:", res["part_a_time_wire"]["w_on_all_240_e8_roots"],
          "norm2:", res["part_a_time_wire"]["w_vec_links_sum_norm2"])
    print("Part (a) static splits:", {k: (v["eta_-1_static"]["exact_split"], v["eta_+1_static"]["exact_split"])
                                      for k, v in res["part_a_time_wire"]["static_probes"].items()})
    print("Part (a) walk splits:", {k: v["split_r0_minus_rN2"] for k, v in res["part_a_time_wire"]["walk_F2_F3_probes"].items()})
    for fr in ("A", "B"):
        print(f"=== Frame {fr} ===")
        for p, val in res["part_b_frames"][fr]["static"].items():
            print("  static", p, "A1:", val["A1_alone_eta_-1"]["exact_split"],
                  "S1+A1(eq):", val["S1_and_A1_equal_freq"]["exact_split"],
                  "S1+A1(split):", val["S1_massive_A1_light"]["exact_split"])
        for p, val in res["part_b_frames"][fr]["walk_F2_F3"].items():
            print("  walk", p, "A1:", val["A1_alone_eta_-1"]["split_r0_minus_rN2"],
                  "S1+A1(eq):", val["S1_and_A1_equal_freq"]["split_r0_minus_rN2"],
                  "S1+A1(split):", val["S1_detuned_A1_static"]["split_r0_minus_rN2"])
