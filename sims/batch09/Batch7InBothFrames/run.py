"""C2 Batch7InBothFrames: Batch 7's 5 experiments + Batch 8 Krein + Tick IN, unified for Reading A & B."""
import json
import os
import sys
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9
import fock1d

HERE = os.path.dirname(os.path.abspath(__file__))
lh = ln9.lh
ROOTS = ln9.ROOTS
IDX = ln9.ROOT_INDEX
NR = ln9.NR
NEG = ln9.NEG_IDX


# ------------------------------------------------------------------
# Frame-parameterized particle & wire dictionary
# ------------------------------------------------------------------
def frame_setup(frame):
    """Return unified particle roots, Higgs backgrounds, W boson, tick matrix, and wires for A or B."""
    if frame == "A":
        A = ln9.RA
        L = A["labels"]
        # Pick e_L at ring pair {0, 1} (Q' = -1, kind='L')
        eL_idx = [i for i in range(NR) if L[i]["kind"] == "L" and L[i]["Q"] == -1 and L[i]["tl"][1] == (0, 1)][0]
        nuL_idx = [i for i in range(NR) if L[i]["kind"] == "L" and L[i]["Q"] == 0 and L[i]["tl"][1] == (0, 1)][0]
        # Partner ebar at object 2 (not in {0, 1}): bracket with H- at complement {3, 4}
        eR_idx = [i for i in range(NR) if L[i]["kind"] == "ebar" and L[i]["tl"][1] == 2][0]
        diff = tuple(ROOTS[eR_idx][k] - ROOTS[eL_idx][k] for k in range(8))
        h_e_idx = IDX[diff]
        assert h_e_idx in A["higgs_minus"]
        assert abs(lh.bracket_N(ROOTS[h_e_idx], ROOTS[eL_idx])) == 1
        # Muon-like second electron: e_L at pair {1, 2}, ebar at object 0
        muL_idx = [i for i in range(NR) if L[i]["kind"] == "L" and L[i]["Q"] == -1 and L[i]["tl"][1] == (1, 2)][0]
        muR_idx = [i for i in range(NR) if L[i]["kind"] == "ebar" and L[i]["tl"][1] == 0][0]
        # W boson connecting nuL_idx -> eL_idx (Q' = -1, colour = '1', wk = '3')
        w_diff = tuple(ROOTS[eL_idx][k] - ROOTS[nuL_idx][k] for k in range(8))
        W_boson_idx = IDX[w_diff]
        assert L[W_boson_idx]["kind"] == "W"
        assert abs(lh.bracket_N(ROOTS[W_boson_idx], ROOTS[nuL_idx])) == 1
        # Orthonormal Cartan wire decomposition of Q, Z, col, turning
        Qv, Zv = A["Qv"], A["Zv"]
        col_ws = list(A["col_wires"])
        turn_ws = list(A["c_turn"])
        tick_mats = {"W": A["W"]}
        Q_list = [float(L[i]["Q"]) for i in range(NR)]
        is_e_like = [L[i]["kind"] == "L" and L[i]["Q"] == -1 for i in range(NR)]
        is_nu_like = [L[i]["kind"] == "L" and L[i]["Q"] == 0 for i in range(NR)]
        higgs_set = A["higgs_minus"]
        return dict(
            frame="A",
            eL=eL_idx, eR=eR_idx, nuL=nuL_idx, h_e=h_e_idx,
            muL=muL_idx, muR=muR_idx, W_boson=W_boson_idx,
            Qv=Qv, Zv=Zv, col_wires=col_ws, rest_wires=turn_ws,
            tick_mats=tick_mats, primary_tick="W",
            Q_list=Q_list, is_e_like=is_e_like, is_nu_like=is_nu_like,
            higgs_set=higgs_set,
        )
    elif frame == "B":
        B = ln9.RB
        L = B["labels"]
        eL_idx = IDX[lh.copy_member("e", 1)]
        eR_idx = IDX[lh.copy_member("e^c", 2, neg=True)]
        nuL_idx = IDX[lh.copy_member("nu", 1)]
        diff = tuple(ROOTS[eR_idx][k] - ROOTS[eL_idx][k] for k in range(8))
        h_e_idx = IDX[diff]
        assert h_e_idx in B["higgs_minus"]
        assert abs(lh.bracket_N(ROOTS[h_e_idx], ROOTS[eL_idx])) == 1
        muL_idx = IDX[lh.copy_member("e", 2)]
        muR_idx = IDX[lh.copy_member("e^c", 1, neg=True)]
        w_diff = tuple(ROOTS[eL_idx][k] - ROOTS[nuL_idx][k] for k in range(8))
        W_boson_idx = IDX[w_diff]
        assert L[W_boson_idx]["cls"] == "W_boson"
        assert abs(lh.bracket_N(ROOTS[W_boson_idx], ROOTS[nuL_idx])) == 1
        Qv, Zv = B["Qv"], B["Zv"]
        col_ws = list(B["col_wires"])
        room_ws = [tuple(F(x) for x in v) for v in lh.ROOM_BASIS]
        tick_mats = {"H0": B["H0"], "W": B["W"]}
        Q_list = [float(L[i]["Q"]) for i in range(NR)]
        is_e_like = [L[i]["name"] == "e" for i in range(NR)]
        is_nu_like = [L[i]["name"] == "nu" for i in range(NR)]
        higgs_set = B["higgs_minus"]
        return dict(
            frame="B",
            eL=eL_idx, eR=eR_idx, nuL=nuL_idx, h_e=h_e_idx,
            muL=muL_idx, muR=muR_idx, W_boson=W_boson_idx,
            Qv=Qv, Zv=Zv, col_wires=col_ws, rest_wires=room_ws,
            tick_mats=tick_mats, primary_tick="H0",
            Q_list=Q_list, is_e_like=is_e_like, is_nu_like=is_nu_like,
            higgs_set=higgs_set,
        )
    raise ValueError(frame)


def wire_shares(setup):
    """Exact rational wire decomposition of <e_L, e_L> = 2 across (photon, Z, colour, rest)."""
    r = ROOTS[setup["eL"]]
    def proj_sq(vecs):
        # Gram-Schmidt exact over Fraction
        orth = []
        for v in vecs:
            w = list(v)
            for q in orth:
                c = ln9.ip8(w, q) / ln9.ip8(q, q)
                w = [w[i] - c * q[i] for i in range(8)]
            if ln9.ip8(w, w) != 0:
                orth.append(tuple(w))
        tot = F(0)
        for q in orth:
            p = ln9.ip8(r, q)
            tot += p * p / ln9.ip8(q, q)
        return tot / F(2)
    return {
        "photon": str(proj_sq([setup["Qv"]])),
        "Z": str(proj_sq([setup["Zv"]])),
        "colour": str(proj_sq(setup["col_wires"])),
        "turning_or_room": str(proj_sq(setup["rest_wires"])),
    }


# ------------------------------------------------------------------
# Krein walk helper (for Experiment 5, unified for A and B)
# ------------------------------------------------------------------
def run_krein_test(N=10, m_f=1.25, m_c=0.55, g=0.03):
    """Krein eta=-1 constraint coupled to electric charge Q (same Q in A and B)."""
    from math import isclose
    # Build Krein walk using the same implementation as Batch 8 E1
    sys.path.insert(0, "<local-path>")
    # Inline standalone copy so we never import scripts with top-level execution
    def krein_split(q1, q2):
        dim2 = N * 4
        dim3 = N * N * 8
        dim = dim2 + dim3
        eta = np.diag([1.0] * dim2 + [-1.0] * dim3)
        def m2x2(m):
            return np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex)
        M12 = np.kron(m2x2(m_f), m2x2(m_f))
        M123 = np.kron(M12, m2x2(m_c))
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
        off = dim2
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
        for r2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    c2 = r2 * 4 + w1 * 2 + w2
                    for wc in range(2):
                        r3_1 = off + (r2 * N + 0) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2, r3_1] += q1 * s2
                        V[r3_1, c2] += -q1 * s2
                        r3_2 = off + (r2 * N + r2) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2, r3_2] += q2 * s2
                        V[r3_2, c2] += -q2 * s2
        Us = sl.expm(-1j * g * V) @ Uw
        evals0, _ = np.linalg.eig(Uw)
        evals, evecs = np.linalg.eig(Us)
        unit_err = float(np.max(np.abs(np.abs(evals) - 1.0)))
        # Compare |r=0>-peaked vs |r=N/2>-peaked eigenmode near low-momentum positive-energy band
        f2w = np.sum(np.abs(evecs[:dim2, :]) ** 2, axis=0)
        ang = np.angle(evals)
        ang0 = np.angle(evals0)
        # Positive-energy at q=0..N-1: cos(omega) = cos(m_f) cos(q) -> omega(q=0)=m_f, pair=2*m_f -> angle = -2*m_f
        # For m_f = 1.25, 2*m_f = 2.50, wrapped into (-pi, pi]
        # Track the r=0 vs r=N/2 weight in low-momentum modes with |angle - (-2*m_f mod 2pi)| smallest
        # Actually use the exact metric from Batch 8: compare <H_eff>_r=0 vs <H_eff>_r=N/2 on even/odd standing waves!
        # Let psi_even (r=0) and psi_odd (r=N/2) be rest spinors:
        s_plus = np.array([1.0, 1.0]) / np.sqrt(2.0)
        spinor2 = np.kron(s_plus, s_plus)
        # Momentum q = 2*pi/N standing waves: cos(q*r) vs sin(q*r) at |q|=2*pi/N
        q = 2 * np.pi / N
        om_free = 2 * np.arccos(np.cos(m_f) * np.cos(q))
        # Exact shift of modes with f2w > 0.7 and phase near -om_free:
        target = ((-2 * m_f + np.pi) % (2 * np.pi)) - np.pi
        diff = (ang - target + np.pi) % (2 * np.pi) - np.pi
        cand = [i for i in range(dim) if f2w[i] > 0.7 and abs(diff[i]) < 0.35]
        r_vals = []
        for idx in cand:
            v = evecs[:dim2, idx]
            v = v / np.linalg.norm(v)
            prob_r = np.sum(np.abs(v.reshape(N, 4)) ** 2, axis=1)
            E_val = -(target + diff[idx])
            r_vals.append((float(E_val - 2 * m_f), float(prob_r[0]), float(prob_r[N // 2])))
        r0_dE = max(r_vals, key=lambda x: x[1])[0]
        rmid_dE = max(r_vals, key=lambda x: x[2])[0]
        mean_dE = float(np.mean([x[0] for x in r_vals]))
        return {
            "max_unit_err": unit_err,
            "mean_dE": round(mean_dE, 6),
            "split_r0_minus_rN2": round(float(r0_dE - rmid_dE), 6),
        }

    base = krein_split(0.0, 0.0)
    res_k = {
        "baseline_mean_dE": base["mean_dE"],
        "e_minus_e_minus": krein_split(-1.0, -1.0),
        "e_minus_e_plus": krein_split(-1.0, +1.0),
        "e_minus_nu": krein_split(-1.0, 0.0),
    }
    for k in ("e_minus_e_minus", "e_minus_e_plus", "e_minus_nu"):
        res_k[k]["shift_mean"] = round(res_k[k]["mean_dE"] - base["mean_dE"], 6)
    return res_k


# ------------------------------------------------------------------
# Full 240-root x 2-chirality x N-site walk with E8 mass + Tick
# ------------------------------------------------------------------
def build_e8_mass_matrix(higgs_indices, m_val):
    """Build Hermitian 240 x 240 mass matrix M_E8 = m_val * sum_h (E_h + E_{-h}) on roots."""
    M = np.zeros((NR, NR), dtype=complex)
    amp = m_val / np.sqrt(len(higgs_indices)) if len(higgs_indices) > 1 else m_val
    for h in higgs_indices:
        rh = ROOTS[h]
        rnh = ROOTS[NEG[h]]
        for rt in (rh, rnh):
            for j, rj in enumerate(ROOTS):
                s = lh.e8.add(rt, rj)
                if s in lh.ROOT_SET:
                    M[IDX[s], j] += amp * lh.bracket_N(rt, rj)
    # Wait: M on 240 roots is symmetric/Hermitian? Let's make it strictly Hermitian (M + M^dag)/2 or check!
    # Because bracket_N(a, b) = -bracket_N(-a, a+b) in Chevalley basis, [E_h - E_{-h}] vs [E_h + E_{-h}]:
    # Check: E_h^dag = +E_{-h} or -E_{-h}: in lh.bracket_N, let's ensure Hermitian mass matrix H_m!
    # Wait: for a single pair (h, -h) on (eL, eR), M[eR, eL] = +1, M[eL, eR] = N(-h, eR): let's check sign!
    return M


def run_tick_walk_test(setup, tick_name, K, N=16, m_val=0.25, T_steps=30, use_all_higgs=False):
    """Evolve 1D walk on C^240 (x) C^2 (x) C^N with E8 mass hinge and tick applied every K steps."""
    L_tick = setup["tick_mats"][tick_name]
    LP = [IDX[tuple(int(x) for x in (L_tick @ np.array(ROOTS[i])))] for i in range(NR)]
    T_perm = np.zeros((NR, NR), dtype=complex)
    for i in range(NR):
        T_perm[LP[i], i] = 1.0

    # Build Hermitian E8 mass operator on 240 roots
    h_list = setup["higgs_set"] if use_all_higgs else [setup["h_e"]]
    # Compute H_e8 = sum_h (ad(E_h) + ad(E_h)^dag) so it's strictly Hermitian and gives N(h, eL) on (eL <-> eR)
    H_plus = np.zeros((NR, NR), dtype=complex)
    scale = m_val / np.sqrt(len(h_list))
    for h in h_list:
        rh = ROOTS[h]
        for j, rj in enumerate(ROOTS):
            s = lh.e8.add(rh, rj)
            if s in lh.ROOT_SET:
                H_plus[IDX[s], j] += scale * lh.bracket_N(rh, rj)
    H_e8 = H_plus + H_plus.conj().T  # strictly Hermitian!
    # Verify on single root h_e: |H_e8[eR, eL]| == m_val and isolated 2x2 block if use_all_higgs=False
    U_mass_e8 = sl.expm(-1j * np.kron(H_e8, np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)))  # (240*2, 240*2)
    # Wait: U_mass_e8 is exp(-i H_e8 (x) sigma_x), acting on (root, chirality)!
    #Wait: check size: 480 x 480! Totally instant!

    # Build orbit of eL under L_tick
    orb = [setup["eL"]]
    while LP[orb[-1]] != setup["eL"]:
        orb.append(LP[orb[-1]])
    n_orb = len(orb)

    # Mass-shell check in k-space at q = 0.4 for K = 1 (one tick per walk step):
    q0 = 0.4
    S_q = np.diag([np.exp(-1j * q0), np.exp(1j * q0)])  # shift on chirality
    U_walk_q = U_mass_e8 @ np.kron(np.eye(NR, dtype=complex), S_q)
    U_combined_q = np.kron(T_perm, np.eye(2, dtype=complex)) @ U_walk_q
    # Check if U_combined_q has any eigenstate matching cos(omega) = cos(m_val) cos(q0) (or shifted by 2*pi*m/n_orb)
    om_expected = np.arccos(np.cos(m_val) * np.cos(q0))
    ev_comb, vec_comb = np.linalg.eig(U_combined_q)
    ang_comb = np.angle(ev_comb)
    # Also check how close ANY eigenphase of U_combined_q is to +-om_expected + 2*pi*m/n_orb (on states with >=10% weight on orb)
    orb_wt = np.sum(np.abs(vec_comb[[2 * i + w for i in orb for w in range(2)], :]) ** 2, axis=0)
    orb_eigs = [ang_comb[k] for k in range(len(ang_comb)) if orb_wt[k] > 0.1]
    # Compare with free mass shell (m=0 shift) and tick-shifted mass shell (2*pi*m/n_orb)
    min_free_shell_err = float(min(
        min(abs(((a - sgn * om_expected + np.pi) % (2 * np.pi)) - np.pi) for sgn in (+1, -1))
        for a in orb_eigs
    )) if orb_eigs else None
    min_shifted_shell_err = float(min(
        min(abs(((a - sgn * om_expected - 2 * np.pi * m / n_orb + np.pi) % (2 * np.pi)) - np.pi)
            for sgn in (+1, -1) for m in range(n_orb))
        for a in orb_eigs
    )) if orb_eigs else None

    # Now evolve real-space 1D packets for (a) pure eL and (b) tick eigenstate m=0 and m=1
    q_grid = 2 * np.pi * np.fft.fftfreq(N, 1.0)
    # Build U_walk_k for every q in q_grid (480 x 480)
    U_k_list = [U_mass_e8 @ np.kron(np.eye(NR, dtype=complex), np.diag([np.exp(-1j * q), np.exp(1j * q)])) for q in q_grid]
    T_full = np.kron(T_perm, np.eye(2, dtype=complex))

    # Build initial 1D Dirac spinor packet in k-space (shape (2, N))
    pkt_2xN = fock1d.make_1d_packet(N, N // 4, q0, sigma=2.5, m=m_val, energy_sign=+1)
    pkt_k = np.fft.fft(pkt_2xN, axis=1) / N  # shape (2, N)

    Q_arr = np.array(setup["Q_list"], dtype=float)
    e_mask = np.array(setup["is_e_like"], dtype=float)
    nu_mask = np.array(setup["is_nu_like"], dtype=float)

    def evolve_state(root_weights, n_steps):
        # State in k-space: shape (N, 480) -> at each k, vector = kron(root_weights, pkt_k[:, k])
        psi_k = np.zeros((N, 2 * NR), dtype=complex)
        for j in range(N):
            psi_k[j, :] = np.kron(root_weights, pkt_k[:, j])
        psi_k /= np.linalg.norm(psi_k)

        traj = []
        for t in range(n_steps + 1):
            # Measure root distribution summed over k and chirality
            probs = np.sum(np.abs(psi_k.reshape(N, NR, 2)) ** 2, axis=(0, 2))
            q_exp = float(np.sum(probs * Q_arr))
            q_var = float(np.sum(probs * (Q_arr ** 2)) - q_exp ** 2)
            p_e = float(np.sum(probs * e_mask))
            p_nu = float(np.sum(probs * nu_mask))
            p_other = float(1.0 - p_e - p_nu)
            if t in (0, 1, 2, 5, 10, 15, 30):
                traj.append({
                    "t": t, "Q_exp": round(q_exp, 6), "Q_var": round(q_var, 6),
                    "P_e": round(p_e, 6), "P_nu": round(p_nu, 6), "P_other": round(p_other, 6),
                })
            if t == n_steps:
                break
            for j in range(N):
                psi_k[j, :] = U_k_list[j] @ psi_k[j, :]
                if (t + 1) % K == 0:
                    psi_k[j, :] = T_full @ psi_k[j, :]
        return traj

    w_pure = np.zeros(NR, dtype=complex); w_pure[setup["eL"]] = 1.0
    w_eig0 = np.zeros(NR, dtype=complex)
    w_eig1 = np.zeros(NR, dtype=complex)
    for t, r_idx in enumerate(orb):
        w_eig0[r_idx] = 1.0 / np.sqrt(n_orb)
        w_eig1[r_idx] = np.exp(-2j * np.pi * 1 * t / n_orb) / np.sqrt(n_orb)

    return {
        "tick": tick_name,
        "K": K,
        "use_all_higgs": use_all_higgs,
        "orbit_len": n_orb,
        "min_free_shell_err": round(min_free_shell_err, 6) if min_free_shell_err is not None else None,
        "min_shifted_shell_err": round(min_shifted_shell_err, 6) if min_shifted_shell_err is not None else None,
        "pure_eL": evolve_state(w_pure, T_steps),
        "eigenstate_m0": evolve_state(w_eig0, T_steps),
        "eigenstate_m1": evolve_state(w_eig1, T_steps),
    }


def run_frame(frame):
    S = frame_setup(frame)
    out = {"frame": frame}

    # 1. One electron moving (248-dim walk without tick, 1 single Higgs root)
    H_e = np.zeros((NR, NR), dtype=complex)
    rh = ROOTS[S["h_e"]]
    for j, rj in enumerate(ROOTS):
        s = lh.e8.add(rh, rj)
        if s in lh.ROOT_SET:
            H_e[IDX[s], j] += 0.25 * lh.bracket_N(rh, rj)
    H_e = H_e + H_e.conj().T
    # Check that (eL, eR) is an exact 2x2 invariant subspace of H_e
    sub = [S["eL"], S["eR"]]
    other = [i for i in range(NR) if i not in sub]
    leak = float(np.max(np.abs(H_e[np.ix_(other, sub)])))
    # Check cos(omega) = cos(m)*cos(q) on the 2-state subspace
    U_2 = sl.expm(-1j * np.kron(H_e[np.ix_(sub, sub)], np.array([[0.0, 1.0], [1.0, 0.0]]))) @ np.kron(np.eye(2), np.diag([np.exp(-1j * 0.4), np.exp(1j * 0.4)]))
    ev2 = np.angle(np.linalg.eigvals(U_2))
    om_th = np.arccos(np.cos(0.25) * np.cos(0.4))
    shell_err = float(min(abs(abs(a) - om_th) for a in ev2))
    out["1_electron_moving"] = {
        "higgs_leakage_to_238_others": leak,
        "mass_shell_err_at_q0.4_m0.25": shell_err,
        "wire_shares": wire_shares(S),
    }

    # 2. Electron + positron -> 2 photons (F_1 + F_2 + F_3, N=32, P=0)
    # Photon wire fraction is 3/8 (exact in both A and B); coupling g_ph = sqrt(3/8) * sqrt(2) = sqrt(3)/2
    w_q_share = float(F(out["1_electron_moving"]["wire_shares"]["photon"]))
    g_ph = np.sqrt(2.0 * w_q_share)  # |<e_L, Q>| / |Q| = sqrt(3)/2
    W_e = np.zeros((4, 2), dtype=complex)
    W_p = np.zeros((4, 2), dtype=complex)
    for w in range(2):
        for wg in range(2):
            W_e[w * 2 + wg, w] = -g_ph / np.sqrt(2.0)
            W_p[w * 2 + wg, w] = +g_ph / np.sqrt(2.0)
    W_merge = np.zeros((2, 4), dtype=complex)
    for wg in range(2):
        W_merge[wg, 0 * 2 + 1] = g_ph / np.sqrt(2.0)
        W_merge[wg, 1 * 2 + 0] = g_ph / np.sqrt(2.0)
    W_ann1 = W_merge.T.conj()

    N2 = 32
    sim_1g = fock1d.BracketF123FixedP(
        N=N2, P=0.0, species_masses={"e-": 0.25, "e+": 0.25, "gamma": 0.0},
        f1_species=["gamma"], f2_channels=[("e-", "e+")], f3_channels=[],
        vertices=[("1to2", 0, 0, W_ann1)], g=0.08,
    )
    sim_2g = fock1d.BracketF123FixedP(
        N=N2, P=0.0, species_masses={"e-": 0.25, "e+": 0.25, "gamma": 0.0},
        f1_species=["gamma"], f2_channels=[("e-", "e+"), ("gamma", "gamma")], f3_channels=[("e-", "e+", "gamma")],
        vertices=[
            ("1to2", 0, 0, W_ann1),
            ("2to3_leg1", 0, 0, W_e),
            ("2to3_leg2", 0, 0, W_p),
            ("2to3_merge12_to_leg1", 0, 1, W_merge),
        ],
        g=0.08,
    )
    p1_g = fock1d.make_1d_packet(N2, 10, 0.6, sigma=2.5, m=0.25, energy_sign=+1)
    p2_g = fock1d.make_1d_packet(N2, 22, -0.6, sigma=2.5, m=0.25, energy_sign=+1)
    phi0_2g = np.zeros((N2, 4), dtype=complex)
    for x1 in range(N2):
        for x2 in range(N2):
            r2 = (x2 - x1) % N2
            for w1 in range(2):
                for w2 in range(2):
                    phi0_2g[r2, w1 * 2 + w2] += p1_g[w1, x1] * p2_g[w2, x2]
    phi0_2g /= np.linalg.norm(phi0_2g)
    st1 = np.zeros(sim_1g.dim, dtype=complex); st1[sim_1g.off2:] = phi0_2g.reshape(-1)
    st2 = np.zeros(sim_2g.dim, dtype=complex); st2[sim_2g.off2:sim_2g.off2 + N2 * 4] = phi0_2g.reshape(-1)
    peak_1g = 0.0
    for _ in range(16):
        st1 = sim_1g.step(st1)
        st2 = sim_2g.step(st2)
        peak_1g = max(peak_1g, float(np.sum(np.abs(st1[:sim_1g.off2]) ** 2)))
    final_1g = float(np.sum(np.abs(st1[:sim_1g.off2]) ** 2))
    gg_vec = st2[sim_2g.off2 + N2 * 4:sim_2g.off2 + 2 * N2 * 4].reshape(N2, 4)
    p_2g = float(np.sum(np.abs(gg_vec) ** 2))
    r_gg_probs = np.sum(np.abs(gg_vec) ** 2, axis=1)
    r_gg_probs_dist = [float(r_gg_probs[r]) + (float(r_gg_probs[N2 - r]) if r not in (0, N2 // 2) else 0.0) for r in range(N2 // 2 + 1)]
    r_peak_2g = int(np.argmax(r_gg_probs_dist))
    out["2_two_photons"] = {
        "g_ph": round(g_ph, 6),
        "peak_1gamma": round(peak_1g, 7),
        "final_1gamma": round(final_1g, 7),
        "P_2gamma_at_t16": round(p_2g, 7),
        "peak_2gamma_separation_r": r_peak_2g,
    }

    # 3. Muon threshold (e- e+ -> mu- mu+ via photon wire in F_1 + F_2)
    N3 = 48
    def run_threshold(q_rel):
        W_mu = np.zeros((4, 2), dtype=complex)
        for wg in range(2):
            W_mu[0 * 2 + 1, wg] = g_ph / np.sqrt(2.0)
            W_mu[1 * 2 + 0, wg] = g_ph / np.sqrt(2.0)
        sim_mu = fock1d.BracketF123FixedP(
            N=N3, P=0.0,
            species_masses={"e-": 0.15, "e+": 0.15, "mu-": 0.45, "mu+": 0.45, "gamma": 0.0},
            f1_species=["gamma"],
            f2_channels=[("e-", "e+"), ("mu-", "mu+")],
            f3_channels=[],
            vertices=[("1to2", 0, 0, W_mu), ("1to2", 0, 1, W_mu)],
            g=0.10,
        )
        p1 = fock1d.make_1d_packet(N3, 17, q_rel, sigma=4.5, m=0.15, energy_sign=+1)
        p2 = fock1d.make_1d_packet(N3, 31, -q_rel, sigma=4.5, m=0.15, energy_sign=+1)
        psi = np.zeros(sim_mu.dim, dtype=complex)
        for x1 in range(N3):
            for x2 in range(N3):
                r2 = (x2 - x1) % N3
                for w1 in range(2):
                    for w2 in range(2):
                        psi[sim_mu.idx2(0, r2, w1, w2)] += p1[w1, x1] * p2[w2, x2]
        psi /= np.linalg.norm(psi)
        _, om_e = fock1d.dirac_spinor_1d(q_rel, 0.15, +1)
        v_rel = 2.0 * np.cos(0.15) * np.sin(q_rel) / np.sin(om_e)
        T_tot = int(round(28.0 / v_rel))
        for _ in range(T_tot):
            psi = sim_mu.step(psi)
        s_mu = sim_mu.off2 + N3 * 4
        mu_vec = psi[s_mu:s_mu + N3 * 4].reshape(N3, 4)
        abs_r = np.minimum(np.arange(N3), N3 - np.arange(N3))
        p_mu_sep = float(np.sum(np.abs(mu_vec[abs_r >= 6]) ** 2))
        return p_mu_sep, 2 * om_e

    p_below, E_below = run_threshold(0.35)
    p_above, E_above = run_threshold(0.65)
    out["3_muon_threshold"] = {
        "E_cm_below": round(E_below, 4), "P_mu_below": round(p_below, 8),
        "E_cm_above": round(E_above, 4), "P_mu_above": round(p_above, 8),
        "above_over_below_ratio": round(p_above / max(p_below, 1e-15), 2),
    }

    # 4. Weak exchange e_L nu_L -> nu_L e_L via W boson
    Nw = 20
    N_w_amp = float(abs(lh.bracket_N(ROOTS[S["W_boson"]], ROOTS[S["nuL"]])))
    W_weak_sym = N_w_amp * np.array([[1, 0], [0, 0], [1, 0], [0, 0]], dtype=complex)
    sim_wk = fock1d.BracketF123FixedP(
        N=Nw, P=0.0,
        species_masses={"e": 0.25, "nu": 0.25, "W": 0.0},
        f1_species=[],
        f2_channels=[("e", "nu"), ("nu", "e")],
        f3_channels=[("nu", "nu", "W")],
        vertices=[
            ("2to3_leg1", 0, 0, W_weak_sym),
            ("2to3_leg2", 1, 0, W_weak_sym),
        ],
        g=0.04,
    )
    pe = fock1d.make_1d_packet(Nw, Nw // 4, 0.5, sigma=2.0, m=0.25, energy_sign=+1)
    pnu = fock1d.make_1d_packet(Nw, 3 * Nw // 4, -0.5, sigma=2.0, m=0.25, energy_sign=+1)
    psi_w = np.zeros(sim_wk.dim, dtype=complex)
    for x1 in range(Nw):
        for x2 in range(Nw):
            r2 = (x2 - x1) % Nw
            for w1 in range(2):
                for w2 in range(2):
                    psi_w[sim_wk.idx2(0, r2, w1, w2)] += pe[w1, x1] * pnu[w2, x2]
    psi_w /= np.linalg.norm(psi_w)
    U_wk = sl.expm(-1j * sim_wk.g * sim_wk.H_v.toarray()) @ sim_wk.U_walk.toarray()
    p_flip = 0.0
    for _ in range(16):
        psi_w = U_wk @ psi_w
        s_nu_e = sim_wk.off2 + Nw * 4 * 1
        p_flip = max(p_flip, float(np.sum(np.abs(psi_w[s_nu_e:s_nu_e + Nw * 4]) ** 2)))
    out["4_weak_exchange"] = {"W_bracket_amp": int(N_w_amp), "max_P_nu_e_flip": round(p_flip, 8)}

    # 5. Batch 8 Krein repulsion (Q = -1, +1, 0 identical in A and B)
    out["5_krein_repulsion"] = run_krein_test()

    # 6. Putting the tick IN (K = 1, 5, 10, 30)
    tick_runs = []
    for tname in S["tick_mats"]:
        for all_h in (False, True):
            for K in (1, 5, 10, 30):
                if all_h and K not in (1, 10):
                    continue
                tick_runs.append(run_tick_walk_test(S, tname, K=K, use_all_higgs=all_h))
    out["6_tick_in_walk"] = tick_runs
    return out


if __name__ == "__main__":
    res = {"A": run_frame("A"), "B": run_frame("B")}
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2, default=str)
    txt = json.dumps(res, indent=2, default=str)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print("C2 Batch7InBothFrames completed. Summary:")
    for fr in ("A", "B"):
        d = res[fr]
        print(f"Frame {fr}: 1_elec={d['1_electron_moving']}, 3_muon={d['3_muon_threshold']}, 4_weak={d['4_weak_exchange']}, 5_krein={d['5_krein_repulsion']}")
        for tr in d["6_tick_in_walk"]:
            p10 = [x for x in tr["pure_eL"] if x["t"] in (0, 1, 10, 30)]
            e0 = tr["eigenstate_m0"][0]
            print(f"  tick={tr['tick']} K={tr['K']} allH={tr['use_all_higgs']} orb={tr['orbit_len']} free_err={tr['min_free_shell_err']} shift_err={tr['min_shifted_shell_err']} | pure_t0,1,10,30={p10} | eig0={e0}")
