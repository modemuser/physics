#!/usr/bin/env python3
"""
W4 TheHandfulOfOperations:
Enumerate all trace-1 preserving operations on 1 chi (C^2) and a pair of chis (C^4 / 8-wire space),
and express S_8, Weyl hop rotations qx*qy*qz, mass swap X_16, E8 bracket mass, and FIFO lag D
as exact words in {single-wire turns, 2-wire sum/diff H_2, 2-wire exchange SWAP},
verifying every matrix word reconstruction to < 1e-14.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def paulis():
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    S = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    return I2, X, Y, Z, H2, S


def wire_turn(n, wire, phase):
    """Single-wire phase turn exp(i * phase) on basis wire `wire` of C^n."""
    M = np.eye(n, dtype=np.complex128)
    M[wire, wire] = np.exp(1j * phase)
    return M


def two_wire_hadamard(n, i, j):
    """Involutive event of two (sum and difference H_2) on wires i, j of C^n (E^2 = I)."""
    M = np.eye(n, dtype=np.complex128)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    M[i, i] = inv_sqrt2
    M[i, j] = inv_sqrt2
    M[j, i] = inv_sqrt2
    M[j, j] = -inv_sqrt2
    return M


def two_wire_exchange(n, i, j):
    """Swap of wires i and j in C^n; equals H_ij * diag(1,-1)_ij * H_ij * wire-phase? Let's verify."""
    M = np.eye(n, dtype=np.complex128)
    M[i, i] = 0.0
    M[j, j] = 0.0
    M[i, j] = 1.0
    M[j, i] = 1.0
    return M


def check_one_and_pair_tables():
    I2, X, Y, Z, H2, S = paulis()
    # 1. Single chi (C^2): verify SU(2) conjugation keeps Tr(rho) = 1 & det/Hermitian
    rng = np.random.default_rng(21)
    th, ph, ps = 0.7, 1.3, -0.4
    from scipy.linalg import expm
    U1 = expm(-1j * (th * X + ph * Y + ps * Z) / 2.0)
    rho1 = np.array([[0.6, 0.2 - 0.1j], [0.2 + 0.1j, 0.4]], dtype=np.complex128)
    rho1_p = U1 @ rho1 @ U1.conj().T
    tr1_err = abs(np.trace(rho1_p) - 1.0)
    # 1-wire involutions: E^2 = I, Tr(E) = 0 -> n . sigma; E = H_2^2 = I
    h2_sq_err = float(np.linalg.norm(H2 @ H2 - I2))

    # 2. Pair of chis (C^4): exchange P_swap = (I + XX + YY + ZZ)/2
    P_swap = 0.5 * (np.kron(I2, I2) + np.kron(X, X) + np.kron(Y, Y) + np.kron(Z, Z))
    # Verify P_swap in terms of two-wire event H_{1,2} and wire turn T_2(pi):
    # On {|00>, |01>, |10>, |11>}, H_{1,2} diag(1, 1, -1, 1) H_{1,2} swaps |01> and |10> EXACTLY!
    P_swap_word = two_wire_hadamard(4, 1, 2) @ wire_turn(4, 2, math.pi) @ two_wire_hadamard(4, 1, 2)
    swap_word_err = float(np.linalg.norm(P_swap - P_swap_word))

    # Event of two on pair of 2-state systems (C^2 x C^2):
    # (a) Local Hadamard H2 x I, I x H2, Bell event H2 x H2; all satisfy E^2 = I_4
    E_bell = np.kron(H2, H2)
    bell_sq_err = float(np.linalg.norm(E_bell @ E_bell - np.eye(4)))
    # (b) Pair-sum/diff on two wires (|01>, |10>): two_wire_hadamard(4, 1, 2)^2 = I_4
    e12 = two_wire_hadamard(4, 1, 2)
    e12_sq_err = float(np.linalg.norm(e12 @ e12 - np.eye(4)))

    return {
        "single_chi_SU2_trace_err": float(tr1_err),
        "H2_involution_err": h2_sq_err,
        "pair_swap_word_err": swap_word_err,
        "bell_H2xH2_involution_err": bell_sq_err,
        "two_wire_event_involution_err": e12_sq_err,
    }


def decompose_steps():
    I2, X, Y, Z, H2, S = paulis()
    records = []

    # ------------------------------------------------------------------
    # Step 1: Grover coin S_8 = (1/4) J_8 - I_8 on 8 links (C^8)
    # ------------------------------------------------------------------
    S8_target = np.ones((8, 8), dtype=np.complex128) / 4.0 - np.eye(8, dtype=np.complex128)
    # Word 1a: Exact pairwise 2-wire tree (7 H_2 pairs -> wire-0 pi flip + global -I -> inverse tree)
    layer1 = [(0, 1), (2, 3), (4, 5), (6, 7)]
    layer2 = [(0, 2), (4, 6)]
    layer3 = [(0, 4)]
    tree_ops = layer1 + layer2 + layer3
    U_tree = np.eye(8, dtype=np.complex128)
    for (i, j) in tree_ops:
        U_tree = two_wire_hadamard(8, i, j) @ U_tree
    # Global (-1) * wire_0(pi) flips sign of wires 1..7, keeps wire 0 at +1!
    # Or explicitly as 7 single-wire pi-turns on wires 1..7 (or -1 * T_0(pi))
    flip_core = -wire_turn(8, 0, math.pi)
    S8_word = U_tree.conj().T @ flip_core @ U_tree
    err_s8_tree = float(np.linalg.norm(S8_target - S8_word))

    # Word 1b: 3-qubit Walsh-Hadamard H^{\otimes 3} (-I * |000> flip) H^{\otimes 3}
    H8 = np.kron(H2, np.kron(H2, H2))  # 12 pairwise H_2 events (3 parallel layers of 4 H_2s)
    S8_walsh = H8 @ (-wire_turn(8, 0, math.pi)) @ H8
    err_s8_walsh = float(np.linalg.norm(S8_target - S8_walsh))
    records.append({
        "step": "Grover coin S_8 = (1/4)J_8 - I_8",
        "word": "T_tree^dag . (-T_0(pi)) . T_tree, tree = E_04(E_02 E_46)(E_01 E_23 E_45 E_67) [or H^{x3}(-T_0(pi))H^{x3}]",
        "primitive_count_pairwise": 7 + 1 + 7,
        "parallel_depth_layers": 3 + 1 + 3,
        "matrix_err": err_s8_tree,
        "walsh_err": err_s8_walsh,
    })

    # ------------------------------------------------------------------
    # Step 2: Hop rotations W_0(p) = qx(p0) qy(p1) qz(p2) (DiracWalk.lean)
    # In spinor rep: q_a(p) = cos p I - i sin p sigma_a
    # ------------------------------------------------------------------
    p0, p1, p2 = 0.23, -0.41, 0.17
    qx_tgt = math.cos(p0) * I2 - 1j * math.sin(p0) * X
    qy_tgt = math.cos(p1) * I2 - 1j * math.sin(p1) * Y
    qz_tgt = math.cos(p2) * I2 - 1j * math.sin(p2) * Z
    W0_tgt = qx_tgt @ qy_tgt @ qz_tgt

    def Z_turn(phi):
        return np.diag([np.exp(-1j * phi), np.exp(+1j * phi)])

    # Check word: qx(p0) = H2 Z(p0) H2; qy(p1) = S H2 Z(p1) H2 S^dag; qz(p2) = Z(p2)
    qx_w = H2 @ Z_turn(p0) @ H2
    qy_w = S @ H2 @ Z_turn(p1) @ H2 @ S.conj().T
    qz_w = Z_turn(p2)
    W0_w = qx_w @ qy_w @ qz_w
    err_weyl = float(np.linalg.norm(W0_tgt - W0_w))
    records.append({
        "step": "Hop Weyl move qx(p0) qy(p1) qz(p2)",
        "word": "[H2 Z(p0) H2] [S H2 Z(p1) H2 S^dag] [Z(p2)] (9 ops, or 8 after S^dag.1 fusion)",
        "primitive_count_pairwise": 9,
        "parallel_depth_layers": 9,
        "matrix_err": err_weyl,
    })

    # ------------------------------------------------------------------
    # Step 3: Mass swap X_16 and Dirac mass flip C(m) on 16-wire space (C^2_hand x C^8_link)
    # ------------------------------------------------------------------
    m = 0.31
    X16_tgt = np.kron(X, np.eye(8, dtype=np.complex128))
    Cm_tgt = math.cos(m) * np.eye(16) - 1j * math.sin(m) * X16_tgt
    # Word: on each of 8 links a=0..7, connect hand-0 wire a and hand-1 wire 8+a by H_2 . Z_turn(m_or_pi) . H_2
    # Explicitly on C^2_hand: X = H2 Z H2, and exp(-i m X) = H2 Z_turn(m) H2
    X16_word = np.eye(16, dtype=np.complex128)
    Cm_word = np.eye(16, dtype=np.complex128)
    for a in range(8):
        # X_{L_a, R_a} = H_{a, 8+a} * wire_turn(8+a, pi) * H_{a, 8+a}
        step_x = two_wire_hadamard(16, a, 8 + a) @ wire_turn(16, 8 + a, math.pi) @ two_wire_hadamard(16, a, 8 + a)
        X16_word = step_x @ X16_word
        # C(m)_{L_a, R_a} = H_{a, 8+a} * wire_turn(a, -m) * wire_turn(8+a, +m) * H_{a, 8+a}
        step_m = (
            two_wire_hadamard(16, a, 8 + a)
            @ wire_turn(16, a, -m)
            @ wire_turn(16, 8 + a, +m)
            @ two_wire_hadamard(16, a, 8 + a)
        )
        Cm_word = step_m @ Cm_word
    err_x16 = float(np.linalg.norm(X16_tgt - X16_word))
    err_cm = float(np.linalg.norm(Cm_tgt - Cm_word))
    records.append({
        "step": "Mass swap X_16 = sigma_x^{hand} x I_8",
        "word": "prod_{a=0..7} H_{L_a,R_a} T_{R_a}(pi) H_{L_a,R_a} [8 parallel pairs]",
        "primitive_count_pairwise": 24,
        "parallel_depth_layers": 3,
        "matrix_err": err_x16,
    })
    records.append({
        "step": "Dirac mass flip exp(-i m X_16)",
        "word": "prod_{a=0..7} H_{L_a,R_a} Z_{L_a,R_a}(m) H_{L_a,R_a} [8 parallel pairs]",
        "primitive_count_pairwise": 32,
        "parallel_depth_layers": 3,
        "matrix_err": err_cm,
    })

    # ------------------------------------------------------------------
    # Step 4: E8 bracket mass exp(-i lam H_yuk) across pairs of different root wires (CRY-1186 / CRY-960)
    # ------------------------------------------------------------------
    # On one E8 bracket channel connecting roots (a, b) with Higgs coupling h = b - a (or conjugate phase phi):
    # M = [[0, s e^{i phi}], [s e^{-i phi}, 0]] on (L_a, R_b): H_yuk coupling is a complex 2-wire rotation
    # U_yuk(theta, phi) = diag(1, e^{-i phi}) H_2 Z_turn(lam*s) H_2 diag(1, e^{+i phi})
    # Note for skew 2x2 mass block (e.g., up-type singular values sqrt(3) on {0,1,2}): 2 pairs + 1 zero mode
    s_val = math.sqrt(3.0)
    lam = 0.22
    phi = 0.65
    H_yuk_2 = np.array([[0.0, s_val * np.exp(1j * phi)], [s_val * np.exp(-1j * phi), 0.0]], dtype=np.complex128)
    from scipy.linalg import expm
    U_yuk_tgt = expm(-1j * lam * H_yuk_2)
    P_ph = wire_turn(2, 1, -phi)
    U_yuk_word = P_ph @ H2 @ Z_turn(lam * s_val) @ H2 @ P_ph.conj().T
    err_yuk = float(np.linalg.norm(U_yuk_tgt - U_yuk_word))
    records.append({
        "step": "E8 bracket mass block (inter-root pair (L_a, R_b))",
        "word": "T_b(-phi) H_{a,b} Z_{a,b}(lam*s) H_{a,b} T_b(+phi) per Yukawa singular pair s (up: 2 pairs/col; down/lep: 3/col)",
        "primitive_count_pairwise": 5,
        "parallel_depth_layers": 5,
        "matrix_err": err_yuk,
    })

    # ------------------------------------------------------------------
    # Step 5: FIFO Lag / delay line of depth D (0 <- 1 <- ... <- D-1 <- 0)
    # ------------------------------------------------------------------
    for D in [4, 6]:
        C_shift = np.zeros((D, D), dtype=np.complex128)
        for k in range(D):
            C_shift[k, (k + 1) % D] = 1.0
        # Decompose cyclic left-shift as (D-1) 2-wire exchanges:
        # Applying swaps in reverse/forward order: let's check exact order P_{0,1} ... P_{D-2,D-1}
        W_shift = np.eye(D, dtype=np.complex128)
        for k in range(D - 1):
            W_shift = two_wire_exchange(D, k, k + 1) @ W_shift
        # Note: verify each exchange in {H_2, Z} as well:
        W_shift_prim = np.eye(D, dtype=np.complex128)
        for k in range(D - 1):
            sw_k = two_wire_hadamard(D, k, k + 1) @ wire_turn(D, k + 1, math.pi) @ two_wire_hadamard(D, k, k + 1)
            W_shift_prim = sw_k @ W_shift_prim
        err_lag_sw = float(np.linalg.norm(C_shift - W_shift))
        err_lag_pr = float(np.linalg.norm(C_shift - W_shift_prim))
        records.append({
            "step": f"FIFO Lag cycle (depth D={D})",
            "word": f"prod_{{k=0..{D-2}}} SWAP_{{k,k+1}} (each SWAP = H_{{k,k+1}} T_{{k+1}}(pi) H_{{k,k+1}})",
            "primitive_count_pairwise": 3 * (D - 1),
            "parallel_depth_layers": 3 * (D - 1),
            "matrix_err": max(err_lag_sw, err_lag_pr),
        })

    return records


def main():
    t0 = time.time()
    tbl = check_one_and_pair_tables()
    steps = decompose_steps()
    out = {
        "one_and_pair_checks": tbl,
        "step_words": steps,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== 1. ONE CHI & PAIR OF CHIS PRIMITIVE INVARIANTS ===",
        f"  1 chi SU(2) conjugation Tr(rho)=1 err : {tbl['single_chi_SU2_trace_err']:.2e}",
        f"  Single event H_2^2 = I_2 err          : {tbl['H2_involution_err']:.2e}",
        f"  Pair SWAP = H_12 T_2(pi) H_12 err     : {tbl['pair_swap_word_err']:.2e}",
        f"  Bell H_2 x H_2 involution err         : {tbl['bell_H2xH2_involution_err']:.2e}",
        f"  2-wire event H_12 involution err      : {tbl['two_wire_event_involution_err']:.2e}",
        "",
        "=== 2. EXACT WORDS FOR EVERY STEP IN USE ===",
        f"{'Step':44s} | {'Ops':>4s} | {'Depth':>5s} | {'Max Err':>9s} | Word",
        "-" * 115,
    ]
    for s in steps:
        lines.append(
            f"{s['step']:44s} | {s['primitive_count_pairwise']:4d} | {s['parallel_depth_layers']:5d} | {s['matrix_err']:9.2e} | {s['word']}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.3f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
