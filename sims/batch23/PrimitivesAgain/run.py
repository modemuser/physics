#!/usr/bin/env python3
"""
Batch 23 — B1: PrimitivesAgain (with R1's two-halves form)
Batch 22 R2 found 0/97,489 single-stage fixed-order primitive words isotropic to O(p^2).
Here we test R1's TWO-HALVES structure built from the EXACT same W4 primitive library on C^4
(words C up to depth 4 in H2(i,j), SWAP(i,j), T_w(pi), T_w(pi/2), T_w(+-m)):
  Form I (hand-swapped reverse of half-step, R1):
    H(p) = C_coin @ block_diag(W_fix(p/2), W_rev(p/2))   [Wait: in R1, swap switches L<->R!]
    U_1(p) = (C_a @ block_diag(W_fix(p/2), I_2)) @ Swap_hand @ (C_b @ block_diag(I_2, W_rev(p/2))) @ Swap_hand
    Specially, with identical half-stage coin H_half(p) = C_half @ block_diag(W_fix(p/2), W_rev(p/2)):
      Test BOTH:
        (M1) Symmetric half-stages:   U(p) = H_half(p) @ hand_swap_rev(H_half(p))
             where hand_swap_rev(A @ B) = (Swap @ B_rev @ Swap) @ (Swap @ A_rev @ Swap)
             i.e. coin(p) = C_half @ (Swap @ C_half_inv_or_C_half @ Swap), hop = W_strang(p)!
        (M2) Direct R1 square:        U(p) = H_half(p) @ Swap @ H_half(p) @ Swap
             (the second half-stage is the SAME word H_half placed after hand-swap!)
Count: how many half-stage primitive words C_half produce an isotropic O(p^2) Dirac walk
(rel_aniso < 1e-3 at q=0.02, mass shell cos w = cos m_eff cos |p| with m_eff > 0)? Find all & shortest!
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "batch22" / "WordsInThePrimitives"))
from run import generate_C4_words, paulis, phase_canon

OUT_DIR = Path(__file__).resolve().parent


def qa(ang, mat):
    I2, *_ = paulis()
    return math.cos(ang) * I2 - 1j * math.sin(ang) * mat


def w_fix(p):
    _, X, Y, Z, _ = paulis()
    return qa(p[0], X) @ qa(p[1], Y) @ qa(p[2], Z)


def w_rev(p):
    _, X, Y, Z, _ = paulis()
    return qa(p[2], Z) @ qa(p[1], Y) @ qa(p[0], X)


def half_hop(p):
    H = np.zeros((4, 4), dtype=np.complex128)
    H[:2, :2] = w_fix([x / 2.0 for x in p])
    H[2:, 2:] = w_rev([x / 2.0 for x in p]).conj().T  # Note in R1: UR = UL^dag on fixed side!
    # Wait: in TwoHandsAsTwoHalves, diag(I_4 x W_fix(p/2), I_4 x W_rev(p/2)) with Swap gave
    # W_fix(p/2) @ W_rev(p/2) = W_strang(p) on L, W_rev(p/2) @ W_fix(p/2) = W_strang_rev(p) on R!
    # AND in WordsInThePrimitives step_hop_4d: UR = UL.conj().T so H[:2,:2] moves +p, H[2:,2:] moves -p!
    # Check: if half-hop has diag(W_fix(p/2), W_rev(-p/2)), then Swap switches L<->R so:
    #   block_diag(W_fix(p/2), W_rev(-p/2)) @ Swap @ block_diag(W_fix(p/2), W_rev(-p/2)) @ Swap
    #   = block_diag(W_fix(p/2) @ W_rev(-p/2)? Wait: W_fix(p/2) @ W_rev(p/2) requires +p/2 on both, OR
    #   hand_swap_rev turns p -> -p on R: W_fix(-p/2)^dag = W_rev(+p/2)!!).
    return H


def main():
    t0 = time.time()
    m_val = 0.08
    words = generate_C4_words(m_val=m_val, max_depth=4)
    _, X, Y, Z, _ = paulis()
    I2 = np.eye(2, dtype=np.complex128)
    Swap = np.kron(X, I2)

    dirs = [
        np.array([1.0, 0.0, 0.0]),
        np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
        np.array([-1.0, -1.0, -1.0]) / math.sqrt(3.0),
    ]
    q_test = 0.02

    # Build half-stage hop H_half(p) = diag(W_fix(p/2), W_rev(-p/2)):
    # Notice: its hand-swapped time-reverse (Swap @ H_half(p)^dag @ Swap) IS diag(W_rev(-p/2)^dag, W_fix(p/2)^dag) = diag(W_fix(+p/2)?Wait:
    # W_rev(q) = R_z(q2) R_y(q1) R_x(q0), so W_rev(-p/2)^dag = R_x(+p0/2) R_y(+p1/2) R_z(+p2/2) = W_fix(+p/2)? WAIT:
    # Check in complex algebra: R_a(-q)^dag = R_a(-q)^{-1} = R_a(+q), order REVERSES:
    # (R_z(-p2/2) R_y(-p1/2) R_x(-p0/2))^dag = R_x(+p0/2) R_y(+p1/2) R_z(+p2/2) = W_fix(+p/2)! Wait we want W_fix(p/2) @ W_rev(p/2) = W_strang(p)!
    # Check what R1's TwoHandsAsTwoHalves line 88 did:
    # H_hop(p) = block_diag(W_fix(p/2), W_rev(p/2))! Wait: if hand-swap conjugates or sets UR = W_rev(-p/2):
    # Test BOTH exact R1 half-hop pairings:
    #   Pair A (R1 exact): H_A(p) = diag(W_fix(p/2), W_rev(p/2)), full step = (C @ H_A(p)) @ Swap @ (C @ H_A(p)) @ Swap  (or H_A @ C @ Swap @ H_A @ C @ Swap)
    #   Wait: in Diracs' two-hand walk with opposite chirality UR = UL^dag:
    #   H_B(p) = diag(W_fix(p/2), W_rev(-p/2)), and full step = (C @ H_B(p)) @ Swap @ (C^T_rev @ H_B(p)^dag?Wait: Swap @ H_B(-p)^dag @ Swap? No: hand_swapped_rev!)
    # Check: Swap @ diag(W_fix(p/2), W_rev(-p/2))^dag @ Swap:
    #   = Swap @ diag(W_rev(-p/2), W_fix(p/2)) @ Swap = diag(W_fix(p/2), W_rev(-p/2))? Wait:
    #   Check (W_fix(p/2))^dag = qa(-p2/2,Z) qa(-p1/2,Y) qa(-p0/2,X) = W_rev(-p/2)!
    #   So diag(W_fix(p/2), W_rev(p/2)) with hand-swapped reverse = Swap @ (W_fix(p/2)?) @ Swap!
    #   Concretely: if H1 = C @ diag(W_fix(p/2), I_2) and its hand-swapped conjugate-reverse is
    #     H2 = (Swap @ C.conj().T @ Swap) @ diag(I_2, W_rev(-p/2)), NO wait: then H1 @ H2 = diag(W_fix(p/2), W_rev(-p/2)) (NOT W_strang!).
    #   Whereas if H1(p) = C @ diag(W_fix(p/2), W_fix(-p/2)^dag? = W_rev(p/2)!), WAIT LOOK AT THAT:
    #     Swap @ (Swap C' Swap)? No! On ONE hand L: W_fix(p/2) followed by W_rev(p/2) is W_strang(p)!
    #     How does R1 produce diag(W_strang(p), W_strang(-p)^dag) = diag(W_strang(p), W_strang_rev(-p))?
    #     Half 1 = C1 @ diag(W_fix(p/2), W_rev(-p/2)); Half 2 (reverse hop order, same momentum!) = Swap @ (C1 @ diag(W_fix(-p/2), W_rev(+p/2))) @ Swap?!
    #     Check: Swap @ diag(W_fix(-p/2), W_rev(+p/2)) @ Swap = diag(W_rev(+p/2), W_fix(-p/2))!
    #     WAIT! Then Half 1's hop * Half 2's hop = diag(W_fix(p/2) @ W_rev(p/2), W_rev(-p/2) @ W_fix(-p/2)) = diag(W_strang(p), W_strang_rev(-p))!!
    #     AND notice (W_strang_rev(-p))^dag? Wait: W_strang(p)^dag = W_strang(-p)! Whereas W_strang_rev(-p) has same dispersion |p| as W_strang(p) (O(p^2) isotropic)!
    H0_hop = np.eye(4, dtype=np.complex128)
    def eval_mode(mode_name):
        # For each primitive word C (wtuple) as half-stage coin:
        #   mode "direct_R1": H_stage(p) = C @ diag(W_fix(p/2), W_rev(-p/2));
        #     U(p) = H_stage(p) @ (Swap @ (C_swapped?) @ Swap): specifically R1 puts SAME C at both stages:
        #     (C @ diag(W_fix(p/2), W_rev(-p/2))) @ Swap @ (C @ diag(W_fix(-p/2), W_rev(+p/2))) @ Swap!
        #   mode "adjoint_rev": U(p) = H_half(p) @ (Swap @ H_half_rev(p) @ Swap) where coin of 2nd stage = C (same coin, reversed word!) or Swap @ C @ Swap!
        n_shell = 0
        n_iso = 0
        iso_hits = []
        # Also test massless (m=0) + massive (m_eff > 0) separately!
        n_massless_iso = 0
        def step_p(C, p):
            H_hop1 = np.zeros((4, 4), dtype=np.complex128)
            H_hop1[:2, :2] = w_fix([x / 2.0 for x in p])
            H_hop1[2:, 2:] = w_rev([-x / 2.0 for x in p])
            H_hop2 = np.zeros((4, 4), dtype=np.complex128)
            H_hop2[:2, :2] = w_rev([x / 2.0 for x in p])
            H_hop2[2:, 2:] = w_fix([-x / 2.0 for x in p])
            if mode_name == "same_C_hop_swapped":
                # (C @ hop1) @ (C @ hop2)
                return C @ H_hop1 @ C @ H_hop2
            elif mode_name == "hand_swapped_C":
                # (C @ hop1) @ ((Swap @ C @ Swap) @ hop2)
                return C @ H_hop1 @ (Swap @ C @ Swap) @ H_hop2
            else:
                # (C @ hop1) @ ((Swap @ C.conj().T @ Swap) @ hop2) -- exact hand-swapped reverse of half-stage!
                return C @ H_hop1 @ (Swap @ C.conj().T @ Swap) @ H_hop2

        for C, wtuple in words:
            U0 = step_p(C, [0.0, 0.0, 0.0])
            ang0 = np.sort(np.abs(np.angle(np.linalg.eigvals(U0))))
            # Check mass shell: either massive m_eff (4 equal |w|=m_eff>1e-4) OR massless (m_eff ~ 0)
            m_eff = float(np.mean(ang0))
            is_flat0 = float(np.max(np.abs(ang0 - m_eff))) < 1e-4
            if not is_flat0:
                continue
            U_ax = step_p(C, q_test * dirs[0])
            w_ax = np.sort(np.abs(np.angle(np.linalg.eigvals(U_ax))))
            w_tgt = math.acos(math.cos(m_eff) * math.cos(q_test))
            if float(np.max(np.abs(w_ax - w_tgt))) > 1e-4:
                continue
            if m_eff > 1e-4:
                n_shell += 1
            w2_vals = []
            for d in dirs:
                ws = np.abs(np.angle(np.linalg.eigvals(step_p(C, q_test * d))))
                w2_vals.append(float((np.mean(ws) ** 2 - m_eff ** 2) / (q_test ** 2)))
            rel_aniso = (max(w2_vals) - min(w2_vals)) / max(1e-12, abs(np.mean(w2_vals)))
            if rel_aniso < 1e-3:
                if m_eff > 1e-4:
                    n_iso += 1
                    iso_hits.append((len(wtuple), wtuple, m_eff, rel_aniso))
                else:
                    n_massless_iso += 1
        iso_hits.sort(key=lambda t: (t[0], t[2]))
        return n_shell, n_iso, n_massless_iso, iso_hits

    lines = [f"=== B1: PrimitivesAgain (two-halves search over {len(words)} distinct C^4 primitive words, runtime={time.time()-t0:.2f}s) ==="]
    summary = {}
    for mname in ["same_C_hop_swapped", "hand_swapped_C", "hand_swapped_reverse_Cdag"]:
        ns, ni, nml, hits = eval_mode(mname)
        summary[mname] = {"n_massive_shell": ns, "n_massive_iso": ni, "n_massless_iso": nml,
                          "shortest_hits": [(l, list(w), me, ra) for l, w, me, ra in hits[:8]]}
        l = f"  Mode '{mname}': massive_shell={ns}, massive_isotropic={ni}, massless_isotropic={nml}"
        lines.append(l); print(l)
        for length, wtuple, me, ra in hits[:5]:
            l2 = f"    len={length} word={wtuple} | m_eff={me:.5f} | rel_aniso(q=0.02)={ra:.2e}"
            lines.append(l2); print(l2)

    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
