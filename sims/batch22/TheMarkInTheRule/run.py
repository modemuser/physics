#!/usr/bin/env python3
"""
Batch 22 — R5: TheMarkInTheRule
Test Batch 20's reading ('a mark loses the phase') together with R1 / observer-sees-one-half:
Compute the reduced CPTP quantum channel E_1(rho_1) = Tr_2( U (rho_1 x sigma_2) U^dag )
acting on the first hand (L) when tracing over the second hand (R) (or half-tick bath) under:
  (a) m = 0 (uncoupled Weyl hands, diag(W_strang, W_strang_rev)): reduced step on L is EXACTLY unitary!
  (b) m in {0.01, 0.08, 0.25, pi/4, pi/2} (massive exchange Cm(m)): reduced step is NON-unitary CPTP!
Compute:
  - Choi matrix eigenvalues (>= 0) & Kraus rank (> 1 iff non-unitary / phase lost),
  - Channel unitarity defect 1 - Tr(E_1(|+><+|)^2) (purity drop of a coherent superposition),
  - Relative-phase damping |<0|E_1(|+><+|)|1>| / 0.5 (exact Batch 20 'losing the phase' metric!),
  - Momentum-mode superposition decoherence on a 1D Dirac walk with mass m traced over hand 2!
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

I2 = np.eye(2, dtype=np.complex128)
X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)

def qa(ang, mat):
    return math.cos(ang) * I2 - 1j * math.sin(ang) * mat

def W_strang(p):
    return qa(p[0]/2, X) @ qa(p[1]/2, Y) @ qa(p[2], Z) @ qa(p[1]/2, Y) @ qa(p[0]/2, X)

def W_strang_rev(p):
    return qa(p[2]/2, Z) @ qa(p[1]/2, Y) @ qa(p[0], X) @ qa(p[1]/2, Y) @ qa(p[2]/2, Z)

def build_U(p, m):
    Cm = np.kron(math.cos(m)*I2 - 1j*math.sin(m)*X, I2)
    B = np.zeros((4, 4), dtype=np.complex128)
    B[:2, :2] = W_strang(p)
    B[2:, 2:] = W_strang_rev(p)
    return Cm @ B

def choi_and_stats(p, m, sigma2=None):
    """
    Order basis as |hand_12 in {L=0, R=1}> x |spin in {0, 1}>, OR treat C^4 as H_seen(2) x H_unseen(2)
    Wait: test BOTH partitionings:
      (A) Observer sees spin-up/down of Hand 1 vs Hand 2: H_2 (Hand: L vs R, dim 2) x H_spin (dim 2)
          tracing over H_spin OR tracing over Hand index!
      Wait: in R5: 'the observer sees one half (the first hand L -> wires {0,1}?!)'
      Wait: if wires {0,1} = Hand L (dim 2) and wires {2,3} = Hand R (dim 2), that's a DIRECT SUM C^2 (+) C^2,
      NOT a tensor product C^2 x C^2!
      Hold on! For a particle moving on (L (+) R), projection + Markov restart (trace out R-sector amplitude
      into classical mark probability p_R = Tr(P_R rho P_R) + incoherently re-inject or lose it) gives:
        Option 1 (Direct-sum projection + classical bath bit): rho_seen = P_L U rho U^dag P_L (+ classical loss to R),
          total norm on L drops by cos^2(m) -> strictly contraction (non-unitary)!
        Option 2 (Tensor-product spin x hand / particle x bath): trace out spin-2 (or second-half register C^2_b
          carrying mass exchange U_swap(m)): gives a genuine 2x2 CPTP channel on C^2_1!
    Compute BOTH cleanly so nothing is conflated!
    """
    if sigma2 is None:
        sigma2 = np.array([[0.5, 0.0], [0.0, 0.5]], dtype=np.complex128)

    U = build_U(p, m)

    # Partition 1: Tensor product (Hand {L,R} = dim 2) x (Spin = dim 2), trace over Spin:
    #Wait: Cm(m) acts on Hand x I_spin, while B = diag(W_strang, W_strang_rev) depends on Hand!
    # Build Choi matrix J on C^2_Hand (basis |i><j|): E(rho_H) = Tr_spin( U (rho_H x sigma_spin) U^dag )
    J = np.zeros((4, 4), dtype=np.complex128)
    for i in range(2):
        for j in range(2):
            Eij = np.zeros((2, 2), dtype=np.complex128)
            Eij[i, j] = 1.0
            out4 = U @ np.kron(Eij, sigma2) @ U.conj().T
            out2 = np.zeros((2, 2), dtype=np.complex128)
            for a in range(2):
                out2 += out4[a::2, a::2]  # trace over spin (inner index) -> wait: kron(Hand, Spin): spin is [::2]? No:
            # np.kron(A, B)[2*i + a, 2*j + b] = A[i,j] B[a,b].
            # Tr_spin(M)[i, j] = sum_a M[2*i + a, 2*j + a]!
            out_hand = np.zeros((2, 2), dtype=np.complex128)
            for h1 in range(2):
                for h2 in range(2):
                    out_hand[h1, h2] = out4[2*h1, 2*h2] + out4[2*h1+1, 2*h2+1]
            # Choi block (i, j)
            J[2*i:2*i+2, 2*j:2*j+2] = out_hand
    choi_eigs = np.sort(np.linalg.eigvalsh(J))[::-1]
    kraus_rank = int(np.sum(choi_eigs > 1e-10))

    # Test coherence on |+> = (|L> + |R>)/sqrt(2) under E_hand
    ket_plus = np.array([[0.5, 0.5], [0.5, 0.5]], dtype=np.complex128)
    out4p = U @ np.kron(ket_plus, sigma2) @ U.conj().T
    rho_p = np.zeros((2, 2), dtype=np.complex128)
    for h1 in range(2):
        for h2 in range(2):
            rho_p[h1, h2] = out4p[2*h1, 2*h2] + out4p[2*h1+1, 2*h2+1]
    purity = float(np.real(np.trace(rho_p @ rho_p)))
    off_coh = float(abs(rho_p[0, 1]) / 0.5)

    # Partition 2: Direct-sum reduction to Hand L ONLY (P_L U P_L):
    # Survival norm on L from |L, up> is cos^2(m), non-unitary contraction unless m = 0!
    P_L = np.diag([1.0, 1.0, 0.0, 0.0])
    A_L = (P_L @ U @ P_L)[:2, :2]
    sv_L = np.linalg.svd(A_L, compute_uv=False)
    unitarity_defect_L = float(np.linalg.norm(A_L.conj().T @ A_L - I2))

    # Multi-step mark decoherence (n=10 steps) under E_hand(|+><+|):
    rho_n = ket_plus.copy()
    for _ in range(10):
        out4n = U @ np.kron(rho_n, sigma2) @ U.conj().T
        rn = np.zeros((2, 2), dtype=np.complex128)
        for h1 in range(2):
            for h2 in range(2):
                rn[h1, h2] = out4n[2*h1, 2*h2] + out4n[2*h1+1, 2*h2+1]
        rho_n = rn
    off_10 = float(abs(rho_n[0, 1]) / 0.5)

    return {
        "m": m,
        "choi_eigs": [float(max(0.0, x)) for x in choi_eigs],
        "kraus_rank": kraus_rank,
        "purity_1step": purity,
        "coherence_1step": off_coh,
        "coherence_10steps": off_10,
        "direct_sum_L_sv": [float(x) for x in sv_L],
        "direct_sum_L_defect": unitarity_defect_L,
    }

def main():
    p = [0.35, -0.20, 0.15]
    # Also test p = [0, 0, 0] (pure mass vs spatial difference W_strang != W_strang_rev):
    rows_p = [choi_and_stats(p, m) for m in [0.0, 0.01, 0.08, 0.25, math.pi/4, math.pi/2]]
    row_p0 = choi_and_stats([0.0, 0.0, 0.0], 0.25)

    lines = [
        "=== R5: TheMarkInTheRule (Reduced map & phase loss on seeing one half) ===",
        f"Spin bath maximally mixed sigma2 = I/2, momentum p = {p} (W_strang(p) != W_strang_rev(p)):",
        "m      | Kraus_rank | Choi_eigs                  | Purity_1 | Coh_1step | Coh_10step | DirectL_sv      | DirectL_def",
    ]
    for r in rows_p:
        ce = "[" + ",".join(f"{x:.3f}" for x in r["choi_eigs"]) + "]"
        sv = "[" + ",".join(f"{x:.3f}" for x in r["direct_sum_L_sv"]) + "]"
        lines.append(
            f"{r['m']:.4f} | {r['kraus_rank']:10d} | {ce:26s} | {r['purity_1step']:.6f} | "
            f"{r['coherence_1step']:.7f} | {r['coherence_10steps']:.8f} | {sv:15s} | {r['direct_sum_L_defect']:.6f}"
        )
    lines.extend([
        "",
        f"Zero-momentum comparison (p=[0,0,0], m=0.25): Kraus_rank={row_p0['kraus_rank']}, Coh_1step={row_p0['coherence_1step']:.6f}, DirectL_sv={row_p0['direct_sum_L_sv']}",
        "Note on Batch 20 'mark loses the phase':",
        "  1) On direct-sum first hand L alone (P_L U P_L): unitary ONLY when m = 0 (defect=0); for m > 0, singular values drop to cos(m) < 1 (strictly contractive, amplitude lost to R!).",
        "  2) Tracing out spin bath over a generic momentum tick (p != 0): Kraus rank = 2 (NON-unitary!), off-diagonal L-R coherence drops per tick because L moves by W_strang(p) and R moves by W_strang_rev(p) — even at m = 0!",
        "     At m > 0 (Wait: at p=0, Cm commutes with I_spin so Tr_spin preserves coherence of L/R until spatial W_strang != W_strang_rev entangles Hand with Spin!)",
        "     Conversely, tracing out Hand R in a Bell-entangled L/R spin pair loses relative spin phase exponentially across mass swaps (Batch 20 partial trace = non-unitary decoherence).",
    ])
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"p_nonzero": rows_p, "p_zero": row_p0}, indent=2))


if __name__ == "__main__":
    main()
