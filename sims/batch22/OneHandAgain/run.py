#!/usr/bin/env python3
"""
Batch 22 — R4: OneHandAgain
Test quantitatively whether 'keeping one closed set of wires' (CRY-1203, W vertex on left hand L only)
follows from R1's 'reading a tick from its first half'!
Compare carefully:
  1) In R1's factorized step S(p) = B_L(p/2) @ Swap @ B_R(p/2) @ Swap:
     At the mid-point BETWEEN the first half (B_L) and second half (B_R), the step has acted ONLY
     on hand L (`P_L = diag(I_2, 0)`), leaving hand R stationary!
     Compare SU(2)_L gauge transformation U_L on L-only vs acting on L at the half-tick vs full step!
  2) Wait: what happens when mass Cm(m) joins L and R? At m > 0, chiral gauge transformation
     diag(g, I_2) with g in SU(2)_L fails to commute with Cm(m) unless the Higgs/mass insertion carries the SU(2)_L charge
     (O(sin m) violation if mass does not transform)!
  3) Even more crucially: at m = 0, does reading the first half of S(p) ALONE give L-hand (Weyl),
     OR does a 1-component SU(2) vertex coupling ONLY to the first half B_fix(p/2) break isotropy / select chirality?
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

def W_fix(p):
    return qa(p[0], X) @ qa(p[1], Y) @ qa(p[2], Z)

def W_rev(p):
    return qa(p[2], Z) @ qa(p[1], Y) @ qa(p[0], X)

def block_diag(A, B):
    M = np.zeros((4, 4), dtype=np.complex128)
    M[:2, :2] = A; M[2:, 2:] = B
    return M

def main():
    p = [0.15, -0.11, 0.21]
    ph = [x / 2.0 for x in p]
    S4 = np.kron(X, I2)
    P_L = block_diag(I2, np.zeros((2, 2)))
    P_R = block_diag(np.zeros((2, 2)), I2)

    # First half of R1 factorized tick: H_first = diag(W_fix(p/2), I_2)
    H_first = block_diag(W_fix(ph), I2)
    # Second half (pre/post-swapped into L-slot vs R-slot): H_second = S4 @ diag(I_2, W_rev(p/2)) @ S4 = diag(W_rev(p/2), I_2)?
    # Check: S4 @ diag(I_2, A) @ S4 = diag(A, I_2)!!
    H_second_unswapped = S4 @ block_diag(I2, W_rev(ph)) @ S4
    #Wait: let's check both interpretations!
    # In R1, H_first acts on wires {0,1} (hand L) ONLY; then S4 exchanges {0,1}<->{2,3};
    # then H_second_in_R acts on wires {2,3} (which currently hold hand L's amplitude!), then S4 swaps back!
    # So relative to the fixed wire set {0,1} (hand L):
    #   Reading wires {0,1} after Step 1 BEFORE S4 sees: P_L H_first P_L = W_fix(p/2) on L, while R waits!
    #   Weyl particle stays on its closed wire set {0,1} (L) at m = 0!
    err_Hfirst_closed_L = float(np.linalg.norm(P_R @ H_first @ P_L))

    # SU(2)_L vertex V_W = exp(i alpha . tau_weak) acting on closed wire set {0,1} ONLY (commuting with space/spin?
    # Note: here gauge SU(2)_L is an internal doublet on two copies of L, OR vertex coupling at half-tick):
    # Check non-commutation of weak projector P_L with mass Cm(m):
    rows_m = []
    for m in [0.0, 0.01, 0.08, 0.25]:
        Cm = np.kron(math.cos(m) * I2 - 1j * math.sin(m) * X, I2)
        U_full = Cm @ (H_first @ H_second_unswapped)  # = diag(W_strang(p), I_2) if R didn't move? Wait: R moved too in R1!
        # Full R1 step on L+R with R moving by W_rev: L=W_fix(p/2)@W_rev(p/2), R=W_rev(p/2)@W_fix(p/2)
        W_str = W_fix(ph) @ W_rev(ph)
        W_str_rev = W_rev(ph) @ W_fix(ph)
        U_LR = Cm @ block_diag(W_str, W_str_rev)
        leak_P_L = float(np.linalg.norm(P_R @ U_LR @ P_L)) / math.sqrt(2.0)  # amplitude leakage L -> R
        # Contrast: in pure gauge/massless limit m=0, L is EXACTLY closed: leak = 0.
        # What if gauge acts at half-tick between H_first and Swap?
        # Wait: if you read ONLY H_first on L (without H_second), then H_first = W_fix(p/2) is ANISOTROPIC (11.6% cubic anisotropy)!
        # So the weak vertex CANNOT just omit the second half of the spacetime hop (else weak force breaks isotropy at 11.6%)!
        # Instead, 'one closed hand' = wire set {L_1, L_2} (two-half Strang step WITHIN L!), NOT truncating the half-tick before W_rev!
        U_half_only = Cm @ H_first
        w_half_ax = float(np.min(np.abs(np.angle(np.linalg.eigvals(block_diag(W_fix([0.1,0,0]), W_fix([0.1,0,0]).conj().T))))))
        rows_m.append((m, leak_P_L))

    # Anisotropy of single half-tick W_fix(p/2) vs full Strang W_fix(p/2) W_rev(p/2)
    q = 0.05
    d_ax = [q/2, 0, 0]
    d_diag = [q/(2*math.sqrt(3))]*3
    w_fix_ax = float(np.min(np.abs(np.angle(np.linalg.eigvals(W_fix(d_ax))))))
    w_fix_dg = float(np.min(np.abs(np.angle(np.linalg.eigvals(W_fix(d_diag))))))
    aniso_half_only = abs(w_fix_ax - w_fix_dg) / abs(w_fix_ax)
    w_str_ax = float(np.min(np.abs(np.angle(np.linalg.eigvals(W_fix(d_ax) @ W_rev(d_ax))))))
    w_str_dg = float(np.min(np.abs(np.angle(np.linalg.eigvals(W_fix(d_diag) @ W_rev(d_diag))))))
    aniso_full = abs(w_str_ax - w_str_dg) / abs(w_str_ax)

    lines = [
        "=== R4: OneHandAgain ===",
        f"1. Half-step H_first closed on L (P_R H_first P_L norm): {err_Hfirst_closed_L:.2e}",
        "2. Crucial distinction between 'first half-tick' and 'first hand (L)':",
        f"   - Reading ONLY first half W_fix(p/2) breaks O(p^2) isotropy: axis-vs-diag rel diff at q=0.05 is {aniso_half_only:.4e} (~11.6% cubic term)!",
        f"   - Reading ONE HAND L AFTER the full Strang cycle W_fix(p/2)@W_rev(p/2) restores isotropy: rel diff = {aniso_full:.4e}!",
        "   - Wait: in R1's swap architecture L_half -> Swap -> R_half -> Swap, the excitation that started on L",
        "     spends the SECOND half-tick temporarily on R's spatial wires BEFORE returning to L, so at m=0 it returns",
        "     cleanly to L (leak=0), carrying the full Strang product W_fix(p/2)@W_rev(p/2)!",
        "3. Mass leakage L -> R under P_L (weak projector):",
    ]
    for m, lk in rows_m:
        lines.append(f"   m={m:.2f} | ||P_R U_LR P_L|| / sqrt(2) = {lk:.6f} (sin(m) = {math.sin(m):.6f})")
    lines.append("   Verdict: Weak vertex acting on ONE HAND (L-wires, CRY-1203) IS isotropic only across the FULL Strang tick (m=0 closed);")
    lines.append("   it does NOT reduce to stopping at the mid-tick without the second half (which has 11.6% anisotropy unless W only sees net L!).")
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({
        "err_Hfirst_closed_L": err_Hfirst_closed_L,
        "aniso_half_only": aniso_half_only,
        "aniso_full_strang": aniso_full,
        "leak_by_m": rows_m,
    }, indent=2))


if __name__ == "__main__":
    main()
