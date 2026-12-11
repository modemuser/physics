import Mathlib
import Physics.SpaceTime.DiracOnThePair

/-!
# Antimatter on one pair: no momentum-independent charge

**Records:** CRY-812
**Shows:**
- **Explicit momenta (`k0, k1, k2`):** `k0 = ![0, 0, 0]`, `k1 = ![2 * Real.arccos (3/5), Real.pi, 0]`, `k2 = ![Real.pi, 2 * Real.arccos (3/5), 2 * Real.arccos (3/5)]`, giving rational half-angle values `(1, 0, 1, 0, 1, 0)`, `(3/5, 4/5, 0, 1, 1, 0)`, and `(0, 1, 3/5, 4/5, 3/5, 4/5)` (`WtickAt_k0`, `WtickAt_k1`,.
- **Reduction to the `8 × 8` symmetric hand (`Vs_sym_commutant_scalar`):** Using orthogonality of `Wtick` (`chain real meeting`), `W + Wᵀ = cos m • (U + Uᵀ)`, and `VsR + VsRᵀ = T1 * (Vs + Vsᵀ) * T1ᵀ`, commuting with `Wtick m` at `k₀, k₁, k₂` (when `cos m ≠ 0`) reduces to commuting on `W8` with `Vs + Vsᵀ` at those three.
- **4-parameter block elimination (`commutant_four_param` and `four_param_comm_Wtick`):** Any `16 × 16` matrix commuting with `U + Uᵀ` at `k₀, k₁, k₂` has the exact block form `fromBlocks (a • 1) (b • T1ᵀ) (c • T1) (d • 1)`.
- **`pair_has_no_charge`** collects all four regimes.
**Does not show:**
- That a second pair or complexification / extra internal degree of freedom would restore a U(1) charge (outside the one-pair tick `Wtick`), or that `Q` must be linear rather than antilinear (the antilinear conjugation `star` already sends `ω ↦ -ω` in `AntiparticleSameMassOnThePair`).
- That the 8-dimensional family `M_cos0 Q₁ Q₂` exhausts the entire commutant at `cos m = 0` across all momenta (we prove the 8 linearly independent matrices commute at all momenta and include a skew square root of `-1`, leaving exhaustiveness at `cos m = 0` unproved).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.AntimatterOnePair

open Matrix
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward
open Physics.Matter.RealMeeting
open Physics.SpaceTime.DiracOnThePair

noncomputable section

/-! ### 1. The three explicit momenta `k0, k1, k2` -/

def k0 : Fin 3 → ℝ := ![0, 0, 0]
def k1 : Fin 3 → ℝ := ![2 * Real.arccos (3 / 5), Real.pi, 0]
def k2 : Fin 3 → ℝ := ![Real.pi, 2 * Real.arccos (3 / 5), 2 * Real.arccos (3 / 5)]

/-- `Utick` evaluated at a wavevector `k : Fin 3 → ℝ` via `c_a = cos(k_a/2)`, `s_a = sin(k_a/2)`. -/
def UtickAt (k : Fin 3 → ℝ) : Matrix P16 P16 ℝ :=
  Utick (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
    (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
    (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))

/-- `Wtick` evaluated at a wavevector `k : Fin 3 → ℝ`. -/
def WtickAt (m : ℝ) (k : Fin 3 → ℝ) : Matrix P16 P16 ℝ :=
  Wtick m (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
    (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
    (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))

private lemma cos_arccos_three_fifths : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_three_fifths : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos]
  have h : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem WtickAt_k0 (m : ℝ) : WtickAt m k0 = Wtick m 1 0 1 0 1 0 := by
  simp [WtickAt, k0]

theorem WtickAt_k1 (m : ℝ) : WtickAt m k1 = Wtick m (3 / 5) (4 / 5) 0 1 1 0 := by
  have h0 : k1 0 = 2 * Real.arccos (3 / 5) := rfl
  have h1 : k1 1 = Real.pi := rfl
  have h2 : k1 2 = 0 := rfl
  rw [WtickAt, h0, h1, h2]
  rw [show 2 * Real.arccos (3 / 5) / 2 = Real.arccos (3 / 5) by ring,
    show (0 : ℝ) / 2 = 0 by ring,
    cos_arccos_three_fifths, sin_arccos_three_fifths,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]

theorem WtickAt_k2 (m : ℝ) : WtickAt m k2 = Wtick m 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) := by
  have h0 : k2 0 = Real.pi := rfl
  have h1 : k2 1 = 2 * Real.arccos (3 / 5) := rfl
  have h2 : k2 2 = 2 * Real.arccos (3 / 5) := rfl
  rw [WtickAt, h0, h1, h2]
  rw [show 2 * Real.arccos (3 / 5) / 2 = Real.arccos (3 / 5) by ring,
    cos_arccos_three_fifths, sin_arccos_three_fifths,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### 2. Commuting with orthogonal `W` implies commuting with `U + Uᵀ` -/

theorem commute_transpose_of_orth {n : Type*} [Fintype n] [DecidableEq n]
    {X W : Matrix n n ℝ} (h1 : W * Wᵀ = 1) (h2 : Wᵀ * W = 1) (hXW : X * W = W * X) :
    X * Wᵀ = Wᵀ * X := by
  calc X * Wᵀ = (Wᵀ * W) * X * Wᵀ := by rw [h2, Matrix.one_mul]
    _ = Wᵀ * (W * X) * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = Wᵀ * (X * W) * Wᵀ := by rw [hXW]
    _ = Wᵀ * X * (W * Wᵀ) := by simp only [Matrix.mul_assoc]
    _ = Wᵀ * X := by rw [h1, Matrix.mul_one]

theorem commute_Usym_of_commute_Wtick {m cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (hm : Real.cos m ≠ 0) (X : Matrix P16 P16 ℝ)
    (hXW : X * Wtick m cx sx cy sy cz sz = Wtick m cx sx cy sy cz sz * X) :
    X * (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) =
      (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) * X := by
  obtain ⟨o1, o2, hsum⟩ := tower_real_meeting cx sx cy sy cz sz m hx hy hz
  change Wtick m cx sx cy sy cz sz * (Wtick m cx sx cy sy cz sz)ᵀ = 1 at o1
  change (Wtick m cx sx cy sy cz sz)ᵀ * Wtick m cx sx cy sy cz sz = 1 at o2
  change Wtick m cx sx cy sy cz sz + (Wtick m cx sx cy sy cz sz)ᵀ =
    Real.cos m • (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) at hsum
  have hXWt := commute_transpose_of_orth o1 o2 hXW
  have hsumX : X * (Wtick m cx sx cy sy cz sz + (Wtick m cx sx cy sy cz sz)ᵀ) =
      (Wtick m cx sx cy sy cz sz + (Wtick m cx sx cy sy cz sz)ᵀ) * X := by
    rw [Matrix.mul_add, Matrix.add_mul, hXW, hXWt]
  rw [hsum, Matrix.mul_smul, Matrix.smul_mul] at hsumX
  exact smul_right_injective (Matrix P16 P16 ℝ) hm hsumX

/-! ### 3. Block reduction via `T1` -/

theorem sym_VsR_eq {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    VsR cx sx cy sy cz sz + (VsR cx sx cy sy cz sz)ᵀ =
      T1 * (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) * T1ᵀ := by
  have hn : (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (cz ^ 2 + sz ^ 2) = 1 := by
    rw [hx, hy, hz]; norm_num
  have h2 := backward_Vs_one cx sx cy sy cz sz hn
  have h1 : VsR cx sx cy sy cz sz = T1 * (Vs cx sx cy sy cz sz)ᵀ * T1ᵀ := by
    have ht := congrArg Matrix.transpose h2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht.symm
  rw [Matrix.mul_add, Matrix.add_mul, ← h1, ← h2, add_comm]

theorem commute_diag_blocks (X11 X12 X21 X22 S : Matrix W8 W8 ℝ)
    (h : Matrix.fromBlocks X11 X12 X21 X22 * Matrix.fromBlocks S 0 0 (T1 * S * T1ᵀ) =
      Matrix.fromBlocks S 0 0 (T1 * S * T1ᵀ) * Matrix.fromBlocks X11 X12 X21 X22) :
    X11 * S = S * X11 ∧
    (X12 * T1) * S = S * (X12 * T1) ∧
    (T1ᵀ * X21) * S = S * (T1ᵀ * X21) ∧
    (T1ᵀ * X22 * T1) * S = S * (T1ᵀ * X22 * T1) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] at h
  have h11 := congrArg (fun M => Matrix.toBlocks₁₁ M) h
  have h12 := congrArg (fun M => Matrix.toBlocks₁₂ M) h
  have h21 := congrArg (fun M => Matrix.toBlocks₂₁ M) h
  have h22 := congrArg (fun M => Matrix.toBlocks₂₂ M) h
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂] at h11 h12 h21 h22
  obtain ⟨t1, t2⟩ := T1_orth
  refine ⟨h11, ?_, ?_, ?_⟩
  · calc (X12 * T1) * S = X12 * (T1 * S * (T1ᵀ * T1)) := by rw [t2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (X12 * (T1 * S * T1ᵀ)) * T1 := by simp only [Matrix.mul_assoc]
      _ = (S * X12) * T1 := by rw [h12]
      _ = S * (X12 * T1) := by simp only [Matrix.mul_assoc]
  · calc (T1ᵀ * X21) * S = T1ᵀ * (X21 * S) := by simp only [Matrix.mul_assoc]
      _ = T1ᵀ * ((T1 * S * T1ᵀ) * X21) := by rw [h21]
      _ = (T1ᵀ * T1) * S * (T1ᵀ * X21) := by simp only [Matrix.mul_assoc]
      _ = S * (T1ᵀ * X21) := by rw [t2, Matrix.one_mul]
  · calc (T1ᵀ * X22 * T1) * S = T1ᵀ * (X22 * (T1 * S * (T1ᵀ * T1))) := by
          rw [t2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T1ᵀ * (X22 * (T1 * S * T1ᵀ)) * T1 := by simp only [Matrix.mul_assoc]
      _ = T1ᵀ * ((T1 * S * T1ᵀ) * X22) * T1 := by rw [h22]
      _ = (T1ᵀ * T1) * S * (T1ᵀ * X22 * T1) := by simp only [Matrix.mul_assoc]
      _ = S * (T1ᵀ * X22 * T1) := by rw [t2, Matrix.one_mul]

/-! ### 4. The `8 × 8` commutant of `Vs + Vsᵀ` at `p₀, p₁, p₂` is `ℝ • 1` -/

private def B8 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 0,  1,  1,  1,  1,  1,  1;
     1, 0,  1, -1, -1,  1, -1, -1;
     1, 0, -1,  1, -1, -1,  1, -1;
     1, 0, -1, -1,  1, -1, -1,  1;
     0, 1, -1, -1, -1,  1,  1,  1;
     0, 1, -1,  1,  1,  1, -1, -1;
     0, 1,  1, -1,  1, -1,  1, -1;
     0, 1,  1,  1, -1, -1, -1,  1]

private def B8inv : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1/4,  1/4,  1/4,  1/4,    0,    0,    0,    0;
       0,    0,    0,    0,  1/4,  1/4,  1/4,  1/4;
     1/8,  1/8, -1/8, -1/8, -1/8, -1/8,  1/8,  1/8;
     1/8, -1/8,  1/8, -1/8, -1/8,  1/8, -1/8,  1/8;
     1/8, -1/8, -1/8,  1/8, -1/8,  1/8,  1/8, -1/8;
     1/8,  1/8, -1/8, -1/8,  1/8,  1/8, -1/8, -1/8;
     1/8, -1/8,  1/8, -1/8,  1/8, -1/8,  1/8, -1/8;
     1/8, -1/8, -1/8,  1/8,  1/8, -1/8, -1/8,  1/8]

private def SB0 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![2, 0, 0, 0, 0,  0,  0,  0;
     0, 2, 0, 0, 0,  0,  0,  0;
     0, 0, 2, 0, 0,  0,  0,  0;
     0, 0, 0, 2, 0,  0,  0,  0;
     0, 0, 0, 0, 2,  0,  0,  0;
     0, 0, 0, 0, 0, -2,  0,  0;
     0, 0, 0, 0, 0,  0, -2,  0;
     0, 0, 0, 0, 0,  0,  0, -2]

private def SB1 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![   0,   0, 0,   0,    0, -8/5,    0, 6/5;
        0,   0, 0,   0,    0,  8/5,    0, 6/5;
        0,   0, 0,   0,    0,    0,    0,   0;
        0,   0, 0,   0,    0,    0,    0, 8/5;
        0,   0, 0,   0,    0,    0, -8/5,   0;
     -4/5, 4/5, 0,   0,    0,    0,    0,   0;
        0,   0, 0,   0, -8/5,    0,    0,   0;
      3/5, 3/5, 0, 8/5,    0,    0,    0,   0]

private def SB2 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![ 32/25,      0,      0,     0,      0, -24/25,  18/25,  24/25;
          0, -32/25,      0,     0,      0,  24/25,  18/25, -24/25;
          0,      0,      0,     0,      0,      0, -24/25,      0;
          0,      0,      0,     0,      0,  24/25,      0,  24/25;
          0,      0,      0,     0,      0,      0, -24/25,      0;
     -12/25,  12/25,      0, 24/25,      0,      0,      0,      0;
       9/25,   9/25, -24/25,     0, -24/25,      0,      0,      0;
      12/25, -12/25,      0, 24/25,      0,      0,      0,      0]

private def WM0_mat : Matrix (Fin 8) (Fin 8) ℝ :=
  !![ 1/2,  1/2,  1/2,  1/2, -3/2,  1/2,  1/2,  1/2;
      1/2,  1/2,  1/2,  1/2,  1/2, -3/2,  1/2,  1/2;
      1/2,  1/2,  1/2,  1/2,  1/2,  1/2, -3/2,  1/2;
      1/2,  1/2,  1/2,  1/2,  1/2,  1/2,  1/2, -3/2;
     -3/2,  1/2,  1/2,  1/2,  1/2,  1/2,  1/2,  1/2;
      1/2, -3/2,  1/2,  1/2,  1/2,  1/2,  1/2,  1/2;
      1/2,  1/2, -3/2,  1/2,  1/2,  1/2,  1/2,  1/2;
      1/2,  1/2,  1/2, -3/2,  1/2,  1/2,  1/2,  1/2]

private def WM1_mat : Matrix (Fin 8) (Fin 8) ℝ :=
  !![-1/10,  -2/5,     0,  3/10,  3/10,     0,  -2/5,   3/2;
      -2/5, -7/10, -3/10,     0,     0, -3/10,  9/10,  -2/5;
         0, -3/10,  1/10,   2/5,   2/5,  -3/2, -3/10,     0;
      3/10,     0,   2/5,  7/10, -9/10,   2/5,     0,  3/10;
      3/10,     0,   2/5, -9/10,  7/10,   2/5,     0,  3/10;
         0, -3/10,  -3/2,   2/5,   2/5,  1/10, -3/10,     0;
      -2/5,  9/10, -3/10,     0,     0, -3/10, -7/10,  -2/5;
       3/2,  -2/5,     0,  3/10,  3/10,     0,  -2/5, -1/10]

private def WM2_mat : Matrix (Fin 8) (Fin 8) ℝ :=
  !![  1/2,   2/25,   1/2,  14/25,  9/50,   6/25, -39/50,  18/25;
      2/25, -17/50,  2/25,   7/50, -6/25,  -9/50,  18/25,   3/10;
       1/2,   2/25,   1/2,  14/25, 57/50, -18/25,   9/50,  -6/25;
     14/25,   7/50, 14/25,  31/50, -18/25, -33/50,  6/25,  -9/50;
      9/50,  -6/25, 57/50, -18/25, -7/50,  -2/25,  -7/50, -14/25;
      6/25,  -9/50, -18/25, -33/50, -2/25, -1/50,  -2/25,   -1/2;
    -39/50,  18/25,  9/50,   6/25, -7/50,  -2/25,  -7/50, -14/25;
     18/25,   3/10, -6/25,  -9/50, -14/25,  -1/2, -14/25, -49/50]

private lemma B8_inv_left : B8inv * B8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B8inv, B8, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma B8_inv_right : B8 * B8inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B8inv, B8, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma WM_p0_eq : WM 1 0 1 0 1 0 = WM0_mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WM, WM0_mat]

private lemma WM_p1_eq : WM (3 / 5) (4 / 5) 0 1 1 0 = WM1_mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WM, WM1_mat] <;> norm_num

private lemma WM_p2_eq : WM 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) = WM2_mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [WM, WM2_mat] <;> norm_num

private lemma conj_WM0_aux : WM0_mat * B8 = B8 * SB0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B8, WM0_mat, SB0, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma conj_WM1_aux : WM1_mat * B8 = B8 * SB1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B8, WM1_mat, SB1, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma conj_WM2_aux : WM2_mat * B8 = B8 * SB2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B8, WM2_mat, SB2, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma conj_WM0 : B8inv * WM0_mat * B8 = SB0 := by
  rw [Matrix.mul_assoc, conj_WM0_aux, ← Matrix.mul_assoc, B8_inv_left, Matrix.one_mul]

private lemma conj_WM1 : B8inv * WM1_mat * B8 = SB1 := by
  rw [Matrix.mul_assoc, conj_WM1_aux, ← Matrix.mul_assoc, B8_inv_left, Matrix.one_mul]

private lemma conj_WM2 : B8inv * WM2_mat * B8 = SB2 := by
  rw [Matrix.mul_assoc, conj_WM2_aux, ← Matrix.mul_assoc, B8_inv_left, Matrix.one_mul]

private lemma entry_eq {A B : Matrix (Fin 8) (Fin 8) ℝ} (h : A = B) (i j : Fin 8) :
    A i j = B i j := congrFun (congrFun h i) j

private lemma SB_cross1 (N : Matrix (Fin 8) (Fin 8) ℝ) (h0 : N * SB0 = SB0 * N)
    (i j : Fin 8) (hi : i.val < 5) (hj : 5 ≤ j.val) : N i j = 0 := by
  have e := entry_eq h0 i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | (dsimp at *; simp [SB0, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith)

private lemma SB_cross2 (N : Matrix (Fin 8) (Fin 8) ℝ) (h0 : N * SB0 = SB0 * N)
    (i j : Fin 8) (hi : 5 ≤ i.val) (hj : j.val < 5) : N i j = 0 := by
  have e := entry_eq h0 i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | (dsimp at *; simp [SB0, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith)

private lemma SB_row0 (N : Matrix (Fin 8) (Fin 8) ℝ)
    (h0 : N * SB0 = SB0 * N) (h2 : N * SB2 = SB2 * N)
    (j : Fin 8) (hj1 : 1 ≤ j.val) (hj5 : j.val < 5) : N 0 j = 0 ∧ N j 0 = 0 := by
  have hcross1 := SB_cross1 N h0
  have hcross2 := SB_cross2 N h0
  have e1 := entry_eq h2 0 j
  have e2 := entry_eq h2 j 0
  fin_cases j <;>
    first
    | exact absurd hj1 (by decide)
    | exact absurd hj5 (by decide)
    | (dsimp at *; simp [SB2, Matrix.mul_apply, Fin.sum_univ_eight, hcross1, hcross2] at e1 e2
       exact ⟨by linarith, by linarith⟩)

private lemma SB_row1 (N : Matrix (Fin 8) (Fin 8) ℝ)
    (h0 : N * SB0 = SB0 * N) (h2 : N * SB2 = SB2 * N)
    (j : Fin 8) (hj2 : 2 ≤ j.val) (hj5 : j.val < 5) : N 1 j = 0 ∧ N j 1 = 0 := by
  have hcross1 := SB_cross1 N h0
  have hcross2 := SB_cross2 N h0
  have e1 := entry_eq h2 1 j
  have e2 := entry_eq h2 j 1
  fin_cases j <;>
    first
    | exact absurd hj2 (by decide)
    | exact absurd hj5 (by decide)
    | (dsimp at *; simp [SB2, Matrix.mul_apply, Fin.sum_univ_eight, hcross1, hcross2] at e1 e2
       exact ⟨by linarith, by linarith⟩)

/-- Any `8 × 8` matrix commuting with `SB0, SB1, SB2` is a scalar multiple of `1`. -/
private theorem SB_commutant_scalar (N : Matrix (Fin 8) (Fin 8) ℝ)
    (h0 : N * SB0 = SB0 * N) (h1 : N * SB1 = SB1 * N) (h2 : N * SB2 = SB2 * N) :
    ∃ c : ℝ, N = c • 1 := by
  have hcross1 := SB_cross1 N h0
  have hcross2 := SB_cross2 N h0
  have hrow0 := SB_row0 N h0 h2
  have hrow1 := SB_row1 N h0 h2
  have z01 : N 0 1 = 0 := (hrow0 1 (by decide) (by decide)).1
  have z02 : N 0 2 = 0 := (hrow0 2 (by decide) (by decide)).1
  have z03 : N 0 3 = 0 := (hrow0 3 (by decide) (by decide)).1
  have z04 : N 0 4 = 0 := (hrow0 4 (by decide) (by decide)).1
  have z10 : N 1 0 = 0 := (hrow0 1 (by decide) (by decide)).2
  have z20 : N 2 0 = 0 := (hrow0 2 (by decide) (by decide)).2
  have z30 : N 3 0 = 0 := (hrow0 3 (by decide) (by decide)).2
  have z40 : N 4 0 = 0 := (hrow0 4 (by decide) (by decide)).2
  have z12 : N 1 2 = 0 := (hrow1 2 (by decide) (by decide)).1
  have z13 : N 1 3 = 0 := (hrow1 3 (by decide) (by decide)).1
  have z14 : N 1 4 = 0 := (hrow1 4 (by decide) (by decide)).1
  have z21 : N 2 1 = 0 := (hrow1 2 (by decide) (by decide)).2
  have z31 : N 3 1 = 0 := (hrow1 3 (by decide) (by decide)).2
  have z41 : N 4 1 = 0 := (hrow1 4 (by decide) (by decide)).2
  have z24 : N 2 4 = 0 := by
    have e := entry_eq h1 2 6; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith
  have z23 : N 2 3 = 0 := by
    have e := entry_eq h1 2 7; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z20, z21]
  have z42 : N 4 2 = 0 := by
    have e := entry_eq h1 6 2; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith
  have z32 : N 3 2 = 0 := by
    have e := entry_eq h1 7 2; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z02, z12]
  have z75 : N 7 5 = 0 := by
    have e := entry_eq h1 3 5; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z30, z31]
  have z65 : N 6 5 = 0 := by
    have e := entry_eq h1 4 5; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z40, z41]
  have z57 : N 5 7 = 0 := by
    have e := entry_eq h1 5 3; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z03, z13]
  have z56 : N 5 6 = 0 := by
    have e := entry_eq h1 5 4; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z04, z14]
  have z67 : N 6 7 = 0 := by
    have e := entry_eq h1 6 0; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z40, z65]
  have z43 : N 4 3 = 0 := by
    have e := entry_eq h1 4 7; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z40, z41, z67]
  have d37 : N 3 3 = N 7 7 := by
    have e := entry_eq h1 3 7; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z30, z31]
  have d46 : N 4 4 = N 6 6 := by
    have e := entry_eq h1 4 6; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith
  have d50 : N 5 5 = N 0 0 := by
    have e := entry_eq h1 5 0; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z10, z57]
  have d10 : N 1 1 = N 0 0 := by
    have e := entry_eq h1 5 1; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z01, z57, d50]
  have d70 : N 7 7 = N 0 0 := by
    have e := entry_eq h1 7 0; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z10, z30, z75]
  have z34 : N 3 4 = 0 := by
    have e := entry_eq h2 5 4; simp [SB2, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z04, z14, z56]
  have z76 : N 7 6 = 0 := by
    have e := entry_eq h1 3 6; simp [SB1, Matrix.mul_apply, Fin.sum_univ_eight] at e; linarith [z34]
  have d60 : N 6 6 = N 0 0 := by
    have e := entry_eq h2 6 0; simp [SB2, Matrix.mul_apply, Fin.sum_univ_eight] at e
    have k60 := hcross2 6 0 (by decide) (by decide)
    linarith [z10, z20, z40, k60, z65, z67]
  have d26 : N 2 2 = N 6 6 := by
    have e := entry_eq h2 2 6; simp [SB2, Matrix.mul_apply, Fin.sum_univ_eight] at e
    linarith [z20, z21, z24]
  have d20 : N 2 2 = N 0 0 := d26.trans d60
  have d30 : N 3 3 = N 0 0 := d37.trans d70
  have d40 : N 4 4 = N 0 0 := d46.trans d60
  refine ⟨N 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    first
    | exact hcross1 _ _ (by decide) (by decide)
    | exact hcross2 _ _ (by decide) (by decide)
    | exact z01 | exact z02 | exact z03 | exact z04
    | exact z10 | exact z20 | exact z30 | exact z40
    | exact z12 | exact z13 | exact z14
    | exact z21 | exact z31 | exact z41
    | exact z23 | exact z24 | exact z32 | exact z34 | exact z42 | exact z43
    | exact z56 | exact z57 | exact z65 | exact z67 | exact z75 | exact z76
    | exact d10 | exact d20 | exact d30 | exact d40 | exact d50 | exact d60 | exact d70

private lemma reindex_Vs_sym (cx sx cy sy cz sz : ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e8 (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) =
      WM cx sx cy sy cz sz := by
  have h1 : Matrix.reindexAlgEquiv ℝ ℝ e8 (Vs cx sx cy sy cz sz) = V8 cx sx cy sy cz sz := by
    rw [Matrix.coe_reindexAlgEquiv]; exact Vs_V8 cx sx cy sy cz sz
  have h2 : Matrix.reindexAlgEquiv ℝ ℝ e8 (Vs cx sx cy sy cz sz)ᵀ = (V8 cx sx cy sy cz sz)ᵀ := by
    rw [Matrix.coe_reindexAlgEquiv, ← Matrix.transpose_reindex, Vs_V8]
  rw [map_add, h1, h2, st_W]

/-- Any `M : Matrix W8 W8 ℝ` commuting with `Vs + Vsᵀ` at `p₀, p₁, p₂` is `c • 1`. -/
theorem Vs_sym_commutant_scalar (M : Matrix W8 W8 ℝ)
    (h0 : M * (Vs 1 0 1 0 1 0 + (Vs 1 0 1 0 1 0)ᵀ) =
      (Vs 1 0 1 0 1 0 + (Vs 1 0 1 0 1 0)ᵀ) * M)
    (h1 : M * (Vs (3 / 5) (4 / 5) 0 1 1 0 + (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ) =
      (Vs (3 / 5) (4 / 5) 0 1 1 0 + (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ) * M)
    (h2 : M * (Vs 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) +
        (Vs 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5))ᵀ) =
      (Vs 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) +
        (Vs 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5))ᵀ) * M) :
    ∃ c : ℝ, M = c • 1 := by
  let φ : Matrix W8 W8 ℝ ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ := Matrix.reindexAlgEquiv ℝ ℝ e8
  have h0' : φ M * WM0_mat = WM0_mat * φ M := by
    have := congrArg φ h0
    simp only [map_mul] at this
    rwa [reindex_Vs_sym, WM_p0_eq] at this
  have h1' : φ M * WM1_mat = WM1_mat * φ M := by
    have := congrArg φ h1
    simp only [map_mul] at this
    rwa [reindex_Vs_sym, WM_p1_eq] at this
  have h2' : φ M * WM2_mat = WM2_mat * φ M := by
    have := congrArg φ h2
    simp only [map_mul] at this
    rwa [reindex_Vs_sym, WM_p2_eq] at this
  let N := B8inv * φ M * B8
  have conj_comm : ∀ W S : Matrix (Fin 8) (Fin 8) ℝ,
      B8inv * W * B8 = S → φ M * W = W * φ M → N * S = S * N := by
    intro W S hWS hMW
    rw [← hWS]
    calc N * (B8inv * W * B8)
        = B8inv * φ M * (B8 * B8inv) * W * B8 := by simp only [N, Matrix.mul_assoc]
      _ = B8inv * (φ M * W) * B8 := by rw [B8_inv_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B8inv * (W * φ M) * B8 := by rw [hMW]
      _ = B8inv * W * (B8 * B8inv) * φ M * B8 := by
            rw [B8_inv_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (B8inv * W * B8) * N := by simp only [N, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := SB_commutant_scalar N
    (conj_comm WM0_mat SB0 conj_WM0 h0')
    (conj_comm WM1_mat SB1 conj_WM1 h1')
    (conj_comm WM2_mat SB2 conj_WM2 h2')
  have hφM : φ M = c • 1 := by
    calc φ M = B8 * N * B8inv := by
          simp only [N, Matrix.mul_assoc, B8_inv_right, Matrix.mul_one]
          rw [← Matrix.mul_assoc, B8_inv_right, Matrix.one_mul]
      _ = B8 * (c • 1) * B8inv := by rw [hc]
      _ = c • 1 := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, B8_inv_right]
  refine ⟨c, ?_⟩
  apply φ.injective
  rw [hφM, map_smul, map_one]

/-! ### 5. Four-parameter reduction and exact block equations with `Wtick` -/

theorem commutant_four_param (X : Matrix P16 P16 ℝ)
    (h0 : X * (Utick 1 0 1 0 1 0 + (Utick 1 0 1 0 1 0)ᵀ) =
      (Utick 1 0 1 0 1 0 + (Utick 1 0 1 0 1 0)ᵀ) * X)
    (h1 : X * (Utick (3 / 5) (4 / 5) 0 1 1 0 + (Utick (3 / 5) (4 / 5) 0 1 1 0)ᵀ) =
      (Utick (3 / 5) (4 / 5) 0 1 1 0 + (Utick (3 / 5) (4 / 5) 0 1 1 0)ᵀ) * X)
    (h2 : X * (Utick 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) +
        (Utick 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5))ᵀ) =
      (Utick 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5) +
        (Utick 0 1 (3 / 5) (4 / 5) (3 / 5) (4 / 5))ᵀ) * X) :
    ∃ a b c d : ℝ, X = Matrix.fromBlocks (a • 1) (b • T1ᵀ) (c • T1) (d • 1) := by
  let X11 := X.toBlocks₁₁
  let X12 := X.toBlocks₁₂
  let X21 := X.toBlocks₂₁
  let X22 := X.toBlocks₂₂
  have hX : X = Matrix.fromBlocks X11 X12 X21 X22 := (Matrix.fromBlocks_toBlocks X).symm
  have step : ∀ {cx sx cy sy cz sz : ℝ},
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      X * (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) =
        (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) * X →
      let S := Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ
      X11 * S = S * X11 ∧ (X12 * T1) * S = S * (X12 * T1) ∧
      (T1ᵀ * X21) * S = S * (T1ᵀ * X21) ∧ (T1ᵀ * X22 * T1) * S = S * (T1ᵀ * X22 * T1) := by
    intro cx sx cy sy cz sz hx hy hz hUX
    have hU : Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ =
        Matrix.fromBlocks (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) 0 0
          (T1 * (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) * T1ᵀ) := by
      rw [← sym_VsR_eq hx hy hz]
      simp [Utick, pairU, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
    rw [hX, hU] at hUX
    exact commute_diag_blocks X11 X12 X21 X22 _ hUX
  have hn0 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hn1 : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hn2 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨h0_11, h0_12, h0_21, h0_22⟩ := step hn0 hn0 hn0 h0
  obtain ⟨h1_11, h1_12, h1_21, h1_22⟩ := step hn1 hn2 hn0 h1
  obtain ⟨h2_11, h2_12, h2_21, h2_22⟩ := step hn2 hn1 hn1 h2
  obtain ⟨a, ha⟩ := Vs_sym_commutant_scalar X11 h0_11 h1_11 h2_11
  obtain ⟨b, hb⟩ := Vs_sym_commutant_scalar (X12 * T1) h0_12 h1_12 h2_12
  obtain ⟨c, hc⟩ := Vs_sym_commutant_scalar (T1ᵀ * X21) h0_21 h1_21 h2_21
  obtain ⟨d, hd⟩ := Vs_sym_commutant_scalar (T1ᵀ * X22 * T1) h0_22 h1_22 h2_22
  obtain ⟨t1, t2⟩ := T1_orth
  have hX12 : X12 = b • T1ᵀ := by
    calc X12 = (X12 * T1) * T1ᵀ := by rw [Matrix.mul_assoc, t1, Matrix.mul_one]
      _ = (b • 1) * T1ᵀ := by rw [hb]
      _ = b • T1ᵀ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hX21 : X21 = c • T1 := by
    calc X21 = T1 * (T1ᵀ * X21) := by rw [← Matrix.mul_assoc, t1, Matrix.one_mul]
      _ = T1 * (c • 1) := by rw [hc]
      _ = c • T1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hX22 : X22 = d • 1 := by
    calc X22 = (T1 * T1ᵀ) * X22 * (T1 * T1ᵀ) := by rw [t1, Matrix.one_mul, Matrix.mul_one]
      _ = T1 * (T1ᵀ * X22 * T1) * T1ᵀ := by simp only [Matrix.mul_assoc]
      _ = T1 * (d • 1) * T1ᵀ := by rw [hd]
      _ = d • 1 := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, t1]
  exact ⟨a, b, c, d, by rw [hX, ha, hX12, hX21, hX22]⟩

private lemma Wtick_fromBlocks (m cx sx cy sy cz sz : ℝ) :
    Wtick m cx sx cy sy cz sz =
      Matrix.fromBlocks
        (Real.cos m • Vs cx sx cy sy cz sz)
        (Real.sin m • (T1ᵀ * VsR cx sx cy sy cz sz))
        (-(Real.sin m • (T1 * Vs cx sx cy sy cz sz)))
        (Real.cos m • VsR cx sx cy sy cz sz) := by
  have h1 : (1 : Matrix P16 P16 ℝ) = Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  unfold Wtick Wt Kp pairK Utick pairU
  rw [h1]
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, sub_eq_add_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    smul_zero, neg_zero, add_zero, zero_add, neg_neg, Matrix.one_mul, Matrix.smul_mul,
    Matrix.neg_mul, smul_neg]

private lemma VsR_mul_T1 {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    T1ᵀ * VsR cx sx cy sy cz sz * T1 = (Vs cx sx cy sy cz sz)ᵀ := by
  have hn : (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (cz ^ 2 + sz ^ 2) = 1 := by
    rw [hx, hy, hz]; norm_num
  have h := congrArg Matrix.transpose (backward_Vs_one cx sx cy sy cz sz hn)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
  obtain ⟨t1, t2⟩ := T1_orth
  calc T1ᵀ * VsR cx sx cy sy cz sz * T1
      = T1ᵀ * (T1 * ((Vs cx sx cy sy cz sz)ᵀ * T1ᵀ)) * T1 := by rw [h]
    _ = (T1ᵀ * T1) * (Vs cx sx cy sy cz sz)ᵀ * (T1ᵀ * T1) := by simp only [Matrix.mul_assoc]
    _ = (Vs cx sx cy sy cz sz)ᵀ := by rw [t2, Matrix.one_mul, Matrix.mul_one]

/-- Exact `8 × 8` block identities for `[fromBlocks (a•1) (b•T1ᵀ) (c•T1) (d•1), Wtick m] = 0`. -/
theorem four_param_comm_Wtick {m a b c d cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (h : Matrix.fromBlocks (a • 1) (b • T1ᵀ) (c • T1) (d • 1) * Wtick m cx sx cy sy cz sz =
      Wtick m cx sx cy sy cz sz * Matrix.fromBlocks (a • 1) (b • T1ᵀ) (c • T1) (d • 1)) :
    let V := Vs cx sx cy sy cz sz
    Real.sin m • (b • V + c • Vᵀ) = 0 ∧
    (b * Real.cos m + (a - d) * Real.sin m) • Vᵀ - (b * Real.cos m) • V = 0 ∧
    (c * Real.cos m + (a - d) * Real.sin m) • V - (c * Real.cos m) • Vᵀ = 0 := by
  intro V
  rw [Wtick_fromBlocks] at h
  simp only [Matrix.fromBlocks_multiply] at h
  have h11 := congrArg (fun M => Matrix.toBlocks₁₁ M) h
  have h12 := congrArg (fun M => Matrix.toBlocks₁₂ M) h
  have h21 := congrArg (fun M => Matrix.toBlocks₂₁ M) h
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁] at h11 h12 h21
  obtain ⟨t1, t2⟩ := T1_orth
  have hTR : T1ᵀ * VsR cx sx cy sy cz sz * T1 = Vᵀ := VsR_mul_T1 hx hy hz
  refine ⟨?_, ?_, ?_⟩
  · -- Top-left block
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, smul_smul] at h11
    rw [← Matrix.mul_assoc T1ᵀ T1, t2, Matrix.one_mul, hTR] at h11
    have h11' : (a * Real.cos m) • V - (b * Real.sin m) • V =
        (a * Real.cos m) • V + (c * Real.sin m) • Vᵀ := by
      calc (a * Real.cos m) • V - (b * Real.sin m) • V
          = (Real.cos m * a) • V + -((Real.sin m * b) • V) := by
            rw [mul_comm a (Real.cos m), mul_comm b (Real.sin m), sub_eq_add_neg]
        _ = (a * Real.cos m) • V + (c * Real.sin m) • Vᵀ := by rw [h11]
    calc Real.sin m • (b • V + c • Vᵀ)
        = (b * Real.sin m) • V + (c * Real.sin m) • Vᵀ := by
          rw [smul_add, smul_smul, smul_smul, mul_comm (Real.sin m) b, mul_comm (Real.sin m) c]
      _ = ((a * Real.cos m) • V + (c * Real.sin m) • Vᵀ) -
            ((a * Real.cos m) • V - (b * Real.sin m) • V) := by module
      _ = 0 := by rw [← h11', sub_self]
  · -- Top-right block multiplied on the right by T1
    have h12T := congrArg (fun M => M * T1) h12
    have h12T' : (a * Real.sin m) • Vᵀ + (b * Real.cos m) • Vᵀ =
        (b * Real.cos m) • V + (d * Real.sin m) • Vᵀ := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one] at h12T
      rw [hTR, Matrix.mul_assoc V T1ᵀ T1, t2, Matrix.mul_one,
        mul_comm (Real.sin m) a, mul_comm (Real.cos m) b] at h12T
      exact h12T
    calc (b * Real.cos m + (a - d) * Real.sin m) • Vᵀ - (b * Real.cos m) • V
        = ((a * Real.sin m) • Vᵀ + (b * Real.cos m) • Vᵀ) -
            ((b * Real.cos m) • V + (d * Real.sin m) • Vᵀ) := by module
      _ = 0 := by rw [h12T', sub_self]
  · -- Bottom-left block multiplied on the left by T1ᵀ
    have h21T := congrArg (fun M => T1ᵀ * M) h21
    have h21T' : (c * Real.cos m) • V - (d * Real.sin m) • V =
        -((a * Real.sin m) • V) + (c * Real.cos m) • Vᵀ := by
      simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        smul_neg, smul_smul, Matrix.one_mul, Matrix.mul_one] at h21T
      rw [← Matrix.mul_assoc T1ᵀ T1 V, t2, Matrix.one_mul,
        ← Matrix.mul_assoc T1ᵀ (VsR cx sx cy sy cz sz) T1, hTR,
        mul_comm (Real.cos m) c, mul_comm (Real.sin m) d] at h21T
      simpa only [sub_eq_add_neg] using h21T
    calc (c * Real.cos m + (a - d) * Real.sin m) • V - (c * Real.cos m) • Vᵀ
        = ((c * Real.cos m) • V - (d * Real.sin m) • V) -
            (-((a * Real.sin m) • V) + (c * Real.cos m) • Vᵀ) := by module
      _ = 0 := by rw [h21T', sub_self]

private lemma Vs_p0_symm : (Vs 1 0 1 0 1 0)ᵀ = Vs 1 0 1 0 1 0 := by
  let φ : Matrix W8 W8 ℝ ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ := Matrix.reindexAlgEquiv ℝ ℝ e8
  apply φ.injective
  have h1 : φ (Vs 1 0 1 0 1 0) = V8 1 0 1 0 1 0 := Vs_V8 1 0 1 0 1 0
  have h2 : φ (Vs 1 0 1 0 1 0)ᵀ = (V8 1 0 1 0 1 0)ᵀ := by
    simp only [φ, Matrix.coe_reindexAlgEquiv, ← Matrix.transpose_reindex, Vs_V8]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V8]

private lemma Vs_p0_00 : Vs 1 0 1 0 1 0 (Sum.inl 0) (Sum.inl 0) = 1 / 4 := by
  have h := congrFun (congrFun (Vs_V8 1 0 1 0 1 0) 0) 0
  have he0 : e8.symm 0 = Sum.inl 0 := rfl
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, he0] at h
  rw [h]
  simp [V8]

private lemma Vs_p1_skew_01 :
    Vs (3 / 5) (4 / 5) 0 1 1 0 (Sum.inl 0) (Sum.inl 1) -
      (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ (Sum.inl 0) (Sum.inl 1) = 3 / 10 := by
  have h01 := congrFun (congrFun (Vs_V8 (3 / 5) (4 / 5) 0 1 1 0) 0) 1
  have h10 := congrFun (congrFun (Vs_V8 (3 / 5) (4 / 5) 0 1 1 0) 1) 0
  have he0 : e8.symm 0 = Sum.inl 0 := rfl
  have he1 : e8.symm 1 = Sum.inl 1 := rfl
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1] at h01 h10
  rw [Matrix.transpose_apply, h01, h10]
  simp [V8]
  norm_num

/-! ### 6. Regimes: generic `m`, massless `sin m = 0`, and pure mass-flip `cos m = 0` -/

/-- **Generic mass (`cos m ≠ 0 ∧ sin m ≠ 0`)**: any real `16 × 16` matrix commuting with
`Wtick m` at the three explicit momenta `k₀, k₁, k₂` is a scalar multiple of the identity. -/
theorem pair_commutant_generic {m : ℝ} (hcos : Real.cos m ≠ 0) (hsin : Real.sin m ≠ 0)
    (Q : Matrix P16 P16 ℝ)
    (hk0 : Q * WtickAt m k0 = WtickAt m k0 * Q)
    (hk1 : Q * WtickAt m k1 = WtickAt m k1 * Q)
    (hk2 : Q * WtickAt m k2 = WtickAt m k2 * Q) :
    ∃ c : ℝ, Q = c • 1 := by
  rw [WtickAt_k0] at hk0
  rw [WtickAt_k1] at hk1
  rw [WtickAt_k2] at hk2
  have hn0 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hn1 : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hn2 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨a, b, c, d, hQ⟩ := commutant_four_param Q
    (commute_Usym_of_commute_Wtick hn0 hn0 hn0 hcos Q hk0)
    (commute_Usym_of_commute_Wtick hn1 hn2 hn0 hcos Q hk1)
    (commute_Usym_of_commute_Wtick hn2 hn1 hn1 hcos Q hk2)
  rw [hQ] at hk0 hk1
  obtain ⟨e0_1, e0_2, _⟩ := four_param_comm_Wtick hn0 hn0 hn0 hk0
  obtain ⟨e1_1, _, _⟩ := four_param_comm_Wtick hn1 hn2 hn0 hk1
  rw [Vs_p0_symm] at e0_1 e0_2
  -- From e0_1 at (inl 0, inl 0): sin m * ((b + c) * (1/4)) = 0
  have hbc : b + c = 0 := by
    have h00 := congrFun (congrFun e0_1 (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, Vs_p0_00] at h00
    have : Real.sin m * (b + c) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hsin
  -- From e0_2 at (inl 0, inl 0): -((a - d) * sin m) * (1/4) = 0
  have had : a = d := by
    have h00 := congrFun (congrFun e0_2 (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul, Vs_p0_00] at h00
    have : Real.sin m * (a - d) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsin)
  -- From e1_1 at (inl 0, inl 1), substituting c = -b: sin m * b * (3/10) = 0
  have hb0 : b = 0 := by
    have hc_eq : c = -b := by linarith
    have h01 := congrFun (congrFun e1_1 (Sum.inl 0)) (Sum.inl 1)
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, hc_eq] at h01
    have hsub := Vs_p1_skew_01
    have h01' : Real.sin m * (b * (Vs (3 / 5) (4 / 5) 0 1 1 0 (Sum.inl 0) (Sum.inl 1) -
        (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ (Sum.inl 0) (Sum.inl 1))) = 0 := by
      linarith
    rw [hsub] at h01'
    have : Real.sin m * b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hsin
  have hc0 : c = 0 := by linarith
  refine ⟨a, ?_⟩
  rw [hQ, had, hb0, hc0, zero_smul, zero_smul]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

/-- Complexification of the generic-mass theorem: any `16 × 16` complex matrix commuting with
`cM (WtickAt m k)` at `k₀, k₁, k₂` is a complex scalar multiple of `1`. -/
theorem pair_commutant_generic_complex {m : ℝ} (hcos : Real.cos m ≠ 0) (hsin : Real.sin m ≠ 0)
    (Q : Matrix P16 P16 ℂ)
    (hk0 : Q * cM (WtickAt m k0) = cM (WtickAt m k0) * Q)
    (hk1 : Q * cM (WtickAt m k1) = cM (WtickAt m k1) * Q)
    (hk2 : Q * cM (WtickAt m k2) = cM (WtickAt m k2) * Q) :
    ∃ c : ℂ, Q = c • 1 := by
  let Qre : Matrix P16 P16 ℝ := Q.map Complex.re
  let Qim : Matrix P16 P16 ℝ := Q.map Complex.im
  have hQ_split : Q = cM Qre + Complex.I • cM Qim := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, cM, Qre, Qim, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im (Q i j)).symm
  have comm_split : ∀ W : Matrix P16 P16 ℝ, Q * cM W = cM W * Q →
      Qre * W = W * Qre ∧ Qim * W = W * Qim := by
    intro W hQW
    constructor <;> ext i j <;> have e := congrFun (congrFun hQW i) j
    · have ere := congrArg Complex.re e
      simpa [Qre, cM, Matrix.mul_apply, Complex.re_sum, Complex.mul_re] using ere
    · have eim := congrArg Complex.im e
      simpa [Qim, cM, Matrix.mul_apply, Complex.im_sum, Complex.mul_im] using eim
  obtain ⟨cre, hre⟩ := pair_commutant_generic hcos hsin Qre
    (comm_split _ hk0).1 (comm_split _ hk1).1 (comm_split _ hk2).1
  obtain ⟨cim, him⟩ := pair_commutant_generic hcos hsin Qim
    (comm_split _ hk0).2 (comm_split _ hk1).2 (comm_split _ hk2).2
  refine ⟨(cre : ℂ) + Complex.I * (cim : ℂ), ?_⟩
  rw [hQ_split, hre, him]
  ext i j
  by_cases hij : i = j <;> simp [cM, hij]

/-- **Massless case (`sin m = 0`)**: the commutant at `k₀, k₁, k₂` (and at all momenta) is
exactly the 2-dimensional plane `span {1, pairZ}`. -/
theorem pair_commutant_sin_zero {m : ℝ} (hsin : Real.sin m = 0) (Q : Matrix P16 P16 ℝ) :
    (Q * WtickAt m k0 = WtickAt m k0 * Q ∧
      Q * WtickAt m k1 = WtickAt m k1 * Q ∧
      Q * WtickAt m k2 = WtickAt m k2 * Q) ↔
    ∃ a b : ℝ, Q = a • 1 + b • (pairZ : Matrix P16 P16 ℝ) := by
  have hcos : Real.cos m ≠ 0 := by
    intro hc
    have h1 := Real.cos_sq_add_sin_sq m
    rw [hc, hsin] at h1
    norm_num at h1
  constructor
  · rintro ⟨hk0, hk1, hk2⟩
    rw [WtickAt_k0] at hk0
    rw [WtickAt_k1] at hk1
    rw [WtickAt_k2] at hk2
    have hn0 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hn1 : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
    have hn2 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
    obtain ⟨a, b, c, d, hQ⟩ := commutant_four_param Q
      (commute_Usym_of_commute_Wtick hn0 hn0 hn0 hcos Q hk0)
      (commute_Usym_of_commute_Wtick hn1 hn2 hn0 hcos Q hk1)
      (commute_Usym_of_commute_Wtick hn2 hn1 hn1 hcos Q hk2)
    rw [hQ] at hk1
    obtain ⟨_, e1_2, e1_3⟩ := four_param_comm_Wtick hn1 hn2 hn0 hk1
    rw [hsin] at e1_2 e1_3
    have hb0 : b = 0 := by
      have h01 := congrFun (congrFun e1_2 (Sum.inl 0)) (Sum.inl 1)
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        mul_zero] at h01
      have hsub := Vs_p1_skew_01
      have h01' : Real.cos m * (b * (Vs (3 / 5) (4 / 5) 0 1 1 0 (Sum.inl 0) (Sum.inl 1) -
          (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ (Sum.inl 0) (Sum.inl 1))) = 0 := by
        linarith
      rw [hsub] at h01'
      have : Real.cos m * b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcos
    have hc0 : c = 0 := by
      have h01 := congrFun (congrFun e1_3 (Sum.inl 0)) (Sum.inl 1)
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        mul_zero] at h01
      have hsub := Vs_p1_skew_01
      have h01' : Real.cos m * (c * (Vs (3 / 5) (4 / 5) 0 1 1 0 (Sum.inl 0) (Sum.inl 1) -
          (Vs (3 / 5) (4 / 5) 0 1 1 0)ᵀ (Sum.inl 0) (Sum.inl 1))) = 0 := by
        linarith
      rw [hsub] at h01'
      have : Real.cos m * c = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcos
    refine ⟨(a + d) / 2, (a - d) / 2, ?_⟩
    rw [hQ, hb0, hc0, zero_smul, zero_smul]
    simp only [pairZ, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      Matrix.fromBlocks_neg, smul_neg, smul_zero, add_zero, sub_zero,
      ← add_smul, ← sub_eq_add_neg, ← sub_smul]
    rw [show (a + d) / 2 + (a - d) / 2 = a by ring,
      show (a + d) / 2 - (a - d) / 2 = d by ring]
  · rintro ⟨a, b, rfl⟩
    have comm_all : ∀ cx sx cy sy cz sz : ℝ,
        (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * Wtick m cx sx cy sy cz sz =
          Wtick m cx sx cy sy cz sz * (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) := by
      intro cx sx cy sy cz sz
      have hW : Wtick m cx sx cy sy cz sz = Real.cos m • Utick cx sx cy sy cz sz := by
        simp [Wtick, Wt, hsin]
      have hZU : (pairZ : Matrix P16 P16 ℝ) * Utick cx sx cy sy cz sz =
          Utick cx sx cy sy cz sz * pairZ := by
        simp [pairZ, Utick, pairU, Matrix.fromBlocks_multiply]
      rw [hW]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZU, smul_add, smul_smul, mul_comm (Real.cos m)]
    exact ⟨comm_all _ _ _ _ _ _, comm_all _ _ _ _ _ _, comm_all _ _ _ _ _ _⟩

/-- Even at `sin m = 0`, any matrix in `span{1, pairZ}` satisfies neither `Q ≠ 0 ∧ Qᵀ = -Q`
nor `Q * Q = -1`. -/
theorem span_one_pairZ_no_skew_no_sq (a b : ℝ) :
    ((a • (1 : Matrix P16 P16 ℝ) + b • pairZ)ᵀ = -(a • 1 + b • pairZ) →
      a • (1 : Matrix P16 P16 ℝ) + b • pairZ = 0) ∧
    (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * (a • 1 + b • pairZ) ≠ -1 := by
  have hsym : (a • (1 : Matrix P16 P16 ℝ) + b • pairZ)ᵀ = a • 1 + b • pairZ := by
    simp [pairZ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one]
  constructor
  · intro hsk
    rw [hsym] at hsk
    have e := congrFun (congrFun hsk (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl 0))
    have e' := congrFun (congrFun hsk (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inl 0))
    simp [pairZ] at e e'
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    rw [ha, hb]; simp
  · intro hsq
    have hZZ : (pairZ : Matrix P16 P16 ℝ) * pairZ = 1 := by
      simp [pairZ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hsq' : (a ^ 2 + b ^ 2) • (1 : Matrix P16 P16 ℝ) + (2 * a * b) • pairZ = -1 := by
      calc (a ^ 2 + b ^ 2) • (1 : Matrix P16 P16 ℝ) + (2 * a * b) • pairZ
          = (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * (a • 1 + b • pairZ) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, hZZ, sq]
            module
        _ = -1 := hsq
    have e := congrFun (congrFun hsq' (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl 0))
    simp [pairZ] at e
    nlinarith [sq_nonneg (a + b)]

/-- Also for `sin m = 0`, `a • 1 + b • pairZ` commutes with `Wtick m` at ALL momenta. -/
theorem span_one_pairZ_comm_all {m : ℝ} (hsin : Real.sin m = 0) (a b : ℝ)
    (cx sx cy sy cz sz : ℝ) :
    (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * Wtick m cx sx cy sy cz sz =
      Wtick m cx sx cy sy cz sz * (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) := by
  have hW : Wtick m cx sx cy sy cz sz = Real.cos m • Utick cx sx cy sy cz sz := by
    simp [Wtick, Wt, hsin]
  have hZU : (pairZ : Matrix P16 P16 ℝ) * Utick cx sx cy sy cz sz =
      Utick cx sx cy sy cz sz * pairZ := by
    simp [pairZ, Utick, pairU, Matrix.fromBlocks_multiply]
  rw [hW]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hZU, smul_add, smul_smul, mul_comm (Real.cos m)]

/-! ### 7. Pure mass-flip `cos m = 0`: the 8-dimensional commutant from `Rx, Ry, Rz` -/

/-- `U0_8 = Rev * S8` (the `8 × 8` rest tick on one hand). -/
def U0_8 : Matrix W8 W8 ℝ := Rev * S8

/-- The `8`-parameter family of `16 × 16` matrices commuting with `Wtick m` at ALL momenta when
`cos m = 0`, built from `Q1, Q2 : M4`. -/
def M_cos0 (Q1 Q2 : M4) : Matrix P16 P16 ℝ :=
  let A := S8 * D2 Q1 Q2 * S8
  pairU A (T1 * U0_8 * A * U0_8ᵀ * T1ᵀ)

private lemma U0_8_orth : U0_8 * U0_8ᵀ = 1 ∧ U0_8ᵀ * U0_8 = 1 := by
  unfold U0_8
  rw [Matrix.transpose_mul, Rev_transpose, S8_symm]
  constructor
  · calc (Rev * S8) * (S8 * Rev) = Rev * (S8 * S8) * Rev := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S8_sq, Matrix.mul_one, Rev_sq]
  · calc (S8 * Rev) * (Rev * S8) = S8 * (Rev * Rev) * S8 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Rev_sq, Matrix.mul_one, S8_sq]

/-- Any `M4` commuting with `Lx, Ly, Lz` commutes with `Fx, Fy, Fz`, hence with `A` and `B`. -/
private lemma M4_comm_AB (Q : M4)
    (hx : Q * Lx = Lx * Q) (hy : Q * Ly = Ly * Q) (hz : Q * Lz = Lz * Q)
    (cx sx cy sy cz sz : ℝ) :
    Q * A cx sx cy sy cz sz = A cx sx cy sy cz sz * Q ∧
    Q * B cx sx cy sy cz sz = B cx sx cy sy cz sz * Q := by
  have hf : ∀ (X : M4) (c s : ℝ), Q * X = X * Q →
      Q * (c • (1 : M4) - s • X) = (c • (1 : M4) - s • X) * Q := by
    intro X c s hX
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hX]
  have hFx : Q * Fx cx sx = Fx cx sx * Q := hf Lx cx sx hx
  have hFy : Q * Fy cy sy = Fy cy sy * Q := hf Ly cy sy hy
  have hFz : Q * Fz cz sz = Fz cz sz * Q := hf Lz cz sz hz
  constructor
  · unfold A
    calc Q * (Fz cz sz * Fy cy sy * Fx cx sx)
        = (Q * Fz cz sz) * Fy cy sy * Fx cx sx := by simp only [Matrix.mul_assoc]
      _ = Fz cz sz * (Q * Fy cy sy) * Fx cx sx := by rw [hFz]; simp only [Matrix.mul_assoc]
      _ = Fz cz sz * Fy cy sy * (Q * Fx cx sx) := by rw [hFy]; simp only [Matrix.mul_assoc]
      _ = (Fz cz sz * Fy cy sy * Fx cx sx) * Q := by rw [hFx]; simp only [Matrix.mul_assoc]
  · unfold B
    calc Q * (Fx cx sx * Fy cy sy * Fz cz sz)
        = (Q * Fx cx sx) * Fy cy sy * Fz cz sz := by simp only [Matrix.mul_assoc]
      _ = Fx cx sx * (Q * Fy cy sy) * Fz cz sz := by rw [hFx]; simp only [Matrix.mul_assoc]
      _ = Fx cx sx * Fy cy sy * (Q * Fz cz sz) := by rw [hFy]; simp only [Matrix.mul_assoc]
      _ = (Fx cx sx * Fy cy sy * Fz cz sz) * Q := by rw [hFz]; simp only [Matrix.mul_assoc]

/-- Any linear combination `a • 1 + b • Rx + c • Ry + d • Rz` commutes with `Lx, Ly, Lz`. -/
def Rquat (a b c d : ℝ) : M4 := a • 1 + b • Rx + c • Ry + d • Rz

private lemma Rquat_comm_L (a b c d : ℝ) :
    Rquat a b c d * Lx = Lx * Rquat a b c d ∧
    Rquat a b c d * Ly = Ly * Rquat a b c d ∧
    Rquat a b c d * Lz = Lz * Rquat a b c d := by
  obtain ⟨⟨lxrx, lxry, lxrz⟩, ⟨lyrx, lyry, lyrz⟩, ⟨lzrx, lzry, lzrz⟩⟩ := L_R_comm
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold Rquat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, lxrx, lxry, lxrz, lyrx, lyry, lyrz, lzrx, lzry, lzrz]

/-- At `cos m = 0`, every `M_cos0 (Rquat ...) (Rquat ...)` commutes with `Wtick m` at ALL momenta. -/
theorem M_cos0_comm_all {m : ℝ} (hcos : Real.cos m = 0)
    (a1 b1 c1 d1 a2 b2 c2 d2 : ℝ) (cx sx cy sy cz sz : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) * Wtick m cx sx cy sy cz sz =
      Wtick m cx sx cy sy cz sz * M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) := by
  set Q1 := Rquat a1 b1 c1 d1
  set Q2 := Rquat a2 b2 c2 d2
  set A_hand := S8 * D2 Q1 Q2 * S8
  set V := Vs cx sx cy sy cz sz
  have hQ1L := Rquat_comm_L a1 b1 c1 d1
  have hQ2L := Rquat_comm_L a2 b2 c2 d2
  have h1 := M4_comm_AB Q1 hQ1L.1 hQ1L.2.1 hQ1L.2.2 cx sx cy sy cz sz
  have h2 := M4_comm_AB Q2 hQ2L.1 hQ2L.2.1 hQ2L.2.2 cx sx cy sy cz sz
  have h1neg := M4_comm_AB Q1 hQ1L.1 hQ1L.2.1 hQ1L.2.2 cx (-sx) cy (-sy) cz (-sz)
  have h2neg := M4_comm_AB Q2 hQ2L.1 hQ2L.2.1 hQ2L.2.2 cx (-sx) cy (-sy) cz (-sz)
  have hUV : U0_8ᵀ * V = S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
    unfold U0_8 V Vs
    rw [Matrix.transpose_mul, Rev_transpose, S8_symm]
    calc S8 * Rev * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)
        = S8 * (Rev * Rev) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
          simp only [Matrix.mul_assoc]
      _ = S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
          rw [Rev_sq, Matrix.mul_one]
  have hA_comm : A_hand * (U0_8ᵀ * V) = (U0_8ᵀ * V) * A_hand := by
    rw [hUV]
    have hD : D2 Q1 Q2 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) =
        D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * D2 Q1 Q2 := by
      rw [D2_mul, D2_mul, h1.1, h2.2]
    calc (S8 * D2 Q1 Q2 * S8) * (S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)
        = S8 * D2 Q1 Q2 * (S8 * S8) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
          simp only [Matrix.mul_assoc]
      _ = S8 * (D2 Q1 Q2 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S8 * (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * D2 Q1 Q2) * S8 := by rw [hD]
      _ = S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * S8) * D2 Q1 Q2 * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) * (S8 * D2 Q1 Q2 * S8) := by
          simp only [Matrix.mul_assoc]
  have hVtU : Vᵀ * U0_8 = S8 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * S8 := by
    have hVt := congrArg Matrix.transpose hUV
    have eA : (A cx sx cy sy cz sz)ᵀ = B cx (-sx) cy (-sy) cz (-sz) := by
      rw [B_eq_AT]; simp
    have eB : (B cx sx cy sy cz sz)ᵀ = A cx (-sx) cy (-sy) cz (-sz) := by
      rw [A_eq_BT]; simp
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, S8_symm, D2_transpose,
      eA, eB] at hVt
    simpa only [Matrix.mul_assoc] using hVt
  have hA_comm_T : A_hand * (Vᵀ * U0_8) = (Vᵀ * U0_8) * A_hand := by
    rw [hVtU]
    have hD : D2 Q1 Q2 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) =
        D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * D2 Q1 Q2 := by
      rw [D2_mul, D2_mul, h1neg.2, h2neg.1]
    calc (S8 * D2 Q1 Q2 * S8) *
          (S8 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * S8)
        = S8 * D2 Q1 Q2 * (S8 * S8) *
            D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * S8 := by
          simp only [Matrix.mul_assoc]
      _ = S8 * (D2 Q1 Q2 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz))) * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S8 * (D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * D2 Q1 Q2) * S8 := by
          rw [hD]
      _ = S8 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * (S8 * S8) *
            D2 Q1 Q2 * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S8 * D2 (B cx (-sx) cy (-sy) cz (-sz)) (A cx (-sx) cy (-sy) cz (-sz)) * S8) *
            (S8 * D2 Q1 Q2 * S8) := by
          simp only [Matrix.mul_assoc]
  obtain ⟨u1, u2⟩ := U0_8_orth
  obtain ⟨t1, t2⟩ := T1_orth
  have hTR : T1ᵀ * VsR cx sx cy sy cz sz = Vᵀ * T1ᵀ := by
    calc T1ᵀ * VsR cx sx cy sy cz sz
        = (T1ᵀ * VsR cx sx cy sy cz sz * T1) * T1ᵀ := by rw [Matrix.mul_assoc, t1, Matrix.mul_one]
      _ = Vᵀ * T1ᵀ := by rw [VsR_mul_T1 hx hy hz]
  have hbot : (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ) * (T1 * V) = (T1 * V) * A_hand := by
    calc (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ) * (T1 * V)
        = T1 * U0_8 * A_hand * U0_8ᵀ * (T1ᵀ * T1) * V := by simp only [Matrix.mul_assoc]
      _ = T1 * U0_8 * (A_hand * (U0_8ᵀ * V)) := by rw [t2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T1 * (U0_8 * U0_8ᵀ) * V * A_hand := by rw [hA_comm]; simp only [Matrix.mul_assoc]
      _ = (T1 * V) * A_hand := by rw [u1, Matrix.mul_one]
  have htop : A_hand * (Vᵀ * T1ᵀ) = (Vᵀ * T1ᵀ) * (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ) := by
    calc A_hand * (Vᵀ * T1ᵀ)
        = A_hand * (Vᵀ * (U0_8 * U0_8ᵀ) * T1ᵀ) := by rw [u1, Matrix.mul_one]
      _ = (A_hand * (Vᵀ * U0_8)) * U0_8ᵀ * T1ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * U0_8 * A_hand) * U0_8ᵀ * T1ᵀ := by rw [hA_comm_T]
      _ = Vᵀ * (T1ᵀ * T1) * U0_8 * A_hand * U0_8ᵀ * T1ᵀ := by
          rw [t2, Matrix.mul_one]
      _ = (Vᵀ * T1ᵀ) * (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ) := by simp only [Matrix.mul_assoc]
  rw [Wtick_fromBlocks, hcos]
  simp only [zero_smul, M_cos0, pairU]
  change Matrix.fromBlocks A_hand 0 0 (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ) *
      Matrix.fromBlocks 0 (Real.sin m • (T1ᵀ * VsR cx sx cy sy cz sz))
        (-(Real.sin m • (T1 * V))) 0 =
    Matrix.fromBlocks 0 (Real.sin m • (T1ᵀ * VsR cx sx cy sy cz sz))
        (-(Real.sin m • (T1 * V))) 0 *
      Matrix.fromBlocks A_hand 0 0 (T1 * U0_8 * A_hand * U0_8ᵀ * T1ᵀ)
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, smul_zero, neg_zero,
    add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul, hTR, htop, hbot]

/-- Explicit real skew-symmetric square root of `-1` commuting with `Wtick m` at ALL momenta
when `cos m = 0`. -/
theorem M_cos0_Rx_skew_sq {m : ℝ} (hcos : Real.cos m = 0) :
    let Q := M_cos0 (Rquat 0 1 0 0) (Rquat 0 1 0 0)
    Qᵀ = -Q ∧ Q * Q = -1 ∧
    (∀ cx sx cy sy cz sz : ℝ, cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      Q * Wtick m cx sx cy sy cz sz = Wtick m cx sx cy sy cz sz * Q) := by
  intro Q
  have hQ_eq : Rquat 0 1 0 0 = Rx := by simp [Rquat]
  have hA_sq : (S8 * D2 Rx Rx * S8) * (S8 * D2 Rx Rx * S8) = -1 := by
    calc (S8 * D2 Rx Rx * S8) * (S8 * D2 Rx Rx * S8)
        = S8 * D2 Rx Rx * (S8 * S8) * D2 Rx Rx * S8 := by simp only [Matrix.mul_assoc]
      _ = S8 * D2 (Rx * Rx) (Rx * Rx) * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc, D2_mul]
      _ = S8 * (-1) * S8 := by
          rw [R_sq.1]
          have : D2 (-1 : M4) (-1 : M4) = -1 := by
            unfold D2; rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp
          rw [this]
      _ = -1 := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, S8_sq]
  have hA_t : (S8 * D2 Rx Rx * S8)ᵀ = -(S8 * D2 Rx Rx * S8) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, S8_symm, D2_transpose, Rt.1]
    have : D2 (-Rx) (-Rx) = -D2 Rx Rx := by unfold D2; rw [Matrix.fromBlocks_neg]; simp
    rw [this, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  obtain ⟨u1, u2⟩ := U0_8_orth
  obtain ⟨t1, t2⟩ := T1_orth
  refine ⟨?_, ?_, fun cx sx cy sy cz sz hx hy hz => M_cos0_comm_all hcos 0 1 0 0 0 1 0 0 cx sx cy sy cz sz hx hy hz⟩
  · simp only [Q, M_cos0, hQ_eq, pairU, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
      transpose_zero, neg_zero]
    have hB_t : (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ)ᵀ =
        -(T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ) := by
      calc (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ)ᵀ
          = T1 * U0_8 * (S8 * D2 Rx Rx * S8)ᵀ * U0_8ᵀ * T1ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = -(T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ) := by
            rw [hA_t]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hA_t, hB_t]
  · simp only [Q, M_cos0, hQ_eq, pairU, Matrix.fromBlocks_multiply]
    have hB_sq : (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ) *
        (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ) = -1 := by
      calc (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ) *
            (T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ)
          = T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * (T1ᵀ * T1) * U0_8 *
              (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ := by simp only [Matrix.mul_assoc]
        _ = T1 * U0_8 * ((S8 * D2 Rx Rx * S8) * (S8 * D2 Rx Rx * S8)) * U0_8ᵀ * T1ᵀ := by
            rw [t2, Matrix.mul_one]
            calc T1 * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * U0_8 * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ
                = T1 * U0_8 * (S8 * D2 Rx Rx * S8) * (U0_8ᵀ * U0_8) * (S8 * D2 Rx Rx * S8) * U0_8ᵀ * T1ᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = T1 * U0_8 * ((S8 * D2 Rx Rx * S8) * (S8 * D2 Rx Rx * S8)) * U0_8ᵀ * T1ᵀ := by
                  rw [u2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = -1 := by
            rw [hA_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc,
              u1, Matrix.mul_one, Matrix.neg_mul, t1]
    rw [hA_sq, hB_sq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]

/-- The 8 basis matrices of `M_cos0` (`(1,0), (Rx,0), (Ry,0), (Rz,0), (0,1), (0,Rx), (0,Ry), (0,Rz)`)
are linearly independent over `ℝ`. -/
theorem M_cos0_eight_linIndep :
    LinearIndependent ℝ ![
      M_cos0 1 0, M_cos0 Rx 0, M_cos0 Ry 0, M_cos0 Rz 0,
      M_cos0 0 1, M_cos0 0 Rx, M_cos0 0 Ry, M_cos0 0 Rz] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_eight] at hc
  have hS8 : S8 * D2 (c 0 • (1 : M4) + c 1 • Rx + c 2 • Ry + c 3 • Rz)
      (c 4 • (1 : M4) + c 5 • Rx + c 6 • Ry + c 7 • Rz) * S8 = 0 := by
    have hD_smul : ∀ (r : ℝ) (X Y : M4), r • D2 X Y = D2 (r • X) (r • Y) := by
      intro r X Y; simp [D2, Matrix.fromBlocks_smul]
    have pull : ∀ (r : ℝ) (X Y : M4),
        r • (S8 * D2 X Y * S8) = S8 * D2 (r • X) (r • Y) * S8 := by
      intro r X Y
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hD_smul]
    have hblk : c 0 • (S8 * D2 1 0 * S8) + c 1 • (S8 * D2 Rx 0 * S8) +
        c 2 • (S8 * D2 Ry 0 * S8) + c 3 • (S8 * D2 Rz 0 * S8) +
        c 4 • (S8 * D2 0 1 * S8) + c 5 • (S8 * D2 0 Rx * S8) +
        c 6 • (S8 * D2 0 Ry * S8) + c 7 • (S8 * D2 0 Rz * S8) = 0 := by
      ext a b
      have := congrFun (congrFun hc (Sum.inl a)) (Sum.inl b)
      simpa [M_cos0, pairU, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, add_assoc] using this
    simp only [pull, smul_zero] at hblk
    have hsum : D2 (c 0 • (1 : M4) + c 1 • Rx + c 2 • Ry + c 3 • Rz)
        (c 4 • (1 : M4) + c 5 • Rx + c 6 • Ry + c 7 • Rz) =
        D2 (c 0 • 1) 0 + D2 (c 1 • Rx) 0 + D2 (c 2 • Ry) 0 + D2 (c 3 • Rz) 0 +
        D2 0 (c 4 • 1) + D2 0 (c 5 • Rx) + D2 0 (c 6 • Ry) + D2 0 (c 7 • Rz) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [D2, add_assoc]
    rw [hsum]
    simpa only [Matrix.mul_add, Matrix.add_mul, add_assoc] using hblk
  have hD0 : D2 (c 0 • (1 : M4) + c 1 • Rx + c 2 • Ry + c 3 • Rz)
      (c 4 • (1 : M4) + c 5 • Rx + c 6 • Ry + c 7 • Rz) = 0 := by
    calc D2 (c 0 • 1 + c 1 • Rx + c 2 • Ry + c 3 • Rz)
          (c 4 • 1 + c 5 • Rx + c 6 • Ry + c 7 • Rz)
        = S8 * (S8 * D2 (c 0 • 1 + c 1 • Rx + c 2 • Ry + c 3 • Rz)
            (c 4 • 1 + c 5 • Rx + c 6 • Ry + c 7 • Rz) * S8) * S8 := by
          simp only [Matrix.mul_assoc, S8_sq, Matrix.mul_one]
          rw [← Matrix.mul_assoc, S8_sq, Matrix.one_mul]
      _ = 0 := by rw [hS8, Matrix.mul_zero, Matrix.zero_mul]
  have hL : c 0 • (1 : M4) + c 1 • Rx + c 2 • Ry + c 3 • Rz = 0 := by
    ext i j
    have := congrFun (congrFun hD0 (Sum.inl i)) (Sum.inl j)
    simpa [D2] using this
  have hR : c 4 • (1 : M4) + c 5 • Rx + c 6 • Ry + c 7 • Rz = 0 := by
    ext i j
    have := congrFun (congrFun hD0 (Sum.inr i)) (Sum.inr j)
    simpa [D2] using this
  have extract4 : ∀ x0 x1 x2 x3 : ℝ,
      x0 • (1 : M4) + x1 • Rx + x2 • Ry + x3 • Rz = 0 →
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
    intro x0 x1 x2 x3 hM
    have e00 := congrFun (congrFun hM 0) 0
    have e01 := congrFun (congrFun hM 0) 1
    have e02 := congrFun (congrFun hM 0) 2
    have e03 := congrFun (congrFun hM 0) 3
    simp [Rx, Ry, Rz] at e00 e01 e02 e03
    exact ⟨e00, by linarith, by linarith, by linarith⟩
  obtain ⟨h0, h1, h2, h3⟩ := extract4 (c 0) (c 1) (c 2) (c 3) hL
  obtain ⟨h4, h5, h6, h7⟩ := extract4 (c 4) (c 5) (c 6) (c 7) hR
  intro i
  fin_cases i <;> assumption

/-! ### 8. Collecting theorem `pair_has_no_charge` -/

/-- **No momentum-independent charge on the tower's pair (`pair_has_no_charge`).**
Exhibiting the three explicit momenta `k₀, k₁, k₂ : Fin 3 → ℝ` (with half-angle pairs
`(1, 0), (3/5, 4/5), (0, 1)`):
1. **Generic mass (`cos m ≠ 0 ∧ sin m ≠ 0`)**: every real (and every complex) `16 × 16` matrix `Q`
   commuting with `WtickAt m` at `k₀, k₁, k₂` is a scalar multiple of the identity `1` (hence
   no nonzero skew `Q` and no real `Q` with `Q * Q = -1`).
2. **Massless case (`sin m = 0`)**: a real `16 × 16` matrix `Q` commutes with `WtickAt m` at
   `k₀, k₁, k₂` iff `Q = a • 1 + b • pairZ` (`a, b : ℝ`), and every `a • 1 + b • pairZ`
   commutes with `Wtick m` at ALL momenta; even here, no nonzero skew `Q` and no real `Q` with
   `Q * Q = -1` exists.
3. **Pure mass-flip (`cos m = 0`)**: an 8-dimensional linearly independent family of real matrices
   `M_cos0` commutes with `Wtick m` at ALL momenta (built from `Rx, Ry, Rz` commuting with
   `Lx, Ly, Lz`), including the explicit skew square root of `-1` `M_cos0 Rx Rx`.
4. **Across masses (`m = 0` and any `m` with `sin m ≠ 0`)**: any real `Q` commuting with
   `WtickAt 0` at `k₀, k₁, k₂` and with `WtickAt m` at rest `k₀` (or commuting with `WtickAt m`
   at `k₀, k₁, k₂` for all `m`) is a scalar multiple of `1`. -/
theorem pair_has_no_charge :
    -- (1) Generic mass: commutant at k0, k1, k2 is scalars only (real and complex)
    (∀ m : ℝ, Real.cos m ≠ 0 → Real.sin m ≠ 0 →
      (∀ Q : Matrix P16 P16 ℝ,
        Q * WtickAt m k0 = WtickAt m k0 * Q →
        Q * WtickAt m k1 = WtickAt m k1 * Q →
        Q * WtickAt m k2 = WtickAt m k2 * Q →
        (∃ c : ℝ, Q = c • 1) ∧
        (Qᵀ = -Q → Q = 0) ∧
        Q * Q ≠ -1) ∧
      (∀ Q : Matrix P16 P16 ℂ,
        Q * cM (WtickAt m k0) = cM (WtickAt m k0) * Q →
        Q * cM (WtickAt m k1) = cM (WtickAt m k1) * Q →
        Q * cM (WtickAt m k2) = cM (WtickAt m k2) * Q →
        ∃ c : ℂ, Q = c • 1)) ∧
    -- (2) Massless case (sin m = 0): exact 2D commutant span{1, pairZ}, still no skew or Q^2 = -1
    (∀ m : ℝ, Real.sin m = 0 →
      (∀ Q : Matrix P16 P16 ℝ,
        (Q * WtickAt m k0 = WtickAt m k0 * Q ∧
          Q * WtickAt m k1 = WtickAt m k1 * Q ∧
          Q * WtickAt m k2 = WtickAt m k2 * Q) ↔
        ∃ a b : ℝ, Q = a • 1 + b • (pairZ : Matrix P16 P16 ℝ)) ∧
      (∀ a b cx sx cy sy cz sz : ℝ,
        (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * Wtick m cx sx cy sy cz sz =
          Wtick m cx sx cy sy cz sz * (a • (1 : Matrix P16 P16 ℝ) + b • pairZ)) ∧
      (∀ Q : Matrix P16 P16 ℝ,
        Q * WtickAt m k0 = WtickAt m k0 * Q →
        Q * WtickAt m k1 = WtickAt m k1 * Q →
        Q * WtickAt m k2 = WtickAt m k2 * Q →
        (Qᵀ = -Q → Q = 0) ∧ Q * Q ≠ -1)) ∧
    -- (3) Pure mass-flip (cos m = 0): 8D commutant at ALL momenta, including skew Q^2 = -1
    (∀ m : ℝ, Real.cos m = 0 →
      (LinearIndependent ℝ ![
        M_cos0 1 0, M_cos0 Rx 0, M_cos0 Ry 0, M_cos0 Rz 0,
        M_cos0 0 1, M_cos0 0 Rx, M_cos0 0 Ry, M_cos0 0 Rz]) ∧
      (∀ a1 b1 c1 d1 a2 b2 c2 d2 cx sx cy sy cz sz : ℝ,
        cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
        M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) * Wtick m cx sx cy sy cz sz =
          Wtick m cx sx cy sy cz sz * M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2)) ∧
      (let Q := M_cos0 (Rquat 0 1 0 0) (Rquat 0 1 0 0)
       Qᵀ = -Q ∧ Q * Q = -1)) ∧
    -- (4) Across masses: commuting at m = 0 (at k0, k1, k2) and any sin m ≠ 0 (at k0) forces scalars
    (∀ (m : ℝ) (Q : Matrix P16 P16 ℝ), Real.sin m ≠ 0 →
      Q * WtickAt 0 k0 = WtickAt 0 k0 * Q →
      Q * WtickAt 0 k1 = WtickAt 0 k1 * Q →
      Q * WtickAt 0 k2 = WtickAt 0 k2 * Q →
      Q * WtickAt m k0 = WtickAt m k0 * Q →
      ∃ c : ℝ, Q = c • 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hcos hsin
    refine ⟨?_, pair_commutant_generic_complex hcos hsin⟩
    intro Q hk0 hk1 hk2
    obtain ⟨c, rfl⟩ := pair_commutant_generic hcos hsin Q hk0 hk1 hk2
    refine ⟨⟨c, rfl⟩, ?_, ?_⟩
    · intro hsk
      have hsym : (c • (1 : Matrix P16 P16 ℝ))ᵀ = c • 1 := by simp
      rw [hsym] at hsk
      have e := congrFun (congrFun hsk (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl 0))
      simp at e
      have hc0 : c = 0 := by linarith
      rw [hc0, zero_smul]
    · intro hsq
      have e := congrFun (congrFun hsq (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl 0))
      simp [Matrix.mul_apply, Matrix.one_apply] at e
      nlinarith
  · intro m hsin
    refine ⟨pair_commutant_sin_zero hsin, span_one_pairZ_comm_all hsin, ?_⟩
    intro Q hk0 hk1 hk2
    obtain ⟨a, b, rfl⟩ := (pair_commutant_sin_zero hsin Q).mp ⟨hk0, hk1, hk2⟩
    exact span_one_pairZ_no_skew_no_sq a b
  · intro m hcos
    refine ⟨M_cos0_eight_linIndep, fun a1 b1 c1 d1 a2 b2 c2 d2 cx sx cy sy cz sz hx hy hz =>
      M_cos0_comm_all hcos a1 b1 c1 d1 a2 b2 c2 d2 cx sx cy sy cz sz hx hy hz, ?_⟩
    obtain ⟨ht, hsq, _⟩ := M_cos0_Rx_skew_sq hcos
    exact ⟨ht, hsq⟩
  · intro m Q hsin h0k0 h0k1 h0k2 hmk0
    obtain ⟨a, b, rfl⟩ := (pair_commutant_sin_zero Real.sin_zero Q).mp ⟨h0k0, h0k1, h0k2⟩
    have hZW : (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) * Wtick m 1 0 1 0 1 0 =
        Wtick m 1 0 1 0 1 0 * (a • (1 : Matrix P16 P16 ℝ) + b • pairZ) := by
      rwa [WtickAt_k0] at hmk0
    have hb0 : b = 0 := by
      have hX : a • (1 : Matrix P16 P16 ℝ) + b • pairZ =
          Matrix.fromBlocks ((a + b) • 1) ((0 : ℝ) • T1ᵀ) ((0 : ℝ) • T1) ((a - b) • 1) := by
        simp only [pairZ, zero_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
          Matrix.fromBlocks_add, Matrix.fromBlocks_neg, smul_neg, smul_zero,
          add_zero, sub_zero, ← add_smul, ← sub_eq_add_neg, ← sub_smul]
      rw [hX] at hZW
      have hn0 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
      obtain ⟨_, e2, _⟩ := four_param_comm_Wtick hn0 hn0 hn0 hZW
      rw [Vs_p0_symm] at e2
      have h00 := congrFun (congrFun e2 (Sum.inl 0)) (Sum.inl 0)
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        zero_mul, Vs_p0_00] at h00
      have : Real.sin m * b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hsin
    refine ⟨a, ?_⟩
    rw [hb0, zero_smul, add_zero]

end

end Physics.SpaceTime.AntimatterOnePair

#print axioms Physics.SpaceTime.AntimatterOnePair.pair_has_no_charge
