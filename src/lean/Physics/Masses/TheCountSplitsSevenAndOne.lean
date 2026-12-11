import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The count splits seven and one

**Records:** CRY-1213
**Shows:**
- `det_one_add_vecMulVec`: `det (1 + s • vecMulVec v u) = 1 + s * (v ⬝ᵥ u)` for any `d : ℕ` and any commutative ring `K`.
- `lifted_gram_pullback`: the pullback form `C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)` factors as `C * (1 + s • vecMulVec v (C *ᵥ v))` (no invertibility of `C` required).
- `det_lifted_gram`: `det ((C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G) = (1 + s * (v ⬝ᵥ (C *ᵥ v))) * det (C * G)` for any `C, G : Matrix (Fin d) (Fin d) K`, `v : Fin d → K`, `s : K`.
- `lifted_gram_charpoly_eq`: on the `(d + 1)`-dimensional lifted space `Fin d ⊕ Unit` with form `fromBlocks C 0 0 (!![s])`, the `(d + 1) × (d + 1)` operator `C_ext * G_ext` (where `G_ext = L * G * Lᵀ` for `L x = (x, ⟨x, v⟩)`) has `(d + 1) × (d + 1)` characteristic polynomial `X * charpoly (M_lift)` (proved via.
- `e8 theta norm two`, `e8_theta_factor_minus_three_fourths`, `e8_theta_factor_null`: `θ ⬝ᵥ (E8 *ᵥ θ) = 2`, so at `s = -7/8` the multiplier is `-3/4` and at `s = 0` it is `1`.
**Does not show:**
- `E8Storeys.E8` (`8 × 8` Cartan matrix) and `TickIsThreeClocks.theta` (`θ = (2,3,4,6,5,4,3,2)`).
- The seven-and-one decomposition `V_k = D7_k * H_k` along a line `u` (which is standard Cauchy–Binet / Schur complement on an orthonormal basis).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheCountSplitsSevenAndOne

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks (theta)

section GeneralDetLemma

variable {K : Type*} [CommRing K]

def colVec {d : ℕ} (v : Fin d → K) : Matrix (Fin d) Unit K := Matrix.of fun i _ => v i
def rowVec {d : ℕ} (u : Fin d → K) : Matrix Unit (Fin d) K := Matrix.of fun _ j => u j

private lemma vecMulVec_eq_col_mul_row {d : ℕ} (v u : Fin d → K) :
    vecMulVec v u = colVec v * rowVec u := by
  ext i j
  simp [vecMulVec, Matrix.mul_apply, colVec, rowVec]

theorem det_one_add_vecMulVec {d : ℕ} (s : K) (v u : Fin d → K) :
    (1 + s • vecMulVec v u).det = 1 + s * (v ⬝ᵥ u) := by
  have hsmul : s • vecMulVec v u = colVec v * rowVec (s • u) := by
    ext i j
    simp [vecMulVec, Matrix.mul_apply, colVec, rowVec, smul_eq_mul]
    ring
  rw [hsmul, Matrix.det_one_add_mul_comm]
  have h1 : (1 + rowVec (s • u) * colVec v : Matrix Unit Unit K) =
      Matrix.of fun _ _ => 1 + s * (v ⬝ᵥ u) := by
    ext i j
    simp [Matrix.mul_apply, rowVec, colVec, dotProduct, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Matrix.det_unique]
  simp

theorem lifted_gram_pullback {d : ℕ} (C : Matrix (Fin d) (Fin d) K) (v : Fin d → K) (s : K) :
    C + s • vecMulVec (C *ᵥ v) (C *ᵥ v) = C * (1 + s • vecMulVec v (C *ᵥ v)) := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem det_lifted_gram {d : ℕ} (C G : Matrix (Fin d) (Fin d) K) (v : Fin d → K) (s : K) :
    ((C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G).det =
      (1 + s * (v ⬝ᵥ (C *ᵥ v))) * (C * G).det := by
  rw [lifted_gram_pullback, Matrix.mul_assoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  rw [det_one_add_vecMulVec]
  ring

/-- Lifting map `L : K^d → K^d ⊕ K` given by `x ↦ (x, x ⬝ᵥ (C *ᵥ v))`. -/
def liftMat {d : ℕ} (C : Matrix (Fin d) (Fin d) K) (v : Fin d → K) :
    Matrix (Fin d ⊕ Unit) (Fin d) K :=
  Matrix.fromRows (1 : Matrix (Fin d) (Fin d) K) (rowVec (C *ᵥ v))

def extForm {d : ℕ} (C : Matrix (Fin d) (Fin d) K) (s : K) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) K :=
  Matrix.fromBlocks C 0 0 (Matrix.of fun _ _ => s)

theorem liftMat_pullback_extForm {d : ℕ} (C : Matrix (Fin d) (Fin d) K) (v : Fin d → K) (s : K) :
    (liftMat C v)ᵀ * extForm C s * liftMat C v = C + s • vecMulVec (C *ᵥ v) (C *ᵥ v) := by
  ext i j
  simp [liftMat, extForm, rowVec, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, vecMulVec, smul_eq_mul, mul_assoc, mul_comm]

private lemma fromCols_zero_mul_fromRows_zero {m n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix m n K) (N : Matrix n m K) :
    Matrix.fromCols M (0 : Matrix m r K) * Matrix.fromRows N (0 : Matrix r m K) = M * N := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem lifted_gram_charpoly_eq {d : ℕ} (C G : Matrix (Fin d) (Fin d) K) (v : Fin d → K) (s : K) :
    (extForm C s * (liftMat C v * G * (liftMat C v)ᵀ)).charpoly =
      Polynomial.X * ((C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G).charpoly := by
  let M : Matrix (Fin d ⊕ Unit) (Fin d) K := extForm C s * liftMat C v * G
  let A_sq : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) K := Matrix.fromCols M (0 : Matrix (Fin d ⊕ Unit) Unit K)
  let B_sq : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) K := Matrix.fromRows (liftMat C v)ᵀ (0 : Matrix Unit (Fin d ⊕ Unit) K)
  have hAB : A_sq * B_sq = extForm C s * (liftMat C v * G * (liftMat C v)ᵀ) := by
    rw [fromCols_zero_mul_fromRows_zero]
    simp [M, Matrix.mul_assoc]
  have hBA : B_sq * A_sq =
      Matrix.fromBlocks ((C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G) 0 0 (0 : Matrix Unit Unit K) := by
    have hmul2 : (liftMat C v)ᵀ * M = (C + s • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G := by
      simp only [M]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, liftMat_pullback_extForm]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have := congr_fun (congr_fun hmul2 i) j
      simpa [A_sq, B_sq, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromCols_apply_inl, Matrix.fromRows_apply_inl] using this
    · simp [A_sq, B_sq, Matrix.mul_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl]
    · simp [A_sq, B_sq, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.fromCols_apply_inl, Matrix.fromRows_apply_inr]
    · simp [A_sq, B_sq, Matrix.mul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inr]
  have hzero : (0 : Matrix Unit Unit K).charpoly = Polynomial.X := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
  rw [← hAB, Matrix.charpoly_mul_comm, hBA, Matrix.charpoly_fromBlocks_zero₁₂, hzero, mul_comm]

end GeneralDetLemma

/-! ## §2 E8 instantiation at `v = θ`, `s = -7/8` and `s = 0` -/

theorem e8_theta_norm_two :
    (fun i => (theta i : ℚ)) ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (theta i : ℚ))) = 2 := by
  decide +kernel

theorem e8_theta_factor_minus_three_fourths (G : Matrix (Fin 8) (Fin 8) ℚ) :
    let C := E8.map (Int.cast : ℤ → ℚ)
    let v : Fin 8 → ℚ := fun i => (theta i : ℚ)
    ((C + (-7 / 8 : ℚ) • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G).det = (-3 / 4 : ℚ) * (C * G).det := by
  intro C v
  rw [det_lifted_gram, e8_theta_norm_two]
  norm_num

theorem e8_theta_factor_null (G : Matrix (Fin 8) (Fin 8) ℚ) :
    let C := E8.map (Int.cast : ℤ → ℚ)
    let v : Fin 8 → ℚ := fun i => (theta i : ℚ)
    ((C + (0 : ℚ) • vecMulVec (C *ᵥ v) (C *ᵥ v)) * G).det = (C * G).det := by
  intro C v
  rw [det_lifted_gram]
  norm_num

#print axioms det_one_add_vecMulVec
#print axioms lifted_gram_pullback
#print axioms det_lifted_gram
#print axioms liftMat_pullback_extForm
#print axioms lifted_gram_charpoly_eq
#print axioms e8_theta_norm_two
#print axioms e8_theta_factor_minus_three_fourths
#print axioms e8_theta_factor_null

end Physics.Masses.TheCountSplitsSevenAndOne
