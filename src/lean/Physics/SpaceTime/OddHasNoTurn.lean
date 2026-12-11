import Mathlib
import Physics.E8.Basic

/-!
# Odd Dimensions Carry No Real Turn `M² = -1` (`OddHasNoTurn`)

**Records:** CRY-1606
**Shows:**
- Proves the main results (odd_dim_no_square_neg_one, odd_dim_no_mul_neg_one) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.OddHasNoTurn

open Matrix

/-- For odd `k`, no `k × k` real matrix `M` satisfies `M ^ 2 = -1`. -/
theorem odd_dim_no_square_neg_one (k : ℕ) (hk : Odd k) (M : Matrix (Fin k) (Fin k) ℝ) :
    M ^ 2 ≠ -1 := by
  intro hM
  have hdet : (M ^ 2).det = (-1 : Matrix (Fin k) (Fin k) ℝ).det := congrArg Matrix.det hM
  rw [Matrix.det_pow, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at hdet
  have hodd : (-1 : ℝ) ^ k = -1 := hk.neg_one_pow
  rw [hodd, mul_one] at hdet
  have hsq : 0 ≤ M.det ^ 2 := sq_nonneg M.det
  linarith

/-- Same determinant obstruction for `M * M = -1`. -/
theorem odd_dim_no_mul_neg_one (k : ℕ) (hk : Odd k) (M : Matrix (Fin k) (Fin k) ℝ) :
    M * M ≠ -1 := by
  rw [← sq]; exact odd_dim_no_square_neg_one k hk M

end Physics.SpaceTime.OddHasNoTurn
