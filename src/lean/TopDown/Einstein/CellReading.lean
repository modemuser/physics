import Mathlib

/-!
# Why a cell's six numbers do not depend on the rule for a link's length (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-028
**Shows:**
- Formalises top-down statements including cube_diagonal, symmetric_kills_kernel, seven_is_six_plus_one.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.CellReading

open Matrix

/-- The squared length of the step `(x, y, z)` under the ruler with entries `a b c` on the diagonal
and `p q r` off it. -/
def sq (a b c p q r x y z : ℝ) : ℝ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * p * x * y + 2 * q * y * z + 2 * r * x * z

/-- **The seventh number.** For every ruler the body diagonal is fixed by the other six links. -/
theorem cube_diagonal (a b c p q r : ℝ) :
    sq a b c p q r 1 1 1
      = sq a b c p q r 1 1 0 + sq a b c p q r 0 1 1 + sq a b c p q r 1 0 1
        - sq a b c p q r 1 0 0 - sq a b c p q r 0 1 0 - sq a b c p q r 0 0 1 := by
  unfold sq
  ring

/-- **A symmetric table that sends `v` to zero produces nothing along `v`.** -/
theorem symmetric_kills_kernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M)
    (v w : Fin n → ℝ) (hv : M *ᵥ v = 0) : v ⬝ᵥ (M *ᵥ w) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, hv, zero_dotProduct]

/-- Seven kinds of link, six entries of a ruler, one left over. -/
theorem seven_is_six_plus_one : 7 = 3 * (3 + 1) / 2 + 1 := by norm_num

end TopDown.Einstein.CellReading
