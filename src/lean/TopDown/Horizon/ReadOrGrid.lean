import Mathlib

/-!
# Does a body's turn follow the clock as read, or the clock inside each possibility? (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-037, WAL-061
**Shows:**
- Formalises top-down statements including same_table, pull_tells_them_apart, rule_on_table_cannot_tell, as_read_run, as_read_run_zero_iff, as_read_mean.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.ReadOrGrid

open Matrix

/-- A's table when it is at the left, at the right, in two places with a plus, with a minus. -/
def atLeft : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def atRight : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
noncomputable def twoPlus : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
noncomputable def twoMinus : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2]

/-- **The same table either way.** -/
theorem same_table :
    (1 / 2 : ℝ) • atLeft + (1 / 2 : ℝ) • atRight = (1 / 2 : ℝ) • twoPlus + (1 / 2 : ℝ) • twoMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atLeft, atRight, twoPlus, twoMinus] <;> norm_num

/-- A body's pull on a test body, following its own readings: left amount less right amount. -/
def pull (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := T 0 0 - T 1 1

/-- **The pull tells the two cases apart.** -/
theorem pull_tells_them_apart :
    1 / 2 * pull atLeft ^ 2 + 1 / 2 * pull atRight ^ 2 = 1 ∧
    1 / 2 * pull twoPlus ^ 2 + 1 / 2 * pull twoMinus ^ 2 = 0 := by
  constructor <;> norm_num [pull, atLeft, atRight, twoPlus, twoMinus]

/-- **A rule that sees only the table cannot.** -/
theorem rule_on_table_cannot_tell (f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    1 / 2 * f atLeft + 1 / 2 * f atRight = 1 / 2 * f twoPlus + 1 / 2 * f twoMinus := by
  have h := congrArg f same_table
  simpa [map_add, map_smul] using h

/-- **Momentum in one run, "as read"**: the test body gets the mean pull, the body found at the
left carries the push-back for the left. -/
theorem as_read_run (FL FR t : ℝ) : (FL + FR) / 2 * t + -(FL * t) = (FR - FL) / 2 * t := by ring

theorem as_read_run_zero_iff (FL FR t : ℝ) (ht : t ≠ 0) :
    (FL + FR) / 2 * t + -(FL * t) = 0 ↔ FL = FR := by
  rw [as_read_run]
  constructor
  · intro h
    have : (FR - FL) / 2 = 0 := (mul_eq_zero.mp h).resolve_right ht
    linarith
  · intro h; rw [h]; ring

/-- **On the average over the runs it is kept.** -/
theorem as_read_mean (FL FR t : ℝ) :
    1 / 2 * ((FL + FR) / 2 * t + -(FL * t)) + 1 / 2 * ((FL + FR) / 2 * t + -(FR * t)) = 0 := by ring

/-- **Inside each possibility it is kept in every run.** -/
theorem grid_run (F t : ℝ) : F * t + -(F * t) = 0 := by ring

end TopDown.Horizon.ReadOrGrid
