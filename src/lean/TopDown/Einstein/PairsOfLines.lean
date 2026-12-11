import Mathlib

/-!
# The ruler by direction sits in the pairs of lines (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-031
**Shows:**
- Formalises top-down statements including lines_are_a_frame, lines_alone_blind, lines_alone_off_diagonal, pairs_give_the_tensor, diagonal_is_in_the_pairs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.PairsOfLines

open Finset

/-- The four lines through a cell. -/
def m : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The field's step along line `a`, for the slope `g`. -/
def step (g : Fin 3 → ℝ) (a : Fin 4) : ℝ := ∑ k, m a k * g k

/-- **The lines are a frame**: the steps along them give back the slope. -/
theorem lines_are_a_frame (g : Fin 3 → ℝ) (i : Fin 3) : ∑ a, m a i * step g a = 4 * g i := by
  fin_cases i <;> simp [step, m, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- **The lines alone are blind on the diagonal.** -/
theorem lines_alone_blind (g : Fin 3 → ℝ) (i : Fin 3) :
    ∑ a, m a i ^ 2 * step g a ^ 2 = 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) := by
  fin_cases i <;> simp [step, m, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- **Off the diagonal the lines alone do see the slopes.** -/
theorem lines_alone_off_diagonal (g : Fin 3 → ℝ) (i j : Fin 3) (h : i ≠ j) :
    ∑ a, m a i * m a j * step g a ^ 2 = 8 * (g i * g j) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp [step, m, Fin.sum_univ_four, Fin.sum_univ_three]; ring)

/-- **All pairs of lines, with one weight, give the tensor exactly.** -/
theorem pairs_give_the_tensor (g : Fin 3 → ℝ) (i j : Fin 3) :
    ∑ a, ∑ b, m a i * m b j * (step g a * step g b) = 16 * (g i * g j) := by
  have h : ∑ a, ∑ b, m a i * m b j * (step g a * step g b) =
      (∑ a, m a i * step g a) * ∑ b, m b j * step g b := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h, lines_are_a_frame, lines_are_a_frame]
  ring

/-- **On the diagonal, what tells the axes apart is in the pairs of different lines.** -/
theorem diagonal_is_in_the_pairs (g : Fin 3 → ℝ) (i : Fin 3) :
    (∑ a, ∑ b, m a i * m b i * (step g a * step g b)) - ∑ a, m a i ^ 2 * step g a ^ 2 =
      16 * g i ^ 2 - 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) := by
  rw [pairs_give_the_tensor, lines_alone_blind]
  ring

end TopDown.Einstein.PairsOfLines
