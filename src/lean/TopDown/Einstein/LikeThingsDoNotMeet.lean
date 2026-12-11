import Mathlib

/-!
# Why like things do not meet: a table alone is one thing (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-024
**Shows:**
- Formalises top-down statements including no_like_meetings, ruler_from_one_table, clock_ruler_from_one_table, mixed_det, one_table_det.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LikeThingsDoNotMeet

/-- A count of meetings of at most two things, of two tables. -/
def quad (a0 b1 b2 c e1 e2 x y : ℝ) : ℝ := a0 + b1 * x + b2 * y + c * (x * y) + e1 * x ^ 2 + e2 * y ^ 2

/-- **No like meetings.** -/
theorem no_like_meetings (a0 b1 b2 c e1 e2 a b c' α β : ℝ)
    (hsym : ∀ x y, quad a0 b1 b2 c e1 e2 x y = quad a0 b1 b2 c e1 e2 y x)
    (hdiag : ∀ u, quad a0 b1 b2 c e1 e2 u u = a + b * u + c' * u ^ 2)
    (halone : ∀ x, quad a0 b1 b2 c e1 e2 x 0 = α + β * x) :
    e1 = 0 ∧ e2 = 0 ∧ b1 = b / 2 ∧ b2 = b / 2 ∧ c = c' ∧ a0 = a := by
  have s1 := hsym 1 0
  have s2 := hsym 2 0
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag (-1)
  have a0' := halone 0
  have a1 := halone 1
  have a2 := halone (-1)
  unfold quad at s1 s2 d0 d1 d2 a0' a1 a2
  have he1 : e1 = 0 := by linarith
  have hb : b1 = b2 := by nlinarith
  have he2 : e2 = 0 := by nlinarith
  refine ⟨he1, he2, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The ruler from the one-table ruler. -/
theorem ruler_from_one_table (x y : ℝ) : quad 1 1 1 1 0 0 x y = (1 + x) * (1 + y) := by
  unfold quad; ring

/-- Clock times ruler from the one-table one. -/
theorem clock_ruler_from_one_table (x y : ℝ) : quad 1 0 0 (-1) 0 0 x y = 1 - x * y := by
  unfold quad; ring

/-- **The mixed part of the determinant.** -/
theorem mixed_det (αp ωp αm ωm : ℝ) :
    (αp + αm) * (ωp + ωm) - αp * ωp - αm * ωm = αp * ωm + αm * ωp := by ring

/-- With one table: `2αω`; clock times ruler is twice that. -/
theorem one_table_det (α ω : ℝ) (hω : ω ≠ 0) :
    (α + α) * (ω + ω) - α * ω - α * ω = 2 * (α * ω) ∧ α / ω * (2 * ω) ^ 2 = 2 * (2 * (α * ω)) := by
  constructor
  · ring
  · field_simp

end TopDown.Einstein.LikeThingsDoNotMeet
