import Mathlib

/-!
# How often a body bounces, against the static paper's matter cell (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-052, BOD-059
**Shows:**
- Formalises top-down statements including every_tick_cannot_move, static_cell_alone, static_deficit, bounce_deficit, deficits_differ.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.BounceRate

/-- **A body that bounces every tick cannot move**: its coin never lets an amount go on. -/
theorem every_tick_cannot_move : Real.cos (Real.pi / (2 * (1 : ℕ))) = 0 := by
  rw [Nat.cast_one, mul_one, Real.cos_pi_div_two]

/-- **The static paper's cell, alone.** -/
theorem static_cell_alone (μ σ Q : ℝ) (h : Q = μ * (1 - Q * σ)) (hμ : 1 + μ * σ ≠ 0) :
    Q = μ / (1 + μ * σ) := by
  rw [eq_div_iff hμ]
  linear_combination h

/-- **What it falls short by.** -/
theorem static_deficit (μ σ Q : ℝ) (h : Q = μ * (1 - Q * σ)) : μ - Q = μ * Q * σ := by
  linear_combination -h

/-- **A body that ticks by the clock where it is: what it falls short by.** -/
theorem bounce_deficit (μ σ E : ℝ) (hE : 1 + E * σ ≠ 0) (h : E = μ * (1 - E * σ) / (1 + E * σ)) :
    μ - E = E * σ * (μ + E) := by
  rw [eq_div_iff hE] at h
  linear_combination -h

/-- **The two differ**, at equal worth `x`, by `x²·σ`. -/
theorem deficits_differ (μ σ x : ℝ) : x * σ * (μ + x) - μ * x * σ = x ^ 2 * σ := by
  ring

end TopDown.Body.BounceRate
