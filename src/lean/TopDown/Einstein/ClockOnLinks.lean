import Mathlib

/-!
# Letting the link ruler act: the clock on links (a probe at rest) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-029, EIN-030
**Shows:**
- Formalises top-down statements including ruler_times_clock_step, clock_obeys_weighted_rule, field_cannot_take_the_weights, link_ruler_direction_part.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ClockOnLinks

open Finset

/-- **Link ruler times the step of the clock** is four times the step of the tick share. -/
theorem ruler_times_clock_step (αx ωx αy ωy : ℝ) (hx : αx + ωx = 1) (hy : αy + ωy = 1)
    (hωx : ωx ≠ 0) (hωy : ωy ≠ 0) :
    4 * ωx * ωy * (αy / ωy - αx / ωx) = 4 * (αy - αx) := by
  have e1 : ωx = 1 - αx := by linarith
  have e2 : ωy = 1 - αy := by linarith
  field_simp
  rw [e1, e2]
  ring

/-- **The clock obeys the rule with links weighted by their rulers** exactly when the tick share
obeys the plain rule. `α`, `ω` at the place; `a e`, `w e` at the other end of link `e`. -/
theorem clock_obeys_weighted_rule {ι : Type*} (s : Finset ι) (α ω : ℝ) (a w : ι → ℝ)
    (h : α + ω = 1) (ha : ∀ e ∈ s, a e + w e = 1) (hω : ω ≠ 0) (hw : ∀ e ∈ s, w e ≠ 0) :
    ∑ e ∈ s, 4 * ω * w e * (a e / w e - α / ω) = 4 * ∑ e ∈ s, (a e - α) := by
  rw [mul_sum]
  exact sum_congr rfl fun e he => ruler_times_clock_step α ω (a e) (w e) h (ha e he) hω (hw e he)

/-- **The field cannot take the weights.** If the field obeys the plain rule at a place and also
the rule weighted by `(1 + u)·(1 + u_e)` (the link ruler), every neighbour has the field of the
place. -/
theorem field_cannot_take_the_weights {ι : Type*} (s : Finset ι) (u : ℝ) (v : ι → ℝ)
    (hu : 1 + u ≠ 0) (hplain : ∑ e ∈ s, (v e - u) = 0)
    (hweighted : ∑ e ∈ s, (1 + u) * (1 + v e) * (v e - u) = 0) :
    ∀ e ∈ s, v e = u := by
  have e1 : ∑ e ∈ s, (1 + u) * (1 + v e) * (v e - u) =
      (1 + u) * ((1 + u) * ∑ e ∈ s, (v e - u) + ∑ e ∈ s, (v e - u) ^ 2) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [e1, hplain, mul_zero, zero_add] at hweighted
  have hsq : ∑ e ∈ s, (v e - u) ^ 2 = 0 := (mul_eq_zero.mp hweighted).resolve_left hu
  intro e he
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i - u)).mp hsq e he
  nlinarith [sq_nonneg (v e - u)]

/-- **The link ruler's part by direction.** -/
theorem link_ruler_direction_part (ux uy : ℝ) :
    (1 + ux) * (1 + uy) = (1 + (ux + uy) / 2) ^ 2 - ((uy - ux) / 2) ^ 2 := by
  ring

end TopDown.Einstein.ClockOnLinks
