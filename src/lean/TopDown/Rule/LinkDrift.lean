import Mathlib
import TopDown.Rule.HalvesAtRest
import TopDown.Chi.LinesFrame

/-!
# The pull on a line, from the scattering under a field at rest (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-036, BOT-037
**Shows:**
- Formalises top-down statements including direction_at_tick, no_rest_at_a_whole_tick, opposite_at_two_ticks, ticking_kept, speed_gain, cell_direction_gain.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.LinkDrift

open TopDown.Rule.HalvesAtRest

/-- **A line's direction part at tick `t`.** -/
theorem direction_at_tick (V Va Vb t : ℝ) :
    inc V Vb t - inc V Va t = (2 * t + 1) / 4 * (Vb - Va) := by
  unfold inc; ring

/-- **At no whole tick is it nothing** (where the field differs across the line). -/
theorem no_rest_at_a_whole_tick (t : ℤ) : (2 * (t : ℝ) + 1) / 4 ≠ 0 := by
  have h : (2 * (t : ℝ) + 1) ≠ 0 := by
    intro h
    have h' : (2 * t + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  exact div_ne_zero h (by norm_num)

/-- **Equal and opposite at two neighbouring ticks.** -/
theorem opposite_at_two_ticks (V Va Vb : ℝ) :
    inc V Vb (-1) - inc V Va (-1) = -(inc V Vb 0 - inc V Va 0) := by
  unfold inc; ring

/-- **The line's ticking is kept** where the field has no second slope along it. -/
theorem ticking_kept (V Va Vb t : ℝ) (h : Va + Vb = 2 * V) : inc V Vb t + inc V Va t = V := by
  unfold inc; linear_combination (1 / 4 + t / 2) * h

/-- **The gain of speed on a line each tick.** -/
theorem speed_gain (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V) :
    (inc V Vb (t + 1) - inc V Va (t + 1)) / (inc V Vb (t + 1) + inc V Va (t + 1)) -
        (inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t) = (Vb - Va) / (2 * V) := by
  rw [ticking_kept V Va Vb (t + 1) h, ticking_kept V Va Vb t h, direction_at_tick,
    direction_at_tick]
  field_simp; ring

/-- **The cell's direction gains minus the slope**, for lines alike in every direction. The
field differs across line `k` by `Vb − Va = −2·(g·m k)`. -/
theorem cell_direction_gain {ι : Type*} [Fintype ι] (m : ι → Fin 3 → ℝ) (g : Fin 3 → ℝ) (s : ℝ)
    (hm : ∀ i j, ∑ k, m k i * m k j = if i = j then s else 0) (i : Fin 3) :
    ∑ k, (-2 * TopDown.Chi.LinesFrame.dot g (m k)) / 2 * m k i = -s * g i := by
  have h : ∑ k, (-2 * TopDown.Chi.LinesFrame.dot g (m k)) / 2 * m k i =
      -(g 0 * ∑ k, m k 0 * m k i + g 1 * ∑ k, m k 1 * m k i + g 2 * ∑ k, m k 2 * m k i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold TopDown.Chi.LinesFrame.dot; ring
  rw [h, hm 0 i, hm 1 i, hm 2 i]
  fin_cases i <;> simp [mul_comm]

/-- **The ticks' gain of speed less the bits'.** -/
theorem ticks_less_bits (ω ωa ωb : ℝ) (hω : ω ≠ 0) (hα : 1 - ω ≠ 0) :
    ((1 - ωb) - (1 - ωa)) / (2 * (1 - ω)) - (ωb - ωa) / (2 * ω) = (ωa - ωb) / (2 * ((1 - ω) * ω)) := by
  field_simp; ring

/-- **The slope of `ln(α/ω)`**, the logarithm of the clock of one shape, in `ω`. -/
theorem slope_ln_clock (ω : ℝ) (h0 : 0 < ω) (h1 : ω < 1) :
    HasDerivAt (fun w : ℝ => Real.log (1 - w) - Real.log w) (-1 / ((1 - ω) * ω)) ω := by
  have ha : HasDerivAt (fun w : ℝ => Real.log (1 - w)) (-1 / (1 - ω)) ω :=
    ((hasDerivAt_id ω).const_sub 1).log (by simpa using (sub_pos.mpr h1).ne')
  have hb : HasDerivAt (fun w : ℝ => Real.log w) (ω⁻¹) ω := Real.hasDerivAt_log h0.ne'
  have h := ha.sub hb
  have e : -1 / (1 - ω) - ω⁻¹ = -1 / ((1 - ω) * ω) := by
    have : 1 - ω ≠ 0 := (sub_pos.mpr h1).ne'
    field_simp; ring
  rwa [e] at h

end TopDown.Rule.LinkDrift
