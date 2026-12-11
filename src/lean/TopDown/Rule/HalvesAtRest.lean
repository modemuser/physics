import Mathlib

/-!
# The halves on a link in a field at rest, from the scattering rule (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-029
**Shows:**
- Formalises top-down statements including link_two_ticks, rest_halves_solve, rest_halves_field, direction_grows, ticking_grows, bits_ticks_at_rest.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.HalvesAtRest

/-- **Two ticks on a link under a field that stays the same.** -/
theorem link_two_ticks (Vx Vy A0 B1 A2 : ℝ) (hB1 : B1 = Vx - A0)
    (hA2 : A2 = Vy - B1) : A2 = A0 + (Vy - Vx) := by
  rw [hA2, hB1]; ring

/-- The amount coming into a cell with field `Vx` from a neighbour with field `Vy` at tick `t`. -/
noncomputable def inc (Vx Vy t : ℝ) : ℝ := (Vx + Vy) / 4 + t / 2 * (Vy - Vx)

/-- **It obeys the link's rule.** -/
theorem rest_halves_solve (Vx Vy t : ℝ) : inc Vx Vy (t + 1) = Vy - inc Vy Vx t := by
  unfold inc; ring

/-- **And the field stays**, where it is the mean of its neighbours. -/
theorem rest_halves_field {ι : Type*} [Fintype ι] (V : ℝ) (Vn : ι → ℝ) (q t : ℝ) (hq : q ≠ 0)
    (hcard : (Fintype.card ι : ℝ) = q) (hmean : ∑ e, Vn e = q * V) :
    2 / q * ∑ e, inc V (Vn e) t = V := by
  have h : ∑ e, inc V (Vn e) t = (q * V + q * V) / 4 + t / 2 * (q * V - q * V) := by
    unfold inc
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hmean]
  rw [h]; field_simp; ring

/-- **The difference of a line's two halves grows with the slope.** `Va`, `Vb` are the fields of
the two cells along the line. -/
theorem direction_grows (V Va Vb t : ℝ) :
    (inc V Va (t + 1) - inc V Vb (t + 1)) - (inc V Va t - inc V Vb t) = (Va - Vb) / 2 := by
  unfold inc; ring

/-- **Their sum grows with the second difference only.** -/
theorem ticking_grows (V Va Vb t : ℝ) :
    (inc V Va (t + 1) + inc V Vb (t + 1)) - (inc V Va t + inc V Vb t) = (Va + Vb - 2 * V) / 2 := by
  unfold inc; ring

/-- **Bits forward, ticks back, at the moment of rest**: run 1196's reading with half the slope.
`ω = (1 + u)/2`, `α = 1 − ω`; `ua` the field of the cell behind, `ub` of the cell ahead. -/
theorem bits_ticks_at_rest (u ua ub : ℝ) :
    inc ((1 + u) / 2) ((1 + ua) / 2) 0 + inc (1 - (1 + u) / 2) (1 - (1 + ub) / 2) 0 =
        1 / 2 + (ua - ub) / 8 ∧
    inc ((1 + u) / 2) ((1 + ua) / 2) 0 - inc (1 - (1 + u) / 2) (1 - (1 + ub) / 2) 0 =
        u / 4 + (ua + ub) / 8 := by
  unfold inc; constructor <;> ring

/-- **For bits and ticks it is the ticking that then changes.** -/
theorem bits_ticks_ticking_grows (u ua ub t : ℝ) :
    (inc ((1 + u) / 2) ((1 + ua) / 2) (t + 1) + inc (1 - (1 + u) / 2) (1 - (1 + ub) / 2) (t + 1)) -
      (inc ((1 + u) / 2) ((1 + ua) / 2) t + inc (1 - (1 + u) / 2) (1 - (1 + ub) / 2) t) =
      (ua - ub) / 4 := by
  unfold inc; ring

end TopDown.Rule.HalvesAtRest
