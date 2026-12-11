import Mathlib
import TopDown.Rule.LinkDrift
import TopDown.Body.BodyTwoAmounts

/-!
# The drift of the field's own link amounts at any speed (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-036
**Shows:**
- Formalises top-down statements including halves_step, halves_add_and_take, speed_exact, speed_gain_exact, speed_gain_recovered, rapidity_step_tanh.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.LinkDriftExact

open TopDown.Rule.HalvesAtRest Real

/-- **Each tick the forward half gains `(Vb − V)/2`, the back half `(Va − V)/2`.** -/
theorem halves_step (V Va Vb t : ℝ) :
    inc V Vb (t + 1) = inc V Vb t + (Vb - V) / 2 ∧ inc V Va (t + 1) = inc V Va t + (Va - V) / 2 := by
  unfold inc; constructor <;> ring

/-- **With no second slope the forward half gains what the back half loses.** -/
theorem halves_add_and_take (V Va Vb t : ℝ) (h : Va + Vb = 2 * V) :
    inc V Vb (t + 1) = inc V Vb t + (Vb - Va) / 4 ∧
      inc V Va (t + 1) = inc V Va t - (Vb - Va) / 4 := by
  unfold inc; constructor <;> linear_combination (1 / 4 : ℝ) * h

/-- **The speed at tick `t`, exactly.** -/
theorem speed_exact (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V) :
    (inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t) = (2 * t + 1) / 2 * ((Vb - Va) / (2 * V)) := by
  rw [LinkDrift.ticking_kept V Va Vb t h, LinkDrift.direction_at_tick]
  field_simp; ring

/-- **The speed gains `g` each tick, at any speed.** -/
theorem speed_gain_exact (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V) :
    (inc V Vb (t + 1) - inc V Va (t + 1)) / (inc V Vb (t + 1) + inc V Va (t + 1)) =
      (inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t) + (Vb - Va) / (2 * V) := by
  rw [speed_exact V Va Vb (t + 1) hV h, speed_exact V Va Vb t hV h]; ring

/-- **Corollary: `LinkDrift.speed_gain`**, from the exact speed. -/
theorem speed_gain_recovered (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V) :
    (inc V Vb (t + 1) - inc V Va (t + 1)) / (inc V Vb (t + 1) + inc V Va (t + 1)) -
        (inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t) = (Vb - Va) / (2 * V) := by
  rw [speed_gain_exact V Va Vb t hV h]; ring

/-- **Speeds join as speeds do**: the tanh of the step of rapidity between two pairs of halves. -/
theorem rapidity_step_tanh (f0 b0 f1 b1 : ℝ) (hf0 : 0 < f0) (hb0 : 0 < b0) (hf1 : 0 < f1)
    (hb1 : 0 < b1) :
    tanh (log (f1 / b1) / 2 - log (f0 / b0) / 2) =
      ((f1 - b1) / (f1 + b1) - (f0 - b0) / (f0 + b0)) /
        (1 - (f0 - b0) / (f0 + b0) * ((f1 - b1) / (f1 + b1))) := by
  have hx : log (f1 / b1) / 2 - log (f0 / b0) / 2 = log ((f1 * b0) / (b1 * f0)) / 2 := by
    rw [log_div hf1.ne' hb1.ne', log_div hf0.ne' hb0.ne', log_div (mul_pos hf1 hb0).ne' (mul_pos hb1 hf0).ne',
      log_mul hf1.ne' hb0.ne', log_mul hb1.ne' hf0.ne']
    ring
  rw [hx, ← TopDown.Body.BodyTwoAmounts.speed_is_tanh (f1 * b0) (b1 * f0) (by positivity) (by positivity)]
  have h0 : 0 < f0 + b0 := by linarith
  have h1 : 0 < f1 + b1 := by linarith
  have hd : 1 - (f0 - b0) / (f0 + b0) * ((f1 - b1) / (f1 + b1)) =
      2 * (f1 * b0 + b1 * f0) / ((f0 + b0) * (f1 + b1)) := by
    field_simp; ring
  rw [hd]
  have hpos : 0 < f1 * b0 + b1 * f0 := by positivity
  field_simp
  ring

/-- **On the link: the rapidity's step each tick.** `tanh Δφ = g/(1 − v(t)·v(t+1))`. -/
theorem link_rapidity_step (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V)
    (hf0 : 0 < inc V Vb t) (hb0 : 0 < inc V Va t) (hf1 : 0 < inc V Vb (t + 1))
    (hb1 : 0 < inc V Va (t + 1)) :
    tanh (log (inc V Vb (t + 1) / inc V Va (t + 1)) / 2 - log (inc V Vb t / inc V Va t) / 2) =
      ((Vb - Va) / (2 * V)) /
        (1 - (2 * t + 1) / 2 * ((Vb - Va) / (2 * V)) * ((2 * t + 3) / 2 * ((Vb - Va) / (2 * V)))) := by
  rw [rapidity_step_tanh _ _ _ _ hf0 hb0 hf1 hb1, speed_exact V Va Vb t hV h,
    speed_exact V Va Vb (t + 1) hV h]
  rw [show (2 * (t + 1) + 1 : ℝ) = 2 * t + 3 by ring]
  congr 1; ring

/-- **The first-order case**: `tanh Δφ − g = g·v₀v₁/(1 − v₀v₁)`. -/
theorem rapidity_step_first_order (g v0 v1 : ℝ) (hd : 1 - v0 * v1 ≠ 0) :
    g / (1 - v0 * v1) - g = g * (v0 * v1) / (1 - v0 * v1) := by
  field_simp; ring

/-- **The meeting of the halves at tick `t`.** -/
theorem meeting_at_tick (V Va Vb t : ℝ) (h : Va + Vb = 2 * V) :
    inc V Vb t * inc V Va t = (V ^ 2 - ((2 * t + 1) * ((Vb - Va) / 4)) ^ 2) / 4 := by
  have hs := LinkDrift.ticking_kept V Va Vb t h
  have hd := LinkDrift.direction_at_tick V Va Vb t
  have e : inc V Vb t * inc V Va t =
      ((inc V Vb t + inc V Va t) ^ 2 - (inc V Vb t - inc V Va t) ^ 2) / 4 := by ring
  rw [e, hs, hd]; ring

/-- **The meeting changes each tick**: the drift is not a boost. -/
theorem meeting_step (V Va Vb t : ℝ) (h : Va + Vb = 2 * V) :
    inc V Vb (t + 1) * inc V Va (t + 1) - inc V Vb t * inc V Va t =
      -2 * (t + 1) * ((Vb - Va) / 4) ^ 2 := by
  rw [meeting_at_tick V Va Vb (t + 1) h, meeting_at_tick V Va Vb t h]; ring

/-- **Kept only from tick `−1` to `0`, or with no slope.** -/
theorem meeting_kept_iff (V Va Vb t : ℝ) (h : Va + Vb = 2 * V) :
    inc V Vb (t + 1) * inc V Va (t + 1) = inc V Vb t * inc V Va t ↔ t = -1 ∨ Vb = Va := by
  rw [← sub_eq_zero, meeting_step V Va Vb t h]
  constructor
  · intro h0
    have : (t + 1) * (Vb - Va) ^ 2 = 0 := by linear_combination (-8 : ℝ) * h0
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1])
  · rintro (h1 | h1) <;> rw [h1] <;> ring

/-- **Below one exactly while both halves are above nothing** (field `V > 0`). -/
theorem below_one_iff_halves_above_nothing (V Va Vb t : ℝ) (hV : 0 < V) (h : Va + Vb = 2 * V) :
    |(inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t)| < 1 ↔
      0 < inc V Vb t ∧ 0 < inc V Va t := by
  have hs := LinkDrift.ticking_kept V Va Vb t h
  rw [hs, abs_div, abs_of_pos hV, div_lt_one hV, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **The speed is one exactly when the back half is nothing.** -/
theorem speed_one_iff_back_half_nothing (V Va Vb t : ℝ) (hV : V ≠ 0) (h : Va + Vb = 2 * V) :
    (inc V Vb t - inc V Va t) / (inc V Vb t + inc V Va t) = 1 ↔ inc V Va t = 0 := by
  have hs := LinkDrift.ticking_kept V Va Vb t h
  rw [hs, div_eq_one_iff_eq hV]
  constructor <;> intro h1 <;> linarith

end TopDown.Rule.LinkDriftExact
