import TopDown.Horizon.WrittenOnWires

/-!
# The mirror behind a horizon (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-220, WAL-088, WAL-089, WAL-090
**Shows:**
- Formalises top-down statements including clock_inside_is_minus_mirror, inside_clock_below_nothing, backward_clock_is_mirrored_rule, slope_has_one_sign, mark_is_taken_back_in_the_mirror_field, past_a_quarter_wires_exchange.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MirrorBehindHorizon

/-- The clock in the field. -/
noncomputable def N (u : ℝ) : ℝ := (1 - u) / (1 + u)

/-- **The clock inside is minus the clock at the mirror point.** -/
theorem clock_inside_is_minus_mirror (u : ℝ) (hu : u ≠ 0) (h1 : 1 + u ≠ 0) :
    N (1 / u) = -N u := by
  unfold N
  have h2 : 1 + 1 / u ≠ 0 := by
    intro h; apply h1; field_simp at h; linarith
  rw [← neg_div, div_eq_div_iff h2 h1]
  field_simp
  ring

/-- **Inside the clock is below nothing.** -/
theorem inside_clock_below_nothing (u : ℝ) (hu : 1 < u) : N u < 0 := by
  unfold N
  apply div_neg_of_neg_of_pos <;> linarith

/-- **With the clock backward the rule is the mirrored rule**: each turn at `−θ` is the complex
conjugate of the turn at `θ`. -/
theorem backward_clock_is_mirrored_rule (θ : ℝ) :
    Complex.exp (-((-θ : ℝ) : ℂ) * Complex.I) =
        (starRingEnd ℂ) (Complex.exp (-(θ : ℂ) * Complex.I)) ∧
      -Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        (starRingEnd ℂ) (-Complex.exp ((θ : ℂ) * Complex.I)) := by
  constructor
  · rw [← Complex.exp_conj]; congr 1; simp
  · rw [map_neg, ← Complex.exp_conj]; congr 2; simp

/-- **The slope of the clock in the field has one sign**, on both sides of the horizon. -/
theorem slope_has_one_sign (u : ℝ) (hu : 1 + u ≠ 0) :
    HasDerivAt N (-(2 / (1 + u) ^ 2)) u ∧ -(2 / (1 + u) ^ 2) < 0 := by
  constructor
  · have h := TopDown.Body.WriteAndTick.forced_is_slope_of_rate 1 u hu
    have e : (-2 * (1 / (1 + u) ^ 2) : ℝ) = -(2 / (1 + u) ^ 2) := by ring
    rw [e] at h
    have hf : N = fun v : ℝ => 1 * (1 - v) / (1 + v) := by funext v; unfold N; ring
    rw [hf]; exact h
  · have : 0 < (1 + u) ^ 2 := by positivity
    have : 0 < 2 / (1 + u) ^ 2 := by positivity
    linarith

/-- **A mark in our field is taken back in the mirror's field**: the slope of `1/u` in `u` is
`−1/u²`, below nothing. -/
theorem mark_is_taken_back_in_the_mirror_field (u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun v : ℝ => 1 / v) (-(1 / u ^ 2)) u ∧ -(1 / u ^ 2) < 0 := by
  constructor
  · have h := hasDerivAt_inv hu
    have e : (-(u ^ 2)⁻¹ : ℝ) = -(1 / u ^ 2) := by ring
    rw [e] at h
    have hf : (fun v : ℝ => 1 / v) = fun v : ℝ => v⁻¹ := by funext v; ring
    rw [hf]; exact h
  · have : 0 < u ^ 2 := by positivity
    have : 0 < 1 / u ^ 2 := by positivity
    linarith

/-- **Past a quarter turn the time wire and the space wires exchange their turns.** -/
theorem past_a_quarter_wires_exchange (θ : ℝ) :
    Complex.exp (-((Real.pi - θ : ℝ) : ℂ) * Complex.I) = -Complex.exp ((θ : ℂ) * Complex.I) ∧
      -Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  have hπ : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hπ' : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, hπ]; norm_num
  constructor
  · have e : -((Real.pi - θ : ℝ) : ℂ) * Complex.I =
        -((Real.pi : ℂ) * Complex.I) + (θ : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_add, hπ']; ring
  · have e : ((Real.pi - θ : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + -(θ : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_add, hπ]; ring

end TopDown.Horizon.MirrorBehindHorizon
