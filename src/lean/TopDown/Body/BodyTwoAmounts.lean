import Mathlib

/-!
# The tanh of a body's step: a body is two amounts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-002, BOD-003, BOD-018, BOD-019, BOD-020, BOD-021, BOD-025
**Shows:**
- Formalises top-down statements including speed_is_tanh, speed_below_one, factors_add, clock_factors_gain, factors_keep_energy, factors_mass.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The walk's dispersion and 'speed = forward less back over total' are by hand; that a spreading packet keeps f·b is shown for one pitch only.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.BodyTwoAmounts

open Real

/-- **The speed of two amounts on a line is the tanh of half the log of their ratio.** -/
theorem speed_is_tanh (f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    (f - b) / (f + b) = tanh (log (f / b) / 2) := by
  set x := log (f / b) / 2 with hx
  have hE : exp x * exp x = f / b := by
    rw [← exp_add, hx, add_halves, exp_log (div_pos hf hb)]
  have hEpos : 0 < exp x := exp_pos x
  have hbE : b * (exp x * exp x) = f := by rw [hE]; field_simp
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  have hsum : 0 < f + b := by linarith
  rw [div_eq_div_iff hsum.ne' (by positivity)]
  field_simp
  linear_combination (-2) * hbE

/-- **Two amounts above nothing: the speed is below one.** -/
theorem speed_below_one (f b : ℝ) (hf : 0 < f) (hb : 0 < b) : |(f - b) / (f + b)| < 1 := by
  have hsum : 0 < f + b := by linarith
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ hsum]; linarith
  · rw [div_lt_one hsum]; linarith

/-- **Factors on the halves add to the rapidity.** -/
theorem factors_add (f b ρp ρm : ℝ) (hf : 0 < f) (hb : 0 < b) (hp : 0 < ρp) (hm : 0 < ρm) :
    log (f * ρp / (b * ρm)) / 2 = log (f / b) / 2 + log (ρp / ρm) / 2 := by
  rw [log_div (by positivity) (by positivity), log_mul hf.ne' hp.ne', log_mul hb.ne' hm.ne',
    log_div hf.ne' hb.ne', log_div hp.ne' hm.ne']
  ring

/-- **With the clocks' ratios as factors the gain is minus the slope of `ln N`.** -/
theorem clock_factors_gain (N Na Nb : ℝ) (hN : 0 < N) (ha : 0 < Na) (hb : 0 < Nb) :
    log (N / Na / (N / Nb)) / 2 = (log Nb - log Na) / 2 := by
  have : N / Na / (N / Nb) = Nb / Na := by field_simp
  rw [this, log_div hb.ne' ha.ne']

/-- **The factors keep each half times its clock.** -/
theorem factors_keep_energy (f b N Na Nb : ℝ) (ha : Na ≠ 0) (hb : Nb ≠ 0) :
    f * (N / Na) * Na + b * (N / Nb) * Nb = (f + b) * N := by
  field_simp

/-- **The meeting of the halves under the factors.** -/
theorem factors_mass (f b N Na Nb : ℝ) (ha : Na ≠ 0) (hb : Nb ≠ 0) :
    f * (N / Na) * (b * (N / Nb)) = f * b * (N ^ 2 / (Na * Nb)) := by
  field_simp

/-- **Scattering's adding is the factor step at the rest value.** -/
theorem adding_is_factors_at_rest (V Vb : ℝ) (hV : V ≠ 0) :
    V / 2 * (Vb / V) = V / 2 + (Vb - V) / 2 := by
  field_simp; ring

/-- **With adding the speed reaches one** where the clock is `e^{−1/2}` of its start. -/
theorem adding_passes_one (N0 N : ℝ) (h0 : 0 < N0) (hN : 0 < N) :
    1 ≤ 2 * log (N0 / N) ↔ N ≤ N0 * exp (-(1 / 2)) := by
  rw [log_div h0.ne' hN.ne']
  constructor
  · intro h
    have h1 : log N ≤ log N0 + -(1 / 2) := by linarith
    have h2 := exp_le_exp.mpr h1
    rwa [exp_log hN, exp_add, exp_log h0] at h2
  · intro h
    have h1 : log N ≤ log (N0 * exp (-(1 / 2))) := log_le_log hN h
    rw [log_mul h0.ne' (exp_pos _).ne', log_exp] at h1
    linarith

/-- **A cell's clock is `exp` of minus twice its χ's rapidity.** -/
theorem clock_is_rapidity (f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    b / f = exp (-(2 * (log (f / b) / 2))) := by
  rw [show -(2 * (log (f / b) / 2)) = -log (f / b) by ring, exp_neg, exp_log (div_pos hf hb)]
  field_simp

/-! ## Why factors -/

/-- **Keeping the meeting of the halves forces a factor and its inverse.** -/
theorem keep_meeting_forces_factors (f b f' b' : ℝ) (hf : 0 < f) (hf' : 0 < f')
    (h : f' * b' = f * b) : ∃ ρ : ℝ, 0 < ρ ∧ f' = ρ * f ∧ b' = b / ρ := by
  refine ⟨f' / f, div_pos hf' hf, by field_simp, ?_⟩
  rw [div_div_eq_mul_div, eq_div_iff hf'.ne']
  linear_combination h

/-- **Adding keeps the meeting only trivially.** -/
theorem adding_changes_meeting (f b δ : ℝ) :
    (f + δ) * (b - δ) = f * b ↔ δ = 0 ∨ δ = b - f := by
  constructor
  · intro h
    have h' : δ * (b - f - δ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> ring

/-- **Mass and far ticking kept: Einstein's fall from rest.** -/
theorem fall_from_rest (f b h N N0 : ℝ) (hh : 0 < h) (hN : 0 < N) (hN0 : 0 < N0)
    (hmass : f * b = h ^ 2) (hE : N * (f + b) = N0 * (2 * h)) :
    ((f - b) / (f + b)) ^ 2 = 1 - (N / N0) ^ 2 := by
  have hs : f + b = 2 * h * N0 / N := by rw [eq_div_iff hN.ne']; linear_combination hE
  have hspos : 0 < f + b := by rw [hs]; positivity
  have hd : (f - b) ^ 2 = (f + b) ^ 2 - 4 * h ^ 2 := by linear_combination (-4) * hmass
  rw [div_pow, hd, hs]
  field_simp
  ring

/-- **The turn keeps the total amount.** -/
theorem turn_keeps_total (R L : ℂ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Complex.normSq (c * R - Complex.I * s * L) + Complex.normSq (-Complex.I * s * R + c * L) =
      Complex.normSq R + Complex.normSq L := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im]
  linear_combination (R.re ^ 2 + R.im ^ 2 + L.re ^ 2 + L.im ^ 2) * h

/-- **The walk's fall from rest.** `C = cos θ` where the body is, `C0 = cos θ₀` where it started
at rest, `ck = cos k`; `cos E = C·ck` is kept and equals `C0`. The speed squared
`C²(1 − ck²)/(1 − C0²)` is `1 − (1 − C²)/(1 − C0²)`, i.e. `1 − sin²θ/sin²θ₀`. -/
theorem walk_fall (C C0 ck : ℝ) (h0 : 1 - C0 ^ 2 ≠ 0) (hE : C0 = C * ck) :
    C ^ 2 * (1 - ck ^ 2) / (1 - C0 ^ 2) = 1 - (1 - C ^ 2) / (1 - C0 ^ 2) := by
  have h2 : C0 ^ 2 = C ^ 2 * ck ^ 2 := by rw [hE]; ring
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0]
  linear_combination h2

/-- **For a small mass angle that is Einstein's.** -/
theorem walk_fall_small_mass (m N N0 : ℝ) (hm : m ≠ 0) (hN0 : N0 ≠ 0) :
    1 - (m * N) ^ 2 / (m * N0) ^ 2 = 1 - (N / N0) ^ 2 := by
  field_simp

end TopDown.Body.BodyTwoAmounts
