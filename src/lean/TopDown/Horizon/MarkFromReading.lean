import TopDown.Body.TwoWritings
import TopDown.Body.TurnFromBounce

/-!
# A mark is what a reading writes to the wall (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-082, WAL-083, WAL-084
**Shows:**
- Formalises top-down statements including writing_into_ticks_is_slope, writing_into_bits_is_slope, writings_never_negative, turned_after_steps, whole_bounce_is_one, every_step_would_be_too_little.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MarkFromReading

open TopDown.Body.TurnFromBounce

/-- **What a body writes into the ticks is the slope of its rate in the ticks**: `μ/H`. -/
theorem writing_into_ticks_is_slope (μ T H : ℝ) :
    HasDerivAt (fun t : ℝ => μ * (t / H)) (μ / H) T := by
  have h := (hasDerivAt_id' T).const_mul (μ / H)
  convert h using 1
  · funext t; ring
  · ring

/-- **What a body writes into the bits is minus the slope of its rate in the bits**:
`μ·(T/H)/H`. -/
theorem writing_into_bits_is_slope (μ T H : ℝ) (hH : H ≠ 0) :
    HasDerivAt (fun h : ℝ => μ * (T / h)) (-(μ * (T / H) / H)) H := by
  have h := (hasDerivAt_inv hH).const_mul (μ * T)
  convert h using 1
  · funext h; ring
  · field_simp

/-- **The writings have one sign**: ticks are used, bits are made. -/
theorem writings_never_negative (μ T H : ℝ) (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hH : 0 < H) :
    0 ≤ μ / H ∧ 0 ≤ μ * (T / H) / H := by
  constructor
  · positivity
  · positivity

/-- **After `j` steps inside a bounce**: kept `cos(jθ)`, turned back `−i·sin(jθ)`. -/
theorem turned_after_steps (θ : ℝ) (j : ℕ) :
    alike (Complex.cos θ) (-(Complex.I * Complex.sin θ)) ^ j =
      alike (Complex.cos (j * θ)) (-(Complex.I * Complex.sin (j * θ))) := by
  rw [pow_alike]
  have hp : Complex.cos θ + -(Complex.I * Complex.sin θ) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hm : Complex.cos θ - -(Complex.I * Complex.sin θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  have ep : Complex.exp (-(θ : ℂ) * Complex.I) ^ j = Complex.exp (-((j : ℂ) * θ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have em : Complex.exp ((θ : ℂ) * Complex.I) ^ j = Complex.exp (((j : ℂ) * θ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hp, hm, ep, em]
  have hc := Complex.two_cos ((j : ℂ) * θ)
  have hs := Complex.two_sin ((j : ℂ) * θ)
  congr 1
  · linear_combination (-(1 : ℂ) / 2) * hc
  · linear_combination (Complex.I / 2) * hs +
      ((Complex.exp (-((j : ℂ) * θ) * Complex.I) - Complex.exp (((j : ℂ) * θ) * Complex.I)) / 2) *
        Complex.I_mul_I

/-- **A whole bounce turns everything**: at a quarter turn over `n`, after `n` steps the turned
share is one. -/
theorem whole_bounce_is_one (n : ℕ) (hn : n ≠ 0) :
    Real.sin (n * (Real.pi / (2 * n))) ^ 2 = 1 := by
  have h : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  rw [h, Real.sin_pi_div_two]
  norm_num

/-- **Read at every step and added, it would be too little**: `n·sin²θ ≤ π²/(4n)`. -/
theorem every_step_would_be_too_little (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * Real.sin (Real.pi / (2 * n)) ^ 2 ≤ Real.pi ^ 2 / (4 * n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hθ : 0 ≤ Real.pi / (2 * n) := by positivity
  have hs : Real.sin (Real.pi / (2 * n)) ≤ Real.pi / (2 * n) := Real.sin_le hθ
  have hs0 : 0 ≤ Real.sin (Real.pi / (2 * n)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi hθ
    have : Real.pi / (2 * n) ≤ Real.pi / 1 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le one_pos
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      linarith
    simpa using this
  have hsq : Real.sin (Real.pi / (2 * n)) ^ 2 ≤ (Real.pi / (2 * n)) ^ 2 :=
    pow_le_pow_left₀ hs0 hs 2
  calc (n : ℝ) * Real.sin (Real.pi / (2 * n)) ^ 2 ≤ n * (Real.pi / (2 * n)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hn'.le
    _ = Real.pi ^ 2 / (4 * n) := by field_simp; ring

end TopDown.Horizon.MarkFromReading
