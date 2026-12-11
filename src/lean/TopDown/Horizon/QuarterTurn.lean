import Mathlib
import TopDown.Floor.Twist
import TopDown.Horizon.MirrorBehindHorizon
import TopDown.Horizon.WaysBalance
import TopDown.Floor.AngleAlgebra

/-!
# The mirror behind a horizon is a quarter turn of the rapidity (BOT-241) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-242
**Shows:**
- (1) `tanh_shift`: `tanh (φ + iπ/2) = 1/tanh φ`. No condition (division by nothing is nothing in Lean's field, and both sides agree).
- (2) `shares_shift`: with `u = tanh φ ≠ 0`, the shift sends `(α, ω)` to `(−α/u, ω/u)`; the shares still add to one (`shares_shift_sum`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.QuarterTurn

open Complex

/-- The share of ticks in the field `u`, over ℂ. -/
noncomputable def aC (u : ℂ) : ℂ := (1 - u) / 2
/-- The share of bits in the field `u`, over ℂ. -/
noncomputable def wC (u : ℂ) : ℂ := (1 + u) / 2
/-- The clock `α/ω` in the field `u`. -/
noncomputable def clockC (u : ℂ) : ℂ := aC u / wC u
/-- The quarter turn of the rapidity in the imaginary direction. -/
noncomputable def shift (φ : ℂ) : ℂ := φ + I * ((Real.pi : ℂ) / 2)

/-! ## Bridge to the real definitions -/

theorem aC_real (r : ℝ) : aC (r : ℂ) = ((TopDown.Floor.Twist.α r : ℝ) : ℂ) := by
  unfold aC TopDown.Floor.Twist.α; push_cast; ring

theorem wC_real (r : ℝ) : wC (r : ℂ) = ((TopDown.Floor.Twist.ω r : ℝ) : ℂ) := by
  unfold wC TopDown.Floor.Twist.ω; push_cast; ring

theorem clockC_real (r : ℝ) : clockC (r : ℂ) = ((TopDown.Horizon.MirrorBehindHorizon.N r : ℝ) : ℂ) := by
  unfold clockC aC wC TopDown.Horizon.MirrorBehindHorizon.N; push_cast
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-! ## The shift on cosh, sinh, tanh, exp -/

theorem cosh_shift (φ : ℂ) : cosh (shift φ) = I * sinh φ := by
  unfold shift
  rw [Complex.cosh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem sinh_shift (φ : ℂ) : sinh (shift φ) = I * cosh φ := by
  unfold shift
  rw [Complex.sinh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem exp_shift (φ : ℂ) : exp (shift φ) = I * exp φ := by
  unfold shift
  rw [Complex.exp_add, mul_comm (I : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- **(1)** The quarter turn sends `tanh φ` to `1/tanh φ`. -/
theorem tanh_shift (φ : ℂ) : tanh (shift φ) = 1 / tanh φ := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, sinh_shift, cosh_shift,
    one_div_div]
  by_cases h : I * sinh φ = 0
  · have : sinh φ = 0 := by simpa [Complex.I_ne_zero] using h
    simp [this]
  · rw [mul_div_mul_left _ _ Complex.I_ne_zero]

/-! ## (2) The shares -/

/-- **(2)** The shift sends `(α, ω)` to `(−α/u, ω/u)`. -/
theorem shares_shift (φ : ℂ) (hu : tanh φ ≠ 0) :
    aC (tanh (shift φ)) = -aC (tanh φ) / tanh φ ∧ wC (tanh (shift φ)) = wC (tanh φ) / tanh φ := by
  rw [tanh_shift]; unfold aC wC; constructor <;> field_simp <;> ring

theorem shares_shift_sum (φ : ℂ) : aC (tanh (shift φ)) + wC (tanh (shift φ)) = 1 := by
  unfold aC wC; ring

/-- The same as `Twist.mirror_shares`, for the real field: the real mirror is the shift. -/
theorem shares_shift_real (r : ℝ) (hr : r ≠ 0) :
    aC ((1 / r : ℝ) : ℂ) = ((-TopDown.Floor.Twist.α r / r : ℝ) : ℂ) ∧
      wC ((1 / r : ℝ) : ℂ) = ((TopDown.Floor.Twist.ω r / r : ℝ) : ℂ) := by
  rw [aC_real, wC_real, (TopDown.Floor.Twist.mirror_shares r hr).1, (TopDown.Floor.Twist.mirror_shares r hr).2]
  exact ⟨rfl, rfl⟩

/-! ## (3) The clock -/

theorem clock_eq_exp (φ : ℂ) (hc : cosh φ ≠ 0) : clockC (tanh φ) = exp (-(2 * φ)) := by
  unfold clockC aC wC
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0), Complex.tanh_eq_sinh_div_cosh]
  have e1 : exp φ = cosh φ + sinh φ := by rw [← Complex.cosh_add_sinh]
  have e2 : exp (-φ) = cosh φ - sinh φ := by
    rw [← Complex.cosh_add_sinh, Complex.cosh_neg, Complex.sinh_neg]; ring
  have hne : exp φ ≠ 0 := Complex.exp_ne_zero φ
  have h3 : exp (-(2 * φ)) = exp (-φ) / exp φ := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [h3, e1, e2] at *
  rw [e1] at hne
  field_simp

/-- **(3)** The shift multiplies the clock by `−1`. -/
theorem clock_shift (φ : ℂ) (hc : cosh φ ≠ 0) (hs : sinh φ ≠ 0) :
    clockC (tanh (shift φ)) = -clockC (tanh φ) := by
  have hc' : cosh (shift φ) ≠ 0 := by rw [cosh_shift]; exact mul_ne_zero Complex.I_ne_zero hs
  rw [clock_eq_exp _ hc', clock_eq_exp _ hc]
  unfold shift
  have : -(2 * (φ + I * ((Real.pi : ℂ) / 2))) = -(2 * φ) + (-(Real.pi : ℂ)) * I := by ring
  rw [this, Complex.exp_add, neg_mul, Complex.exp_neg ((Real.pi : ℂ) * I), Complex.exp_pi_mul_I]
  simp

/-- The same with the mirror written as `u ↦ 1/u` (as `clock_inside_is_minus_mirror`). -/
theorem clockC_inv (u : ℂ) (hu : u ≠ 0) (h1 : 1 + u ≠ 0) : clockC (1 / u) = -clockC u := by
  unfold clockC aC wC
  have h2 : 1 + 1 / u ≠ 0 := by
    intro h; apply h1; field_simp at h; linear_combination h
  have h3 : (1 + u) / 2 ≠ 0 := by simpa using h1
  have h4 : (1 + 1 / u) / 2 ≠ 0 := by simpa using h2
  have h5 : u + 1 ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- `e^φ` is multiplied by `i`. -/
theorem exp_shift' (φ : ℂ) : exp (shift φ) = I * exp φ := exp_shift φ

/-! ## (4) The swap of ticks and bits -/

theorem shares_neg (φ : ℂ) :
    aC (tanh (-φ)) = wC (tanh φ) ∧ wC (tanh (-φ)) = aC (tanh φ) := by
  rw [Complex.tanh_neg]; unfold aC wC; constructor <;> ring

theorem clock_neg (φ : ℂ) (hc : cosh φ ≠ 0) :
    clockC (tanh (-φ)) = 1 / clockC (tanh φ) := by
  have hc' : cosh (-φ) ≠ 0 := by rwa [Complex.cosh_neg]
  rw [clock_eq_exp _ hc', clock_eq_exp _ hc, one_div, ← Complex.exp_neg]; congr 1; ring

theorem exp_neg_shift (φ : ℂ) : exp (-φ) = 1 / exp φ := by
  rw [Complex.exp_neg, one_div]

/-! ## (5) Orders -/

theorem tanh_shift_twice (φ : ℂ) : tanh (shift (shift φ)) = tanh φ := by
  rw [tanh_shift, tanh_shift, one_div_one_div]

theorem exp_shift_twice (φ : ℂ) : exp (shift (shift φ)) = -exp φ := by
  rw [exp_shift, exp_shift]; rw [← mul_assoc, Complex.I_mul_I]; ring

theorem exp_shift_four (φ : ℂ) : exp (shift (shift (shift (shift φ)))) = exp φ := by
  rw [exp_shift_twice (shift (shift φ)), exp_shift_twice]; ring

theorem clock_shift_twice (φ : ℂ) (hc : cosh φ ≠ 0) (hs : sinh φ ≠ 0) :
    clockC (tanh (shift (shift φ))) = clockC (tanh φ) := by
  have hc1 : cosh (shift φ) ≠ 0 := by rw [cosh_shift]; exact mul_ne_zero Complex.I_ne_zero hs
  have hs1 : sinh (shift φ) ≠ 0 := by rw [sinh_shift]; exact mul_ne_zero Complex.I_ne_zero hc
  rw [clock_shift _ hc1 hs1, clock_shift _ hc hs, neg_neg]

/-- After one, two and three shifts `e^φ` has changed (factors `i`, `−1`, `−i`). -/
theorem exp_shift_ne (φ : ℂ) :
    exp (shift φ) ≠ exp φ ∧ exp (shift (shift φ)) ≠ exp φ ∧
      exp (shift (shift (shift φ))) ≠ exp φ := by
  have h0 : exp φ ≠ 0 := Complex.exp_ne_zero φ
  refine ⟨?_, ?_, ?_⟩
  · rw [exp_shift]; intro h
    have : (I - 1) * exp φ = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · have := congrArg Complex.re h; simp at this
    · exact h0 h
  · rw [exp_shift_twice]; intro h
    have : (2 : ℂ) * exp φ = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · norm_num at h
    · exact h0 h
  · rw [exp_shift, exp_shift_twice]; intro h
    have : (I + 1) * exp φ = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · have := congrArg Complex.re h; simp at this
    · exact h0 h

/-! ## (6) No real move gives the mirror -/

theorem abs_inv_gt_one (x : ℝ) (h0 : x ≠ 0) (h1 : |x| < 1) : 1 < |1 / x| := by
  rw [abs_div, abs_one]
  exact one_lt_one_div (abs_pos.2 h0) h1

theorem tanh_ne_mirror (s φ : ℝ) (hφ : φ ≠ 0) : Real.tanh s ≠ 1 / Real.tanh φ := by
  intro h
  have h0 : Real.tanh φ ≠ 0 := by
    intro h'
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact hφ (Real.sinh_eq_zero.1 h')
    · exact (Real.cosh_pos φ).ne' h'
  have a := abs_inv_gt_one _ h0 (abs_lt.2 ⟨Real.neg_one_lt_tanh φ, Real.tanh_lt_one φ⟩)
  have b : |Real.tanh s| < 1 := abs_lt.2 ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  rw [h] at b; linarith

theorem real_shift_not_mirror (φ t : ℝ) (hφ : φ ≠ 0) :
    Real.tanh (φ + t) ≠ 1 / Real.tanh φ := tanh_ne_mirror _ φ hφ

theorem real_flip_shift_not_mirror (φ t : ℝ) (hφ : φ ≠ 0) :
    Real.tanh (-φ + t) ≠ 1 / Real.tanh φ := tanh_ne_mirror _ φ hφ

/-! ## The angle -/

/-- With `α = cos² ψ`, `ω = sin² ψ`, `u = ω − α`: a `ψ'` whose squares are the mirrored shares has
`tan² ψ' = −tan² ψ`. -/
theorem psi_shift (ψ ψ' : ℂ) (hc : cos ψ ≠ 0) (hu : sin ψ ^ 2 - cos ψ ^ 2 ≠ 0)
    (h1 : cos ψ' ^ 2 = -(cos ψ ^ 2) / (sin ψ ^ 2 - cos ψ ^ 2))
    (h2 : sin ψ' ^ 2 = sin ψ ^ 2 / (sin ψ ^ 2 - cos ψ ^ 2)) :
    (sin ψ' / cos ψ') ^ 2 = -((sin ψ / cos ψ) ^ 2) := by
  rw [div_pow, div_pow, h1, h2]
  field_simp

end TopDown.Horizon.QuarterTurn
