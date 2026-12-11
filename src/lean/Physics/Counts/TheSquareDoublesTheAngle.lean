import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.ThreeCoordinates

/-!
# TheSquareDoublesTheAngle

**Records:** CRY-1313
**Shows:**
- Proves the main results (amp norm Sq, amp norm eq one, amp_eq_exp, amp_sq, amp_sq_eq_exp, amp_arg, amp_sq_arg, amp_sq_circle) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** PositiveShares
-/

namespace Physics.Counts.TheSquareDoublesTheAngle

open Complex Real
open Physics.Counts.ThreeCoordinates

/-- The unit complex amplitude in the membrane: `a = sqrt alpha + i sqrt omega`. -/
noncomputable def amp (h : Hinge) : ℂ :=
  ⟨Real.sqrt h.alpha, Real.sqrt h.omega⟩

theorem amp_normSq (h : Hinge) : Complex.normSq (amp h) = 1 := by
  unfold amp
  rw [Complex.normSq_mk, Real.mul_self_sqrt h.alpha_pos.le, Real.mul_self_sqrt h.omega_pos.le]
  exact h.sum_one

theorem amp_norm_eq_one (h : Hinge) : ‖amp h‖ = 1 := by
  have hsq : ‖amp h‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, amp_normSq]
  nlinarith [norm_nonneg (amp h)]

theorem amp_eq_exp (h : Hinge) : amp h = Complex.exp (↑h.lambda * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    h.cos_lambda, h.sin_lambda]
  apply Complex.ext <;> simp [amp]

theorem amp_sq (h : Hinge) :
    amp h ^ 2 = ⟨h.alpha - h.omega, 2 * Real.sqrt (h.alpha * h.omega)⟩ := by
  unfold amp
  have ha := h.alpha_pos.le
  have ho := h.omega_pos.le
  rw [sq]
  apply Complex.ext
  · simp [Complex.mul_re, Real.mul_self_sqrt ha, Real.mul_self_sqrt ho]
  · simp [Complex.mul_im]
    rw [← Real.sqrt_mul ha, ← Real.sqrt_mul ho, mul_comm h.omega h.alpha]
    ring

theorem amp_sq_eq_exp (h : Hinge) :
    amp h ^ 2 = Complex.exp (2 * ↑h.lambda * I) := by
  rw [amp_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem amp_arg (h : Hinge) : Complex.arg (amp h) = h.lambda := by
  rw [amp_eq_exp, Complex.exp_mul_I]
  have hlam := h.lambda_mem_Ioo
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hlam.1, Real.pi_pos], by linarith [hlam.2, Real.pi_pos]⟩

theorem amp_sq_arg (h : Hinge) : Complex.arg (amp h ^ 2) = 2 * Complex.arg (amp h) := by
  rw [amp_arg, amp_sq_eq_exp]
  have h2 : (2 * ↑h.lambda * I : ℂ) = ↑(2 * h.lambda) * I := by push_cast; ring
  rw [h2, Complex.exp_mul_I]
  have hlam := h.lambda_mem_Ioo
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hlam.1, Real.pi_pos], by linarith [hlam.2]⟩

theorem amp_sq_circle (h : Hinge) :
    (amp h ^ 2).im = h.tau ∧ -(amp h ^ 2).re = h.u := by
  rw [amp_sq]
  refine ⟨rfl, ?_⟩
  simp [Hinge.u]

theorem amp_sq_eq_neg_I_mul_circle (h : Hinge) :
    -I * (amp h ^ 2) = Complex.exp (↑h.theta * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    h.cos_theta, h.sin_theta, amp_sq]
  apply Complex.ext <;> simp [Hinge.tau, Hinge.u]

theorem sq_two_to_one (a b : ℂ) : a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  rw [← sub_eq_zero, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

theorem alpha_omega_eq_re_im_sq (h : Hinge) :
    h.alpha * h.omega = ((amp h).re * (amp h).im) ^ 2 := by
  simp only [amp, mul_pow, Real.sq_sqrt h.alpha_pos.le, Real.sq_sqrt h.omega_pos.le]

theorem N_eq_cot_sq (h : Hinge) :
    h.N = (Real.cos h.lambda / Real.sin h.lambda) ^ 2 :=
  h.N_eq_cot_sq_lambda

theorem psi_sq_eq_four_sin_pow_four (h : Hinge) :
    h.psi ^ 2 = 4 * Real.sin h.lambda ^ 4 := by
  unfold Hinge.psi
  rw [← h.sin_sq_lambda]
  ring

theorem crossing_time_in_lambda (h : Hinge) :
    h.psi ^ 2 * (h.omega / h.alpha) = 4 * Real.sin h.lambda ^ 6 / Real.cos h.lambda ^ 2 := by
  unfold Hinge.psi
  rw [← h.sin_sq_lambda, ← h.cos_sq_lambda]
  have hc : Real.cos h.lambda ^ 2 ≠ 0 := by rw [h.cos_sq_lambda]; exact h.alpha_pos.ne'
  field_simp [hc]
  ring

#print axioms amp_normSq
#print axioms amp_norm_eq_one
#print axioms amp_eq_exp
#print axioms amp_sq
#print axioms amp_sq_eq_exp
#print axioms amp_arg
#print axioms amp_sq_arg
#print axioms amp_sq_circle
#print axioms amp_sq_eq_neg_I_mul_circle
#print axioms sq_two_to_one
#print axioms alpha_omega_eq_re_im_sq
#print axioms N_eq_cot_sq
#print axioms psi_sq_eq_four_sin_pow_four
#print axioms crossing_time_in_lambda

end Physics.Counts.TheSquareDoublesTheAngle
