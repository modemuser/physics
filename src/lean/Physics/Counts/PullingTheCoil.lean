import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Physics.Stack.TheCoil

/-!
# PullingTheCoil

**Records:** CRY-1316
**Shows:**
- Proves the main results (R_lam_real_im, z_lam_at_zero_horiz_ray, z_lam_at_zero_vert_circle, z_lam_at_pi_div_two_horiz_circle, z_lam_at_pi_div_two_vert_ray, z_lam_horiz_log_spiral, z_lam_vert_log_spiral, hinge_N_eq_spiral_pitch_sq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.PullingTheCoil

open Real Complex
open Physics.Counts.ThreeCoordinates
open Physics.Stack.TheCoil

noncomputable def R_lam (lam : ℝ) (w : ℂ) : ℂ := Complex.exp (↑lam * I) * w

noncomputable def z_lam (lam : ℝ) (w : ℂ) : ℂ := Complex.exp (R_lam lam w)

noncomputable def R_lam_equiv (lam : ℝ) : ℂ ≃ ℂ where
  toFun w := R_lam lam w
  invFun z := R_lam (-lam) z
  left_inv w := by
    dsimp only
    unfold R_lam
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ↑(-lam) * I + ↑lam * I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only
    unfold R_lam
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ↑lam * I + ↑(-lam) * I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]

/-- For every pulling angle `lam`, `z_lam lam` is a bijection from the rotated strip onto `ℂ \ {0}`. -/
noncomputable def z_lam_strip_equiv (lam : ℝ) :
    {w : ℂ // -Real.pi < (R_lam lam w).im ∧ (R_lam lam w).im ≤ Real.pi} ≃ {z : ℂ // z ≠ 0} where
  toFun w := ⟨z_lam lam w.1, Complex.exp_ne_zero _⟩
  invFun z := ⟨R_lam (-lam) (expStripEquiv.symm z).1, by
    have hback : R_lam lam (R_lam (-lam) (expStripEquiv.symm z).1) = (expStripEquiv.symm z).1 :=
      (R_lam_equiv lam).right_inv (expStripEquiv.symm z).1
    rw [hback]
    exact (expStripEquiv.symm z).2⟩
  left_inv w := by
    ext1
    change R_lam (-lam) (Complex.log (Complex.exp (R_lam lam w.1))) = w.1
    rw [Complex.log_exp w.2.1 w.2.2]
    exact (R_lam_equiv lam).left_inv w.1
  right_inv z := by
    ext1
    change Complex.exp (R_lam lam (R_lam (-lam) (Complex.log z.1))) = z.1
    have hback : R_lam lam (R_lam (-lam) (Complex.log z.1)) = Complex.log z.1 :=
      (R_lam_equiv lam).right_inv (Complex.log z.1)
    rw [hback, Complex.exp_log z.2]

theorem R_lam_real_im (lam s c : ℝ) :
    (R_lam lam (↑s + ↑c * I)).re = s * Real.cos lam - c * Real.sin lam ∧
    (R_lam lam (↑s + ↑c * I)).im = s * Real.sin lam + c * Real.cos lam := by
  unfold R_lam
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  constructor <;> ring

theorem z_lam_at_zero_horiz_ray (s c : ℝ) :
    z_lam 0 (↑s + ↑c * I) = ↑(Real.exp s) * Complex.exp (↑c * I) := by
  unfold z_lam R_lam
  simp [Complex.exp_add, Complex.ofReal_exp]

theorem z_lam_at_zero_vert_circle (s c : ℝ) :
    ‖z_lam 0 (↑c + ↑s * I)‖ = Real.exp c := by
  unfold z_lam R_lam
  simp [Complex.norm_exp]

theorem z_lam_at_pi_div_two_horiz_circle (s c : ℝ) :
    ‖z_lam (Real.pi / 2) (↑s + ↑c * I)‖ = Real.exp (-c) := by
  unfold z_lam R_lam
  rw [Complex.norm_exp, show (Complex.exp (↑(Real.pi / 2) * I) * (↑s + ↑c * I)).re = -c by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp]

theorem z_lam_at_pi_div_two_vert_ray (s c : ℝ) :
    z_lam (Real.pi / 2) (↑c + ↑s * I) = ↑(Real.exp (-s)) * Complex.exp (↑c * I) := by
  unfold z_lam R_lam
  have hrot : Complex.exp (↑(Real.pi / 2) * I) * (↑c + ↑s * I) = ↑(-s) + ↑c * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Complex.ext <;> simp <;> ring
  rw [hrot, Complex.exp_add, Complex.ofReal_exp]

/-- For `0 < lam < π/2`, the horizontal line `s + c * I` maps to the logarithmic spiral
`‖z_lam‖ = exp(ϑ * (cos lam / sin lam) - c / sin lam)` where `ϑ = s sin lam + c cos lam`. -/
theorem z_lam_horiz_log_spiral (lam s c : ℝ) (h0 : 0 < lam) (hpi : lam < Real.pi / 2) :
    let ϑ := s * Real.sin lam + c * Real.cos lam
    ‖z_lam lam (↑s + ↑c * I)‖ =
      Real.exp (ϑ * (Real.cos lam / Real.sin lam) - c / Real.sin lam) := by
  have hsin_pos : 0 < Real.sin lam :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hre_im := R_lam_real_im lam s c
  unfold z_lam
  rw [Complex.norm_exp, hre_im.1]
  congr 1
  have hsc : Real.sin lam ^ 2 + Real.cos lam ^ 2 = 1 := Real.sin_sq_add_cos_sq lam
  field_simp [hsin_pos.ne']
  have h1 : c * (Real.sin lam ^ 2 + Real.cos lam ^ 2) = c := by rw [hsc]; ring
  linarith

/-- Orthogonal logarithmic spiral for vertical lines `c + s * I` (`0 < lam < π/2`). -/
theorem z_lam_vert_log_spiral (lam s c : ℝ) (h0 : 0 < lam) (hpi : lam < Real.pi / 2) :
    let ϑ := c * Real.sin lam + s * Real.cos lam
    ‖z_lam lam (↑c + ↑s * I)‖ =
      Real.exp (-ϑ * (Real.sin lam / Real.cos lam) + c / Real.cos lam) := by
  have hcos_pos : 0 < Real.cos lam :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩
  have hre_im := R_lam_real_im lam c s
  unfold z_lam
  rw [Complex.norm_exp, hre_im.1]
  congr 1
  have hsc : Real.sin lam ^ 2 + Real.cos lam ^ 2 = 1 := Real.sin_sq_add_cos_sq lam
  field_simp [hcos_pos.ne']
  have h1 : c * (Real.sin lam ^ 2 + Real.cos lam ^ 2) = c := by rw [hsc]; ring
  linarith

/-- Parametrisation link to `Hinge`: the clock `h.N` equals the squared spiral pitch `cot^2(h.lambda)`. -/
theorem hinge_N_eq_spiral_pitch_sq (h : Hinge) :
    h.N = (Real.cos h.lambda / Real.sin h.lambda) ^ 2 :=
  h.N_eq_cot_sq_lambda

#print axioms R_lam_equiv
#print axioms z_lam_strip_equiv
#print axioms R_lam_real_im
#print axioms z_lam_at_zero_horiz_ray
#print axioms z_lam_at_zero_vert_circle
#print axioms z_lam_at_pi_div_two_horiz_circle
#print axioms z_lam_at_pi_div_two_vert_ray
#print axioms z_lam_horiz_log_spiral
#print axioms z_lam_vert_log_spiral
#print axioms hinge_N_eq_spiral_pitch_sq

end Physics.Counts.PullingTheCoil
