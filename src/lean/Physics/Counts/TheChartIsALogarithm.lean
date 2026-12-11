import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.TheSquareDoublesTheAngle
import Physics.Counts.TheAngleIsTheGradient

/-!
# TheChartIsALogarithm

**Records:** CRY-1314
**Shows:**
- Proves the main results (phi_eq_half_log, phi_eq_log_tan, N_eq_exp_neg_two_phi_hinge, composite_square_then_log, area_factor_eq_inv_four_alpha_omega, phiOfTheta_eq_hinge_phi, cos_div_one_sub_sin_eq_exp_phiOfTheta, stereo North eq exp) on the module's objects.
**Does not show:**
- Does not relate `area_factor = 1/(4 alpha omega)` to earlier stage's lattice area ratio `psi^4` (tested in K1).
**Rests on:** ClockRule, PositiveShares
-/

namespace Physics.Counts.TheChartIsALogarithm

open Real Complex
open Physics.Counts.ThreeCoordinates
open Physics.Counts.TheSquareDoublesTheAngle
open Physics.Counts.TheAngleIsTheGradient

theorem phi_eq_half_log (h : Hinge) :
    h.phi = (1 / 2) * Real.log (h.omega / h.alpha) := rfl

theorem phi_eq_log_tan (h : Hinge) :
    h.phi = Real.log (Real.tan h.lambda) :=
  h.phi_eq_log_tan_lambda

theorem N_eq_exp_neg_two_phi_hinge (h : Hinge) :
    h.N = Real.exp (-2 * h.phi) :=
  h.N_eq_exp_neg_two_phi

/-- Composite "square then logarithm": `(amp h)^2` gives `sin theta = omega - alpha` and
taking `tanh(phi)` with `exp(phi) = tan(arg(amp h))` recovers `sin theta = tanh phi`. -/
theorem composite_square_then_log (h : Hinge) :
    -(amp h ^ 2).re = Real.tanh h.phi ∧ Real.sin h.theta = Real.tanh h.phi := by
  refine ⟨?_, ?_⟩
  · rw [(amp_sq_circle h).2, ← h.tanh_phi]
  · rw [h.sin_theta, h.tanh_phi]

theorem area_factor_eq_inv_four_alpha_omega (h : Hinge) :
    (Real.cos h.theta)⁻¹ ^ 2 = 1 / (4 * h.alpha * h.omega) := by
  have hsq : Real.cos h.theta ^ 2 = 4 * h.alpha * h.omega := by
    linarith [h.alpha_omega_eq_cos_sq_div_four]
  have hc : Real.cos h.theta ≠ 0 := by
    have hth := h.theta_mem_Ioo
    exact (Real.cos_pos_of_mem_Ioo hth).ne'
  rw [inv_pow, hsq]
  ring

/-! ## Mercator's chart on S² \ {N, S} as stereographic projection + complex logarithm -/

/-- Chart height `phi(theta) = (1/2) log((1 + sin theta)/(1 - sin theta))` for `theta ∈ (-π/2, π/2)`. -/
noncomputable def phiOfTheta (θ : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))

theorem phiOfTheta_eq_hinge_phi (θ : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    phiOfTheta θ.1 = (Hinge.ofTheta θ).phi := by
  unfold phiOfTheta Hinge.phi Hinge.ofTheta
  dsimp only
  have h1 : (1 + Real.sin θ.1) / 2 / ((1 - Real.sin θ.1) / 2) = (1 + Real.sin θ.1) / (1 - Real.sin θ.1) := by
    have hs : 1 - Real.sin θ.1 ≠ 0 := by
      have := (Hinge.ofTheta θ).alpha_pos
      dsimp [Hinge.ofTheta] at this
      linarith
    field_simp [hs]
  rw [h1]

/-- North-pole stereographic projection of `(theta, beta)` onto `ℂ`. -/
noncomputable def stereoNorth (θ β : ℝ) : ℂ :=
  ↑(Real.cos θ / (1 - Real.sin θ)) * Complex.exp (↑β * I)

theorem cos_div_one_sub_sin_eq_exp_phiOfTheta (θ : ℝ)
    (ht1 : -(Real.pi / 2) < θ) (ht2 : θ < Real.pi / 2) :
    Real.cos θ / (1 - Real.sin θ) = Real.exp (phiOfTheta θ) := by
  have hth : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨ht1, ht2⟩
  set h : Hinge := Hinge.ofTheta ⟨θ, hth⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hth
  have h1ms_pos : 0 < 1 - Real.sin θ := by linarith [h.alpha_pos, show h.alpha = (1 - Real.sin θ) / 2 from rfl]
  have h1ps_pos : 0 < 1 + Real.sin θ := by linarith [h.omega_pos, show h.omega = (1 + Real.sin θ) / 2 from rfl]
  have hq : 0 < (1 + Real.sin θ) / (1 - Real.sin θ) := div_pos h1ps_pos h1ms_pos
  have hrhs_sq : Real.exp (phiOfTheta θ) ^ 2 = (1 + Real.sin θ) / (1 - Real.sin θ) := by
    unfold phiOfTheta
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * ((1 / 2) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))) =
      Real.log ((1 + Real.sin θ) / (1 - Real.sin θ)) by ring, Real.exp_log hq]
  have hlhs_sq : (Real.cos θ / (1 - Real.sin θ)) ^ 2 = (1 + Real.sin θ) / (1 - Real.sin θ) := by
    have hsc : Real.cos θ ^ 2 = (1 - Real.sin θ) * (1 + Real.sin θ) := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [div_pow, hsc]
    field_simp [h1ms_pos.ne']
  have hlhs_nonneg : 0 ≤ Real.cos θ / (1 - Real.sin θ) := div_nonneg hcos_pos.le h1ms_pos.le
  have hrhs_nonneg : 0 ≤ Real.exp (phiOfTheta θ) := (Real.exp_pos _).le
  exact (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp (hlhs_sq.trans hrhs_sq.symm)

theorem stereoNorth_eq_exp (θ β : ℝ) (ht1 : -(Real.pi / 2) < θ) (ht2 : θ < Real.pi / 2) :
    stereoNorth θ β = Complex.exp (↑(phiOfTheta θ) + ↑β * I) := by
  unfold stereoNorth
  rw [cos_div_one_sub_sin_eq_exp_phiOfTheta θ ht1 ht2, Complex.exp_add, Complex.ofReal_exp]

/-- Mercator bijection `(-π/2, π/2) × (ℝ / 2πℤ) ≃ ℝ × (ℝ / 2πℤ)`. -/
noncomputable def mercatorEquiv :
    Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) × AddCircle (2 * Real.pi) ≃
      ℝ × AddCircle (2 * Real.pi) :=
  (Hinge.equivTheta.symm.trans Hinge.equivPhi).toEquiv.prodCongr (Equiv.refl _)

theorem mercatorEquiv_apply (θ : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (β : AddCircle (2 * Real.pi)) :
    mercatorEquiv (θ, β) = (phiOfTheta θ.1, β) := by
  change ((Hinge.equivPhi (Hinge.equivTheta.symm θ)), β) = (phiOfTheta θ.1, β)
  rw [phiOfTheta_eq_hinge_phi]
  rfl

/-- Conformality of Mercator's chart: the sphere metric coefficient ratio along `phi` and `beta`
equals `cos²(gd φ) = (cosh φ)⁻²`, so `dθ² + cos²θ dβ² = cos²θ (dφ² + dβ²)`. -/
theorem mercator_conformal_metric (φ : ℝ) :
    HasDerivAt gd (Real.cos (gd φ)) φ ∧
      (Real.cos (gd φ)) ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hd := hasDerivAt_gd φ
    rwa [← gd_cos_eq_sech] at hd
  · rw [gd_cos_eq_sech]

/-- Linear scale factor `sec θ = cosh φ` and area factor `sec² θ = cosh² φ = 1/(4 α ω)`. -/
theorem mercator_scale_and_area_factors (h : Hinge) :
    (Real.cos h.theta)⁻¹ = Real.cosh h.phi ∧
      (Real.cos h.theta)⁻¹ ^ 2 = Real.cosh h.phi ^ 2 ∧
      (Real.cos h.theta)⁻¹ ^ 2 = 1 / (4 * h.alpha * h.omega) := by
  have hcos : Real.cos h.theta = (Real.cosh h.phi)⁻¹ := by
    rw [h.theta_eq_gd_phi, gd_cos_eq_sech]
  refine ⟨by rw [hcos, inv_inv], by rw [hcos, inv_inv], area_factor_eq_inv_four_alpha_omega h⟩

#print axioms phi_eq_half_log
#print axioms phi_eq_log_tan
#print axioms N_eq_exp_neg_two_phi_hinge
#print axioms composite_square_then_log
#print axioms area_factor_eq_inv_four_alpha_omega
#print axioms phiOfTheta_eq_hinge_phi
#print axioms cos_div_one_sub_sin_eq_exp_phiOfTheta
#print axioms stereoNorth_eq_exp
#print axioms mercatorEquiv
#print axioms mercatorEquiv_apply
#print axioms mercator_conformal_metric
#print axioms mercator_scale_and_area_factors

end Physics.Counts.TheChartIsALogarithm
