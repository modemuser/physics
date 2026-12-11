import Mathlib
import Physics.PutIns
import Physics.Counts.ThreeCoordinates
import Physics.Counts.TheSquareDoublesTheAngle

/-!
# The Step (`TheStep`)

**Records:** CRY-1583
**Shows:**
- §1 `step_field_identities`, `step_rat_identities`, `step_real_identities`: algebraic identities of `(α, ω, u)` over any field (`ℚ`, `ℝ`).
- §2 `cos_theta_cosh_phi_eq_one`, `step_hinge_identities`: full bundle on `h : Hinge`.
**Does not show:**
- `Hinge` (`alpha > 0`, `omega > 0`, `alpha + omega = 1`) and the readings of `N`, `psi`, `theta`, `phi`, `lambda` from `ThreeCoordinates`.
- That `N` is the physical clock rate or `(2ω)²` is the physical ruler (carried as readings in Part II and Part III §3; see `G6`).
**Rests on:** ShareBudget
-/

namespace Physics.Counts.TheStep

open Real
open Physics.PutIns
open Physics.Counts.ThreeCoordinates

/-! ## §1 Algebraic identities over any field (`ℚ`, `ℝ`, ...) -/

theorem step_field_identities {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {α ω u : K} (hsum : ShareBudget α ω) (hu : u = ω - α) (hω : ω ≠ 0) :
    1 - u = 2 * α ∧
    1 + u = 2 * ω ∧
    (1 + u ≠ 0) ∧
    α / ω = (1 - u) / (1 + u) ∧
    (2 * ω) ^ 2 = (1 + u) ^ 2 ∧
    (α / ω) * (2 * ω) ^ 2 = 4 * α * ω ∧
    4 * α * ω = 1 - u ^ 2 := by
  have h1 : 1 - u = 2 * α := by
    rw [hu, ← hsum]; ring
  have h2u : 1 + u = 2 * ω := by
    rw [hu, ← hsum]; ring
  have h1u : 1 + u ≠ 0 := by
    rw [h2u]; exact mul_ne_zero h2 hω
  refine ⟨h1, h2u, h1u, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2u]
    field_simp [h2, hω]
  · rw [h2u]
  · field_simp [hω]; ring
  · calc 4 * α * ω = (α + ω) ^ 2 - (ω - α) ^ 2 := by ring
      _ = 1 ^ 2 - u ^ 2 := by rw [hsum, hu]
      _ = 1 - u ^ 2 := by ring

theorem step_rat_identities {α ω u : ℚ} (hsum : ShareBudget α ω) (hu : u = ω - α) (hω : ω ≠ 0) :
    1 - u = 2 * α ∧
    1 + u = 2 * ω ∧
    α / ω = (1 - u) / (1 + u) ∧
    (2 * ω) ^ 2 = (1 + u) ^ 2 ∧
    (α / ω) * (2 * ω) ^ 2 = 4 * α * ω ∧
    4 * α * ω = 1 - u ^ 2 := by
  have h := step_field_identities (K := ℚ) (by norm_num) hsum hu hω
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem step_real_identities {α ω u : ℝ} (hsum : ShareBudget α ω) (hu : u = ω - α) (hω : ω ≠ 0) :
    1 - u = 2 * α ∧
    1 + u = 2 * ω ∧
    α / ω = (1 - u) / (1 + u) ∧
    (2 * ω) ^ 2 = (1 + u) ^ 2 ∧
    (α / ω) * (2 * ω) ^ 2 = 4 * α * ω ∧
    4 * α * ω = 1 - u ^ 2 := by
  have h := step_field_identities (K := ℝ) (by norm_num) hsum hu hω
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-! ## §2 Full step identities on `Batch20.ThreeCoordinates.Hinge` -/

theorem cos_theta_cosh_phi_eq_one (h : Hinge) : Real.cos h.theta * Real.cosh h.phi = 1 := by
  have hcos_pos : 0 < Real.cos h.theta := Real.cos_pos_of_mem_Ioo h.theta_mem_Ioo
  have hcosh_pos : 0 < Real.cosh h.phi := Real.cosh_pos h.phi
  have hcos_sq : Real.cos h.theta ^ 2 = 1 - h.u ^ 2 := by
    have h4 := h.alpha_omega_eq_cos_sq_div_four
    have hr := (step_real_identities h.sum_one (rfl : h.u = h.omega - h.alpha) h.omega_pos.ne').2.2.2.2.2
    linarith
  have hcosh_sq : Real.cosh h.phi ^ 2 * (1 - h.u ^ 2) = 1 := by
    have hch : Real.cosh h.phi ≠ 0 := hcosh_pos.ne'
    have htanh : Real.tanh h.phi = h.u := h.tanh_phi
    have hid := Real.cosh_sq_sub_sinh_sq h.phi
    rw [← htanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]
    linarith [hid]
  have hprod_sq : (Real.cos h.theta * Real.cosh h.phi) ^ 2 = 1 := by
    calc (Real.cos h.theta * Real.cosh h.phi) ^ 2
        = Real.cosh h.phi ^ 2 * Real.cos h.theta ^ 2 := by ring
      _ = Real.cosh h.phi ^ 2 * (1 - h.u ^ 2) := by rw [hcos_sq]
      _ = 1 := hcosh_sq
  have hpos : 0 ≤ Real.cos h.theta * Real.cosh h.phi := mul_nonneg hcos_pos.le hcosh_pos.le
  nlinarith

theorem step_hinge_identities (h : Hinge) :
    1 - h.u = 2 * h.alpha ∧
    1 + h.u = 2 * h.omega ∧
    h.N = (1 - h.u) / (1 + h.u) ∧
    h.psi ^ 2 = (1 + h.u) ^ 2 ∧
    h.N * h.psi ^ 2 = 4 * h.alpha * h.omega ∧
    4 * h.alpha * h.omega = 1 - h.u ^ 2 ∧
    h.N = Real.exp (-2 * h.phi) ∧
    Real.cos h.theta ^ 2 = 4 * h.alpha * h.omega ∧
    Real.cos h.theta * Real.cosh h.phi = 1 ∧
    Real.sqrt h.alpha = Real.cos h.lambda ∧
    Real.sqrt h.omega = Real.sin h.lambda ∧
    Real.tan h.lambda = Real.exp h.phi ∧
    h.theta = 2 * h.lambda - Real.pi / 2 := by
  have hr := step_real_identities h.sum_one rfl h.omega_pos.ne'
  refine ⟨hr.1, hr.2.1, ?_, ?_, ?_, hr.2.2.2.2.2,
    h.N_eq_exp_neg_two_phi, ?_, cos_theta_cosh_phi_eq_one h,
    h.cos_lambda.symm, h.sin_lambda.symm, h.tan_lambda_eq_exp_phi,
    h.theta_eq_two_lambda_sub_pi_div_two⟩
  · unfold Hinge.N; exact hr.2.2.1
  · unfold Hinge.psi; exact hr.2.2.2.1
  · unfold Hinge.N Hinge.psi; exact hr.2.2.2.2.1
  · linarith [h.alpha_omega_eq_cos_sq_div_four]

end Physics.Counts.TheStep
