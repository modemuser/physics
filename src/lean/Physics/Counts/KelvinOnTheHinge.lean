import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Gravity.TheTwoRulesOnTheHinge
import Physics.Counts.AnyBoxTurnedInsideOut
import Physics.Counts.TheMirrorIsAQuarter

/-!
# KelvinOnTheHinge

**Records:** CRY-1321
**Shows:**
- Proves the main results (limit_sphere_complex_quarter_turn, kelvinImageHinge_phi, kelvin_N_mobius_on_hinge, kelvin_neg_N_iff_limit) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.KelvinOnTheHinge

open Real Complex
open Physics.Counts.ThreeCoordinates
open Physics.Gravity.TheTwoRulesOnTheHinge
open Physics.Counts.AnyBoxTurnedInsideOut
open Physics.Counts.TheMirrorIsAQuarter

/-- Limit-sphere inversion on the complexified chart (`phi ↦ phi + i π/2`): `tanh ↦ 1/tanh`,
`N ↦ -N`, and spatial ruler preserved (`Batch19.TheMirrorIsAQuarter`). -/
theorem limit_sphere_complex_quarter_turn (φ : ℂ)
    (hsh : Complex.sinh φ ≠ 0) (hch : Complex.cosh φ ≠ 0) (M ρ : ℝ) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    Complex.tanh (φ + (↑Real.pi / 2) * I) = (Complex.tanh φ)⁻¹ ∧
    Complex.exp (-2 * (φ + (↑Real.pi / 2) * I)) = -Complex.exp (-2 * φ) ∧
    Physics.Counts.TheMirrorIsAQuarter.psi (M / (2 * (M ^ 2 / (4 * ρ)))) ^ 4 *
      (-(M ^ 2 / (4 * ρ ^ 2))) ^ 2 =
      Physics.Counts.TheMirrorIsAQuarter.psi (M / (2 * ρ)) ^ 4 :=
  ⟨tanh_add_pi_div_two_I φ hsh hch, exp_neg_two_add_pi_div_two_I φ, inv_ruler_radial M ρ hM hρ⟩

/-- Hinge point on a general exterior sphere of radius `R > M/2`. -/
noncomputable def sphereHinge (M R : ℝ) (hM : 0 < M) (hR : M / 2 < R) : Hinge :=
  schwarzschildHinge M R hM hR

/-- Kelvin-inverted hinge point for `ρ` with `M/2 < ρ < 2 R^2 / M` (`R > M/2`), so `ρ' = R^2/ρ > M/2`. -/
noncomputable def kelvinImageHinge (M R ρ : ℝ) (hM : 0 < M) (hR : M / 2 < R)
    (_hρ : M / 2 < ρ) (hρ_bound : ρ < 2 * R ^ 2 / M) : Hinge :=
  have hR_pos : 0 < R := by linarith
  have hρ'_gt : M / 2 < R ^ 2 / ρ := by
    have hρ_pos : 0 < ρ := by linarith
    rw [lt_div_iff₀ hρ_pos]
    have hmul : ρ * M < 2 * R ^ 2 := by
      have := (lt_div_iff₀ hM).mp hρ_bound
      linarith
    linarith
  schwarzschildHinge M (R ^ 2 / ρ) hM hρ'_gt

theorem kelvinImageHinge_phi (M R ρ : ℝ) (hM : 0 < M) (hR : M / 2 < R)
    (hρ : M / 2 < ρ) (hρ_bound : ρ < 2 * R ^ 2 / M) :
    let h := schwarzschildHinge M ρ hM hρ
    let hR_hinge := sphereHinge M R hM hR
    let h' := kelvinImageHinge M R ρ hM hR hρ hρ_bound
    Real.tanh h'.phi = Real.tanh hR_hinge.phi ^ 2 / Real.tanh h.phi ∧
    h'.phi = (1 / 2) * Real.log ((1 + hR_hinge.u ^ 2 / Real.tanh h.phi) /
      (1 - hR_hinge.u ^ 2 / Real.tanh h.phi)) := by
  intro h hR_hinge h'
  have hR_pos : 0 < R := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have huR : hR_hinge.u = M / (2 * R) := schwarzschildHinge_u M R hM hR
  have hu : h.u = M / (2 * ρ) := schwarzschildHinge_u M ρ hM hρ
  have hu' : h'.u = M / (2 * (R ^ 2 / ρ)) := by
    dsimp [h', kelvinImageHinge]
    exact schwarzschildHinge_u M (R ^ 2 / ρ) hM _
  have hu_ratio : h'.u = hR_hinge.u ^ 2 / h.u := by
    rw [hu', huR, hu]
    field_simp [hM.ne', hR_pos.ne', hρ_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [h'.tanh_phi, hR_hinge.tanh_phi, h.tanh_phi, hu_ratio]
  · show (1 / 2 : ℝ) * Real.log (h'.omega / h'.alpha) =
      (1 / 2) * Real.log ((1 + hR_hinge.u ^ 2 / Real.tanh h.phi) /
        (1 - hR_hinge.u ^ 2 / Real.tanh h.phi))
    rw [h'.alpha_eq_of_u, h'.omega_eq_of_u, h.tanh_phi, hu_ratio]
    congr 2
    have h1m : 1 - hR_hinge.u ^ 2 / h.u ≠ 0 := by
      rw [← hu_ratio]
      linarith [h'.u_mem_Ioo.2]
    field_simp [h1m]

theorem kelvin_N_mobius_on_hinge (M R ρ : ℝ) (hM : 0 < M) (hR : M / 2 < R)
    (hρ : M / 2 < ρ) (hρ_bound : ρ < 2 * R ^ 2 / M) :
    let h := schwarzschildHinge M ρ hM hρ
    let hR_hinge := sphereHinge M R hM hR
    let h' := kelvinImageHinge M R ρ hM hR hρ hρ_bound
    h'.N = ((1 - hR_hinge.u ^ 2) - (1 + hR_hinge.u ^ 2) * h.N) /
      ((1 + hR_hinge.u ^ 2) - (1 - hR_hinge.u ^ 2) * h.N) := by
  intro h hR_hinge h'
  have hR_pos : 0 < R := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have huR : hR_hinge.u = M / (2 * R) := schwarzschildHinge_u M R hM hR
  have hu : h.u = M / (2 * ρ) := schwarzschildHinge_u M ρ hM hρ
  have hu' : h'.u = M / (2 * (R ^ 2 / ρ)) := by
    dsimp [h', kelvinImageHinge]
    exact schwarzschildHinge_u M (R ^ 2 / ρ) hM _
  have hN_eq : ∀ x : Hinge, x.N = N_of_u x.u := fun x => by
    unfold Hinge.N N_of_u
    have h1x : 1 + x.u ≠ 0 := by unfold Hinge.u; linarith [x.omega_pos, x.sum_one]
    rw [x.alpha_eq_of_u, x.omega_eq_of_u]
    field_simp [h1x]
  rw [hN_eq h', hN_eq h, hu', hu, huR]
  have h1pu : 1 + M / (2 * ρ) ≠ 0 := by positivity
  have h1pui : 1 + M / (2 * (R ^ 2 / ρ)) ≠ 0 := by positivity
  exact general_sphere_N_mobius M R ρ hM.ne' hR_pos.ne' hρ_pos.ne' h1pu h1pui

theorem kelvin_neg_N_iff_limit (M R ρ : ℝ) (hM : 0 < M) (hR : 0 < R) (hρ : 0 < ρ)
    (h1pui : 1 + M / (2 * (R ^ 2 / ρ)) ≠ 0) :
    N_of_u (M / (2 * (R ^ 2 / ρ))) = -N_of_u (M / (2 * ρ)) ↔ R = M / 2 :=
  general_sphere_N_neg_iff_limit M R ρ hM hR hρ h1pui

#print axioms limit_sphere_complex_quarter_turn
#print axioms kelvinImageHinge_phi
#print axioms kelvin_N_mobius_on_hinge
#print axioms kelvin_neg_N_iff_limit

end Physics.Counts.KelvinOnTheHinge
