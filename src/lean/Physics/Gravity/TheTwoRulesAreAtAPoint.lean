import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.ShellsOfTheLimit
import Physics.Counts.TicksAreTheFlatChart
import Physics.Counts.ObserversSphereCorollaries
import Physics.Gravity.TheTwoRulesOnTheHinge
import Physics.Counts.ThreeCoordinates

/-!
# The two rules are at a point

**Records:** CRY-1350
**Shows:**
- Proves the main results (schwarzschildHinge_of_rhoOfPhi, isotropic_metric_in_phi, two_rules_and_limits_at_hinge_point) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.TheTwoRulesAreAtAPoint

open Real Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.ShellsOfTheLimit
open Physics.Counts.TicksAreTheFlatChart
open Physics.Counts.ThreeCoordinates
open Physics.Gravity.TheTwoRulesOnTheHinge

theorem schwarzschildHinge_of_rhoOfPhi (M φ : ℝ) (hM : 0 < M) (hφ : 0 < φ) :
    let ρ := rho_of_phi M φ
    have hρ : M / 2 < ρ := rho_of_phi_gt M φ hM hφ
    schwarzschildHinge M ρ hM hρ = Hinge.ofPhi φ := by
  intro ρ hρ
  have htanh : Real.tanh φ ≠ 0 := (tanh_pos_of_pos hφ).ne'
  have hrho_eq : M / (2 * (M / (2 * Real.tanh φ))) = Real.tanh φ := by
    field_simp [hM.ne', htanh]
  ext
  · change (1 - M / (2 * rho_of_phi M φ)) / 2 = (1 - Real.tanh φ) / 2
    unfold rho_of_phi
    rw [hrho_eq]
  · change (1 + M / (2 * rho_of_phi M φ)) / 2 = (1 + Real.tanh φ) / 2
    unfold rho_of_phi
    rw [hrho_eq]

theorem isotropic_metric_in_phi (M φ : ℝ) (hM : 0 < M) (hφ : 0 < φ) :
    let h := Hinge.ofPhi φ
    let ρ := rho_of_phi M φ
    h.N ^ 2 = Real.exp (-4 * φ) ∧
    h.psi ^ 4 = psi_phi φ ^ 4 ∧
    ρ * h.psi ^ 2 = 2 * M / (1 - Real.exp (-4 * φ)) ∧
    psi_phi φ ^ 4 * (-(M / 2) / Real.sinh φ ^ 2) ^ 2 =
      (h.N * (8 * M / (1 - Real.exp (-4 * φ)) ^ 2)) ^ 2 ∧
    HasDerivAt (t_of_phi M) (8 * M / (1 - Real.exp (-4 * φ)) ^ 2) φ ∧
    HasDerivAt (rho_of_phi M) (-(M / 2) / Real.sinh φ ^ 2) φ ∧
    Physics.Gravity.TwoRulesGiveSchwarzschild.psi (2 * h.u) ^ 2 /
      (Physics.Gravity.TwoRulesGiveSchwarzschild.tau (2 * h.u) *
       Physics.Gravity.TwoRulesGiveSchwarzschild.N (2 * h.u)) = 1 := by
  have hρ : M / 2 < rho_of_phi M φ := rho_of_phi_gt M φ hM hφ
  have hbridge : schwarzschildHinge M (rho_of_phi M φ) hM hρ = Hinge.ofPhi φ :=
    schwarzschildHinge_of_rhoOfPhi M φ hM hφ
  have hphi_eq : (Hinge.ofPhi φ).phi = φ := Hinge.equivPhi.right_inv φ
  have hpsi_eq : (Hinge.ofPhi φ).psi = psi_phi φ := by
    unfold Hinge.psi psi_phi
    have h1 : (Hinge.ofPhi φ).omega = (1 + Real.tanh φ) / 2 := rfl
    rw [h1, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h2 : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
    have h3 : 1 + Real.exp (-2 * φ) ≠ 0 := by positivity
    have h4 : Real.exp (-2 * φ) = Real.exp (-φ) / Real.exp φ := by
      rw [show -2 * φ = -φ - φ by ring, Real.exp_sub]
    rw [h4]
    have hexp : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
    field_simp [h2, h3, hexp]
    ring
  refine ⟨?_, ?_, ?_, ?_, hasDerivAt_t_of_phi M φ hφ, hasDerivAt_rho_of_phi M φ hφ, ?_⟩
  · have hN := (Hinge.ofPhi φ).N_eq_exp_neg_two_phi
    rw [hphi_eq] at hN
    rw [hN, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  · rw [hpsi_eq]
  · have hA := areal_radius_in_phi M (rho_of_phi M φ) hM hρ
    dsimp only at hA
    rw [hbridge, hphi_eq] at hA
    exact hA
  · have hR := radial_metric_factor_in_phi M φ hφ
    have hN_eq : (Hinge.ofPhi φ).N = N_phi φ := by
      rw [(Hinge.ofPhi φ).N_eq_exp_neg_two_phi, hphi_eq]; rfl
    rw [hN_eq]
    exact hR
  · have hu := (Hinge.ofPhi φ).u_mem_Ioo
    exact local_speed (by linarith [hu.1]) (by linarith [hu.2])

theorem two_rules_and_limits_at_hinge_point (M : ℝ) (hM : 0 < M) :
    -- Classical landmarks on `Hinge`
    (let ρ_ph := M * (2 + Real.sqrt 3) / 2
     ∃ hρ : M / 2 < ρ_ph,
       (schwarzschildHinge M ρ_ph hM hρ).phi = (1 / 4) * Real.log 3 ∧
       ρ_ph * (schwarzschildHinge M ρ_ph hM hρ).psi ^ 2 = 3 * M) ∧
    (let ρ_isco := M * (5 + 2 * Real.sqrt 6) / 2
     ∃ hρ : M / 2 < ρ_isco,
       (schwarzschildHinge M ρ_isco hM hρ).phi = (1 / 4) * Real.log (3 / 2) ∧
       ρ_isco * (schwarzschildHinge M ρ_isco hM hρ).psi ^ 2 = 6 * M) ∧
    -- Limit area from `ShellsOfTheLimit` and far-time divergence from `TicksAreTheFlatChart`
    (4 * Real.pi * (M / 2) ^ 2 * (Physics.Gravity.ShellsOfTheLimit.psi 2) ^ 4 =
      16 * Real.pi * M ^ 2) ∧
    Tendsto (t_of_phi M) atTop atTop ∧
    Tendsto (s_of_phi M) atTop (nhds 0) ∧
    -- PPN β = 1, γ = 1 bounds from `TwoRulesGiveSchwarzschild`
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 →
      |Physics.Gravity.TwoRulesGiveSchwarzschild.N U ^ 2 - (1 - 2 * U + 2 * U ^ 2)| ≤ 2 * U ^ 3 ∧
      |Physics.Gravity.TwoRulesGiveSchwarzschild.psi U ^ 4 - (1 + 2 * U + 3 / 2 * U ^ 2)| ≤ 9 / 16 * U ^ 3 ∧
      |Physics.Gravity.TwoRulesGiveSchwarzschild.C U - (1 - 2 * U)| ≤ 4 * U ^ 2) := by
  refine ⟨?_, ?_, limit_proper_area M, t_tendsto_atTop M hM, s_tendsto_zero M, ?_⟩
  · have hρ : M / 2 < M * (2 + Real.sqrt 3) / 2 := by
      have : 1 < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      nlinarith
    have hp := photon_sphere_on_hinge M hM
    exact ⟨hρ, hp.2.2.2.1, hp.2.2.2.2.2⟩
  · have hρ : M / 2 < M * (5 + 2 * Real.sqrt 6) / 2 := by
      have : 4 < 2 * Real.sqrt 6 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
      nlinarith
    have hi := isco_on_hinge M hM
    exact ⟨hρ, hi.2.2.1, hi.2.2.2.2⟩
  · intro U h0 h1
    exact ⟨N_sq_bound h0 h1, psi_four_bound h0 h1, C_bound h0 h1⟩

end Physics.Gravity.TheTwoRulesAreAtAPoint

#print axioms Physics.Gravity.TheTwoRulesAreAtAPoint.schwarzschildHinge_of_rhoOfPhi
#print axioms Physics.Gravity.TheTwoRulesAreAtAPoint.isotropic_metric_in_phi
#print axioms Physics.Gravity.TheTwoRulesAreAtAPoint.two_rules_and_limits_at_hinge_point