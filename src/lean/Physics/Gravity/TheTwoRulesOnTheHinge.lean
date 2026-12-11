import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.TheSquareDoublesTheAngle
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.ShellsOfTheLimit
import Physics.Counts.TicksAreTheFlatChart
import Physics.Counts.ObserversSphereCorollaries

/-!
# TheTwoRulesOnTheHinge

**Records:** CRY-1320
**Shows:**
- Proves the main results (two_rules_bridge, two_rules_on_hinge, schwarzschildHinge_u, rho_in_hinge_coords, schwarzschild_N_sq_in_phi, areal_radius_in_phi, radial_metric_factor_in_phi, photon_sphere_on_hinge) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.TheTwoRulesOnTheHinge

open Real
open Physics.Counts.ThreeCoordinates
open Physics.Counts.TheSquareDoublesTheAngle
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.ShellsOfTheLimit
open Physics.Counts.TicksAreTheFlatChart
open Physics.Counts.ObserversSphereCorollaries

theorem two_rules_bridge (h : Hinge) :
    h.alpha = Physics.Gravity.TwoRulesGiveSchwarzschild.alpha (2 * h.u) ∧
    h.omega = Physics.Gravity.TwoRulesGiveSchwarzschild.omega (2 * h.u) ∧
    h.N = Physics.Gravity.TwoRulesGiveSchwarzschild.N (2 * h.u) ∧
    h.psi = Physics.Gravity.TwoRulesGiveSchwarzschild.psi (2 * h.u) := by
  have ha : h.alpha = Physics.Gravity.TwoRulesGiveSchwarzschild.alpha (2 * h.u) := by
    unfold Physics.Gravity.TwoRulesGiveSchwarzschild.alpha Hinge.u
    linarith [h.sum_one]
  have ho : h.omega = Physics.Gravity.TwoRulesGiveSchwarzschild.omega (2 * h.u) := by
    unfold Physics.Gravity.TwoRulesGiveSchwarzschild.omega Hinge.u
    linarith [h.sum_one]
  refine ⟨ha, ho, ?_, ?_⟩
  · unfold Hinge.N Physics.Gravity.TwoRulesGiveSchwarzschild.N
    rw [← ha, ← ho]
  · unfold Hinge.psi Physics.Gravity.TwoRulesGiveSchwarzschild.psi
    rw [← ho]

theorem two_rules_on_hinge (h : Hinge) :
    h.N = (Real.cos h.lambda / Real.sin h.lambda) ^ 2 ∧
    h.N = Real.exp (-2 * h.phi) ∧
    h.psi ^ 2 = 4 * Real.sin h.lambda ^ 4 ∧
    Physics.Gravity.TwoRulesGiveSchwarzschild.C (2 * h.u) = h.N / h.psi ^ 2 := by
  refine ⟨h.N_eq_cot_sq_lambda, h.N_eq_exp_neg_two_phi, psi_sq_eq_four_sin_pow_four h, ?_⟩
  have hu := h.u_mem_Ioo
  have hb := two_rules_bridge h
  rw [hb.2.2.1, hb.2.2.2]
  exact C_eq_N_div (by linarith [hu.1]) (by linarith [hu.2])

/-- Hinge point of the smooth exterior harmonic profile `u = M / (2 ρ)` for `M > 0`, `ρ > M / 2`. -/
noncomputable def schwarzschildHinge (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) : Hinge where
  alpha := (1 - M / (2 * ρ)) / 2
  omega := (1 + M / (2 * ρ)) / 2
  alpha_pos := by
    have hlt : M / (2 * ρ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  omega_pos := by
    have hpos : 0 < M / (2 * ρ) := div_pos hM (by linarith)
    linarith
  sum_one := by ring

theorem schwarzschildHinge_u (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    (schwarzschildHinge M ρ hM hρ).u = M / (2 * ρ) := by
  unfold Hinge.u schwarzschildHinge; ring

theorem rho_in_hinge_coords (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    let h := schwarzschildHinge M ρ hM hρ
    ρ = M / (2 * Real.sin h.theta) ∧
    ρ = rho_of_phi M h.phi ∧
    ρ = -M / (2 * Real.cos (2 * h.lambda)) := by
  intro h
  have hu : h.u = M / (2 * ρ) := schwarzschildHinge_u M ρ hM hρ
  have hu_pos : 0 < h.u := by rw [hu]; exact div_pos hM (by linarith)
  have hρ_ne : ρ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h.sin_theta, hu]
    field_simp [hρ_ne, hM.ne']
  · unfold rho_of_phi
    rw [h.tanh_phi, hu]
    field_simp [hρ_ne, hM.ne']
  · have hcos2 : Real.cos (2 * h.lambda) = -h.u := by
      rw [Real.cos_two_mul', h.cos_sq_lambda, h.sin_sq_lambda]
      unfold Hinge.u; ring
    rw [hcos2, hu]
    field_simp [hρ_ne, hM.ne']

theorem schwarzschild_N_sq_in_phi (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    let h := schwarzschildHinge M ρ hM hρ
    Real.exp (-4 * h.phi) = 1 - 2 * M / (ρ * h.psi ^ 2) := by
  intro h
  have hρ_pos : 0 < ρ := by linarith
  have h1 : Real.exp (-4 * h.phi) = h.N ^ 2 := by
    rw [h.N_eq_exp_neg_two_phi, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hb := two_rules_bridge h
  have h2u : 2 * h.u = M / ρ := by rw [schwarzschildHinge_u]; ring
  rw [h1, hb.2.2.1, hb.2.2.2, h2u]
  exact N_sq_areal M ρ hρ_pos hM.le

theorem areal_radius_in_phi (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    let h := schwarzschildHinge M ρ hM hρ
    ρ * h.psi ^ 2 = 2 * M / (1 - Real.exp (-4 * h.phi)) := by
  intro h
  have hN2 := schwarzschild_N_sq_in_phi M ρ hM hρ
  dsimp only at hN2
  have hφ_pos : 0 < h.phi := by
    have ht : 0 < Real.tanh h.phi := by rw [h.tanh_phi, schwarzschildHinge_u]; exact div_pos hM (by linarith)
    by_contra hle
    have hφ_le : h.phi ≤ 0 := le_of_not_gt hle
    have : Real.tanh h.phi ≤ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      apply div_nonpos_of_nonpos_of_nonneg _ (Real.cosh_pos _).le
      rw [Real.sinh_eq]
      have : Real.exp h.phi ≤ Real.exp (-h.phi) := Real.exp_le_exp.mpr (by linarith)
      linarith
    linarith
  have h1m : 1 - Real.exp (-4 * h.phi) ≠ 0 := (one_sub_exp_neg_four_pos hφ_pos).ne'
  have hρ_pos : 0 < ρ := by linarith
  have hpsi_pos : 0 < h.psi := by unfold Hinge.psi; linarith [h.omega_pos]
  have hR_ne : ρ * h.psi ^ 2 ≠ 0 := by positivity
  have hR : 1 - Real.exp (-4 * h.phi) = 2 * M / (ρ * h.psi ^ 2) := by linarith [hN2]
  rw [hR]
  field_simp [hM.ne', hR_ne]

/-- Isotropic spatial radial metric factor `ψ(φ)^4 * (dρ/dφ)^2` equals `(8M e^{-2φ} / (1 - e^{-4φ})^2)^2`. -/
theorem radial_metric_factor_in_phi (M φ : ℝ) (hφ : 0 < φ) :
    psi_phi φ ^ 4 * (-(M / 2) / Real.sinh φ ^ 2) ^ 2 =
      (N_phi φ * (8 * M / (1 - Real.exp (-4 * φ)) ^ 2)) ^ 2 := by
  have hc := chain_rule_light_speed M φ hφ
  have hN_ne : N_phi φ ≠ 0 := by unfold N_phi; exact (Real.exp_pos _).ne'
  have hN_mul : N_phi φ * (-(psi_phi φ ^ 2 / N_phi φ) * (-(M / 2) / Real.sinh φ ^ 2)) =
      psi_phi φ ^ 2 * (M / 2 / Real.sinh φ ^ 2) := by
    field_simp [hN_ne]
  calc psi_phi φ ^ 4 * (-(M / 2) / Real.sinh φ ^ 2) ^ 2
      = (psi_phi φ ^ 2 * (M / 2 / Real.sinh φ ^ 2)) ^ 2 := by ring
    _ = (N_phi φ * (-(psi_phi φ ^ 2 / N_phi φ) * (-(M / 2) / Real.sinh φ ^ 2))) ^ 2 := by
        rw [hN_mul]
    _ = (N_phi φ * (8 * M / (1 - Real.exp (-4 * φ)) ^ 2)) ^ 2 := by rw [hc]

/-! ## Classical results restated at a point of `Hinge` -/

theorem photon_sphere_on_hinge (M : ℝ) (hM : 0 < M) :
    let ρ_ph := M * (2 + Real.sqrt 3) / 2
    have hρ_ph : M / 2 < ρ_ph := by
      have hs : 1 < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      dsimp only [ρ_ph]; nlinarith
    let h := schwarzschildHinge M ρ_ph hM hρ_ph
    h.u = 2 - Real.sqrt 3 ∧
    Real.sin h.theta = 2 - Real.sqrt 3 ∧
    h.N = 1 / Real.sqrt 3 ∧
    h.phi = (1 / 4) * Real.log 3 ∧
    Real.tan h.lambda ^ 4 = 3 ∧
    ρ_ph * h.psi ^ 2 = 3 * M := by
  intro ρ_ph hρ_ph h
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have h2ps3 : 2 + Real.sqrt 3 ≠ 0 := by positivity
  have hu : h.u = 2 - Real.sqrt 3 := by
    dsimp [h]; rw [schwarzschildHinge_u]
    dsimp [ρ_ph]; field_simp [hM.ne', h2ps3]
    nlinarith [hs3]
  have hN : h.N = 1 / Real.sqrt 3 := by
    have hb := (u8_photon_sphere_at_3M M hM).2
    have h1u : (1 : ℝ) + h.u ≠ 0 := by unfold Hinge.u; linarith [h.omega_pos, h.sum_one]
    have hN_eq : h.N = (1 - h.u) / (1 + h.u) := by
      unfold Hinge.N; rw [h.alpha_eq_of_u, h.omega_eq_of_u]; field_simp [h1u]
    rw [hN_eq, hu]
    exact hb
  have hphi : h.phi = (1 / 4) * Real.log 3 := by
    have hexp : Real.exp (-2 * h.phi) = Real.exp (-2 * ((1 / 4) * Real.log 3)) := by
      rw [← h.N_eq_exp_neg_two_phi, hN]
      rw [show -2 * ((1 / 4 : ℝ) * Real.log 3) = -(Real.log 3 / 2) by ring, Real.exp_neg]
      rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.exp_log hs3_pos]
      ring
    linarith [Real.exp_injective hexp]
  have htan : Real.tan h.lambda ^ 4 = 3 := by
    rw [h.tan_lambda_eq_exp_phi, hphi, ← Real.exp_nat_mul]
    push_cast
    rw [show (4 : ℝ) * ((1 / 4) * Real.log 3) = Real.log 3 by ring, Real.exp_log (by norm_num)]
  have hR : ρ_ph * h.psi ^ 2 = 3 * M := by
    have h3M := (u8_photon_sphere_at_3M M hM).1
    have hu_pos : 0 < 2 - Real.sqrt 3 := by nlinarith [hs3, hs3_pos]
    have hρ_eq : ρ_ph = M / (2 * (2 - Real.sqrt 3)) := by
      dsimp [ρ_ph]; field_simp [hu_pos.ne']; nlinarith [hs3]
    have hpsi_eq : h.psi = 1 + (2 - Real.sqrt 3) := by
      unfold Hinge.psi; rw [h.omega_eq_of_u, hu]; ring
    rw [hρ_eq, hpsi_eq]
    calc M / (2 * (2 - Real.sqrt 3)) * (1 + (2 - Real.sqrt 3)) ^ 2
        = M * (1 + (2 - Real.sqrt 3)) ^ 2 / (2 * (2 - Real.sqrt 3)) := by ring
      _ = 3 * M := h3M
  exact ⟨hu, by rw [h.sin_theta, hu], hN, hphi, htan, hR⟩

theorem isco_on_hinge (M : ℝ) (hM : 0 < M) :
    let ρ_isco := M * (5 + 2 * Real.sqrt 6) / 2
    have hρ_isco : M / 2 < ρ_isco := by
      have hs : 4 < 2 * Real.sqrt 6 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
      dsimp only [ρ_isco]; nlinarith
    let h := schwarzschildHinge M ρ_isco hM hρ_isco
    h.u = 5 - 2 * Real.sqrt 6 ∧
    h.N = Real.sqrt (2 / 3) ∧
    h.phi = (1 / 4) * Real.log (3 / 2) ∧
    Real.tan h.lambda ^ 4 = 3 / 2 ∧
    ρ_isco * h.psi ^ 2 = 6 * M := by
  intro ρ_isco hρ_isco h
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := by positivity
  have h5p : 5 + 2 * Real.sqrt 6 ≠ 0 := by positivity
  have hu : h.u = 5 - 2 * Real.sqrt 6 := by
    dsimp [h]; rw [schwarzschildHinge_u]
    dsimp [ρ_isco]; field_simp [hM.ne', h5p]
    nlinarith [hs6]
  have hN : h.N = Real.sqrt (2 / 3) := by
    have hb := (u8_isco_at_6M M hM).2
    have h1u : (1 : ℝ) + h.u ≠ 0 := by unfold Hinge.u; linarith [h.omega_pos, h.sum_one]
    have hN_eq : h.N = (1 - h.u) / (1 + h.u) := by
      unfold Hinge.N; rw [h.alpha_eq_of_u, h.omega_eq_of_u]; field_simp [h1u]
    rw [hN_eq, hu]
    exact hb
  have hphi : h.phi = (1 / 4) * Real.log (3 / 2) := by
    have hexp : Real.exp (-2 * h.phi) = Real.exp (-2 * ((1 / 4) * Real.log (3 / 2))) := by
      rw [← h.N_eq_exp_neg_two_phi, hN]
      rw [show -2 * ((1 / 4 : ℝ) * Real.log (3 / 2)) = Real.log (2 / 3) / 2 by
        rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]; ring]
      rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.exp_log (by positivity)]
    linarith [Real.exp_injective hexp]
  have htan : Real.tan h.lambda ^ 4 = 3 / 2 := by
    rw [h.tan_lambda_eq_exp_phi, hphi, ← Real.exp_nat_mul]
    push_cast
    rw [show (4 : ℝ) * ((1 / 4) * Real.log (3 / 2)) = Real.log (3 / 2) by ring,
      Real.exp_log (by norm_num)]
  have hR : ρ_isco * h.psi ^ 2 = 6 * M := by
    have h6M := (u8_isco_at_6M M hM).1
    have hu_pos : 0 < 5 - 2 * Real.sqrt 6 := by nlinarith [hs6, hs6_pos]
    have hρ_eq : ρ_isco = M / (2 * (5 - 2 * Real.sqrt 6)) := by
      dsimp [ρ_isco]; field_simp [hu_pos.ne']; nlinarith [hs6]
    have hpsi_eq : h.psi = 1 + (5 - 2 * Real.sqrt 6) := by
      unfold Hinge.psi; rw [h.omega_eq_of_u, hu]; ring
    rw [hρ_eq, hpsi_eq]
    calc M / (2 * (5 - 2 * Real.sqrt 6)) * (1 + (5 - 2 * Real.sqrt 6)) ^ 2
        = M * (1 + (5 - 2 * Real.sqrt 6)) ^ 2 / (2 * (5 - 2 * Real.sqrt 6)) := by ring
      _ = 6 * M := h6M
  exact ⟨hu, hN, hphi, htan, hR⟩

theorem limit_proper_area (M : ℝ) :
    4 * Real.pi * (M / 2) ^ 2 * (Physics.Gravity.ShellsOfTheLimit.psi 2) ^ 4 =
      16 * Real.pi * M ^ 2 :=
  proper_area_at_limit M

#print axioms two_rules_bridge
#print axioms two_rules_on_hinge
#print axioms schwarzschildHinge_u
#print axioms rho_in_hinge_coords
#print axioms schwarzschild_N_sq_in_phi
#print axioms areal_radius_in_phi
#print axioms radial_metric_factor_in_phi
#print axioms photon_sphere_on_hinge
#print axioms isco_on_hinge
#print axioms limit_proper_area

end Physics.Gravity.TheTwoRulesOnTheHinge
