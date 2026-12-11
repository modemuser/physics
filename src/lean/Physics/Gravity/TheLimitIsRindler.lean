import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.E8.Basic

/-!
# TheLimitIsRindler

**Records:** CRY-1262
**Shows:**
- `s_at_limit`, `N_at_limit`: both `s(M/2) = 0` and `N(M/2) = 0`.
- `hasDerivAt_s`: `ds/dρ = (1 + M / (2 ρ))^2`, equaling `4` at `ρ = M / 2`.
- `hasDerivAt_N`: `dN/dρ = 4 M / (2 ρ + M)^2`, equaling `1 / M` at `ρ = M / 2`.
- `rindler_slope_limit`: `N(ρ) / s(ρ) → 1 / (4 M)` as `ρ → (M/2)^+` (`κ = 1 / (4 M)`).
- `rindler_second_order_zero`: the residual `N(ρ) - (1 / (4 M)) * s(ρ)` has both first AND second `ρ`-derivatives vanishing at `ρ = M / 2` (exact `c_2 = 0` in `N(s) = κ s + O(s^3)`).
**Does not show:**
- Does not solve the trajectory ODE `ρ(t)` globally or derive the horizon `u = 1`.
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.TheLimitIsRindler

open Filter Topology

noncomputable def N_of_rho (M ρ : ℝ) : ℝ := (2 * ρ - M) / (2 * ρ + M)
noncomputable def psi_sq (M ρ : ℝ) : ℝ := (1 + M / (2 * ρ)) ^ 2
noncomputable def C_coord (M ρ : ℝ) : ℝ := N_of_rho M ρ / psi_sq M ρ

noncomputable def s_of_rho (M ρ : ℝ) : ℝ :=
  (ρ - M / 2) + M * Real.log (2 * ρ / M) + (M / 2 - M ^ 2 / (4 * ρ))

theorem s_at_limit (M : ℝ) (hM : M ≠ 0) : s_of_rho M (M / 2) = 0 := by
  unfold s_of_rho
  have h1 : 2 * (M / 2) / M = 1 := by field_simp [hM]
  have h2 : M ^ 2 / (4 * (M / 2)) = M / 2 := by field_simp [hM]; norm_num
  rw [h1, Real.log_one, h2]
  ring

theorem N_at_limit (M : ℝ) : N_of_rho M (M / 2) = 0 := by
  unfold N_of_rho
  have h : 2 * (M / 2) - M = 0 := by ring
  rw [h, zero_div]

theorem hasDerivAt_s (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) :
    HasDerivAt (s_of_rho M) (psi_sq M ρ) ρ := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have h1 : HasDerivAt (fun x => x - M / 2) 1 ρ := (hasDerivAt_id' ρ).sub_const (M / 2)
  have hlin : HasDerivAt (fun x => 2 * x / M) (2 / M) ρ := by
    convert ((hasDerivAt_id' ρ).const_mul (2 / M)) using 1
    · ext x; ring
    · ring
  have h2_arg : 2 * ρ / M ≠ 0 := by positivity
  have hlog0 : HasDerivAt (fun x => Real.log (2 * x / M)) ((2 * ρ / M)⁻¹ * (2 / M)) ρ := by
    convert (Real.hasDerivAt_log h2_arg).comp ρ hlin using 1
    rfl
  have hlog : HasDerivAt (fun x => M * Real.log (2 * x / M)) (M * ((2 * ρ / M)⁻¹ * (2 / M))) ρ :=
    hlog0.const_mul M
  have h3_base : HasDerivAt (fun x => M / 2 - (M ^ 2 / 4) * x⁻¹) (0 - (M ^ 2 / 4) * (-(ρ ^ 2)⁻¹)) ρ :=
    (hasDerivAt_const ρ (M / 2)).sub ((hasDerivAt_inv hρ_ne).const_mul (M ^ 2 / 4))
  have h3 : HasDerivAt (fun x => M / 2 - M ^ 2 / (4 * x)) (M ^ 2 / (4 * ρ ^ 2)) ρ := by
    convert h3_base using 1
    · ext x; ring
    · ring
  convert (h1.add hlog).add h3 using 1
  · ext x
    unfold s_of_rho
    dsimp
  · unfold psi_sq
    field_simp [hM_ne, hρ_ne]
    ring

theorem hasDerivAt_N (M ρ : ℝ) (hden : 2 * ρ + M ≠ 0) :
    HasDerivAt (N_of_rho M) (4 * M / (2 * ρ + M) ^ 2) ρ := by
  have hnum : HasDerivAt (fun x => 2 * x - M) 2 ρ := by
    convert ((hasDerivAt_id' ρ).const_mul 2).sub_const M using 1
    ring
  have hden_d : HasDerivAt (fun x => 2 * x + M) 2 ρ := by
    convert ((hasDerivAt_id' ρ).const_mul 2).add_const M using 1
    ring
  convert hnum.div hden_d hden using 1
  · ext x
    unfold N_of_rho
    dsimp
  · field_simp [hden]
    ring

theorem rindler_slope_limit (M : ℝ) (hM : 0 < M) :
    Tendsto (fun ρ => N_of_rho M ρ / s_of_rho M ρ)
      (nhdsWithin (M / 2) (Set.Ioi (M / 2))) (nhds (1 / (4 * M))) := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hden0 : 2 * (M / 2) + M ≠ 0 := by linarith
  have hN : HasDerivAt (N_of_rho M) (1 / M) (M / 2) := by
    convert hasDerivAt_N M (M / 2) hden0 using 1
    field_simp [hM_ne]
    ring
  have hs : HasDerivAt (s_of_rho M) 4 (M / 2) := by
    convert hasDerivAt_s M (M / 2) hM (by linarith) using 1
    unfold psi_sq
    field_simp [hM_ne]
    ring
  have hN_slope : Tendsto (fun ρ => N_of_rho M ρ / (ρ - M / 2))
      (nhdsWithin (M / 2) (Set.Ioi (M / 2))) (nhds (1 / M)) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hN).mono_left
      (nhdsWithin_mono (M / 2) (fun _ hx => ne_of_gt hx))
    refine ht.congr' (eventually_nhdsWithin_of_forall fun ρ _ => ?_)
    rw [slope_def_field, N_at_limit, sub_zero]
  have hs_slope : Tendsto (fun ρ => s_of_rho M ρ / (ρ - M / 2))
      (nhdsWithin (M / 2) (Set.Ioi (M / 2))) (nhds 4) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hs).mono_left
      (nhdsWithin_mono (M / 2) (fun _ hx => ne_of_gt hx))
    refine ht.congr' (eventually_nhdsWithin_of_forall fun ρ _ => ?_)
    rw [slope_def_field, s_at_limit M hM_ne, sub_zero]
  have hq := hN_slope.div hs_slope (by norm_num)
  have h_eq : (1 / M) / 4 = 1 / (4 * M) := by ring
  rw [h_eq] at hq
  refine hq.congr' (eventually_nhdsWithin_of_forall fun ρ hρ => ?_)
  have hne : ρ - M / 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ)
  have h2 : ρ * 2 - M ≠ 0 := by
    have hgt : M / 2 < ρ := hρ
    linarith
  simp only [Pi.div_apply]
  field_simp [hne]

noncomputable def residual_deriv (M ρ : ℝ) : ℝ :=
  4 * M / (2 * ρ + M) ^ 2 - (1 / (4 * M)) * psi_sq M ρ

theorem hasDerivAt_residual (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) :
    HasDerivAt (fun x => N_of_rho M x - (1 / (4 * M)) * s_of_rho M x) (residual_deriv M ρ) ρ := by
  unfold residual_deriv
  have hden : 2 * ρ + M ≠ 0 := by linarith
  exact (hasDerivAt_N M ρ hden).sub ((hasDerivAt_s M ρ hM hρ).const_mul (1 / (4 * M)))

theorem residual_first_deriv_zero (M : ℝ) (hM : 0 < M) :
    residual_deriv M (M / 2) = 0 := by
  unfold residual_deriv psi_sq
  have hM_ne : M ≠ 0 := ne_of_gt hM
  field_simp [hM_ne]
  ring

theorem rindler_second_order_zero (M : ℝ) (hM : 0 < M) :
    HasDerivAt (residual_deriv M) 0 (M / 2) := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hden : (2 * (M / 2) + M) ^ 2 ≠ 0 := by positivity
  have h_lin : HasDerivAt (fun x => 2 * x + M) 2 (M / 2) := by
    convert ((hasDerivAt_id' (M / 2)).const_mul 2).add_const M using 1
    ring
  have h_inv := (h_lin.pow 2).inv hden
  have ht1 := h_inv.const_mul (4 * M)
  have h_bot : HasDerivAt (fun x => 2 * x) 2 (M / 2) := by
    convert (hasDerivAt_id' (M / 2)).const_mul 2 using 1
    ring
  have h2m : 2 * (M / 2) ≠ 0 := by linarith
  have h_div := (hasDerivAt_const (M / 2) M).div h_bot h2m
  have h_sq2 := ((hasDerivAt_const (M / 2) (1 : ℝ)).add h_div).pow 2
  have ht2 := h_sq2.const_mul (1 / (4 * M))
  convert ht1.sub ht2 using 1
  · ext x
    dsimp [residual_deriv, psi_sq]
    ring
  · dsimp
    field_simp [hM_ne]
    ring

theorem gap_speed_near_limit (M ρ : ℝ) (hM : 0 < M) (h1 : M / 2 < ρ) (h2 : ρ ≤ 2 * M) :
    -C_coord M ρ ≤ -(1 / (4 * M)) * (ρ - M / 2) := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hρ_pos : 0 < ρ := by linarith
  have h_pos : 0 < 2 * ρ - M := by linarith
  have h_den : 0 < 2 * ρ + M := by linarith
  have hC : C_coord M ρ = 4 * ρ ^ 2 * (2 * ρ - M) / (2 * ρ + M) ^ 3 := by
    unfold C_coord N_of_rho psi_sq
    field_simp [hM_ne, ne_of_gt hρ_pos, ne_of_gt h_den]
    ring
  rw [show -(1 / (4 * M)) * (ρ - M / 2) = -((1 / (4 * M)) * (ρ - M / 2)) by ring]
  rw [neg_le_neg_iff, hC]
  have hrhs : (1 / (4 * M)) * (ρ - M / 2) = (2 * ρ - M) / (8 * M) := by
    field_simp [hM_ne]
    ring
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * ρ - M) * (32 * M * ρ ^ 2 - (2 * ρ + M) ^ 3) =
      (2 * ρ - M) ^ 2 * (4 * M ^ 2 + 2 * M * (2 * ρ - M) - (2 * ρ - M) ^ 2) := by ring
  have h_quad : 0 ≤ 4 * M ^ 2 + 2 * M * (2 * ρ - M) - (2 * ρ - M) ^ 2 := by
    have hx1 : 0 ≤ 3 * M - (2 * ρ - M) := by linarith
    have hx2 : 0 ≤ (2 * ρ - M) + M := by linarith
    have h_fac : 4 * M ^ 2 + 2 * M * (2 * ρ - M) - (2 * ρ - M) ^ 2 =
        M ^ 2 + (3 * M - (2 * ρ - M)) * ((2 * ρ - M) + M) := by ring
    rw [h_fac]
    positivity
  have h_nonneg : 0 ≤ (2 * ρ - M) * (32 * M * ρ ^ 2 - (2 * ρ + M) ^ 3) := by
    rw [hdiff]
    exact mul_nonneg (sq_nonneg _) h_quad
  linarith

theorem gap_speed_upper_bound (M ρ : ℝ) (hM : 0 < M) (h1 : M / 2 < ρ) :
    C_coord M ρ < (2 / M) * (ρ - M / 2) := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hρ_pos : 0 < ρ := by linarith
  have h_pos : 0 < 2 * ρ - M := by linarith
  have h_den : 0 < 2 * ρ + M := by linarith
  have hC : C_coord M ρ = 4 * ρ ^ 2 * (2 * ρ - M) / (2 * ρ + M) ^ 3 := by
    unfold C_coord N_of_rho psi_sq
    field_simp [hM_ne, ne_of_gt hρ_pos, ne_of_gt h_den]
    ring
  rw [hC]
  have hrhs : (2 / M) * (ρ - M / 2) = (2 * ρ - M) / M := by
    field_simp [hM_ne]
  rw [hrhs, div_lt_div_iff₀ (by positivity) hM]
  have hdiff : (2 * ρ + M) ^ 3 - 4 * M * ρ ^ 2 = 8 * ρ ^ 3 + 8 * M * ρ ^ 2 + 6 * M ^ 2 * ρ + M ^ 3 := by ring
  have h_pos_cub : 0 < (2 * ρ + M) ^ 3 - 4 * M * ρ ^ 2 := by rw [hdiff]; positivity
  nlinarith

#print axioms s_at_limit
#print axioms N_at_limit
#print axioms hasDerivAt_s
#print axioms hasDerivAt_N
#print axioms rindler_slope_limit
#print axioms hasDerivAt_residual
#print axioms residual_first_deriv_zero
#print axioms rindler_second_order_zero
#print axioms gap_speed_near_limit
#print axioms gap_speed_upper_bound

end Physics.Gravity.TheLimitIsRindler
