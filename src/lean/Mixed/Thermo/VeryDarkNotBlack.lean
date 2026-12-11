import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# Very dark, not black

**Records:** CRY-1151, CRY-1184, CRY-1219
**Shows:**
- `clock_whole_count_bounds`: with `U = 2 * ((2 * (Q : ℝ) - B) / B)` (`2 ≤ B`, `1 ≤ Q ≤ B`), `alpha U = ((B : ℝ) - Q) / B`, `omega U = (Q : ℝ) / B`, `N U = ((B : ℝ) - Q) / Q`, `N U = 0 ↔ Q = B`, and `Q < B → (1 : ℝ) / ((B : ℝ) - 1) ≤ N U`.
- `alpha_pos_iff_outside`: for `M > 0`, `x > 0`, `0 < alpha (M / x) ↔ M / 2 < x`.
- `tau_eq_psi_sq_div_N`: for `M > 0`, `M / 2 < x`, `psi (M / x) ^ 2 / N (M / x) = tau (M / x)` and `(M / 2) / (x - M / 2) ≤ psi (M / x) ^ 2 / N (M / x)`.
- `tortoise_time_lower_bound_log`: `(M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤ ∫ x in ρ..ρ₀, ...`.
- `tortoise_time_diverges`: the integral `∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x)` tends to `Filter.atTop` as `ρ → (M / 2)⁺` within `Set.Ioi (M / 2)`.
**Does not show:**
- `TwoRulesGiveSchwarzschild` (`alpha`, `omega`, `N`, `psi`, `tau`).
- `Gravity Premises On The chain`.
- That `Q = B` is physically impossible or why a gravitating body has finite `B`.
- Dynamic particle trajectories (non-arrival requires assuming `dt/dx ≤ -(psi^2 / N)` as in `A1`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Thermo.VeryDarkNotBlack

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi tau)
open Filter Topology MeasureTheory intervalIntegral

section WholeCounts

theorem clock_whole_count_bounds (B Q : ℕ) (hB : 2 ≤ B) (hQ1 : 1 ≤ Q) (hQB : Q ≤ B) :
    let U : ℝ := 2 * ((2 * (Q : ℝ) - B) / B)
    alpha U = ((B : ℝ) - Q) / B ∧
    omega U = (Q : ℝ) / B ∧
    N U = ((B : ℝ) - Q) / Q ∧
    (N U = 0 ↔ Q = B) ∧
    (Q < B → (1 : ℝ) / ((B : ℝ) - 1) ≤ N U) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    linarith
  have hBQ : (Q : ℝ) ≤ B := by exact_mod_cast hQB
  intro U
  have halpha : alpha U = ((B : ℝ) - Q) / B := by
    dsimp [U, alpha]; field_simp; ring
  have homega : omega U = (Q : ℝ) / B := by
    dsimp [U, omega]; field_simp; ring
  have hN : N U = ((B : ℝ) - Q) / Q := by
    dsimp [N]; rw [halpha, homega]; field_simp
  refine ⟨halpha, homega, hN, ?_, ?_⟩
  · rw [hN, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hsub | hq0
      · have hq : (Q : ℝ) = B := by linarith
        have hqn : Q = B := by exact_mod_cast hq
        exact hqn
      · linarith
    · intro hEq; subst hEq; left; ring
  · intro hlt
    rw [hN]
    have hqlt : Q ≤ B - 1 := by omega
    have hQm : (Q : ℝ) ≤ (B : ℝ) - 1 := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr hqlt
      rw [Nat.cast_sub (by omega)] at h1
      simpa using h1
    have hBQ1 : (1 : ℝ) ≤ (B : ℝ) - Q := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr (by omega : 1 ≤ B - Q)
      rw [Nat.cast_sub (by omega)] at h1
      simpa using h1
    rw [div_le_div_iff₀ hB1 hQpos]
    nlinarith

end WholeCounts

section HorizonDivergence

theorem alpha_pos_iff_outside (M x : ℝ) (hM : 0 < M) (hx : 0 < x) :
    0 < alpha (M / x) ↔ M / 2 < x := by
  dsimp [alpha]
  have h1 : (1 - (M / x) / 2) / 2 = (2 * x - M) / (4 * x) := by field_simp; ring
  rw [h1, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

theorem tau_eq_psi_sq_div_N (M x : ℝ) (hM : 0 < M) (hx : M / 2 < x) :
    psi (M / x) ^ 2 / N (M / x) = tau (M / x) ∧
    (M / 2) / (x - M / 2) ≤ psi (M / x) ^ 2 / N (M / x) := by
  have hx0 : 0 < x := by linarith
  have hnum : 0 < 2 * x + M := by linarith
  have hden : 0 < 2 * x - M := by linarith
  have hpsi : psi (M / x) = (2 * x + M) / (2 * x) := by
    dsimp [psi, omega]; field_simp
  have hN : N (M / x) = (2 * x - M) / (2 * x + M) := by
    dsimp [N, alpha, omega]; field_simp
  have htau : tau (M / x) = (2 * x + M) ^ 3 / (4 * x ^ 2 * (2 * x - M)) := by
    dsimp [tau, psi, alpha, omega]; field_simp; ring
  have hlhs : psi (M / x) ^ 2 / N (M / x) = (2 * x + M) ^ 3 / (4 * x ^ 2 * (2 * x - M)) := by
    rw [hpsi, hN]; field_simp; ring
  refine ⟨hlhs.trans htau.symm, ?_⟩
  rw [hlhs]
  have hxM : x - M / 2 = (2 * x - M) / 2 := by ring
  rw [hxM, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_le_div_iff₀ hden (by positivity)]
  have h2xM : M < 2 * x := by linarith
  have hbig : M * (4 * x ^ 2) ≤ (2 * x + M) ^ 3 := by
    nlinarith [sq_nonneg x, sq_nonneg M, sq_nonneg (2 * x - M)]
  nlinarith

private lemma integrableOn_tortoise_lower (M ρ ρ₀ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    IntervalIntegrable (fun x => (M / 2) / (x - M / 2)) volume ρ ρ₀ := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
  intro x hx
  rw [Set.uIcc_of_le hρ₀] at hx
  dsimp; linarith [hx.1]

private lemma integrableOn_tortoise_upper (M ρ ρ₀ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    IntervalIntegrable (fun x => psi (M / x) ^ 2 / N (M / x)) volume ρ ρ₀ := by
  apply ContinuousOn.intervalIntegrable
  have hdiv : ContinuousOn (fun x => M / x) (Set.uIcc ρ ρ₀) :=
    ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by
      rw [Set.uIcc_of_le hρ₀] at hx; dsimp; linarith [hx.1])
  have hω : ContinuousOn (fun x => omega (M / x)) (Set.uIcc ρ ρ₀) := by
    dsimp only [omega]
    exact (continuousOn_const.add (hdiv.div_const 2)).div_const 2
  have hψ : ContinuousOn (fun x => psi (M / x)) (Set.uIcc ρ ρ₀) := by
    dsimp only [psi]
    exact continuousOn_const.mul hω
  have hα : ContinuousOn (fun x => alpha (M / x)) (Set.uIcc ρ ρ₀) := by
    dsimp only [alpha]
    exact (continuousOn_const.sub (hdiv.div_const 2)).div_const 2
  have hN : ContinuousOn (fun x => N (M / x)) (Set.uIcc ρ ρ₀) := by
    dsimp only [N]
    exact ContinuousOn.div hα hω (fun x hx => by
      rw [Set.uIcc_of_le hρ₀] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp only [omega]; positivity)
  refine ContinuousOn.div (hψ.pow 2) hN (fun x hx => by
    rw [Set.uIcc_of_le hρ₀] at hx
    have hxM : M / 2 < x := by linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hpos : 0 < alpha (M / x) := (alpha_pos_iff_outside M x hM hx0).2 hxM
    have hωpos : 0 < omega (M / x) := by dsimp only [omega]; positivity
    exact ne_of_gt (div_pos hpos hωpos))

private lemma integral_inv_sub_eq_log (M ρ ρ₀ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    ∫ x in ρ..ρ₀, (M / 2) / (x - M / 2) = (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) := by
  have h1 : (∫ x in ρ..ρ₀, (M / 2) / (x - M / 2)) = (M / 2) * ∫ x in ρ..ρ₀, (x - M / 2)⁻¹ := by
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [h1]
  have hsub : (∫ x in ρ..ρ₀, (x - M / 2)⁻¹) = ∫ x in (ρ - M / 2)..(ρ₀ - M / 2), x⁻¹ :=
    intervalIntegral.integral_comp_sub_right (fun x => x⁻¹) (M / 2)
  have hint : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (ρ - M / 2) (ρ₀ - M / 2)) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    dsimp; linarith [hx.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Real.hasDerivAt_log (by
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.1]))
    hint.intervalIntegrable
  rw [hsub, hftc, ← Real.log_div (by linarith) (by linarith)]

theorem tortoise_time_lower_bound_log (M ρ ρ₀ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤
      ∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x) := by
  rw [← integral_inv_sub_eq_log M ρ ρ₀ hM hρ hρ₀]
  apply intervalIntegral.integral_mono_on hρ₀
  · exact integrableOn_tortoise_lower M ρ ρ₀ hM hρ hρ₀
  · exact integrableOn_tortoise_upper M ρ ρ₀ hM hρ hρ₀
  · intro x hx
    exact (tau_eq_psi_sq_div_N M x hM (by linarith [hx.1])).2

theorem tortoise_time_diverges (M ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) :
    Tendsto (fun ρ => ∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x))
      (nhdsWithin (M / 2) (Set.Ioi (M / 2))) atTop := by
  have hlog : Tendsto (fun ρ => (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)))
      (nhdsWithin (M / 2) (Set.Ioi (M / 2))) atTop := by
    have hsub : Tendsto (fun ρ : ℝ => ρ - M / 2)
        (nhdsWithin (M / 2) (Set.Ioi (M / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto (M / 2)).mono_left nhdsWithin_le_nhds
          |>.trans_eq (congrArg nhds (sub_self (M / 2)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        show 0 < x - M / 2
        exact sub_pos.mpr hx
    have hinv : Tendsto (fun ρ : ℝ => (ρ₀ - M / 2) / (ρ - M / 2))
        (nhdsWithin (M / 2) (Set.Ioi (M / 2))) atTop := by
      have h0 : Tendsto (fun t : ℝ => (ρ₀ - M / 2) * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Tendsto.const_mul_atTop (sub_pos.mpr hρ₀) tendsto_inv_nhdsGT_zero
      simpa only [Function.comp_def, div_eq_mul_inv] using h0.comp hsub
    exact Tendsto.const_mul_atTop (half_pos hM) (Real.tendsto_log_atTop.comp hinv)
  refine tendsto_atTop_mono' _ ?_ hlog
  have hmem : Set.Ioo (M / 2) ρ₀ ∈ nhdsWithin (M / 2) (Set.Ioi (M / 2)) :=
    Ioo_mem_nhdsGT hρ₀
  filter_upwards [hmem] with ρ hρ
  exact tortoise_time_lower_bound_log M ρ ρ₀ hM hρ.1 (le_of_lt hρ.2)

end HorizonDivergence

#print axioms clock_whole_count_bounds
#print axioms alpha_pos_iff_outside
#print axioms tau_eq_psi_sq_div_N
#print axioms tortoise_time_lower_bound_log
#print axioms tortoise_time_diverges

end Mixed.Thermo.VeryDarkNotBlack
