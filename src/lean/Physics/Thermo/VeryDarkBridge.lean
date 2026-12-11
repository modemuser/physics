import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild

/-!
# Very dark, not black: the bridge

**Records:** CRY-1175, CRY-1219
**Shows:**
- `whole_count_radius_exact`: `alpha (M / x) = ((B : ℝ) - Q) / B` gives `x = (M / 2) * B / (2 * Q - B)` and `N (M / x) = ((B : ℝ) - Q) / Q`.
- `whole_count_radius_lower_bound`: adding `Q < B` gives `(M / 2) * B / (B - 2) ≤ x` and `M / (B - 2) ≤ x - M / 2` (strictly positive margin outside `M / 2`).
- `far_time_lower_bound_of_integral`: if `∫ x in ρ..ρ₀, psi (M / x)^2 / N (M / x) ≤ t ρ - t ρ₀` on `(M / 2, ρ₀]`, then `(M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤ t ρ - t ρ₀` and for every `T : ℝ` there exists `δ > 0` such that `T < t ρ - t ρ₀` for all `ρ ∈ (M / 2, M / 2 + δ)`.
- `far_time_no_arrival_of_deriv`: derives the hypothesis of (3) from `HasDerivAt t (t' x) x` with `psi (M / x)^2 / N (M / x) ≤ -t' x` on `[ρ, ρ₀]`.
- `finite_count_far_time_finite`: for `Q < B` (`B ≥ 3`, `B < 2 * Q`), at `ρ = (M / 2) * B / (2 * Q - B) ≤ ρ₀`, the tortoise integral is finite and bounded above by `(ρ₀ - ρ) * (psi (M / ρ)^2 / N (M / ρ))`.
**Does not show:**
- `TwoRulesGiveSchwarzschild` (`alpha`, `omega`, `N`, `psi`, `tau`).
- Helper integral lemmas `alpha_pos_iff_outside`, `tau_eq_psi_sq_div_N`, `tortoise_time_lower_bound_log` (reproved locally from `earlier stage/VeryDarkNotBlack` because `earlier stage` has no prebuilt `.olean`).
- The harmonic profile `alpha (M / x)` and the speed rule as an explicit hypothesis in part (b).
- That no place has `Q = B`.
**Rests on:** ClockAndRulerRules, HarmonicShares, LimitSpherePlaceCount, RadialHarmonicExcess
-/

namespace Physics.Thermo.VeryDarkBridge

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi tau)
open Filter Topology MeasureTheory intervalIntegral

private lemma alpha_pos_iff_outside (M x : ℝ) (_hM : 0 < M) (hx : 0 < x) :
    0 < alpha (M / x) ↔ M / 2 < x := by
  dsimp [alpha]
  have h1 : (1 - (M / x) / 2) / 2 = (2 * x - M) / (4 * x) := by field_simp; ring
  rw [h1, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

private lemma tau_eq_psi_sq_div_N (M x : ℝ) (hM : 0 < M) (hx : M / 2 < x) :
    psi (M / x) ^ 2 / N (M / x) = tau (M / x) ∧
    (M / 2) / (x - M / 2) ≤ psi (M / x) ^ 2 / N (M / x) := by
  have hx0 : 0 < x := by linarith
  have hnum : 0 < 2 * x + M := by linarith
  have hden : 0 < 2 * x - M := by linarith
  have hpsi : psi (M / x) = (2 * x + M) / (2 * x) := by dsimp [psi, omega]; field_simp
  have hN : N (M / x) = (2 * x - M) / (2 * x + M) := by dsimp [N, alpha, omega]; field_simp
  have htau : tau (M / x) = (2 * x + M) ^ 3 / (4 * x ^ 2 * (2 * x - M)) := by
    dsimp [tau, psi, alpha, omega]; field_simp; ring
  have hlhs : psi (M / x) ^ 2 / N (M / x) = (2 * x + M) ^ 3 / (4 * x ^ 2 * (2 * x - M)) := by
    rw [hpsi, hN]; field_simp; ring
  refine ⟨hlhs.trans htau.symm, ?_⟩
  rw [hlhs]
  have hxM : x - M / 2 = (2 * x - M) / 2 := by ring
  rw [hxM, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_le_div_iff₀ hden (by positivity)]
  have hbig : M * (4 * x ^ 2) ≤ (2 * x + M) ^ 3 := by
    nlinarith [sq_nonneg x, sq_nonneg M, sq_nonneg (2 * x - M)]
  nlinarith

private lemma tortoise_time_lower_bound_log (M ρ ρ₀ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤
      ∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x) := by
  have hint_l : IntervalIntegrable (fun x => (M / 2) / (x - M / 2)) volume ρ ρ₀ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
    intro x hx; rw [Set.uIcc_of_le hρ₀] at hx; dsimp; linarith [hx.1]
  have hint_u : IntervalIntegrable (fun x => psi (M / x) ^ 2 / N (M / x)) volume ρ ρ₀ := by
    apply ContinuousOn.intervalIntegrable
    have hdiv : ContinuousOn (fun x => M / x) (Set.uIcc ρ ρ₀) :=
      ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by
        rw [Set.uIcc_of_le hρ₀] at hx; dsimp; linarith [hx.1])
    have hω : ContinuousOn (fun x => omega (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [omega]; exact (continuousOn_const.add (hdiv.div_const 2)).div_const 2
    have hψ : ContinuousOn (fun x => psi (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [psi]; exact continuousOn_const.mul hω
    have hα : ContinuousOn (fun x => alpha (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [alpha]; exact (continuousOn_const.sub (hdiv.div_const 2)).div_const 2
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
  have hlog_eq : ∫ x in ρ..ρ₀, (M / 2) / (x - M / 2) =
      (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) := by
    have h1 : (∫ x in ρ..ρ₀, (M / 2) / (x - M / 2)) = (M / 2) * ∫ x in ρ..ρ₀, (x - M / 2)⁻¹ := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [h1]
    have hsub : (∫ x in ρ..ρ₀, (x - M / 2)⁻¹) = ∫ x in (ρ - M / 2)..(ρ₀ - M / 2), x⁻¹ :=
      intervalIntegral.integral_comp_sub_right (fun x => x⁻¹) (M / 2)
    have hint : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (ρ - M / 2) (ρ₀ - M / 2)) := by
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx; dsimp; linarith [hx.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => Real.hasDerivAt_log (by rw [Set.uIcc_of_le (by linarith)] at hx; linarith [hx.1]))
      hint.intervalIntegrable
    rw [hsub, hftc, ← Real.log_div (by linarith) (by linarith)]
  rw [← hlog_eq]
  exact intervalIntegral.integral_mono_on hρ₀ hint_l hint_u (fun x hx =>
    (tau_eq_psi_sq_div_N M x hM (by linarith [hx.1])).2)

section PartA_WholeCounts

theorem whole_count_radius_exact (M x : ℝ) (B Q : ℕ)
    (_hM : 0 < M) (hx : 0 < x) (hB : 3 ≤ B) (hBQ : B < 2 * Q) (hQB : Q ≤ B)
    (halpha : alpha (M / x) = ((B : ℝ) - Q) / B) :
    x = (M / 2) * (B : ℝ) / (2 * (Q : ℝ) - B) ∧
    N (M / x) = ((B : ℝ) - Q) / Q := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h2QBpos : (0 : ℝ) < 2 * (Q : ℝ) - B := by
    have h1 : (B : ℝ) < 2 * (Q : ℝ) := by exact_mod_cast hBQ
    linarith
  have hα_def : alpha (M / x) = (1 - (M / x) / 2) / 2 := rfl
  have hQfrac : M / (4 * x) = (2 * (Q : ℝ) - B) / (2 * B) := by
    have h1 : (1 - (M / x) / 2) / 2 = ((B : ℝ) - Q) / B := hα_def ▸ halpha
    field_simp at h1
    field_simp
    linarith
  have hx_eq : x = (M / 2) * (B : ℝ) / (2 * (Q : ℝ) - B) := by
    have hmul := congrArg (fun z => z * (4 * x * (2 * B))) hQfrac
    have hx_ne : x ≠ 0 := hx.ne'
    have hB_ne : (B : ℝ) ≠ 0 := hBpos.ne'
    have h2QB_ne : 2 * (Q : ℝ) - B ≠ 0 := h2QBpos.ne'
    field_simp at hmul
    field_simp
    linarith
  have hω : omega (M / x) = (Q : ℝ) / B := by
    have hsum : alpha (M / x) + omega (M / x) = 1 := by
      dsimp [alpha, omega]; ring
    rw [halpha] at hsum
    field_simp at hsum
    field_simp
    linarith
  have hN : N (M / x) = ((B : ℝ) - Q) / Q := by
    dsimp [N]
    rw [halpha, hω]
    field_simp
  exact ⟨hx_eq, hN⟩

theorem whole_count_radius_lower_bound (M x : ℝ) (B Q : ℕ)
    (hM : 0 < M) (hx : 0 < x) (hB : 3 ≤ B) (hBQ : B < 2 * Q) (hQB : Q < B)
    (halpha : alpha (M / x) = ((B : ℝ) - Q) / B) :
    (M / 2) * (B : ℝ) / ((B : ℝ) - 2) ≤ x ∧
    M / ((B : ℝ) - 2) ≤ x - M / 2 ∧
    0 < M / ((B : ℝ) - 2) := by
  have hx_eq : x = (M / 2) * (B : ℝ) / (2 * (Q : ℝ) - B) :=
    (whole_count_radius_exact M x B Q hM hx hB hBQ (le_of_lt hQB) halpha).1
  have hB2pos : (0 : ℝ) < (B : ℝ) - 2 := by
    have : (2 : ℝ) < B := by exact_mod_cast (by omega : 2 < B)
    linarith
  have h2QBpos : (0 : ℝ) < 2 * (Q : ℝ) - B := by
    have h1 : (B : ℝ) < 2 * (Q : ℝ) := by exact_mod_cast hBQ
    linarith
  have hQB_le : 2 * (Q : ℝ) - B ≤ (B : ℝ) - 2 := by
    have h1 : Q ≤ B - 1 := by omega
    have h2 : (Q : ℝ) ≤ (B : ℝ) - 1 := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr h1
      rw [Nat.cast_sub (by omega)] at hcast
      simpa using hcast
    linarith
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hnum_nonneg : 0 ≤ (M / 2) * (B : ℝ) := by positivity
  have hx_lb : (M / 2) * (B : ℝ) / ((B : ℝ) - 2) ≤ x := by
    rw [hx_eq]
    exact div_le_div_of_nonneg_left hnum_nonneg h2QBpos hQB_le
  have hdiff : (M / 2) * (B : ℝ) / ((B : ℝ) - 2) - M / 2 = M / ((B : ℝ) - 2) := by
    field_simp; ring
  have hmargin : M / ((B : ℝ) - 2) ≤ x - M / 2 := by linarith
  have hpos : 0 < M / ((B : ℝ) - 2) := div_pos hM hB2pos
  exact ⟨hx_lb, hmargin, hpos⟩

end PartA_WholeCounts

section PartB_FarTime

theorem far_time_lower_bound_of_integral (M ρ₀ : ℝ) (t : ℝ → ℝ)
    (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hrule : ∀ ρ, M / 2 < ρ → ρ ≤ ρ₀ →
      ∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x) ≤ t ρ - t ρ₀) :
    (∀ ρ, M / 2 < ρ → ρ ≤ ρ₀ →
      (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤ t ρ - t ρ₀) ∧
    (∀ T : ℝ, ∃ δ > 0, ∀ ρ, M / 2 < ρ → ρ < M / 2 + δ → T < t ρ - t ρ₀) := by
  have hlog : ∀ ρ, M / 2 < ρ → ρ ≤ ρ₀ →
      (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤ t ρ - t ρ₀ := by
    intro ρ hρ1 hρ2
    exact le_trans (tortoise_time_lower_bound_log M ρ ρ₀ hM hρ1 hρ2) (hrule ρ hρ1 hρ2)
  refine ⟨hlog, ?_⟩
  intro T
  have hhalf : 0 < M / 2 := half_pos hM
  have hgap : 0 < ρ₀ - M / 2 := sub_pos.mpr hρ₀
  let K : ℝ := max (2 * (T + 1) / M) 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min ((ρ₀ - M / 2) / Real.exp K) (ρ₀ - M / 2)
  have hδpos : 0 < δ := lt_min (div_pos hgap (Real.exp_pos K)) hgap
  refine ⟨δ, hδpos, ?_⟩
  intro ρ hρ1 hρ2
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := by
    have : δ ≤ ρ₀ - M / 2 := min_le_right _ _
    linarith
  have hρ_sub_pos : 0 < ρ - M / 2 := sub_pos.mpr hρ1
  have hρ_sub_lt : ρ - M / 2 < (ρ₀ - M / 2) / Real.exp K := by
    have : δ ≤ (ρ₀ - M / 2) / Real.exp K := min_le_left _ _
    linarith
  have hexp_lt : Real.exp K < (ρ₀ - M / 2) / (ρ - M / 2) := by
    rw [lt_div_iff₀ hρ_sub_pos]
    have := (lt_div_iff₀ (Real.exp_pos K)).mp hρ_sub_lt
    linarith
  have hK_lt_log : K < Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) := by
    rw [← Real.log_exp K]
    exact Real.log_lt_log (Real.exp_pos K) hexp_lt
  have hTK : T < (M / 2) * K := by
    have hle : 2 * (T + 1) / M ≤ K := le_max_left _ _
    have h1 : (M / 2) * (2 * (T + 1) / M) ≤ (M / 2) * K :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hhalf)
    have h2 : (M / 2) * (2 * (T + 1) / M) = T + 1 := by field_simp
    linarith
  have hmul : (M / 2) * K < (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) :=
    mul_lt_mul_of_pos_left hK_lt_log hhalf
  exact lt_of_lt_of_le (lt_trans hTK hmul) (hlog ρ hρ1 hρ_le_ρ₀)

theorem far_time_no_arrival_of_deriv (M ρ₀ : ℝ) (t t' : ℝ → ℝ)
    (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hderiv : ∀ x, M / 2 < x → x ≤ ρ₀ → HasDerivAt t (t' x) x)
    (hcont : ∀ ρ, M / 2 < ρ → ρ ≤ ρ₀ → ContinuousOn t' (Set.uIcc ρ ρ₀))
    (hspeed : ∀ x, M / 2 < x → x ≤ ρ₀ → psi (M / x) ^ 2 / N (M / x) ≤ -t' x) :
    (∀ ρ, M / 2 < ρ → ρ ≤ ρ₀ →
      (M / 2) * Real.log ((ρ₀ - M / 2) / (ρ - M / 2)) ≤ t ρ - t ρ₀) ∧
    (∀ T : ℝ, ∃ δ > 0, ∀ ρ, M / 2 < ρ → ρ < M / 2 + δ → T < t ρ - t ρ₀) := by
  apply far_time_lower_bound_of_integral M ρ₀ t hM hρ₀
  intro ρ hρ1 hρ2
  have hftc : ∫ x in ρ..ρ₀, (-t' x) = t ρ - t ρ₀ := by
    have hd : ∀ x ∈ Set.uIcc ρ ρ₀, HasDerivAt (fun z => -t z) (-t' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hρ2] at hx
      exact (hderiv x (lt_of_lt_of_le hρ1 hx.1) hx.2).neg
    have hi : IntervalIntegrable (fun x => -t' x) volume ρ ρ₀ :=
      (hcont ρ hρ1 hρ2).neg.intervalIntegrable
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    linarith
  rw [← hftc]
  have hint_l : IntervalIntegrable (fun x => psi (M / x) ^ 2 / N (M / x)) volume ρ ρ₀ := by
    apply ContinuousOn.intervalIntegrable
    have hdiv : ContinuousOn (fun x => M / x) (Set.uIcc ρ ρ₀) :=
      ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by
        rw [Set.uIcc_of_le hρ2] at hx; dsimp; linarith [hx.1])
    have hω : ContinuousOn (fun x => omega (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [omega]; exact (continuousOn_const.add (hdiv.div_const 2)).div_const 2
    have hψ : ContinuousOn (fun x => psi (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [psi]; exact continuousOn_const.mul hω
    have hα : ContinuousOn (fun x => alpha (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [alpha]; exact (continuousOn_const.sub (hdiv.div_const 2)).div_const 2
    have hN : ContinuousOn (fun x => N (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [N]
      exact ContinuousOn.div hα hω (fun x hx => by
        rw [Set.uIcc_of_le hρ2] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        dsimp only [omega]; positivity)
    refine ContinuousOn.div (hψ.pow 2) hN (fun x hx => by
      rw [Set.uIcc_of_le hρ2] at hx
      have hxM : M / 2 < x := by linarith [hx.1]
      have hx0 : 0 < x := by linarith
      have hpos : 0 < alpha (M / x) := (alpha_pos_iff_outside M x hM hx0).2 hxM
      have hωpos : 0 < omega (M / x) := by dsimp only [omega]; positivity
      exact ne_of_gt (div_pos hpos hωpos))
  have hint_r : IntervalIntegrable (fun x => -t' x) volume ρ ρ₀ :=
    (hcont ρ hρ1 hρ2).neg.intervalIntegrable
  apply intervalIntegral.integral_mono_on hρ2 hint_l hint_r
  intro x hx
  exact hspeed x (lt_of_lt_of_le hρ1 hx.1) hx.2

theorem finite_count_far_time_finite (M ρ₀ : ℝ) (B Q : ℕ)
    (hM : 0 < M) (hB : 3 ≤ B) (hBQ : B < 2 * Q) (hQB : Q < B)
    (hρ₀ : (M / 2) * (B : ℝ) / (2 * (Q : ℝ) - B) ≤ ρ₀) :
    let ρ : ℝ := (M / 2) * (B : ℝ) / (2 * (Q : ℝ) - B)
    M / 2 < ρ ∧
    IntervalIntegrable (fun x => psi (M / x) ^ 2 / N (M / x)) volume ρ ρ₀ ∧
    ∫ x in ρ..ρ₀, psi (M / x) ^ 2 / N (M / x) ≤
      (ρ₀ - ρ) * (psi (M / ρ) ^ 2 / N (M / ρ)) := by
  intro ρ
  have hB2pos : (0 : ℝ) < (B : ℝ) - 2 := by
    have : (2 : ℝ) < B := by exact_mod_cast (by omega : 2 < B)
    linarith
  have h2QBpos : (0 : ℝ) < 2 * (Q : ℝ) - B := by
    have : (B : ℝ) < 2 * (Q : ℝ) := by exact_mod_cast hBQ
    linarith
  have hQB_le : 2 * (Q : ℝ) - B ≤ (B : ℝ) - 2 := by
    have h1 : Q ≤ B - 1 := by omega
    have h2 : (Q : ℝ) ≤ (B : ℝ) - 1 := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr h1
      rw [Nat.cast_sub (by omega)] at hcast
      simpa using hcast
    linarith
  have hρ_gt : M / 2 < ρ := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    have h1 : M / 2 < (M / 2) * (B : ℝ) / ((B : ℝ) - 2) := by
      have : M / ((B : ℝ) - 2) > 0 := div_pos hM hB2pos
      have hdiff : (M / 2) * (B : ℝ) / ((B : ℝ) - 2) - M / 2 = M / ((B : ℝ) - 2) := by
        field_simp; ring
      linarith
    have h2 : (M / 2) * (B : ℝ) / ((B : ℝ) - 2) ≤ ρ :=
      div_le_div_of_nonneg_left (by positivity) h2QBpos hQB_le
    linarith
  have hint : IntervalIntegrable (fun x => psi (M / x) ^ 2 / N (M / x)) volume ρ ρ₀ := by
    apply ContinuousOn.intervalIntegrable
    have hdiv : ContinuousOn (fun x => M / x) (Set.uIcc ρ ρ₀) :=
      ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by
        rw [Set.uIcc_of_le hρ₀] at hx; dsimp; linarith [hx.1])
    have hω : ContinuousOn (fun x => omega (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [omega]; exact (continuousOn_const.add (hdiv.div_const 2)).div_const 2
    have hψ : ContinuousOn (fun x => psi (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [psi]; exact continuousOn_const.mul hω
    have hα : ContinuousOn (fun x => alpha (M / x)) (Set.uIcc ρ ρ₀) := by
      dsimp only [alpha]; exact (continuousOn_const.sub (hdiv.div_const 2)).div_const 2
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
  have hmono : ∀ x ∈ Set.Icc ρ ρ₀,
      psi (M / x) ^ 2 / N (M / x) ≤ psi (M / ρ) ^ 2 / N (M / ρ) := by
    intro x hx
    have hrx : ρ ≤ x := hx.1
    have hxM : M / 2 < x := lt_of_lt_of_le hρ_gt hrx
    have hρ0 : 0 < ρ := by linarith
    have hx0 : 0 < x := by linarith
    have hpsi_x : psi (M / x) = (2 * x + M) / (2 * x) := by dsimp [psi, omega]; field_simp
    have hN_x : N (M / x) = (2 * x - M) / (2 * x + M) := by dsimp [N, alpha, omega]; field_simp
    have hpsi_r : psi (M / ρ) = (2 * ρ + M) / (2 * ρ) := by dsimp [psi, omega]; field_simp
    have hN_r : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by dsimp [N, alpha, omega]; field_simp
    rw [hpsi_x, hN_x, hpsi_r, hN_r]
    have hnum_x : 0 < 2 * x - M := by linarith
    have hnum_r : 0 < 2 * ρ - M := by linarith
    have h_lhs : ((2 * x + M) / (2 * x)) ^ 2 / ((2 * x - M) / (2 * x + M)) =
        (1 + M / (2 * x)) ^ 3 / (1 - M / (2 * x)) := by field_simp
    have h_rhs : ((2 * ρ + M) / (2 * ρ)) ^ 2 / ((2 * ρ - M) / (2 * ρ + M)) =
        (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ)) := by field_simp
    rw [h_lhs, h_rhs]
    have hu_le : M / (2 * x) ≤ M / (2 * ρ) := by
      exact div_le_div_of_nonneg_left (le_of_lt hM) (by positivity) (by linarith)
    have h1_x : 0 < 1 - M / (2 * x) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have h1_r : 0 < 1 - M / (2 * ρ) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hpow : (1 + M / (2 * x)) ^ 3 ≤ (1 + M / (2 * ρ)) ^ 3 := by
      have hp1 : 0 ≤ 1 + M / (2 * x) := by positivity
      have hp2 : 1 + M / (2 * x) ≤ 1 + M / (2 * ρ) := by linarith
      exact pow_le_pow_left₀ hp1 hp2 3
    have hden : 1 - M / (2 * ρ) ≤ 1 - M / (2 * x) := by linarith
    exact div_le_div₀ (by positivity) hpow h1_r hden
  have hconst_int : IntervalIntegrable (fun _ => psi (M / ρ) ^ 2 / N (M / ρ)) volume ρ ρ₀ :=
    intervalIntegrable_const
  have hle_int := intervalIntegral.integral_mono_on hρ₀ hint hconst_int hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  exact ⟨hρ_gt, hint, hle_int⟩

end PartB_FarTime

#print axioms whole_count_radius_exact
#print axioms whole_count_radius_lower_bound
#print axioms far_time_lower_bound_of_integral
#print axioms far_time_no_arrival_of_deriv
#print axioms finite_count_far_time_finite

end Physics.Thermo.VeryDarkBridge
