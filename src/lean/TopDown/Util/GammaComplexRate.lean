import Mathlib

/-!
# The damped power integral with a complex rate (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** PRJ-013, WAL-042
**Shows:**
- Formalises top-down statements including norm F, F_measurable, bound_integrable, F_integrable, integral_differentiableAt, integral_cpow_mul_exp_neg_mul_Ioi_complex.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Util.GammaComplexRate

open Complex MeasureTheory Set Filter Topology

/-- The integrand. -/
noncomputable def F (a r : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * exp (-(r * t))

theorem norm_F (a r : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖F a r t‖ = t ^ (a.re - 1) * Real.exp (-(r.re * t)) := by
  unfold F
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp

theorem F_measurable (a r : ℂ) :
    AEStronglyMeasurable (F a r) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt ?_)
    measurableSet_Ioi
  unfold F
  refine ContinuousAt.mul (continuousAt_ofReal_cpow_const t (a - 1) (Or.inr (ne_of_gt ht))) ?_
  fun_prop

theorem bound_integrable (s b : ℝ) (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

theorem F_integrable (a r : ℂ) (ha : 0 < a.re) (hr : 0 < r.re) :
    Integrable (F a r) (volume.restrict (Ioi (0 : ℝ))) := by
  refine Integrable.mono' (bound_integrable (a.re - 1) r.re (by linarith) hr) (F_measurable a r) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [norm_F a r ht]

/-- The integral is differentiable in the rate. -/
theorem integral_differentiableAt (a r₀ : ℂ) (ha : 0 < a.re) (hr : 0 < r₀.re) :
    DifferentiableAt ℂ (fun r => ∫ t in Ioi (0 : ℝ), F a r t) r₀ := by
  have hball : Metric.ball r₀ (r₀.re / 2) ∈ 𝓝 r₀ := Metric.ball_mem_nhds _ (by linarith)
  have hre : ∀ r ∈ Metric.ball r₀ (r₀.re / 2), r₀.re / 2 < r.re := by
    intro r hr'
    have h1 : |(r - r₀).re| ≤ ‖r - r₀‖ := abs_re_le_norm _
    have h2 : ‖r - r₀‖ < r₀.re / 2 := by simpa [dist_eq_norm] using hr'
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
    simp only [sub_re] at h3
    linarith [h3.1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun r t => F a r t) (F' := fun r t => -(t : ℂ) * F a r t)
    (bound := fun t : ℝ => t ^ a.re * Real.exp (-(r₀.re / 2 * t))) (x₀ := r₀)
    hball (Eventually.of_forall fun r => F_measurable a r) (F_integrable a r₀ ha hr)
    ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  · -- measurability of the derivative
    have : AEStronglyMeasurable (fun t : ℝ => -(t : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable
    exact this.mul (F_measurable a r₀)
  · -- the bound
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht r hr' => ?_)
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_neg, norm_F a r ht', Complex.norm_of_nonneg ht'.le]
    have h1 : t * t ^ (a.re - 1) = t ^ a.re := by
      rw [Real.rpow_sub_one ht'.ne']; field_simp
    have h2 : Real.exp (-(r.re * t)) ≤ Real.exp (-(r₀.re / 2 * t)) := by
      apply Real.exp_le_exp.mpr
      have := hre r hr'
      nlinarith
    calc t * (t ^ (a.re - 1) * Real.exp (-(r.re * t)))
        = t ^ a.re * Real.exp (-(r.re * t)) := by rw [← mul_assoc, h1]
      _ ≤ t ^ a.re * Real.exp (-(r₀.re / 2 * t)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht'.le _)
  · exact bound_integrable a.re (r₀.re / 2) (by linarith) (by linarith)
  · -- the derivative in the rate
    refine Eventually.of_forall fun t r _ => ?_
    have h1 : HasDerivAt (fun y : ℂ => -(t : ℂ) * y) (-(t : ℂ)) r := by
      simpa using (hasDerivAt_id r).const_mul (-(t : ℂ))
    have h2 := (h1.cexp).const_mul ((t : ℂ) ^ (a - 1))
    have hF : (fun y : ℂ => F a y t) = fun y => (t : ℂ) ^ (a - 1) * cexp (-(t : ℂ) * y) := by
      funext y; unfold F; congr 2; ring
    rw [hF]
    convert h2 using 1
    unfold F
    have : cexp (-(r * (t : ℂ))) = cexp (-(t : ℂ) * r) := by congr 1; ring
    rw [this]; ring

/-- **The damped power integral for a complex rate.** -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complex (a r : ℂ) (ha : 0 < a.re) (hr : 0 < r.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-(r * t)) = (1 / r) ^ a * Gamma a := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hG : AnalyticOnNhd ℂ (fun r => ∫ t in Ioi (0 : ℝ), F a r t) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (integral_differentiableAt a z ha hz).differentiableWithinAt) hUo
  have hH : AnalyticOnNhd ℂ (fun r : ℂ => (1 / r) ^ a * Gamma a) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz0 : z ≠ 0 := fun h => by simp [hU, h] at hz
    have hslit : (1 / z) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left
      rw [one_div, inv_re]
      exact div_pos hz (normSq_pos.mpr hz0)
    have hd : DifferentiableAt ℂ (fun w : ℂ => 1 / w) z :=
      (differentiableAt_const 1).div differentiableAt_id hz0
    exact ((hd.cpow (differentiableAt_const a) hslit).mul_const _).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  -- real rates near one
  let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0
      have := (continuous_ofReal.tendsto 1).comp h0
      simpa [u, Function.comp_def] using this
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro h
      have h' : u n = 1 := h
      have h2 := congrArg Complex.re h'
      simp only [u, ofReal_re, one_re] at h2
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (fun r => ∫ t in Ioi (0 : ℝ), F a r t) z = (fun r : ℂ => (1 / r) ^ a * Gamma a) z := by
    refine hu.frequently (Frequently.of_forall fun n => ?_)
    have hx : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    have := integral_cpow_mul_exp_neg_mul_Ioi ha hx
    simpa [F, u] using this
  have := hG.eqOn_of_preconnected_of_frequently_eq hH hUc h1 hfreq hr
  simpa [F] using this

end TopDown.Util.GammaComplexRate
