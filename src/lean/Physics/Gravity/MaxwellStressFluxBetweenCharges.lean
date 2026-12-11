import Mathlib
import Physics.E8.Basic

/-!
# Flat-space Maxwell stress flux between two charges

**Records:** CRY-910
**Shows:**
- `hasDerivAt_fluxAntideriv`: with `r₁(s) = √(s² + (z₀ + a)²)` and `r₂(s) = √(s² + (z₀ - a)²)`, `F(s) := -Q₁² s² / (8 r₁⁴) - Q₂² s² / (8 r₂⁴) + Q₁ Q₂ (s² + (z₀ + a)(z₀ - a)) / (2 d² r₁ r₂)` is an exact closed-form antiderivative of `2π s T_{zz}(s, z₀)` on all `ℝ` for any plane `z₀ ≠ ±a`.
- `flux_disk_eq`: by the fundamental theorem of calculus, `∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s = F R - F 0`.
- `maxwell_stress_flux_between`: for EVERY separating plane `z₀ ∈ (-a, a)`, `Filter.Tendsto (fun R => ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s) atTop (𝓝 (Q₁ * Q₂ / (2 * a) ^ 2))` (`+Q₁ Q₂ / d²`, exact coefficient `+1`), whereas for any exterior plane `a < |z₀|`, the integral converges to `0`.
**Does not show:**
- Reduction from the 2D plane integral `∬_{z=z₀} T_{zz} dx dy` in Cartesian `(x, y)` to the radial disk integral `∫₀^R 2π s T_{zz}(s, z₀) ds`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.MaxwellStressFluxBetweenCharges

open Real Filter intervalIntegral
open scoped Topology

noncomputable def rPlus (z₀ a s : ℝ) : ℝ := sqrt (s ^ 2 + (z₀ + a) ^ 2)
noncomputable def rMinus (z₀ a s : ℝ) : ℝ := sqrt (s ^ 2 + (z₀ - a) ^ 2)

/-- Azimuthal/cylindrical integrand `2π s T_{zz}(s, z₀) = (s / 4)(E_s² - E_z²)`. -/
noncomputable def fluxIntegrand (Q₁ Q₂ a z₀ s : ℝ) : ℝ :=
  let r₁ := rPlus z₀ a s
  let r₂ := rMinus z₀ a s
  let Es := Q₁ * s / r₁ ^ 3 + Q₂ * s / r₂ ^ 3
  let Ez := Q₁ * (z₀ + a) / r₁ ^ 3 + Q₂ * (z₀ - a) / r₂ ^ 3
  (s / 4) * (Es ^ 2 - Ez ^ 2)

/-- Exact closed-form antiderivative of `fluxIntegrand Q₁ Q₂ a z₀ s`. -/
noncomputable def fluxAntideriv (Q₁ Q₂ a z₀ s : ℝ) : ℝ :=
  -(Q₁ ^ 2 * s ^ 2 / (8 * rPlus z₀ a s ^ 4)) - Q₂ ^ 2 * s ^ 2 / (8 * rMinus z₀ a s ^ 4) +
    Q₁ * Q₂ * (s ^ 2 + (z₀ + a) * (z₀ - a)) / (2 * (2 * a) ^ 2 * rPlus z₀ a s * rMinus z₀ a s)

private lemma hasDerivAt_sqrt_sq_add {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sqrt (t ^ 2 + c ^ 2)) (s / sqrt (s ^ 2 + c ^ 2)) s := by
  have hpos : 0 < s ^ 2 + c ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hc)
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).add_const (c ^ 2))
  have hsqrt := hinner.sqrt hpos.ne'
  convert hsqrt using 1
  field_simp [(sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_self_term (Q p : ℝ) (hp : p ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => -(Q ^ 2 * t ^ 2 / (8 * sqrt (t ^ 2 + p ^ 2) ^ 4)))
      ((s / 4) * ((Q * s / sqrt (s ^ 2 + p ^ 2) ^ 3) ^ 2 -
        (Q * p / sqrt (s ^ 2 + p ^ 2) ^ 3) ^ 2)) s := by
  set r := sqrt (s ^ 2 + p ^ 2)
  have hpos : 0 < s ^ 2 + p ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hp)
  have hrpos : 0 < r := sqrt_pos.mpr hpos
  have hrsq : r ^ 2 = s ^ 2 + p ^ 2 := sq_sqrt hpos.le
  have hr_d : HasDerivAt (fun t => sqrt (t ^ 2 + p ^ 2)) (s / r) s := hasDerivAt_sqrt_sq_add hp s
  have hden_d : HasDerivAt (fun t => 8 * sqrt (t ^ 2 + p ^ 2) ^ 4)
      (32 * s * (s ^ 2 + p ^ 2)) s := by
    refine ((hr_d.fun_pow 4).const_mul 8).congr_deriv ?_
    have hr3 : r ^ 3 = r * (s ^ 2 + p ^ 2) := by
      calc r ^ 3 = r * r ^ 2 := by ring
        _ = r * (s ^ 2 + p ^ 2) := by rw [hrsq]
    change 8 * (4 * r ^ 3 * (s / r)) = 32 * s * (s ^ 2 + p ^ 2)
    rw [hr3]
    field_simp [hrpos.ne']
    ring
  have hnum_d : HasDerivAt (fun t => Q ^ 2 * t ^ 2) (2 * Q ^ 2 * s) s := by
    refine ((hasDerivAt_pow 2 s).const_mul (Q ^ 2)).congr_deriv ?_
    ring
  have hq := (hnum_d.fun_div hden_d (by positivity)).neg
  refine hq.congr_deriv ?_
  have hr4 : r ^ 4 = (s ^ 2 + p ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (s ^ 2 + p ^ 2) ^ 2 := by rw [hrsq]
  have hr6 : r ^ 6 = (s ^ 2 + p ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = (s ^ 2 + p ^ 2) ^ 3 := by rw [hrsq]
  change -((2 * Q ^ 2 * s * (8 * r ^ 4) - Q ^ 2 * s ^ 2 * (32 * s * (s ^ 2 + p ^ 2))) /
      (8 * r ^ 4) ^ 2) =
    (s / 4) * ((Q * s / r ^ 3) ^ 2 - (Q * p / r ^ 3) ^ 2)
  rw [show (Q * s / r ^ 3) ^ 2 - (Q * p / r ^ 3) ^ 2 = (Q ^ 2 * s ^ 2 - Q ^ 2 * p ^ 2) / r ^ 6 by ring,
    hr4, hr6]
  field_simp [hpos.ne']
  ring

private lemma hasDerivAt_cross_term (Q₁ Q₂ p₁ p₂ : ℝ) (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0)
    (hd : p₁ - p₂ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Q₁ * Q₂ * (t ^ 2 + p₁ * p₂) /
        (2 * (p₁ - p₂) ^ 2 * sqrt (t ^ 2 + p₁ ^ 2) * sqrt (t ^ 2 + p₂ ^ 2)))
      ((s / 4) * (2 * (Q₁ * s / sqrt (s ^ 2 + p₁ ^ 2) ^ 3) * (Q₂ * s / sqrt (s ^ 2 + p₂ ^ 2) ^ 3) -
        2 * (Q₁ * p₁ / sqrt (s ^ 2 + p₁ ^ 2) ^ 3) * (Q₂ * p₂ / sqrt (s ^ 2 + p₂ ^ 2) ^ 3))) s := by
  set r₁ := sqrt (s ^ 2 + p₁ ^ 2)
  set r₂ := sqrt (s ^ 2 + p₂ ^ 2)
  have hp1_pos : 0 < s ^ 2 + p₁ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hp1)
  have hp2_pos : 0 < s ^ 2 + p₂ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hp2)
  have hr1_pos : 0 < r₁ := sqrt_pos.mpr hp1_pos
  have hr2_pos : 0 < r₂ := sqrt_pos.mpr hp2_pos
  have hr1_sq : r₁ ^ 2 = s ^ 2 + p₁ ^ 2 := sq_sqrt hp1_pos.le
  have hr2_sq : r₂ ^ 2 = s ^ 2 + p₂ ^ 2 := sq_sqrt hp2_pos.le
  have hr1_d := hasDerivAt_sqrt_sq_add hp1 s
  have hr2_d := hasDerivAt_sqrt_sq_add hp2 s
  have hden_d : HasDerivAt (fun t => 2 * (p₁ - p₂) ^ 2 * sqrt (t ^ 2 + p₁ ^ 2) * sqrt (t ^ 2 + p₂ ^ 2))
      (2 * (p₁ - p₂) ^ 2 * ((s / r₁) * r₂ + r₁ * (s / r₂))) s := by
    have hp := (hr1_d.fun_mul hr2_d).const_mul (2 * (p₁ - p₂) ^ 2)
    have hfun : (fun y => 2 * (p₁ - p₂) ^ 2 * (sqrt (y ^ 2 + p₁ ^ 2) * sqrt (y ^ 2 + p₂ ^ 2))) =
        (fun t => 2 * (p₁ - p₂) ^ 2 * sqrt (t ^ 2 + p₁ ^ 2) * sqrt (t ^ 2 + p₂ ^ 2)) := by
      ext t; ring
    rw [hfun] at hp
    exact hp
  have hnum_d : HasDerivAt (fun t => Q₁ * Q₂ * (t ^ 2 + p₁ * p₂)) (2 * Q₁ * Q₂ * s) s := by
    have hsq := ((hasDerivAt_pow 2 s).add_const (p₁ * p₂)).const_mul (Q₁ * Q₂)
    refine hsq.congr_deriv ?_
    ring
  have hden0 : 2 * (p₁ - p₂) ^ 2 * r₁ * r₂ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) hr1_pos.ne') hr2_pos.ne'
  have hq := hnum_d.fun_div hden_d hden0
  refine hq.congr_deriv ?_
  change (2 * Q₁ * Q₂ * s * (2 * (p₁ - p₂) ^ 2 * r₁ * r₂) -
      Q₁ * Q₂ * (s ^ 2 + p₁ * p₂) * (2 * (p₁ - p₂) ^ 2 * ((s / r₁) * r₂ + r₁ * (s / r₂)))) /
      (2 * (p₁ - p₂) ^ 2 * r₁ * r₂) ^ 2 =
    (s / 4) * (2 * (Q₁ * s / r₁ ^ 3) * (Q₂ * s / r₂ ^ 3) -
      2 * (Q₁ * p₁ / r₁ ^ 3) * (Q₂ * p₂ / r₂ ^ 3))
  have hpoly : 2 * r₁ ^ 2 * r₂ ^ 2 - (s ^ 2 + p₁ * p₂) * (r₁ ^ 2 + r₂ ^ 2) =
      (p₁ - p₂) ^ 2 * (s ^ 2 - p₁ * p₂) := by
    rw [hr1_sq, hr2_sq]; ring
  calc (2 * Q₁ * Q₂ * s * (2 * (p₁ - p₂) ^ 2 * r₁ * r₂) -
        Q₁ * Q₂ * (s ^ 2 + p₁ * p₂) * (2 * (p₁ - p₂) ^ 2 * ((s / r₁) * r₂ + r₁ * (s / r₂)))) /
        (2 * (p₁ - p₂) ^ 2 * r₁ * r₂) ^ 2
      = Q₁ * Q₂ * s * (2 * r₁ ^ 2 * r₂ ^ 2 - (s ^ 2 + p₁ * p₂) * (r₁ ^ 2 + r₂ ^ 2)) /
          (2 * (p₁ - p₂) ^ 2 * r₁ ^ 3 * r₂ ^ 3) := by
        field_simp [hr1_pos.ne', hr2_pos.ne', hd]
        ring
    _ = Q₁ * Q₂ * s * ((p₁ - p₂) ^ 2 * (s ^ 2 - p₁ * p₂)) /
          (2 * (p₁ - p₂) ^ 2 * r₁ ^ 3 * r₂ ^ 3) := by rw [hpoly]
    _ = (s / 4) * (2 * (Q₁ * s / r₁ ^ 3) * (Q₂ * s / r₂ ^ 3) -
          2 * (Q₁ * p₁ / r₁ ^ 3) * (Q₂ * p₂ / r₂ ^ 3)) := by
        field_simp [hr1_pos.ne', hr2_pos.ne', hd]
        ring

theorem hasDerivAt_fluxAntideriv {Q₁ Q₂ a z₀ : ℝ} (ha : a ≠ 0)
    (hz1 : z₀ + a ≠ 0) (hz2 : z₀ - a ≠ 0) (s : ℝ) :
    HasDerivAt (fluxAntideriv Q₁ Q₂ a z₀) (fluxIntegrand Q₁ Q₂ a z₀ s) s := by
  have h1 := hasDerivAt_self_term Q₁ (z₀ + a) hz1 s
  have h2 := hasDerivAt_self_term Q₂ (z₀ - a) hz2 s
  have hd : (z₀ + a) - (z₀ - a) ≠ 0 := by
    rw [show (z₀ + a) - (z₀ - a) = 2 * a by ring]
    exact mul_ne_zero (by norm_num) ha
  have h3 := hasDerivAt_cross_term Q₁ Q₂ (z₀ + a) (z₀ - a) hz1 hz2 hd s
  have hsum := (h1.fun_add h2).fun_add h3
  have hF : (fun t : ℝ =>
      -(Q₁ ^ 2 * t ^ 2 / (8 * sqrt (t ^ 2 + (z₀ + a) ^ 2) ^ 4)) +
      -(Q₂ ^ 2 * t ^ 2 / (8 * sqrt (t ^ 2 + (z₀ - a) ^ 2) ^ 4)) +
      Q₁ * Q₂ * (t ^ 2 + (z₀ + a) * (z₀ - a)) /
        (2 * ((z₀ + a) - (z₀ - a)) ^ 2 * sqrt (t ^ 2 + (z₀ + a) ^ 2) * sqrt (t ^ 2 + (z₀ - a) ^ 2))) =
      fluxAntideriv Q₁ Q₂ a z₀ := by
    ext t
    unfold fluxAntideriv rPlus rMinus
    rw [show (z₀ + a) - (z₀ - a) = 2 * a by ring]
    ring
  rw [hF] at hsum
  refine hsum.congr_deriv ?_
  unfold fluxIntegrand rPlus rMinus
  ring

private lemma rPlus_pos (z₀ a s : ℝ) (hz : z₀ + a ≠ 0) : 0 < rPlus z₀ a s :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hz))

private lemma rMinus_pos (z₀ a s : ℝ) (hz : z₀ - a ≠ 0) : 0 < rMinus z₀ a s :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hz))

private lemma continuous_fluxIntegrand {Q₁ Q₂ a z₀ : ℝ} (hz1 : z₀ + a ≠ 0) (hz2 : z₀ - a ≠ 0) :
    Continuous (fluxIntegrand Q₁ Q₂ a z₀) := by
  have hc1 : Continuous (rPlus z₀ a) := ((continuous_pow 2).add continuous_const).sqrt
  have hc2 : Continuous (rMinus z₀ a) := ((continuous_pow 2).add continuous_const).sqrt
  have hn1 : ∀ s, rPlus z₀ a s ^ 3 ≠ 0 := fun s => pow_ne_zero 3 (rPlus_pos z₀ a s hz1).ne'
  have hn2 : ∀ s, rMinus z₀ a s ^ 3 ≠ 0 := fun s => pow_ne_zero 3 (rMinus_pos z₀ a s hz2).ne'
  unfold fluxIntegrand
  refine (continuous_id.div_const 4).mul ?_
  refine Continuous.sub (Continuous.pow ?_ 2) (Continuous.pow ?_ 2)
  · exact ((continuous_const.mul continuous_id).div (hc1.pow 3) hn1).add
      ((continuous_const.mul continuous_id).div (hc2.pow 3) hn2)
  · exact (continuous_const.div (hc1.pow 3) hn1).add (continuous_const.div (hc2.pow 3) hn2)

/-- Fundamental theorem evaluation of the cylindrical Maxwell stress disk integral on `[0, R]`. -/
theorem flux_disk_eq {Q₁ Q₂ a z₀ : ℝ} (ha : a ≠ 0) (hz1 : z₀ + a ≠ 0) (hz2 : z₀ - a ≠ 0)
    (R : ℝ) :
    ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s =
      fluxAntideriv Q₁ Q₂ a z₀ R - fluxAntideriv Q₁ Q₂ a z₀ 0 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fluxAntideriv Q₁ Q₂ a z₀) (fluxIntegrand Q₁ Q₂ a z₀ s) s :=
    fun s _ => hasDerivAt_fluxAntideriv ha hz1 hz2 s
  have hint : IntervalIntegrable (fluxIntegrand Q₁ Q₂ a z₀) MeasureTheory.volume 0 R :=
    (continuous_fluxIntegrand hz1 hz2).intervalIntegrable 0 R
  exact integral_eq_sub_of_hasDerivAt hderiv hint

private lemma tendsto_fluxAntideriv_atTop (Q₁ Q₂ a z₀ : ℝ) (ha : a ≠ 0)
    (hz1 : z₀ + a ≠ 0) (hz2 : z₀ - a ≠ 0) :
    Tendsto (fluxAntideriv Q₁ Q₂ a z₀) atTop (𝓝 (Q₁ * Q₂ / (2 * (2 * a) ^ 2))) := by
  have hinv2 : Tendsto (fun R : ℝ => R⁻¹ ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => (R⁻¹) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2
    simpa using ht
  have hsqrt : ∀ p : ℝ, p ≠ 0 →
      Tendsto (fun R : ℝ => sqrt (1 + p ^ 2 * R⁻¹ ^ 2)) atTop (𝓝 1) := fun p _ => by
    have ht : Tendsto (fun R : ℝ => 1 + p ^ 2 * R⁻¹ ^ 2) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := p ^ 2)).mul hinv2)
      simpa using h1
    simpa using ht.sqrt
  have hev_self : ∀ (Q p : ℝ), p ≠ 0 →
      Tendsto (fun R : ℝ => Q ^ 2 * R ^ 2 / (8 * sqrt (R ^ 2 + p ^ 2) ^ 4)) atTop (𝓝 0) := by
    intro Q p hp
    have heq : ∀ᶠ R : ℝ in atTop,
        Q ^ 2 * R ^ 2 / (8 * sqrt (R ^ 2 + p ^ 2) ^ 4) =
          Q ^ 2 * R⁻¹ ^ 2 / (8 * (1 + p ^ 2 * R⁻¹ ^ 2) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hpos : 0 < R ^ 2 + p ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg R) (sq_pos_iff.mpr hp)
      have hsq : sqrt (R ^ 2 + p ^ 2) ^ 4 = (R ^ 2 + p ^ 2) ^ 2 := by
        calc sqrt (R ^ 2 + p ^ 2) ^ 4 = (sqrt (R ^ 2 + p ^ 2) ^ 2) ^ 2 := by ring
          _ = (R ^ 2 + p ^ 2) ^ 2 := by rw [sq_sqrt hpos.le]
      rw [hsq]
      field_simp [hR.ne']
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have htnum : Tendsto (fun R : ℝ => Q ^ 2 * R⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Q ^ 2)).mul hinv2
    have htden : Tendsto (fun R : ℝ => 8 * (1 + p ^ 2 * R⁻¹ ^ 2) ^ 2) atTop (𝓝 8) := by
      have ht := (tendsto_const_nhds (x := (8 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := p ^ 2)).mul hinv2)).pow 2)
      simpa using ht
    have hq : Tendsto (fun R : ℝ => (Q ^ 2 * R⁻¹ ^ 2) / (8 * (1 + p ^ 2 * R⁻¹ ^ 2) ^ 2))
        atTop (𝓝 (0 / 8)) := htnum.div htden (by norm_num)
    simpa [zero_div] using hq
  have hev_cross : Tendsto (fun R : ℝ => Q₁ * Q₂ * (R ^ 2 + (z₀ + a) * (z₀ - a)) /
      (2 * (2 * a) ^ 2 * rPlus z₀ a R * rMinus z₀ a R))
      atTop (𝓝 (Q₁ * Q₂ / (2 * (2 * a) ^ 2))) := by
    have heq : ∀ᶠ R : ℝ in atTop,
        Q₁ * Q₂ * (R ^ 2 + (z₀ + a) * (z₀ - a)) / (2 * (2 * a) ^ 2 * rPlus z₀ a R * rMinus z₀ a R) =
          (Q₁ * Q₂ * (1 + (z₀ + a) * (z₀ - a) * R⁻¹ ^ 2)) /
            (2 * (2 * a) ^ 2 * sqrt (1 + (z₀ + a) ^ 2 * R⁻¹ ^ 2) *
              sqrt (1 + (z₀ - a) ^ 2 * R⁻¹ ^ 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hr1 : rPlus z₀ a R = R * sqrt (1 + (z₀ + a) ^ 2 * R⁻¹ ^ 2) := by
        unfold rPlus
        have h1e : R ^ 2 + (z₀ + a) ^ 2 = R ^ 2 * (1 + (z₀ + a) ^ 2 * R⁻¹ ^ 2) := by
          field_simp [hR.ne']
        rw [h1e, sqrt_mul (sq_nonneg R), sqrt_sq hR.le]
      have hr2 : rMinus z₀ a R = R * sqrt (1 + (z₀ - a) ^ 2 * R⁻¹ ^ 2) := by
        unfold rMinus
        have h2e : R ^ 2 + (z₀ - a) ^ 2 = R ^ 2 * (1 + (z₀ - a) ^ 2 * R⁻¹ ^ 2) := by
          field_simp [hR.ne']
        rw [h2e, sqrt_mul (sq_nonneg R), sqrt_sq hR.le]
      rw [hr1, hr2]
      have hd0 : 2 * (2 * a) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (by simp [ha]))
      have hs1 : sqrt (1 + (z₀ + a) ^ 2 * R⁻¹ ^ 2) ≠ 0 :=
        (sqrt_pos.mpr (by positivity)).ne'
      have hs2 : sqrt (1 + (z₀ - a) ^ 2 * R⁻¹ ^ 2) ≠ 0 :=
        (sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR.ne', hd0, hs1, hs2]
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have hnum : Tendsto (fun R : ℝ => Q₁ * Q₂ * (1 + (z₀ + a) * (z₀ - a) * R⁻¹ ^ 2))
        atTop (𝓝 (Q₁ * Q₂)) := by
      have ht := (tendsto_const_nhds (x := Q₁ * Q₂)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (z₀ + a) * (z₀ - a))).mul hinv2))
      simpa using ht
    have hden : Tendsto (fun R : ℝ => 2 * (2 * a) ^ 2 * sqrt (1 + (z₀ + a) ^ 2 * R⁻¹ ^ 2) *
        sqrt (1 + (z₀ - a) ^ 2 * R⁻¹ ^ 2)) atTop (𝓝 (2 * (2 * a) ^ 2)) := by
      have ht := ((tendsto_const_nhds (x := 2 * (2 * a) ^ 2)).mul (hsqrt _ hz1)).mul (hsqrt _ hz2)
      simpa using ht
    have hd0 : 2 * (2 * a) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (by simp [ha]))
    exact hnum.div hden hd0
  have ht1 := (hev_self Q₁ (z₀ + a) hz1).neg
  have ht2 := hev_self Q₂ (z₀ - a) hz2
  unfold fluxAntideriv
  unfold rPlus rMinus at hev_cross ⊢
  have ht := (ht1.sub ht2).add hev_cross
  simpa using ht

/-- **Maxwell's stress flux between two charges (`HL-37.3`):**
For any separating plane `-a < z₀ < a` (`a > 0`, separation `d = 2a`),
`lim_{R → ∞} ∫₀^R 2π s T_{zz}(s, z₀) ds = Q₁ Q₂ / (2a)² = Q₁ Q₂ / d²`. -/
theorem maxwell_stress_flux_between {Q₁ Q₂ a z₀ : ℝ} (ha : 0 < a)
    (hlo : -a < z₀) (hhi : z₀ < a) :
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s)
      atTop (𝓝 (Q₁ * Q₂ / (2 * a) ^ 2)) := by
  have hz1 : z₀ + a ≠ 0 := by linarith
  have hz2 : z₀ - a ≠ 0 := by linarith
  have hflux0 : fluxAntideriv Q₁ Q₂ a z₀ 0 = -(Q₁ * Q₂ / (2 * (2 * a) ^ 2)) := by
    have h1 : rPlus z₀ a 0 = z₀ + a := by
      unfold rPlus; simp [sqrt_sq (by linarith : 0 ≤ z₀ + a)]
    have h2 : rMinus z₀ a 0 = -(z₀ - a) := by
      unfold rMinus
      rw [show (0 : ℝ) ^ 2 + (z₀ - a) ^ 2 = (-(z₀ - a)) ^ 2 by ring]
      exact sqrt_sq (by linarith)
    unfold fluxAntideriv
    rw [h1, h2]
    have hd0 : (2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    field_simp [hz1, hz2, hd0]
    ring
  have heq : (fun R : ℝ => ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s) =
      (fun R : ℝ => fluxAntideriv Q₁ Q₂ a z₀ R - fluxAntideriv Q₁ Q₂ a z₀ 0) := by
    ext R; exact flux_disk_eq ha.ne' hz1 hz2 R
  rw [heq, hflux0]
  have ht := (tendsto_fluxAntideriv_atTop Q₁ Q₂ a z₀ ha.ne' hz1 hz2).sub_const
    (-(Q₁ * Q₂ / (2 * (2 * a) ^ 2)))
  convert ht using 1
  ring

/-- Outside either charge (`a < z₀` or `z₀ < -a`), the asymptotic stress flux through the
infinite plane vanishes identically (`= 0`). -/
theorem maxwell_stress_flux_outside {Q₁ Q₂ a z₀ : ℝ} (ha : 0 < a)
    (hout : a < z₀ ∨ z₀ < -a) :
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s)
      atTop (𝓝 0) := by
  have hz1 : z₀ + a ≠ 0 := by rcases hout with h | h <;> linarith
  have hz2 : z₀ - a ≠ 0 := by rcases hout with h | h <;> linarith
  have hflux0 : fluxAntideriv Q₁ Q₂ a z₀ 0 = Q₁ * Q₂ / (2 * (2 * a) ^ 2) := by
    rcases hout with h | h
    · have h1 : rPlus z₀ a 0 = z₀ + a := by
        unfold rPlus; simp [sqrt_sq (by linarith : 0 ≤ z₀ + a)]
      have h2 : rMinus z₀ a 0 = z₀ - a := by
        unfold rMinus; simp [sqrt_sq (by linarith : 0 ≤ z₀ - a)]
      unfold fluxAntideriv; rw [h1, h2]
      have hd0 : (2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp [hz1, hz2, hd0]; ring
    · have h1 : rPlus z₀ a 0 = -(z₀ + a) := by
        unfold rPlus
        rw [show (0 : ℝ) ^ 2 + (z₀ + a) ^ 2 = (-(z₀ + a)) ^ 2 by ring]
        exact sqrt_sq (by linarith)
      have h2 : rMinus z₀ a 0 = -(z₀ - a) := by
        unfold rMinus
        rw [show (0 : ℝ) ^ 2 + (z₀ - a) ^ 2 = (-(z₀ - a)) ^ 2 by ring]
        exact sqrt_sq (by linarith)
      unfold fluxAntideriv; rw [h1, h2]
      have hd0 : (2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp [hz1, hz2, hd0]; ring
  have heq : (fun R : ℝ => ∫ s in (0 : ℝ)..R, fluxIntegrand Q₁ Q₂ a z₀ s) =
      (fun R : ℝ => fluxAntideriv Q₁ Q₂ a z₀ R - fluxAntideriv Q₁ Q₂ a z₀ 0) := by
    ext R; exact flux_disk_eq ha.ne' hz1 hz2 R
  rw [heq, hflux0]
  have ht := (tendsto_fluxAntideriv_atTop Q₁ Q₂ a z₀ ha.ne' hz1 hz2).sub_const
    (Q₁ * Q₂ / (2 * (2 * a) ^ 2))
  simpa [sub_self] using ht

#print axioms hasDerivAt_fluxAntideriv
#print axioms flux_disk_eq
#print axioms maxwell_stress_flux_between
#print axioms maxwell_stress_flux_outside

end Physics.Gravity.MaxwellStressFluxBetweenCharges
