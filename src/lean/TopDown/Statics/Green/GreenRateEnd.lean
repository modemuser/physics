import TopDown.Statics.Green.GreenRate

/-!
# The rate theorem (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-029
**Shows:**
- Formalises top-down statements including Fx_close, hdom_le, flim_le_hdom, Fx_near, lazy_rate.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenRateEnd
open TopDown.Statics.Green.GreenRate

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-- **Large times** (`t ≥ 6/√r`): `|F_x(t) − flim(t)| ≤ flim(t)·(8/t + 16/t²)/r`. -/
theorem Fx_close {x : Z3} (hr : 1 ≤ eucl x) {t : ℝ} (ht : 6 / √(eucl x) ≤ t) :
    |Fx x t - flim t| ≤ wgt t / eucl x := by
  set r := eucl x with hrdef
  have hw1 : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  have hrw : r = √r ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set w := √r with hw
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hwt : 6 ≤ w * t := by rw [div_le_iff₀ (by positivity)] at ht; linarith
  set N := Nr t r with hNdef
  have hNle : (N : ℝ) ≤ r ^ 2 * t := Nat.floor_le (by positivity)
  have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
  have hr2t : 6 * w ^ 3 ≤ r ^ 2 * t := by
    rw [hrw, show (w ^ 2) ^ 2 * t = w ^ 3 * (w * t) by ring]
    exact mul_le_mul_of_nonneg_left hwt (by positivity) |>.trans_eq' (by ring)
  have hw3 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw31 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
  have hNr : 2 * r ≤ N := by rw [hrw]; linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNne : N ≠ 0 := by exact_mod_cast hN0.ne'
  have hcb := c_bounds hNne
  obtain ⟨hU, hL⟩ := sandwich hr ht0 hNle hNgt hNr (c_pos N).le hcb.1 hcb.2
  obtain ⟨hFl, hFu⟩ := Fx_between (x := x) (t := t) (by linarith : r ≤ (N : ℝ)) hr
  set u := 2 / (N : ℝ) + 2 * r ^ 3 / (N : ℝ) ^ 2 with hu
  have hr0 : 0 < r := by linarith
  have hN2 : r ^ 2 * t / 2 ≤ N := by linarith
  have hrt : 0 < r ^ 2 * t := by positivity
  have hu_a : 2 / (N : ℝ) ≤ 4 / (r * t) := by
    rw [div_le_div_iff₀ hN0 (by positivity)]
    nlinarith
  have hu_b : 2 * r ^ 3 / (N : ℝ) ^ 2 ≤ 8 / (r * t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (r ^ 2 * t / 2) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have h2 : 2 * r ^ 3 * (r * t ^ 2) = 8 * (r ^ 2 * t / 2) ^ 2 := by ring
    rw [h2]; linarith
  have hu_le : u ≤ (4 / t + 8 / t ^ 2) / r := by
    rw [hu, show (4 / t + 8 / t ^ 2) / r = 4 / (r * t) + 8 / (r * t ^ 2) by field_simp]
    linarith
  have hu1 : u ≤ 1 := by
    have e1 : 2 / (N : ℝ) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have e2 : 2 * r ^ 3 / (N : ℝ) ^ 2 ≤ 2 / 9 := by
      refine hu_b.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 36 ≤ r * t ^ 2 := by rw [hrw]; nlinarith
      linarith
    linarith
  have hu0 : 0 ≤ u := by positivity
  have hf0 : 0 ≤ flim t := by unfold flim; positivity
  have hFF : |Fx x t - flim t| ≤ 2 * u * flim t := by
    rw [abs_le]
    constructor
    · have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have : flim t * (1 - u) ≤ Fx x t :=
        (mul_le_mul_of_nonneg_left h1 hf0).trans (hL.trans hFl)
      nlinarith
    · have h1 : Real.exp u - 1 ≤ 2 * u := by
        have := Real.abs_exp_sub_one_le (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
        rw [abs_of_nonneg hu0] at this
        exact (le_abs_self _).trans this
      have : Fx x t ≤ flim t * Real.exp u := hFu.trans hU
      nlinarith
  calc |Fx x t - flim t| ≤ 2 * u * flim t := hFF
    _ ≤ 2 * ((4 / t + 8 / t ^ 2) / r) * flim t := by gcongr
    _ = wgt t / r := by unfold wgt; field_simp; ring

/-- `t^{−3/2}e^{−1/(2t)} ≤ 48·t√t` (from `e^y ≥ y³/6`). -/
lemma hdom_le {t : ℝ} (ht : 0 < t) : hdom t ≤ 48 * t * √t := by
  unfold hdom
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  have h32 : t ^ (-(3 / 2 : ℝ)) = (t * √t)⁻¹ := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have he : Real.exp (-(1 / 2) * t⁻¹) ≤ 48 * t ^ 3 := by
    have h := Real.pow_div_factorial_le_exp (x := 1 / 2 * t⁻¹) (by positivity) 3
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h
    simp [Nat.factorial]; field_simp; ring
  rw [h32]
  calc (t * √t)⁻¹ * Real.exp (-(1 / 2) * t⁻¹) ≤ (t * √t)⁻¹ * (48 * t ^ 3) := by gcongr
    _ = 48 * t * √t := by
        field_simp
        nlinarith [hss]

lemma flim_le_hdom {t : ℝ} (ht : 0 < t) : flim t ≤ hdom t := by
  unfold flim hdom
  have h1 : Real.pi ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have h2 : Real.exp (-t⁻¹) ≤ Real.exp (-(1 / 2) * t⁻¹) := by
    apply Real.exp_le_exp.mpr; have := inv_pos.mpr ht; linarith
  calc Real.pi ^ (-(3 / 2 : ℝ)) * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t⁻¹))
      ≤ 1 * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2) * t⁻¹)) := by gcongr
    _ = _ := one_mul _

/-- **Small times** (`t ≤ T = 6/√r`): `|F_x(t) − flim(t)| ≤ 96·T√T`. -/
theorem Fx_near {x : Z3} (hr : 1 ≤ eucl x) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 6 / √(eucl x)) :
    |Fx x t - flim t| ≤ 96 * (6 / √(eucl x)) * √(6 / √(eucl x)) := by
  have hr0 : 0 < eucl x := by linarith
  have h1 := Fx_le hr0 ht0
  have h2 := flim_le_hdom ht0
  have h3 := hdom_le ht0
  have hF := Fx_nonneg x t
  have hf : 0 ≤ flim t := by unfold flim; positivity
  have h4 : 48 * t * √t ≤ 48 * (6 / √(eucl x)) * √(6 / √(eucl x)) := by
    gcongr
  rw [abs_le]; constructor <;> linarith

/-- **The rate.** For every `x ∈ ℤ³` with `|x| ≥ 1`:
`| |x|·Gz x − 1/π | ≤ (3456·√6 + 16/π)/|x|`. -/
theorem lazy_rate {x : Z3} (hr : 1 ≤ eucl x) :
    |eucl x * Gz x - 1 / Real.pi| ≤ (3456 * √6 + 16 / Real.pi) / eucl x := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  have hw1 : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  set T := 6 / √r with hT
  have hT0 : 0 < T := by positivity
  have hT6 : T ≤ 6 := by rw [hT, div_le_iff₀ (by positivity)]; nlinarith
  set K := 96 * T * √T with hK
  set E : ℝ → ℝ := fun t => (Ioc 0 T).indicator (fun _ => K) t + wgt t / r with hE
  have hInd : Integrable ((Ioc 0 T).indicator (fun _ : ℝ => K)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_const.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self)
  have hEint : IntegrableOn E (Ioi 0) := hInd.integrableOn.add (wgt_integrable.div_const r)
  have hFint : IntegrableOn (Fx x) (Ioi 0) :=
    Integrable.mono' hdom_integrable (Fx_measurable x).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
        rw [Real.norm_of_nonneg (Fx_nonneg x t)]; exact Fx_le hr0 ht))
  have key : r * Gz x - 1 / Real.pi = ∫ t in Ioi (0 : ℝ), (Fx x t - flim t) := by
    rw [integral_sub hFint flim_integrable, integral_Fx hr0, integral_flim]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖Fx x t - flim t‖ ≤ E t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs]
    have hw0 : 0 ≤ wgt t / r := by unfold wgt flim; positivity
    by_cases htT : t ≤ T
    · have hm : t ∈ Ioc 0 T := ⟨ht0, htT⟩
      simp only [hE, indicator_of_mem hm]
      have := Fx_near hr ht0 htT
      linarith
    · have hm : t ∉ Ioc 0 T := fun h => htT h.2
      simp only [hE, indicator_of_notMem hm, zero_add]
      exact Fx_close hr (le_of_not_ge htT)
  have hb := norm_integral_le_of_norm_le hEint (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  have hEval : ∫ t in Ioi (0 : ℝ), E t = K * T + 16 / Real.pi / r := by
    simp only [hE]
    rw [integral_add hInd.integrableOn (wgt_integrable.div_const r), integral_div, integral_wgt,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [key, ← Real.norm_eq_abs]
  refine hb.trans ?_
  rw [hEval]
  have hKT : K * T ≤ 3456 * √6 / r := by
    have hT2 : T ^ 2 = 36 / r := by
      rw [hT, div_pow, Real.sq_sqrt hr0.le]; norm_num
    have hsT : √T ≤ √6 := Real.sqrt_le_sqrt hT6
    calc K * T = 96 * T ^ 2 * √T := by rw [hK]; ring
      _ ≤ 96 * (36 / r) * √6 := by rw [hT2]; gcongr
      _ = 3456 * √6 / r := by ring
  calc K * T + 16 / Real.pi / r ≤ 3456 * √6 / r + 16 / Real.pi / r := by linarith
    _ = (3456 * √6 + 16 / Real.pi) / r := by ring

end

end TopDown.Statics.Green.GreenRateEnd
