import TopDown.Statics.Green.GreenSlopeLazy

/-!
# Shared pieces: the early window, the log gap, the assembly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including hdom_eq, hdom_mono, early_close, T_hdom, assemble, log_gap.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenAssembly

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSecondOrder
open TopDown.Statics.Green.GreenSlopeLazy
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### The early window -/

lemma hdom_eq {t : ℝ} (ht : 0 < t) : hdom t = (t * √t)⁻¹ * Real.exp (-(1 / 2) * t⁻¹) := by
  unfold hdom
  rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- `hdom` increases on `(0, 1/3]`. -/
lemma hdom_mono {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) (hT : T ≤ 1 / 3) : hdom t ≤ hdom T := by
  have hT0 : 0 < T := lt_of_lt_of_le ht htT
  rw [hdom_eq ht, hdom_eq hT0]
  have hst : 0 < t * √t := by positivity
  have hsT : 0 < T * √T := by positivity
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hst hsT]
  -- compare squares: `e^{−1/t}·T³ ≤ e^{−1/T}·t³`
  have hsq : ∀ a : ℝ, 0 < a → (a * √a) ^ 2 = a ^ 3 := fun a ha => by
    rw [mul_pow, Real.sq_sqrt ha.le]; ring
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow (Real.exp (-(1 / 2) * t⁻¹)) (T * √T) 2, mul_pow (Real.exp (-(1 / 2) * T⁻¹)) (t * √t) 2,
    hsq T hT0, hsq t ht, exp_sq, exp_sq]
  set u := T / t with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ht]; linarith
  have hTu : T = u * t := by rw [hu]; field_simp
  have hu3 : u ^ 3 ≤ Real.exp (3 * (u - 1)) := by
    rw [← exp_cube]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u - 1)]) 3
  have hgap : 3 * (u - 1) ≤ 2 * (-(1 / 2) * T⁻¹) - 2 * (-(1 / 2) * t⁻¹) := by
    have e : 2 * (-(1 / 2) * T⁻¹) - 2 * (-(1 / 2) * t⁻¹) = (u - 1) / T := by
      rw [hTu]; field_simp; ring
    rw [e, le_div_iff₀ hT0]; nlinarith
  have hexp : Real.exp (2 * (-(1 / 2) * t⁻¹)) * Real.exp (3 * (u - 1)) ≤ Real.exp (2 * (-(1 / 2) * T⁻¹)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have ht3 : 0 ≤ t ^ 3 := by positivity
  calc Real.exp (2 * (-(1 / 2) * t⁻¹)) * T ^ 3 = Real.exp (2 * (-(1 / 2) * t⁻¹)) * u ^ 3 * t ^ 3 := by
        rw [hTu]; ring
    _ ≤ Real.exp (2 * (-(1 / 2) * t⁻¹)) * Real.exp (3 * (u - 1)) * t ^ 3 := by gcongr
    _ ≤ Real.exp (2 * (-(1 / 2) * T⁻¹)) * t ^ 3 := by gcongr

/-- **Early window.** For `0 < t ≤ T ≤ 1/3`, `|F_x(t) − flim(t)| ≤ hdom(T)`. -/
theorem early_close {x : Z3} (hr : 1 ≤ eucl x) {t T : ℝ} (ht0 : 0 < t) (ht : t ≤ T) (hT : T ≤ 1 / 3) :
    |Fx x t - flim t| ≤ hdom T := by
  have hr0 : 0 < eucl x := by linarith
  have h1 := Fx_le hr0 ht0
  have h2 := flim_le_hdom ht0
  have h3 := hdom_mono ht0 ht hT
  have hF := Fx_nonneg x t
  have hf : 0 ≤ flim t := by unfold flim; positivity
  rw [abs_le]; constructor <;> linarith

/-- `T·hdom(T) = e^{−1/(2T)}/√T`. -/
lemma T_hdom {T : ℝ} (hT : 0 < T) : T * hdom T = Real.exp (-(1 / 2) * T⁻¹) / √T := by
  rw [hdom_eq hT]
  have hs : 0 < √T := Real.sqrt_pos.mpr hT
  field_simp

/-! ### The assembly -/

/-- `| |x|·Gz x − 1/π | ≤ T·hdom(T) + ∫ g`, once `g` bounds `|F_x − flim|` beyond `T`. -/
theorem assemble {x : Z3} (hr : 1 ≤ eucl x) {T : ℝ} (hT0 : 0 < T) (hT : T ≤ 1 / 3) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (hg0 : ∀ t, 0 < t → 0 ≤ g t)
    (hclose : ∀ t, T < t → |Fx x t - flim t| ≤ g t) :
    |eucl x * Gz x - 1 / Real.pi| ≤ T * hdom T + ∫ t in Ioi (0 : ℝ), g t := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  set K := hdom T with hK
  set E : ℝ → ℝ := fun t => (Ioc 0 T).indicator (fun _ => K) t + g t with hE
  have hInd : Integrable ((Ioc 0 T).indicator (fun _ : ℝ => K)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_const.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self)
  have hEint : IntegrableOn E (Ioi 0) := hInd.integrableOn.add hg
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
    by_cases htT : t ≤ T
    · have hm : t ∈ Ioc 0 T := ⟨ht0, htT⟩
      simp only [hE, indicator_of_mem hm]
      have h1 := early_close hr ht0 htT hT
      have h2 := hg0 t ht0
      linarith
    · have hm : t ∉ Ioc 0 T := fun h => htT h.2
      simp only [hE, indicator_of_notMem hm, zero_add]
      exact hclose t (lt_of_not_ge htT)
  have hb := norm_integral_le_of_norm_le hEint (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  have hEval : ∫ t in Ioi (0 : ℝ), E t = K * T + ∫ t in Ioi (0 : ℝ), g t := by
    simp only [hE]
    rw [integral_add hInd.integrableOn hg,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [key, ← Real.norm_eq_abs]
  refine hb.trans ?_
  rw [hEval]
  have : K * T = T * hdom T := by rw [hK]; ring
  linarith

/-! ### The log gap (run 967's theorem 1 on each axis, plus flooring) -/

/-- Once `2r ≤ N = ⌊r²t⌋`: `F_x(t) = flim(t)·e^Δ` with `|Δ| ≤ 2/N + 1/(Nt) + r²/(2N²) + 4r⁴/N³`. -/
theorem log_gap {x : Z3} (hr : 1 ≤ eucl x) {t : ℝ} (ht0 : 0 < t)
    (hNr : 2 * eucl x ≤ (⌊eucl x ^ 2 * t⌋₊ : ℝ)) :
    ∃ Δ, Fx x t = flim t * Real.exp Δ ∧
      |Δ| ≤ 2 / (⌊eucl x ^ 2 * t⌋₊ : ℝ) + 1 / ((⌊eucl x ^ 2 * t⌋₊ : ℝ) * t) +
        eucl x ^ 2 / (2 * (⌊eucl x ^ 2 * t⌋₊ : ℝ) ^ 2) + 4 * eucl x ^ 4 / (⌊eucl x ^ 2 * t⌋₊ : ℝ) ^ 3 := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  set N := ⌊r ^ 2 * t⌋₊ with hNdef
  have hNle : (N : ℝ) ≤ r ^ 2 * t := Nat.floor_le (by positivity)
  have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hax : ∀ i, 2 * |x i| ≤ (N : ℤ) := by
    intro i
    have h1 := abs_le_eucl x i
    rw [← hrdef] at h1
    have : ((2 * |x i| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hax1 : ∀ i, |x i| ≤ (N : ℤ) := fun i => by have := hax i; have := abs_nonneg (x i); omega
  have hp := fun i => p_pos (hax1 i)
  have h0 := p_second hNpos (hax 0)
  have h1 := p_second hNpos (hax 1)
  have h2 := p_second hNpos (hax 2)
  have hFx : Fx x t = r ^ 3 * (p N (x 0) * p N (x 1) * p N (x 2)) := rfl
  set A := 3 * Real.log r + Real.log (p N (x 0)) + Real.log (p N (x 1)) + Real.log (p N (x 2)) with hA
  have hFA : Fx x t = Real.exp A := by
    rw [hFx, hA, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hp 0), Real.exp_log (hp 1),
      Real.exp_log (hp 2), show 3 * Real.log r = Real.log (r ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    ring
  set B := Real.log (flim t) with hB
  have hfB : flim t = Real.exp B := (Real.exp_log (flim_pos ht0)).symm
  have hBv := log_flim ht0
  rw [← hB] at hBv
  have hS2 : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 = r ^ 2 := (eucl_sq x).symm
  have hS4 : (x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4 + (x 2 : ℝ) ^ 4 ≤ r ^ 4 := by
    have := sum_four_le (x 0 : ℝ) (x 1) (x 2); rw [hS2] at this; nlinarith
  have hq1 : (x 0 : ℝ) ^ 2 / N + (x 1 : ℝ) ^ 2 / N + (x 2 : ℝ) ^ 2 / N = r ^ 2 / N := by
    rw [← hS2]; ring
  have hq2 : (x 0 : ℝ) ^ 2 / (2 * N ^ 2) + (x 1 : ℝ) ^ 2 / (2 * N ^ 2) + (x 2 : ℝ) ^ 2 / (2 * N ^ 2) =
      r ^ 2 / (2 * N ^ 2) := by rw [← hS2]; ring
  have hq4 : 4 * (x 0 : ℝ) ^ 4 / N ^ 3 + 4 * (x 1 : ℝ) ^ 4 / N ^ 3 + 4 * (x 2 : ℝ) ^ 4 / N ^ 3 ≤
      4 * r ^ 4 / N ^ 3 := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hlogpn : Real.log (Real.pi * N) = Real.log Real.pi + Real.log N :=
    Real.log_mul Real.pi_pos.ne' hN0.ne'
  rw [hlogpn] at h0 h1 h2
  have hlogX : Real.log (r ^ 2 * t) = 2 * Real.log r + Real.log t := by
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_pow]; norm_num
  have hL := log_floor_err hN0 hNle hNgt
  rw [hlogX] at hL
  have hm1 : t⁻¹ ≤ r ^ 2 / N := by rw [le_div_iff₀ hN0, inv_mul_le_iff₀ ht0]; linarith
  have hm2 : r ^ 2 / N - t⁻¹ ≤ 1 / (N * t) := by
    have e : r ^ 2 / N - t⁻¹ = (r ^ 2 * t - N) / (N * t) := by field_simp
    rw [e]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hsix : 1 / (6 * (N : ℝ)) = (1 / 6) * (1 / N) := by ring
  rw [hsix] at h0 h1 h2
  refine ⟨A - B, ?_, ?_⟩
  · rw [hFA, hfB, ← Real.exp_add]; congr 1; ring
  rw [abs_le] at h0 h1 h2 hL ⊢
  have hA' : A - B = 3 * Real.log r + Real.log (p N (x 0)) + Real.log (p N (x 1)) +
      Real.log (p N (x 2)) - (-(3 / 2) * Real.log Real.pi - (3 / 2) * Real.log t - t⁻¹) := by
    rw [hA, hBv]
  have hr2 : 0 ≤ r ^ 2 / (2 * N ^ 2) := by positivity
  have e2N : (2 : ℝ) / N = 2 * (1 / N) := by ring
  rw [e2N]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hL.1, hL.2]

/-- `|e^Δ − 1| ≤ |Δ|·e^{|Δ|}`. -/
lemma abs_exp_sub_one_le_mul (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    have h := Real.add_one_le_exp (-u)
    have he := Real.exp_pos u
    have hm := mul_le_mul_of_nonneg_left h he.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    nlinarith
  · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.le
    rw [abs_of_neg hu, abs_of_nonpos (by linarith)]
    have h := Real.add_one_le_exp u
    have h2 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    nlinarith

/-! ### `s⁷e^{−as²}` decreases -/

/-- For `s ≥ s₀ > 0` with `2as₀² ≥ 7`: `s⁷e^{−as²} ≤ s₀⁷e^{−as₀²}`. -/
lemma poly_exp {s s0 a : ℝ} (hs0 : 0 < s0) (hs : s0 ≤ s) (ha : 0 < a) (hc : 7 ≤ 2 * a * s0 ^ 2) :
    s ^ 7 * Real.exp (-(a * s ^ 2)) ≤ s0 ^ 7 * Real.exp (-(a * s0 ^ 2)) := by
  set u := s / s0 with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hs0]; linarith
  have hsu : s = s0 * u := by rw [hu]; field_simp
  have hu7 : u ^ 7 ≤ Real.exp (7 * (u - 1)) := by
    have h := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u - 1)] :
      u ≤ Real.exp (u - 1)) 7
    rwa [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (u - 1) = 7 * (u - 1) by norm_num] at h
  have hgap : 7 * (u - 1) ≤ a * s ^ 2 - a * s0 ^ 2 := by
    rw [hsu]
    have : a * (s0 * u) ^ 2 - a * s0 ^ 2 = a * s0 ^ 2 * (u - 1) * (u + 1) := by ring
    rw [this]
    have h2 : 7 * (u - 1) ≤ 2 * a * s0 ^ 2 * (u - 1) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ a * s0 ^ 2) (by linarith : (0:ℝ) ≤ u - 1))
      (by linarith : (0:ℝ) ≤ u - 1)]
  rw [hsu, mul_pow]
  calc s0 ^ 7 * u ^ 7 * Real.exp (-(a * (s0 * u) ^ 2))
      ≤ s0 ^ 7 * Real.exp (7 * (u - 1)) * Real.exp (-(a * (s0 * u) ^ 2)) := by gcongr
    _ = s0 ^ 7 * Real.exp (7 * (u - 1) - a * (s0 * u) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ s0 ^ 7 * Real.exp (-(a * s0 ^ 2)) := by
        gcongr; rw [← hsu]; linarith

/-- `r^{1/3}` cubed is `r`. -/
lemma cbrt_cube {r : ℝ} (hr : 0 ≤ r) : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num

end

end TopDown.Statics.Green.GreenAssembly
