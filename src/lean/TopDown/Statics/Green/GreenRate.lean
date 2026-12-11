import TopDown.Statics.Green.GreenTail

/-!
# An explicit rate for F_lazy (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including integral_inv_pow, integrable_inv_pow, Gamma_three_halves, Gamma_five_halves, flim_integrable, wgt_eq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenRate

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### Gamma-type integrals -/

/-- `∫₀^∞ t^{−(s+1)} e^{−1/t} dt = Γ(s)` (substitute `y = 1/t`). -/
theorem integral_inv_pow {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(s + 1)) * Real.exp (-t⁻¹) = Real.Gamma s := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-y) * y ^ (s - 1)) (p := -1) (by norm_num)
  rw [← Real.Gamma_eq_integral hs] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx : (0 : ℝ) < x := hx
  simp only [smul_eq_mul, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  have e1 : x ^ ((-1 : ℝ) - 1) * (x⁻¹) ^ (s - 1) = x ^ (-(s + 1)) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; ring
  rw [← e1]; ring

theorem integrable_inv_pow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (-(s + 1)) * Real.exp (-t⁻¹)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent hs
  rw [← integrableOn_Ioi_comp_rpow_iff' _ (by norm_num : (-1 : ℝ) ≠ 0)] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : (0 : ℝ) < x := hx
  simp only [smul_eq_mul, Real.rpow_neg_one]
  have e1 : x ^ ((-1 : ℝ) - 1) * (x⁻¹) ^ (s - 1) = x ^ (-(s + 1)) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; ring
  rw [← e1]; ring

lemma Gamma_three_halves : Real.Gamma (3 / 2) = √Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

lemma Gamma_five_halves : Real.Gamma (5 / 2) = 3 * √Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Gamma_three_halves]; ring

lemma flim_integrable : IntegrableOn flim (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.pi ^ (-(3 / 2 : ℝ)) * (t ^ (-(1 / 2 + 1 : ℝ)) *
      Real.exp (-t⁻¹))) (Ioi 0) :=
    (integrable_inv_pow (s := 1 / 2) (by norm_num)).const_mul (Real.pi ^ (-(3 / 2 : ℝ)))
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  unfold flim; norm_num

/-- The error weight `flim(t)·(8/t + 16/t²)`. -/
def wgt (t : ℝ) : ℝ := flim t * (8 / t + 16 / t ^ 2)

lemma wgt_eq {t : ℝ} (ht : 0 < t) : wgt t = Real.pi ^ (-(3 / 2 : ℝ)) *
    (8 * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + 16 * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹))) := by
  have h1 : t ^ (-(3 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
    rw [show -(3 / 2 + 1 : ℝ) = -(3 / 2) + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
  have h2 : t ^ (-(5 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ * t⁻¹ := by
    rw [show -(5 / 2 + 1 : ℝ) = -(3 / 2) + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_neg_one]
  unfold wgt flim; rw [h1, h2]; field_simp

lemma wgt_integrable : IntegrableOn wgt (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.pi ^ (-(3 / 2 : ℝ)) *
      (8 * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + 16 * (t ^ (-(5 / 2 + 1 : ℝ)) *
        Real.exp (-t⁻¹)))) (Ioi 0) :=
    (((integrable_inv_pow (s := 3 / 2) (by norm_num)).const_mul 8).add
      ((integrable_inv_pow (s := 5 / 2) (by norm_num)).const_mul 16)).const_mul _
  exact h.congr_fun (fun t ht => (wgt_eq ht).symm) measurableSet_Ioi

theorem integral_wgt : ∫ t in Ioi (0 : ℝ), wgt t = 16 / Real.pi := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => wgt_eq ht), integral_const_mul,
    integral_add ((integrable_inv_pow (by norm_num)).const_mul 8)
      ((integrable_inv_pow (by norm_num)).const_mul 16),
    integral_const_mul, integral_const_mul, integral_inv_pow (by norm_num),
    integral_inv_pow (by norm_num), Gamma_three_halves, Gamma_five_halves]
  have hπ := Real.pi_pos
  have e : Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi = Real.pi⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hπ, ← Real.rpow_neg_one]; norm_num
  calc Real.pi ^ (-(3 / 2 : ℝ)) * (8 * (√Real.pi / 2) + 16 * (3 * √Real.pi / 4))
      = 16 * (Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi) := by ring
    _ = 16 / Real.pi := by rw [e]; ring

/-! ### The sandwich for large times -/

lemma exp_sq (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
  rw [← Real.exp_nat_mul]; norm_num

lemma exp_cube (a : ℝ) : Real.exp a ^ 3 = Real.exp (3 * a) := by
  rw [← Real.exp_nat_mul]; norm_num

lemma rc_upper {r t N cN B : ℝ} (hN : 0 < N) (ht : 0 < t) (hB0 : 0 ≤ B)
    (hB2 : B ^ 2 = t⁻¹ / Real.pi) (hr0 : 0 ≤ r) (hc0 : 0 ≤ cN) (hNgt : r ^ 2 * t < N + 1)
    (hcu : cN * √(Real.pi * N) ≤ Real.exp (1 / (24 * N))) :
    (r * cN) ^ 3 ≤ B ^ 3 * Real.exp (13 / (8 * N)) := by
  have hπ := Real.pi_pos
  have hsq : (cN * √(Real.pi * N)) ^ 2 = cN ^ 2 * (Real.pi * N) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcu2 : cN ^ 2 * (Real.pi * N) ≤ Real.exp (2 * (1 / (24 * N))) := by
    rw [← hsq, ← exp_sq]; exact pow_le_pow_left₀ (by positivity) hcu 2
  have hr2N : r ^ 2 / N ≤ t⁻¹ * (1 + 1 / N) := by
    rw [div_le_iff₀ hN, show t⁻¹ * (1 + 1 / N) * N = (N + 1) / t by field_simp, le_div_iff₀ ht]
    linarith
  have hA2 : (r * cN) ^ 2 = r ^ 2 / N / Real.pi * (cN ^ 2 * (Real.pi * N)) := by field_simp
  have h1N : 1 + 1 / N ≤ Real.exp (1 / N) := by linarith [Real.add_one_le_exp (1 / N)]
  have hAu : r * cN ≤ B * Real.exp (13 / (24 * N)) := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg hr0 hc0) (by positivity) two_ne_zero]
    calc (r * cN) ^ 2 = r ^ 2 / N / Real.pi * (cN ^ 2 * (Real.pi * N)) := hA2
      _ ≤ t⁻¹ * (1 + 1 / N) / Real.pi * Real.exp (2 * (1 / (24 * N))) :=
          mul_le_mul (div_le_div_of_nonneg_right hr2N hπ.le) hcu2 (by positivity) (by positivity)
      _ ≤ t⁻¹ * Real.exp (1 / N) / Real.pi * Real.exp (2 * (1 / (24 * N))) := by gcongr
      _ = B ^ 2 * Real.exp (1 / N + 2 * (1 / (24 * N))) := by rw [hB2, Real.exp_add]; ring
      _ = (B * Real.exp (13 / (24 * N))) ^ 2 := by
          rw [mul_pow, exp_sq]; congr 2; field_simp; ring
  calc (r * cN) ^ 3 ≤ (B * Real.exp (13 / (24 * N))) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg hr0 hc0) hAu 3
    _ = B ^ 3 * Real.exp (13 / (8 * N)) := by
        rw [mul_pow, exp_cube]; congr 2; field_simp; ring

lemma rc_lower {r t N cN B : ℝ} (hN : 0 < N) (ht : 0 < t) (hB0 : 0 ≤ B)
    (hB2 : B ^ 2 = t⁻¹ / Real.pi) (hr0 : 0 ≤ r) (hc0 : 0 ≤ cN) (hNle : N ≤ r ^ 2 * t)
    (hcl : Real.exp (-(1 / (6 * N))) ≤ cN * √(Real.pi * N)) :
    B ^ 3 * Real.exp (-(1 / (2 * N))) ≤ (r * cN) ^ 3 := by
  have hπ := Real.pi_pos
  have hsq : (cN * √(Real.pi * N)) ^ 2 = cN ^ 2 * (Real.pi * N) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcl2 : Real.exp (2 * -(1 / (6 * N))) ≤ cN ^ 2 * (Real.pi * N) := by
    rw [← hsq, ← exp_sq]; exact pow_le_pow_left₀ (by positivity) hcl 2
  have hr2N : t⁻¹ ≤ r ^ 2 / N := by
    rw [le_div_iff₀ hN, inv_mul_le_iff₀ ht]; linarith
  have hA2 : (r * cN) ^ 2 = r ^ 2 / N / Real.pi * (cN ^ 2 * (Real.pi * N)) := by field_simp
  have hAl : B * Real.exp (-(1 / (6 * N))) ≤ r * cN := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hr0 hc0) two_ne_zero]
    calc (B * Real.exp (-(1 / (6 * N)))) ^ 2 = t⁻¹ / Real.pi * Real.exp (2 * -(1 / (6 * N))) := by
          rw [mul_pow, hB2, exp_sq]
      _ ≤ r ^ 2 / N / Real.pi * (cN ^ 2 * (Real.pi * N)) :=
          mul_le_mul (div_le_div_of_nonneg_right hr2N hπ.le) hcl2 (by positivity) (by positivity)
      _ = (r * cN) ^ 2 := hA2.symm
  calc B ^ 3 * Real.exp (-(1 / (2 * N))) = (B * Real.exp (-(1 / (6 * N)))) ^ 3 := by
        rw [mul_pow, exp_cube]; congr 2; field_simp; ring
    _ ≤ (r * cN) ^ 3 := pow_le_pow_left₀ (by positivity) hAl 3

lemma expo_upper {r t N : ℝ} (hN : 0 < N) (ht : 0 < t) (hr0 : 0 ≤ r) (hNle : N ≤ r ^ 2 * t) :
    -(r ^ 2 / (N + r)) ≤ -t⁻¹ + r ^ 3 / N ^ 2 := by
  have hr2N : t⁻¹ ≤ r ^ 2 / N := by
    rw [le_div_iff₀ hN, inv_mul_le_iff₀ ht]; linarith
  have e : r ^ 2 / N - r ^ 2 / (N + r) = r ^ 3 / (N * (N + r)) := by field_simp; ring
  have hNN : N ^ 2 ≤ N * (N + r) := by nlinarith
  have h : r ^ 3 / (N * (N + r)) ≤ r ^ 3 / N ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hNN
  linarith

lemma expo_lower {r t N : ℝ} (hN : 0 < N) (ht : 0 < t) (hr0 : 0 ≤ r) (hNgt : r ^ 2 * t < N + 1)
    (hNr : 2 * r ≤ N) :
    -t⁻¹ - 2 * r ^ 3 / N ^ 2 ≤ -(r ^ 2 / (N + 1 - r)) := by
  have hd : 0 < N + 1 - r := by linarith
  have h1 : r ^ 2 / (N + 1) ≤ t⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]; linarith
  have e : r ^ 2 / (N + 1 - r) - r ^ 2 / (N + 1) = r ^ 3 / ((N + 1) * (N + 1 - r)) := by
    field_simp; ring
  have hk1 : N * (N / 2) ≤ N * (N + 1 - r) := mul_le_mul_of_nonneg_left (by linarith) hN.le
  have hk2 : N * (N + 1 - r) ≤ (N + 1) * (N + 1 - r) := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have hk : N ^ 2 ≤ 2 * ((N + 1) * (N + 1 - r)) := by nlinarith
  have h : r ^ 3 / ((N + 1) * (N + 1 - r)) ≤ 2 * r ^ 3 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc r ^ 3 * N ^ 2 ≤ r ^ 3 * (2 * ((N + 1) * (N + 1 - r))) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 2 * r ^ 3 * ((N + 1) * (N + 1 - r)) := by ring
  linarith

/-- The sandwich: `(r·c)³e^{−r²/(N+r)} ≤ flim(t)·e^u` and `flim(t)·e^{−u} ≤ (r·c)³e^{−r²/(N+1−r)}`,
`u = 2/N + 2r³/N²`, once `2r ≤ N ≤ r²t < N + 1` and the central term obeys Robbins' bounds. -/
lemma sandwich {r t N cN : ℝ} (hr : 1 ≤ r) (ht : 0 < t) (hNle : N ≤ r ^ 2 * t)
    (hNgt : r ^ 2 * t < N + 1) (hNr : 2 * r ≤ N) (hc0 : 0 ≤ cN)
    (hcl : Real.exp (-(1 / (6 * N))) ≤ cN * √(Real.pi * N))
    (hcu : cN * √(Real.pi * N) ≤ Real.exp (1 / (24 * N))) :
    (r * cN) ^ 3 * Real.exp (-(r ^ 2 / (N + r))) ≤ flim t * Real.exp (2 / N + 2 * r ^ 3 / N ^ 2) ∧
    flim t * Real.exp (-(2 / N + 2 * r ^ 3 / N ^ 2)) ≤
      (r * cN) ^ 3 * Real.exp (-(r ^ 2 / (N + 1 - r))) := by
  have hN : 0 < N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hπ := Real.pi_pos
  have hB0 : 0 ≤ √(t⁻¹ / Real.pi) := Real.sqrt_nonneg _
  have hB2 : √(t⁻¹ / Real.pi) ^ 2 = t⁻¹ / Real.pi := Real.sq_sqrt (by positivity)
  have hflim : flim t = √(t⁻¹ / Real.pi) ^ 3 * Real.exp (-t⁻¹) := flim_eq ht
  have hA3u := rc_upper hN ht hB0 hB2 hr0 hc0 hNgt hcu
  have hA3l := rc_lower hN ht hB0 hB2 hr0 hc0 hNle hcl
  have heu := expo_upper hN ht hr0 hNle
  have hel := expo_lower hN ht hr0 hNgt hNr
  have hu1 : 13 / (8 * N) ≤ 2 / N := by rw [div_le_div_iff₀ (by positivity) hN]; nlinarith
  have hu2 : 1 / (2 * N) ≤ 2 / N := by rw [div_le_div_iff₀ (by positivity) hN]; nlinarith
  have hr3 : 0 ≤ r ^ 3 / N ^ 2 := by positivity
  have hf0 : 0 ≤ flim t := by rw [hflim]; positivity
  have h2r : 2 * r ^ 3 / N ^ 2 = 2 * (r ^ 3 / N ^ 2) := by ring
  constructor
  · calc (r * cN) ^ 3 * Real.exp (-(r ^ 2 / (N + r)))
        ≤ (√(t⁻¹ / Real.pi) ^ 3 * Real.exp (13 / (8 * N))) * Real.exp (-t⁻¹ + r ^ 3 / N ^ 2) :=
          mul_le_mul hA3u (Real.exp_le_exp.mpr heu) (by positivity) (by positivity)
      _ = flim t * Real.exp (13 / (8 * N) + r ^ 3 / N ^ 2) := by
          rw [hflim, Real.exp_add, Real.exp_add]; ring
      _ ≤ flim t * Real.exp (2 / N + 2 * r ^ 3 / N ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hf0
  · calc flim t * Real.exp (-(2 / N + 2 * r ^ 3 / N ^ 2))
        ≤ flim t * Real.exp (-(1 / (2 * N)) + (-t⁻¹ - 2 * r ^ 3 / N ^ 2) + t⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hf0
      _ = (√(t⁻¹ / Real.pi) ^ 3 * Real.exp (-(1 / (2 * N)))) * Real.exp (-t⁻¹ - 2 * r ^ 3 / N ^ 2) := by
          rw [hflim, Real.exp_add, Real.exp_add, Real.exp_neg t⁻¹]
          field_simp
      _ ≤ (r * cN) ^ 3 * Real.exp (-(r ^ 2 / (N + 1 - r))) :=
          mul_le_mul hA3l (Real.exp_le_exp.mpr hel) (by positivity) (by positivity)

end

end TopDown.Statics.Green.GreenRate
