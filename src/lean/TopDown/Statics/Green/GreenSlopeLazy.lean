import TopDown.Statics.Green.GreenSecondOrder
import TopDown.Statics.Green.GreenRateEnd

/-!
# F′ for the lazy walk (theorems 2 and 3) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-029
**Shows:**
- Formalises top-down statements including p_pos, flim_pos, log_flim, sum_four_le, log_floor_err, budget.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenSlopeLazy

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSecondOrder
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### Small facts -/

lemma p_pos {n : ℕ} {k : ℤ} (hk : |k| ≤ n) : 0 < p n k := by
  rw [p_eq hk]
  exact mul_pos (c_pos n) (div_pos (b_pos (natAbs_le hk)) (b_pos (Nat.zero_le n)))

lemma flim_pos {t : ℝ} (ht : 0 < t) : 0 < flim t := by unfold flim; positivity

lemma log_flim {t : ℝ} (ht : 0 < t) :
    Real.log (flim t) = -(3 / 2) * Real.log Real.pi - (3 / 2) * Real.log t - t⁻¹ := by
  have hπ := Real.pi_pos
  unfold flim
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hπ, Real.log_rpow ht, Real.log_exp]
  ring

lemma sum_four_le (a b c : ℝ) : a ^ 4 + b ^ 4 + c ^ 4 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b), mul_nonneg (sq_nonneg a) (sq_nonneg c),
    mul_nonneg (sq_nonneg b) (sq_nonneg c)]

/-- The flooring error: `|log N − log X| ≤ 1/N` when `N ≤ X < N + 1`. -/
lemma log_floor_err {N X : ℝ} (hN : 0 < N) (hle : N ≤ X) (hgt : X < N + 1) :
    |Real.log N - Real.log X| ≤ 1 / N := by
  have hX : 0 < X := by linarith
  rw [abs_le]; constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hX hN)
    rw [Real.log_div hX.ne' hN.ne'] at h
    have : X / N - 1 ≤ 1 / N := by rw [div_sub_one hN.ne', div_le_div_iff_of_pos_right hN]; linarith
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hN hX)
    rw [Real.log_div hN.ne' hX.ne'] at h
    have : N / X - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hX]; exact hle
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith

/-- The exponent budget: `2/N + 1/(Nt) + r²/(2N²) + 4r⁴/N³ ≤ (4/t + 4/t² + 32/t³)/r²` once `N ≥ r²t/2`. -/
lemma budget {r t N : ℝ} (hr : 0 < r) (ht : 0 < t) (hN : 0 < N) (hN2 : r ^ 2 * t / 2 ≤ N) :
    2 / N + 1 / (N * t) + r ^ 2 / (2 * N ^ 2) + 4 * r ^ 4 / N ^ 3 ≤ (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / r ^ 2 := by
  have hX : 0 < r ^ 2 * t := by positivity
  have h1 : 2 / N ≤ 4 / t / r ^ 2 := by
    rw [div_div, div_le_div_iff₀ hN (by positivity)]; nlinarith
  have h2 : 1 / (N * t) ≤ 2 / t ^ 2 / r ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : r ^ 2 / (2 * N ^ 2) ≤ 2 / t ^ 2 / r ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (r ^ 2 * t) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hX.le (by linarith) 2
    nlinarith
  have h4 : 4 * r ^ 4 / N ^ 3 ≤ 32 / t ^ 3 / r ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (r ^ 2 * t) ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ hX.le (by linarith) 3
    nlinarith
  have e : (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / r ^ 2 = 4 / t / r ^ 2 + 2 / t ^ 2 / r ^ 2 + 2 / t ^ 2 / r ^ 2 +
      32 / t ^ 3 / r ^ 2 := by ring
  rw [e]; linarith

/-- `D ≤ 5/8 ≤ 1` once `w ≥ 1` and `w·t ≥ 8` (`w = √r`). -/
lemma D_le_one {w t : ℝ} (hw1 : 1 ≤ w) (hwt : 8 ≤ w * t) (ht : 0 < t) :
    (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / (w ^ 2) ^ 2 ≤ 1 := by
  have hw0 : 0 < w := by linarith
  set s := w * t with hs
  have hs0 : 0 < s := by linarith
  have e : (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / (w ^ 2) ^ 2 =
      4 / (s * w ^ 3) + 4 / (s ^ 2 * w ^ 2) + 32 / (s ^ 3 * w) := by
    rw [hs]; field_simp
  rw [e]
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
  have hs2 : 64 ≤ s ^ 2 := by nlinarith
  have hs3 : 512 ≤ s ^ 3 := by nlinarith
  have e1 : 4 / (s * w ^ 3) ≤ 4 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have e2 : 4 / (s ^ 2 * w ^ 2) ≤ 4 / 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have e3 : 32 / (s ^ 3 * w) ≤ 32 / 512 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  norm_num at e1 e2 e3 ⊢
  linarith

/-! ### Large times -/

/-- The error weight `wgt2 = flim·(8/t + 8/t² + 64/t³)`. -/
def wgt2 (t : ℝ) : ℝ := flim t * (8 / t + 8 / t ^ 2 + 64 / t ^ 3)

/-- **Large times** (`t ≥ 8/√r`): `|F_x(t) − flim(t)| ≤ wgt2(t)/r²`. -/
theorem Fx_close2 {x : Z3} (hr : 1 ≤ eucl x) {t : ℝ} (ht : 8 / √(eucl x) ≤ t) :
    |Fx x t - flim t| ≤ wgt2 t / eucl x ^ 2 := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  have hw1 : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  have hrw : r = √r ^ 2 := (Real.sq_sqrt hr0.le).symm
  set w := √r with hw
  have hw0 : 0 < w := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hwt : 8 ≤ w * t := by rw [div_le_iff₀ (by positivity)] at ht; linarith
  set N := ⌊r ^ 2 * t⌋₊ with hNdef
  have hNle : (N : ℝ) ≤ r ^ 2 * t := Nat.floor_le (by positivity)
  have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
  have hr2t : 8 * w ^ 3 ≤ r ^ 2 * t := by
    rw [hrw, show (w ^ 2) ^ 2 * t = w ^ 3 * (w * t) by ring]
    nlinarith [pow_pos hw0 3]
  have hw3 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw31 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
  have hN2 : r ^ 2 * t / 2 ≤ N := by linarith
  have hrw3 : r ≤ w ^ 3 := by rw [hrw]; exact hw3
  have hNr : 2 * r ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  -- each axis is in range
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
  -- the integrand on logs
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
  -- geometry: Σxᵢ² = r², Σxᵢ⁴ ≤ r⁴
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
  -- `0 ≤ r²/N − 1/t ≤ 1/(Nt)`
  have hm1 : t⁻¹ ≤ r ^ 2 / N := by rw [le_div_iff₀ hN0, inv_mul_le_iff₀ ht0]; linarith
  have hm2 : r ^ 2 / N - t⁻¹ ≤ 1 / (N * t) := by
    have e : r ^ 2 / N - t⁻¹ = (r ^ 2 * t - N) / (N * t) := by field_simp
    rw [e]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hsix : 1 / (6 * (N : ℝ)) = (1 / 6) * (1 / N) := by ring
  rw [hsix] at h0 h1 h2
  -- the log gap
  have hD : |A - B| ≤ 2 / N + 1 / (N * t) + r ^ 2 / (2 * N ^ 2) + 4 * r ^ 4 / N ^ 3 := by
    rw [abs_le] at h0 h1 h2 hL ⊢
    have hA' : A - B = 3 * Real.log r + Real.log (p N (x 0)) + Real.log (p N (x 1)) +
        Real.log (p N (x 2)) - (-(3 / 2) * Real.log Real.pi - (3 / 2) * Real.log t - t⁻¹) := by
      rw [hA, hBv]
    have hr2 : 0 ≤ r ^ 2 / (2 * N ^ 2) := by positivity
    have e2N : (2 : ℝ) / N = 2 * (1 / N) := by ring
    rw [e2N]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hL.1, hL.2]
  have hbud := budget hr0 ht0 hN0 hN2
  set D := (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / r ^ 2 with hDdef
  have hD1 : D ≤ 1 := by
    have hr4 : r ^ 2 = (w ^ 2) ^ 2 := by rw [hrw]
    rw [hDdef, hr4]; exact D_le_one hw1 hwt ht0
  have hAB : |A - B| ≤ D := hD.trans hbud
  have hexp := Real.abs_exp_sub_one_le (hAB.trans hD1)
  have hf0 := flim_pos ht0
  calc |Fx x t - flim t| = flim t * |Real.exp (A - B) - 1| := by
        rw [hFA, hfB, Real.exp_sub, ← abs_of_pos (Real.exp_pos B), ← abs_mul, abs_of_pos (Real.exp_pos B)]
        congr 1; field_simp
    _ ≤ flim t * (2 * D) := by
        gcongr; exact hexp.trans (by linarith)
    _ = wgt2 t / r ^ 2 := by rw [hDdef]; unfold wgt2; field_simp; ring

lemma wgt2_eq {t : ℝ} (ht : 0 < t) : wgt2 t = Real.pi ^ (-(3 / 2 : ℝ)) *
    (8 * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + 8 * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) +
      64 * (t ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹))) := by
  have h1 : t ^ (-(3 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
    rw [show -(3 / 2 + 1 : ℝ) = -(3 / 2) + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
  have h2 : t ^ (-(5 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ * t⁻¹ := by
    rw [show -(5 / 2 + 1 : ℝ) = -(3 / 2) + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_neg_one]
  have h3 : t ^ (-(7 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ * t⁻¹ * t⁻¹ := by
    rw [show -(7 / 2 + 1 : ℝ) = -(3 / 2) + (-1) + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_add ht, Real.rpow_neg_one]
  unfold wgt2 flim; rw [h1, h2, h3]; field_simp

lemma wgt2_integrable : IntegrableOn wgt2 (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.pi ^ (-(3 / 2 : ℝ)) *
      (8 * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + 8 * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) +
        64 * (t ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)))) (Ioi 0) :=
    ((((integrable_inv_pow (s := 3 / 2) (by norm_num)).const_mul 8).add
      ((integrable_inv_pow (s := 5 / 2) (by norm_num)).const_mul 8)).add
        ((integrable_inv_pow (s := 7 / 2) (by norm_num)).const_mul 64)).const_mul _
  exact h.congr_fun (fun t ht => (wgt2_eq ht).symm) measurableSet_Ioi

lemma Gamma_seven_halves : Real.Gamma (7 / 2) = 15 * √Real.pi / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Gamma_five_halves]; ring

theorem integral_wgt2 : ∫ t in Ioi (0 : ℝ), wgt2 t = 130 / Real.pi := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => wgt2_eq ht), integral_const_mul,
    integral_add (f := fun a : ℝ => 8 * (a ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-a⁻¹)) +
        8 * (a ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-a⁻¹)))
      (g := fun a : ℝ => 64 * (a ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-a⁻¹)))
      (((integrable_inv_pow (by norm_num)).const_mul 8).add
        ((integrable_inv_pow (by norm_num)).const_mul 8))
      ((integrable_inv_pow (by norm_num)).const_mul 64),
    integral_add ((integrable_inv_pow (by norm_num)).const_mul 8)
      ((integrable_inv_pow (by norm_num)).const_mul 8),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_inv_pow (by norm_num),
    integral_inv_pow (by norm_num), integral_inv_pow (by norm_num), Gamma_three_halves,
    Gamma_five_halves, Gamma_seven_halves]
  have hπ := Real.pi_pos
  have e : Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi = Real.pi⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hπ, ← Real.rpow_neg_one]; norm_num
  calc Real.pi ^ (-(3 / 2 : ℝ)) * (8 * (√Real.pi / 2) + 8 * (3 * √Real.pi / 4) + 64 * (15 * √Real.pi / 8))
      = 130 * (Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi) := by ring
    _ = 130 / Real.pi := by rw [e]; ring

/-! ### Small times -/

/-- `t^{−3/2}e^{−1/(2t)} ≤ 3840·t³√t` (from `e^y ≥ y⁵/120`). -/
lemma hdom_le5 {t : ℝ} (ht : 0 < t) : hdom t ≤ 3840 * t ^ 3 * √t := by
  unfold hdom
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  have h32 : t ^ (-(3 / 2 : ℝ)) = (t * √t)⁻¹ := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have he : Real.exp (-(1 / 2) * t⁻¹) ≤ 3840 * t ^ 5 := by
    have h := Real.pow_div_factorial_le_exp (x := 1 / 2 * t⁻¹) (by positivity) 5
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h
    simp [Nat.factorial]; field_simp; ring
  rw [h32]
  calc (t * √t)⁻¹ * Real.exp (-(1 / 2) * t⁻¹) ≤ (t * √t)⁻¹ * (3840 * t ^ 5) := by gcongr
    _ = 3840 * t ^ 3 * √t := by
        field_simp
        nlinarith [hss]

/-- **Small times** (`t ≤ T`): `|F_x(t) − flim(t)| ≤ 3840·T³√T`. -/
theorem Fx_near2 {x : Z3} (hr : 1 ≤ eucl x) {t T : ℝ} (ht0 : 0 < t) (ht : t ≤ T) :
    |Fx x t - flim t| ≤ 3840 * T ^ 3 * √T := by
  have hr0 : 0 < eucl x := by linarith
  have h1 := Fx_le hr0 ht0
  have h2 := flim_le_hdom ht0
  have h3 := hdom_le5 ht0
  have hF := Fx_nonneg x t
  have hf : 0 ≤ flim t := by unfold flim; positivity
  have hT : 0 ≤ T := by linarith
  have h4 : 3840 * t ^ 3 * √t ≤ 3840 * T ^ 3 * √T := by gcongr
  rw [abs_le]; constructor <;> linarith

/-! ### Theorems 2–3 -/

/-- The explicit constant `Clazy = 15728640·√8 + 130/π`. -/
def Clazy : ℝ := 15728640 * √8 + 130 / Real.pi

/-- **Theorem 2 (sum to integral, with the error).** For every `x ∈ ℤ³` with `|x| ≥ 1`:
`| |x|·Gz x − 1/π | ≤ Clazy/|x|²`. -/
theorem lazy_rate2 {x : Z3} (hr : 1 ≤ eucl x) :
    |eucl x * Gz x - 1 / Real.pi| ≤ Clazy / eucl x ^ 2 := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  have hw1 : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  set T := 8 / √r with hT
  have hT0 : 0 < T := by positivity
  have hT8 : T ≤ 8 := by rw [hT, div_le_iff₀ (by positivity)]; nlinarith
  set K := 3840 * T ^ 3 * √T with hK
  set E : ℝ → ℝ := fun t => (Ioc 0 T).indicator (fun _ => K) t + wgt2 t / r ^ 2 with hE
  have hInd : Integrable ((Ioc 0 T).indicator (fun _ : ℝ => K)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_const.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self)
  have hEint : IntegrableOn E (Ioi 0) := hInd.integrableOn.add (wgt2_integrable.div_const (r ^ 2))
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
    have hw0 : 0 ≤ wgt2 t / r ^ 2 := by unfold wgt2 flim; positivity
    by_cases htT : t ≤ T
    · have hm : t ∈ Ioc 0 T := ⟨ht0, htT⟩
      simp only [hE, indicator_of_mem hm]
      have := Fx_near2 hr ht0 htT
      linarith
    · have hm : t ∉ Ioc 0 T := fun h => htT h.2
      simp only [hE, indicator_of_notMem hm, zero_add]
      exact Fx_close2 hr (le_of_not_ge htT)
  have hb := norm_integral_le_of_norm_le hEint (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  have hEval : ∫ t in Ioi (0 : ℝ), E t = K * T + 130 / Real.pi / r ^ 2 := by
    simp only [hE]
    rw [integral_add hInd.integrableOn (wgt2_integrable.div_const (r ^ 2)), integral_div, integral_wgt2,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [key, ← Real.norm_eq_abs]
  refine hb.trans ?_
  rw [hEval]
  have hKT : K * T ≤ 15728640 * √8 / r ^ 2 := by
    have hT2 : T ^ 2 = 64 / r := by
      rw [hT, div_pow, Real.sq_sqrt hr0.le]; norm_num
    have hT4 : T ^ 4 = 4096 / r ^ 2 := by
      rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, hT2, div_pow]; norm_num
    have hsT : √T ≤ √8 := Real.sqrt_le_sqrt hT8
    calc K * T = 3840 * T ^ 4 * √T := by rw [hK]; ring
      _ ≤ 3840 * (4096 / r ^ 2) * √8 := by rw [hT4]; gcongr
      _ = 15728640 * √8 / r ^ 2 := by ring
  unfold Clazy
  calc K * T + 130 / Real.pi / r ^ 2 ≤ 15728640 * √8 / r ^ 2 + 130 / Real.pi / r ^ 2 := by linarith
    _ = (15728640 * √8 + 130 / Real.pi) / r ^ 2 := by ring

/-- **Theorem 3 (F′ for the lazy walk).** For every `x ∈ ℤ³` with `|x| ≥ 1`:
`|Gz x − (1/π)/|x|| ≤ Clazy/|x|³`. -/
theorem F_prime_lazy {x : Z3} (hr : 1 ≤ eucl x) :
    |Gz x - (1 / Real.pi) / eucl x| ≤ Clazy / eucl x ^ 3 := by
  have hr0 : 0 < eucl x := by linarith
  have h := lazy_rate2 hr
  have e : Gz x - (1 / Real.pi) / eucl x = (eucl x * Gz x - 1 / Real.pi) / eucl x := by
    field_simp
  rw [e, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  calc |eucl x * Gz x - 1 / Real.pi| ≤ Clazy / eucl x ^ 2 := h
    _ = Clazy / eucl x ^ 3 * eucl x := by field_simp

end

end TopDown.Statics.Green.GreenSlopeLazy
