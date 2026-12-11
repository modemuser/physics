import TopDown.Statics.Green.GreenAssembly

/-!
# Run 968 step 1 — the early window, done properly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including exp18, small_s12, step1.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenEarlyWindow

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSecondOrder
open TopDown.Statics.Green.GreenSlopeLazy TopDown.Statics.Green.GreenAssembly
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-- `e^{18} > 2.7182818283¹⁸`. -/
lemma exp18 : (2.7182818283 : ℝ) ^ 18 < Real.exp 18 := by
  have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (18 : ℕ) ≠ 0)
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- The early window's price at `s ≥ 12`: `s⁷e^{−s²/8} ≤ 3/5`. -/
lemma small_s12 {s : ℝ} (hs : 12 ≤ s) : s ^ 7 * Real.exp (-(1 / 8 * s ^ 2)) ≤ 3 / 5 := by
  refine (poly_exp (s0 := 12) (by norm_num) hs (by norm_num) (by norm_num)).trans ?_
  have h := exp18
  rw [show (1 / 8 : ℝ) * 12 ^ 2 = 18 by norm_num, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have : (12 : ℝ) ^ 7 ≤ 3 / 5 * (2.7182818283 : ℝ) ^ 18 := by norm_num
  linarith

/-- **Step 1.** For `|x| ≥ 1728`: `| |x|·Gz x − 1/π | ≤ (130/π + 3/10)/|x|²`. -/
theorem step1 {x : Z3} (hr : 1728 ≤ eucl x) :
    |eucl x * Gz x - 1 / Real.pi| ≤ (130 / Real.pi + 3 / 10) / eucl x ^ 2 := by
  set r := eucl x with hrdef
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set s := r ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0.le _
  have hs3 : s ^ 3 = r := cbrt_cube hr0.le
  have hs12 : 12 ≤ s := by
    by_contra h; push Not at h
    have : s ^ 3 < 12 ^ 3 := pow_lt_pow_left₀ h hs0 (by norm_num)
    linarith
  have hsp : 0 < s := by linarith
  set T := 4 / s ^ 2 with hT
  have hT0 : 0 < T := by positivity
  have hT3 : T ≤ 1 / 3 := by
    rw [hT, div_le_iff₀ (by positivity)]; nlinarith
  have hr2 : r ^ 2 = s ^ 6 := by rw [← hs3]; ring
  -- large times
  have hclose : ∀ t, T < t → |Fx x t - flim t| ≤ wgt2 t / r ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_trans hT0 ht
    have hX : 4 * s ^ 4 < r ^ 2 * t := by
      rw [hr2]; rw [hT, div_lt_iff₀ (by positivity)] at ht; nlinarith [pow_pos hsp 4]
    set N := ⌊r ^ 2 * t⌋₊ with hNdef
    have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
    have hs4 : 2 * s ^ 3 + 1 ≤ 4 * s ^ 4 := by nlinarith [pow_pos hsp 3]
    have hNr : 2 * r ≤ (N : ℝ) := by rw [← hs3]; linarith
    have hN0 : (0 : ℝ) < N := by linarith
    have hN2 : r ^ 2 * t / 2 ≤ N := by linarith
    obtain ⟨Δ, hF, hΔ⟩ := log_gap hr1 ht0 hNr
    have hb := budget hr0 ht0 hN0 hN2
    set D := (4 / t + 4 / t ^ 2 + 32 / t ^ 3) / r ^ 2 with hD
    have hD1 : D ≤ 1 := by
      have e : D = 4 / (t * r ^ 2) + 4 / (t ^ 2 * r ^ 2) + 32 / (t ^ 3 * r ^ 2) := by rw [hD]; ring
      have htl : 4 / s ^ 2 ≤ t := ht.le
      have h1 : 4 / (t * r ^ 2) ≤ 4 / (4 / s ^ 2 * s ^ 6) := by rw [hr2]; gcongr
      have h2 : 4 / (t ^ 2 * r ^ 2) ≤ 4 / ((4 / s ^ 2) ^ 2 * s ^ 6) := by rw [hr2]; gcongr
      have h3 : 32 / (t ^ 3 * r ^ 2) ≤ 32 / ((4 / s ^ 2) ^ 3 * s ^ 6) := by rw [hr2]; gcongr
      have e1 : 4 / (4 / s ^ 2 * s ^ 6) = 1 / s ^ 4 := by field_simp
      have e2 : 4 / ((4 / s ^ 2) ^ 2 * s ^ 6) = 1 / (4 * s ^ 2) := by field_simp
      have e3 : 32 / ((4 / s ^ 2) ^ 3 * s ^ 6) = 1 / 2 := by field_simp; norm_num
      have f1 : 1 / s ^ 4 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_le_pow_left₀ (by norm_num) hs12 4]
      have f2 : 1 / (4 * s ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hΔ1 : |Δ| ≤ 1 := hΔ.trans (hb.trans hD1)
    have hf0 := flim_pos ht0
    calc |Fx x t - flim t| = flim t * |Real.exp Δ - 1| := by
          rw [hF, show flim t * Real.exp Δ - flim t = flim t * (Real.exp Δ - 1) by ring, abs_mul,
            abs_of_pos hf0]
      _ ≤ flim t * (2 * D) := by
          gcongr; exact (Real.abs_exp_sub_one_le hΔ1).trans (by linarith [hΔ.trans hb])
      _ = wgt2 t / r ^ 2 := by rw [hD]; unfold wgt2; field_simp; ring
  have hg : IntegrableOn (fun t => wgt2 t / r ^ 2) (Ioi 0) := wgt2_integrable.div_const _
  have hg0 : ∀ t, 0 < t → 0 ≤ wgt2 t / r ^ 2 := fun t ht => by unfold wgt2 flim; positivity
  have h := assemble hr1 hT0 hT3 hg hg0 hclose
  rw [integral_div, integral_wgt2] at h
  -- the early window's price
  have hsmall : T * hdom T ≤ 3 / 10 / r ^ 2 := by
    rw [T_hdom hT0]
    have hsq : √T = 2 / s := by
      rw [hT, show (4 : ℝ) / s ^ 2 = (2 / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hex : -(1 / 2) * T⁻¹ = -(1 / 8 * s ^ 2) := by rw [hT]; field_simp; ring
    rw [hsq, hex, hr2, div_le_div_iff₀ (by positivity) (by positivity)]
    have := small_s12 hs12
    rw [show (3 : ℝ) / 10 * (2 / s) = 3 / 5 / s by ring, le_div_iff₀ hsp]
    calc Real.exp (-(1 / 8 * s ^ 2)) * s ^ 6 * s = s ^ 7 * Real.exp (-(1 / 8 * s ^ 2)) := by ring
      _ ≤ 3 / 5 := this
  calc |r * Gz x - 1 / Real.pi| ≤ T * hdom T + 130 / Real.pi / r ^ 2 := h
    _ ≤ 3 / 10 / r ^ 2 + 130 / Real.pi / r ^ 2 := by linarith
    _ = (130 / Real.pi + 3 / 10) / r ^ 2 := by ring

end

end TopDown.Statics.Green.GreenEarlyWindow
