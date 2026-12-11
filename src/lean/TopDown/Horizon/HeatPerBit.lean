import Mathlib
import TopDown.Horizon.GateHeat

/-!
# The heat of a boolean map as a function of the share of bits: one maximum, at two thirds (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-325
**Shows:**
- `out_on`: with independent inputs each on with `p`, the boolean map's output is on with `(1 − p)²`, read off `step B` over the four input pairs.
- `heat_half`: `h (1/2) = (3/4) · log₂ 3` (the fair case of COS-021, 1.1887 bits).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Horizon.HeatPerBit


open TopDown.Floor.RegionBehindHorizon TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness
open Real TopDown.Horizon.OnesAndZeros TopDown.Horizon.GateHeat

/-! ## 1. The output share of a NOR with independent inputs -/

/-- Weight of a bit `b` when a bit (a one) has share `p`. -/
def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The share of firings whose NOR output is on. -/
def outOn (p : ℝ) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, wt p x * wt p y * (if norB x y then 1 else 0)

theorem out_on (p : ℝ) : outOn p = (1 - p) ^ 2 := by
  simp [outOn, wt, norB]
  ring

/-! ## 2. The heat -/

/-- Entropy in less entropy out, in nats. -/
def heatNats (p : ℝ) : ℝ := 2 * binEntropy p - binEntropy ((1 - p) ^ 2)

/-- Heat of a firing in bits. -/
def heat (p : ℝ) : ℝ := heatNats p / Real.log 2

theorem log_pos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem heat_zero : heat 0 = 0 := by simp [heat, heatNats]

theorem heat_one : heat 1 = 0 := by simp [heat, heatNats]

/-- `H(2/3) = ln 3 − (2/3) ln 2`. -/
theorem binEntropy_two_thirds : binEntropy (2 / 3) = Real.log 3 - 2 / 3 * Real.log 2 := by
  have h1 : (1 : ℝ) - 2 / 3 = 3⁻¹ := by norm_num
  have h2 : ((2 : ℝ) / 3)⁻¹ = 3 / 2 := by norm_num
  have h3 : ((3 : ℝ))⁻¹⁻¹ = 3 := by norm_num
  rw [binEntropy, h1, h2, inv_inv, Real.log_div (by norm_num) (by norm_num)]
  ring

/-- `H(1/9) = 2 ln 3 − (8/3) ln 2`. -/
theorem binEntropy_one_ninth : binEntropy (1 / 9) = 2 * Real.log 3 - 8 / 3 * Real.log 2 := by
  have h1 : (1 : ℝ) - 1 / 9 = 8 / 9 := by norm_num
  have h2 : ((1 : ℝ) / 9)⁻¹ = 9 := by norm_num
  have h3 : ((8 : ℝ) / 9)⁻¹ = 9 / 8 := by norm_num
  have l9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [binEntropy, h1, h2, h3, Real.log_div (by norm_num) (by norm_num), l9, l8]
  ring

/-- The output at `p = 2/3` is on with `1/9` and off with `8/9`. -/
theorem out_two_thirds : outOn (2 / 3) = 1 / 9 ∧ 1 - outOn (2 / 3) = 8 / 9 := by
  rw [out_on]; constructor <;> norm_num

theorem heatNats_two_thirds : heatNats (2 / 3) = 4 / 3 * Real.log 2 := by
  have : ((1 : ℝ) - 2 / 3) ^ 2 = 1 / 9 := by norm_num
  rw [heatNats, this, binEntropy_two_thirds, binEntropy_one_ninth]
  ring

/-- At a third ticks and two thirds bits, a NOR throws away exactly `4/3` bits a firing. -/
theorem heat_two_thirds : heat (2 / 3) = 4 / 3 := by
  rw [heat, heatNats_two_thirds]
  field_simp

/-- The fair case: `3/4 · log₂ 3` bits (COS-021). -/
theorem heat_half : heat (1 / 2) = 3 / 4 * (Real.log 3 / Real.log 2) := by
  have h1 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  have h2 : ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num
  have h3 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hb : binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    rw [binEntropy, h3, show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num,
      show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num), l4]
    ring
  have hc : binEntropy (1 / 2) = Real.log 2 := by
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num]; exact binEntropy_two_inv
  have := log_pos2
  rw [heat, heatNats, h2, hb, hc]
  field_simp
  ring

/-! ## 3. The derivative -/

/-- Closed form of half the derivative (in nats). -/
def g (p : ℝ) : ℝ := (2 * p - 1) * Real.log (1 - p) - p * Real.log p + (1 - p) * Real.log (2 - p)

theorem hasDerivAt_heatNats {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt heatNats (2 * g p) p := by
  have hp0 : p ≠ 0 := h0.ne'
  have hp1 : p ≠ 1 := h1.ne
  have hq0 : (1 - p) ^ 2 ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have hq1 : (1 - p) ^ 2 ≠ 1 := by
    intro h
    nlinarith
  have hA := hasDerivAt_binEntropy hp0 hp1
  have hB := hasDerivAt_binEntropy hq0 hq1
  have hin : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - p) * (-1)) p := by
    have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    have := hd.mul hd
    convert this using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · ring
  have hC := hB.comp p hin
  have hD := (hA.const_mul 2).sub hC
  have hlog : (1 - (1 - p) ^ 2) = p * (2 - p) := by ring
  have hpos1 : 0 < 1 - p := by linarith
  have hpos2 : 0 < 2 - p := by linarith
  refine HasDerivAt.congr_deriv (f := heatNats) hD ?_
  rw [hlog, g]
  rw [Real.log_mul h0.ne' hpos2.ne', Real.log_pow]
  simp only [Nat.cast_ofNat]
  ring

theorem hasDerivAt_heat {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt heat (2 * g p / Real.log 2) p :=
  (hasDerivAt_heatNats h0 h1).div_const _

theorem g_two_thirds : g (2 / 3) = 0 := by
  have h1 : (1 : ℝ) - 2 / 3 = 3⁻¹ := by norm_num
  have h2 : (2 : ℝ) - 2 / 3 = 4 / 3 := by norm_num
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [g, h1, h2, Real.log_inv, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), l4]
  ring

/-- The slope of the heat at two thirds is zero. -/
theorem heat_deriv_two_thirds : deriv heat (2 / 3) = 0 := by
  rw [(hasDerivAt_heat (by norm_num) (by norm_num)).deriv, g_two_thirds]; simp

theorem g_half : g (1 / 2) = 1 / 2 * Real.log 3 := by
  have h1 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  have h2 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [g, h1, h2, Real.log_inv, Real.log_div (x := 1) (y := 2) (by norm_num) (by norm_num),
    Real.log_div (x := 3) (y := 2) (by norm_num) (by norm_num), Real.log_one]
  ring

theorem g_half_pos : 0 < g (1 / 2) := by
  rw [g_half]; have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity

/-! ## 4. Signs of `g`: strict concavity on `(0, 1)` -/

/-- `g'`. -/
def g' (p : ℝ) : ℝ :=
  2 * Real.log (1 - p) - Real.log p - Real.log (2 - p) - 1 - (2 * p - 1) / (1 - p)
    - (1 - p) / (2 - p)

theorem hasDerivAt_g {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasDerivAt g (g' p) p := by
  have a : 1 - p ≠ 0 := by linarith
  have b : 2 - p ≠ 0 := by linarith
  have e1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - p)) p := by
    have := ((hasDerivAt_id p).const_sub 1).log a
    simpa using this
  have e2 : HasDerivAt (fun x : ℝ => Real.log (2 - x)) (-1 / (2 - p)) p := by
    have := ((hasDerivAt_id p).const_sub 2).log b
    simpa using this
  have e3 : HasDerivAt (fun x : ℝ => Real.log x) (1 / p) p := by
    simpa using (Real.hasDerivAt_log h0.ne')
  have e4 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul 2).sub_const 1
  have e5 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  have T1 := e4.mul e1
  have T2 := (hasDerivAt_id p).mul e3
  have T3 := e5.mul e2
  have := (T1.sub T2).add T3
  convert this using 1
  · ext x; simp [g]
  · simp only [g', id]
    field_simp
    ring

theorem g'_anti : StrictAntiOn g' (Set.Ioo (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro p hp
    have a : 1 - p ≠ 0 := by linarith [hp.2]
    have b : 2 - p ≠ 0 := by linarith [hp.2]
    have c : p ≠ 0 := hp.1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold g'
    have ha : 0 < 1 - p := by linarith [hp.2]
    have hb : 0 < 2 - p := by linarith [hp.2]
    fun_prop (disch := first | assumption | positivity)
  · intro p hp
    rw [interior_Ioo] at hp
    obtain ⟨h0, h1⟩ := hp
    have a : 0 < 1 - p := by linarith
    have b : 0 < 2 - p := by linarith
    have e1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - p)) p := by
      have := ((hasDerivAt_id p).const_sub 1).log a.ne'
      simpa using this
    have e2 : HasDerivAt (fun x : ℝ => Real.log (2 - x)) (-1 / (2 - p)) p := by
      have := ((hasDerivAt_id p).const_sub 2).log b.ne'
      simpa using this
    have e3 : HasDerivAt (fun x : ℝ => Real.log x) (1 / p) p := by
      simpa using (Real.hasDerivAt_log h0.ne')
    have e4 : HasDerivAt (fun x : ℝ => (2 * x - 1) / (1 - x)) (1 / (1 - p) ^ 2) p := by
      have n : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 p := by
        simpa using ((hasDerivAt_id p).const_mul 2).sub_const 1
      have d : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      have := n.div d a.ne'
      convert this using 1
      field_simp
      ring
    have e5 : HasDerivAt (fun x : ℝ => (1 - x) / (2 - x)) (-1 / (2 - p) ^ 2) p := by
      have n : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      have d : HasDerivAt (fun x : ℝ => 2 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 2
      have := n.div d b.ne'
      convert this using 1
      field_simp
      ring
    have T := ((((e1.const_mul 2).sub e3).sub e2).sub_const 1).sub e4 |>.sub e5
    have hd : deriv g' p = 2 * (-1 / (1 - p)) - 1 / p - (-1 / (2 - p)) - 1 / (1 - p) ^ 2
        - (-1 / (2 - p) ^ 2) := by
      have : g' = fun x : ℝ => 2 * Real.log (1 - x) - Real.log x - Real.log (2 - x) - 1
          - (2 * x - 1) / (1 - x) - (1 - x) / (2 - x) := by
        ext x; simp [g']
      rw [this]; exact T.deriv
    rw [hd]
    have k1 : 0 < 1 / p := by positivity
    have k2 : 1 / (2 - p) < 1 / (1 - p) := one_div_lt_one_div_of_lt a (by linarith)
    have k3 : 1 / (2 - p) ^ 2 < 1 / (1 - p) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have k4 : 0 < 1 / (1 - p) := by positivity
    have : (-1 : ℝ) / (1 - p) = -(1 / (1 - p)) := by ring
    have : (-1 : ℝ) / (2 - p) = -(1 / (2 - p)) := by ring
    have : (-1 : ℝ) / (2 - p) ^ 2 = -(1 / (2 - p) ^ 2) := by ring
    linarith

theorem g_zero : g 0 = Real.log 2 := by simp [g]

theorem g_cont : ContinuousOn g (Set.Ico (0 : ℝ) 1) := by
  have c1 : ContinuousOn (fun x : ℝ => (2 * x - 1) * Real.log (1 - x)) (Set.Ico 0 1) :=
    (by fun_prop : Continuous fun x : ℝ => 2 * x - 1).continuousOn.mul
      (ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.2]))
  have c2 : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ico 0 1) :=
    Real.continuous_mul_log.continuousOn
  have c3 : ContinuousOn (fun x : ℝ => (1 - x) * Real.log (2 - x)) (Set.Ico 0 1) :=
    (by fun_prop : Continuous fun x : ℝ => 1 - x).continuousOn.mul
      (ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.2]))
  exact (c1.sub c2).add c3

theorem g_concave : StrictConcaveOn ℝ (Set.Ico (0 : ℝ) 1) g := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico 0 1) g_cont
  rw [interior_Ico]
  intro x hx y hy hxy
  rw [(hasDerivAt_g hx.1 hx.2).deriv, (hasDerivAt_g hy.1 hy.2).deriv]
  exact g'_anti hx hy hxy

theorem g_concave_Ioo : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) g := by
  exact g_concave.subset Set.Ioo_subset_Ico_self (convex_Ioo 0 1)

/-- `g > 0` before two thirds. -/
theorem g_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 2 / 3) : 0 < g p := by
  have hc := g_concave_Ioo
  have hc0 := g_concave
  have hm : (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ht : (2 : ℝ) / 3 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  rcases lt_trichotomy p (1 / 2) with h | h | h
  · have hz : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
    have hm' : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have ha : (0 : ℝ) < (1 / 2 - p) / (1 / 2) := by apply div_pos <;> linarith
    have hb : (0 : ℝ) < p / (1 / 2) := by apply div_pos <;> linarith
    have hs : (1 / 2 - p) / (1 / 2) + p / (1 / 2) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have := hc0.2 hz hm' (by norm_num : (0 : ℝ) ≠ 1 / 2) ha hb hs
    have hx : ((1 / 2 - p) / (1 / 2)) • (0 : ℝ) + (p / (1 / 2)) • (1 / 2 : ℝ) = p := by
      simp only [smul_eq_mul]; ring
    rw [hx] at this
    simp only [smul_eq_mul, g_zero] at this
    have l2 := log_pos2
    have : 0 < (1 / 2 - p) / (1 / 2) * Real.log 2 := mul_pos ha l2
    have : 0 < p / (1 / 2) * g (1 / 2) := mul_pos hb g_half_pos
    linarith
  · subst h; exact g_half_pos
  · have ha : (0 : ℝ) < (2 / 3 - p) / (2 / 3 - 1 / 2) := by
      apply div_pos <;> linarith
    have hb : (0 : ℝ) < (p - 1 / 2) / (2 / 3 - 1 / 2) := by
      apply div_pos <;> linarith
    have hne : (2 / 3 - 1 / 2 : ℝ) ≠ 0 := by norm_num
    have hs : (2 / 3 - p) / (2 / 3 - 1 / 2) + (p - 1 / 2) / (2 / 3 - 1 / 2) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have := hc.2 hm ht (by norm_num : (1 : ℝ) / 2 ≠ 2 / 3) ha hb hs
    have hx : ((2 / 3 - p) / (2 / 3 - 1 / 2)) • (1 / 2 : ℝ)
        + ((p - 1 / 2) / (2 / 3 - 1 / 2)) • (2 / 3 : ℝ) = p := by
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
      ring
    rw [hx] at this
    simp only [smul_eq_mul, g_two_thirds, mul_zero, add_zero] at this
    have : 0 < (2 / 3 - p) / (2 / 3 - 1 / 2) * g (1 / 2) := mul_pos ha g_half_pos
    nlinarith

/-- `g < 0` after two thirds. -/
theorem g_neg {p : ℝ} (h0 : 2 / 3 < p) (h1 : p < 1) : g p < 0 := by
  have hc := g_concave_Ioo
  have hm : (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, h1⟩
  by_contra hn
  push Not at hn
  -- 2/3 lies strictly between 1/2 and p
  have ha : (0 : ℝ) < (p - 2 / 3) / (p - 1 / 2) := by apply div_pos <;> linarith
  have hb : (0 : ℝ) < (2 / 3 - 1 / 2) / (p - 1 / 2) := by apply div_pos <;> linarith
  have hne : (p - 1 / 2) ≠ 0 := by linarith
  have hs : (p - 2 / 3) / (p - 1 / 2) + (2 / 3 - 1 / 2) / (p - 1 / 2) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hne]; ring
  have := hc.2 hm hp (by linarith : (1 : ℝ) / 2 ≠ p) ha hb hs
  have hx : ((p - 2 / 3) / (p - 1 / 2)) • (1 / 2 : ℝ) + ((2 / 3 - 1 / 2) / (p - 1 / 2)) • p
      = 2 / 3 := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  rw [hx, g_two_thirds] at this
  simp only [smul_eq_mul] at this
  have h1 : 0 < (p - 2 / 3) / (p - 1 / 2) * g (1 / 2) := mul_pos ha g_half_pos
  have h2 : 0 ≤ (2 / 3 - 1 / 2) / (p - 1 / 2) * g p := mul_nonneg hb.le hn
  linarith

/-! ## 5. The one maximum -/

theorem continuous_heat : Continuous heat := by
  unfold heat heatNats
  have := binEntropy_continuous
  fun_prop

theorem heat_strictMonoOn : StrictMonoOn heat (Set.Icc (0 : ℝ) (2 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3)) continuous_heat.continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rw [(hasDerivAt_heat hp.1 (by linarith [hp.2])).deriv]
  have := g_pos hp.1 hp.2
  have := log_pos2
  positivity

theorem heat_strictAntiOn : StrictAntiOn heat (Set.Icc (2 / 3 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (2 / 3) 1) continuous_heat.continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rw [(hasDerivAt_heat (by linarith [hp.1]) hp.2).deriv]
  have := g_neg hp.1 hp.2
  have := log_pos2
  apply div_neg_of_neg_of_pos (by linarith) this

/-- The one maximum on `[0, 1]`: at `p = 2/3`, with value `4/3` bits. -/
theorem heat_lt_two_thirds {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : p ≠ 2 / 3) :
    heat p < 4 / 3 := by
  rw [← heat_two_thirds]
  rcases lt_or_gt_of_ne hp with h | h
  · exact heat_strictMonoOn ⟨h0, h.le⟩ ⟨by norm_num, le_refl _⟩ h
  · exact heat_strictAntiOn ⟨le_refl _, by norm_num⟩ ⟨h.le, h1⟩ h

end TopDown.Horizon.HeatPerBit
