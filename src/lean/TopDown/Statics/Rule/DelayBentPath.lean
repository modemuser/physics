import Mathlib
import TopDown.Statics.Light.RedshiftAndDelay

/-!
# The delay along a bent path (STA-040) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-040
**Shows:**
- Formalises top-down statements including sqrt_one_add_sq_bounds, sqrt_diff_le, inv_diff_le, slowness_diff_le, flat_second_variation, delay_bent_second_order.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Proven in TopDown/Statics/Rule/DelayBentPath: the straight line is stationary for the flat length (change between 0 and half the integral of eta'^2), and for a path bent off the straight line by a bend of size M the time (flat length times.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.DelayBentPath

open Real

/-- The time along the path at height `b + η x`: flat length element times slowness `1 + 2M/r`. -/
noncomputable def pathTime (M b a d : ℝ) (η η' : ℝ → ℝ) : ℝ :=
  ∫ x in (-a)..d, √(1 + η' x ^ 2) * (1 + 2 * M / √(x ^ 2 + (b + η x) ^ 2))

/-- Flat length element of the bent path against the straight one. -/
theorem sqrt_one_add_sq_bounds (t : ℝ) : 1 ≤ √(1 + t ^ 2) ∧ √(1 + t ^ 2) - 1 ≤ t ^ 2 / 2 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  · have : √(1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_nonneg (t ^ 2)]
    linarith

/-- The change of a square root of sums of squares is at most the change of the height. -/
theorem sqrt_diff_le (x b y : ℝ) (hb : 0 < b) (hy : 0 < y) :
    |√(x ^ 2 + b ^ 2) - √(x ^ 2 + y ^ 2)| ≤ |b - y| := by
  set A := √(x ^ 2 + y ^ 2) with hA
  set B := √(x ^ 2 + b ^ 2) with hB
  have hA2 : A ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hAB : x ^ 2 + b * y ≤ A * B := by
    have h1 : A * B = √((x ^ 2 + y ^ 2) * (x ^ 2 + b ^ 2)) := by
      rw [hA, hB, Real.sqrt_mul (by positivity)]
    rw [h1]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (x * (b - y))]
  have : (B - A) ^ 2 ≤ (b - y) ^ 2 := by nlinarith
  exact sq_le_sq.mp this

/-- Pointwise, the slowness `1/r` moves by at most `2|η|/b²` when the height moves by `η`
(for `|η| ≤ b/2`). -/
theorem inv_diff_le (x b e : ℝ) (hb : 0 < b) (he : |e| ≤ b / 2) :
    |1 / √(x ^ 2 + (b + e) ^ 2) - 1 / √(x ^ 2 + b ^ 2)| ≤ 2 * |e| / b ^ 2 := by
  have hy : b / 2 ≤ b + e := by
    have := neg_abs_le e
    linarith
  have hypos : 0 < b + e := by linarith
  set A := √(x ^ 2 + (b + e) ^ 2) with hA
  set B := √(x ^ 2 + b ^ 2) with hB
  have hAge : b + e ≤ A := by
    rw [hA]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have hBge : b ≤ B := by
    rw [hB]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hd := sqrt_diff_le x b (b + e) hb hypos
  have hd' : |B - A| ≤ |e| := by
    have : |b - (b + e)| = |e| := by rw [show b - (b + e) = -e by ring, abs_neg]
    rw [← this]; exact hd
  have h1 : 1 / A - 1 / B = (B - A) / (A * B) := by field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hApos hBpos), div_le_div_iff₀ (mul_pos hApos hBpos)
    (by positivity)]
  have hAB : b / 2 * b ≤ A * B := mul_le_mul (by linarith) hBge hb.le hApos.le
  have habs := abs_nonneg e
  have hBA := abs_nonneg (B - A)
  nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ b ^ 2),
    mul_le_mul_of_nonneg_left hAB habs]

/-- Pointwise comparison of the bent and the straight integrand. -/
theorem slowness_diff_le (M b x e e' : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (he : |e| ≤ b / 2) :
    |√(1 + e' ^ 2) * (1 + 2 * M / √(x ^ 2 + (b + e) ^ 2)) - (1 + 2 * M / √(x ^ 2 + b ^ 2))|
      ≤ e' ^ 2 / 2 * (1 + 4 * M / b) + 4 * M * |e| / b ^ 2 := by
  obtain ⟨hs1, hs2⟩ := sqrt_one_add_sq_bounds e'
  set s := √(1 + e' ^ 2) with hs
  have hy : b / 2 ≤ b + e := by
    have := neg_abs_le e
    linarith
  have hAge : b + e ≤ √(x ^ 2 + (b + e) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have hApos : 0 < √(x ^ 2 + (b + e) ^ 2) := by linarith
  set f1 := 1 / √(x ^ 2 + (b + e) ^ 2) with hf1
  set f0 := 1 / √(x ^ 2 + b ^ 2) with hf0
  have hf1pos : 0 < f1 := by positivity
  have hf1le : f1 ≤ 2 / b := by
    rw [hf1, div_le_div_iff₀ hApos hb]
    nlinarith
  have hdiff : |f1 - f0| ≤ 2 * |e| / b ^ 2 := inv_diff_le x b e hb he
  have eq : s * (1 + 2 * M / √(x ^ 2 + (b + e) ^ 2)) - (1 + 2 * M / √(x ^ 2 + b ^ 2))
      = (s - 1) * (1 + 2 * M * f1) + 2 * M * (f1 - f0) := by
    rw [hf1, hf0]; ring
  rw [eq]
  have t1 : (s - 1) * (1 + 2 * M * f1) ≤ e' ^ 2 / 2 * (1 + 4 * M / b) := by
    apply mul_le_mul hs2 _ (by positivity) (by positivity)
    have : 2 * M * f1 ≤ 2 * M * (2 / b) := mul_le_mul_of_nonneg_left hf1le (by positivity)
    have h4 : 2 * M * (2 / b) = 4 * M / b := by ring
    linarith
  have t0 : 0 ≤ (s - 1) * (1 + 2 * M * f1) := mul_nonneg (by linarith) (by positivity)
  have t2 : |2 * M * (f1 - f0)| ≤ 4 * M * |e| / b ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * M)]
    calc 2 * M * |f1 - f0| ≤ 2 * M * (2 * |e| / b ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 4 * M * |e| / b ^ 2 := by ring
  calc |(s - 1) * (1 + 2 * M * f1) + 2 * M * (f1 - f0)|
      ≤ |(s - 1) * (1 + 2 * M * f1)| + |2 * M * (f1 - f0)| := abs_add_le _ _
    _ ≤ e' ^ 2 / 2 * (1 + 4 * M / b) + 4 * M * |e| / b ^ 2 := by
        rw [abs_of_nonneg t0]; linarith

/-- **The straight line is stationary for the flat length; the change is second order.** -/
theorem flat_second_variation (a d : ℝ) (had : -a ≤ d) (η' : ℝ → ℝ) (hc : Continuous η') :
    0 ≤ ∫ x in (-a)..d, (√(1 + η' x ^ 2) - 1) ∧
    ∫ x in (-a)..d, (√(1 + η' x ^ 2) - 1) ≤ (1 / 2) * ∫ x in (-a)..d, η' x ^ 2 := by
  have hcont1 : Continuous fun x => √(1 + η' x ^ 2) - 1 := by fun_prop
  have hcont2 : Continuous fun x => η' x ^ 2 := by fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg had (fun x _ => by
      linarith [(sqrt_one_add_sq_bounds (η' x)).1])
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on had (hcont1.intervalIntegrable _ _)
      ((hcont2.const_mul _).intervalIntegrable _ _)
      (fun x _ => by linarith [(sqrt_one_add_sq_bounds (η' x)).2])

/-- **The delay along a bent path, second order.** A bend of size `M` (`|η| ≤ M K`,
`|η'| ≤ M K'`, with `M K ≤ b/2`) changes the time along the path, against the straight path, by at
most `M² (a + d) (K'²/2 (1 + 4M/b) + 4K/b²)`. -/
theorem delay_bent_second_order (M b a d K K' : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (had : -a ≤ d)
    (η η' : ℝ → ℝ) (hc : Continuous η) (hc' : Continuous η')
    (hK : ∀ x ∈ Set.Icc (-a) d, |η x| ≤ M * K) (hK' : ∀ x ∈ Set.Icc (-a) d, |η' x| ≤ M * K')
    (hMK : M * K ≤ b / 2) :
    |pathTime M b a d η η' - pathTime M b a d (fun _ => 0) (fun _ => 0)|
      ≤ M ^ 2 * (a + d) * (K' ^ 2 / 2 * (1 + 4 * M / b) + 4 * K / b ^ 2) := by
  have hI : Set.uIcc (-a) d = Set.Icc (-a) d := Set.uIcc_of_le had
  have hy : ∀ x ∈ Set.Icc (-a) d, |η x| ≤ b / 2 := fun x hx => (hK x hx).trans hMK
  have hden : ∀ x ∈ Set.Icc (-a) d, √(x ^ 2 + (b + η x) ^ 2) ≠ 0 := by
    intro x hx
    have h1 := hy x hx
    have := neg_abs_le (η x)
    have h2 : b / 2 ≤ b + η x := by linarith
    have h3 : b + η x ≤ √(x ^ 2 + (b + η x) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
    exact (by linarith : 0 < √(x ^ 2 + (b + η x) ^ 2)).ne'
  have hcont : ContinuousOn
      (fun x => √(1 + η' x ^ 2) * (1 + 2 * M / √(x ^ 2 + (b + η x) ^ 2))) (Set.Icc (-a) d) := by
    apply ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
    exact continuousOn_const.add (continuousOn_const.div
      (Continuous.continuousOn (by fun_prop)) hden)
  have hint1 : IntervalIntegrable
      (fun x => √(1 + η' x ^ 2) * (1 + 2 * M / √(x ^ 2 + (b + η x) ^ 2))) MeasureTheory.volume
      (-a) d := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]; exact hcont
  have hint0 : IntervalIntegrable (fun x : ℝ => 1 + 2 * M / √(x ^ 2 + b ^ 2))
      MeasureTheory.volume (-a) d := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, √(x ^ 2 + b ^ 2) ≠ 0 := fun x =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact continuous_const.add (continuous_const.div (by fun_prop) this)
  have hz : pathTime M b a d (fun _ => 0) (fun _ => 0)
      = ∫ x in (-a)..d, (1 + 2 * M / √(x ^ 2 + b ^ 2)) := by
    unfold pathTime
    congr 1
    ext x
    simp
  rw [hz]
  unfold pathTime
  rw [← intervalIntegral.integral_sub hint1 hint0]
  have hC := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -a) (b := d)
    (f := fun x => √(1 + η' x ^ 2) * (1 + 2 * M / √(x ^ 2 + (b + η x) ^ 2))
      - (1 + 2 * M / √(x ^ 2 + b ^ 2)))
    (C := M ^ 2 * (K' ^ 2 / 2 * (1 + 4 * M / b) + 4 * K / b ^ 2)) (by
      intro x hx
      have hx' : x ∈ Set.Icc (-a) d := by
        rw [Set.uIoc_of_le had] at hx
        exact ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs]
      refine (slowness_diff_le M b x (η x) (η' x) hM hb (hy x hx')).trans ?_
      have h1 : η' x ^ 2 ≤ (M * K') ^ 2 := by
        have := hK' x hx'
        calc η' x ^ 2 = |η' x| ^ 2 := (sq_abs _).symm
          _ ≤ (M * K') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : 4 * M * |η x| / b ^ 2 ≤ 4 * M * (M * K) / b ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hK x hx') (by positivity)
      have h3 : η' x ^ 2 / 2 * (1 + 4 * M / b) ≤ (M * K') ^ 2 / 2 * (1 + 4 * M / b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (M * K') ^ 2 / 2 * (1 + 4 * M / b) + 4 * M * (M * K) / b ^ 2 := add_le_add h3 h2
        _ = _ := by ring)
  rw [Real.norm_eq_abs] at hC
  have habs : |d - -a| = a + d := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [habs] at hC
  calc _ ≤ _ := hC
    _ = _ := by ring

end TopDown.Statics.Rule.DelayBentPath
