import Mathlib
import TopDown.Util.GammaComplexRate

/-!
# The weight `exp(−2πω/g)`: what of it is proven (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-041, WAL-042, WAL-043
**Shows:**
- Formalises top-down statements including exponent_split, reading_size, reading_small_one_way, reading_large_other_way, reading_half_turn, pitch_half_turn.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.UnruhWeight

open Complex

/-- What the reader reads at its own (complex) time `z`. -/
noncomputable def reading (a g : ℝ) (z : ℂ) : ℂ := exp (-I * a * exp (-g * z))

/-- The exponent at the time `τ + i s`, written out. -/
theorem exponent_split (a g τ s : ℝ) :
    -I * a * exp (-g * (τ + s * I)) =
      ((-a * Real.exp (-g * τ) * Real.sin (g * s) : ℝ) : ℂ) +
        ((-a * Real.exp (-g * τ) * Real.cos (g * s) : ℝ) : ℂ) * I := by
  have h1 : (-g * (τ + s * I) : ℂ) = ((-g * τ : ℝ) : ℂ) + ((-(g * s) : ℝ) : ℂ) * I := by
    push_cast; ring
  have e1 : exp (((-g * τ : ℝ) : ℂ)) = ((Real.exp (-g * τ) : ℝ) : ℂ) := (ofReal_exp _).symm
  have e2 : exp (((-(g * s) : ℝ) : ℂ) * I) =
      ((Real.cos (g * s) : ℝ) : ℂ) - ((Real.sin (g * s) : ℝ) : ℂ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring
  rw [h1, exp_add, e1, e2]
  simp only [ofReal_mul, ofReal_neg]
  linear_combination ((a : ℂ) * (Real.exp (-g * τ) : ℝ) * (Real.sin (g * s) : ℝ)) * I_sq

/-- **The size of the reading at the time `τ + i s`.** -/
theorem reading_size (a g τ s : ℝ) :
    ‖reading a g (τ + s * I)‖ = Real.exp (-a * Real.exp (-g * τ) * Real.sin (g * s)) := by
  unfold reading
  rw [exponent_split, norm_exp]
  congr 1
  simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, sub_zero, add_zero, I_im, mul_one]

/-- **One way round the reading is no larger than one.** -/
theorem reading_small_one_way (a g τ s : ℝ) (ha : 0 ≤ a) (h0 : 0 ≤ g * s)
    (hπ : g * s ≤ Real.pi) : ‖reading a g (τ + s * I)‖ ≤ 1 := by
  rw [reading_size, Real.exp_le_one_iff]
  have hs : 0 ≤ Real.sin (g * s) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have he : 0 < Real.exp (-g * τ) := Real.exp_pos _
  have : 0 ≤ a * Real.exp (-g * τ) * Real.sin (g * s) := by positivity
  linarith

/-- **The other way round it is larger than one.** -/
theorem reading_large_other_way (a g τ s : ℝ) (ha : 0 < a) (h0 : g * s < 0)
    (hπ : -Real.pi < g * s) : 1 < ‖reading a g (τ + s * I)‖ := by
  rw [reading_size, Real.one_lt_exp_iff]
  have hs : Real.sin (g * s) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h0 hπ
  have he : 0 < Real.exp (-g * τ) := Real.exp_pos _
  have : a * Real.exp (-g * τ) * Real.sin (g * s) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hs
  linarith

/-- **Half a turn on, the reading is its own mirror.** -/
theorem reading_half_turn (a g τ : ℝ) (hg : g ≠ 0) :
    reading a g (τ + (Real.pi / g : ℝ) * I) = (starRingEnd ℂ) (reading a g τ) := by
  have hτ : reading a g τ = reading a g (τ + (0 : ℝ) * I) := by simp
  rw [hτ]
  unfold reading
  have h1 : g * (Real.pi / g) = Real.pi := by field_simp
  rw [exponent_split, exponent_split, ← exp_conj, h1, Real.sin_pi, Real.cos_pi]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  congr 1
  simp only [map_add, map_mul, map_neg, map_one, map_zero, conj_ofReal, conj_I, ofReal_mul, ofReal_neg, ofReal_one,
    ofReal_zero]
  ring

/-- **A steady pitch carried the same half turn.** -/
theorem pitch_half_turn (ω g τ : ℝ) :
    ‖exp (I * ω * (τ + (Real.pi / g : ℝ) * I))‖ = Real.exp (-(Real.pi * ω / g)) := by
  rw [norm_exp]
  congr 1
  have : I * ω * (τ + (Real.pi / g : ℝ) * I) =
      ((-(Real.pi * ω / g) : ℝ) : ℂ) + ((ω * τ : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((ω : ℂ) * Real.pi / g) * I_sq
  rw [this]; simp

/-- **Its square is the weight.** -/
theorem weight_is_square (ω g : ℝ) :
    Real.exp (-(Real.pi * ω / g)) ^ 2 = Real.exp (-(2 * Real.pi * ω / g)) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-! ## Part B -/

open MeasureTheory Set Filter Topology in
/-- A part of the reading, damped at both ends. -/
noncomputable def part (δ ε y : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (((δ : ℂ) + y * I) - 1) * exp (-(((ε : ℂ) + I) * u))

/-- **The size of a part.** -/
theorem part_norm (δ ε y : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ‖part δ ε y‖ =
      ‖1 / ((ε : ℂ) + I)‖ ^ δ * Real.exp (arg ((ε : ℂ) + I) * y) * ‖Gamma ((δ : ℂ) + y * I)‖ := by
  have hre : 0 < ((ε : ℂ) + I).re := by simpa using hε
  have hare : 0 < ((δ : ℂ) + y * I).re := by simpa using hδ
  have hr0 : (ε : ℂ) + I ≠ 0 := fun h => by simp [h] at hre
  have hpi : arg ((ε : ℂ) + I) ≠ Real.pi := by
    intro h
    rw [arg_eq_pi_iff] at h
    linarith [h.1]
  unfold part
  rw [TopDown.Util.GammaComplexRate.integral_cpow_mul_exp_neg_mul_Ioi_complex _ _ hare hre, norm_mul,
    norm_cpow_of_ne_zero (one_div_ne_zero hr0), one_div, arg_inv, if_neg hpi]
  have h1 : ((δ : ℂ) + y * I).re = δ := by simp
  have h2 : ((δ : ℂ) + y * I).im = y := by simp
  rw [h1, h2, neg_mul, Real.exp_neg, div_inv_eq_mul]

/-- **The `−ω` part against the `+ω` part, damped**: the far future's damping `δ` drops out. -/
theorem weight_damped (δ ε y : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ‖part δ ε (-y)‖ / ‖part δ ε y‖ = Real.exp (-(2 * y * arg ((ε : ℂ) + I))) := by
  have hG : ‖Gamma ((δ : ℂ) + ((-y : ℝ) : ℂ) * I)‖ = ‖Gamma ((δ : ℂ) + y * I)‖ := by
    have : (δ : ℂ) + ((-y : ℝ) : ℂ) * I = (starRingEnd ℂ) ((δ : ℂ) + y * I) := by
      simp [conj_ofReal]
    rw [this, Gamma_conj, RCLike.norm_conj]
  have hGpos : 0 < ‖Gamma ((δ : ℂ) + y * I)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simpa using hδ))
  have hr0 : (ε : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  have hn : 0 < ‖1 / ((ε : ℂ) + I)‖ ^ δ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (one_div_ne_zero hr0)) _
  rw [part_norm δ ε (-y) hδ hε, part_norm δ ε y hδ hε, hG]
  have he : Real.exp (-(2 * y * arg ((ε : ℂ) + I))) =
      Real.exp (arg ((ε : ℂ) + I) * -y) / Real.exp (arg ((ε : ℂ) + I) * y) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [he]
  have hE : 0 < Real.exp (arg ((ε : ℂ) + I) * y) := Real.exp_pos _
  have hden : ‖1 / ((ε : ℂ) + I)‖ ^ δ * Real.exp (arg ((ε : ℂ) + I) * y) *
      ‖Gamma ((δ : ℂ) + y * I)‖ ≠ 0 := (mul_pos (mul_pos hn hE) hGpos).ne'
  rw [div_eq_div_iff hden hE.ne']
  ring

open Filter Topology in
/-- **The limit of the damped ratio**: the angle goes to a quarter turn. -/
theorem weight_limit (y : ℝ) :
    Tendsto (fun ε : ℝ => Real.exp (-(2 * y * arg ((ε : ℂ) + I)))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(Real.pi * y)))) := by
  have hc : ContinuousAt (fun ε : ℝ => arg ((ε : ℂ) + I)) 0 := by
    have h1 : ContinuousAt arg (((0 : ℝ) : ℂ) + I) := by
      apply continuousAt_arg
      rw [mem_slitPlane_iff]; right; simp
    exact ContinuousAt.comp (f := fun ε : ℝ => (ε : ℂ) + I) h1 (by fun_prop)
  have h2 : ContinuousAt (fun ε : ℝ => Real.exp (-(2 * y * arg ((ε : ℂ) + I)))) 0 :=
    Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul hc).neg)
  have h3 := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h2.tendsto
  convert h3 using 2
  simp only [ofReal_zero, zero_add, arg_I]
  congr 1; ring

open Filter Topology in
/-- **Sizes squared**: `exp(−2πy)`, one full turn times `y = ω/g`. -/
theorem weight_limit_sq (y : ℝ) :
    Tendsto (fun ε : ℝ => Real.exp (-(2 * y * arg ((ε : ℂ) + I))) ^ 2) (𝓝[>] 0)
      (𝓝 (Real.exp (-(2 * Real.pi * y)))) := by
  have h := (weight_limit y).pow 2
  convert h using 2
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-! ## Part C -/


/-- **The pitch falls by `e^{−g}` each tick.** -/
theorem pitch_falls (P g : ℝ) (n : ℕ) :
    P * Real.exp (-g * ((n : ℝ) + 1)) = Real.exp (-g) * (P * Real.exp (-g * n)) := by
  rw [show -g * ((n : ℝ) + 1) = -g + -g * n by ring, Real.exp_add]; ring

/-- **A plain number at every tick gives no weight**: its parts at `+ω` and `−ω` are alike in
size. -/
theorem plain_number_no_weight (r : ℕ → ℝ) (ω : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, (r n : ℂ) * exp (I * (ω * n))‖ =
      ‖∑ n ∈ Finset.range N, (r n : ℂ) * exp (-(I * (ω * n)))‖ := by
  have h : ∑ n ∈ Finset.range N, (r n : ℂ) * exp (-(I * (ω * n))) =
      (starRingEnd ℂ) (∑ n ∈ Finset.range N, (r n : ℂ) * exp (I * (ω * n))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_ofReal, ← exp_conj]
    congr 2
    simp [conj_ofReal]
  rw [h, RCLike.norm_conj]

open MeasureTheory in
theorem part_eq_mellin (δ ε y : ℝ) :
    part δ ε y = mellin (fun t : ℝ => cexp (-(((ε : ℂ) + I) * t))) ((δ : ℂ) + y * I) := by
  unfold part mellin; simp only [smul_eq_mul]

open MeasureTheory in
/-- **The damped integral is the reader's part.** -/
theorem part_is_reader_part (δ ε y : ℝ) :
    part δ ε y = ∫ x : ℝ, cexp (-(y * x) * I) *
      (((Real.exp (-δ * x) * Real.exp (-ε * Real.exp (-x)) : ℝ) : ℂ) * reading 1 1 x) := by
  rw [part_eq_mellin, mellin_eq_fourier, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hre : ((δ : ℂ) + y * I).re = δ := by simp
  have him : ((δ : ℂ) + y * I).im = y := by simp
  have h1 : (-2 * Real.pi * x * (y / (2 * Real.pi))) = -(y * x) := by
    have := Real.pi_ne_zero; field_simp
  have h2 : reading 1 1 (x : ℂ) = cexp (-(I * (Real.exp (-x) : ℝ))) := by
    unfold reading
    rw [ofReal_exp]
    congr 1
    push_cast; ring_nf
  have h3 : cexp (-(((ε : ℂ) + I) * (Real.exp (-x) : ℝ))) =
      ((Real.exp (-ε * Real.exp (-x)) : ℝ) : ℂ) * cexp (-(I * (Real.exp (-x) : ℝ))) := by
    rw [ofReal_exp (-ε * Real.exp (-x)), ← Complex.exp_add]
    congr 1
    push_cast; ring
  simp only [smul_eq_mul, Complex.real_smul, hre, him]
  rw [h1, h2, h3]
  push_cast
  ring_nf

end TopDown.Horizon.UnruhWeight
