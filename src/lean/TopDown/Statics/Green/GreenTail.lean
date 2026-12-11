import TopDown.Statics.Green.LazyWalkCoins

/-!
# The 1/r tail of the lazy Green's function, by coin flips (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-028
**Shows:**
- Formalises top-down statements including integral_core, integral_flim, hdom_integrable, integral_floor, integral_scaled, ax_nonneg.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenTail

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### A. The limit integral is `1/π` -/

/-- `∫₀^∞ t^{−3/2} e^{−1/t} dt = Γ(½) = √π` (substitute `y = 1/t`). -/
theorem integral_core : ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-t⁻¹) = √Real.pi := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-y) * y ^ ((1 / 2 : ℝ) - 1))
    (p := -1) (by norm_num)
  rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx : (0 : ℝ) < x := hx
  simp only [smul_eq_mul, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  have e1 : x ^ ((-1 : ℝ) - 1) * (x⁻¹) ^ ((1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; norm_num
  rw [← e1]; ring

/-- The limit profile `(πt)^{−3/2} e^{−1/t}`, written as `π^{−3/2} · t^{−3/2} e^{−1/t}`. -/
def flim (t : ℝ) : ℝ := Real.pi ^ (-(3 / 2 : ℝ)) * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t⁻¹))

/-- **The constant.** `∫₀^∞ (πt)^{−3/2} e^{−1/t} dt = 1/π`. -/
theorem integral_flim : ∫ t in Ioi (0 : ℝ), flim t = 1 / Real.pi := by
  unfold flim
  rw [integral_const_mul, integral_core]
  have hπ := Real.pi_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hπ]
  norm_num
  rw [Real.rpow_neg_one]

/-- The dominating profile `t^{−3/2} e^{−1/(2t)}`. -/
def hdom (t : ℝ) : ℝ := t ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2) * t⁻¹)

theorem hdom_integrable : IntegrableOn hdom (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← integrableOn_Ioi_comp_rpow_iff' _ (by norm_num : (-1 : ℝ) ≠ 0)] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : (0 : ℝ) < x := hx
  simp only [smul_eq_mul, Real.rpow_neg_one, Real.rpow_one, hdom]
  have e1 : x ^ ((-1 : ℝ) - 1) * (x⁻¹) ^ (-(1 / 2) : ℝ) = x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; norm_num
  rw [← e1]; ring

/-! ### B. A sum over times is the integral of a step function -/

lemma integral_floor {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) :
    ∫ s in Ioi (0 : ℝ), a ⌊s⌋₊ = ∑' n, a n := by
  rw [← integral_Ici_eq_integral_Ioi]
  have hU : Ici (0 : ℝ) = ⋃ n : ℕ, Ico (n : ℝ) (n + 1) := by
    ext s; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]; constructor
    · intro hs; exact ⟨⌊s⌋₊, Nat.floor_le hs, Nat.lt_floor_add_one s⟩
    · rintro ⟨n, h1, _⟩; exact le_trans (Nat.cast_nonneg n) h1
  have hfl : ∀ (n : ℕ) (s : ℝ), s ∈ Ico (n : ℝ) (n + 1) → ⌊s⌋₊ = n :=
    fun n s hs => Nat.floor_eq_on_Ico n s hs
  have hon : ∀ (g : ℝ → ℝ) (n : ℕ), (∀ s ∈ Ico (n : ℝ) (n + 1), g s = a n) →
      ∫ s in Ico (n : ℝ) (n + 1), g s = a n := by
    intro g n hg
    rw [setIntegral_congr_fun measurableSet_Ico hg, setIntegral_const, Measure.real,
      Real.volume_Ico]
    simp
  have hint : ∀ n : ℕ, IntegrableOn (fun s => a ⌊s⌋₊) (Ico (n : ℝ) (n + 1)) := by
    intro n
    refine ((continuous_const (y := a n)).integrableOn_Icc).mono_set Ico_subset_Icc_self
      |>.congr_fun (fun s hs => ?_) measurableSet_Ico
    simp [hfl n s hs]
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℕ => Ico (n : ℝ) (n + 1))) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro s h1 h2; apply hmn; rw [← hfl m s h1, hfl n s h2]
  have hnorm : ∀ n : ℕ, ∫ s in Ico (n : ℝ) (n + 1), ‖a ⌊s⌋₊‖ = a n :=
    fun n => hon _ n (fun s hs => by rw [hfl n s hs, Real.norm_of_nonneg (ha n)])
  rw [hU, integral_iUnion (fun n => measurableSet_Ico) hdisj
    (integrableOn_iUnion_of_summable_integral_norm hint (by simp only [hnorm]; exact hs))]
  exact tsum_congr (fun n => hon _ n (fun s hs => by rw [hfl n s hs]))

/-- Rescaled: `∫₀^∞ R³ · a(⌊R²t⌋) dt = R · Σₙ aₙ`. -/
lemma integral_scaled {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) {R : ℝ} (hR : 0 < R) :
    ∫ t in Ioi (0 : ℝ), R ^ 3 * a ⌊R ^ 2 * t⌋₊ = R * ∑' n, a n := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun s => a ⌊s⌋₊) 0 (by positivity),
    mul_zero, integral_floor ha hs, smul_eq_mul]
  field_simp

/-! ### C. The integrand `F_x(t) = r³ · ∏ᵢ p_⌊r²t⌋(xᵢ)` -/

/-- Chance of being at `x` after `n` lazy steps, as three coin-flip laws. -/
def ax (x : Z3) (n : ℕ) : ℝ := p n (x 0) * p n (x 1) * p n (x 2)

lemma ax_nonneg (x : Z3) (n : ℕ) : 0 ≤ ax x n := by
  unfold ax; have := p_nonneg n (x 0); have := p_nonneg n (x 1); have := p_nonneg n (x 2); positivity

/-- The rescaled integrand. -/
def Fx (x : Z3) (t : ℝ) : ℝ := eucl x ^ 3 * ax x ⌊eucl x ^ 2 * t⌋₊

lemma Fx_nonneg (x : Z3) (t : ℝ) : 0 ≤ Fx x t := by
  unfold Fx; have := ax_nonneg x ⌊eucl x ^ 2 * t⌋₊; have := eucl_nonneg x; positivity

lemma Fx_measurable (x : Z3) : Measurable (Fx x) := by
  unfold Fx
  exact measurable_const.mul ((measurable_from_nat (f := ax x)).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))

/-- `∫₀^∞ F_x = |x| · Gz x`. -/
theorem integral_Fx {x : Z3} (hx : 0 < eucl x) : ∫ t in Ioi (0 : ℝ), Fx x t = eucl x * Gz x := by
  unfold Fx
  rw [integral_scaled (ax_nonneg x) (summable_prod x) hx, Gz_eq_tsum]
  rfl

/-! ### D. Geometry of one point -/

lemma eucl_sq (x : Z3) : eucl x ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 := by
  unfold eucl; rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three]

lemma abs_le_eucl (x : Z3) (i : Fin 3) : |(x i : ℝ)| ≤ eucl x := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold eucl
  apply Real.sqrt_le_sqrt
  exact single_le_sum (f := fun j => ((x j : ℝ)) ^ 2) (fun j _ => by positivity) (mem_univ i)

lemma int_abs_le {k : ℤ} {N : ℕ} (h : |(k : ℝ)| ≤ N) : |k| ≤ (N : ℤ) := by
  rw [← Int.cast_abs] at h; exact_mod_cast h

/-- Three axes, upper bound. -/
lemma ax_upper {x : Z3} {N : ℕ} (h : ∀ i, |x i| ≤ (N : ℤ)) :
    ax x N ≤ c N ^ 3 * Real.exp (-(x 0 : ℝ) ^ 2 / (N + |(x 0 : ℝ)|) + -(x 1 : ℝ) ^ 2 / (N + |(x 1 : ℝ)|)
      + -(x 2 : ℝ) ^ 2 / (N + |(x 2 : ℝ)|)) := by
  unfold ax
  have h0 := p_upper (h 0); have h1 := p_upper (h 1); have h2 := p_upper (h 2)
  have := c_pos N
  calc p N (x 0) * p N (x 1) * p N (x 2)
      ≤ (c N * Real.exp (-(x 0 : ℝ) ^ 2 / (N + |(x 0 : ℝ)|))) *
        (c N * Real.exp (-(x 1 : ℝ) ^ 2 / (N + |(x 1 : ℝ)|))) *
        (c N * Real.exp (-(x 2 : ℝ) ^ 2 / (N + |(x 2 : ℝ)|))) := by
        have e : ∀ y : ℝ, 0 ≤ c N * Real.exp y := fun y => mul_nonneg this.le (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul h0 h1 (p_nonneg _ _) (e _)) h2 (p_nonneg _ _)
          (mul_nonneg (e _) (e _))
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- Three axes, lower bound. -/
lemma ax_lower {x : Z3} {N : ℕ} (h : ∀ i, |x i| ≤ (N : ℤ)) :
    c N ^ 3 * Real.exp (-(x 0 : ℝ) ^ 2 / (N + 1 - |(x 0 : ℝ)|) + -(x 1 : ℝ) ^ 2 / (N + 1 - |(x 1 : ℝ)|)
      + -(x 2 : ℝ) ^ 2 / (N + 1 - |(x 2 : ℝ)|)) ≤ ax x N := by
  unfold ax
  have h0 := p_lower (h 0); have h1 := p_lower (h 1); have h2 := p_lower (h 2)
  have := c_pos N
  calc _ = (c N * Real.exp (-(x 0 : ℝ) ^ 2 / (N + 1 - |(x 0 : ℝ)|))) *
        (c N * Real.exp (-(x 1 : ℝ) ^ 2 / (N + 1 - |(x 1 : ℝ)|))) *
        (c N * Real.exp (-(x 2 : ℝ) ^ 2 / (N + 1 - |(x 2 : ℝ)|))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ p N (x 0) * p N (x 1) * p N (x 2) := by
        have e : ∀ y : ℝ, 0 ≤ c N * Real.exp y := fun y => mul_nonneg this.le (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul h0 h1 (e _) (p_nonneg _ _)) h2 (e _)
          (mul_nonneg (p_nonneg _ _) (p_nonneg _ _))

/-! ### E. Domination: `F_x(t) ≤ t^{−3/2} e^{−1/(2t)}` -/

lemma c_sq_le (n : ℕ) : c n ^ 2 ≤ 1 / (2 * n + 1) := cb_sq_le n

theorem Fx_le {x : Z3} (hx : 0 < eucl x) {t : ℝ} (ht : 0 < t) : Fx x t ≤ hdom t := by
  set r := eucl x with hr
  set N := ⌊r ^ 2 * t⌋₊ with hN
  have hdom0 : 0 ≤ hdom t := by unfold hdom; positivity
  by_cases hall : ∀ i, |x i| ≤ (N : ℤ)
  swap
  · simp only [not_forall, not_le] at hall
    obtain ⟨i, hi⟩ := hall
    have : ax x N = 0 := by
      unfold ax
      rw [← Fin.prod_univ_three (f := fun i => p N (x i))]
      exact prod_eq_zero (mem_univ i) (p_eq_zero (not_le.mpr hi))
    unfold Fx; rw [← hr, ← hN, this, mul_zero]; exact hdom0
  -- `N ≥ 1`, since `x ≠ 0`
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra hlt
    have h0 : N = 0 := by
      have : (N : ℝ) < 1 := not_le.mp hlt
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    have hz : ∀ i, (x i : ℝ) = 0 := by
      intro i; have := hall i; rw [h0] at this; simp at this; simp [this]
    have : r ^ 2 = 0 := by rw [hr, eucl_sq, hz 0, hz 1, hz 2]; norm_num
    have : r = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hNle : (N : ℝ) ≤ r ^ 2 * t := Nat.floor_le (by positivity)
  have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
  -- `r · c_N ≤ t^{−1/2}`
  have hrc : (r * c N) ^ 2 ≤ t⁻¹ := by
    rw [mul_pow]
    calc r ^ 2 * c N ^ 2 ≤ r ^ 2 * (1 / (2 * N + 1)) := by gcongr; exact c_sq_le N
      _ ≤ r ^ 2 * (1 / (r ^ 2 * t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      _ = t⁻¹ := by field_simp
  have hrc' : r * c N ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    exact Real.le_sqrt_of_sq_le hrc
  -- the exponent
  have hexp : -(x 0 : ℝ) ^ 2 / (N + |(x 0 : ℝ)|) + -(x 1 : ℝ) ^ 2 / (N + |(x 1 : ℝ)|)
      + -(x 2 : ℝ) ^ 2 / (N + |(x 2 : ℝ)|) ≤ -(1 / 2) * t⁻¹ := by
    have hi : ∀ i, -(x i : ℝ) ^ 2 / (N + |(x i : ℝ)|) ≤ -(x i : ℝ) ^ 2 / (2 * N) := by
      intro i
      have hk : |(x i : ℝ)| ≤ N := by have := hall i; rw [← Int.cast_abs]; exact_mod_cast this
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hsum : -(x 0 : ℝ) ^ 2 / (2 * N) + -(x 1 : ℝ) ^ 2 / (2 * N) + -(x 2 : ℝ) ^ 2 / (2 * N)
        = -(r ^ 2) / (2 * N) := by rw [hr, eucl_sq]; ring
    have h2 : -(r ^ 2) / (2 * N) ≤ -(1 / 2) * t⁻¹ := by
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      calc 1 / 2 * t⁻¹ * (2 * N) = N * t⁻¹ := by ring
        _ ≤ r ^ 2 * t * t⁻¹ := by gcongr
        _ = r ^ 2 := by field_simp
    linarith [hi 0, hi 1, hi 2]
  unfold Fx
  rw [← hr, ← hN]
  have hax : ax x N ≤ c N ^ 3 * Real.exp (-(1 / 2) * t⁻¹) :=
    (ax_upper hall).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (pow_nonneg (c_pos N).le 3))
  calc r ^ 3 * ax x N ≤ r ^ 3 * (c N ^ 3 * Real.exp (-(1 / 2) * t⁻¹)) :=
        mul_le_mul_of_nonneg_left hax (by positivity)
    _ = (r * c N) ^ 3 * Real.exp (-(1 / 2) * t⁻¹) := by ring
    _ ≤ (t ^ (-(1 / 2 : ℝ))) ^ 3 * Real.exp (-(1 / 2) * t⁻¹) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hx.le (c_pos N).le) hrc' 3) (Real.exp_pos _).le
    _ = hdom t := by
        unfold hdom
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

/-! ### F. Pointwise limit at fixed `t > 0` -/

/-- The time index `N = ⌊r²t⌋`. -/
def Nr (t r : ℝ) : ℕ := ⌊r ^ 2 * t⌋₊

section pointwise

variable {t : ℝ} (ht : 0 < t)
include ht

lemma tendsto_r2t : Tendsto (fun r : ℝ => r ^ 2 * t) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).atTop_mul_const ht

lemma Nr_tendsto : Tendsto (Nr t) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_r2t ht)

lemma Nr_tendsto_real : Tendsto (fun r => (Nr t r : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nr_tendsto ht)

/-- Eventually `1 ≤ r ≤ N`. -/
lemma eventually_N_ge : ∀ᶠ r in atTop, r ≤ (Nr t r : ℝ) ∧ 1 ≤ r := by
  filter_upwards [eventually_ge_atTop (max (2 / t) 1)] with r hr
  have h1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have h2 : 2 / t ≤ r := le_trans (le_max_left _ _) hr
  have h3 : 2 ≤ r * t := by rwa [div_le_iff₀ ht] at h2
  have h4 : r ^ 2 * t < Nr t r + 1 := Nat.lt_floor_add_one _
  have h5 : 2 * r ≤ r ^ 2 * t := by nlinarith
  exact ⟨by linarith, h1⟩

lemma ratio_tendsto : Tendsto (fun r => r ^ 2 / (Nr t r : ℝ)) atTop (𝓝 t⁻¹) := by
  have h1 : Tendsto (fun r => (Nr t r : ℝ) / (r ^ 2 * t)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (tendsto_r2t ht)
  have h2 := (tendsto_const_nhds (x := t⁻¹)).div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [(Nr_tendsto_real ht).eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with r hN hr
  simp only [Pi.div_apply]
  field_simp

lemma e1_tendsto : Tendsto (fun r => r ^ 2 / ((Nr t r : ℝ) + r)) atTop (𝓝 t⁻¹) := by
  have hq := ratio_tendsto ht
  have h0 : Tendsto (fun r => r ^ 2 / (Nr t r : ℝ) * r⁻¹) atTop (𝓝 (t⁻¹ * 0)) :=
    hq.mul tendsto_inv_atTop_zero
  have h := hq.div (h0.const_add 1) (by norm_num)
  rw [mul_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [(Nr_tendsto_real ht).eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with r hN hr
  simp only [Pi.div_apply]
  field_simp

lemma e2_tendsto : Tendsto (fun r => r ^ 2 / ((Nr t r : ℝ) + 1 - r)) atTop (𝓝 t⁻¹) := by
  have hq := ratio_tendsto ht
  have h0 : Tendsto (fun r => r ^ 2 / (Nr t r : ℝ) * r⁻¹) atTop (𝓝 (t⁻¹ * 0)) :=
    hq.mul tendsto_inv_atTop_zero
  have hNi : Tendsto (fun r => (Nr t r : ℝ)⁻¹) atTop (𝓝 0) := (Nr_tendsto_real ht).inv_tendsto_atTop
  have h := hq.div ((hNi.const_add 1).sub h0) (by norm_num)
  rw [mul_zero, add_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_N_ge ht, eventually_gt_atTop 0] with r ⟨hN, h1⟩ hr
  have hNp : (0 : ℝ) < Nr t r := by linarith
  have hd : (0 : ℝ) < Nr t r + 1 - r := by linarith
  simp only [Pi.div_apply]
  field_simp

omit ht in
lemma c_tendsto : Tendsto (fun n : ℕ => c n * √(Real.pi * n)) atTop (𝓝 1) := by
  have hz : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => 1 / (a * (n : ℝ))) atTop (𝓝 0) := by
    intro a ha
    have : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    exact this.inv_tendsto_atTop.congr (fun m => by simp only [Pi.inv_apply, one_div])
  have hu : Tendsto (fun n : ℕ => Real.exp (1 / (24 * (n : ℝ)))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (hz 24 (by norm_num))
    rw [Real.exp_zero] at h; exact h
  have hl : Tendsto (fun n : ℕ => Real.exp (-(1 / (6 * (n : ℝ))))) atTop (𝓝 1) := by
    have h6 := (hz 6 (by norm_num)).neg
    rw [neg_zero] at h6
    have h := (Real.continuous_exp.tendsto 0).comp h6
    rw [Real.exp_zero] at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn using (c_bounds hn).1
  · filter_upwards [eventually_ne_atTop 0] with n hn using (c_bounds hn).2

lemma rc_tendsto : Tendsto (fun r => r * c (Nr t r)) atTop (𝓝 (√(t⁻¹ / Real.pi))) := by
  have h := ((ratio_tendsto ht).div_const Real.pi).sqrt.mul (c_tendsto.comp (Nr_tendsto ht))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [(Nr_tendsto_real ht).eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with r hN hr
  simp only [Function.comp]
  set N : ℝ := (Nr t r : ℝ)
  have e : r ^ 2 / N / Real.pi * (Real.pi * N) = r ^ 2 := by field_simp
  calc √(r ^ 2 / N / Real.pi) * (c (Nr t r) * √(Real.pi * N))
      = c (Nr t r) * (√(r ^ 2 / N / Real.pi) * √(Real.pi * N)) := by ring
    _ = c (Nr t r) * r := by rw [← Real.sqrt_mul (by positivity), e, Real.sqrt_sq hr.le]
    _ = r * c (Nr t r) := mul_comm _ _

lemma U_tendsto : Tendsto (fun r => (r * c (Nr t r)) ^ 3 * Real.exp (-(r ^ 2 / ((Nr t r : ℝ) + r))))
    atTop (𝓝 (√(t⁻¹ / Real.pi) ^ 3 * Real.exp (-t⁻¹))) :=
  ((rc_tendsto ht).pow 3).mul ((Real.continuous_exp.tendsto _).comp (e1_tendsto ht).neg)

lemma L_tendsto :
    Tendsto (fun r => (r * c (Nr t r)) ^ 3 * Real.exp (-(r ^ 2 / ((Nr t r : ℝ) + 1 - r))))
    atTop (𝓝 (√(t⁻¹ / Real.pi) ^ 3 * Real.exp (-t⁻¹))) :=
  ((rc_tendsto ht).pow 3).mul ((Real.continuous_exp.tendsto _).comp (e2_tendsto ht).neg)

lemma flim_eq : flim t = √(t⁻¹ / Real.pi) ^ 3 * Real.exp (-t⁻¹) := by
  unfold flim
  have hπ := Real.pi_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.div_rpow (by positivity) hπ.le, Real.inv_rpow ht.le, Real.rpow_neg hπ.le,
    Real.rpow_neg ht.le]
  norm_num
  ring

omit ht in
/-- Between the two Gaussians, once `1 ≤ r ≤ N`. -/
lemma Fx_between {x : Z3} (hN : eucl x ≤ (Nr t (eucl x) : ℝ)) (h1 : 1 ≤ eucl x) :
    (eucl x * c (Nr t (eucl x))) ^ 3 *
        Real.exp (-(eucl x ^ 2 / ((Nr t (eucl x) : ℝ) + 1 - eucl x))) ≤ Fx x t ∧
      Fx x t ≤ (eucl x * c (Nr t (eucl x))) ^ 3 *
        Real.exp (-(eucl x ^ 2 / ((Nr t (eucl x) : ℝ) + eucl x))) := by
  set r := eucl x with hr
  set N := Nr t r with hNdef
  have hFx : Fx x t = r ^ 3 * ax x N := rfl
  have hk : ∀ i, |(x i : ℝ)| ≤ r := abs_le_eucl x
  have hall : ∀ i, |x i| ≤ (N : ℤ) := fun i => int_abs_le ((hk i).trans hN)
  have hc0 := c_pos N
  have hr0 : 0 < r := by linarith
  have hsq : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 = r ^ 2 := by rw [hr, eucl_sq]
  rw [hFx]
  constructor
  · have hi : ∀ i, -(r ^ 2 / ((N : ℝ) + 1 - r)) * ((x i : ℝ) ^ 2 / r ^ 2) ≤
        -(x i : ℝ) ^ 2 / (N + 1 - |(x i : ℝ)|) := by
      intro i
      have hd : (0 : ℝ) < N + 1 - r := by linarith
      rw [neg_mul, neg_div, neg_le_neg_iff,
        show r ^ 2 / ((N : ℝ) + 1 - r) * ((x i : ℝ) ^ 2 / r ^ 2) = (x i : ℝ) ^ 2 / (N + 1 - r) by
          field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hd (by linarith [hk i])
    have hs : -(r ^ 2 / ((N : ℝ) + 1 - r)) ≤ -(x 0 : ℝ) ^ 2 / (N + 1 - |(x 0 : ℝ)|) +
        -(x 1 : ℝ) ^ 2 / (N + 1 - |(x 1 : ℝ)|) + -(x 2 : ℝ) ^ 2 / (N + 1 - |(x 2 : ℝ)|) := by
      have e : -(r ^ 2 / ((N : ℝ) + 1 - r)) = -(r ^ 2 / ((N : ℝ) + 1 - r)) * ((x 0 : ℝ) ^ 2 / r ^ 2) +
          -(r ^ 2 / ((N : ℝ) + 1 - r)) * ((x 1 : ℝ) ^ 2 / r ^ 2) +
          -(r ^ 2 / ((N : ℝ) + 1 - r)) * ((x 2 : ℝ) ^ 2 / r ^ 2) := by
        rw [← mul_add, ← mul_add, ← add_div, ← add_div, hsq, div_self (by positivity), mul_one]
      rw [e]; linarith [hi 0, hi 1, hi 2]
    calc (r * c N) ^ 3 * Real.exp (-(r ^ 2 / ((N : ℝ) + 1 - r)))
        = r ^ 3 * (c N ^ 3 * Real.exp (-(r ^ 2 / ((N : ℝ) + 1 - r)))) := by ring
      _ ≤ r ^ 3 * ax x N := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans ?_ (ax_lower hall)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
  · have hi : ∀ i, -(x i : ℝ) ^ 2 / (N + |(x i : ℝ)|) ≤
        -(r ^ 2 / ((N : ℝ) + r)) * ((x i : ℝ) ^ 2 / r ^ 2) := by
      intro i
      have hd : (0 : ℝ) < N + |(x i : ℝ)| := by linarith [abs_nonneg (x i : ℝ)]
      rw [neg_mul, neg_div, neg_le_neg_iff,
        show r ^ 2 / ((N : ℝ) + r) * ((x i : ℝ) ^ 2 / r ^ 2) = (x i : ℝ) ^ 2 / (N + r) by
          field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hd (by linarith [hk i])
    have hs : -(x 0 : ℝ) ^ 2 / (N + |(x 0 : ℝ)|) + -(x 1 : ℝ) ^ 2 / (N + |(x 1 : ℝ)|) +
        -(x 2 : ℝ) ^ 2 / (N + |(x 2 : ℝ)|) ≤ -(r ^ 2 / ((N : ℝ) + r)) := by
      have e : -(r ^ 2 / ((N : ℝ) + r)) = -(r ^ 2 / ((N : ℝ) + r)) * ((x 0 : ℝ) ^ 2 / r ^ 2) +
          -(r ^ 2 / ((N : ℝ) + r)) * ((x 1 : ℝ) ^ 2 / r ^ 2) +
          -(r ^ 2 / ((N : ℝ) + r)) * ((x 2 : ℝ) ^ 2 / r ^ 2) := by
        rw [← mul_add, ← mul_add, ← add_div, ← add_div, hsq, div_self (by positivity), mul_one]
      rw [e]; linarith [hi 0, hi 1, hi 2]
    calc r ^ 3 * ax x N ≤ r ^ 3 * (c N ^ 3 * Real.exp (-(r ^ 2 / ((N : ℝ) + r)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (ax_upper hall).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity))
      _ = (r * c N) ^ 3 * Real.exp (-(r ^ 2 / ((N : ℝ) + r))) := by ring

/-- **Pointwise limit.** `F_x(t) → (πt)^{−3/2} e^{−1/t}` as `|x| → ∞`. -/
theorem Fx_tendsto : Tendsto (fun x => Fx x t) (comap eucl atTop) (𝓝 (flim t)) := by
  have hc : Tendsto eucl (comap eucl atTop) atTop := tendsto_comap
  rw [flim_eq ht]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((L_tendsto ht).comp hc) ((U_tendsto ht).comp hc)
    ?_ ?_
  · filter_upwards [hc.eventually (eventually_N_ge ht)] with x ⟨hN, h1⟩
    exact (Fx_between hN h1).1
  · filter_upwards [hc.eventually (eventually_N_ge ht)] with x ⟨hN, h1⟩
    exact (Fx_between hN h1).2

end pointwise

/-! ### G. Dominated convergence: the tail theorem -/

/-- **Theorem F_lazy (limit form).** `|x| · Gz x → 1/π` as `|x| → ∞`. -/
theorem lazy_tail : Tendsto (fun x => eucl x * Gz x) (comap eucl atTop) (𝓝 (1 / Real.pi)) := by
  have hc : Tendsto eucl (comap eucl atTop) atTop := tendsto_comap
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := comap eucl atTop) (F := Fx) (f := flim) hdom
    (Eventually.of_forall (fun x => (Fx_measurable x).aestronglyMeasurable))
    (by
      filter_upwards [hc.eventually (eventually_gt_atTop 0)] with x hx
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
      rw [Real.norm_of_nonneg (Fx_nonneg x t)]
      exact Fx_le hx ht)
    hdom_integrable
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => Fx_tendsto ht))
  rw [integral_flim] at key
  refine key.congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with x hx
  exact integral_Fx hx

/-- **Theorem F_lazy (ε–R form, as run 933's F).** `|Gz x − (1/π)/|x|| ≤ ε/|x|` for `|x| ≥ R`. -/
theorem lazy_green_asymptotics :
    ∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x → |Gz x - (1 / Real.pi) / eucl x| ≤ ε / eucl x := by
  intro ε hε
  have h := (Metric.tendsto_nhds.1 lazy_tail) ε hε
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  refine ⟨max R 1, fun x hx => ?_⟩
  have h := hR (eucl x) (le_trans (le_max_left _ _) hx) x rfl
  rw [Real.dist_eq] at h
  have hpos : 0 < eucl x := by linarith [le_max_right R 1]
  have e : Gz x - 1 / Real.pi / eucl x = (eucl x * Gz x - 1 / Real.pi) / eucl x := by field_simp
  rw [e, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h.le hpos.le

end

end TopDown.Statics.Green.GreenTail
