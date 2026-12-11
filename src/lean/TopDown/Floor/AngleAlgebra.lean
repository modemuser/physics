import Mathlib

/-!
# The algebra of the observer's angle a tick (BOT-127, BOT-132, BOT-138, BOT-133) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-127, BOT-132, BOT-133, BOT-138
**Shows:**
- Part A (BOT-127). With `α + ω = 1` and `u = ω - α`: `α ω = (1 - u²)/4`; the form `α ω = ¼ (α/ω) (2ω)²`; the reciprocal `1/(α ω) = α/ω + 2 + ω/α`; `τ²/4 = α ω` for `τ = 2 √(α ω)`; `α ω = 1/(4 cosh² φ)` when `u = tanh φ`; `d tanh/dφ = 1 - u²`, so `du/dφ = 4 α ω`; and `α ω = 0` exactly when `u = 1` or `u = -1`.
- Part B (BOT-132, BOT-138). With `u± = (M ± Q)/(2r)`, `r ≠ 0`: `1 - u₊u₋ = (4r² - (M² - Q²))/(4r²)`, nothing exactly at `4r² = M² - Q²`; `1 - u₊u₋ = 2(α₊ω₋ + α₋ω₊)` and equals `1 - u'²` with `u' = √(M² - Q²)/(2r)`, in range (`0 < · ≤ 1`) when `4r² > M² - Q² ≥ 0`; the product of the mean shares is `(4 - (u₊ + u₋)²)/16`,.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Eight rope readers and a hostile second reader. Exploration: a lead or a question. The algebra is Lean (TopDown/Floor/AngleAlgebra); it rests on the far-field form put in (MAT-004, MAT-013) and on BOT-126, adopted and not derived.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.AngleAlgebra

/-! ## Part A: one table (BOT-127) -/

section A

variable {α ω : ℝ}

theorem prod_eq (h : α + ω = 1) : α * ω = (1 - (ω - α) ^ 2) / 4 := by
  have : α = 1 - ω := by linarith
  subst this; ring

theorem prod_clock_ruler (hω : ω ≠ 0) :
    α * ω = (1 / 4) * (α / ω) * (2 * ω) ^ 2 := by
  field_simp
  ring

theorem recip_form (hα : α ≠ 0) (hω : ω ≠ 0) (h : α + ω = 1) :
    1 / (α * ω) = α / ω + 2 + ω / α := by
  have : (α + ω) ^ 2 = 1 := by rw [h]; norm_num
  field_simp
  nlinarith [this]

theorem tau_sq (hα : 0 ≤ α) (hω : 0 ≤ ω) : (2 * Real.sqrt (α * ω)) ^ 2 / 4 = α * ω := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hα hω)]; ring

theorem prod_eq_zero_iff (h : α + ω = 1) : α * ω = 0 ↔ ω - α = 1 ∨ ω - α = -1 := by
  have : α = 1 - ω := by linarith
  subst this
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h1 | h1)
    · have : ω = 1 := by linarith
      subst this; ring
    · have : ω = 0 := by linarith
      subst this; ring

/-- With `u = tanh φ`, `α ω = 1/(4 cosh² φ)`. -/
theorem prod_cosh (φ : ℝ) (h : α + ω = 1) (hu : ω - α = Real.tanh φ) :
    α * ω = 1 / (4 * Real.cosh φ ^ 2) := by
  rw [prod_eq h, hu, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have := Real.cosh_sq φ
  field_simp
  nlinarith [Real.cosh_sq φ]

/-- `d tanh/dφ = 1 - tanh² φ`: so `du/dφ = 1 - u² = 4 α ω`. -/
theorem du_dphi (φ : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh φ ^ 2) φ := by
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have h := (Real.hasDerivAt_sinh φ).div (Real.hasDerivAt_cosh φ) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [e]
  convert h using 1
  show 1 - (Real.sinh φ / Real.cosh φ) ^ 2 = _
  field_simp

theorem du_dphi_eq_four_prod (φ : ℝ) (h : α + ω = 1) (hu : ω - α = Real.tanh φ) :
    1 - Real.tanh φ ^ 2 = 4 * (α * ω) := by
  rw [prod_eq h, hu]; ring

end A

/-! ## Part B: two tables (BOT-132, BOT-138) -/

section B

variable {M Q r : ℝ}

/-- The far-field numbers. -/
noncomputable def up (M Q r : ℝ) : ℝ := (M + Q) / (2 * r)
noncomputable def um (M Q r : ℝ) : ℝ := (M - Q) / (2 * r)

theorem factor (hr : r ≠ 0) :
    1 - up M Q r * um M Q r = (4 * r ^ 2 - (M ^ 2 - Q ^ 2)) / (4 * r ^ 2) := by
  unfold up um
  field_simp
  ring

theorem factor_zero_iff (hr : r ≠ 0) :
    1 - up M Q r * um M Q r = 0 ↔ 4 * r ^ 2 = M ^ 2 - Q ^ 2 := by
  rw [factor hr]
  have : (4 * r ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h this
  · intro h; left; linarith

/-- Per-table reading: tick share of a table `(1 - u)/2`, bit share `(1 + u)/2`. -/
theorem per_table (ua ub : ℝ) :
    1 - ua * ub = 2 * (((1 - ua) / 2) * ((1 + ub) / 2) + ((1 - ub) / 2) * ((1 + ua) / 2)) := by
  ring

/-- It is the one-table product of strength `√(M² - Q²)`. -/
theorem per_table_as_one (hr : r ≠ 0) (hMQ : 0 ≤ M ^ 2 - Q ^ 2) :
    1 - up M Q r * um M Q r = 1 - (Real.sqrt (M ^ 2 - Q ^ 2) / (2 * r)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt hMQ]
  unfold up um
  field_simp
  ring

/-- Outside the horizon the per-table product is in range: `0 < · ≤ 1`. -/
theorem per_table_in_range (hr : r ≠ 0) (hMQ : 0 ≤ M ^ 2 - Q ^ 2)
    (hout : M ^ 2 - Q ^ 2 < 4 * r ^ 2) :
    0 < 1 - up M Q r * um M Q r ∧ 1 - up M Q r * um M Q r ≤ 1 := by
  rw [factor hr]
  have h4 : 0 < 4 * r ^ 2 := by positivity
  constructor
  · apply div_pos <;> linarith
  · rw [div_le_one h4]; linarith

/-- Inside the horizon (`4r² < M² - Q²`) the per-table product is below nothing. -/
theorem per_table_inside (hr : r ≠ 0) (hin : 4 * r ^ 2 < M ^ 2 - Q ^ 2) :
    1 - up M Q r * um M Q r < 0 := by
  rw [factor hr]
  have h4 : 0 < 4 * r ^ 2 := by positivity
  apply div_neg_of_neg_of_pos <;> linarith

/-- Mean-share product form. -/
theorem mean_product :
    (1 - ((up M Q r + um M Q r) / 2) ^ 2) / 4 = (4 - (up M Q r + um M Q r) ^ 2) / 16 := by
  ring

theorem mean_sum (hr : r ≠ 0) : up M Q r + um M Q r = M / r := by
  unfold up um; field_simp; ring

theorem mean_zero_iff (hr : 0 < r) (hM : 0 < M) :
    4 - (up M Q r + um M Q r) ^ 2 = 0 ↔ 2 * r = M := by
  rw [mean_sum hr.ne']
  constructor
  · intro h
    have h1 : (M / r) ^ 2 = 4 := by linarith
    have hpos : 0 < M / r := div_pos hM hr
    have : M / r = 2 := by nlinarith
    field_simp at this; linarith
  · intro h
    have : M / r = 2 := by field_simp; linarith
    rw [this]; norm_num

theorem mean_neg_iff (hr : 0 < r) (hM : 0 < M) :
    4 - (up M Q r + um M Q r) ^ 2 < 0 ↔ 2 * r < M := by
  rw [mean_sum hr.ne']
  have hpos : 0 < M / r := div_pos hM hr
  constructor
  · intro h
    have : 2 < M / r := by nlinarith
    rw [lt_div_iff₀ hr] at this; linarith
  · intro h
    have : 2 < M / r := by rw [lt_div_iff₀ hr]; linarith
    nlinarith

/-- The plus table's tick share is below nothing exactly when `2r < M + Q` . -/
theorem plus_tick_neg_iff (hr : 0 < r) :
    (1 - up M Q r) / 2 < 0 ↔ 2 * r < M + Q := by
  unfold up
  have : 0 < 2 * r := by linarith
  constructor
  · intro h
    have h1 : 1 < (M + Q) / (2 * r) := by linarith
    rwa [lt_div_iff₀ this, one_mul] at h1
  · intro h
    have h1 : 1 < (M + Q) / (2 * r) := by rwa [lt_div_iff₀ this, one_mul]
    linarith

/-- The interval is real: for `0 < Q < M` the horizon radius `√(M² - Q²)/2` lies below
`(M + Q)/2`, and also below `M/2`. -/
theorem horizon_below_plus (hQ : 0 < Q) (hM : Q < M) :
    Real.sqrt (M ^ 2 - Q ^ 2) / 2 < (M + Q) / 2 := by
  have : Real.sqrt (M ^ 2 - Q ^ 2) < M + Q := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

theorem horizon_below_mean (hQ : 0 < Q) (hM : Q < M) :
    Real.sqrt (M ^ 2 - Q ^ 2) / 2 < M / 2 := by
  have : Real.sqrt (M ^ 2 - Q ^ 2) < M := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- The mean between the two radii is also in order: `M/2 < (M + Q)/2`. -/
theorem mean_below_plus (hQ : 0 < Q) : M / 2 < (M + Q) / 2 := by linarith

end B

/-! ## Part C: the circle (BOT-133) -/

section C

theorem dalpha_dpsi (ψ : ℝ) :
    HasDerivAt (fun x => Real.cos x ^ 2) (-2 * Real.cos ψ * Real.sin ψ) ψ := by
  have h := (Real.hasDerivAt_cos ψ).pow 2
  convert h using 1
  push_cast
  ring

theorem du_dpsi (ψ : ℝ) :
    HasDerivAt (fun x => Real.sin x ^ 2 - Real.cos x ^ 2)
      (4 * Real.cos ψ * Real.sin ψ) ψ := by
  have h := ((Real.hasDerivAt_sin ψ).pow 2).sub ((Real.hasDerivAt_cos ψ).pow 2)
  convert h using 1
  push_cast
  ring

/-- On the quarter circle (`cos ψ, sin ψ ≥ 0`), `cos ψ sin ψ = √(α ω)` with `α = cos² ψ`,
`ω = sin² ψ`. -/
theorem cos_sin_eq_sqrt (ψ : ℝ) (hc : 0 ≤ Real.cos ψ) (hs : 0 ≤ Real.sin ψ) :
    Real.cos ψ * Real.sin ψ = Real.sqrt (Real.cos ψ ^ 2 * Real.sin ψ ^ 2) := by
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hc hs)]

theorem dalpha_dpsi_sqrt (ψ : ℝ) (hc : 0 ≤ Real.cos ψ) (hs : 0 ≤ Real.sin ψ) :
    HasDerivAt (fun x => Real.cos x ^ 2)
      (-2 * Real.sqrt (Real.cos ψ ^ 2 * Real.sin ψ ^ 2)) ψ := by
  have := dalpha_dpsi ψ
  rw [← cos_sin_eq_sqrt ψ hc hs]
  convert this using 1; ring

theorem du_dpsi_sqrt (ψ : ℝ) (hc : 0 ≤ Real.cos ψ) (hs : 0 ≤ Real.sin ψ) :
    HasDerivAt (fun x => Real.sin x ^ 2 - Real.cos x ^ 2)
      (4 * Real.sqrt (Real.cos ψ ^ 2 * Real.sin ψ ^ 2)) ψ := by
  have := du_dpsi ψ
  rw [← cos_sin_eq_sqrt ψ hc hs]
  convert this using 1; ring

end C

end TopDown.Floor.AngleAlgebra
