import Mathlib
import TopDown.Floor.Twist
import TopDown.Floor.AngleAlgebra
import TopDown.Horizon.QuarterTurn
import TopDown.Horizon.UnruhWeight
import TopDown.Body.TurnFromBounce

/-!
# The identities behind four leads on the quarter turn (BOT-243, BOT-244, BOT-245, BOT-246) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-241, BOT-243, BOT-244, BOT-245, BOT-246
**Shows:**
- Part 1 (BOT-245). With `u = tanh φ`: the point `(2√(αω), ω − α)` is `(sech φ, tanh φ)` (`root_is_sech`, `field_is_tanh`) and lies on the circle of radius one (`on_circle`). Its angle is the Gudermannian `gd φ = 2·arctan(tanh(φ/2))`: `cos (gd φ) = sech φ`, `sin (gd φ) = tanh φ` (`cos_gd`, `sin_gd`).
- Part 2 (BOT-245). `d/dφ gd φ = sech φ` (`hasDerivAt_gd`) and `d/dφ (tanh φ)/4 = αω` (`hasDerivAt_tanh_quarter`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Our thought and the lead's reading; not tested beyond the algebra. The identities are now proven (BOT-242, TopDown/Horizon/QuarterTurn).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.QuarterCircle

open Complex

/-! ## Part 1: the circle and the Gudermannian angle -/

theorem continuous_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

/-- The Gudermannian function `gd φ = 2·arctan(tanh(φ/2))`. -/
noncomputable def gd (φ : ℝ) : ℝ := 2 * Real.arctan (Real.tanh (φ / 2))

/-- The root `2√(αω)` of the shares at the field `u`. -/
noncomputable def root (u : ℝ) : ℝ := 2 * Real.sqrt (TopDown.Floor.Twist.α u * TopDown.Floor.Twist.ω u)

theorem prod_eq (u : ℝ) : TopDown.Floor.Twist.α u * TopDown.Floor.Twist.ω u = (1 - u ^ 2) / 4 := by
  unfold TopDown.Floor.Twist.α TopDown.Floor.Twist.ω; ring

theorem prod_tanh (φ : ℝ) :
    TopDown.Floor.Twist.α (Real.tanh φ) * TopDown.Floor.Twist.ω (Real.tanh φ) = 1 / (4 * Real.cosh φ ^ 2) := by
  rw [prod_eq, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have := Real.cosh_sq φ
  field_simp
  nlinarith [Real.cosh_sq φ]

/-- **(1a)** The root `2√(αω)` is `sech φ`. -/
theorem root_is_sech (φ : ℝ) : root (Real.tanh φ) = 1 / Real.cosh φ := by
  unfold root
  rw [prod_tanh]
  have hc : 0 < Real.cosh φ := Real.cosh_pos φ
  have : 1 / (4 * Real.cosh φ ^ 2) = (1 / (2 * Real.cosh φ)) ^ 2 := by
    field_simp; ring
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

/-- **(1b)** `ω − α` is `tanh φ`. -/
theorem field_is_tanh (u : ℝ) : TopDown.Floor.Twist.ω u - TopDown.Floor.Twist.α u = u := by
  unfold TopDown.Floor.Twist.α TopDown.Floor.Twist.ω; ring

/-- **(1c)** The point `(2√(αω), ω − α)` lies on the circle of radius one. -/
theorem on_circle (φ : ℝ) :
    root (Real.tanh φ) ^ 2 +
      (TopDown.Floor.Twist.ω (Real.tanh φ) - TopDown.Floor.Twist.α (Real.tanh φ)) ^ 2 = 1 := by
  rw [root_is_sech, field_is_tanh, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  field_simp
  nlinarith [Real.cosh_sq φ]

theorem one_add_t_sq (φ : ℝ) :
    1 + Real.tanh (φ / 2) ^ 2 = Real.cosh φ * (1 - Real.tanh (φ / 2) ^ 2) := by
  have hc : Real.cosh (φ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Real.cosh φ = Real.cosh (φ / 2) ^ 2 + Real.sinh (φ / 2) ^ 2 := by
    have := Real.cosh_two_mul (φ / 2); rwa [show 2 * (φ / 2) = φ by ring] at this
  rw [e, Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [Real.cosh_sq (φ / 2)]

theorem one_sub_t_sq_pos (φ : ℝ) : 0 < 1 - Real.tanh (φ / 2) ^ 2 := by
  have h1 := Real.neg_one_lt_tanh (φ / 2)
  have h2 := Real.tanh_lt_one (φ / 2)
  nlinarith

/-- **(1d)** `cos (gd φ) = sech φ`. -/
theorem cos_gd (φ : ℝ) : Real.cos (gd φ) = 1 / Real.cosh φ := by
  unfold gd
  set t := Real.tanh (φ / 2) with ht
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have h := one_add_t_sq φ
  have hp := one_sub_t_sq_pos φ
  rw [← ht] at h hp
  have hc : 0 < Real.cosh φ := Real.cosh_pos φ
  have h1 : 0 < 1 + t ^ 2 := by positivity
  field_simp
  nlinarith

/-- **(1e)** `sin (gd φ) = tanh φ`. -/
theorem sin_gd (φ : ℝ) : Real.sin (gd φ) = Real.tanh φ := by
  unfold gd
  set t := Real.tanh (φ / 2) with ht
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1.le
  have hs0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 h1
  have e : 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2)) = 2 * t / (1 + t ^ 2) := by
    field_simp; rw [hs]
  rw [e]
  have hc : Real.cosh (φ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsh : Real.sinh φ = 2 * Real.sinh (φ / 2) * Real.cosh (φ / 2) := by
    have := Real.sinh_two_mul (φ / 2); rwa [show 2 * (φ / 2) = φ by ring] at this
  have hch : Real.cosh φ = Real.cosh (φ / 2) ^ 2 + Real.sinh (φ / 2) ^ 2 := by
    have := Real.cosh_two_mul (φ / 2); rwa [show 2 * (φ / 2) = φ by ring] at this
  rw [Real.tanh_eq_sinh_div_cosh φ, hsh, hch, ht, Real.tanh_eq_sinh_div_cosh]
  have hc2 : 0 < Real.cosh (φ / 2) ^ 2 + Real.sinh (φ / 2) ^ 2 := by positivity
  field_simp

theorem gd_zero : gd 0 = 0 := by simp [gd]

theorem gd_lt (φ : ℝ) : gd φ < Real.pi / 2 := by
  unfold gd
  have : Real.arctan (Real.tanh (φ / 2)) < Real.arctan 1 :=
    Real.arctan_strictMono (Real.tanh_lt_one _)
  rw [Real.arctan_one] at this
  linarith

theorem neg_lt_gd (φ : ℝ) : -(Real.pi / 2) < gd φ := by
  unfold gd
  have : Real.arctan (-1) < Real.arctan (Real.tanh (φ / 2)) :=
    Real.arctan_strictMono (Real.neg_one_lt_tanh _)
  rw [Real.arctan_neg, Real.arctan_one] at this
  linarith

theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp x := Real.exp_pos x
  rw [h]
  field_simp
  nlinarith [hx]

theorem tanh_tendsto : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(2 * x))) Filter.atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    exact this.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub h1).div (tendsto_const_nhds.add h1) (by norm_num)
  rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at h2
  exact h2.congr (fun x => (tanh_eq_exp x).symm)

/-- **(1f)** `gd φ → π/2` as `φ → ∞`: with `gd φ < π/2` (`gd_lt`), `π/2` is the supremum. -/
theorem gd_tendsto : Filter.Tendsto gd Filter.atTop (nhds (Real.pi / 2)) := by
  have h1 : Filter.Tendsto (fun φ : ℝ => Real.tanh (φ / 2)) Filter.atTop (nhds 1) :=
    tanh_tendsto.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h2 := (Real.continuous_arctan.tendsto 1).comp h1
  rw [Real.arctan_one] at h2
  have h3 := h2.const_mul 2
  have e : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [e] at h3
  exact h3

/-! ## Part 2: the sums over the rapidity -/

theorem hasDerivAt_tanh_half (φ : ℝ) :
    HasDerivAt (fun x => Real.tanh (x / 2)) ((1 - Real.tanh (φ / 2) ^ 2) / 2) φ := by
  have h := (TopDown.Floor.AngleAlgebra.du_dphi (φ / 2)).comp φ ((hasDerivAt_id φ).div_const 2)
  exact h.congr_deriv (by ring)

/-- **(2a)** `d/dφ gd φ = sech φ`. -/
theorem hasDerivAt_gd (φ : ℝ) : HasDerivAt gd (1 / Real.cosh φ) φ := by
  have h := ((hasDerivAt_tanh_half φ).arctan).const_mul 2
  have e : 2 * (1 / (1 + Real.tanh (φ / 2) ^ 2) * ((1 - Real.tanh (φ / 2) ^ 2) / 2)) =
      1 / Real.cosh φ := by
    have h1 := one_add_t_sq φ
    have hp := one_sub_t_sq_pos φ
    have hc : 0 < Real.cosh φ := Real.cosh_pos φ
    have h2 : 0 < 1 + Real.tanh (φ / 2) ^ 2 := by positivity
    field_simp
    nlinarith
  rw [e] at h
  exact h

/-- **(2b)** `d/dφ (tanh φ)/4 = αω` (at `u = tanh φ`). -/
theorem hasDerivAt_tanh_quarter (φ : ℝ) :
    HasDerivAt (fun x => Real.tanh x / 4)
      (TopDown.Floor.Twist.α (Real.tanh φ) * TopDown.Floor.Twist.ω (Real.tanh φ)) φ := by
  have h := (TopDown.Floor.AngleAlgebra.du_dphi φ).div_const 4
  rw [prod_eq]
  exact h.congr_deriv (by ring)

theorem hasDerivAt_tanh_quarter' (φ : ℝ) :
    HasDerivAt (fun x => Real.tanh x / 4) (1 / (4 * Real.cosh φ ^ 2)) φ := by
  rw [← prod_tanh]; exact hasDerivAt_tanh_quarter φ

/-- **(2c)** The root summed over the rapidity from `0` to `b` is `gd b`. -/
theorem integral_root (b : ℝ) :
    ∫ x in (0 : ℝ)..b, root (Real.tanh x) = gd b := by
  have : ∀ x, root (Real.tanh x) = 1 / Real.cosh x := root_is_sech
  simp_rw [this]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_gd x)
    (by
      apply Continuous.intervalIntegrable
      exact continuous_const.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')),
    gd_zero, sub_zero]

/-- **(2d)** Over the whole fall the root sums to `π/2`: `∫₀^b → π/2` as `b → ∞`. -/
theorem integral_root_tendsto :
    Filter.Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, root (Real.tanh x)) Filter.atTop
      (nhds (Real.pi / 2)) := by
  simp_rw [integral_root]; exact gd_tendsto

/-- **(2e)** The product summed over the rapidity from `0` to `b` is `(tanh b)/4`. -/
theorem integral_prod (b : ℝ) :
    ∫ x in (0 : ℝ)..b, TopDown.Floor.Twist.α (Real.tanh x) * TopDown.Floor.Twist.ω (Real.tanh x) =
      Real.tanh b / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_tanh_quarter x)
    (by
      have : (fun x => TopDown.Floor.Twist.α (Real.tanh x) * TopDown.Floor.Twist.ω (Real.tanh x)) =
          fun x => (1 - Real.tanh x ^ 2) / 4 := by funext x; exact prod_eq _
      rw [this]
      apply Continuous.intervalIntegrable
      exact (continuous_const.sub (continuous_tanh.pow 2)).div_const 4)]
  simp

/-- **(2f)** Over the whole fall the product sums to `1/4`. -/
theorem integral_prod_tendsto :
    Filter.Tendsto
      (fun b : ℝ => ∫ x in (0 : ℝ)..b,
        TopDown.Floor.Twist.α (Real.tanh x) * TopDown.Floor.Twist.ω (Real.tanh x))
      Filter.atTop (nhds (1 / 4)) := by
  simp_rw [integral_prod]
  have := tanh_tendsto.div_const 4
  exact this

/-- **(2g)** Per step of the field `u`, from `0` to `1`, the product sums to `1/6`. -/
theorem integral_prod_field :
    ∫ u in (0 : ℝ)..1, TopDown.Floor.Twist.α u * TopDown.Floor.Twist.ω u = 1 / 6 := by
  simp_rw [prod_eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [integral_pow]
  norm_num

/-! ## Part 3: the roots on the circle and the quarter-turn phase -/

/-- **(3a)** With `√α = cos ψ`, `√ω = sin ψ` and `u = tanh φ`: `tan ψ = e^φ`. -/
theorem tan_psi (φ ψ : ℝ) (hc : Real.cos ψ = Real.sqrt (TopDown.Floor.Twist.α (Real.tanh φ)))
    (hs : Real.sin ψ = Real.sqrt (TopDown.Floor.Twist.ω (Real.tanh φ))) :
    Real.sin ψ / Real.cos ψ = Real.exp φ := by
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have hα : 0 < TopDown.Floor.Twist.α (Real.tanh φ) := by
    unfold TopDown.Floor.Twist.α; linarith [Real.tanh_lt_one φ]
  have hω : 0 < TopDown.Floor.Twist.ω (Real.tanh φ) := by
    unfold TopDown.Floor.Twist.ω; linarith [Real.neg_one_lt_tanh φ]
  rw [hc, hs, ← Real.sqrt_div hω.le]
  have h : TopDown.Floor.Twist.ω (Real.tanh φ) / TopDown.Floor.Twist.α (Real.tanh φ) = Real.exp φ ^ 2 := by
    unfold TopDown.Floor.Twist.α TopDown.Floor.Twist.ω
    rw [Real.tanh_eq_sinh_div_cosh]
    have e1 : Real.exp φ = Real.cosh φ + Real.sinh φ := by rw [← Real.cosh_add_sinh]
    have e2 : Real.exp φ * Real.exp (-φ) = 1 := by rw [← Real.exp_add]; simp
    have e3 : Real.exp (-φ) = Real.cosh φ - Real.sinh φ := by
      rw [← Real.cosh_add_sinh, Real.cosh_neg, Real.sinh_neg]; ring
    have hne : Real.cosh φ - Real.sinh φ ≠ 0 := by
      rw [← e3]; exact (Real.exp_pos _).ne'
    have hne2 : Real.cosh φ - Real.sinh φ ≠ 0 := hne
    rw [e1]
    have : (Real.cosh φ + Real.sinh φ) * (Real.cosh φ - Real.sinh φ) = 1 := by
      rw [← e1, ← e3]; exact e2
    field_simp
    nlinarith [this]
  rw [h, Real.sqrt_sq (Real.exp_pos φ).le]

open TopDown.Horizon.QuarterTurn in
/-- **(3b)** The quarter turn multiplies `e^φ` by `i`; so with `tan ψ = b/a = e^φ`, keeping `a`
and turning `b` to `i·b` is `tan ψ = e^(shift φ)`. -/
theorem shift_is_i_on_root (φ : ℂ) (a b : ℂ) (h : b / a = Complex.exp φ) :
    (Complex.I * b) / a = Complex.exp (shift φ) := by
  rw [exp_shift, ← h]; ring

open TopDown.Horizon.QuarterTurn in
/-- **(3c)** Read with plain squares, `√α ↦ a`, `√ω ↦ b ↦ i·b`: the new shares, the plain squares
over their sum, are exactly the mirrored shares of `QuarterTurn.shares_shift`. Needs
`u = tanh φ ≠ 0`. -/
theorem plain_squares_give_mirror (φ : ℂ) (hu : tanh φ ≠ 0) (a b : ℂ)
    (ha : a ^ 2 = aC (tanh φ)) (hb : b ^ 2 = wC (tanh φ)) :
    a ^ 2 / (a ^ 2 + (Complex.I * b) ^ 2) = aC (tanh (shift φ)) ∧
      (Complex.I * b) ^ 2 / (a ^ 2 + (Complex.I * b) ^ 2) = wC (tanh (shift φ)) := by
  have hsum : a ^ 2 + (Complex.I * b) ^ 2 = -tanh φ := by
    have : (Complex.I * b) ^ 2 = -(b ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [this, ha, hb]; unfold aC wC; ring
  have hs := shares_shift φ hu
  rw [hsum, hs.1, hs.2]
  have hI : (Complex.I * b) ^ 2 = -(b ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI, ha, hb]
  constructor <;> field_simp

/-- **(3d)** Read with sizes squared, nothing changes: `|i·b|² = |b|²`, so the shares
`|a|²/(|a|²+|b|²)`, `|b|²/(|a|²+|b|²)` are the same before and after. -/
theorem sizes_squared_unchanged (a b : ℂ) :
    Complex.normSq a / (Complex.normSq a + Complex.normSq (Complex.I * b)) =
        Complex.normSq a / (Complex.normSq a + Complex.normSq b) ∧
      Complex.normSq (Complex.I * b) / (Complex.normSq a + Complex.normSq (Complex.I * b)) =
        Complex.normSq b / (Complex.normSq a + Complex.normSq b) := by
  simp [Complex.normSq_mul]

/-! ## Part 4: the reader's half turn is the quarter turn, if `η = 2φ` -/

open TopDown.Horizon.QuarterTurn

/-- **(4a)** (READING PUT IN: `η = 2φ`, the clock `α/ω = e^(−2φ)` is the reader's pitch `e^(−η)`.)
The reader's reading at `η = 2φ` is `exp(−i·a·clock)`. Needs `cosh φ ≠ 0`. -/
theorem reading_is_clock (a : ℝ) (φ η : ℂ) (hη : η = 2 * φ) (hc : cosh φ ≠ 0) :
    TopDown.Horizon.UnruhWeight.reading a 1 η = Complex.exp (-Complex.I * a * clockC (tanh φ)) := by
  unfold TopDown.Horizon.UnruhWeight.reading
  rw [clock_eq_exp φ hc, hη]
  congr 2
  simp only [Complex.ofReal_one]
  ring_nf

/-- **(4b)** (`η = 2φ` as hypothesis.) `UnruhWeight.reading_half_turn`'s half turn `η → η + iπ`
is `QuarterTurn.shift` on `φ`: for real `φ`, `η' = 2·shift φ = η + iπ`, and the reading at `η'` is
the conjugate of the reading at `η`. -/
theorem half_turn_is_shift (a φ : ℝ) :
    TopDown.Horizon.UnruhWeight.reading a 1 (2 * shift (φ : ℂ)) =
      (starRingEnd ℂ) (TopDown.Horizon.UnruhWeight.reading a 1 ((2 * φ : ℝ) : ℂ)) := by
  have h := TopDown.Horizon.UnruhWeight.reading_half_turn a 1 (2 * φ) one_ne_zero
  have e : 2 * shift (φ : ℂ) = ((2 * φ : ℝ) : ℂ) + ((Real.pi / 1 : ℝ) : ℂ) * Complex.I := by
    unfold shift; push_cast; ring
  rw [e]; exact h

/-- **(4c)** The same through the clock (`η = 2φ`): for real `φ ≠ 0` the shift sends the clock
to minus itself (`QuarterTurn.clock_shift`) and the reading `exp(−i·a·clock)` to its conjugate.
Both of `UnruhWeight` and of `QuarterTurn` say this about `η = 2φ`. -/
theorem quarter_turn_conj_reading (a φ : ℝ) (hφ : φ ≠ 0) :
    clockC (tanh (shift (φ : ℂ))) = -clockC (tanh (φ : ℂ)) ∧
      Complex.exp (-Complex.I * a * clockC (tanh (shift (φ : ℂ)))) =
        (starRingEnd ℂ) (Complex.exp (-Complex.I * a * clockC (tanh (φ : ℂ)))) := by
  have hcosh : cosh (φ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos φ).ne'
  have hsinh : sinh (φ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_ne_zero.2 hφ)
  have h1 := clock_shift (φ : ℂ) hcosh hsinh
  refine ⟨h1, ?_⟩
  rw [h1, clock_eq_exp _ hcosh, ← Complex.exp_conj]
  congr 1
  have hr : Complex.exp (-(2 * (φ : ℂ))) = ((Real.exp (-(2 * φ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hr]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ## Part 5: the smallest horizon's coin is the swap times `−i` -/

open TopDown.Body.TurnFromBounce in
/-- The body's coin at the turn `θ`: `TurnFromBounce`'s `alike (cos θ) (−i sin θ)`. -/
noncomputable def coin (θ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  alike (Complex.cos θ) (-(Complex.I * Complex.sin θ))

open TopDown.Body.TurnFromBounce in
/-- **(5a)** At a quarter turn the coin is `−i` times the bounce (the swap). -/
theorem coin_quarter_matrix :
    coin ((Real.pi / 2 : ℝ) : ℂ) = (-Complex.I) • (bounce : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold coin
  have hc : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  rw [hc, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alike, bounce]

/-- **(5b)** The coin at `θ = π/2` sends `(A, B)` to `−i(B, A)`: the swap of the two amounts,
then the common quarter turn `−i`. -/
theorem coin_quarter (A B : ℂ) :
    (coin ((Real.pi / 2 : ℝ) : ℂ)).mulVec ![A, B] = ![-Complex.I * B, -Complex.I * A] := by
  rw [coin_quarter_matrix]
  ext i
  fin_cases i <;> simp [TopDown.Body.TurnFromBounce.bounce, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The swap composed with the common quarter turn `−i`, as a matrix. -/
noncomputable def coinQ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]

theorem coin_is_coinQ : coin ((Real.pi / 2 : ℝ) : ℂ) = coinQ := by
  rw [coin_quarter_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coinQ, TopDown.Body.TurnFromBounce.bounce]

/-- **(5c)** Order: the coin at `π/2` squared is minus the identity... -/
theorem coinQ_sq : coinQ * coinQ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coinQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- ...so its fourth power is the identity: order four on vectors. -/
theorem coinQ_four : coinQ ^ 4 = 1 := by
  have : coinQ ^ 4 = (coinQ * coinQ) * (coinQ * coinQ) := by simp [pow_succ, mul_assoc]
  rw [this, coinQ_sq]; simp

theorem coinQ_ne_one : coinQ ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [coinQ] at this

theorem coinQ_sq_ne_one : coinQ * coinQ ≠ 1 := by
  rw [coinQ_sq]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this
  norm_num at this

/-- The exact order is four: not one, not two (and four is the identity). Up to a common phase
(here `−1`) the order is two: `coinQ² = −1` is a scalar. -/
theorem coinQ_order_four : coinQ ^ 4 = 1 ∧ coinQ ≠ 1 ∧ coinQ * coinQ ≠ 1 ∧ ∃ c : ℂ, coinQ * coinQ = c • 1 :=
  ⟨coinQ_four, coinQ_ne_one, coinQ_sq_ne_one, ⟨-1, by rw [coinQ_sq]; simp⟩⟩

/-- **(5d)** The shift sends `(cosh φ, sinh φ)` to `+i(sinh φ, cosh φ)`: the same swap, with the
common `+i` (from `QuarterTurn.cosh_shift`, `sinh_shift`). -/
theorem shift_pair (φ : ℂ) :
    ![cosh (shift φ), sinh (shift φ)] = ![Complex.I * sinh φ, Complex.I * cosh φ] := by
  rw [cosh_shift, sinh_shift]

/-- The coin's map is minus the shift's: for any `(A, B)`, the coin sends it to `−i(B, A)`, the
shift's pair map to `+i(B, A)`. The sign of the common quarter turn is the only difference between the two formulas; this theorem is about the coin alone, and the shift acts only on the pair `(cosh φ, sinh φ)`. -/
theorem coin_is_minus_shift (A B : ℂ) :
    (coin ((Real.pi / 2 : ℝ) : ℂ)).mulVec ![A, B] = -![Complex.I * B, Complex.I * A] := by
  rw [coin_quarter]
  ext i; fin_cases i <;> simp

end TopDown.Horizon.QuarterCircle
