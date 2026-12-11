import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild

/-!
# The classical tests of gravity from the two working rules

**Records:** CRY-083, CRY-084, CRY-085, CRY-086, CRY-087, CRY-736
**Shows:**
- `newton_inverse_square`: `d/dρ N(M/ρ) = 4M/(2ρ+M)²` and `d/dρ ln N(M/ρ) = 4M/(4ρ²-M²)`, and `0 ≤ 4M/(4ρ²-M²) - M/ρ² ≤ M³/(3ρ⁴)`: the acceleration `-∇ ln N` of a slow body at rest is Newton's `-M/ρ²` to leading order, with an explicit remainder.
- `redshift_ratio`: `N(M/r₁)/N(M/r₂)` exactly, `≤ 1`, and `|N₁/N₂ - (1 - M(1/r₁ - 1/r₂))| ≤ (M/r₁)²`.
- `light_bends_twice_newton`: `C = N · (1/ψ²)` exactly, each factor `1 - U` to first order (clock `U²/2`, ruler `U²`), so `n = 1/C = 1 + 2U + O(U²)` with `|n-(1+2U)| ≤ 4U²`; the transverse gradient of `kM/√(x²+b²)` and the improper integral `∫_ℝ k M b/(x²+b²)^{3/2} dx = 2kM/b`, so the deflection is `4M/b` for `k = 2`.
- `shapiro_delay`: `∫_{x₁}^{x₂} (1 + kM/√(x²+b²)) dx = (x₂-x₁) + kM ln((x₂+r₂)/(x₁+r₁))`, `r_i = √(x_i²+b²)`; `k = 2` for the model's index.
- `ppn_beta_gamma_one`: `|N²-(1-2U+2U²)| ≤ 2U³`, `|ψ⁴-(1+2U)| ≤ 3U²`, and `β = γ = 1` are the only coefficients for which such bounds hold on `[0,1]`.
**Does not show:**
- That a slow body's acceleration is `-∇ ln N` and that light follows the ray of index `1/C` (geodesic motion, Fermat's principle) are taken as the meaning of "clock" and "light speed", not proven; the deflection and delay are first order in `M` along the straight path (no second-order terms, no exact orbit, no.
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.GravityTests

open Physics.Gravity.TwoRulesGiveSchwarzschild
open Filter Topology MeasureTheory

/-! ## 1. Newton -/

/-- `M/r` solves Laplace's equation in three dimensions away from the origin:
`f'' + (2/r) f' = 0` for `f = M/r`, as derivative statements. -/
theorem harmonic_radial (M r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => M / s) (-M / r ^ 2) r ∧
    HasDerivAt (fun s : ℝ => -M / s ^ 2) (2 * M / r ^ 3) r ∧
    2 * M / r ^ 3 + 2 / r * (-M / r ^ 2) = 0 := by
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun s : ℝ => M / s) ((0 * r - M * 1) / r ^ 2) r :=
      (hasDerivAt_const r M).div (hasDerivAt_id' r) hr0
    refine h.congr_deriv ?_
    ring
  · have h : HasDerivAt (fun s : ℝ => -M / s ^ 2) ((0 * r ^ 2 - (-M) * (2 * r ^ (2 - 1))) / (r ^ 2) ^ 2) r :=
      (hasDerivAt_const r (-M)).div (hasDerivAt_pow 2 r) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  · field_simp; ring

theorem hasDerivAt_N_radial (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => N (M / r)) (4 * M / (2 * ρ + M) ^ 2) ρ := by
  have hd : 2 * ρ + M ≠ 0 := by positivity
  have h : HasDerivAt (fun r : ℝ => (2 * r - M) / (2 * r + M))
      ((2 * 1 * (2 * ρ + M) - (2 * ρ - M) * (2 * 1)) / (2 * ρ + M) ^ 2) ρ :=
    (((hasDerivAt_id' ρ).const_mul 2).sub_const M).div (((hasDerivAt_id' ρ).const_mul 2).add_const M) hd
  have h2 := h.congr_of_eventuallyEq (f₁ := fun r : ℝ => N (M / r)) (by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    have hr' : 0 < r := hr
    have : -2 < M / r := by have : 0 ≤ M / r := by positivity
                            linarith
    have : 2 * r + M ≠ 0 := by positivity
    rw [N_form (by assumption)]
    field_simp)
  refine h2.congr_deriv ?_
  ring

theorem hasDerivAt_logN_radial (M ρ : ℝ) (hM : 0 ≤ M) (hMρ : M < 2 * ρ) (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => Real.log (N (M / r))) (4 * M / (4 * ρ ^ 2 - M ^ 2)) ρ := by
  have hU : -2 < M / ρ := by have : 0 ≤ M / ρ := by positivity
                             linarith
  have hN : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by
    rw [N_form hU]; field_simp
  have hne : N (M / ρ) ≠ 0 := by
    rw [hN]; have : 0 < 2 * ρ - M := by linarith
    positivity
  have h := (hasDerivAt_N_radial M ρ hM hρ).log hne
  convert h using 1
  rw [hN]
  have h1 : 2 * ρ - M ≠ 0 := by linarith
  have h2 : 2 * ρ + M ≠ 0 := by positivity
  have e : 4 * ρ ^ 2 - M ^ 2 = (2 * ρ - M) * (2 * ρ + M) := by ring
  rw [e]
  field_simp

/-- **Newton's inverse-square law** (weak field, slow body at rest). The coordinate acceleration of
a slow body is `-d/dρ ln N` (the meaning of "the clock is the potential"; not derived here). It
equals `-4M/(4ρ²-M²)`, exactly, and Newton's `-M/ρ²` up to the remainder
`M³/(ρ²(4ρ²-M²)) ≤ M³/(3ρ⁴)` (for `M ≤ ρ`). Assumed: the two working rules and `U = M/ρ`. -/
theorem newton_inverse_square (M ρ : ℝ) (hM : 0 ≤ M) (hMρ : M ≤ ρ) (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => Real.log (N (M / r))) (4 * M / (4 * ρ ^ 2 - M ^ 2)) ρ ∧
    4 * M / (4 * ρ ^ 2 - M ^ 2) - M / ρ ^ 2 = M ^ 3 / (ρ ^ 2 * (4 * ρ ^ 2 - M ^ 2)) ∧
    0 ≤ 4 * M / (4 * ρ ^ 2 - M ^ 2) - M / ρ ^ 2 ∧
    4 * M / (4 * ρ ^ 2 - M ^ 2) - M / ρ ^ 2 ≤ M ^ 3 / (3 * ρ ^ 4) := by
  have h3 : 3 * ρ ^ 2 ≤ 4 * ρ ^ 2 - M ^ 2 := by nlinarith
  have hpos : 0 < 4 * ρ ^ 2 - M ^ 2 := by nlinarith [sq_nonneg ρ, pow_pos hρ 2]
  have heq : 4 * M / (4 * ρ ^ 2 - M ^ 2) - M / ρ ^ 2 = M ^ 3 / (ρ ^ 2 * (4 * ρ ^ 2 - M ^ 2)) := by
    field_simp; ring
  refine ⟨hasDerivAt_logN_radial M ρ hM (by linarith) hρ, heq, ?_, ?_⟩
  · rw [heq]; positivity
  · rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ M ^ 3 := by positivity
    nlinarith [mul_nonneg this (pow_pos hρ 2).le]

/-! ## 2. Redshift -/

theorem redshift_bound {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (ha : a ≤ 1) :
    |N a / N c - (1 - (a - c))| ≤ a ^ 2 := by
  have h1 : (2 + a) ≠ 0 := by linarith
  have h1' : (a + 2) ≠ 0 := by linarith
  have h2' : (c + 2) ≠ 0 := by linarith
  have h2 : (2 + c) ≠ 0 := by linarith
  have h3 : (2 - c) ≠ 0 := by linarith
  have key : N a / N c - (1 - (a - c)) = (a - c) * (2 * (a - c) - a * c) / ((a + 2) * (2 - c)) := by
    rw [N_form (by linarith), N_form (by linarith)]
    field_simp; ring
  rw [key, abs_div, abs_of_pos (by nlinarith : 0 < (a + 2) * (2 - c)), div_le_iff₀ (by nlinarith)]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.2 hca), mul_nonneg (sub_nonneg.2 hca) hc,
    mul_nonneg (sub_nonneg.2 hca) (sub_nonneg.2 hca), mul_nonneg hc hc,
    mul_nonneg (mul_nonneg hc hc) (sub_nonneg.2 hca), sub_nonneg.2 ha,
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hca), mul_nonneg (sub_nonneg.2 ha) hc]

/-- **Gravitational redshift** between radii `r₁ ≤ r₂` (emitter at `r₁`, receiver at `r₂`):
the received-to-emitted frequency ratio is the ratio of clock rates `N(M/r₁)/N(M/r₂)`. Exactly
`(2r₁-M)(2r₂+M)/((2r₁+M)(2r₂-M))`, at most `1`, and `1 - M(1/r₁ - 1/r₂)` up to `(M/r₁)²`.
Assumed: clock `N = α/ω`; the identification of the frequency ratio with the clock ratio
(a clock ticking `N` times coordinate time). -/
theorem redshift_ratio (M r₁ r₂ : ℝ) (hM : 0 ≤ M) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hMr : M ≤ r₁) :
    N (M / r₁) / N (M / r₂) =
      (2 * r₁ - M) * (2 * r₂ + M) / ((2 * r₁ + M) * (2 * r₂ - M)) ∧
    N (M / r₁) / N (M / r₂) ≤ 1 ∧
    |N (M / r₁) / N (M / r₂) - (1 - M * (1 / r₁ - 1 / r₂))| ≤ (M / r₁) ^ 2 := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hU1 : -2 < M / r₁ := by have : 0 ≤ M / r₁ := by positivity
                               linarith
  have hU2 : -2 < M / r₂ := by have : 0 ≤ M / r₂ := by positivity
                               linarith
  have hc : 0 ≤ M / r₂ := by positivity
  have hca : M / r₂ ≤ M / r₁ := div_le_div_of_nonneg_left hM hr₁ h12
  have ha : M / r₁ ≤ 1 := by rw [div_le_one hr₁]; exact hMr
  have a1 : 0 < 2 * r₁ - M := by linarith
  have a2 : 0 < 2 * r₂ - M := by linarith
  have hexact : N (M / r₁) / N (M / r₂) =
      (2 * r₁ - M) * (2 * r₂ + M) / ((2 * r₁ + M) * (2 * r₂ - M)) := by
    rw [N_form hU1, N_form hU2]
    have : 2 * r₁ + M ≠ 0 := by positivity
    have : 2 * r₂ + M ≠ 0 := by positivity
    field_simp
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact, div_le_one (by positivity)]
    nlinarith [mul_nonneg hM (sub_nonneg.2 h12)]
  · have := redshift_bound hc hca ha
    have e : M / r₁ - M / r₂ = M * (1 / r₁ - 1 / r₂) := by ring
    rw [e] at this; exact this

/-! ## 3. Light bending -/

/-- The index of refraction of the two rules: `n = 1/C`. -/
theorem index_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |1 / C U - (1 + 2 * U)| ≤ 4 * U ^ 2 := by
  have hd : (2 - U) ≠ 0 := by linarith
  have hn : 1 / C U = (2 + U) ^ 3 / (4 * (2 - U)) := by
    have : C U = 1 / tau U := rfl
    rw [this, one_div_one_div]
    have : (1 - U / 2) / 2 ≠ 0 := (alpha_pos (U := U) (by linarith)).ne'
    unfold tau psi omega alpha
    field_simp; ring
  have hh : 1 / C U - (1 + 2 * U) = U ^ 2 * (U + 14) / (4 * (2 - U)) := by
    rw [hn]; field_simp; ring
  rw [hh, abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg U, mul_nonneg (sq_nonneg U) h0, mul_nonneg (sq_nonneg U) (sub_nonneg.2 h1)]

/-- the transverse gradient of the index `kM/√(x²+b²)` along the straight path `(x, b)`. -/
theorem transverse_gradient (k M x b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun b' : ℝ => k * M / Real.sqrt (x ^ 2 + b' ^ 2))
      (-(k * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3)) b := by
  have hpos : 0 < x ^ 2 + b ^ 2 := by positivity
  have hs : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun b' : ℝ => x ^ 2 + b' ^ 2) (2 * b) b := by
    simpa using ((hasDerivAt_pow 2 b).const_add (x ^ 2))
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_const b (k * M)).div h2 hs.ne'
  convert h3 using 1
  field_simp
  ring

/-- antiderivative of `1/(x²+b²)^{3/2}` -/
noncomputable def Fd (b x : ℝ) : ℝ := x / (b ^ 2 * Real.sqrt (x ^ 2 + b ^ 2))

theorem hasDerivAt_Fd {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (Fd b) (1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) x := by
  have hpos : 0 < x ^ 2 + b ^ 2 := by positivity
  have hs : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (b ^ 2))
  have h2 := h1.sqrt hpos.ne'
  have h3 := h2.const_mul (b ^ 2)
  have h4 : HasDerivAt (fun y : ℝ => y / (b ^ 2 * Real.sqrt (y ^ 2 + b ^ 2)))
      ((1 * (b ^ 2 * Real.sqrt (x ^ 2 + b ^ 2)) - x * (b ^ 2 * (2 * x / (2 * Real.sqrt (x ^ 2 + b ^ 2)))))
        / (b ^ 2 * Real.sqrt (x ^ 2 + b ^ 2)) ^ 2) x :=
    (hasDerivAt_id' x).div h3 (by positivity)
  unfold Fd
  refine h4.congr_deriv ?_
  field_simp
  linarith [hsq]

theorem Fd_neg (b x : ℝ) : Fd b (-x) = - Fd b x := by
  unfold Fd
  simp [neg_div]

theorem Fd_tendsto_atTop {b : ℝ} (hb : 0 < b) : Tendsto (Fd b) atTop (𝓝 (1 / b ^ 2)) := by
  have hb2 : 0 < b ^ 2 := by positivity
  have h0 : Tendsto (fun x : ℝ => b ^ 2 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h1 : Tendsto (fun x : ℝ => 1 / (b ^ 2 * Real.sqrt (1 + b ^ 2 / x ^ 2))) atTop
      (𝓝 (1 / (b ^ 2 * Real.sqrt (1 + 0)))) := by
    refine Tendsto.div tendsto_const_nhds (tendsto_const_nhds.mul ?_) (by simp; positivity)
    exact (tendsto_const_nhds.add h0).sqrt
  simp only [add_zero, Real.sqrt_one, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold Fd
  have hx2 : 0 < x ^ 2 := by positivity
  have : Real.sqrt (1 + b ^ 2 / x ^ 2) = Real.sqrt (x ^ 2 + b ^ 2) / x := by
    have e : 1 + b ^ 2 / x ^ 2 = (x ^ 2 + b ^ 2) / x ^ 2 := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [this]
  have : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem Fd_tendsto_atBot {b : ℝ} (hb : 0 < b) : Tendsto (Fd b) atBot (𝓝 (-(1 / b ^ 2))) := by
  have := (Fd_tendsto_atTop hb).neg.comp tendsto_neg_atBot_atTop
  refine this.congr ?_
  intro x
  simp [Fd_neg]

theorem integrableOn_Ioi_inv_cube {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => 1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) (Set.Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := Fd b) (l := 1 / b ^ 2)
    (fun x _ => hasDerivAt_Fd hb x) (fun x _ => ?_) (Fd_tendsto_atTop hb)
  have : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact (one_div_pos.2 (pow_pos this 3)).le

theorem integrable_inv_cube {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => 1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) := by
  set f : ℝ → ℝ := fun x : ℝ => 1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 with hf
  have hI : IntegrableOn f (Set.Ioi 0) := integrableOn_Ioi_inv_cube hb
  have heven : ∀ x, f (-x) = f x := by intro x; simp [hf]
  have hI0 : IntegrableOn f (Set.Ioi (-(0 : ℝ))) := by simpa using hI
  have hJ : IntegrableOn (fun x => f (-x)) (Set.Iio 0) := hI0.comp_neg_Iio
  have hJ' : IntegrableOn f (Set.Iio 0) := by
    simp only [heven] at hJ
    exact hJ
  have hI' : IntegrableOn f (Set.Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 hI
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hJ'.union hI'

/-- the improper integral `∫_ℝ dx/(x²+b²)^{3/2} = 2/b²` -/
theorem integral_inv_cube {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, 1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 2 / b ^ 2 := by
  rw [integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_Fd hb x) (integrable_inv_cube hb)
    (Fd_tendsto_atBot hb) (Fd_tendsto_atTop hb)]
  ring

/-- the deflection integral for the index `1 + kM/ρ`: `∫ kMb/(x²+b²)^{3/2} dx = 2kM/b`. -/
theorem deflection_integral (k M b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, k * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 2 * k * M / b := by
  have : (fun x : ℝ => k * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3)
      = fun x => (k * M * b) * (1 / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) := by
    ext x; ring
  rw [this, integral_const_mul, integral_inv_cube hb]
  field_simp

/-- **Light bends by twice Newton.** Assumed: the two working rules; light follows the ray of
index `n = 1/C` (Fermat; not derived), first order in `M` along the straight path.
(i) `C = N · (1/ψ²)` exactly: clock times ruler; (ii) clock alone `1 - U` up to `U²/2`, ruler
alone `1 - U` up to `U²`: coefficient `1 + 1 = 2`; (iii) `|1/C - (1 + 2U)| ≤ 4U²`;
(iv) the deflection of a ray at impact parameter `b`, `∫ 2M b/(x²+b²)^{3/2} dx = 4M/b`,
twice the clock-alone value `2M/b`. -/
theorem light_bends_twice_newton :
    (∀ U : ℝ, -2 < U → U < 2 → C U = N U * (1 / psi U ^ 2)) ∧
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 → |N U - (1 - U)| ≤ U ^ 2 / 2 ∧ |1 / psi U ^ 2 - (1 - U)| ≤ U ^ 2) ∧
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 → |1 / C U - (1 + 2 * U)| ≤ 4 * U ^ 2) ∧
    (∀ M b : ℝ, 0 < b → ∫ x : ℝ, 2 * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 4 * M / b) ∧
    (∀ M b : ℝ, 0 < b → ∫ x : ℝ, 1 * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 2 * M / b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U h1 h2
    rw [C_eq_N_div h1 h2]; ring
  · intro U h0 h1
    exact ⟨clock_alone_bound h0 h1, ruler_alone_bound h0 h1⟩
  · intro U h0 h1; exact index_bound h0 h1
  · intro M b hb
    rw [deflection_integral 2 M b hb]; ring
  · intro M b hb
    rw [deflection_integral 1 M b hb]; ring

/-! ## 4. Shapiro delay -/

theorem hasDerivAt_log_xs {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (y + Real.sqrt (y ^ 2 + b ^ 2)))
      (1 / Real.sqrt (x ^ 2 + b ^ 2)) x := by
  have hpos : 0 < x ^ 2 + b ^ 2 := by positivity
  have hs : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hxs : 0 < x + Real.sqrt (x ^ 2 + b ^ 2) := by
    by_contra hcon
    push_neg at hcon
    nlinarith [sq_nonneg x]
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (b ^ 2))
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_id' x).add h2
  have h4 := h3.log hxs.ne'
  refine h4.congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  nlinarith [hsq]

/-- **Shapiro delay.** The index of refraction is `1 + kM/r` (`k = 2` for the two rules: see
`light_bends_twice_newton`), `r = √(x²+b²)` along the straight path at impact parameter `b`.
The coordinate time of the path from `x₁` to `x₂` exceeds the length by
`kM ln((x₂+r₂)/(x₁+r₁))`, exactly (first order in `M` refers to the index only). -/
theorem shapiro_delay (k M b x₁ x₂ : ℝ) (hb : 0 < b) :
    ∫ x in x₁..x₂, (1 + k * M / Real.sqrt (x ^ 2 + b ^ 2)) =
      (x₂ - x₁) + k * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
        (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2))) := by
  have hxs : ∀ x : ℝ, 0 < x + Real.sqrt (x ^ 2 + b ^ 2) := by
    intro x
    have hpos : 0 < x ^ 2 + b ^ 2 := by positivity
    have hs : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
    have hsq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    by_contra hcon
    push_neg at hcon
    nlinarith [sq_nonneg x]
  have hG : ∀ x ∈ Set.uIcc x₁ x₂, HasDerivAt
      (fun y : ℝ => y + k * M * Real.log (y + Real.sqrt (y ^ 2 + b ^ 2)))
      (1 + k * M / Real.sqrt (x ^ 2 + b ^ 2)) x := by
    intro x _
    have := (hasDerivAt_id' x).add ((hasDerivAt_log_xs hb x).const_mul (k * M))
    refine this.congr_deriv ?_
    ring
  have hc : Continuous (fun x : ℝ => 1 + k * M / Real.sqrt (x ^ 2 + b ^ 2)) := by
    have : Continuous fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2) := by fun_prop
    exact continuous_const.add (continuous_const.div this
      (fun x => (Real.sqrt_pos.2 (by positivity)).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hc.intervalIntegrable _ _)]
  rw [Real.log_div (hxs x₂).ne' (hxs x₁).ne']
  ring

/-! ## 5. PPN -/

theorem coeff_zero (d c : ℝ) (hd : 0 ≤ d) (h : ∀ U : ℝ, 0 < U → U ≤ 1 → d ≤ c * U) : d = 0 := by
  by_contra hne
  have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  have hc : 0 ≤ |c| := abs_nonneg c
  set D := d + |c| + 1 with hD
  have hDpos : 0 < D := by positivity
  have hU : 0 < d / D := by positivity
  have hU1 : d / D ≤ 1 := by rw [div_le_one hDpos]; linarith
  have := h (d / D) hU hU1
  have h2 : c * (d / D) ≤ |c| * (d / D) := mul_le_mul_of_nonneg_right (le_abs_self c) hU.le
  have h3 : d ≤ |c| * (d / D) := le_trans this h2
  rw [← mul_div_assoc, le_div_iff₀ hDpos] at h3
  nlinarith

/-- **PPN `β = γ = 1`.** With `g₀₀ = -N²` and spatial factor `ψ⁴` (isotropic form), and `U` the
potential: `N² = 1 - 2U + 2βU² + O(U³)`, `ψ⁴ = 1 + 2γU + O(U²)`. Here `β = 1` and `γ = 1`
with explicit remainders, and no other coefficients satisfy such bounds on `[0,1]`.
Assumed: the two working rules; `U` is the PPN potential (harmonic). -/
theorem ppn_beta_gamma_one :
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 → |N U ^ 2 - (1 - 2 * U + 2 * 1 * U ^ 2)| ≤ 2 * U ^ 3) ∧
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 → |psi U ^ 4 - (1 + 2 * 1 * U)| ≤ 3 * U ^ 2) ∧
    (∀ β : ℝ, (∃ K : ℝ, ∀ U : ℝ, 0 ≤ U → U ≤ 1 →
        |N U ^ 2 - (1 - 2 * U + 2 * β * U ^ 2)| ≤ K * U ^ 3) → β = 1) ∧
    (∀ γ : ℝ, (∃ K : ℝ, ∀ U : ℝ, 0 ≤ U → U ≤ 1 →
        |psi U ^ 4 - (1 + 2 * γ * U)| ≤ K * U ^ 2) → γ = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U h0 h1
    have := N_sq_bound h0 h1
    simpa using this
  · intro U h0 h1
    have hp : psi U ^ 4 - (1 + 2 * 1 * U) = 3 / 2 * U ^ 2 + U ^ 3 / 2 + U ^ 4 / 16 := by
      rw [psi_form]; ring
    rw [hp, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg U, mul_nonneg (sq_nonneg U) h0, mul_nonneg (sq_nonneg U) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sq_nonneg U) h0) (sub_nonneg.2 h1)]
  · rintro β ⟨K, hK⟩
    have key : 2 * |β - 1| = 0 := by
      refine coeff_zero (2 * |β - 1|) (K + 2) (by positivity) ?_
      intro U hU hU1
      have h1 := hK U hU.le hU1
      have h2 := N_sq_bound hU.le hU1
      have e : (N U ^ 2 - (1 - 2 * U + 2 * 1 * U ^ 2)) - (N U ^ 2 - (1 - 2 * U + 2 * β * U ^ 2))
          = 2 * (β - 1) * U ^ 2 := by ring
      have h3 : |2 * (β - 1) * U ^ 2| ≤ K * U ^ 3 + 2 * U ^ 3 := by
        rw [← e]
        have := abs_sub (N U ^ 2 - (1 - 2 * U + 2 * 1 * U ^ 2)) (N U ^ 2 - (1 - 2 * U + 2 * β * U ^ 2))
        simp only [mul_one] at this h2 ⊢
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (sq_nonneg U)] at h3
      have hU2 : 0 < U ^ 2 := by positivity
      have : 2 * |β - 1| * U ^ 2 ≤ (K + 2) * U * U ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this hU2
    have : |β - 1| = 0 := by linarith
    have := abs_eq_zero.1 this
    linarith
  · rintro γ ⟨K, hK⟩
    have key : 2 * |γ - 1| = 0 := by
      refine coeff_zero (2 * |γ - 1|) (K + 3) (by positivity) ?_
      intro U hU hU1
      have h1 := hK U hU.le hU1
      have h2 : |psi U ^ 4 - (1 + 2 * 1 * U)| ≤ 3 * U ^ 2 := by
        have hp : psi U ^ 4 - (1 + 2 * 1 * U) = 3 / 2 * U ^ 2 + U ^ 3 / 2 + U ^ 4 / 16 := by
          rw [psi_form]; ring
        rw [hp, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg U, mul_nonneg (sq_nonneg U) hU.le,
          mul_nonneg (sq_nonneg U) (sub_nonneg.2 hU1),
          mul_nonneg (mul_nonneg (sq_nonneg U) hU.le) (sub_nonneg.2 hU1)]
      have e : (psi U ^ 4 - (1 + 2 * 1 * U)) - (psi U ^ 4 - (1 + 2 * γ * U)) = 2 * (γ - 1) * U := by
        ring
      have h3 : |2 * (γ - 1) * U| ≤ K * U ^ 2 + 3 * U ^ 2 := by
        rw [← e]
        have := abs_sub (psi U ^ 4 - (1 + 2 * 1 * U)) (psi U ^ 4 - (1 + 2 * γ * U))
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hU] at h3
      have : 2 * |γ - 1| * U ≤ (K + 3) * U * U := by nlinarith
      exact le_of_mul_le_mul_right this hU
    have : |γ - 1| = 0 := by linarith
    have := abs_eq_zero.1 this
    linarith

end Physics.Gravity.GravityTests
