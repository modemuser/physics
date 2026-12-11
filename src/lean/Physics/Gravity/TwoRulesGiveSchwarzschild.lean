import Mathlib
import Physics.E8.Basic

/-!
# The two working rules give the isotropic Schwarzschild form, exactly

**Records:** CRY-084, CRY-188, CRY-651
**Shows:**
- vacuum values; exact forms `N = (2-U)/(2+U)`, `ψ = 1+U/2`, `τ = 4ω³/α`, `C = N/ψ² = α/(4ω³)`;
- with `U = M/ρ`: `N = (1-M/2ρ)/(1+M/2ρ)`, `ψ = 1+M/2ρ`, and `N² = 1 - 2M/R`, `R = ρψ²`;
- explicit bounds on `0 ≤ U ≤ 1`: `|N² - (1-2U+2U²)| ≤ 2U³` (β = 1), `|ψ⁴ - (1+2U+3U²/2)| ≤ (9/16)U³` (γ = 1), `|C - (1-2U)| ≤ 4U²` (first coefficient 2 = 1+γ);
- one knob alone gives coefficient 1: ruler alone `|1/ψ² - (1-U)| ≤ U²`, clock alone `|N - (1-U)| ≤ U²/2`;
- horizon `U = 2`: `α = 0`, `ψ² = 4`, `N ω = α`, `C = 0`;
**Does not show:**
- That the counts have the form `α = (1-U/2)/2` with `U` harmonic (from the runs, not proven here); the two rules themselves (put in); no walk, no geodesics, no perihelion integration; that `ρ` is an isotropic radius is a reading.
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.TwoRulesGiveSchwarzschild

/-- tick share -/
noncomputable def alpha (U : ℝ) : ℝ := (1 - U / 2) / 2
/-- bit share -/
noncomputable def omega (U : ℝ) : ℝ := (1 + U / 2) / 2
/-- the clock -/
noncomputable def N (U : ℝ) : ℝ := alpha U / omega U
/-- the ruler -/
noncomputable def psi (U : ℝ) : ℝ := 2 * omega U
/-- crossing time per link: places per link times ticks per event -/
noncomputable def tau (U : ℝ) : ℝ := psi U ^ 2 * (omega U / alpha U)
/-- coordinate speed of light -/
noncomputable def C (U : ℝ) : ℝ := 1 / tau U

theorem shares_add (U : ℝ) : alpha U + omega U = 1 := by unfold alpha omega; ring

theorem alpha_sub_omega (U : ℝ) : alpha U - omega U = -U / 2 := by unfold alpha omega; ring

/-- 1. Vacuum. -/
theorem vacuum : alpha 0 = 1 / 2 ∧ omega 0 = 1 / 2 ∧ N 0 = 1 ∧ psi 0 = 1 ∧ tau 0 = 1 := by
  simp only [N, psi, tau, alpha, omega]; norm_num

theorem omega_pos {U : ℝ} (h : -2 < U) : 0 < omega U := by unfold omega; linarith
theorem alpha_pos {U : ℝ} (h : U < 2) : 0 < alpha U := by unfold alpha; linarith

/-- 2. exact forms -/
theorem N_form {U : ℝ} (h1 : -2 < U) : N U = (2 - U) / (2 + U) := by
  have : 2 + U ≠ 0 := by linarith
  unfold N alpha omega; field_simp

theorem N_form' {U : ℝ} (h1 : -2 < U) : N U = (1 - U / 2) / (1 + U / 2) := by
  have : 1 + U / 2 ≠ 0 := by linarith
  unfold N alpha omega; field_simp

theorem psi_form (U : ℝ) : psi U = 1 + U / 2 := by unfold psi omega; ring

theorem tau_form {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    tau U = 4 * omega U ^ 3 / alpha U := by
  have : alpha U ≠ 0 := (alpha_pos h2).ne'
  unfold tau psi; field_simp; ring

theorem C_eq_alpha {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    C U = alpha U / (4 * omega U ^ 3) := by
  have := omega_pos h1
  have := alpha_pos h2
  unfold C; rw [tau_form h1 h2]; field_simp

theorem C_eq_N_div {U : ℝ} (h1 : -2 < U) (h2 : U < 2) : C U = N U / psi U ^ 2 := by
  have := omega_pos h1
  have := alpha_pos h2
  unfold C tau N psi; field_simp

/-- 3. Isotropic Schwarzschild: with `U = M/ρ`. -/
theorem N_isotropic (M ρ : ℝ) (h : -2 < M / ρ) :
    N (M / ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) := by
  rw [N_form' h]
  have : M / (2 * ρ) = M / ρ / 2 := by ring
  rw [this]

theorem psi_isotropic (M ρ : ℝ) : psi (M / ρ) = 1 + M / (2 * ρ) := by
  rw [psi_form]; ring

/-- The classical identity: `N² = 1 - 2M/R` with the areal radius `R = ρ ψ²`. -/
theorem N_sq_schwarzschild (M ρ : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2
      = 1 - 2 * M / (ρ * (1 + M / (2 * ρ)) ^ 2) := by
  have h1 : 1 + M / (2 * ρ) ≠ 0 := by positivity
  have h2 : 2 * ρ + M ≠ 0 := by positivity
  have h3 : ρ ≠ 0 := hρ.ne'
  field_simp
  ring

/-- same, via the structures `N`, `psi`. -/
theorem N_sq_areal (M ρ : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    N (M / ρ) ^ 2 = 1 - 2 * M / (ρ * psi (M / ρ) ^ 2) := by
  have h : -2 < M / ρ := by have : 0 ≤ M / ρ := by positivity
                            linarith
  rw [N_isotropic M ρ h, psi_isotropic]
  exact N_sq_schwarzschild M ρ hρ hM

/-- 4a. `β = 1`: `N² = 1 - 2U + 2U² + O(U³)` with constant 2. -/
theorem N_sq_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |N U ^ 2 - (1 - 2 * U + 2 * U ^ 2)| ≤ 2 * U ^ 3 := by
  have hd : (2 + U) ≠ 0 := by linarith
  have hN : N U ^ 2 - (1 - 2 * U + 2 * U ^ 2) = -(U ^ 3 * (6 + 2 * U) / (2 + U) ^ 2) := by
    rw [N_form (by linarith)]; field_simp; ring
  rw [hN, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) h0, mul_nonneg (pow_nonneg h0 3) (mul_nonneg h0 h0)]

/-- 4b. `γ = 1`: `ψ⁴ = 1 + 2U + (3/2)U² + O(U³)`. -/
theorem psi_four_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |psi U ^ 4 - (1 + 2 * U + 3 / 2 * U ^ 2)| ≤ 9 / 16 * U ^ 3 := by
  have hp : psi U ^ 4 - (1 + 2 * U + 3 / 2 * U ^ 2) = U ^ 3 / 2 + U ^ 4 / 16 := by
    rw [psi_form]; ring
  rw [hp, abs_of_nonneg (by positivity)]
  nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)]

/-- coefficients: the `U` coefficient of `ψ⁴` (2) equals that of `-N²` (2): γ = 1;
the `U²` coefficient of `N²` is 2: β = 1 (read off the two bounds above). -/
theorem gamma_beta : (2 : ℝ) = -(-2) ∧ (2 : ℝ) = 2 := ⟨by norm_num, rfl⟩

/-- 4c. light speed: first coefficient `2 = 1 + γ`. -/
theorem C_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |C U - (1 - 2 * U)| ≤ 4 * U ^ 2 := by
  have hd : (2 + U) ≠ 0 := by linarith
  have hC : C U - (1 - 2 * U) = U ^ 2 * (18 + 11 * U + 2 * U ^ 2) / (2 + U) ^ 3 := by
    rw [C_eq_N_div (by linarith) (by linarith), N_form (by linarith), psi_form]
    field_simp; ring
  rw [hC, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have : 0 ≤ U ^ 2 := sq_nonneg U
  nlinarith [mul_nonneg this h0, mul_nonneg this (mul_nonneg h0 h0),
    mul_nonneg this (mul_nonneg h0 (mul_nonneg h0 h0))]

/-- 5a. ruler alone (`τ = ψ²`): speed `1/ψ²`, coefficient 1. -/
theorem ruler_alone_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |1 / psi U ^ 2 - (1 - U)| ≤ U ^ 2 := by
  have hd : (2 + U) ≠ 0 := by linarith
  have hh : 1 / psi U ^ 2 - (1 - U) = U ^ 2 * (12 + 4 * U) / (4 * (2 + U) ^ 2) := by
    rw [psi_form]; field_simp; ring
  rw [hh, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have : 0 ≤ U ^ 2 := sq_nonneg U
  nlinarith [mul_nonneg this h0, mul_nonneg this (mul_nonneg h0 h0)]

/-- 5b. clock alone (`τ = ω/α`): speed `N`, coefficient 1. -/
theorem clock_alone_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    |N U - (1 - U)| ≤ U ^ 2 / 2 := by
  have hd : (2 + U) ≠ 0 := by linarith
  have hh : N U - (1 - U) = U ^ 2 / (2 + U) := by
    rw [N_form (by linarith)]; field_simp; ring
  rw [hh, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg U, mul_nonneg (sq_nonneg U) h0]

/-- 6. Horizon `U = 2`. -/
theorem horizon :
    alpha 2 = 0 ∧ psi 2 ^ 2 = 4 ∧ N 2 * omega 2 = alpha 2 ∧ C 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold alpha; norm_num
  · unfold psi omega; norm_num
  · unfold N alpha omega; norm_num
  · unfold C tau psi omega alpha; norm_num

/-- 7. Local speed: places per local tick is 1 (`N` local ticks per coordinate tick). -/
theorem local_speed {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    psi U ^ 2 / (tau U * N U) = 1 := by
  have := omega_pos h1
  have := alpha_pos h2
  unfold tau N psi; field_simp

end Physics.Gravity.TwoRulesGiveSchwarzschild
