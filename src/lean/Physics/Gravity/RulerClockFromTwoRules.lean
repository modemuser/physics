import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild

/-!
# Event ladder and rate-quotient identities for two link rules

**Records:** CRY-912
**Shows:**
- Proves the main results (event_ladder_sum, event_ladder_ratios, ruler_from_two_bits, dealt_clock_and_light_time, unshared_series_laws, tick_tick_beta_three_quarters, ruler_clock_from_two_rules) on the module's objects.
**Does not show:**
- **Binomial event-ladder polynomials:** `pBB U := omega U ^ 2`, `pTB U := 2 * alpha U * omega U`, `pTT U := alpha U ^ 2`, and vacuum-normalized counts relative to `(α₀ = 1/2, ω₀ = 1/2)`: `L_rel U := 4 * omega U ^ 2`, `B_rel U := 4 * alpha U * omega U`, `A_rel U := 4 * alpha U ^ 2`.
- **Shown (deterministic algebraic identities and re-exported bounds):**
- `event_ladder_sum`, `event_ladder_ratios`: `pBB U + pTB U + pTT U = 1`, and step ratios `B_rel U / L_rel U = N U` and `A_rel U / B_rel U = N U` (when `alpha U ≠ 0`).
- `ruler_from_two_bits`: `L_rel U = psi U ^ 2`, and the algebraic quotient identity `((T * (T - 1) * ω² / 2) / (T * (T - 1) / 8)) = (2 * ω)²` for every `T ≥ 2`.
**Rests on:** ClockAndRulerRules
-/

namespace Physics.Gravity.RulerClockFromTwoRules

open Physics.Gravity.TwoRulesGiveSchwarzschild

/-! ## §1 Binomial event ladder on `(α, ω)` with `α + ω = 1` -/

noncomputable def pBB (U : ℝ) : ℝ := omega U ^ 2
noncomputable def pTB (U : ℝ) : ℝ := 2 * alpha U * omega U
noncomputable def pTT (U : ℝ) : ℝ := alpha U ^ 2

/-- Normalized event counts relative to vacuum `(α₀ = 1/2, ω₀ = 1/2)`:
`L_rel = 4 ω²`, `B_rel = 4 α ω`, `A_rel = 4 α²`. -/
noncomputable def L_rel (U : ℝ) : ℝ := 4 * omega U ^ 2
noncomputable def B_rel (U : ℝ) : ℝ := 4 * alpha U * omega U
noncomputable def A_rel (U : ℝ) : ℝ := 4 * alpha U ^ 2

theorem event_ladder_sum (U : ℝ) : pBB U + pTB U + pTT U = 1 := by
  have h : alpha U + omega U = 1 := shares_add U
  unfold pBB pTB pTT
  calc omega U ^ 2 + 2 * alpha U * omega U + alpha U ^ 2
      = (alpha U + omega U) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

/-- Each step up the event ladder `BB → TB → TT` scales by `N = α / ω`. -/
theorem event_ladder_ratios {U : ℝ} (hω : -2 < U) :
    B_rel U / L_rel U = N U ∧ A_rel U / B_rel U = N U ∨ alpha U = 0 := by
  have hw : 0 < omega U := omega_pos hω
  by_cases ha : alpha U = 0
  · exact Or.inr ha
  · refine Or.inl ⟨?_, ?_⟩
    · unfold B_rel L_rel N; field_simp [hw.ne']
    · unfold A_rel B_rel N; field_simp [hw.ne', ha]

/-- **Assumption 1 (Ruler `(2ω)²`):** two bits making a place gives `L_rel U = (2ω)² = psi U ^ 2`,
and equals the unordered bit-pair ratio `(T(T-1) ω² / 2) / (T(T-1) / 8)` for every window `T ≥ 2`. -/
theorem ruler_from_two_bits (U : ℝ) :
    L_rel U = psi U ^ 2 ∧
    ∀ T : ℕ, 2 ≤ T →
      ((T : ℝ) * (T - 1) * omega U ^ 2 / 2) / ((T : ℝ) * (T - 1) / 8) = (2 * omega U) ^ 2 := by
  refine ⟨by unfold L_rel psi; ring, fun T hT => ?_⟩
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1 : (T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  field_simp [hT0, hT1]
  ring

/-- **Assumption 2 (Clock `α/ω` and light time `4ω³/α` from dealt link events):**
Dealing one event of two per tick to one of `L_rel = (2ω)²` places gives:
- per-place advancing rate `B_rel / L_rel = α / ω = N U`,
- light's crossing time per link `L_rel / (B_rel / L_rel) = 4 ω³ / α = tau U`,
- coordinate light speed `C U = α / (4 ω³) = N U / psi U ^ 2`. -/
theorem dealt_clock_and_light_time {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    B_rel U / L_rel U = N U ∧
    L_rel U / (B_rel U / L_rel U) = 4 * omega U ^ 3 / alpha U ∧
    L_rel U / (B_rel U / L_rel U) = tau U ∧
    (B_rel U / L_rel U) / L_rel U = C U := by
  have hw := (omega_pos h1).ne'
  have ha := (alpha_pos h2).ne'
  have hrate : B_rel U / L_rel U = N U := by
    unfold B_rel L_rel N; field_simp [hw]
  have hL : L_rel U = psi U ^ 2 := (ruler_from_two_bits U).1
  refine ⟨hrate, ?_, ?_, ?_⟩
  · unfold B_rel L_rel; field_simp [hw, ha]
  · rw [hrate, hL]; unfold tau psi N; field_simp [hw, ha]
  · rw [hrate, hL, ← C_eq_N_div h1 h2]

/-! ## §2 Exclusion of unshared series and tick-tick alternatives (`CRY-649`, `CRY-662`) -/

/-- Unshared in series gives crossing time `L_rel / B_rel = ω / α = 1 / N` (speed `N`, `K = 1`
instead of `K = 2`) and `B_rel = 1 - U²/4` (zero linear term at `U = 0`). -/
theorem unshared_series_laws {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    B_rel U = 1 - U ^ 2 / 4 ∧
    L_rel U / B_rel U = 1 / N U ∧
    1 / (L_rel U / B_rel U) = N U := by
  have hw := (omega_pos h1).ne'
  have ha := (alpha_pos h2).ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold B_rel alpha omega; ring
  · unfold L_rel B_rel N; field_simp [hw, ha]
  · unfold L_rel B_rel N; field_simp [hw, ha]

/-- Tick-tick ladder `g_tt^{TT} = A_rel² = (1 - U/2)⁴`: agrees at first order (`-2U`)
but gives quadratic coefficient `3/2` (`β = 3/4 ≠ 1`), whereas `N²` gives `2` (`β = 1`). -/
theorem tick_tick_beta_three_quarters (U : ℝ) :
    A_rel U ^ 2 = (1 - U / 2) ^ 4 ∧
    A_rel U ^ 2 - (1 - 2 * U + 3 / 2 * U ^ 2) = -U ^ 3 / 2 + U ^ 4 / 16 := by
  refine ⟨?_, ?_⟩
  · rw [show A_rel U = (1 - U / 2) ^ 2 by unfold A_rel alpha; ring]; ring
  · rw [show A_rel U = (1 - U / 2) ^ 2 by unfold A_rel alpha; ring]; ring

/-- **Main collecting theorem (`HL-34.4`):** the two dealt-event laws deduce `psi`, `N`,
`τ = 4 ω³ / α`, Schwarzschild `N² = 1 - 2M/R`, and `β = γ = 1` bounds cleanly. -/
theorem ruler_clock_from_two_rules {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1)
    (M ρ : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    L_rel U = psi U ^ 2 ∧
    B_rel U / L_rel U = N U ∧
    L_rel U / (B_rel U / L_rel U) = 4 * omega U ^ 3 / alpha U ∧
    N (M / ρ) ^ 2 = 1 - 2 * M / (ρ * psi (M / ρ) ^ 2) ∧
    |N U ^ 2 - (1 - 2 * U + 2 * U ^ 2)| ≤ 2 * U ^ 3 ∧
    |psi U ^ 4 - (1 + 2 * U + 3 / 2 * U ^ 2)| ≤ 9 / 16 * U ^ 3 ∧
    |C U - (1 - 2 * U)| ≤ 4 * U ^ 2 := by
  have hd := dealt_clock_and_light_time (by linarith : -2 < U) (by linarith : U < 2)
  exact ⟨(ruler_from_two_bits U).1, hd.1, hd.2.1, N_sq_areal M ρ hρ hM,
    N_sq_bound h0 h1, psi_four_bound h0 h1, C_bound h0 h1⟩

end Physics.Gravity.RulerClockFromTwoRules
