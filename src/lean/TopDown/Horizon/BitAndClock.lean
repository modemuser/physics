import Mathlib
import TopDown.Dynamics.Field.Shares

/-!
# One more bit among N multiplies the ways by (N - q)/(q + 1), the clock times q/(q + 1); so it adds ln(alpha/omega) = -2 phi to the log of the ways, never the clock itself (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-212
**Shows:**
- Formalises top-down statements including ways_step, ways_ratio, ways_step_clock, ways_ratio_bounds, log_step_bounds, clock_log_rapidity.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.BitAndClock

open Real

/-- The ways step: choosing one more bit multiplies the ways by (N − q)/(q + 1), exactly. -/
theorem ways_step (N q : ℕ) :
    (N.choose (q + 1) : ℝ) * (q + 1) = N.choose q * ((N : ℝ) - q) := by
  have h := Nat.choose_succ_right_eq N q
  by_cases hq : q ≤ N
  · have : ((N.choose (q + 1) * (q + 1) : ℕ) : ℝ) = ((N.choose q * (N - q) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub hq] at this
    exact this
  · have h1 : N.choose q = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : N.choose (q + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- The same as a ratio, for `q ≤ N`. -/
theorem ways_ratio (N q : ℕ) (hq : q < N) :
    (N.choose (q + 1) : ℝ) / N.choose q = ((N : ℝ) - q) / (q + 1) := by
  have hc : (N.choose q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hq.le).ne'
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hc hq1]
  linarith [ways_step N q]

/-- The ratio is the clock α/ω times q/(q+1), with α = (N − q)/N and ω = q/N. -/
theorem ways_step_clock (N q : ℕ) (hq : 0 < q) (hN : 0 < N) :
    ((N : ℝ) - q) / (q + 1) = (((N : ℝ) - q) / N) / ((q : ℝ) / N) * ((q : ℝ) / (q + 1)) := by
  have : (q : ℝ) ≠ 0 := by positivity
  have : (N : ℝ) ≠ 0 := by positivity
  have : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Exact bounds on the ratio: never above the clock, and at least the clock times q/(q+1). -/
theorem ways_ratio_bounds (N q : ℕ) (hq : 0 < q) (hqN : q < N) :
    (((N : ℝ) - q) / N) / ((q : ℝ) / N) * ((q : ℝ) / (q + 1)) ≤ ((N : ℝ) - q) / (q + 1) ∧
    ((N : ℝ) - q) / (q + 1) < (((N : ℝ) - q) / N) / ((q : ℝ) / N) := by
  have hN : 0 < N := by omega
  rw [← ways_step_clock N q hq hN]
  refine ⟨le_rfl, ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : (0 : ℝ) < (N : ℝ) - q := by
    have : (q : ℝ) < N := by exact_mod_cast hqN
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (((N : ℝ) - q) / N) / ((q : ℝ) / N) = ((N : ℝ) - q) / q := by field_simp
  rw [e]
  exact div_lt_div_of_pos_left hd hq' (by linarith)

/-- The step of the log of the ways: ln(clock) plus ln(q/(q+1)), the second part in [−1/q, 0). -/
theorem log_step_bounds (N q : ℕ) (hq : 0 < q) (hqN : q < N) :
    Real.log (N.choose (q + 1)) - Real.log (N.choose q)
      = Real.log ((((N : ℝ) - q) / N) / ((q : ℝ) / N)) + Real.log ((q : ℝ) / (q + 1)) ∧
    -(1 / (q : ℝ)) ≤ Real.log ((q : ℝ) / (q + 1)) ∧ Real.log ((q : ℝ) / (q + 1)) < 0 := by
  have hN : 0 < N := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : (0 : ℝ) < (N : ℝ) - q := by
    have : (q : ℝ) < N := by exact_mod_cast hqN
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose q := by exact_mod_cast Nat.choose_pos hqN.le
  have hc1 : (0 : ℝ) < N.choose (q + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have e : (((N : ℝ) - q) / N) / ((q : ℝ) / N) = ((N : ℝ) - q) / q := by field_simp
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_div hc1.ne' hc.ne', ways_ratio N q hqN, e,
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((q : ℝ) + 1) / q by positivity)
    have h2 : Real.log ((q : ℝ) / (q + 1)) = -Real.log (((q : ℝ) + 1) / q) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have : ((q : ℝ) + 1) / q - 1 = 1 / q := by field_simp; ring
    linarith
  · apply Real.log_neg (by positivity)
    rw [div_lt_one hq1]; linarith

/-- With u = ω − α = tanh φ, the log of the clock is −2φ, exactly. -/
theorem clock_log_rapidity (φ : ℝ) :
    Real.log (((1 - tanh φ) / 2) / ((1 + tanh φ) / 2)) = -2 * φ := by
  have h1 : 1 + tanh φ ≠ 0 := by
    have := (Real.neg_one_lt_tanh φ); linarith
  have : ((1 - tanh φ) / 2) / ((1 + tanh φ) / 2) = (1 - tanh φ) / (1 + tanh φ) := by
    field_simp
  rw [this]
  exact TopDown.Dynamics.Field.Shares.potential_rapidity φ

/-- Shares of the table: α = (N − q)/N, ω = q/N, with 0 < q < N; u = ω − α. There is a rapidity
φ with tanh φ = u, and then the log of the clock is −2φ. -/
theorem rapidity_exists (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hs : α + ω = 1) :
    ∃ φ : ℝ, tanh φ = ω - α ∧ Real.log (α / ω) = -2 * φ := by
  refine ⟨Real.log (ω / α) / 2, ?_, ?_⟩
  · have hx : exp (2 * (Real.log (ω / α) / 2)) = ω / α := by
      rw [show 2 * (Real.log (ω / α) / 2) = Real.log (ω / α) by ring, Real.exp_log (by positivity)]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    set y := Real.log (ω / α) / 2
    have hy : exp (-y) = (exp y)⁻¹ := Real.exp_neg y
    have hy2 : exp y * exp y = ω / α := by rw [← Real.exp_add, ← two_mul]; exact hx
    have hpos := Real.exp_pos y
    rw [hy]
    have hω' : ω = 1 - α := by linarith
    field_simp
    have : exp y * exp y * α = ω := by rw [hy2]; field_simp
    nlinarith [this]
  · have : Real.log (α / ω) = -Real.log (ω / α) := by
      rw [← Real.log_inv, inv_div]
    rw [this]; ring

/-- `ln x ≤ x − 1`, and the other side `1 − 1/x ≤ ln x`. -/
theorem ln_le_sub_one_form (x : ℝ) (hx : 0 < x) :
    1 - 1 / x ≤ Real.log x ∧ Real.log x ≤ x - 1 := by
  refine ⟨?_, Real.log_le_sub_one_of_pos hx⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  rw [one_div, Real.log_inv] at h
  rw [one_div]; linarith

/-- Between "clock per bit" and "log of the clock per bit": the gap is at least nothing, and
at most (x − 1)²/x; and it is nothing only at x = 1. -/
theorem gap_bounds (x : ℝ) (hx : 0 < x) :
    0 ≤ (x - 1) - Real.log x ∧ (x - 1) - Real.log x ≤ (x - 1) ^ 2 / x := by
  obtain ⟨h1, h2⟩ := ln_le_sub_one_form x hx
  refine ⟨by linarith, ?_⟩
  have : (x - 1) ^ 2 / x = x - 2 + 1 / x := by field_simp; ring
  rw [this]; linarith

theorem gap_zero_iff (x : ℝ) (hx : 0 < x) : (x - 1) - Real.log x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hne
    have := Real.log_lt_sub_one_of_pos hx hne
    linarith
  · rintro rfl; simp

/-- Shares a third bits (clock 2): the log is below 0.6932, the clock 2 is far above it. -/
theorem third_bits : 0.6931 < Real.log 2 ∧ Real.log 2 < 0.6932 ∧ (2 : ℝ) - Real.log 2 > 1.3 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Shares two thirds bits (clock 1/2): the log is negative, the clock positive. -/
theorem two_thirds_bits : Real.log (1 / 2) < 0 ∧ (0 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) - Real.log (1 / 2) > 1.1 := by
  have a := Real.log_two_gt_d9
  have : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [this]
  refine ⟨by linarith, by norm_num, by linarith⟩

/-- Near a horizon (clock to nothing) the log is unbounded below, the clock is small. -/
theorem near_horizon (M x : ℝ) (hx : 0 < x) (hxM : x ≤ exp (-M)) :
    Real.log x ≤ -M ∧ x ≤ exp (-M) := by
  refine ⟨?_, hxM⟩
  have := Real.log_le_log hx hxM
  rwa [Real.log_exp] at this

end TopDown.Horizon.BitAndClock
