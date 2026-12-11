import Mathlib

/-!
# The hop as a pair event (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including handshake_paper_one, handshake_alike, handshake_flow, budget_step, node_rule_is_a_share, count_ruler_swells.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.PairHop

/-- With budget one at both ends every thing hops. -/
theorem handshake_paper_one : (1 : ℝ) / (1 * 1) = 1 := by norm_num

/-- With budgets alike the pace is `1/B²`. -/
theorem handshake_alike (B : ℝ) : 1 / (B * B) = 1 / B ^ 2 := by rw [sq]

/-- What flows along a link, there less back. -/
theorem handshake_flow (c1 c2 B1 B2 : ℝ) :
    c1 * (1 / (B1 * B2)) - c2 * (1 / (B2 * B1)) = (c1 - c2) / (B1 * B2) := by
  rw [mul_comm B2 B1]; ring

/-- **One over the budget spreads.** `m` is the neighbours' mean of `1/B`; `aτ`, `aη` are what
arrives of ticks and bits, which add to `1/B` when the neighbours' ticks and bits add to their
budgets. -/
theorem budget_step (τ η m aτ aη : ℝ) (hB : τ + η ≠ 0) (harr : aτ + aη = 1 / (τ + η)) :
    (τ - τ / (τ + η) * m + aτ) + (η - η / (τ + η) * m + aη)
      = (τ + η) - (m - 1 / (τ + η)) := by
  have h1 : τ / (τ + η) * m + η / (τ + η) * m = m := by
    field_simp
  linarith

/-- **Paper one's node rule is a share:** it does not change when every count grows by one factor. -/
theorem node_rule_is_a_share (K s τ η : ℝ) (hs : s ≠ 0) (_hB : τ + η ≠ 0) :
    K * (s * η / (s * τ + s * η)) ^ 2 = K * (η / (τ + η)) ^ 2 := by
  have : s * η / (s * τ + s * η) = η / (τ + η) := by
    rw [← mul_add, mul_div_mul_left _ _ hs]
  rw [this]

/-- The ruler of the swelling world grows as the factor squared. -/
theorem count_ruler_swells (s η : ℝ) : (2 * (s * η)) ^ 2 = s ^ 2 * (2 * η) ^ 2 := by ring

/-- **A wait that is alike for ticks and bits keeps the shares.** -/
theorem dwell_keeps_shares (w vτ vη : ℝ) (hw : w ≠ 0) (_hv : vτ + vη ≠ 0) :
    w * vτ / (w * vτ + w * vη) = vτ / (vτ + vη) := by
  rw [← mul_add, mul_div_mul_left _ _ hw]

/-- **One node a step.** -/
theorem node_by_node_pace (η : ℝ) (hη : 0 < η) :
    (2 * (η * (2 * η) ^ 2)) ^ (-(2 : ℝ) / 3) = 1 / (2 * η) ^ 2 := by
  have h2 : 0 < 2 * η := by positivity
  have e : 2 * (η * (2 * η) ^ 2) = (2 * η) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [e, ← Real.rpow_mul h2.le, show (3 : ℝ) * (-(2 : ℝ) / 3) = -(2 : ℝ) by ring,
    Real.rpow_neg h2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

end TopDown.Chi.PairHop
