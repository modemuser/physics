import Mathlib

/-!
# Nodes that swell (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-006, STA-007, STA-025, WAL-068
**Shows:**
- Formalises top-down statements including paper_one_shape, fixed_rate_exact, fixed_rate_mass, new_bit_pairs, pairs_swell, pairs_static.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.NodesSwell

/-- With budgets alike, the ruler of the shares against far away is the ruler of the counts. -/
theorem paper_one_shape (η η0 B : ℝ) (hB : B ≠ 0) (h0 : η0 ≠ 0) :
    (η / B) ^ 2 / (η0 / B) ^ 2 = (η / η0) ^ 2 := by
  field_simp

/-- **Removal at a fixed rate, solved.** Left: the rate of change of the node count, using
`p' = h p`, `q' = −h q`. Right: births less removals. -/
theorem fixed_rate_exact (A D h p q : ℝ) (hD : D ≠ 0) (hp : D + 2 * h ≠ 0) (hm : D - 2 * h ≠ 0) :
    A * (2 * p * (h * p) / (D + 2 * h) + 2 * q * (-h * q) / (D - 2 * h)
        + 2 * ((h * p) * q + p * (-h * q)) / D)
      = A * (p + q) ^ 2 - D * (A * (p ^ 2 / (D + 2 * h) + q ^ 2 / (D - 2 * h) + 2 * p * q / D)) := by
  field_simp
  ring

/-- **The lag is unlike near and far:** the part with the mass is too large by `1 + 2h/D`. -/
theorem fixed_rate_mass (D h p q : ℝ) (hD : D ≠ 0) (hp : D + 2 * h ≠ 0) (hp0 : p ≠ 0) :
    (2 * p * q / D) / (p ^ 2 / (D + 2 * h)) = (1 + 2 * h / D) * (2 * p * q / p ^ 2) := by
  field_simp

/-- **A new bit makes one pair with every bit that is there.** -/
theorem new_bit_pairs (η : ℝ) : (η + 1) * η / 2 - η * (η - 1) / 2 = η := by ring

/-- The pairs grow as the factor squared. -/
theorem pairs_swell (s η : ℝ) : (s * η) ^ 2 / 2 = s ^ 2 * (η ^ 2 / 2) := by ring

/-- At budget one the pairs against far away are paper one's ruler. -/
theorem pairs_static (ω : ℝ) : (ω ^ 2 / 2) / ((1 / 2 : ℝ) ^ 2 / 2) = (2 * ω) ^ 2 := by
  field_simp

/-- **Whole numbers:** the mean number of pairs of bits against far away has no correction. -/
theorem pairs_coins (N p θ θ0 : ℝ) (hN : N * (N - 1) ≠ 0) (hp : p ≠ 0) (_h0 : θ0 ≠ 0) :
    (N * (N - 1) / 2 * p ^ 2 * θ ^ 2) / (N * (N - 1) / 2 * p ^ 2 * θ0 ^ 2) = (θ / θ0) ^ 2 := by
  have e : N * (N - 1) / 2 * p ^ 2 * θ ^ 2 = (N * (N - 1) / 2 * p ^ 2) * θ ^ 2 := by ring
  have e0 : N * (N - 1) / 2 * p ^ 2 * θ0 ^ 2 = (N * (N - 1) / 2 * p ^ 2) * θ0 ^ 2 := by ring
  have hc : N * (N - 1) / 2 * p ^ 2 ≠ 0 := by positivity
  rw [e, e0, mul_div_mul_left _ _ hc, div_pow]

end TopDown.Cosmos.NodesSwell
