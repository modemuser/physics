import TopDown.Quantum.GridAtRest

/-!
# Two bodies at rest, at any strength: the exact clock (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-061, BOD-062, QUA-043, QUA-044
**Shows:**
- Formalises top-down statements including clock_from_field, far_mass_exact, pair_once_exact, clock_first_order, far_mass_static_rule, two_rules_differ.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.GridAtRestExact

/-- The exact clock at a distance `d` from a body of amount `b`. -/
noncomputable def clock (b d : ℝ) : ℝ := (2 * d - b) / (2 * d + b)

/-- The clock is `(1 − u)/(1 + u)` with `u = b/(2d)`. -/
theorem clock_from_field (b d : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    clock b d = (1 - b / (2 * d)) / (1 + b / (2 * d)) := by
  unfold clock
  have h1 : 2 * d + b ≠ 0 := ne_of_gt (by linarith)
  have h2 : (2 * d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h3 : 1 + b / (2 * d) ≠ 0 := ne_of_gt (by positivity)
  field_simp

/-- **Each side sees mass times the exact clock.** -/
theorem far_mass_exact (a b d : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    a + b = b * (1 + a / (2 * d)) + a * (1 + b / (2 * d)) * clock b d := by
  unfold clock
  have h1 : 2 * d + b ≠ 0 := ne_of_gt (by linarith)
  have h2 : d ≠ 0 := ne_of_gt hd
  field_simp
  ring

/-- **The pair is counted once, exactly.** -/
theorem pair_once_exact (a b d : ℝ) (hd : d ≠ 0) :
    a + b = a * (1 + b / (2 * d)) + b * (1 + a / (2 * d)) - a * b / d := by
  field_simp
  ring

/-- **The exact clock against its first order.** -/
theorem clock_first_order (b d : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    clock b d = GridAtRest.clock b d + b ^ 2 / (d * (2 * d + b)) := by
  unfold clock GridAtRest.clock
  have h1 : 2 * d + b ≠ 0 := ne_of_gt (by linarith)
  have h2 : d ≠ 0 := ne_of_gt hd
  field_simp
  ring

/-- **With the static paper's source rule.** `G` stands for one over the distance. -/
theorem far_mass_static_rule (a b P Q G : ℝ) (hP : a = P * (1 - b * G / 2))
    (hQ : b = Q * (1 - a * G / 2)) :
    a + b = Q + P * (1 - b * G / 2) * (1 - Q * G / 2) := by
  linear_combination (1 - Q * G / 2) * hP + hQ

/-- **The two differ at second order.** -/
theorem two_rules_differ (u : ℝ) (hu : 1 + u ≠ 0) :
    (1 - u) / (1 + u) - (1 - u) ^ 2 = u ^ 2 * (1 - u) / (1 + u) := by
  field_simp
  ring

/-! ## Three source rules at rest, and what a holder must write

With `u` the other body's field where a body of own mass `M` sits, the crystal has three rules
for what that body writes: the static paper's `M·(1 − u)` (`HalfPotential.source_half`), the
dynamic paper's forced source `M/(1 + u)²` (`ForcedSource.forcedSource_rest`), and the one that
makes the far mass exactly mass times clock, `M/(1 + u)` (`far_mass_exact`). -/

/-- **What a holder must write** for the forced source to give mass times clock exactly:
`M·u/(1 + u)²` for each body. To first order it is `M·u`, which for two bodies adds up to
`ForcedSource.pair_held`'s `m₁m₂/d`. -/
theorem holder_must_write (M u : ℝ) (hu : 1 + u ≠ 0) :
    M / (1 + u) ^ 2 + M * u / (1 + u) ^ 2 = M / (1 + u) := by
  field_simp

/-- **The static paper's rule falls short of it** by `M·u²/(1 + u)`: second order. -/
theorem static_rule_short (M u : ℝ) (hu : 1 + u ≠ 0) :
    M / (1 + u) - M * (1 - u) = M * u ^ 2 / (1 + u) := by
  field_simp
  ring

end TopDown.Quantum.GridAtRestExact
