import TopDown.Body.TwoWritings

/-!
# Two bodies at rest, each writing its own rate over the ruler (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-096, STA-071
**Shows:**
- Formalises top-down statements including writes_no_more_than_alone, one_body_alone_unchanged, pull_is_product_of_writings, pulls_cancel, clock_slope, seen_from_far.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.TwoBodiesOwnRate

/-- **Each writes more than nothing and no more than alone.** -/
theorem writes_no_more_than_alone (μ σ u : ℝ) (hμ : 0 < μ) (hu : 0 ≤ u)
    (h : σ * (1 + u) ^ 2 = μ) : 0 < σ ∧ σ ≤ μ := by
  have h1 : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith
  have hpos : 0 < (1 + u) ^ 2 := by nlinarith
  have hσ : 0 < σ := by
    by_contra hneg
    have hneg' : σ ≤ 0 := not_lt.mp hneg
    nlinarith
  exact ⟨hσ, by nlinarith⟩

/-- **One body alone is unchanged.** -/
theorem one_body_alone_unchanged (μ σ : ℝ) (h : σ * (1 + 0 * σ) ^ 2 = μ) : σ = μ := by
  simpa using h

/-- **The pull is the product of the two writings**, twice. -/
theorem pull_is_product_of_writings (μ1 σ1 σ2 u1 : ℝ) (hu : 1 + u1 ≠ 0)
    (h1 : σ1 * (1 + u1) ^ 2 = μ1) :
    μ1 * (2 / (1 + u1) ^ 2) * σ2 = 2 * σ1 * σ2 := by
  rw [← h1]
  field_simp

/-- **The pulls cancel.** -/
theorem pulls_cancel (μ1 μ2 σ1 σ2 u1 u2 : ℝ) (hu1 : 1 + u1 ≠ 0) (hu2 : 1 + u2 ≠ 0)
    (h1 : σ1 * (1 + u1) ^ 2 = μ1) (h2 : σ2 * (1 + u2) ^ 2 = μ2) :
    μ1 * (2 / (1 + u1) ^ 2) * σ2 = μ2 * (2 / (1 + u2) ^ 2) * σ1 := by
  rw [pull_is_product_of_writings μ1 σ1 σ2 u1 hu1 h1, pull_is_product_of_writings μ2 σ2 σ1 u2 hu2 h2]
  ring

/-- **The slope of the clock in the field** is `−2/(1 + u)²`: what `pull_is_product_of_writings`
uses. -/
theorem clock_slope (u : ℝ) (hu : 1 + u ≠ 0) :
    HasDerivAt (fun v : ℝ => (1 - v) / (1 + v)) (-(2 / (1 + u) ^ 2)) u := by
  have h := TopDown.Body.WriteAndTick.forced_is_slope_of_rate 1 u hu
  have e : (-2 * (1 / (1 + u) ^ 2) : ℝ) = -(2 / (1 + u) ^ 2) := by ring
  rw [e] at h
  simpa using h

/-- **Seen from far.** -/
theorem seen_from_far (μ1 μ2 σ1 σ2 k : ℝ) (h1 : σ1 * (1 + k * σ2) ^ 2 = μ1)
    (h2 : σ2 * (1 + k * σ1) ^ 2 = μ2) :
    (μ1 + μ2) - (σ1 + σ2) = 4 * k * σ1 * σ2 + k ^ 2 * σ1 * σ2 * (σ1 + σ2) :=
  TopDown.Body.TwoWritings.short_by_twice μ1 μ2 σ1 σ2 k h1 h2

/-- **Against the static paper's cell**, at one and the same field `u`. -/
theorem against_the_static_cell (μ u : ℝ) (hu : 1 + u ≠ 0) :
    μ / (1 + u) ^ 2 * ((1 - u) * (1 + u) ^ 2) = μ * (1 - u) := by
  field_simp

end TopDown.Statics.Bodies.TwoBodiesOwnRate
