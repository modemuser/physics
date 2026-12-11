import Mathlib

/-!
# The pace of hopping in a world that swells (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-067
**Shows:**
- Formalises top-down statements including pace_ceiling, pace_ceiling_dust, paper_one_breaks, links_carry, share_links, share_light.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.HoppingPace

/-- **The ceiling.** Bits made on the spot are not negative exactly when the pace is at most
`τ / (24 η⁵ h)`. -/
theorem pace_ceiling (p h τ η : ℝ) (hh : 0 < h) (hη : 0 < η) :
    0 ≤ h * τ - p * (24 * η ^ 5 * h ^ 2) ↔ p ≤ τ / (24 * η ^ 5 * h) := by
  have h5 : 0 < 24 * η ^ 5 * h := by positivity
  rw [le_div_iff₀ h5]
  constructor
  · intro e
    have : h * (p * (24 * η ^ 5 * h)) ≤ h * τ := by nlinarith
    exact le_of_mul_le_mul_left this hh
  · intro e
    have : h * (p * (24 * η ^ 5 * h)) ≤ h * τ := mul_le_mul_of_nonneg_left e hh.le
    nlinarith

/-- For matter alone the ceiling falls as one over the budget. -/
theorem pace_ceiling_dust (B c : ℝ) (hB : B ≠ 0) (hc : c ≠ 0) :
    (B / 2) / (24 * (B / 2) ^ 5 * (c / B ^ 3)) = 2 / (3 * c * B) := by
  field_simp
  ring

/-- **Paper one's pace breaks.** Every thing hopping every step, the bits made on the spot are
negative once `c B > 2/3`. -/
theorem paper_one_breaks (B c : ℝ) (hB : 0 < B) (hc : 0 < c) (hbig : 2 / 3 < c * B) :
    c / B ^ 3 * (B / 2) - 1 * (24 * (B / 2) ^ 5 * (c / B ^ 3) ^ 2) < 0 := by
  have e : c / B ^ 3 * (B / 2) - 1 * (24 * (B / 2) ^ 5 * (c / B ^ 3) ^ 2)
      = c / (2 * B ^ 2) * (1 - 3 / 2 * (c * B)) := by
    field_simp
    ring
  rw [e]
  have h1 : 0 < c / (2 * B ^ 2) := by positivity
  have h2 : 1 - 3 / 2 * (c * B) < 0 := by linarith
  exact mul_neg_of_pos_of_neg h1 h2

/-- With the pace `1/B` as many things leave a cell in a step as at budget one. -/
theorem links_carry (B : ℝ) (hB : B ≠ 0) : 1 / B * B = 1 := by field_simp

/-- **The links' pace keeps the share.** -/
theorem share_links (B c : ℝ) (hB : B ≠ 0) :
    1 / B * (24 * (B / 2) ^ 5 * (c / B ^ 3) ^ 2) / (c / B ^ 3 * (B / 2)) = 3 / 2 * c := by
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp
    ring

/-- The far light's pace lets the share die away. -/
theorem share_light (B c : ℝ) (hB : B ≠ 0) :
    1 / B ^ 2 * (24 * (B / 2) ^ 5 * (c / B ^ 3) ^ 2) / (c / B ^ 3 * (B / 2)) = 3 / 2 * c / B := by
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp
    ring

/-- **Paper one's steady states survive any pace.** `a`, `e` are the neighbours' means of ticks and
bits; matter marks the share `k` of the ticks that arrive. -/
theorem lazy_steady (p k τ η a e : ℝ) (hp : p ≠ 0) :
    (τ = τ + p * (a - τ) - p * (k * a) ∧ η = η + p * (e - η) + p * (k * a))
      ↔ (τ = (1 - k) * a ∧ η = e + k * a) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : p * (a - τ - k * a) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hp
      linarith
    · have : p * (e - η + k * a) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hp
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [h1]; ring
    · rw [h2]; ring

end TopDown.Cosmos.HoppingPace
