import Mathlib

/-!
# Two swelling worlds are one family (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-066
**Shows:**
- Formalises top-down statements including split_density, boosted_world, matter_alone, space_must_mark, heat_balance, arriving_share.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.TwoWorlds

open Finset

/-- The density a cell counts as holding, from the bits that arrive. -/
theorem split_density (h η d lapη ρ8 : ℝ) (hη : η ≠ 0) (hlap : lapη = 2 * d)
    (hE : 12 * h ^ 2 - lapη / (4 * η ^ 5) = ρ8) : ρ8 = 12 * h ^ 2 - d / (2 * η ^ 5) := by
  rw [← hE, hlap]
  field_simp
  ring

/-- All bits made on the spot: the boosted world. -/
theorem boosted_world (h η ρ8 : ℝ) (hE : 12 * h ^ 2 - (2 * 0) / (4 * η ^ 5) = ρ8) :
    ρ8 = 12 * h ^ 2 := by
  rw [← hE]; simp

/-- The cell counts as empty exactly when `24 η⁵ h²` bits arrive. -/
theorem matter_alone (h η d : ℝ) (hη : η ≠ 0) :
    12 * h ^ 2 - d / (2 * η ^ 5) = 0 ↔ d = 24 * η ^ 5 * h ^ 2 := by
  have h5 : η ^ 5 ≠ 0 := pow_ne_zero 5 hη
  constructor
  · intro e
    field_simp at e
    linarith
  · intro e
    rw [e]
    field_simp
    ring

/-- **Space must mark.** If the density is not negative, at least `h τ − 24 η⁵ h²` of the bits a
cell gains are made on the spot. -/
theorem space_must_mark (h τ η g d : ℝ) (hη : 0 < η) (hsplit : h * τ = g + d)
    (hpos : 0 ≤ 12 * h ^ 2 - d / (2 * η ^ 5)) : h * τ - 24 * η ^ 5 * h ^ 2 ≤ g := by
  have h5 : 0 < η ^ 5 := pow_pos hη 5
  have hd : d ≤ 24 * η ^ 5 * h ^ 2 := by
    have : d / (2 * η ^ 5) ≤ 12 * h ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  linarith

/-- **Friedmann as a balance of heat.** -/
theorem heat_balance {ι : Type*} (E : Finset ι) (d η : ι → ℝ) (h heat : ℝ)
    (harr : ∑ x ∈ E, d x = heat) (hE : ∀ x ∈ E, d x = 24 * η x ^ 5 * h ^ 2) :
    heat = 24 * h ^ 2 * ∑ x ∈ E, η x ^ 5 := by
  rw [← harr, sum_congr rfl hE, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- The share of a far cell's bits that arrive by hopping grows with the budget. -/
theorem arriving_share (B c : ℝ) (hB : B ≠ 0) :
    24 * (B / 2) ^ 5 * (c / B ^ 3) / (B / 2) = 3 / 2 * c * B := by
  field_simp
  ring

/-- **The clock's equation with the budget alike.** -/
theorem clock_residual (B η h : ℝ) (hη : η ≠ 0) :
    (η * (-(48 * η ^ 5 * h ^ 2)) - (B - η) * (48 * η ^ 5 * h ^ 2)) / (16 * η ^ 6)
        - (12 * h ^ 2 * (B - η) / η + 6 * (-(3 * h ^ 2)))
      = 30 * h ^ 2 * (1 - B / (2 * η)) := by
  field_simp
  ring

/-- Far from the masses, where the bits are half the budget, it holds. -/
theorem clock_far (B h : ℝ) (hB : B ≠ 0) : 30 * h ^ 2 * (1 - B / (2 * (B / 2))) = 0 := by
  field_simp
  ring

end TopDown.Cosmos.TwoWorlds
