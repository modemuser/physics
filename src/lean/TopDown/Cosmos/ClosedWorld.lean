import Mathlib

/-!
# A closed world: what the empty cells must pay (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-064, WAL-065
**Shows:**
- Formalises top-down statements including closed_gauss, rate_first_order, rate_second_order, friedmann_uniform, dust_rate, budget_cubed.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.ClosedWorld

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Second differences add to nothing on a closed world.** -/
theorem closed_gauss (P : ι → ι → ℝ) (hcol : ∀ y, ∑ x, P x y = 1) (f : ι → ℝ) :
    ∑ x, (∑ y, P x y * f y - f x) = 0 := by
  rw [sum_sub_distrib, sum_comm]
  have : ∀ y, ∑ x, P x y * f y = f y := fun y => by rw [← sum_mul, hcol y, one_mul]
  rw [sum_congr rfl fun y _ => this y, sub_self]

omit [Fintype ι] in
/-- **Hopping: the rate goes as the matter.** -/
theorem rate_first_order (lap α : ι → ℝ) (h S : ℝ) (E : Finset ι)
    (hS : ∑ x ∈ E, lap x = S) (hE : ∀ x ∈ E, lap x = 2 * h * α x) :
    h * (2 * ∑ x ∈ E, α x) = S := by
  rw [← hS, sum_congr rfl hE, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by ring

omit [Fintype ι] in
/-- **The energy equation: the rate squared goes as the matter.** -/
theorem rate_second_order (lap ω : ι → ℝ) (h S : ℝ) (E : Finset ι)
    (hS : ∑ x ∈ E, lap x = S) (hE : ∀ x ∈ E, lap x = 48 * ω x ^ 5 * h ^ 2) :
    h ^ 2 * (48 * ∑ x ∈ E, ω x ^ 5) = S := by
  rw [← hS, sum_congr rfl hE, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- **Friedmann's equation from the sum.** -/
theorem friedmann_uniform [Nonempty ι] (lap ρ : ι → ℝ) (w h : ℝ) (hw : w ≠ 0)
    (hG : ∑ x, lap x = 0)
    (hE : ∀ x, lap x = 48 * w ^ 5 * h ^ 2 - 32 * Real.pi * ρ x * w ^ 5) :
    3 * (2 * h) ^ 2 = 8 * Real.pi * ((∑ x, ρ x) / Fintype.card ι) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ x, (48 * w ^ 5 * h ^ 2 - 32 * Real.pi * ρ x * w ^ 5) = 0 := by
    rw [← hG]; exact sum_congr rfl fun x _ => (hE x).symm
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : ∑ x, 32 * Real.pi * ρ x * w ^ 5 = 32 * Real.pi * w ^ 5 * ∑ x, ρ x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [h2] at h1
  have h5 : w ^ 5 ≠ 0 := pow_ne_zero 5 hw
  field_simp
  have h3 : w ^ 5 * (48 * h ^ 2 * (Fintype.card ι : ℝ) - 32 * Real.pi * ∑ x, ρ x) = 0 := by
    linarith
  have h4 := (mul_eq_zero.mp h3).resolve_left h5
  linarith

/-! ## A closed world of matter alone: the sum sets the rate -/

/-- **The dust law.** With the bits at half the budget `B` in all `n` empty cells and matter that
puts in `S₀/B` (it marks only the ticks that were there), the sum over the closed world gives
`h² = (2/3) S₀ / (n B⁶)`: the rate falls as the cube of the budget. -/
theorem dust_rate (S0 B n h : ℝ) (hB : B ≠ 0) (hn : n ≠ 0)
    (hsum : h ^ 2 * (48 * (n * (B / 2) ^ 5)) = S0 / B) : h ^ 2 = 2 / 3 * S0 / (n * B ^ 6) := by
  field_simp at hsum ⊢
  linarith

/-- **The cube of the budget grows evenly.** If the budget grows at the rate `h = c/B³` of itself,
`B³` grows at the fixed rate `3c`; the scale of space, `B²`, then goes as time to the power `2/3`. -/
theorem budget_cubed (B : ℝ → ℝ) (c t : ℝ) (h0 : B t ≠ 0)
    (hd : HasDerivAt B (c / B t ^ 3 * B t) t) : HasDerivAt (fun s => B s ^ 3) (3 * c) t := by
  have h := hd.pow 3
  have e : ((3 : ℕ) : ℝ) * B t ^ (3 - 1) * (c / B t ^ 3 * B t) = 3 * c := by
    norm_num
    field_simp
  rw [e] at h
  exact h

/-! ## The rule in time on a closed world: a swing, not a decay -/

/-- A cosine obeys the rule in time on a pattern: `a(t+1) + a(t−1) = 2 cos θ · a(t)`. -/
theorem swing (θ t : ℝ) :
    Real.cos ((t + 1) * θ) + Real.cos ((t - 1) * θ) = 2 * Real.cos θ * Real.cos (t * θ) := by
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
  ring

/-- On a pattern `φ` that the mean with matter multiplies by `μ`, the rule in time
`τ(t+1) = 2 M τ(t) − τ(t−1)` carries `a(t) φ` to `a(t+1) φ` whenever `a(t+1) + a(t−1) = 2 μ a(t)`. -/
theorem swing_on_pattern (μ φ a0 a1 a2 : ℝ) (ha : a2 + a0 = 2 * μ * a1) :
    2 * (μ * (a1 * φ)) - a0 * φ = a2 * φ := by
  linear_combination (-φ) * ha

/-- **The square of the swing's rate is the hopping's rate.** With `cos θ = 1 − Γ`,
`(2 sin (θ/2))² = 2Γ`: where hopping decays at `Γ`, the rule in time swings at `θ ≈ √(2Γ)`. -/
theorem swing_rate (θ Γ : ℝ) (h : Real.cos θ = 1 - Γ) : (2 * Real.sin (θ / 2)) ^ 2 = 2 * Γ := by
  have h2 : Real.sin (θ / 2) ^ 2 = 1 / 2 - Real.cos (2 * (θ / 2)) / 2 := Real.sin_sq_eq_half_sub _
  rw [show 2 * (θ / 2) = θ by ring, h] at h2
  rw [mul_pow, h2]
  ring

end TopDown.Cosmos.ClosedWorld
