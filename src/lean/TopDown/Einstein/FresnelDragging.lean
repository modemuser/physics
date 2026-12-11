import Mathlib

/-!
# The three flow links, from the bottom (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-078
**Shows:**
- Formalises top-down statements including end_shares_no_curl, uneven_hop_drift, fresnel_share, speeds_add, carried_at_wall, not_carried_far.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.FresnelDragging

/-- A reading from the shares at a link's ends gives no curl. -/
theorem end_shares_no_curl (G' : ℝ) (a : Fin 3 → ℝ) :
    G' * (a 1 * a 2 - a 2 * a 1) = 0 ∧ G' * (a 2 * a 0 - a 0 * a 2) = 0 ∧
      G' * (a 0 * a 1 - a 1 * a 0) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- An uneven hop is a drift: four links with `dₓ = 1`, four with `dₓ = −1`. -/
theorem uneven_hop_drift (f : ℝ) : 4 * (1 * ((1 + f * 1) / 8)) + 4 * (-1 * ((1 + f * (-1)) / 8)) = f := by
  ring

/-- **Carried along by one less the square of light's speed.** -/
theorem fresnel_share (L N V : ℝ) (hL : L ≠ 0) : (L ^ 2 - N ^ 2) * V / L ^ 2 = V * (1 - (N / L) ^ 2) := by
  field_simp

/-- **Two speeds added.** -/
theorem speeds_add (c V : ℝ) (h : 1 + c * V ≠ 0) :
    (c + V) / (1 + c * V) = c + V * (1 - c ^ 2) - V ^ 2 * c * (1 - c ^ 2) / (1 + c * V) := by
  field_simp
  ring

/-- Wholly carried at a wall. -/
theorem carried_at_wall (L V : ℝ) : V * (1 - (0 / L) ^ 2) = V := by simp

/-- Not carried far away. -/
theorem not_carried_far (V : ℝ) : V * (1 - ((1 : ℝ) / 1) ^ 2) = 0 := by simp

/-- **Waiting at what moves gives Fresnel's share.** -/
theorem waiting_gives_fresnel (c V : ℝ) (h : 1 - (1 - c) * V ≠ 0) :
    V + (1 - V) * c / (1 - (1 - c) * V) =
      c + V * (1 - c ^ 2) - c ^ 2 * (1 - c) * V ^ 2 / (1 - (1 - c) * V) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 - (1 - c) * V := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  have key : (V * D + (1 - V) * c) = (c + V * (1 - c ^ 2)) * D - c ^ 2 * (1 - c) * V ^ 2 := by
    rw [hD]; ring
  have l : V + (1 - V) * c / D = (V * D + (1 - V) * c) / D := by field_simp
  have r : c + V * (1 - c ^ 2) - c ^ 2 * (1 - c) * V ^ 2 / D
      = ((c + V * (1 - c ^ 2)) * D - c ^ 2 * (1 - c) * V ^ 2) / D := by field_simp
  rw [l, r, key]

/-- **The flow's four is Fresnel's share for a weak field.** -/
theorem four_is_fresnel (u : ℝ) (hu : 1 + u ≠ 0) :
    1 - ((1 - u) / (1 + u) / (1 + u) ^ 2) ^ 2 =
      u * (8 + 14 * u + 20 * u ^ 2 + 15 * u ^ 3 + 6 * u ^ 4 + u ^ 5) / (1 + u) ^ 6 := by
  field_simp
  ring

/-- **The wait in bits:** nodes along the link times bits between two ticks. -/
theorem wait_in_bits (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    (2 * ω) ^ 2 / (α / ω) = (2 * ω) ^ 2 * (ω / α) := by
  field_simp

/-- The mean number of bits before the next tick. -/
theorem bits_between_ticks (α ω : ℝ) (hα : 0 < α) (hω : 0 ≤ ω) (hb : α + ω = 1) :
    ∑' n : ℕ, (n : ℝ) * ω ^ n * α = ω / α := by
  have hlt : ‖ω‖ < 1 := by
    rw [Real.norm_of_nonneg hω]; linarith
  rw [tsum_mul_right, tsum_coe_mul_geometric_of_norm_lt_one hlt]
  have : 1 - ω = α := by linarith
  rw [this]; field_simp

/-- Far away: one step a cell. -/
theorem wait_far : (2 * (1 / 2 : ℝ)) ^ 2 * ((1 / 2) / (1 / 2)) = 1 := by norm_num

/-- Clock times ruler is the product of the shares. -/
theorem clock_times_ruler (α ω : ℝ) (hω : ω ≠ 0) : α / ω * (2 * ω) ^ 2 = 4 * α * ω := by
  field_simp
  ring

end TopDown.Einstein.FresnelDragging
