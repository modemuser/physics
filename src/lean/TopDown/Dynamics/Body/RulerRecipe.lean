import Mathlib

/-!
# Sharing a table among dwell, one direction and the frame's tilts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-039
**Shows:**
- Formalises top-down statements including recipe_table, one_part_no_tilt, two_parts_spread, three_parts_spread, two_parts_bound.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.RulerRecipe

open Matrix

variable {R : Type*} [CommRing R]

/-- The recipe. With unit frame directions, `v a ^ 2 = T a a` and products `−T a b + v a * v b` off the
diagonal, the frame's products less the direction's part are the table `1 − T`, entry by entry. -/
theorem recipe_table (n : Fin 3 → Fin 3 → R) (v : Fin 3 → R) (T : Fin 3 → Fin 3 → R)
    (hunit : ∀ a, n a ⬝ᵥ n a = 1) (hd : ∀ a, v a ^ 2 = T a a)
    (ht : ∀ a b, a ≠ b → n a ⬝ᵥ n b = -T a b + v a * v b) (a b : Fin 3) :
    n a ⬝ᵥ n b - v a * v b = (if a = b then 1 else 0) - T a b := by
  by_cases h : a = b
  · subst h
    rw [hunit, ← hd a]; simp; ring
  · rw [ht a b h]; simp [h]

/-- One part needs no tilts: for `T = t tᵀ` and `v = t` the products the frame must have vanish. -/
theorem one_part_no_tilt (t : Fin 3 → R) (a b : Fin 3) : -(t a * t b) + t a * t b = 0 := by ring

/-- Two parts `T = t tᵀ + u uᵀ`: the diagonal entries' product less the square of the off-diagonal entry
is a square. So `(T a b)² ≤ T a a · T b b`, and it is an equality only if the parts lie along each other
in the plane of `a` and `b`. This is the room the tilts fill. -/
theorem two_parts_spread (t u : Fin 3 → R) (a b : Fin 3) :
    (t a ^ 2 + u a ^ 2) * (t b ^ 2 + u b ^ 2) - (t a * t b + u a * u b) ^ 2 = (t a * u b - t b * u a) ^ 2 := by
  ring

/-- Three parts: the same, as a sum of three squares. -/
theorem three_parts_spread (t u w : Fin 3 → R) (a b : Fin 3) :
    (t a ^ 2 + u a ^ 2 + w a ^ 2) * (t b ^ 2 + u b ^ 2 + w b ^ 2) - (t a * t b + u a * u b + w a * w b) ^ 2
      = (t a * u b - t b * u a) ^ 2 + (t a * w b - t b * w a) ^ 2 + (u a * w b - u b * w a) ^ 2 := by
  ring

/-- Over the reals, for two parts the off-diagonal entry is bounded by the diagonal ones. -/
theorem two_parts_bound (t u : Fin 3 → ℝ) (a b : Fin 3) :
    (t a * t b + u a * u b) ^ 2 ≤ (t a ^ 2 + u a ^ 2) * (t b ^ 2 + u b ^ 2) := by
  nlinarith [two_parts_spread t u a b, sq_nonneg (t a * u b - t b * u a)]

end TopDown.Dynamics.Body.RulerRecipe
