import Mathlib

/-!
# The tilt formula (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-039
**Shows:**
- Formalises top-down statements including tilt_formula, tilt_equal, tilt_equal_parts, tilt_square.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.TiltFormula

open Matrix

variable {R : Type*} [CommRing R]

/-- The standard basis of three-space. -/
def e (a : Fin 3) : Fin 3 → R := Pi.single a 1

/-- A direction turned by `τ`, to first order: `e_a + τ × e_a`. -/
def turned (τ : Fin 3 → R) (a : Fin 3) : Fin 3 → R := e a + crossProduct τ (e a)

/-- **The tilt formula.** For two different directions, each turned by its own `τ`,
`n_a · n_b = (τ_a − τ_b) · (e_a × e_b) + (τ_a × e_a) · (τ_b × e_b)`. -/
theorem tilt_formula (τ : Fin 3 → Fin 3 → R) (a b : Fin 3) (hab : a ≠ b) :
    turned (τ a) a ⬝ᵥ turned (τ b) b
      = (τ a - τ b) ⬝ᵥ crossProduct (e a) (e b)
        + crossProduct (τ a) (e a) ⬝ᵥ crossProduct (τ b) (e b) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (simp [turned, e, cross_apply, dotProduct, Fin.sum_univ_three]; ring)

/-- **Equal turnings give no first-order part.** If every direction is turned by the same `τ`,
only the second-order part is left. -/
theorem tilt_equal (τ : Fin 3 → R) (a b : Fin 3) (hab : a ≠ b) :
    turned τ a ⬝ᵥ turned τ b = crossProduct τ (e a) ⬝ᵥ crossProduct τ (e b) := by
  have h := tilt_formula (fun _ => τ) a b hab
  simpa using h

/-- With equal turnings what is left is minus the product of two parts of `τ`. -/
theorem tilt_equal_parts (τ : Fin 3 → R) (a b : Fin 3) (hab : a ≠ b) :
    turned τ a ⬝ᵥ turned τ b = -(τ a * τ b) := by
  rw [tilt_equal τ a b hab]
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (simp [e, cross_apply, dotProduct, Fin.sum_univ_three]; try ring)

/-- **A turned direction against itself** has no first-order part:
`n_a · n_a = 1 + |τ_a × e_a|²`. -/
theorem tilt_square (τ : Fin 3 → R) (a : Fin 3) :
    turned τ a ⬝ᵥ turned τ a = 1 + crossProduct τ (e a) ⬝ᵥ crossProduct τ (e a) := by
  fin_cases a <;>
    (simp [turned, e, cross_apply, dotProduct, Fin.sum_univ_three]; try ring)

end TopDown.Dynamics.Body.TiltFormula
