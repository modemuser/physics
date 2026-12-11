import TopDown.Einstein.RulerRepair

/-!
# The field does not write itself (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-094, EIN-095, WAL-106
**Shows:**
- Formalises top-down statements including self_writing_is_a_change_of_quantity, plain_in_the_other_quantity, whole_in_the_counts_is_half_in_another, shortfall_is_energy_and_spread.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Weak field, first order; the packet is wide and part of it reaches the centre. The partner's term is put in by hand (the centre is kept still). By hand only: that in Einstein the ruler by direction takes up the ringing part.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.FieldDoesNotWrite

open TopDown.Einstein.RulerRepair

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- **A field that seems to write itself is another quantity that adds plainly.** -/
theorem self_writing_is_a_change_of_quantity (Ψ E c : A) (hE : ∀ i, D i E = c * E * D i Ψ) :
    D 0 (E * D 0 Ψ) + D 1 (E * D 1 Ψ) + D 2 (E * D 2 Ψ) = E * (lap D Ψ + c * grad2 D Ψ) := by
  simp only [Derivation.leibniz, smul_eq_mul, hE, lap, grad2]
  ring

/-- So where `Ψ` writes `c` times the square of its slope and a body writes `s`, the other
quantity has nothing written in empty space and the body's writing is `E·s`. -/
theorem plain_in_the_other_quantity (Ψ E c s : A) (hE : ∀ i, D i E = c * E * D i Ψ)
    (h : lap D Ψ = -s - c * grad2 D Ψ) :
    D 0 (E * D 0 Ψ) + D 1 (E * D 1 Ψ) + D 2 (E * D 2 Ψ) = -(E * s) := by
  rw [self_writing_is_a_change_of_quantity D Ψ E c hE, h]
  ring

/-- **The whole in the counts is the half in another quantity.** -/
theorem whole_in_the_counts_is_half_in_another (u : A) :
    lap D (u + u + u * u) =
      ((1 + u) * lap D u + (1 + u) * lap D u) + (grad2 D u + grad2 D u) := by
  simp only [lap, grad2, Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-- **The doubled shortfall is energy and the change of the spread.** -/
theorem shortfall_is_energy_and_spread (M K V W : ℝ) :
    M + K + V - 2 * W = (M + K - W) + (2 * (V - W)) / 2 := by
  ring

end TopDown.Einstein.FieldDoesNotWrite
