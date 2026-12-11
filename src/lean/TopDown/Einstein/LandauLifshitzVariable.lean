import TopDown.Einstein.Twist

/-!
# The variable that obeys the one rule to all orders (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-045
**Shows:**
- Formalises top-down statements including gothic_space, gothic_product, ruler4_laplacian.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LandauLifshitzVariable

open TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares TopDown.Einstein.SixEquationsLeftover

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A} {χ ψ : A}

/-- **The space part is `1 − u₊u₋`.** -/
theorem gothic_space (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    Ntw χ ψ * (χ * ψ) ^ 3 / (χ * ψ) ^ 2 = χ + ψ - χ * ψ := by
  unfold Ntw; field_simp

/-- **Time part times space part is the ruler's fourth power.** -/
theorem gothic_product (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0) :
    (χ * ψ) ^ 3 / Ntw χ ψ * (Ntw χ ψ * (χ * ψ)) = (χ * ψ) ^ 4 := by
  have hN : Ntw χ ψ ≠ 0 := div_ne_zero hm (mul_ne_zero hχ hψ)
  field_simp

/-- **The Laplacian of the ruler's fourth power**, for harmonic tables. -/
theorem ruler4_laplacian (hχh : lap D χ = 0) (hψh : lap D ψ = 0) :
    lap D ((χ * ψ) ^ 4) =
      8 * (χ * ψ) ^ 3 * dot D χ ψ + 12 * (χ * ψ) ^ 2 * grad2 D (χ * ψ) := by
  have h3χ : D 3 (D 3 χ) = -D 1 (D 1 χ) - D 2 (D 2 χ) := by
    unfold lap at hχh; linear_combination hχh
  have h3ψ : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hψh; linear_combination hψh
  have e : (χ * ψ) ^ 4 = χ * ψ * (χ * ψ) * (χ * ψ * (χ * ψ)) := by ring
  rw [e]
  unfold lap dot grad2
  simp only [Derivation.leibniz, smul_eq_mul, map_add, h3χ, h3ψ]
  ring

end

end TopDown.Einstein.LandauLifshitzVariable
