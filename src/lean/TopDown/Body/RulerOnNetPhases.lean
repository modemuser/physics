import TopDown.Body.RulerOnNet
import TopDown.Dynamics.Body.OwnValues

/-!
# The two-tick step's own values are `e^{±iE₂}` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-033
**Shows:**
- Formalises top-down statements including own_value_of_sum, two_tick_own_values_of_inv, two_tick_product_inv, two_tick_own_values.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.RulerOnNetPhases
open TopDown.Body.RulerOnNet

open Complex

variable {R : Type*} [Ring R] [Algebra ℂ R]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

/-- **Own values of `T` when `T + T' = 2cos E` and `T·T' = 1`.** -/
theorem own_value_of_sum (T T' : R) (E : ℝ) (hinv : T * T' = 1)
    (hsum : T + T' = ((2 : ℂ) * (Real.cos E : ℂ)) • (1 : R))
    (v : V) (hv : v ≠ 0) (z : ℂ) (hz : T • v = z • v) :
    (z = Complex.exp (E * Complex.I) ∨ z = Complex.exp (-(E * Complex.I))) ∧ ‖z‖ = 1 := by
  have h1 : (T + T') • v = ((2 : ℂ) * (Real.cos E : ℂ)) • v := by
    rw [hsum, smul_assoc, one_smul]
  have h3 : T • T' • v = v := by rw [← mul_smul, hinv, one_smul]
  have h2 : (z * z) • v + v = ((2 * (Real.cos E : ℂ)) * z) • v := by
    have e1 : T • ((T + T') • v) = (z * z) • v + v := by
      rw [add_smul, smul_add, h3, ← mul_smul, mul_smul, hz, smul_comm T z v, hz, smul_smul]
    have e2 : T • ((T + T') • v) = ((2 * (Real.cos E : ℂ)) * z) • v := by
      rw [h1, smul_comm T ((2 : ℂ) * (Real.cos E : ℂ)) v, hz, smul_smul]
    rw [← e1, e2]
  have h4 : (z ^ 2 - 2 * (Real.cos E : ℂ) * z + 1) • v = 0 := by
    have h5 : (z * z) • v + v = ((2 * (Real.cos E : ℂ)) * z) • v := h2
    have h6 : (z ^ 2 - 2 * (Real.cos E : ℂ) * z + 1) • v
        = ((z * z) • v + v) - ((2 * (Real.cos E : ℂ)) * z) • v := by
      rw [add_smul, sub_smul, one_smul, pow_two]; abel
    rw [h6, h5, sub_self]
  have hq : z ^ 2 - 2 * (Real.cos E : ℂ) * z + 1 = 0 := by
    rcases smul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h hv
  exact ⟨TopDown.Dynamics.Body.OwnValues.quad_roots_real z E hq, TopDown.Dynamics.Body.OwnValues.quad_unit z E hq⟩

/-- **The two-tick step's own values, in the parent's form.** `T` is the first product and `T'`
the second product on the left of `two_angle_law`. The massless step has `W₀² + W₀⁻² = 2·cos 2ν₀`
(`hW`), `E₂` is any real number with `cos E₂ = cos a·cos b·cos 2ν₀ − sin a·sin b` (`hE`), and
`T·T' = 1` (`hinv`). Then every own value of `T` is `e^{iE₂}` or `e^{−iE₂}`, of size 1. -/
theorem two_tick_own_values_of_inv (A Γ : R) (hA : A * A = 1) (ca sa cb sb ν E₂ : ℝ)
    (hW : A * Γ * (A * Γ) + Γ * A * (Γ * A) = ((2 : ℂ) * (Real.cos (2 * ν) : ℂ)) • (1 : R))
    (hE : Real.cos E₂ = ca * cb * Real.cos (2 * ν) - sa * sb)
    (hinv : (((ca : ℂ) • (A * Γ) - (Complex.I * sa) • A) * ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A)) *
      (((cb : ℂ) • (Γ * A) + (Complex.I * sb) • A) * ((ca : ℂ) • (Γ * A) + (Complex.I * sa) • A)) = 1)
    (v : V) (hv : v ≠ 0) (z : ℂ)
    (hz : (((ca : ℂ) • (A * Γ) - (Complex.I * sa) • A) * ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A)) • v
      = z • v) :
    (z = Complex.exp (E₂ * Complex.I) ∨ z = Complex.exp (-(E₂ * Complex.I))) ∧ ‖z‖ = 1 := by
  refine own_value_of_sum _ _ E₂ hinv ?_ v hv z hz
  rw [two_angle_law A Γ hA ca sa cb sb, hW, smul_smul]
  have hE' : (Real.cos E₂ : ℂ) = (ca : ℂ) * cb * (Real.cos (2 * ν) : ℂ) - (sa : ℂ) * sb := by
    exact_mod_cast hE
  rw [hE']
  module

/-- **The two products are inverse to each other**, from the parent's hypotheses: `MassLaw.mass_law`
for each angle gives `Vₐ·Vₐ' = 1` and `V_b·V_b' = 1`, so `(Vₐ·V_b)·(V_b'·Vₐ') = 1`. -/
theorem two_tick_product_inv (A Γ : R) (hA : A * A = 1) (hΓ : Γ * Γ = 1) (ca sa cb sb : ℝ)
    (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1) :
    (((ca : ℂ) • (A * Γ) - (Complex.I * sa) • A) * ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A)) *
      (((cb : ℂ) • (Γ * A) + (Complex.I * sb) • A) * ((ca : ℂ) • (Γ * A) + (Complex.I * sa) • A)) = 1 := by
  obtain ⟨h1, -, -⟩ := TopDown.Dynamics.Body.MassLaw.mass_law A Γ hA hΓ ca sa ha
  obtain ⟨h2, -, -⟩ := TopDown.Dynamics.Body.MassLaw.mass_law A Γ hA hΓ cb sb hb
  rw [mul_assoc, ← mul_assoc ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A), h2, one_mul, h1]

/-- **The two-tick step's own values, with nothing assumed about `T·T'`.** As
`two_tick_own_values_of_inv`, but `T·T' = 1` is proven (`two_tick_product_inv`) from `A·A = 1`,
`Γ·Γ = 1` and `cos² + sin² = 1` for each angle. `hW` (the meaning of `ν₀`) stays a hypothesis. -/
theorem two_tick_own_values (A Γ : R) (hA : A * A = 1) (hΓ : Γ * Γ = 1)
    (ca sa cb sb ν E₂ : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1)
    (hW : A * Γ * (A * Γ) + Γ * A * (Γ * A) = ((2 : ℂ) * (Real.cos (2 * ν) : ℂ)) • (1 : R))
    (hE : Real.cos E₂ = ca * cb * Real.cos (2 * ν) - sa * sb)
    (v : V) (hv : v ≠ 0) (z : ℂ)
    (hz : (((ca : ℂ) • (A * Γ) - (Complex.I * sa) • A) * ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A)) • v
      = z • v) :
    (z = Complex.exp (E₂ * Complex.I) ∨ z = Complex.exp (-(E₂ * Complex.I))) ∧ ‖z‖ = 1 :=
  two_tick_own_values_of_inv A Γ hA ca sa cb sb ν E₂ hW hE
    (two_tick_product_inv A Γ hA hΓ ca sa cb sb ha hb) v hv z hz

end TopDown.Body.RulerOnNetPhases
