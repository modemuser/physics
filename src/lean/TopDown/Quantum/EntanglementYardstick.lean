import Mathlib

/-!
# The yardstick: when two bodies, each in two places, are entangled (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-033, QUA-034
**Shows:**
- Formalises top-down statements including product_has_no_det, product_of_no_det, phases_det, stays_product_iff, own_place_only, phase_criterion.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.EntanglementYardstick

open Complex

/-- **A product has no determinant.** -/
theorem product_has_no_det (a0 a1 b0 b1 : ℂ) :
    (a0 * b0) * (a1 * b1) = (a0 * b1) * (a1 * b0) := by ring

/-- **And a table with none is a product.** -/
theorem product_of_no_det (m00 m01 m10 m11 : ℂ) (h0 : m00 ≠ 0) (h : m00 * m11 = m01 * m10) :
    ∃ a0 a1 b0 b1 : ℂ, m00 = a0 * b0 ∧ m01 = a0 * b1 ∧ m10 = a1 * b0 ∧ m11 = a1 * b1 := by
  refine ⟨1, m10 / m00, m00, m01, by ring, by ring, by field_simp, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

/-- **A product whose four possibilities each turn by a phase.** -/
theorem phases_det (c0 c1 d0 d1 u00 u01 u10 u11 : ℂ) :
    (c0 * d0 * u00) * (c1 * d1 * u11) - (c0 * d1 * u01) * (c1 * d0 * u10) =
      c0 * c1 * d0 * d1 * (u00 * u11 - u01 * u10) := by ring

/-- **It stays a product exactly when the phases balance.** -/
theorem stays_product_iff (c0 c1 d0 d1 u00 u01 u10 u11 : ℂ) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0)
    (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) :
    (c0 * d0 * u00) * (c1 * d1 * u11) = (c0 * d1 * u01) * (c1 * d0 * u10) ↔ u00 * u11 = u01 * u10 := by
  rw [← sub_eq_zero, phases_det, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (by positivity)
    · exact h
  · exact Or.inr

/-- **Phases that depend on each body's own place only keep it a product.** -/
theorem own_place_only (p0 p1 q0 q1 : ℂ) : (p0 * q0) * (p1 * q1) = (p0 * q1) * (p1 * q0) := by ring

/-- **In phases**: the balance is a whole number of turns. -/
theorem phase_criterion (φ00 φ01 φ10 φ11 : ℝ) :
    exp (φ00 * I) * exp (φ11 * I) = exp (φ01 * I) * exp (φ10 * I) ↔
      ∃ n : ℤ, φ00 + φ11 - φ01 - φ10 = n * (2 * Real.pi) := by
  rw [← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (φ00 : ℂ) + φ11 = φ01 + φ10 + n * (2 * Real.pi) := by exact_mod_cast (by linarith : φ00 + φ11 = φ01 + φ10 + n * (2 * Real.pi))
    linear_combination I * this

/-- **The difference for the phase of gravity.** -/
theorem gravity_delta (g d00 d01 d10 d11 : ℝ) :
    g / d00 + g / d11 - g / d01 - g / d10 = g * (1 / d00 + 1 / d11 - 1 / d01 - 1 / d10) := by ring

/-- **The size of the entanglement.** -/
theorem size_of_entanglement (φ00 φ01 φ10 φ11 : ℝ) :
    ‖exp (φ00 * I) * exp (φ11 * I) - exp (φ01 * I) * exp (φ10 * I)‖ =
      2 * |Real.sin ((φ00 + φ11 - φ01 - φ10) / 2)| := by
  have h : exp (φ00 * I) * exp (φ11 * I) - exp (φ01 * I) * exp (φ10 * I) =
      exp ((φ01 + φ10 : ℝ) * I) * (exp (I * ((φ00 + φ11 - φ01 - φ10 : ℝ))) - 1) := by
    rw [mul_sub, mul_one, ← exp_add, ← exp_add, ← exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_two]

end TopDown.Quantum.EntanglementYardstick
