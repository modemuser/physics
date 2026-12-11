import Mathlib
import Physics.E8.Basic

/-!
# No Rational Vector Has Phase `2/9` Radian in the Copies' Plane (`NeverAPhase`)

**Records:** CRY-1604
**Shows:**
- Proves the main results (rational_plane_tan_sq, no_rational_phase_two_ninths) on the module's objects.
**Does not show:**
- That `Real.tan (2/9)^2` is irrational/transcendental (Lindemann–Weierstrass is not in Mathlib; stated explicitly as a hypothesis `htan` of `no_rational_phase_two_ninths`, zero axioms introduced).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.NeverAPhase

/-- Exact orthonormal coordinates `(x, y)` of a projection with `A_2` root pairings `(p₁, p₂) : ℚ × ℚ`:
    `x = p₁ / √2`, `y = (p₁ + 2 p₂) / √6`, satisfying `x² + y² = ((p₁² + p₁ p₂ + p₂²) * 2 / 3 : ℚ)`
    and when `p₁ ≠ 0`, `(y / x)² = ((p₁ + 2 p₂)² / (3 * p₁²) : ℚ)`. -/
noncomputable def a2CoordX (p₁ : ℚ) : ℝ := (p₁ : ℝ) / Real.sqrt 2
noncomputable def a2CoordY (p₁ p₂ : ℚ) : ℝ := ((p₁ : ℝ) + 2 * (p₂ : ℝ)) / Real.sqrt 6

theorem rational_plane_tan_sq (p₁ p₂ : ℚ) :
    a2CoordX p₁ ^ 2 + a2CoordY p₁ p₂ ^ 2 =
      (((2 * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2) / 3 : ℚ) : ℝ)) ∧
    (p₁ ≠ 0 →
      (a2CoordY p₁ p₂ / a2CoordX p₁) ^ 2 =
        ((((p₁ + 2 * p₂) ^ 2 / (3 * p₁ ^ 2) : ℚ) : ℝ))) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_⟩
  · simp only [a2CoordX, a2CoordY, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat]
    rw [div_pow, div_pow, hs2, hs6]
    ring
  · intro hp₁
    have hpR : (p₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp₁
    simp only [a2CoordX, a2CoordY, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat]
    rw [div_pow, div_pow, div_pow, hs2, hs6]
    field_simp [hpR]
    ring

/-- **No rational vector in the `A_2` plane has phase `2/9` radian** (`CRY-1513`),
    assuming only the classical irrationality of `tan(2/9)²` as an explicit hypothesis. -/
theorem no_rational_phase_two_ninths (p₁ p₂ : ℚ) {r φ : ℝ}
    (htan : Irrational (Real.tan (2 / 9 : ℝ) ^ 2))
    (hr : 0 < r)
    (hx : Real.cos φ = a2CoordX p₁ / r)
    (hy : Real.sin φ = a2CoordY p₁ p₂ / r) :
    φ ≠ (2 / 9 : ℝ) := by
  intro hφ
  subst hφ
  by_cases hp₁ : p₁ = 0
  · subst hp₁
    have hx0 : Real.cos (2 / 9 : ℝ) = 0 := by
      simp [a2CoordX] at hx
      exact hx
    have hmem : (2 / 9 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_gt_three]
    exact (Real.cos_pos_of_mem_Ioo hmem).ne' hx0
  · have htan_eq : Real.tan (2 / 9 : ℝ) = a2CoordY p₁ p₂ / a2CoordX p₁ := by
      have hxne : a2CoordX p₁ ≠ 0 := by
        simp only [a2CoordX, ne_eq, div_eq_zero_iff, Rat.cast_eq_zero,
          Real.sqrt_eq_zero', not_or]
        exact ⟨hp₁, by norm_num⟩
      rw [Real.tan_eq_sin_div_cos, hy, hx]
      field_simp [hr.ne', hxne]
    have hsq := (rational_plane_tan_sq p₁ p₂).2 hp₁
    rw [← htan_eq] at hsq
    exact htan ⟨((p₁ + 2 * p₂) ^ 2 / (3 * p₁ ^ 2) : ℚ), hsq.symm⟩

end Physics.Masses.NeverAPhase
