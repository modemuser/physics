import TopDown.Dynamics.Body.MassLaw

/-!
# Reading the step's own values off the quadratic (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-015
**Shows:**
- Formalises top-down statements including two_cos_exp, exp_pair_mul, quad_roots_real, quad_roots_cos, quad_unit, quad_roots_arccos.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.OwnValues
open TopDown.Dynamics.Body.MassLaw

open Complex

/-- `2·cos E = e^{iE} + e^{−iE}`. -/
theorem two_cos_exp (E : ℝ) :
    2 * (Real.cos E : ℂ) = Complex.exp (E * Complex.I) + Complex.exp (-(E * Complex.I)) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have : -(E : ℂ) * Complex.I = -((E : ℂ) * Complex.I) := by ring
  rw [this]; ring

/-- `e^{iE}·e^{−iE} = 1`. -/
theorem exp_pair_mul (E : ℝ) :
    Complex.exp (E * Complex.I) * Complex.exp (-(E * Complex.I)) = 1 := by
  rw [← Complex.exp_add]; simp

/-- **Roots of `z² − 2c·z + 1 = 0`, `c = cos E`** (the parent's quadratic with the phase taken
out). Any `E` with `cos E = c` will do; no branch is chosen. -/
theorem quad_roots_real (z : ℂ) (E : ℝ) (h : z ^ 2 - 2 * (Real.cos E : ℂ) * z + 1 = 0) :
    z = Complex.exp (E * Complex.I) ∨ z = Complex.exp (-(E * Complex.I)) := by
  have h2 := two_cos_exp E
  have hp := exp_pair_mul E
  have hf : (z - Complex.exp (E * Complex.I)) * (z - Complex.exp (-(E * Complex.I))) = 0 := by
    rw [h2] at h
    linear_combination h + hp
  rcases mul_eq_zero.mp hf with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h1)

/-- **Roots of `z + z⁻¹ = 2 cos E`.** Needs `z ≠ 0`: without it `z = 0` would pass when
`cos E = 0`, as `0⁻¹ = 0`. -/
theorem quad_roots_cos (z : ℂ) (hz : z ≠ 0) (E : ℝ) (h : z + z⁻¹ = 2 * (Real.cos E : ℂ)) :
    z = Complex.exp (E * Complex.I) ∨ z = Complex.exp (-(E * Complex.I)) := by
  apply quad_roots_real z E
  have : z * (z + z⁻¹) = z * (2 * (Real.cos E : ℂ)) := by rw [h]
  rw [mul_add, mul_inv_cancel₀ hz] at this
  linear_combination this

/-- Such a `z` lies on the unit circle. -/
theorem quad_unit (z : ℂ) (E : ℝ) (h : z ^ 2 - 2 * (Real.cos E : ℂ) * z + 1 = 0) : ‖z‖ = 1 := by
  rcases quad_roots_real z E h with rfl | rfl
  · exact Complex.norm_exp_ofReal_mul_I E
  · rw [← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

/-- With the branch fixed: for real `c`, `|c| ≤ 1`, the roots of `z² − 2c·z + 1 = 0` are exactly
`e^{±i·arccos c}`. -/
theorem quad_roots_arccos (c : ℝ) (hc : |c| ≤ 1) (z : ℂ) :
    z ^ 2 - 2 * (c : ℂ) * z + 1 = 0 ↔
      (z = Complex.exp (Real.arccos c * Complex.I) ∨
        z = Complex.exp (-(Real.arccos c * Complex.I))) := by
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  have h2 := two_cos_exp (Real.arccos c)
  have hp := exp_pair_mul (Real.arccos c)
  rw [hcos] at h2
  constructor
  · intro h
    apply quad_roots_real z (Real.arccos c)
    rw [hcos]; exact h
  · intro h
    rw [h2]
    rcases h with rfl | rfl <;> linear_combination (-1 : ℂ) * hp

/-- **The step's own values.** If `λ² − 2·cos(D/2)·cos κ·z·λ + z² = 0` with the parent's phase
factor `z = cos(D/2) + i·sin(D/2)`, then `λ = e^{i(D/2 + E)}` or `λ = e^{i(D/2 − E)}`, with
`E = arccos(cos(D/2)·cos κ)` (`0 ≤ E ≤ π`, `cos E = cos(D/2)·cos κ`), and `‖λ‖ = 1`. -/
theorem own_value_law (D κ : ℝ) (l : ℂ)
    (h : l ^ 2 - 2 * (Real.cos (D / 2) : ℂ) * (Real.cos κ : ℂ) *
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) * l +
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) ^ 2 = 0) :
    Real.cos (Real.arccos (Real.cos (D / 2) * Real.cos κ)) = Real.cos (D / 2) * Real.cos κ ∧
    (l = Complex.exp (((D / 2 + Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I) ∨
     l = Complex.exp (((D / 2 - Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I)) ∧
    ‖l‖ = 1 := by
  set E := Real.arccos (Real.cos (D / 2) * Real.cos κ) with hE
  have hb : |Real.cos (D / 2) * Real.cos κ| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos (D / 2)| * |Real.cos κ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcos : Real.cos E = Real.cos (D / 2) * Real.cos κ :=
    Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2
  have hz : (Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I
      = Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set z : ℂ := Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) with hzdef
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  rw [hz] at h
  -- divide by z²: w = l / z
  have hw : (l / z) ^ 2 - 2 * (Real.cos E : ℂ) * (l / z) + 1 = 0 := by
    rw [hcos, Complex.ofReal_mul]
    field_simp
    linear_combination h
  have hn : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
    intro x y; rw [← Complex.exp_add]; push_cast; ring_nf
  have hl : l = z * (l / z) := by field_simp
  refine ⟨hcos, ?_, ?_⟩
  · rcases quad_roots_real _ E hw with h1 | h1
    · left; rw [hl, h1, hzdef, hn]
    · right
      rw [hl, h1, hzdef, ← Complex.exp_add]
      congr 1
      push_cast; ring
  · have := quad_unit _ E hw
    rw [hl, norm_mul, this, hzdef, Complex.norm_exp_ofReal_mul_I]; simp

/-- **Every eigenvalue of the parent's step is of that form.** If `W v = λ v` with `v ≠ 0`, `W`
the matrix of `pair_law_angle`, then `λ` satisfies the quadratic, so `own_value_law` applies. -/
theorem own_values_of_eigen (D κ : ℝ) (l : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hW : (pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I)
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I)).mulVec v = l • v) :
    l ^ 2 - 2 * (Real.cos (D / 2) : ℂ) * (Real.cos κ : ℂ) *
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) * l +
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) ^ 2 = 0 := by
  have hq := pair_law_angle D κ
  simp only at hq
  set z : ℂ := (Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I
  set W := pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I) z
  have h0 := congrArg (fun M => M.mulVec v) hq
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hW, smul_smul] at h0
  have h1 : (l ^ 2 - 2 * (Real.cos (D / 2) : ℂ) * (Real.cos κ : ℂ) * z * l + z ^ 2) • v = 0 := by
    rw [← h0]; module
  rcases smul_eq_zero.mp h1 with h | h
  · exact h
  · exact absurd h hv

end TopDown.Dynamics.Body.OwnValues
