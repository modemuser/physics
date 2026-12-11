import TopDown.Dynamics.Body.OwnValues

/-!
# Both own values of the step occur (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-015
**Shows:**
- `eigen_of_quad`: every root `λ` of `λ² − 2·cos(D/2)·cos κ·z·λ + z² = 0` is an own value of `W`: there is a nonzero `v` with `W v = λ v`. The proof is that `W − λ` has determinant equal to that quadratic (determinant of `W` is `z²`, trace is `2·cos(D/2)·cos κ·z`), so it kills a nonzero vector.
- `both_own_values`: `e^{i(D/2+E)}` and `e^{i(D/2−E)}` are both own values of `W`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.OwnValuesBoth
open TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.OwnValues

open Complex

/-- `1 + z² = 2·cos(D/2)·z` for `z = cos(D/2) + i·sin(D/2)`. -/
private theorem one_add_sq (D : ℝ) :
    1 + ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) ^ 2 =
      2 * (Real.cos (D / 2) : ℂ) * ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) := by
  have h1 : (Real.cos (D / 2) : ℂ) ^ 2 + (Real.sin (D / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (D / 2)
  linear_combination (-1 : ℂ) * h1 + (Real.sin (D / 2) : ℂ) ^ 2 * Complex.I_sq

private theorem det_pair (c t z l : ℂ) :
    (pair c t z - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      l ^ 2 - c * (1 + z ^ 2) * l + z ^ 2 * (c ^ 2 - t ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [pair]
  ring

/-- **Every root of the quadratic is an own value of the step.** -/
theorem eigen_of_quad (D κ : ℝ) (l : ℂ)
    (h : l ^ 2 - 2 * (Real.cos (D / 2) : ℂ) * (Real.cos κ : ℂ) *
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) * l +
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) ^ 2 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I)
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I)).mulVec v = l • v := by
  set z : ℂ := (Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I with hz
  set W := pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I) z with hW
  have h2 : (Real.cos κ : ℂ) ^ 2 + (Real.sin κ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq κ
  have h1z := one_add_sq D
  have hdet : (W - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [hW, det_pair]
    rw [← hz] at h1z
    have ht : ((Real.sin κ : ℂ) * Complex.I) ^ 2 = -((Real.sin κ : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [ht, h1z]
    linear_combination h + z ^ 2 * h2
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
  exact sub_eq_zero.mp hv0

/-- **Both own values occur.** -/
theorem both_own_values (D κ : ℝ) :
    let E := Real.arccos (Real.cos (D / 2) * Real.cos κ)
    let W := pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I)
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I)
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        W.mulVec v = Complex.exp (((D / 2 + E : ℝ) : ℂ) * Complex.I) • v) ∧
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        W.mulVec v = Complex.exp (((D / 2 - E : ℝ) : ℂ) * Complex.I) • v) := by
  intro E W
  have hb : |Real.cos (D / 2) * Real.cos κ| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos (D / 2)| * |Real.cos κ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hq := (quad_roots_arccos _ hb)
  have hn : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
    intro x y; rw [← Complex.exp_add]; push_cast; ring_nf
  have key : ∀ w : ℂ, w ^ 2 - 2 * ((Real.cos (D / 2) * Real.cos κ : ℝ) : ℂ) * w + 1 = 0 →
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        W.mulVec v = (Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) * w) • v := by
    intro w hw
    have hz : (Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I
        = Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply eigen_of_quad D κ
    rw [hz]
    rw [Complex.ofReal_mul] at hw
    linear_combination (Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 * hw
  constructor
  · obtain ⟨v, hv, hv'⟩ := key (Complex.exp (E * Complex.I)) ((hq _).mpr (Or.inl rfl))
    refine ⟨v, hv, ?_⟩
    rw [hv', hn]
  · obtain ⟨v, hv, hv'⟩ := key (Complex.exp (-(E * Complex.I))) ((hq _).mpr (Or.inr rfl))
    refine ⟨v, hv, ?_⟩
    rw [hv', ← Complex.exp_add]
    congr 2
    push_cast; ring

/-- **Own values of the step: exactly these two numbers.** -/
theorem own_values_iff (D κ : ℝ) (l : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I)
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I)).mulVec v = l • v) ↔
    (l = Complex.exp (((D / 2 + Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I) ∨
     l = Complex.exp (((D / 2 - Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I)) := by
  constructor
  · rintro ⟨v, hv, hW⟩
    exact (own_value_law D κ l (own_values_of_eigen D κ l v hv hW)).2.1
  · rintro (rfl | rfl)
    · exact (both_own_values D κ).1
    · exact (both_own_values D κ).2

/-- The two own values are the same exactly when `(cos(D/2)·cos κ)² = 1`. -/
theorem coincide_iff (D κ : ℝ) :
    Complex.exp (((D / 2 + Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((D / 2 - Real.arccos (Real.cos (D / 2) * Real.cos κ) : ℝ) : ℂ) * Complex.I) ↔
    (Real.cos (D / 2) * Real.cos κ) ^ 2 = 1 := by
  set E := Real.arccos (Real.cos (D / 2) * Real.cos κ) with hE
  have hb : |Real.cos (D / 2) * Real.cos κ| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos (D / 2)| * |Real.cos κ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcos : Real.cos E = Real.cos (D / 2) * Real.cos κ :=
    Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2
  have hsin : Real.sin E ^ 2 = 1 - (Real.cos (D / 2) * Real.cos κ) ^ 2 := by
    rw [← hcos]; linarith [Real.sin_sq_add_cos_sq E]
  have hz : ∀ y : ℝ, Complex.exp (((D / 2 + y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) := by
    intro y; rw [← Complex.exp_add]; push_cast; ring_nf
  have hz' : ∀ y : ℝ, Complex.exp (((D / 2 - y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((D / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((-y : ℝ) : ℂ) * Complex.I) := by
    intro y; rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hz, hz', mul_right_inj' (Complex.exp_ne_zero _), Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im] at him
    have : Real.sin E = 0 := by linarith
    rw [this] at hsin
    linarith
  · intro h
    have : Real.sin E = 0 := by
      have : Real.sin E ^ 2 = 0 := by rw [hsin, h]; norm_num
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [this]; simp

/-- **When the two coincide, the step is a scalar.** If `(cos(D/2)·cos κ)² = 1`, then
`sin κ = 0`, `z² = 1`, and `W = cos κ · 1`: one own value, `cos κ = ±1`, and every nonzero vector
belongs to it. -/
theorem coincide_scalar (D κ : ℝ) (h : (Real.cos (D / 2) * Real.cos κ) ^ 2 = 1) :
    pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I)
        ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) =
      (Real.cos κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have c1 := Real.cos_sq_le_one (D / 2)
  have c2 := Real.cos_sq_le_one κ
  have e1 : Real.cos (D / 2) ^ 2 = 1 := by
    have : Real.cos (D / 2) ^ 2 * Real.cos κ ^ 2 = 1 := by rw [← mul_pow]; exact h
    nlinarith [sq_nonneg (Real.cos (D / 2)), sq_nonneg (Real.cos κ)]
  have e2 : Real.cos κ ^ 2 = 1 := by
    have : Real.cos (D / 2) ^ 2 * Real.cos κ ^ 2 = 1 := by rw [← mul_pow]; exact h
    nlinarith [sq_nonneg (Real.cos (D / 2)), sq_nonneg (Real.cos κ)]
  have s1 : Real.sin (D / 2) = 0 := by
    have := Real.sin_sq_add_cos_sq (D / 2)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have s2 : Real.sin κ = 0 := by
    have := Real.sin_sq_add_cos_sq κ
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have c1c : (Real.cos (D / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast e1
  rw [s1, s2]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  generalize (Real.cos (D / 2) : ℂ) = c at c1c
  generalize (Real.cos κ : ℂ) = ck
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair, c1c]

end TopDown.Dynamics.Body.OwnValuesBoth
