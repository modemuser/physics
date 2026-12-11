import TopDown.Dynamics.Body.DwellFlip
import TopDown.Dynamics.Body.OwnValues

/-!
# The dwell flip: the own values of two steps are `e^{±2iE}` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-035
**Shows:**
- Formalises top-down statements including own_value_of_sum, twoE_mul_inv, dwell3_own_values, dwell3_exists_E.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.DwellPhases
open TopDown.Dynamics.Body.DwellFlip

open TopDown.Dynamics.Body.DiracWalk Quaternion TensorProduct

/-- **Own values of `T` when `T + T' = 2cos φ` and `T·T' = 1`.** -/
theorem own_value_of_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T T' : Module.End ℂ V) (φ : ℝ) (hinv : T * T' = 1)
    (hsum : T + T' = ((2 : ℂ) * (Real.cos φ : ℂ)) • (1 : Module.End ℂ V))
    (v : V) (hv : v ≠ 0) (z : ℂ) (hz : T v = z • v) :
    (z = Complex.exp (φ * Complex.I) ∨ z = Complex.exp (-(φ * Complex.I))) ∧ ‖z‖ = 1 := by
  have h1 : (T + T') v = ((2 : ℂ) * (Real.cos φ : ℂ)) • v := by
    rw [hsum]; simp
  have h3 : T (T' v) = v := by
    have := congrArg (fun M : Module.End ℂ V => M v) hinv
    simpa using this
  have e1 : T ((T + T') v) = (z * z) • v + v := by
    rw [LinearMap.add_apply, map_add, h3, hz, map_smul, hz, smul_smul]
  have e2 : T ((T + T') v) = ((2 * (Real.cos φ : ℂ)) * z) • v := by
    rw [h1, map_smul, hz, smul_smul]
  have h4 : (z ^ 2 - 2 * (Real.cos φ : ℂ) * z + 1) • v = 0 := by
    have h5 : (z * z) • v + v = ((2 * (Real.cos φ : ℂ)) * z) • v := by rw [← e1, e2]
    have h6 : (z ^ 2 - 2 * (Real.cos φ : ℂ) * z + 1) • v
        = ((z * z) • v + v) - ((2 * (Real.cos φ : ℂ)) * z) • v := by
      rw [add_smul, sub_smul, one_smul, pow_two]; abel
    rw [h6, h5, sub_self]
  have hq : z ^ 2 - 2 * (Real.cos φ : ℂ) * z + 1 = 0 := by
    rcases smul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h hv
  exact ⟨TopDown.Dynamics.Body.OwnValues.quad_roots_real z φ hq, TopDown.Dynamics.Body.OwnValues.quad_unit z φ hq⟩

/-- **Two steps can be undone**: `T·T⁻¹ = 1`. -/
theorem twoE_mul_inv (μ θ : ℝ) (p : Fin 3 → ℝ) :
    twoE μ θ (weyl p) * twoEInv μ θ (weyl p) = 1 := by
  have hw := weyl_normSq p
  have a := stepE_inv μ θ hw
  have b := stepE_inv μ (-θ) hw
  unfold twoE twoEInv
  calc stepE μ (-θ) (weyl p) * stepE μ θ (weyl p) *
        (stepEInv μ θ (weyl p) * stepEInv μ (-θ) (weyl p))
      = stepE μ (-θ) (weyl p) * (stepE μ θ (weyl p) * stepEInv μ θ (weyl p)) *
        stepEInv μ (-θ) (weyl p) := by simp only [mul_assoc]
    _ = 1 := by rw [a, mul_one, b]

/-- **The own values of two steps are `e^{±2iE}`.** With the parent's identity for two steps,
`T + T⁻¹ = 2·(1 − 2·cos² θ·(1 − cos² μ·r²))`, and a real `E` with `cos 2E` equal to that
bracket, every own value `z` of `T` (on the complexified amplitudes) is `e^{2iE}` or `e^{−2iE}`,
with `‖z‖ = 1`. -/
theorem dwell3_own_values (μ θ E : ℝ) (p : Fin 3 → ℝ)
    (hE : Real.cos (2 * E) = 1 - 2 * Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2))
    (v : ℂ ⊗[ℝ] Amp) (hv : v ≠ 0) (z : ℂ)
    (hz : (Module.End.baseChangeHom ℝ ℂ Amp (twoE μ θ (weyl p))) v = z • v) :
    (z = Complex.exp (((2 * E : ℝ) : ℂ) * Complex.I) ∨
      z = Complex.exp (-(((2 * E : ℝ) : ℂ) * Complex.I))) ∧ ‖z‖ = 1 := by
  refine own_value_of_sum (Module.End.baseChangeHom ℝ ℂ Amp (twoE μ θ (weyl p)))
    (Module.End.baseChangeHom ℝ ℂ Amp (twoEInv μ θ (weyl p))) (2 * E) ?_ ?_ v hv z hz
  · rw [← map_mul, twoE_mul_inv, map_one]
  · have h := congrArg (Module.End.baseChangeHom ℝ ℂ Amp) (dwell3_dispersion μ θ p)
    rw [map_add, map_smul, map_one] at h
    rw [h, hE]
    generalize (1 - 2 * Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2)) = x
    have hx : ((2 * x : ℝ) • (1 : Module.End ℂ (ℂ ⊗[ℝ] Amp))) =
        ((2 : ℂ) * (x : ℂ)) • (1 : Module.End ℂ (ℂ ⊗[ℝ] Amp)) := by
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.smul_apply, Module.End.one_apply]
      rw [← algebraMap_smul ℂ (2 * x) y]
      simp
    rw [← hx]

/-- **Such an `E` exists.** `0 ≤ E ≤ π/2`, `cos 2E` is the parent's bracket, and
`sin² E = cos² θ·(1 − cos² μ·r²)`. -/
theorem dwell3_exists_E (μ θ : ℝ) (p : Fin 3 → ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ Real.pi / 2 ∧
      Real.cos (2 * E) = 1 - 2 * Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2) ∧
      Real.sin E ^ 2 = Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2) := by
  have hw := weyl_normSq p
  rw [Quaternion.normSq_def'] at hw
  have hr : (weyl p).re ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (weyl p).imI, sq_nonneg (weyl p).imJ, sq_nonneg (weyl p).imK]
  have hc : Real.cos μ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq μ, sq_nonneg (Real.sin μ)]
  have hq : (Real.cos μ * (weyl p).re) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.cos μ), sq_nonneg (weyl p).re]
  have hq0 : 0 ≤ (Real.cos μ * (weyl p).re) ^ 2 := sq_nonneg _
  have hθ : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hθ0 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
  set x := Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2) with hx
  have hx0 : 0 ≤ x := mul_nonneg hθ0 (by linarith)
  have hx1 : x ≤ 1 := by
    rw [hx]; nlinarith
  have hcos : Real.cos (Real.arccos (1 - 2 * x)) = 1 - 2 * x :=
    Real.cos_arccos (by linarith) (by linarith)
  refine ⟨Real.arccos (1 - 2 * x) / 2, div_nonneg (Real.arccos_nonneg _) (by norm_num), ?_, ?_, ?_⟩
  · have := Real.arccos_le_pi (1 - 2 * x); linarith
  · rw [show 2 * (Real.arccos (1 - 2 * x) / 2) = Real.arccos (1 - 2 * x) by ring, hcos, hx]; ring
  · rw [Real.sin_sq_eq_half_sub, show 2 * (Real.arccos (1 - 2 * x) / 2) = Real.arccos (1 - 2 * x) by ring, hcos]
    ring

end TopDown.Dynamics.Body.DwellPhases
