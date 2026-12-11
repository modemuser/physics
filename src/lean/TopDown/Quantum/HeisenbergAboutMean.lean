import TopDown.Quantum.Heisenberg

/-!
# Heisenberg on the lattice, spread about the mean of the momentum (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-015
**Shows:**
- the bound with a free point `a` for position and a free number `c` for `D = S − S⁻¹`, in the form and on the hypotheses of `lattice_uncertainty`; and the identity for the norm.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.HeisenbergAboutMean
open TopDown.Quantum.Heisenberg

section AboutMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **The norm about a number.** If `S'` is the adjoint of `S`, then
`‖(S − S⁻¹) ψ − c ψ‖² = ‖(S − S⁻¹) ψ‖² + c²‖ψ‖²`. -/
theorem norm_about_sq (S S' : E →ₗ[ℝ] E) (hS : ∀ ψ φ, ⟪S ψ, φ⟫ = ⟪ψ, S' φ⟫) (c : ℝ) (ψ : E) :
    ‖S ψ - S' ψ - c • ψ‖ ^ 2 = ‖S ψ - S' ψ‖ ^ 2 + c ^ 2 * ‖ψ‖ ^ 2 := by
  have hmean : ⟪S ψ - S' ψ, ψ⟫ = 0 := by
    rw [inner_sub_left, hS, real_inner_comm ψ (S' ψ)]
    ring
  rw [norm_sub_sq_real, inner_smul_right, hmean, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Heisenberg on the lattice, about the means.** On the hypotheses of `lattice_uncertainty`,
for every state `ψ` and all numbers `a` and `c`,
`|⟨ψ, (S + S⁻¹) ψ⟩| ≤ 2·‖(x − a) ψ‖·‖(S − S⁻¹ − c) ψ‖`. -/
theorem lattice_uncertainty_about_mean (x S S' : E →ₗ[ℝ] E)
    (hx : ∀ ψ φ, ⟪x ψ, φ⟫ = ⟪ψ, x φ⟫) (hS : ∀ ψ φ, ⟪S ψ, φ⟫ = ⟪ψ, S' φ⟫)
    (c1 : ∀ ψ, x (S ψ) - S (x ψ) = S ψ) (c2 : ∀ ψ, x (S' ψ) - S' (x ψ) = -S' ψ)
    (a c : ℝ) (ψ : E) :
    |⟪ψ, S ψ + S' ψ⟫| ≤ 2 * (‖x ψ - a • ψ‖ * ‖S ψ - S' ψ - c • ψ‖) := by
  have h := lattice_uncertainty x S S' hx hS c1 c2 a ψ
  have hn : ‖S ψ - S' ψ‖ ≤ ‖S ψ - S' ψ - c • ψ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_about_sq S S' hS c ψ]
    nlinarith [sq_nonneg c, sq_nonneg ‖ψ‖]
  calc _ ≤ _ := h
    _ ≤ _ := by gcongr

end AboutMean

end TopDown.Quantum.HeisenbergAboutMean
