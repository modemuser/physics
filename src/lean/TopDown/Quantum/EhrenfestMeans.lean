import TopDown.Quantum.Ehrenfest

/-!
# Ehrenfest for the means (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-016
**Shows:**
- the means statements follow from the operator identities of `Ehrenfest.lean` and `Heisenberg.lean`, with hypothesis (1) as the only addition. No symmetry of `x` is needed.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.EhrenfestMeans
open TopDown.Quantum.Ehrenfest

open TopDown.Quantum.DiracInField

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **The mean.** The mean of the operator `A` in the state `ψ`: `⟨ψ, A ψ⟩`. -/
def mean (A : E →ₗ[ℝ] E) (ψ : E) : ℝ := ⟪ψ, A ψ⟫

/-- **The mean in the stepped state.** If `W'` is the adjoint of `W`, then
`⟨W ψ, A (W ψ)⟩ = ⟨ψ, (W'·A·W) ψ⟩`. -/
theorem mean_step (G : DiracInField.Field (E →ₗ[ℝ] E)) (hW : ∀ ψ φ, ⟪G.W ψ, φ⟫ = ⟪ψ, G.W' φ⟫)
    (A : E →ₗ[ℝ] E) (ψ : E) :
    mean A (G.W ψ) = mean (G.W' * A * G.W) ψ := by
  unfold mean
  rw [hW]
  rfl

/-- **Ehrenfest, the position.** The change of the mean position over one step is the mean of the
move. -/
theorem mean_position_step (G : DiracInField.Field (E →ₗ[ℝ] E)) (hW : ∀ ψ φ, ⟪G.W ψ, φ⟫ = ⟪ψ, G.W' φ⟫)
    (x : E →ₗ[ℝ] E) (h0 : x * G.c0 = G.c0 * x) (hm : x * G.cm = G.cm * x)
    (hd : x * G.cd = G.cd * x) (hY : x * G.Y = G.Y * x) (hX : x * G.X = G.X * x) (ψ : E) :
    mean x (G.W ψ) - mean x ψ = mean (G.S' * (x * G.S - G.S * x)) ψ := by
  rw [mean_step G hW, ← G.position_step x h0 hm hd hY hX]
  unfold mean
  rw [LinearMap.sub_apply, inner_sub_right]

/-- **Ehrenfest, the translation.** The change of the mean translation over one step is the mean
of `S⁻¹·F⁻¹·(T·F·T⁻¹ − F)·T·S`: it holds only the difference of the flip here and at the
neighbouring site. -/
theorem mean_translation_step (G : DiracInField.Field (E →ₗ[ℝ] E)) (hW : ∀ ψ φ, ⟪G.W ψ, φ⟫ = ⟪ψ, G.W' φ⟫)
    (T T' : E →ₗ[ℝ] E) (hT' : T' * T = 1) (hS : G.S * T = T * G.S) (ψ : E) :
    mean T (G.W ψ) - mean T ψ
      = mean (G.S' * (G.Ft * (T * G.F * T' - G.F)) * T * G.S) ψ := by
  rw [mean_step G hW, ← G.translation_step T T' hT' hS]
  unfold mean
  rw [LinearMap.sub_apply, inner_sub_right]

/-- **Where the flip is the same at a site and its neighbour, the mean translation is kept.** -/
theorem mean_translation_kept (G : DiracInField.Field (E →ₗ[ℝ] E)) (hW : ∀ ψ φ, ⟪G.W ψ, φ⟫ = ⟪ψ, G.W' φ⟫)
    (T T' : E →ₗ[ℝ] E) (hT' : T' * T = 1) (hS : G.S * T = T * G.S)
    (hF : T * G.F * T' = G.F) (ψ : E) :
    mean T (G.W ψ) = mean T ψ := by
  rw [mean_step G hW, G.translation_kept T T' hT' hS hF]

end

end TopDown.Quantum.EhrenfestMeans
