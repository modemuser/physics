import TopDown.Statics.Curvature.PPN

/-!
# The flow's weight is forced by asking for no preferred frame (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-077
**Shows:**
- Formalises top-down statements including flow_weight_forced, flow_weight_only_alpha1.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.FlowWeight
open TopDown.Statics.Curvature.PPN

/-- With a flow of weight `vec`, the preferred-frame parameter `α₁` vanishes exactly when
`vec = −4`. -/
theorem flow_weight_forced (p : Params) (kin cross ie pr vec : ℝ)
    (h : ppn p = toStandard (retarded kin cross ie pr vec)) : p.α₁ = 0 ↔ vec = -4 := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := (ppn_eq_iff p kin cross ie pr vec).mp h
  constructor <;> intro hh <;> linarith

/-- With a flow of any weight the second preferred-frame parameter `α₂` vanishes, and `γ = β = 1`:
the weight of the flow moves `α₁` and nothing else among these. -/
theorem flow_weight_only_alpha1 (p : Params) (kin cross ie pr vec : ℝ)
    (h : ppn p = toStandard (retarded kin cross ie pr vec)) :
    p.γ = 1 ∧ p.β = 1 ∧ p.α₂ = 0 ∧ p.α₁ = -8 - 2 * vec := by
  obtain ⟨h1, h2, -, -, h5, h6, -⟩ := (ppn_eq_iff p kin cross ie pr vec).mp h
  exact ⟨h1, h2, h5, h6⟩

end TopDown.Einstein.FlowWeight
