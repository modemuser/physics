import Mathlib

/-!
# A body that carries its own tick-tock bit (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-045
**Shows:**
- Formalises top-down statements including tick_tock_sq, tick_tock_eigen, tick_tock_weight.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.TickTock

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- One step of the body with its own bit. -/
def T (Wp Wm : V →ₗ[K] V) (x : V × V) : V × V := (Wm x.2, Wp x.1)

/-- **Two steps**: each half goes through the old pair of steps. -/
theorem tick_tock_sq (Wp Wm : V →ₗ[K] V) (x : V × V) :
    T Wp Wm (T Wp Wm x) = (Wm (Wp x.1), Wp (Wm x.2)) := rfl

/-- **The states of one phase per step are those with both halves, the second computed from the first.** -/
theorem tick_tock_eigen (Wp Wm : V →ₗ[K] V) {l : K} (hl : l ≠ 0) (a b : V) :
    T Wp Wm (a, b) = (l • a, l • b) ↔ b = l⁻¹ • Wp a ∧ Wm (Wp a) = (l * l) • a := by
  unfold T
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = l⁻¹ • Wp a := by rw [h2, smul_smul, inv_mul_cancel₀ hl, one_smul]
    refine ⟨hb, ?_⟩
    have : Wm (Wp a) = l • Wm b := by rw [h2, map_smul]
    rw [this, h1, smul_smul]
  · rintro ⟨hb, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hb, map_smul, h2, smul_smul, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    · rw [hb, smul_smul, mul_inv_cancel₀ hl, one_smul]

/-- **The two halves have the same size**, when the step keeps sizes and the phase has size one. -/
theorem tick_tock_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Wp : E →ₗ[ℂ] E)
    (hW : ∀ x, ‖Wp x‖ = ‖x‖) {l : ℂ} (hl : ‖l‖ = 1) (a b : E) (hb : b = l⁻¹ • Wp a) : ‖b‖ = ‖a‖ := by
  rw [hb, norm_smul, norm_inv, hl, inv_one, one_mul, hW]

end TopDown.Dynamics.Body.TickTock
