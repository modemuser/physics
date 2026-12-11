import TopDown.Dynamics.Coupling.WalkMomentum

/-!
# The energy of a body joined to the field it writes (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-017
**Shows:**
- Formalises top-down statements including energy_within_tick, energy_at_boundary, energy_balance, energy_kept_iff.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Coupling.BodyFieldEnergy

open TopDown.Dynamics.Coupling.WalkMomentum

section Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Within a tick the body's energy does not change.** -/
theorem energy_within_tick (T H : E →ₗ[ℂ] E) (hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y)
    (hc : ∀ x, H (T x) = T (H x)) (ψ : E) : inner ℂ (T ψ) (H (T ψ)) = inner ℂ ψ (H ψ) := by
  rw [hc, hT]

/-- **At the boundary of two ticks** it changes by the difference of the two generators in the state
there. -/
theorem energy_at_boundary (T H H' : E →ₗ[ℂ] E) (hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y)
    (hc : ∀ x, H (T x) = T (H x)) (ψ : E) :
    inner ℂ (T ψ) (H' (T ψ)) - inner ℂ ψ (H ψ) = inner ℂ (T ψ) ((H' - H) (T ψ)) := by
  rw [← energy_within_tick T H hT hc ψ, LinearMap.sub_apply, inner_sub_right]

end Body

section Balance

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- **The energy of body and field, counted at one instant, from one tick to the next.** `U₀, U₁, U₂` are
the field at three ticks, `w₀, w₁` what is written in the ticks that read `U₀` and `U₁`, `e₀, e₁` the body's
energy in those ticks. -/
theorem energy_balance (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ w₀ w₁ : A} (e₀ e₁ : ℝ)
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • w₁) :
    (e₁ + Ef S g U₁ U₂ - (1 / 2) * S.I (w₁ * (U₂ - U₁)))
        - (e₀ + Ef S g U₀ U₁ - (1 / 2) * S.I (w₀ * (U₁ - U₀)))
      = (e₁ - e₀) + (1 / 2) * S.I ((w₀ + w₁) * (U₁ - U₀)) := by
  have hf := field_energy S g hg h
  have k1 : S.I (w₁ * (U₂ - U₀)) = S.I (w₁ * (U₂ - U₁)) + S.I (w₁ * (U₁ - U₀)) := by
    rw [← map_add]; congr 1; ring
  have k2 : S.I ((w₀ + w₁) * (U₁ - U₀)) = S.I (w₀ * (U₁ - U₀)) + S.I (w₁ * (U₁ - U₀)) := by
    rw [← map_add]; congr 1; ring
  rw [k1] at hf
  rw [k2]
  linarith

/-- **When the energy is kept.** Exactly when the body's energy changes, at the boundary of two ticks, by
minus the mean of the two ticks' amounts times the field's change there. -/
theorem energy_kept_iff (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ w₀ w₁ : A} (e₀ e₁ : ℝ)
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • w₁) :
    e₁ + Ef S g U₁ U₂ - (1 / 2) * S.I (w₁ * (U₂ - U₁))
        = e₀ + Ef S g U₀ U₁ - (1 / 2) * S.I (w₀ * (U₁ - U₀))
      ↔ e₁ - e₀ = -((1 / 2) * S.I ((w₀ + w₁) * (U₁ - U₀))) := by
  have hb := energy_balance S g hg (w₀ := w₀) e₀ e₁ h
  constructor <;> intro hh <;> linarith

end Balance

end TopDown.Dynamics.Coupling.BodyFieldEnergy
