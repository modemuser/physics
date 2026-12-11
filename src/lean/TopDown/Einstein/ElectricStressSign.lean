import TopDown.Einstein.LinkMeeting
import TopDown.Dynamics.Field.FieldOnLinks
import TopDown.Charge.ChargedBody

/-!
# Why the electric stress counts against gravity's: forced by the body's reading (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-020, MAT-018
**Shows:**
- Formalises top-down statements including reading_first_order, two_potentials_kept, gravity_weight_forced, electric_weight_forced, link_mom_weighted.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ElectricStressSign

open Finset TopDown.Dynamics.Coupling.WalkMomentum TopDown.Dynamics.Field.LinkWeightsStress

/-- **The body's reading to first order**: `m − m·U + q·F`. -/
theorem reading_first_order (m q up um : ℝ) :
    m * (((1 - 2 * up) + (1 - 2 * um)) / 2) + q * (((1 - 2 * um) - (1 - 2 * up)) / 2) =
      m - m * (up + um) + q * (up - um) := by ring

section Weights

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- **Bodies, gravity's field and the electric field together.** If the bodies' energy changes by
minus the work of the mass's potential plus the work of the charge's, then bodies' energy plus
gravity's field energy less the electric field energy is kept. -/
theorem two_potentials_kept (S : Setting A V) (g : ℝ) (hg : g ≠ 0)
    {U₀ U₁ U₂ srcU F₀ F₁ F₂ srcF : A}
    (hU : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • srcU)
    (hF : F₂ + F₀ = S.avg F₁ + S.avg F₁ + (2 * g) • srcF) (Eb₀ Eb₁ : ℝ)
    (hb : Eb₁ - Eb₀ = -((1 / 2) * S.I (srcU * (U₂ - U₀))) + (1 / 2) * S.I (srcF * (F₂ - F₀))) :
    Eb₁ + Ef S g U₁ U₂ - Ef S g F₁ F₂ = Eb₀ + Ef S g U₀ U₁ - Ef S g F₀ F₁ := by
  have h1 := field_energy S g hg hU
  have h2 := field_energy S g hg hF
  linear_combination hb + h1 - h2

/-- **Gravity's weight is forced**: in a step where the electric field's energy does not change
and the mass's source does work, the weight of gravity's field energy is `+1`. -/
theorem gravity_weight_forced (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ srcU : A}
    (hU : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • srcU) (a Eb₀ Eb₁ : ℝ)
    (hb : Eb₁ - Eb₀ = -1 * ((1 / 2) * S.I (srcU * (U₂ - U₀))))
    (hw : S.I (srcU * (U₂ - U₀)) ≠ 0)
    (hkept : Eb₁ + a * Ef S g U₁ U₂ = Eb₀ + a * Ef S g U₀ U₁) : a = 1 := by
  have h := TopDown.Dynamics.Field.FieldOnLinks.weight_unique S g hg hU (-1) a Eb₀ Eb₁ hb hw hkept
  linarith

/-- **The electric weight is forced**: in a step where the charge's source does work, the weight
of the electric field energy is `−1`. -/
theorem electric_weight_forced (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {F₀ F₁ F₂ srcF : A}
    (hF : F₂ + F₀ = S.avg F₁ + S.avg F₁ + (2 * g) • srcF) (b Eb₀ Eb₁ : ℝ)
    (hb : Eb₁ - Eb₀ = 1 * ((1 / 2) * S.I (srcF * (F₂ - F₀))))
    (hw : S.I (srcF * (F₂ - F₀)) ≠ 0)
    (hkept : Eb₁ + b * Ef S g F₁ F₂ = Eb₀ + b * Ef S g F₀ F₁) : b = -1 :=
  TopDown.Dynamics.Field.FieldOnLinks.weight_unique S g hg hF 1 b Eb₀ Eb₁ hb hw hkept

end Weights

section FieldOnLinks

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- **Both potentials read the links alike; the weights `+1`, `−1` give the meeting across the
link.** -/
theorem link_mom_weighted (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e))
    {p₀ p₁ p₂ q₀ q₁ q₂ srcU srcF : A}
    (hU : (p₂ + q₂) + (p₀ + q₀) = M S w (p₁ + q₁) + M S w (p₁ + q₁) + (2 * g) • srcU)
    (hF : (p₂ - q₂) + (p₀ - q₀) = M S w (p₁ - q₁) + M S w (p₁ - q₁) + (2 * g) • srcF) :
    (Pf S g (p₁ + q₁) (p₂ + q₂) - Pf S g (p₀ + q₀) (p₁ + q₁)) -
        (Pf S g (p₁ - q₁) (p₂ - q₂) - Pf S g (p₀ - q₀) (p₁ - q₁)) =
      -S.I (srcU * S.d (p₁ + q₁)) + S.I (srcF * S.d (p₁ - q₁)) +
        (1 / g) * ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
  rw [link_field_mom S g hg w hw hU, link_field_mom S g hg w hw hF]
  have h : ∀ e, S.I (S.d (w e) * ((p₁ + q₁) * S.sh e (p₁ + q₁))) -
      S.I (S.d (w e) * ((p₁ - q₁) * S.sh e (p₁ - q₁))) =
      S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) +
        S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
    intro e
    rw [← map_sub, ← map_add]
    congr 1
    simp only [map_add, map_sub]; ring
  have hs : ∑ e, S.I (S.d (w e) * ((p₁ + q₁) * S.sh e (p₁ + q₁))) -
      ∑ e, S.I (S.d (w e) * ((p₁ - q₁) * S.sh e (p₁ - q₁))) =
      ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) +
        ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => h e
  have hgg : (1 / (2 * g)) * 2 = 1 / g := by field_simp
  linear_combination (1 / (2 * g)) * hs +
    (∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁))) * hgg

end FieldOnLinks

end TopDown.Einstein.ElectricStressSign
