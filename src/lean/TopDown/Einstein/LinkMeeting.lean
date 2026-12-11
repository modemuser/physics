import TopDown.Dynamics.Field.LinkWeightsStress
import TopDown.Einstein.RulerByDirection

/-!
# The meeting on a link: the old link result and the two tables joined (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-042
**Shows:**
- Formalises top-down statements including cross_polarise, steps_meeting, two_tables_link_mom, two_tables_steps_mom, links_give_stress.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LinkMeeting

open Finset TopDown.Dynamics.Field.LinkWeightsStress

section FieldOnLinks

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **The two tables meeting across a link.** -/
theorem cross_polarise (S : LinkSetting A ι) (p q : A) (e : ι) :
    (p + q) * S.sh e (p + q) - (p - q) * S.sh e (p - q) =
      2 * (p * S.sh e q + q * S.sh e p) := by
  simp only [map_add, map_sub]; ring

omit [Fintype ι] in
/-- **Steps against bits.** The meeting of the steps along a link is the meeting of the bits at
its two ends less their meeting across it. -/
theorem steps_meeting (S : LinkSetting A ι) (p q : A) (e : ι) :
    (S.sh e p - p) * (S.sh e q - q) =
      S.sh e (p * q) + p * q - (p * S.sh e q + q * S.sh e p) := by
  simp only [map_mul]; ring

/-- **One step for the two tables.** With the charge's potential reading the link weights with
the opposite slope, the momentum of the two fields changes by the plain terms and, per link, the
slope of the weight times the two tables' meeting across the link. -/
theorem two_tables_link_mom (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w wF : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e))
    (hwF : ∀ e, wF (S.opp e) = S.sh (S.opp e) (wF e))
    (hopp : ∀ e, S.d (wF e) = -S.d (w e))
    {p₀ p₁ p₂ q₀ q₁ q₂ srcU srcF : A}
    (hU : (p₂ + q₂) + (p₀ + q₀) = M S w (p₁ + q₁) + M S w (p₁ + q₁) + (2 * g) • srcU)
    (hF : (p₂ - q₂) + (p₀ - q₀) = M S wF (p₁ - q₁) + M S wF (p₁ - q₁) + (2 * g) • srcF) :
    (Pf S g (p₁ + q₁) (p₂ + q₂) - Pf S g (p₀ + q₀) (p₁ + q₁)) +
        (Pf S g (p₁ - q₁) (p₂ - q₂) - Pf S g (p₀ - q₀) (p₁ - q₁)) =
      -S.I (srcU * S.d (p₁ + q₁)) - S.I (srcF * S.d (p₁ - q₁)) +
        (1 / g) * ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
  rw [link_field_mom S g hg w hw hU, link_field_mom S g hg wF hwF hF]
  have h : ∀ e, S.I (S.d (w e) * ((p₁ + q₁) * S.sh e (p₁ + q₁))) +
      S.I (S.d (wF e) * ((p₁ - q₁) * S.sh e (p₁ - q₁))) =
      S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) +
        S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
    intro e
    rw [hopp e, ← map_add, ← map_add]
    congr 1
    simp only [map_add, map_sub]; ring
  have hs : ∑ e, S.I (S.d (w e) * ((p₁ + q₁) * S.sh e (p₁ + q₁))) +
      ∑ e, S.I (S.d (wF e) * ((p₁ - q₁) * S.sh e (p₁ - q₁))) =
      ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) +
        ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => h e
  have hgg : (1 / (2 * g)) * 2 = 1 / g := by field_simp
  linear_combination (1 / (2 * g)) * hs +
    (∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁))) * hgg

/-- **The same with the meeting of steps**: per link, the slope of the weight times (the bits'
meeting at the two ends less the steps' meeting along the link). -/
theorem two_tables_steps_mom (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w wF : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e))
    (hwF : ∀ e, wF (S.opp e) = S.sh (S.opp e) (wF e))
    (hopp : ∀ e, S.d (wF e) = -S.d (w e))
    {p₀ p₁ p₂ q₀ q₁ q₂ srcU srcF : A}
    (hU : (p₂ + q₂) + (p₀ + q₀) = M S w (p₁ + q₁) + M S w (p₁ + q₁) + (2 * g) • srcU)
    (hF : (p₂ - q₂) + (p₀ - q₀) = M S wF (p₁ - q₁) + M S wF (p₁ - q₁) + (2 * g) • srcF) :
    (Pf S g (p₁ + q₁) (p₂ + q₂) - Pf S g (p₀ + q₀) (p₁ + q₁)) +
        (Pf S g (p₁ - q₁) (p₂ - q₂) - Pf S g (p₀ - q₀) (p₁ - q₁)) =
      -S.I (srcU * S.d (p₁ + q₁)) - S.I (srcF * S.d (p₁ - q₁)) +
        (1 / g) * ∑ e, S.I (S.d (w e) *
          (S.sh e (p₁ * q₁) + p₁ * q₁ - (S.sh e p₁ - p₁) * (S.sh e q₁ - q₁))) := by
  rw [two_tables_link_mom S g hg w wF hw hwF hopp hU hF]
  congr 2
  refine sum_congr rfl fun e _ => ?_
  rw [steps_meeting]
  congr 1; ring

end FieldOnLinks

section AnyNet

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]

/-- Kronecker's delta. -/
def dl (i j : Fin 3) : A := if i = j then 1 else 0

/-- **Links alike in all directions give the stress.** For link directions `n e` with
`∑ₑ nᵢnⱼnₖnₗ = c·(δᵢⱼδₖₗ + δᵢₖδⱼₗ + δᵢₗδⱼₖ)` and any two slopes `a`, `b`:
`∑ₑ nᵢ·nⱼ·(n·a)·(n·b) = c·(aᵢbⱼ + aⱼbᵢ + δᵢⱼ·a·b)`. -/
theorem links_give_stress (n : ι → Fin 3 → A) (c : A)
    (hiso : ∀ i j k l, ∑ e, n e i * n e j * n e k * n e l =
      c * (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k))
    (a b : Fin 3 → A) (i j : Fin 3) :
    ∑ e, n e i * n e j * ((∑ k, n e k * a k) * (∑ l, n e l * b l)) =
      c * (a i * b j + a j * b i + dl i j * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) := by
  have h1 : ∀ e, n e i * n e j * ((∑ k, n e k * a k) * (∑ l, n e l * b l)) =
      ∑ k, ∑ l, a k * b l * (n e i * n e j * n e k * n e l) := by
    intro e
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∑ e, ∑ k, ∑ l, a k * b l * (n e i * n e j * n e k * n e l) =
      ∑ k, ∑ l, a k * b l * (c * (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k)) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, hiso]
  rw [sum_congr rfl fun e _ => h1 e, h2]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, dl] <;> ring

end AnyNet

end TopDown.Einstein.LinkMeeting
