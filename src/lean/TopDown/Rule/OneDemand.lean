import TopDown.Rule.SquaresForced
import TopDown.Body.TurnFromBounce

/-!
# One demand: the older wordings are the event of two (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-013
**Shows:**
- Formalises top-down statements including alike_is_event_turns_event, every_alike_step_is_one, place_is_tick, undo_iff_wires_flip, demands_give_the_rule.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.OneDemand

open Matrix TopDown.Rule.FourLinks

variable {A : Type*} [CommRing A]

/-- **Event, turns on the two wires, event: an alike step.** `s` on the sum, `d` on the
difference. The outputs are `(s + d)·x + (s − d)·y` and `(s − d)·x + (s + d)·y`. -/
theorem alike_is_event_turns_event (s d x y : A) :
    meet (s * (meet (x, y)).1, d * (meet (x, y)).2) =
      ((s + d) * x + (s - d) * y, (s - d) * x + (s + d) * y) := by
  simp only [meet, Prod.mk.injEq]
  constructor <;> ring

/-- **Every alike step is event, turns, event** (twice it): `a + b` on the sum, `a − b` on the
difference. -/
theorem every_alike_step_is_one (a b : A) :
    !![(1 : A), 1; 1, -1] * !![a + b, 0; 0, a - b] * !![(1 : A), 1; 1, -1] =
      (2 : A) • TopDown.Body.TurnFromBounce.alike a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TopDown.Body.TurnFromBounce.alike, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A rule at a place of four lines that treats them alike: `A·(sum) + B·(own)`. -/
def place (a b : ℝ) (x : Four ℝ) : Four ℝ :=
  (a * total x + b * x.1, a * total x + b * x.2.1, a * total x + b * x.2.2.1,
    a * total x + b * x.2.2.2)

/-- It is the tick of events with the turn `4A + B` on the sum's wire and `B` on the others
(four times it). -/
theorem place_is_tick (a b : ℝ) (x : Four ℝ) :
    tick (4 * a + b) b x = (4 * (place a b x).1, 4 * (place a b x).2.1, 4 * (place a b x).2.2.1,
      4 * (place a b x).2.2.2) := by
  rw [tick_is_rule]
  simp only [place, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Done twice it gives back what went in exactly when each wire flips or not.** -/
theorem undo_iff_wires_flip (a b : ℝ) :
    (∀ x : Four ℝ, place a b (place a b x) = x) ↔ (4 * a + b) ^ 2 = 1 ∧ b ^ 2 = 1 := by
  constructor
  · intro h
    have h1 := h (1, 0, 0, 0)
    have e1 := congrArg (fun t : Four ℝ => t.1) h1
    have e2 := congrArg (fun t : Four ℝ => t.2.1) h1
    simp only [place, total] at e1 e2
    have ha : a * (4 * a + 2 * b) = 0 := by nlinarith
    have hb : b ^ 2 = 1 := by nlinarith
    exact ⟨by nlinarith, hb⟩
  · rintro ⟨h1, h2⟩ ⟨x1, x2, x3, x4⟩
    have ha : a * (4 * a + 2 * b) = 0 := by nlinarith
    simp only [place, total, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (x1 + x2 + x3 + x4) * ha + x1 * h2
    · linear_combination (x1 + x2 + x3 + x4) * ha + x2 * h2
    · linear_combination (x1 + x2 + x3 + x4) * ha + x3 * h2
    · linear_combination (x1 + x2 + x3 + x4) * ha + x4 * h2

/-- **The demands give the rule.** Done twice it gives back; the total is kept; something
happens. Then it is the scattering rule: half the sum, less the own. -/
theorem demands_give_the_rule (a b : ℝ) (undo : ∀ x : Four ℝ, place a b (place a b x) = x)
    (keeps : ∀ x : Four ℝ, total (place a b x) = total x)
    (happens : ∃ x : Four ℝ, place a b x ≠ x) : a = 1 / 2 ∧ b = -1 := by
  obtain ⟨-, hb⟩ := (undo_iff_wires_flip a b).mp undo
  have hk := keeps (1, 0, 0, 0)
  simp only [place, total] at hk
  have hsum : 4 * a + b = 1 := by linarith
  have hb' : (b - 1) * (b + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hb' with h | h
  · exfalso
    have hb1 : b = 1 := by linarith
    have ha0 : a = 0 := by linarith
    obtain ⟨⟨x1, x2, x3, x4⟩, hx⟩ := happens
    apply hx
    simp [place, ha0, hb1]
  · exact ⟨by linarith, by linarith⟩

end TopDown.Rule.OneDemand
