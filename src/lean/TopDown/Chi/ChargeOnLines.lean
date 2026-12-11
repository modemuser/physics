import TopDown.Chi.TickOnLines
import TopDown.Einstein.MeetingsDictionary

/-!
# Charge on lines: the two tables, the angle, and the excess ticking told apart (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-075, MAT-040
**Shows:**
- Formalises top-down statements including tables_tick_alike, same_line_meeting, potential_is_direction_difference, tick_keeps_direction_difference, right_angle_no_field, any_angle.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChargeOnLines

open TopDown.Chi.ManyChi TopDown.Chi.ChiAsLines

/-- The ticking of a table's χ on a line: `ω/2` forward plus `α/2` back. -/
noncomputable def tableT (α ω : ℝ) : ℝ := lineT (ω / 2) (α / 2)

/-- Its direction part along the line: forward less back. -/
noncomputable def tableX (α ω : ℝ) : ℝ := ω / 2 - α / 2

/-- **Two tables of budget one tick alike.** -/
theorem tables_tick_alike (αp ωp αm ωm : ℝ) (bp : αp + ωp = 1) (bm : αm + ωm = 1) :
    tableT αp ωp = 1 / 2 ∧ tableT αm ωm = 1 / 2 := by
  unfold tableT lineT
  constructor <;> linarith

/-- **Two χ on one line meet with a quarter of clock times ruler.** -/
theorem same_line_meeting (αp ωp αm ωm : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    mink (lineT (ωp / 2) (αp / 2)) (lineX (ωp / 2) (αp / 2) n) (lineT (ωm / 2) (αm / 2))
        (lineX (ωm / 2) (αm / 2) n) = (αp * ωm + αm * ωp) / 2 := by
  rw [meeting_of_lines, hn]; ring

/-- **Friday's charge is a difference of direction parts.** -/
theorem potential_is_direction_difference (αp ωp αm ωm : ℝ) (bp : αp + ωp = 1)
    (bm : αm + ωm = 1) : tableX αp ωp - tableX αm ωm = αm * ωp - αp * ωm := by
  have h := TopDown.Einstein.MeetingsDictionary.potential_ruler_fields αp ωp αm ωm bp bm
  unfold tableX
  linarith

/-- **A tick keeps that difference.** `a` arrived going back, `b` going forward, on each of the
two tables' lines; `p/q` the even share (each table scatters on its own). -/
theorem tick_keeps_direction_difference (pp pm q ap bp am bm : ℝ) :
    ((2 / q * pp - ap) - (2 / q * pp - bp)) - ((2 / q * pm - am) - (2 / q * pm - bm)) =
      (bp - ap) - (bm - am) := by ring

/-- **Lines at a right angle do not feel each other's fields.** -/
theorem right_angle_no_field (ua ub : ℝ) (na nb : Fin 3 → ℝ) (h : dot na nb = 0) :
    mink (1 / 2) (fun i => ua / 2 * na i) (1 / 2) (fun i => ub / 2 * nb i) = 1 / 4 := by
  have e := any_directions ua ub na nb
  rw [h] at e
  linarith

/-- **Any angle.** -/
theorem any_angle (ua ub : ℝ) (na nb : Fin 3 → ℝ) :
    mink (1 / 2) (fun i => ua / 2 * na i) (1 / 2) (fun i => ub / 2 * nb i) =
      (1 - ua * ub * dot na nb) / 4 := by
  have e := any_directions ua ub na nb
  linarith

/-- **Light changes both the tickings and the direction parts.** One bit `δ` more in the plus
table and one fewer in the minus table. -/
theorem light_changes_both (αp ωp αm ωm δ : ℝ) :
    (tableT αp (ωp + δ) - tableT αp ωp = δ / 2 ∧ tableT αm (ωm - δ) - tableT αm ωm = -(δ / 2)) ∧
      (tableX αp (ωp + δ) - tableX αp ωp = δ / 2 ∧ tableX αm (ωm - δ) - tableX αm ωm = -(δ / 2)) ∧
      tableT αp (ωp + δ) + tableT αm (ωm - δ) = tableT αp ωp + tableT αm ωm := by
  unfold tableT tableX lineT
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring⟩

end TopDown.Chi.ChargeOnLines
